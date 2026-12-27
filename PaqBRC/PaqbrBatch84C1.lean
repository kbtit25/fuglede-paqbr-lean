module

public import Mathlib
public import PaqBRC.PaqbrBatch83C1
public import PaqBRC.PaqbrBatch83C3

@[expose] public section

/-!
# Batch84 C1: Song–Wang two-primary spectral→tile, next load-bearing step

Dispatch: batch84 C1.  Paper `PAQBR-main.md` cites Song–Wang
(arXiv:2611.38476v1) as external reference [2] for the ordinary
two-primary endpoint; it contains no proof of it, and an external
citation is not a Lean proof.  Batch83C1 proved Song–Wang §1
Lemma 1.1 (rational coefficient / mask-count form), mask zeros
(1.1) in representative form, weighted-projection/component/`R_d`
arithmetic, cycle vanishing, and the §5 proportion dichotomy, and
consumed the Batch82 P2 full-rank theorem as a support bound.
This file connects that material to the literal endpoint shape
`Paqbr83C3.SpectralPair2` on `ZMod (q^b) × ZMod (r^c)` (arbitrary
exponents, either prime may be `2`), strictly on the
spectral→tile side; tiling→CM (Coven–Meyerowitz necessity) is a
different line (batch84 C3) and nothing here assumes or proves it.

## What is proved here (unconditional, no supply Prop)

* `stdAddChar 1` is a primitive `N`-th root; character values as
  powers, `star = ⁻¹` for `char2`.
* **(1.1) literal form**: for a genuine `SpectralPair2 X Y`,
  every nonzero difference of spectrum points is a Fourier zero
  of `X`, and symmetrically for `Y`
  (`fourier2_sub_eq_zero_of_spectralPair2`).
* **Lemma 1.1 applied at a pure level** (the equidistribution
  step used throughout Song–Wang §§1–2): if `X` vanishes at a
  pure `q`-frequency of exact level `s ≥ 1`
  (`ξ = (q^(b-s) * u, 0)`, `u` prime to `q`), then the child
  counts of `X` over the `q` children of every residue class
  modulo `q^(s-1)` (first coordinate, aggregated over the second)
  are all equal; same on the `r`-axis
  (`childCountQ_eq_of_pureZero`, `childCountR_eq_of_pureZero`).
  In particular a pure spectral difference of level `s ≥ 1` in
  `Y` forces this equidistribution on `X`, and `q ∣ |X|`
  (resp. `r ∣ |X|`).
* **P2 rank consumed with the actual spectral hypothesis**:
  `|Y| ≤ q^b * r^c` via Batch82's proved full-rank theorem
  through Batch83C1's support bound (whose proof is linear
  independence over every field carrying primitive roots),
  with orthogonality supplied by the literal spectral pair.
* Tiling cardinal arithmetic: `TilesWith X D` gives
  `|X| * |D| = q^b * r^c`, so `|X| ∣ q^b * r^c`.

## Residual (exact outstanding mathematical lemma, NOT assumed
## as a definition; it appears only as an explicit hypothesis
## `hSongWang` in `card_dvd_of_spectralPair2_of_songWang`)

Song–Wang two-primary spectral→tile, arbitrary exponents
including `2`, literal form:

  ∀ (q r b c : ℕ) [NeZero (q^b)] [NeZero (r^c)],
    q.Prime → r.Prime → q ≠ r →
    ∀ X Y : Finset (ZMod (q^b) × ZMod (r^c)),
      Paqbr83C3.SpectralPair2 X Y →
      (∃ D, Paqbr82D2.TilesWith X D) ∧ ∃ D, Paqbr82D2.TilesWith Y D

This is exactly the `hTwoPrimary` hypothesis shape consumed by
`Paqbr83C3.p6_forward_of_fixed_mate`.  Remaining Song–Wang proof
obligations beyond Batch83C1 + this file: Malikiosis
minimal-counterexample structure (§1.2 (i)–(iii), root relation
(1.3)–(1.4)); Lemma 2.2 coset/order, Lemma 2.3 channel splitting,
Lemma 2.4 induction, Lemma 2.5 fixed-row saturation; Lemmas
3.1–3.2 block/diagonal-phase; §4 Lam–Leung cycle decomposition,
periodicity, commuting projections; §5.1 proportion denominator
derivation; final assembly of equidistribution + rank +
proportions into an actual complement.  No unconditional
two-primary endpoint is claimed.
-/

namespace Paqbr84C1

open Finset

/-! ## Character basics: primitive root, powers, star -/

/-- `stdAddChar 1` is a primitive `N`-th root of unity. -/
theorem isPrimitiveRoot_stdAddChar_one {N : ℕ} [NeZero N] :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod N)) N := by
  constructor
  · have h : (ZMod.stdAddChar (1 : ZMod N)) ^ N
        = ZMod.stdAddChar (N • (1 : ZMod N)) := by
      rw [Paqbr83C1.addChar_nsmul83C1]
    rw [h]
    simp
  · intro l hl
    rw [← Paqbr83C1.addChar_nsmul83C1] at hl
    by_contra hdvd
    have hne : l • (1 : ZMod N) ≠ 0 := by
      intro h0
      apply hdvd
      have hcast : ((l : ℕ) : ZMod N) = 0 := by
        simpa [nsmul_eq_mul] using h0
      have hval := congrArg ZMod.val hcast
      simp only [ZMod.val_natCast, ZMod.val_zero] at hval
      exact Nat.dvd_of_mod_eq_zero hval
    have hprim := ZMod.isPrimitive_stdAddChar N hne
    apply hprim
    ext b
    simp only [AddChar.mulShift_apply, AddChar.one_apply]
    have hb : l • (1 : ZMod N) * b = b.val • (l • (1 : ZMod N)) := by
      nth_rewrite 2 [← ZMod.natCast_zmod_val b]
      simp only [nsmul_eq_mul]
      simp [mul_comm]
    rw [hb, Paqbr83C1.addChar_nsmul83C1, hl, one_pow]

/-- Character at a natural cast is the corresponding power. -/
theorem stdAddChar_natCast {N : ℕ} [NeZero N] (n : ℕ) :
    ZMod.stdAddChar ((n : ZMod N))
      = (ZMod.stdAddChar (1 : ZMod N)) ^ n := by
  have h : ((n : ℕ) : ZMod N) = n • (1 : ZMod N) := by
    simp [nsmul_eq_mul]
  rw [h, Paqbr83C1.addChar_nsmul83C1]

/-- Character value as power of `stdAddChar 1` at the residue. -/
theorem stdAddChar_eq_pow_val {N : ℕ} [NeZero N] (a : ZMod N) :
    ZMod.stdAddChar a
      = (ZMod.stdAddChar (1 : ZMod N)) ^ a.val := by
  rw [← stdAddChar_natCast a.val, ZMod.natCast_zmod_val]

theorem star_stdAddChar {N : ℕ} [NeZero N] (a : ZMod N) :
    star (ZMod.stdAddChar a) = (ZMod.stdAddChar a)⁻¹ := by
  rw [Complex.star_def,
    ← Complex.inv_eq_conj (AddChar.norm_apply ZMod.stdAddChar a)]

theorem star_char2 {m n : ℕ} [NeZero m] [NeZero n]
    (x y : ZMod m × ZMod n) :
    star (Paqbr83C3.char2 x y) = (Paqbr83C3.char2 x y)⁻¹ := by
  unfold Paqbr83C3.char2
  rw [star_mul, star_stdAddChar, star_stdAddChar, mul_inv, mul_comm]

/-- Difference character factorisation:
`char2 x (z - y) = star (char2 x y) * char2 x z`. -/
theorem char2_sub {m n : ℕ} [NeZero m] [NeZero n]
    (x y z : ZMod m × ZMod n) :
    Paqbr83C3.char2 x (z - y)
      = star (Paqbr83C3.char2 x y) * Paqbr83C3.char2 x z := by
  unfold Paqbr83C3.char2
  have hf : (z - y).1 = z.1 - y.1 := rfl
  have hs : (z - y).2 = z.2 - y.2 := rfl
  rw [hf, hs, mul_sub, mul_sub,
    AddChar.map_sub_eq_div, AddChar.map_sub_eq_div,
    star_mul, star_stdAddChar, star_stdAddChar]
  field_simp

/-! ## (1.1) literal: spectral differences are Fourier zeros -/

/-- **Song–Wang (1.1), literal `SpectralPair2` form**: a nonzero
difference of two spectrum points is a Fourier zero of the
point shore.  Arbitrary exponents; either prime may be `2`
(no primality is even needed for this step). -/
theorem fourier2_sub_eq_zero_of_spectralPair2 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    {X Y : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr83C3.SpectralPair2 X Y)
    {y z : ZMod (q ^ b) × ZMod (r ^ c)}
    (hy : y ∈ Y) (hz : z ∈ Y) (hne : y ≠ z) :
    Paqbr83C3.fourier2 X (z - y) = 0 := by
  unfold Paqbr83C3.fourier2
  rw [← h.2.1 y hy z hz hne]
  apply Finset.sum_congr rfl
  intro x _
  rw [char2_sub]

/-- Symmetric shore: differences of `X` points are Fourier
zeros of `Y`. -/
theorem fourier2_sub_eq_zero_of_spectralPair2_symm {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    {X Y : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr83C3.SpectralPair2 X Y)
    {x x' : ZMod (q ^ b) × ZMod (r ^ c)}
    (hx : x ∈ X) (hx' : x' ∈ X) (hne : x ≠ x') :
    Paqbr83C3.fourier2 Y (x' - x) = 0 :=
  fourier2_sub_eq_zero_of_spectralPair2 h.symm hx hx' hne

/-! ## Lemma 1.1 at a pure level: child-count equidistribution -/

/-- Generic pure-level equidistribution (Song–Wang §1.1 mask
form): if the mask of `X` vanishes at the pure frequency
`ℓ^(B-s) * u` (`ℓ` prime, `1 ≤ s ≤ B`, `u` prime to `ℓ`), the
child counts over residues mod `ℓ^s` are constant on the `ℓ`
children of each class mod `ℓ^(s-1)`.  `coord` is the relevant
axis coordinate; counts aggregate over everything else. -/
theorem childCount_eq_of_pureMaskZero {ℓ B s : ℕ} (hℓ : ℓ.Prime)
    (hs : 1 ≤ s) (hsB : s ≤ B) [NeZero (ℓ ^ B)]
    {α : Type*} (X : Finset α) (coord : α → ZMod (ℓ ^ B))
    {u : ℕ} (hu : Nat.Coprime u ℓ)
    (hmask : ∑ x ∈ X,
        ZMod.stdAddChar (coord x * ((ℓ ^ (B - s) * u : ℕ) : ZMod (ℓ ^ B)))
      = 0)
    {r₀ : ℕ} (hr₀ : r₀ < ℓ ^ (s - 1)) {j j' : ℕ}
    (hj : j < ℓ) (hj' : j' < ℓ) :
    (X.filter (fun x => (coord x).val % ℓ ^ s
        = r₀ + j * ℓ ^ (s - 1))).card
      = (X.filter (fun x => (coord x).val % ℓ ^ s
        = r₀ + j' * ℓ ^ (s - 1))).card := by
  classical
  set ζ := ZMod.stdAddChar (1 : ZMod (ℓ ^ B)) with hζdef
  have hζ : IsPrimitiveRoot ζ (ℓ ^ B) := isPrimitiveRoot_stdAddChar_one
  -- η = ζ^(ℓ^(B-s)) is a primitive ℓ^s-th root; η^u too.
  have hη : IsPrimitiveRoot (ζ ^ (ℓ ^ (B - s))) (ℓ ^ s) := by
    apply hζ.pow (pow_pos hℓ.pos B)
    rw [← pow_add, Nat.sub_add_cancel hsB]
  have hηu : IsPrimitiveRoot ((ζ ^ (ℓ ^ (B - s))) ^ u) (ℓ ^ s) :=
    hη.pow_of_coprime u (Nat.Coprime.pow_right s hu)
  set cnt : ℕ → ℕ := fun t =>
    (X.filter (fun x => (coord x).val % ℓ ^ s = t)).card with hcnt
  -- Each mask term is ((ζ^(ℓ^(B-s)))^u)^((coord x).val % ℓ^s).
  have hterm : ∀ x : α,
      ZMod.stdAddChar (coord x * ((ℓ ^ (B - s) * u : ℕ) : ZMod (ℓ ^ B)))
        = ((ζ ^ (ℓ ^ (B - s))) ^ u) ^ ((coord x).val % ℓ ^ s) := by
    intro x
    have harg : coord x * ((ℓ ^ (B - s) * u : ℕ) : ZMod (ℓ ^ B))
        = (((coord x).val * (ℓ ^ (B - s) * u) : ℕ) : ZMod (ℓ ^ B)) := by
      nth_rewrite 1 [← ZMod.natCast_zmod_val (coord x)]
      rw [← Nat.cast_mul]
    rw [harg, stdAddChar_natCast]
    have hexp : (coord x).val * (ℓ ^ (B - s) * u)
        = (ℓ ^ (B - s) * u) * ((coord x).val % ℓ ^ s)
          + ((coord x).val / ℓ ^ s * u) * ℓ ^ B := by
      have h1 : (coord x).val
          = (coord x).val % ℓ ^ s + ℓ ^ s * ((coord x).val / ℓ ^ s) :=
        (Nat.mod_add_div _ _).symm
      have h2 : ℓ ^ s * ℓ ^ (B - s) = ℓ ^ B := by
        rw [← pow_add, Nat.add_sub_cancel' hsB]
      calc (coord x).val * (ℓ ^ (B - s) * u)
          = (ℓ ^ (B - s) * u) * ((coord x).val % ℓ ^ s)
            + (ℓ ^ s * ℓ ^ (B - s)) * u * ((coord x).val / ℓ ^ s) := by
            nth_rewrite 1 [h1]; ring
        _ = (ℓ ^ (B - s) * u) * ((coord x).val % ℓ ^ s)
            + ((coord x).val / ℓ ^ s * u) * ℓ ^ B := by
            rw [h2]; ring
    rw [hexp, pow_add, ← hζdef]
    have hkill : ζ ^ ((coord x).val / ℓ ^ s * u * ℓ ^ B) = 1 := by
      rw [Nat.mul_comm ((coord x).val / ℓ ^ s * u) (ℓ ^ B), pow_mul,
        hζ.pow_eq_one, one_pow]
    rw [hkill, mul_one, ← pow_mul, ← pow_mul]
    congr 1
    ring
  -- Group the mask sum by residue t = (coord x).val % ℓ^s.
  have hgroup : ∑ t ∈ Finset.range (ℓ ^ s), (cnt t : ℂ)
        * ((ζ ^ (ℓ ^ (B - s))) ^ u) ^ t = 0 := by
    rw [← hmask]
    rw [Finset.sum_congr rfl (fun x _ => hterm x)]
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun x => (coord x).val % ℓ ^ s)
      (t := Finset.range (ℓ ^ s))
      (fun x _ => Finset.mem_range.mpr
        (Nat.mod_lt _ (pow_pos hℓ.pos s)))]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.sum_congr rfl (fun x hx => by
        rw [(Finset.mem_filter.mp hx).2]),
      Finset.sum_const, nsmul_eq_mul]
  exact Paqbr83C1.count_eq_of_mask_eq_zero83C1 hℓ hs hηu cnt hgroup
    hr₀ hj hj'

/-- Pure `q`-level Fourier zero ⇒ `q`-child counts of `X`
(first coordinate mod `q^s`, aggregated over second coordinate)
are constant on children of each class mod `q^(s-1)`. -/
theorem childCountQ_eq_of_pureZero {q r b c s : ℕ} (hq : q.Prime)
    (hs : 1 ≤ s) (hsb : s ≤ b) [NeZero (q ^ b)] [NeZero (r ^ c)]
    (X : Finset (ZMod (q ^ b) × ZMod (r ^ c))) {u : ℕ}
    (hu : Nat.Coprime u q)
    (hzero : Paqbr83C3.fourier2 X
        (((q ^ (b - s) * u : ℕ) : ZMod (q ^ b)), 0) = 0)
    {r₀ : ℕ} (hr₀ : r₀ < q ^ (s - 1)) {j j' : ℕ}
    (hj : j < q) (hj' : j' < q) :
    (X.filter (fun x => x.1.val % q ^ s
        = r₀ + j * q ^ (s - 1))).card
      = (X.filter (fun x => x.1.val % q ^ s
        = r₀ + j' * q ^ (s - 1))).card := by
  apply childCount_eq_of_pureMaskZero hq hs hsb X Prod.fst hu _ hr₀ hj hj'
  rw [← hzero]
  unfold Paqbr83C3.fourier2 Paqbr83C3.char2
  apply Finset.sum_congr rfl
  intro x _
  simp

/-- Pure `r`-level Fourier zero ⇒ `r`-child counts of `X`
(second coordinate) equidistributed. -/
theorem childCountR_eq_of_pureZero {q r b c s : ℕ} (hr : r.Prime)
    (hs : 1 ≤ s) (hsc : s ≤ c) [NeZero (q ^ b)] [NeZero (r ^ c)]
    (X : Finset (ZMod (q ^ b) × ZMod (r ^ c))) {u : ℕ}
    (hu : Nat.Coprime u r)
    (hzero : Paqbr83C3.fourier2 X
        (0, ((r ^ (c - s) * u : ℕ) : ZMod (r ^ c))) = 0)
    {r₀ : ℕ} (hr₀ : r₀ < r ^ (s - 1)) {j j' : ℕ}
    (hj : j < r) (hj' : j' < r) :
    (X.filter (fun x => x.2.val % r ^ s
        = r₀ + j * r ^ (s - 1))).card
      = (X.filter (fun x => x.2.val % r ^ s
        = r₀ + j' * r ^ (s - 1))).card := by
  apply childCount_eq_of_pureMaskZero hr hs hsc X Prod.snd hu _ hr₀ hj hj'
  rw [← hzero]
  unfold Paqbr83C3.fourier2 Paqbr83C3.char2
  apply Finset.sum_congr rfl
  intro x _
  simp [mul_comm]

/-- **Pure spectral difference ⇒ equidistribution**: if two
spectrum points differ by a pure `q`-level-`s` frequency
(`s ≥ 1`), the point shore `X` has constant `q`-child counts
over every class mod `q^(s-1)`.  This is the input shape of
Song–Wang §§2–3 (weighted rows / components). -/
theorem childCountQ_eq_of_spectralPair2_pureDiff {q r b c s : ℕ}
    (hq : q.Prime) (hs : 1 ≤ s) (hsb : s ≤ b)
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    {X Y : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr83C3.SpectralPair2 X Y)
    {y z : ZMod (q ^ b) × ZMod (r ^ c)} (hy : y ∈ Y) (hz : z ∈ Y)
    {u : ℕ} (hu : Nat.Coprime u q)
    (hdiff : z - y = (((q ^ (b - s) * u : ℕ) : ZMod (q ^ b)), 0))
    {r₀ : ℕ} (hr₀ : r₀ < q ^ (s - 1)) {j j' : ℕ}
    (hj : j < q) (hj' : j' < q) :
    (X.filter (fun x => x.1.val % q ^ s
        = r₀ + j * q ^ (s - 1))).card
      = (X.filter (fun x => x.1.val % q ^ s
        = r₀ + j' * q ^ (s - 1))).card := by
  have hne : y ≠ z := by
    intro heq
    subst heq
    rw [sub_self] at hdiff
    have h1 : ((q ^ (b - s) * u : ℕ) : ZMod (q ^ b)) = 0 := by
      have := congrArg Prod.fst hdiff.symm
      simpa using this
    have hval := congrArg ZMod.val h1
    simp only [ZMod.val_natCast, ZMod.val_zero] at hval
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hval
    have hcancel : u = q ^ s * k := by
      apply Nat.mul_left_cancel (pow_pos hq.pos (b - s))
      calc q ^ (b - s) * u = q ^ b * k := hk
        _ = q ^ (b - s) * (q ^ s * k) := by
            have hqb : q ^ b = q ^ (b - s) * q ^ s := by
              rw [← pow_add, Nat.sub_add_cancel hsb]
            rw [hqb]; ring
    have hqu : q ∣ u := by
      rw [hcancel]
      exact Dvd.dvd.mul_right (dvd_pow_self q (by omega : s ≠ 0)) k
    exact (Nat.Prime.coprime_iff_not_dvd hq).mp hu.symm hqu
  have hzero := fourier2_sub_eq_zero_of_spectralPair2 h hy hz hne
  rw [hdiff] at hzero
  exact childCountQ_eq_of_pureZero hq hs hsb X hu hzero hr₀ hj hj'


/-! ## Pure zero ⇒ prime divides cardinality -/

/-- Generic: pure-level mask zero (`s ≥ 1`) forces `ℓ ∣ |X|`:
child counts are constant on each block of `ℓ` children. -/
theorem dvd_card_of_pureMaskZero {ℓ B s : ℕ} (hℓ : ℓ.Prime)
    (hs : 1 ≤ s) (hsB : s ≤ B) [NeZero (ℓ ^ B)]
    {α : Type*} [DecidableEq α] (X : Finset α)
    (coord : α → ZMod (ℓ ^ B)) {u : ℕ} (hu : Nat.Coprime u ℓ)
    (hmask : ∑ x ∈ X,
        ZMod.stdAddChar (coord x * ((ℓ ^ (B - s) * u : ℕ) : ZMod (ℓ ^ B)))
      = 0) :
    ℓ ∣ X.card := by
  classical
  set cnt : ℕ → ℕ := fun t =>
    (X.filter (fun x => (coord x).val % ℓ ^ s = t)).card with hcnt
  have hcard : X.card = ∑ t ∈ Finset.range (ℓ ^ s), cnt t := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun x => (coord x).val % ℓ ^ s)
      (t := Finset.range (ℓ ^ s))
      (fun x _ => Finset.mem_coe.mpr (Finset.mem_range.mpr
        (Nat.mod_lt _ (pow_pos hℓ.pos s))))]
  have hsplit : ∑ t ∈ Finset.range (ℓ ^ s), cnt t
      = ∑ r₀ ∈ Finset.range (ℓ ^ (s - 1)),
          ∑ j ∈ Finset.range ℓ, cnt (r₀ + j * ℓ ^ (s - 1)) := by
    set M := ℓ ^ (s - 1) with hMdef
    have hMpos : 0 < M := pow_pos hℓ.pos _
    have hpow : ℓ ^ s = M * ℓ := by
      rw [hMdef, ← pow_succ, Nat.sub_add_cancel hs]
    rw [hpow, ← Finset.sum_product']
    apply Finset.sum_nbij' (fun t => (t % M, t / M))
      (fun p => p.1 + p.2 * M)
    · intro t ht
      rw [Finset.mem_range] at ht
      simp only [Finset.mem_product, Finset.mem_range]
      refine ⟨Nat.mod_lt t hMpos, ?_⟩
      rw [Nat.div_lt_iff_lt_mul hMpos, Nat.mul_comm]
      exact ht
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      rw [Finset.mem_range]
      calc p.1 + p.2 * M < M + (ℓ - 1) * M := by
            have h1 : p.2 * M ≤ (ℓ - 1) * M :=
              Nat.mul_le_mul_right M (by omega)
            omega
        _ = M * ℓ := by
            have h1 : M + (ℓ - 1) * M = (1 + (ℓ - 1)) * M := by ring
            rw [h1, Nat.add_sub_cancel' hℓ.pos, Nat.mul_comm]
    · intro t _
      show t % M + t / M * M = t
      rw [Nat.mul_comm]
      exact Nat.mod_add_div t M
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      have hmod : (p.1 + p.2 * M) % M = p.1 := by
        rw [Nat.mul_comm _ M, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hp.1]
      have hdiv : (p.1 + p.2 * M) / M = p.2 := by
        rw [Nat.mul_comm _ M, Nat.add_mul_div_left _ _ hMpos,
          Nat.div_eq_of_lt hp.1, zero_add]
      exact Prod.ext hmod hdiv
    · intro t _
      show cnt t = cnt (t % M + t / M * M)
      rw [show t % M + t / M * M = t by
        rw [Nat.mul_comm]; exact Nat.mod_add_div t M]
  rw [hcard, hsplit]
  refine ⟨∑ r₀ ∈ Finset.range (ℓ ^ (s - 1)), cnt r₀, ?_⟩
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r₀ hr₀
  rw [Finset.mem_range] at hr₀
  have hconst : ∀ j ∈ Finset.range ℓ,
      cnt (r₀ + j * ℓ ^ (s - 1)) = cnt r₀ := by
    intro j hj
    rw [Finset.mem_range] at hj
    have h := childCount_eq_of_pureMaskZero hℓ hs hsB X coord hu hmask
      hr₀ hj hℓ.pos
    simpa using h
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  simp

/-- Pure `q`-level zero ⇒ `q ∣ |X|`. -/
theorem dvd_card_of_pureZeroQ {q r b c s : ℕ} (hq : q.Prime)
    (hs : 1 ≤ s) (hsb : s ≤ b) [NeZero (q ^ b)] [NeZero (r ^ c)]
    (X : Finset (ZMod (q ^ b) × ZMod (r ^ c))) {u : ℕ}
    (hu : Nat.Coprime u q)
    (hzero : Paqbr83C3.fourier2 X
        (((q ^ (b - s) * u : ℕ) : ZMod (q ^ b)), 0) = 0) :
    q ∣ X.card := by
  apply dvd_card_of_pureMaskZero hq hs hsb X Prod.fst hu
  rw [← hzero]
  unfold Paqbr83C3.fourier2 Paqbr83C3.char2
  apply Finset.sum_congr rfl
  intro x _
  simp

/-- Pure `r`-level zero ⇒ `r ∣ |X|`. -/
theorem dvd_card_of_pureZeroR {q r b c s : ℕ} (hr : r.Prime)
    (hs : 1 ≤ s) (hsc : s ≤ c) [NeZero (q ^ b)] [NeZero (r ^ c)]
    (X : Finset (ZMod (q ^ b) × ZMod (r ^ c))) {u : ℕ}
    (hu : Nat.Coprime u r)
    (hzero : Paqbr83C3.fourier2 X
        (0, ((r ^ (c - s) * u : ℕ) : ZMod (r ^ c))) = 0) :
    r ∣ X.card := by
  apply dvd_card_of_pureMaskZero hr hs hsc X Prod.snd hu
  rw [← hzero]
  unfold Paqbr83C3.fourier2 Paqbr83C3.char2
  apply Finset.sum_congr rfl
  intro x _
  simp [mul_comm]

/-! ## P2 rank bound with the actual spectral hypothesis -/

theorem stdAddChar_zsmul {N : ℕ} [NeZero N] (k : ℤ) (a : ZMod N) :
    ZMod.stdAddChar (k • a) = (ZMod.stdAddChar a) ^ k := by
  rcases k with n | n
  · simpa [nsmul_eq_mul] using
      Paqbr83C1.addChar_nsmul83C1 ZMod.stdAddChar a n
  · rw [negSucc_zsmul, AddChar.map_neg_eq_inv,
      Paqbr83C1.addChar_nsmul83C1]
    simp [zpow_negSucc]

/-- **Rank bound from the literal spectral pair** (Batch82 P2
full rank via Batch83C1 `card_le_support83C1`, orthogonality
from `SpectralPair2`): `|Y| ≤ q^b * r^c`.  The moment
orthogonality hypothesis of the rank theorem is discharged by
(1.1) above, with `μ` the indicator of `X` and `E` the literal
residue pairs of `Y`. -/
theorem card_le_of_spectralPair2_rank {q r b c : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    {X Y : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr83C3.SpectralPair2 X Y) (hX : X.Nonempty) :
    Y.card ≤ q ^ b * r ^ c := by
  classical
  set μ : ℕ → ℕ → ℕ := fun x y =>
    if x < q ^ b ∧ y < r ^ c
        ∧ ((x : ZMod (q ^ b)), (y : ZMod (r ^ c))) ∈ X
      then 1 else 0 with hμdef
  set E : Finset (ℕ × ℕ) :=
    Y.image (fun y => (y.1.val, y.2.val)) with hEdef
  have hEcard : E.card = Y.card := by
    rw [hEdef, Finset.card_image_of_injOn]
    intro y _ z _ hyz
    have h1 : y.1.val = z.1.val := congrArg Prod.fst hyz
    have h2 : y.2.val = z.2.val := congrArg Prod.snd hyz
    apply Prod.ext
    · rw [← ZMod.natCast_zmod_val y.1, ← ZMod.natCast_zmod_val z.1, h1]
    · rw [← ZMod.natCast_zmod_val y.2, ← ZMod.natCast_zmod_val z.2, h2]
  rw [← hEcard]
  apply Paqbr83C1.card_le_support83C1 hq hr hqr b c μ _ _ E _
    isPrimitiveRoot_stdAddChar_one isPrimitiveRoot_stdAddChar_one _
    (K := ℂ) isPrimitiveRoot_stdAddChar_one
    isPrimitiveRoot_stdAddChar_one
  · intro x y hxy
    rw [hμdef]
    simp only []
    split_ifs with hmem
    · exfalso
      rcases hxy with hx | hy
      · exact absurd hmem.1 (not_lt.mpr hx)
      · exact absurd hmem.2.1 (not_lt.mpr hy)
    · rfl
  · obtain ⟨w, hw⟩ := hX
    refine ⟨w.1.val, w.2.val, ZMod.val_lt _, ZMod.val_lt _, ?_⟩
    rw [hμdef]
    simp only []
    split_ifs with hmem
    · exact one_ne_zero
    · exfalso
      apply hmem
      refine ⟨ZMod.val_lt _, ZMod.val_lt _, ?_⟩
      rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Prod.mk.eta]
  · intro p hp
    rw [hEdef, Finset.mem_image] at hp
    obtain ⟨y, _, rfl⟩ := hp
    exact ⟨ZMod.val_lt _, ZMod.val_lt _⟩
  · intro p hp p' hp' hpp'
    rw [hEdef, Finset.mem_image] at hp hp'
    obtain ⟨z, hz, rfl⟩ := hp
    obtain ⟨y, hy, rfl⟩ := hp'
    have hne : y ≠ z := by
      intro heq
      apply hpp'
      rw [heq]
    have hzero := fourier2_sub_eq_zero_of_spectralPair2 h hy hz hne
    -- moment = fourier2 X (z - y), termwise after grouping by X.
    have hterm : ∀ w : ZMod (q ^ b) × ZMod (r ^ c),
        ZMod.stdAddChar (w.1 * (z.1 - y.1))
            * ZMod.stdAddChar (w.2 * (z.2 - y.2))
          = (ZMod.stdAddChar (1 : ZMod (q ^ b)))
              ^ (((z.1.val : ℤ) - y.1.val) * w.1.val)
            * (ZMod.stdAddChar (1 : ZMod (r ^ c)))
              ^ (((z.2.val : ℤ) - y.2.val) * w.2.val) := by
      intro w
      have h1 : w.1 * (z.1 - y.1)
          = (((z.1.val : ℤ) - y.1.val) * w.1.val)
            • (1 : ZMod (q ^ b)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val w.1,
          ← ZMod.natCast_zmod_val z.1, ← ZMod.natCast_zmod_val y.1]
        simp only [zsmul_eq_mul, mul_one]
        push_cast
        ring
      have h2 : w.2 * (z.2 - y.2)
          = (((z.2.val : ℤ) - y.2.val) * w.2.val)
            • (1 : ZMod (r ^ c)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val w.2,
          ← ZMod.natCast_zmod_val z.2, ← ZMod.natCast_zmod_val y.2]
        simp only [zsmul_eq_mul, mul_one]
        push_cast
        ring
      rw [h1, h2, stdAddChar_zsmul, stdAddChar_zsmul]
    unfold Paqbr82B2.moment2diff
    rw [← hzero]
    unfold Paqbr83C3.fourier2 Paqbr83C3.char2
    have hf : (z - y).1 = z.1 - y.1 := rfl
    have hs2 : (z - y).2 = z.2 - y.2 := rfl

    -- LHS: indicator-weighted range sum = sum over X of residues.
    have hLHS : (∑ x ∈ Finset.range (q ^ b), ∑ y' ∈ Finset.range (r ^ c),
          (μ x y' : ℂ)
            * (ZMod.stdAddChar (1 : ZMod (q ^ b)))
                ^ (((z.1.val : ℤ) - y.1.val) * x)
            * (ZMod.stdAddChar (1 : ZMod (r ^ c)))
                ^ (((z.2.val : ℤ) - y.2.val) * y'))
        = ∑ w ∈ X, (ZMod.stdAddChar (1 : ZMod (q ^ b)))
              ^ (((z.1.val : ℤ) - y.1.val) * w.1.val)
            * (ZMod.stdAddChar (1 : ZMod (r ^ c)))
              ^ (((z.2.val : ℤ) - y.2.val) * w.2.val) := by
      rw [Finset.sum_congr rfl (g := fun x : ℕ =>
        ∑ y' ∈ Finset.range (r ^ c),
          if ((x : ZMod (q ^ b)), (y' : ZMod (r ^ c))) ∈ X
            then (ZMod.stdAddChar (1 : ZMod (q ^ b)))
                  ^ (((z.1.val : ℤ) - y.1.val) * x)
                * (ZMod.stdAddChar (1 : ZMod (r ^ c)))
                  ^ (((z.2.val : ℤ) - y.2.val) * y')
            else 0)
        (fun x hx => Finset.sum_congr rfl (fun y' hy' => by
          rw [Finset.mem_range] at hx hy'
          rw [hμdef]
          simp only []
          split_ifs with h1 h2 <;> simp_all))]
      rw [← Finset.sum_product', ← Finset.sum_filter]
      apply Finset.sum_nbij'
        (fun p => ((p.1 : ZMod (q ^ b)), (p.2 : ZMod (r ^ c))))
        (fun w => (w.1.val, w.2.val))
      · intro p hp
        exact (Finset.mem_filter.mp hp).2
      · intro w hw
        rw [Finset.mem_filter]
        constructor
        · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
          exact ⟨ZMod.val_lt _, ZMod.val_lt _⟩
        · rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Prod.mk.eta]
      · intro p hp
        have hp' := (Finset.mem_filter.mp hp).1
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp'
        apply Prod.ext <;> simp [ZMod.val_natCast,
          Nat.mod_eq_of_lt hp'.1, Nat.mod_eq_of_lt hp'.2]
      · intro w _
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Prod.mk.eta]
      · intro p hp
        have hp' := (Finset.mem_filter.mp hp).1
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp'
        simp [ZMod.val_natCast, Nat.mod_eq_of_lt hp'.1,
          Nat.mod_eq_of_lt hp'.2]
    refine hLHS.trans ?_
    apply Finset.sum_congr rfl
    intro w _
    rw [hf, hs2]
    exact (hterm w).symm



/-! ## Tiling cardinal arithmetic and the conditional endpoint -/

/-- A tiling complement determines the cardinal equation
`|X| * |D| = q^b * r^c` (unique representation is a bijection
`X × D ≃ H`). -/
theorem card_mul_card_of_tilesWith {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    {X D : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr82D2.TilesWith X D) :
    X.card * D.card = q ^ b * r ^ c := by
  classical
  have hbij : Function.Bijective
      (fun a : X × D => a.1.val + a.2.val) := by
    constructor
    · intro a a' haa'
      obtain ⟨u, -, huniq⟩ := h (a.1.val + a.2.val)
      have e1 : a = u := huniq a rfl
      have e2 : a' = u := huniq a' haa'.symm
      rw [e1, e2]
    · intro z
      obtain ⟨u, hu, -⟩ := h z
      exact ⟨u, hu⟩
  have hcard := Fintype.card_congr
    (Equiv.ofBijective _ hbij)
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
    Fintype.card_prod, ZMod.card, ZMod.card] at hcard
  exact hcard

/-- Hence a tiling shore's cardinality divides `|H|`. -/
theorem card_dvd_of_tilesWith {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    {X D : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr82D2.TilesWith X D) :
    X.card ∣ q ^ b * r ^ c :=
  ⟨D.card, (card_mul_card_of_tilesWith h).symm⟩

/-- **Conditional endpoint consumer.**  Under the exact
outstanding Song–Wang lemma (explicit hypothesis `hSongWang`,
stated in the file header; not proved here and not packaged as
a definition), a literal spectral pair in `H = C_{q^b} × C_{r^c}`
has both cardinalities dividing `|H|`, and the hypothesis
specialises to exactly the `hTwoPrimary` shape consumed by
`Paqbr83C3.p6_forward_of_fixed_mate`. -/
theorem card_dvd_of_spectralPair2_of_songWang
    (hSongWang : ∀ (q r b c : ℕ) [NeZero (q ^ b)] [NeZero (r ^ c)],
      q.Prime → r.Prime → q ≠ r →
      ∀ X Y : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
        Paqbr83C3.SpectralPair2 X Y →
        (∃ D, Paqbr82D2.TilesWith X D)
          ∧ ∃ D, Paqbr82D2.TilesWith Y D)
    {q r b c : ℕ} [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {X Y : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr83C3.SpectralPair2 X Y) :
    X.card ∣ q ^ b * r ^ c ∧ Y.card ∣ q ^ b * r ^ c := by
  obtain ⟨⟨D, hD⟩, ⟨D', hD'⟩⟩ := hSongWang q r b c hq hr hqr X Y h
  exact ⟨card_dvd_of_tilesWith hD, card_dvd_of_tilesWith hD'⟩

/-- The `hTwoPrimary` hypothesis shape of
`Paqbr83C3.p6_forward_of_fixed_mate`, from the same explicit
outstanding lemma. -/
theorem hTwoPrimary_of_songWang
    (hSongWang : ∀ (q r b c : ℕ) [NeZero (q ^ b)] [NeZero (r ^ c)],
      q.Prime → r.Prime → q ≠ r →
      ∀ X Y : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
        Paqbr83C3.SpectralPair2 X Y →
        (∃ D, Paqbr82D2.TilesWith X D)
          ∧ ∃ D, Paqbr82D2.TilesWith Y D)
    {q r b c : ℕ} [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) :
    ∀ A B : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      Paqbr83C3.SpectralPair2 A B →
      (∃ D, Paqbr82D2.TilesWith A D)
        ∧ ∃ D, Paqbr82D2.TilesWith B D :=
  fun A B hAB => hSongWang q r b c hq hr hqr A B hAB

/-! ## Regression -/

/-- Regression, truly calling the main steps:
(1) pure level-1 zero of `{(0,0), (1,0)} ⊆ C_4 × C_3` at
`ξ = (2, 0)` gives equal child counts `1 = 1` and `2 ∣ 2`;
(2) the singleton spectral pair in `C_2 × C_3` satisfies the
rank bound `1 ≤ 2 * 3`. -/
theorem regression84C1 :
    (({(0, 0), (1, 0)} : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))).filter
        (fun x => x.1.val % 2 ^ 1 = 0 + 0 * 2 ^ (1 - 1))).card
      = (({(0, 0), (1, 0)} : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))).filter
        (fun x => x.1.val % 2 ^ 1 = 0 + 1 * 2 ^ (1 - 1))).card
    ∧ 2 ∣ ({(0, 0), (1, 0)} :
        Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))).card
    ∧ ({(0, 0)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))).card
        ≤ 2 ^ 1 * 3 ^ 1 := by
  have hzero : Paqbr83C3.fourier2
      ({(0, 0), (1, 0)} : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1)))
      (((2 ^ (2 - 1) * 1 : ℕ) : ZMod (2 ^ 2)), 0) = 0 := by
    unfold Paqbr83C3.fourier2 Paqbr83C3.char2
    rw [Finset.sum_pair (by decide : ((0, 0) :
      ZMod (2 ^ 2) × ZMod (3 ^ 1)) ≠ (1, 0))]
    have hζ : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod (2 ^ 2)))
        (2 ^ 2) := isPrimitiveRoot_stdAddChar_one
    have hsq : (ZMod.stdAddChar (1 : ZMod (2 ^ 2))) ^ 2 = -1 := by
      have h1 : ((ZMod.stdAddChar (1 : ZMod (2 ^ 2))) ^ 2) ^ 2 = 1 := by
        rw [← pow_mul]
        exact hζ.pow_eq_one
      rcases sq_eq_one_iff.mp h1 with h | h
      · exfalso
        have hdvd := hζ.dvd_of_pow_eq_one 2 h
        norm_num at hdvd
      · exact h
    have h2 : ZMod.stdAddChar (2 : ZMod (2 ^ 2)) = -1 := by
      rw [show (2 : ZMod (2 ^ 2)) = ((2 : ℕ) : ZMod (2 ^ 2)) by
        norm_num, stdAddChar_natCast]
      exact hsq
    norm_num [h2]
  refine ⟨childCountQ_eq_of_pureZero (q := 2) (r := 3) (b := 2)
      (c := 1) (s := 1) Nat.prime_two (by norm_num) (by norm_num)
      _ (by norm_num) hzero (by norm_num) (by norm_num) (by norm_num),
    dvd_card_of_pureZeroQ (q := 2) (r := 3) (b := 2) (c := 1)
      (s := 1) Nat.prime_two (by norm_num) (by norm_num)
      _ (by norm_num) hzero, ?_⟩
  have hspec : Paqbr83C3.SpectralPair2
      ({(0, 0)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1)))
      ({(0, 0)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))) := by
    refine ⟨rfl, ?_, ?_⟩ <;> intro y hy z hz hyz <;>
      simp_all
  exact card_le_of_spectralPair2_rank Nat.prime_two (by norm_num)
    (by norm_num) hspec (by simp)

#check @fourier2_sub_eq_zero_of_spectralPair2
#check @childCountQ_eq_of_pureZero
#check @childCountQ_eq_of_spectralPair2_pureDiff
#check @dvd_card_of_pureZeroQ
#check @card_le_of_spectralPair2_rank
#check @card_dvd_of_spectralPair2_of_songWang
#check @hTwoPrimary_of_songWang
#check @regression84C1

#print axioms fourier2_sub_eq_zero_of_spectralPair2
#print axioms childCount_eq_of_pureMaskZero
#print axioms childCountQ_eq_of_spectralPair2_pureDiff
#print axioms dvd_card_of_pureMaskZero
#print axioms card_le_of_spectralPair2_rank
#print axioms card_mul_card_of_tilesWith
#print axioms card_dvd_of_spectralPair2_of_songWang
#print axioms regression84C1

end Paqbr84C1
