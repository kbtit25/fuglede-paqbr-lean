module

public import Mathlib
public import PaqBRC.PaqbrBatch84C3
public import PaqBRC.PaqbrBatch85D3

@[expose] public section

namespace Paqbr86B1

open Finset

/-!
# Batch86 B1: `hMixed` — Coven–Meyerowitz original structural lemma

Paper: `coordination/papers/paqbr/PAQBR-main.md` §0 / ref. [1]
E. Coven and A. Meyerowitz, *Tiling the integers with translates
of one finite set*, J. Algebra 212 (1999), 161–174 (Theorem B2:
(T2) necessity when `#A` has at most two prime factors), and §5
(common complements of genuine horizontal mates, P4).

## Where the difficulty actually is (audit of 85D1 residual)

PAQBR-main §5 steps 1–5 are proved for a set `A` **already known
to satisfy CM (T1)+(T2)**: the selected-digit structure there
(digit-box complement, first-difference OR, selected-tuple
enumeration, the subset `E` cut out by fixed selected lower
words) is derived from CM.  Batch85 D1 isolated exactly that
structure as the hypothesis of
`mixed_nonzero_of_selectedStructure85D1` for the complement shore
`D` of a general tile.  But for a general tile, `D` being CM is
the conclusion being sought, so that hypothesis cannot be
supplied from §5 without circularity: §5 is the common-complement
argument (P4), not the tiling⇒CM argument.  The selected-digit
structure must not be preassumed from CM.

The original Coven–Meyerowitz proof of Theorem B2 does not go
through §5-style selected digits.  It is an induction on the
period whose one genuinely difficult structural input is
**Sands' subgroup lemma** ([1] Lemma 2.4, proved there in §3 via
Lemma 3.2 and Tijdeman's dilation theorem Lemma 2.2): in a
tiling of period `n` with one or two prime factors, normalized
by `0 ∈ A ∩ C`, some prime factor `p` of `n` has `A ⊆ pZ` or
`C ⊆ pZ`.  Given that, Lemma 2.5 slices the other shore by
residues mod `p`; every slice tiles with the divided complement
in period `n/p`, the selected levels shift by one on the `p`
axis and are unchanged on the other axis, and (T2) for the
slices implies (T2) for `A` ([1] Lemma 2.5(5), proof of
Theorem B2).

## What is proved here

* The finite two-primary form of Lemma 2.5 slicing in the
  `ZMod (q^b) × ZMod (r^c)` interface: digit-shift slice/divide
  sets, slice tiling (`tilesWith_sliceQ86B1`), the Fourier slice
  decomposition, and the selected-level relations for slices and
  divided sets — all unconditional, no CM assumed.
* **The implication chain** `hMixed_of_sands86B1`: Sands'
  subgroup statement at every exponent pair (stated verbatim as
  an explicit hypothesis, no new supply `Prop`) implies the
  exact `hMixed` shape of 84C3/85D3 at every exponent pair, by
  strong induction on `b + c` (the `r`-axis cases by coordinate
  swap).  Composed with 85D3 `tileCM_iff_mixed85D3` this gives
  the `hTileCM` endpoint from Sands alone
  (`tileCM_of_sands86B1`).
* True subcases of `hMixed` unconditionally: both exponents
  `≤ 1` (`hMixed_of_exp_le_one86B1`, includes the binary case
  `q = 2`), a singleton complement shore, and empty selected
  profiles on the complement (which force a singleton by T1).
* Regression: binary `q = 2, r = 3`, `b = c = 1` tiling through
  the small-exponent theorem; a noncontiguous-mark digit-box
  tiling (`selQ = {2}` in `b = 3`, `selR = {2}` in `c = 2`,
  marks not initial segments) through the slice machinery.

## Residual (exact minimal statement, not a restatement of hMixed)

`hMixed` is **not** proved unconditionally at full scope.  The
single remaining input is Sands' lemma in finite form: for
every pair of distinct primes `q r`, all `b c`, every tiling
`A ⊕ D = ZMod (q^b) × ZMod (r^c)` with `0 ∈ A`, `0 ∈ D`,

  `(∀ a ∈ A, a.1.val % q = 0) ∨ (∀ a ∈ A, a.2.val % r = 0) ∨
   (∀ d ∈ D, d.1.val % q = 0) ∨ (∀ d ∈ D, d.2.val % r = 0)`

i.e. one shore lies in `qG` or in `rG` (`qG` = elements whose
`q`-coordinate has lowest digit `0`, since `q` is a unit on the
`r` axis).  This is a difference-set/subgroup statement with no
Fourier or selected-level content; in [1] it is Lemma 2.4, whose
proof (§3) is: Tijdeman dilation (Lemma 2.2: `u` coprime to
`#A` implies `uA ⊕ C` still tiles, via the Frobenius polynomial
argument Lemma 3.1) ⇒ difference-set dichotomy (Lemma 3.2: no
`A−A` element coprime to `#D`, or no `D−D` element coprime to
`#A`) ⇒ subgroup containment.  Formalizing that dilation step
is the next batch's work; everything downstream of Sands
(slicing, level shift, induction, assembly to `hTileCM`) is
proved here.
-/

/-! ## Portable character / order lemmas -/

theorem stdAddChar_ne_zero86B1 {n : ℕ} [NeZero n] (ξ : ZMod n) :
    ZMod.stdAddChar ξ ≠ 0 := by
  intro h0
  have hpow : (ZMod.stdAddChar ξ) ^ addOrderOf ξ = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, addOrderOf_nsmul_eq_zero,
      AddChar.map_zero_eq_one]
  rw [h0] at hpow
  have hpos : 0 < addOrderOf ξ := Nat.pos_of_dvd_of_pos (addOrderOf_dvd_card (x := ξ)) (by rw [ZMod.card]; exact Nat.pos_of_ne_zero (NeZero.ne n))
  rw [zero_pow (Nat.pos_iff_ne_zero.mp hpos)] at hpow
  exact one_ne_zero hpow.symm

theorem char2_ne_zero86B1 {m n : ℕ} [NeZero m] [NeZero n]
    (x ξ : ZMod m × ZMod n) : Paqbr83C3.char2 x ξ ≠ 0 := by
  rw [Paqbr83C3.char2]
  exact mul_ne_zero (stdAddChar_ne_zero86B1 _) (stdAddChar_ne_zero86B1 _)

/-- Multiplication by a unit preserves additive order. -/
theorem addOrderOf_unit_mul86B1 {n : ℕ} [NeZero n] {u : ZMod n}
    (hu : IsUnit u) (ξ : ZMod n) :
    addOrderOf (u * ξ) = addOrderOf ξ := by
  obtain ⟨v, hv⟩ := hu
  have hnsmul : ∀ (w : ZMod n) (k : ℕ), k • (w * ξ) = w * (k • ξ) := by
    intro w k
    rw [nsmul_eq_mul, nsmul_eq_mul]; ring
  apply le_antisymm
  · apply addOrderOf_le_of_nsmul_eq_zero (Nat.pos_of_dvd_of_pos (addOrderOf_dvd_card (x := ξ)) (by rw [ZMod.card]; exact Nat.pos_of_ne_zero (NeZero.ne n)))
    rw [hnsmul, addOrderOf_nsmul_eq_zero, mul_zero]
  · apply addOrderOf_le_of_nsmul_eq_zero (Nat.pos_of_dvd_of_pos (addOrderOf_dvd_card (x := u * ξ)) (by rw [ZMod.card]; exact Nat.pos_of_ne_zero (NeZero.ne n)))
    have h1 : addOrderOf (u * ξ) • ξ = 0 := by
      have h2 := addOrderOf_nsmul_eq_zero (u * ξ)
      rw [hnsmul] at h2
      have h3 : ((v⁻¹ : (ZMod n)ˣ) : ZMod n)
            * (u * (addOrderOf (u * ξ) • ξ)) = 0 := by
        rw [h2, mul_zero]
      have h4 : ((v⁻¹ : (ZMod n)ˣ) : ZMod n) * u = 1 := by
        rw [← hv]; exact Units.inv_mul v
      calc addOrderOf (u * ξ) • ξ
          = (((v⁻¹ : (ZMod n)ˣ) : ZMod n) * u)
              * (addOrderOf (u * ξ) • ξ) := by
            rw [h4, one_mul]
        _ = ((v⁻¹ : (ZMod n)ˣ) : ZMod n)
              * (u * (addOrderOf (u * ξ) • ξ)) := by ring
        _ = 0 := h3
    exact h1

/-! ## Translation invariance (normalization `0 ∈ A ∩ D`) -/

theorem tilesWith_translate86B1 {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A D : Finset G} (h : Paqbr82D2.TilesWith A D) (s t : G) :
    Paqbr82D2.TilesWith (A.image (· + s)) (D.image (· + t)) := by
  intro z
  obtain ⟨⟨⟨a, ha⟩, ⟨d, hd⟩⟩, hsum, huniq⟩ := h (z - (s + t))
  refine ⟨⟨⟨a + s, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩,
    ⟨d + t, Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩⟩, ?_, ?_⟩
  · simp only
    have hsum' : a + d = z - (s + t) := hsum
    calc a + s + (d + t) = (a + d) + (s + t) := by abel
      _ = z := by rw [hsum']; exact sub_add_cancel z (s + t)
  · rintro ⟨⟨a', ha'⟩, ⟨d', hd'⟩⟩ hsum'
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨d₀, hd₀, rfl⟩ := Finset.mem_image.mp hd'
    have hpair : (⟨a₀, ha₀⟩ : A) = ⟨a, ha⟩ ∧ (⟨d₀, hd₀⟩ : D) = ⟨d, hd⟩ := by
      have h2 := huniq ⟨⟨a₀, ha₀⟩, ⟨d₀, hd₀⟩⟩ (by
        simp only at hsum' ⊢
        have h3 : a₀ + s + (d₀ + t) = (a₀ + d₀) + (s + t) := by abel
        rw [h3] at hsum'
        exact eq_sub_of_add_eq hsum')
      exact Prod.mk.injEq .. |>.mp h2
    obtain ⟨hA, hD⟩ := hpair
    have haa : a₀ = a := congrArg Subtype.val hA
    have hdd : d₀ = d := congrArg Subtype.val hD
    subst haa; subst hdd
    rfl

theorem fourier2_translate86B1 {m n : ℕ} [NeZero m] [NeZero n]
    (A : Finset (ZMod m × ZMod n)) (t ξ : ZMod m × ZMod n) :
    Paqbr83C3.fourier2 (A.image (· + t)) ξ
      = Paqbr83C3.char2 t ξ * Paqbr83C3.fourier2 A ξ := by
  rw [Paqbr83C3.fourier2, Paqbr83C3.fourier2,
    Finset.sum_image (fun a _ b _ hab => add_right_cancel hab),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Paqbr84C3.char2_add_left]
  ring

theorem selQ_translate86B1 {q r b c : ℕ} [NeZero (q ^ b)] [NeZero (r ^ c)]
    (A : Finset (ZMod (q ^ b) × ZMod (r ^ c)))
    (t : ZMod (q ^ b) × ZMod (r ^ c)) :
    Paqbr84C3.selQ (A.image (· + t)) = Paqbr84C3.selQ A := by
  ext i
  rw [Paqbr84C3.mem_selQ, Paqbr84C3.mem_selQ]
  constructor
  · rintro ⟨hi1, hib, hpure⟩
    refine ⟨hi1, hib, fun ξ hξ2 hord => ?_⟩
    have h0 := hpure ξ hξ2 hord
    rw [fourier2_translate86B1] at h0
    exact (mul_eq_zero.mp h0).resolve_left (char2_ne_zero86B1 t ξ)
  · rintro ⟨hi1, hib, hpure⟩
    refine ⟨hi1, hib, fun ξ hξ2 hord => ?_⟩
    rw [fourier2_translate86B1, hpure ξ hξ2 hord, mul_zero]

theorem selR_translate86B1 {q r b c : ℕ} [NeZero (q ^ b)] [NeZero (r ^ c)]
    (A : Finset (ZMod (q ^ b) × ZMod (r ^ c)))
    (t : ZMod (q ^ b) × ZMod (r ^ c)) :
    Paqbr84C3.selR (A.image (· + t)) = Paqbr84C3.selR A := by
  ext j
  rw [Paqbr84C3.mem_selR, Paqbr84C3.mem_selR]
  constructor
  · rintro ⟨hj1, hjc, hpure⟩
    refine ⟨hj1, hjc, fun ξ hξ1 hord => ?_⟩
    have h0 := hpure ξ hξ1 hord
    rw [fourier2_translate86B1] at h0
    exact (mul_eq_zero.mp h0).resolve_left (char2_ne_zero86B1 t ξ)
  · rintro ⟨hj1, hjc, hpure⟩
    refine ⟨hj1, hjc, fun ξ hξ1 hord => ?_⟩
    rw [fourier2_translate86B1, hpure ξ hξ1 hord, mul_zero]

/-! ## Lemma 2.5 slicing: digit shift on the `q` axis

`divQ86B1 x` drops the lowest base-`q` digit of `x`.  For a shore
`D ⊆ qG` (every `q`-coordinate divisible by `q`), `divQSet86B1 D u`
is `D/q` in `ZMod (q^(b-1)) × ZMod (r^c)`: digit shift on the `q`
axis and multiplication by `u = q⁻¹` on the `r` axis (integer
division by `q` in CRT coordinates).  `sliceQ86B1 A i u` is the
slice `Ā_i` of [1] Lemma 2.5: points of `A` with lowest `q` digit
`i`, divided by `q` after subtracting `i`. -/

def divQ86B1 {q b : ℕ} (x : ZMod (q ^ b)) : ZMod (q ^ (b - 1)) :=
  ((x.val / q : ℕ) : ZMod (q ^ (b - 1)))

def sliceQ86B1 {q r b c : ℕ} (A : Finset (ZMod (q ^ b) × ZMod (r ^ c)))
    (i : ℕ) (u : ZMod (r ^ c)) :
    Finset (ZMod (q ^ (b - 1)) × ZMod (r ^ c)) :=
  (A.filter (fun a => a.1.val % q = i)).image
    (fun a => (divQ86B1 a.1, u * (a.2 - (i : ZMod (r ^ c)))))

def divQSet86B1 {q r b c : ℕ} (D : Finset (ZMod (q ^ b) × ZMod (r ^ c)))
    (u : ZMod (r ^ c)) : Finset (ZMod (q ^ (b - 1)) × ZMod (r ^ c)) :=
  D.image (fun d => (divQ86B1 d.1, u * d.2))

theorem val_divQ86B1 {q b : ℕ} [NeZero (q ^ b)] (hq : 0 < q) (hb : 1 ≤ b)
    (x : ZMod (q ^ b)) : (divQ86B1 x).val = x.val / q := by
  rw [divQ86B1, ZMod.val_natCast_of_lt]
  rw [Nat.div_lt_iff_lt_mul hq]
  calc x.val < q ^ b := ZMod.val_lt x
    _ = q ^ (b - 1) * q := by
        rw [mul_comm, ← pow_succ', Nat.sub_add_cancel hb]

/-- Digit decomposition: `x = (lowest digit) + q * (shifted value)`. -/
theorem eq_mod_add_mul_divQ86B1 {q b : ℕ} [NeZero (q ^ b)]
    (hq : 0 < q) (hbexp : 1 ≤ b) (x : ZMod (q ^ b)) :
    x = ((x.val % q : ℕ) : ZMod (q ^ b))
      + (q : ZMod (q ^ b)) * (((divQ86B1 x).val : ℕ) : ZMod (q ^ b)) := by
  rw [val_divQ86B1 hq hbexp, ← Nat.cast_mul, ← Nat.cast_add,
    Nat.mod_add_div, ZMod.natCast_val, ZMod.cast_id]

theorem sliceQ_injOn86B1 {q r b c : ℕ} [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : 0 < q) (hbexp : 1 ≤ b)
    {A : Finset (ZMod (q ^ b) × ZMod (r ^ c))} {i : ℕ} {u : ZMod (r ^ c)}
    (hu : (q : ZMod (r ^ c)) * u = 1) :
    Set.InjOn (fun a : ZMod (q ^ b) × ZMod (r ^ c) =>
        (divQ86B1 a.1, u * (a.2 - (i : ZMod (r ^ c)))))
      (A.filter (fun a => a.1.val % q = i)) := by
  intro a ha b hb hab
  rw [Finset.coe_filter] at ha hb
  obtain ⟨-, hai⟩ := ha
  obtain ⟨-, hbi⟩ := hb
  simp only [Prod.mk.injEq] at hab
  obtain ⟨h1, h2⟩ := hab
  apply Prod.ext
  · apply ZMod.val_injective (n := q ^ _)
    have hdiv : a.1.val / q = b.1.val / q := by
      have := congrArg ZMod.val h1
      rwa [val_divQ86B1 hq hbexp, val_divQ86B1 hq hbexp] at this
    calc a.1.val = a.1.val % q + q * (a.1.val / q) := (Nat.mod_add_div _ _).symm
      _ = b.1.val % q + q * (b.1.val / q) := by rw [hai, hbi, hdiv]
      _ = b.1.val := Nat.mod_add_div _ _
  · have h3 : (q : ZMod (r ^ c)) * (u * (a.2 - (i : ZMod (r ^ c))))
        = (q : ZMod (r ^ c)) * (u * (b.2 - (i : ZMod (r ^ c)))) := by
      rw [h2]
    have h4 : a.2 - (i : ZMod (r ^ c)) = b.2 - (i : ZMod (r ^ c)) := by
      have e1 : (q : ZMod (r ^ c)) * (u * (a.2 - (i : ZMod (r ^ c))))
          = a.2 - (i : ZMod (r ^ c)) := by
        rw [← mul_assoc, hu, one_mul]
      have e2 : (q : ZMod (r ^ c)) * (u * (b.2 - (i : ZMod (r ^ c))))
          = b.2 - (i : ZMod (r ^ c)) := by
        rw [← mul_assoc, hu, one_mul]
      rw [e1, e2] at h3
      exact h3
    exact sub_left_injective h4

theorem divQSet_injOn86B1 {q r b c : ℕ} [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : 0 < q) (hbexp : 1 ≤ b)
    {D : Finset (ZMod (q ^ b) × ZMod (r ^ c))} {u : ZMod (r ^ c)}
    (hu : (q : ZMod (r ^ c)) * u = 1)
    (hD : ∀ d ∈ D, d.1.val % q = 0) :
    Set.InjOn (fun d : ZMod (q ^ b) × ZMod (r ^ c) =>
        (divQ86B1 d.1, u * d.2)) D := by
  intro a ha b hb hab
  simp only [Prod.mk.injEq] at hab
  obtain ⟨h1, h2⟩ := hab
  apply Prod.ext
  · apply ZMod.val_injective (n := q ^ _)
    have hdiv : a.1.val / q = b.1.val / q := by
      have := congrArg ZMod.val h1
      rwa [val_divQ86B1 hq hbexp, val_divQ86B1 hq hbexp] at this
    calc a.1.val = a.1.val % q + q * (a.1.val / q) := (Nat.mod_add_div _ _).symm
      _ = b.1.val % q + q * (b.1.val / q) := by
          rw [hD a ha, hD b hb, hdiv]
      _ = b.1.val := Nat.mod_add_div _ _
  · have h3 : (q : ZMod (r ^ c)) * (u * a.2)
        = (q : ZMod (r ^ c)) * (u * b.2) := by rw [h2]
    rwa [← mul_assoc, hu, one_mul, ← mul_assoc, hu, one_mul] at h3

theorem card_sliceQ86B1 {q r b c : ℕ} [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : 0 < q) (hbexp : 1 ≤ b)
    (A : Finset (ZMod (q ^ b) × ZMod (r ^ c))) (i : ℕ) {u : ZMod (r ^ c)}
    (hu : (q : ZMod (r ^ c)) * u = 1) :
    (sliceQ86B1 A i u).card
      = (A.filter (fun a => a.1.val % q = i)).card :=
  Finset.card_image_of_injOn (sliceQ_injOn86B1 hq hbexp hu)

theorem card_divQSet86B1 {q r b c : ℕ} [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : 0 < q) (hbexp : 1 ≤ b)
    {D : Finset (ZMod (q ^ b) × ZMod (r ^ c))} {u : ZMod (r ^ c)}
    (hu : (q : ZMod (r ^ c)) * u = 1)
    (hD : ∀ d ∈ D, d.1.val % q = 0) :
    (divQSet86B1 D u).card = D.card :=
  Finset.card_image_of_injOn (divQSet_injOn86B1 hq hbexp hu hD)

/-- Sum map of a slice pair is injective (lift to the big tiling). -/
theorem sliceQ_sum_injective86B1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)] [NeZero (q ^ (b - 1))]
    (hq : q.Prime) (hb : 1 ≤ b)
    {A D : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr82D2.TilesWith A D)
    {i : ℕ} {u : ZMod (r ^ c)} (hu : (q : ZMod (r ^ c)) * u = 1)
    (hD : ∀ d ∈ D, d.1.val % q = 0) :
    Function.Injective
      (fun p : sliceQ86B1 A i u × divQSet86B1 D u =>
        p.1.val + p.2.val) := by
  intro p p' hpp
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := p
  obtain ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩ := p'
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hx'
  obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hy'
  obtain ⟨haA, hai⟩ := Finset.mem_filter.mp ha
  obtain ⟨ha'A, ha'i⟩ := Finset.mem_filter.mp ha'
  simp only [Prod.mk_add_mk, Prod.mk.injEq] at hpp
  obtain ⟨hcomp1, hcomp2⟩ := hpp
  -- Second coordinates: multiply by `q`.
  have hsecond : a.2 + d.2 = a'.2 + d'.2 := by
    have h3 : (q : ZMod (r ^ c))
          * (u * (a.2 - (i : ZMod (r ^ c))) + u * d.2)
        = (q : ZMod (r ^ c))
          * (u * (a'.2 - (i : ZMod (r ^ c))) + u * d'.2) := by
      rw [hcomp2]
    have e : ∀ s t : ZMod (r ^ c),
        (q : ZMod (r ^ c)) * (u * (s - (i : ZMod (r ^ c))) + u * t)
          = s + t - (i : ZMod (r ^ c)) := by
      intro s t
      rw [mul_add, ← mul_assoc, hu, one_mul, ← mul_assoc, hu, one_mul]
      abel
    rw [e, e] at h3
    exact sub_left_injective h3
  -- First coordinates: digit decomposition plus congruence mod `q^(b-1)`.
  have hfirst : a.1 + d.1 = a'.1 + d'.1 := by
    have hcong : ((divQ86B1 a.1).val + (divQ86B1 d.1).val)
        ≡ ((divQ86B1 a'.1).val + (divQ86B1 d'.1).val)
          [MOD q ^ (b - 1)] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      push_cast
      simp only [ZMod.natCast_val, ZMod.cast_id]
      exact hcomp1
    have hcong2 : q * ((divQ86B1 a.1).val + (divQ86B1 d.1).val)
        ≡ q * ((divQ86B1 a'.1).val + (divQ86B1 d'.1).val)
          [MOD q ^ b] := by
      have hqb' : q ^ b = q * q ^ (b - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hb]
      have h5 : q * ((divQ86B1 a.1).val + (divQ86B1 d.1).val)
          ≡ q * ((divQ86B1 a'.1).val + (divQ86B1 d'.1).val)
            [MOD q * q ^ (b - 1)] := by
        rw [Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
        exact congrArg (q * ·) hcong
      simpa only [← hqb'] using h5
    have hcast : ((q * ((divQ86B1 a.1).val + (divQ86B1 d.1).val) : ℕ)
          : ZMod (q ^ b))
        = ((q * ((divQ86B1 a'.1).val + (divQ86B1 d'.1).val) : ℕ)
          : ZMod (q ^ b)) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hcong2
    have ea : a.1 = ((i : ℕ) : ZMod (q ^ b))
        + (q : ZMod (q ^ b)) * (((divQ86B1 a.1).val : ℕ) : ZMod (q ^ b)) := by
      have := eq_mod_add_mul_divQ86B1 hq.pos hb a.1
      rwa [hai] at this
    have ea' : a'.1 = ((i : ℕ) : ZMod (q ^ b))
        + (q : ZMod (q ^ b)) * (((divQ86B1 a'.1).val : ℕ) : ZMod (q ^ b)) := by
      have := eq_mod_add_mul_divQ86B1 hq.pos hb a'.1
      rwa [ha'i] at this
    have ed : d.1 = (q : ZMod (q ^ b))
        * (((divQ86B1 d.1).val : ℕ) : ZMod (q ^ b)) := by
      have := eq_mod_add_mul_divQ86B1 hq.pos hb d.1
      rw [hD d hd] at this
      simpa using this
    have ed' : d'.1 = (q : ZMod (q ^ b))
        * (((divQ86B1 d'.1).val : ℕ) : ZMod (q ^ b)) := by
      have := eq_mod_add_mul_divQ86B1 hq.pos hb d'.1
      rw [hD d' hd'] at this
      simpa using this
    rw [ea, ed, ea', ed']
    have h6 : (q : ZMod (q ^ b)) * (((divQ86B1 a.1).val : ℕ) : ZMod (q ^ b))
          + (q : ZMod (q ^ b)) * (((divQ86B1 d.1).val : ℕ) : ZMod (q ^ b))
        = (q : ZMod (q ^ b)) * (((divQ86B1 a'.1).val : ℕ) : ZMod (q ^ b))
          + (q : ZMod (q ^ b)) * (((divQ86B1 d'.1).val : ℕ) : ZMod (q ^ b)) := by
      have h7 := hcast
      push_cast at h7
      linear_combination h7
    linear_combination h6
  have hsum : a + d = a' + d' := Prod.ext hfirst hsecond
  obtain ⟨⟨⟨a₀, ha₀⟩, ⟨d₀, hd₀⟩⟩, -, huniq⟩ := h (a + d)
  have hpair1 := huniq ⟨⟨a, haA⟩, ⟨d, hd⟩⟩ rfl
  have hpair2 := huniq ⟨⟨a', ha'A⟩, ⟨d', hd'⟩⟩ hsum.symm
  have hpair : (⟨⟨a, haA⟩, ⟨d, hd⟩⟩ : A × D)
      = ⟨⟨a', ha'A⟩, ⟨d', hd'⟩⟩ := hpair1.trans hpair2.symm
  obtain ⟨hAeq, hDeq⟩ := Prod.mk.injEq .. |>.mp hpair
  have haa : a = a' := congrArg Subtype.val hAeq
  have hdd : d = d' := congrArg Subtype.val hDeq
  subst haa; subst hdd
  rfl

/-- **[1] Lemma 2.5(2), finite form.**  If `D ⊆ qG` then every
slice `Ā_i` tiles the smaller group with `D/q`. -/
theorem tilesWith_sliceQ86B1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)] [NeZero (q ^ (b - 1))]
    (hq : q.Prime) (hr : r.Prime) (hb : 1 ≤ b)
    {A D : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr82D2.TilesWith A D)
    {i : ℕ} (hi : i < q) {u : ZMod (r ^ c)}
    (hu : (q : ZMod (r ^ c)) * u = 1)
    (hD : ∀ d ∈ D, d.1.val % q = 0) :
    Paqbr82D2.TilesWith (sliceQ86B1 A i u) (divQSet86B1 D u) := by
  classical
  have hcardAD : A.card * D.card = q ^ b * r ^ c := by
    have h1 := Paqbr82D2.card_mul_of_tilesWith h
    simpa [Fintype.card_prod] using h1
  have hDpos : 0 < D.card := by
    rcases Nat.eq_zero_or_pos D.card with h0 | h0
    · rw [h0, mul_zero] at hcardAD
      exact absurd hcardAD.symm
        (Nat.pos_iff_ne_zero.mp (Nat.mul_pos (pow_pos hq.pos b)
          (pow_pos hr.pos c)))
    · exact h0
  -- Each slice pair sum map is injective, giving a card bound.
  have hbound : ∀ j < q,
      (sliceQ86B1 A j u).card * D.card ≤ q ^ (b - 1) * r ^ c := by
    intro j _
    have hle := Fintype.card_le_of_injective
      (fun p : sliceQ86B1 A j u × divQSet86B1 D u => p.1.val + p.2.val)
      (sliceQ_sum_injective86B1 hq hb h hu hD)
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
      card_divQSet86B1 hq.pos hb hu hD] at hle
    have hgroup : Fintype.card (ZMod (q ^ (b - 1)) × ZMod (r ^ c))
        = q ^ (b - 1) * r ^ c := by simp [Fintype.card_prod]
    rwa [hgroup] at hle
  -- Slice cards sum to `A.card`.
  have hslicesum : ∑ j ∈ Finset.range q, (sliceQ86B1 A j u).card
      = A.card := by
    have hfiber := Finset.card_eq_sum_card_fiberwise
      (f := fun a : ZMod (q ^ b) × ZMod (r ^ c) => a.1.val % q)
      (s := A) (t := Finset.range q)
      (fun a _ => Finset.mem_range.mpr (Nat.mod_lt _ hq.pos))
    rw [hfiber]
    apply Finset.sum_congr rfl
    intro j _
    rw [card_sliceQ86B1 hq.pos hb A j hu]
  -- Hence the bound is an equality at `i`.
  have heq : (sliceQ86B1 A i u).card * D.card = q ^ (b - 1) * r ^ c := by
    apply le_antisymm (hbound i hi)
    by_contra hlt
    push Not at hlt
    have hsumlt : ∑ j ∈ Finset.range q, (sliceQ86B1 A j u).card * D.card
        < ∑ _j ∈ Finset.range q, q ^ (b - 1) * r ^ c := by
      apply Finset.sum_lt_sum
      · intro j hj
        exact hbound j (Finset.mem_range.mp hj)
      · exact ⟨i, Finset.mem_range.mpr hi, hlt⟩
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul,
      ← Finset.sum_mul, hslicesum, hcardAD] at hsumlt
    have hqb : q ^ b * r ^ c = q * (q ^ (b - 1) * r ^ c) := by
      rw [show q ^ b = q * q ^ (b - 1) by
        rw [← pow_succ', Nat.sub_add_cancel hb]]; ring
    rw [hqb] at hsumlt
    exact lt_irrefl _ hsumlt
  apply Paqbr82D2.tilesWith_of_injective_card
    (sliceQ_sum_injective86B1 hq hb h hu hD)
  rw [card_divQSet86B1 hq.pos hb hu hD, heq]
  simp [Fintype.card_prod]


/-! ## Fourier behaviour of slices and divided sets -/

/-- Cross-modulus character identity: the standard character at
`m` modulo `q^(b-1)` equals that at `q*m` modulo `q^b`. -/
theorem stdAddChar_cast_divQ86B1 {q b : ℕ}
    [NeZero (q ^ b)] [NeZero (q ^ (b - 1))]
    (hq : 0 < q) (hb : 1 ≤ b) (m : ℕ) :
    ZMod.stdAddChar ((m : ℕ) : ZMod (q ^ (b - 1)))
      = ZMod.stdAddChar (((q * m : ℕ)) : ZMod (q ^ b)) := by
  have hqb : (q : ℂ) ^ b = q * (q : ℂ) ^ (b - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hb]
  have e1 : ((m : ℕ) : ZMod (q ^ (b - 1))) = ((m : ℤ) : ZMod (q ^ (b - 1))) := by
    push_cast; ring
  have e2 : (((q * m : ℕ)) : ZMod (q ^ b))
      = (((q * m : ℕ) : ℤ) : ZMod (q ^ b)) := by
    push_cast; ring
  rw [e1, e2, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  rw [hqb]
  field_simp [show (q : ℂ) ≠ 0 by exact_mod_cast hq.ne']

/-- Character of a point of `A` in slice `i`, in terms of the
character of its divided image at the shifted frequency
`(ξ₁ mod q^(b-1), q ξ₂)`, up to the slice phase. -/
theorem char2_slice_term86B1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)] [NeZero (q ^ (b - 1))]
    (hq : 0 < q) (hb : 1 ≤ b)
    {i : ℕ} {u : ZMod (r ^ c)} (hu : (q : ZMod (r ^ c)) * u = 1)
    {a : ZMod (q ^ b) × ZMod (r ^ c)} (hai : a.1.val % q = i)
    (ξ : ZMod (q ^ b) × ZMod (r ^ c)) :
    Paqbr83C3.char2 a ξ
      = (ZMod.stdAddChar ((i : ZMod (q ^ b)) * ξ.1)
          * ZMod.stdAddChar ((i : ZMod (r ^ c)) * ξ.2))
        * Paqbr83C3.char2 (divQ86B1 a.1, u * (a.2 - (i : ZMod (r ^ c))))
            (((ξ.1.val : ℕ) : ZMod (q ^ (b - 1))),
              (q : ZMod (r ^ c)) * ξ.2) := by
  have hfirst : ZMod.stdAddChar (a.1 * ξ.1)
      = ZMod.stdAddChar ((i : ZMod (q ^ b)) * ξ.1)
        * ZMod.stdAddChar (divQ86B1 a.1
            * ((ξ.1.val : ℕ) : ZMod (q ^ (b - 1)))) := by
    have ea : a.1 = ((i : ℕ) : ZMod (q ^ b))
        + (q : ZMod (q ^ b)) * (((divQ86B1 a.1).val : ℕ) : ZMod (q ^ b)) := by
      have h5 := eq_mod_add_mul_divQ86B1 hq hb a.1
      rwa [hai] at h5
    have harg : a.1 * ξ.1 = (i : ZMod (q ^ b)) * ξ.1
        + (((q * ((divQ86B1 a.1).val * ξ.1.val) : ℕ)) : ZMod (q ^ b)) := by
      have hξcast : ξ.1 = (((ξ.1.val : ℕ)) : ZMod (q ^ b)) := by
        rw [ZMod.natCast_val, ZMod.cast_id]
      conv_lhs => rw [ea, hξcast]
      conv_rhs => rw [hξcast]
      push_cast
      rw [ZMod.val_natCast_of_lt (ZMod.val_lt ξ.1)]; ring
    rw [harg, AddChar.map_add_eq_mul]
    congr 1
    rw [← stdAddChar_cast_divQ86B1 hq hb ((divQ86B1 a.1).val * ξ.1.val)]
    congr 1
    have hdivcast : divQ86B1 a.1
        = (((divQ86B1 a.1).val : ℕ) : ZMod (q ^ (b - 1))) := by
      rw [ZMod.natCast_val, ZMod.cast_id]
    rw [hdivcast]
    push_cast
    rw [ZMod.val_natCast_of_lt (ZMod.val_lt (divQ86B1 a.1))]
  have hsecond : ZMod.stdAddChar (a.2 * ξ.2)
      = ZMod.stdAddChar ((i : ZMod (r ^ c)) * ξ.2)
        * ZMod.stdAddChar ((u * (a.2 - (i : ZMod (r ^ c))))
            * ((q : ZMod (r ^ c)) * ξ.2)) := by
    have harg : a.2 * ξ.2 = (i : ZMod (r ^ c)) * ξ.2
        + (u * (a.2 - (i : ZMod (r ^ c)))) * ((q : ZMod (r ^ c)) * ξ.2) := by
      linear_combination (-(a.2 - (i : ZMod (r ^ c))) * ξ.2) * hu
    rw [harg, AddChar.map_add_eq_mul]
  rw [Paqbr83C3.char2, Paqbr83C3.char2, hfirst, hsecond]
  ring

/-- **Fourier slice decomposition** ([1] Lemma 2.5(1), Fourier
form): the transform of `A` is the phase-weighted sum of the
transforms of its slices at the shifted frequency. -/
theorem fourier2_slice_decomp86B1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)] [NeZero (q ^ (b - 1))]
    (hq : q.Prime) (hb : 1 ≤ b)
    (A : Finset (ZMod (q ^ b) × ZMod (r ^ c)))
    {u : ZMod (r ^ c)} (hu : (q : ZMod (r ^ c)) * u = 1)
    (ξ : ZMod (q ^ b) × ZMod (r ^ c)) :
    Paqbr83C3.fourier2 A ξ
      = ∑ i ∈ Finset.range q,
          (ZMod.stdAddChar ((i : ZMod (q ^ b)) * ξ.1)
            * ZMod.stdAddChar ((i : ZMod (r ^ c)) * ξ.2))
          * Paqbr83C3.fourier2 (sliceQ86B1 A i u)
              (((ξ.1.val : ℕ) : ZMod (q ^ (b - 1))),
                (q : ZMod (r ^ c)) * ξ.2) := by
  classical
  rw [Paqbr83C3.fourier2,
    ← Finset.sum_fiberwise_of_maps_to
      (g := fun a : ZMod (q ^ b) × ZMod (r ^ c) => a.1.val % q)
      (t := Finset.range q)
      (fun a _ => Finset.mem_range.mpr (Nat.mod_lt _ hq.pos))
      (fun a => Paqbr83C3.char2 a ξ)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Paqbr83C3.fourier2, sliceQ86B1,
    Finset.sum_image (fun a ha b' hb' hab =>
      sliceQ_injOn86B1 hq.pos hb hu (Finset.mem_coe.mpr ha)
        (Finset.mem_coe.mpr hb') hab),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  obtain ⟨-, hai⟩ := Finset.mem_filter.mp ha
  exact char2_slice_term86B1 hq.pos hb hu hai ξ

/-- Character of a point of a subgroup-contained shore `D ⊆ qG`
equals the character of its divided image at the shifted
frequency (no phase). -/
theorem char2_div_term86B1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)] [NeZero (q ^ (b - 1))]
    (hq : 0 < q) (hb : 1 ≤ b)
    {u : ZMod (r ^ c)} (hu : (q : ZMod (r ^ c)) * u = 1)
    {d : ZMod (q ^ b) × ZMod (r ^ c)} (hd : d.1.val % q = 0)
    (ξ : ZMod (q ^ b) × ZMod (r ^ c)) :
    Paqbr83C3.char2 d ξ
      = Paqbr83C3.char2 (divQ86B1 d.1, u * d.2)
          (((ξ.1.val : ℕ) : ZMod (q ^ (b - 1))),
            (q : ZMod (r ^ c)) * ξ.2) := by
  have h5 := char2_slice_term86B1 hq hb hu (i := 0) hd ξ
  simpa using h5

theorem fourier2_divQSet86B1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)] [NeZero (q ^ (b - 1))]
    (hq : 0 < q) (hb : 1 ≤ b)
    {D : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    {u : ZMod (r ^ c)} (hu : (q : ZMod (r ^ c)) * u = 1)
    (hD : ∀ d ∈ D, d.1.val % q = 0)
    (ξ : ZMod (q ^ b) × ZMod (r ^ c)) :
    Paqbr83C3.fourier2 D ξ
      = Paqbr83C3.fourier2 (divQSet86B1 D u)
          (((ξ.1.val : ℕ) : ZMod (q ^ (b - 1))),
            (q : ZMod (r ^ c)) * ξ.2) := by
  rw [Paqbr83C3.fourier2, Paqbr83C3.fourier2, divQSet86B1,
    Finset.sum_image (fun a ha b' hb' hab =>
      divQSet_injOn86B1 hq hb hu hD (Finset.mem_coe.mpr ha)
        (Finset.mem_coe.mpr hb') hab)]
  apply Finset.sum_congr rfl
  intro d hd
  exact char2_div_term86B1 hq hb hu (hD d hd) ξ

/-! ## Orders of shifted frequencies -/

theorem addOrderOf_cast_val86B1 {q b i : ℕ}
    [NeZero (q ^ b)] [NeZero (q ^ (b - 1))]
    (hq : q.Prime) (hb : 1 ≤ b) (hi : 1 ≤ i)
    {ξ1 : ZMod (q ^ b)} (hord : addOrderOf ξ1 = q ^ i) :
    addOrderOf (((ξ1.val : ℕ)) : ZMod (q ^ (b - 1))) = q ^ (i - 1) := by
  have hiff : ∀ k : ℕ, k • (((ξ1.val : ℕ)) : ZMod (q ^ (b - 1))) = 0
      ↔ q ^ (i - 1) ∣ k := by
    intro k
    have e1 : k • (((ξ1.val : ℕ)) : ZMod (q ^ (b - 1))) = 0
        ↔ q ^ (b - 1) ∣ k * ξ1.val := by
      rw [nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    have e2 : q ^ (b - 1) ∣ k * ξ1.val ↔ (q * k) • ξ1 = 0 := by
      constructor
      · intro hdvd
        have hdvd2 : q ^ b ∣ q * (k * ξ1.val) := by
          have h5 : q * q ^ (b - 1) ∣ q * (k * ξ1.val) :=
            Nat.mul_dvd_mul_left q hdvd
          rwa [show q * q ^ (b - 1) = q ^ b by
            rw [← pow_succ', Nat.sub_add_cancel hb]] at h5
        have hξcast : ξ1 = (((ξ1.val : ℕ)) : ZMod (q ^ b)) := by
          rw [ZMod.natCast_val, ZMod.cast_id]
        rw [nsmul_eq_mul, hξcast,
          ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
        convert hdvd2 using 1
        ring
      · intro h0
        have hξcast : ξ1 = (((ξ1.val : ℕ)) : ZMod (q ^ b)) := by
          rw [ZMod.natCast_val, ZMod.cast_id]
        rw [nsmul_eq_mul, hξcast,
          ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h0
        have hdvd2 : q * q ^ (b - 1) ∣ q * (k * ξ1.val) := by
          rw [show q * q ^ (b - 1) = q ^ b by
            rw [← pow_succ', Nat.sub_add_cancel hb]]
          convert h0 using 1
          ring
        exact Nat.dvd_of_mul_dvd_mul_left hq.pos hdvd2
    rw [e1, e2, ← addOrderOf_dvd_iff_nsmul_eq_zero, hord,
      show q ^ i = q * q ^ (i - 1) by
        rw [← pow_succ', Nat.sub_add_cancel hi]]
    exact Nat.mul_dvd_mul_iff_left hq.pos
  exact Nat.dvd_antisymm
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ((hiff _).mpr (dvd_refl _)))
    ((hiff _).mp (addOrderOf_nsmul_eq_zero _))

theorem addOrderOf_lift_val86B1 {q b t : ℕ}
    [NeZero (q ^ b)] [NeZero (q ^ (b - 1))]
    (hq : q.Prime) (hb : 1 ≤ b) (ht : 1 ≤ t) (_htb : t ≤ b - 1)
    {η : ZMod (q ^ (b - 1))} (hord : addOrderOf η = q ^ t) :
    addOrderOf (((η.val : ℕ)) : ZMod (q ^ b)) = q ^ (t + 1) := by
  set ξ1 : ZMod (q ^ b) := ((η.val : ℕ) : ZMod (q ^ b)) with hξ1
  have hval : ξ1.val = η.val := by
    rw [hξ1, ZMod.val_natCast_of_lt]
    calc η.val < q ^ (b - 1) := ZMod.val_lt η
      _ ≤ q ^ b := Nat.pow_le_pow_right hq.pos (by omega)
  have hdvd : addOrderOf ξ1 ∣ q ^ b := by
    have h5 := addOrderOf_dvd_card (x := ξ1)
    rwa [ZMod.card] at h5
  obtain ⟨s, hs, hseq⟩ := (Nat.dvd_prime_pow hq).mp hdvd
  have hs1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · subst h0
      rw [pow_zero] at hseq
      have hξ0 : ξ1 = 0 := by
        have := addOrderOf_nsmul_eq_zero ξ1
        rw [hseq, one_nsmul] at this
        exact this
      have hη0 : η = 0 := by
        apply ZMod.val_injective (n := q ^ (b - 1))
        rw [← hval, hξ0]
        simp
      rw [hη0] at hord
      simp at hord
      have : 1 < q ^ t := Nat.one_lt_pow (by omega) hq.one_lt
      omega
    · exact h0
  have hcast := addOrderOf_cast_val86B1 hq hb hs1 hseq
  rw [hval, ZMod.natCast_val, ZMod.cast_id, hord] at hcast
  have hst : s - 1 = t :=
    Nat.pow_right_injective hq.two_le hcast.symm
  rw [hseq]
  congr 1
  omega

/-! ## Selected-level relations for divided sets -/

theorem pureZeroQ_divQSet_iff86B1 {q r b c t : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)] [NeZero (q ^ (b - 1))]
    (hq : q.Prime) (hb : 1 ≤ b) (ht : 1 ≤ t)
    {D : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    {u : ZMod (r ^ c)} (hu : (q : ZMod (r ^ c)) * u = 1)
    (hD : ∀ d ∈ D, d.1.val % q = 0) :
    Paqbr83C3.PureZeroQ (divQSet86B1 D u) t
      ↔ Paqbr83C3.PureZeroQ D (t + 1) := by
  constructor
  · intro hdiv ξ hξ2 hord
    obtain ⟨ξ1, ξ2⟩ := ξ
    simp only at hξ2
    subst hξ2
    rw [fourier2_divQSet86B1 hq.pos hb hu hD]
    simp only [mul_zero]
    exact hdiv _ rfl (addOrderOf_cast_val86B1 hq hb (by omega) hord)
  · intro hDpure η hη2 hord
    obtain ⟨η1, η2⟩ := η
    simp only at hη2
    subst hη2
    have htb : t ≤ b - 1 := by
      by_contra hgt
      push Not at hgt
      have hdvd : addOrderOf η1 ∣ q ^ (b - 1) := by
        have h5 := addOrderOf_dvd_card (x := η1)
        rwa [ZMod.card] at h5
      rw [hord] at hdvd
      have := (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp hdvd
      omega
    have h5 := hDpure (((η1.val : ℕ) : ZMod (q ^ b)), 0) rfl
      (addOrderOf_lift_val86B1 hq hb ht htb hord)
    rw [fourier2_divQSet86B1 hq.pos hb hu hD] at h5
    simp only [mul_zero] at h5
    have hval : ((((η1.val : ℕ) : ZMod (q ^ b))).val : ℕ) = η1.val := by
      rw [ZMod.val_natCast_of_lt]
      calc η1.val < q ^ (b - 1) := ZMod.val_lt η1
        _ ≤ q ^ b := Nat.pow_le_pow_right hq.pos (by omega)
    rw [hval, ZMod.natCast_val, ZMod.cast_id] at h5
    exact h5

theorem pureZeroR_divQSet_iff86B1 {q r b c j : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)] [NeZero (q ^ (b - 1))]
    (hq : 0 < q) (hb : 1 ≤ b)
    {D : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    {u : ZMod (r ^ c)} (hu : (q : ZMod (r ^ c)) * u = 1)
    (hD : ∀ d ∈ D, d.1.val % q = 0) :
    Paqbr83C3.PureZeroR (divQSet86B1 D u) j
      ↔ Paqbr83C3.PureZeroR D j := by
  have huunit : IsUnit u := ⟨⟨u, (q : ZMod (r ^ c)), by rw [mul_comm]; exact hu, hu⟩, rfl⟩
  have hqunit : IsUnit (q : ZMod (r ^ c)) := ⟨⟨(q : ZMod (r ^ c)), u, hu, by rw [mul_comm]; exact hu⟩, rfl⟩
  constructor
  · intro hdiv ξ hξ1 hord
    obtain ⟨ξ1, ξ2⟩ := ξ
    simp only at hξ1
    subst hξ1
    rw [fourier2_divQSet86B1 hq hb hu hD]
    simp only [ZMod.val_zero, Nat.cast_zero]
    exact hdiv _ rfl (by
      rw [addOrderOf_unit_mul86B1 hqunit]; exact hord)
  · intro hDpure η hη1 hord
    obtain ⟨η1, η2⟩ := η
    simp only at hη1
    subst hη1
    have h5 := hDpure (0, u * η2) rfl (by
      rw [addOrderOf_unit_mul86B1 huunit]; exact hord)
    rw [fourier2_divQSet86B1 hq hb hu hD] at h5
    simp only [ZMod.val_zero, Nat.cast_zero] at h5
    have hqu : (q : ZMod (r ^ c)) * (u * η2) = η2 := by
      rw [← mul_assoc, hu, one_mul]
    rw [hqu] at h5
    exact h5


/-! ## One-step reduction on the `q` axis ([1] Lemma 2.5(5)) -/

/-- Existence of `u = q⁻¹` on the `r` axis. -/
theorem exists_qInv86B1 {q r c : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r) : ∃ u : ZMod (r ^ c), (q : ZMod (r ^ c)) * u = 1 := by
  have hcop : Nat.Coprime q (r ^ c) :=
    ((Nat.coprime_primes hq hr).mpr hqr).pow_right c
  have hunit : IsUnit (q : ZMod (r ^ c)) :=
    (ZMod.isUnit_iff_coprime q (r ^ c)).mpr hcop
  obtain ⟨v, hv⟩ := hunit
  refine ⟨((v⁻¹ : (ZMod (r ^ c))ˣ) : ZMod (r ^ c)), ?_⟩
  rw [← hv]
  exact Units.mul_inv v

/-- **Complement in `qG` case.**  If `D ⊆ qG`, the mixed zero for
`A` at selected levels `(i, j)` follows from `hMixed` at the
smaller exponent pair `(b-1, c)` applied to the slices of `A`
([1] Lemma 2.5(2),(5): selected levels of a slice are `i-1` on
the `q` axis — vacuous pure case `i = 1` — and `j` on the `r`
axis, via the exact pure partition of slice and divided
complement). -/
theorem mixed_zero_of_compl_subgroupQ86B1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)] [NeZero (q ^ (b - 1))]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) (hb : 1 ≤ b)
    {A D : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr82D2.TilesWith A D)
    (hDsub : ∀ d ∈ D, d.1.val % q = 0)
    (hIH : ∀ A' D' : Finset (ZMod (q ^ (b - 1)) × ZMod (r ^ c)),
      Paqbr82D2.TilesWith A' D' →
      ∀ ξ' : ZMod (q ^ (b - 1)) × ZMod (r ^ c), ξ'.1 ≠ 0 → ξ'.2 ≠ 0 →
        (∃ i ∈ Paqbr84C3.selQ A', addOrderOf ξ'.1 = q ^ i) →
        (∃ j ∈ Paqbr84C3.selR A', addOrderOf ξ'.2 = r ^ j) →
        Paqbr83C3.fourier2 A' ξ' = 0)
    {ξ : ZMod (q ^ b) × ZMod (r ^ c)} (_hξ1 : ξ.1 ≠ 0) (_hξ2 : ξ.2 ≠ 0)
    (hsel1 : ∃ i ∈ Paqbr84C3.selQ A, addOrderOf ξ.1 = q ^ i)
    (hsel2 : ∃ j ∈ Paqbr84C3.selR A, addOrderOf ξ.2 = r ^ j) :
    Paqbr83C3.fourier2 A ξ = 0 := by
  classical
  haveI : NeZero (q ^ (b - 1)) := ⟨pow_ne_zero _ hq.ne_zero⟩
  obtain ⟨u, hu⟩ := exists_qInv86B1 hq hr hqr
  obtain ⟨i, hiA, hord1⟩ := hsel1
  obtain ⟨j, hjA, hord2⟩ := hsel2
  obtain ⟨hi1, hib, hiPure⟩ := Paqbr84C3.mem_selQ.mp hiA
  obtain ⟨hj1, hjc, hjPure⟩ := Paqbr84C3.mem_selR.mp hjA
  obtain ⟨-, -, -, -, -, hpartQ, hpartR⟩ :=
    Paqbr84C3.tilesWith_partition84C3 hq hr hqr h
  have hnotPureQD : ¬ Paqbr83C3.PureZeroQ D i := by
    rcases hpartQ i hi1 hib with ⟨-, hnot⟩ | ⟨hnot, -⟩
    · exact hnot
    · exact absurd hiPure hnot
  have hnotPureRD : ¬ Paqbr83C3.PureZeroR D j := by
    rcases hpartR j hj1 hjc with ⟨-, hnot⟩ | ⟨hnot, -⟩
    · exact hnot
    · exact absurd hjPure hnot
  set ξ' : ZMod (q ^ (b - 1)) × ZMod (r ^ c) :=
    (((ξ.1.val : ℕ) : ZMod (q ^ (b - 1))), (q : ZMod (r ^ c)) * ξ.2) with hξ'
  have hord1' : addOrderOf ξ'.1 = q ^ (i - 1) :=
    addOrderOf_cast_val86B1 hq hb hi1 hord1
  have hqunit : IsUnit (q : ZMod (r ^ c)) :=
    ⟨⟨(q : ZMod (r ^ c)), u, hu, by rw [mul_comm]; exact hu⟩, rfl⟩
  have hord2' : addOrderOf ξ'.2 = r ^ j := by
    show addOrderOf ((q : ZMod (r ^ c)) * ξ.2) = r ^ j
    rw [addOrderOf_unit_mul86B1 hqunit]
    exact hord2
  have hξ2' : ξ'.2 ≠ 0 := by
    intro h0
    rw [h0] at hord2'
    simp at hord2'
    have : 1 < r ^ j := Nat.one_lt_pow (by omega) hr.one_lt
    omega
  rw [fourier2_slice_decomp86B1 hq hb A hu ξ]
  apply Finset.sum_eq_zero
  intro k hk
  have hkq : k < q := Finset.mem_range.mp hk
  have htileSlice : Paqbr82D2.TilesWith (sliceQ86B1 A k u)
      (divQSet86B1 D u) :=
    tilesWith_sliceQ86B1 hq hr hb h hkq hu hDsub
  obtain ⟨-, -, -, -, -, hpartQ', hpartR'⟩ :=
    Paqbr84C3.tilesWith_partition84C3 hq hr hqr htileSlice
  -- `j` is a pure `r` level of every slice.
  have hjPureSlice : Paqbr83C3.PureZeroR (sliceQ86B1 A k u) j := by
    rcases hpartR' j hj1 hjc with ⟨hpure, -⟩ | ⟨-, hpurediv⟩
    · exact hpure
    · exact absurd
        ((pureZeroR_divQSet_iff86B1 hq.pos hb hu hDsub).mp hpurediv)
        hnotPureRD
  have hslice0 : Paqbr83C3.fourier2 (sliceQ86B1 A k u) ξ' = 0 := by
    rcases Nat.eq_or_lt_of_le hi1 with hi_eq | hi_gt
    · -- `i = 1`: shifted frequency is pure `r`.
      have hξ1' : ξ'.1 = 0 := by
        apply AddMonoid.addOrderOf_eq_one_iff.mp
        rw [hord1', ← hi_eq]
        simp
      exact hjPureSlice ξ' hξ1' hord2'
    · -- `i ≥ 2`: apply the induction hypothesis to the slice.
      have hiPureSlice : Paqbr83C3.PureZeroQ (sliceQ86B1 A k u) (i - 1) := by
        rcases hpartQ' (i - 1) (by omega) (by omega) with
          ⟨hpure, -⟩ | ⟨-, hpurediv⟩
        · exact hpure
        · have h5 := (pureZeroQ_divQSet_iff86B1 hq hb (by omega) hu
            hDsub).mp hpurediv
          rw [show i - 1 + 1 = i by omega] at h5
          exact absurd h5 hnotPureQD
      have hξ1' : ξ'.1 ≠ 0 := by
        intro h0
        rw [h0] at hord1'
        simp at hord1'
        have : 1 < q ^ (i - 1) :=
          Nat.one_lt_pow (by omega) hq.one_lt
        omega
      exact hIH _ _ htileSlice ξ' hξ1' hξ2'
        ⟨i - 1, Paqbr84C3.mem_selQ.mpr ⟨by omega, by omega, hiPureSlice⟩,
          hord1'⟩
        ⟨j, Paqbr84C3.mem_selR.mpr ⟨hj1, hjc, hjPureSlice⟩, hord2'⟩
  rw [hslice0, mul_zero]

/-- **Self in `qG` case.**  If `A ⊆ qG`, then level `1` is not
selected for `A`, the divided set `A/q` tiles with a slice of
`D`, its selected levels are `i-1` and `j`, and the mixed zero
follows from `hMixed` at `(b-1, c)`. -/
theorem mixed_zero_of_self_subgroupQ86B1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)] [NeZero (q ^ (b - 1))]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) (hb : 1 ≤ b)
    {A D : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr82D2.TilesWith A D)
    (hAsub : ∀ a ∈ A, a.1.val % q = 0)
    (hIH : ∀ A' D' : Finset (ZMod (q ^ (b - 1)) × ZMod (r ^ c)),
      Paqbr82D2.TilesWith A' D' →
      ∀ ξ' : ZMod (q ^ (b - 1)) × ZMod (r ^ c), ξ'.1 ≠ 0 → ξ'.2 ≠ 0 →
        (∃ i ∈ Paqbr84C3.selQ A', addOrderOf ξ'.1 = q ^ i) →
        (∃ j ∈ Paqbr84C3.selR A', addOrderOf ξ'.2 = r ^ j) →
        Paqbr83C3.fourier2 A' ξ' = 0)
    {ξ : ZMod (q ^ b) × ZMod (r ^ c)} (hξ1 : ξ.1 ≠ 0) (hξ2 : ξ.2 ≠ 0)
    (hsel1 : ∃ i ∈ Paqbr84C3.selQ A, addOrderOf ξ.1 = q ^ i)
    (hsel2 : ∃ j ∈ Paqbr84C3.selR A, addOrderOf ξ.2 = r ^ j) :
    Paqbr83C3.fourier2 A ξ = 0 := by
  classical
  haveI : NeZero (q ^ (b - 1)) := ⟨pow_ne_zero _ hq.ne_zero⟩
  obtain ⟨u, hu⟩ := exists_qInv86B1 hq hr hqr
  obtain ⟨i, hiA, hord1⟩ := hsel1
  obtain ⟨j, hjA, hord2⟩ := hsel2
  obtain ⟨hi1, hib, hiPure⟩ := Paqbr84C3.mem_selQ.mp hiA
  obtain ⟨hj1, hjc, hjPure⟩ := Paqbr84C3.mem_selR.mp hjA
  -- Level `1` cannot be selected: the pure transform is `|A| ≠ 0`.
  have hi2 : 2 ≤ i := by
    rcases Nat.eq_or_lt_of_le hi1 with hi_eq | hi_gt
    · exfalso
      have hcardA : 0 < A.card := by
        have h5 := Paqbr82D2.card_mul_of_tilesWith h
        rw [Fintype.card_prod] at h5
        simp only [ZMod.card] at h5
        rcases Nat.eq_zero_or_pos A.card with h0 | h0
        · rw [h0, zero_mul] at h5
          exact absurd h5.symm (Nat.pos_iff_ne_zero.mp
            (Nat.mul_pos (pow_pos hq.pos b) (pow_pos hr.pos c)))
        · exact h0
      have hsum : Paqbr83C3.fourier2 A (ξ.1, 0) = (A.card : ℂ) := by
        rw [Paqbr83C3.fourier2, Finset.sum_congr rfl (g := fun _ => (1 : ℂ))
          (fun a ha => ?_), Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [Paqbr83C3.char2]
        have harg : a.1 * ξ.1 = 0 := by
          have ea : a.1 = (q : ZMod (q ^ b))
              * (((divQ86B1 a.1).val : ℕ) : ZMod (q ^ b)) := by
            have h5 := eq_mod_add_mul_divQ86B1 hq.pos hb a.1
            rw [hAsub a ha] at h5
            simpa using h5
          have hqξ : (q : ZMod (q ^ b)) * ξ.1 = 0 := by
            rw [← nsmul_eq_mul]
            have h5 := addOrderOf_nsmul_eq_zero ξ.1
            rwa [hord1, ← hi_eq, pow_one] at h5
          rw [ea]
          calc (q : ZMod (q ^ b)) * (((divQ86B1 a.1).val : ℕ) : ZMod (q ^ b))
                * ξ.1
              = (((divQ86B1 a.1).val : ℕ) : ZMod (q ^ b))
                * ((q : ZMod (q ^ b)) * ξ.1) := by ring
            _ = 0 := by rw [hqξ, mul_zero]
        simp [harg]
      have h0 := hiPure (ξ.1, 0) rfl (by rw [hord1, ← hi_eq, pow_one])
      rw [hsum] at h0
      exact (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hcardA)) h0
    · omega
  set ξ' : ZMod (q ^ (b - 1)) × ZMod (r ^ c) :=
    (((ξ.1.val : ℕ) : ZMod (q ^ (b - 1))), (q : ZMod (r ^ c)) * ξ.2) with hξ'
  have hord1' : addOrderOf ξ'.1 = q ^ (i - 1) :=
    addOrderOf_cast_val86B1 hq hb hi1 hord1
  have hqunit : IsUnit (q : ZMod (r ^ c)) :=
    ⟨⟨(q : ZMod (r ^ c)), u, hu, by rw [mul_comm]; exact hu⟩, rfl⟩
  have hord2' : addOrderOf ξ'.2 = r ^ j := by
    show addOrderOf ((q : ZMod (r ^ c)) * ξ.2) = r ^ j
    rw [addOrderOf_unit_mul86B1 hqunit]
    exact hord2
  have hξ1' : ξ'.1 ≠ 0 := by
    intro h0
    rw [h0] at hord1'
    simp at hord1'
    have : 1 < q ^ (i - 1) := Nat.one_lt_pow (by omega) hq.one_lt
    omega
  have hξ2' : ξ'.2 ≠ 0 := by
    intro h0
    rw [h0] at hord2'
    simp at hord2'
    have : 1 < r ^ j := Nat.one_lt_pow (by omega) hr.one_lt
    omega
  have htileDiv : Paqbr82D2.TilesWith (divQSet86B1 A u)
      (sliceQ86B1 D 0 u) :=
    Paqbr84D2.tilesWith_symm
      (tilesWith_sliceQ86B1 hq hr hb (Paqbr84D2.tilesWith_symm h)
        hq.pos hu hAsub)
  have hiPureDiv : Paqbr83C3.PureZeroQ (divQSet86B1 A u) (i - 1) := by
    have h5 := (pureZeroQ_divQSet_iff86B1 hq hb (by omega) hu hAsub).mpr
      (show Paqbr83C3.PureZeroQ A (i - 1 + 1) by
        rwa [show i - 1 + 1 = i by omega])
    exact h5
  have hjPureDiv : Paqbr83C3.PureZeroR (divQSet86B1 A u) j :=
    (pureZeroR_divQSet_iff86B1 hq.pos hb hu hAsub).mpr hjPure
  rw [fourier2_divQSet86B1 hq.pos hb hu hAsub ξ]
  exact hIH _ _ htileDiv ξ' hξ1' hξ2'
    ⟨i - 1, Paqbr84C3.mem_selQ.mpr ⟨by omega, by omega, hiPureDiv⟩, hord1'⟩
    ⟨j, Paqbr84C3.mem_selR.mpr ⟨hj1, hjc, hjPureDiv⟩, hord2'⟩

/-! ## Coordinate swap (the `r`-axis cases) -/

def swapSet86B1 {q r b c : ℕ} (A : Finset (ZMod (q ^ b) × ZMod (r ^ c))) :
    Finset (ZMod (r ^ c) × ZMod (q ^ b)) :=
  A.image Prod.swap

theorem card_swapSet86B1 {q r b c : ℕ}
    (A : Finset (ZMod (q ^ b) × ZMod (r ^ c))) :
    (swapSet86B1 A).card = A.card :=
  Finset.card_image_of_injective A Prod.swap_injective

theorem tilesWith_swap86B1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    {A D : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr82D2.TilesWith A D) :
    Paqbr82D2.TilesWith (swapSet86B1 A) (swapSet86B1 D) := by
  apply Paqbr82D2.tilesWith_of_injective_card
  · intro p p' hpp
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := p
    obtain ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩ := p'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hy'
    simp only at hpp
    have hsum : a + d = a' + d' := by
      have h5 := congrArg Prod.swap hpp
      simpa [Prod.swap_add] using h5
    obtain ⟨⟨⟨a₀, ha₀⟩, ⟨d₀, hd₀⟩⟩, -, huniq⟩ := h (a + d)
    have hpair1 := huniq ⟨⟨a, ha⟩, ⟨d, hd⟩⟩ rfl
    have hpair2 := huniq ⟨⟨a', ha'⟩, ⟨d', hd'⟩⟩ hsum.symm
    have hpair : (⟨⟨a, ha⟩, ⟨d, hd⟩⟩ : A × D)
        = ⟨⟨a', ha'⟩, ⟨d', hd'⟩⟩ := hpair1.trans hpair2.symm
    obtain ⟨hAeq, hDeq⟩ := Prod.mk.injEq .. |>.mp hpair
    have haa : a = a' := congrArg Subtype.val hAeq
    have hdd : d = d' := congrArg Subtype.val hDeq
    subst haa; subst hdd
    rfl
  · rw [card_swapSet86B1, card_swapSet86B1,
      Paqbr82D2.card_mul_of_tilesWith h]
    simp [Fintype.card_prod, mul_comm]

theorem fourier2_swap86B1 {q r b c : ℕ} [NeZero (q ^ b)] [NeZero (r ^ c)]
    (A : Finset (ZMod (q ^ b) × ZMod (r ^ c)))
    (ξ : ZMod (r ^ c) × ZMod (q ^ b)) :
    Paqbr83C3.fourier2 (swapSet86B1 A) ξ
      = Paqbr83C3.fourier2 A ξ.swap := by
  rw [Paqbr83C3.fourier2, Paqbr83C3.fourier2, swapSet86B1,
    Finset.sum_image (fun a _ b' _ hab => Prod.swap_injective hab)]
  apply Finset.sum_congr rfl
  intro a _
  rw [Paqbr83C3.char2, Paqbr83C3.char2]
  simp only [Prod.swap]
  ring

theorem selQ_swap86B1 {q r b c : ℕ} [NeZero (q ^ b)] [NeZero (r ^ c)]
    (A : Finset (ZMod (q ^ b) × ZMod (r ^ c))) :
    Paqbr84C3.selQ (swapSet86B1 A) = Paqbr84C3.selR A := by
  ext j
  rw [Paqbr84C3.mem_selQ, Paqbr84C3.mem_selR]
  constructor
  · rintro ⟨hj1, hjc, hpure⟩
    refine ⟨hj1, hjc, fun ξ hξ1 hord => ?_⟩
    have h5 := hpure ξ.swap (by simp [Prod.swap, hξ1]) (by
      simpa [Prod.swap] using hord)
    rwa [fourier2_swap86B1, Prod.swap_swap] at h5
  · rintro ⟨hj1, hjc, hpure⟩
    refine ⟨hj1, hjc, fun ξ hξ2 hord => ?_⟩
    rw [fourier2_swap86B1]
    exact hpure ξ.swap (by simp [Prod.swap, hξ2]) (by
      simpa [Prod.swap] using hord)

theorem selR_swap86B1 {q r b c : ℕ} [NeZero (q ^ b)] [NeZero (r ^ c)]
    (A : Finset (ZMod (q ^ b) × ZMod (r ^ c))) :
    Paqbr84C3.selR (swapSet86B1 A) = Paqbr84C3.selQ A := by
  ext i
  rw [Paqbr84C3.mem_selR, Paqbr84C3.mem_selQ]
  constructor
  · rintro ⟨hi1, hib, hpure⟩
    refine ⟨hi1, hib, fun ξ hξ2 hord => ?_⟩
    have h5 := hpure ξ.swap (by simp [Prod.swap, hξ2]) (by
      simpa [Prod.swap] using hord)
    rwa [fourier2_swap86B1, Prod.swap_swap] at h5
  · rintro ⟨hi1, hib, hpure⟩
    refine ⟨hi1, hib, fun ξ hξ1 hord => ?_⟩
    rw [fourier2_swap86B1]
    exact hpure ξ.swap (by simp [Prod.swap, hξ1]) (by
      simpa [Prod.swap] using hord)


/-! ## Sands' lemma implies `hMixed` (induction on `b + c`) -/

/-- **The implication chain.**  Sands' subgroup lemma ([1]
Lemma 2.4), in the finite two-primary form stated verbatim in
the hypothesis below for every pair of distinct primes and every
exponent pair, implies the exact `hMixed` shape of
84C3/85D3 at every exponent pair.  Proof: normalize
`0 ∈ A ∩ D` by translation, apply Sands, and slice
([1] Lemma 2.5) on the axis of the subgroup shore, reducing
`b + c` by one; the `r`-axis cases go through coordinate swap.
No selected-digit structure is assumed: the selected levels of
slices/divided sets are derived from the exact pure partition
(84C3) in the one-step lemmas above. -/
theorem hMixed_of_sands86B1
    (hSands : ∀ (q r : ℕ), q.Prime → r.Prime → q ≠ r →
      ∀ (b c : ℕ) [NeZero (q ^ b)] [NeZero (r ^ c)],
      ∀ A D : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
        Paqbr82D2.TilesWith A D → 0 ∈ A → 0 ∈ D →
        (∀ a ∈ A, a.1.val % q = 0) ∨ (∀ a ∈ A, a.2.val % r = 0) ∨
        (∀ d ∈ D, d.1.val % q = 0) ∨ (∀ d ∈ D, d.2.val % r = 0))
    (q r : ℕ) (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) :
    ∀ (b c : ℕ) [NeZero (q ^ b)] [NeZero (r ^ c)],
      ∀ A D : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
        Paqbr82D2.TilesWith A D →
        ∀ ξ : ZMod (q ^ b) × ZMod (r ^ c), ξ.1 ≠ 0 → ξ.2 ≠ 0 →
          (∃ i ∈ Paqbr84C3.selQ A, addOrderOf ξ.1 = q ^ i) →
          (∃ j ∈ Paqbr84C3.selR A, addOrderOf ξ.2 = r ^ j) →
          Paqbr83C3.fourier2 A ξ = 0 := by
  have key : ∀ n (q r : ℕ), q.Prime → r.Prime → q ≠ r →
      ∀ (b c : ℕ), b + c = n → ∀ [NeZero (q ^ b)] [NeZero (r ^ c)],
        ∀ A D : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
          Paqbr82D2.TilesWith A D →
          ∀ ξ : ZMod (q ^ b) × ZMod (r ^ c), ξ.1 ≠ 0 → ξ.2 ≠ 0 →
            (∃ i ∈ Paqbr84C3.selQ A, addOrderOf ξ.1 = q ^ i) →
            (∃ j ∈ Paqbr84C3.selR A, addOrderOf ξ.2 = r ^ j) →
            Paqbr83C3.fourier2 A ξ = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro q r hq hr hqr b c hbc _instb _instc A D h ξ hξ1 hξ2 hsel1 hsel2
      obtain ⟨i, hiA, hord1⟩ := hsel1
      obtain ⟨j, hjA, hord2⟩ := hsel2
      obtain ⟨hi1, hib, -⟩ := Paqbr84C3.mem_selQ.mp hiA
      obtain ⟨hj1, hjc, -⟩ := Paqbr84C3.mem_selR.mp hjA
      have hb : 1 ≤ b := by omega
      have hc : 1 ≤ c := by omega
      -- Both shores are nonempty.
      have hcard : A.card * D.card = q ^ b * r ^ c := by
        have h5 := Paqbr82D2.card_mul_of_tilesWith h
        simpa [Fintype.card_prod] using h5
      have hAne : A.Nonempty := by
        rw [← Finset.card_pos]
        rcases Nat.eq_zero_or_pos A.card with h0 | h0
        · rw [h0, zero_mul] at hcard
          exact absurd hcard.symm (Nat.pos_iff_ne_zero.mp
            (Nat.mul_pos (pow_pos hq.pos b) (pow_pos hr.pos c)))
        · exact h0
      have hDne : D.Nonempty := by
        rw [← Finset.card_pos]
        rcases Nat.eq_zero_or_pos D.card with h0 | h0
        · rw [h0, mul_zero] at hcard
          exact absurd hcard.symm (Nat.pos_iff_ne_zero.mp
            (Nat.mul_pos (pow_pos hq.pos b) (pow_pos hr.pos c)))
        · exact h0
      obtain ⟨a0, ha0⟩ := hAne
      obtain ⟨d0, hd0⟩ := hDne
      -- Normalize `0 ∈ A₁ ∩ D₁` by translation.
      set A₁ := A.image (· + (-a0)) with hA₁
      set D₁ := D.image (· + (-d0)) with hD₁
      have htile₁ : Paqbr82D2.TilesWith A₁ D₁ :=
        tilesWith_translate86B1 h (-a0) (-d0)
      have h0A₁ : 0 ∈ A₁ :=
        Finset.mem_image.mpr ⟨a0, ha0, by simp⟩
      have h0D₁ : 0 ∈ D₁ :=
        Finset.mem_image.mpr ⟨d0, hd0, by simp⟩
      have hiA₁ : i ∈ Paqbr84C3.selQ A₁ := by
        rw [hA₁, selQ_translate86B1]; exact hiA
      have hjA₁ : j ∈ Paqbr84C3.selR A₁ := by
        rw [hA₁, selR_translate86B1]; exact hjA
      -- It suffices to prove the vanishing for `A₁`.
      suffices hA₁0 : Paqbr83C3.fourier2 A₁ ξ = 0 by
        have h5 := fourier2_translate86B1 A (-a0) ξ
        rw [← hA₁, hA₁0] at h5
        exact (mul_eq_zero.mp h5.symm).resolve_left
          (char2_ne_zero86B1 (-a0) ξ)
      -- Induction hypotheses at the two smaller exponent pairs.
      haveI : NeZero (q ^ (b - 1)) := ⟨pow_ne_zero _ hq.ne_zero⟩
      haveI : NeZero (r ^ (c - 1)) := ⟨pow_ne_zero _ hr.ne_zero⟩
      have hIHq : ∀ A' D' : Finset (ZMod (q ^ (b - 1)) × ZMod (r ^ c)),
          Paqbr82D2.TilesWith A' D' →
          ∀ ξ' : ZMod (q ^ (b - 1)) × ZMod (r ^ c),
            ξ'.1 ≠ 0 → ξ'.2 ≠ 0 →
            (∃ i ∈ Paqbr84C3.selQ A', addOrderOf ξ'.1 = q ^ i) →
            (∃ j ∈ Paqbr84C3.selR A', addOrderOf ξ'.2 = r ^ j) →
            Paqbr83C3.fourier2 A' ξ' = 0 := by
        intro A' D' h' ξ' h1 h2 hs1 hs2
        haveI : NeZero (q ^ (b - 1)) := ⟨pow_ne_zero _ hq.ne_zero⟩
        exact ih (b - 1 + c) (by omega) q r hq hr hqr (b - 1) c rfl
          A' D' h' ξ' h1 h2 hs1 hs2
      have hIHr : ∀ A' D' : Finset (ZMod (r ^ (c - 1)) × ZMod (q ^ b)),
          Paqbr82D2.TilesWith A' D' →
          ∀ ξ' : ZMod (r ^ (c - 1)) × ZMod (q ^ b),
            ξ'.1 ≠ 0 → ξ'.2 ≠ 0 →
            (∃ i ∈ Paqbr84C3.selQ A', addOrderOf ξ'.1 = r ^ i) →
            (∃ j ∈ Paqbr84C3.selR A', addOrderOf ξ'.2 = q ^ j) →
            Paqbr83C3.fourier2 A' ξ' = 0 := by
        intro A' D' h' ξ' h1 h2 hs1 hs2
        haveI : NeZero (r ^ (c - 1)) := ⟨pow_ne_zero _ hr.ne_zero⟩
        exact ih (c - 1 + b) (by omega) r q hr hq (Ne.symm hqr) (c - 1) b
          rfl A' D' h' ξ' h1 h2 hs1 hs2
      rcases hSands q r hq hr hqr b c A₁ D₁ htile₁ h0A₁ h0D₁ with
        hsub | hsub | hsub | hsub
      · exact mixed_zero_of_self_subgroupQ86B1 hq hr hqr hb htile₁ hsub
          hIHq hξ1 hξ2 ⟨i, hiA₁, hord1⟩ ⟨j, hjA₁, hord2⟩
      · -- `A₁ ⊆ rG`: swap coordinates and use the `q`-axis lemma.
        have h5 := mixed_zero_of_self_subgroupQ86B1 (q := r) (r := q)
          (b := c) (c := b) hr hq (Ne.symm hqr) hc
          (tilesWith_swap86B1 htile₁)
          (A := swapSet86B1 A₁) (D := swapSet86B1 D₁)
          (fun a ha => by
            obtain ⟨a0', ha0', rfl⟩ := Finset.mem_image.mp ha
            exact hsub a0' ha0')
          hIHr (ξ := ξ.swap) hξ2 hξ1
          ⟨j, by rw [selQ_swap86B1]; exact hjA₁, hord2⟩
          ⟨i, by rw [selR_swap86B1]; exact hiA₁, hord1⟩
        rwa [fourier2_swap86B1, Prod.swap_swap] at h5
      · exact mixed_zero_of_compl_subgroupQ86B1 hq hr hqr hb htile₁ hsub
          hIHq hξ1 hξ2 ⟨i, hiA₁, hord1⟩ ⟨j, hjA₁, hord2⟩
      · -- `D₁ ⊆ rG`: swap coordinates.
        have h5 := mixed_zero_of_compl_subgroupQ86B1 (q := r) (r := q)
          (b := c) (c := b) hr hq (Ne.symm hqr) hc
          (tilesWith_swap86B1 htile₁)
          (A := swapSet86B1 A₁) (D := swapSet86B1 D₁)
          (fun a ha => by
            obtain ⟨a0', ha0', rfl⟩ := Finset.mem_image.mp ha
            exact hsub a0' ha0')
          hIHr (ξ := ξ.swap) hξ2 hξ1
          ⟨j, by rw [selQ_swap86B1]; exact hjA₁, hord2⟩
          ⟨i, by rw [selR_swap86B1]; exact hiA₁, hord1⟩
        rwa [fourier2_swap86B1, Prod.swap_swap] at h5
  intro b c _instb _instc A D h ξ hξ1 hξ2 hsel1 hsel2
  exact key (b + c) q r hq hr hqr b c rfl A D h ξ hξ1 hξ2 hsel1 hsel2

/-- **Assembly to the endpoint:** Sands' lemma alone (verbatim
hypothesis) gives the exact `hTileCM` conclusion shape, via
`hMixed_of_sands86B1` and 85D3's exact equivalence
`tileCM_iff_mixed85D3`. -/
theorem tileCM_of_sands86B1
    (hSands : ∀ (q r : ℕ), q.Prime → r.Prime → q ≠ r →
      ∀ (b c : ℕ) [NeZero (q ^ b)] [NeZero (r ^ c)],
      ∀ A D : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
        Paqbr82D2.TilesWith A D → 0 ∈ A → 0 ∈ D →
        (∀ a ∈ A, a.1.val % q = 0) ∨ (∀ a ∈ A, a.2.val % r = 0) ∨
        (∀ d ∈ D, d.1.val % q = 0) ∨ (∀ d ∈ D, d.2.val % r = 0))
    (q r : ℕ) (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (b c : ℕ) [NeZero (q ^ b)] [NeZero (r ^ c)] :
    ∀ A : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      (∃ D, Paqbr82D2.TilesWith A D) →
      ∃ I J, Paqbr83C3.CMProfile2 A I J ∧
        Paqbr83C3.ExactPureProfile2 A I J :=
  (Paqbr85D3.tileCM_iff_mixed85D3 hq hr hqr).mpr
    (hMixed_of_sands86B1 hSands q r hq hr hqr b c)

/-! ## Unconditional true subcases of `hMixed` -/

theorem fourier2_ne_zero_of_card_eq_one86B1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    {D : Finset (ZMod (q ^ b) × ZMod (r ^ c))} (hD : D.card = 1)
    (ξ : ZMod (q ^ b) × ZMod (r ^ c)) :
    Paqbr83C3.fourier2 D ξ ≠ 0 := by
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hD
  rw [hd, Paqbr83C3.fourier2, Finset.sum_singleton]
  exact char2_ne_zero86B1 d ξ

/-- `hMixed` when the complement shore is a singleton. -/
theorem mixed_zero_of_compl_card_eq_one86B1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    {A D : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr82D2.TilesWith A D) (hD : D.card = 1)
    {ξ : ZMod (q ^ b) × ZMod (r ^ c)} (hξ1 : ξ.1 ≠ 0) :
    Paqbr83C3.fourier2 A ξ = 0 := by
  have hξ : ξ ≠ 0 := fun h0 => hξ1 (by rw [h0]; rfl)
  have hprod := Paqbr84C3.fourier2_mul_eq_zero_of_tilesWith84C3 h hξ
  exact (mul_eq_zero.mp hprod).resolve_right
    (fourier2_ne_zero_of_card_eq_one86B1 hD ξ)

/-- `hMixed` when the complement shore selects no level on
either axis (T1 then forces it to be a singleton). -/
theorem mixed_zero_of_compl_sel_empty86B1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {A D : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr82D2.TilesWith A D)
    (hQ : Paqbr84C3.selQ D = ∅) (hR : Paqbr84C3.selR D = ∅)
    {ξ : ZMod (q ^ b) × ZMod (r ^ c)} (hξ1 : ξ.1 ≠ 0) :
    Paqbr83C3.fourier2 A ξ = 0 := by
  obtain ⟨-, -, hDcard, -, -, -, -⟩ :=
    Paqbr84C3.tilesWith_partition84C3 hq hr hqr h
  rw [hQ, hR] at hDcard
  simp at hDcard
  exact mixed_zero_of_compl_card_eq_one86B1 h hDcard hξ1

/-- **`hMixed` unconditionally when both exponents are `≤ 1`**
(includes the binary case `q = 2`, `b = c = 1`): the selected
levels `i, j` are then the only levels, the complement selects
nothing, and T1 forces the complement to be a singleton. -/
theorem hMixed_of_exp_le_one86B1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (hb : b ≤ 1) (hc : c ≤ 1)
    {A D : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr82D2.TilesWith A D)
    {ξ : ZMod (q ^ b) × ZMod (r ^ c)} (hξ1 : ξ.1 ≠ 0) (_hξ2 : ξ.2 ≠ 0)
    (hsel1 : ∃ i ∈ Paqbr84C3.selQ A, addOrderOf ξ.1 = q ^ i)
    (hsel2 : ∃ j ∈ Paqbr84C3.selR A, addOrderOf ξ.2 = r ^ j) :
    Paqbr83C3.fourier2 A ξ = 0 := by
  obtain ⟨i, hiA, -⟩ := hsel1
  obtain ⟨j, hjA, -⟩ := hsel2
  obtain ⟨hi1, hib, hiPure⟩ := Paqbr84C3.mem_selQ.mp hiA
  obtain ⟨hj1, hjc, hjPure⟩ := Paqbr84C3.mem_selR.mp hjA
  obtain ⟨-, -, -, -, -, hpartQ, hpartR⟩ :=
    Paqbr84C3.tilesWith_partition84C3 hq hr hqr h
  have hnotPureQD : ¬ Paqbr83C3.PureZeroQ D i := by
    rcases hpartQ i hi1 hib with ⟨-, hnot⟩ | ⟨hnot, -⟩
    · exact hnot
    · exact absurd hiPure hnot
  have hnotPureRD : ¬ Paqbr83C3.PureZeroR D j := by
    rcases hpartR j hj1 hjc with ⟨-, hnot⟩ | ⟨hnot, -⟩
    · exact hnot
    · exact absurd hjPure hnot
  have hQempty : Paqbr84C3.selQ D = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨ht1, htb, htPure⟩ := Paqbr84C3.mem_selQ.mp ht
    have hti : t = i := by omega
    subst hti
    exact hnotPureQD htPure
  have hRempty : Paqbr84C3.selR D = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨ht1, htc, htPure⟩ := Paqbr84C3.mem_selR.mp ht
    have htj : t = j := by omega
    subst htj
    exact hnotPureRD htPure
  exact mixed_zero_of_compl_sel_empty86B1 hq hr hqr h hQempty hRempty hξ1


/-! ## Regression examples (genuinely calling the theorems) -/

/-- Binary case `q = 2, r = 3`, `b = c = 1`: `A = univ`,
`D = {(0,0)}`, mixed frequency `(1, 1)` at selected levels
`(1, 1)`, through `hMixed_of_exp_le_one86B1`. -/
theorem example_binary86B1 :
    Paqbr83C3.fourier2
      (Finset.univ : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))) (1, 1) = 0 := by
  have htile : Paqbr82D2.TilesWith
      (Finset.univ : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1)))
      ({(0, 0)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))) := by
    intro z
    refine ⟨⟨⟨z, Finset.mem_univ z⟩,
      ⟨(0, 0), Finset.mem_singleton_self _⟩⟩, by simp, ?_⟩
    intro p hp
    have hd : p.2.val = (0, 0) :=
      Finset.mem_singleton.mp p.2.property
    have hp' : p.1.val = z := by
      simpa only [hd, show ((0, 0) : ZMod (2 ^ 1) × ZMod (3 ^ 1)) = 0 from rfl,
        add_zero] using hp
    apply Prod.ext <;> apply Subtype.ext
    · exact hp'
    · exact hd
  have hpureQ : Paqbr83C3.PureZeroQ
      (Finset.univ : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))) 1 := by
    intro ξ hξ2 hord
    have hξ : ξ ≠ 0 := by
      intro h0
      rw [h0] at hord
      simp at hord
    rw [Paqbr83C3.fourier2]
    exact Paqbr84C3.sum_char2_eq_zero hξ
  have hpureR : Paqbr83C3.PureZeroR
      (Finset.univ : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))) 1 := by
    intro ξ hξ1 hord
    have hξ : ξ ≠ 0 := by
      intro h0
      rw [h0] at hord
      simp at hord
    rw [Paqbr83C3.fourier2]
    exact Paqbr84C3.sum_char2_eq_zero hξ
  exact hMixed_of_exp_le_one86B1 (by norm_num) (by norm_num) (by norm_num)
    le_rfl le_rfl htile (by decide) (by decide)
    ⟨1, Paqbr84C3.mem_selQ.mpr ⟨le_rfl, le_rfl, hpureQ⟩,
      ZMod.addOrderOf_one _⟩
    ⟨1, Paqbr84C3.mem_selR.mpr ⟨le_rfl, le_rfl, hpureR⟩,
      ZMod.addOrderOf_one _⟩

/-- Noncontiguous marks: digit-box tiling of `ZMod (2^3) × ZMod (3^2)`
with `A = {0,2} × {0,3,6}` (selected levels `selQ ∋ 2`, `1,3 ∉ selQ`;
`selR ∋ 2`, `1 ∉ selR` — marks are not initial segments) and
complement `D = {0,1,4,5} × {0,1,2}`.  `A ⊆ 2G`, and the slice
tiling of Lemma 2.5 is genuinely called. -/
theorem example_noncontiguous86B1 :
    let A : Finset (ZMod (2 ^ 3) × ZMod (3 ^ 2)) :=
      {(0, 0), (2, 0), (0, 3), (2, 3), (0, 6), (2, 6)}
    let D : Finset (ZMod (2 ^ 3) × ZMod (3 ^ 2)) :=
      {(0, 0), (1, 0), (4, 0), (5, 0), (0, 1), (1, 1), (4, 1), (5, 1),
        (0, 2), (1, 2), (4, 2), (5, 2)}
    Paqbr82D2.TilesWith A D ∧
    (∀ a ∈ A, a.1.val % 2 = 0) ∧
    2 ∈ Paqbr84C3.selQ A ∧ 1 ∉ Paqbr84C3.selQ A ∧
    3 ∉ Paqbr84C3.selQ A ∧
    2 ∈ Paqbr84C3.selR A ∧ 1 ∉ Paqbr84C3.selR A ∧
    ∃ u : ZMod (3 ^ 2), (2 : ZMod (3 ^ 2)) * u = 1 ∧
      Paqbr82D2.TilesWith (sliceQ86B1 D 0 u) (divQSet86B1 A u) := by
  classical
  intro A D
  have htile : Paqbr82D2.TilesWith A D := by
    apply Paqbr82D2.tilesWith_of_injective_card <;> decide
  have hAsub : ∀ a ∈ A, a.1.val % 2 = 0 := by decide
  have hmaskQ : Paqbr84C3.maskQ A = 3 + 3 * Polynomial.X ^ 2 := by
    simp (decide := true) [A, Paqbr84C3.maskQ, Paqbr84C3.axisMask,
      Finset.sum_insert, Finset.sum_singleton]
    rw [show ((2 : ZMod (2 ^ 3))).val = 2 by decide]
    ring
  have hmaskR : Paqbr84C3.maskR A
      = 2 + 2 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 6 := by
    simp (decide := true) [A, Paqbr84C3.maskR, Paqbr84C3.axisMask,
      Finset.sum_insert, Finset.sum_singleton]
    rw [show ((3 : ZMod (3 ^ 2))).val = 3 by decide,
      show ((6 : ZMod (3 ^ 2))).val = 6 by decide]
    ring
  have h2Q : 2 ∈ Paqbr84C3.selQ A := by
    refine Paqbr84C3.mem_selQ.mpr ⟨by norm_num, by norm_num, ?_⟩
    apply (Paqbr84C3.cyclotomic_dvd_maskQ_iff (by norm_num)
      (by norm_num) (by norm_num) A).mp
    rw [hmaskQ]
    use 3
    rw [Polynomial.cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (n := 1)
      (by norm_num)]
    norm_num [Finset.sum_range_succ]
    ring
  have h1Q : 1 ∉ Paqbr84C3.selQ A := by
    intro hmem
    obtain ⟨-, -, hpure⟩ := Paqbr84C3.mem_selQ.mp hmem
    have hord4 : addOrderOf (4 : ZMod (2 ^ 3)) = 2 ^ 1 := by
      rw [show (4 : ZMod (2 ^ 3)) = 4 • (1 : ZMod (2 ^ 3)) by
        simp [nsmul_eq_mul], addOrderOf_nsmul, ZMod.addOrderOf_one]
      decide
    have h0 := hpure (4, 0) rfl hord4
    rw [Paqbr83C3.fourier2] at h0
    have hsum6 : ∑ x ∈ A, Paqbr83C3.char2 x (4, 0) = (6 : ℂ) := by
      simp (decide := true) [A, Paqbr83C3.char2, Finset.sum_insert,
        Finset.sum_singleton]
      rw [show (2 : ZMod (2 ^ 3)) * 4 = 0 by decide]
      norm_num
    rw [hsum6] at h0
    norm_num at h0
  have h3Q : 3 ∉ Paqbr84C3.selQ A := by
    intro hmem
    obtain ⟨-, -, hpure⟩ := Paqbr84C3.mem_selQ.mp hmem
    have hdvd : Polynomial.cyclotomic (2 ^ 3) ℤ ∣ Paqbr84C3.maskQ A :=
      (Paqbr84C3.cyclotomic_dvd_maskQ_iff (by norm_num)
        (by norm_num) (by norm_num) A).mpr hpure
    have hdeg := Polynomial.natDegree_le_of_dvd hdvd (by
      rw [hmaskQ]
      intro hzero
      have h5 := congrArg (Polynomial.eval 0) hzero
      norm_num at h5)
    rw [hmaskQ, Polynomial.natDegree_cyclotomic] at hdeg
    have hdeg2 : (3 + 3 * Polynomial.X ^ 2 : Polynomial ℤ).natDegree
        = 2 := by
      compute_degree!
    rw [hdeg2] at hdeg
    exact absurd hdeg (by decide)
  have h2R : 2 ∈ Paqbr84C3.selR A := by
    refine Paqbr84C3.mem_selR.mpr ⟨by norm_num, by norm_num, ?_⟩
    apply (Paqbr84C3.cyclotomic_dvd_maskR_iff (by norm_num)
      (by norm_num) (by norm_num) A).mp
    rw [hmaskR]
    use 2
    rw [Polynomial.cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (n := 1)
      (by norm_num)]
    norm_num [Finset.sum_range_succ]
    ring
  have h1R : 1 ∉ Paqbr84C3.selR A := by
    intro hmem
    obtain ⟨-, -, hpure⟩ := Paqbr84C3.mem_selR.mp hmem
    have hord3 : addOrderOf (3 : ZMod (3 ^ 2)) = 3 ^ 1 := by
      rw [show (3 : ZMod (3 ^ 2)) = 3 • (1 : ZMod (3 ^ 2)) by
        simp [nsmul_eq_mul], addOrderOf_nsmul, ZMod.addOrderOf_one]
      decide
    have h0 := hpure (0, 3) rfl hord3
    rw [Paqbr83C3.fourier2] at h0
    have hsum6 : ∑ x ∈ A, Paqbr83C3.char2 x (0, 3) = (6 : ℂ) := by
      simp (decide := true) [A, Paqbr83C3.char2, Finset.sum_insert,
        Finset.sum_singleton]
      rw [show (3 : ZMod (3 ^ 2)) * 3 = 0 by decide,
        show (6 : ZMod (3 ^ 2)) * 3 = 0 by decide]
      norm_num
    rw [hsum6] at h0
    norm_num at h0
  obtain ⟨u, hu⟩ := exists_qInv86B1 (q := 2) (r := 3) (c := 2)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨htile, hAsub, h2Q, h1Q, h3Q, h2R, h1R, u, hu, ?_⟩
  exact tilesWith_sliceQ86B1 (by norm_num) (by norm_num) (by norm_num)
    (Paqbr84D2.tilesWith_symm htile) (by norm_num) hu hAsub

#check @tilesWith_sliceQ86B1
#check @fourier2_slice_decomp86B1
#check @pureZeroQ_divQSet_iff86B1
#check @pureZeroR_divQSet_iff86B1
#check @mixed_zero_of_compl_subgroupQ86B1
#check @mixed_zero_of_self_subgroupQ86B1
#check @hMixed_of_sands86B1
#check @tileCM_of_sands86B1
#check @hMixed_of_exp_le_one86B1
#check @example_binary86B1
#check @example_noncontiguous86B1

#print axioms tilesWith_sliceQ86B1
#print axioms fourier2_slice_decomp86B1
#print axioms pureZeroQ_divQSet_iff86B1
#print axioms pureZeroR_divQSet_iff86B1
#print axioms mixed_zero_of_compl_subgroupQ86B1
#print axioms mixed_zero_of_self_subgroupQ86B1
#print axioms hMixed_of_sands86B1
#print axioms tileCM_of_sands86B1
#print axioms hMixed_of_exp_le_one86B1
#print axioms mixed_zero_of_compl_sel_empty86B1
#print axioms example_binary86B1
#print axioms example_noncontiguous86B1


end Paqbr86B1
