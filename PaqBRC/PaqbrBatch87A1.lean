module

public import Mathlib
public import PaqBRC.PaqbrBatch86C1

@[expose] public section

/-!
# Batch87 A1: actual maximal counterexample (Malikiosis reduction,
# Song–Wang §1.2), definitions, and the mask zeros provable from
# difference data

Dispatch: batch87 §A.1.  Sources verified against the originals
(2026-12-27): Song–Wang, *Fuglede's conjecture holds on
`Z_{p^a q^b}`*, arXiv:2611.38476v1, §1.2; Malikiosis, *On the
structure of spectral and tiling subsets of cyclic groups*,
Forum Math. Sigma 10 (2022), e23, DOI 10.1017/fms.2022.14,
arXiv:2005.05800.  Numbering below is Malikiosis's published
numbering, as cited by Song–Wang §1.2: Theorem 10.9, Lemma 10.3,
Proposition 10.4.  The endpoint `hTwoPrimary'` is NOT proved
here and PAQBR is not unconditional; this module formalises the
actual minimal-modulus / maximum-cardinality counterexample and
exactly those of its §1.2 properties that follow from the
interfaces already compiled (86C1 normalisation/base cases,
84C1 difference zeros, 85D2 unit invariance of Fourier zeros).
The remaining Malikiosis inputs are listed as precise residuals
at the end of this header and again at the end of the file;
none is introduced as a hypothesis Prop packaging the goal.

## Coordinate convention

Everything is in CRT coordinates `ZMod (p^a) × ZMod (q^b)`,
`p < q` distinct primes (either may be `2` when the roles are
swapped; the ordered wrapper elsewhere symmetrises), `a, b ≥ 1`,
`N = p^a q^b`.  For a set `D`, Malikiosis/Song–Wang write
`D[d] = M_D(ζ_d)`, `d ∣ N`.  In coordinates `D[d] = 0` iff
`fourier2 D ξ = 0` for any frequency `ξ` of additive order
exactly `d` (the value is the mask at a primitive `d`-th root,
and primitive roots are Galois conjugate; the zero-preservation
used below is the compiled 85D2 unit-invariance, not an appeal
to conjugacy).  The four zeros of Song–Wang §1.2(i) are, in
coordinates,

* `A[p]   : fourier2 A ((p^(a-1) : ZMod (p^a)), 0) = 0`,
* `A[q]   : fourier2 A (0, (q^(b-1) : ZMod (q^b))) = 0`,
* `B[N]   : fourier2 B (1, 1) = 0`,
* `B[q^b] : fourier2 B (0, 1) = 0`.

## Definitions (Malikiosis, coordinate form)

* `Primitive2 X`: Malikiosis Definition 5.3 (`X` not contained
  in a coset of a proper subgroup), in the equivalent form of
  his Lemma 5.4: some difference `x - x'` lies in `Z_N^*`, i.e.
  both coordinates are units.  (Lemma 5.4 is stated for
  `N = p^m q^n`; the equivalence itself is Malikiosis's, the
  coordinate transcription is ours.)
* `AbsFreeP X` / `AbsFreeQ X`: Malikiosis Definition 9.5
  (absorption-free at `p^k`, resp. `q^k`) via Definition 9.1:
  a class `X_i mod p^k` is *absorbed* mod `p^(k+1)` if it
  equals a single child class mod `p^(k+1)` (the empty class
  included), so not absorbed iff at least two children are
  nonempty — exactly Song–Wang §1.2(iii): "at least one class
  of `A` modulo `p^j` has two or more nonempty children modulo
  `p^(j+1)`", for every `0 ≤ j < a`.  In CRT coordinates the
  class mod `p^j` is read off the first coordinate.
  `AbsorptionFree2 X` is both axes (Malikiosis: absorption-free
  at every prime power dividing `N`).
* `PCycleUnion X` / `QCycleUnion X`: `X` is a union of
  `p`-cycles, resp. `q`-cycles, i.e. invariant under translation
  by the prime-order subgroup generator `(p^(a-1), 0)`, resp.
  `(0, q^(b-1))` (Song–Wang §1.2(ii): "an `ℓ`-cycle is a coset
  of the subgroup of order `ℓ`").

## What is proved here (unconditional, no supply Prop)

* `exists_maximal_counterexample87A1`: if the spectral⇒tile
  implication fails at some `p^(a₀) q^(b₀)`, `a₀, b₀ ≥ 1`, in
  the one-shore form (nonempty spectral `A` with a spectrum
  `B`, `A` nontiling), then there is such a pair at exponents
  `a, b ≥ 1` with `a + b` minimal among failures with both
  exponents `≥ 1` (hence minimal under divisibility among
  those, cf. Song–Wang §1.2 "minimal under divisibility";
  the prime-power boundary `a = 0`/`b = 0` is residual R0
  below), with `A` of **maximum cardinality** among nontiling
  spectral sets at that modulus, mate `B` nonempty,
  `2 ≤ |A| = |B| < p^a q^b`, and every nonempty spectral pair
  at strictly smaller exponent sum (both exponents `≥ 1`)
  tiling on both shores.  This genuinely consumes 86C1's base
  cases (card `1`, full card) and rank bound; it strengthens
  86C1's minimal counterexample by the maximum-cardinality
  choice (Malikiosis `Fmax(N)`, Definition 9.8) and the
  one-shore nontiling form.
* Mate maximality, conditional form: if the mate `B` is also
  nontiling then `B` is itself maximum-cardinality nontiling
  spectral at the same modulus (same card, `(B, A)` spectral).
  That `B` *is* nontiling is Malikiosis Corollary 10.7
  (via Lemma 10.5, failure of (wT1) for spectra of
  `Fmax` sets) — residual R1, not proved here.
* Mask zeros from difference data (84C1 (1.1) + 85D2 unit
  invariance): a primitive difference in the mate forces the
  `N`-zero; a pure difference of exact order `p` (resp. `q`)
  in the mate forces the `p`-zero (resp. `q`-zero); a pure
  difference `(0, unit)` in the mate forces the `q^b`-zero
  (and symmetrically `(unit, 0)` forces the `p^a`-zero).
  Hence each of `A[p], A[q], B[N], B[q^b]` follows from the
  corresponding difference existence in the opposite shore;
  that those differences exist at the maximal counterexample
  is Malikiosis Theorem 10.9(1),(3) — residual R2.
* Absorption-free in the "not all classes absorbed" form
  (Definition 9.5 literally), and translation invariance of
  primitivity.
* The index combinatorics of Song–Wang §1.2 after (1.3):
  existence of the last index `m ≤ a` with `B[N/p^j] ≠ 0`
  (given one such index and `B[q^b] = 0`, `m < a`), and of
  the initial zero-run length `k` with `1 ≤ k < K` given
  `A[p] = 0`, `A[p^K] ≠ 0`, as pure statements about the
  mask-zero predicates at the coordinate frequencies
  `(p^j, 1)` (order `N/p^j`) and `(p^(a-j), 0)` (order `p^j`).

## Residuals (exact, NOT assumed; Malikiosis inputs still needed)

* R0 (prime-power boundary): spectral⇒tile at `a = 0` or
  `b = 0` (Song–Wang §1.2: "The implication holds for the
  trivial group and for cyclic groups of prime-power order"),
  needed to upgrade `a + b`-minimality over `a, b ≥ 1` to
  minimality among all divisors and to feed reductions that
  drop an exponent to `0`.
* R1 (mate nontiling maximal): Malikiosis Corollary 10.7,
  via Lemma 10.5 ((wT1) fails for every spectrum of an
  `Fmax(N)` set at a divisibility-minimal `N`).  Without it,
  `B` nontiling — hence `B ∈ Fmax(N)` — is open here.
* R2 (Theorem 10.9(1),(3)): both shores primitive
  (Proposition 8.2 + Lemma 5.4, using minimality in all
  proper subgroups, i.e. R0-strength induction) and the
  zeros `A[p] = A[q] = B[N] = B[q^b] = 0` (Corollary 8.3,
  Proposition 10.4, Theorem 3.3(i)); also the full (10.8)
  list.  Here only the difference⇒zero implications are
  proved.
* R3 (Theorem 10.9(4), absorption-free): Lemma 9.6
  (extension by `Φ`-mask sets, Lemma 9.3/Corollary 9.4)
  plus maximality.  The extension construction is not
  formalised here.
* R4 (Theorem 10.9(2), not exclusively `p`- or `q`-cycles):
  for `A` Proposition 8.4, for the mate `B` Corollary 10.8
  (via R1/(wT1) and (T1)+(T2) for cycle unions).  Only the
  definitions are formalised here.
* R5 (existence of `m` unconditionally): Song–Wang §1.2's
  Fourier-inversion argument that `B[N/p^j] = 0` for all
  `j ≤ a` would make `B` a union of `q`-cycles,
  contradicting R4.  Here `m` is produced from an assumed
  nonzero index.
-/

namespace Paqbr87A1

open Finset

/-! ## Definitions -/

/-- **Primitive** (Malikiosis Definition 5.3, in the equivalent
difference form of his Lemma 5.4): some difference of two points
of `X` is a unit in both coordinates, i.e. lies in `Z_N^*` under
CRT. -/
def Primitive2 {p q a b : ℕ}
    (X : Finset (ZMod (p ^ a) × ZMod (q ^ b))) : Prop :=
  ∃ x ∈ X, ∃ x' ∈ X, IsUnit (x.1 - x'.1) ∧ IsUnit (x.2 - x'.2)

/-- **Absorption-free at the `p`-levels** (Malikiosis
Definitions 9.1/9.5; Song–Wang §1.2(iii)): for every
`0 ≤ j < a`, some class of `X` modulo `p^j` (read off the first
coordinate) has two nonempty children modulo `p^(j+1)`,
witnessed by two points in the same `p^j`-class but different
`p^(j+1)`-classes. -/
def AbsFreeP {p q a b : ℕ}
    (X : Finset (ZMod (p ^ a) × ZMod (q ^ b))) : Prop :=
  ∀ j : ℕ, j < a → ∃ u ∈ X, ∃ v ∈ X,
    u.1.val % p ^ j = v.1.val % p ^ j
      ∧ u.1.val % p ^ (j + 1) ≠ v.1.val % p ^ (j + 1)

/-- **Absorption-free at the `q`-levels** (second coordinate). -/
def AbsFreeQ {p q a b : ℕ}
    (X : Finset (ZMod (p ^ a) × ZMod (q ^ b))) : Prop :=
  ∀ j : ℕ, j < b → ∃ u ∈ X, ∃ v ∈ X,
    u.2.val % q ^ j = v.2.val % q ^ j
      ∧ u.2.val % q ^ (j + 1) ≠ v.2.val % q ^ (j + 1)

/-- **Absorption-free** (Malikiosis Definition 9.5): at every
prime power dividing `N = p^a q^b`, i.e. both axes. -/
def AbsorptionFree2 {p q a b : ℕ}
    (X : Finset (ZMod (p ^ a) × ZMod (q ^ b))) : Prop :=
  AbsFreeP X ∧ AbsFreeQ X

/-- **`X` is a union of `p`-cycles**: invariant under translation
by the generator `(p^(a-1), 0)` of the subgroup of order `p`
(Song–Wang §1.2(ii)). -/
def PCycleUnion {p q a b : ℕ}
    (X : Finset (ZMod (p ^ a) × ZMod (q ^ b))) : Prop :=
  ∀ y ∈ X, y + (((p ^ (a - 1) : ℕ) : ZMod (p ^ a)), 0) ∈ X

/-- **`X` is a union of `q`-cycles**: invariant under translation
by `(0, q^(b-1))`. -/
def QCycleUnion {p q a b : ℕ}
    (X : Finset (ZMod (p ^ a) × ZMod (q ^ b))) : Prop :=
  ∀ y ∈ X, y + (0, ((q ^ (b - 1) : ℕ) : ZMod (q ^ b))) ∈ X

/-! ## Unit scaling helpers -/

/-- A unit of `ZMod (p^a)` (`p` prime, `a ≥ 1`) has a natural
inverse multiplier prime to `p`: some `u` with `Nat.Coprime u p`
and `u • z = 1`.  This is the form consumed by 85D2 unit
invariance of Fourier zeros. -/
theorem exists_coprime_nsmul_eq_one_of_isUnit87A1 {p a : ℕ}
    (hp : p.Prime) (ha : 1 ≤ a) {z : ZMod (p ^ a)}
    (hz : IsUnit z) :
    ∃ u : ℕ, Nat.Coprime u p ∧ u • z = 1 := by
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  obtain ⟨w, hw⟩ := hz.exists_right_inv
  refine ⟨w.val, ?_, ?_⟩
  · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro hdvd
    have hcast : ((w.val * z.val : ℕ) : ZMod (p ^ a)) = 1 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val, mul_comm]
      exact hw
    have hcast' : ((w.val * z.val : ℕ) : ZMod (p ^ a))
        = ((1 : ℕ) : ZMod (p ^ a)) := by simpa using hcast
    have hmod : w.val * z.val ≡ 1 [MOD p ^ a] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast'
    have hmodp : w.val * z.val ≡ 1 [MOD p] :=
      Nat.ModEq.of_dvd (dvd_trans (dvd_pow_self p (by omega : a ≠ 0))
        dvd_rfl) hmod
    obtain ⟨k, hk⟩ := hdvd
    rw [hk] at hmodp
    have h0 : (p * k * z.val) % p = 0 := by
      rw [mul_assoc]
      exact Nat.mul_mod_right p _
    have h1 : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt hp.one_lt
    rw [Nat.ModEq, h0, h1] at hmodp
    exact absurd hmodp (by norm_num)
  · rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
    exact hw

/-- `0` is not a unit in `ZMod (p^a)` for `p` prime, `a ≥ 1`. -/
theorem not_isUnit_zero87A1 {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    ¬ IsUnit (0 : ZMod (p ^ a)) := by
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  intro h
  obtain ⟨w, hw⟩ := h.exists_right_inv
  rw [zero_mul] at hw
  have hval := congrArg ZMod.val hw
  rw [ZMod.val_zero] at hval
  have hpa : 1 < p ^ a :=
    Nat.one_lt_pow (by omega) hp.one_lt
  have : Fact (1 < p ^ a) := ⟨hpa⟩
  rw [ZMod.val_one] at hval
  exact absurd hval (by norm_num)

/-! ## Mask zeros from difference data

Each theorem is one of the four zeros of Song–Wang §1.2(i),
proved from the corresponding difference in the opposite shore
via 84C1's (1.1) (`fourier2_sub_eq_zero_of_spectralPair2`) and
85D2 unit invariance.  Existence of the differences at the
maximal counterexample is Malikiosis Theorem 10.9 (residual
R2); it is not assumed here as a package — the hypotheses are
the literal difference statements. -/

/-- **The `N`-zero from primitivity of the mate**: if `Y` is
primitive (Malikiosis Lemma 5.4 form) and `(X, Y)` is spectral,
then `fourier2 X (1, 1) = 0`, i.e. `X[N] = 0` in
Malikiosis/Song–Wang mask notation.  With `(X, Y) = (B, A)` this
is `B[N] = 0` from primitivity of `A`. -/
theorem fourier2_one_one_eq_zero_of_primitive87A1 {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {X Y : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (h : Paqbr83C3.SpectralPair2 X Y) (hY : Primitive2 Y) :
    Paqbr83C3.fourier2 X (1, 1) = 0 := by
  obtain ⟨y, hy, y', hy', hu1, hu2⟩ := hY
  have hyy' : y' ≠ y := by
    intro he
    rw [he, sub_self] at hu1
    exact not_isUnit_zero87A1 hp ha hu1
  have hzero := Paqbr84C1.fourier2_sub_eq_zero_of_spectralPair2
    h hy' hy hyy'
  obtain ⟨u, hu, hu1'⟩ :=
    exists_coprime_nsmul_eq_one_of_isUnit87A1 hp ha hu1
  obtain ⟨v, hv, hv1'⟩ :=
    exists_coprime_nsmul_eq_one_of_isUnit87A1 hq hb hu2
  have hscaled := Paqbr85D2.fourier2_unit_mul_eq_zero85D2
    hp hq hpq X (y - y') u v hu hv hzero
  have h1 : u • (y - y').1 = 1 := hu1'
  have h2 : v • (y - y').2 = 1 := hv1'
  rw [h1, h2] at hscaled
  exact hscaled

/-- A pure frequency `p^(a-1) * u` (`u` prime to `p`) can be
scaled by a natural prime to `p` to the canonical pure
frequency `p^(a-1)` in `ZMod (p^a)`. -/
theorem exists_coprime_nsmul_pure_eq87A1 {p a : ℕ}
    (hp : p.Prime) (ha : 1 ≤ a) {u : ℕ} (hu : Nat.Coprime u p) :
    ∃ u' : ℕ, Nat.Coprime u' p
      ∧ u' • (((p ^ (a - 1) * u : ℕ) : ZMod (p ^ a)))
        = ((p ^ (a - 1) : ℕ) : ZMod (p ^ a)) := by
  have hunit : IsUnit ((u : ℕ) : ZMod (p ^ a)) := by
    rw [ZMod.isUnit_iff_coprime]
    exact hu.pow_right a
  obtain ⟨u', hu', hu'1⟩ :=
    exists_coprime_nsmul_eq_one_of_isUnit87A1 hp ha hunit
  refine ⟨u', hu', ?_⟩
  have he : u' • (((p ^ (a - 1) * u : ℕ) : ZMod (p ^ a)))
      = ((p ^ (a - 1) : ℕ) : ZMod (p ^ a))
        * (u' • ((u : ℕ) : ZMod (p ^ a))) := by
    rw [Nat.cast_mul, nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [he, hu'1, mul_one]

/-- The canonical pure frequency `p^(a-1)` is nonzero in
`ZMod (p^a)` for `p` prime, `a ≥ 1`. -/
theorem pure_freq_ne_zero87A1 {p a : ℕ} (hp : p.Prime)
    (ha : 1 ≤ a) :
    ((p ^ (a - 1) : ℕ) : ZMod (p ^ a)) ≠ 0 := by
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_zero, ZMod.val_natCast,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right hp.one_lt
      (by omega : a - 1 < a))] at hval
  exact absurd hval (Nat.pos_iff_ne_zero.mp
    (Nat.pow_pos hp.pos))

/-- **The `p`-zero from a pure order-`p` difference in the
mate**: if `Y` contains two points differing by
`(p^(a-1) * u, 0)` with `u` prime to `p`, then
`fourier2 X ((p^(a-1) : ZMod (p^a)), 0) = 0`, i.e. `X[p] = 0`.
With `(X, Y) = (A, B)` this is `A[p] = 0` of Song–Wang
§1.2(i). -/
theorem fourier2_pureP_eq_zero_of_diff87A1 {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (ha : 1 ≤ a)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {X Y : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (h : Paqbr83C3.SpectralPair2 X Y)
    {y z : ZMod (p ^ a) × ZMod (q ^ b)} (hy : y ∈ Y) (hz : z ∈ Y)
    {u : ℕ} (hu : Nat.Coprime u p)
    (hdiff : z - y
      = (((p ^ (a - 1) * u : ℕ) : ZMod (p ^ a)), 0)) :
    Paqbr83C3.fourier2 X
      (((p ^ (a - 1) : ℕ) : ZMod (p ^ a)), 0) = 0 := by
  obtain ⟨u', hu', hscale⟩ :=
    exists_coprime_nsmul_pure_eq87A1 hp ha hu
  have hne : y ≠ z := by
    intro he
    rw [he, sub_self] at hdiff
    have h1 : (((p ^ (a - 1) * u : ℕ) : ZMod (p ^ a))) = 0 :=
      congrArg Prod.fst hdiff.symm
    rw [h1, smul_zero] at hscale
    exact pure_freq_ne_zero87A1 hp ha hscale.symm
  have hzero := Paqbr84C1.fourier2_sub_eq_zero_of_spectralPair2
    h hy hz hne
  rw [hdiff] at hzero
  have hscaled := Paqbr85D2.fourier2_unit_mul_eq_zero85D2
    hp hq hpq X
    (((p ^ (a - 1) * u : ℕ) : ZMod (p ^ a)), 0)
    u' 1 hu' (Nat.coprime_one_left q) hzero
  simp only [smul_zero] at hscaled
  rw [hscale] at hscaled
  exact hscaled

/-- **The `q`-zero from a pure order-`q` difference in the
mate**: `X[q] = 0`; with `(X, Y) = (A, B)` this is `A[q] = 0`
of Song–Wang §1.2(i). -/
theorem fourier2_pureQ_eq_zero_of_diff87A1 {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {X Y : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (h : Paqbr83C3.SpectralPair2 X Y)
    {y z : ZMod (p ^ a) × ZMod (q ^ b)} (hy : y ∈ Y) (hz : z ∈ Y)
    {v : ℕ} (hv : Nat.Coprime v q)
    (hdiff : z - y
      = (0, ((q ^ (b - 1) * v : ℕ) : ZMod (q ^ b)))) :
    Paqbr83C3.fourier2 X
      (0, ((q ^ (b - 1) : ℕ) : ZMod (q ^ b))) = 0 := by
  obtain ⟨v', hv', hscale⟩ :=
    exists_coprime_nsmul_pure_eq87A1 hq hb hv
  have hne : y ≠ z := by
    intro he
    rw [he, sub_self] at hdiff
    have h2 : (((q ^ (b - 1) * v : ℕ) : ZMod (q ^ b))) = 0 :=
      congrArg Prod.snd hdiff.symm
    rw [h2, smul_zero] at hscale
    exact pure_freq_ne_zero87A1 hq hb hscale.symm
  have hzero := Paqbr84C1.fourier2_sub_eq_zero_of_spectralPair2
    h hy hz hne
  rw [hdiff] at hzero
  have hscaled := Paqbr85D2.fourier2_unit_mul_eq_zero85D2
    hp hq hpq X
    (0, ((q ^ (b - 1) * v : ℕ) : ZMod (q ^ b)))
    1 v' (Nat.coprime_one_left p) hv' hzero
  simp only [smul_zero] at hscaled
  rw [hscale] at hscaled
  exact hscaled

/-- **The `q^b`-zero from a pure unit difference in the mate**:
if `Y` contains two points differing by `(0, w)`, `w` a unit,
then `fourier2 X (0, 1) = 0`, i.e. `X[q^b] = 0`.  With
`(X, Y) = (B, A)` this is `B[q^b] = 0` of Song–Wang §1.2(i),
from a pure `q`-axis unit difference in `A`. -/
theorem fourier2_zero_one_eq_zero_of_diff87A1 {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {X Y : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (h : Paqbr83C3.SpectralPair2 X Y)
    {y z : ZMod (p ^ a) × ZMod (q ^ b)} (hy : y ∈ Y) (hz : z ∈ Y)
    {w : ZMod (q ^ b)} (hw : IsUnit w)
    (hdiff : z - y = (0, w)) :
    Paqbr83C3.fourier2 X (0, 1) = 0 := by
  obtain ⟨v, hv, hv1⟩ :=
    exists_coprime_nsmul_eq_one_of_isUnit87A1 hq hb hw
  have hne : y ≠ z := by
    intro he
    rw [he, sub_self] at hdiff
    have h2 : w = 0 := congrArg Prod.snd hdiff.symm
    rw [h2] at hw
    exact not_isUnit_zero87A1 hq hb hw
  have hzero := Paqbr84C1.fourier2_sub_eq_zero_of_spectralPair2
    h hy hz hne
  rw [hdiff] at hzero
  have hscaled := Paqbr85D2.fourier2_unit_mul_eq_zero85D2
    hp hq hpq X (0, w) 1 v (Nat.coprime_one_left p) hv hzero
  simp only [smul_zero] at hscaled
  rw [hv1] at hscaled
  exact hscaled

/-- **The `p^a`-zero from a pure unit difference in the mate**
(symmetric to the `q^b`-zero; part of Malikiosis (10.8)). -/
theorem fourier2_one_zero_eq_zero_of_diff87A1 {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (ha : 1 ≤ a)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {X Y : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (h : Paqbr83C3.SpectralPair2 X Y)
    {y z : ZMod (p ^ a) × ZMod (q ^ b)} (hy : y ∈ Y) (hz : z ∈ Y)
    {w : ZMod (p ^ a)} (hw : IsUnit w)
    (hdiff : z - y = (w, 0)) :
    Paqbr83C3.fourier2 X (1, 0) = 0 := by
  obtain ⟨u, hu, hu1⟩ :=
    exists_coprime_nsmul_eq_one_of_isUnit87A1 hp ha hw
  have hne : y ≠ z := by
    intro he
    rw [he, sub_self] at hdiff
    have h1 : w = 0 := congrArg Prod.fst hdiff.symm
    rw [h1] at hw
    exact not_isUnit_zero87A1 hp ha hw
  have hzero := Paqbr84C1.fourier2_sub_eq_zero_of_spectralPair2
    h hy hz hne
  rw [hdiff] at hzero
  have hscaled := Paqbr85D2.fourier2_unit_mul_eq_zero85D2
    hp hq hpq X (w, 0) u 1 hu (Nat.coprime_one_left q) hzero
  simp only [smul_zero] at hscaled
  rw [hu1] at hscaled
  exact hscaled

/-! ## Absorption-free: literal Definition 9.5 form -/

/-- `AbsFreeP` is Malikiosis Definition 9.5 literally: at every
`p`-level `j < a` it is **not** the case that every class is
absorbed, absorption of a class meaning (Definition 9.1) that
any two of its points lie in the same child class mod
`p^(j+1)`. -/
theorem absFreeP_iff_not_all_absorbed87A1 {p q a b : ℕ}
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))} :
    AbsFreeP X ↔ ∀ j : ℕ, j < a →
      ¬ ∀ u ∈ X, ∀ v ∈ X,
        u.1.val % p ^ j = v.1.val % p ^ j →
        u.1.val % p ^ (j + 1) = v.1.val % p ^ (j + 1) := by
  constructor
  · intro h j hj hall
    obtain ⟨u, hu, v, hv, hsame, hdiff⟩ := h j hj
    exact hdiff (hall u hu v hv hsame)
  · intro h j hj
    by_contra hcon
    apply h j hj
    intro u hu v hv hsame
    by_contra hdiff
    exact hcon ⟨u, hu, v, hv, hsame, hdiff⟩

/-- `AbsFreeQ` in the literal not-all-absorbed form. -/
theorem absFreeQ_iff_not_all_absorbed87A1 {p q a b : ℕ}
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))} :
    AbsFreeQ X ↔ ∀ j : ℕ, j < b →
      ¬ ∀ u ∈ X, ∀ v ∈ X,
        u.2.val % q ^ j = v.2.val % q ^ j →
        u.2.val % q ^ (j + 1) = v.2.val % q ^ (j + 1) := by
  constructor
  · intro h j hj hall
    obtain ⟨u, hu, v, hv, hsame, hdiff⟩ := h j hj
    exact hdiff (hall u hu v hv hsame)
  · intro h j hj
    by_contra hcon
    apply h j hj
    intro u hu v hv hsame
    by_contra hdiff
    exact hcon ⟨u, hu, v, hv, hsame, hdiff⟩

/-- Primitivity is translation invariant (differences are). -/
theorem primitive2_translate87A1 {p q a b : ℕ}
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (h : Primitive2 X) (t : ZMod (p ^ a) × ZMod (q ^ b)) :
    Primitive2 (X.image (· + t)) := by
  classical
  obtain ⟨x, hx, x', hx', hu1, hu2⟩ := h
  refine ⟨x + t, Finset.mem_image.mpr ⟨x, hx, rfl⟩,
    x' + t, Finset.mem_image.mpr ⟨x', hx', rfl⟩, ?_, ?_⟩
  · have he : (x + t).1 - (x' + t).1 = x.1 - x'.1 := by
      simp only [Prod.fst_add]
      abel
    rw [he]; exact hu1
  · have he : (x + t).2 - (x' + t).2 = x.2 - x'.2 := by
      simp only [Prod.snd_add]
      abel
    rw [he]; exact hu2

/-! ## The actual maximal counterexample

Song–Wang §1.2: "Among the divisors of `N₀` for which the
implication fails, choose `N = p^a q^b` minimal under
divisibility. … Choose a nontiling spectral set `A` of maximum
cardinality in `Z_N`, and let `B` be a spectrum of `A`."
Malikiosis: `N ∈ S'_{p,q}` (Definition 8.1), `A ∈ Fmax(N)`
(Definition 9.8).  The formalisation below minimises `a + b`
over failures with `a, b ≥ 1` — hence divisibility-minimal
among those — and then maximises `|A|` at that modulus.  The
prime-power boundary (failure at `a = 0` or `b = 0`, excluded
in Song–Wang by the known prime-power case) is residual R0. -/

/-- **Existence of the maximal counterexample** (Song–Wang
§1.2, Malikiosis `Fmax(N)` at a minimal modulus): for distinct
primes `p < q` (in particular `p` may be `2`), if some nonempty
spectral set at some `p^(a₀) q^(b₀)`, `a₀, b₀ ≥ 1`, does not
tile, then there are exponents `a, b ≥ 1` and a spectral pair
`(A, B)` in `ZMod (p^a) × ZMod (q^b)` such that

* `A` is nonempty and nontiling, `B` is nonempty,
  `2 ≤ |A| = |B| < p^a q^b`;
* `A` has **maximum cardinality** among nontiling spectral
  sets at this modulus (Malikiosis `Fmax(N)`);
* every nonempty spectral pair at exponents `a', b' ≥ 1` with
  `a' + b' < a + b` tiles on both shores (minimality; in
  particular at every proper divisor `p^(a') q^(b')` with
  `a', b' ≥ 1`).

No primitivity, absorption-freeness, mask zero, or mate
nontiling is claimed: those are Malikiosis Theorem 10.9,
residuals R1–R4 in the module header. -/
theorem exists_maximal_counterexample87A1 {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hex : ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
      ∃ _ : NeZero (p ^ a), ∃ _ : NeZero (q ^ b),
      ∃ A B : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
        Paqbr83C3.SpectralPair2 A B ∧ A.Nonempty
          ∧ ¬ ∃ D, Paqbr82D2.TilesWith A D) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
      ∃ _ : NeZero (p ^ a), ∃ _ : NeZero (q ^ b),
      ∃ A B : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
        Paqbr83C3.SpectralPair2 A B ∧ A.Nonempty ∧ B.Nonempty
          ∧ (¬ ∃ D, Paqbr82D2.TilesWith A D)
          ∧ 2 ≤ A.card ∧ A.card < p ^ a * q ^ b
          ∧ B.card = A.card
          ∧ (∀ X : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
              X.Nonempty
                → (∃ Y, Paqbr83C3.SpectralPair2 X Y)
                → (¬ ∃ D, Paqbr82D2.TilesWith X D)
                → X.card ≤ A.card)
          ∧ ∀ a' b' : ℕ, 1 ≤ a' → 1 ≤ b' → a' + b' < a + b →
              ∀ _ : NeZero (p ^ a'), ∀ _ : NeZero (q ^ b'),
              ∀ X Y : Finset (ZMod (p ^ a') × ZMod (q ^ b')),
                Paqbr83C3.SpectralPair2 X Y → X.Nonempty →
                (∃ D, Paqbr82D2.TilesWith X D)
                  ∧ ∃ D, Paqbr82D2.TilesWith Y D := by
  classical
  -- Stage 1: minimal exponent sum among failures, `a, b ≥ 1`.
  set P : ℕ → Prop := fun n =>
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a + b = n ∧
      ∃ _ : NeZero (p ^ a), ∃ _ : NeZero (q ^ b),
      ∃ A B : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
        Paqbr83C3.SpectralPair2 A B ∧ A.Nonempty
          ∧ ¬ ∃ D, Paqbr82D2.TilesWith A D with hPdef
  have hexP : ∃ n, P n := by
    obtain ⟨a, b, ha, hb, i1, i2, A, B, hspec, hA, hfail⟩ := hex
    exact ⟨a + b, a, b, ha, hb, rfl, i1, i2, A, B, hspec, hA,
      hfail⟩
  obtain ⟨a, b, ha, hb, hab, i1, i2, A₀, B₀, hspec₀, hA₀,
    hfail₀⟩ :=
    Nat.find_spec hexP
  have hmin : ∀ m : ℕ, m < a + b → ¬ P m := by
    intro m hm
    have hlt : m < Nat.find hexP := by rw [← hab]; exact hm
    exact Nat.find_min hexP hlt
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  have : NeZero (q ^ b) := ⟨pow_ne_zero b hq.ne_zero⟩
  -- Stage 2: maximum cardinality at the minimal modulus.
  set S : Finset (Finset (ZMod (p ^ a) × ZMod (q ^ b))) :=
    Finset.univ.filter (fun X =>
      X.Nonempty ∧ (∃ Y, Paqbr83C3.SpectralPair2 X Y)
        ∧ ¬ ∃ D, Paqbr82D2.TilesWith X D) with hSdef
  have hA₀S : A₀ ∈ S := by
    rw [hSdef, Finset.mem_filter]
    exact ⟨Finset.mem_univ A₀, hA₀, ⟨B₀, hspec₀⟩, hfail₀⟩
  obtain ⟨A, hAS, hmax⟩ :=
    Finset.exists_max_image S Finset.card ⟨A₀, hA₀S⟩
  rw [hSdef, Finset.mem_filter] at hAS
  obtain ⟨-, hAne, ⟨B, hAB⟩, hAnotile⟩ := hAS
  have hBne : B.Nonempty := by
    rw [← Finset.card_pos, ← hAB.1, Finset.card_pos]
    exact hAne
  have hcard_ge : 2 ≤ A.card := by
    have hpos : 0 < A.card := Finset.card_pos.mpr hAne
    by_contra hcon
    have h1 : A.card = 1 := by omega
    exact hAnotile
      (Paqbr86C1.tiles_both_of_card_eq_one86C1 hAB h1).1
  have hcard_lt : A.card < p ^ a * q ^ b := by
    have hle : A.card ≤ p ^ a * q ^ b := by
      have h := Paqbr84C1.card_le_of_spectralPair2_rank
        hp hq (ne_of_lt hpq) hAB hAne
      rwa [← hAB.1] at h
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact absurd
        (Paqbr86C1.tiles_both_of_card_eq_full86C1 hAB heq).1
        hAnotile
    · exact hlt
  refine ⟨a, b, ha, hb, ⟨pow_ne_zero a hp.ne_zero⟩,
    ⟨pow_ne_zero b hq.ne_zero⟩, A, B, hAB, hAne, hBne,
    hAnotile, hcard_ge, hcard_lt, hAB.1.symm, ?_, ?_⟩
  · -- Maximality (Malikiosis `Fmax(N)`).
    intro X hXne hXspec hXnotile
    apply hmax
    rw [hSdef, Finset.mem_filter]
    exact ⟨Finset.mem_univ X, hXne, hXspec, hXnotile⟩
  · -- Minimality: smaller exponent sum tiles on both shores.
    intro a' b' ha' hb' hsum i1 i2 X Y hspec hXne
    have htileX : ∃ D, Paqbr82D2.TilesWith X D := by
      by_contra hcon
      exact hmin (a' + b') hsum
        ⟨a', b', ha', hb', rfl, i1, i2, X, Y, hspec, hXne, hcon⟩
    have hYne : Y.Nonempty := by
      rw [← Finset.card_pos, ← hspec.1, Finset.card_pos]
      exact hXne
    have htileY : ∃ D, Paqbr82D2.TilesWith Y D := by
      by_contra hcon
      exact hmin (a' + b') hsum
        ⟨a', b', ha', hb', rfl, i1, i2, Y, X, hspec.symm, hYne,
          hcon⟩
    exact ⟨htileX, htileY⟩

/-- **Mate maximality, conditional form**: at the maximal
counterexample, *if* the mate `B` is nontiling then `B` is
itself a maximum-cardinality nontiling spectral set at the
same modulus (same card, `(B, A)` spectral).  That `B` is
nontiling is Malikiosis Corollary 10.7 (residual R1); it does
not follow from maximality of `A` alone. -/
theorem mate_maximal_of_nontiling87A1 {p q a b : ℕ}
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hAB : Paqbr83C3.SpectralPair2 A B)
    (hmax : ∀ X : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
      X.Nonempty → (∃ Y, Paqbr83C3.SpectralPair2 X Y)
        → (¬ ∃ D, Paqbr82D2.TilesWith X D) → X.card ≤ A.card)
    (hBne : B.Nonempty)
    (hBnotile : ¬ ∃ D, Paqbr82D2.TilesWith B D) :
    (∀ X : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
      X.Nonempty → (∃ Y, Paqbr83C3.SpectralPair2 X Y)
        → (¬ ∃ D, Paqbr82D2.TilesWith X D) → X.card ≤ B.card)
      ∧ B.Nonempty ∧ (∃ Y, Paqbr83C3.SpectralPair2 B Y)
      ∧ ¬ ∃ D, Paqbr82D2.TilesWith B D := by
  refine ⟨fun X hXne hXspec hXnotile => ?_, hBne, ⟨A, hAB.symm⟩,
    hBnotile⟩
  rw [← hAB.1]
  exact hmax X hXne hXspec hXnotile

/-! ## Index combinatorics of Song–Wang §1.2 after (1.3)

`B[N/p^j]` is the mask zero at frequency `((p^j : ZMod (p^a)), 1)`
(additive order `p^(a-j) q^b = N/p^j` for `j ≤ a`); `A[p^j]` is
the mask zero at `((p^(a-j) : ZMod (p^a)), 0)`.  Song–Wang set
`m = max{j ∈ {0,…,a} : B[N/p^j] ≠ 0}`, `K = m + 1`, and `k` the
number of consecutive zeros in `A[p], A[p^2], …`, obtaining
`1 ≤ k < K ≤ a` in (1.4) from (1.3) (Malikiosis Lemma 10.3 +
Proposition 10.4, applied to `(B, A)`; that input is the next
line's, not proved here).  Below are the two pure index
extractions, with the existence of a nonzero `B[N/p^j]` as an
explicit hypothesis (Song–Wang derive it from `B` not being a
union of `q`-cycles by Fourier inversion; residual R5). -/

/-- **The last index `m`** (Song–Wang §1.2): given some
`j ≤ a` with `B[N/p^j] ≠ 0` and `B[q^b] = 0` (the `j = a`
frequency `((p^a : ZMod (p^a)), 1) = (0, 1)`), there is a
largest such `m`, and `m < a`; all later indices `m < j ≤ a`
have `B[N/p^j] = 0`. -/
theorem exists_last_nonzero_mask87A1 {p q a b : ℕ}
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    (B : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (hex : ∃ j : ℕ, j ≤ a ∧
      Paqbr83C3.fourier2 B (((p ^ j : ℕ) : ZMod (p ^ a)), 1)
        ≠ 0)
    (hqa : Paqbr83C3.fourier2 B (0, 1) = 0) :
    ∃ m : ℕ, m < a ∧
      Paqbr83C3.fourier2 B (((p ^ m : ℕ) : ZMod (p ^ a)), 1)
        ≠ 0
      ∧ ∀ j : ℕ, m < j → j ≤ a →
          Paqbr83C3.fourier2 B (((p ^ j : ℕ) : ZMod (p ^ a)), 1)
            = 0 := by
  classical
  set S : Finset ℕ := (Finset.range (a + 1)).filter (fun j =>
    Paqbr83C3.fourier2 B (((p ^ j : ℕ) : ZMod (p ^ a)), 1)
      ≠ 0) with hSdef
  have hSne : S.Nonempty := by
    obtain ⟨j, hj, hne⟩ := hex
    refine ⟨j, ?_⟩
    rw [hSdef, Finset.mem_filter]
    exact ⟨Finset.mem_range.mpr (by omega), hne⟩
  set m := S.max' hSne with hmdef
  have hmem : m ∈ S := S.max'_mem hSne
  rw [hSdef, Finset.mem_filter] at hmem
  refine ⟨m, ?_, hmem.2, ?_⟩
  · have hle : m ≤ a := by
      have := Finset.mem_range.mp hmem.1
      omega
    rcases eq_or_lt_of_le hle with heq | hlt
    · exfalso
      apply hmem.2
      rw [heq]
      have hcast : ((p ^ a : ℕ) : ZMod (p ^ a)) = 0 :=
        ZMod.natCast_self (p ^ a)
      rw [hcast]
      exact hqa
    · exact hlt
  · intro j hmj hj
    by_contra hne
    have hjS : j ∈ S := by
      rw [hSdef, Finset.mem_filter]
      exact ⟨Finset.mem_range.mpr (by omega), hne⟩
    have hle := Finset.le_max' S j hjS
    rw [← hmdef] at hle
    omega

/-- **The initial zero-run `k`** (Song–Wang (1.4)): given
`A[p] = 0` and `A[p^K] ≠ 0` with `1 ≤ K ≤ a`, there is
`1 ≤ k < K` with `A[p^j] = 0` for all `1 ≤ j ≤ k` and
`A[p^(k+1)] ≠ 0`.  (In Song–Wang, `A[p] = 0` is §1.2(i) and
`A[p^K] ≠ 0` comes from (1.3) at `j = m`; both are inputs
here, cf. residuals R2 and the Lemma 10.3/Proposition 10.4
line.) -/
theorem exists_initial_zero_run87A1 {p q a b : ℕ}
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    (A : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    {K : ℕ} (hK : 1 ≤ K) (_hKa : K ≤ a)
    (h1 : Paqbr83C3.fourier2 A
      (((p ^ (a - 1) : ℕ) : ZMod (p ^ a)), 0) = 0)
    (hKne : Paqbr83C3.fourier2 A
      (((p ^ (a - K) : ℕ) : ZMod (p ^ a)), 0) ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ k < K ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k →
        Paqbr83C3.fourier2 A
          (((p ^ (a - j) : ℕ) : ZMod (p ^ a)), 0) = 0)
      ∧ Paqbr83C3.fourier2 A
          (((p ^ (a - (k + 1)) : ℕ) : ZMod (p ^ a)), 0) ≠ 0 := by
  classical
  have hK2 : 2 ≤ K := by
    rcases eq_or_lt_of_le hK with heq | hlt
    · exfalso
      apply hKne
      rw [← heq]
      exact h1
    · omega
  set S : Finset ℕ := (Finset.range K).filter (fun k =>
    ∀ j : ℕ, 1 ≤ j → j ≤ k →
      Paqbr83C3.fourier2 A
        (((p ^ (a - j) : ℕ) : ZMod (p ^ a)), 0) = 0) with hSdef
  have h1S : 1 ∈ S := by
    rw [hSdef, Finset.mem_filter]
    refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
    intro j hj1 hjk
    have hj : j = 1 := by omega
    rw [hj]
    exact h1
  have hSne : S.Nonempty := ⟨1, h1S⟩
  set k := S.max' hSne with hkdef
  have hmem : k ∈ S := S.max'_mem hSne
  rw [hSdef, Finset.mem_filter] at hmem
  obtain ⟨hkK, hrun⟩ := hmem
  have hkK' : k < K := Finset.mem_range.mp hkK
  have hk1 : 1 ≤ k := by
    have hle := Finset.le_max' S 1 h1S
    rwa [← hkdef] at hle
  refine ⟨k, hk1, hkK', hrun, ?_⟩
  intro hnext
  rcases eq_or_lt_of_le (show k + 1 ≤ K by omega)
    with heq | hlt
  · apply hKne
    rw [← heq]
    exact hnext
  · have hmem' : k + 1 ∈ S := by
      rw [hSdef, Finset.mem_filter]
      refine ⟨Finset.mem_range.mpr hlt, ?_⟩
      intro j hj1 hjk
      rcases eq_or_lt_of_le hjk with heq | hlt'
      · rw [heq]
        exact hnext
      · exact hrun j hj1 (by omega)
    have hle := Finset.le_max' S _ hmem'
    rw [← hkdef] at hle
    omega

/-! ## Regression (genuine calls, `p = 2` included) -/

/-- Regression at `p = 2, q = 3`: the maximal-counterexample
theorem is genuinely called (its hypothesis is the failure of
the endpoint, so the regression is conditional on that
hypothesis, exactly as Song–Wang §1.2 is); `{(0,0), (1,1)}`
in `ZMod (2^1) × ZMod (3^1)` is primitive; `{(0,0), (1,0)}`
is absorption-free at the `2`-levels; the pure frequency
`2^(2-1)` is nonzero in `ZMod (2^2)`. -/
theorem regression87A1
    (hex : ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
      ∃ _ : NeZero (2 ^ a), ∃ _ : NeZero (3 ^ b),
      ∃ A B : Finset (ZMod (2 ^ a) × ZMod (3 ^ b)),
        Paqbr83C3.SpectralPair2 A B ∧ A.Nonempty
          ∧ ¬ ∃ D, Paqbr82D2.TilesWith A D) :
    (∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
      ∃ _ : NeZero (2 ^ a), ∃ _ : NeZero (3 ^ b),
      ∃ A B : Finset (ZMod (2 ^ a) × ZMod (3 ^ b)),
        Paqbr83C3.SpectralPair2 A B ∧ A.Nonempty ∧ B.Nonempty
          ∧ (¬ ∃ D, Paqbr82D2.TilesWith A D)
          ∧ 2 ≤ A.card ∧ A.card < 2 ^ a * 3 ^ b
          ∧ B.card = A.card)
      ∧ Primitive2 ({(0, 0), (1, 1)} :
          Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1)))
      ∧ AbsFreeP ({(0, 0), (1, 0)} :
          Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1)))
      ∧ ((2 ^ (2 - 1) : ℕ) : ZMod (2 ^ 2)) ≠ 0 := by
  obtain ⟨a, b, ha, hb, i1, i2, A, B, hAB, hAne, hBne,
    hAnotile, hcard_ge, hcard_lt, hcard_eq, -, -⟩ :=
    exists_maximal_counterexample87A1 (by norm_num)
      (by norm_num) (by norm_num) hex
  refine ⟨⟨a, b, ha, hb, i1, i2, A, B, hAB, hAne, hBne,
    hAnotile, hcard_ge, hcard_lt, hcard_eq⟩, ?_, ?_,
    pure_freq_ne_zero87A1 (by norm_num) (by norm_num)⟩
  · refine ⟨(1, 1), by simp, (0, 0), by simp, ?_, ?_⟩ <;>
      decide
  · intro j hj
    have hj0 : j = 0 := by omega
    refine ⟨(0, 0), by simp, (1, 0), by simp, ?_, ?_⟩ <;>
      rw [hj0] <;> decide

#check @Primitive2
#check @AbsorptionFree2
#check @PCycleUnion
#check @QCycleUnion
#check @exists_maximal_counterexample87A1
#check @mate_maximal_of_nontiling87A1
#check @fourier2_one_one_eq_zero_of_primitive87A1
#check @fourier2_pureP_eq_zero_of_diff87A1
#check @fourier2_pureQ_eq_zero_of_diff87A1
#check @fourier2_zero_one_eq_zero_of_diff87A1
#check @exists_last_nonzero_mask87A1
#check @exists_initial_zero_run87A1
#check @regression87A1

#print axioms exists_coprime_nsmul_eq_one_of_isUnit87A1
#print axioms not_isUnit_zero87A1
#print axioms fourier2_one_one_eq_zero_of_primitive87A1
#print axioms exists_coprime_nsmul_pure_eq87A1
#print axioms pure_freq_ne_zero87A1
#print axioms fourier2_pureP_eq_zero_of_diff87A1
#print axioms fourier2_pureQ_eq_zero_of_diff87A1
#print axioms fourier2_zero_one_eq_zero_of_diff87A1
#print axioms fourier2_one_zero_eq_zero_of_diff87A1
#print axioms absFreeP_iff_not_all_absorbed87A1
#print axioms absFreeQ_iff_not_all_absorbed87A1
#print axioms primitive2_translate87A1
#print axioms exists_maximal_counterexample87A1
#print axioms mate_maximal_of_nontiling87A1
#print axioms exists_last_nonzero_mask87A1
#print axioms exists_initial_zero_run87A1
#print axioms regression87A1

/-!
## Residuals restated (end of module)

Not proved here, and not assumed anywhere above: R0 prime-power
boundary spectral⇒tile; R1 mate `B` nontiling (Malikiosis
Corollary 10.7 via Lemma 10.5); R2 primitivity of both shores
and the four zeros `A[p] = A[q] = B[N] = B[q^b] = 0` as
properties of the maximal counterexample (Theorem 10.9(1),(3);
only difference⇒zero implications are proved); R3
absorption-freeness of both shores (Theorem 10.9(4) via
Lemma 9.6 extension + maximality); R4 `B` (and `A`) not
exclusively a union of `p`-cycles or of `q`-cycles
(Theorem 10.9(2), Proposition 8.4, Corollary 10.8); R5
unconditional existence of Song–Wang's index `m` (Fourier
inversion + R4).  Lemma 10.3 / Proposition 10.4 (the root
comparison (1.3)) are likewise not proved here.  The endpoint
`hTwoPrimary'` remains open; PAQBR is not unconditional.
-/

end Paqbr87A1
