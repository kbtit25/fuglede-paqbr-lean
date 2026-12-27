module

public import Mathlib
public import PaqBRC.PaqbrBatch83C3

@[expose] public section

namespace Paqbr84C3

open Polynomial Finset

/-!
# Batch84 C3: two-primary tiling → CM necessity (Coven–Meyerowitz)

Paper: `coordination/papers/paqbr/PAQBR-main.md` P0 (two-primary CM
for tiling sets, ref. [1] Coven–Meyerowitz) and
`coordination/papers/paqbr/PAQBR-terminal-reverse.md` R2/R3 (the
two-primary tiling→CM endpoint consumed by the reverse lift; R3
stages).  Distinct from Song–Wang spectral→tile (C1 line).

## Audit (existing genuine module vs legacy)

* Module-native files in `square/PaqBRC/` are exactly the batch82/83
  files (`PaqbrBatch82*.lean`, `PaqbrBatch83*.lean`); `threshold/`
  has no module files.  In that module interface the two-primary
  tiling→CM statement occurs only as the *named hypothesis*
  `hTileCM` of `Paqbr83C3.p6_forward_of_fixed_mate` /
  `paqbr_cyclic_iff_conditional`:
  `∀ A : Finset (ZMod (q^b) × ZMod (r^c)),
     (∃ D, Paqbr82D2.TilesWith A D) →
     ∃ I J, Paqbr83C3.CMProfile2 A I J ∧
       Paqbr83C3.ExactPureProfile2 A I J`.
  No module file proves it (83C2/83C3 headers record the same audit).
* Legacy (non-module, cannot be imported here) does prove the full
  scope and more: `PaqBRC.SquareBatch65A1.cm65_of_tiles`
  (`square/PaqBRC/SquareBatch65A1.lean:171`): three distinct primes
  `p q r`, arbitrary exponents `a b c` (incl. `0`, incl. prime `2`),
  `CRTBox.Tiles X → CM65 X` where `CM65 X = FiniteT1 X ∧
  FiniteT2' X`, via `ReverseT1.finiteT1_of_tiles` (T1) and
  `SquareBatch62C2.tilingT2_60_unconditional62` (T2, Hu §§2–5
  induction).  Its dependency closure is the legacy square tree
  (hundreds of files); migrating it is not this line's task and no
  wrapper is faked here.  This file therefore re-proves the
  two-primary endpoint directly in the 83C3 interface, arbitrary
  powers `b c` (not square-only), by the classical
  Coven–Meyerowitz finite-group argument: pure-order dichotomy via
  cyclotomic divisibility of the axis mask polynomials,
  `Φ_{s^k}(1) = s` valuation bounds, and exact counting against
  `|A|·|D| = q^b·r^c`.

## What is proved here (unconditional)

* Fourier product vanishing from an actual tiling
  (`fourier2_mul_eq_zero_of_tilesWith84C3`).
* Axis mask polynomials and the exact bridge
  `Φ_{q^i} ∣ maskQ A ↔ PureZeroQ A i` (`1 ≤ i ≤ b`), similarly `r`
  (Galois invariance of pure zeros is this divisibility).
* Pure-level dichotomy: each level `1 ≤ i ≤ b` is a pure zero of
  exactly one shore; `q^(selQ A).card ∣ A.card` for any set `A`.
* **T1 + exact profile + partition** (`tileCM_T1_exact84C3`,
  `tilesWith_partition84C3`): for distinct primes `q r` (either may
  be `2`) and `TilesWith A D` in `ZMod (q^b) × ZMod (r^c)`,
  `A.card = q^(selQ A).card * r^(selR A).card`, same for `D`,
  `(selQ A).card + (selQ D).card = b`,
  `(selR A).card + (selR D).card = c`, pure levels partition
  exactly between the shores, and `ExactPureProfile2 A (selQ A)
  (selR A)`.  The pure part of T2 (one axis trivial) is proved.
* Full `CMProfile2 ∧ ExactPureProfile2` (the exact `hTileCM`
  conclusion shape) unconditionally when one axis has no selected
  level (`tileCM_of_sel_empty84C3`), and in general modulo the
  single named mixed-frequency lemma below
  (`tileCM_of_mixed84C3`).

## Residual (exact, not assumed away)

Mixed T2: for a tiling `A ⊕ D`, a frequency `ξ` with both
coordinates nonzero, `addOrderOf ξ.1 = q^i`, `i ∈ selQ A`,
`addOrderOf ξ.2 = r^j`, `j ∈ selR A`, one must show
`fourier2 A ξ = 0`.  This is the Coven–Meyerowitz (T2) / Hu R3
slicing-induction step; in legacy it is
`tilingT2_60_unconditional62`.  It is stated verbatim as the
explicit hypothesis `hMixed` of `tileCM_of_mixed84C3` — not a new
supply `Prop`, and no unconditional full-scope theorem is claimed
in this module until that lemma is proved here or the legacy
closure is migrated (C2-style).
-/

/-- Selected pure `q`-levels of `A`: levels `1 ≤ i ≤ b` at which
every pure `q`-frequency of order `q^i` is a Fourier zero.  This is
the `I` of `Paqbr83C3.CMProfile2` / `ExactPureProfile2`. -/
noncomputable def selQ {q r b c : ℕ} [NeZero (q ^ b)] [NeZero (r ^ c)]
    (A : Finset (ZMod (q ^ b) × ZMod (r ^ c))) : Finset ℕ :=
  letI := Classical.decPred (Paqbr83C3.PureZeroQ A)
  (Finset.Icc 1 b).filter (Paqbr83C3.PureZeroQ A)

/-- Selected pure `r`-levels of `A`. -/
noncomputable def selR {q r b c : ℕ} [NeZero (q ^ b)] [NeZero (r ^ c)]
    (A : Finset (ZMod (q ^ b) × ZMod (r ^ c))) : Finset ℕ :=
  letI := Classical.decPred (Paqbr83C3.PureZeroR A)
  (Finset.Icc 1 c).filter (Paqbr83C3.PureZeroR A)

theorem mem_selQ {q r b c : ℕ} [NeZero (q ^ b)] [NeZero (r ^ c)]
    {A : Finset (ZMod (q ^ b) × ZMod (r ^ c))} {i : ℕ} :
    i ∈ selQ A ↔ 1 ≤ i ∧ i ≤ b ∧ Paqbr83C3.PureZeroQ A i := by
  classical
  simp only [selQ, Finset.mem_filter, Finset.mem_Icc]
  tauto

theorem mem_selR {q r b c : ℕ} [NeZero (q ^ b)] [NeZero (r ^ c)]
    {A : Finset (ZMod (q ^ b) × ZMod (r ^ c))} {j : ℕ} :
    j ∈ selR A ↔ 1 ≤ j ∧ j ≤ c ∧ Paqbr83C3.PureZeroR A j := by
  classical
  simp only [selR, Finset.mem_filter, Finset.mem_Icc]
  tauto

/-! ## Fourier product from an actual tiling -/

theorem char2_add_left {m n : ℕ} [NeZero m] [NeZero n]
    (a d ξ : ZMod m × ZMod n) :
    Paqbr83C3.char2 (a + d) ξ
      = Paqbr83C3.char2 a ξ * Paqbr83C3.char2 d ξ := by
  simp only [Paqbr83C3.char2, Prod.fst_add, Prod.snd_add, add_mul,
    AddChar.map_add_eq_mul]
  ring

theorem sum_char2_eq_zero {m n : ℕ} [NeZero m] [NeZero n]
    {ξ : ZMod m × ZMod n} (hξ : ξ ≠ 0) :
    ∑ z : ZMod m × ZMod n, Paqbr83C3.char2 z ξ = 0 := by
  have hfact : ∑ z : ZMod m × ZMod n, Paqbr83C3.char2 z ξ
      = (∑ x : ZMod m, ZMod.stdAddChar (x * ξ.1))
        * ∑ y : ZMod n, ZMod.stdAddChar (y * ξ.2) := by
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rfl
  rw [hfact]
  by_cases h1 : ξ.1 = 0
  · have h2 : ξ.2 ≠ 0 := by
      intro h2
      exact hξ (Prod.ext h1 h2)
    rw [Paqbr83C3.sum_stdAddChar_mul_eq_zero h2, mul_zero]
  · rw [Paqbr83C3.sum_stdAddChar_mul_eq_zero h1, zero_mul]

/-- **Tiling Fourier product.**  If `A ⊕ D` tiles the two-primary
group uniquely, then at every nonzero frequency at least one shore
has vanishing Fourier transform. -/
theorem fourier2_mul_eq_zero_of_tilesWith84C3 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    {A D : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr82D2.TilesWith A D)
    {ξ : ZMod (q ^ b) × ZMod (r ^ c)} (hξ : ξ ≠ 0) :
    Paqbr83C3.fourier2 A ξ * Paqbr83C3.fourier2 D ξ = 0 := by
  have hbij : Function.Bijective
      (fun a : A × D => a.1.val + a.2.val) := by
    constructor
    · intro a b hab
      obtain ⟨e, -, huniq⟩ := h (a.1.val + a.2.val)
      exact (huniq a rfl).trans (huniq b hab.symm).symm
    · intro z
      obtain ⟨a, ha, -⟩ := h z
      exact ⟨a, ha⟩
  have hprod : Paqbr83C3.fourier2 A ξ * Paqbr83C3.fourier2 D ξ
      = ∑ a : A × D, Paqbr83C3.char2 (a.1.val + a.2.val) ξ := by
    trans ∑ a ∈ A, ∑ d ∈ D, Paqbr83C3.char2 (a + d) ξ
    · rw [Paqbr83C3.fourier2, Paqbr83C3.fourier2, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro d _
      exact (char2_add_left a d ξ).symm
    · rw [Fintype.sum_prod_type]
      calc ∑ a ∈ A, ∑ d ∈ D, Paqbr83C3.char2 (a + d) ξ
          = ∑ a : A, ∑ d ∈ D, Paqbr83C3.char2 (a.val + d) ξ :=
            (Finset.sum_coe_sort A _).symm
        _ = ∑ a : A, ∑ d : D, Paqbr83C3.char2 (a.val + d.val) ξ :=
            Finset.sum_congr rfl fun a _ =>
              (Finset.sum_coe_sort D _).symm
  rw [hprod]
  have hcomp := Equiv.sum_comp (Equiv.ofBijective _ hbij)
    (fun z => Paqbr83C3.char2 z ξ)
  rw [sum_char2_eq_zero hξ] at hcomp
  simpa using hcomp


/-! ## Axis mask polynomials and the cyclotomic bridge

Pure zeros are Galois-invariant because they are exactly cyclotomic
divisibility of the axis projection mask (multiplicities retained).
This is the classical Coven–Meyerowitz mechanism; the same mechanism
is used in legacy `PrimeBudget.marks_dvd` / `ReverseT1` (audit only,
not imported). -/

/-- Axis projection mask: `∑_{a ∈ A} X^{(π a).val}` in `ℤ[X]`. -/
noncomputable def axisMask {ι : Type*} {s e : ℕ}
    (π : ι → ZMod (s ^ e)) (A : Finset ι) : ℤ[X] :=
  ∑ a ∈ A, Polynomial.X ^ ((π a).val)

/-- `q`-axis mask of `A`. -/
noncomputable def maskQ {q r b c : ℕ}
    (A : Finset (ZMod (q ^ b) × ZMod (r ^ c))) : ℤ[X] :=
  axisMask Prod.fst A

/-- `r`-axis mask of `A`. -/
noncomputable def maskR {q r b c : ℕ}
    (A : Finset (ZMod (q ^ b) × ZMod (r ^ c))) : ℤ[X] :=
  axisMask Prod.snd A

theorem axisMask_eval_one {ι : Type*} {s e : ℕ}
    (π : ι → ZMod (s ^ e)) (A : Finset ι) :
    (axisMask π A).eval 1 = A.card := by
  simp [axisMask, eval_finsetSum]

theorem aeval_axisMask {ι : Type*} {s e : ℕ} [NeZero (s ^ e)]
    (π : ι → ZMod (s ^ e)) (A : Finset ι) (ξ : ZMod (s ^ e)) :
    aeval (ZMod.stdAddChar ξ) (axisMask π A)
      = ∑ a ∈ A, ZMod.stdAddChar (π a * ξ) := by
  simp only [axisMask, map_sum, map_pow, aeval_X]
  apply Finset.sum_congr rfl
  intro a _
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  congr 2
  simp

theorem fourier2_pureQ {q r b c : ℕ} [NeZero (q ^ b)] [NeZero (r ^ c)]
    (A : Finset (ZMod (q ^ b) × ZMod (r ^ c))) (ξ1 : ZMod (q ^ b)) :
    Paqbr83C3.fourier2 A (ξ1, 0)
      = ∑ a ∈ A, ZMod.stdAddChar (a.1 * ξ1) := by
  simp [Paqbr83C3.fourier2, Paqbr83C3.char2]

theorem fourier2_pureR {q r b c : ℕ} [NeZero (q ^ b)] [NeZero (r ^ c)]
    (A : Finset (ZMod (q ^ b) × ZMod (r ^ c))) (ξ2 : ZMod (r ^ c)) :
    Paqbr83C3.fourier2 A (0, ξ2)
      = ∑ a ∈ A, ZMod.stdAddChar (a.2 * ξ2) := by
  simp [Paqbr83C3.fourier2, Paqbr83C3.char2]

/-- `stdAddChar b` is a primitive `addOrderOf b`-th root of unity. -/
theorem stdAddChar_isPrimitiveRoot84C3 {n : ℕ} [NeZero n]
    (b : ZMod n) :
    IsPrimitiveRoot (ZMod.stdAddChar b) (addOrderOf b) := by
  constructor
  · have hz : addOrderOf b • b = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_refl _)
    rw [← AddChar.map_nsmul_eq_pow, hz, AddChar.map_zero_eq_one]
  · intro m hm
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    apply ZMod.injective_stdAddChar
    rw [AddChar.map_nsmul_eq_pow, AddChar.map_zero_eq_one]
    exact hm

/-- Vanishing of the axis Fourier sum at one frequency of order
`s^i` forces `Φ_{s^i}` to divide the axis mask. -/
theorem cyclotomic_dvd_axisMask_of_sum_eq_zero {ι : Type*} {s e i : ℕ}
    [NeZero (s ^ e)] (hs : 0 < s)
    (π : ι → ZMod (s ^ e)) (A : Finset ι) {ξ : ZMod (s ^ e)}
    (hord : addOrderOf ξ = s ^ i)
    (h0 : ∑ a ∈ A, ZMod.stdAddChar (π a * ξ) = 0) :
    cyclotomic (s ^ i) ℤ ∣ axisMask π A := by
  have hζ := stdAddChar_isPrimitiveRoot84C3 ξ
  rw [hord] at hζ
  have hpos : 0 < s ^ i := pow_pos hs i
  rw [cyclotomic_eq_minpoly hζ hpos]
  exact (minpoly.isIntegrallyClosed_dvd_iff
    (hζ.isIntegral hpos) _).mp (by
      rw [aeval_axisMask]; exact h0)

/-- Conversely, `Φ_{s^i}` dividing the axis mask forces vanishing at
every frequency of order `s^i` (Galois invariance of pure zeros). -/
theorem sum_eq_zero_of_cyclotomic_dvd_axisMask {ι : Type*} {s e i : ℕ}
    [NeZero (s ^ e)] (hs : 0 < s)
    (π : ι → ZMod (s ^ e)) (A : Finset ι) {ξ : ZMod (s ^ e)}
    (hord : addOrderOf ξ = s ^ i)
    (hdvd : cyclotomic (s ^ i) ℤ ∣ axisMask π A) :
    ∑ a ∈ A, ZMod.stdAddChar (π a * ξ) = 0 := by
  have hζ := stdAddChar_isPrimitiveRoot84C3 ξ
  rw [hord] at hζ
  have hpos : 0 < s ^ i := pow_pos hs i
  rw [cyclotomic_eq_minpoly hζ hpos] at hdvd
  have h0 := (minpoly.isIntegrallyClosed_dvd_iff
    (hζ.isIntegral hpos) _).mpr hdvd
  rwa [aeval_axisMask] at h0

/-- An element of order `s^i` in `ZMod (s^e)` for `i ≤ e`, `s ≥ 1`:
the class of `s^(e-i)`. -/
theorem exists_addOrderOf_eq_pow {s e i : ℕ} [NeZero (s ^ e)]
    (hs : 0 < s) (hi : i ≤ e) :
    ∃ ξ : ZMod (s ^ e), addOrderOf ξ = s ^ i := by
  refine ⟨((s ^ (e - i) : ℕ) : ZMod (s ^ e)), ?_⟩
  have hcast : ((s ^ (e - i) : ℕ) : ZMod (s ^ e))
      = s ^ (e - i) • (1 : ZMod (s ^ e)) := by
    rw [nsmul_eq_mul, mul_one]
  rw [hcast, addOrderOf_nsmul, ZMod.addOrderOf_one]
  have hgcd : Nat.gcd (s ^ e) (s ^ (e - i)) = s ^ (e - i) :=
    Nat.gcd_eq_right_iff_dvd.mpr (pow_dvd_pow s (by omega))
  rw [hgcd, Nat.pow_div (by omega) hs, Nat.sub_sub_self hi]

/-- **Pure-zero bridge, `q`-axis:** `Φ_{q^i} ∣ maskQ A` iff `i` is a
pure zero level of `A` (`1 ≤ i ≤ b`). -/
theorem cyclotomic_dvd_maskQ_iff {q r b c i : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)] (hq : 0 < q)
    (_hi : 1 ≤ i) (hib : i ≤ b)
    (A : Finset (ZMod (q ^ b) × ZMod (r ^ c))) :
    cyclotomic (q ^ i) ℤ ∣ maskQ A ↔ Paqbr83C3.PureZeroQ A i := by
  constructor
  · intro hdvd ξ hξ2 hord
    obtain ⟨ξ1, ξ2⟩ := ξ
    simp only at hξ2
    subst hξ2
    rw [fourier2_pureQ]
    exact sum_eq_zero_of_cyclotomic_dvd_axisMask hq Prod.fst A hord hdvd
  · intro hpure
    obtain ⟨ξ1, hord⟩ := exists_addOrderOf_eq_pow hq hib
    have h0 := hpure (ξ1, 0) rfl hord
    rw [fourier2_pureQ] at h0
    exact cyclotomic_dvd_axisMask_of_sum_eq_zero hq Prod.fst A hord h0

/-- **Pure-zero bridge, `r`-axis.** -/
theorem cyclotomic_dvd_maskR_iff {q r b c j : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)] (hr : 0 < r)
    (_hj : 1 ≤ j) (hjc : j ≤ c)
    (A : Finset (ZMod (q ^ b) × ZMod (r ^ c))) :
    cyclotomic (r ^ j) ℤ ∣ maskR A ↔ Paqbr83C3.PureZeroR A j := by
  constructor
  · intro hdvd ξ hξ1 hord
    obtain ⟨ξ1, ξ2⟩ := ξ
    simp only at hξ1
    subst hξ1
    rw [fourier2_pureR]
    exact sum_eq_zero_of_cyclotomic_dvd_axisMask hr Prod.snd A hord hdvd
  · intro hpure
    obtain ⟨ξ2, hord⟩ := exists_addOrderOf_eq_pow hr hjc
    have h0 := hpure (0, ξ2) rfl hord
    rw [fourier2_pureR] at h0
    exact cyclotomic_dvd_axisMask_of_sum_eq_zero hr Prod.snd A hord h0

/-- Distinct cyclotomic polynomials are relatively prime in `ℤ[X]`
(no integral Bézout identity asserted). -/
theorem cyclotomic_isRelPrime_int84C3 {i j : ℕ} (hi : 0 < i)
    (hj : 0 < j) (hij : i ≠ j) :
    IsRelPrime (cyclotomic i ℤ) (cyclotomic j ℤ) := by
  rw [(cyclotomic.irreducible hi).isRelPrime_iff_not_dvd]
  intro h
  exact hij (cyclotomic_injective (eq_of_monic_of_associated
    (cyclotomic.monic i ℤ) (cyclotomic.monic j ℤ)
    (Irreducible.associated_of_dvd (cyclotomic.irreducible hi)
      (cyclotomic.irreducible hj) h)))

theorem eval_one_cyclotomic_prime_pow84C3 {s k : ℕ} (hs : s.Prime)
    (hk : 1 ≤ k) : (cyclotomic (s ^ k) ℤ).eval 1 = s := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have : Fact s.Prime := ⟨hs⟩
  exact eval_one_cyclotomic_prime_pow k'

/-- **Valuation bound, `q`-axis (any set):** each selected pure
`q`-level contributes one factor `q` to `|A|`, via
`∏_{i ∈ selQ A} Φ_{q^i} ∣ maskQ A` evaluated at `1`. -/
theorem pow_selQ_card_dvd_card84C3 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)] (hq : q.Prime)
    (A : Finset (ZMod (q ^ b) × ZMod (r ^ c))) :
    q ^ (selQ A).card ∣ A.card := by
  have hprod : (∏ i ∈ selQ A, cyclotomic (q ^ i) ℤ) ∣ maskQ A := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro i hi j hj hij
      apply cyclotomic_isRelPrime_int84C3 (pow_pos hq.pos _)
        (pow_pos hq.pos _)
      intro he
      exact hij (Nat.pow_right_injective hq.two_le he)
    · intro i hi
      obtain ⟨hi1, hib, hpure⟩ := mem_selQ.mp hi
      exact (cyclotomic_dvd_maskQ_iff hq.pos hi1 hib A).mpr hpure
  obtain ⟨F, hF⟩ := hprod
  have hF' := congrArg (fun f : ℤ[X] => f.eval 1) hF
  apply Int.natCast_dvd_natCast.mp
  refine ⟨F.eval 1, ?_⟩
  have heval : (∏ i ∈ selQ A, cyclotomic (q ^ i) ℤ).eval 1
      = (q : ℤ) ^ (selQ A).card := by
    rw [eval_prod]
    rw [Finset.prod_congr rfl (g := fun _ => (q : ℤ))
      (fun i hi => eval_one_cyclotomic_prime_pow84C3 hq
        (mem_selQ.mp hi).1)]
    exact Finset.prod_const (q : ℤ)
  simp only [eval_mul, heval, maskQ, axisMask_eval_one] at hF'
  push_cast
  exact hF'

/-- **Valuation bound, `r`-axis (any set).** -/
theorem pow_selR_card_dvd_card84C3 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)] (hr : r.Prime)
    (A : Finset (ZMod (q ^ b) × ZMod (r ^ c))) :
    r ^ (selR A).card ∣ A.card := by
  have hprod : (∏ j ∈ selR A, cyclotomic (r ^ j) ℤ) ∣ maskR A := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro i hi j hj hij
      apply cyclotomic_isRelPrime_int84C3 (pow_pos hr.pos _)
        (pow_pos hr.pos _)
      intro he
      exact hij (Nat.pow_right_injective hr.two_le he)
    · intro j hj
      obtain ⟨hj1, hjc, hpure⟩ := mem_selR.mp hj
      exact (cyclotomic_dvd_maskR_iff hr.pos hj1 hjc A).mpr hpure
  obtain ⟨F, hF⟩ := hprod
  have hF' := congrArg (fun f : ℤ[X] => f.eval 1) hF
  apply Int.natCast_dvd_natCast.mp
  refine ⟨F.eval 1, ?_⟩
  have heval : (∏ j ∈ selR A, cyclotomic (r ^ j) ℤ).eval 1
      = (r : ℤ) ^ (selR A).card := by
    rw [eval_prod]
    rw [Finset.prod_congr rfl (g := fun _ => (r : ℤ))
      (fun j hj => eval_one_cyclotomic_prime_pow84C3 hr
        (mem_selR.mp hj).1)]
    exact Finset.prod_const (r : ℤ)
  simp only [eval_mul, heval, maskR, axisMask_eval_one] at hF'
  push_cast
  exact hF'



/-! ## Pure-level dichotomy from a tiling -/

/-- **Pure dichotomy, `q`-axis:** in a tiling `A ⊕ D`, every level
`1 ≤ i ≤ b` is a pure zero level of at least one shore.  (Fourier
product vanishing at one primitive frequency, then Galois invariance
via the cyclotomic bridge.) -/
theorem pureZeroQ_or_of_tilesWith84C3 {q r b c i : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)] (hq : q.Prime)
    {A D : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr82D2.TilesWith A D) (hi : 1 ≤ i) (hib : i ≤ b) :
    Paqbr83C3.PureZeroQ A i ∨ Paqbr83C3.PureZeroQ D i := by
  by_cases hA : Paqbr83C3.PureZeroQ A i
  · exact Or.inl hA
  · right
    have hA' : ¬ ∀ ξ : ZMod (q ^ b) × ZMod (r ^ c), ξ.2 = 0 →
        addOrderOf ξ.1 = q ^ i → Paqbr83C3.fourier2 A ξ = 0 := hA
    push Not at hA'
    obtain ⟨ξ, hξ2, hord, hne⟩ := hA'
    have hξ : ξ ≠ 0 := by
      rintro rfl
      have h2 : 1 < q ^ i := Nat.one_lt_pow (by omega) hq.one_lt
      simp at hord
      omega
    have hprod := fourier2_mul_eq_zero_of_tilesWith84C3 h hξ
    have hD0 : Paqbr83C3.fourier2 D ξ = 0 := by
      rcases mul_eq_zero.mp hprod with h' | h'
      · exact absurd h' hne
      · exact h'
    obtain ⟨ξ1, ξ2⟩ := ξ
    simp only at hξ2
    subst hξ2
    rw [fourier2_pureQ] at hD0
    have hdvd := cyclotomic_dvd_axisMask_of_sum_eq_zero hq.pos
      Prod.fst D hord hD0
    exact (cyclotomic_dvd_maskQ_iff hq.pos hi hib D).mp hdvd

/-- **Pure dichotomy, `r`-axis.** -/
theorem pureZeroR_or_of_tilesWith84C3 {q r b c j : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)] (hr : r.Prime)
    {A D : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr82D2.TilesWith A D) (hj : 1 ≤ j) (hjc : j ≤ c) :
    Paqbr83C3.PureZeroR A j ∨ Paqbr83C3.PureZeroR D j := by
  by_cases hA : Paqbr83C3.PureZeroR A j
  · exact Or.inl hA
  · right
    have hA' : ¬ ∀ ξ : ZMod (q ^ b) × ZMod (r ^ c), ξ.1 = 0 →
        addOrderOf ξ.2 = r ^ j → Paqbr83C3.fourier2 A ξ = 0 := hA
    push Not at hA'
    obtain ⟨ξ, hξ1, hord, hne⟩ := hA'
    have hξ : ξ ≠ 0 := by
      rintro rfl
      have h2 : 1 < r ^ j := Nat.one_lt_pow (by omega) hr.one_lt
      simp at hord
      omega
    have hprod := fourier2_mul_eq_zero_of_tilesWith84C3 h hξ
    have hD0 : Paqbr83C3.fourier2 D ξ = 0 := by
      rcases mul_eq_zero.mp hprod with h' | h'
      · exact absurd h' hne
      · exact h'
    obtain ⟨ξ1, ξ2⟩ := ξ
    simp only at hξ1
    subst hξ1
    rw [fourier2_pureR] at hD0
    have hdvd := cyclotomic_dvd_axisMask_of_sum_eq_zero hr.pos
      Prod.snd D hord hD0
    exact (cyclotomic_dvd_maskR_iff hr.pos hj hjc D).mp hdvd

/-- The selected levels are exactly the pure zero levels, by
construction: `ExactPureProfile2` for `(selQ A, selR A)`, any `A`. -/
theorem exactPureProfile2_sel84C3 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (A : Finset (ZMod (q ^ b) × ZMod (r ^ c))) :
    Paqbr83C3.ExactPureProfile2 A (selQ A) (selR A) := by
  constructor
  · intro i hi hib
    rw [mem_selQ]
    constructor
    · intro hpure
      exact ⟨hi, hib, hpure⟩
    · intro hmem
      exact hmem.2.2
  · intro j hj hjc
    rw [mem_selR]
    constructor
    · intro hpure
      exact ⟨hj, hjc, hpure⟩
    · intro hmem
      exact hmem.2.2

/-! ## T1, exact partition of pure levels (Coven–Meyerowitz B1,
finite two-primary form) -/

/-- **Two-primary tiling ⇒ T1 + exact pure-level partition.**
For distinct primes `q r` (either may be `2`), arbitrary powers
`b c`, and an actual tiling `A ⊕ D` of `ZMod (q^b) × ZMod (r^c)`:
both shores satisfy the T1 cardinal identity with their selected
pure levels, the selected counts on each axis sum to the exponent,
and every pure level belongs to exactly one shore. -/
theorem tilesWith_partition84C3 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {A D : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr82D2.TilesWith A D) :
    A.card * D.card = q ^ b * r ^ c ∧
    A.card = q ^ (selQ A).card * r ^ (selR A).card ∧
    D.card = q ^ (selQ D).card * r ^ (selR D).card ∧
    (selQ A).card + (selQ D).card = b ∧
    (selR A).card + (selR D).card = c ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ b →
      (Paqbr83C3.PureZeroQ A i ∧ ¬ Paqbr83C3.PureZeroQ D i) ∨
      (¬ Paqbr83C3.PureZeroQ A i ∧ Paqbr83C3.PureZeroQ D i)) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ c →
      (Paqbr83C3.PureZeroR A j ∧ ¬ Paqbr83C3.PureZeroR D j) ∨
      (¬ Paqbr83C3.PureZeroR A j ∧ Paqbr83C3.PureZeroR D j)) := by
  classical
  have hcard : A.card * D.card = q ^ b * r ^ c := by
    have h1 := Paqbr82D2.card_mul_of_tilesWith h
    simpa [Fintype.card_prod] using h1
  -- Every level is selected on at least one shore.
  have hsubQ : Finset.Icc 1 b ⊆ selQ A ∪ selQ D := by
    intro i hi
    obtain ⟨hi1, hib⟩ := Finset.mem_Icc.mp hi
    rcases pureZeroQ_or_of_tilesWith84C3 hq h hi1 hib with hAi | hDi
    · exact Finset.mem_union_left _ (mem_selQ.mpr ⟨hi1, hib, hAi⟩)
    · exact Finset.mem_union_right _ (mem_selQ.mpr ⟨hi1, hib, hDi⟩)
  have hsubR : Finset.Icc 1 c ⊆ selR A ∪ selR D := by
    intro j hj
    obtain ⟨hj1, hjc⟩ := Finset.mem_Icc.mp hj
    rcases pureZeroR_or_of_tilesWith84C3 hr h hj1 hjc with hAj | hDj
    · exact Finset.mem_union_left _ (mem_selR.mpr ⟨hj1, hjc, hAj⟩)
    · exact Finset.mem_union_right _ (mem_selR.mpr ⟨hj1, hjc, hDj⟩)
  have hcountQ : b ≤ (selQ A).card + (selQ D).card := by
    calc b = (Finset.Icc 1 b).card := by
            rw [Nat.card_Icc]; omega
      _ ≤ (selQ A ∪ selQ D).card := Finset.card_le_card hsubQ
      _ ≤ (selQ A).card + (selQ D).card := Finset.card_union_le _ _
  have hcountR : c ≤ (selR A).card + (selR D).card := by
    calc c = (Finset.Icc 1 c).card := by
            rw [Nat.card_Icc]; omega
      _ ≤ (selR A ∪ selR D).card := Finset.card_le_card hsubR
      _ ≤ (selR A).card + (selR D).card := Finset.card_union_le _ _
  -- T1 right-hand sides divide the shore cardinals.
  set U := q ^ (selQ A).card * r ^ (selR A).card with hU
  set V := q ^ (selQ D).card * r ^ (selR D).card with hV
  have hcop : ∀ m n : ℕ, Nat.Coprime (q ^ m) (r ^ n) :=
    fun m n => ((Nat.coprime_primes hq hr).mpr hqr).pow m n
  have hUdvd : U ∣ A.card :=
    (hcop _ _).mul_dvd_of_dvd_of_dvd
      (pow_selQ_card_dvd_card84C3 hq A)
      (pow_selR_card_dvd_card84C3 hr A)
  have hVdvd : V ∣ D.card :=
    (hcop _ _).mul_dvd_of_dvd_of_dvd
      (pow_selQ_card_dvd_card84C3 hq D)
      (pow_selR_card_dvd_card84C3 hr D)
  -- The group order divides `U * V` by the counting bounds.
  have hUV : q ^ b * r ^ c ∣ U * V := by
    obtain ⟨u, hu⟩ : q ^ b ∣ q ^ (selQ A).card * q ^ (selQ D).card := by
      rw [← pow_add]
      exact pow_dvd_pow q hcountQ
    obtain ⟨v, hv⟩ : r ^ c ∣ r ^ (selR A).card * r ^ (selR D).card := by
      rw [← pow_add]
      exact pow_dvd_pow r hcountR
    refine ⟨u * v, ?_⟩
    calc U * V = (q ^ (selQ A).card * q ^ (selQ D).card)
            * (r ^ (selR A).card * r ^ (selR D).card) := by
            rw [hU, hV]; ring
      _ = q ^ b * r ^ c * (u * v) := by rw [hu, hv]; ring
  have hUVeq : U * V = A.card * D.card :=
    Nat.dvd_antisymm (Nat.mul_dvd_mul hUdvd hVdvd)
      (by rw [hcard]; exact hUV)
  obtain ⟨u, hu⟩ := hUdvd
  obtain ⟨v, hv⟩ := hVdvd
  have hUpos : 0 < U := by
    rw [hU]; exact Nat.mul_pos (pow_pos hq.pos _) (pow_pos hr.pos _)
  have hVpos : 0 < V := by
    rw [hV]; exact Nat.mul_pos (pow_pos hq.pos _) (pow_pos hr.pos _)
  have huv : u * v = 1 := by
    have h' : U * V * (u * v) = U * V * 1 := by
      calc U * V * (u * v) = (U * u) * (V * v) := by ring
        _ = A.card * D.card := by rw [← hu, ← hv]
        _ = U * V * 1 := by rw [← hUVeq, mul_one]
    exact Nat.mul_left_cancel (Nat.mul_pos hUpos hVpos) h'
  have hu1 : u = 1 := Nat.dvd_one.mp ⟨v, huv.symm⟩
  have hv1 : v = 1 := Nat.dvd_one.mp ⟨u, by rw [mul_comm]; exact huv.symm⟩
  have hAcard : A.card = U := by rw [hu, hu1, mul_one]
  have hDcard : D.card = V := by rw [hv, hv1, mul_one]
  -- Per-axis counts are exact.
  have hUVform : U * V
      = q ^ ((selQ A).card + (selQ D).card)
        * r ^ ((selR A).card + (selR D).card) := by
    rw [hU, hV, pow_add, pow_add]; ring
  have hgroup : U * V = q ^ b * r ^ c := by rw [hUVeq, hcard]
  have eQ : (selQ A).card + (selQ D).card = b := by
    apply le_antisymm _ hcountQ
    have hdvd : q ^ ((selQ A).card + (selQ D).card) ∣ q ^ b * r ^ c := by
      refine ⟨r ^ ((selR A).card + (selR D).card), ?_⟩
      rw [← hgroup, hUVform]
    exact (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp
      ((hcop _ c).dvd_of_dvd_mul_right hdvd)
  have eR : (selR A).card + (selR D).card = c := by
    apply le_antisymm _ hcountR
    have hdvd : r ^ ((selR A).card + (selR D).card) ∣ r ^ c * q ^ b := by
      refine ⟨q ^ ((selQ A).card + (selQ D).card), ?_⟩
      rw [mul_comm (r ^ c) (q ^ b), ← hgroup, hUVform, mul_comm]
    have hcop' : Nat.Coprime (r ^ ((selR A).card + (selR D).card))
        (q ^ b) :=
      ((Nat.coprime_primes hr hq).mpr (Ne.symm hqr)).pow _ _
    exact (Nat.pow_dvd_pow_iff_le_right hr.one_lt).mp
      (hcop'.dvd_of_dvd_mul_right hdvd)
  -- No level is selected on both shores.
  have hnotbothQ : ∀ i : ℕ, 1 ≤ i → i ≤ b →
      ¬ (Paqbr83C3.PureZeroQ A i ∧ Paqbr83C3.PureZeroQ D i) := by
    intro i hi hib hboth
    have hcardle := Finset.card_le_card hsubQ
    rw [Nat.card_Icc] at hcardle
    have hunion := Finset.card_union_add_card_inter (selQ A) (selQ D)
    have hinter : 1 ≤ (selQ A ∩ selQ D).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_inter.mpr
        ⟨mem_selQ.mpr ⟨hi, hib, hboth.1⟩,
         mem_selQ.mpr ⟨hi, hib, hboth.2⟩⟩⟩
    omega
  have hnotbothR : ∀ j : ℕ, 1 ≤ j → j ≤ c →
      ¬ (Paqbr83C3.PureZeroR A j ∧ Paqbr83C3.PureZeroR D j) := by
    intro j hj hjc hboth
    have hcardle := Finset.card_le_card hsubR
    rw [Nat.card_Icc] at hcardle
    have hunion := Finset.card_union_add_card_inter (selR A) (selR D)
    have hinter : 1 ≤ (selR A ∩ selR D).card :=
      Finset.card_pos.mpr ⟨j, Finset.mem_inter.mpr
        ⟨mem_selR.mpr ⟨hj, hjc, hboth.1⟩,
         mem_selR.mpr ⟨hj, hjc, hboth.2⟩⟩⟩
    omega
  refine ⟨hcard, hAcard, hDcard, eQ, eR, ?_, ?_⟩
  · intro i hi hib
    rcases pureZeroQ_or_of_tilesWith84C3 hq h hi hib with hAi | hDi
    · exact Or.inl ⟨hAi, fun hDi => hnotbothQ i hi hib ⟨hAi, hDi⟩⟩
    · exact Or.inr ⟨fun hAi => hnotbothQ i hi hib ⟨hAi, hDi⟩, hDi⟩
  · intro j hj hjc
    rcases pureZeroR_or_of_tilesWith84C3 hr h hj hjc with hAj | hDj
    · exact Or.inl ⟨hAj, fun hDj => hnotbothR j hj hjc ⟨hAj, hDj⟩⟩
    · exact Or.inr ⟨fun hAj => hnotbothR j hj hjc ⟨hAj, hDj⟩, hDj⟩

/-- **T1 + exact profile, `hTileCM`-shaped existential form**
(unconditional): a two-primary tile has selected levels `I J`
with the T1 cardinal identity and exact pure profile.  The mixed
part of T2 is the residual named in the header. -/
theorem tileCM_T1_exact84C3 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {A : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (hA : ∃ D, Paqbr82D2.TilesWith A D) :
    ∃ I J, I ⊆ Finset.Icc 1 b ∧ J ⊆ Finset.Icc 1 c ∧
      A.card = q ^ I.card * r ^ J.card ∧
      Paqbr83C3.ExactPureProfile2 A I J := by
  obtain ⟨D, hD⟩ := hA
  obtain ⟨-, hAcard, -⟩ := tilesWith_partition84C3 hq hr hqr hD
  refine ⟨selQ A, selR A, ?_, ?_, hAcard, exactPureProfile2_sel84C3 A⟩
  · intro i hi
    obtain ⟨hi1, hib, -⟩ := mem_selQ.mp hi
    exact Finset.mem_Icc.mpr ⟨hi1, hib⟩
  · intro j hj
    obtain ⟨hj1, hjc, -⟩ := mem_selR.mp hj
    exact Finset.mem_Icc.mpr ⟨hj1, hjc⟩

/-! ## CM assembly: pure T2 proved, mixed T2 the named residual -/

/-- **CM profile from the mixed-frequency lemma.**  All of
`CMProfile2 A (selQ A) (selR A)` except mixed frequencies (both
coordinates nonzero at selected levels) is proved here; that case
is exactly the explicit hypothesis `hMixed`. -/
theorem cmProfile2_of_mixed84C3 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {A D : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr82D2.TilesWith A D)
    (hMixed : ∀ ξ : ZMod (q ^ b) × ZMod (r ^ c), ξ.1 ≠ 0 → ξ.2 ≠ 0 →
      (∃ i ∈ selQ A, addOrderOf ξ.1 = q ^ i) →
      (∃ j ∈ selR A, addOrderOf ξ.2 = r ^ j) →
      Paqbr83C3.fourier2 A ξ = 0) :
    Paqbr83C3.CMProfile2 A (selQ A) (selR A) ∧
    Paqbr83C3.ExactPureProfile2 A (selQ A) (selR A) := by
  obtain ⟨-, hAcard, -⟩ := tilesWith_partition84C3 hq hr hqr h
  refine ⟨⟨?_, ?_, hAcard, ?_⟩, exactPureProfile2_sel84C3 A⟩
  · intro i hi
    obtain ⟨hi1, hib, -⟩ := mem_selQ.mp hi
    exact Finset.mem_Icc.mpr ⟨hi1, hib⟩
  · intro j hj
    obtain ⟨hj1, hjc, -⟩ := mem_selR.mp hj
    exact Finset.mem_Icc.mpr ⟨hj1, hjc⟩
  · intro ξ hξ h1 h2
    -- Coordinate zero / nonzero from the order conditions.
    have hξ1cases : ξ.1 = 0 ∨ ∃ i ∈ selQ A, addOrderOf ξ.1 = q ^ i := by
      rcases h1 with hord | hsel
      · left
        have hd : addOrderOf ξ.1 ∣ 1 := by rw [hord]
        have hns := addOrderOf_dvd_iff_nsmul_eq_zero.mp hd
        simpa using hns
      · exact Or.inr hsel
    have hξ2cases : ξ.2 = 0 ∨ ∃ j ∈ selR A, addOrderOf ξ.2 = r ^ j := by
      rcases h2 with hord | hsel
      · left
        have hd : addOrderOf ξ.2 ∣ 1 := by rw [hord]
        have hns := addOrderOf_dvd_iff_nsmul_eq_zero.mp hd
        simpa using hns
      · exact Or.inr hsel
    rcases hξ1cases with hξ1 | ⟨i, hi, hord1⟩
    · rcases hξ2cases with hξ2 | ⟨j, hj, hord2⟩
      · exact absurd (Prod.ext hξ1 hξ2) hξ
      · exact (mem_selR.mp hj).2.2 ξ hξ1 hord2
    · rcases hξ2cases with hξ2 | ⟨j, hj, hord2⟩
      · exact (mem_selQ.mp hi).2.2 ξ hξ2 hord1
      · have hξ1ne : ξ.1 ≠ 0 := by
          intro h0
          have h2' : 1 < q ^ i :=
            Nat.one_lt_pow (show i ≠ 0 by
              have := (mem_selQ.mp hi).1; omega) hq.one_lt
          rw [h0] at hord1
          simp at hord1
          omega
        have hξ2ne : ξ.2 ≠ 0 := by
          intro h0
          have h2' : 1 < r ^ j :=
            Nat.one_lt_pow (show j ≠ 0 by
              have := (mem_selR.mp hj).1; omega) hr.one_lt
          rw [h0] at hord2
          simp at hord2
          omega
        exact hMixed ξ hξ1ne hξ2ne ⟨i, hi, hord1⟩ ⟨j, hj, hord2⟩

/-- **The exact `hTileCM` conclusion of Batch83 C3**, modulo the
single named mixed-frequency lemma `hMixed` (Coven–Meyerowitz T2 /
Hu R3 slicing induction; legacy `tilingT2_60_unconditional62`).
Everything else — T1, exact profile, pure T2, partition — is
proved unconditionally above. -/
theorem tileCM_of_mixed84C3 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (hMixed : ∀ A D : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      Paqbr82D2.TilesWith A D →
      ∀ ξ : ZMod (q ^ b) × ZMod (r ^ c), ξ.1 ≠ 0 → ξ.2 ≠ 0 →
        (∃ i ∈ selQ A, addOrderOf ξ.1 = q ^ i) →
        (∃ j ∈ selR A, addOrderOf ξ.2 = r ^ j) →
        Paqbr83C3.fourier2 A ξ = 0)
    (A : Finset (ZMod (q ^ b) × ZMod (r ^ c)))
    (hA : ∃ D, Paqbr82D2.TilesWith A D) :
    ∃ I J, Paqbr83C3.CMProfile2 A I J ∧
      Paqbr83C3.ExactPureProfile2 A I J := by
  obtain ⟨D, hD⟩ := hA
  exact ⟨selQ A, selR A,
    cmProfile2_of_mixed84C3 hq hr hqr hD (hMixed A D hD)⟩

/-- **Unconditional full CM when one axis has no selected level**
(the mixed case is then vacuous). -/
theorem tileCM_of_sel_empty84C3 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {A D : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr82D2.TilesWith A D)
    (hempty : selQ A = ∅ ∨ selR A = ∅) :
    ∃ I J, Paqbr83C3.CMProfile2 A I J ∧
      Paqbr83C3.ExactPureProfile2 A I J := by
  refine ⟨selQ A, selR A, cmProfile2_of_mixed84C3 hq hr hqr h ?_⟩
  intro ξ _ _ hsel1 hsel2
  rcases hempty with hQ | hR
  · obtain ⟨i, hi, -⟩ := hsel1
    rw [hQ] at hi
    exact absurd hi (Finset.notMem_empty i)
  · obtain ⟨j, hj, -⟩ := hsel2
    rw [hR] at hj
    exact absurd hj (Finset.notMem_empty j)

/-! ## Regression examples (genuinely calling the theorems) -/

/-- Concrete tiling of `ZMod 2 × ZMod 3`: `A = {(0,0), (1,0)}`,
`D = {(0,0), (0,1), (0,2)}`. -/
theorem example_tiles84C3 :
    Paqbr82D2.TilesWith
      ({(0, 0), (1, 0)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1)))
      ({(0, 0), (0, 1), (0, 2)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))) := by
  apply Paqbr82D2.tilesWith_of_injective_card
  · intro a b hab
    obtain ⟨⟨a1, ha1⟩, ⟨a2, ha2⟩⟩ := a
    obtain ⟨⟨b1, hb1⟩, ⟨b2, hb2⟩⟩ := b
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 ha2 hb1 hb2
    rcases ha1 with rfl | rfl <;> rcases ha2 with rfl | rfl | rfl <;>
      rcases hb1 with rfl | rfl <;> rcases hb2 with rfl | rfl | rfl <;>
      revert hab <;> decide +revert
  · rw [Fintype.card_prod, ZMod.card, ZMod.card]
    decide

/-- T1 for the example: `2 = 2 ^ I.card * 3 ^ J.card` with exact
pure profile, from `tileCM_T1_exact84C3`. -/
theorem example_T1_84C3 :
    ∃ I J, (2 : ℕ) = 2 ^ I.card * 3 ^ J.card ∧
      Paqbr83C3.ExactPureProfile2
        ({(0, 0), (1, 0)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))) I J := by
  obtain ⟨I, J, -, -, hcard, hexact⟩ :=
    tileCM_T1_exact84C3 (by norm_num) (by norm_num) (by norm_num)
      ⟨_, example_tiles84C3⟩
  exact ⟨I, J, by simpa using hcard, hexact⟩

/-- The example has no selected `r`-level: at `ξ = (0, 1)` the
Fourier transform is `2 ≠ 0`. -/
theorem example_selR_empty84C3 :
    selR ({(0, 0), (1, 0)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1)))
      = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  obtain ⟨hj1, hjc, hpure⟩ := mem_selR.mp hj
  have hjj : j = 1 := by omega
  subst hjj
  have h0 := hpure (0, 1) rfl (ZMod.addOrderOf_one _)
  rw [fourier2_pureR] at h0
  norm_num [Finset.sum_insert, Finset.sum_singleton] at h0

/-- Full CM profile for the example, unconditional via
`tileCM_of_sel_empty84C3`. -/
theorem example_CM84C3 :
    ∃ I J, Paqbr83C3.CMProfile2
        ({(0, 0), (1, 0)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))) I J ∧
      Paqbr83C3.ExactPureProfile2
        ({(0, 0), (1, 0)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))) I J :=
  tileCM_of_sel_empty84C3 (by norm_num) (by norm_num) (by norm_num)
    example_tiles84C3 (Or.inr example_selR_empty84C3)

#check @fourier2_mul_eq_zero_of_tilesWith84C3
#check @cyclotomic_dvd_maskQ_iff
#check @cyclotomic_dvd_maskR_iff
#check @pow_selQ_card_dvd_card84C3
#check @pureZeroQ_or_of_tilesWith84C3
#check @tilesWith_partition84C3
#check @tileCM_T1_exact84C3
#check @cmProfile2_of_mixed84C3
#check @tileCM_of_mixed84C3
#check @tileCM_of_sel_empty84C3
#check @example_T1_84C3
#check @example_CM84C3

#print axioms fourier2_mul_eq_zero_of_tilesWith84C3
#print axioms cyclotomic_dvd_maskQ_iff
#print axioms pow_selQ_card_dvd_card84C3
#print axioms pureZeroQ_or_of_tilesWith84C3
#print axioms tilesWith_partition84C3
#print axioms tileCM_T1_exact84C3
#print axioms cmProfile2_of_mixed84C3
#print axioms tileCM_of_mixed84C3
#print axioms tileCM_of_sel_empty84C3
#print axioms example_CM84C3


end Paqbr84C3
