module

public import Mathlib
public import PaqBRC.PaqbrBatch83C2
public import PaqBRC.PaqbrBatch83C3

@[expose] public section

namespace Paqbr84D2

open Finset Polynomial

/-!
# Batch84 D2: R2 actual CM lift and D3 top integration (conditional)

Paper: `coordination/papers/paqbr/PAQBR-terminal-reverse.md` R2 and
`PAQBR-main.md` P6/top.  Assembly layer after R1 (Batch83C2
`terminal_common_complement83C2`, whose conclusion shape is consumed
through `r1_data_of_terminal83C2`; R1 suppliers `hrect`/`hCcard`/shore
choice are the parallel D1 line).

## What is proved here (unconditional, given the named inputs)
* Fourier product of an actual tiling in `H = C_{q^b} × C_{r^c}`
  vanishes at every nonzero frequency (`fourier2_mul_of_tilesWith`).
* Pure-zero levels are detected by the actual integer marginal
  polynomial: vanishing at one primitive pure frequency iff vanishing
  at all, via `Φ_{q^i} ∣ maskPolyQ` over `ℚ`
  (`cyclotomic_dvd_maskPolyQ`, `pureZeroQ_of_fourier_eq_zero`), and
  selected pure levels contribute cardinal divisibility
  `q ^ I.card ∣ X.card` by evaluating the product of distinct
  cyclotomic factors at `1` (`pow_card_dvd_card_of_pureZerosQ`, and
  the `r`-axis analogue).
* Complementary horizontal factor profiles exactly partition the
  available pure orders: `D ⊕ C = H`, both CM with exact pure
  profiles, implies `C`'s profile is precisely the complement of
  `D`'s (`profile_complement_of_tilesWith`).  Hence every chart
  `C_j` against the common `D` has the same pure profile, the
  complement of `D`'s (`same_profile_of_common_complement`).
* Mixed modes lift chart by chart; pure `s` marker from equal chart
  sizes (`fourier3_chartSet_mixed_zero`,
  `fourier3_chartSet_pure_s_zero`, `cmProfile3_of_charts`).
* Graph shore `P` (disjoint slices, union `D`) is CM with profile
  `(∅, I_D, J_D)` (`cmProfile3_graph`).
* Standard actual digit spectrum from CM T1/T2 (`digitSpectrum`,
  `spectralPair3_digitSpectrum_of_cmProfile3`): digit cardinality
  exact, difference orders `1` or selected pure, column
  orthogonality is T2, row orthogonality from the square matrix.
* R2 assembly (`reverse_of_r1_data`): R1 data plus genuine
  two-primary tiling→CM for `D` and the `C_j` (named hypothesis, not
  proved here) gives both shores CM and spectral.
* D3 top (`paqbr_cyclic_iff_conditional84D2`): 83C3 conditional
  cyclic iff with `hReverse` replaced by the R1-data supplier
  `hR1`; reverse then proved from `hTileCM`.  Other endpoints
  verbatim.  Final top remains **conditional**.

## Residuals (explicit)
* Genuine two-primary tiling→CM (`hTileCM`): consumed, not proved.
* R1 suppliers producing `hR1` data (D1 line).  `hR1` is stated as a
  hypothesis, not packaged as a new supply `Prop`.
-/

/-! ## Character algebra and Fourier product of a tiling -/

theorem char2_add_left {m n : ℕ} [NeZero m] [NeZero n]
    (x y ξ : ZMod m × ZMod n) :
    Paqbr83C3.char2 (x + y) ξ
      = Paqbr83C3.char2 x ξ * Paqbr83C3.char2 y ξ := by
  simp only [Paqbr83C3.char2, Prod.fst_add, Prod.snd_add, add_mul,
    AddChar.map_add_eq_mul]
  ring

theorem star_stdAddChar {N : ℕ} [NeZero N] (t : ZMod N) :
    star (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
  have h1 : ZMod.stdAddChar (-t) * ZMod.stdAddChar t = 1 := by
    rw [← AddChar.map_add_eq_mul]
    simp
  have h2 : star (ZMod.stdAddChar t) * ZMod.stdAddChar t = 1 := by
    rw [Complex.star_def, Complex.conj_mul']
    simp [ZMod.stdAddChar_apply]
  exact mul_right_cancel₀ (by
    intro hc
    rw [hc, mul_zero] at h2
    exact one_ne_zero h2.symm) (h2.trans h1.symm)

theorem char2_neg_left {m n : ℕ} [NeZero m] [NeZero n]
    (x ξ : ZMod m × ZMod n) :
    Paqbr83C3.char2 (-x) ξ = star (Paqbr83C3.char2 x ξ) := by
  simp only [Paqbr83C3.char2, Prod.fst_neg, Prod.snd_neg, neg_mul,
    star_mul, star_stdAddChar]
  ring

theorem char3_add_left {s m n : ℕ} [NeZero s] [NeZero m] [NeZero n]
    (x y ξ : ZMod s × (ZMod m × ZMod n)) :
    Paqbr83C3.char3 (x + y) ξ
      = Paqbr83C3.char3 x ξ * Paqbr83C3.char3 y ξ := by
  simp only [Paqbr83C3.char3, Prod.fst_add, Prod.snd_add, add_mul,
    AddChar.map_add_eq_mul, char2_add_left]
  ring

theorem char3_neg_left {s m n : ℕ} [NeZero s] [NeZero m] [NeZero n]
    (x ξ : ZMod s × (ZMod m × ZMod n)) :
    Paqbr83C3.char3 (-x) ξ = star (Paqbr83C3.char3 x ξ) := by
  simp only [Paqbr83C3.char3, Prod.fst_neg, Prod.snd_neg, neg_mul,
    star_mul, star_stdAddChar, char2_neg_left]
  ring

/-- Sum of a nontrivial two-axis character over `H` vanishes. -/
theorem sum_char2_eq_zero {m n : ℕ} [NeZero m] [NeZero n]
    {ξ : ZMod m × ZMod n} (hξ : ξ ≠ 0) :
    ∑ z : ZMod m × ZMod n, Paqbr83C3.char2 z ξ = 0 := by
  rw [Fintype.sum_prod_type]
  have hfac : ∀ a : ZMod m,
      ∑ b : ZMod n, Paqbr83C3.char2 (a, b) ξ
        = ZMod.stdAddChar (a * ξ.1)
          * ∑ b : ZMod n, ZMod.stdAddChar (b * ξ.2) := by
    intro a
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rfl
  rw [Finset.sum_congr rfl (fun a _ => hfac a), ← Finset.sum_mul]
  by_cases h1 : ξ.1 = 0
  · have h2 : ξ.2 ≠ 0 := fun h2 => hξ (Prod.ext h1 h2)
    rw [Paqbr83C3.sum_stdAddChar_mul_eq_zero h2, mul_zero]
  · rw [Paqbr83C3.sum_stdAddChar_mul_eq_zero h1, zero_mul]

/-- Sum of a nontrivial three-axis character vanishes. -/
theorem sum_char3_eq_zero {s m n : ℕ} [NeZero s] [NeZero m] [NeZero n]
    {ξ : ZMod s × (ZMod m × ZMod n)} (hξ : ξ ≠ 0) :
    ∑ z : ZMod s × (ZMod m × ZMod n), Paqbr83C3.char3 z ξ = 0 := by
  rw [Fintype.sum_prod_type]
  have hfac : ∀ a : ZMod s,
      ∑ b : ZMod m × ZMod n, Paqbr83C3.char3 (a, b) ξ
        = ZMod.stdAddChar (a * ξ.1)
          * ∑ b : ZMod m × ZMod n, Paqbr83C3.char2 b ξ.2 := by
    intro a
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rfl
  rw [Finset.sum_congr rfl (fun a _ => hfac a), ← Finset.sum_mul]
  by_cases h1 : ξ.1 = 0
  · have h2 : ξ.2 ≠ 0 := fun h2 => hξ (Prod.ext h1 h2)
    rw [sum_char2_eq_zero h2, mul_zero]
  · rw [Paqbr83C3.sum_stdAddChar_mul_eq_zero h1, zero_mul]

/-- **Fourier product of an actual tiling.** -/
theorem fourier2_mul_of_tilesWith {q r b c : ℕ} [NeZero (q ^ b)]
    [NeZero (r ^ c)]
    {D C : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr82D2.TilesWith D C)
    {ξ : ZMod (q ^ b) × ZMod (r ^ c)} (hξ : ξ ≠ 0) :
    Paqbr83C3.fourier2 D ξ * Paqbr83C3.fourier2 C ξ = 0 := by
  classical
  have hbij : Function.Bijective
      (fun a : D × C => a.1.val + a.2.val) := by
    constructor
    · intro a a' haa
      obtain ⟨z, -, huniq⟩ := h (a.1.val + a.2.val)
      exact (huniq a rfl).trans (huniq a' haa.symm).symm
    · intro z
      obtain ⟨a, ha, -⟩ := h z
      exact ⟨a, ha⟩
  have hsum : Paqbr83C3.fourier2 D ξ * Paqbr83C3.fourier2 C ξ
      = ∑ z : ZMod (q ^ b) × ZMod (r ^ c), Paqbr83C3.char2 z ξ := by
    rw [Paqbr83C3.fourier2, Paqbr83C3.fourier2, Finset.sum_mul_sum]
    rw [← Equiv.sum_comp (Equiv.ofBijective _ hbij)
      (fun z => Paqbr83C3.char2 z ξ)]
    rw [Fintype.sum_prod_type]
    simp only [Equiv.ofBijective_apply]
    rw [← Finset.sum_coe_sort D
      (fun i => ∑ j ∈ C, Paqbr83C3.char2 i ξ * Paqbr83C3.char2 j ξ)]
    apply Finset.sum_congr rfl
    intro d _
    rw [← Finset.sum_coe_sort C
      (fun j => Paqbr83C3.char2 d.val ξ * Paqbr83C3.char2 j ξ)]
    apply Finset.sum_congr rfl
    intro e _
    show Paqbr83C3.char2 d.val ξ * Paqbr83C3.char2 e.val ξ
      = Paqbr83C3.char2 (d.val + e.val) ξ
    rw [char2_add_left]
  rw [hsum, sum_char2_eq_zero hξ]

/-- Tiling symmetry (swap shores). -/
theorem tilesWith_symm {G : Type*} [AddCommGroup G]
    {X D : Finset G} (h : Paqbr82D2.TilesWith X D) :
    Paqbr82D2.TilesWith D X := by
  intro z
  obtain ⟨⟨x, d⟩, hsum, huniq⟩ := h z
  refine ⟨⟨d, x⟩, by show d.val + x.val = z; rw [add_comm]; exact hsum, ?_⟩
  rintro ⟨d', x'⟩ hb
  have heq := huniq ⟨x', d'⟩ (by
    show x'.val + d'.val = z; rw [add_comm]; exact hb)
  simp only [Prod.mk.injEq] at heq ⊢
  exact ⟨heq.2, heq.1⟩

/-! ## Integer marginal polynomials and pure-zero detection -/

/-- Monic descent: divisibility of integer polynomials detected over
`ℚ` already holds over `ℤ` (monic division, remainder degree). -/
theorem monic_dvd_of_map_dvd_rat {p q : ℤ[X]} (hp : p.Monic)
    (hp1 : p ≠ 1)
    (h : p.map (Int.castRingHom ℚ) ∣ q.map (Int.castRingHom ℚ)) :
    p ∣ q := by
  have hdiv := modByMonic_add_div q p
  have hdivQ := congrArg (Polynomial.map (Int.castRingHom ℚ)) hdiv
  simp only [Polynomial.map_add, Polynomial.map_mul] at hdivQ
  have hdvdR : p.map (Int.castRingHom ℚ)
      ∣ (q %ₘ p).map (Int.castRingHom ℚ) := by
    have h1 : p.map (Int.castRingHom ℚ)
        ∣ (q %ₘ p).map (Int.castRingHom ℚ)
          + p.map (Int.castRingHom ℚ)
            * (q /ₘ p).map (Int.castRingHom ℚ) := by
      rw [hdivQ]; exact h
    obtain ⟨c, hc⟩ := h1
    exact ⟨c - (q /ₘ p).map (Int.castRingHom ℚ), by
      linear_combination hc⟩
  have hdegR : ((q %ₘ p).map (Int.castRingHom ℚ)).natDegree
      < (p.map (Int.castRingHom ℚ)).natDegree := by
    calc ((q %ₘ p).map (Int.castRingHom ℚ)).natDegree
        ≤ (q %ₘ p).natDegree := natDegree_map_le
      _ < p.natDegree := natDegree_modByMonic_lt q hp hp1
      _ = (p.map (Int.castRingHom ℚ)).natDegree :=
          (hp.natDegree_map _).symm
  have hR0 : (q %ₘ p).map (Int.castRingHom ℚ) = 0 :=
    eq_zero_of_dvd_of_natDegree_lt hdvdR hdegR
  have hR : q %ₘ p = 0 := by
    have hinj := map_injective (Int.castRingHom ℚ)
      (by exact_mod_cast Int.cast_injective)
    apply hinj
    rw [hR0, Polynomial.map_zero]
  refine ⟨q /ₘ p, ?_⟩
  rw [hR, zero_add] at hdiv
  exact hdiv.symm

/-- Actual integer marginal polynomial of `X ⊆ H` along the `q`-axis:
`∑_{x ∈ X} T^{x.1}` with literal representatives. -/
noncomputable def maskPolyQ {q r b c : ℕ}
    (X : Finset (ZMod (q ^ b) × ZMod (r ^ c))) : ℤ[X] :=
  ∑ x ∈ X, Polynomial.X ^ (x.1.val)

/-- Actual integer marginal polynomial along the `r`-axis. -/
noncomputable def maskPolyR {q r b c : ℕ}
    (X : Finset (ZMod (q ^ b) × ZMod (r ^ c))) : ℤ[X] :=
  ∑ x ∈ X, Polynomial.X ^ (x.2.val)

theorem eval_one_maskPolyQ {q r b c : ℕ}
    (X : Finset (ZMod (q ^ b) × ZMod (r ^ c))) :
    Polynomial.eval 1 (maskPolyQ X) = (X.card : ℤ) := by
  simp [maskPolyQ, Polynomial.eval_finsetSum]

theorem eval_one_maskPolyR {q r b c : ℕ}
    (X : Finset (ZMod (q ^ b) × ZMod (r ^ c))) :
    Polynomial.eval 1 (maskPolyR X) = (X.card : ℤ) := by
  simp [maskPolyR, Polynomial.eval_finsetSum]

/-- `stdAddChar ξ` is a primitive root of unity of order
`addOrderOf ξ`. -/
theorem isPrimitiveRoot_stdAddChar_of_addOrderOf {N : ℕ} [NeZero N]
    (ξ : ZMod N) :
    IsPrimitiveRoot (ZMod.stdAddChar ξ) (addOrderOf ξ) := by
  rw [IsPrimitiveRoot.iff_orderOf]
  apply Nat.dvd_antisymm
  · rw [orderOf_dvd_iff_pow_eq_one, ← AddChar.map_nsmul_eq_pow,
      addOrderOf_nsmul_eq_zero]
    simp
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero]
    have hpow : (ZMod.stdAddChar ξ)
        ^ (orderOf (ZMod.stdAddChar ξ)) = 1 := pow_orderOf_eq_one _
    rw [← AddChar.map_nsmul_eq_pow] at hpow
    have h0 : ZMod.stdAddChar (0 : ZMod N) = 1 := by simp
    exact ZMod.injective_stdAddChar (hpow.trans h0.symm)

/-- Evaluation of the `q`-marginal at a pure frequency is the pure
Fourier moment. -/
theorem eval_maskPolyQ_stdAddChar {q r b c : ℕ} [NeZero (q ^ b)]
    [NeZero (r ^ c)]
    (X : Finset (ZMod (q ^ b) × ZMod (r ^ c))) (ξ : ZMod (q ^ b)) :
    Polynomial.eval (ZMod.stdAddChar ξ)
        ((maskPolyQ X).map (Int.castRingHom ℂ))
      = Paqbr83C3.fourier2 X (ξ, 0) := by
  classical
  rw [maskPolyQ, Polynomial.map_sum]
  simp only [Polynomial.map_pow, Polynomial.map_X]
  rw [Polynomial.eval_finsetSum]
  rw [Paqbr83C3.fourier2]
  apply Finset.sum_congr rfl
  intro x _
  rw [Polynomial.eval_pow, Polynomial.eval_X]
  show (ZMod.stdAddChar ξ) ^ (x.1.val) = Paqbr83C3.char2 x (ξ, 0)
  rw [← AddChar.map_nsmul_eq_pow]
  have hval : x.1.val • ξ = x.1 * ξ := by
    rw [nsmul_eq_mul]
    simp
  rw [hval]
  simp [Paqbr83C3.char2]

/-- Evaluation of the `r`-marginal at a pure frequency. -/
theorem eval_maskPolyR_stdAddChar {q r b c : ℕ} [NeZero (q ^ b)]
    [NeZero (r ^ c)]
    (X : Finset (ZMod (q ^ b) × ZMod (r ^ c))) (ξ : ZMod (r ^ c)) :
    Polynomial.eval (ZMod.stdAddChar ξ)
        ((maskPolyR X).map (Int.castRingHom ℂ))
      = Paqbr83C3.fourier2 X (0, ξ) := by
  classical
  rw [maskPolyR, Polynomial.map_sum]
  simp only [Polynomial.map_pow, Polynomial.map_X]
  rw [Polynomial.eval_finsetSum]
  rw [Paqbr83C3.fourier2]
  apply Finset.sum_congr rfl
  intro x _
  rw [Polynomial.eval_pow, Polynomial.eval_X]
  show (ZMod.stdAddChar ξ) ^ (x.2.val) = Paqbr83C3.char2 x (0, ξ)
  rw [← AddChar.map_nsmul_eq_pow]
  have hval : x.2.val • ξ = x.2 * ξ := by
    rw [nsmul_eq_mul]
    simp
  rw [hval]
  simp [Paqbr83C3.char2]

/-- **Pure-zero detection, `q`-axis.**  Vanishing at one pure
frequency of order `q ^ i` forces `Φ_{q^i} ∣ maskPolyQ X` in
`ℤ[X]`. -/
theorem cyclotomic_dvd_maskPolyQ {q r b c : ℕ} [NeZero (q ^ b)]
    [NeZero (r ^ c)] (hq : q.Prime)
    {X : Finset (ZMod (q ^ b) × ZMod (r ^ c))} {i : ℕ} (hi : 1 ≤ i)
    {ξ : ZMod (q ^ b)} (hξ : addOrderOf ξ = q ^ i)
    (hzero : Paqbr83C3.fourier2 X (ξ, 0) = 0) :
    cyclotomic (q ^ i) ℤ ∣ maskPolyQ X := by
  have hprim : IsPrimitiveRoot (ZMod.stdAddChar ξ) (q ^ i) := by
    have h := isPrimitiveRoot_stdAddChar_of_addOrderOf ξ
    rwa [hξ] at h
  haveI : NeZero (q ^ i) := ⟨pow_ne_zero i hq.ne_zero⟩
  have hmin : cyclotomic (q ^ i) ℚ
      = minpoly ℚ (ZMod.stdAddChar ξ) :=
    hprim.minpoly_eq_cyclotomic_of_irreducible
      (cyclotomic.irreducible_rat (pow_pos hq.pos i))
  have haeval : (aeval (ZMod.stdAddChar ξ))
      ((maskPolyQ X).map (Int.castRingHom ℚ)) = 0 := by
    have h1 : (aeval (ZMod.stdAddChar ξ))
        ((maskPolyQ X).map (algebraMap ℤ ℚ))
        = (aeval (ZMod.stdAddChar ξ)) (maskPolyQ X) :=
      aeval_map_algebraMap ℚ _ _
    have h2 : algebraMap ℤ ℚ = Int.castRingHom ℚ := rfl
    have h3 : (aeval (ZMod.stdAddChar ξ)) (maskPolyQ X)
        = Polynomial.eval (ZMod.stdAddChar ξ)
            ((maskPolyQ X).map (Int.castRingHom ℂ)) := by
      rw [aeval_def, Polynomial.eval_map, algebraMap_int_eq]
    rw [← h2, h1, h3, eval_maskPolyQ_stdAddChar]
    exact hzero
  have hdvdQ : cyclotomic (q ^ i) ℚ
      ∣ (maskPolyQ X).map (Int.castRingHom ℚ) := by
    have hd := minpoly.dvd ℚ _ haeval
    rwa [← hmin] at hd
  have hmap : (cyclotomic (q ^ i) ℤ).map (Int.castRingHom ℚ)
      = cyclotomic (q ^ i) ℚ := map_cyclotomic _ _
  have hp1 : cyclotomic (q ^ i) ℤ ≠ 1 := by
    intro h
    have hdeg : (cyclotomic (q ^ i) ℤ).natDegree
        = (q ^ i).totient := natDegree_cyclotomic _ _
    rw [h] at hdeg
    simp only [natDegree_one] at hdeg
    have : 0 < (q ^ i).totient :=
      Nat.totient_pos.mpr (pow_pos hq.pos i)
    omega
  exact monic_dvd_of_map_dvd_rat (cyclotomic.monic _ _) hp1
    (hmap ▸ hdvdQ)

/-- **Pure-zero detection, `r`-axis.** -/
theorem cyclotomic_dvd_maskPolyR {q r b c : ℕ} [NeZero (q ^ b)]
    [NeZero (r ^ c)] (hr : r.Prime)
    {X : Finset (ZMod (q ^ b) × ZMod (r ^ c))} {j : ℕ} (hj : 1 ≤ j)
    {ξ : ZMod (r ^ c)} (hξ : addOrderOf ξ = r ^ j)
    (hzero : Paqbr83C3.fourier2 X (0, ξ) = 0) :
    cyclotomic (r ^ j) ℤ ∣ maskPolyR X := by
  have hprim : IsPrimitiveRoot (ZMod.stdAddChar ξ) (r ^ j) := by
    have h := isPrimitiveRoot_stdAddChar_of_addOrderOf ξ
    rwa [hξ] at h
  haveI : NeZero (r ^ j) := ⟨pow_ne_zero j hr.ne_zero⟩
  have hmin : cyclotomic (r ^ j) ℚ
      = minpoly ℚ (ZMod.stdAddChar ξ) :=
    hprim.minpoly_eq_cyclotomic_of_irreducible
      (cyclotomic.irreducible_rat (pow_pos hr.pos j))
  have haeval : (aeval (ZMod.stdAddChar ξ))
      ((maskPolyR X).map (Int.castRingHom ℚ)) = 0 := by
    have h1 : (aeval (ZMod.stdAddChar ξ))
        ((maskPolyR X).map (algebraMap ℤ ℚ))
        = (aeval (ZMod.stdAddChar ξ)) (maskPolyR X) :=
      aeval_map_algebraMap ℚ _ _
    have h2 : algebraMap ℤ ℚ = Int.castRingHom ℚ := rfl
    have h3 : (aeval (ZMod.stdAddChar ξ)) (maskPolyR X)
        = Polynomial.eval (ZMod.stdAddChar ξ)
            ((maskPolyR X).map (Int.castRingHom ℂ)) := by
      rw [aeval_def, Polynomial.eval_map, algebraMap_int_eq]
    rw [← h2, h1, h3, eval_maskPolyR_stdAddChar]
    exact hzero
  have hdvdQ : cyclotomic (r ^ j) ℚ
      ∣ (maskPolyR X).map (Int.castRingHom ℚ) := by
    have hd := minpoly.dvd ℚ _ haeval
    rwa [← hmin] at hd
  have hmap : (cyclotomic (r ^ j) ℤ).map (Int.castRingHom ℚ)
      = cyclotomic (r ^ j) ℚ := map_cyclotomic _ _
  have hp1 : cyclotomic (r ^ j) ℤ ≠ 1 := by
    intro h
    have hdeg : (cyclotomic (r ^ j) ℤ).natDegree
        = (r ^ j).totient := natDegree_cyclotomic _ _
    rw [h] at hdeg
    simp only [natDegree_one] at hdeg
    have : 0 < (r ^ j).totient :=
      Nat.totient_pos.mpr (pow_pos hr.pos j)
    omega
  exact monic_dvd_of_map_dvd_rat (cyclotomic.monic _ _) hp1
    (hmap ▸ hdvdQ)

/-- A pure frequency of order `q ^ i` exists in `ZMod (q ^ b)` for
`i ≤ b`: the literal element `q ^ (b - i)`. -/
theorem exists_addOrderOf_eq_pow {q b i : ℕ} (hq : 0 < q)
    (hi : i ≤ b) :
    ∃ ξ : ZMod (q ^ b), addOrderOf ξ = q ^ i := by
  refine ⟨((q ^ (b - i) : ℕ) : ZMod (q ^ b)), ?_⟩
  rw [ZMod.addOrderOf_coe _ (pow_ne_zero b hq.ne')]
  have hgcd : Nat.gcd (q ^ b) (q ^ (b - i)) = q ^ (b - i) :=
    Nat.gcd_eq_right (pow_dvd_pow q (Nat.sub_le b i))
  rw [hgcd, Nat.pow_div (Nat.sub_le b i) hq]
  congr 1
  omega

/-- Vanishing at one pure `q`-frequency of order `q ^ i` implies
vanishing at all of them (the cyclotomic factor divides the integer
marginal, hence every primitive root is a root). -/
theorem pureZeroQ_of_fourier_eq_zero {q r b c : ℕ} [NeZero (q ^ b)]
    [NeZero (r ^ c)] (hq : q.Prime)
    {X : Finset (ZMod (q ^ b) × ZMod (r ^ c))} {i : ℕ} (hi : 1 ≤ i)
    {ξ : ZMod (q ^ b)} (hξ : addOrderOf ξ = q ^ i)
    (hzero : Paqbr83C3.fourier2 X (ξ, 0) = 0) :
    Paqbr83C3.PureZeroQ X i := by
  obtain ⟨K, hK⟩ := cyclotomic_dvd_maskPolyQ hq hi hξ hzero
  intro η hη2 hη
  have hη' : addOrderOf η.1 = q ^ i := hη
  have hprim : IsPrimitiveRoot (ZMod.stdAddChar η.1) (q ^ i) := by
    have h := isPrimitiveRoot_stdAddChar_of_addOrderOf η.1
    rwa [hη'] at h
  have heval : Paqbr83C3.fourier2 X (η.1, 0) = 0 := by
    rw [← eval_maskPolyQ_stdAddChar, hK]
    rw [Polynomial.map_mul, Polynomial.eval_mul]
    have hΦ : Polynomial.eval (ZMod.stdAddChar η.1)
        ((cyclotomic (q ^ i) ℤ).map (Int.castRingHom ℂ)) = 0 := by
      haveI : NeZero (q ^ i) := ⟨pow_ne_zero i hq.ne_zero⟩
      have hmin : cyclotomic (q ^ i) ℚ
          = minpoly ℚ (ZMod.stdAddChar η.1) :=
        hprim.minpoly_eq_cyclotomic_of_irreducible
          (cyclotomic.irreducible_rat (pow_pos hq.pos i))
      have haev : aeval (ZMod.stdAddChar η.1)
          (cyclotomic (q ^ i) ℚ) = 0 := by
        rw [hmin]; exact minpoly.aeval ℚ _
      rw [map_cyclotomic, ← map_cyclotomic (q ^ i) (Rat.castHom ℂ),
        Polynomial.eval_map]
      exact haev
    rw [hΦ, zero_mul]
  have hηeq : η = (η.1, 0) := Prod.ext rfl hη2
  rw [hηeq]
  exact heval

/-- Vanishing at one pure `r`-frequency implies vanishing at all. -/
theorem pureZeroR_of_fourier_eq_zero {q r b c : ℕ} [NeZero (q ^ b)]
    [NeZero (r ^ c)] (hr : r.Prime)
    {X : Finset (ZMod (q ^ b) × ZMod (r ^ c))} {j : ℕ} (hj : 1 ≤ j)
    {ξ : ZMod (r ^ c)} (hξ : addOrderOf ξ = r ^ j)
    (hzero : Paqbr83C3.fourier2 X (0, ξ) = 0) :
    Paqbr83C3.PureZeroR X j := by
  obtain ⟨K, hK⟩ := cyclotomic_dvd_maskPolyR hr hj hξ hzero
  intro η hη1 hη
  have hprim : IsPrimitiveRoot (ZMod.stdAddChar η.2) (r ^ j) := by
    have h := isPrimitiveRoot_stdAddChar_of_addOrderOf η.2
    rwa [hη] at h
  have heval : Paqbr83C3.fourier2 X (0, η.2) = 0 := by
    rw [← eval_maskPolyR_stdAddChar, hK]
    rw [Polynomial.map_mul, Polynomial.eval_mul]
    have hΦ : Polynomial.eval (ZMod.stdAddChar η.2)
        ((cyclotomic (r ^ j) ℤ).map (Int.castRingHom ℂ)) = 0 := by
      haveI : NeZero (r ^ j) := ⟨pow_ne_zero j hr.ne_zero⟩
      have hmin : cyclotomic (r ^ j) ℚ
          = minpoly ℚ (ZMod.stdAddChar η.2) :=
        hprim.minpoly_eq_cyclotomic_of_irreducible
          (cyclotomic.irreducible_rat (pow_pos hr.pos j))
      have haev : aeval (ZMod.stdAddChar η.2)
          (cyclotomic (r ^ j) ℚ) = 0 := by
        rw [hmin]; exact minpoly.aeval ℚ _
      rw [map_cyclotomic, ← map_cyclotomic (r ^ j) (Rat.castHom ℂ),
        Polynomial.eval_map]
      exact haev
    rw [hΦ, zero_mul]
  have hηeq : η = (0, η.2) := Prod.ext hη1 rfl
  rw [hηeq]
  exact heval

/-- Product of pairwise coprime divisors divides. -/
theorem prod_dvd_of_pairwise_isCoprime {α : Type*}
    {s : Finset α} {f : α → ℚ[X]} {n : ℚ[X]}
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (f i) (f j))
    (hdvd : ∀ i ∈ s, f i ∣ n) :
    ∏ i ∈ s, f i ∣ n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has]
    apply IsCoprime.mul_dvd _ (hdvd a (Finset.mem_insert_self a s))
    · apply ih
      · intro i hi j hj hij
        exact hcop i (Finset.mem_insert_of_mem hi) j
          (Finset.mem_insert_of_mem hj) hij
      · intro i hi
        exact hdvd i (Finset.mem_insert_of_mem hi)
    · apply IsCoprime.prod_right
      intro j hj
      exact hcop a (Finset.mem_insert_self a s) j
        (Finset.mem_insert_of_mem hj)
        (fun h => has (h ▸ hj))

/-- Distinct prime-power cyclotomic factors are coprime over `ℚ`. -/
theorem coprime_cyclotomic_prime_pow_rat {q : ℕ} (hq : q.Prime)
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i ≠ j) :
    IsCoprime (cyclotomic (q ^ i) ℚ) (cyclotomic (q ^ j) ℚ) := by
  have hirr_i : Irreducible (cyclotomic (q ^ i) ℚ) :=
    cyclotomic.irreducible_rat (pow_pos hq.pos i)
  have hirr_j : Irreducible (cyclotomic (q ^ j) ℚ) :=
    cyclotomic.irreducible_rat (pow_pos hq.pos j)
  rw [hirr_i.coprime_iff_not_dvd]
  intro hdvd
  obtain ⟨k, hk⟩ := hdvd
  have hdeg_i : (cyclotomic (q ^ i) ℚ).natDegree
      = q ^ (i - 1) * (q - 1) := by
    rw [natDegree_cyclotomic, Nat.totient_prime_pow hq hi]
  have hdeg_j : (cyclotomic (q ^ j) ℚ).natDegree
      = q ^ (j - 1) * (q - 1) := by
    rw [natDegree_cyclotomic, Nat.totient_prime_pow hq hj]
  rcases hirr_j.isUnit_or_isUnit hk with hu | hu
  · -- Φ_i a unit, but its degree is positive
    have h0 : (cyclotomic (q ^ i) ℚ).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [hdeg_i] at h0
    have hq1 : 0 < q - 1 := by have := hq.two_le; omega
    have : 0 < q ^ (i - 1) * (q - 1) :=
      Nat.mul_pos (pow_pos hq.pos _) hq1
    omega
  · -- k a unit: degrees equal, totients equal, exponents equal
    have hdeg : (cyclotomic (q ^ i) ℚ).natDegree
        = (cyclotomic (q ^ j) ℚ).natDegree := by
      rw [hk, natDegree_mul (cyclotomic.monic _ _).ne_zero
        (hu.ne_zero), Polynomial.natDegree_eq_zero_of_isUnit hu,
        add_zero]
    rw [hdeg_i, hdeg_j] at hdeg
    have hq1 : 0 < q - 1 := by have := hq.two_le; omega
    have hpow : q ^ (i - 1) = q ^ (j - 1) :=
      Nat.eq_of_mul_eq_mul_right hq1 hdeg
    have hsub : i - 1 = j - 1 :=
      Nat.pow_right_injective hq.two_le hpow
    exact hij (by omega)

/-- **Cardinal divisibility from pure zeros, `q`-axis** (paper R2):
the product of the distinct cyclotomic factors at the selected pure
levels divides the integer marginal; evaluating at `1`, each factor
contributes one `q`. -/
theorem pow_card_dvd_card_of_pureZerosQ {q r b c : ℕ} [NeZero (q ^ b)]
    [NeZero (r ^ c)] (hq : q.Prime)
    {X : Finset (ZMod (q ^ b) × ZMod (r ^ c))} {I : Finset ℕ}
    (hI : I ⊆ Finset.Icc 1 b)
    (hzero : ∀ i ∈ I, Paqbr83C3.PureZeroQ X i) :
    q ^ I.card ∣ X.card := by
  classical
  rcases I.eq_empty_or_nonempty with rfl | hIne
  · simp
  have hdvd_each : ∀ i ∈ I, cyclotomic (q ^ i) ℤ ∣ maskPolyQ X := by
    intro i hiI
    have hi := hI hiI
    rw [Finset.mem_Icc] at hi
    obtain ⟨ξ, hξ⟩ := exists_addOrderOf_eq_pow hq.pos hi.2
    exact cyclotomic_dvd_maskPolyQ hq hi.1 hξ
      (hzero i hiI (ξ, 0) rfl hξ)
  -- product divides over ℚ by pairwise coprimality, then descend
  have hprodQ : (∏ i ∈ I, cyclotomic (q ^ i) ℚ)
      ∣ (maskPolyQ X).map (Int.castRingHom ℚ) := by
    apply prod_dvd_of_pairwise_isCoprime
    · intro i hiI j hjI hij
      have hi := hI hiI; rw [Finset.mem_Icc] at hi
      have hj := hI hjI; rw [Finset.mem_Icc] at hj
      exact coprime_cyclotomic_prime_pow_rat hq hi.1 hj.1 hij
    · intro i hiI
      have hmap : (cyclotomic (q ^ i) ℤ).map (Int.castRingHom ℚ)
          = cyclotomic (q ^ i) ℚ := map_cyclotomic _ _
      rw [← hmap]
      exact Polynomial.map_dvd _ (hdvd_each i hiI)
  have hprod_monic : (∏ i ∈ I, cyclotomic (q ^ i) ℤ).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun i _ => cyclotomic.monic _ _)
  have hprod_ne1 : (∏ i ∈ I, cyclotomic (q ^ i) ℤ) ≠ 1 := by
    intro h
    obtain ⟨i, hiI⟩ := hIne
    have hi := hI hiI; rw [Finset.mem_Icc] at hi
    have hdeg := congrArg Polynomial.natDegree h
    rw [natDegree_prod I (fun j => cyclotomic (q ^ j) ℤ)
      (fun j _ => (cyclotomic.monic _ _).ne_zero)] at hdeg
    simp only [natDegree_one] at hdeg
    have hpos : 0 < ∑ j ∈ I, (cyclotomic (q ^ j) ℤ).natDegree := by
      apply Finset.sum_pos'
      · intro j _
        exact Nat.zero_le _
      · exact ⟨i, hiI, by
          rw [natDegree_cyclotomic]
          exact Nat.totient_pos.mpr (pow_pos hq.pos i)⟩
    omega
  have hprod_map : (∏ i ∈ I, cyclotomic (q ^ i) ℤ).map
        (Int.castRingHom ℚ)
      = ∏ i ∈ I, cyclotomic (q ^ i) ℚ := by
    rw [Polynomial.map_prod]
    apply Finset.prod_congr rfl
    intro i _
    exact map_cyclotomic _ _
  obtain ⟨K, hK⟩ := monic_dvd_of_map_dvd_rat hprod_monic hprod_ne1
    (hprod_map ▸ hprodQ)
  have heval := congrArg (Polynomial.eval 1) hK
  rw [eval_one_maskPolyQ, Polynomial.eval_mul] at heval
  have hprod_eval : Polynomial.eval 1
        (∏ i ∈ I, cyclotomic (q ^ i) ℤ) = (q : ℤ) ^ I.card := by
    rw [Polynomial.eval_prod]
    rw [Finset.prod_congr rfl (g := fun _ => (q : ℤ)) ?_]
    · simp
    · intro i hiI
      have hi := hI hiI; rw [Finset.mem_Icc] at hi
      haveI : Fact q.Prime := ⟨hq⟩
      have h := eval_one_cyclotomic_prime_pow (R := ℤ) (p := q)
        (i - 1)
      rw [show i - 1 + 1 = i by omega] at h
      exact h
  rw [hprod_eval] at heval
  have hdvdZ : (q : ℤ) ^ I.card ∣ (X.card : ℤ) :=
    ⟨Polynomial.eval 1 K, heval⟩
  have := Int.natCast_dvd_natCast.mp (by exact_mod_cast hdvdZ)
  exact this

/-- **Cardinal divisibility from pure zeros, `r`-axis.** -/
theorem pow_card_dvd_card_of_pureZerosR {q r b c : ℕ} [NeZero (q ^ b)]
    [NeZero (r ^ c)] (hr : r.Prime)
    {X : Finset (ZMod (q ^ b) × ZMod (r ^ c))} {J : Finset ℕ}
    (hJ : J ⊆ Finset.Icc 1 c)
    (hzero : ∀ j ∈ J, Paqbr83C3.PureZeroR X j) :
    r ^ J.card ∣ X.card := by
  classical
  rcases J.eq_empty_or_nonempty with rfl | hJne
  · simp
  have hdvd_each : ∀ j ∈ J, cyclotomic (r ^ j) ℤ ∣ maskPolyR X := by
    intro j hjJ
    have hj := hJ hjJ
    rw [Finset.mem_Icc] at hj
    obtain ⟨ξ, hξ⟩ := exists_addOrderOf_eq_pow hr.pos hj.2
    exact cyclotomic_dvd_maskPolyR hr hj.1 hξ
      (hzero j hjJ (0, ξ) rfl hξ)
  have hprodQ : (∏ j ∈ J, cyclotomic (r ^ j) ℚ)
      ∣ (maskPolyR X).map (Int.castRingHom ℚ) := by
    apply prod_dvd_of_pairwise_isCoprime
    · intro i hiJ j hjJ hij
      have hi := hJ hiJ; rw [Finset.mem_Icc] at hi
      have hj := hJ hjJ; rw [Finset.mem_Icc] at hj
      exact coprime_cyclotomic_prime_pow_rat hr hi.1 hj.1 hij
    · intro j hjJ
      have hmap : (cyclotomic (r ^ j) ℤ).map (Int.castRingHom ℚ)
          = cyclotomic (r ^ j) ℚ := map_cyclotomic _ _
      rw [← hmap]
      exact Polynomial.map_dvd _ (hdvd_each j hjJ)
  have hprod_monic : (∏ j ∈ J, cyclotomic (r ^ j) ℤ).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun j _ => cyclotomic.monic _ _)
  have hprod_ne1 : (∏ j ∈ J, cyclotomic (r ^ j) ℤ) ≠ 1 := by
    intro h
    obtain ⟨j, hjJ⟩ := hJne
    have hdeg := congrArg Polynomial.natDegree h
    rw [natDegree_prod J (fun k => cyclotomic (r ^ k) ℤ)
      (fun k _ => (cyclotomic.monic _ _).ne_zero)] at hdeg
    simp only [natDegree_one] at hdeg
    have hpos : 0 < ∑ k ∈ J, (cyclotomic (r ^ k) ℤ).natDegree := by
      apply Finset.sum_pos'
      · intro k _
        exact Nat.zero_le _
      · exact ⟨j, hjJ, by
          rw [natDegree_cyclotomic]
          exact Nat.totient_pos.mpr (pow_pos hr.pos j)⟩
    omega
  have hprod_map : (∏ j ∈ J, cyclotomic (r ^ j) ℤ).map
        (Int.castRingHom ℚ)
      = ∏ j ∈ J, cyclotomic (r ^ j) ℚ := by
    rw [Polynomial.map_prod]
    apply Finset.prod_congr rfl
    intro j _
    exact map_cyclotomic _ _
  obtain ⟨K, hK⟩ := monic_dvd_of_map_dvd_rat hprod_monic hprod_ne1
    (hprod_map ▸ hprodQ)
  have heval := congrArg (Polynomial.eval 1) hK
  rw [eval_one_maskPolyR, Polynomial.eval_mul] at heval
  have hprod_eval : Polynomial.eval 1
        (∏ j ∈ J, cyclotomic (r ^ j) ℤ) = (r : ℤ) ^ J.card := by
    rw [Polynomial.eval_prod]
    rw [Finset.prod_congr rfl (g := fun _ => (r : ℤ)) ?_]
    · simp
    · intro j hjJ
      have hj := hJ hjJ; rw [Finset.mem_Icc] at hj
      haveI : Fact r.Prime := ⟨hr⟩
      have h := eval_one_cyclotomic_prime_pow (R := ℤ) (p := r)
        (j - 1)
      rw [show j - 1 + 1 = j by omega] at h
      exact h
  rw [hprod_eval] at heval
  have hdvdZ : (r : ℤ) ^ J.card ∣ (X.card : ℤ) :=
    ⟨Polynomial.eval 1 K, heval⟩
  exact Int.natCast_dvd_natCast.mp (by exact_mod_cast hdvdZ)

/-! ## Complementary profiles partition the pure orders -/

/-- Exponent extraction from `q ^ a * r ^ d = q ^ b * r ^ c` for
distinct primes. -/
theorem pow_exponents_eq_of_mul_eq {q r a d b c : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (h : q ^ a * r ^ d = q ^ b * r ^ c) : a = b ∧ d = c := by
  have hcop_qr : Nat.Coprime q r :=
    (Nat.coprime_primes hq hr).mpr hqr
  have hcop1 : Nat.Coprime (q ^ a) (r ^ c) :=
    Nat.Coprime.pow a c hcop_qr
  have hcop2 : Nat.Coprime (q ^ b) (r ^ d) :=
    Nat.Coprime.pow b d hcop_qr
  have hcop3 : Nat.Coprime (r ^ d) (q ^ b) :=
    Nat.Coprime.pow d b hcop_qr.symm
  have hcop4 : Nat.Coprime (r ^ c) (q ^ a) :=
    Nat.Coprime.pow c a hcop_qr.symm
  constructor
  · apply le_antisymm
    · have hdvd : q ^ a ∣ q ^ b := by
        apply Nat.Coprime.dvd_of_dvd_mul_right hcop1
        rw [← h]; exact Dvd.intro _ rfl
      exact (pow_le_pow_iff_right₀ hq.one_lt).mp
        (Nat.le_of_dvd (pow_pos hq.pos _) hdvd)
    · have hdvd : q ^ b ∣ q ^ a := by
        apply Nat.Coprime.dvd_of_dvd_mul_right hcop2
        rw [h]; exact Dvd.intro _ rfl
      exact (pow_le_pow_iff_right₀ hq.one_lt).mp
        (Nat.le_of_dvd (pow_pos hq.pos _) hdvd)
  · apply le_antisymm
    · have hdvd : r ^ d ∣ r ^ c := by
        apply Nat.Coprime.dvd_of_dvd_mul_left hcop3
        rw [← h, mul_comm]; exact Dvd.intro _ rfl
      exact (pow_le_pow_iff_right₀ hr.one_lt).mp
        (Nat.le_of_dvd (pow_pos hr.pos _) hdvd)
    · have hdvd : r ^ c ∣ r ^ d := by
        apply Nat.Coprime.dvd_of_dvd_mul_left hcop4
        rw [h, mul_comm]; exact Dvd.intro _ rfl
      exact (pow_le_pow_iff_right₀ hr.one_lt).mp
        (Nat.le_of_dvd (pow_pos hr.pos _) hdvd)

/-- **Profile partition (R2).**  Complementary tiling factors in `H`,
both CM with exact pure profiles, have exactly complementary pure
profiles: every available pure order lies on exactly one shore.
Union is forced by the Fourier product at pure frequencies plus
cyclotomic detection; disjointness is forced by cardinal
divisibility/T1 counting (`|I_D| + |I_C| = b`, similarly `r`). -/
theorem profile_complement_of_tilesWith {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {D C : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (htile : Paqbr82D2.TilesWith D C)
    {ID JD IC JC : Finset ℕ}
    (hD : Paqbr83C3.CMProfile2 D ID JD)
    (hDexact : Paqbr83C3.ExactPureProfile2 D ID JD)
    (hC : Paqbr83C3.CMProfile2 C IC JC)
    (hCexact : Paqbr83C3.ExactPureProfile2 C IC JC) :
    IC = Finset.Icc 1 b \ ID ∧ JC = Finset.Icc 1 c \ JD ∧
    Disjoint ID IC ∧ Disjoint JD JC := by
  classical
  obtain ⟨hIDsub, hJDsub, hDcard, -⟩ := hD
  obtain ⟨hICsub, hJCsub, hCcard, -⟩ := hC
  -- cardinal exponent sums
  have hmul := Paqbr82D2.card_mul_of_tilesWith htile
  rw [Fintype.card_prod, ZMod.card, ZMod.card, hDcard, hCcard] at hmul
  have hexp : q ^ (ID.card + IC.card) * r ^ (JD.card + JC.card)
      = q ^ b * r ^ c := by
    rw [pow_add, pow_add]
    calc q ^ ID.card * q ^ IC.card * (r ^ JD.card * r ^ JC.card)
        = (q ^ ID.card * r ^ JD.card) * (q ^ IC.card * r ^ JC.card) := by
          ring
      _ = q ^ b * r ^ c := hmul
  obtain ⟨hsumI, hsumJ⟩ :=
    pow_exponents_eq_of_mul_eq hq hr hqr hexp
  -- union on q-axis
  have hunionI : ID ∪ IC = Finset.Icc 1 b := by
    apply Finset.Subset.antisymm
    · exact Finset.union_subset hIDsub hICsub
    · intro i hi
      rw [Finset.mem_Icc] at hi
      obtain ⟨ξ, hξ⟩ := exists_addOrderOf_eq_pow hq.pos hi.2
      have hξne : (ξ, (0 : ZMod (r ^ c))) ≠ 0 := by
        intro hcon
        have hξ0 : ξ = 0 := congrArg Prod.fst hcon
        rw [hξ0] at hξ
        simp at hξ
        have : 1 < q ^ i := Nat.one_lt_pow (show i ≠ 0 by omega) hq.one_lt
        omega
      have hprod := fourier2_mul_of_tilesWith htile hξne
      rcases mul_eq_zero.mp hprod with h0 | h0
      · exact Finset.mem_union_left IC
          ((hDexact.1 i hi.1 hi.2).mp
            (pureZeroQ_of_fourier_eq_zero hq hi.1 hξ h0))
      · exact Finset.mem_union_right ID
          ((hCexact.1 i hi.1 hi.2).mp
            (pureZeroQ_of_fourier_eq_zero hq hi.1 hξ h0))
  have hunionJ : JD ∪ JC = Finset.Icc 1 c := by
    apply Finset.Subset.antisymm
    · exact Finset.union_subset hJDsub hJCsub
    · intro j hj
      rw [Finset.mem_Icc] at hj
      obtain ⟨ξ, hξ⟩ := exists_addOrderOf_eq_pow hr.pos hj.2
      have hξne : ((0 : ZMod (q ^ b)), ξ) ≠ 0 := by
        intro hcon
        have hξ0 : ξ = 0 := congrArg Prod.snd hcon
        rw [hξ0] at hξ
        simp at hξ
        have : 1 < r ^ j := Nat.one_lt_pow (show j ≠ 0 by omega) hr.one_lt
        omega
      have hprod := fourier2_mul_of_tilesWith htile hξne
      rcases mul_eq_zero.mp hprod with h0 | h0
      · exact Finset.mem_union_left JC
          ((hDexact.2 j hj.1 hj.2).mp
            (pureZeroR_of_fourier_eq_zero hr hj.1 hξ h0))
      · exact Finset.mem_union_right JD
          ((hCexact.2 j hj.1 hj.2).mp
            (pureZeroR_of_fourier_eq_zero hr hj.1 hξ h0))
  -- disjointness from counting
  have hdisjI : Disjoint ID IC := by
    have hcard := Finset.card_union_add_card_inter ID IC
    rw [hunionI, Nat.card_Icc] at hcard
    have hinter : (ID ∩ IC).card = 0 := by omega
    rw [Finset.card_eq_zero] at hinter
    exact Finset.disjoint_iff_inter_eq_empty.mpr hinter
  have hdisjJ : Disjoint JD JC := by
    have hcard := Finset.card_union_add_card_inter JD JC
    rw [hunionJ, Nat.card_Icc] at hcard
    have hinter : (JD ∩ JC).card = 0 := by omega
    rw [Finset.card_eq_zero] at hinter
    exact Finset.disjoint_iff_inter_eq_empty.mpr hinter
  refine ⟨?_, ?_, hdisjI, hdisjJ⟩
  · ext i
    simp only [Finset.mem_sdiff, Finset.mem_Icc]
    constructor
    · intro hi
      have hiIcc := hICsub hi
      rw [Finset.mem_Icc] at hiIcc
      refine ⟨hiIcc, fun hiID => ?_⟩
      exact Finset.disjoint_left.mp hdisjI hiID hi
    · rintro ⟨hiIcc, hiID⟩
      have : i ∈ ID ∪ IC := hunionI ▸ Finset.mem_Icc.mpr hiIcc
      rcases Finset.mem_union.mp this with h | h
      · exact absurd h hiID
      · exact h
  · ext j
    simp only [Finset.mem_sdiff, Finset.mem_Icc]
    constructor
    · intro hj
      have hjIcc := hJCsub hj
      rw [Finset.mem_Icc] at hjIcc
      refine ⟨hjIcc, fun hjJD => ?_⟩
      exact Finset.disjoint_left.mp hdisjJ hjJD hj
    · rintro ⟨hjIcc, hjJD⟩
      have : j ∈ JD ∪ JC := hunionJ ▸ Finset.mem_Icc.mpr hjIcc
      rcases Finset.mem_union.mp this with h | h
      · exact absurd h hjJD
      · exact h

/-- **Every chart has the same pure profile** (complement of `D`'s):
each `C_j` tiles against the common `D` and is CM with exact profile
(two-primary tiling→CM input), so its profile is forced to be the
complement, independently of `j`. -/
theorem same_profile_of_common_complement {s q r b c : ℕ}
    [NeZero s] [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {D : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    {C : ZMod s → Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    {ID JD : Finset ℕ}
    (hD : Paqbr83C3.CMProfile2 D ID JD)
    (hDexact : Paqbr83C3.ExactPureProfile2 D ID JD)
    (htile : ∀ j, Paqbr82D2.TilesWith D (C j))
    (hC : ∀ j, ∃ I J, Paqbr83C3.CMProfile2 (C j) I J ∧
      Paqbr83C3.ExactPureProfile2 (C j) I J) :
    ∀ j, Paqbr83C3.CMProfile2 (C j) (Finset.Icc 1 b \ ID)
        (Finset.Icc 1 c \ JD) ∧
      Paqbr83C3.ExactPureProfile2 (C j) (Finset.Icc 1 b \ ID)
        (Finset.Icc 1 c \ JD) := by
  intro j
  obtain ⟨I, J, hCM, hexact⟩ := hC j
  obtain ⟨hI, hJ, -, -⟩ := profile_complement_of_tilesWith hq hr hqr
    (htile j) hD hDexact hCM hexact
  rw [← hI, ← hJ]
  exact ⟨hCM, hexact⟩

/-! ## Mixed-mode lift and pure `s` marker, chart by chart -/

/-- Mixed horizontal modes of the assembled chart set vanish chart by
chart, for every `s`-phase `τ`: each chart moment is already zero. -/
theorem fourier3_chartSet_mixed_zero {s q r b c : ℕ} [NeZero s]
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    {C : ZMod s → Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    {I J : Finset ℕ}
    (hCM : ∀ j, Paqbr83C3.CMProfile2 (C j) I J)
    (τ : ZMod s) {ξ : ZMod (q ^ b) × ZMod (r ^ c)} (hξ : ξ ≠ 0)
    (hξq : addOrderOf ξ.1 = 1 ∨ ∃ i ∈ I, addOrderOf ξ.1 = q ^ i)
    (hξr : addOrderOf ξ.2 = 1 ∨ ∃ j ∈ J, addOrderOf ξ.2 = r ^ j) :
    Paqbr83C3.fourier3 (Paqbr82D2.chartSet C) (τ, ξ) = 0 := by
  rw [Paqbr83C3.fourier3_chartSet]
  apply Finset.sum_eq_zero
  intro j _
  rw [(hCM j).2.2.2 ξ hξ hξq hξr, mul_zero]

/-- Pure `s` marker: equal chart sizes (common CM profile) make the
pure `s` moment vanish at every nonzero `τ`, by the character sum
over `C_s` against the common chart cardinality. -/
theorem fourier3_chartSet_pure_s_zero {s q r b c : ℕ} [NeZero s]
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    {C : ZMod s → Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    {I J : Finset ℕ}
    (hCM : ∀ j, Paqbr83C3.CMProfile2 (C j) I J)
    {τ : ZMod s} (hτ : τ ≠ 0) :
    Paqbr83C3.fourier3 (Paqbr82D2.chartSet C)
        (τ, (0 : ZMod (q ^ b) × ZMod (r ^ c))) = 0 := by
  rw [Paqbr83C3.fourier3_chartSet]
  have hterm : ∀ j : ZMod s,
      ZMod.stdAddChar (j * τ)
          * Paqbr83C3.fourier2 (C j) 0
        = (q ^ I.card * r ^ J.card : ℕ)
            * ZMod.stdAddChar (j * τ) := by
    intro j
    rw [Paqbr83C3.fourier2_zero, (hCM j).2.2.1]
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.mul_sum,
    Paqbr83C3.sum_stdAddChar_mul_eq_zero hτ, mul_zero]

/-- Assembled chart shore is CM with profile `({1}, I, J)`: T1
cardinality `s * (q ^ I.card * r ^ J.card)`, T2 by the mixed/pure
lift above (packaged by 83C3's `cmProfile3_chartSet`, same proof). -/
theorem cmProfile3_of_charts {s q r b c : ℕ} [NeZero s]
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    {C : ZMod s → Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    {I J : Finset ℕ}
    (hCM : ∀ j, Paqbr83C3.CMProfile2 (C j) I J) :
    Paqbr83C3.CMProfile3 (Paqbr82D2.chartSet C) {1} I J :=
  Paqbr83C3.cmProfile3_chartSet hCM

/-- **Graph shore CM.**  Disjoint slices `E_i` with union `D`, `D` CM
with profile `(ID, JD)`: the assembled graph `P` is CM with profile
`(∅, ID, JD)` — no pure `s` marker (`s ∤ |P| = |D|` in use), and
horizontal moments at trivial `s`-phase are exactly `D`'s. -/
theorem cmProfile3_graph {s q r b c : ℕ} [NeZero s]
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    {E : ZMod s → Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    {D : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    {ID JD : Finset ℕ}
    (hdisj : ∀ i i', i ≠ i' → Disjoint (E i) (E i'))
    (hunion : D = Finset.univ.biUnion E)
    (hD : Paqbr83C3.CMProfile2 D ID JD) :
    Paqbr83C3.CMProfile3 (Paqbr82D2.chartSet E) ∅ ID JD := by
  classical
  obtain ⟨hID, hJD, hDcard, hDzero⟩ := hD
  have hcardE : (Paqbr82D2.chartSet E).card = D.card := by
    rw [Paqbr82D2.card_chartSet, hunion,
      Finset.card_biUnion]
    intro i _ j _ hij
    exact hdisj i j hij
  refine ⟨Finset.empty_subset _, hID, hJD, ?_, ?_⟩
  · rw [hcardE, hDcard]
    simp only [Finset.card_empty, pow_zero, one_mul]
  · rintro ⟨τ, ξ⟩ hξne hτ hξq hξr
    have hτ0 : τ = 0 := by
      rcases hτ with h | ⟨i, hi, -⟩
      · exact AddMonoid.addOrderOf_eq_one_iff.mp h
      · simp at hi
    subst hτ0
    have hξ : ξ ≠ 0 := fun hξ => hξne (Prod.ext rfl hξ)
    rw [Paqbr83C3.fourier3_chartSet]
    simp only [mul_zero, AddChar.map_zero_eq_one, one_mul]
    -- sum of chart moments = moment of disjoint union D
    have hsum : ∑ i : ZMod s, Paqbr83C3.fourier2 (E i) ξ
        = Paqbr83C3.fourier2 D ξ := by
      rw [hunion, Paqbr83C3.fourier2, Finset.sum_biUnion]
      · apply Finset.sum_congr rfl
        intro i _
        rfl
      · intro i _ j _ hij
        exact hdisj i j hij
    rw [hsum]
    exact hDzero ξ hξ hξq hξr

/-! ## Standard digit spectrum from CM T1/T2 -/

/-- Digit value: free base-`p` digits exactly at selected levels
`I ⊆ [1, e]`, digit at level `i` in place `p ^ (e - i)` (reflected:
its differences have order `p ^ i`). -/
def digitVal (p e : ℕ) (I : Finset ℕ) (d : I → Fin p) : ℕ :=
  ∑ i : I, (d i : ℕ) * p ^ (e - i.1)

/-- Digit frequency set on one axis. -/
def digitAxis (p e : ℕ) (I : Finset ℕ) : Finset (ZMod (p ^ e)) :=
  Finset.univ.image (fun d : I → Fin p => (digitVal p e I d : ZMod (p ^ e)))

theorem geom_bound (p : ℕ) (hp : 1 ≤ p) :
    ∀ e : ℕ, ∑ k ∈ Finset.range e, (p - 1) * p ^ k = p ^ e - 1 := by
  intro e
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, ih]
    have hpe : 1 ≤ p ^ e := Nat.one_le_pow e p hp
    have h1 : (p - 1) * p ^ e = p * p ^ e - p ^ e := by
      rw [Nat.sub_mul, one_mul]
    rw [h1, pow_succ']
    have h2 : p ^ e ≤ p * p ^ e := Nat.le_mul_of_pos_left _ hp
    omega

/-- Digit values are literal representatives below `p ^ e`. -/
theorem digitVal_lt {p e : ℕ} (hp : 1 ≤ p) {I : Finset ℕ}
    (hI : I ⊆ Finset.Icc 1 e) (d : I → Fin p) :
    digitVal p e I d < p ^ e := by
  classical
  have hle : digitVal p e I d
      ≤ ∑ i : I, (p - 1) * p ^ (e - i.1) := by
    apply Finset.sum_le_sum
    intro i _
    apply Nat.mul_le_mul_right
    have := (d i).2
    omega
  have hsum : ∑ i : I, (p - 1) * p ^ (e - i.1)
      ≤ ∑ k ∈ Finset.range e, (p - 1) * p ^ k := by
    have himage : ∑ i : I, (p - 1) * p ^ (e - i.1)
        = ∑ k ∈ I.image (fun i => e - i),
            (p - 1) * p ^ k := by
      rw [Finset.sum_coe_sort I (fun x => (p - 1) * p ^ (e - x)),
        Finset.sum_image]
      · intro i hi j hj hij
        have hi' := hI hi; rw [Finset.mem_Icc] at hi'
        have hj' := hI hj; rw [Finset.mem_Icc] at hj'
        simp only [] at hij
        omega
    rw [himage]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      rw [Finset.mem_image] at hk
      obtain ⟨i, hi, rfl⟩ := hk
      have hi' := hI hi; rw [Finset.mem_Icc] at hi'
      rw [Finset.mem_range]
      omega
    · intro k _ _
      exact Nat.zero_le _
  rw [geom_bound p hp e] at hsum
  have hpe : 1 ≤ p ^ e := Nat.one_le_pow e p hp
  omega

/-- Digit extraction: the level-`i` digit is recovered by
`(value / p ^ (e - i)) % p`. -/
theorem digitVal_extract {p e : ℕ} (hp : 1 ≤ p) {I : Finset ℕ}
    (hI : I ⊆ Finset.Icc 1 e) (d : I → Fin p) (i : I) :
    (d i : ℕ) = (digitVal p e I d / p ^ (e - i.1)) % p := by
  classical
  have hiI := hI i.2; rw [Finset.mem_Icc] at hiI
  -- split the sum into low (j > i), middle (j = i), high (j < i)
  have hsplit : digitVal p e I d
      = (∑ j ∈ Finset.univ.filter (fun j : I => i.1 < j.1),
            (d j : ℕ) * p ^ (e - j.1))
        + (d i : ℕ) * p ^ (e - i.1)
        + ∑ j ∈ Finset.univ.filter (fun j : I => j.1 < i.1),
            (d j : ℕ) * p ^ (e - j.1) := by
    rw [digitVal, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : I => i.1 < j.1)]
    have hnot : ∑ j ∈ Finset.univ.filter (fun j : I => ¬ i.1 < j.1),
          (d j : ℕ) * p ^ (e - j.1)
        = (d i : ℕ) * p ^ (e - i.1)
          + ∑ j ∈ Finset.univ.filter (fun j : I => j.1 < i.1),
              (d j : ℕ) * p ^ (e - j.1) := by
      have hfilter : Finset.univ.filter (fun j : I => ¬ i.1 < j.1)
          = insert i (Finset.univ.filter (fun j : I => j.1 < i.1)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert]
        constructor
        · intro hj
          by_cases hji : j = i
          · exact Or.inl hji
          · right
            have hne : j.1 ≠ i.1 := fun h => hji (Subtype.ext h)
            omega
        · rintro (rfl | hj)
          · omega
          · omega
      rw [hfilter, Finset.sum_insert]
      simp
    rw [hnot]
    ring
  -- low part bound
  have hlow : (∑ j ∈ Finset.univ.filter (fun j : I => i.1 < j.1),
        (d j : ℕ) * p ^ (e - j.1)) < p ^ (e - i.1) := by
    have hle : (∑ j ∈ Finset.univ.filter (fun j : I => i.1 < j.1),
          (d j : ℕ) * p ^ (e - j.1))
        ≤ ∑ j ∈ Finset.univ.filter (fun j : I => i.1 < j.1),
            (p - 1) * p ^ (e - j.1) := by
      apply Finset.sum_le_sum
      intro j _
      apply Nat.mul_le_mul_right
      have := (d j).2
      omega
    have hsum : (∑ j ∈ Finset.univ.filter (fun j : I => i.1 < j.1),
          (p - 1) * p ^ (e - j.1))
        ≤ ∑ k ∈ Finset.range (e - i.1), (p - 1) * p ^ k := by
      have himage : (∑ j ∈ Finset.univ.filter
            (fun j : I => i.1 < j.1), (p - 1) * p ^ (e - j.1))
          = ∑ k ∈ (Finset.univ.filter
              (fun j : I => i.1 < j.1)).image (fun j => e - j.1),
              (p - 1) * p ^ k := by
        rw [Finset.sum_image]
        · intro j hj k hk hjk
          have hjI := hI j.2; rw [Finset.mem_Icc] at hjI
          have hkI := hI k.2; rw [Finset.mem_Icc] at hkI
          apply Subtype.ext
          simp only [] at hjk
          omega
      rw [himage]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        rw [Finset.mem_image] at hk
        obtain ⟨j, hj, rfl⟩ := hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hjI := hI j.2; rw [Finset.mem_Icc] at hjI
        rw [Finset.mem_range]
        omega
      · intro k _ _
        exact Nat.zero_le _
    rw [geom_bound p hp (e - i.1)] at hsum
    have hpe : 1 ≤ p ^ (e - i.1) := Nat.one_le_pow _ p hp
    omega
  -- high part divisible by p ^ (e - i + 1)
  obtain ⟨B, hB⟩ : p ^ (e - i.1 + 1)
      ∣ ∑ j ∈ Finset.univ.filter (fun j : I => j.1 < i.1),
          (d j : ℕ) * p ^ (e - j.1) := by
    apply Finset.dvd_sum
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hjI := hI j.2; rw [Finset.mem_Icc] at hjI
    have hexp : e - j.1 = (e - i.1 + 1) + (i.1 - j.1 - 1) := by omega
    refine ⟨(d j : ℕ) * p ^ (i.1 - j.1 - 1), ?_⟩
    rw [hexp, pow_add]
    ring
  rw [hsplit, hB]
  have hfact : (∑ j ∈ Finset.univ.filter (fun j : I => i.1 < j.1),
        (d j : ℕ) * p ^ (e - j.1))
      + (d i : ℕ) * p ^ (e - i.1) + p ^ (e - i.1 + 1) * B
      = (∑ j ∈ Finset.univ.filter (fun j : I => i.1 < j.1),
          (d j : ℕ) * p ^ (e - j.1))
        + p ^ (e - i.1) * ((d i : ℕ) + p * B) := by
    rw [pow_succ]
    ring
  rw [hfact, Nat.add_mul_div_left _ _ (pow_pos hp _),
    Nat.div_eq_of_lt hlow, zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (d i).2]

/-- Digit cardinality is exact. -/
theorem digitAxis_card {p e : ℕ} (hp : 1 ≤ p) {I : Finset ℕ}
    (hI : I ⊆ Finset.Icc 1 e) :
    (digitAxis p e I).card = p ^ I.card := by
  classical
  rw [digitAxis, Finset.card_image_of_injective]
  · rw [Finset.card_univ, Fintype.card_pi]
    simp [Finset.prod_const, Fintype.card_coe]
  · intro d d' hdd
    have hval : digitVal p e I d = digitVal p e I d' := by
      have hmod : digitVal p e I d ≡ digitVal p e I d' [MOD p ^ e] :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mp hdd
      exact hmod.eq_of_lt_of_lt (digitVal_lt hp hI d)
        (digitVal_lt hp hI d')
    funext i
    apply Fin.ext
    rw [digitVal_extract hp hI d i, digitVal_extract hp hI d' i, hval]

/-- **Difference order of digit frequencies.**  Distinct digit
frequencies differ at a maximal selected level `i`, and their
difference has exact order `p ^ i`: higher selected digits agree,
lower ones are absorbed modulo `p ^ (e - i + 1)`. -/
theorem digitAxis_sub_order {p e : ℕ} (hp : p.Prime) {I : Finset ℕ}
    (hI : I ⊆ Finset.Icc 1 e)
    {y z : ZMod (p ^ e)} (hy : y ∈ digitAxis p e I)
    (hz : z ∈ digitAxis p e I) (hyz : y ≠ z) :
    ∃ i ∈ I, addOrderOf (z - y) = p ^ i := by
  classical
  obtain ⟨d, -, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨d', -, rfl⟩ := Finset.mem_image.mp hz
  have hdd : d ≠ d' := by
    intro h
    apply hyz
    rw [h]
  have hSne : (Finset.univ.filter (fun i : I => d i ≠ d' i)).Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    apply hdd
    funext i
    by_contra hi
    have : i ∈ Finset.univ.filter (fun i : I => d i ≠ d' i) := by
      simp [hi]
    rw [hcon] at this
    simp at this
  obtain ⟨i, hiS, himax⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun i : I => d i ≠ d' i))
    (fun i : I => i.1) hSne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiS
  have hmax : ∀ j : I, d j ≠ d' j → j.1 ≤ i.1 := by
    intro j hj
    exact himax j (by simp [hj])
  have hiI := hI i.2; rw [Finset.mem_Icc] at hiI
  -- integer difference of digit values
  have hV : ((digitVal p e I d' : ℕ) : ℤ) - (digitVal p e I d : ℕ)
      = ∑ j : I, ((d' j : ℤ) - (d j : ℤ)) * (p : ℤ) ^ (e - j.1) := by
    rw [digitVal, digitVal]
    push_cast
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hterm_zero : ∀ j : I, i.1 < j.1 →
      ((d' j : ℤ) - (d j : ℤ)) * (p : ℤ) ^ (e - j.1) = 0 := by
    intro j hj
    have hjeq : d j = d' j := by
      by_contra hne
      have := hmax j hne
      omega
    rw [← hjeq]
    simp
  have hdvd_low : (p : ℤ) ^ (e - i.1)
      ∣ ((digitVal p e I d' : ℕ) : ℤ) - (digitVal p e I d : ℕ) := by
    rw [hV]
    apply Finset.dvd_sum
    intro j _
    by_cases hj : i.1 < j.1
    · rw [hterm_zero j hj]
      exact dvd_zero _
    · have hjI := hI j.2; rw [Finset.mem_Icc] at hjI
      have hexp : e - j.1 = (e - i.1) + (i.1 - j.1) := by omega
      rw [hexp, pow_add]
      exact Dvd.dvd.mul_left (dvd_mul_right _ _) _
  obtain ⟨T, hT⟩ : ∃ T : ℤ,
      ((digitVal p e I d' : ℕ) : ℤ) - (digitVal p e I d : ℕ)
        = (p : ℤ) ^ (e - i.1) * ((d' i : ℤ) - (d i : ℤ))
          + (p : ℤ) ^ (e - i.1 + 1) * T := by
    have hdvd : (p : ℤ) ^ (e - i.1 + 1)
        ∣ (((digitVal p e I d' : ℕ) : ℤ) - (digitVal p e I d : ℕ))
          - (p : ℤ) ^ (e - i.1) * ((d' i : ℤ) - (d i : ℤ)) := by
      have hsplit : (∑ j : I, ((d' j : ℤ) - (d j : ℤ))
            * (p : ℤ) ^ (e - j.1))
          = ((d' i : ℤ) - (d i : ℤ)) * (p : ℤ) ^ (e - i.1)
            + ∑ j ∈ Finset.univ.erase i,
                ((d' j : ℤ) - (d j : ℤ)) * (p : ℤ) ^ (e - j.1) :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
      rw [hV, hsplit]
      have hcomm : (p : ℤ) ^ (e - i.1) * ((d' i : ℤ) - (d i : ℤ))
          = ((d' i : ℤ) - (d i : ℤ)) * (p : ℤ) ^ (e - i.1) := by ring
      rw [hcomm, add_sub_cancel_left]
      apply Finset.dvd_sum
      intro j hj
      rw [Finset.mem_erase] at hj
      by_cases hjlt : i.1 < j.1
      · rw [hterm_zero j hjlt]
        exact dvd_zero _
      · have hjI := hI j.2; rw [Finset.mem_Icc] at hjI
        have hne : j.1 ≠ i.1 := fun h => hj.1 (Subtype.ext h)
        have hexp : e - j.1 = (e - i.1 + 1) + (i.1 - j.1 - 1) := by
          omega
        refine ⟨((d' j : ℤ) - (d j : ℤ)) * (p : ℤ) ^ (i.1 - j.1 - 1), ?_⟩
        rw [hexp, pow_add]
        ring
    obtain ⟨T, hT⟩ := hdvd
    exact ⟨T, by linear_combination hT⟩
  -- cast difference
  have hdiff : (digitVal p e I d' : ZMod (p ^ e))
        - (digitVal p e I d : ZMod (p ^ e))
      = ((((digitVal p e I d' : ℕ) : ℤ)
          - (digitVal p e I d : ℕ) : ℤ) : ZMod (p ^ e)) := by
    push_cast
    ring
  have hpow_i : p ^ i.1 • ((digitVal p e I d' : ZMod (p ^ e))
        - (digitVal p e I d : ZMod (p ^ e))) = 0 := by
    rw [hdiff, nsmul_eq_mul]
    have hcast : ((p ^ i.1 : ℕ) : ZMod (p ^ e))
        = (((p : ℤ) ^ i.1 : ℤ) : ZMod (p ^ e)) := by push_cast; ring
    rw [hcast, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
    obtain ⟨K, hK⟩ := hdvd_low
    refine ⟨K, ?_⟩
    rw [hK]
    have hexp : i.1 + (e - i.1) = e := by omega
    calc (p : ℤ) ^ i.1 * ((p : ℤ) ^ (e - i.1) * K)
        = ((p : ℤ) ^ i.1 * (p : ℤ) ^ (e - i.1)) * K := by ring
      _ = (p : ℤ) ^ e * K := by rw [← pow_add, hexp]
      _ = ((p ^ e : ℕ) : ℤ) * K := by push_cast; ring
  have hpow_pred : p ^ (i.1 - 1)
      • ((digitVal p e I d' : ZMod (p ^ e))
        - (digitVal p e I d : ZMod (p ^ e))) ≠ 0 := by
    intro hzero
    rw [hdiff, nsmul_eq_mul] at hzero
    have hcast : ((p ^ (i.1 - 1) : ℕ) : ZMod (p ^ e))
        = (((p : ℤ) ^ (i.1 - 1) : ℤ) : ZMod (p ^ e)) := by
      push_cast; ring
    rw [hcast, ← Int.cast_mul,
      ZMod.intCast_zmod_eq_zero_iff_dvd] at hzero
    rw [hT] at hzero
    have hexp1 : (i.1 - 1) + (e - i.1) = e - 1 := by omega
    have hexp2 : (i.1 - 1) + (e - i.1 + 1) = e := by omega
    have hfactor : (p : ℤ) ^ (i.1 - 1)
          * ((p : ℤ) ^ (e - i.1) * ((d' i : ℤ) - (d i : ℤ))
            + (p : ℤ) ^ (e - i.1 + 1) * T)
        = (p : ℤ) ^ (e - 1) * ((d' i : ℤ) - (d i : ℤ))
          + (p : ℤ) ^ e * T := by
      rw [mul_add, ← mul_assoc, ← pow_add, hexp1,
        ← mul_assoc, ← pow_add, hexp2]
    rw [hfactor] at hzero
    have hdvd : ((p ^ e : ℕ) : ℤ)
        ∣ (p : ℤ) ^ (e - 1) * ((d' i : ℤ) - (d i : ℤ)) := by
      obtain ⟨K, hK⟩ := hzero
      refine ⟨K - T, ?_⟩
      have hpe : ((p ^ e : ℕ) : ℤ) = (p : ℤ) ^ e := by
        push_cast; ring
      rw [hpe] at hK ⊢
      linear_combination hK
    obtain ⟨K, hK⟩ := hdvd
    have hpe : ((p ^ e : ℕ) : ℤ) = (p : ℤ) ^ (e - 1) * p := by
      have : e - 1 + 1 = e := by omega
      calc ((p ^ e : ℕ) : ℤ) = (p : ℤ) ^ e := by push_cast; ring
        _ = (p : ℤ) ^ (e - 1 + 1) := by rw [this]
        _ = (p : ℤ) ^ (e - 1) * p := by rw [pow_succ]
    rw [hpe] at hK
    have hδ : (d' i : ℤ) - (d i : ℤ) = p * K := by
      apply mul_left_cancel₀ (a := (p : ℤ) ^ (e - 1))
        (pow_ne_zero (e - 1) (show (p : ℤ) ≠ 0 by
          exact_mod_cast hp.ne_zero))
      rw [hK]
      ring
    -- p divides the digit difference, but it is nonzero and < p
    have hdvd_nat : p ∣ ((d' i : ℤ) - (d i : ℤ)).natAbs := by
      rw [← Int.natCast_dvd]
      exact ⟨K, hδ⟩
    have hlt : ((d' i : ℤ) - (d i : ℤ)).natAbs < p := by
      have h1 := (d i).2
      have h2 := (d' i).2
      rcases le_total (d i : ℕ) (d' i : ℕ) with hle | hle
      · have heq : ((d' i : ℤ) - (d i : ℤ)).natAbs
            = (d' i : ℕ) - (d i : ℕ) := by
          rw [show ((d' i : ℤ) - (d i : ℤ))
              = (((d' i : ℕ) - (d i : ℕ) : ℕ) : ℤ) by
            rw [Int.natCast_sub hle]]
          simp
        rw [heq]; omega
      · have heq : ((d' i : ℤ) - (d i : ℤ)).natAbs
            = (d i : ℕ) - (d' i : ℕ) := by
          rw [show ((d' i : ℤ) - (d i : ℤ))
              = -(((d i : ℕ) - (d' i : ℕ) : ℕ) : ℤ) by
            rw [Int.natCast_sub hle]; push_cast; ring]
          simp
        rw [heq]; omega
    have hpos : 0 < ((d' i : ℤ) - (d i : ℤ)).natAbs := by
      rw [Int.natAbs_pos]
      intro hcon
      apply hiS
      apply Fin.ext
      have : (d' i : ℤ) = (d i : ℤ) := by linarith
      exact_mod_cast this.symm
    have := Nat.le_of_dvd hpos hdvd_nat
    omega
  -- conclude order
  refine ⟨i.1, i.2, ?_⟩
  have hdvd : addOrderOf ((digitVal p e I d' : ZMod (p ^ e))
        - (digitVal p e I d : ZMod (p ^ e))) ∣ p ^ i.1 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr hpow_i
  obtain ⟨k, hkle, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  rw [hk]
  congr 1
  by_contra hne
  have hklt : k ≤ i.1 - 1 := by omega
  apply hpow_pred
  have hexp : i.1 - 1 = (i.1 - 1 - k) + k := by omega
  rw [hexp, pow_add, mul_nsmul, smul_comm]
  have hzero : p ^ k • ((digitVal p e I d' : ZMod (p ^ e))
        - (digitVal p e I d : ZMod (p ^ e))) = 0 := by
    rw [← hk]
    exact addOrderOf_nsmul_eq_zero _
  rw [hzero, smul_zero]

theorem char2_add_right {m n : ℕ} [NeZero m] [NeZero n]
    (x y ξ : ZMod m × ZMod n) :
    Paqbr83C3.char2 x (y + ξ)
      = Paqbr83C3.char2 x y * Paqbr83C3.char2 x ξ := by
  rw [Paqbr83C3.char2_comm x (y + ξ), char2_add_left,
    Paqbr83C3.char2_comm y x, Paqbr83C3.char2_comm ξ x]

theorem char3_add_right {s m n : ℕ} [NeZero s] [NeZero m] [NeZero n]
    (x y ξ : ZMod s × (ZMod m × ZMod n)) :
    Paqbr83C3.char3 x (y + ξ)
      = Paqbr83C3.char3 x y * Paqbr83C3.char3 x ξ := by
  rw [Paqbr83C3.char3_comm x (y + ξ), char3_add_left,
    Paqbr83C3.char3_comm y x, Paqbr83C3.char3_comm ξ x]

theorem char3_neg_right {s m n : ℕ} [NeZero s] [NeZero m] [NeZero n]
    (x ξ : ZMod s × (ZMod m × ZMod n)) :
    Paqbr83C3.char3 x (-ξ) = star (Paqbr83C3.char3 x ξ) := by
  rw [Paqbr83C3.char3_comm x (-ξ), char3_neg_left,
    Paqbr83C3.char3_comm ξ x]

/-- Standard digit spectrum in `C_s × H`: `s`-coordinate free iff
`1 ∈ Is` (the pure `s` marker), horizontal coordinates digit sets at
the selected levels. -/
def digitSpectrum (s q r b c : ℕ) [NeZero s] (Is I J : Finset ℕ) :
    Finset (ZMod s × (ZMod (q ^ b) × ZMod (r ^ c))) :=
  (if 1 ∈ Is then Finset.univ else {0})
    ×ˢ (digitAxis q b I ×ˢ digitAxis r c J)

theorem digitSpectrum_card {s q r b c : ℕ} [NeZero s] (hs : 1 ≤ s)
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    {Is I J : Finset ℕ} (hIs : Is ⊆ Finset.Icc 1 1)
    (hI : I ⊆ Finset.Icc 1 b) (hJ : J ⊆ Finset.Icc 1 c) :
    (digitSpectrum s q r b c Is I J).card
      = s ^ Is.card * (q ^ I.card * r ^ J.card) := by
  classical
  haveI : NeZero s := ⟨by omega⟩
  have hsaxis : (if 1 ∈ Is then (Finset.univ : Finset (ZMod s))
        else {0}).card = s ^ Is.card := by
    by_cases h1 : 1 ∈ Is
    · rw [if_pos h1]
      have hIs1 : Is = {1} := by
        apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr h1)
        intro x hx
        have := hIs hx
        rw [Finset.mem_Icc] at this
        simp only [Finset.mem_singleton]
        omega
      rw [hIs1]
      simp [ZMod.card]
    · rw [if_neg h1]
      have hIs0 : Is = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro x hx
        have := hIs hx
        rw [Finset.mem_Icc] at this
        apply h1
        have : x = 1 := by omega
        rwa [this] at hx
      rw [hIs0]
      simp
  rw [digitSpectrum, Finset.card_product, Finset.card_product,
    hsaxis, digitAxis_card hq hI, digitAxis_card hr hJ]

/-- **Digit spectrum from CM T1/T2.**  A CM set in `C_s × H` with
profile `(Is, I, J)` has the standard digit set as a genuine
spectral mate: cardinality by T1, column orthogonality by T2
(difference orders are `1` or selected pure orders), row
orthogonality by the square-matrix identity `M.conjTransposeM = nI ⇒ MM.conjTranspose = nI`. -/
theorem spectralPair3_digitSpectrum_of_cmProfile3 {s q r b c : ℕ}
    [NeZero s] [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hs : s.Prime) (hq : q.Prime) (hr : r.Prime)
    {X : Finset (ZMod s × (ZMod (q ^ b) × ZMod (r ^ c)))}
    {Is I J : Finset ℕ}
    (hCM : Paqbr83C3.CMProfile3 X Is I J) :
    Paqbr83C3.SpectralPair3 X (digitSpectrum s q r b c Is I J) := by
  classical
  obtain ⟨hIs, hI, hJ, hcard, hzero⟩ := hCM
  set Y := digitSpectrum s q r b c Is I J with hY
  have hYcard : Y.card = s ^ Is.card * (q ^ I.card * r ^ J.card) :=
    digitSpectrum_card hs.pos hq.pos hr.pos hIs hI hJ
  have hcardXY : X.card = Y.card := by rw [hcard, hYcard]
  -- axis difference orders for digit frequencies
  have haxis_s : ∀ y z : ZMod s × (ZMod (q ^ b) × ZMod (r ^ c)),
      y ∈ Y → z ∈ Y →
      addOrderOf (z.1 - y.1) = 1 ∨
        ∃ i ∈ Is, addOrderOf (z.1 - y.1) = s ^ i := by
    intro y z hy hz
    rw [hY, digitSpectrum, Finset.mem_product] at hy hz
    by_cases h1 : 1 ∈ Is
    · by_cases heq : z.1 = y.1
      · left
        rw [heq, sub_self]
        exact addOrderOf_zero
      · right
        refine ⟨1, h1, ?_⟩
        haveI : Fact s.Prime := ⟨hs⟩
        rw [pow_one]
        apply addOrderOf_eq_prime _ (sub_ne_zero.mpr heq)
        rw [nsmul_eq_mul]
        simp
    · left
      rw [if_neg h1] at hy hz
      simp only [Finset.mem_singleton] at hy hz
      rw [hy.1, hz.1, sub_self]
      exact addOrderOf_zero
  have haxis_q : ∀ y z : ZMod s × (ZMod (q ^ b) × ZMod (r ^ c)),
      y ∈ Y → z ∈ Y →
      addOrderOf (z.2.1 - y.2.1) = 1 ∨
        ∃ i ∈ I, addOrderOf (z.2.1 - y.2.1) = q ^ i := by
    intro y z hy hz
    rw [hY, digitSpectrum, Finset.mem_product, Finset.mem_product]
      at hy hz
    by_cases heq : z.2.1 = y.2.1
    · left
      rw [heq, sub_self]
      exact addOrderOf_zero
    · right
      exact digitAxis_sub_order hq hI hy.2.1 hz.2.1
        (fun h => heq h.symm)
  have haxis_r : ∀ y z : ZMod s × (ZMod (q ^ b) × ZMod (r ^ c)),
      y ∈ Y → z ∈ Y →
      addOrderOf (z.2.2 - y.2.2) = 1 ∨
        ∃ j ∈ J, addOrderOf (z.2.2 - y.2.2) = r ^ j := by
    intro y z hy hz
    rw [hY, digitSpectrum, Finset.mem_product, Finset.mem_product]
      at hy hz
    by_cases heq : z.2.2 = y.2.2
    · left
      rw [heq, sub_self]
      exact addOrderOf_zero
    · right
      exact digitAxis_sub_order hr hJ hy.2.2 hz.2.2
        (fun h => heq h.symm)
  -- column orthogonality from T2
  have hcol : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z →
      ∑ x ∈ X, star (Paqbr83C3.char3 x y) * Paqbr83C3.char3 x z = 0 := by
    intro y hy z hz hyz
    have hsum : ∑ x ∈ X, star (Paqbr83C3.char3 x y)
          * Paqbr83C3.char3 x z
        = Paqbr83C3.fourier3 X (z - y) := by
      rw [Paqbr83C3.fourier3]
      apply Finset.sum_congr rfl
      intro x _
      have hsub : z - y = z + (-y) := (sub_eq_add_neg z y).symm ▸ rfl
      rw [hsub, char3_add_right, char3_neg_right]
      ring
    rw [hsum]
    apply hzero
    · exact sub_ne_zero.mpr (fun h => hyz h.symm)
    · -- s-axis order of z - y
      have h := haxis_s y z hy hz
      have hfst : (z - y).1 = z.1 - y.1 := rfl
      rwa [hfst]
    · have h := haxis_q y z hy hz
      have hfst : (z - y).2.1 = z.2.1 - y.2.1 := rfl
      rwa [hfst]
    · have h := haxis_r y z hy hz
      have hfst : (z - y).2.2 = z.2.2 - y.2.2 := rfl
      rwa [hfst]
  refine ⟨hcardXY, hcol, ?_⟩
  -- row orthogonality via square matrix
  intro x hx x' hx' hxx
  set n := X.card with hn
  have hn0 : 0 < n := by
    rw [hcard]
    exact Nat.mul_pos (pow_pos hs.pos _)
      (Nat.mul_pos (pow_pos hq.pos _) (pow_pos hr.pos _))
  have eX : X ≃ Fin n := Fintype.equivFinOfCardEq (by simp [hn])
  have eY : Y ≃ Fin n := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, ← hcardXY, hn])
  set M : Matrix (Fin n) (Fin n) ℂ :=
    fun i j => Paqbr83C3.char3 (eX.symm i).val (eY.symm j).val with hM
  have hMM : M.conjTranspose * M = (n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j
    rw [Matrix.mul_apply]
    have hsum : ∑ k : Fin n, M.conjTranspose i k * M k j
        = ∑ x ∈ X, star (Paqbr83C3.char3 x (eY.symm i).val)
            * Paqbr83C3.char3 x (eY.symm j).val := by
      rw [← Finset.sum_coe_sort X
        (fun x => star (Paqbr83C3.char3 x (eY.symm i).val)
          * Paqbr83C3.char3 x (eY.symm j).val)]
      rw [← Equiv.sum_comp eX.symm
        (fun x : X => star (Paqbr83C3.char3 x.val (eY.symm i).val)
          * Paqbr83C3.char3 x.val (eY.symm j).val)]
      apply Finset.sum_congr rfl
      intro k _
      rfl
    rw [hsum]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one]
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ)) ?_]
      · simp [hn]
      · intro x _
        have h1 : star (Paqbr83C3.char3 x (eY.symm i).val)
            = Paqbr83C3.char3 x (-(eY.symm i).val) :=
          (char3_neg_right x _).symm
        rw [h1, ← char3_add_right]
        simp [Paqbr83C3.char3, Paqbr83C3.char2]
    · rw [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero]
      apply hcol _ (eY.symm i).2 _ (eY.symm j).2
      intro hval
      apply hij
      have : eY.symm i = eY.symm j := Subtype.ext hval
      exact eY.symm.injective this
  have hdet : IsUnit M.det := by
    have h1 : (M.conjTranspose * M).det = (n : ℂ) ^ n := by
      rw [hMM, Matrix.det_smul, Matrix.det_one, mul_one]
      simp
    rw [Matrix.det_mul] at h1
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
    have hdetM : M.det ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h1
      exact pow_ne_zero n hnC h1.symm
    exact isUnit_iff_ne_zero.mpr hdetM
  have hMinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have hMH : M.conjTranspose = (n : ℂ) • M⁻¹ := by
    calc M.conjTranspose = M.conjTranspose * (M * M⁻¹) := by rw [hMinv, Matrix.mul_one]
      _ = (M.conjTranspose * M) * M⁻¹ := by rw [Matrix.mul_assoc]
      _ = (n : ℂ) • M⁻¹ := by
          rw [hMM, Matrix.smul_mul, Matrix.one_mul]
  have hMM' : M * M.conjTranspose = (n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [hMH, Matrix.mul_smul, hMinv]
  -- extract row orthogonality
  set i := eX ⟨x, hx⟩ with hi
  set i' := eX ⟨x', hx'⟩ with hi'
  have hii : i ≠ i' := by
    intro h
    apply hxx
    have : (⟨x, hx⟩ : X) = ⟨x', hx'⟩ := eX.injective h
    exact congrArg Subtype.val this
  have hentry : (M * M.conjTranspose) i' i = 0 := by
    rw [hMM', Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hii),
      smul_zero]
  rw [Matrix.mul_apply] at hentry
  have hsum : ∑ y ∈ Y, star (Paqbr83C3.char3 x y)
        * Paqbr83C3.char3 x' y
      = ∑ j : Fin n, M i' j * M.conjTranspose j i := by
    rw [← Finset.sum_coe_sort Y
      (fun y => star (Paqbr83C3.char3 x y) * Paqbr83C3.char3 x' y)]
    rw [← Equiv.sum_comp eY.symm
      (fun y : Y => star (Paqbr83C3.char3 x y.val)
        * Paqbr83C3.char3 x' y.val)]
    apply Finset.sum_congr rfl
    intro j _
    have hx_eq : (eX.symm i).val = x := by
      rw [hi]
      simp
    have hx'_eq : (eX.symm i').val = x' := by
      rw [hi']
      simp
    show star (Paqbr83C3.char3 x (eY.symm j).val)
        * Paqbr83C3.char3 x' (eY.symm j).val
      = M i' j * M.conjTranspose j i
    have hMij : ∀ a b : Fin n, M a b
        = Paqbr83C3.char3 (eX.symm a).val (eY.symm b).val :=
      fun a b => rfl
    rw [Matrix.conjTranspose_apply, hMij, hMij, hx_eq, hx'_eq]
    ring
  rw [hsum]
  exact hentry

/-! ## R2 assembly from R1 data -/

/-- **R2 actual CM lift.**  R1 data: graph slices `E_i` disjoint with
union `D`, every chart `C_j` tiling `H` against the common `D`.
Input: genuine two-primary tiling→CM for `D` and for every `C_j`
(named hypothesis, not proved here — the only remaining endpoint for
this lift).  Output: every `C_j` has the same pure profile, exactly
the complement of `D`'s; the chart shore is CM with pure `s` marker
`{1}` and cardinality `s * (q ^ · * r ^ ·)` (mixed modes lift per
chart, pure `s` from equal chart sizes); the graph shore is CM with
profile `(∅, ID, JD)`; both shores have standard digit spectra. -/
theorem reverse_of_r1_data {s q r b c : ℕ} [NeZero s]
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hs : s.Prime) (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {E C : ZMod s → Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    {D : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (hdisj : ∀ i i', i ≠ i' → Disjoint (E i) (E i'))
    (hunion : D = Finset.univ.biUnion E)
    (htile : ∀ j, Paqbr82D2.TilesWith D (C j))
    (hTileCM_D : ∃ I J, Paqbr83C3.CMProfile2 D I J ∧
      Paqbr83C3.ExactPureProfile2 D I J)
    (hTileCM_C : ∀ j, ∃ I J, Paqbr83C3.CMProfile2 (C j) I J ∧
      Paqbr83C3.ExactPureProfile2 (C j) I J) :
    ∃ ID JD,
      (∀ j, Paqbr83C3.CMProfile2 (C j) (Finset.Icc 1 b \ ID)
          (Finset.Icc 1 c \ JD) ∧
        Paqbr83C3.ExactPureProfile2 (C j) (Finset.Icc 1 b \ ID)
          (Finset.Icc 1 c \ JD)) ∧
      Paqbr83C3.CMProfile3 (Paqbr82D2.chartSet E) ∅ ID JD ∧
      Paqbr83C3.CMProfile3 (Paqbr82D2.chartSet C) {1}
        (Finset.Icc 1 b \ ID) (Finset.Icc 1 c \ JD) ∧
      (Paqbr82D2.chartSet E).card = q ^ ID.card * r ^ JD.card ∧
      (Paqbr82D2.chartSet C).card
        = s * (q ^ (Finset.Icc 1 b \ ID).card
            * r ^ (Finset.Icc 1 c \ JD).card) ∧
      Paqbr83C3.SpectralPair3 (Paqbr82D2.chartSet E)
        (digitSpectrum s q r b c ∅ ID JD) ∧
      Paqbr83C3.SpectralPair3 (Paqbr82D2.chartSet C)
        (digitSpectrum s q r b c {1} (Finset.Icc 1 b \ ID)
          (Finset.Icc 1 c \ JD)) := by
  obtain ⟨ID, JD, hDCM, hDexact⟩ := hTileCM_D
  have hsame := same_profile_of_common_complement hq hr hqr hDCM
    hDexact htile hTileCM_C
  have hEcm := cmProfile3_graph hdisj hunion hDCM
  have hCcm := cmProfile3_of_charts (fun j => (hsame j).1)
  refine ⟨ID, JD, hsame, hEcm, hCcm, ?_, ?_,
    spectralPair3_digitSpectrum_of_cmProfile3 hs hq hr hEcm,
    spectralPair3_digitSpectrum_of_cmProfile3 hs hq hr hCcm⟩
  · have h := hEcm.2.2.2.1
    simpa using h
  · have h := hCcm.2.2.2.1
    simpa using h

/-- Adapter consuming Batch83C2's R1 conclusion shape verbatim
(`TilesWith83`, disjoint slices, `D = univ.biUnion E`). -/
theorem reverse_of_terminal83C2 {s q r b c : ℕ} [NeZero s]
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hs : s.Prime) (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {E C : ZMod s → Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    {D : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (htile83 : ∀ j, Paqbr83C2.TilesWith83 D (C j))
    (hdisj : ∀ i i', i ≠ i' → Disjoint (E i) (E i'))
    (hunion : D = Finset.univ.biUnion E)
    (hTileCM_D : ∃ I J, Paqbr83C3.CMProfile2 D I J ∧
      Paqbr83C3.ExactPureProfile2 D I J)
    (hTileCM_C : ∀ j, ∃ I J, Paqbr83C3.CMProfile2 (C j) I J ∧
      Paqbr83C3.ExactPureProfile2 (C j) I J) :
    ∃ ID JD,
      Paqbr83C3.CMProfile3 (Paqbr82D2.chartSet E) ∅ ID JD ∧
      Paqbr83C3.CMProfile3 (Paqbr82D2.chartSet C) {1}
        (Finset.Icc 1 b \ ID) (Finset.Icc 1 c \ JD) ∧
      Paqbr83C3.SpectralPair3 (Paqbr82D2.chartSet E)
        (digitSpectrum s q r b c ∅ ID JD) ∧
      Paqbr83C3.SpectralPair3 (Paqbr82D2.chartSet C)
        (digitSpectrum s q r b c {1} (Finset.Icc 1 b \ ID)
          (Finset.Icc 1 c \ JD)) := by
  obtain ⟨ID, JD, -, hE, hC, -, -, hspecE, hspecC⟩ :=
    reverse_of_r1_data hs hq hr hqr hdisj hunion
      (fun j => htile83 j) hTileCM_D hTileCM_C
  exact ⟨ID, JD, hE, hC, hspecE, hspecC⟩

/-- Full R1-input form: Batch83C2 `terminal_common_complement83C2`
inputs verbatim (slice tiling equations, rectangle identity, equal
chart cardinalities, reducedness of `F_s[H]`) plus two-primary
tiling→CM.  The rectangle/equal-card/reducedness suppliers are the
D1 line; they are named hypotheses here, not hidden. -/
theorem reverse_of_terminal_inputs83C2 {s q r b c : ℕ} [NeZero s]
    [NeZero (q ^ b)] [NeZero (r ^ c)] [Fact s.Prime]
    (hs : s.Prime) (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {E C : ZMod s → Finset (ZMod (q ^ b) × ZMod (r ^ c))} {m : ℕ}
    (htile : ∀ c₀ : ZMod s,
      ∑ i, Paqbr83C2.mask83 (E i)
        * Paqbr83C2.mask83 (C (c₀ - i)) = Paqbr83C2.allOnes83)
    (hrect : ∀ i i' j j' : ZMod s,
      Paqbr83C2.mask83 (E i) * Paqbr83C2.mask83 (C j)
        - Paqbr83C2.mask83 (E i') * Paqbr83C2.mask83 (C j)
        - Paqbr83C2.mask83 (E i) * Paqbr83C2.mask83 (C j')
        + Paqbr83C2.mask83 (E i') * Paqbr83C2.mask83 (C j') = 0)
    (hCcard : ∀ j, (C j).card = m) (hm : 0 < m)
    (hred : ∀ y : AddMonoidAlgebra (ZMod s)
        (ZMod (q ^ b) × ZMod (r ^ c)), y * y = 0 → y = 0)
    (hTileCM : ∀ A : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      (∃ D, Paqbr82D2.TilesWith A D) →
      ∃ I J, Paqbr83C3.CMProfile2 A I J ∧
        Paqbr83C3.ExactPureProfile2 A I J) :
    ∃ (D : Finset (ZMod (q ^ b) × ZMod (r ^ c))) (ID JD : Finset ℕ),
      Paqbr83C3.CMProfile3 (Paqbr82D2.chartSet E) ∅ ID JD ∧
      Paqbr83C3.CMProfile3 (Paqbr82D2.chartSet C) {1}
        (Finset.Icc 1 b \ ID) (Finset.Icc 1 c \ JD) ∧
      Paqbr83C3.SpectralPair3 (Paqbr82D2.chartSet E)
        (digitSpectrum s q r b c ∅ ID JD) ∧
      Paqbr83C3.SpectralPair3 (Paqbr82D2.chartSet C)
        (digitSpectrum s q r b c {1} (Finset.Icc 1 b \ ID)
          (Finset.Icc 1 c \ JD)) := by
  obtain ⟨D, htileD, hdisj, hunion, -⟩ :=
    Paqbr83C2.terminal_common_complement83C2 E C m htile hrect hCcard
      hm hred
  have hTileCM_D := hTileCM D ⟨C 0, htileD 0⟩
  have hTileCM_C : ∀ j, ∃ I J, Paqbr83C3.CMProfile2 (C j) I J ∧
      Paqbr83C3.ExactPureProfile2 (C j) I J :=
    fun j => hTileCM (C j) ⟨D, tilesWith_symm (htileD j)⟩
  obtain ⟨ID, JD, hE, hC, hspecE, hspecC⟩ :=
    reverse_of_terminal83C2 hs hq hr hqr htileD hdisj hunion
      hTileCM_D hTileCM_C
  exact ⟨D, ID, JD, hE, hC, hspecE, hspecC⟩

/-! ## D3 top integration (conditional) -/

/-- **PAQBR literal cyclic iff, Batch84 D2 conditional assembly.**
Batch83C3's `paqbr_cyclic_iff_conditional` with `hReverse` replaced
by the R1-data supplier `hR1`: every nonempty product tile is, after
the R1 shore choice, either the graph shore `chartSet E` or the
equal-chart shore `chartSet C` for R1 data `(E, C, D)`.  The reverse
direction is then proved here (`reverse_of_r1_data` + digit spectrum)
from `hTileCM`, already an endpoint of the 83C3 top.  All other
endpoints verbatim from 83C3.  Final top remains **conditional** on
`hTwoPrimary`, `hTileCM`, `hP4`, `hChartsOrTile`, and `hR1` (D1). -/
theorem paqbr_cyclic_iff_conditional84D2 {p q r a b : ℕ}
    [NeZero (p ^ a)] [NeZero (q ^ b)] [NeZero r]
    [NeZero (p ^ a * q ^ b * r)]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hTwoPrimary :
      ∀ A B : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
        Paqbr83C3.SpectralPair2 A B →
        (∃ D, Paqbr82D2.TilesWith A D) ∧
          ∃ D, Paqbr82D2.TilesWith B D)
    (hTileCM : ∀ A : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
      (∃ D, Paqbr82D2.TilesWith A D) →
      ∃ I J, Paqbr83C3.CMProfile2 A I J ∧
        Paqbr83C3.ExactPureProfile2 A I J)
    (hP4 : ∀ (A : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
        (IA JA : Finset ℕ), Paqbr83C3.CMProfile2 A IA JA →
      ∃ D IB JB, ∀ B : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
        Paqbr83C3.SpectralPair2 A B → Paqbr82D2.TilesWith B D ∧
          Paqbr83C3.CMProfile2 B IB JB ∧
          Paqbr83C3.ExactPureProfile2 B IB JB)
    (hChartsOrTile :
      ∀ X Y : Finset (ZMod r × (ZMod (p ^ a) × ZMod (q ^ b))),
        Paqbr83C3.SpectralPair3 X Y → X.Nonempty →
        (∀ l j : ZMod r,
          Paqbr83C3.SpectralPair2 (Paqbr83C3.chartOf X l)
            (Paqbr83C3.chartOf Y j)) ∨
        ∃ D, Paqbr82D2.TilesWith X D)
    (hR1 :
      ∀ X : Finset (ZMod r × (ZMod (p ^ a) × ZMod (q ^ b))),
        X.Nonempty → (∃ D, Paqbr82D2.TilesWith X D) →
        ∃ (E C : ZMod r → Finset (ZMod (p ^ a) × ZMod (q ^ b)))
          (D : Finset (ZMod (p ^ a) × ZMod (q ^ b))),
          (X = Paqbr82D2.chartSet E ∨ X = Paqbr82D2.chartSet C) ∧
          (∀ i i', i ≠ i' → Disjoint (E i) (E i')) ∧
          D = Finset.univ.biUnion E ∧
          ∀ j, Paqbr82D2.TilesWith D (C j)) :
    ∀ X : Finset (ZMod (p ^ a * q ^ b * r)), X.Nonempty →
      ((∃ Y, Y.Nonempty ∧ Paqbr83C3.CyclicSpectralPair X Y) ↔
        ∃ D, Paqbr82D2.TilesWith X D) := by
  classical
  have hcop_pq : (p ^ a).Coprime (q ^ b) :=
    Nat.Coprime.pow a b ((Nat.coprime_primes hp hq).mpr hpq)
  have hcop_r : (p ^ a * q ^ b).Coprime r :=
    Nat.coprime_mul_iff_left.mpr
      ⟨Nat.Coprime.pow_left a ((Nat.coprime_primes hp hr).mpr hpr),
       Nat.Coprime.pow_left b ((Nat.coprime_primes hq hr).mpr hqr)⟩
  -- reverse endpoint in product form, proved from R1 data + hTileCM
  have hReverse : ∀ X : Finset (ZMod r × (ZMod (p ^ a) × ZMod (q ^ b))),
      X.Nonempty → (∃ D, Paqbr82D2.TilesWith X D) →
      ∃ Y, Y.Nonempty ∧ Paqbr83C3.SpectralPair3 X Y := by
    intro X hXne htileX
    obtain ⟨E, C, D, hXcase, hdisj, hunion, htileD⟩ :=
      hR1 X hXne htileX
    have hTileCM_D := hTileCM D ⟨C 0, htileD 0⟩
    have hTileCM_C : ∀ j, ∃ I J, Paqbr83C3.CMProfile2 (C j) I J ∧
        Paqbr83C3.ExactPureProfile2 (C j) I J :=
      fun j => hTileCM (C j) ⟨D, tilesWith_symm (htileD j)⟩
    obtain ⟨ID, JD, -, -, -, -, -, hspecE, hspecC⟩ :=
      reverse_of_r1_data hr hp hq hpq hdisj hunion htileD
        hTileCM_D hTileCM_C
    rcases hXcase with rfl | rfl
    · refine ⟨digitSpectrum r p q a b ∅ ID JD, ?_, hspecE⟩
      rw [← Finset.card_pos, ← hspecE.1]
      exact Finset.card_pos.mpr hXne
    · refine ⟨digitSpectrum r p q a b {1} (Finset.Icc 1 a \ ID)
        (Finset.Icc 1 b \ JD), ?_, hspecC⟩
      rw [← Finset.card_pos, ← hspecC.1]
      exact Finset.card_pos.mpr hXne
  intro X hXne
  constructor
  · rintro ⟨Y, -, hspec⟩
    have hspec3 : Paqbr83C3.SpectralPair3
        (X.image (Paqbr83C3.crtPhi3 hcop_r hcop_pq))
        (Y.image (Paqbr83C3.crtPsi3 hcop_r hcop_pq)) :=
      (Paqbr83C3.cyclicSpectralPair_crt3_iff hcop_r hcop_pq).mp hspec
    have hX'ne : (X.image (Paqbr83C3.crtPhi3 hcop_r hcop_pq)).Nonempty :=
      hXne.image _
    have htile' : Paqbr83C3.Tiles
        (X.image (Paqbr83C3.crtPhi3 hcop_r hcop_pq)) := by
      rcases hChartsOrTile _ _ hspec3 hX'ne with hcharts | htile
      · obtain ⟨D, I, J, D', I', J', hXtile, -⟩ :=
          Paqbr83C3.p6_forward_of_fixed_mate hr hp hq
            (fun h => hpr h.symm) (fun h => hqr h.symm)
            hcharts hTwoPrimary hTileCM hP4
        exact ⟨Paqbr82D2.zeroSlice D, hXtile⟩
      · exact htile
    exact (Paqbr83C3.tiles_crt3_iff hcop_r hcop_pq).mpr htile'
  · intro htile
    have htile' : Paqbr83C3.Tiles
        (X.image (Paqbr83C3.crtPhi3 hcop_r hcop_pq)) :=
      (Paqbr83C3.tiles_crt3_iff hcop_r hcop_pq).mp htile
    obtain ⟨Y', hY'ne, hspec3⟩ :=
      hReverse _ (hXne.image _) htile'
    refine ⟨Y'.image (Paqbr83C3.crtPsi3 hcop_r hcop_pq).symm,
      hY'ne.image _, ?_⟩
    have hspec : Paqbr83C3.SpectralTable
        (fun x y : ZMod (p ^ a * q ^ b * r) =>
          ZMod.stdAddChar (x * y))
        ((X.image (Paqbr83C3.crtPhi3 hcop_r hcop_pq)).image
          (Paqbr83C3.crtPhi3 hcop_r hcop_pq).symm)
        (Y'.image (Paqbr83C3.crtPsi3 hcop_r hcop_pq).symm) := by
      apply Paqbr83C3.spectralTable_image_equiv
        (Paqbr83C3.crtPhi3 hcop_r hcop_pq).symm.toEquiv
        (Paqbr83C3.crtPsi3 hcop_r hcop_pq).symm.toEquiv _ hspec3
      intro u v
      show ZMod.stdAddChar
          ((Paqbr83C3.crtPhi3 hcop_r hcop_pq).symm u
            * (Paqbr83C3.crtPsi3 hcop_r hcop_pq).symm v)
        = Paqbr83C3.char3 u v
      rw [← Paqbr83C3.char3_crtPhi3_crtPsi3 hcop_r hcop_pq
        ((Paqbr83C3.crtPhi3 hcop_r hcop_pq).symm u)
        ((Paqbr83C3.crtPsi3 hcop_r hcop_pq).symm v),
        AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    have hXX : (X.image (Paqbr83C3.crtPhi3 hcop_r hcop_pq)).image
        (Paqbr83C3.crtPhi3 hcop_r hcop_pq).symm = X := by
      simp [Finset.image_image]
    rw [hXX] at hspec
    exact hspec

/-! ## Regression example

`s = 2`, `H = ZMod (3^1) × ZMod (5^1)`, graph slices
`E_0 = univ`, `E_1 = ∅` (so `D = univ`), charts `C_j = {0}`.
Two-primary CM data supplied concretely: `D = univ` has exact profile
`({1}, {1})`, each `C_j = {0}` exact profile `(∅, ∅)` — the
complement.  `reverse_of_r1_data` is genuinely applied. -/

theorem example_reverse_of_r1_data :
    ∃ ID JD,
      Paqbr83C3.CMProfile3
        (Paqbr82D2.chartSet
          (fun i : ZMod 2 => if i = 0 then
            (Finset.univ : Finset (ZMod (3 ^ 1) × ZMod (5 ^ 1)))
            else ∅))
        ∅ ID JD ∧
      Paqbr83C3.CMProfile3
        (Paqbr82D2.chartSet
          (fun _ : ZMod 2 =>
            ({0} : Finset (ZMod (3 ^ 1) × ZMod (5 ^ 1)))))
        {1} (Finset.Icc 1 1 \ ID) (Finset.Icc 1 1 \ JD) ∧
      Paqbr83C3.SpectralPair3
        (Paqbr82D2.chartSet
          (fun i : ZMod 2 => if i = 0 then
            (Finset.univ : Finset (ZMod (3 ^ 1) × ZMod (5 ^ 1)))
            else ∅))
        (digitSpectrum 2 3 5 1 1 ∅ ID JD) ∧
      Paqbr83C3.SpectralPair3
        (Paqbr82D2.chartSet
          (fun _ : ZMod 2 =>
            ({0} : Finset (ZMod (3 ^ 1) × ZMod (5 ^ 1)))))
        (digitSpectrum 2 3 5 1 1 {1} (Finset.Icc 1 1 \ ID)
          (Finset.Icc 1 1 \ JD)) := by
  classical
  have hdisj : ∀ i i' : ZMod 2, i ≠ i' →
      Disjoint (if i = 0 then Finset.univ
          else (∅ : Finset (ZMod (3 ^ 1) × ZMod (5 ^ 1))))
        (if i' = 0 then Finset.univ else ∅) := by
    intro i i' hii
    have hi : i = 0 ∨ i = 1 := by decide +revert
    have hi' : i' = 0 ∨ i' = 1 := by decide +revert
    rcases hi with rfl | rfl <;> rcases hi' with rfl | rfl
    · exact absurd rfl hii
    · simp only [if_true, show (1 : ZMod 2) ≠ 0 by decide, if_false]
      exact disjoint_bot_right
    · simp only [show (1 : ZMod 2) ≠ 0 by decide, if_false, if_true]
      exact disjoint_bot_left
    · exact absurd rfl hii
  have hunion : (Finset.univ : Finset (ZMod (3 ^ 1) × ZMod (5 ^ 1)))
      = Finset.univ.biUnion
          (fun i : ZMod 2 => if i = 0 then Finset.univ else ∅) := by
    apply Finset.Subset.antisymm _ (Finset.subset_univ _)
    intro x _
    rw [Finset.mem_biUnion]
    exact ⟨0, Finset.mem_univ 0, by simp⟩
  have htile : ∀ j : ZMod 2,
      Paqbr82D2.TilesWith
        (Finset.univ : Finset (ZMod (3 ^ 1) × ZMod (5 ^ 1)))
        ({0} : Finset (ZMod (3 ^ 1) × ZMod (5 ^ 1))) := by
    intro j z
    refine ⟨⟨⟨z, Finset.mem_univ z⟩,
      ⟨0, Finset.mem_singleton_self 0⟩⟩, by simp, ?_⟩
    intro pair hb2
    have hb : pair.2.val = 0 := Finset.mem_singleton.mp pair.2.2
    have ha : pair.1.val = z := by
      have h2 : pair.1.val + pair.2.val = z := hb2
      rwa [hb, add_zero] at h2
    exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
  have hD : ∃ I J,
      Paqbr83C3.CMProfile2
          (Finset.univ : Finset (ZMod (3 ^ 1) × ZMod (5 ^ 1))) I J ∧
        Paqbr83C3.ExactPureProfile2
          (Finset.univ : Finset (ZMod (3 ^ 1) × ZMod (5 ^ 1))) I J := by
    refine ⟨{1}, {1}, ⟨by simp, by simp, ?_, ?_⟩, ?_, ?_⟩
    · simp [Finset.card_univ, Fintype.card_prod, ZMod.card]
    · intro ξ hξ _ _
      show Paqbr83C3.fourier2 Finset.univ ξ = 0
      rw [Paqbr83C3.fourier2]
      exact sum_char2_eq_zero hξ
    · intro i hi1 hi2
      interval_cases i
      simp only [Finset.mem_singleton]
      constructor
      · intro _
        trivial
      · intro _ ξ hξ2 hξ
        show Paqbr83C3.fourier2 Finset.univ ξ = 0
        rw [Paqbr83C3.fourier2]
        apply sum_char2_eq_zero
        intro hcon
        rw [hcon] at hξ
        simp at hξ
    · intro j hj1 hj2
      interval_cases j
      simp only [Finset.mem_singleton]
      constructor
      · intro _
        trivial
      · intro _ ξ hξ1 hξ
        show Paqbr83C3.fourier2 Finset.univ ξ = 0
        rw [Paqbr83C3.fourier2]
        apply sum_char2_eq_zero
        intro hcon
        rw [hcon] at hξ
        simp at hξ
  have hC : ∀ j : ZMod 2, ∃ I J,
      Paqbr83C3.CMProfile2
          ({0} : Finset (ZMod (3 ^ 1) × ZMod (5 ^ 1))) I J ∧
        Paqbr83C3.ExactPureProfile2
          ({0} : Finset (ZMod (3 ^ 1) × ZMod (5 ^ 1))) I J := by
    intro j
    refine ⟨∅, ∅, ⟨Finset.empty_subset _, Finset.empty_subset _,
      by simp, ?_⟩, ?_, ?_⟩
    · intro ξ hξ hq hr
      rcases hq with hq | ⟨i, hi, -⟩
      · rcases hr with hr | ⟨j, hj, -⟩
        · exfalso
          apply hξ
          exact Prod.ext (AddMonoid.addOrderOf_eq_one_iff.mp hq)
            (AddMonoid.addOrderOf_eq_one_iff.mp hr)
        · simp at hj
      · simp at hi
    · intro i hi1 hi2
      interval_cases i
      simp only [Finset.notMem_empty, iff_false]
      intro h
      have h0 := h (1, 0) rfl (by simp [ZMod.addOrderOf_one])
      simp [Paqbr83C3.fourier2, Paqbr83C3.char2] at h0
    · intro j hj1 hj2
      interval_cases j
      simp only [Finset.notMem_empty, iff_false]
      intro h
      have h0 := h (0, 1) rfl (by simp [ZMod.addOrderOf_one])
      simp [Paqbr83C3.fourier2, Paqbr83C3.char2] at h0
  obtain ⟨ID, JD, -, hE, hCcm, -, -, hspecE, hspecC⟩ :=
    reverse_of_r1_data (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hdisj hunion htile hD hC
  exact ⟨ID, JD, hE, hCcm, hspecE, hspecC⟩

#check @fourier2_mul_of_tilesWith
#check @cyclotomic_dvd_maskPolyQ
#check @pow_card_dvd_card_of_pureZerosQ
#check @pow_card_dvd_card_of_pureZerosR
#check @profile_complement_of_tilesWith
#check @same_profile_of_common_complement
#check @fourier3_chartSet_mixed_zero
#check @fourier3_chartSet_pure_s_zero
#check @cmProfile3_graph
#check @digitAxis_card
#check @digitAxis_sub_order
#check @spectralPair3_digitSpectrum_of_cmProfile3
#check @reverse_of_r1_data
#check @reverse_of_terminal83C2
#check @reverse_of_terminal_inputs83C2
#check @paqbr_cyclic_iff_conditional84D2
#check @example_reverse_of_r1_data

#print axioms fourier2_mul_of_tilesWith
#print axioms cyclotomic_dvd_maskPolyQ
#print axioms pow_card_dvd_card_of_pureZerosQ
#print axioms profile_complement_of_tilesWith
#print axioms same_profile_of_common_complement
#print axioms fourier3_chartSet_mixed_zero
#print axioms fourier3_chartSet_pure_s_zero
#print axioms cmProfile3_graph
#print axioms digitAxis_card
#print axioms digitAxis_sub_order
#print axioms spectralPair3_digitSpectrum_of_cmProfile3
#print axioms reverse_of_r1_data
#print axioms reverse_of_terminal_inputs83C2
#print axioms paqbr_cyclic_iff_conditional84D2
#print axioms example_reverse_of_r1_data

end Paqbr84D2
