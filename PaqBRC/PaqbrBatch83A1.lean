module

public import PaqBRC.PaqbrBatch82C1

@[expose] public section

namespace Paqbr83A1

open Matrix Finset Polynomial IntermediateField

/-!
# Batch 83, line A1: P3 native literal chart construction

Paper: PAQBR-main §3 (odd exponent-one absent prime), LEAN_MAP P3 row.
Batch82C1 supplied the Halmos core `halmos_commute82C1`, dephasing
`dephasedProj`/`dephaseUnitary`, and relative Galois coefficient
separation `galois_coeff_eq` *assuming* the relative basis
`1, ζ_s, …, ζ_s^{s-2}` over `K = ℚ(ζ_H)`.  This module discharges the
assembly residual named there:

* `relative_basis83A1`: the relative basis over `K = ℚ⟮ζ_H⟯` for
  `s` prime coprime to `H`, proved by cyclotomic degrees:
  `[ℚ(ζ_{sH}) : ℚ] = φ(sH) = (s-1)φ(H)`, `[K : ℚ] = φ(H)`, and
  `ℚ(ζ_s ζ_H) ⊆ K(ζ_s)`, forcing `[K(ζ_s) : K] = s - 1`.
* `chart_law83A1`: generic finite chart construction.  Rows `ι`,
  columns `κ`, literal tags in `Fin s`, raw Fourier matrix
  `F x y = ζ_s^{tag x · tag y} · h x y` with horizontal kernel `h`
  valued in an intermediate field `K ≤ ℂ` (closed under `star` on the
  values), and *full true spectrality*: both Gram identities
  `F * Fᴴ = n • 1` and `Fᴴ * F = n • 1`.  From these alone (plus the
  relative basis, discharged separately) it constructs the source-tag
  projections `P_i`, target-tag masks `E_t`, dephased projections
  `A_i = D^{-i} P_i D^i` with `D = Σ_t ζ_s^{-t} E_t`, proves the exact
  entry formula `A_i[y,y'] = n⁻¹ Σ_{x : tag x = i} conj(h x y) h x y'`
  (hence entries in `K`, empty chart `A_i = 0`), the two exact
  relative primitive-`s` coefficient laws (cross-tag compression and
  completeness off-block), and derives the Halmos inputs
  `hcomm`/`hcross` from actual complex orthogonality, concluding
  `A_i A_j = A_j A_i` for `s ≥ 3` via `halmos_commute82C1`.
* `literal_chart83A1`: the native literal instantiation on
  `C_s × C_{q^b} × C_{r^c}` (`s` odd prime, `q, r` distinct other
  primes, `b, c ≥ 1`), actual finite sets `X, Y` of equal positive
  cardinality, raw ordinary Fourier matrix, row law and (by the
  conjugate-transpose swap) column law.  No Halmos supplier is assumed;
  the only inputs are the two Gram identities of the actual pair.

Residual for A2 (not claimed here): coprime-`s` reduction, `B_0`
unitarity, horizontal injectivity, two-primary endpoint consumption.
-/

/-! ## Relative basis over `K = ℚ(ζ_H)` via cyclotomic degrees -/

/-- `[ℚ(ζ_H) : ℚ] = φ(H)` for a primitive `H`-th root `ζ_H ∈ ℂ`. -/
theorem finrank_adjoin_primitive83A1 {H : ℕ} (hH : 0 < H) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ H) :
    Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {ζ}) = H.totient := by
  have hInt : IsIntegral ℚ ζ := by
    refine ⟨Polynomial.X ^ H - 1, Polynomial.monic_X_pow_sub_C 1 hH.ne', ?_⟩
    simp [hζ.pow_eq_one]
  haveI : NeZero H := ⟨hH.ne'⟩
  haveI := hζ.adjoin_isCyclotomicExtension ℚ
  have h := IsCyclotomicExtension.finrank (Algebra.adjoin ℚ {ζ})
    (Polynomial.cyclotomic.irreducible_rat hH)
  have heq : (IntermediateField.adjoin ℚ {ζ}).toSubalgebra
      = Algebra.adjoin ℚ {ζ} :=
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hInt.isAlgebraic
  have h2 := (Subalgebra.equivOfEq _ _ heq).toLinearEquiv.finrank_eq
  rw [h] at h2
  exact h2

/-- **Relative primitive-`s` basis.**  For `s` prime, `H ≥ 1`,
`gcd(s, H) = 1`, `ζ_s` a primitive `s`-th root and `ζ_H` a primitive
`H`-th root in `ℂ`, the powers `1, ζ_s, …, ζ_s^{s-2}` are linearly
independent over `K = ℚ⟮ζ_H⟯`.  Proof by degrees: `ζ_s ζ_H` is a
primitive `sH`-th root (coprime conductors), so
`(s-1)φ(H) = φ(sH) = [ℚ(ζ_sζ_H):ℚ] ≤ [K(ζ_s):ℚ]
  = [K(ζ_s):K]·[K:ℚ] = [K(ζ_s):K]·φ(H)`,
while `[K(ζ_s):K] = deg(minpoly K ζ_s) ≤ s - 1` since `ζ_s` is a root
of the `s`-th cyclotomic polynomial over `K`.  Hence equality. -/
theorem relative_basis83A1 {s H : ℕ} (hs : s.Prime) (hH : 0 < H)
    (hcop : Nat.Coprime s H) {ζs ζH : ℂ}
    (hζs : IsPrimitiveRoot ζs s) (hζH : IsPrimitiveRoot ζH H) :
    LinearIndependent (↥(IntermediateField.adjoin ℚ {ζH}))
      (fun t : Fin (s - 1) => ζs ^ (t : ℕ)) := by
  set K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {ζH} with hK
  set M : IntermediateField ↥K ℂ := IntermediateField.adjoin ↥K {ζs} with hM
  have hs0 : s ≠ 0 := hs.pos.ne'
  haveI : NeZero s := ⟨hs0⟩
  haveI : NeZero H := ⟨hH.ne'⟩
  haveI : NeZero (s * H) := ⟨Nat.mul_ne_zero hs0 hH.ne'⟩
  -- `[K : ℚ] = φ(H)`.
  have hKfin : Module.finrank ℚ ↥K = H.totient :=
    finrank_adjoin_primitive83A1 hH hζH
  have hφH : 0 < H.totient := Nat.totient_pos.mpr hH
  -- `w = ζs * ζH` is a primitive `s * H`-th root (coprime conductors).
  have hw : IsPrimitiveRoot (ζs * ζH) (s * H) := by
    rw [IsPrimitiveRoot.iff_orderOf]
    rw [(Commute.all ζs ζH).orderOf_mul_eq_mul_orderOf_of_coprime]
    · rw [← hζs.eq_orderOf, ← hζH.eq_orderOf]
    · rw [← hζs.eq_orderOf, ← hζH.eq_orderOf]; exact hcop
  have hWfin : Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {ζs * ζH})
      = (s - 1) * H.totient := by
    rw [finrank_adjoin_primitive83A1 (Nat.mul_pos hs.pos hH) hw,
      Nat.totient_mul hcop, Nat.totient_prime hs]
  -- `ℚ⟮ζs * ζH⟯ ≤ M.restrictScalars ℚ`.
  have hζsM : ζs ∈ M := IntermediateField.mem_adjoin_simple_self ↥K ζs
  have hζHM : ζH ∈ M := by
    have h1 : algebraMap ↥K ℂ ⟨ζH, IntermediateField.mem_adjoin_simple_self ℚ ζH⟩ ∈ M :=
      IntermediateField.algebraMap_mem M _
    simpa using h1
  have hle : IntermediateField.adjoin ℚ {ζs * ζH} ≤ M.restrictScalars ℚ := by
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    rw [hz]
    exact M.mul_mem hζsM hζHM
  -- Finite dimensionality of `M` over `ℚ` (tower through `K`).
  have hζsInt : IsIntegral ↥K ζs := by
    refine ⟨Polynomial.X ^ s - 1, Polynomial.monic_X_pow_sub_C 1 hs0, ?_⟩
    simp [hζs.pow_eq_one]
  haveI : FiniteDimensional ↥K ↥M := IntermediateField.adjoin.finiteDimensional hζsInt
  have hζHInt : IsIntegral ℚ ζH := by
    refine ⟨Polynomial.X ^ H - 1, Polynomial.monic_X_pow_sub_C 1 hH.ne', ?_⟩
    simp [hζH.pow_eq_one]
  haveI : FiniteDimensional ℚ ↥K := IntermediateField.adjoin.finiteDimensional hζHInt
  haveI : Module.Free ℚ ↥K := Module.Free.of_divisionRing ℚ ↥K
  haveI : Module.Free ↥K ↥M := Module.Free.of_divisionRing ↥K ↥M
  haveI : Module.Free ℚ ↥M := Module.Free.of_divisionRing ℚ ↥M
  haveI : FiniteDimensional ℚ ↥M := FiniteDimensional.trans ℚ ↥K ↥M
  haveI : FiniteDimensional ℚ ↥(M.restrictScalars ℚ) :=
    FiniteDimensional.trans ℚ ↥K ↥M
  have hle_fin : (s - 1) * H.totient ≤ Module.finrank ℚ ↥M := by
    have h := IntermediateField.finrank_le_of_le_right hle
    rw [hWfin] at h
    exact h
  -- Tower: `[M : ℚ] = [K : ℚ] * [M : K]`, `[M : K] = deg (minpoly K ζs)`.
  have htower : Module.finrank ℚ ↥M
      = H.totient * (minpoly ↥K ζs).natDegree := by
    rw [← Module.finrank_mul_finrank ℚ ↥K ↥M, hKfin,
      IntermediateField.adjoin.finrank hζsInt]
  -- `deg (minpoly K ζs) ≤ s - 1`: `ζs` is a root of `cyclotomic s K`.
  have hroot : Polynomial.aeval ζs (Polynomial.cyclotomic s ↥K) = 0 := by
    rw [← Polynomial.map_cyclotomic s (algebraMap ℚ ↥K),
      Polynomial.aeval_map_algebraMap]
    have h := (hζs.isRoot_cyclotomic hs.pos).eq_zero
    rwa [← Polynomial.map_cyclotomic s (algebraMap ℚ ℂ), Polynomial.eval_map,
      ← Polynomial.aeval_def] at h
  have hdeg_le : (minpoly ↥K ζs).natDegree ≤ s - 1 := by
    have hdvd := minpoly.dvd ↥K ζs hroot
    have h := Polynomial.natDegree_le_of_dvd hdvd
      (Polynomial.cyclotomic_ne_zero s ↥K)
    rwa [Polynomial.natDegree_cyclotomic, Nat.totient_prime hs] at h
  -- Hence `deg (minpoly K ζs) = s - 1`.
  have hdeg : (minpoly ↥K ζs).natDegree = s - 1 := by
    rw [htower, mul_comm] at hle_fin
    have hge : s - 1 ≤ (minpoly ↥K ζs).natDegree :=
      Nat.le_of_mul_le_mul_left hle_fin hφH
    exact le_antisymm hdeg_le hge
  rw [← hdeg]
  exact linearIndependent_pow ζs

/-- Regression: relative basis at `s = 3`, `H = 10` (coprime conductors). -/
example {ζs ζH : ℂ} (hζs : IsPrimitiveRoot ζs 3)
    (hζH : IsPrimitiveRoot ζH 10) :
    LinearIndependent (↥(IntermediateField.adjoin ℚ {ζH}))
      (fun t : Fin 2 => ζs ^ (t : ℕ)) :=
  relative_basis83A1 (by norm_num) (by norm_num) (by norm_num) hζs hζH

/-! ## Generic finite chart construction -/

section Chart

variable {s n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

/-- Raw ordinary Fourier matrix of a chart pair: `s`-phase from the
literal tags, times the horizontal kernel `h`. -/
def rawFourier83A1 (ζs : ℂ) (tagR : ι → Fin s) (tagC : κ → Fin s)
    (h : ι → κ → ℂ) : Matrix ι κ ℂ :=
  Matrix.of fun x y => ζs ^ ((tagR x : ℕ) * (tagC y : ℕ)) * h x y

theorem rawFourier83A1_apply (ζs : ℂ) (tagR : ι → Fin s) (tagC : κ → Fin s)
    (h : ι → κ → ℂ) (x : ι) (y : κ) :
    rawFourier83A1 ζs tagR tagC h x y
      = ζs ^ ((tagR x : ℕ) * (tagC y : ℕ)) * h x y := rfl

/-- Source-tag projection `P_i = n⁻¹ F_iᴴ F_i`, where `F_i` is the
submatrix of rows with literal tag `i` (empty chart gives `0`). -/
noncomputable def chartProj83A1 (F : Matrix ι κ ℂ) (tagR : ι → Fin s) (n : ℕ)
    (i : Fin s) : Matrix κ κ ℂ :=
  (n : ℂ)⁻¹ • ((F.submatrix (fun x : {x // tagR x = i} => x.1) id)ᴴ
    * F.submatrix (fun x : {x // tagR x = i} => x.1) id)

theorem chartProj83A1_apply (F : Matrix ι κ ℂ) (tagR : ι → Fin s) (n : ℕ)
    (i : Fin s) (y y' : κ) :
    chartProj83A1 F tagR n i y y'
      = (n : ℂ)⁻¹ * ∑ x : {x // tagR x = i}, star (F x.1 y) * F x.1 y' := by
  simp [chartProj83A1, Matrix.mul_apply]

/-- Empty chart: no row of tag `i` implies `P_i = 0`. -/
theorem chartProj83A1_eq_zero_of_empty (F : Matrix ι κ ℂ) (tagR : ι → Fin s)
    (n : ℕ) (i : Fin s) (hempty : ∀ x, tagR x ≠ i) :
    chartProj83A1 F tagR n i = 0 := by
  ext y y'
  rw [chartProj83A1_apply]
  simp [Finset.sum_eq_zero, hempty]

/-- Target-tag mask `E_t`: diagonal indicator of columns of tag `t`. -/
def tagMask83A1 (tagC : κ → Fin s) (t : Fin s) : Matrix κ κ ℂ :=
  Matrix.diagonal fun y => if tagC y = t then 1 else 0

theorem tagMask83A1_apply (tagC : κ → Fin s) (t : Fin s) (y y' : κ) :
    tagMask83A1 tagC t y y'
      = if y = y' ∧ tagC y = t then 1 else 0 := by
  by_cases h : y = y'
  · subst h; simp [tagMask83A1, Matrix.diagonal]
  · simp [tagMask83A1, Matrix.diagonal, h]

theorem tagMask83A1_hermitian (tagC : κ → Fin s) (t : Fin s) :
    (tagMask83A1 tagC t)ᴴ = tagMask83A1 tagC t := by
  ext y y'
  rw [Matrix.conjTranspose_apply, tagMask83A1_apply, tagMask83A1_apply]
  by_cases h : y = y'
  · subst h; simp
  · simp [h, Ne.symm h]

theorem tagMask83A1_idem (tagC : κ → Fin s) (t : Fin s) :
    tagMask83A1 tagC t * tagMask83A1 tagC t = tagMask83A1 tagC t := by
  rw [tagMask83A1, Matrix.diagonal_mul_diagonal]
  congr 1
  funext y
  by_cases h : tagC y = t <;> simp [h]

theorem tagMask83A1_ortho (tagC : κ → Fin s) {t u : Fin s} (h : t ≠ u) :
    tagMask83A1 tagC t * tagMask83A1 tagC u = 0 := by
  rw [tagMask83A1, tagMask83A1, Matrix.diagonal_mul_diagonal]
  have hfun : (fun y => (if tagC y = t then (1 : ℂ) else 0)
        * (if tagC y = u then (1 : ℂ) else 0)) = fun _ => 0 := by
    funext y
    by_cases h1 : tagC y = t
    · by_cases h2 : tagC y = u
      · exact absurd (h1.symm.trans h2) h
      · simp [h1, h2, h]
    · simp [h1]
  rw [hfun]
  ext y y'
  by_cases hyy : y = y'
  · subst hyy; simp [Matrix.diagonal]
  · simp [Matrix.diagonal, hyy]

theorem tagMask83A1_sum (tagC : κ → Fin s) :
    ∑ t, tagMask83A1 tagC t = 1 := by
  ext y y'
  rw [Matrix.sum_apply]
  by_cases h : y = y'
  · subst h
    simp [tagMask83A1_apply]
  · simp [tagMask83A1_apply, h, Matrix.one_apply_ne h]

/-- Fiberwise sum over literal tags (finite index, empty fibers allowed). -/
theorem sum_tag_fiber83A1 {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (tag : α → β) (f : α → ℂ) :
    (∑ i, ∑ x : {x // tag x = i}, f x.1) = ∑ x, f x := by
  simp_rw [← Finset.subtype_univ, Finset.sum_subtype_eq_sum_filter]
  exact Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_univ (tag x)) f

/-- Row Gram entries from full spectrality `F * Fᴴ = n • 1`. -/
theorem rowGram_entry83A1 {F : Matrix ι κ ℂ} (hrow : F * Fᴴ = (n : ℂ) • 1)
    (x x' : ι) :
    (∑ y, F x y * star (F x' y)) = if x = x' then (n : ℂ) else 0 := by
  have h := congrArg (fun M : Matrix ι ι ℂ => M x x') hrow
  by_cases hxx : x = x'
  · subst hxx; simpa [Matrix.mul_apply] using h
  · simpa [Matrix.mul_apply, hxx] using h

/-- Column Gram entries from full spectrality `Fᴴ * F = n • 1`. -/
theorem colGram_entry83A1 {F : Matrix ι κ ℂ} (hcol : Fᴴ * F = (n : ℂ) • 1)
    (y y' : κ) :
    (∑ x, star (F x y) * F x y') = if y = y' then (n : ℂ) else 0 := by
  have h := congrArg (fun M : Matrix κ κ ℂ => M y y') hcol
  by_cases hyy : y = y'
  · subst hyy; simpa [Matrix.mul_apply] using h
  · simpa [Matrix.mul_apply, hyy] using h

/-- Gram of a chart submatrix with itself: `F_i * F_iᴴ = n • 1`.
Actual row orthogonality restricted to literal tag `i`. -/
theorem chart_subGram_self83A1 {F : Matrix ι κ ℂ} (tagR : ι → Fin s)
    (hrow : F * Fᴴ = (n : ℂ) • 1) (i : Fin s) :
    F.submatrix (fun x : {x // tagR x = i} => x.1) id
        * (F.submatrix (fun x : {x // tagR x = i} => x.1) id)ᴴ
      = (n : ℂ) • 1 := by
  ext x x'
  rw [Matrix.mul_apply]
  simp only [Matrix.submatrix_apply, id_eq, Matrix.conjTranspose_apply]
  rw [rowGram_entry83A1 hrow x.1 x'.1]
  by_cases hxx : x = x'
  · subst hxx; simp
  · have hne : x.1 ≠ x'.1 := fun h => hxx (Subtype.ext h)
    simp [hxx, hne]

/-- Gram of distinct chart submatrices: `F_i * F_jᴴ = 0` for `i ≠ j`. -/
theorem chart_subGram_ortho83A1 {F : Matrix ι κ ℂ} (tagR : ι → Fin s)
    (hrow : F * Fᴴ = (n : ℂ) • 1) {i j : Fin s} (hij : i ≠ j) :
    F.submatrix (fun x : {x // tagR x = i} => x.1) id
        * (F.submatrix (fun x : {x // tagR x = j} => x.1) id)ᴴ
      = 0 := by
  ext x x'
  rw [Matrix.mul_apply]
  simp only [Matrix.submatrix_apply, id_eq, Matrix.conjTranspose_apply]
  rw [rowGram_entry83A1 hrow x.1 x'.1]
  have hne : x.1 ≠ x'.1 := by
    intro h
    apply hij
    rw [← x.2, ← x'.2, h]
  simp [hne]

theorem chartProj83A1_hermitian (F : Matrix ι κ ℂ) (tagR : ι → Fin s)
    (n : ℕ) (i : Fin s) :
    (chartProj83A1 F tagR n i)ᴴ = chartProj83A1 F tagR n i := by
  simp [chartProj83A1, Matrix.conjTranspose_mul]

/-- `P_i * P_j = P_i` if `i = j`, else `0`: orthogonal projections,
pairwise orthogonal, from actual row orthogonality. -/
theorem chartProj83A1_mul {F : Matrix ι κ ℂ} (tagR : ι → Fin s)
    (hn : 0 < n) (hrow : F * Fᴴ = (n : ℂ) • 1) (i j : Fin s) :
    chartProj83A1 F tagR n i * chartProj83A1 F tagR n j
      = if i = j then chartProj83A1 F tagR n i else 0 := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold chartProj83A1
  set Gi := F.submatrix (fun x : {x // tagR x = i} => x.1) id with hGi
  set Gj := F.submatrix (fun x : {x // tagR x = j} => x.1) id with hGj
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hfactor : (Giᴴ * Gi) * (Gjᴴ * Gj) = Giᴴ * (Gi * Gjᴴ) * Gj := by
    rw [Matrix.mul_assoc Giᴴ Gi (Gjᴴ * Gj), ← Matrix.mul_assoc Gi Gjᴴ Gj,
      ← Matrix.mul_assoc Giᴴ (Gi * Gjᴴ) Gj]
  rw [hfactor]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl,
      show Gi * Giᴴ = (n : ℂ) • 1 from chart_subGram_self83A1 tagR hrow i,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, smul_smul]
    congr 1
    field_simp
  · rw [if_neg hij,
      show Gi * Gjᴴ = 0 from chart_subGram_ortho83A1 tagR hrow hij]
    simp

/-- Completeness `Σ_i P_i = 1` from actual column orthogonality. -/
theorem chartProj83A1_sum {F : Matrix ι κ ℂ} (tagR : ι → Fin s)
    (hn : 0 < n) (hcol : Fᴴ * F = (n : ℂ) • 1) :
    ∑ i, chartProj83A1 F tagR n i = 1 := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  ext y y'
  rw [Matrix.sum_apply]
  simp_rw [chartProj83A1_apply]
  rw [← Finset.mul_sum,
    sum_tag_fiber83A1 tagR (fun x => star (F x y) * F x y'),
    colGram_entry83A1 hcol y y']
  by_cases h : y = y'
  · subst h; simp [hn']
  · simp [h, Matrix.one_apply_ne h]

end Chart


/-! ## Dephased projections and exact entry formula -/

section Dephased

variable {s n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

/-- Dephased source projection `A_i = D^{-i} P_i D^i` with
`D = Σ_t ζ_s^{-t} E_t` (inverse convention of PAQBR-main §3, so the
`s`-phases cancel exactly). -/
noncomputable def dephasedChart83A1 (ζs : ℂ) (tagR : ι → Fin s)
    (tagC : κ → Fin s) (F : Matrix ι κ ℂ) (n : ℕ) (i : Fin s) :
    Matrix κ κ ℂ :=
  Paqbr82C1.dephasedProj
    (Paqbr82C1.dephaseUnitary (tagMask83A1 tagC) ζs⁻¹)
    (chartProj83A1 F tagR n) i

theorem star_primitive83A1 {ζ : ℂ} {k : ℕ} (hζ : IsPrimitiveRoot ζ k)
    (hk : k ≠ 0) : star ζ = ζ⁻¹ := by
  rw [Complex.star_def, ← Complex.inv_eq_conj (hζ.norm'_eq_one hk)]

/-- Phase bookkeeping: `ζ^{it} (ζ⁻¹)^{jt} = (ζ^{i+s-j})^t` for `j ≤ s`,
`ζ` a primitive `s`-th root.  The exponent `i + s - j` is prime to `s`
iff `i ≠ j` (for `i, j < s`), making `ζ^{i+s-j}` again primitive. -/
theorem phase_cancel83A1 {ζ : ℂ} {s : ℕ} (hζ : IsPrimitiveRoot ζ s)
    (hs : s ≠ 0) {i j t : ℕ} (hj : j ≤ s) :
    ζ ^ (i * t) * (ζ⁻¹) ^ (j * t) = (ζ ^ (i + s - j)) ^ t := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hs
  have key : ζ ^ ((i + s - j) * t) * ζ ^ (j * t) = ζ ^ (i * t) := by
    rw [← pow_add]
    have h1 : (i + s) * t = i * t + s * t := by ring
    have h2 : (i + s - j) * t = (i + s) * t - j * t := Nat.sub_mul _ _ _
    have h3 : j * t ≤ (i + s) * t :=
      Nat.mul_le_mul_right t (by omega)
    have hexp : (i + s - j) * t + j * t = i * t + s * t := by omega
    rw [hexp, pow_add,
      show ζ ^ (s * t) = 1 from by rw [pow_mul, hζ.pow_eq_one, one_pow],
      mul_one]
  calc ζ ^ (i * t) * (ζ⁻¹) ^ (j * t) = ζ ^ (i * t) / ζ ^ (j * t) := by
        rw [inv_pow, div_eq_mul_inv]
    _ = ζ ^ ((i + s - j) * t) := by
        rw [div_eq_iff (pow_ne_zero _ hζ0)]
        exact key.symm
    _ = (ζ ^ (i + s - j)) ^ t := by rw [pow_mul]

/-- The dephasing unitary is the diagonal phase matrix. -/
theorem dephaseUnitary_tagMask83A1 (tagC : κ → Fin s) (ζ : ℂ) :
    Paqbr82C1.dephaseUnitary (tagMask83A1 tagC) ζ
      = Matrix.diagonal fun y => ζ ^ (tagC y : ℕ) := by
  ext y y'
  unfold Paqbr82C1.dephaseUnitary
  rw [Matrix.sum_apply]
  by_cases hyy : y = y'
  · subst hyy
    rw [Matrix.diagonal_apply_eq]
    trans ζ ^ (tagC y : ℕ) • tagMask83A1 tagC (tagC y) y y
    · refine Finset.sum_eq_single (tagC y) (fun t _ ht => ?_) (by simp)
      simp [tagMask83A1_apply, show tagC y ≠ t from fun hh => ht hh.symm]
    · simp [tagMask83A1_apply]
  · rw [Matrix.diagonal_apply_ne _ hyy]
    refine Finset.sum_eq_zero fun t _ => ?_
    simp [tagMask83A1_apply, hyy]

/-- **Exact dephased entry formula.**  All `s`-phases cancel:
`A_i[y,y'] = n⁻¹ Σ_{x : tag x = i} conj(h x y) · h x y'`, in particular
entries lie in any intermediate field containing the values of `h`
and their conjugates, and an empty chart gives `A_i = 0`. -/
theorem dephasedChart83A1_apply {ζs : ℂ} (hζ : IsPrimitiveRoot ζs s)
    (hs : s ≠ 0) (tagR : ι → Fin s) (tagC : κ → Fin s) (h : ι → κ → ℂ)
    (n : ℕ) (i : Fin s) (y y' : κ) :
    dephasedChart83A1 ζs tagR tagC (rawFourier83A1 ζs tagR tagC h) n i y y'
      = (n : ℂ)⁻¹ * ∑ x : {x // tagR x = i}, star (h x.1 y) * h x.1 y' := by
  have hζ0 : ζs ≠ 0 := hζ.ne_zero hs
  have hstar : star ζs = ζs⁻¹ := star_primitive83A1 hζ hs
  -- Diagonal form of `D^i` and its adjoint.
  have hD : Paqbr82C1.dephaseUnitary (tagMask83A1 tagC) ζs⁻¹
      = Matrix.diagonal fun y => (ζs⁻¹) ^ (tagC y : ℕ) :=
    dephaseUnitary_tagMask83A1 tagC ζs⁻¹
  unfold dephasedChart83A1 Paqbr82C1.dephasedProj
  rw [hD, Matrix.diagonal_pow, Matrix.mul_diagonal,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
    chartProj83A1_apply]
  simp only [Pi.star_apply, Pi.pow_apply]
  -- Entry is now `star ((d y)^i) * (n⁻¹ * Σ ...) * (d y')^i`.
  have hterm : ∀ x : {x // tagR x = i},
      star ((fun y => (ζs⁻¹) ^ (tagC y : ℕ)) y ^ (i : ℕ))
          * ((n : ℂ)⁻¹ * (star (rawFourier83A1 ζs tagR tagC h x.1 y)
              * rawFourier83A1 ζs tagR tagC h x.1 y'))
          * ((fun y => (ζs⁻¹) ^ (tagC y : ℕ)) y' ^ (i : ℕ))
        = (n : ℂ)⁻¹ * (star (h x.1 y) * h x.1 y') := by
    intro x
    have htag : (tagR x.1 : ℕ) = (i : ℕ) := congrArg Fin.val x.2
    simp only [rawFourier83A1_apply, htag, star_mul, star_pow, hstar,
      ← pow_mul, mul_comm (tagC y : ℕ) (i : ℕ),
      mul_comm (tagC y' : ℕ) (i : ℕ), inv_pow, star_inv₀]
    field_simp
  calc star ((fun y => (ζs⁻¹) ^ (tagC y : ℕ)) y ^ (i : ℕ))
        * ((n : ℂ)⁻¹ * ∑ x : {x // tagR x = i},
            star (rawFourier83A1 ζs tagR tagC h x.1 y)
              * rawFourier83A1 ζs tagR tagC h x.1 y')
        * ((fun y => (ζs⁻¹) ^ (tagC y : ℕ)) y' ^ (i : ℕ))
      = ∑ x : {x // tagR x = i},
          (n : ℂ)⁻¹ * (star (h x.1 y) * h x.1 y') := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => hterm x
    _ = (n : ℂ)⁻¹ * ∑ x : {x // tagR x = i}, star (h x.1 y) * h x.1 y' := by
        rw [Finset.mul_sum]

/-- Subtype sum as an indicator sum over the whole finite index. -/
theorem sum_subtype_eq_sum_ite83A1 {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (tag : α → β) (t : β) (g : α → ℂ) :
    (∑ x : {x // tag x = t}, g x.1)
      = ∑ z, (if tag z = t then g z else 0) := by
  rw [← Finset.subtype_univ, Finset.sum_subtype_eq_sum_filter,
    Finset.sum_filter]

/-- **Grouping by target tag.**  A diagonal phase matrix with phase
depending only on the literal target tag splits over the masks:
`(M * diag(f ∘ tagC) * N)[y,y'] = Σ_t f t · (M * E_t * N)[y,y']`. -/
theorem diag_group83A1 (tagC : κ → Fin s) (M N : Matrix κ κ ℂ)
    (f : Fin s → ℂ) (y y' : κ) :
    (M * Matrix.diagonal (fun z => f (tagC z)) * N) y y'
      = ∑ t, f t * (M * tagMask83A1 tagC t * N) y y' := by
  have hrhs : ∀ t : Fin s, f t * (M * tagMask83A1 tagC t * N) y y'
      = ∑ x : {z // tagC z = t}, f (tagC x.1) * (M y x.1 * N x.1 y') := by
    intro t
    trans ∑ z, (if tagC z = t then f (tagC z) * (M y z * N z y') else 0)
    · rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [show tagMask83A1 tagC t
          = Matrix.diagonal (fun z => if tagC z = t then (1 : ℂ) else 0) from rfl,
        Matrix.mul_diagonal]
      by_cases hz : tagC z = t
      · simp [hz]
      · simp [hz]
    · exact (sum_subtype_eq_sum_ite83A1 tagC t
        (fun z => f (tagC z) * (M y z * N z y'))).symm
  simp_rw [hrhs, sum_tag_fiber83A1 tagC (fun z => f (tagC z) * (M y z * N z y'))]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Matrix.mul_diagonal]
  ring

end Dephased


/-! ## Exact relative coefficient laws, `hcomm`/`hcross`, Halmos -/

section Law

variable {s n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

/-- `ζ^{i+s-j}` is again a primitive `s`-th root for distinct literal
tags `i ≠ j` in `Fin s`, `s` prime. -/
theorem primitive_pow_sub83A1 {s : ℕ} (hs : s.Prime) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ s) {i j : Fin s} (hij : i ≠ j) :
    IsPrimitiveRoot (ζ ^ ((i : ℕ) + s - (j : ℕ))) s := by
  apply hζ.pow_of_coprime
  rw [Nat.coprime_comm, hs.coprime_iff_not_dvd]
  intro hdvd
  obtain ⟨k, hk⟩ := hdvd
  have hi : (i : ℕ) < s := i.isLt
  have hj : (j : ℕ) < s := j.isLt
  have hpos : 0 < (i : ℕ) + s - (j : ℕ) := by omega
  have hlt : (i : ℕ) + s - (j : ℕ) < 2 * s := by omega
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; simp at hk; omega
    · exact h0
  have hk2 : k < 2 := by
    by_contra hk2
    push_neg at hk2
    have : s * 2 ≤ s * k := Nat.mul_le_mul_left s hk2
    omega
  interval_cases k
  simp at hk
  apply hij
  apply Fin.ext
  omega

/-- The chart-law conclusion bundle: dephased projections in `K`,
exact cross-tag law, exact `hcomm`, Halmos commutation, completeness. -/
def chartLawProp83A1 {s : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (ζs : ℂ) (tagR : ι → Fin s)
    (tagC : κ → Fin s) (h : ι → κ → ℂ) (n : ℕ)
    (K : IntermediateField ℚ ℂ) : Prop :=
    (∀ i, (dephasedChart83A1 ζs tagR tagC (rawFourier83A1 ζs tagR tagC h) n i)ᴴ
        = dephasedChart83A1 ζs tagR tagC (rawFourier83A1 ζs tagR tagC h) n i
      ∧ dephasedChart83A1 ζs tagR tagC (rawFourier83A1 ζs tagR tagC h) n i
          * dephasedChart83A1 ζs tagR tagC (rawFourier83A1 ζs tagR tagC h) n i
        = dephasedChart83A1 ζs tagR tagC (rawFourier83A1 ζs tagR tagC h) n i
      ∧ ∀ y y', dephasedChart83A1 ζs tagR tagC
          (rawFourier83A1 ζs tagR tagC h) n i y y' ∈ K)
    ∧ (∀ i j, i ≠ j → ∀ t,
        dephasedChart83A1 ζs tagR tagC (rawFourier83A1 ζs tagR tagC h) n i
            * tagMask83A1 tagC t
            * dephasedChart83A1 ζs tagR tagC (rawFourier83A1 ζs tagR tagC h) n j
          = (s : ℂ)⁻¹ • (dephasedChart83A1 ζs tagR tagC
              (rawFourier83A1 ζs tagR tagC h) n i
            * dephasedChart83A1 ζs tagR tagC
              (rawFourier83A1 ζs tagR tagC h) n j))
    ∧ (∀ i j t,
        (dephasedChart83A1 ζs tagR tagC (rawFourier83A1 ζs tagR tagC h) n i
            - dephasedChart83A1 ζs tagR tagC (rawFourier83A1 ζs tagR tagC h) n j)
          * tagMask83A1 tagC t
        = tagMask83A1 tagC t
          * (dephasedChart83A1 ζs tagR tagC (rawFourier83A1 ζs tagR tagC h) n i
            - dephasedChart83A1 ζs tagR tagC
              (rawFourier83A1 ζs tagR tagC h) n j))
    ∧ (∀ i j, 3 ≤ s →
        dephasedChart83A1 ζs tagR tagC (rawFourier83A1 ζs tagR tagC h) n i
            * dephasedChart83A1 ζs tagR tagC (rawFourier83A1 ζs tagR tagC h) n j
          = dephasedChart83A1 ζs tagR tagC (rawFourier83A1 ζs tagR tagC h) n j
            * dephasedChart83A1 ζs tagR tagC
              (rawFourier83A1 ζs tagR tagC h) n i)
    ∧ ((∑ i, chartProj83A1 (rawFourier83A1 ζs tagR tagC h) tagR n i) = 1
      ∧ (∑ t, tagMask83A1 tagC t) = 1
      ∧ ∀ i j, i ≠ j → chartProj83A1 (rawFourier83A1 ζs tagR tagC h) tagR n i
          * chartProj83A1 (rawFourier83A1 ζs tagR tagC h) tagR n j = 0)

/-- **Generic chart law (P3 kernel).**  From full true spectrality
(both Gram identities of the raw Fourier matrix), the relative basis
over `K` for every primitive `s`-th root, and `h`, `star h` valued in
`K`, construct `P_i`, `E_t`, dephased `A_i` and derive:
exact cross-tag coefficient law `A_i E_t A_j = s⁻¹ A_i A_j` (`i ≠ j`),
exact completeness coefficient law (off-tag-block entries of all `A_k`
equal), hence `hcomm`/`hcross`, hence `A_i A_j = A_j A_i` for `s ≥ 3`
via Batch82C1 `halmos_commute82C1`.  No Halmos supplier is assumed. -/
theorem chart_law83A1 (hs : s.Prime) {ζs : ℂ} (hζ : IsPrimitiveRoot ζs s)
    (tagR : ι → Fin s) (tagC : κ → Fin s) (h : ι → κ → ℂ)
    (K : IntermediateField ℚ ℂ)
    (hh : ∀ x y, h x y ∈ K) (hhstar : ∀ x y, star (h x y) ∈ K)
    (hbasis : ∀ ζ' : ℂ, IsPrimitiveRoot ζ' s →
      LinearIndependent ↥K (fun t : Fin (s - 1) => ζ' ^ (t : ℕ)))
    (hn : 0 < n)
    (hrow : rawFourier83A1 ζs tagR tagC h
        * (rawFourier83A1 ζs tagR tagC h)ᴴ = (n : ℂ) • 1)
    (hcol : (rawFourier83A1 ζs tagR tagC h)ᴴ
        * rawFourier83A1 ζs tagR tagC h = (n : ℂ) • 1) :
    chartLawProp83A1 ζs tagR tagC h n K := by
  set F := rawFourier83A1 ζs tagR tagC h with hF
  set P := chartProj83A1 F tagR n with hP
  set E := tagMask83A1 tagC with hE
  set D := Paqbr82C1.dephaseUnitary E ζs⁻¹ with hDdef
  set A : Fin s → Matrix κ κ ℂ := fun i => dephasedChart83A1 ζs tagR tagC F n i with hA
  have hs0 : s ≠ 0 := hs.pos.ne'
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs0
  have hstar : star ζs = ζs⁻¹ := star_primitive83A1 hζ hs0
  -- Source projections and target masks from actual orthogonality.
  have hPherm : ∀ i, (P i)ᴴ = P i := fun i => chartProj83A1_hermitian F tagR n i
  have hPmul : ∀ i j, P i * P j = if i = j then P i else 0 :=
    fun i j => chartProj83A1_mul tagR hn hrow i j
  have hPsum : ∑ i, P i = 1 := chartProj83A1_sum tagR hn hcol
  have hEherm : ∀ t, (E t)ᴴ = E t := fun t => tagMask83A1_hermitian tagC t
  have hEidem : ∀ t, E t * E t = E t := fun t => tagMask83A1_idem tagC t
  have hEortho : ∀ t u, t ≠ u → E t * E u = 0 :=
    fun t u htu => tagMask83A1_ortho tagC htu
  have hEsum : ∑ t, E t = 1 := tagMask83A1_sum tagC
  have hDunit : Dᴴ * D = 1 ∧ D * Dᴴ = 1 :=
    Paqbr82C1.dephaseUnitary_unitary hEherm hEidem hEortho hEsum hζ.inv hs0
  have hDdiag : D = Matrix.diagonal fun y => (ζs⁻¹) ^ (tagC y : ℕ) :=
    dephaseUnitary_tagMask83A1 tagC ζs⁻¹
  -- Dephased projections are orthogonal projections with entries in `K`.
  have hAproj : ∀ i, (A i)ᴴ = A i ∧ A i * A i = A i := by
    intro i
    exact Paqbr82C1.dephasedProj_isProj hDunit.1 hDunit.2 hPherm
      (fun i => by have := hPmul i i; rwa [if_pos rfl] at this) i
  have hnK : (n : ℂ)⁻¹ ∈ K := by
    have hmem := IntermediateField.algebraMap_mem K ((n : ℚ)⁻¹)
    convert hmem using 1
    push_cast
    rfl
  have hAmem : ∀ i y y', A i y y' ∈ K := by
    intro i y y'
    rw [show A i y y' = (n : ℂ)⁻¹
        * ∑ x : {x // tagR x = i}, star (h x.1 y) * h x.1 y'
      from dephasedChart83A1_apply hζ hs0 tagR tagC h n i y y']
    exact K.mul_mem hnK (sum_mem fun x _ => K.mul_mem (hhstar x.1 y) (hh x.1 y'))
  have hEmem : ∀ t a b, E t a b ∈ K := by
    intro t a b
    rw [hE, tagMask83A1_apply]
    split_ifs
    · exact K.one_mem
    · exact K.zero_mem
  have hmul_mem : ∀ {M N : Matrix κ κ ℂ}, (∀ a b, M a b ∈ K)
      → (∀ a b, N a b ∈ K) → ∀ a b, (M * N) a b ∈ K := by
    intro M N hM hN a b
    rw [Matrix.mul_apply]
    exact sum_mem fun z _ => K.mul_mem (hM a z) (hN z b)
  -- Exact cross-tag coefficient law `hcross`.
  have hcross : ∀ i j, i ≠ j → ∀ t, A i * E t * A j = (s : ℂ)⁻¹ • (A i * A j) := by
    intro i j hij t
    ext y y'
    -- All compressions `A_i E_{t'} A_j` have equal `(y,y')` entry.
    have hcoeff : ∀ t', (A i * E t' * A j) y y' = (A i * E t * A j) y y' := by
      set ζ' := ζs ^ ((i : ℕ) + s - (j : ℕ)) with hζ'def
      have hζ' : IsPrimitiveRoot ζ' s := primitive_pow_sub83A1 hs hζ hij
      set c : Fin s → ↥K := fun t' => ⟨(A i * E t' * A j) y y',
        hmul_mem (hmul_mem (hAmem i) (hEmem t')) (hAmem j) y y'⟩ with hc
      have hsum0 : ∑ t', algebraMap ↥K ℂ (c t') * ζ' ^ (t' : ℕ) = 0 := by
        have hDiag : Matrix.diagonal (fun z => ζ' ^ (tagC z : ℕ))
            = (D ^ (i : ℕ))ᴴ * D ^ (j : ℕ) := by
          rw [hDdiag, Matrix.diagonal_pow, Matrix.diagonal_pow,
            Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
          congr 1
          funext z
          simp only [Pi.star_apply, Pi.pow_apply, Pi.mul_apply]
          rw [show ((ζs⁻¹) ^ (tagC z : ℕ)) ^ (i : ℕ)
                = (ζs⁻¹) ^ ((i : ℕ) * (tagC z : ℕ)) from by
              rw [← pow_mul, mul_comm],
            show ((ζs⁻¹) ^ (tagC z : ℕ)) ^ (j : ℕ)
                = (ζs⁻¹) ^ ((j : ℕ) * (tagC z : ℕ)) from by
              rw [← pow_mul, mul_comm],
            star_pow, star_inv₀, hstar, inv_inv]
          exact (phase_cancel83A1 hζ hs0 j.isLt.le).symm
        have hPQ : P i * P j = 0 := by
          have := hPmul i j
          rwa [if_neg hij] at this
        calc ∑ t', algebraMap ↥K ℂ (c t') * ζ' ^ (t' : ℕ)
            = ∑ t' : Fin s, ζ' ^ (t' : ℕ) * (A i * E t' * A j) y y' := by
              refine Finset.sum_congr rfl fun t' _ => ?_
              rw [mul_comm]
              rfl
          _ = (A i * Matrix.diagonal (fun z => ζ' ^ (tagC z : ℕ)) * A j) y y' :=
              (diag_group83A1 tagC (A i) (A j) (fun t' : Fin s => ζ' ^ (t' : ℕ)) y y').symm
          _ = (A i * ((D ^ (i : ℕ))ᴴ * D ^ (j : ℕ)) * A j) y y' := by rw [hDiag]
          _ = 0 := by
              rw [show A i * ((D ^ (i : ℕ))ᴴ * D ^ (j : ℕ)) * A j = 0
                from Paqbr82C1.dephasedProj_cross hDunit.1 hDunit.2 hPQ]
              rfl
      have hgal := Paqbr82C1.galois_coeff_eq hs.two_le hζ' (hbasis ζ' hζ') c hsum0
      intro t'
      have heq : c t' = c t := (hgal t').trans (hgal t).symm
      exact congrArg Subtype.val heq
    have hsum_eq : ∑ t', (A i * E t' * A j) y y' = (A i * A j) y y' := by
      have hmat : ∑ t', A i * E t' * A j = A i * A j := by
        calc ∑ t', A i * E t' * A j = A i * (∑ t', E t') * A j := by
              rw [Finset.mul_sum, Finset.sum_mul]
          _ = A i * A j := by rw [hEsum, Matrix.mul_one]
      rw [← Matrix.sum_apply, hmat]
    have hcard : ∑ t', (A i * E t' * A j) y y'
        = (s : ℂ) * (A i * E t * A j) y y' := by
      trans ∑ _t' : Fin s, (A i * E t * A j) y y'
      · exact Finset.sum_congr rfl fun t' _ => hcoeff t'
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Matrix.smul_apply, smul_eq_mul, ← hsum_eq, hcard, ← mul_assoc,
      inv_mul_cancel₀ hs', one_mul]
  -- Exact completeness coefficient law: off-tag-block entries agree.
  have hcompl : ∀ y y', tagC y ≠ tagC y' → ∀ k l, A k y y' = A l y y' := by
    intro y y' htag k l
    set ζ'' := ζs ^ ((tagC y' : ℕ) + s - (tagC y : ℕ)) with hζ''def
    have hζ'' : IsPrimitiveRoot ζ'' s :=
      primitive_pow_sub83A1 hs hζ (fun hh => htag hh.symm)
    set c : Fin s → ↥K := fun k => ⟨A k y y', hAmem k y y'⟩ with hc
    have hfactor : ∀ k : Fin s,
        (D ^ (k : ℕ) * A k * (D ^ (k : ℕ))ᴴ) y y'
          = ζ'' ^ (k : ℕ) * (A k y y') := by
      intro k
      rw [hDdiag, Matrix.diagonal_pow, Matrix.diagonal_conjTranspose,
        Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [Pi.star_apply, Pi.pow_apply]
      rw [show ((ζs⁻¹) ^ (tagC y : ℕ)) ^ (k : ℕ)
            = (ζs⁻¹) ^ ((tagC y : ℕ) * (k : ℕ)) from by rw [← pow_mul],
        show ((ζs⁻¹) ^ (tagC y' : ℕ)) ^ (k : ℕ)
            = (ζs⁻¹) ^ ((tagC y' : ℕ) * (k : ℕ)) from by rw [← pow_mul],
        star_pow, star_inv₀, hstar, inv_inv, hζ''def,
        ← phase_cancel83A1 hζ hs0 (i := (tagC y' : ℕ)) (j := (tagC y : ℕ))
          (t := (k : ℕ)) (tagC y).isLt.le]
      ring
    have hsum0 : ∑ k, algebraMap ↥K ℂ (c k) * ζ'' ^ (k : ℕ) = 0 := by
      calc ∑ k, algebraMap ↥K ℂ (c k) * ζ'' ^ (k : ℕ)
          = ∑ k : Fin s, ζ'' ^ (k : ℕ) * (A k y y') := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [mul_comm]
            rfl
        _ = ∑ k : Fin s, (D ^ (k : ℕ) * A k * (D ^ (k : ℕ))ᴴ) y y' :=
            Finset.sum_congr rfl fun k _ => (hfactor k).symm
        _ = (∑ k : Fin s, D ^ (k : ℕ) * A k * (D ^ (k : ℕ))ᴴ) y y' := by
            rw [Matrix.sum_apply]
        _ = (1 : Matrix κ κ ℂ) y y' := by
            rw [show (∑ k : Fin s, D ^ (k : ℕ) * A k * (D ^ (k : ℕ))ᴴ) = ∑ k, P k
              from Paqbr82C1.dephasedProj_recover_sum hDunit.1 hDunit.2, hPsum]
        _ = 0 := Matrix.one_apply_ne (fun hh => htag (by rw [hh]))
    have hgal := Paqbr82C1.galois_coeff_eq hs.two_le hζ'' (hbasis ζ'' hζ'') c hsum0
    have heq : c k = c l := (hgal k).trans (hgal l).symm
    exact congrArg Subtype.val heq
  -- `hcomm` from the completeness coefficient law.
  have hcomm : ∀ i j t, (A i - A j) * E t = E t * (A i - A j) := by
    intro i j t
    ext y y'
    rw [show E t = Matrix.diagonal (fun z => if tagC z = t then (1 : ℂ) else 0)
        from rfl, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.sub_apply]
    by_cases htag : tagC y = tagC y'
    · by_cases ht : tagC y = t
      · have ht' : tagC y' = t := htag.symm.trans ht
        simp [ht, ht']
      · have ht' : tagC y' ≠ t := fun hh => ht (htag.trans hh)
        simp [ht, ht']
    · have hdiff : A i y y' - A j y y' = 0 :=
        sub_eq_zero.mpr (hcompl y y' htag i j)
      simp [hdiff]
  -- Halmos commutation.
  have hcommute : ∀ i j, 3 ≤ s → A i * A j = A j * A i := by
    intro i j hs3
    by_cases hij : i = j
    · subst hij; rfl
    · exact Paqbr82C1.halmos_commute82C1 hs3 (A i) (A j)
        (hAproj i).1 (hAproj i).2 (hAproj j).1 (hAproj j).2 E
        hEherm hEidem hEsum (fun t => hcomm i j t) (fun t => hcross i j hij t)
  exact ⟨fun i => ⟨(hAproj i).1, (hAproj i).2, hAmem i⟩,
    hcross, hcomm, hcommute,
    hPsum, hEsum, fun i j hij => by
      have := hPmul i j
      rwa [if_neg hij] at this⟩

end Law


/-! ## Native literal instantiation on `C_s × C_{q^b} × C_{r^c}` -/

section Literal

/-- Literal `s`-tag of a group element. -/
def litTag83A1 {s q r b c : ℕ} [NeZero s]
    (x : ZMod s × ZMod (q ^ b) × ZMod (r ^ c)) : Fin s :=
  ⟨x.1.val, ZMod.val_lt x.1⟩

/-- Horizontal kernel: ordinary Fourier phases on `C_{q^b} × C_{r^c}`. -/
def litKernel83A1 {s q r b c : ℕ} (ζq ζr : ℂ)
    (x y : ZMod s × ZMod (q ^ b) × ZMod (r ^ c)) : ℂ :=
  ζq ^ (x.2.1.val * y.2.1.val) * ζr ^ (x.2.2.val * y.2.2.val)

/-- Raw ordinary Fourier matrix of the actual pair `(X, Y)`. -/
def litFourier83A1 {s q r b c : ℕ} [NeZero s] (ζs ζq ζr : ℂ)
    (X Y : Finset (ZMod s × ZMod (q ^ b) × ZMod (r ^ c))) :
    Matrix ↥X ↥Y ℂ :=
  rawFourier83A1 ζs (fun x => litTag83A1 x.1) (fun y => litTag83A1 y.1)
    (fun x y => litKernel83A1 ζq ζr x.1 y.1)

/-- **Literal P3 chart construction (A1 endpoint).**  `s` odd prime
(`3 ≤ s`), `q, r` distinct other primes, `b, c ≥ 1`, actual nonempty
finite sets `X, Y` of equal cardinality in `C_s × C_{q^b} × C_{r^c}`,
full true spectrality (both Gram identities of the raw ordinary
Fourier matrix).  Conclusion: the row chart law and the column chart
law (conjugate-transpose swap, primitive root `ζ_s⁻¹`, conjugated
kernel), over `K = ℚ⟮ζ_q ζ_r⟯ = ℚ(ζ_H)`, `H = q^b r^c`.  The relative
basis is discharged by `relative_basis83A1` (coprime conductors);
`hcomm`/`hcross` are derived from actual complex orthogonality inside
`chart_law83A1`, not assumed.  Empty literal charts are included
(`P_i = 0`, `A_i = 0` by `chartProj83A1_eq_zero_of_empty` and the entry
formula).  Residual for A2: coprime-`s` reduction and horizontal
injectivity; PAQBR top level is not claimed. -/
theorem literal_chart83A1 {s q r b c : ℕ} (hs : s.Prime) (hq : q.Prime)
    (hr : r.Prime) (hsq : s ≠ q) (hsr : s ≠ r) (hqr : q ≠ r)
    (hs3 : 3 ≤ s) (hb : 0 < b) (hc : 0 < c) [NeZero s]
    {X Y : Finset (ZMod s × ZMod (q ^ b) × ZMod (r ^ c))}
    (hX : X.Nonempty) (hcard : X.card = Y.card)
    {ζs ζq ζr : ℂ} (hζs : IsPrimitiveRoot ζs s)
    (hζq : IsPrimitiveRoot ζq (q ^ b)) (hζr : IsPrimitiveRoot ζr (r ^ c))
    (hrow : litFourier83A1 ζs ζq ζr X Y
        * (litFourier83A1 ζs ζq ζr X Y)ᴴ = (X.card : ℂ) • 1)
    (hcol : (litFourier83A1 ζs ζq ζr X Y)ᴴ
        * litFourier83A1 ζs ζq ζr X Y = (X.card : ℂ) • 1) :
    chartLawProp83A1 ζs (fun x : ↥X => litTag83A1 x.1)
        (fun y : ↥Y => litTag83A1 y.1)
        (fun x y => litKernel83A1 ζq ζr x.1 y.1) X.card
        (IntermediateField.adjoin ℚ {ζq * ζr})
    ∧ chartLawProp83A1 ζs⁻¹ (fun y : ↥Y => litTag83A1 y.1)
        (fun x : ↥X => litTag83A1 x.1)
        (fun y x => star (litKernel83A1 ζq ζr x.1 y.1)) X.card
        (IntermediateField.adjoin ℚ {ζq * ζr}) := by
  haveI : NeZero s := ⟨hs.pos.ne'⟩
  haveI : NeZero (q ^ b) := ⟨pow_ne_zero b hq.pos.ne'⟩
  haveI : NeZero (r ^ c) := ⟨pow_ne_zero c hr.pos.ne'⟩
  set K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {ζq * ζr} with hK
  -- Coprime conductors and the horizontal primitive root `ζ_H = ζ_q ζ_r`.
  have hcop_qr : Nat.Coprime (q ^ b) (r ^ c) :=
    ((Nat.coprime_primes hq hr).mpr hqr).pow b c
  have hcop_sH : Nat.Coprime s (q ^ b * r ^ c) :=
    (((Nat.coprime_primes hs hq).mpr hsq).pow_right b).mul_right
      (((Nat.coprime_primes hs hr).mpr hsr).pow_right c)
  have hζH : IsPrimitiveRoot (ζq * ζr) (q ^ b * r ^ c) := by
    rw [IsPrimitiveRoot.iff_orderOf,
      (Commute.all ζq ζr).orderOf_mul_eq_mul_orderOf_of_coprime]
    · rw [← hζq.eq_orderOf, ← hζr.eq_orderOf]
    · rw [← hζq.eq_orderOf, ← hζr.eq_orderOf]; exact hcop_qr
  have hbasis : ∀ ζ' : ℂ, IsPrimitiveRoot ζ' s →
      LinearIndependent ↥K (fun t : Fin (s - 1) => ζ' ^ (t : ℕ)) :=
    fun ζ' hζ' => relative_basis83A1 hs
      (Nat.mul_pos (pow_pos hq.pos b) (pow_pos hr.pos c)) hcop_sH hζ' hζH
  -- `ζ_q, ζ_r ∈ K = ℚ(ζ_H)`: each is a power of a power of `ζ_H`.
  have hζqK : ζq ∈ K := by
    have h1 : (ζq * ζr) ^ (r ^ c) ∈ K :=
      pow_mem (IntermediateField.mem_adjoin_simple_self ℚ _) _
    have h2 : (ζq * ζr) ^ (r ^ c) = ζq ^ (r ^ c) := by
      rw [mul_pow, hζr.pow_eq_one, mul_one]
    have hprim : IsPrimitiveRoot (ζq ^ (r ^ c)) (q ^ b) :=
      hζq.pow_of_coprime _ hcop_qr.symm
    obtain ⟨a, _, ha⟩ := hprim.eq_pow_of_pow_eq_one hζq.pow_eq_one
    rw [← ha, ← h2]
    exact pow_mem h1 a
  have hζrK : ζr ∈ K := by
    have h1 : (ζq * ζr) ^ (q ^ b) ∈ K :=
      pow_mem (IntermediateField.mem_adjoin_simple_self ℚ _) _
    have h2 : (ζq * ζr) ^ (q ^ b) = ζr ^ (q ^ b) := by
      rw [mul_pow, hζq.pow_eq_one, one_mul]
    have hprim : IsPrimitiveRoot (ζr ^ (q ^ b)) (r ^ c) :=
      hζr.pow_of_coprime _ hcop_qr
    obtain ⟨a, _, ha⟩ := hprim.eq_pow_of_pow_eq_one hζr.pow_eq_one
    rw [← ha, ← h2]
    exact pow_mem h1 a
  have hh : ∀ x : ↥X, ∀ y : ↥Y, litKernel83A1 ζq ζr x.1 y.1 ∈ K :=
    fun x y => K.mul_mem (pow_mem hζqK _) (pow_mem hζrK _)
  have hhstar : ∀ x : ↥X, ∀ y : ↥Y,
      star (litKernel83A1 ζq ζr x.1 y.1) ∈ K := by
    intro x y
    unfold litKernel83A1
    rw [star_mul, star_pow, star_pow,
      star_primitive83A1 hζq (pow_ne_zero b hq.pos.ne'),
      star_primitive83A1 hζr (pow_ne_zero c hr.pos.ne')]
    exact K.mul_mem (pow_mem (K.inv_mem hζrK) _) (pow_mem (K.inv_mem hζqK) _)
  have hn : 0 < X.card := hX.card_pos
  -- Row law.
  have hrow_law := chart_law83A1 hs hζs (fun x : ↥X => litTag83A1 x.1)
    (fun y : ↥Y => litTag83A1 y.1) (fun x y => litKernel83A1 ζq ζr x.1 y.1)
    K hh hhstar hbasis hn hrow hcol
  -- Column law by conjugate-transpose swap.
  have hF' : rawFourier83A1 ζs⁻¹ (fun y : ↥Y => litTag83A1 y.1)
        (fun x : ↥X => litTag83A1 x.1)
        (fun y x => star (litKernel83A1 ζq ζr x.1 y.1))
      = (litFourier83A1 ζs ζq ζr X Y)ᴴ := by
    ext y x
    simp only [rawFourier83A1_apply, litFourier83A1, Matrix.conjTranspose_apply,
      star_mul, star_pow, star_primitive83A1 hζs hs.pos.ne']
    ring
  have hcol_law := chart_law83A1 hs hζs.inv (fun y : ↥Y => litTag83A1 y.1)
    (fun x : ↥X => litTag83A1 x.1)
    (fun y x => star (litKernel83A1 ζq ζr x.1 y.1)) K
    (fun y x => hhstar x y)
    (fun y x => by rw [star_star]; exact hh x y)
    hbasis hn
    (by rw [hF', Matrix.conjTranspose_conjTranspose]; exact hcol)
    (by rw [hF', Matrix.conjTranspose_conjTranspose]; exact hrow)
  exact ⟨hrow_law, hcol_law⟩

/-- Regression: literal chart law at `s = 3, q = 2, r = 5, b = c = 1`,
singleton spectral pair `X = Y = {0}` (raw Fourier matrix `[1]`),
truly calling `literal_chart83A1`. -/
example {ζs ζq ζr : ℂ} (hζs : IsPrimitiveRoot ζs 3)
    (hζq : IsPrimitiveRoot ζq (2 ^ 1)) (hζr : IsPrimitiveRoot ζr (5 ^ 1)) :
    chartLawProp83A1 ζs
        (fun x : ↥({0} : Finset (ZMod 3 × ZMod (2 ^ 1) × ZMod (5 ^ 1))) =>
          litTag83A1 x.1)
        (fun y : ↥({0} : Finset (ZMod 3 × ZMod (2 ^ 1) × ZMod (5 ^ 1))) =>
          litTag83A1 y.1)
        (fun x y => litKernel83A1 ζq ζr x.1 y.1)
        ({0} : Finset (ZMod 3 × ZMod (2 ^ 1) × ZMod (5 ^ 1))).card
        (IntermediateField.adjoin ℚ {ζq * ζr})
    ∧ chartLawProp83A1 ζs⁻¹
        (fun y : ↥({0} : Finset (ZMod 3 × ZMod (2 ^ 1) × ZMod (5 ^ 1))) =>
          litTag83A1 y.1)
        (fun x : ↥({0} : Finset (ZMod 3 × ZMod (2 ^ 1) × ZMod (5 ^ 1))) =>
          litTag83A1 x.1)
        (fun y x => star (litKernel83A1 ζq ζr x.1 y.1))
        ({0} : Finset (ZMod 3 × ZMod (2 ^ 1) × ZMod (5 ^ 1))).card
        (IntermediateField.adjoin ℚ {ζq * ζr}) := by
  have hF1 : litFourier83A1 ζs ζq ζr
        ({0} : Finset (ZMod 3 × ZMod (2 ^ 1) × ZMod (5 ^ 1)))
        ({0} : Finset (ZMod 3 × ZMod (2 ^ 1) × ZMod (5 ^ 1))) = 1 := by
    ext x y
    have hx : x.1 = 0 := Finset.mem_singleton.mp x.2
    have hy : y.1 = 0 := Finset.mem_singleton.mp y.2
    have hxy : x = y := Subtype.ext (hx.trans hy.symm)
    subst hxy
    simp [litFourier83A1, rawFourier83A1_apply, litTag83A1, litKernel83A1,
      hx, hy]
  refine literal_chart83A1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ⟨0, by simp⟩ rfl hζs hζq hζr ?_ ?_ <;>
    rw [hF1] <;> simp

end Literal

#print axioms relative_basis83A1
#print axioms chart_law83A1
#print axioms literal_chart83A1

end Paqbr83A1
