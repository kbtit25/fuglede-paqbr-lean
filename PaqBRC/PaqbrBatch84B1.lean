module
public import Mathlib
public import PaqBRC.PaqbrBatch83B1
public import PaqBRC.PaqbrBatch83B2
@[expose] public section

/-!
# Batch84 B1: P5 `s ∣ n` actual wiring 83B1 → 83B2 (paper §4)

Entrance is exactly the genuine spectral pair of Batch83B1: literal
shores `X Y : Finset (Fin s × ℕ × ℕ)` in `C_s × C_{q^b} × C_{r^c}`
(`s q r` distinct primes, box bounds, nonempty, equal cardinalities,
complex row/column orthogonality at primitive roots), plus the P5
branch hypothesis `s ∣ Y.card` (no valuation restriction, no balanced
tags, no cardinal smoothness assumed).

Proved here, with no residual hypothesis:

* Actual residue splitting field `K84 s := AlgebraicClosure (ZMod s)`,
  characteristic `s`. Primitive `q^b`- and `r^c`-roots `ζq, ζr` exist
  there (`exists_primitiveRoot_K84`: root of the cyclotomic polynomial
  in the algebraic closure; faithful because `s ∤ q^b, r^c`, so
  `NeZero (q^b : K84 s)` and the root is genuinely primitive, at this
  and hence — by 83B1's every-place theorems — every residue place).
  Adjoints are inverse-character blocks `B84` with entries at
  `ζq⁻¹, ζr⁻¹`: reductions of the complex adjoints, never a
  finite-field conjugation/Frobenius.
* Exact charts: all `s` literal tags including empty ones, reindexed
  per chart to `Fin (m83B1 X l)` / `Fin (bj83B1 Y j)` (`M84`, `B84`).
* 83B1 outputs fed verbatim into 83B2 `block_assembly` inputs:
  cross-column Gram independence, own-tag column Gram `n • 1`
  (`n = Y.card`), cross-row Gram independence, full row rank of `M_l`
  in span form, full row rank of adjoint `N_j*` in surjectivity form,
  full column rank of `N_j` in injectivity form (the last three from
  83B1 `LinearIndependent` rows/columns via transpose rank), and the
  chart-size sums. Empty charts are allowed throughout.
* Conclusion aligned with 83B2/B3 consumers: a common size
  `mm = Y.card / s`, `0 < mm`, `s * mm = Y.card`, every source chart
  `m83B1 X l = mm` and every target chart `bj83B1 Y j = mm` (so no
  chart is empty a posteriori), `∑ l, B84 l j * M84 l k = 0` for all
  `j k`, `Q_j Q_k = 0`, `im Q_j = im N_j`, all `Q_j` blockwise equal,
  every `M84 l j` surjective (`mulVec`), and after reindexing to
  `Fin mm × Fin mm` its determinant is a unit at the actual residue
  field `K84 s`. The residue cross-row/cross-column Gram identities
  and both same-tag Gram sums `n • 1` are also returned in `Fin` form
  for the B2 complex lift / B3 consumption.

Not claimed here: complex invertibility / unitary lift (84B2/B3),
`ν_s(n) = 1`, two-primary endpoint, PAQBR top level. No new supply
`Prop`; no frozen statement changed.
-/

namespace Paqbr84B1

open Finset Matrix Polynomial

attribute [local instance] Classical.propDecidable

/-- Actual residue splitting field in characteristic `s`: algebraic
closure of `ZMod s`. -/
abbrev K84 (s : ℕ) [Fact s.Prime] : Type := AlgebraicClosure (ZMod s)

/-- Primitive `N`-th root in the actual splitting field `K84 s` when
`s ∤ N` (faithful at the residue place over `s`): a root of `Φ_N` in
the algebraic closure is primitive since `N ≠ 0` in characteristic
`s`. -/
theorem exists_primitiveRoot_K84 {s N : ℕ} [Fact s.Prime]
    (hs : s.Prime) (hN : 0 < N)
    (hcop : Nat.Coprime s N) :
    ∃ ζ : K84 s, IsPrimitiveRoot ζ N := by
  have hdeg : (cyclotomic N (K84 s)).degree ≠ 0 := by
    rw [degree_eq_natDegree (cyclotomic_ne_zero N _), natDegree_cyclotomic]
    have hφ := Nat.totient_pos.mpr hN
    simp [hφ.ne']
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root _ hdeg
  refine ⟨α, ?_⟩
  haveI : NeZero (N : K84 s) := by
    refine ⟨?_⟩
    rw [Ne, CharP.cast_eq_zero_iff (K84 s) s N]
    intro hdvd
    have h1 : s ∣ Nat.gcd s N := Nat.dvd_gcd dvd_rfl hdvd
    rw [hcop] at h1
    exact hs.not_dvd_one h1
  exact isRoot_cyclotomic_iff.mp hα

/-! ## Generic reindex / rank conversions -/

theorem reindex_mul84 {K : Type*} [Field K]
    {α β γ α' β' γ' : Type*} [Fintype β] [Fintype β']
    (eα : α ≃ α') (eβ : β ≃ β') (eγ : γ ≃ γ')
    (A : Matrix α β K) (C : Matrix β γ K) :
    Matrix.reindex eα eβ A * Matrix.reindex eβ eγ C
      = Matrix.reindex eα eγ (A * C) := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp eβ.symm
    (fun j => A (eα.symm i) j * C j (eγ.symm k))

theorem reindex_sum84 {K : Type*} [Field K] {ι α β α' β' : Type*}
    [Fintype ι] (eα : α ≃ α') (eβ : β ≃ β') (A : ι → Matrix α β K) :
    (∑ i, Matrix.reindex eα eβ (A i))
      = Matrix.reindex eα eβ (∑ i, A i) := by
  ext i j
  simp [Matrix.sum_apply, Matrix.reindex_apply, Matrix.submatrix_apply]

theorem reindex_smul_one84 {K : Type*} [Field K] {α α' : Type*}
    [DecidableEq α] [DecidableEq α'] (e : α ≃ α') (n : ℕ) :
    Matrix.reindex e e ((n : K) • (1 : Matrix α α K))
      = (n : K) • (1 : Matrix α' α' K) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  · have hne : e.symm i ≠ e.symm j :=
      fun h => hij (e.symm.injective h)
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, hij, hne]

/-- Full row rank in `LinearIndependent` form gives surjectivity of
`mulVec` (transpose is injective, ranks agree). -/
theorem surjective_mulVec_of_rows84 {K : Type*} [Field K]
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (A : Matrix α β K)
    (hLI : LinearIndependent K (fun i => A i)) :
    Function.Surjective (A *ᵥ ·) := by
  have hker : ∀ c : α → K, Aᵀ.mulVecLin c = 0 → c = 0 := by
    intro c hc
    have hsum : ∑ i, c i • A i = 0 := by
      funext j
      have hj := congrFun hc j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Pi.zero_apply] at hj
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply]
      rw [← hj]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    exact funext fun i =>
      (Fintype.linearIndependent_iff.mp hLI) c hsum i
  have hinj : Function.Injective Aᵀ.mulVecLin := by
    intro c c' h
    have hsub : Aᵀ.mulVecLin (c - c') = 0 := by
      rw [map_sub, h, sub_self]
    exact sub_eq_zero.mp (hker _ hsub)
  have hfin : Module.finrank K (LinearMap.range A.mulVecLin)
      = Module.finrank K (α → K) := by
    have h1 : A.rank = Aᵀ.rank := (Matrix.rank_transpose A).symm
    unfold Matrix.rank at h1
    rw [h1, LinearMap.finrank_range_of_inj hinj,
      Module.finrank_fintype_fun_eq_card]
  have htop : LinearMap.range A.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq hfin
  intro x
  obtain ⟨w, hw⟩ := LinearMap.range_eq_top.mp htop x
  exact ⟨w, hw⟩

/-- Full column rank in `LinearIndependent` form gives injectivity of
`mulVec`. -/
theorem eq_zero_of_cols84 {K : Type*} [Field K]
    {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β K)
    (hLI : LinearIndependent K (fun t => fun a => A a t))
    {y : β → K} (hy : A *ᵥ y = 0) : y = 0 := by
  have hsum : ∑ t, y t • (fun a => A a t) = 0 := by
    funext a
    have ha := congrFun hy a
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at ha
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply]
    rw [← ha]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  exact funext fun t =>
    (Fintype.linearIndependent_iff.mp hLI) y hsum t

/-! ## Exact charts reindexed to `Fin` sizes -/

/-- Per-chart reindexing of the exact source chart `X_l` (possibly
empty) to `Fin (m83B1 X l)`. -/
noncomputable def eX84 {s : ℕ} (X : Finset (Fin s × ℕ × ℕ)) (l : Fin s) :
    Paqbr83B1.Xl83B1 X l ≃ Fin (Paqbr83B1.m83B1 X l) :=
  Fintype.equivFinOfCardEq (Fintype.card_coe _)

/-- Per-chart reindexing of the exact target chart `Y_j` (possibly
empty) to `Fin (bj83B1 Y j)`. -/
noncomputable def eY84 {s : ℕ} (Y : Finset (Fin s × ℕ × ℕ)) (j : Fin s) :
    Paqbr83B1.Yj83B1 Y j ≃ Fin (Paqbr83B1.bj83B1 Y j) :=
  Fintype.equivFinOfCardEq (Fintype.card_coe _)

/-- Residue horizontal block `M_lj` in `Fin` chart sizes. -/
noncomputable def M84 {s : ℕ} {K : Type*} [Field K] (ζq ζr : K)
    (X Y : Finset (Fin s × ℕ × ℕ)) (l j : Fin s) :
    Matrix (Fin (Paqbr83B1.m83B1 X l)) (Fin (Paqbr83B1.bj83B1 Y j)) K :=
  Matrix.reindex (eX84 X l) (eY84 Y j)
    (Paqbr83B1.Mlj83B1 ζq ζr X Y l j)

/-- Adjoint residue block `M_lj*`: inverse-character roots
`ζq⁻¹, ζr⁻¹` (reduction of the complex adjoint). -/
noncomputable def B84 {s : ℕ} {K : Type*} [Field K] (ζq ζr : K)
    (X Y : Finset (Fin s × ℕ × ℕ)) (l j : Fin s) :
    Matrix (Fin (Paqbr83B1.bj83B1 Y j)) (Fin (Paqbr83B1.m83B1 X l)) K :=
  Matrix.reindex (eY84 Y j) (eX84 X l)
    (Paqbr83B1.adjMlj83B1 ζq ζr X Y l j)

theorem M84_apply {s : ℕ} {K : Type*} [Field K] (ζq ζr : K)
    (X Y : Finset (Fin s × ℕ × ℕ)) (l j : Fin s)
    (i : Fin (Paqbr83B1.m83B1 X l)) (t : Fin (Paqbr83B1.bj83B1 Y j)) :
    M84 ζq ζr X Y l j i t
      = Paqbr83B1.horiz83B1 ζq ζr ((eX84 X l).symm i).1
          ((eY84 Y j).symm t).1 := rfl

theorem B84_apply {s : ℕ} {K : Type*} [Field K] (ζq ζr : K)
    (X Y : Finset (Fin s × ℕ × ℕ)) (l j : Fin s)
    (t : Fin (Paqbr83B1.bj83B1 Y j)) (i : Fin (Paqbr83B1.m83B1 X l)) :
    B84 ζq ζr X Y l j t i
      = Paqbr83B1.horiz83B1 ζq⁻¹ ζr⁻¹ ((eY84 Y j).symm t).1
          ((eX84 X l).symm i).1 := rfl

/-! ## Main P5 wiring theorem -/

/-- **Batch84 B1 main theorem** (paper §4, `s ∣ n`): the exact 83B1
row/column/adjoint rank and Gram outputs over the actual splitting
field `K84 s` of characteristic `s`, fed into 83B2 `block_assembly`.
Every chart has size `mm = Y.card / s > 0`, every residue block
`M84 l j` is surjective and square-invertible (unit determinant after
reindexing to `Fin mm`) at the actual residue place. -/
theorem p5_s_dvd_actual84B1 {s q r b c : ℕ} [Fact s.Prime]
    (hs : s.Prime) (hq : q.Prime) (hr : r.Prime)
    (hsq : s ≠ q) (hsr : s ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Fin s × ℕ × ℕ)}
    (hXb : ∀ z ∈ X, z.2.1 < q ^ b ∧ z.2.2 < r ^ c)
    (hYb : ∀ z ∈ Y, z.2.1 < q ^ b ∧ z.2.2 < r ^ c)
    (hXne : X.Nonempty) (hYne : Y.Nonempty) (hcard : X.card = Y.card)
    {ζs ξq ξr : ℂ} (hζs : IsPrimitiveRoot ζs s)
    (hξq : IsPrimitiveRoot ξq (q ^ b)) (hξr : IsPrimitiveRoot ξr (r ^ c))
    (hrow : ∀ z ∈ X, ∀ z' ∈ X, z ≠ z' →
      ∑ w ∈ Y, Paqbr83B1.fourier83B1 ζs ξq ξr z w
        * star (Paqbr83B1.fourier83B1 ζs ξq ξr z' w) = 0)
    (hcol : ∀ w ∈ Y, ∀ w' ∈ Y, w ≠ w' →
      ∑ z ∈ X, star (Paqbr83B1.fourier83B1 ζs ξq ξr z w)
        * Paqbr83B1.fourier83B1 ζs ξq ξr z w' = 0)
    (hsn : s ∣ Y.card) :
    ∃ ζq ζr : K84 s, ∃ mm : ℕ,
      IsPrimitiveRoot ζq (q ^ b) ∧ IsPrimitiveRoot ζr (r ^ c)
      ∧ 0 < mm ∧ s * mm = Y.card ∧ mm = Y.card / s
      ∧ (∀ l, Paqbr83B1.m83B1 X l = mm)
      ∧ (∀ j, Paqbr83B1.bj83B1 Y j = mm)
      ∧ (∀ j k, j ≠ k → ∀ l l',
          B84 ζq ζr X Y l j * M84 ζq ζr X Y l k
            = B84 ζq ζr X Y l' j * M84 ζq ζr X Y l' k)
      ∧ (∀ j, ∑ l, B84 ζq ζr X Y l j * M84 ζq ζr X Y l j
          = (Y.card : K84 s) • (1 : Matrix
              (Fin (Paqbr83B1.bj83B1 Y j))
              (Fin (Paqbr83B1.bj83B1 Y j)) (K84 s)))
      ∧ (∀ l l', l ≠ l' → ∀ j k,
          M84 ζq ζr X Y l j * B84 ζq ζr X Y l' j
            = M84 ζq ζr X Y l k * B84 ζq ζr X Y l' k)
      ∧ (∀ l, ∑ j, M84 ζq ζr X Y l j * B84 ζq ζr X Y l j
          = (Y.card : K84 s) • (1 : Matrix
              (Fin (Paqbr83B1.m83B1 X l))
              (Fin (Paqbr83B1.m83B1 X l)) (K84 s)))
      ∧ (∀ j k, ∑ l, B84 ζq ζr X Y l j * M84 ζq ζr X Y l k = 0)
      ∧ (∀ j k (z : ∀ l, Fin (Paqbr83B1.m83B1 X l) → K84 s),
          Paqbr83B2.Qact (M84 ζq ζr X Y) (B84 ζq ζr X Y) j
              (Paqbr83B2.Qact (M84 ζq ζr X Y) (B84 ζq ζr X Y) k z) = 0)
      ∧ (∀ j (z : ∀ l, Fin (Paqbr83B1.m83B1 X l) → K84 s),
          (∃ z₀, Paqbr83B2.Qact (M84 ζq ζr X Y) (B84 ζq ζr X Y) j z₀ = z)
            ↔ ∃ y, Paqbr83B2.Nvec (M84 ζq ζr X Y) j y = z)
      ∧ (∀ j k l l',
          Paqbr83B2.Qblock (M84 ζq ζr X Y) (B84 ζq ζr X Y) j l l'
            = Paqbr83B2.Qblock (M84 ζq ζr X Y) (B84 ζq ζr X Y) k l l')
      ∧ (∀ l j, Function.Surjective (M84 ζq ζr X Y l j *ᵥ ·))
      ∧ (∀ l j, ∃ e₁ : Fin (Paqbr83B1.m83B1 X l) ≃ Fin mm,
          ∃ e₂ : Fin (Paqbr83B1.bj83B1 Y j) ≃ Fin mm,
            IsUnit (Matrix.reindex e₁ e₂ (M84 ζq ζr X Y l j)).det) := by
  -- Primitive horizontal roots at the actual residue place.
  have hcopq : Nat.Coprime s (q ^ b) :=
    Nat.Coprime.pow_right b ((Nat.coprime_primes hs hq).mpr hsq)
  have hcopr : Nat.Coprime s (r ^ c) :=
    Nat.Coprime.pow_right c ((Nat.coprime_primes hs hr).mpr hsr)
  obtain ⟨ζq, hζq⟩ := exists_primitiveRoot_K84 hs (pow_pos hq.pos b) hcopq
  obtain ⟨ζr, hζr⟩ := exists_primitiveRoot_K84 hs (pow_pos hr.pos c) hcopr
  -- 83B1 outputs in Fin chart sizes.
  have hcrossCol : ∀ j k, j ≠ k → ∀ l l',
      B84 ζq ζr X Y l j * M84 ζq ζr X Y l k
        = B84 ζq ζr X Y l' j * M84 ζq ζr X Y l' k := by
    intro j k hjk l l'
    rw [B84, M84, B84, M84, reindex_mul84, reindex_mul84]
    ext t t'
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Paqbr83B1.cross_col_gram_indep83B1 hs hq hr hsq hsr hqr
      hXb hYb hζs hξq hξr hcol hjk l l'
      ((eY84 Y j).symm t) ((eY84 Y k).symm t') hζq hζr
  have hcolGram : ∀ j, ∑ l, B84 ζq ζr X Y l j * M84 ζq ζr X Y l j
      = (Y.card : K84 s) • (1 : Matrix (Fin (Paqbr83B1.bj83B1 Y j))
          (Fin (Paqbr83B1.bj83B1 Y j)) (K84 s)) := by
    intro j
    have hsum : (∑ l, B84 ζq ζr X Y l j * M84 ζq ζr X Y l j)
        = Matrix.reindex (eY84 Y j) (eY84 Y j)
            (∑ l, Paqbr83B1.adjMlj83B1 ζq ζr X Y l j
              * Paqbr83B1.Mlj83B1 ζq ζr X Y l j) := by
      rw [← reindex_sum84]
      exact Finset.sum_congr rfl fun l _ => by
        rw [B84, M84, reindex_mul84]
    rw [hsum,
      Paqbr83B1.sum_adjMlj_mul_Mlj83B1 hs hq hr hqr hXb hYb hζs hξq hξr
        hcol j hζq hζr, ← hcard, reindex_smul_one84]
  have hcrossRow : ∀ l l', l ≠ l' → ∀ j k,
      M84 ζq ζr X Y l j * B84 ζq ζr X Y l' j
        = M84 ζq ζr X Y l k * B84 ζq ζr X Y l' k := by
    intro l l' hll j k
    rw [M84, B84, M84, B84, reindex_mul84, reindex_mul84]
    ext i i'
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Paqbr83B1.cross_row_gram_indep83B1 hs hq hr hsq hsr hqr
      hXb hYb hζs hξq hξr hrow hll j k
      ((eX84 X l).symm i) ((eX84 X l').symm i') hζq hζr
  have hrowGram : ∀ l, ∑ j, M84 ζq ζr X Y l j * B84 ζq ζr X Y l j
      = (Y.card : K84 s) • (1 : Matrix (Fin (Paqbr83B1.m83B1 X l))
          (Fin (Paqbr83B1.m83B1 X l)) (K84 s)) := by
    intro l
    have hsum : (∑ j, M84 ζq ζr X Y l j * B84 ζq ζr X Y l j)
        = Matrix.reindex (eX84 X l) (eX84 X l)
            (∑ j, Paqbr83B1.Mlj83B1 ζq ζr X Y l j
              * Paqbr83B1.adjMlj83B1 ζq ζr X Y l j) := by
      rw [← reindex_sum84]
      exact Finset.sum_congr rfl fun j _ => by
        rw [M84, B84, reindex_mul84]
    rw [hsum,
      Paqbr83B1.sum_Mlj_mul_adjMlj83B1 hs hq hr hqr hXb hYb hζs hξq hξr
        hrow l hζq hζr, reindex_smul_one84]
  -- Full row rank of M_l in span form.
  have hrowSpan : ∀ l (x : Fin (Paqbr83B1.m83B1 X l) → K84 s),
      ∃ w : ∀ j, Fin (Paqbr83B1.bj83B1 Y j) → K84 s,
        x = ∑ j, M84 ζq ζr X Y l j *ᵥ w j := by
    intro l x
    have hLI := Paqbr83B1.linearIndependent_rows_Ml83B1 hs hq hr hqr
      hXb hYb hYne hζs hξq hξr hrow l hζq hζr
    obtain ⟨w, hw⟩ := surjective_mulVec_of_rows84
      (Paqbr83B1.Ml83B1 ζq ζr X Y l) hLI (x ∘ eX84 X l)
    refine ⟨fun j t => w ⟨j, (eY84 Y j).symm t⟩, ?_⟩
    funext i
    have hi := congrFun hw ((eX84 X l).symm i)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hi
    rw [← hi]
    simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, M84_apply]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (Equiv.sum_comp (eY84 Y j).symm
      (fun t => Paqbr83B1.horiz83B1 ζq ζr ((eX84 X l).symm i).1 t.1
        * w ⟨j, t⟩)).symm
  -- Full row rank of adjoint N_j* in surjectivity form.
  have hadjSurj : ∀ j (y : Fin (Paqbr83B1.bj83B1 Y j) → K84 s),
      ∃ z : ∀ l, Fin (Paqbr83B1.m83B1 X l) → K84 s,
        y = ∑ l, B84 ζq ζr X Y l j *ᵥ z l := by
    intro j y
    have hLI := Paqbr83B1.linearIndependent_rows_adjNj83B1 hs hq hr hqr
      hXb hYb hXne hζs hξq hξr hcol j hζq hζr
    obtain ⟨z, hz⟩ := surjective_mulVec_of_rows84
      (Paqbr83B1.adjNj83B1 ζq ζr X Y j) hLI (y ∘ eY84 Y j)
    refine ⟨fun l i => z ⟨l, (eX84 X l).symm i⟩, ?_⟩
    funext t
    have ht := congrFun hz ((eY84 Y j).symm t)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at ht
    rw [← ht]
    simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, B84_apply]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun l _ => ?_
    exact (Equiv.sum_comp (eX84 X l).symm
      (fun p => Paqbr83B1.horiz83B1 ζq⁻¹ ζr⁻¹ ((eY84 Y j).symm t).1 p.1
        * z ⟨l, p⟩)).symm
  -- Full column rank of N_j in injectivity form.
  have hcolInj : ∀ j (y : Fin (Paqbr83B1.bj83B1 Y j) → K84 s),
      (∀ l, M84 ζq ζr X Y l j *ᵥ y = 0) → y = 0 := by
    intro j y hy
    have hLI := Paqbr83B1.linearIndependent_cols_Nj83B1 hs hq hr hqr
      hXb hYb hXne hζs hξq hξr hcol j hζq hζr
    have hNj : Paqbr83B1.Nj83B1 ζq ζr X Y j *ᵥ (y ∘ eY84 Y j) = 0 := by
      funext lp
      show (∑ t, Paqbr83B1.horiz83B1 ζq ζr lp.2.1 t.1
          * (y ∘ eY84 Y j) t) = 0
      have hlp := congrFun (hy lp.1) (eX84 X lp.1 lp.2)
      simp only [Matrix.mulVec, dotProduct, M84_apply,
        Equiv.symm_apply_apply, Pi.zero_apply] at hlp ⊢
      rw [← hlp, ← Equiv.sum_comp (eY84 Y j).symm
        (fun t => Paqbr83B1.horiz83B1 ζq ζr lp.2.1 t.1
          * (y ∘ eY84 Y j) t)]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp
    have hy0 := eq_zero_of_cols84 (Paqbr83B1.Nj83B1 ζq ζr X Y j) hLI hNj
    funext t
    have := congrFun hy0 ((eY84 Y j).symm t)
    simpa using this
  -- Apply 83B2 block assembly at the actual residue place.
  obtain ⟨mm, hmmpos, hsmm, hb, hm, hBM0, hQQ, hrange, hQblock,
      hsurj, hdet⟩ :=
    Paqbr83B2.block_assembly (K := K84 s) (s := s) (n := Y.card)
      (m := Paqbr83B1.m83B1 X) (b := Paqbr83B1.bj83B1 Y)
      (M84 ζq ζr X Y) (B84 ζq ζr X Y)
      hs.pos (Finset.card_pos.mpr hYne) hsn
      hcrossCol hcolGram hcrossRow hrowSpan hadjSurj hcolInj
      (by rw [Paqbr83B1.sum_m83B1, hcard])
      (Paqbr83B1.sum_bj83B1 Y)
  refine ⟨ζq, ζr, mm, hζq, hζr, hmmpos, hsmm, ?_, hm, hb,
    hcrossCol, hcolGram, hcrossRow, hrowGram, hBM0, hQQ, hrange,
    hQblock, hsurj, hdet⟩
  rw [← hsmm, Nat.mul_div_cancel_left mm hs.pos]

/-! ## Regression: concrete `s = 3, q = 2, r = 5, b = c = 1`, abstract
genuine shores with `3 ∣ Y.card`, truly calling the main theorem. -/

theorem regression84B1 {X Y : Finset (Fin 3 × ℕ × ℕ)}
    (hXb : ∀ z ∈ X, z.2.1 < 2 ^ 1 ∧ z.2.2 < 5 ^ 1)
    (hYb : ∀ z ∈ Y, z.2.1 < 2 ^ 1 ∧ z.2.2 < 5 ^ 1)
    (hXne : X.Nonempty) (hYne : Y.Nonempty) (hcard : X.card = Y.card)
    {ζs ξr : ℂ} (hζs : IsPrimitiveRoot ζs 3)
    (hξr : IsPrimitiveRoot ξr 5)
    (hrow : ∀ z ∈ X, ∀ z' ∈ X, z ≠ z' →
      ∑ w ∈ Y, Paqbr83B1.fourier83B1 ζs (-1 : ℂ) ξr z w
        * star (Paqbr83B1.fourier83B1 ζs (-1 : ℂ) ξr z' w) = 0)
    (hcol : ∀ w ∈ Y, ∀ w' ∈ Y, w ≠ w' →
      ∑ z ∈ X, star (Paqbr83B1.fourier83B1 ζs (-1 : ℂ) ξr z w)
        * Paqbr83B1.fourier83B1 ζs (-1 : ℂ) ξr z w' = 0)
    (hsn : 3 ∣ Y.card) :
    ∃ mm : ℕ, 0 < mm ∧ 3 * mm = Y.card
      ∧ (∀ l, Paqbr83B1.m83B1 X l = mm)
      ∧ (∀ j, Paqbr83B1.bj83B1 Y j = mm) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hξq : IsPrimitiveRoot (-1 : ℂ) (2 ^ 1) := by
    rw [pow_one]
    exact IsPrimitiveRoot.neg_one 0 (by norm_num)
  have hξr' : IsPrimitiveRoot ξr (5 ^ 1) := by
    rw [pow_one]; exact hξr
  obtain ⟨ζq, ζr, mm, -, -, hmmpos, hsmm, -, hm, hb, -⟩ :=
    p5_s_dvd_actual84B1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      hXb hYb hXne hYne hcard hζs hξq hξr' hrow hcol hsn
  exact ⟨mm, hmmpos, hsmm, hm, hb⟩

#check @p5_s_dvd_actual84B1
#check @exists_primitiveRoot_K84
#check @regression84B1
#print axioms p5_s_dvd_actual84B1
#print axioms exists_primitiveRoot_K84
#print axioms regression84B1

end Paqbr84B1
