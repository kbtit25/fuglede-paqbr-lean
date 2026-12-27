module

public import Mathlib
public import PaqBRC.PaqbrBatch82C1
public import PaqBRC.PaqbrBatch83C1

@[expose] public section

/-!
# Batch 87, line B3: Song–Wang §§3.1–3.3 block-diagonal projections,
permitted diagonal phases, loss of one `p`-factor

Source: Song–Wang, arXiv:2611.38476v1, §3 (Lemma 3.1 block-diagonal
projection, §3.2 diagonal phases / Lemma 3.2, §3.3 Theorem 2 loss of
one factor of `p`).  The weighted character projection is the actual
`Paqbr83C1.gramProj83C1` (paper (2.1)–(2.2): `P(F,w)_{ξη} =
∑ x, w x * ζ^(pos x * (z η - z ξ))`, diagonal `σ = ∑ x, w x`), the
denominator condition is the actual `Paqbr83C1.InLocal83C1 p d`
(paper `p^{-d} Z_{(p)}`, (2.4)), and component weights are sums over
the actual row-graph classes `Paqbr83C1.rowClass83C1`.  No full-row-rank
hypothesis is imposed anywhere.

What is proved here (all unconditional given the literal hypotheses
stated, which are the paper's own (3.2) and §2.1 fixed-row identity
where used):

* Block-diagonal projections (§3.1): a block-diagonal orthogonal
  projection restricts to an orthogonal projection on each part
  (the diagonal block is exactly `P(F_β, w)` for the sublist), the
  coordinate projection onto a part commutes with it, total weight
  `σ ∈ p^{-d}Z_{(p)}` follows from `R_d` on one nonempty sublist,
  and `R_d` on the full list follows when the full row graph is
  connected.  The remaining step of Lemma 3.1 (disconnected case:
  Lemma 2.2 coset + Lemma 2.3 channel splitting + induction on the
  `q`-exponent) is NOT proved here; see residual note at the end.
* Diagonal phases (§3.2): conjugation by a permitted diagonal phase
  `Ω_i = diag(ω^{-iβ})` preserves being an orthogonal projection,
  its diagonal blocks entry-for-entry (phases cancel), hence total
  weights `σ_i` and the denominator condition; the `S_i = Ω_i P_i Ω_i*`
  are pairwise orthogonal under the paper's (3.2), their sum `S` is a
  projection, and if each diagonal block of `S` is a projection
  (paper: `H_β` is a projection) then every off-part entry of `S`
  vanishes — the norm-square argument of Lemma 3.2.  Coefficient
  separation (Lemma 1.1 over `K = ℚ(ζ_n)`, via
  `Paqbr82C1.galois_coeff_eq`) then gives equality of all off-part
  blocks of the `P_i`, and the mask equality (3.3), modulo the two
  literal inputs: entries/mask values lie in `K` (paper (2.2)) and
  `1, ω, …, ω^{p-2}` are linearly independent over `K`
  (`[K(ω):K] = p-1`, paper §3.2).  Those inputs are stated, not
  packaged as a supply Prop.
* Loss of one `p`-factor (§3.3, Theorem 2 arithmetic core):
  `R_d ⇒ R_{d+1}`; if all `σ_i` are equal to a common `σ` (the
  conclusion drawn in Case 2 from a same-frequency pair in different
  parts, proved here from the Gram entry formula + Lemma 3.2) and
  `∑ i, σ_i ∈ p^{-d}Z_{(p)}` (paper (3.4)), then
  `σ ∈ p^{-(d+1)}Z_{(p)}` — at most one extra `p` in the denominator.
  Component weights `q^{-r}σ` (Lemma 2.4 shape) then lie in
  `p^{-(d+1)}Z_{(p)}` since `p ∤ q`.  The zero-projection case of
  Theorem 2 is proved: one `P_i = 0` forces every `P_i` block
  diagonal and the compressions to a part pairwise orthogonal.
  The induction on the `q`-exponent through Lemma 2.3 channels
  (Case 1) and the saturated-frequency finish (Case 2, Lemma 2.5)
  are NOT proved here; see residual note.
-/

namespace Paqbr87B3

open Finset Matrix

attribute [local instance] Classical.propDecidable

/-- Orthogonal projection (paper §2.1: `P = P* = P^2`). -/
def IsProj87 {I : Type*} [Fintype I] (P : Matrix I I ℂ) : Prop :=
  Pᴴ = P ∧ P * P = P

/-- Block diagonal for the partition `part : I → Fin p`
(paper §3.1: `P[I_β, I_γ] = 0` for `β ≠ γ`). -/
def BlockDiag87 {I : Type*} {p : ℕ} (part : I → Fin p)
    (P : Matrix I I ℂ) : Prop :=
  ∀ ξ η : I, part ξ ≠ part η → P ξ η = 0

/-- `R_d` (paper (2.4)) for the actual Gram projection data:
every row-graph component weight lies in `p^{-d} Z_{(p)}`.
Components are the classes `rowClass83C1` of 83C1. -/
def Rd87 {I X : Type*} [Fintype I] [Fintype X] (p d : ℕ)
    (z : I → ℤ) (pos : X → ℤ) (ζ : ℂ) (w : X → ℚ) : Prop :=
  ∀ x : X, Paqbr83C1.InLocal83C1 p d
    (∑ y ∈ Paqbr83C1.rowClass83C1 z pos ζ x, w y)

/-! ## §3.1 Block-diagonal projections -/

/-- The diagonal block `P[I_β, I_β]`, as a matrix on the subtype. -/
def block87 {I : Type*} {p : ℕ} (part : I → Fin p) (β : Fin p)
    (P : Matrix I I ℂ) : Matrix {ξ : I // part ξ = β} {ξ : I // part ξ = β} ℂ :=
  Matrix.of fun ξ η => P ξ.1 η.1

theorem block87_apply {I : Type*} {p : ℕ} (part : I → Fin p)
    (β : Fin p) (P : Matrix I I ℂ)
    (ξ η : {ξ : I // part ξ = β}) :
    block87 part β P ξ η = P ξ.1 η.1 := rfl

/-- Subtype sum over a part as a filtered sum. -/
theorem sum_subtype_part87 {I : Type*} [Fintype I] {p : ℕ}
    (part : I → Fin p) (β : Fin p) (f : I → ℂ) :
    (∑ κ : {κ : I // part κ = β}, f κ.1)
      = ∑ κ ∈ Finset.univ.filter (fun κ => part κ = β), f κ :=
  (Finset.sum_subtype _ (by simp) f).symm

/-- The diagonal block of the Gram projection is the Gram projection
of the sublist `F_β` with the same weights (paper §3.1:
`P[I_β,I_β] = P(F_β, w)`), entry for entry. -/
theorem block_gramProj87 {I X : Type*} [Fintype X] {p : ℕ}
    (part : I → Fin p) (β : Fin p) (z : I → ℤ) (pos : X → ℤ)
    (ζ : ℂ) (w : X → ℚ) :
    block87 part β (Paqbr83C1.gramProj83C1 z pos ζ w)
      = Paqbr83C1.gramProj83C1 (fun ξ : {ξ : I // part ξ = β} => z ξ.1)
          pos ζ w := rfl

/-- A block-diagonal orthogonal projection restricts to an orthogonal
projection on each part (paper §3.1, first paragraph).  The cross
terms in the block square vanish by block diagonality; no rank
hypothesis is used. -/
theorem block_isProj87 {I : Type*} [Fintype I] {p : ℕ}
    (part : I → Fin p) (β : Fin p) {P : Matrix I I ℂ}
    (hP : IsProj87 P) (hbd : BlockDiag87 part P) :
    IsProj87 (block87 part β P) := by
  constructor
  · ext ξ η
    have h := congrFun (congrFun hP.1 η.1) ξ.1
    simp only [Matrix.conjTranspose_apply] at h
    simp only [block87_apply, Matrix.conjTranspose_apply]
    rw [← h]
    simp
  · ext ξ η
    have hsq : (P * P) ξ.1 η.1 = P ξ.1 η.1 := by
      rw [hP.2]
    rw [Matrix.mul_apply] at hsq
    have hentry : (block87 part β P * block87 part β P) ξ η
        = ∑ κ : {κ : I // part κ = β}, P ξ.1 κ.1 * P κ.1 η.1 := by
      simp [Matrix.mul_apply, block87_apply]
    rw [hentry, block87_apply, ← hsq]
    rw [sum_subtype_part87 part β (fun κ => P ξ.1 κ * P κ η.1)]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro κ _ hκ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hκ
    simp [hbd ξ.1 κ (fun h => hκ (h.symm.trans ξ.2))]

/-- The coordinate projection onto a part (paper §3.1 Case 2:
`E = diag(1_{I_{β*}})`) commutes with a block-diagonal matrix:
`P E = E P`. -/
theorem blockDiag_commute_coordProj87 {I : Type*} [Fintype I] [DecidableEq I]
    {p : ℕ} (part : I → Fin p) (β : Fin p) {P : Matrix I I ℂ}
    (hbd : BlockDiag87 part P) :
    P * Matrix.diagonal (fun ξ => if part ξ = β then (1 : ℂ) else 0)
      = Matrix.diagonal (fun ξ => if part ξ = β then (1 : ℂ) else 0) * P := by
  ext ξ η
  simp only [Matrix.mul_apply, Matrix.diagonal]
  rw [Finset.sum_eq_single η]
  · rw [Finset.sum_eq_single ξ]
    · by_cases hξ : part ξ = β <;> by_cases hη : part η = β
      · simp [hξ, hη]
      · have hne : part ξ ≠ part η := fun h => hη (h ▸ hξ)
        simp [hξ, hη, hbd ξ η hne]
      · have hne : part ξ ≠ part η := fun h => hξ (h ▸ hη)
        simp [hξ, hη, hbd ξ η hne]
      · simp [hξ, hη]
    · intro κ _ hκ
      simp [Matrix.of_apply, if_neg (Ne.symm hκ)]
    · simp
  · intro κ _ hκ
    simp [Matrix.of_apply, if_neg hκ]
  · simp

/-- Total weight in `p^{-d}Z_{(p)}` from `R_d` on one sublist
(paper §3.1: `σ = ∑_C w(C) ∈ p^{-d}Z_{(p)}`, and Theorem 2 (3.4)).
The sublist row graph is that of the restricted frequency list. -/
theorem total_inLocal_of_Rd_sublist87 {p d : ℕ} (hp : p.Prime)
    {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]
    (part : I → Fin p) (β : Fin p) (z : I → ℤ) (pos : X → ℤ)
    {ζ : ℂ} (hζ : ζ ≠ 0) (hstar : starRingEnd ℂ ζ = ζ⁻¹)
    (w : X → ℚ)
    (hRd : Rd87 p d (fun ξ : {ξ : I // part ξ = β} => z ξ.1) pos ζ w) :
    Paqbr83C1.InLocal83C1 p d (∑ x : X, w x) :=
  Paqbr83C1.inLocal_total_of_components83C1 hp _ pos hζ hstar w hRd

/-- `R_d` on the full list when the full row graph is connected
(paper §3.1: "If the row graph on `F` is connected, its only
component has weight `σ`").  Connectedness is stated as: every point
lies in the row class of every point. -/
theorem Rd_of_connected87 {p d : ℕ}
    {I X : Type*} [Fintype I] [Fintype X]
    (z : I → ℤ) (pos : X → ℤ) (ζ : ℂ) (w : X → ℚ)
    (hconn : ∀ x y : X, Paqbr83C1.RowComp83C1 z pos ζ y x)
    (hσ : Paqbr83C1.InLocal83C1 p d (∑ x : X, w x)) :
    Rd87 p d z pos ζ w := by
  intro x
  have hclass : Paqbr83C1.rowClass83C1 z pos ζ x = Finset.univ := by
    ext y
    simp [Paqbr83C1.mem_rowClass83C1, hconn x y]
  rw [hclass]
  exact hσ

/-- Lemma 3.1, connected case assembled: block-diagonal projection
(not needed for the weight conclusion), `R_d` on a nonempty part's
sublist, and a connected full row graph give `R_d` on the full list.
The disconnected case needs Lemma 2.2 + Lemma 2.3 + induction
(residual, see end of file). -/
theorem Rd_full_of_sublist_connected87 {p d : ℕ} (hp : p.Prime)
    {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]
    (part : I → Fin p) (β : Fin p) (z : I → ℤ) (pos : X → ℤ)
    {ζ : ℂ} (hζ : ζ ≠ 0) (hstar : starRingEnd ℂ ζ = ζ⁻¹)
    (w : X → ℚ)
    (hRd : Rd87 p d (fun ξ : {ξ : I // part ξ = β} => z ξ.1) pos ζ w)
    (hconn : ∀ x y : X, Paqbr83C1.RowComp83C1 z pos ζ y x) :
    Rd87 p d z pos ζ w :=
  Rd_of_connected87 z pos ζ w hconn
    (total_inLocal_of_Rd_sublist87 hp part β z pos hζ hstar w hRd)

/-! ## §3.2 Diagonal phases -/

/-- Conjugation by a diagonal phase: `Ω P Ω*` with `Ω = diag φ`
(paper §3.2: `S_i = Ω_i P_i Ω_i*`). -/
def conjPhase87 {I : Type*} [Fintype I] [DecidableEq I] (φ : I → ℂ)
    (P : Matrix I I ℂ) : Matrix I I ℂ :=
  Matrix.diagonal φ * P * (Matrix.diagonal φ)ᴴ

theorem conjPhase_entry87 {I : Type*} [Fintype I] [DecidableEq I]
    (φ : I → ℂ) (P : Matrix I I ℂ) (ξ η : I) :
    conjPhase87 φ P ξ η = φ ξ * P ξ η * starRingEnd ℂ (φ η) := by
  have h1 : conjPhase87 φ P ξ η
      = ∑ κ : I, (Matrix.diagonal φ * P) ξ κ
          * (Matrix.diagonal φ)ᴴ κ η := by
    rfl
  rw [h1, Finset.sum_eq_single η]
  · have h2 : (Matrix.diagonal φ * P) ξ η
        = ∑ κ : I, Matrix.diagonal φ ξ κ * P κ η := by
      rfl
    rw [h2, Finset.sum_eq_single ξ]
    · simp [Matrix.diagonal_apply_eq, Matrix.conjTranspose_apply,
        mul_assoc]
    · intro κ _ hκ
      simp [Matrix.diagonal_apply_ne _ (Ne.symm hκ)]
    · simp
  · intro κ _ hκ
    simp [Matrix.conjTranspose_apply,
      Matrix.diagonal_apply_ne _ (Ne.symm hκ)]
  · simp

/-- A unit diagonal phase is unitary: `Ω Ω* = Ω* Ω = 1`. -/
theorem diagonal_unit87 {I : Type*} [Fintype I] [DecidableEq I] {φ : I → ℂ}
    (hφ : ∀ ξ, φ ξ * starRingEnd ℂ (φ ξ) = 1) :
    Matrix.diagonal φ * (Matrix.diagonal φ)ᴴ = 1
      ∧ (Matrix.diagonal φ)ᴴ * Matrix.diagonal φ = 1 := by
  have hstar : (Matrix.diagonal φ)ᴴ
      = Matrix.diagonal (fun ξ => starRingEnd ℂ (φ ξ)) := by
    ext ξ η
    by_cases h : ξ = η
    · subst h
      simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
    · simp [Matrix.conjTranspose_apply,
        Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h)]
  rw [hstar, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  constructor <;> ext ξ η <;> by_cases h : ξ = η
  · subst h
    simp [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, hφ ξ]
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  · subst h
    simp [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, hφ ξ,
      mul_comm]
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

/-- Conjugating an orthogonal projection by a permitted (unit)
diagonal phase gives an orthogonal projection (paper §3.2:
"Each `S_i` is an orthogonal projection since `Ω_i` is unitary"). -/
theorem conjPhase_isProj87 {I : Type*} [Fintype I] [DecidableEq I]
    {φ : I → ℂ} (hφ : ∀ ξ, φ ξ * starRingEnd ℂ (φ ξ) = 1)
    {P : Matrix I I ℂ} (hP : IsProj87 P) :
    IsProj87 (conjPhase87 φ P) := by
  obtain ⟨h1, h2⟩ := diagonal_unit87 hφ
  constructor
  · simp only [conjPhase87, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hP.1, mul_assoc]
  · have hcc : conjPhase87 φ P * conjPhase87 φ P
        = Matrix.diagonal φ * (P * ((Matrix.diagonal φ)ᴴ
            * Matrix.diagonal φ) * P) * (Matrix.diagonal φ)ᴴ := by
      unfold conjPhase87; noncomm_ring
    rw [hcc, h2]
    simp [conjPhase87, hP.2, mul_assoc]

/-- Permitted phase: constant on each part.  Diagonal blocks are
unchanged entry-for-entry (paper §3.2: "On the diagonal block, the
phases cancel and `S[I_β,I_β] = H_β`"). -/
theorem conjPhase_entry_same_part87 {I : Type*} [Fintype I]
    [DecidableEq I] {p : ℕ} (part : I → Fin p) (ψ : Fin p → ℂ)
    (hψ : ∀ β, ψ β * starRingEnd ℂ (ψ β) = 1)
    (P : Matrix I I ℂ) {ξ η : I} (h : part ξ = part η) :
    conjPhase87 (fun ξ => ψ (part ξ)) P ξ η = P ξ η := by
  rw [conjPhase_entry87, ← h]
  have hψ' := hψ (part ξ)
  calc ψ (part ξ) * P ξ η * starRingEnd ℂ (ψ (part ξ))
      = (ψ (part ξ) * starRingEnd ℂ (ψ (part ξ))) * P ξ η := by ring
    _ = P ξ η := by rw [hψ', one_mul]

/-- Diagonal entries, hence the total weight `σ`, are unchanged by a
permitted diagonal phase: `(Ω_i P(F,w) Ω_i*)_{ξξ} = σ`
(paper (2.2) + §3.2).  So the denominator condition on `σ` is
phase-invariant. -/
theorem conjPhase_gramProj_diag87 {I X : Type*} [Fintype I]
    [DecidableEq I] [Fintype X] {φ : I → ℂ}
    (hφ : ∀ ξ, φ ξ * starRingEnd ℂ (φ ξ) = 1)
    (z : I → ℤ) (pos : X → ℤ) (ζ : ℂ) (w : X → ℚ) (ξ : I) :
    conjPhase87 φ (Paqbr83C1.gramProj83C1 z pos ζ w) ξ ξ
      = ∑ x : X, (w x : ℂ) := by
  rw [conjPhase_entry87, Paqbr83C1.gramProj_diag83C1]
  calc φ ξ * (∑ x : X, (w x : ℂ)) * starRingEnd ℂ (φ ξ)
      = (φ ξ * starRingEnd ℂ (φ ξ)) * ∑ x : X, (w x : ℂ) := by ring
    _ = ∑ x : X, (w x : ℂ) := by rw [hφ ξ, one_mul]

/-- The paper's phase `Ω_i`: entry `ω^{-iβ}` on part `I_β`. -/
noncomputable def omegaPhase87 {I : Type*} {p : ℕ} (ω : ℂ) (i : Fin p)
    (part : I → Fin p) : I → ℂ :=
  fun ξ => ω ^ (-((i : ℤ) * (part ξ : ℤ)))

theorem omegaPhase_unit87 {I : Type*} {p : ℕ} {ω : ℂ}
    (hω : ω ≠ 0) (hstar : starRingEnd ℂ ω = ω⁻¹) (i : Fin p)
    (part : I → Fin p) :
    ∀ ξ, omegaPhase87 ω i part ξ
      * starRingEnd ℂ (omegaPhase87 ω i part ξ) = 1 := by
  intro ξ
  simp only [omegaPhase87, map_zpow₀, hstar, _root_.inv_zpow,
    ← _root_.zpow_neg, neg_neg]
  rw [← zpow_add₀ hω]; simp

/-- Entry of `S_i = Ω_i P_i Ω_i*` (paper §3.2):
`(S_i)_{ξη} = ω^{-i(β-γ)} (P_i)_{ξη}` for `ξ ∈ I_β`, `η ∈ I_γ`. -/
theorem omegaConj_entry87 {I : Type*} [Fintype I] [DecidableEq I]
    {p : ℕ} {ω : ℂ} (hω : ω ≠ 0) (hstar : starRingEnd ℂ ω = ω⁻¹)
    (i : Fin p) (part : I → Fin p) (P : Matrix I I ℂ) (ξ η : I) :
    conjPhase87 (omegaPhase87 ω i part) P ξ η
      = ω ^ (-((i : ℤ) * ((part ξ : ℤ) - (part η : ℤ)))) * P ξ η := by
  have hstarη : starRingEnd ℂ (omegaPhase87 ω i part η)
      = ω ^ ((i : ℤ) * (part η : ℤ)) := by
    simp only [omegaPhase87, map_zpow₀, hstar]
    rw [_root_.inv_zpow, ← _root_.zpow_neg, neg_neg]
  rw [conjPhase_entry87, hstarη]
  calc omegaPhase87 ω i part ξ * P ξ η
        * ω ^ ((i : ℤ) * (part η : ℤ))
      = (ω ^ (-((i : ℤ) * (part ξ : ℤ)))
          * ω ^ ((i : ℤ) * (part η : ℤ))) * P ξ η := by
        simp only [omegaPhase87]; ring
    _ = ω ^ (-((i : ℤ) * ((part ξ : ℤ) - (part η : ℤ)))) * P ξ η := by
        rw [← zpow_add₀ hω]
        congr 2
        ring

/-- Sum of pairwise orthogonal projections is a projection
(paper Lemma 2.1 / §3.2: `S* = S`, `S^2 = S`). -/
theorem sum_isProj87 {I : Type*} [Fintype I] {p : ℕ}
    {P : Fin p → Matrix I I ℂ} (hP : ∀ i, IsProj87 (P i))
    (hortho : ∀ i j, i ≠ j → P i * P j = 0) :
    IsProj87 (∑ i, P i) := by
  constructor
  · rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ => (hP i).1
  · rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    rw [Finset.sum_eq_single i]
    · exact (hP i).2
    · intro j _ hji
      exact hortho i j (Ne.symm hji)
    · simp

/-- Under the paper's (3.2) `P_i Ω_i* Ω_j P_j = 0` (`i ≠ j`), the
phase-conjugated projections `S_i = Ω_i P_i Ω_i*` are pairwise
orthogonal (paper §3.2). -/
theorem omegaConj_ortho87 {I : Type*} [Fintype I] [DecidableEq I]
    {p : ℕ} (ω : ℂ) (part : I → Fin p)
    {P : Fin p → Matrix I I ℂ}
    (h32 : ∀ i j, i ≠ j → P i
      * (Matrix.diagonal (omegaPhase87 ω i part))ᴴ
      * Matrix.diagonal (omegaPhase87 ω j part) * P j = 0)
    {i j : Fin p} (hij : i ≠ j) :
    conjPhase87 (omegaPhase87 ω i part) (P i)
      * conjPhase87 (omegaPhase87 ω j part) (P j) = 0 := by
  have hcc : conjPhase87 (omegaPhase87 ω i part) (P i)
        * conjPhase87 (omegaPhase87 ω j part) (P j)
      = Matrix.diagonal (omegaPhase87 ω i part)
        * (P i * (Matrix.diagonal (omegaPhase87 ω i part))ᴴ
          * Matrix.diagonal (omegaPhase87 ω j part) * P j)
        * (Matrix.diagonal (omegaPhase87 ω j part))ᴴ := by
    unfold conjPhase87; noncomm_ring
  rw [hcc, h32 i j hij]
  simp

/-- **Lemma 3.2, norm-square core.**  If `S` is an orthogonal
projection and every diagonal block `S[I_β,I_β]` is an orthogonal
projection (paper: `H_β` is a projection and equals the diagonal
block of `S`), then every off-part entry of `S` vanishes:
`0 = ∑_{γ≠β} ∑_{η∈I_γ} |S_{ξη}|^2`. -/
theorem offPart_eq_zero87 {I : Type*} [Fintype I] [DecidableEq I]
    {p : ℕ} (part : I → Fin p) {S : Matrix I I ℂ}
    (hS : IsProj87 S)
    (hblock : ∀ β, IsProj87 (block87 part β S))
    {ξ η : I} (hξη : part ξ ≠ part η) : S ξ η = 0 := by
  have hherm : ∀ a b : I, S b a = starRingEnd ℂ (S a b) := by
    intro a b
    have h := congrFun (congrFun hS.1 b) a
    simpa [Matrix.conjTranspose_apply] using h.symm
  have hterm : ∀ κ : I, S ξ κ * S κ ξ
      = (Complex.normSq (S ξ κ) : ℂ) := by
    intro κ
    rw [hherm ξ κ]
    exact Complex.mul_conj _
  have htotal : ((∑ κ : I, Complex.normSq (S ξ κ) : ℝ) : ℂ)
      = S ξ ξ := by
    rw [Complex.ofReal_sum]
    have h := congrFun (congrFun hS.2 ξ) ξ
    have hentry : (S * S) ξ ξ = ∑ κ : I, S ξ κ * S κ ξ := by
      simp [Matrix.mul_apply]
    rw [hentry] at h
    rw [← h]
    exact Finset.sum_congr rfl fun κ _ => (hterm κ).symm
  have hsame : ((∑ κ ∈ Finset.univ.filter (fun κ => part κ = part ξ),
        Complex.normSq (S ξ κ) : ℝ) : ℂ) = S ξ ξ := by
    have hb := (hblock (part ξ)).2
    have h := congrFun (congrFun hb ⟨ξ, rfl⟩) ⟨ξ, rfl⟩
    have hentry : (block87 part (part ξ) S
          * block87 part (part ξ) S) ⟨ξ, rfl⟩ ⟨ξ, rfl⟩
        = ∑ κ : {κ : I // part κ = part ξ}, S ξ κ.1 * S κ.1 ξ := by
      simp [Matrix.mul_apply, block87_apply]
    rw [hentry, block87_apply] at h
    rw [Complex.ofReal_sum, ← h,
      sum_subtype_part87 part (part ξ) (fun κ => S ξ κ * S κ ξ)]
    exact Finset.sum_congr rfl fun κ _ => (hterm κ).symm
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun κ => part κ = part ξ) (fun κ => Complex.normSq (S ξ κ))
  have hdiff : (∑ κ ∈ Finset.univ.filter
        (fun κ => ¬ part κ = part ξ),
        Complex.normSq (S ξ κ)) = 0 := by
    have hcast : (((∑ κ ∈ Finset.univ.filter
          (fun κ => ¬ part κ = part ξ),
          Complex.normSq (S ξ κ)) : ℝ) : ℂ) = 0 := by
      have h1 : ((∑ κ : I, Complex.normSq (S ξ κ) : ℝ) : ℂ)
          = ((∑ κ ∈ Finset.univ.filter (fun κ => part κ = part ξ),
              Complex.normSq (S ξ κ) : ℝ) : ℂ)
            + ((∑ κ ∈ Finset.univ.filter
              (fun κ => ¬ part κ = part ξ),
              Complex.normSq (S ξ κ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_add, ← hsplit]
      rw [htotal, hsame] at h1
      exact add_eq_left.mp h1.symm
    exact_mod_cast hcast
  have hηmem : η ∈ Finset.univ.filter (fun κ => ¬ part κ = part ξ) := by
    simp [hξη, Ne.symm hξη]
  have hnn : ∀ κ ∈ Finset.univ.filter (fun κ => ¬ part κ = part ξ),
      0 ≤ Complex.normSq (S ξ κ) :=
    fun κ _ => Complex.normSq_nonneg _
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff η hηmem
  exact Complex.normSq_eq_zero.mp hzero

/-! ## Lemma 3.2: off-part blocks agree; mask equality (3.3) -/

/-- A power `ω^e` of a primitive `p`-th root with `p ∤ e` is again
primitive (paper §3.2: "`ω^{-(β-γ)}` has order `p`"). -/
theorem isPrimitiveRoot_zpow_of_not_dvd87 {p : ℕ} (hp : p.Prime)
    {ω : ℂ} (hω : IsPrimitiveRoot ω p) {e : ℤ} (he : ¬ (p : ℤ) ∣ e) :
    IsPrimitiveRoot (ω ^ e) p := by
  have hcop : Nat.Coprime e.natAbs p := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro hdvd
    apply he
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨if 0 ≤ e then (k : ℤ) else -(k : ℤ), ?_⟩
    by_cases he0 : 0 ≤ e <;> simp [he0] at hk ⊢ <;> omega
  by_cases he0 : 0 ≤ e
  · have : ω ^ e = ω ^ e.natAbs := by
      rw [← zpow_natCast, Int.natAbs_of_nonneg he0]
    rw [this]
    exact hω.pow_of_coprime e.natAbs hcop
  · have : ω ^ e = (ω ^ e.natAbs)⁻¹ := by
      rw [← zpow_natCast, ← _root_.zpow_neg]
      congr 1
      omega
    rw [this]
    exact (hω.pow_of_coprime e.natAbs hcop).inv

/-- The diagonal block of `S = ∑ i, Ω_i P_i Ω_i*` equals that of
`∑ i, P_i` (phases cancel on the diagonal block, paper §3.2). -/
theorem block_sum_omegaConj87 {I : Type*} [Fintype I] [DecidableEq I]
    {p : ℕ} {ω : ℂ} (hω : ω ≠ 0) (hstar : starRingEnd ℂ ω = ω⁻¹)
    (part : I → Fin p) (P : Fin p → Matrix I I ℂ) (β : Fin p) :
    block87 part β (∑ i, conjPhase87 (omegaPhase87 ω i part) (P i))
      = block87 part β (∑ i, P i) := by
  ext ξ η
  simp only [block87_apply, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hpart : part ξ.1 = part η.1 := ξ.2.trans η.2.symm
  rw [omegaConj_entry87 hω hstar i part (P i) ξ.1 η.1, hpart]
  simp

/-- **Lemma 3.2 (off-part blocks agree).**  Under the paper's (3.2),
each `P_i` an orthogonal projection, and each diagonal block
`H_β = (∑ i, P_i)[I_β,I_β]` an orthogonal projection, all `P_i`
have the same entry at any off-part position `ξ ∈ I_β`, `η ∈ I_γ`,
`β ≠ γ`.  The two remaining literal inputs of the paper's proof are
stated explicitly: the entries lie in a coefficient field `K`
(paper: `K = ℚ(ζ_n)`, entries in `K` by (2.2)) and
`1, θ, …, θ^{p-2}` are linearly independent over `K` for
`θ = ω^{γ-β}` (paper: `[K(ω):K] = p-1`, `Φ_p` irreducible over `K`;
coefficient separation is `Paqbr82C1.galois_coeff_eq`, Lemma 1.1). -/
theorem offPart_entry_eq87 {I : Type*} [Fintype I] [DecidableEq I]
    {p : ℕ} (hp : p.Prime) {ω : ℂ} (hω : IsPrimitiveRoot ω p)
    (hstar : starRingEnd ℂ ω = ω⁻¹)
    (part : I → Fin p) {P : Fin p → Matrix I I ℂ}
    (hP : ∀ i, IsProj87 (P i))
    (h32 : ∀ i j, i ≠ j → P i
      * (Matrix.diagonal (omegaPhase87 ω i part))ᴴ
      * Matrix.diagonal (omegaPhase87 ω j part) * P j = 0)
    (hH : ∀ β, IsProj87 (block87 part β (∑ i, P i)))
    {ξ η : I} (hξη : part ξ ≠ part η)
    {K : Type*} [Field K] [Algebra K ℂ]
    (c : Fin p → K)
    (hc : ∀ i, P i ξ η = algebraMap K ℂ (c i))
    (hindep : LinearIndependent K
      (fun t : Fin (p - 1) =>
        (ω ^ (((part η : ℤ)) - (part ξ : ℤ))) ^ (t : ℕ)))
    (i j : Fin p) : P i ξ η = P j ξ η := by
  have hω0 : ω ≠ 0 := hω.ne_zero hp.pos.ne'
  set S := ∑ i, conjPhase87 (omegaPhase87 ω i part) (P i) with hSdef
  have hSproj : IsProj87 S := by
    apply sum_isProj87
    · intro i
      exact conjPhase_isProj87
        (omegaPhase_unit87 hω0 hstar i part) (hP i)
    · intro i j hij
      exact omegaConj_ortho87 ω part h32 hij
  have hSblock : ∀ β, IsProj87 (block87 part β S) := by
    intro β
    rw [hSdef, block_sum_omegaConj87 hω0 hstar part P β]
    exact hH β
  have hSξη : S ξ η = 0 := offPart_eq_zero87 part hSproj hSblock hξη
  have hθ : IsPrimitiveRoot (ω ^ ((part η : ℤ) - (part ξ : ℤ))) p := by
    apply isPrimitiveRoot_zpow_of_not_dvd87 hp hω
    intro hdvd
    obtain ⟨k, hk⟩ := hdvd
    have hξlt : (part ξ : ℤ) < p := by exact_mod_cast (part ξ).2
    have hηlt : (part η : ℤ) < p := by exact_mod_cast (part η).2
    have hξ0 : (0 : ℤ) ≤ part ξ := by positivity
    have hη0 : (0 : ℤ) ≤ part η := by positivity
    have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
    apply hξη
    apply Fin.ext
    have heq : (part ξ : ℤ) = part η := by
      by_cases hk0 : k = 0
      · simp [hk0] at hk; omega
      · have hge : (p : ℤ) ≤ |(p : ℤ) * k| := by
          rw [abs_mul]
          have h1 : (1 : ℤ) ≤ |k| := by
            have hne : |k| ≠ 0 := abs_ne_zero.mpr hk0
            have hnn := abs_nonneg k
            omega
          have hpp : |(p : ℤ)| = p := abs_of_pos hp0
          nlinarith [abs_nonneg (p : ℤ)]
        have habs : |(p : ℤ) * k| < p := by
          rw [← hk, abs_lt]
          constructor <;> omega
        omega
    exact_mod_cast heq
  have hsum : ∑ i : Fin p, algebraMap K ℂ (c i)
      * (ω ^ ((part η : ℤ) - (part ξ : ℤ))) ^ (i : ℕ) = 0 := by
    have hentry : S ξ η = ∑ i : Fin p, algebraMap K ℂ (c i)
        * (ω ^ ((part η : ℤ) - (part ξ : ℤ))) ^ (i : ℕ) := by
      rw [hSdef]
      simp only [Matrix.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [omegaConj_entry87 hω0 hstar i part (P i) ξ η, hc i]
      rw [← zpow_natCast, ← _root_.zpow_mul,
        show (-((i : ℤ) * ((part ξ : ℤ) - (part η : ℤ))))
          = ((part η : ℤ) - (part ξ : ℤ)) * (i : ℤ) by ring]
      ring
    rw [← hentry, hSξη]
  have hceq := Paqbr82C1.galois_coeff_eq hp.two_le hθ hindep c hsum
  rw [hc i, hc j, hceq i, hceq j]

/-- Mask of a part (paper (3.3)): `M_{F_β}(ζ^d) = ∑_{ξ∈I_β} ζ^{d z_ξ}`. -/
noncomputable def maskPart87 {I : Type*} [Fintype I] {p : ℕ}
    (part : I → Fin p) (β : Fin p) (z : I → ℤ) (ζ : ℂ) (d : ℤ) : ℂ :=
  ∑ ξ ∈ Finset.univ.filter (fun ξ => part ξ = β), ζ ^ (d * z ξ)

/-- Grouping the phase-weighted row inner product by parts
(paper §3.2, expansion before (3.3)). -/
theorem sum_phase_mask87 {I : Type*} [Fintype I] [DecidableEq I]
    {p : ℕ} (part : I → Fin p) (z : I → ℤ) (ζ ω : ℂ) (d : ℤ)
    (e : ℤ) :
    ∑ ξ : I, ω ^ (e * (part ξ : ℤ)) * ζ ^ (d * z ξ)
      = ∑ β : Fin p, ω ^ (e * (β : ℤ)) * maskPart87 part β z ζ d := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := part) (t := Finset.univ)
    (fun ξ _ => Finset.mem_univ (part ξ))]
  apply Finset.sum_congr rfl
  intro β _
  rw [maskPart87, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ξ hξ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hξ
  rw [hξ]

/-- `Ω_i* Ω_j` is the diagonal phase `ω^{(i-j)β}` on `I_β`
(paper §3.2). -/
theorem omegaPhase_adj_mul87 {I : Type*} [Fintype I] [DecidableEq I]
    {p : ℕ} {ω : ℂ} (hω : ω ≠ 0) (hstar : starRingEnd ℂ ω = ω⁻¹)
    (i j : Fin p) (part : I → Fin p) :
    (Matrix.diagonal (omegaPhase87 ω i part))ᴴ
        * Matrix.diagonal (omegaPhase87 ω j part)
      = Matrix.diagonal
          (fun ξ => ω ^ (((i : ℤ) - (j : ℤ)) * (part ξ : ℤ))) := by
  have hstar' : (Matrix.diagonal (omegaPhase87 ω i part))ᴴ
      = Matrix.diagonal
          (fun ξ => starRingEnd ℂ (omegaPhase87 ω i part ξ)) := by
    ext ξ η
    by_cases h : ξ = η
    · subst h
      simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
    · simp [Matrix.conjTranspose_apply,
        Matrix.diagonal_apply_ne _ h,
        Matrix.diagonal_apply_ne _ (Ne.symm h)]
  rw [hstar', Matrix.diagonal_mul_diagonal]
  congr 1
  funext ξ
  have h1 : starRingEnd ℂ (omegaPhase87 ω i part ξ)
      = ω ^ ((i : ℤ) * (part ξ : ℤ)) := by
    simp only [omegaPhase87, map_zpow₀, hstar]
    rw [_root_.inv_zpow, ← _root_.zpow_neg, neg_neg]
  rw [h1]
  simp only [omegaPhase87, ← zpow_add₀ hω]
  congr 1
  ring

/-- Entry of `A * diag d * B` (rectangular). -/
theorem mul_diagonal_mul_entry87 {I m n : Type*} [Fintype I]
    [DecidableEq I] (A : Matrix m I ℂ) (B : Matrix I n ℂ)
    (d : I → ℂ) (ξ : m) (η : n) :
    (A * Matrix.diagonal d * B) ξ η
      = ∑ κ : I, A ξ κ * d κ * B κ η := by
  have h1 : (A * Matrix.diagonal d * B) ξ η
      = ∑ κ : I, (A * Matrix.diagonal d) ξ κ * B κ η := rfl
  rw [h1]
  apply Finset.sum_congr rfl
  intro κ _
  have h2 : (A * Matrix.diagonal d) ξ κ
      = ∑ κ' : I, A ξ κ' * Matrix.diagonal d κ' κ := rfl
  rw [h2, Finset.sum_eq_single κ]
  · simp [Matrix.diagonal_apply_eq, mul_assoc]
  · intro κ' _ hκ'
    simp [Matrix.diagonal_apply_ne _ hκ']
  · simp

/-- **Mask equality (3.3), vanishing step.**  For `x` in the support
of `w_i` and `y` in the support of `w_j` (`i ≠ j`), the fixed-row
identities `u_x P_i = u_x`, `P_j u_y* = u_y*` (paper §2.1, stated
here in row/column form) together with (3.2) give
`∑_β ω^{(i-j)β} M_{F_β}(ζ^{x-y}) = 0`. -/
theorem phase_mask_sum_eq_zero87 {I X : Type*} [Fintype I]
    [DecidableEq I] {p : ℕ} {ω ζ : ℂ} (hω : ω ≠ 0) (hζ : ζ ≠ 0)
    (hstar : starRingEnd ℂ ω = ω⁻¹)
    (part : I → Fin p) (z : I → ℤ) (pos : X → ℤ)
    {P : Fin p → Matrix I I ℂ} {i j : Fin p}
    (h32 : P i * (Matrix.diagonal (omegaPhase87 ω i part))ᴴ
      * Matrix.diagonal (omegaPhase87 ω j part) * P j = 0)
    (x y : X)
    (hfixL : ∀ η : I, ∑ ξ : I, ζ ^ (pos x * z ξ) * P i ξ η
      = ζ ^ (pos x * z η))
    (hfixR : ∀ ξ : I, ∑ η : I, P j ξ η * ζ ^ (-(pos y * z η))
      = ζ ^ (-(pos y * z ξ))) :
    ∑ β : Fin p, ω ^ (((i : ℤ) - (j : ℤ)) * (β : ℤ))
        * maskPart87 part β z ζ (pos x - pos y) = 0 := by
  rw [← sum_phase_mask87 part z ζ ω (pos x - pos y)
    ((i : ℤ) - (j : ℤ))]
  -- Row `u_x` and column `u_y*` as matrices.
  set u : Matrix (Fin 1) I ℂ :=
    Matrix.of fun _ ξ => ζ ^ (pos x * z ξ) with hu
  set v : Matrix I (Fin 1) ℂ :=
    Matrix.of fun η _ => ζ ^ (-(pos y * z η)) with hv
  have huP : u * P i = u := by
    ext a η
    have hentry : (u * P i) a η
        = ∑ ξ : I, ζ ^ (pos x * z ξ) * P i ξ η := rfl
    rw [hentry, hfixL η]
    rfl
  have hPv : P j * v = v := by
    ext ξ a
    have hentry : (P j * v) ξ a
        = ∑ η : I, P j ξ η * ζ ^ (-(pos y * z η)) := rfl
    rw [hentry, hfixR ξ]
    rfl
  have hzero : u * ((Matrix.diagonal (omegaPhase87 ω i part))ᴴ
        * Matrix.diagonal (omegaPhase87 ω j part)) * v = 0 := by
    have h1 : u * (P i * (Matrix.diagonal (omegaPhase87 ω i part))ᴴ
          * Matrix.diagonal (omegaPhase87 ω j part) * P j) * v = 0 := by
      rw [h32]; simp
    have h2 : u * (P i * (Matrix.diagonal (omegaPhase87 ω i part))ᴴ
          * Matrix.diagonal (omegaPhase87 ω j part) * P j) * v
        = u * ((Matrix.diagonal (omegaPhase87 ω i part))ᴴ
          * Matrix.diagonal (omegaPhase87 ω j part)) * v := by
      calc u * (P i * (Matrix.diagonal (omegaPhase87 ω i part))ᴴ
              * Matrix.diagonal (omegaPhase87 ω j part) * P j) * v
          = (u * P i) * ((Matrix.diagonal (omegaPhase87 ω i part))ᴴ
              * Matrix.diagonal (omegaPhase87 ω j part))
              * (P j * v) := by simp only [Matrix.mul_assoc]
        _ = u * ((Matrix.diagonal (omegaPhase87 ω i part))ᴴ
              * Matrix.diagonal (omegaPhase87 ω j part)) * v := by
            rw [huP, hPv]
    rw [h2] at h1
    exact h1
  have hentry := congrFun (congrFun hzero 0) 0
  rw [omegaPhase_adj_mul87 hω hstar i j part,
    mul_diagonal_mul_entry87] at hentry
  simp only [Matrix.zero_apply] at hentry
  rw [← hentry]
  apply Finset.sum_congr rfl
  intro κ _
  rw [hu, hv]
  simp only [Matrix.of_apply]
  rw [show (pos x - pos y) * z κ
      = pos x * z κ + -(pos y * z κ) by ring, zpow_add₀ hζ]
  ring

/-- **Mask equality (3.3).**  From the vanishing phase-weighted mask
sum, coefficient separation over `K` (mask values in `K`, paper
(2.2); independence of `1, θ, …, θ^{p-2}`, `θ = ω^{i-j}`, paper
§3.2) gives `M_{F_0}(ζ^{x-y}) = … = M_{F_{p-1}}(ζ^{x-y})`. -/
theorem maskPart_eq87 {I X : Type*} [Fintype I] [DecidableEq I]
    {p : ℕ} (hp : p.Prime) {ω ζ : ℂ} (hω : IsPrimitiveRoot ω p)
    (hζ : ζ ≠ 0) (hstar : starRingEnd ℂ ω = ω⁻¹)
    (part : I → Fin p) (z : I → ℤ) (pos : X → ℤ)
    {P : Fin p → Matrix I I ℂ} {i j : Fin p} (hij : i ≠ j)
    (h32 : P i * (Matrix.diagonal (omegaPhase87 ω i part))ᴴ
      * Matrix.diagonal (omegaPhase87 ω j part) * P j = 0)
    (x y : X)
    (hfixL : ∀ η : I, ∑ ξ : I, ζ ^ (pos x * z ξ) * P i ξ η
      = ζ ^ (pos x * z η))
    (hfixR : ∀ ξ : I, ∑ η : I, P j ξ η * ζ ^ (-(pos y * z η))
      = ζ ^ (-(pos y * z ξ)))
    {K : Type*} [Field K] [Algebra K ℂ]
    (c : Fin p → K)
    (hc : ∀ β, maskPart87 part β z ζ (pos x - pos y)
      = algebraMap K ℂ (c β))
    (hindep : LinearIndependent K
      (fun t : Fin (p - 1) =>
        (ω ^ ((i : ℤ) - (j : ℤ))) ^ (t : ℕ)))
    (β γ : Fin p) :
    maskPart87 part β z ζ (pos x - pos y)
      = maskPart87 part γ z ζ (pos x - pos y) := by
  have hω0 : ω ≠ 0 := hω.ne_zero hp.pos.ne'
  have hθ : IsPrimitiveRoot (ω ^ ((i : ℤ) - (j : ℤ))) p := by
    apply isPrimitiveRoot_zpow_of_not_dvd87 hp hω
    intro hdvd
    obtain ⟨k, hk⟩ := hdvd
    have hilt : (i : ℤ) < p := by exact_mod_cast i.2
    have hjlt : (j : ℤ) < p := by exact_mod_cast j.2
    have hi0 : (0 : ℤ) ≤ i := by positivity
    have hj0 : (0 : ℤ) ≤ j := by positivity
    have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
    apply hij
    apply Fin.ext
    have heq : (i : ℤ) = j := by
      by_cases hk0 : k = 0
      · simp [hk0] at hk; omega
      · have hge : (p : ℤ) ≤ |(p : ℤ) * k| := by
          rw [abs_mul]
          have h1 : (1 : ℤ) ≤ |k| := by
            have hne : |k| ≠ 0 := abs_ne_zero.mpr hk0
            have hnn := abs_nonneg k
            omega
          have hpp : |(p : ℤ)| = p := abs_of_pos hp0
          nlinarith [abs_nonneg (p : ℤ)]
        have habs : |(p : ℤ) * k| < p := by
          rw [← hk, abs_lt]
          constructor <;> omega
        omega
    exact_mod_cast heq
  have hvanish := phase_mask_sum_eq_zero87 hω0 hζ hstar part z pos
    h32 x y hfixL hfixR
  have hsum : ∑ β : Fin p, algebraMap K ℂ (c β)
      * (ω ^ ((i : ℤ) - (j : ℤ))) ^ (β : ℕ) = 0 := by
    rw [← hvanish]
    apply Finset.sum_congr rfl
    intro β _
    rw [hc β, ← zpow_natCast, ← _root_.zpow_mul]
    ring
  have hceq := Paqbr82C1.galois_coeff_eq hp.two_le hθ hindep c hsum
  rw [hc β, hc γ, hceq β, hceq γ]

/-! ## §3.3 Loss of one factor of `p`: denominator recursion -/

/-- `R_d ⇒ R_{d+1}` at the level of `p^{-d}Z_{(p)}`
(paper §3.3: `p^{-d}Z_{(p)} ⊆ p^{-(d+1)}Z_{(p)}`). -/
theorem inLocal_mono87 {p d d' : ℕ} (hp : p ≠ 0) (hd : d ≤ d') {x : ℚ}
    (hx : Paqbr83C1.InLocal83C1 p d x) :
    Paqbr83C1.InLocal83C1 p d' x := by
  obtain ⟨m, b, hb, rfl⟩ := hx
  refine ⟨m * (p : ℤ) ^ (d' - d), b, hb, ?_⟩
  have hpd : (p : ℚ) ^ d' = (p : ℚ) ^ d * (p : ℚ) ^ (d' - d) := by
    rw [← pow_add, Nat.add_sub_cancel' hd]
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  rw [hpd]
  field_simp
  push_cast
  ring

/-- **Loss of one `p`-factor, arithmetic core** (paper (3.7)):
if `pσ ∈ p^{-d}Z_{(p)}` then `σ ∈ p^{-(d+1)}Z_{(p)}`.
The reduced denominator gains at most one factor of `p`. -/
theorem inLocal_loss_one87 {p d : ℕ} (hp : p ≠ 0) {σ : ℚ}
    (h : Paqbr83C1.InLocal83C1 p d ((p : ℚ) * σ)) :
    Paqbr83C1.InLocal83C1 p (d + 1) σ := by
  obtain ⟨m, b, hb, hm⟩ := h
  refine ⟨m, b, hb, ?_⟩
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  have hσ : σ = m / ((p : ℚ) ^ d * b) / p := by
    rw [← hm]; field_simp
  rw [hσ, pow_succ]
  field_simp

/-- Paper (3.4)+(3.7): if all total weights `σ_i` (`i : Fin p`) equal
a common `σ` and `∑ i, σ_i ∈ p^{-d}Z_{(p)}`, then
`σ ∈ p^{-(d+1)}Z_{(p)}`. -/
theorem inLocal_loss_of_equal_totals87 {p d : ℕ} (hp : p ≠ 0)
    {σ : Fin p → ℚ} {σ₀ : ℚ} (heq : ∀ i, σ i = σ₀)
    (hsum : Paqbr83C1.InLocal83C1 p d (∑ i, σ i)) :
    Paqbr83C1.InLocal83C1 p (d + 1) σ₀ := by
  apply inLocal_loss_one87 hp
  have hsum' : ∑ i, σ i = (p : ℚ) * σ₀ := by
    rw [Finset.sum_congr rfl (fun i _ => heq i)]
    simp [Finset.sum_const, Finset.card_univ]
  rwa [hsum'] at hsum

/-- Same-frequency entry of the Gram projection equals the total
weight (paper (2.2): `z_ξ = z_η ⇒ (P_i)_{ξη} = σ_i`), for the actual
character rows. -/
theorem gramProj_entry_same_freq87 {I X : Type*} [Fintype X]
    (z : I → ℤ) (pos : X → ℤ) (ζ : ℂ) (w : X → ℚ)
    {ξ η : I} (h : z ξ = z η) :
    Paqbr83C1.gramProj83C1 z pos ζ w ξ η = ∑ x : X, (w x : ℂ) := by
  simp [Paqbr83C1.gramProj83C1, h]

/-- Paper §3.3 Case 2: a same-frequency pair in different parts,
with Lemma 3.2 entry equality, forces all total weights `σ_i`
equal.  Here `P i = P(F, w_i)` are the actual Gram projections. -/
theorem totals_equal87 {I X : Type*} [Fintype X] {p : ℕ}
    (part : I → Fin p) (z : I → ℤ) (pos : X → ℤ) (ζ : ℂ)
    (w : Fin p → X → ℚ) {ξ η : I} (hfreq : z ξ = z η)
    (hEq : ∀ i j, Paqbr83C1.gramProj83C1 z pos ζ (w i) ξ η
      = Paqbr83C1.gramProj83C1 z pos ζ (w j) ξ η)
    (i j : Fin p) :
    (∑ x : X, w i x) = ∑ x : X, w j x := by
  have h := hEq i j
  rw [gramProj_entry_same_freq87 z pos ζ (w i) hfreq,
    gramProj_entry_same_freq87 z pos ζ (w j) hfreq] at h
  have h' : ((∑ x : X, w i x : ℚ) : ℂ)
      = ((∑ x : X, w j x : ℚ) : ℂ) := by
    push_cast
    exact h
  exact_mod_cast h'

/-- Component weights of Lemma 2.4 shape `w(C) = q^{-r}σ` inherit
the denominator bound, since `p ∤ q` (paper §3.3 end of Case 2:
"By (3.7) and `q^{-1} ∈ Z_{(p)}`, these weights belong to
`p^{-(d+1)}Z_{(p)}`"). -/
theorem Rd_of_component_div_pow87 {p d q : ℕ} (hp : p.Prime)
    (hq : ¬ p ∣ q)
    {I X : Type*} [Fintype I] [Fintype X]
    (z : I → ℤ) (pos : X → ℤ) (ζ : ℂ) (w : X → ℚ) {σ : ℚ}
    (hσ : Paqbr83C1.InLocal83C1 p (d + 1) σ)
    (hcomp : ∀ x : X, ∃ r : ℕ,
      (∑ y ∈ Paqbr83C1.rowClass83C1 z pos ζ x, w y)
        = σ / (q : ℚ) ^ r) :
    Rd87 p (d + 1) z pos ζ w := by
  intro x
  obtain ⟨r, hr⟩ := hcomp x
  exact Paqbr83C1.inLocal_of_eq_div_pow83C1 hp hq hσ hr

/-- Connected row graph + common total weight: `R_{d+1}` directly
(paper §3.3 Case 2, connected subcase). -/
theorem Rd_loss_connected87 {p d : ℕ}
    {I X : Type*} [Fintype I] [Fintype X]
    (z : I → ℤ) (pos : X → ℤ) (ζ : ℂ) (w : X → ℚ)
    (hconn : ∀ x y : X, Paqbr83C1.RowComp83C1 z pos ζ y x)
    (hσ : Paqbr83C1.InLocal83C1 p (d + 1) (∑ x : X, w x)) :
    Rd87 p (d + 1) z pos ζ w :=
  Rd_of_connected87 z pos ζ w hconn hσ

/-- **Theorem 2 denominator recursion, assembled Case-2 form.**
Given the actual Gram projections `P i = P(F, w_i)`, a same-frequency
pair in different parts (so Lemma 3.2, via `offPart_entry_eq87`,
gives entry equality, hence all totals `σ_i` equal), the bound
`∑ i, σ_i ∈ p^{-d}Z_{(p)}` (paper (3.4), from `R_d` on `F_{β₀}` via
`total_inLocal_of_Rd_sublist87`), and component weights of the form
`q^{-r}σ_i` (Lemma 2.4 saturated shape), each `w_i` satisfies
`R_{d+1}` on `F`: at most one extra factor of `p` in the
denominator at this refinement step. -/
theorem Rd_loss_one87 {p d q : ℕ} (hp : p.Prime) (hq : ¬ p ∣ q)
    {I X : Type*} [Fintype I] [Fintype X]
    (part : I → Fin p) (z : I → ℤ) (pos : X → ℤ) (ζ : ℂ)
    (w : Fin p → X → ℚ) {ξ η : I} (hfreq : z ξ = z η)
    (hEq : ∀ i j, Paqbr83C1.gramProj83C1 z pos ζ (w i) ξ η
      = Paqbr83C1.gramProj83C1 z pos ζ (w j) ξ η)
    (hsum : Paqbr83C1.InLocal83C1 p d
      (∑ i, ∑ x : X, w i x))
    (hcomp : ∀ i x, ∃ r : ℕ,
      (∑ y ∈ Paqbr83C1.rowClass83C1 z pos ζ x, w i y)
        = (∑ x' : X, w i x') / (q : ℚ) ^ r)
    (i : Fin p) :
    Rd87 p (d + 1) z pos ζ (w i) := by
  have hσ : Paqbr83C1.InLocal83C1 p (d + 1) (∑ x : X, w i x) := by
    apply inLocal_loss_of_equal_totals87 hp.ne_zero (σ₀ := ∑ x : X, w i x) _ hsum
    intro j
    exact totals_equal87 part z pos ζ w hfreq hEq j i
  exact Rd_of_component_div_pow87 hp hq z pos ζ (w i) hσ (hcomp i)

/-! ## Theorem 2, zero-projection case -/

/-- If one `P_i` is zero, Lemma 3.2 entry equality makes every
off-part entry of every `P_i` zero: each `P_i` is block diagonal
(paper §3.3: "Those blocks are zero, so every `P_i` is block
diagonal"). -/
theorem blockDiag_of_zero87 {I : Type*} {p : ℕ} (part : I → Fin p)
    {P : Fin p → Matrix I I ℂ} {i₀ : Fin p} (h0 : P i₀ = 0)
    (hEq : ∀ (ξ η : I), part ξ ≠ part η → ∀ i j, P i ξ η = P j ξ η)
    (i : Fin p) : BlockDiag87 part (P i) := by
  intro ξ η hξη
  rw [hEq ξ η hξη i i₀, h0]
  simp

/-- Compressions to a part are pairwise orthogonal in the
zero-projection case (paper §3.3: the diagonal block of (3.2) is
`ω^{(i-j)β₀} P(F_{β₀},w_i) P(F_{β₀},w_j) = 0`).  Here the
compression is `block87`, which for `P i = P(F,w_i)` is
`P(F_{β₀},w_i)` by `block_gramProj87`. -/
theorem block_mul_eq_zero87 {I : Type*} [Fintype I] [DecidableEq I]
    {p : ℕ} {ω : ℂ} (hω : ω ≠ 0) (hstar : starRingEnd ℂ ω = ω⁻¹)
    (part : I → Fin p) {P : Fin p → Matrix I I ℂ}
    (hbd : ∀ i, BlockDiag87 part (P i))
    {i j : Fin p}
    (h32 : P i * (Matrix.diagonal (omegaPhase87 ω i part))ᴴ
      * Matrix.diagonal (omegaPhase87 ω j part) * P j = 0)
    (β₀ : Fin p) :
    block87 part β₀ (P i) * block87 part β₀ (P j) = 0 := by
  ext ξ η
  have h32' : P i * ((Matrix.diagonal (omegaPhase87 ω i part))ᴴ
        * Matrix.diagonal (omegaPhase87 ω j part)) * P j = 0 := by
    rw [← h32]
    simp only [mul_assoc]
  have hentry := congrFun (congrFun h32' ξ.1) η.1
  rw [omegaPhase_adj_mul87 hω hstar i j part,
    mul_diagonal_mul_entry87] at hentry
  simp only [Matrix.zero_apply] at hentry
  have hsum : ∑ κ : I, P i ξ.1 κ
        * ω ^ (((i : ℤ) - (j : ℤ)) * (part κ : ℤ)) * P j κ η.1
      = ω ^ (((i : ℤ) - (j : ℤ)) * (β₀ : ℤ))
        * ∑ κ : {κ : I // part κ = β₀}, P i ξ.1 κ.1 * P j κ.1 η.1 := by
    calc ∑ κ : I, P i ξ.1 κ
          * ω ^ (((i : ℤ) - (j : ℤ)) * (part κ : ℤ)) * P j κ η.1
        = ∑ κ ∈ Finset.univ.filter (fun κ => part κ = β₀),
            P i ξ.1 κ * ω ^ (((i : ℤ) - (j : ℤ)) * (part κ : ℤ))
              * P j κ η.1 := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro κ _ hκ
          simp only [Finset.mem_filter, Finset.mem_univ,
            true_and] at hκ
          have h1 : P i ξ.1 κ = 0 :=
            hbd i ξ.1 κ (fun h => hκ (h.symm.trans ξ.2))
          simp [h1]
      _ = ω ^ (((i : ℤ) - (j : ℤ)) * (β₀ : ℤ))
            * ∑ κ ∈ Finset.univ.filter (fun κ => part κ = β₀),
              P i ξ.1 κ * P j κ η.1 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro κ hκ
          simp only [Finset.mem_filter, Finset.mem_univ,
            true_and] at hκ
          rw [hκ]
          ring
      _ = ω ^ (((i : ℤ) - (j : ℤ)) * (β₀ : ℤ))
            * ∑ κ : {κ : I // part κ = β₀},
              P i ξ.1 κ.1 * P j κ.1 η.1 := by
          rw [sum_subtype_part87 part β₀
            (fun κ => P i ξ.1 κ * P j κ η.1)]
  rw [hsum] at hentry
  have hω' : ω ^ (((i : ℤ) - (j : ℤ)) * (β₀ : ℤ)) ≠ 0 :=
    zpow_ne_zero _ hω
  have hzero : ∑ κ : {κ : I // part κ = β₀},
      P i ξ.1 κ.1 * P j κ.1 η.1 = 0 :=
    (mul_eq_zero.mp hentry).resolve_left hω'
  have hblockentry : (block87 part β₀ (P i)
        * block87 part β₀ (P j)) ξ η
      = ∑ κ : {κ : I // part κ = β₀}, P i ξ.1 κ.1 * P j κ.1 η.1 := by
    simp [Matrix.mul_apply, block87_apply]
  rw [hblockentry, hzero]
  simp

/-! ## Regression examples (true calls) -/

/-- Regression: loss of one factor at `p = 2`, `σ₀ = 1/2`:
`∑ i : Fin 2, (1/2 : ℚ) = 1 ∈ Z_{(2)}` gives
`1/2 ∈ 2^{-1} Z_{(2)}`. -/
example : Paqbr83C1.InLocal83C1 2 1 (1 / 2 : ℚ) := by
  apply inLocal_loss_of_equal_totals87 (p := 2) (d := 0)
    (σ := fun _ => (1 / 2 : ℚ)) (σ₀ := 1 / 2) (by norm_num)
  · intro i; rfl
  · refine ⟨1, 1, by norm_num, ?_⟩
    norm_num [Finset.sum_const, Finset.card_univ]

/-- Regression: block-diagonal restriction and off-part vanishing
for the identity projection on `Fin 2` with parts `id`. -/
example : IsProj87 (block87 (fun i : Fin 2 => i) 0 (1 : Matrix (Fin 2) (Fin 2) ℂ))
    ∧ (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
  constructor
  · apply block_isProj87
    · constructor <;> simp
    · intro ξ η hξη
      simp [Matrix.one_apply_ne hξη]
  · simp

/-- Regression: Lemma 3.2 norm-square core applied to `S = 1`. -/
example : (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
  apply offPart_eq_zero87 (fun i : Fin 2 => i)
  · constructor <;> simp
  · intro β
    apply block_isProj87
    · constructor <;> simp
    · intro ξ η hξη
      simp [Matrix.one_apply_ne hξη]
  · decide

/-!
## Residual (exact, with source)

Not proved in this module; no supply Prop packages them:

1. Lemma 3.1 disconnected case (Song–Wang §3.1): Lemma 2.2 coset
   (`F[L] = 0`), Lemma 2.3 `q`-channel splitting, Case 1 (matched
   groups inside parts) / Case 2 (`B_st` diagonal, Lemma 2.5
   saturation), induction on the `q`-exponent of `n`.  Here:
   block restriction is a projection, coordinate-projection
   commutation, `σ ∈ p^{-d}Z_{(p)}` from `R_d` on a sublist, and the
   connected case of `R_d` transfer.
2. Lemma 3.2 coefficient separation inputs: entries of `P_i` and
   mask values lie in `K = ℚ(ζ_n)` (paper (2.2)) and
   `1, θ, …, θ^{p-2}` linearly independent over `K`
   (`[K(ω):K] = p-1`, `Φ_p` irreducible over `K`, paper §3.2).
   Stated as literal hypotheses of `offPart_entry_eq87` /
   `maskPart_eq87`; the separation itself is proved via
   `Paqbr82C1.galois_coeff_eq`.  Fixed-row identities
   `u_x P_i = u_x`, `P_j u_y* = u_y*` (paper §2.1 row-span) are
   literal hypotheses of the mask lemmas.
3. Theorem 2 (§3.3) induction: common-support-coset reduction
   (§2.2), Case 1 channel induction via Lemma 2.3, Case 2
   disconnected finish via Lemma 2.5 saturation + Lemma 2.4
   component weights `q^{-r}σ`.  Here: the arithmetic loss-of-one
   recursion (3.4)+(3.7), totals equality from a same-frequency
   off-part pair, `R_{d+1}` from `q^{-r}σ` component weights, the
   connected subcase, and the zero-projection case (block
   diagonal + pairwise orthogonal compressions).  Lemma 2.1 then
   gives `R_d` for each `w_i` on `F_{β₀}` from those orthogonal
   compressions, and Lemma 3.1 (residual 1) lifts it to `F`.
-/

#print axioms block_isProj87
#print axioms offPart_eq_zero87
#print axioms offPart_entry_eq87
#print axioms maskPart_eq87
#print axioms Rd_loss_one87
#print axioms block_mul_eq_zero87

end Paqbr87B3
