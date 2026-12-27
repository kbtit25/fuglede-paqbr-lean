module
public import Mathlib
@[expose] public section

/-!
Batch83 B2: abstract finite-field rectangular block lemma (paper P5,
§4, modular rank block assembly).  Self-contained; consumes only the
actual B1 interfaces, stated here in the exact shapes B1 must supply:

* `M l j` : residue block (source chart `l`, target chart `j`),
  `B l j` : reduction of the complex adjoint block (conjugate place),
  over a field `K` of characteristic `s` (`CharP K s`), labels `Fin s`
  (all literal tags, empty charts allowed: `m l`, `b j` may be `0`).
* `hcrossCol` : for `j ≠ k`, `B l j * M l k` independent of `l`
  (cross-column Gram independence, B1 relative primitive-s law).
* `hcolGram` : `∑ l, B l j * M l j = n • 1` (own-tag column Gram).
* `hcrossRow` : for `l ≠ l'`, `M l j * B l' j` independent of `j`
  (cross-row Gram independence).
* `hrowSpan` : full row rank of the row concatenation `M_l`, in span
  form (the actual conclusion shape of Batch82 F): every source-chart
  vector is `∑ j, M l j *ᵥ w j`.
* `hadjSurj` : full row rank of the reduced adjoint `N_j*`, in
  surjectivity form: every `y` is `∑ l, B l j *ᵥ z l`.
* `hcolInj` : full column rank of the column stack `N_j`, in
  injectivity form.
* `∑ l, m l = n`, `∑ j, b j = n`, `s ∣ n`, `0 < n`, `0 < s`.

No equal `m l` / `b j` is assumed; no supply Prop packaging the goal.
Conclusions: `N_j* N_k = 0` for all `j,k`; `im Q_j = im N_j` for
`Q_j = N_j N_j*`; `Q_j Q_k = 0`; all `Q_j` identical (blockwise);
all `b j = mm`, all `m l = mm` with `0 < mm`, `s * mm = n`
(so `mm = n / s`); every `M l j` full row rank (surjective `mulVec`)
and, after the canonical `Fin` reindexing, square with unit
determinant over `K`.  A separate lift lemma gives unit determinant
over `ℂ` from a cyclotomic-integer determinant whose reduction is a
unit and whose complex embedding is injective (B1 interface).
-/

namespace Paqbr83B2

open Finset Matrix

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] {s n : ℕ} [CharP K s]
variable {m b : Fin s → ℕ}
variable (M : ∀ l j, Matrix (Fin (m l)) (Fin (b j)) K)
variable (B : ∀ l j, Matrix (Fin (b j)) (Fin (m l)) K)

/-- Column stack `N_j` applied to `y`, as a stacked vector. -/
def Nvec (j : Fin s) (y : Fin (b j) → K) : ∀ l, Fin (m l) → K :=
  fun l => M l j *ᵥ y

/-- `Q_j = N_j N_j*` applied to a stacked vector `z`. -/
def Qact (j : Fin s) (z : ∀ l, Fin (m l) → K) : ∀ l, Fin (m l) → K :=
  fun l => M l j *ᵥ (∑ l', B l' j *ᵥ z l')

/-- `(l, l')` source block of `Q_j`. -/
def Qblock (j l l' : Fin s) : Matrix (Fin (m l)) (Fin (m l')) K :=
  M l j * B l' j

omit [CharP K s] in
theorem Qact_apply_block (j : Fin s) (z : ∀ l, Fin (m l) → K) (l : Fin s) :
    Qact M B j z l = ∑ l', Qblock M B j l l' *ᵥ z l' := by
  simp [Qact, Qblock, Matrix.mulVec_sum, Matrix.mulVec_mulVec]

/-- `N_j* N_k = 0` for all `j, k` (using `s ∣ n`, `char K = s`). -/
theorem sum_BM_eq_zero (hs : 0 < s) (hsn : s ∣ n)
    (hcrossCol : ∀ j k, j ≠ k → ∀ l l', B l j * M l k = B l' j * M l' k)
    (hcolGram : ∀ j, ∑ l, B l j * M l j = (n : K) • (1 : Matrix (Fin (b j)) (Fin (b j)) K))
    (j k : Fin s) : ∑ l, B l j * M l k = 0 := by
  rcases eq_or_ne j k with rfl | hjk
  · rw [hcolGram]
    have hnK : (n : K) = 0 := (CharP.cast_eq_zero_iff K s n).mpr hsn
    rw [hnK, zero_smul]
  · obtain ⟨l₀⟩ : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
    have hconst : ∀ l : Fin s, B l j * M l k = B l₀ j * M l₀ k :=
      fun l => hcrossCol j k hjk l l₀
    rw [Finset.sum_congr rfl (fun l _ => hconst l), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul K,
      CharP.cast_eq_zero K s, zero_smul]

/-- `Q_j` annihilates `im N_k` for all `j, k`. -/
theorem Qact_Nvec_eq_zero (hs : 0 < s) (hsn : s ∣ n)
    (hcrossCol : ∀ j k, j ≠ k → ∀ l l', B l j * M l k = B l' j * M l' k)
    (hcolGram : ∀ j, ∑ l, B l j * M l j = (n : K) • (1 : Matrix (Fin (b j)) (Fin (b j)) K))
    (j k : Fin s) (y : Fin (b k) → K) : Qact M B j (Nvec M k y) = 0 := by
  funext l
  have hsum : (∑ l', B l' j *ᵥ (M l' k *ᵥ y))
      = (∑ l', B l' j * M l' k) *ᵥ y := by
    rw [Matrix.sum_mulVec]
    exact Finset.sum_congr rfl fun l' _ => Matrix.mulVec_mulVec _ _ _
  show M l j *ᵥ (∑ l', B l' j *ᵥ (M l' k *ᵥ y)) = 0
  rw [hsum, sum_BM_eq_zero M B hs hsn hcrossCol hcolGram j k]
  simp

omit [CharP K s] in
/-- `im Q_j = im N_j`, using full row rank of the reduced adjoint. -/
theorem range_Qact_eq_range_Nvec
    (hadjSurj : ∀ j (y : Fin (b j) → K), ∃ z : ∀ l, Fin (m l) → K,
      y = ∑ l, B l j *ᵥ z l)
    (j : Fin s) (z : ∀ l, Fin (m l) → K) :
    (∃ z₀, Qact M B j z₀ = z) ↔ ∃ y, Nvec M j y = z := by
  constructor
  · rintro ⟨z₀, rfl⟩
    exact ⟨∑ l', B l' j *ᵥ z₀ l', rfl⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨z₀, hz₀⟩ := hadjSurj j y
    refine ⟨z₀, ?_⟩
    funext l
    simp [Qact, Nvec, ← hz₀]

/-- `Q_j Q_k = 0` for all `j, k`. -/
theorem Qact_Qact_eq_zero (hs : 0 < s) (hsn : s ∣ n)
    (hcrossCol : ∀ j k, j ≠ k → ∀ l l', B l j * M l k = B l' j * M l' k)
    (hcolGram : ∀ j, ∑ l, B l j * M l j = (n : K) • (1 : Matrix (Fin (b j)) (Fin (b j)) K))
    (j k : Fin s) (z : ∀ l, Fin (m l) → K) :
    Qact M B j (Qact M B k z) = 0 := by
  have h : Qact M B k z = Nvec M k (∑ l', B l' k *ᵥ z l') := rfl
  rw [h]
  exact Qact_Nvec_eq_zero M B hs hsn hcrossCol hcolGram j k _

omit [CharP K s] in
/-- `Q_j - Q_k` is block diagonal over the source label `l`:
off-diagonal blocks are independent of the target label. -/
theorem Qact_sub_apply
    (hcrossRow : ∀ l l', l ≠ l' → ∀ j k, M l j * B l' j = M l k * B l' k)
    (j k : Fin s) (z : ∀ l, Fin (m l) → K) (l : Fin s) :
    Qact M B j z l - Qact M B k z l
      = (Qblock M B j l l - Qblock M B k l l) *ᵥ z l := by
  rw [Qact_apply_block, Qact_apply_block, ← Finset.sum_sub_distrib,
    Matrix.sub_mulVec]
  apply Finset.sum_eq_single l
  · intro l' _ hl'
    have hblk : Qblock M B j l l' = Qblock M B k l l' :=
      hcrossRow l l' (Ne.symm hl') j k
    rw [hblk, sub_self]
  · intro h
    exact absurd (Finset.mem_univ l) h

/-- The diagonal block of `Q_j - Q_k` at `l` annihilates the physical
projection `im M_l t` of `im Q_t`, for every `t`. -/
theorem diagBlock_annihilate (hs : 0 < s) (hsn : s ∣ n)
    (hcrossCol : ∀ j k, j ≠ k → ∀ l l', B l j * M l k = B l' j * M l' k)
    (hcolGram : ∀ j, ∑ l, B l j * M l j = (n : K) • (1 : Matrix (Fin (b j)) (Fin (b j)) K))
    (hcrossRow : ∀ l l', l ≠ l' → ∀ j k, M l j * B l' j = M l k * B l' k)
    (j k t l : Fin s) (y : Fin (b t) → K) :
    (Qblock M B j l l - Qblock M B k l l) *ᵥ (M l t *ᵥ y) = 0 := by
  have h := Qact_sub_apply M B hcrossRow j k (Nvec M t y) l
  rw [Qact_Nvec_eq_zero M B hs hsn hcrossCol hcolGram j t y,
    Qact_Nvec_eq_zero M B hs hsn hcrossCol hcolGram k t y] at h
  simpa only [Nvec, Pi.zero_apply, sub_self] using h.symm

/-- Diagonal blocks of `Q_j` are independent of `j`: the projections
`im M_l t` collectively span the source chart by full row rank of
`M_l` (Batch82 F, span form). -/
theorem Qblock_diag_eq (hs : 0 < s) (hsn : s ∣ n)
    (hcrossCol : ∀ j k, j ≠ k → ∀ l l', B l j * M l k = B l' j * M l' k)
    (hcolGram : ∀ j, ∑ l, B l j * M l j = (n : K) • (1 : Matrix (Fin (b j)) (Fin (b j)) K))
    (hcrossRow : ∀ l l', l ≠ l' → ∀ j k, M l j * B l' j = M l k * B l' k)
    (hrowSpan : ∀ l (x : Fin (m l) → K), ∃ w : ∀ j, Fin (b j) → K,
      x = ∑ j, M l j *ᵥ w j)
    (j k l : Fin s) : Qblock M B j l l = Qblock M B k l l := by
  have hD : ∀ x : Fin (m l) → K,
      (Qblock M B j l l - Qblock M B k l l) *ᵥ x = 0 := by
    intro x
    obtain ⟨w, hw⟩ := hrowSpan l x
    rw [hw, Matrix.mulVec_sum]
    exact Finset.sum_eq_zero fun t _ =>
      diagBlock_annihilate M B hs hsn hcrossCol hcolGram hcrossRow j k t l (w t)
  have hzero : Qblock M B j l l - Qblock M B k l l = 0 := by
    ext i j'
    have h := congrFun (hD (Pi.single j' 1)) i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h
  exact sub_eq_zero.mp hzero

/-- All `Q_j` are identical, block by block. -/
theorem Qblock_eq_all (hs : 0 < s) (hsn : s ∣ n)
    (hcrossCol : ∀ j k, j ≠ k → ∀ l l', B l j * M l k = B l' j * M l' k)
    (hcolGram : ∀ j, ∑ l, B l j * M l j = (n : K) • (1 : Matrix (Fin (b j)) (Fin (b j)) K))
    (hcrossRow : ∀ l l', l ≠ l' → ∀ j k, M l j * B l' j = M l k * B l' k)
    (hrowSpan : ∀ l (x : Fin (m l) → K), ∃ w : ∀ j, Fin (b j) → K,
      x = ∑ j, M l j *ᵥ w j)
    (j k l l' : Fin s) : Qblock M B j l l' = Qblock M B k l l' := by
  rcases eq_or_ne l l' with rfl | hll
  · exact Qblock_diag_eq M B hs hsn hcrossCol hcolGram hcrossRow hrowSpan j k l
  · exact hcrossRow l l' hll j k

/-- All `Q_j` act identically. -/
theorem Qact_eq_all (hs : 0 < s) (hsn : s ∣ n)
    (hcrossCol : ∀ j k, j ≠ k → ∀ l l', B l j * M l k = B l' j * M l' k)
    (hcolGram : ∀ j, ∑ l, B l j * M l j = (n : K) • (1 : Matrix (Fin (b j)) (Fin (b j)) K))
    (hcrossRow : ∀ l l', l ≠ l' → ∀ j k, M l j * B l' j = M l k * B l' k)
    (hrowSpan : ∀ l (x : Fin (m l) → K), ∃ w : ∀ j, Fin (b j) → K,
      x = ∑ j, M l j *ᵥ w j)
    (j k : Fin s) (z : ∀ l, Fin (m l) → K) :
    Qact M B j z = Qact M B k z := by
  funext l
  rw [Qact_apply_block, Qact_apply_block]
  exact Finset.sum_congr rfl fun l' _ => by
    rw [Qblock_eq_all M B hs hsn hcrossCol hcolGram hcrossRow hrowSpan j k l l']

/-- Every block `M l j` has full row rank: the physical projection of
the common `im Q` onto source chart `l` is `im M l j`, and these
projections collectively span the chart by `hrowSpan`. -/
theorem surjective_mulVec_M (hs : 0 < s) (hsn : s ∣ n)
    (hcrossCol : ∀ j k, j ≠ k → ∀ l l', B l j * M l k = B l' j * M l' k)
    (hcolGram : ∀ j, ∑ l, B l j * M l j = (n : K) • (1 : Matrix (Fin (b j)) (Fin (b j)) K))
    (hcrossRow : ∀ l l', l ≠ l' → ∀ j k, M l j * B l' j = M l k * B l' k)
    (hrowSpan : ∀ l (x : Fin (m l) → K), ∃ w : ∀ j, Fin (b j) → K,
      x = ∑ j, M l j *ᵥ w j)
    (hadjSurj : ∀ j (y : Fin (b j) → K), ∃ z : ∀ l, Fin (m l) → K,
      y = ∑ l, B l j *ᵥ z l)
    (l j : Fin s) : Function.Surjective (M l j *ᵥ ·) := by
  intro x
  obtain ⟨w, hw⟩ := hrowSpan l x
  have hterm : ∀ t : Fin s, ∃ y : Fin (b j) → K, M l t *ᵥ w t = M l j *ᵥ y := by
    intro t
    obtain ⟨z₀, hz₀⟩ := (range_Qact_eq_range_Nvec M B hadjSurj t
      (Nvec M t (w t))).mpr ⟨w t, rfl⟩
    have hz₁ : Qact M B j z₀ = Nvec M t (w t) := by
      rw [Qact_eq_all M B hs hsn hcrossCol hcolGram hcrossRow hrowSpan j t z₀]
      exact hz₀
    obtain ⟨y, hy⟩ := (range_Qact_eq_range_Nvec M B hadjSurj j
      (Nvec M t (w t))).mp ⟨z₀, hz₁⟩
    exact ⟨y, congrFun hy.symm l⟩
  choose y hy using hterm
  refine ⟨∑ t, y t, ?_⟩
  show M l j *ᵥ (∑ t, y t) = x
  rw [Matrix.mulVec_sum, hw]
  exact Finset.sum_congr rfl fun t _ => (hy t).symm

/-- Column stack `N_j` as a linear map. -/
def Nlin (j : Fin s) : (Fin (b j) → K) →ₗ[K] ∀ l, Fin (m l) → K where
  toFun := Nvec M j
  map_add' := by
    intro x y
    funext l
    simp [Nvec, Matrix.mulVec_add]
  map_smul' := by
    intro c x
    funext l
    simp [Nvec, Matrix.mulVec_smul]

omit [CharP K s] in
theorem Nlin_apply (j : Fin s) (y : Fin (b j) → K) :
    Nlin M j y = Nvec M j y := rfl

/-- All target chart sizes `b j` are equal: `im N_j = im Q_j` is
independent of `j`, and `N_j` is injective (full column rank). -/
theorem b_eq_all (hs : 0 < s) (hsn : s ∣ n)
    (hcrossCol : ∀ j k, j ≠ k → ∀ l l', B l j * M l k = B l' j * M l' k)
    (hcolGram : ∀ j, ∑ l, B l j * M l j = (n : K) • (1 : Matrix (Fin (b j)) (Fin (b j)) K))
    (hcrossRow : ∀ l l', l ≠ l' → ∀ j k, M l j * B l' j = M l k * B l' k)
    (hrowSpan : ∀ l (x : Fin (m l) → K), ∃ w : ∀ j, Fin (b j) → K,
      x = ∑ j, M l j *ᵥ w j)
    (hadjSurj : ∀ j (y : Fin (b j) → K), ∃ z : ∀ l, Fin (m l) → K,
      y = ∑ l, B l j *ᵥ z l)
    (hcolInj : ∀ j (y : Fin (b j) → K), (∀ l, M l j *ᵥ y = 0) → y = 0)
    (j k : Fin s) : b j = b k := by
  have hinj : ∀ t : Fin s, Function.Injective (Nlin M t) := by
    intro t y₁ y₂ h
    have hsub : Nlin M t (y₁ - y₂) = 0 := by rw [map_sub, h, sub_self]
    have hcomp : ∀ l, M l t *ᵥ (y₁ - y₂) = 0 := by
      intro l
      have := congrFun hsub l
      simpa [Nlin_apply, Nvec] using this
    exact sub_eq_zero.mp (hcolInj t _ hcomp)
  have hrange : LinearMap.range (Nlin M j) = LinearMap.range (Nlin M k) := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨z₀, hz₀⟩ := (range_Qact_eq_range_Nvec M B hadjSurj j
        (Nvec M j y)).mpr ⟨y, rfl⟩
      have hz₁ : Qact M B k z₀ = Nvec M j y := by
        rw [Qact_eq_all M B hs hsn hcrossCol hcolGram hcrossRow hrowSpan k j z₀]
        exact hz₀
      obtain ⟨y', hy'⟩ := (range_Qact_eq_range_Nvec M B hadjSurj k
        (Nvec M j y)).mp ⟨z₀, hz₁⟩
      exact ⟨y', by rw [Nlin_apply, Nlin_apply, hy']⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨z₀, hz₀⟩ := (range_Qact_eq_range_Nvec M B hadjSurj k
        (Nvec M k y)).mpr ⟨y, rfl⟩
      have hz₁ : Qact M B j z₀ = Nvec M k y := by
        rw [Qact_eq_all M B hs hsn hcrossCol hcolGram hcrossRow hrowSpan j k z₀]
        exact hz₀
      obtain ⟨y', hy'⟩ := (range_Qact_eq_range_Nvec M B hadjSurj j
        (Nvec M k y)).mp ⟨z₀, hz₁⟩
      exact ⟨y', by rw [Nlin_apply, Nlin_apply, hy']⟩
  have hfin := congrArg (fun S : Submodule K (∀ l, Fin (m l) → K) => Module.finrank K S) hrange
  rw [LinearMap.finrank_range_of_inj (f := Nlin M j) (hf := hinj j),
    LinearMap.finrank_range_of_inj (f := Nlin M k) (hf := hinj k)] at hfin
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hfin
  exact hfin

/-- `m l ≤ b j` for all `l, j`, from full row rank of `M l j`. -/
theorem m_le_b (hs : 0 < s) (hsn : s ∣ n)
    (hcrossCol : ∀ j k, j ≠ k → ∀ l l', B l j * M l k = B l' j * M l' k)
    (hcolGram : ∀ j, ∑ l, B l j * M l j = (n : K) • (1 : Matrix (Fin (b j)) (Fin (b j)) K))
    (hcrossRow : ∀ l l', l ≠ l' → ∀ j k, M l j * B l' j = M l k * B l' k)
    (hrowSpan : ∀ l (x : Fin (m l) → K), ∃ w : ∀ j, Fin (b j) → K,
      x = ∑ j, M l j *ᵥ w j)
    (hadjSurj : ∀ j (y : Fin (b j) → K), ∃ z : ∀ l, Fin (m l) → K,
      y = ∑ l, B l j *ᵥ z l)
    (l j : Fin s) : m l ≤ b j := by
  have hsurj := surjective_mulVec_M M B hs hsn hcrossCol hcolGram hcrossRow
    hrowSpan hadjSurj l j
  have hle : Module.finrank K (Fin (m l) → K)
      ≤ Module.finrank K (Fin (b j) → K) :=
    LinearMap.finrank_le_finrank_of_surjective
      (f := Matrix.mulVecLin (M l j)) (fun x => by
        obtain ⟨y, hy⟩ := hsurj x
        exact ⟨y, hy⟩)
  simpa [Module.finrank_fintype_fun_eq_card] using hle

omit [CharP K s] in
/-- A surjective rectangular block with both sizes equal to `mm` is
square invertible after reindexing: unit determinant over `K`. -/
theorem isUnit_det_reindex_of_surjective {a c mm : ℕ} (ha : a = mm) (hc : c = mm)
    {A : Matrix (Fin a) (Fin c) K} (hA : Function.Surjective (A *ᵥ ·)) :
    ∃ e₁ : Fin a ≃ Fin mm, ∃ e₂ : Fin c ≃ Fin mm,
      IsUnit (Matrix.reindex e₁ e₂ A).det := by
  have hcol : ∀ i : Fin a, ∃ v : Fin c → K, A *ᵥ v = Pi.single i 1 :=
    fun i => hA _
  choose v hv using hcol
  set C : Matrix (Fin c) (Fin a) K := Matrix.of fun j i => v i j with hC
  have hAC : A * C = 1 := by
    ext i i'
    have h := congrFun (hv i') i
    have h2 : (A * C) i i' = (Pi.single i' (1 : K) : Fin a → K) i := by
      simpa [hC, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
    rw [h2]
    simp [Matrix.one_apply, Pi.single_apply]
  subst ha
  subst hc
  refine ⟨Equiv.refl _, Equiv.refl _, ?_⟩
  have hunit : IsUnit A := ⟨⟨A, C, hAC, mul_eq_one_comm.mp hAC⟩, rfl⟩
  simpa using (Matrix.isUnit_iff_isUnit_det A).mp hunit

omit [CharP K s] in
/-- Complex lift of invertibility: if a square matrix over a
commutative ring `R` (the cyclotomic integer ring in B1) has unit
determinant after reduction `φK` to `K`, and the complex embedding
`φC` is injective, then its complex determinant is a unit. -/
theorem isUnit_det_complex_of_reduction {R : Type*} [CommRing R]
    (φC : R →+* ℂ) (φK : R →+* K) (hφC : Function.Injective φC)
    {mm : ℕ} (A : Matrix (Fin mm) (Fin mm) R)
    (h : IsUnit (A.map φK).det) : IsUnit (A.map φC).det := by
  have hK : (A.map φK).det = φK A.det := (RingHom.map_det φK A).symm
  have hC : (A.map φC).det = φC A.det := (RingHom.map_det φC A).symm
  rw [hK] at h
  rw [hC]
  have hdet : A.det ≠ 0 := by
    intro hd
    rw [hd, map_zero] at h
    exact not_isUnit_zero h
  exact isUnit_iff_ne_zero.mpr (fun h0 => hdet (hφC (by rw [h0, map_zero])))

/-- **Batch83 B2 main block lemma** (paper P5 modular assembly).
From the actual B1 interfaces (see module doc): `N_j* N_k = 0` for
all `j, k`; `Q_j Q_k = 0`; `im Q_j = im N_j`; all `Q_j` identical
blockwise; all `b j = mm` and all `m l = mm` for a positive
`mm` with `s * mm = n` (i.e. `mm = n / s`); every `M l j` has full
row rank and is square invertible over the residue field `K` after
reindexing (unit determinant).  Zero-size charts are allowed a
priori and ruled out a posteriori by `0 < mm`. -/
theorem block_assembly (hs : 0 < s) (hn : 0 < n) (hsn : s ∣ n)
    (hcrossCol : ∀ j k, j ≠ k → ∀ l l', B l j * M l k = B l' j * M l' k)
    (hcolGram : ∀ j, ∑ l, B l j * M l j = (n : K) • (1 : Matrix (Fin (b j)) (Fin (b j)) K))
    (hcrossRow : ∀ l l', l ≠ l' → ∀ j k, M l j * B l' j = M l k * B l' k)
    (hrowSpan : ∀ l (x : Fin (m l) → K), ∃ w : ∀ j, Fin (b j) → K,
      x = ∑ j, M l j *ᵥ w j)
    (hadjSurj : ∀ j (y : Fin (b j) → K), ∃ z : ∀ l, Fin (m l) → K,
      y = ∑ l, B l j *ᵥ z l)
    (hcolInj : ∀ j (y : Fin (b j) → K), (∀ l, M l j *ᵥ y = 0) → y = 0)
    (hsum_m : ∑ l, m l = n) (hsum_b : ∑ j, b j = n) :
    ∃ mm : ℕ, 0 < mm ∧ s * mm = n ∧ (∀ j, b j = mm) ∧ (∀ l, m l = mm)
      ∧ (∀ j k, ∑ l, B l j * M l k = 0)
      ∧ (∀ j k (z : ∀ l, Fin (m l) → K), Qact M B j (Qact M B k z) = 0)
      ∧ (∀ j (z : ∀ l, Fin (m l) → K),
          (∃ z₀, Qact M B j z₀ = z) ↔ ∃ y, Nvec M j y = z)
      ∧ (∀ j k l l', Qblock M B j l l' = Qblock M B k l l')
      ∧ (∀ l j, Function.Surjective (M l j *ᵥ ·))
      ∧ (∀ l j, ∃ e₁ : Fin (m l) ≃ Fin mm, ∃ e₂ : Fin (b j) ≃ Fin mm,
          IsUnit (Matrix.reindex e₁ e₂ (M l j)).det) := by
  obtain ⟨j₀⟩ : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  set mm := b j₀ with hmm
  have hb : ∀ j, b j = mm := fun j =>
    b_eq_all M B hs hsn hcrossCol hcolGram hcrossRow hrowSpan hadjSurj
      hcolInj j j₀
  have hsm : s * mm = n := by
    have h := hsum_b
    rw [Finset.sum_congr rfl (fun j _ => hb j), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
    exact h
  have hpos : 0 < mm := by
    rcases Nat.eq_zero_or_pos mm with h0 | h0
    · rw [h0, mul_zero] at hsm
      omega
    · exact h0
  have hmle : ∀ l, m l ≤ mm := fun l =>
    m_le_b M B hs hsn hcrossCol hcolGram hcrossRow hrowSpan hadjSurj l j₀
  have hm : ∀ l, m l = mm := by
    have hdiff : ∑ l, (mm - m l) = 0 := by
      rw [Finset.sum_tsub_distrib Finset.univ (fun l _ => hmle l),
        Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, hsm, hsum_m,
        Nat.sub_self]
    intro l
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun l _ => Nat.zero_le (mm - m l))).mp hdiff l (Finset.mem_univ l)
    have := hmle l
    omega
  have hsurj : ∀ l j, Function.Surjective (M l j *ᵥ ·) := fun l j =>
    surjective_mulVec_M M B hs hsn hcrossCol hcolGram hcrossRow hrowSpan
      hadjSurj l j
  refine ⟨mm, hpos, hsm, hb, hm,
    fun j k => sum_BM_eq_zero M B hs hsn hcrossCol hcolGram j k,
    fun j k z => Qact_Qact_eq_zero M B hs hsn hcrossCol hcolGram j k z,
    fun j z => range_Qact_eq_range_Nvec M B hadjSurj j z,
    fun j k l l' => Qblock_eq_all M B hs hsn hcrossCol hcolGram hcrossRow
      hrowSpan j k l l',
    hsurj,
    fun l j => isUnit_det_reindex_of_surjective (hm l) (hb j) (hsurj l j)⟩

/-- Regression: `s = 2`, `K = ZMod 2`, `n = 2`, all charts size `1`,
all blocks `1`.  Truly calls `block_assembly`; the common size must
come out `mm = 1`. -/
theorem regression_block_assembly :
    ∃ mm : ℕ, mm = 1 ∧ (∀ _j : Fin 2, (1 : ℕ) = mm)
      ∧ (∀ _l : Fin 2, (1 : ℕ) = mm) := by
  obtain ⟨mm, _hpos, hsm, hb, hm, -⟩ := block_assembly
    (K := ZMod 2) (s := 2) (n := 2) (m := fun _ => 1) (b := fun _ => 1)
    (M := fun _ _ => 1) (B := fun _ _ => 1)
    (by norm_num) (by norm_num) (by norm_num)
    (fun j k _ l l' => by simp)
    (fun j => by
      rw [Fin.sum_univ_two]
      decide)
    (fun l l' _ j k => by simp)
    (fun l x => ⟨fun j => if j = 0 then x else 0, by
      rw [Fin.sum_univ_two]
      simp⟩)
    (fun j y => ⟨fun l => if l = 0 then y else 0, by
      rw [Fin.sum_univ_two]
      simp⟩)
    (fun j y h => by
      have h0 := h 0
      simpa using h0)
    (by simp [Finset.sum_const, Finset.card_univ])
    (by simp [Finset.sum_const, Finset.card_univ])
  exact ⟨mm, by omega, hb, hm⟩

/-- Regression for the complex lift: identity over `ℤ`, reduced mod 2. -/
theorem regression_complex_lift :
    IsUnit ((1 : Matrix (Fin 1) (Fin 1) ℤ).map (Int.castRingHom ℂ)).det :=
  isUnit_det_complex_of_reduction (K := ZMod 2) (Int.castRingHom ℂ)
    (Int.castRingHom (ZMod 2)) Int.cast_injective 1 (by simp)

#print axioms block_assembly
#print axioms isUnit_det_complex_of_reduction
#print axioms regression_block_assembly
#print axioms regression_complex_lift

end Paqbr83B2
