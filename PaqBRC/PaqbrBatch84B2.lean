module
public import Mathlib
public import PaqBRC.PaqbrBatch83B2
public import PaqBRC.PaqbrBatch83B3
public import PaqBRC.PaqbrBatch83C3
@[expose] public section

/-!
# Batch84 B2: P5 actual chart invertibility lift to `ℂ`, common-size
# reindexing, and genuine horizontal `SpectralPair2` for every chart

Paper §4 (P5), final paragraph.  Entrance is the Batch83 B2
`block_assembly` output taken verbatim (see `main84B2`), together with
the actual chart data that B1 supplies:

* exact cyclotomic-integer blocks `A l j` over a commutative ring `R`
  (the cyclotomic integer ring), with injective complex embedding
  `φC : R →+* ℂ` and residue map `φK : R →+* K`, `CharP K s`;
  the residue blocks fed to B2 are `(A l j).map φK`, the complex
  blocks are `(A l j).map φC`;
* literal horizontal charts `Xl l`, `Yj j` in
  `H = ZMod (q^b) × ZMod (r^c)` with enumerations
  `eX l : Fin (m l) ≃ ↥(Xl l)`, `eY j : Fin (b j) ≃ ↥(Yj j)` and the
  actual entry formula `((A l j).map φC) i i' = char2 (eX l i) (eY j i')`
  (83C3 `char2`);
* actual complex cross-row Gram equality (`l ≠ l'`, independent of
  `j`) and same-tag row Gram sum `∑ j, M l j * (M l j)ᴴ = n • 1`
  (B1 complex outputs), at the rectangular chart sizes.

Proved here: chart invertibility lifts from the residue field to `ℂ`
through the exact cyclotomic map and determinant
(`Paqbr83B2.isUnit_det_complex_of_reduction`); all tags are reindexed
to the common size `mm` by the canonical `finCongr` of the B2 size
equalities (row equiv depends only on `l`, column equiv only on `j`,
so cross Gram and row Gram transport exactly); Batch83 B3
(`ordinary_pair_gram`, same-unitary via a third label, `s ≥ 3`
essential) gives both Grams `mm • 1`; hence every literal `(l, j)`
chart pair is a genuine horizontal `Paqbr83C3.SpectralPair2` with
actual sizes `(Xl l).card = mm = (Yj j).card`, `0 < mm`, `s * mm = n`.
A `chartOf` form over literal `ZMod s` tags is included for B3
composition.  `ν_s(n) = 1` is only an optional consumer
(`nu_eq_one84B2`) under an explicitly named two-primary tiling
endpoint hypothesis; it is not assumed in any entrance.

Residuals (named, not proved here): B1 must supply the entrance data
above (exact cyclotomic blocks, entry formula, complex cross/row
Gram, B2 entrance ranks/Gram independence over the residue place);
the two-primary endpoint for `ν_s(n) = 1`.  No supply Prop packages
any goal.
-/

namespace Paqbr84B2

open Finset Matrix

attribute [local instance] Classical.propDecidable


/-- Reindexing commutes with entrywise ring-hom map. -/
theorem reindex_map84B2 {R S : Type*} [CommRing R] [CommRing S] {a c mm : ℕ} (φ : R →+* S)
    (e₁ : Fin a ≃ Fin mm) (e₂ : Fin c ≃ Fin mm)
    (A : Matrix (Fin a) (Fin c) R) :
    Matrix.reindex e₁ e₂ (A.map φ) = (Matrix.reindex e₁ e₂ A).map φ := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.map_apply]

/-- Reindexing a product (middle equiv cancels). -/
theorem reindex_mul84B2 {a c a' mm : ℕ}
    (e₁ : Fin a ≃ Fin mm) (e₂ : Fin c ≃ Fin mm) (e₃ : Fin a' ≃ Fin mm)
    (A : Matrix (Fin a) (Fin c) ℂ) (B : Matrix (Fin c) (Fin a') ℂ) :
    Matrix.reindex e₁ e₂ A * Matrix.reindex e₂ e₃ B
      = Matrix.reindex e₁ e₃ (A * B) := by
  show A.submatrix e₁.symm e₂.symm * B.submatrix e₂.symm e₃.symm
      = (A * B).submatrix e₁.symm e₃.symm
  exact Matrix.submatrix_mul_equiv A B _ e₂.symm _

/-- Surjectivity of `mulVec` transports along reindexing. -/
theorem surjective_mulVec_reindex84B2 {K : Type*} [Field K] {a c mm : ℕ}
    (e₁ : Fin a ≃ Fin mm) (e₂ : Fin c ≃ Fin mm)
    {A : Matrix (Fin a) (Fin c) K} (hA : Function.Surjective (A *ᵥ ·)) :
    Function.Surjective ((Matrix.reindex e₁ e₂ A) *ᵥ ·) := by
  intro x
  obtain ⟨v, hv⟩ := hA (x ∘ e₁)
  refine ⟨v ∘ e₂.symm, ?_⟩
  funext i
  have h := congrFun hv (e₁.symm i)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
  rw [← h]
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply,
    Function.comp_apply]
  exact Equiv.sum_comp e₂.symm (fun j' => A (e₁.symm i) j' * v j')

/-- A square matrix over a field with surjective `mulVec` has unit
determinant. -/
theorem isUnit_det_of_surjective_mulVec84B2 {K : Type*} [Field K] {mm : ℕ}
    {A : Matrix (Fin mm) (Fin mm) K}
    (hA : Function.Surjective (A *ᵥ ·)) : IsUnit A.det := by
  have hcol : ∀ i : Fin mm, ∃ v : Fin mm → K, A *ᵥ v = Pi.single i 1 :=
    fun i => hA _
  choose v hv using hcol
  set C : Matrix (Fin mm) (Fin mm) K := Matrix.of fun j i => v i j with hC
  have hAC : A * C = 1 := by
    ext i i'
    have h := congrFun (hv i') i
    have h2 : (A * C) i i' = (Pi.single i' (1 : K) : Fin mm → K) i := by
      simpa [hC, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
    rw [h2]
    simp [Matrix.one_apply, Pi.single_apply]
  have hunit : IsUnit A := ⟨⟨A, C, hAC, mul_eq_one_comm.mp hAC⟩, rfl⟩
  exact (Matrix.isUnit_iff_isUnit_det A).mp hunit

/-- Gram form of a genuine horizontal spectral pair (83C3 definition):
enumerations of both shores by `Fin mm`, actual `char2` entries, both
Grams `mm • 1` give `SpectralPair2` and both cardinalities `mm`. -/
theorem spectralPair2_of_gram84B2 {q r b c mm : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    {X Y : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (eX : Fin mm ≃ ↥X) (eY : Fin mm ≃ ↥Y)
    (M : Matrix (Fin mm) (Fin mm) ℂ)
    (hentry : ∀ i i', M i i' = Paqbr83C3.char2 ((eX i : ZMod (q ^ b) × ZMod (r ^ c))) ((eY i' : ZMod (q ^ b) × ZMod (r ^ c))))
    (hgramRow : M * Mᴴ = (mm : ℂ) • 1)
    (hgramCol : Mᴴ * M = (mm : ℂ) • 1) :
    Paqbr83C3.SpectralPair2 X Y ∧ X.card = mm ∧ Y.card = mm := by
  have hcardX : X.card = mm := by
    rw [← Fintype.card_coe, ← Fintype.card_fin mm]
    exact Fintype.card_congr eX.symm
  have hcardY : Y.card = mm := by
    rw [← Fintype.card_coe, ← Fintype.card_fin mm]
    exact Fintype.card_congr eY.symm
  refine ⟨⟨by rw [hcardX, hcardY], ?_, ?_⟩, hcardX, hcardY⟩
  · -- column orthogonality from `Mᴴ * M = mm • 1`
    intro y hy z hz hyz
    set iy := eY.symm ⟨y, hy⟩ with hiy
    set iz := eY.symm ⟨z, hz⟩ with hiz
    have hne : iy ≠ iz := by
      intro h
      apply hyz
      have := congrArg (fun t : ↥Y => (t : ZMod (q ^ b) × ZMod (r ^ c)))
        (congrArg eY h)
      simpa [hiy, hiz] using this
    have h := congrFun (congrFun hgramCol iy) iz
    rw [Matrix.mul_apply] at h
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply,
      Matrix.one_apply_ne hne, smul_zero] at h
    rw [← Finset.sum_coe_sort X (fun x => star (Paqbr83C3.char2 x y)
      * Paqbr83C3.char2 x z)]
    rw [← Equiv.sum_comp eX (fun x : ↥X => star (Paqbr83C3.char2 (x : ZMod (q ^ b) × ZMod (r ^ c)) y)
      * Paqbr83C3.char2 (x : ZMod (q ^ b) × ZMod (r ^ c)) z)]
    rw [← h]
    apply Finset.sum_congr rfl
    intro i _
    rw [hentry i iy, hentry i iz]
    simp [hiy, hiz]
  · -- row orthogonality from `M * Mᴴ = mm • 1`, conjugated
    intro x hx x' hx' hxx
    set ix := eX.symm ⟨x, hx⟩ with hix
    set ix' := eX.symm ⟨x', hx'⟩ with hix'
    have hne : ix ≠ ix' := by
      intro h
      apply hxx
      have := congrArg (fun t : ↥X => (t : ZMod (q ^ b) × ZMod (r ^ c)))
        (congrArg eX h)
      simpa [hix, hix'] using this
    have h := congrFun (congrFun hgramRow ix) ix'
    rw [Matrix.mul_apply] at h
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply,
      Matrix.one_apply_ne hne, smul_zero] at h
    have hsum : (∑ y ∈ Y, star (Paqbr83C3.char2 x y)
          * Paqbr83C3.char2 x' y)
        = star (∑ y ∈ Y, Paqbr83C3.char2 x y
          * star (Paqbr83C3.char2 x' y)) := by
      rw [star_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [star_mul, star_star, mul_comm]
    rw [hsum, ← Finset.sum_coe_sort Y (fun y => Paqbr83C3.char2 x y
      * star (Paqbr83C3.char2 x' y))]
    rw [← Equiv.sum_comp eY (fun y : ↥Y => Paqbr83C3.char2 x (y : ZMod (q ^ b) × ZMod (r ^ c))
      * star (Paqbr83C3.char2 x' (y : ZMod (q ^ b) × ZMod (r ^ c))))]
    rw [star_eq_zero, ← h]
    apply Finset.sum_congr rfl
    intro i' _
    rw [hentry ix i', hentry ix' i']
    simp [hix, hix']

section

variable {s n q r b c : ℕ} [NeZero (q ^ b)] [NeZero (r ^ c)]
variable {K R : Type*} [Field K] [CharP K s] [CommRing R]
variable {ms bs : Fin s → ℕ}
variable (φC : R →+* ℂ) (φK : R →+* K)
variable (A : ∀ l j, Matrix (Fin (ms l)) (Fin (bs j)) R)
variable (B : ∀ l j, Matrix (Fin (bs j)) (Fin (ms l)) K)

/-- Complex chart block reindexed to the common size `mm` by the
canonical `finCongr` of the B2 size equalities: row equiv depends
only on the source tag `l`, column equiv only on the target tag `j`. -/
def chartBlock84B2 {mm : ℕ} (hm : ∀ l, ms l = mm) (hb : ∀ j, bs j = mm)
    (l j : Fin s) : Matrix (Fin mm) (Fin mm) ℂ :=
  Matrix.reindex (finCongr (hm l)) (finCongr (hb j)) ((A l j).map φC)

omit [CharP K s] in
/-- Actual chart invertibility lifts to `ℂ`: B2 full row rank of the
residue block gives unit determinant of the reindexed residue block;
the exact cyclotomic map and determinant lift
(`Paqbr83B2.isUnit_det_complex_of_reduction`, `φC` injective) give
unit determinant of the complex chart block. -/
theorem isUnit_det_chartBlock84B2 (hφC : Function.Injective φC)
    {mm : ℕ} (hm : ∀ l, ms l = mm) (hb : ∀ j, bs j = mm)
    (hsurj : ∀ l j, Function.Surjective (((A l j).map φK) *ᵥ ·))
    (l j : Fin s) : IsUnit (chartBlock84B2 φC A hm hb l j).det := by
  have hres : IsUnit (Matrix.reindex (finCongr (hm l)) (finCongr (hb j))
      ((A l j).map φK)).det :=
    isUnit_det_of_surjective_mulVec84B2
      (surjective_mulVec_reindex84B2 _ _ (hsurj l j))
  have h := Paqbr83B2.isUnit_det_complex_of_reduction φC φK hφC
    (Matrix.reindex (finCongr (hm l)) (finCongr (hb j)) (A l j))
    (by rw [← reindex_map84B2]; exact hres)
  rw [chartBlock84B2, reindex_map84B2]
  exact h

/-- Actual complex cross-row Gram equality transports to the
common-size chart blocks (middle column equiv depends only on `j`
and cancels). -/
theorem chartBlock_cross84B2 {mm : ℕ} (hm : ∀ l, ms l = mm)
    (hb : ∀ j, bs j = mm)
    (hcrossC : ∀ l l' j k, l ≠ l' →
      (A l j).map φC * ((A l' j).map φC)ᴴ
        = (A l k).map φC * ((A l' k).map φC)ᴴ) :
    ∀ l l' j k, l ≠ l' →
      chartBlock84B2 φC A hm hb l j * (chartBlock84B2 φC A hm hb l' j)ᴴ
        = chartBlock84B2 φC A hm hb l k
          * (chartBlock84B2 φC A hm hb l' k)ᴴ := by
  intro l l' j k hne
  simp only [chartBlock84B2, conjTranspose_reindex, reindex_mul84B2]
  rw [hcrossC l l' j k hne]

/-- Actual same-tag row Gram sum transports to the common-size chart
blocks, in the exact `((s * mm : ℕ) : ℂ) • 1` shape B3 consumes. -/
theorem chartBlock_rowGram84B2 {mm : ℕ} (hm : ∀ l, ms l = mm)
    (hb : ∀ j, bs j = mm) (hsm : s * mm = n)
    (hrowGramC : ∀ l, ∑ j, (A l j).map φC * ((A l j).map φC)ᴴ
      = (n : ℂ) • 1) :
    ∀ l, ∑ j, chartBlock84B2 φC A hm hb l j
        * (chartBlock84B2 φC A hm hb l j)ᴴ
      = ((s * mm : ℕ) : ℂ) • 1 := by
  intro l
  have hterm : ∀ j, chartBlock84B2 φC A hm hb l j
        * (chartBlock84B2 φC A hm hb l j)ᴴ
      = Matrix.reindex (finCongr (hm l)) (finCongr (hm l))
          ((A l j).map φC * ((A l j).map φC)ᴴ) := by
    intro j
    simp only [chartBlock84B2, conjTranspose_reindex, reindex_mul84B2]
  rw [Finset.sum_congr rfl (fun j _ => hterm j)]
  have hsum : (∑ j, Matrix.reindex (finCongr (hm l)) (finCongr (hm l))
        ((A l j).map φC * ((A l j).map φC)ᴴ))
      = Matrix.reindex (finCongr (hm l)) (finCongr (hm l))
          (∑ j, (A l j).map φC * ((A l j).map φC)ᴴ) := by
    ext i i'
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply]
  have hnC : ((s * mm : ℕ) : ℂ) = (n : ℂ) := by exact_mod_cast hsm
  rw [hsum, hrowGramC l, hnC]
  ext i i'
  by_cases hii : i = i' <;>
    simp [Matrix.reindex_apply, hii]

omit [CharP K s] in
/-- **Core**: from the B2 output components (common size `mm`,
`s * mm = n`, full row rank of every residue chart block) plus the
actual cyclotomic/complex chart data, every literal `(l, j)` chart
pair is a genuine horizontal `SpectralPair2` (83C3) with actual
sizes `mm`; the B3 transition blocks are all one unitary
(`s ≥ 3` essential) and both block Grams are `mm • 1`. -/
theorem spectralPair2_charts84B2 (hφC : Function.Injective φC)
    (hs3 : 3 ≤ s) {mm : ℕ} (hm : ∀ l, ms l = mm) (hb : ∀ j, bs j = mm)
    (hsm : s * mm = n)
    (hsurj : ∀ l j, Function.Surjective (((A l j).map φK) *ᵥ ·))
    (hcrossC : ∀ l l' j k, l ≠ l' →
      (A l j).map φC * ((A l' j).map φC)ᴴ
        = (A l k).map φC * ((A l' k).map φC)ᴴ)
    (hrowGramC : ∀ l, ∑ j, (A l j).map φC * ((A l j).map φC)ᴴ
      = (n : ℂ) • 1)
    (Xl : Fin s → Finset (ZMod (q ^ b) × ZMod (r ^ c)))
    (Yj : Fin s → Finset (ZMod (q ^ b) × ZMod (r ^ c)))
    (eX : ∀ l, Fin (ms l) ≃ ↥(Xl l)) (eY : ∀ j, Fin (bs j) ≃ ↥(Yj j))
    (hentry : ∀ l j i i', ((A l j).map φC) i i'
      = Paqbr83C3.char2 ((eX l i : ZMod (q ^ b) × ZMod (r ^ c)))
          ((eY j i' : ZMod (q ^ b) × ZMod (r ^ c)))) :
    (∀ l j, Paqbr83C3.SpectralPair2 (Xl l) (Yj j))
      ∧ (∀ l, (Xl l).card = mm) ∧ (∀ j, (Yj j).card = mm)
      ∧ (∀ j k l l', Paqbr83B3.Tblock (chartBlock84B2 φC A hm hb) j k l
          = Paqbr83B3.Tblock (chartBlock84B2 φC A hm hb) j k l')
      ∧ (∀ j k l, Paqbr83B3.Tblock (chartBlock84B2 φC A hm hb) j k l
            * (Paqbr83B3.Tblock (chartBlock84B2 φC A hm hb) j k l)ᴴ = 1
          ∧ (Paqbr83B3.Tblock (chartBlock84B2 φC A hm hb) j k l)ᴴ
            * Paqbr83B3.Tblock (chartBlock84B2 φC A hm hb) j k l = 1)
      ∧ (∀ l j, chartBlock84B2 φC A hm hb l j
            * (chartBlock84B2 φC A hm hb l j)ᴴ = (mm : ℂ) • 1
          ∧ (chartBlock84B2 φC A hm hb l j)ᴴ
            * chartBlock84B2 φC A hm hb l j = (mm : ℂ) • 1) := by
  have hInv : ∀ l j, IsUnit (chartBlock84B2 φC A hm hb l j).det :=
    fun l j => isUnit_det_chartBlock84B2 φC φK A hφC hm hb hsurj l j
  have hcross' := chartBlock_cross84B2 φC A hm hb hcrossC
  have hGram' := chartBlock_rowGram84B2 φC A hm hb hsm hrowGramC
  have hgram := Paqbr83B3.ordinary_pair_gram hInv hcross' hs3 hGram'
  have hspec : ∀ l j, Paqbr83C3.SpectralPair2 (Xl l) (Yj j)
      ∧ (Xl l).card = mm ∧ (Yj j).card = mm := by
    intro l j
    refine spectralPair2_of_gram84B2
      ((finCongr (hm l)).symm.trans (eX l))
      ((finCongr (hb j)).symm.trans (eY j))
      (chartBlock84B2 φC A hm hb l j) ?_ (hgram l j).1 (hgram l j).2
    intro i i'
    have h := hentry l j ((finCongr (hm l)).symm i)
      ((finCongr (hb j)).symm i')
    simpa [chartBlock84B2, Matrix.reindex_apply] using h
  obtain ⟨l₀⟩ : Nonempty (Fin s) := ⟨⟨0, by omega⟩⟩
  exact ⟨fun l j => (hspec l j).1,
    fun l => (hspec l l₀).2.1,
    fun j => (hspec l₀ j).2.2,
    Paqbr83B3.Tblock_eq hInv hcross' hs3,
    Paqbr83B3.Tblock_unitary hInv hcross' hs3,
    hgram⟩

omit [CharP K s] in
/-- **Main (Batch84 B2)**: from the Batch83 B2 `block_assembly`
output, taken verbatim with residue blocks `M l j = (A l j).map φK`,
plus the actual cyclotomic/complex chart data, every literal
`(l, j)` chart pair is a genuine horizontal `SpectralPair2` of
common actual size `mm > 0`, `s * mm = n`, with same-unitary B3
transition blocks (`s ≥ 3`).  No two-primary endpoint is assumed. -/
theorem main84B2 (hφC : Function.Injective φC) (hs3 : 3 ≤ s)
    (hblock : ∃ mm : ℕ, 0 < mm ∧ s * mm = n ∧ (∀ j, bs j = mm)
      ∧ (∀ l, ms l = mm)
      ∧ (∀ j k, ∑ l, B l j * ((A l k).map φK) = 0)
      ∧ (∀ j k (z : ∀ l, Fin (ms l) → K),
          Paqbr83B2.Qact (fun l j => (A l j).map φK) B j
            (Paqbr83B2.Qact (fun l j => (A l j).map φK) B k z) = 0)
      ∧ (∀ j (z : ∀ l, Fin (ms l) → K),
          (∃ z₀, Paqbr83B2.Qact (fun l j => (A l j).map φK) B j z₀ = z)
            ↔ ∃ y, Paqbr83B2.Nvec (fun l j => (A l j).map φK) j y = z)
      ∧ (∀ j k l l', Paqbr83B2.Qblock (fun l j => (A l j).map φK) B j l l'
          = Paqbr83B2.Qblock (fun l j => (A l j).map φK) B k l l')
      ∧ (∀ l j, Function.Surjective (((A l j).map φK) *ᵥ ·))
      ∧ (∀ l j, ∃ e₁ : Fin (ms l) ≃ Fin mm, ∃ e₂ : Fin (bs j) ≃ Fin mm,
          IsUnit (Matrix.reindex e₁ e₂ ((A l j).map φK)).det))
    (hcrossC : ∀ l l' j k, l ≠ l' →
      (A l j).map φC * ((A l' j).map φC)ᴴ
        = (A l k).map φC * ((A l' k).map φC)ᴴ)
    (hrowGramC : ∀ l, ∑ j, (A l j).map φC * ((A l j).map φC)ᴴ
      = (n : ℂ) • 1)
    (Xl : Fin s → Finset (ZMod (q ^ b) × ZMod (r ^ c)))
    (Yj : Fin s → Finset (ZMod (q ^ b) × ZMod (r ^ c)))
    (eX : ∀ l, Fin (ms l) ≃ ↥(Xl l)) (eY : ∀ j, Fin (bs j) ≃ ↥(Yj j))
    (hentry : ∀ l j i i', ((A l j).map φC) i i'
      = Paqbr83C3.char2 ((eX l i : ZMod (q ^ b) × ZMod (r ^ c)))
          ((eY j i' : ZMod (q ^ b) × ZMod (r ^ c)))) :
    ∃ mm : ℕ, ∃ hm : ∀ l, ms l = mm, ∃ hb : ∀ j, bs j = mm,
      0 < mm ∧ s * mm = n
      ∧ (∀ l j, Paqbr83C3.SpectralPair2 (Xl l) (Yj j))
      ∧ (∀ l, (Xl l).card = mm) ∧ (∀ j, (Yj j).card = mm)
      ∧ (∀ j k l l', Paqbr83B3.Tblock (chartBlock84B2 φC A hm hb) j k l
          = Paqbr83B3.Tblock (chartBlock84B2 φC A hm hb) j k l')
      ∧ (∀ j k l, Paqbr83B3.Tblock (chartBlock84B2 φC A hm hb) j k l
            * (Paqbr83B3.Tblock (chartBlock84B2 φC A hm hb) j k l)ᴴ = 1
          ∧ (Paqbr83B3.Tblock (chartBlock84B2 φC A hm hb) j k l)ᴴ
            * Paqbr83B3.Tblock (chartBlock84B2 φC A hm hb) j k l = 1) := by
  obtain ⟨mm, hpos, hsm, hb, hm, -, -, -, -, hsurj, -⟩ := hblock
  obtain ⟨hspec, hcardX, hcardY, hTeq, hTunit, -⟩ :=
    spectralPair2_charts84B2 φC φK A hφC hs3 hm hb hsm hsurj hcrossC
      hrowGramC Xl Yj eX eY hentry
  exact ⟨mm, hm, hb, hpos, hsm, hspec, hcardX, hcardY, hTeq, hTunit⟩

/-- Entrance form: B2 `block_assembly` entrance hypotheses (verbatim
shapes, residue blocks `(A l j).map φK`, adjoint reductions `B`)
wired through `main84B2`. -/
theorem entrance84B2 (hφC : Function.Injective φC) (hs3 : 3 ≤ s)
    (hs : 0 < s) (hn : 0 < n) (hsn : s ∣ n)
    (hcrossCol : ∀ j k, j ≠ k → ∀ l l',
      B l j * ((A l k).map φK) = B l' j * ((A l' k).map φK))
    (hcolGram : ∀ j, ∑ l, B l j * ((A l j).map φK)
      = (n : K) • (1 : Matrix (Fin (bs j)) (Fin (bs j)) K))
    (hcrossRow : ∀ l l', l ≠ l' → ∀ j k,
      ((A l j).map φK) * B l' j = ((A l k).map φK) * B l' k)
    (hrowSpan : ∀ l (x : Fin (ms l) → K), ∃ w : ∀ j, Fin (bs j) → K,
      x = ∑ j, ((A l j).map φK) *ᵥ w j)
    (hadjSurj : ∀ j (y : Fin (bs j) → K), ∃ z : ∀ l, Fin (ms l) → K,
      y = ∑ l, B l j *ᵥ z l)
    (hcolInj : ∀ j (y : Fin (bs j) → K),
      (∀ l, ((A l j).map φK) *ᵥ y = 0) → y = 0)
    (hsum_m : ∑ l, ms l = n) (hsum_b : ∑ j, bs j = n)
    (hcrossC : ∀ l l' j k, l ≠ l' →
      (A l j).map φC * ((A l' j).map φC)ᴴ
        = (A l k).map φC * ((A l' k).map φC)ᴴ)
    (hrowGramC : ∀ l, ∑ j, (A l j).map φC * ((A l j).map φC)ᴴ
      = (n : ℂ) • 1)
    (Xl : Fin s → Finset (ZMod (q ^ b) × ZMod (r ^ c)))
    (Yj : Fin s → Finset (ZMod (q ^ b) × ZMod (r ^ c)))
    (eX : ∀ l, Fin (ms l) ≃ ↥(Xl l)) (eY : ∀ j, Fin (bs j) ≃ ↥(Yj j))
    (hentry : ∀ l j i i', ((A l j).map φC) i i'
      = Paqbr83C3.char2 ((eX l i : ZMod (q ^ b) × ZMod (r ^ c)))
          ((eY j i' : ZMod (q ^ b) × ZMod (r ^ c)))) :
    ∃ mm : ℕ, ∃ hm : ∀ l, ms l = mm, ∃ hb : ∀ j, bs j = mm,
      0 < mm ∧ s * mm = n
      ∧ (∀ l j, Paqbr83C3.SpectralPair2 (Xl l) (Yj j))
      ∧ (∀ l, (Xl l).card = mm) ∧ (∀ j, (Yj j).card = mm)
      ∧ (∀ j k l l', Paqbr83B3.Tblock (chartBlock84B2 φC A hm hb) j k l
          = Paqbr83B3.Tblock (chartBlock84B2 φC A hm hb) j k l')
      ∧ (∀ j k l, Paqbr83B3.Tblock (chartBlock84B2 φC A hm hb) j k l
            * (Paqbr83B3.Tblock (chartBlock84B2 φC A hm hb) j k l)ᴴ = 1
          ∧ (Paqbr83B3.Tblock (chartBlock84B2 φC A hm hb) j k l)ᴴ
            * Paqbr83B3.Tblock (chartBlock84B2 φC A hm hb) j k l = 1) :=
  main84B2 φC φK A B hφC hs3
    (Paqbr83B2.block_assembly (fun l j => (A l j).map φK) B hs hn hsn
      hcrossCol hcolGram hcrossRow hrowSpan hadjSurj hcolInj hsum_m hsum_b)
    hcrossC hrowGramC Xl Yj eX eY hentry

omit [CharP K s] in
/-- `chartOf` form over literal `ZMod s` tags (83C3), for B3
composition: charts are `Paqbr83C3.chartOf X l`, `chartOf Y j`. -/
theorem spectralPair2_chartOf84B2 (hφC : Function.Injective φC)
    (hs3 : 3 ≤ s)
    (hblock : ∃ mm : ℕ, 0 < mm ∧ s * mm = n ∧ (∀ j, bs j = mm)
      ∧ (∀ l, ms l = mm)
      ∧ (∀ j k, ∑ l, B l j * ((A l k).map φK) = 0)
      ∧ (∀ j k (z : ∀ l, Fin (ms l) → K),
          Paqbr83B2.Qact (fun l j => (A l j).map φK) B j
            (Paqbr83B2.Qact (fun l j => (A l j).map φK) B k z) = 0)
      ∧ (∀ j (z : ∀ l, Fin (ms l) → K),
          (∃ z₀, Paqbr83B2.Qact (fun l j => (A l j).map φK) B j z₀ = z)
            ↔ ∃ y, Paqbr83B2.Nvec (fun l j => (A l j).map φK) j y = z)
      ∧ (∀ j k l l', Paqbr83B2.Qblock (fun l j => (A l j).map φK) B j l l'
          = Paqbr83B2.Qblock (fun l j => (A l j).map φK) B k l l')
      ∧ (∀ l j, Function.Surjective (((A l j).map φK) *ᵥ ·))
      ∧ (∀ l j, ∃ e₁ : Fin (ms l) ≃ Fin mm, ∃ e₂ : Fin (bs j) ≃ Fin mm,
          IsUnit (Matrix.reindex e₁ e₂ ((A l j).map φK)).det))
    (hcrossC : ∀ l l' j k, l ≠ l' →
      (A l j).map φC * ((A l' j).map φC)ᴴ
        = (A l k).map φC * ((A l' k).map φC)ᴴ)
    (hrowGramC : ∀ l, ∑ j, (A l j).map φC * ((A l j).map φC)ᴴ
      = (n : ℂ) • 1)
    {X Y : Finset (ZMod s × (ZMod (q ^ b) × ZMod (r ^ c)))}
    (eX : ∀ l : Fin s, Fin (ms l)
      ≃ ↥(Paqbr83C3.chartOf X (l.val : ZMod s)))
    (eY : ∀ j : Fin s, Fin (bs j)
      ≃ ↥(Paqbr83C3.chartOf Y (j.val : ZMod s)))
    (hentry : ∀ l j i i', ((A l j).map φC) i i'
      = Paqbr83C3.char2
          ((eX l i : ZMod (q ^ b) × ZMod (r ^ c)))
          ((eY j i' : ZMod (q ^ b) × ZMod (r ^ c)))) :
    ∃ mm : ℕ, 0 < mm ∧ s * mm = n
      ∧ (∀ l j : ZMod s, Paqbr83C3.SpectralPair2
          (Paqbr83C3.chartOf X l) (Paqbr83C3.chartOf Y j))
      ∧ (∀ l : ZMod s, (Paqbr83C3.chartOf X l).card = mm)
      ∧ (∀ j : ZMod s, (Paqbr83C3.chartOf Y j).card = mm) := by
  obtain ⟨mm, -, -, hpos, hsm, hspec, hcardX, hcardY, -, -⟩ :=
    main84B2 φC φK A B hφC hs3 hblock hcrossC hrowGramC
      (fun l => Paqbr83C3.chartOf X (l.val : ZMod s))
      (fun j => Paqbr83C3.chartOf Y (j.val : ZMod s)) eX eY hentry
  haveI : NeZero s := ⟨by omega⟩
  have htag : ∀ l : ZMod s, ∃ i : Fin s, (i.val : ZMod s) = l :=
    fun l => ⟨⟨l.val, ZMod.val_lt l⟩, ZMod.natCast_zmod_val l⟩
  refine ⟨mm, hpos, hsm, ?_, ?_, ?_⟩
  · intro l j
    obtain ⟨i, hi⟩ := htag l
    obtain ⟨i', hi'⟩ := htag j
    rw [← hi, ← hi']
    exact hspec i i'
  · intro l
    obtain ⟨i, hi⟩ := htag l
    rw [← hi]
    exact hcardX i
  · intro j
    obtain ⟨i, hi⟩ := htag j
    rw [← hi]
    exact hcardY i

/-- Optional consumer only: `ν_s(n) = 1` under the explicitly named
two-primary tiling endpoint hypothesis `hEndpoint` (chart spectral
pairs give `mm ∣ Hcard`).  Not assumed in any entrance above. -/
theorem nu_eq_one84B2 {mm Hcard : ℕ}
    (Xl : Fin s → Finset (ZMod (q ^ b) × ZMod (r ^ c)))
    (Yj : Fin s → Finset (ZMod (q ^ b) × ZMod (r ^ c)))
    (hps : s.Prime) (hpos : 0 < mm) (hsm : s * mm = n)
    (hEndpoint : (∀ l j, Paqbr83C3.SpectralPair2 (Xl l) (Yj j))
      → mm ∣ Hcard)
    (hspec : ∀ l j, Paqbr83C3.SpectralPair2 (Xl l) (Yj j))
    (hsH : ¬ s ∣ Hcard) :
    padicValNat s n = 1 := by
  have h := Paqbr83B3.padicValNat_eq_one_of_endpoint hps hpos
    (hEndpoint hspec) hsH
  rwa [hsm] at h

end

/-- Enumeration of a singleton chart by `Fin 1` (regression). -/
def singletonEquiv84B2 {H : Type*} [DecidableEq H] [Zero H] :
    Fin 1 ≃ ↥({0} : Finset H) where
  toFun _ := ⟨0, by simp⟩
  invFun _ := 0
  left_inv i := Subsingleton.elim _ _
  right_inv x := Subtype.ext (Finset.mem_singleton.mp x.2).symm

/-- Regression: `s = 3`, `n = 3`, all charts `{0}` in
`ZMod (2^1) × ZMod (5^1)`, cyclotomic ring `ℤ`, residue `ZMod 3`,
all blocks `1`.  Truly calls `entrance84B2` (hence B2
`block_assembly`, determinant lift, B3 same-unitary) and the optional
`nu_eq_one84B2` consumer with `Hcard = 10`. -/
theorem regression84B2 :
    ∃ mm : ℕ, mm = 1
      ∧ (∀ _l _j : Fin 3, Paqbr83C3.SpectralPair2 (q := 2) (r := 5)
          (b := 1) (c := 1) {0} {0})
      ∧ padicValNat 3 3 = 1 := by
  have hAmapK : ∀ l j : Fin 3,
      ((1 : Matrix (Fin 1) (Fin 1) ℤ).map (Int.castRingHom (ZMod 3))) = 1 := by
    intro l j
    ext i i'
    fin_cases i
    fin_cases i'
    simp
  have hAmapC : ∀ l j : Fin 3,
      ((1 : Matrix (Fin 1) (Fin 1) ℤ).map (Int.castRingHom ℂ)) = 1 := by
    intro l j
    ext i i'
    fin_cases i
    fin_cases i'
    simp
  obtain ⟨mm, hm, -, hpos, hsm, hspec, -, -, -, -⟩ := entrance84B2
    (s := 3) (n := 3) (q := 2) (r := 5) (b := 1) (c := 1)
    (K := ZMod 3) (R := ℤ) (ms := fun _ => 1) (bs := fun _ => 1)
    (Int.castRingHom ℂ) (Int.castRingHom (ZMod 3))
    (fun _ _ => 1) (fun _ _ => 1)
    Int.cast_injective (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
    (fun j k _ l l' => by simp)
    (fun j => by
      rw [Finset.sum_congr rfl (fun l _ => by rw [hAmapK l j, mul_one])]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Nat.cast_smul_eq_nsmul])
    (fun l l' _ j k => by simp)
    (fun l x => ⟨fun j => if j = 0 then x else 0, by
      rw [Fin.sum_univ_three]
      simp⟩)
    (fun j y => ⟨fun l => if l = 0 then y else 0, by
      rw [Fin.sum_univ_three]
      simp⟩)
    (fun j y h => by
      have h0 := h 0
      rwa [hAmapK 0 j, Matrix.one_mulVec] at h0)
    (by simp [Finset.sum_const, Finset.card_univ])
    (by simp [Finset.sum_const, Finset.card_univ])
    (fun l l' j k _ => by simp)
    (fun l => by
      rw [Finset.sum_congr rfl (fun j _ => by
        rw [hAmapC l j, Matrix.conjTranspose_one, mul_one])]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Nat.cast_smul_eq_nsmul])
    (fun _ => {0}) (fun _ => {0})
    (fun _ => singletonEquiv84B2) (fun _ => singletonEquiv84B2)
    (fun l j i i' => by
      rw [hAmapC l j]
      simp [Matrix.one_apply, Subsingleton.elim i i', Paqbr83C3.char2,
        singletonEquiv84B2])
  have hmm : mm = 1 := (hm 0).symm
  refine ⟨mm, hmm, hspec, ?_⟩
  exact nu_eq_one84B2 (s := 3) (n := 3) (q := 2) (r := 5) (b := 1)
    (c := 1) (mm := mm) (Hcard := 10) (fun _ => {0}) (fun _ => {0})
    (by norm_num) hpos hsm (fun _ => by rw [hmm]; exact one_dvd 10)
    hspec (by norm_num)

#check @isUnit_det_chartBlock84B2
#check @chartBlock_cross84B2
#check @chartBlock_rowGram84B2
#check @spectralPair2_charts84B2
#check @main84B2
#check @entrance84B2
#check @spectralPair2_chartOf84B2
#check @nu_eq_one84B2
#check @regression84B2

#print axioms isUnit_det_chartBlock84B2
#print axioms spectralPair2_charts84B2
#print axioms main84B2
#print axioms entrance84B2
#print axioms spectralPair2_chartOf84B2
#print axioms nu_eq_one84B2
#print axioms regression84B2


end Paqbr84B2
