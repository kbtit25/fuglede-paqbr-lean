module

public import Mathlib
public import PaqBRC.PaqbrBatch87B1
public import PaqBRC.PaqbrBatch87B2
public import PaqBRC.PaqbrBatch87B3

@[expose] public section

/-!
# Batch 88, line B3: Song–Wang Lemma 3.1 disconnected / repeated-index
split, Theorem 2 induction, integer-locality output

Source: Song–Wang, *Fuglede's conjecture holds on `Z_{p^a q^b}`*,
arXiv:2611.38476v1, §3.1 (Lemma 3.1, block-diagonal projections and
the disconnected case), §2.4 (2.7) (repeated frequencies and
saturation), §3.3 (Theorem 2, loss of at most one factor of `p` per
refinement level).  This module consumes, and does not reprove:

* Batch87 B1: the actual weighted projection `P(F,w)`
  (`Paqbr87B1.weightProj`, (2.1)–(2.2)), fixed support rows,
  kernel characterization, repeated-frequency saturation
  `c_z σ ≤ 1` with equality iff the indicator row is fixed (2.7),
  common-denominator clearing of the entries, and `R_d` component
  weights giving `σ ∈ p^{-d}Z_{(p)}`;
* Batch87 B3: block-diagonal restriction, the loss-of-one-`p`-factor
  recursion (3.4)+(3.7), totals equality from a same-frequency pair,
  and `R_{d+1}` from component weights `q^{-r}σ`;
* Batch87 B2: the Lemma 2.3 channel weight identity
  `w_s(C') = q·w(C)` and its `R_d` transfer.

No arbitrary full-row-rank hypothesis is imposed anywhere; the only
projection hypothesis is the paper's own `P = P* = P²` on the actual
weighted projection.  No supply `Prop` packages any unproved input:
every hypothesis below is a literal equation, inequality, or
membership statement from the paper.

What is proved here:

1. **Disconnected split (Lemma 3.1, disconnected reduction).**  If
   `s` is a union of row-graph components, the restricted weights
   `w|_s`, `w|_{sᶜ}` give orthogonal projections `P(F,w|_s)`,
   `P(F,w|_{sᶜ})` with zero cross product, `P(F,w)` their sum,
   `R_d` for `w` iff `R_d` for both pieces, and — when the support
   meets both sides — both support cardinalities strictly smaller.
   Hence the row graph on `supp w` is either connected or splits
   into strictly smaller pieces: the termination step of the
   Lemma 3.1 induction on `|supp w|`.
2. **Repeated index.**  A frequency occurring in two different parts
   of a block-diagonal projection forces `σ = 0` (hence `w = 0` for
   nonnegative weights): with `σ > 0` the part is constant on each
   frequency fiber.  Multiplicity `c ≥ 2` forces `σ ≤ 1/2`.
   In the saturated case `c_z σ = 1` the fiber `I_z` is a genuine
   block: all entries between `I_z` and its complement vanish, both
   sublists carry orthogonal projections with the same total weight
   `σ = 1/c_z`, saturation persists on `I_z`, and both sublists are
   strictly shorter when both are nonempty — the repeated-index
   split and its termination.
3. **Integer-locality output.**  Saturated `σ = 1/c` lies in
   `Z_{(p)}` iff `p ∤ c`; if `p ∣ c` it does not, so the one-`p`
   loss of Theorem 2 is sharp at the total-weight level.  If
   `p ∤ c`, component weights `q^{-r}σ` (`p ∤ q`) satisfy `R_0`
   with no loss at all.  A common denominator `D` of the weights
   satisfies `c ∣ D` in integers in the saturated case.
4. **Theorem 2 induction.**  Iterating the B3 loss-of-one recursion
   over `T` refinement levels: if at each level the `p` totals are
   all equal to the next level's total `σ_{t+1}` and their sum lies
   in `p^{-(d+t)}Z_{(p)}` (paper (3.4) at level `t`), then
   `σ_T ∈ p^{-(d+T)}Z_{(p)}`, and component weights `q^{-r}σ_T`
   give `R_{d+T}`.  The channel form transfers this across a
   Lemma 2.3 `q`-channel with no further loss.

Residual (exact, stated again at the end): Lemma 2.2 (least coset),
Lemma 2.4's induction producing component weights `q^{-r}σ`,
Lemma 2.5's cyclotomic fixed-row argument, the matched-group
Case 1 of Lemma 3.1/Theorem 2, and the common-support-coset
reduction of §2.2.  `hTwoPrimary'` is not claimed.
-/

namespace Paqbr88B3

open Finset Matrix

attribute [local instance] Classical.propDecidable

/-! ## Bridges between the Batch87 formulations -/

/-- The two Batch87 projection notions coincide (same two equations;
B1 carries a `DecidableEq` instance argument, B3 does not). -/
theorem isOrthProj_iff_isProj87 {I : Type*} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℂ) :
    Paqbr87B1.IsOrthProj P ↔ Paqbr87B3.IsProj87 P :=
  Iff.rfl

/-- B1's row-graph component relation is Batch83 C1's (via B1's
adjacency identification `rowAdj87_iff`). -/
theorem rowComp87_iff {I X : Type*} [Fintype I] {ζ : ℂ} (hζ : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (pos : X → ℤ) (x y : X) :
    Paqbr87B1.RowComp87 ζ z pos x y
      ↔ Paqbr83C1.RowComp83C1 z pos ζ x y := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hadj ih =>
      exact Relation.ReflTransGen.tail ih
        ((Paqbr87B1.rowAdj87_iff hζ hstar z pos _ _).mp hadj)
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hadj ih =>
      exact Relation.ReflTransGen.tail ih
        ((Paqbr87B1.rowAdj87_iff hζ hstar z pos _ _).mpr hadj)

/-- B1's `SatisfiesRd87` and B3's `Rd87` are the same condition
(component weights in `p^{-d}Z_{(p)}`, paper (2.4)). -/
theorem satisfiesRd87_iff_Rd87 {I X : Type*} [Fintype I] [Fintype X]
    (p d : ℕ) (ζ : ℂ) (z : I → ℤ) (pos : X → ℤ) (w : X → ℚ) :
    Paqbr87B1.SatisfiesRd87 p d ζ z pos w
      ↔ Paqbr87B3.Rd87 p d z pos ζ w :=
  Iff.rfl

/-- Row-times-matrix distributes over matrix addition. -/
theorem rowMul_add_matrix {I : Type*} [Fintype I] (v : I → ℂ)
    (P Q : Matrix I I ℂ) :
    Paqbr87B1.rowMul v (P + Q)
      = Paqbr87B1.rowMul v P + Paqbr87B1.rowMul v Q := by
  funext η
  simp [Paqbr87B1.rowMul, Matrix.add_apply, mul_add,
    Finset.sum_add_distrib]

/-- Matrices are determined by their row action (basis rows). -/
theorem matrix_eq_of_rowMul_eq {I : Type*} [Fintype I] [DecidableEq I]
    {P Q : Matrix I I ℂ}
    (h : ∀ v : I → ℂ, Paqbr87B1.rowMul v P = Paqbr87B1.rowMul v Q) :
    P = Q := by
  ext ξ η
  have hξ := congrFun (h (Pi.single ξ 1)) η
  simp only [Paqbr87B1.rowMul] at hξ
  rw [Finset.sum_eq_single ξ] at hξ
  · rw [Finset.sum_eq_single ξ] at hξ
    · simpa using hξ
    · intro κ _ hκ
      simp [hκ]
    · simp
  · intro κ _ hκ
    simp [hκ]
  · simp

/-! ## Restricted weights and component-closed sets -/

/-- Weight restricted to a finset of points: `w|_s`. -/
noncomputable def restrictW {X : Type*} (s : Finset X) (w : X → ℚ) : X → ℚ :=
  fun x => if x ∈ s then w x else 0

theorem restrictW_apply_mem {X : Type*} {s : Finset X} {w : X → ℚ}
    {x : X} (hx : x ∈ s) : restrictW s w x = w x := by simp [restrictW, hx]

theorem restrictW_apply_not_mem {X : Type*} {s : Finset X} {w : X → ℚ}
    {x : X} (hx : x ∉ s) : restrictW s w x = 0 := by simp [restrictW, hx]

theorem restrictW_nonneg {X : Type*} (s : Finset X) {w : X → ℚ}
    (hw : ∀ x, 0 ≤ w x) : ∀ x, 0 ≤ restrictW s w x := by
  intro x
  by_cases hx : x ∈ s
  · rw [restrictW_apply_mem hx]; exact hw x
  · rw [restrictW_apply_not_mem hx]

/-- `w = w|_s + w|_{sᶜ}`. -/
theorem restrictW_add_compl {X : Type*} [Fintype X] [DecidableEq X]
    (s : Finset X) (w : X → ℚ) :
    restrictW s w + restrictW sᶜ w = w := by
  funext x
  by_cases hx : x ∈ s
  · rw [Pi.add_apply, restrictW_apply_mem hx,
      restrictW_apply_not_mem (by simp [hx]), add_zero]
  · rw [Pi.add_apply, restrictW_apply_not_mem hx,
      restrictW_apply_mem (by simp [hx]), zero_add]

/-- Total weight splits over a finset and its complement. -/
theorem totalWeight_restrictW_add_compl {X : Type*} [Fintype X]
    [DecidableEq X] (s : Finset X) (w : X → ℚ) :
    Paqbr87B1.totalWeight (restrictW s w)
        + Paqbr87B1.totalWeight (restrictW sᶜ w)
      = Paqbr87B1.totalWeight w := by
  unfold Paqbr87B1.totalWeight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have h := congrFun (restrictW_add_compl s w) x
  simpa [Pi.add_apply] using h

/-- `s` is a union of row-graph components: no component meets both
`s` and its complement (paper §3.1 disconnected case). -/
def CompClosed88 {I X : Type*} [Fintype I] (z : I → ℤ) (pos : X → ℤ)
    (ζ : ℂ) (s : Finset X) : Prop :=
  ∀ x ∈ s, ∀ y : X, Paqbr83C1.RowComp83C1 z pos ζ y x → y ∈ s

/-- A row-graph component class is component-closed. -/
theorem compClosed_rowClass {I X : Type*} [Fintype I] [Fintype X]
    {ζ : ℂ} (z : I → ℤ) (pos : X → ℤ) (x₀ : X) :
    CompClosed88 z pos ζ (Paqbr83C1.rowClass83C1 z pos ζ x₀) := by
  intro x hx y hyx
  rw [Paqbr83C1.mem_rowClass83C1] at hx ⊢
  exact Relation.ReflTransGen.trans hyx hx

/-- Cross rows between a component-closed set and its complement
are orthogonal: a nonzero inner product would be a row-graph edge
crossing the cut. -/
theorem rowInner_eq_zero_cross {I X : Type*} [Fintype I] {ζ : ℂ}
    (hζ : ζ ≠ 0) (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (pos : X → ℤ)
    {s : Finset X} (hs : CompClosed88 z pos ζ s)
    {x y : X} (hx : x ∈ s) (hy : y ∉ s) :
    Paqbr87B1.rowInner (Paqbr87B1.charRow ζ z (pos x))
        (Paqbr87B1.charRow ζ z (pos y)) = 0 := by
  have hxy : x ≠ y := fun h => hy (h ▸ hx)
  by_contra hne
  have hadj : Paqbr87B1.RowAdj87 ζ z pos x y := ⟨hxy, hne⟩
  have hcomp : Paqbr83C1.RowComp83C1 z pos ζ y x := by
    apply Paqbr83C1.rowComp_symm83C1 z pos hζ hstar
    exact (rowComp87_iff hζ hstar z pos x y).mp
      (Relation.ReflTransGen.single hadj)
  exact hy (hs x hx y hcomp)

/-- A support row inside `s` is annihilated by the complementary
piece `P(F, w|_{sᶜ})` (kernel characterization, B1). -/
theorem charRow_rowMul_restrict_compl_eq_zero {I X : Type*}
    [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] {ζ : ℂ}
    (hζ : ζ ≠ 0) (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (pos : X → ℤ)
    {w : X → ℚ} (hw : ∀ x, 0 ≤ w x) {s : Finset X}
    (hs : CompClosed88 z pos ζ s) {x : X} (hx : x ∈ s) :
    Paqbr87B1.rowMul (Paqbr87B1.charRow ζ z (pos x))
        (Paqbr87B1.weightProj ζ z pos (restrictW sᶜ w)) = 0 := by
  rw [Paqbr87B1.rowMul_weightProj_eq_zero_iff ζ z pos
    (restrictW_nonneg sᶜ hw)]
  intro y hy
  have hy' : y ∉ s := by
    by_contra hys
    exact hy (restrictW_apply_not_mem (by simp [hys]))
  exact rowInner_eq_zero_cross hζ hstar z pos hs hx hy'

/-- A support row inside `s` is fixed by its own piece
`P(F, w|_s)`: it is fixed by `P(F,w)` (B1) and annihilated by the
complementary piece. -/
theorem charRow_fixed_restrict {I X : Type*} [Fintype I]
    [DecidableEq I] [Fintype X] [DecidableEq X] {ζ : ℂ}
    (hζ : ζ ≠ 0) (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (pos : X → ℤ)
    {w : X → ℚ} (hw : ∀ x, 0 ≤ w x)
    (hP : Paqbr87B1.IsOrthProj (Paqbr87B1.weightProj ζ z pos w))
    {s : Finset X} (hs : CompClosed88 z pos ζ s)
    {x : X} (hx : x ∈ s) (hwx : w x ≠ 0) :
    Paqbr87B1.rowMul (Paqbr87B1.charRow ζ z (pos x))
        (Paqbr87B1.weightProj ζ z pos (restrictW s w))
      = Paqbr87B1.charRow ζ z (pos x) := by
  have hsplit : Paqbr87B1.weightProj ζ z pos w
      = Paqbr87B1.weightProj ζ z pos (restrictW s w)
        + Paqbr87B1.weightProj ζ z pos (restrictW sᶜ w) := by
    rw [← Paqbr87B1.weightProj_add hζ hstar, restrictW_add_compl]
  have hfix := Paqbr87B1.charRow_fixed_of_mem_supp ζ z pos hw hP hwx
  rw [hsplit, rowMul_add_matrix,
    charRow_rowMul_restrict_compl_eq_zero hζ hstar z pos hw hs hx,
    add_zero] at hfix
  exact hfix


/-- The complement of a component-closed set is component-closed
(adjacency is symmetric for a unit root). -/
theorem compClosed_compl {I X : Type*} [Fintype I] [Fintype X]
    [DecidableEq X] {ζ : ℂ} (hζ : ζ ≠ 0) (hstar : star ζ = ζ⁻¹)
    (z : I → ℤ) (pos : X → ℤ) {s : Finset X}
    (hs : CompClosed88 z pos ζ s) :
    CompClosed88 z pos ζ sᶜ := by
  intro x hx y hyx
  simp only [Finset.mem_compl] at hx ⊢
  intro hys
  exact hx (hs y hys x
    (Paqbr83C1.rowComp_symm83C1 z pos hζ hstar hyx))

/-- A support row outside `s` is annihilated by `P(F, w|_s)`. -/
theorem charRow_rowMul_restrict_eq_zero_of_not_mem {I X : Type*}
    [Fintype I] [DecidableEq I] [Fintype X] {ζ : ℂ}
    (hζ : ζ ≠ 0) (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (pos : X → ℤ)
    {w : X → ℚ} (hw : ∀ x, 0 ≤ w x) {s : Finset X}
    (hs : CompClosed88 z pos ζ s) {x : X} (hx : x ∉ s) :
    Paqbr87B1.rowMul (Paqbr87B1.charRow ζ z (pos x))
        (Paqbr87B1.weightProj ζ z pos (restrictW s w)) = 0 := by
  rw [Paqbr87B1.rowMul_weightProj_eq_zero_iff ζ z pos
    (restrictW_nonneg s hw)]
  intro y hy
  have hy' : y ∈ s := by
    by_contra hys
    exact hy (restrictW_apply_not_mem hys)
  have h0 := rowInner_eq_zero_cross hζ hstar z pos hs hy' hx
  rw [Paqbr87B1.rowInner_star_symm, h0]
  simp

/-! ## Disconnected split: each piece is an orthogonal projection -/

/-- **Lemma 3.1 disconnected split, projection part.**  For a
component-closed `s`, `P(F, w|_s)` is an orthogonal projection:
its row action expands in support rows inside `s`, each fixed by
the piece.  No rank hypothesis. -/
theorem isOrthProj_restrict_of_closed {I X : Type*} [Fintype I]
    [DecidableEq I] [Fintype X] [DecidableEq X] {ζ : ℂ}
    (hζ : ζ ≠ 0) (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (pos : X → ℤ)
    {w : X → ℚ} (hw : ∀ x, 0 ≤ w x)
    (hP : Paqbr87B1.IsOrthProj (Paqbr87B1.weightProj ζ z pos w))
    {s : Finset X} (hs : CompClosed88 z pos ζ s) :
    Paqbr87B1.IsOrthProj
      (Paqbr87B1.weightProj ζ z pos (restrictW s w)) := by
  refine ⟨Paqbr87B1.weightProj_conjTranspose hζ hstar z pos _, ?_⟩
  apply matrix_eq_of_rowMul_eq
  intro v
  rw [← Paqbr87B1.rowMul_assoc,
    Paqbr87B1.rowMul_weightProj ζ z pos (restrictW s w) v,
    Paqbr87B1.rowMul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Paqbr87B1.rowMul_smul]
  by_cases hx : x ∈ s
  · by_cases hwx : w x = 0
    · have : restrictW s w x = 0 := by
        rw [restrictW_apply_mem hx, hwx]
      simp [this]
    · rw [charRow_fixed_restrict hζ hstar z pos hw hP hs hx hwx]
  · have : restrictW s w x = 0 := restrictW_apply_not_mem hx
    simp [this]

/-- The two pieces of a disconnected split are orthogonal:
`P(F,w|_s) P(F,w|_{sᶜ}) = 0` (Lemma 2.1 form). -/
theorem mul_restrict_compl_eq_zero {I X : Type*} [Fintype I]
    [DecidableEq I] [Fintype X] [DecidableEq X] {ζ : ℂ}
    (hζ : ζ ≠ 0) (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (pos : X → ℤ)
    {w : X → ℚ} (hw : ∀ x, 0 ≤ w x) {s : Finset X}
    (hs : CompClosed88 z pos ζ s) :
    Paqbr87B1.weightProj ζ z pos (restrictW s w)
        * Paqbr87B1.weightProj ζ z pos (restrictW sᶜ w) = 0 := by
  apply matrix_eq_of_rowMul_eq
  intro v
  rw [← Paqbr87B1.rowMul_assoc,
    Paqbr87B1.rowMul_weightProj ζ z pos (restrictW s w) v,
    Paqbr87B1.rowMul_sum]
  simp only [Paqbr87B1.rowMul_zero_matrix]
  apply Finset.sum_eq_zero
  intro x _
  rw [Paqbr87B1.rowMul_smul]
  by_cases hx : x ∈ s
  · rw [charRow_rowMul_restrict_compl_eq_zero hζ hstar z pos hw hs hx]
    simp
  · have : restrictW s w x = 0 := restrictW_apply_not_mem hx
    simp [this]

/-- Reverse orthogonality of the split pieces. -/
theorem mul_compl_restrict_eq_zero {I X : Type*} [Fintype I]
    [DecidableEq I] [Fintype X] [DecidableEq X] {ζ : ℂ}
    (hζ : ζ ≠ 0) (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (pos : X → ℤ)
    {w : X → ℚ} (hw : ∀ x, 0 ≤ w x) {s : Finset X}
    (hs : CompClosed88 z pos ζ s) :
    Paqbr87B1.weightProj ζ z pos (restrictW sᶜ w)
        * Paqbr87B1.weightProj ζ z pos (restrictW s w) = 0 := by
  apply matrix_eq_of_rowMul_eq
  intro v
  rw [← Paqbr87B1.rowMul_assoc,
    Paqbr87B1.rowMul_weightProj ζ z pos (restrictW sᶜ w) v,
    Paqbr87B1.rowMul_sum]
  simp only [Paqbr87B1.rowMul_zero_matrix]
  apply Finset.sum_eq_zero
  intro x _
  rw [Paqbr87B1.rowMul_smul]
  by_cases hx : x ∈ s
  · have : restrictW sᶜ w x = 0 :=
      restrictW_apply_not_mem (by simp [hx])
    simp [this]
  · rw [charRow_rowMul_restrict_eq_zero_of_not_mem hζ hstar z pos
      hw hs hx]
    simp

/-- `P(F,w)` is the sum of the two split pieces. -/
theorem weightProj_eq_restrict_add_compl {I X : Type*} [Fintype X]
    [DecidableEq X] {ζ : ℂ} (hζ : ζ ≠ 0) (hstar : star ζ = ζ⁻¹)
    (z : I → ℤ) (pos : X → ℤ) (s : Finset X) (w : X → ℚ) :
    Paqbr87B1.weightProj ζ z pos w
      = Paqbr87B1.weightProj ζ z pos (restrictW s w)
        + Paqbr87B1.weightProj ζ z pos (restrictW sᶜ w) := by
  rw [← Paqbr87B1.weightProj_add hζ hstar, restrictW_add_compl]

/-! ## Disconnected split: `R_d` and termination -/

/-- Component weight of a restricted weight: the class of `x` lies
wholly on one side of a component-closed cut. -/
theorem sum_class_restrictW {I X : Type*} [Fintype I] [Fintype X]
    [DecidableEq X] {ζ : ℂ} (hζ : ζ ≠ 0) (hstar : star ζ = ζ⁻¹)
    (z : I → ℤ) (pos : X → ℤ) {s : Finset X}
    (hs : CompClosed88 z pos ζ s) (w : X → ℚ) (x : X) :
    (∑ y ∈ Paqbr83C1.rowClass83C1 z pos ζ x, restrictW s w y)
      = if x ∈ s then ∑ y ∈ Paqbr83C1.rowClass83C1 z pos ζ x, w y
        else 0 := by
  by_cases hx : x ∈ s
  · rw [ite_eq_left hx]
    apply Finset.sum_congr rfl
    intro y hy
    rw [Paqbr83C1.mem_rowClass83C1] at hy
    exact restrictW_apply_mem (hs x hx y hy)
  · rw [ite_eq_right hx]
    apply Finset.sum_eq_zero
    intro y hy
    rw [Paqbr83C1.mem_rowClass83C1] at hy
    apply restrictW_apply_not_mem
    intro hys
    exact hx (hs y hys x
      (Paqbr83C1.rowComp_symm83C1 z pos hζ hstar hy))

/-- **`R_d` splits over a disconnected cut** (Lemma 3.1 induction
step): `R_d(w)` iff `R_d(w|_s)` and `R_d(w|_{sᶜ})`. -/
theorem Rd87_restrict_split_iff {I X : Type*} [Fintype I]
    [Fintype X] [DecidableEq X] {p d : ℕ} (hp : p.Prime) {ζ : ℂ}
    (hζ : ζ ≠ 0) (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (pos : X → ℤ)
    {s : Finset X} (hs : CompClosed88 z pos ζ s) (w : X → ℚ) :
    Paqbr87B3.Rd87 p d z pos ζ w
      ↔ Paqbr87B3.Rd87 p d z pos ζ (restrictW s w)
        ∧ Paqbr87B3.Rd87 p d z pos ζ (restrictW sᶜ w) := by
  have hzero : Paqbr83C1.InLocal83C1 p d (0 : ℚ) :=
    ⟨0, 1, hp.not_dvd_one, by simp⟩
  have hcompl : ∀ x : X,
      (∑ y ∈ Paqbr83C1.rowClass83C1 z pos ζ x, restrictW sᶜ w y)
        = if x ∈ s then 0
          else ∑ y ∈ Paqbr83C1.rowClass83C1 z pos ζ x, w y := by
    intro x
    rw [sum_class_restrictW hζ hstar z pos
      (compClosed_compl hζ hstar z pos hs) w x]
    by_cases hx : x ∈ s <;> simp [hx]
  constructor
  · intro h
    constructor <;> intro x
    · rw [sum_class_restrictW hζ hstar z pos hs w x]
      by_cases hx : x ∈ s
      · rw [ite_eq_left hx]; exact h x
      · rw [ite_eq_right hx]; exact hzero
    · rw [hcompl x]
      by_cases hx : x ∈ s
      · rw [ite_eq_left hx]; exact hzero
      · rw [ite_eq_right hx]; exact h x
  · rintro ⟨h₁, h₂⟩ x
    by_cases hx : x ∈ s
    · have := h₁ x
      rwa [sum_class_restrictW hζ hstar z pos hs w x, ite_eq_left hx] at this
    · have := h₂ x
      rwa [hcompl x, ite_eq_right hx] at this

/-- Support of a weight function. -/
noncomputable def suppW {X : Type*} [Fintype X] (w : X → ℚ) :
    Finset X :=
  Finset.univ.filter (fun x => w x ≠ 0)

theorem mem_suppW {X : Type*} [Fintype X] {w : X → ℚ} {x : X} :
    x ∈ suppW w ↔ w x ≠ 0 := by
  simp [suppW]

/-- Termination, first piece: if support meets the complement, the
`s`-piece has strictly smaller support. -/
theorem card_suppW_restrict_lt {X : Type*} [Fintype X] (s : Finset X)
    (w : X → ℚ) {y : X} (hy : y ∉ s) (hwy : w y ≠ 0) :
    (suppW (restrictW s w)).card < (suppW w).card := by
  apply Finset.card_lt_card
  constructor
  · intro x hx
    rw [mem_suppW] at hx ⊢
    intro hwx
    apply hx
    by_cases hxs : x ∈ s
    · rw [restrictW_apply_mem hxs, hwx]
    · exact restrictW_apply_not_mem hxs
  · intro hsub
    have hy' : y ∈ suppW (restrictW s w) :=
      hsub (mem_suppW.mpr hwy)
    rw [mem_suppW, restrictW_apply_not_mem hy] at hy'
    exact hy' rfl

/-- Termination, second piece: if support meets `s`, the
complementary piece has strictly smaller support. -/
theorem card_suppW_restrict_compl_lt {X : Type*} [Fintype X]
    [DecidableEq X] (s : Finset X) (w : X → ℚ) {x : X}
    (hx : x ∈ s) (hwx : w x ≠ 0) :
    (suppW (restrictW sᶜ w)).card < (suppW w).card := by
  apply card_suppW_restrict_lt sᶜ w (y := x) _ hwx
  simp [hx]

/-- **Lemma 3.1 disconnected dichotomy.**  Either the row graph on
`supp w` is connected, or `w` splits over a component-closed cut
into two orthogonal-projection pieces with zero cross product,
`R_d` equivalent to `R_d` on both pieces, and both supports
strictly smaller — the induction on `|supp w|` terminates. -/
theorem connected_or_disconnected_split {I X : Type*} [Fintype I]
    [DecidableEq I] [Fintype X] [DecidableEq X] {p d : ℕ}
    (hp : p.Prime) {ζ : ℂ} (hζ : ζ ≠ 0) (hstar : star ζ = ζ⁻¹)
    (z : I → ℤ) (pos : X → ℤ) {w : X → ℚ} (hw : ∀ x, 0 ≤ w x)
    (hP : Paqbr87B1.IsOrthProj (Paqbr87B1.weightProj ζ z pos w)) :
    (∀ x y : X, w x ≠ 0 → w y ≠ 0 →
        Paqbr83C1.RowComp83C1 z pos ζ y x)
      ∨ ∃ s : Finset X, CompClosed88 z pos ζ s
        ∧ (∃ x ∈ s, w x ≠ 0) ∧ (∃ y ∉ s, w y ≠ 0)
        ∧ Paqbr87B1.IsOrthProj
            (Paqbr87B1.weightProj ζ z pos (restrictW s w))
        ∧ Paqbr87B1.IsOrthProj
            (Paqbr87B1.weightProj ζ z pos (restrictW sᶜ w))
        ∧ Paqbr87B1.weightProj ζ z pos (restrictW s w)
            * Paqbr87B1.weightProj ζ z pos (restrictW sᶜ w) = 0
        ∧ Paqbr87B1.weightProj ζ z pos (restrictW sᶜ w)
            * Paqbr87B1.weightProj ζ z pos (restrictW s w) = 0
        ∧ (Paqbr87B3.Rd87 p d z pos ζ w
            ↔ Paqbr87B3.Rd87 p d z pos ζ (restrictW s w)
              ∧ Paqbr87B3.Rd87 p d z pos ζ (restrictW sᶜ w))
        ∧ (suppW (restrictW s w)).card < (suppW w).card
        ∧ (suppW (restrictW sᶜ w)).card < (suppW w).card := by
  classical
  by_cases hconn : ∀ x y : X, w x ≠ 0 → w y ≠ 0 →
      Paqbr83C1.RowComp83C1 z pos ζ y x
  · exact Or.inl hconn
  · right
    push Not at hconn
    obtain ⟨x, y, hwx, hwy, hcomp⟩ := hconn
    refine ⟨Paqbr83C1.rowClass83C1 z pos ζ x,
      compClosed_rowClass z pos x, ⟨x, ?_, hwx⟩, ⟨y, ?_, hwy⟩,
      isOrthProj_restrict_of_closed hζ hstar z pos hw hP
        (compClosed_rowClass z pos x),
      isOrthProj_restrict_of_closed hζ hstar z pos hw hP
        (compClosed_compl hζ hstar z pos
          (compClosed_rowClass z pos x)),
      mul_restrict_compl_eq_zero hζ hstar z pos hw
        (compClosed_rowClass z pos x),
      mul_compl_restrict_eq_zero hζ hstar z pos hw
        (compClosed_rowClass z pos x),
      Rd87_restrict_split_iff hp hζ hstar z pos
        (compClosed_rowClass z pos x) w,
      card_suppW_restrict_lt _ w ?_ hwy,
      card_suppW_restrict_compl_lt _ w ?_ hwx⟩
    · rw [Paqbr83C1.mem_rowClass83C1]
      exact Relation.ReflTransGen.refl
    · rw [Paqbr83C1.mem_rowClass83C1]
      exact hcomp
    · rw [Paqbr83C1.mem_rowClass83C1]
      exact hcomp
    · rw [Paqbr83C1.mem_rowClass83C1]
      exact Relation.ReflTransGen.refl


/-! ## Repeated index: fibers, parts, saturation block -/

/-- Rows of `P(F,w)` at equal frequencies are equal (entry formula
(2.2) depends on `z_ξ` only). -/
theorem weightProj_apply_eq_of_freq_eq_left {I X : Type*} [Fintype X]
    {ζ : ℂ} (hζ : ζ ≠ 0) (hstar : star ζ = ζ⁻¹) (z : I → ℤ)
    (pos : X → ℤ) (w : X → ℚ) {ξ ξ' η : I} (h : z ξ = z ξ') :
    Paqbr87B1.weightProj ζ z pos w ξ η
      = Paqbr87B1.weightProj ζ z pos w ξ' η := by
  rw [Paqbr87B1.weightProj_entry hζ hstar,
    Paqbr87B1.weightProj_entry hζ hstar, h]

/-- **Repeated index across parts forces triviality.**  If a
frequency occurs in two different parts of a block-diagonal
`P(F,w)`, the off-part entry equals `σ` (same frequency) and also
`0` (block diagonal), so `σ = 0`. -/
theorem totalWeight_eq_zero_of_blockDiag_repeated {I X : Type*}
    [Fintype X] {p : ℕ} {ζ : ℂ} (hζ : ζ ≠ 0) (hstar : star ζ = ζ⁻¹)
    (part : I → Fin p) (z : I → ℤ) (pos : X → ℤ) (w : X → ℚ)
    (hbd : Paqbr87B3.BlockDiag87 part
      (Paqbr87B1.weightProj ζ z pos w))
    {ξ η : I} (hfreq : z ξ = z η) (hpart : part ξ ≠ part η) :
    Paqbr87B1.totalWeight w = 0 := by
  have h1 := Paqbr87B1.weightProj_apply_of_freq_eq hζ hstar z pos w hfreq
  rw [hbd ξ η hpart] at h1
  exact_mod_cast h1.symm

/-- With nonnegative weights, a repeated frequency across parts of
a block-diagonal projection forces `w = 0`. -/
theorem weight_eq_zero_of_blockDiag_repeated {I X : Type*}
    [Fintype X] {p : ℕ} {ζ : ℂ} (hζ : ζ ≠ 0) (hstar : star ζ = ζ⁻¹)
    (part : I → Fin p) (z : I → ℤ) (pos : X → ℤ) {w : X → ℚ}
    (hw : ∀ x, 0 ≤ w x)
    (hbd : Paqbr87B3.BlockDiag87 part
      (Paqbr87B1.weightProj ζ z pos w))
    {ξ η : I} (hfreq : z ξ = z η) (hpart : part ξ ≠ part η) :
    w = 0 := by
  have hσ := totalWeight_eq_zero_of_blockDiag_repeated hζ hstar part
    z pos w hbd hfreq hpart
  funext x
  have h := (Finset.sum_eq_zero_iff_of_nonneg
    (fun y _ => hw y)).mp hσ x (Finset.mem_univ x)
  simpa using h

/-- Contrapositive form used in Lemma 3.1: if `σ ≠ 0`, the part is
constant on every frequency fiber. -/
theorem part_eq_of_freq_eq_of_totalWeight_ne_zero {I X : Type*}
    [Fintype X] {p : ℕ} {ζ : ℂ} (hζ : ζ ≠ 0) (hstar : star ζ = ζ⁻¹)
    (part : I → Fin p) (z : I → ℤ) (pos : X → ℤ) (w : X → ℚ)
    (hbd : Paqbr87B3.BlockDiag87 part
      (Paqbr87B1.weightProj ζ z pos w))
    (hσ : Paqbr87B1.totalWeight w ≠ 0)
    {ξ η : I} (hfreq : z ξ = z η) :
    part ξ = part η := by
  by_contra hpart
  exact hσ (totalWeight_eq_zero_of_blockDiag_repeated hζ hstar part
    z pos w hbd hfreq hpart)

/-- Multiplicity at least two forces `σ ≤ 1/2` (from (2.7)
`c_z σ ≤ 1`, B1). -/
theorem totalWeight_le_half_of_freqMult_ge_two {I X : Type*}
    [Fintype I] [DecidableEq I] [Fintype X] {ζ : ℂ} (hζ : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (pos : X → ℤ) {w : X → ℚ}
    (hw : ∀ x, 0 ≤ w x)
    (hP : Paqbr87B1.IsOrthProj (Paqbr87B1.weightProj ζ z pos w))
    {z₀ : ℤ} (hc : 2 ≤ Paqbr87B1.freqMult z z₀) :
    Paqbr87B1.totalWeight w ≤ 1 / 2 := by
  have hbound := Paqbr87B1.freqMult_mul_totalWeight_le_one hζ hstar
    z pos hP (by omega : 0 < Paqbr87B1.freqMult z z₀)
  have hσ : 0 ≤ Paqbr87B1.totalWeight w :=
    Finset.sum_nonneg (fun x _ => hw x)
  have hc2 : (2 : ℚ) ≤ Paqbr87B1.freqMult z z₀ := by exact_mod_cast hc
  nlinarith [hbound, hσ, hc2]

/-- Coordinate of the indicator row action: sum over the fiber. -/
theorem rowMul_freqIndicator_apply {I X : Type*} [Fintype I]
    [Fintype X] (ζ : ℂ) (z : I → ℤ) (pos : X → ℤ) (w : X → ℚ)
    (z₀ : ℤ) (η : I) :
    Paqbr87B1.rowMul (Paqbr87B1.freqIndicator z z₀)
        (Paqbr87B1.weightProj ζ z pos w) η
      = ∑ ξ ∈ Finset.univ.filter (fun ξ => z ξ = z₀),
          Paqbr87B1.weightProj ζ z pos w ξ η := by
  classical
  simp only [Paqbr87B1.rowMul]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro ξ _
  by_cases h : z ξ = z₀ <;> simp [Paqbr87B1.freqIndicator, h]

/-- **Saturated repeated index is a block.**  If `c_z σ = 1`
(saturated, (2.7)), every entry from the fiber `I_z` to its
complement vanishes: the indicator row is fixed (B1), its
`η`-coordinate is `c_z · P_ξη` for `ξ ∈ I_z` (rows in the fiber are
equal), and it equals `0` for `η ∉ I_z`. -/
theorem saturated_entry_eq_zero {I X : Type*} [Fintype I]
    [DecidableEq I] [Fintype X] {ζ : ℂ} (hζ : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (pos : X → ℤ) {w : X → ℚ}
    (hP : Paqbr87B1.IsOrthProj (Paqbr87B1.weightProj ζ z pos w))
    {z₀ : ℤ} {ξ η : I} (hξ : z ξ = z₀) (hη : z η ≠ z₀)
    (hsat : (Paqbr87B1.freqMult z z₀ : ℚ)
        * Paqbr87B1.totalWeight w = 1) :
    Paqbr87B1.weightProj ζ z pos w ξ η = 0 := by
  classical
  have hcpos : 0 < Paqbr87B1.freqMult z z₀ := by
    unfold Paqbr87B1.freqMult
    apply Finset.card_pos.mpr
    exact ⟨ξ, by simp [hξ]⟩
  have hfix := (Paqbr87B1.freqMult_mul_totalWeight_eq_one_iff hζ hstar
    z pos hP hcpos).mp hsat
  have hcoord := congrFun hfix η
  rw [rowMul_freqIndicator_apply] at hcoord
  have hsum : (∑ κ ∈ Finset.univ.filter (fun κ => z κ = z₀),
        Paqbr87B1.weightProj ζ z pos w κ η)
      = (Paqbr87B1.freqMult z z₀ : ℂ)
        * Paqbr87B1.weightProj ζ z pos w ξ η := by
    rw [Finset.sum_congr rfl (g := fun _ =>
      Paqbr87B1.weightProj ζ z pos w ξ η) ?_]
    · simp [Paqbr87B1.freqMult, Finset.sum_const, nsmul_eq_mul]
    · intro κ hκ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hκ
      exact weightProj_apply_eq_of_freq_eq_left hζ hstar z pos w
        (by rw [hκ, hξ])
  rw [hsum] at hcoord
  have hrhs : Paqbr87B1.freqIndicator z z₀ η = 0 := by
    simp [Paqbr87B1.freqIndicator, hη]
  rw [hrhs] at hcoord
  have hc0 : (Paqbr87B1.freqMult z z₀ : ℂ) ≠ 0 := by
    exact_mod_cast hcpos.ne'
  exact (mul_eq_zero.mp hcoord).resolve_left hc0

/-- Saturated block, transposed entries (hermitian symmetry). -/
theorem saturated_entry_eq_zero_symm {I X : Type*} [Fintype I]
    [DecidableEq I] [Fintype X] {ζ : ℂ} (hζ : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (pos : X → ℤ) {w : X → ℚ}
    (hP : Paqbr87B1.IsOrthProj (Paqbr87B1.weightProj ζ z pos w))
    {z₀ : ℤ} {ξ η : I} (hξ : z ξ = z₀) (hη : z η ≠ z₀)
    (hsat : (Paqbr87B1.freqMult z z₀ : ℚ)
        * Paqbr87B1.totalWeight w = 1) :
    Paqbr87B1.weightProj ζ z pos w η ξ = 0 := by
  have h0 := saturated_entry_eq_zero hζ hstar z pos hP hξ hη hsat
  have hentry : star (Paqbr87B1.weightProj ζ z pos w ξ η)
      = Paqbr87B1.weightProj ζ z pos w η ξ := by
    have h := congrFun (congrFun hP.1 η) ξ
    simpa [Matrix.conjTranspose_apply] using h
  rw [h0] at hentry
  simpa using hentry.symm

/-- Saturated fiber block-diagonality for the two-part partition
`I_z ⊔ I_zᶜ` (Boolean part function), in B1's block form. -/
theorem saturated_block {I X : Type*} [Fintype I] [DecidableEq I]
    [Fintype X] {ζ : ℂ} (hζ : ζ ≠ 0) (hstar : star ζ = ζ⁻¹)
    (z : I → ℤ) (pos : X → ℤ) {w : X → ℚ}
    (hP : Paqbr87B1.IsOrthProj (Paqbr87B1.weightProj ζ z pos w))
    {z₀ : ℤ}
    (hsat : (Paqbr87B1.freqMult z z₀ : ℚ)
        * Paqbr87B1.totalWeight w = 1)
    (ξ η : I) (hξη : decide (z ξ = z₀) ≠ decide (z η = z₀)) :
    Paqbr87B1.weightProj ζ z pos w ξ η = 0 := by
  by_cases hξ : z ξ = z₀
  · have hη : z η ≠ z₀ := by
      intro hη
      apply hξη
      simp [hξ, hη]
    exact saturated_entry_eq_zero hζ hstar z pos hP hξ hη hsat
  · have hη : z η = z₀ := by
      by_contra hη
      apply hξη
      simp [hξ, hη]
    exact saturated_entry_eq_zero_symm hζ hstar z pos hP hη hξ hsat

/-- **Repeated-index split.**  In the saturated case both sublists
`F_{I_z}` and `F_{I_zᶜ}` carry orthogonal projections with the
same weights `w` (B1 block restriction), hence the same total
weight `σ = 1/c_z`. -/
theorem saturated_sublist_isOrthProj {I X : Type*} [Fintype I]
    [DecidableEq I] [Fintype X] {ζ : ℂ} (hζ : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (pos : X → ℤ) {w : X → ℚ}
    (hP : Paqbr87B1.IsOrthProj (Paqbr87B1.weightProj ζ z pos w))
    {z₀ : ℤ}
    (hsat : (Paqbr87B1.freqMult z z₀ : ℚ)
        * Paqbr87B1.totalWeight w = 1) :
    Paqbr87B1.IsOrthProj (Paqbr87B1.weightProj ζ
        (fun ξ : {ξ // decide (z ξ = z₀) = true} => z ξ.1) pos w)
      ∧ Paqbr87B1.IsOrthProj (Paqbr87B1.weightProj ζ
        (fun ξ : {ξ // decide (z ξ = z₀) = false} => z ξ.1) pos w) := by
  constructor
  · exact Paqbr87B1.isOrthProj_block ζ z pos w
      (fun ξ => decide (z ξ = z₀)) true hP
      (fun ξ η h => saturated_block hζ hstar z pos hP hsat ξ η h)
  · exact Paqbr87B1.isOrthProj_block ζ z pos w
      (fun ξ => decide (z ξ = z₀)) false hP
      (fun ξ η h => saturated_block hζ hstar z pos hP hsat ξ η h)

/-- The fiber sublist has length `c_z`. -/
theorem card_fiber_subtype {I : Type*} [Fintype I] (z : I → ℤ)
    (z₀ : ℤ) :
    Fintype.card {ξ // decide (z ξ = z₀) = true}
      = Paqbr87B1.freqMult z z₀ := by
  classical
  rw [Fintype.card_subtype]
  unfold Paqbr87B1.freqMult
  congr 1

/-- The complementary sublist has length `|I| - c_z`. -/
theorem card_compl_fiber_subtype {I : Type*} [Fintype I] (z : I → ℤ)
    (z₀ : ℤ) :
    Fintype.card {ξ // decide (z ξ = z₀) = false}
      = Fintype.card I - Paqbr87B1.freqMult z z₀ := by
  classical
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset I)) (p := fun ξ => z ξ = z₀)
  rw [Fintype.card_subtype]
  have hfilter : (Finset.univ.filter
        (fun ξ => decide (z ξ = z₀) = false)).card
      = (Finset.univ.filter (fun ξ => ¬ z ξ = z₀)).card := by
    congr 1
  rw [hfilter]
  unfold Paqbr87B1.freqMult
  simp only [Finset.card_univ] at h
  omega

/-- Termination of the repeated-index split: if some index lies
outside the fiber, the fiber sublist is strictly shorter than `F`;
if the fiber is nonempty, so is the complementary sublist. -/
theorem saturated_split_card_lt {I : Type*} [Fintype I] (z : I → ℤ)
    {z₀ : ℤ} {η : I} (hη : z η ≠ z₀) {ξ : I} (hξ : z ξ = z₀) :
    Fintype.card {ξ // decide (z ξ = z₀) = true} < Fintype.card I
      ∧ Fintype.card {ξ // decide (z ξ = z₀) = false}
        < Fintype.card I := by
  classical
  rw [card_fiber_subtype, card_compl_fiber_subtype]
  have hcpos : 0 < Paqbr87B1.freqMult z z₀ := by
    unfold Paqbr87B1.freqMult
    apply Finset.card_pos.mpr
    exact ⟨ξ, by simp [hξ]⟩
  have hclt : Paqbr87B1.freqMult z z₀ < Fintype.card I := by
    unfold Paqbr87B1.freqMult
    rw [← Finset.card_univ]
    apply Finset.card_lt_card
    constructor
    · exact Finset.filter_subset _ _
    · intro hsub
      have : η ∈ Finset.univ.filter (fun ξ => z ξ = z₀) :=
        hsub (Finset.mem_univ η)
      simp at this
      exact hη this
  constructor <;> omega

/-- Saturation persists on the fiber sublist: its multiplicity at
`z₀` is still `c_z`, with the same total weight. -/
theorem freqMult_fiber_sublist {I : Type*} [Fintype I] (z : I → ℤ)
    (z₀ : ℤ) :
    Paqbr87B1.freqMult
        (fun ξ : {ξ // decide (z ξ = z₀) = true} => z ξ.1) z₀
      = Paqbr87B1.freqMult z z₀ := by
  classical
  unfold Paqbr87B1.freqMult
  have hfilter : (Finset.univ.filter
        (fun ξ : {ξ // decide (z ξ = z₀) = true} => z ξ.1 = z₀))
      = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro ξ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h := ξ.2
    simp at h
    exact h
  rw [hfilter, Finset.card_univ]
  exact card_fiber_subtype z z₀

/-- Saturated total weight is exactly `σ = 1/c_z`. -/
theorem totalWeight_eq_inv_freqMult_of_saturated {I X : Type*}
    [Fintype I] [Fintype X] (z : I → ℤ) {w : X → ℚ} {z₀ : ℤ}
    (hc : 0 < Paqbr87B1.freqMult z z₀)
    (hsat : (Paqbr87B1.freqMult z z₀ : ℚ)
        * Paqbr87B1.totalWeight w = 1) :
    Paqbr87B1.totalWeight w
      = 1 / (Paqbr87B1.freqMult z z₀ : ℚ) := by
  have hc0 : (Paqbr87B1.freqMult z z₀ : ℚ) ≠ 0 := by
    exact_mod_cast hc.ne'
  field_simp
  linarith [hsat]


/-! ## Integer-locality output of saturation -/

/-- `1/c ∈ Z_{(p)}` iff `p ∤ c` (`c > 0`): the denominator of a
saturated total weight is exactly the multiplicity. -/
theorem inLocal_inv_nat_iff {p c : ℕ} (_hp : p.Prime) (hc : 0 < c) :
    Paqbr83C1.InLocal83C1 p 0 (1 / (c : ℚ)) ↔ ¬ p ∣ c := by
  constructor
  · rintro ⟨m, b, hb, h⟩
    have hb0 : b ≠ 0 := fun h0 => hb (h0 ▸ dvd_zero p)
    have hc0 : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
    have hb0' : (b : ℚ) ≠ 0 := by exact_mod_cast hb0
    simp only [pow_zero, one_mul] at h
    rw [div_eq_div_iff hc0 hb0'] at h
    simp only [one_mul] at h
    intro hpc
    obtain ⟨k, hk⟩ := hpc
    have hZ : (b : ℤ) = m * ((p * k : ℕ) : ℤ) := by
      have h' : (b : ℚ) = (m : ℚ) * ((p * k : ℕ) : ℚ) := by
        rw [← hk]; exact h
      exact_mod_cast h'
    have hdvdZ : (p : ℤ) ∣ (b : ℤ) := ⟨m * k, by
      rw [hZ]; push_cast; ring⟩
    exact hb (by exact_mod_cast hdvdZ)
  · intro hc'
    exact ⟨1, c, hc', by simp⟩

/-- Saturated total weight locality, exact form: `σ ∈ Z_{(p)}`
iff `p ∤ c_z`.  In particular if `p ∣ c_z` the loss of one
`p`-factor in Theorem 2 cannot be avoided at the total-weight
level. -/
theorem inLocal_totalWeight_saturated_iff {I X : Type*}
    [Fintype I] [Fintype X] {p : ℕ} (hp : p.Prime) (z : I → ℤ)
    {w : X → ℚ} {z₀ : ℤ} (hc : 0 < Paqbr87B1.freqMult z z₀)
    (hsat : (Paqbr87B1.freqMult z z₀ : ℚ)
        * Paqbr87B1.totalWeight w = 1) :
    Paqbr83C1.InLocal83C1 p 0 (Paqbr87B1.totalWeight w)
      ↔ ¬ p ∣ Paqbr87B1.freqMult z z₀ := by
  rw [totalWeight_eq_inv_freqMult_of_saturated z hc hsat]
  exact inLocal_inv_nat_iff hp hc

/-- No-loss `R_0` output: saturated, `p ∤ c_z`, and component
weights of Lemma 2.4 shape `q^{-r}σ` (`p ∤ q`) give `R_0`
directly, improving the generic Theorem 2 loss `R_{d+1}`. -/
theorem Rd87_zero_of_saturated_component {I X : Type*}
    [Fintype I] [Fintype X] {p q : ℕ} (hp : p.Prime) (hq : ¬ p ∣ q)
    (z : I → ℤ) (pos : X → ℤ) (ζ : ℂ) {w : X → ℚ} {z₀ : ℤ}
    (hc : 0 < Paqbr87B1.freqMult z z₀)
    (hc' : ¬ p ∣ Paqbr87B1.freqMult z z₀)
    (hsat : (Paqbr87B1.freqMult z z₀ : ℚ)
        * Paqbr87B1.totalWeight w = 1)
    (hcomp : ∀ x : X, ∃ r : ℕ,
      (∑ y ∈ Paqbr83C1.rowClass83C1 z pos ζ x, w y)
        = Paqbr87B1.totalWeight w / (q : ℚ) ^ r) :
    Paqbr87B3.Rd87 p 0 z pos ζ w := by
  intro x
  obtain ⟨r, hr⟩ := hcomp x
  exact Paqbr83C1.inLocal_of_eq_div_pow83C1 hp hq
    ((inLocal_totalWeight_saturated_iff hp z hc hsat).mpr hc') hr

/-- Denominator clearing in the saturated case (consuming B1's
common denominator): some positive integer `D` clearing all
entries of `P(F,w)` is an integer multiple of the multiplicity
`c_z`, and `σ = m/D` with `D = c_z · m`. -/
theorem exists_denom_multiple_of_saturated {I X : Type*}
    [Fintype I] [Fintype X] {ζ : ℂ} (hζ : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (pos : X → ℤ) (w : X → ℚ)
    {z₀ : ℤ}
    (hsat : (Paqbr87B1.freqMult z z₀ : ℚ)
        * Paqbr87B1.totalWeight w = 1) :
    ∃ D : ℕ, ∃ m : X → ℤ, 0 < D
      ∧ (D : ℤ) = (Paqbr87B1.freqMult z z₀ : ℤ) * ∑ x, m x
      ∧ (∀ x, w x = m x / D)
      ∧ (∀ ξ η, (D : ℂ) * Paqbr87B1.weightProj ζ z pos w ξ η
          = ∑ x, (m x : ℂ) * ζ ^ (pos x * (z η - z ξ)))
      ∧ Paqbr87B1.totalWeight w = (∑ x, m x) / D := by
  obtain ⟨D, hD, m, hm, hentry, htotal⟩ :=
    Paqbr87B1.exists_denom_clearing_entries hζ hstar z pos w
  refine ⟨D, m, hD, ?_, hm, hentry, htotal⟩
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [htotal] at hsat
  have hQ : (D : ℚ)
      = (Paqbr87B1.freqMult z z₀ : ℚ) * ((∑ x, m x : ℤ) : ℚ) := by
    field_simp at hsat
    rw [← hsat]
  have hZ : (D : ℤ)
      = (Paqbr87B1.freqMult z z₀ : ℤ) * ∑ x, m x := by
    exact_mod_cast hQ
  exact hZ

/-! ## Theorem 2 induction: iterated loss of one `p`-factor -/

/-- **Theorem 2 induction over `T` refinement levels.**  At each
level `t` the `p` totals `τ t i` are all equal to the next total
`σ (t+1)` (paper §3.3 Case 2, totals equality) and their sum is
the current total `σ t` (conservation form of (3.4)).  Starting
from `σ 0 ∈ p^{-d}Z_{(p)}`, induction with B3's loss-of-one
recursion gives `σ T ∈ p^{-(d+T)}Z_{(p)}`: at most one extra
factor of `p` per level, no more. -/
theorem inLocal_iterated_loss {p d : ℕ} (hp : p ≠ 0)
    (σ : ℕ → ℚ) (τ : ℕ → Fin p → ℚ)
    (h0 : Paqbr83C1.InLocal83C1 p d (σ 0))
    (heq : ∀ t i, τ t i = σ (t + 1))
    (hcons : ∀ t, (∑ i, τ t i) = σ t) (T : ℕ) :
    Paqbr83C1.InLocal83C1 p (d + T) (σ T) := by
  induction T with
  | zero => simpa using h0
  | succ T ih =>
    have hsum : (∑ i, τ T i) = (p : ℚ) * σ (T + 1) := by
      rw [Finset.sum_congr rfl (fun i _ => heq T i)]
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hstep : Paqbr83C1.InLocal83C1 p (d + T)
        ((p : ℚ) * σ (T + 1)) := by
      rw [← hsum, hcons T]
      exact ih
    have hloss := Paqbr87B3.inLocal_loss_one87 hp hstep
    rwa [show d + (T + 1) = d + T + 1 from by omega]

/-- Iterated loss with component output: if the final component
weights have Lemma 2.4 shape `q^{-r}σ_T` (`p ∤ q`), they satisfy
`R_{d+T}`. -/
theorem Rd87_iterated_loss {I X : Type*} [Fintype I] [Fintype X]
    {p d q : ℕ} (hp : p.Prime) (hq : ¬ p ∣ q)
    (z : I → ℤ) (pos : X → ℤ) (ζ : ℂ) (w : X → ℚ)
    (σ : ℕ → ℚ) (τ : ℕ → Fin p → ℚ)
    (h0 : Paqbr83C1.InLocal83C1 p d (σ 0))
    (heq : ∀ t i, τ t i = σ (t + 1))
    (hcons : ∀ t, (∑ i, τ t i) = σ t) (T : ℕ)
    (hcomp : ∀ x : X, ∃ r : ℕ,
      (∑ y ∈ Paqbr83C1.rowClass83C1 z pos ζ x, w y)
        = σ T / (q : ℚ) ^ r) :
    Paqbr87B3.Rd87 p (d + T) z pos ζ w := by
  intro x
  obtain ⟨r, hr⟩ := hcomp x
  exact Paqbr83C1.inLocal_of_eq_div_pow83C1 hp hq
    (inLocal_iterated_loss hp.ne_zero σ τ h0 heq hcons T) hr

/-- Channel form (Lemma 2.3 + iterated loss): a channel component
weight whose original component weight is `σ_T / q^r` lies in
`p^{-(d+T)}Z_{(p)}`, with no loss beyond the `T` levels — the
channel factor `q` is a unit in `Z_{(p)}` (B2). -/
theorem inLocal_channel_iterated_loss {p d q : ℕ} (hp : p.Prime)
    (hq0 : 0 < q) (hq : ¬ p ∣ q) (w : ℕ → ℚ) (s : ℕ)
    (C : Finset ℕ) (σ : ℕ → ℚ) (τ : ℕ → Fin p → ℚ)
    (h0 : Paqbr83C1.InLocal83C1 p d (σ 0))
    (heq : ∀ t i, τ t i = σ (t + 1))
    (hcons : ∀ t, (∑ i, τ t i) = σ t) (T r : ℕ)
    (hcomp : (∑ x ∈ C.image (fun t => s + q * t), w x)
      = σ T / (q : ℚ) ^ r) :
    Paqbr83C1.InLocal83C1 p (d + T)
      (∑ t ∈ C, Paqbr87B2.channelWeight87B2 q w s t) := by
  rw [Paqbr87B2.inLocal_channel87B2 hp hq0 hq w s C]
  exact Paqbr83C1.inLocal_of_eq_div_pow83C1 hp hq
    (inLocal_iterated_loss hp.ne_zero σ τ h0 heq hcons T) hcomp

/-! ## Regression examples (true calls) -/

/-- Regression (disconnected): `I = X = Fin 2`, frequencies and
positions `0,1`, `ζ = -1`, weights `1/2`, so `P = I` (B1 identity
regression) and the row graph has no edges.  The dichotomy's
split branch therefore occurs, with both supports strictly
smaller, and `R_1` holds at `p = 2` since each component weight
is `1/2 ∈ 2^{-1}Z_{(2)}`. -/
theorem regression88B3_disconnected :
    (∃ s : Finset (Fin 2),
      CompClosed88 (fun ξ : Fin 2 => (ξ.val : ℤ))
          (fun x : Fin 2 => (x.val : ℤ)) (-1 : ℂ) s
        ∧ (suppW (restrictW s (fun _ : Fin 2 => (1 / 2 : ℚ)))).card < 2
        ∧ (suppW (restrictW sᶜ (fun _ : Fin 2 => (1 / 2 : ℚ)))).card < 2)
      ∧ Paqbr87B3.Rd87 2 1 (fun ξ : Fin 2 => (ξ.val : ℤ))
          (fun x : Fin 2 => (x.val : ℤ)) (-1 : ℂ)
          (fun _ : Fin 2 => (1 / 2 : ℚ)) := by
  have hcomp_eq : ∀ a b : Fin 2,
      Paqbr83C1.RowComp83C1 (fun ξ : Fin 2 => (ξ.val : ℤ))
          (fun x : Fin 2 => (x.val : ℤ)) (-1 : ℂ) a b → a = b := by
    have hadj_false : ∀ a b : Fin 2,
        Paqbr83C1.RowAdj83C1 (fun ξ : Fin 2 => (ξ.val : ℤ))
            (fun x : Fin 2 => (x.val : ℤ)) (-1 : ℂ) a b → False := by
      intro a b hadj
      fin_cases a <;> fin_cases b <;>
        simp_all [Paqbr83C1.RowAdj83C1,
          Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
    intro a b h
    induction h with
    | refl => rfl
    | tail _ hadj _ => exact (hadj_false _ _ hadj).elim
  have hP : Paqbr87B1.IsOrthProj
      (Paqbr87B1.weightProj (-1 : ℂ) (fun ξ : Fin 2 => (ξ.val : ℤ))
        (fun x : Fin 2 => (x.val : ℤ)) (fun _ : Fin 2 => (1 / 2 : ℚ))) := by
    rw [Paqbr87B1.regression87B1_identity.1]
    constructor <;> simp
  have hsupp : (suppW (fun _ : Fin 2 => (1 / 2 : ℚ))).card = 2 := by
    simp [suppW]
  constructor
  · rcases connected_or_disconnected_split (p := 2) (d := 1)
        (by norm_num) (by norm_num) (by simp [star_neg])
        (fun ξ : Fin 2 => (ξ.val : ℤ)) (fun x : Fin 2 => (x.val : ℤ))
        (by intro x; norm_num) hP with hconn | hsplit
    · exfalso
      have h := hconn 0 1 (by norm_num) (by norm_num)
      have h10 := hcomp_eq 1 0 h
      exact absurd h10 (by decide)
    · obtain ⟨s, hs, -, -, -, -, -, -, -, hcard₁, hcard₂⟩ := hsplit
      exact ⟨s, hs, by rwa [hsupp] at hcard₁, by rwa [hsupp] at hcard₂⟩
  · intro x
    have hclass : Paqbr83C1.rowClass83C1
          (fun ξ : Fin 2 => (ξ.val : ℤ)) (fun x : Fin 2 => (x.val : ℤ))
          (-1 : ℂ) x = {x} := by
      ext y
      rw [Paqbr83C1.mem_rowClass83C1]
      constructor
      · intro h
        simp [hcomp_eq y x h]
      · intro h
        simp only [Finset.mem_singleton] at h
        rw [h]
        exact Relation.ReflTransGen.refl
    rw [hclass]
    simp only [Finset.sum_singleton]
    exact ⟨1, 1, by norm_num, by norm_num⟩

/-- Regression (saturated repeated index): B1's repeated example
`I = Fin 2`, both frequencies `0`, one point of weight `1/2`,
`ζ = 1`.  Both fiber sublists carry projections, `σ = 1/2`,
`σ ∈ Z_{(3)}` (since `3 ∤ 2`) but `σ ∉ Z_{(2)}` (since `2 ∣ 2`):
the one-`p` loss at `p = 2` is sharp. -/
theorem regression88B3_saturated :
    Paqbr87B1.IsOrthProj (Paqbr87B1.weightProj (1 : ℂ)
        (fun _ξ : {ξ : Fin 2 // decide ((fun _ : Fin 2 => (0 : ℤ)) ξ
          = 0) = true} => (0 : ℤ))
        (fun _ : Fin 1 => (0 : ℤ)) (fun _ : Fin 1 => (1 / 2 : ℚ)))
      ∧ Paqbr83C1.InLocal83C1 3 0 (1 / 2 : ℚ)
      ∧ ¬ Paqbr83C1.InLocal83C1 2 0 (1 / 2 : ℚ) := by
  obtain ⟨hP, hσ, hmult, hsat, -, -⟩ :=
    Paqbr87B1.regression87B1_repeated
  have hsplit := saturated_sublist_isOrthProj (by norm_num) (by simp)
    (fun _ : Fin 2 => (0 : ℤ)) (fun _ : Fin 1 => (0 : ℤ)) hP hsat
  have hc : 0 < Paqbr87B1.freqMult (fun _ : Fin 2 => (0 : ℤ)) 0 := by
    rw [hmult]; norm_num
  have hiff3 := inLocal_totalWeight_saturated_iff (p := 3)
    (by norm_num) (fun _ : Fin 2 => (0 : ℤ)) hc hsat
  have hiff2 := inLocal_totalWeight_saturated_iff (p := 2)
    (by norm_num) (fun _ : Fin 2 => (0 : ℤ)) hc hsat
  refine ⟨hsplit.1, ?_, ?_⟩
  · rw [← hσ]
    exact hiff3.mpr (by rw [hmult]; norm_num)
  · rw [← hσ]
    exact fun h => (hiff2.mp h) (by rw [hmult])

/-- Regression (Theorem 2 induction): `p = 2`, totals
`σ t = (1/2)^t`, level totals `τ t i = (1/2)^(t+1)`; after two
levels `σ 2 = 1/4 ∈ 2^{-2}Z_{(2)}`, via the iterated loss. -/
theorem regression88B3_iterated :
    Paqbr83C1.InLocal83C1 2 2 ((1 / 2 : ℚ) ^ 2) := by
  apply inLocal_iterated_loss (p := 2) (d := 0) (by norm_num)
    (σ := fun t => (1 / 2 : ℚ) ^ t)
    (τ := fun t _ => (1 / 2 : ℚ) ^ (t + 1))
  · exact ⟨1, 1, by norm_num, by norm_num⟩
  · intro t i; rfl
  · intro t
    simp [Finset.sum_const, Finset.card_univ, pow_succ]
    ring

/-!
## Residual (exact, with source; not assumed anywhere above)

Proved here: Lemma 3.1's disconnected reduction (split into
orthogonal-projection pieces, `R_d` iff on both pieces, support
termination) and connected-or-split dichotomy; repeated-index
fiber/part rigidity, multiplicity bound `σ ≤ 1/2`, saturated fiber
block split with sublist projections and length termination;
saturated integer-locality `σ ∈ Z_{(p)} ↔ p ∤ c_z`, no-loss `R_0`
from `q^{-r}σ` components, denominator multiple of `c_z`;
Theorem 2 loss iterated over `T` levels with `R_{d+T}` and channel
outputs.  No arbitrary full-row-rank hypothesis is used.

Not proved here; no supply `Prop` packages them:

1. Lemma 2.2 (least coset / `F[L] = 0`) and the §2.2
   common-support-coset reduction, which in the paper feed the
   disconnected case of Lemma 3.1 and Case 1 of Theorem 2.
2. Lemma 2.4's induction producing component weights
   `w(C) = q^{-r_C}σ` (used above only as the literal equation
   hypothesis `hcomp`, as in Batch87 B3), and Lemma 2.5's
   cyclotomic fixed-row argument (saturated finish).
3. Lemma 3.1 Case 1 (matched groups inside parts) and Theorem 2
   Case 1 (channel induction identifying the level totals `τ`
   with actual sublist totals; above `heq`/`hcons` are the literal
   totals equations of §3.3, not derived from the channel
   splitting).
4. Hence `hTwoPrimary'` / the literal PAQBR top are not claimed.
-/

#print axioms connected_or_disconnected_split
#print axioms Rd87_restrict_split_iff
#print axioms saturated_sublist_isOrthProj
#print axioms inLocal_totalWeight_saturated_iff
#print axioms Rd87_zero_of_saturated_component
#print axioms exists_denom_multiple_of_saturated
#print axioms inLocal_iterated_loss
#print axioms Rd87_iterated_loss
#print axioms inLocal_channel_iterated_loss
#print axioms regression88B3_disconnected
#print axioms regression88B3_saturated
#print axioms regression88B3_iterated

end Paqbr88B3
