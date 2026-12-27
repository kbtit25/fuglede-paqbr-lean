module

public import Mathlib
public import PaqBRC.PaqbrBatch83C1

@[expose] public section

/-!
# Batch87 B1: Song–Wang §§2–3 weighted character projection engine (foundation)

Source: Song–Wang, *Fuglede's conjecture holds on `Z_{p^a q^b}`*,
arXiv:2611.38476v1, §§2–3 (read from the arXiv HTML: (2.1)–(2.8),
Lemmas 2.1–2.5, Lemma 3.1).  This file formalizes the engine
foundation those lemmas run on, with the paper's actual objects:

* an indexed frequency list `F = (z_ξ)_{ξ ∈ I}` (repetitions allowed,
  distinct indices), points `x` in a finite set `X` (paper: `Z_n`,
  `n` a `q`-power; representatives `pos x ∈ ℤ`), character rows
  `u_x = (ζ^{x z_ξ})_ξ`, and nonnegative rational weights `w`;
* the weighted projection matrix of (2.1),
  `P(F,w) = ∑_x w(x) u_x^* u_x`, as a genuine outer-product sum,
  its entry formula (2.2), diagonal `P_ξξ = σ`, hermitian symmetry;
* the row-span projection equation: for a row `v`,
  `vP = ∑_x w(x) ⟨v,u_x⟩ u_x`, the quadratic form
  `⟨vP,v⟩ = ∑_x w(x) |⟨v,u_x⟩|²`, the kernel characterization
  `ker P = (span{u_x : w x ≠ 0})^⊥` in row form, and the fixed-row
  identity `u_x P = u_x` for `x ∈ supp w` (§2.1) — proved from
  `P = P^* = P²` alone, with **no** full-row-rank assumption (the
  paper imposes none; Batch82 P1/P2 weighted-rank types are about
  `moment2diff` orthogonal families and do not align with a
  projection hypothesis, so they are not consumed here);
* component orthogonality (§2.1 graph): rows in different components
  are orthogonal; Lemma 2.1's core: orthogonal projections
  `P(F,w₁)`, `P(F,w₂)` with `P₁P₂ = 0` have cross-orthogonal support
  rows and disjoint supports, and a pairwise-orthogonal family sums
  to a projection with `P(F,∑wᵢ) = ∑P(F,wᵢ)`;
* rational denominator constraints: a common denominator `D` of the
  weights clears every entry of `P` to an integer combination of the
  character values (entries lie in `ℚ(ζ)`, §2.1) and clears `σ`;
  `R_d` (`p^{-d}Z_{(p)}`, (2.4), reusing `Paqbr83C1.InLocal83C1`)
  passes from components to `σ` via (2.3), is invariant under the
  channel factor `q` of Lemma 2.3 (`q` a unit in `Z_{(p)}`), and
  weakens with `d`;
* repeated frequencies (2.7): for multiplicity `c_z`, `c_z σ ≤ 1`,
  with equality iff the (unnormalized) indicator row of `I_z` is
  fixed by `P`, i.e. `z` saturated; `P = I` forces `σ = 1` and every
  occurring frequency multiplicity `1` (Lemma 2.4 tail); `P = 0`
  forces `w = 0` (§2.1);
* §3.1 block step: a block-diagonal projection restricts to an
  orthogonal projection `P(F_β,w)` on each column block;
* diagonal phases (§2.2 (2.5) mechanism): phasing every row by a unit
  diagonal conjugates `P` by that diagonal and preserves
  orthogonal-projection-ness and row inner products.

## Residual (exact, not assumed)

Lemma 2.2 (least coset / `F[L] = 0`), the §2.2 coset change of
ambient group as a component correspondence, Lemma 2.3's column
matching + `q`-channel Fourier splitting (only its weight factor
`w_s(C') = q·w(C)` denominator step is here), Lemma 2.4's induction
producing `w(C) = q^{-r_C}σ`, Lemma 2.5's cyclotomic fixed-row
argument, Lemma 3.1's induction and Lemma 3.2.  No supply `Prop`
packages any of these; `hTwoPrimary'` is not claimed.
-/

namespace Paqbr87B1

open Finset Matrix

/-! ## Character rows and the weighted projection (2.1)–(2.2) -/

/-- Character row `u_x = (ζ^{x z_ξ})_{ξ ∈ I}` (paper §2.1).  The
frequency list `z : I → ℤ` is indexed: repeated values keep distinct
indices. -/
noncomputable def charRow {I : Type*} (ζ : ℂ) (z : I → ℤ) (x : ℤ) :
    I → ℂ :=
  fun ξ => ζ ^ (x * z ξ)

/-- Row inner product `a b^* = ∑_ξ a_ξ conj(b_ξ)` (paper's
`u_x u_y^*`). -/
noncomputable def rowInner {I : Type*} [Fintype I] (a b : I → ℂ) : ℂ :=
  ∑ ξ, a ξ * star (b ξ)

/-- Outer product `a^* a` as an `I × I` matrix. -/
noncomputable def outerRow {I : Type*} (a : I → ℂ) : Matrix I I ℂ :=
  Matrix.of fun ξ η => star (a ξ) * a η

/-- **(2.1)** `P(F,w) = ∑_x w(x) u_x^* u_x`: finite point set `X`
(paper `Z_n`) with representatives `pos`, rational weights `w`. -/
noncomputable def weightProj {I X : Type*} [Fintype X] (ζ : ℂ)
    (z : I → ℤ) (pos : X → ℤ) (w : X → ℚ) : Matrix I I ℂ :=
  ∑ x, (w x : ℂ) • outerRow (charRow ζ z (pos x))

/-- Total weight `σ = w(Z_n)` (paper §2.1). -/
def totalWeight {X : Type*} [Fintype X] (w : X → ℚ) : ℚ := ∑ x, w x

theorem weightProj_apply {I X : Type*} [Fintype X] (ζ : ℂ) (z : I → ℤ)
    (pos : X → ℤ) (w : X → ℚ) (ξ η : I) :
    weightProj ζ z pos w ξ η
      = ∑ x, (w x : ℂ) * (star (ζ ^ (pos x * z ξ)) * ζ ^ (pos x * z η)) := by
  simp [weightProj, outerRow, charRow, Matrix.sum_apply]

theorem star_zpow_unit {ζ : ℂ} (hstar : star ζ = ζ⁻¹) (k : ℤ) :
    star (ζ ^ k) = ζ ^ (-k) := by
  have hstar' : starRingEnd ℂ ζ = ζ⁻¹ := hstar
  have h : starRingEnd ℂ (ζ ^ k) = ζ ^ (-k) := by
    rw [map_zpow₀, hstar', _root_.inv_zpow, ← _root_.zpow_neg]
  exact h

/-- **(2.2) entry formula**: `P_ξη = ∑_x w(x) ζ^{x(z_η - z_ξ)}` for a
unit root `ζ` (`star ζ = ζ⁻¹`, `ζ ≠ 0`). -/
theorem weightProj_entry {I X : Type*} [Fintype X] {ζ : ℂ} (hζ : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (pos : X → ℤ) (w : X → ℚ)
    (ξ η : I) :
    weightProj ζ z pos w ξ η
      = ∑ x, (w x : ℂ) * ζ ^ (pos x * (z η - z ξ)) := by
  rw [weightProj_apply]
  apply Finset.sum_congr rfl
  intro x _
  rw [star_zpow_unit hstar, ← zpow_add₀ hζ]
  have hexp : -(pos x * z ξ) + pos x * z η = pos x * (z η - z ξ) := by
    ring
  rw [hexp]

/-- `P(F,w)` is exactly Batch83 C1's `gramProj83C1` (same entries);
this is the type-aligned reuse point for its `R_d`/component lemmas. -/
theorem weightProj_eq_gramProj {I X : Type*} [Fintype X] {ζ : ℂ}
    (hζ : ζ ≠ 0) (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (pos : X → ℤ)
    (w : X → ℚ) :
    weightProj ζ z pos w = Paqbr83C1.gramProj83C1 z pos ζ w := by
  ext ξ η
  rw [weightProj_entry hζ hstar]
  rfl

/-- Diagonal entry `P_ξξ = σ` (paper §2.1). -/
theorem weightProj_diag {I X : Type*} [Fintype X] {ζ : ℂ} (hζ : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (pos : X → ℤ) (w : X → ℚ)
    (ξ : I) :
    weightProj ζ z pos w ξ ξ = (totalWeight w : ℂ) := by
  rw [weightProj_entry hζ hstar]
  simp [totalWeight, Rat.cast_sum]

/-- `P(F,w)` is hermitian for a unit root and rational weights. -/
theorem weightProj_conjTranspose {I X : Type*} [Fintype X] {ζ : ℂ}
    (hζ : ζ ≠ 0) (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (pos : X → ℤ)
    (w : X → ℚ) :
    (weightProj ζ z pos w)ᴴ = weightProj ζ z pos w := by
  ext ξ η
  simp only [Matrix.conjTranspose_apply]
  rw [weightProj_entry hζ hstar, weightProj_entry hζ hstar, star_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [star_mul, star_zpow_unit hstar]
  have hw : star ((w x : ℂ)) = (w x : ℂ) := by simp
  rw [hw, mul_comm]
  congr 1
  congr 1
  ring

/-- Orthogonal projection in the paper's sense: `P = P^* = P²` (§2.1).
This is a hypothesis on the actual matrix, never a packaged supply. -/
def IsOrthProj {I : Type*} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℂ) : Prop :=
  Pᴴ = P ∧ P * P = P

/-- Row-times-matrix `vP`. -/
noncomputable def rowMul {I : Type*} [Fintype I] (v : I → ℂ)
    (P : Matrix I I ℂ) : I → ℂ :=
  fun η => ∑ ξ, v ξ * P ξ η

theorem rowMul_add {I : Type*} [Fintype I] (a b : I → ℂ)
    (P : Matrix I I ℂ) :
    rowMul (a + b) P = rowMul a P + rowMul b P := by
  funext η
  simp [rowMul, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem rowMul_sub {I : Type*} [Fintype I] (a b : I → ℂ)
    (P : Matrix I I ℂ) :
    rowMul (a - b) P = rowMul a P - rowMul b P := by
  funext η
  simp [rowMul, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem rowMul_smul {I : Type*} [Fintype I] (c : ℂ) (a : I → ℂ)
    (P : Matrix I I ℂ) :
    rowMul (c • a) P = c • rowMul a P := by
  funext η
  simp [rowMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ξ _
  ring

theorem rowMul_sum {I J : Type*} [Fintype I] (s : Finset J)
    (a : J → I → ℂ) (P : Matrix I I ℂ) :
    rowMul (∑ j ∈ s, a j) P = ∑ j ∈ s, rowMul (a j) P := by
  classical
  induction s using Finset.induction with
  | empty => funext η; simp [rowMul]
  | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, rowMul_add, ih]

theorem rowMul_zero_matrix {I : Type*} [Fintype I] (a : I → ℂ) :
    rowMul a (0 : Matrix I I ℂ) = 0 := by
  funext η
  simp [rowMul]

/-- `(vP)Q = v(PQ)`. -/
theorem rowMul_assoc {I : Type*} [Fintype I] (v : I → ℂ)
    (P Q : Matrix I I ℂ) :
    rowMul (rowMul v P) Q = rowMul v (P * Q) :=
  Matrix.vecMul_vecMul v P Q

/-! ## Row inner product algebra -/

theorem rowInner_add_left {I : Type*} [Fintype I] (a b c : I → ℂ) :
    rowInner (a + b) c = rowInner a c + rowInner b c := by
  simp [rowInner, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem rowInner_sub_left {I : Type*} [Fintype I] (a b c : I → ℂ) :
    rowInner (a - b) c = rowInner a c - rowInner b c := by
  simp [rowInner, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem rowInner_add_right {I : Type*} [Fintype I] (a b c : I → ℂ) :
    rowInner a (b + c) = rowInner a b + rowInner a c := by
  simp [rowInner, Pi.add_apply, star_add, mul_add, Finset.sum_add_distrib]

theorem rowInner_sub_right {I : Type*} [Fintype I] (a b c : I → ℂ) :
    rowInner a (b - c) = rowInner a b - rowInner a c := by
  simp [rowInner, Pi.sub_apply, star_sub, mul_sub, Finset.sum_sub_distrib]

theorem rowInner_smul_left {I : Type*} [Fintype I] (c : ℂ) (a b : I → ℂ) :
    rowInner (c • a) b = c * rowInner a b := by
  simp [rowInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ξ _
  ring

theorem rowInner_smul_right {I : Type*} [Fintype I] (c : ℂ) (a b : I → ℂ) :
    rowInner a (c • b) = star c * rowInner a b := by
  simp [rowInner, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ξ _
  ring

theorem rowInner_sum_left {I J : Type*} [Fintype I] (s : Finset J)
    (a : J → I → ℂ) (b : I → ℂ) :
    rowInner (∑ j ∈ s, a j) b = ∑ j ∈ s, rowInner (a j) b := by
  classical
  induction s using Finset.induction with
  | empty => simp [rowInner]
  | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj,
        rowInner_add_left, ih]

theorem rowInner_sum_right {I J : Type*} [Fintype I] (s : Finset J)
    (a : I → ℂ) (b : J → I → ℂ) :
    rowInner a (∑ j ∈ s, b j) = ∑ j ∈ s, rowInner a (b j) := by
  classical
  induction s using Finset.induction with
  | empty => simp [rowInner]
  | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj,
        rowInner_add_right, ih]

theorem rowInner_zero_left {I : Type*} [Fintype I] (b : I → ℂ) :
    rowInner (0 : I → ℂ) b = 0 := by simp [rowInner]

theorem rowInner_zero_right {I : Type*} [Fintype I] (a : I → ℂ) :
    rowInner a (0 : I → ℂ) = 0 := by simp [rowInner]

/-- `⟨a,b⟩ = conj ⟨b,a⟩`. -/
theorem rowInner_star_symm {I : Type*} [Fintype I] (a b : I → ℂ) :
    rowInner a b = star (rowInner b a) := by
  simp [rowInner, star_sum, star_mul]

/-- `⟨a,a⟩ = ∑_ξ |a_ξ|²` as a complex number. -/
theorem rowInner_self {I : Type*} [Fintype I] (a : I → ℂ) :
    rowInner a a = ∑ ξ, (Complex.normSq (a ξ) : ℂ) := by
  apply Finset.sum_congr rfl
  intro ξ _
  simp [Complex.normSq_eq_conj_mul_self, mul_comm]

theorem rowInner_self_eq_zero_iff {I : Type*} [Fintype I] (a : I → ℂ) :
    rowInner a a = 0 ↔ a = 0 := by
  rw [rowInner_self]
  constructor
  · intro h
    have h' : (∑ ξ, Complex.normSq (a ξ) : ℝ) = 0 := by
      have := congrArg Complex.re h
      simpa using this
    funext ξ
    have hξ : Complex.normSq (a ξ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun ξ _ => Complex.normSq_nonneg (a ξ))).mp h' ξ (Finset.mem_univ ξ)
    simp at hξ
    exact hξ
  · intro h
    simp [h]

/-- Adjoint identity `⟨vP, b⟩ = ⟨v, bP^*⟩`. -/
theorem rowInner_rowMul {I : Type*} [Fintype I] (v b : I → ℂ)
    (P : Matrix I I ℂ) :
    rowInner (rowMul v P) b = rowInner v (rowMul b Pᴴ) := by
  simp only [rowInner, rowMul, Matrix.conjTranspose_apply, Finset.sum_mul,
    Finset.mul_sum, star_sum, star_mul, star_star]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ξ _
  apply Finset.sum_congr rfl
  intro η _
  ring

/-- For a hermitian `P`, `⟨vP,b⟩ = ⟨v,bP⟩`. -/
theorem rowInner_rowMul_of_hermitian {I : Type*} [Fintype I]
    {P : Matrix I I ℂ} (hP : Pᴴ = P) (v b : I → ℂ) :
    rowInner (rowMul v P) b = rowInner v (rowMul b P) := by
  rw [rowInner_rowMul, hP]

/-! ## Row-span projection equation, kernel, fixed rows (§2.1) -/

/-- **Row-span expansion**: `vP(F,w) = ∑_x w(x)⟨v,u_x⟩ u_x`.  In
particular `vP` lies in the span of the character rows. -/
theorem rowMul_weightProj {I X : Type*} [Fintype I] [Fintype X]
    (ζ : ℂ) (z : I → ℤ) (pos : X → ℤ) (w : X → ℚ) (v : I → ℂ) :
    rowMul v (weightProj ζ z pos w)
      = ∑ x, ((w x : ℂ) * rowInner v (charRow ζ z (pos x)))
          • charRow ζ z (pos x) := by
  funext η
  simp only [rowMul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    charRow, weightProj_apply, rowInner, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro ξ _
  ring

/-- **Quadratic form** (§2.1): `⟨vP,v⟩ = ∑_x w(x)|⟨v,u_x⟩|²`. -/
theorem rowInner_rowMul_weightProj_self {I X : Type*} [Fintype I]
    [Fintype X] (ζ : ℂ) (z : I → ℤ) (pos : X → ℤ) (w : X → ℚ)
    (v : I → ℂ) :
    rowInner (rowMul v (weightProj ζ z pos w)) v
      = ∑ x, (w x : ℂ)
          * (Complex.normSq (rowInner v (charRow ζ z (pos x))) : ℂ) := by
  rw [rowMul_weightProj, rowInner_sum_left]
  apply Finset.sum_congr rfl
  intro x _
  rw [rowInner_smul_left, rowInner_star_symm (charRow ζ z (pos x)) v]
  have h : rowInner v (charRow ζ z (pos x))
        * star (rowInner v (charRow ζ z (pos x)))
      = (Complex.normSq (rowInner v (charRow ζ z (pos x))) : ℂ) := by
    simp [Complex.normSq_eq_conj_mul_self, mul_comm]
  calc (w x : ℂ) * rowInner v (charRow ζ z (pos x))
        * star (rowInner v (charRow ζ z (pos x)))
      = (w x : ℂ) * (rowInner v (charRow ζ z (pos x))
          * star (rowInner v (charRow ζ z (pos x)))) := by ring
    _ = _ := by rw [h]

/-- **Kernel characterization** (§2.1 `ker P = V^⊥`, row form):
`vP = 0` iff `v` is orthogonal to every support row.  Uses only
`w ≥ 0` and the quadratic form — no rank hypothesis. -/
theorem rowMul_weightProj_eq_zero_iff {I X : Type*} [Fintype I]
    [Fintype X] (ζ : ℂ) (z : I → ℤ) (pos : X → ℤ) {w : X → ℚ}
    (hw : ∀ x, 0 ≤ w x) (v : I → ℂ) :
    rowMul v (weightProj ζ z pos w) = 0
      ↔ ∀ x, w x ≠ 0 → rowInner v (charRow ζ z (pos x)) = 0 := by
  constructor
  · intro hv x hx
    have hquad := rowInner_rowMul_weightProj_self ζ z pos w v
    rw [hv, rowInner_zero_left] at hquad
    have hreal : (∑ x, (w x : ℝ)
        * Complex.normSq (rowInner v (charRow ζ z (pos x)))) = 0 := by
      have hre := congrArg Complex.re hquad.symm
      simp only [Complex.zero_re] at hre
      rw [Complex.re_sum] at hre
      rw [← hre]
      apply Finset.sum_congr rfl
      intro y _
      simp
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun y _ => mul_nonneg (by exact_mod_cast hw y)
        (Complex.normSq_nonneg _))).mp
      hreal x (Finset.mem_univ x)
    rcases mul_eq_zero.mp hterm with h | h
    · exact absurd (by exact_mod_cast h) hx
    · exact Complex.normSq_eq_zero.mp h
  · intro hv
    rw [rowMul_weightProj]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : w x = 0
    · simp [hx]
    · simp [hv x hx]

/-- **Fixed support rows** (§2.1): if `P(F,w)` is an orthogonal
projection and `w x ≠ 0`, then `u_x P = u_x`. -/
theorem charRow_fixed_of_mem_supp {I X : Type*} [Fintype I]
    [DecidableEq I] [Fintype X] (ζ : ℂ) (z : I → ℤ) (pos : X → ℤ)
    {w : X → ℚ} (hw : ∀ x, 0 ≤ w x)
    (hP : IsOrthProj (weightProj ζ z pos w)) {x : X} (hx : w x ≠ 0) :
    rowMul (charRow ζ z (pos x)) (weightProj ζ z pos w)
      = charRow ζ z (pos x) := by
  set P := weightProj ζ z pos w with hPdef
  set u := charRow ζ z (pos x) with hudef
  set r := u - rowMul u P with hrdef
  have hrP : rowMul r P = 0 := by
    rw [hrdef, rowMul_sub, rowMul_assoc, hP.2, sub_self]
  have horth : ∀ y, w y ≠ 0 →
      rowInner r (charRow ζ z (pos y)) = 0 :=
    (rowMul_weightProj_eq_zero_iff ζ z pos hw r).mp hrP
  have hrr : rowInner r r = 0 := by
    have hexp : rowMul u P
        = ∑ y, ((w y : ℂ) * rowInner u (charRow ζ z (pos y)))
            • charRow ζ z (pos y) := rowMul_weightProj ζ z pos w u
    have : rowInner r r
        = rowInner r u - ∑ y, star ((w y : ℂ)
            * rowInner u (charRow ζ z (pos y)))
            * rowInner r (charRow ζ z (pos y)) := by
      nth_rewrite 2 [hrdef]
      rw [rowInner_sub_right, hexp, rowInner_sum_right]
      congr 1
      apply Finset.sum_congr rfl
      intro y _
      rw [rowInner_smul_right]
    have hsum : (∑ y, star ((w y : ℂ)
          * rowInner u (charRow ζ z (pos y)))
          * rowInner r (charRow ζ z (pos y))) = 0 := by
      apply Finset.sum_eq_zero
      intro y _
      by_cases hy : w y = 0
      · simp [hy]
      · simp [horth y hy]
    rw [this, horth x hx, hsum, sub_zero]
  have hr0 : r = 0 := (rowInner_self_eq_zero_iff r).mp hrr
  have : u = rowMul u P := by
    have h := sub_eq_zero.mp hr0
    exact h
  exact this.symm

/-- Every row in the span of support rows is fixed by `P` (§2.1:
restriction of `P` to its range `V` is the identity). -/
theorem fixed_of_span_support {I X : Type*} [Fintype I] [DecidableEq I]
    [Fintype X] (ζ : ℂ) (z : I → ℤ) (pos : X → ℤ) {w : X → ℚ}
    (hw : ∀ x, 0 ≤ w x) (hP : IsOrthProj (weightProj ζ z pos w))
    {s : Finset X} (hs : ∀ x ∈ s, w x ≠ 0) (c : X → ℂ) :
    rowMul (∑ x ∈ s, c x • charRow ζ z (pos x)) (weightProj ζ z pos w)
      = ∑ x ∈ s, c x • charRow ζ z (pos x) := by
  rw [rowMul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [rowMul_smul, charRow_fixed_of_mem_supp ζ z pos hw hP (hs x hx)]


/-! ## Row graph components and orthogonality (§2.1, Lemma 2.1) -/

/-- Row-graph adjacency: distinct points with nonzero row inner
product (paper §2.1 graph on `supp w`; stated for all points, the
support restriction is in the hypotheses where used). -/
def RowAdj87 {I X : Type*} [Fintype I] (ζ : ℂ) (z : I → ℤ)
    (pos : X → ℤ) (x y : X) : Prop :=
  x ≠ y ∧ rowInner (charRow ζ z (pos x)) (charRow ζ z (pos y)) ≠ 0

/-- Connected-component relation of the row graph. -/
def RowComp87 {I X : Type*} [Fintype I] (ζ : ℂ) (z : I → ℤ)
    (pos : X → ℤ) (x y : X) : Prop :=
  Relation.ReflTransGen (RowAdj87 ζ z pos) x y

/-- **(2.2) row inner product**: `u_x u_y^* = ∑_ξ ζ^{(x-y)z_ξ}`
(the mask value `M_F(ζ^{x-y})`). -/
theorem rowInner_charRow {I X : Type*} [Fintype I] {ζ : ℂ} (hζ : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (pos : X → ℤ) (x y : X) :
    rowInner (charRow ζ z (pos x)) (charRow ζ z (pos y))
      = ∑ ξ, ζ ^ ((pos x - pos y) * z ξ) := by
  apply Finset.sum_congr rfl
  intro ξ _
  simp only [charRow]
  rw [star_zpow_unit hstar, ← zpow_add₀ hζ]
  congr 1
  ring

/-- Our adjacency is Batch83 C1's `RowAdj83C1` (type-aligned reuse). -/
theorem rowAdj87_iff {I X : Type*} [Fintype I] {ζ : ℂ} (hζ : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (pos : X → ℤ) (x y : X) :
    RowAdj87 ζ z pos x y ↔ Paqbr83C1.RowAdj83C1 z pos ζ x y := by
  unfold RowAdj87 Paqbr83C1.RowAdj83C1
  rw [rowInner_charRow hζ hstar]

/-- **Component orthogonality** (§2.1): distinct points in different
row-graph components have orthogonal character rows. -/
theorem rowInner_eq_zero_of_not_comp {I X : Type*} [Fintype I]
    (ζ : ℂ) (z : I → ℤ) (pos : X → ℤ) {x y : X} (hxy : x ≠ y)
    (hcomp : ¬ RowComp87 ζ z pos x y) :
    rowInner (charRow ζ z (pos x)) (charRow ζ z (pos y)) = 0 := by
  by_contra hne
  exact hcomp (Relation.ReflTransGen.single ⟨hxy, hne⟩)

/-- `u_x u_x^* = f = |I|` (paper Lemma 2.1 proof, `f > 0`). -/
theorem rowInner_charRow_self {I X : Type*} [Fintype I] {ζ : ℂ}
    (hζ : ζ ≠ 0) (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (pos : X → ℤ)
    (x : X) :
    rowInner (charRow ζ z (pos x)) (charRow ζ z (pos x))
      = (Fintype.card I : ℂ) := by
  rw [rowInner_charRow hζ hstar]
  simp

/-- `P(F,·)` is linear in the weights (Lemma 2.1, first step),
via the identification with `gramProj83C1`. -/
theorem weightProj_add {I X : Type*} [Fintype X] {ζ : ℂ} (hζ : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (pos : X → ℤ) (w₁ w₂ : X → ℚ) :
    weightProj ζ z pos (w₁ + w₂)
      = weightProj ζ z pos w₁ + weightProj ζ z pos w₂ := by
  rw [weightProj_eq_gramProj hζ hstar, weightProj_eq_gramProj hζ hstar,
    weightProj_eq_gramProj hζ hstar]
  exact Paqbr83C1.gramProj_add83C1 z pos ζ w₁ w₂

theorem weightProj_zero {I X : Type*} [Fintype X] (ζ : ℂ) (z : I → ℤ)
    (pos : X → ℤ) :
    weightProj ζ z pos (0 : X → ℚ) = 0 := by
  simp [weightProj]

/-- Finite linearity: `P(F,∑wᵢ) = ∑P(F,wᵢ)` (Lemma 2.1). -/
theorem weightProj_sum {I X J : Type*} [Fintype X] {ζ : ℂ} (hζ : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (pos : X → ℤ) (s : Finset J)
    (w : J → X → ℚ) :
    weightProj ζ z pos (∑ j ∈ s, w j)
      = ∑ j ∈ s, weightProj ζ z pos (w j) := by
  classical
  induction s using Finset.induction with
  | empty => simp [weightProj_zero]
  | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj,
        weightProj_add hζ hstar, ih]

/-- A pairwise-orthogonal family of orthogonal projections sums to
an orthogonal projection (Lemma 2.1: `(∑Pᵢ)² = ∑Pᵢ`). -/
theorem sum_isOrthProj {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {P : J → Matrix I I ℂ}
    (hP : ∀ j, IsOrthProj (P j))
    (hort : ∀ i j, i ≠ j → P i * P j = 0) :
    IsOrthProj (∑ j, P j) := by
  constructor
  · rw [Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact (hP j).1
  · rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · exact (hP i).2
    · intro j _ hji
      exact hort i j (Ne.symm hji)
    · simp

/-- **Lemma 2.1 cross-orthogonality**: if `P(F,w₁)`, `P(F,w₂)` are
orthogonal projections with `P₁P₂ = 0`, support rows of one are
orthogonal to support rows of the other. -/
theorem cross_rowInner_eq_zero {I X : Type*} [Fintype I] [DecidableEq I]
    [Fintype X] (ζ : ℂ) (z : I → ℤ) (pos : X → ℤ) {w₁ w₂ : X → ℚ}
    (hw₁ : ∀ x, 0 ≤ w₁ x) (hw₂ : ∀ x, 0 ≤ w₂ x)
    (hP₁ : IsOrthProj (weightProj ζ z pos w₁))
    (hP₂ : IsOrthProj (weightProj ζ z pos w₂))
    (hort : weightProj ζ z pos w₁ * weightProj ζ z pos w₂ = 0)
    {x y : X} (hx : w₁ x ≠ 0) (hy : w₂ y ≠ 0) :
    rowInner (charRow ζ z (pos x)) (charRow ζ z (pos y)) = 0 := by
  set P := weightProj ζ z pos w₁ with hPdef
  set Q := weightProj ζ z pos w₂ with hQdef
  have hQP : Q * P = 0 := by
    have h := congrArg Matrix.conjTranspose hort
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero] at h
    rw [hP₁.1, hP₂.1] at h
    exact h
  have hfix₁ := charRow_fixed_of_mem_supp ζ z pos hw₁ hP₁ hx
  have hfix₂ := charRow_fixed_of_mem_supp ζ z pos hw₂ hP₂ hy
  calc rowInner (charRow ζ z (pos x)) (charRow ζ z (pos y))
      = rowInner (rowMul (charRow ζ z (pos x)) P)
          (rowMul (charRow ζ z (pos y)) Q) := by
        rw [hfix₁, hfix₂]
    _ = rowInner (charRow ζ z (pos x))
          (rowMul (rowMul (charRow ζ z (pos y)) Q) P) := by
        rw [rowInner_rowMul_of_hermitian hP₁.1]
    _ = rowInner (charRow ζ z (pos x))
          (rowMul (charRow ζ z (pos y)) (Q * P)) := by
        rw [rowMul_assoc]
    _ = 0 := by rw [hQP, rowMul_zero_matrix, rowInner_zero_right]

/-- **Lemma 2.1 disjoint supports**: under the same hypotheses the
supports are disjoint (using `u_x u_x^* = |I| > 0`). -/
theorem supports_disjoint {I X : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] [Fintype X] {ζ : ℂ} (hζ : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (pos : X → ℤ) {w₁ w₂ : X → ℚ}
    (hw₁ : ∀ x, 0 ≤ w₁ x) (hw₂ : ∀ x, 0 ≤ w₂ x)
    (hP₁ : IsOrthProj (weightProj ζ z pos w₁))
    (hP₂ : IsOrthProj (weightProj ζ z pos w₂))
    (hort : weightProj ζ z pos w₁ * weightProj ζ z pos w₂ = 0)
    (x : X) : ¬ (w₁ x ≠ 0 ∧ w₂ x ≠ 0) := by
  rintro ⟨hx, hy⟩
  have h0 := cross_rowInner_eq_zero ζ z pos hw₁ hw₂ hP₁ hP₂ hort hx hy
  rw [rowInner_charRow_self hζ hstar] at h0
  have hcard : 0 < Fintype.card I := Fintype.card_pos
  exact (by exact_mod_cast hcard.ne' : (Fintype.card I : ℂ) ≠ 0) h0

/-- No row-graph edge between the two supports (Lemma 2.1 graph
disjoint union, edge part). -/
theorem not_rowAdj_of_cross {I X : Type*} [Fintype I] [DecidableEq I]
    [Fintype X] (ζ : ℂ) (z : I → ℤ) (pos : X → ℤ) {w₁ w₂ : X → ℚ}
    (hw₁ : ∀ x, 0 ≤ w₁ x) (hw₂ : ∀ x, 0 ≤ w₂ x)
    (hP₁ : IsOrthProj (weightProj ζ z pos w₁))
    (hP₂ : IsOrthProj (weightProj ζ z pos w₂))
    (hort : weightProj ζ z pos w₁ * weightProj ζ z pos w₂ = 0)
    {x y : X} (hx : w₁ x ≠ 0) (hy : w₂ y ≠ 0) :
    ¬ RowAdj87 ζ z pos x y := by
  intro hadj
  exact hadj.2 (cross_rowInner_eq_zero ζ z pos hw₁ hw₂ hP₁ hP₂ hort hx hy)

/-! ## Repeated frequencies and saturation (2.7) -/

/-- Multiplicity `c_z = |I_z|` of a frequency value (§2.4). -/
def freqMult {I : Type*} [Fintype I] (z : I → ℤ) (z₀ : ℤ) : ℕ :=
  (Finset.univ.filter (fun ξ => z ξ = z₀)).card

/-- Unnormalized indicator row of `I_z` (paper's `√c_z e_z`). -/
noncomputable def freqIndicator {I : Type*} (z : I → ℤ) (z₀ : ℤ) :
    I → ℂ :=
  fun ξ => if z ξ = z₀ then 1 else 0

theorem rowInner_freqIndicator_self {I : Type*} [Fintype I]
    (z : I → ℤ) (z₀ : ℤ) :
    rowInner (freqIndicator z z₀) (freqIndicator z z₀)
      = (freqMult z z₀ : ℂ) := by
  classical
  calc rowInner (freqIndicator z z₀) (freqIndicator z z₀)
      = ∑ ξ, if z ξ = z₀ then (1 : ℂ) else 0 := by
        unfold rowInner
        apply Finset.sum_congr rfl
        intro ξ _
        by_cases h : z ξ = z₀ <;> simp [freqIndicator, h]
    _ = ∑ ξ ∈ Finset.univ.filter (fun ξ => z ξ = z₀), (1 : ℂ) :=
        (Finset.sum_filter _ _).symm
    _ = (freqMult z z₀ : ℂ) := by simp [freqMult]

/-- Entries between equal frequencies are `σ` (§2.4:
`P_ξη = σ` for `ξ,η ∈ I_z`, from (2.2)). -/
theorem weightProj_apply_of_freq_eq {I X : Type*} [Fintype X] {ζ : ℂ}
    (hζ : ζ ≠ 0) (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (pos : X → ℤ)
    (w : X → ℚ) {ξ η : I} (h : z ξ = z η) :
    weightProj ζ z pos w ξ η = (totalWeight w : ℂ) := by
  rw [weightProj_entry hζ hstar]
  simp [totalWeight, Rat.cast_sum, h]

theorem rowInner_rowMul_freqIndicator {I X : Type*} [Fintype I]
    [Fintype X] {ζ : ℂ} (hζ : ζ ≠ 0) (hstar : star ζ = ζ⁻¹)
    (z : I → ℤ) (pos : X → ℤ) (w : X → ℚ) (z₀ : ℤ) :
    rowInner (rowMul (freqIndicator z z₀) (weightProj ζ z pos w))
        (freqIndicator z z₀)
      = (((freqMult z z₀ : ℚ) ^ 2 * totalWeight w : ℚ) : ℂ) := by
  classical
  set A := Finset.univ.filter (fun ξ => z ξ = z₀) with hA
  have hξ : ∀ η : I, (∑ ξ, freqIndicator z z₀ ξ
        * weightProj ζ z pos w ξ η)
      = ∑ ξ ∈ A, weightProj ζ z pos w ξ η := by
    intro η
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro ξ _
    by_cases h : z ξ = z₀ <;> simp [freqIndicator, h]
  have hmain : rowInner (rowMul (freqIndicator z z₀)
        (weightProj ζ z pos w)) (freqIndicator z z₀)
      = ∑ η ∈ A, ∑ ξ ∈ A, weightProj ζ z pos w ξ η := by
    simp only [rowInner, rowMul]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro η _
    by_cases h : z η = z₀
    · rw [hξ η]
      simp [freqIndicator, h]
    · simp [freqIndicator, h]
  rw [hmain]
  have hentry : ∀ η ∈ A, ∀ ξ ∈ A,
      weightProj ζ z pos w ξ η = (totalWeight w : ℂ) := by
    intro η hη ξ hξ'
    simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hη hξ'
    exact weightProj_apply_of_freq_eq hζ hstar z pos w (by rw [hξ', hη])
  rw [Finset.sum_congr rfl (fun η hη =>
    Finset.sum_congr rfl (fun ξ hξ' => hentry η hη ξ hξ'))]
  simp [freqMult, hA, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Norm defect of a row under a projection:
`‖a - aP‖² = ‖a‖² - ⟨aP,a⟩` (paper (2.7) second identity, for
`I - P`). -/
theorem rowInner_sub_rowMul_self {I : Type*} [Fintype I]
    [DecidableEq I] {P : Matrix I I ℂ} (hP : IsOrthProj P) (a : I → ℂ) :
    rowInner (a - rowMul a P) (a - rowMul a P)
      = rowInner a a - rowInner (rowMul a P) a := by
  have h1 : rowInner a (rowMul a P) = rowInner (rowMul a P) a :=
    (rowInner_rowMul_of_hermitian hP.1 a a).symm
  have h2 : rowInner (rowMul a P) (rowMul a P)
      = rowInner (rowMul a P) a := by
    rw [← rowInner_rowMul_of_hermitian hP.1 (rowMul a P) a,
      rowMul_assoc, hP.2]
  rw [rowInner_sub_left, rowInner_sub_right, rowInner_sub_right, h1, h2]
  ring

/-- **(2.7) saturation bound**: `c_z σ ≤ 1` for an occurring
frequency of a weighted orthogonal projection. -/
theorem freqMult_mul_totalWeight_le_one {I X : Type*} [Fintype I]
    [DecidableEq I] [Fintype X] {ζ : ℂ} (hζ : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (pos : X → ℤ) {w : X → ℚ}
    (hP : IsOrthProj (weightProj ζ z pos w)) {z₀ : ℤ}
    (hz₀ : 0 < freqMult z z₀) :
    (freqMult z z₀ : ℚ) * totalWeight w ≤ 1 := by
  set c : ℚ := (freqMult z z₀ : ℚ) with hc
  have hcpos : 0 < c := by rw [hc]; exact_mod_cast hz₀
  have hdiff := rowInner_sub_rowMul_self hP (freqIndicator z z₀)
  rw [rowInner_freqIndicator_self,
    rowInner_rowMul_freqIndicator hζ hstar] at hdiff
  have hnonneg : (0 : ℝ) ≤ ((c - c ^ 2 * totalWeight w : ℚ) : ℝ) := by
    have heq : ((c - c ^ 2 * totalWeight w : ℚ) : ℝ)
        = ∑ ξ, Complex.normSq
            ((freqIndicator z z₀
              - rowMul (freqIndicator z z₀) (weightProj ζ z pos w)) ξ) := by
      have hre := congrArg Complex.re hdiff
      rw [rowInner_self, Complex.re_sum] at hre
      simp at hre
      have hsum : (∑ ξ, Complex.normSq
            ((freqIndicator z z₀
              - rowMul (freqIndicator z z₀) (weightProj ζ z pos w)) ξ))
          = ∑ x, Complex.normSq (freqIndicator z z₀ x
              - rowMul (freqIndicator z z₀) (weightProj ζ z pos w) x) := rfl
      rw [hsum, hre, hc,
        show (freqMult z z₀ : ℂ) = ((freqMult z z₀ : ℝ) : ℂ) by
          norm_cast,
        ← Complex.ofReal_pow, Complex.ofReal_re]
      push_cast
      ring
    rw [heq]
    exact Finset.sum_nonneg (fun ξ _ => Complex.normSq_nonneg _)
  have hle : c ^ 2 * totalWeight w ≤ c := by
    have h : (0 : ℚ) ≤ c - c ^ 2 * totalWeight w := by
      exact_mod_cast hnonneg
    linarith
  have h2 : c * (c * totalWeight w) ≤ c * 1 := by
    nlinarith [hle]
  exact le_of_mul_le_mul_left h2 hcpos

/-- **(2.7) saturation iff**: `c_z σ = 1` iff the indicator row of
`I_z` is fixed by `P` (paper: `e_z P = e_z ↔ c_z σ = 1`). -/
theorem freqMult_mul_totalWeight_eq_one_iff {I X : Type*} [Fintype I]
    [DecidableEq I] [Fintype X] {ζ : ℂ} (hζ : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (pos : X → ℤ) {w : X → ℚ}
    (hP : IsOrthProj (weightProj ζ z pos w)) {z₀ : ℤ}
    (hz₀ : 0 < freqMult z z₀) :
    (freqMult z z₀ : ℚ) * totalWeight w = 1
      ↔ rowMul (freqIndicator z z₀) (weightProj ζ z pos w)
          = freqIndicator z z₀ := by
  set c : ℚ := (freqMult z z₀ : ℚ) with hc
  have hcpos : (0 : ℚ) < c := by rw [hc]; exact_mod_cast hz₀
  constructor
  · intro hsat
    have hdiff := rowInner_sub_rowMul_self hP (freqIndicator z z₀)
    rw [rowInner_freqIndicator_self,
      rowInner_rowMul_freqIndicator hζ hstar] at hdiff
    have hzero : ((c - c ^ 2 * totalWeight w : ℚ) : ℂ) = 0 := by
      have : c - c ^ 2 * totalWeight w = 0 := by
        have h' : c ^ 2 * totalWeight w = c := by
          calc c ^ 2 * totalWeight w = c * (c * totalWeight w) := by ring
            _ = c := by rw [hsat, mul_one]
        linarith
      simp [this]
    have hdiff2 : rowInner (freqIndicator z z₀
          - rowMul (freqIndicator z z₀) (weightProj ζ z pos w))
          (freqIndicator z z₀
          - rowMul (freqIndicator z z₀) (weightProj ζ z pos w))
        = ((c - c ^ 2 * totalWeight w : ℚ) : ℂ) := by
      rw [hdiff]
      push_cast [hc]
      ring
    rw [hzero] at hdiff2
    have hr0 : freqIndicator z z₀
        - rowMul (freqIndicator z z₀) (weightProj ζ z pos w) = 0 :=
      (rowInner_self_eq_zero_iff _).mp hdiff2
    exact (sub_eq_zero.mp hr0).symm
  · intro hfix
    have h := rowInner_rowMul_freqIndicator hζ hstar z pos w z₀
    rw [hfix, rowInner_freqIndicator_self] at h
    have hq : c ^ 2 * totalWeight w = c := by
      have h' : ((c ^ 2 * totalWeight w : ℚ) : ℂ) = (c : ℂ) := h.symm
      exact_mod_cast h'
    have h2 : c * (c * totalWeight w) = c * 1 := by
      nlinarith [hq]
    exact mul_left_cancel₀ hcpos.ne' h2

/-- `σ ≤ 1` for a weighted orthogonal projection with nonempty
frequency list (from (2.7) at any occurring frequency). -/
theorem totalWeight_le_one {I X : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] [Fintype X] {ζ : ℂ} (hζ : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (pos : X → ℤ) {w : X → ℚ}
    (hw : ∀ x, 0 ≤ w x) (hP : IsOrthProj (weightProj ζ z pos w)) :
    totalWeight w ≤ 1 := by
  obtain ⟨ξ₀⟩ := ‹Nonempty I›
  classical
  have hmult : 1 ≤ freqMult z (z ξ₀) := by
    unfold freqMult
    apply Finset.card_pos.mpr
    exact ⟨ξ₀, by simp⟩
  have hbound := freqMult_mul_totalWeight_le_one hζ hstar z pos hP
    (by omega : 0 < freqMult z (z ξ₀))
  have hσ : 0 ≤ totalWeight w :=
    Finset.sum_nonneg (fun x _ => hw x)
  have hc1 : (1 : ℚ) ≤ freqMult z (z ξ₀) := by exact_mod_cast hmult
  nlinarith [hbound, hσ, hc1]

/-- `P = 0` forces `w = 0` (§2.1, diagonal + nonnegativity). -/
theorem weight_eq_zero_of_weightProj_eq_zero {I X : Type*} [Fintype I]
    [Nonempty I] [Fintype X] {ζ : ℂ} (hζ : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (pos : X → ℤ) {w : X → ℚ}
    (hw : ∀ x, 0 ≤ w x) (hP : weightProj ζ z pos w = 0) :
    w = 0 := by
  obtain ⟨ξ₀⟩ := ‹Nonempty I›
  have hσ : totalWeight w = 0 := by
    have h := weightProj_diag hζ hstar z pos w ξ₀
    rw [hP] at h
    simp only [Matrix.zero_apply] at h
    exact_mod_cast h.symm
  funext x
  have := (Finset.sum_eq_zero_iff_of_nonneg
    (fun y _ => hw y)).mp hσ x (Finset.mem_univ x)
  simpa using this

/-- Identity projection forces `σ = 1` and multiplicity `1` at every
occurring frequency (Lemma 2.4 tail). -/
theorem freqMult_eq_one_of_weightProj_eq_one {I X : Type*} [Fintype I]
    [DecidableEq I] [Fintype X] {ζ : ℂ} (hζ : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (pos : X → ℤ) {w : X → ℚ}
    (hP : weightProj ζ z pos w = 1) {ξ₀ : I} :
    totalWeight w = 1 ∧ freqMult z (z ξ₀) = 1 := by
  classical
  have hσ : totalWeight w = 1 := by
    have h := weightProj_diag hζ hstar z pos w ξ₀
    rw [hP] at h
    simp only [Matrix.one_apply_eq] at h
    exact_mod_cast h.symm
  have hproj : IsOrthProj (weightProj ζ z pos w) := by
    rw [hP]
    constructor
    · simp
    · simp
  have hmult : 1 ≤ freqMult z (z ξ₀) := by
    unfold freqMult
    apply Finset.card_pos.mpr
    exact ⟨ξ₀, by simp⟩
  have hbound := freqMult_mul_totalWeight_le_one hζ hstar z pos hproj
    (by omega : 0 < freqMult z (z ξ₀))
  rw [hσ, mul_one] at hbound
  have hc1 : (freqMult z (z ξ₀) : ℚ) ≤ 1 := hbound
  have : freqMult z (z ξ₀) ≤ 1 := by exact_mod_cast hc1
  exact ⟨hσ, by omega⟩

/-! ## Rational denominators and `R_d` (§2.1 (2.3)–(2.4), Lemma 2.3 step) -/

/-- Common denominator of finitely many rational weights. -/
theorem exists_common_denom {X : Type*} [Fintype X] (w : X → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ x, ∃ m : ℤ, w x = m / D := by
  classical
  refine ⟨∏ x, (w x).den, Finset.prod_pos (fun x _ => (w x).den_pos), ?_⟩
  intro x
  refine ⟨(w x).num * ∏ y ∈ Finset.univ.erase x, ((w y).den : ℤ), ?_⟩
  have hD : ((∏ y, (w y).den : ℕ) : ℚ)
      = (w x).den * ∏ y ∈ Finset.univ.erase x, ((w y).den : ℚ) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun y => (w y).den)
      (Finset.mem_univ x)]
    push_cast
    ring
  have hden : ((w x).den : ℚ) ≠ 0 := by
    exact_mod_cast (w x).den_nz
  have hprod : (∏ y ∈ Finset.univ.erase x, ((w y).den : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr
      (fun y _ => by exact_mod_cast (w y).den_nz)
  calc w x = ((w x).num : ℚ) / (w x).den := (Rat.num_div_den (w x)).symm
    _ = ((w x).num * ∏ y ∈ Finset.univ.erase x, ((w y).den : ℤ) : ℤ)
          / ((∏ y, (w y).den : ℕ) : ℚ) := by
        rw [hD]
        push_cast
        field_simp

/-- **Denominator constraint on entries** (§2.1: entries in `ℚ(ζ)`):
one positive integer `D` clears all weights, hence `D·P_ξη` is an
integer combination of character values and `D` clears `σ`. -/
theorem exists_denom_clearing_entries {I X : Type*} [Fintype X]
    {ζ : ℂ} (hζ : ζ ≠ 0) (hstar : star ζ = ζ⁻¹) (z : I → ℤ)
    (pos : X → ℤ) (w : X → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ m : X → ℤ,
      (∀ x, w x = m x / D)
      ∧ (∀ ξ η, (D : ℂ) * weightProj ζ z pos w ξ η
          = ∑ x, (m x : ℂ) * ζ ^ (pos x * (z η - z ξ)))
      ∧ totalWeight w = (∑ x, m x) / D := by
  obtain ⟨D, hD, hm⟩ := exists_common_denom w
  choose m hm using hm
  refine ⟨D, hD, m, hm, ?_, ?_⟩
  · intro ξ η
    rw [weightProj_entry hζ hstar, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    have hwx : (D : ℂ) * (w x : ℂ) = (m x : ℂ) := by
      have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
      have : (D : ℚ) * w x = m x := by
        rw [hm x]
        field_simp
      have hcast := congrArg (fun q : ℚ => (q : ℂ)) this
      push_cast at hcast
      exact hcast
    calc (D : ℂ) * ((w x : ℂ) * ζ ^ (pos x * (z η - z ξ)))
        = ((D : ℂ) * (w x : ℂ)) * ζ ^ (pos x * (z η - z ξ)) := by ring
      _ = (m x : ℂ) * ζ ^ (pos x * (z η - z ξ)) := by rw [hwx]
  · unfold totalWeight
    rw [Int.cast_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x _
    rw [hm x]

/-- `R_d` on `F` in Batch83 C1's component form (2.4): every
row-graph component class has weight in `p^{-d}Z_{(p)}`.  (Classes
include zero-weight points, which contribute nothing, so this is the
paper's condition on `supp w` components.) -/
def SatisfiesRd87 {I X : Type*} [Fintype I] [Fintype X] (p d : ℕ)
    (ζ : ℂ) (z : I → ℤ) (pos : X → ℤ) (w : X → ℚ) : Prop :=
  ∀ x, Paqbr83C1.InLocal83C1 p d
    (∑ y ∈ Paqbr83C1.rowClass83C1 z pos ζ x, w y)

/-- **(2.3)+(2.4)**: `R_d` on components gives `σ ∈ p^{-d}Z_{(p)}`
(reusing Batch83 C1's component partition). -/
theorem totalWeight_inLocal_of_Rd {I X : Type*} [Fintype I] [Fintype X]
    [DecidableEq X] {p d : ℕ} (hp : p.Prime) {ζ : ℂ} (hζ : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (pos : X → ℤ) (w : X → ℚ)
    (hRd : SatisfiesRd87 p d ζ z pos w) :
    Paqbr83C1.InLocal83C1 p d (totalWeight w) := by
  unfold totalWeight
  exact Paqbr83C1.inLocal_total_of_components83C1 hp z pos hζ hstar w hRd

/-- A component weight is at most `σ` (nonnegative weights). -/
theorem componentWeight_le_total {I X : Type*} [Fintype I] [Fintype X]
    (ζ : ℂ) (z : I → ℤ) (pos : X → ℤ) {w : X → ℚ}
    (hw : ∀ x, 0 ≤ w x) (x : X) :
    (∑ y ∈ Paqbr83C1.rowClass83C1 z pos ζ x, w y) ≤ totalWeight w :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun y _ _ => hw y)

/-- `R_d` weakens with `d`: `p^{-d}Z_{(p)} ⊆ p^{-(d+1)}Z_{(p)}`
(paper §3, end of Lemma 3.2 proof step). -/
theorem inLocal_succ {p d : ℕ} (hp : p.Prime) {x : ℚ}
    (hx : Paqbr83C1.InLocal83C1 p d x) :
    Paqbr83C1.InLocal83C1 p (d + 1) x := by
  obtain ⟨m, b, hb, rfl⟩ := hx
  refine ⟨p * m, b, hb, ?_⟩
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hb' : (b : ℚ) ≠ 0 := by
    exact_mod_cast (by rintro rfl; exact hb (dvd_zero p))
  rw [pow_succ]
  field_simp
  push_cast
  ring

/-- **Lemma 2.3 denominator step**: the channel factor `q`
(`w_s(C') = q·w(C)`, `p ∤ q`) preserves `R_d`, since `q` is a unit
in `Z_{(p)}`. -/
theorem inLocal_mul_nat_iff {p d q : ℕ} (hp : p.Prime) (hq : ¬ p ∣ q)
    {t : ℚ} :
    Paqbr83C1.InLocal83C1 p d ((q : ℚ) * t)
      ↔ Paqbr83C1.InLocal83C1 p d t := by
  constructor
  · intro h
    have h' := Paqbr83C1.inLocal_div_nat83C1 hp hq h
    have hq' : (q : ℚ) ≠ 0 := by
      exact_mod_cast (by rintro rfl; exact hq (dvd_zero p))
    rwa [mul_div_cancel_left₀ t hq'] at h'
  · intro h
    have h' := Paqbr83C1.inLocal_mul_int83C1 (q := (q : ℤ)) h
    simpa using h'

/-! ## Block-diagonal restriction (Lemma 3.1 first step) -/

/-- Restricting `P(F,w)` to a column block `I_β` gives `P(F_β,w)`
(paper §3.1: `P[I_β,I_β] = P(F_β,w)`). -/
theorem submatrix_weightProj {I X B : Type*} [Fintype X] (ζ : ℂ)
    (z : I → ℤ) (pos : X → ℤ) (w : X → ℚ) (β : I → B) (β₀ : B) :
    (weightProj ζ z pos w).submatrix Subtype.val Subtype.val
      = weightProj ζ (fun ξ : {ξ // β ξ = β₀} => z ξ) pos w := by
  ext ⟨ξ, _⟩ ⟨η, _⟩
  simp [Matrix.submatrix_apply, weightProj_apply]

/-- **Lemma 3.1 block step**: a block-diagonal orthogonal projection
restricts to an orthogonal projection on each column block. -/
theorem isOrthProj_block {I X B : Type*} [Fintype I] [DecidableEq I]
    [DecidableEq B] [Fintype X] (ζ : ℂ) (z : I → ℤ) (pos : X → ℤ) (w : X → ℚ)
    (β : I → B) (β₀ : B)
    (hP : IsOrthProj (weightProj ζ z pos w))
    (hblock : ∀ ξ η, β ξ ≠ β η → weightProj ζ z pos w ξ η = 0) :
    IsOrthProj (weightProj ζ (fun ξ : {ξ // β ξ = β₀} => z ξ) pos w) := by
  classical
  rw [← submatrix_weightProj ζ z pos w β β₀]
  constructor
  · rw [Matrix.conjTranspose_submatrix, hP.1]
  · ext ⟨ξ, hξ⟩ ⟨η, hη⟩
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    have hfull : (∑ κ, weightProj ζ z pos w ξ κ
        * weightProj ζ z pos w κ η) = weightProj ζ z pos w ξ η := by
      have h := congrFun (congrFun hP.2 ξ) η
      simpa [Matrix.mul_apply] using h
    rw [← hfull]
    calc (∑ j : {κ // β κ = β₀}, weightProj ζ z pos w ξ j
          * weightProj ζ z pos w j η)
        = ∑ κ ∈ Finset.univ.filter (fun κ => β κ = β₀),
            weightProj ζ z pos w ξ κ * weightProj ζ z pos w κ η := by
          apply Finset.sum_bij (fun (j : {κ // β κ = β₀}) _ => j.val)
          · intro j _
            simp [j.2]
          · intro j _ j' _ h
            exact Subtype.ext h
          · intro κ hκ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hκ
            exact ⟨⟨κ, hκ⟩, Finset.mem_univ _, rfl⟩
          · intro j _
            rfl
      _ = ∑ κ, weightProj ζ z pos w ξ κ * weightProj ζ z pos w κ η := by
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro κ _ hκ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hκ
          have hne : β ξ ≠ β κ := by rw [hξ]; exact Ne.symm hκ
          rw [hblock ξ κ hne, zero_mul]

/-! ## Diagonal phases (§2.2 (2.5) mechanism) -/

/-- Phasing a row by a diagonal `d`: `(aD)_ξ = a_ξ d_ξ`. -/
noncomputable def phaseRow {I : Type*} (d : I → ℂ) (a : I → ℂ) :
    I → ℂ :=
  fun ξ => a ξ * d ξ

/-- Unit diagonal phases preserve row inner products
(`u_φ(t) u_φ(s)^* = v_t v_s^*` in §2.2). -/
theorem rowInner_phaseRow {I : Type*} [Fintype I] {d : I → ℂ}
    (hd : ∀ ξ, d ξ * star (d ξ) = 1) (a b : I → ℂ) :
    rowInner (phaseRow d a) (phaseRow d b) = rowInner a b := by
  apply Finset.sum_congr rfl
  intro ξ _
  simp only [phaseRow, star_mul]
  calc a ξ * d ξ * (star (d ξ) * star (b ξ))
      = (a ξ * star (b ξ)) * (d ξ * star (d ξ)) := by ring
    _ = a ξ * star (b ξ) := by rw [hd ξ, mul_one]

/-- Phasing every character row conjugates `P(F,w)` by the diagonal
(§2.2: `P(F,w) = D^* P(F̃,w̃) D`). -/
theorem weightProj_phaseRow_eq_conj {I X : Type*} [Fintype I]
    [DecidableEq I] [Fintype X] (ζ : ℂ) (z : I → ℤ) (pos : X → ℤ)
    (w : X → ℚ) (d : I → ℂ) :
    (∑ x, (w x : ℂ)
        • outerRow (phaseRow d (charRow ζ z (pos x))))
      = Matrix.diagonal (fun ξ => star (d ξ)) * weightProj ζ z pos w
          * Matrix.diagonal d := by
  ext ξ η
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    outerRow, Matrix.of_apply, phaseRow, charRow,
    Matrix.mul_diagonal, Matrix.diagonal_mul, weightProj_apply]
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  simp [star_mul]
  ring

/-- Unit diagonal conjugation preserves orthogonal projections. -/
theorem isOrthProj_diagonal_conj {I : Type*} [Fintype I]
    [DecidableEq I] {P : Matrix I I ℂ} (hP : IsOrthProj P)
    {d : I → ℂ} (hd : ∀ ξ, d ξ * star (d ξ) = 1) :
    IsOrthProj (Matrix.diagonal (fun ξ => star (d ξ)) * P
      * Matrix.diagonal d) := by
  have hED : Matrix.diagonal d * Matrix.diagonal (fun ξ => star (d ξ))
      = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext ξ η
    by_cases h : ξ = η
    · subst h
      simpa using hd ξ
    · simp [Matrix.diagonal, h]
  constructor
  · ext ξ η
    have hentry : star (P η ξ) = P ξ η := by
      have h := congrFun (congrFun hP.1 ξ) η
      simpa [Matrix.conjTranspose_apply] using h
    simp [Matrix.conjTranspose_apply, Matrix.mul_apply, Matrix.diagonal,
      hentry, mul_comm, mul_assoc]
    ring
  · calc (Matrix.diagonal (fun ξ => star (d ξ)) * P
          * Matrix.diagonal d)
        * (Matrix.diagonal (fun ξ => star (d ξ)) * P
          * Matrix.diagonal d)
        = Matrix.diagonal (fun ξ => star (d ξ)) * (P * P)
            * Matrix.diagonal d := by
          simp only [mul_assoc]
          rw [← mul_assoc (Matrix.diagonal d)
            (Matrix.diagonal (fun ξ => star (d ξ))) (P * Matrix.diagonal d),
            hED, Matrix.one_mul]
      _ = Matrix.diagonal (fun ξ => star (d ξ)) * P
            * Matrix.diagonal d := by rw [hP.2]

/-! ## Regression: concrete repeated-frequency and identity examples -/

/-- Regression (repeated frequency, saturated): `I = Fin 2` with both
frequencies `0`, one point of weight `1/2`, `ζ = 1`.  Then
`P = (1/2)J` is an orthogonal projection, `σ = 1/2`, `c₀ = 2`,
`c₀σ = 1`, the indicator row is fixed, support rows are fixed, and
`D = 2` clears the entries.  Truly calls the saturation, fixed-row
and denominator theorems. -/
theorem regression87B1_repeated :
    IsOrthProj (weightProj (1 : ℂ) (fun _ : Fin 2 => (0 : ℤ))
        (fun _ : Fin 1 => (0 : ℤ)) (fun _ : Fin 1 => (1 / 2 : ℚ)))
      ∧ totalWeight (fun _ : Fin 1 => (1 / 2 : ℚ)) = 1 / 2
      ∧ freqMult (fun _ : Fin 2 => (0 : ℤ)) 0 = 2
      ∧ (freqMult (fun _ : Fin 2 => (0 : ℤ)) 0 : ℚ)
          * totalWeight (fun _ : Fin 1 => (1 / 2 : ℚ)) = 1
      ∧ rowMul (freqIndicator (fun _ : Fin 2 => (0 : ℤ)) 0)
          (weightProj (1 : ℂ) (fun _ : Fin 2 => (0 : ℤ))
            (fun _ : Fin 1 => (0 : ℤ)) (fun _ : Fin 1 => (1 / 2 : ℚ)))
          = freqIndicator (fun _ : Fin 2 => (0 : ℤ)) 0
      ∧ rowMul (charRow (1 : ℂ) (fun _ : Fin 2 => (0 : ℤ)) 0)
          (weightProj (1 : ℂ) (fun _ : Fin 2 => (0 : ℤ))
            (fun _ : Fin 1 => (0 : ℤ)) (fun _ : Fin 1 => (1 / 2 : ℚ)))
          = charRow (1 : ℂ) (fun _ : Fin 2 => (0 : ℤ)) 0 := by
  have hentry : ∀ ξ η : Fin 2,
      weightProj (1 : ℂ) (fun _ : Fin 2 => (0 : ℤ))
          (fun _ : Fin 1 => (0 : ℤ)) (fun _ : Fin 1 => (1 / 2 : ℚ)) ξ η
        = 1 / 2 := by
    intro ξ η
    rw [weightProj_entry (by norm_num) (by simp)]
    simp
  have hproj : IsOrthProj (weightProj (1 : ℂ) (fun _ : Fin 2 => (0 : ℤ))
      (fun _ : Fin 1 => (0 : ℤ)) (fun _ : Fin 1 => (1 / 2 : ℚ))) := by
    constructor
    · exact weightProj_conjTranspose (by norm_num) (by simp) _ _ _
    · ext ξ η
      simp only [Matrix.mul_apply]
      rw [Finset.sum_congr rfl (fun κ _ => by rw [hentry ξ κ, hentry κ η]),
        hentry ξ η]
      simp [Finset.sum_const, Finset.card_univ]
  have hσ : totalWeight (fun _ : Fin 1 => (1 / 2 : ℚ)) = 1 / 2 := by
    simp [totalWeight]
  have hmult : freqMult (fun _ : Fin 2 => (0 : ℤ)) 0 = 2 := by
    simp [freqMult]
  have hsat : (freqMult (fun _ : Fin 2 => (0 : ℤ)) 0 : ℚ)
      * totalWeight (fun _ : Fin 1 => (1 / 2 : ℚ)) = 1 := by
    rw [hmult, hσ]
    norm_num
  refine ⟨hproj, hσ, hmult, hsat, ?_, ?_⟩
  · exact (freqMult_mul_totalWeight_eq_one_iff (by norm_num) (by simp)
      _ _ hproj (by rw [hmult]; norm_num)).mp hsat
  · exact charRow_fixed_of_mem_supp (1 : ℂ) _ _ (by intro x; norm_num)
      hproj (x := (0 : Fin 1)) (by norm_num)

/-- Regression (identity): `I = X = Fin 2`, frequencies/positions
`0,1`, `ζ = -1`, weights `1/2`.  Then `P = I`, `σ = 1`, occurring
multiplicities are `1`, and distinct support rows are orthogonal.
Truly calls the identity-multiplicity and component-orthogonality
theorems. -/
theorem regression87B1_identity :
    weightProj (-1 : ℂ) (fun ξ : Fin 2 => (ξ.val : ℤ))
        (fun x : Fin 2 => (x.val : ℤ)) (fun _ : Fin 2 => (1 / 2 : ℚ)) = 1
      ∧ totalWeight (fun _ : Fin 2 => (1 / 2 : ℚ)) = 1
      ∧ freqMult (fun ξ : Fin 2 => (ξ.val : ℤ)) 0 = 1
      ∧ rowInner (charRow (-1 : ℂ) (fun ξ : Fin 2 => (ξ.val : ℤ)) 0)
          (charRow (-1 : ℂ) (fun ξ : Fin 2 => (ξ.val : ℤ)) 1) = 0 := by
  have hP : weightProj (-1 : ℂ) (fun ξ : Fin 2 => (ξ.val : ℤ))
      (fun x : Fin 2 => (x.val : ℤ)) (fun _ : Fin 2 => (1 / 2 : ℚ)) = 1 := by
    ext ξ η
    rw [weightProj_entry (by norm_num) (by simp [star_neg])]
    fin_cases ξ <;> fin_cases η <;>
      simp [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
  obtain ⟨hσ, hmult⟩ := freqMult_eq_one_of_weightProj_eq_one
    (ζ := (-1 : ℂ)) (by norm_num) (by simp [star_neg])
    (fun ξ : Fin 2 => (ξ.val : ℤ)) (fun x : Fin 2 => (x.val : ℤ)) hP
    (ξ₀ := (0 : Fin 2))
  refine ⟨hP, hσ, ?_, ?_⟩
  · simpa using hmult
  · unfold rowInner charRow
    simp [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]

#print axioms regression87B1_repeated
#print axioms regression87B1_identity
#print axioms charRow_fixed_of_mem_supp
#print axioms cross_rowInner_eq_zero
#print axioms freqMult_mul_totalWeight_le_one
#print axioms exists_denom_clearing_entries
#print axioms totalWeight_inLocal_of_Rd
#print axioms isOrthProj_block

end Paqbr87B1
