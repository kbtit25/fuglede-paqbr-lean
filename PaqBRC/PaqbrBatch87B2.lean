module

public import Mathlib
public import PaqBRC.PaqbrBatch82B1
public import PaqBRC.PaqbrBatch82C1
public import PaqBRC.PaqbrBatch83C1

@[expose] public section

namespace Paqbr87B2

open Finset Matrix

/-!
# Batch87 B2: Song–Wang §§2.2–2.5 (arXiv:2611.38476v1)

Changing the ambient `q`-power (§2.2, eq. (2.5)), the exact
`q`-channel Fourier splitting (Lemma 2.3, eq. (2.6) and the channel
blocks `Q_s = P(F', w_s)`, `w_s(t) = q·w(s+qt)`), repeated
frequencies / saturation (eq. (2.7)) and the fixed-row steps of
Lemma 2.5 that do not need the cyclotomic coefficient comparison.

Conventions (self-contained; B1's parallel module is not imported):
an indexed frequency list is `z : I → ℤ` (repetitions = distinct
indices with equal values, as in the paper), points are integer
representatives, `ζ` is the ambient root (`ζ_n` in the paper), and
weights are `w : ℕ → ℚ` read on representatives `x < n`.  The
weighted projection is the paper's (2.1)–(2.2)

  `P(F,w)_{ξη} = ∑_{x<n} w(x) ζ^{x(z_η - z_ξ)}`,

rows `u_x = (ζ^{x z_ξ})_ξ`, row inner product
`u_x u_y^* = ∑_ξ ζ^{(x-y) z_ξ} = M_F(ζ^{x-y})`.
No full-row-rank hypothesis is imposed anywhere; `P` being an
orthogonal projection (`Pᴴ = P`, `P * P = P`) is assumed only where
the paper assumes it.  `hTwoPrimary'` / PAQBR are NOT proved here.
-/

/-- Character row `u_x = (ζ^{x z_ξ})_ξ` (paper §2.1). -/
noncomputable def row87B2 {I : Type*} (ζ : ℂ) (z : I → ℤ) (x : ℤ) :
    I → ℂ :=
  fun ξ => ζ ^ (x * z ξ)

/-- Mask value `M_F(ζ^d) = ∑_ξ ζ^{d z_ξ}` of the indexed list
(repetitions counted), paper §2.1. -/
noncomputable def mask87B2 {I : Type*} [Fintype I] (ζ : ℂ)
    (z : I → ℤ) (d : ℤ) : ℂ :=
  ∑ ξ, ζ ^ (d * z ξ)

/-- Weighted character projection `P(F,w)` on representatives
`x < n`, entry form (2.2). -/
noncomputable def proj87B2 {I : Type*} (ζ : ℂ) (z : I → ℤ) (n : ℕ)
    (w : ℕ → ℚ) : Matrix I I ℂ :=
  Matrix.of fun ξ η =>
    ∑ x ∈ range n, (w x : ℂ) * ζ ^ ((x : ℤ) * (z η - z ξ))

/-- Total weight `σ = w(Z_n)` on representatives. -/
noncomputable def total87B2 (n : ℕ) (w : ℕ → ℚ) : ℚ :=
  ∑ x ∈ range n, w x

theorem proj87B2_apply {I : Type*} (ζ : ℂ) (z : I → ℤ) (n : ℕ)
    (w : ℕ → ℚ) (ξ η : I) :
    proj87B2 ζ z n w ξ η
      = ∑ x ∈ range n, (w x : ℂ) * ζ ^ ((x : ℤ) * (z η - z ξ)) :=
  rfl

/-- Diagonal entry `P_{ξξ} = σ` (paper §2.1, after (2.2)). -/
theorem proj87B2_diag {I : Type*} (ζ : ℂ) (z : I → ℤ) (n : ℕ)
    (w : ℕ → ℚ) (ξ : I) :
    proj87B2 ζ z n w ξ ξ = (total87B2 n w : ℂ) := by
  simp [proj87B2, total87B2]

/-- Equal frequencies give entry `σ`: for `ξ, η ∈ I_z`,
`P_{ξη} = σ` (paper §2.4, first display). -/
theorem proj87B2_apply_of_freq_eq {I : Type*} (ζ : ℂ) (z : I → ℤ)
    (n : ℕ) (w : ℕ → ℚ) {ξ η : I} (h : z ξ = z η) :
    proj87B2 ζ z n w ξ η = (total87B2 n w : ℂ) := by
  simp [proj87B2, total87B2, h]

/-- Row inner product is a mask value (2.2):
`u_x u_y^* = M_F(ζ^{x-y})` for a unit root `ζ`. -/
theorem row_inner87B2 {I : Type*} [Fintype I] {ζ : ℂ} (hζ : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (x y : ℤ) :
    ∑ ξ, row87B2 ζ z x ξ * star (row87B2 ζ z y ξ)
      = mask87B2 ζ z (x - y) := by
  apply Finset.sum_congr rfl
  intro ξ _
  simp only [row87B2]
  rw [← starRingEnd_apply, map_zpow₀, starRingEnd_apply, hstar, _root_.inv_zpow, ← _root_.zpow_neg, ← zpow_add₀ hζ]
  congr 1
  ring

/-! ## Quadratic form of a row, norm identity for projections

Paper §2.1: `vPv^* = ∑_x w(x)|v u_x^*|^2`, and for an orthogonal
projection `‖v(I-P)‖^2 = v(I-P)v^*`.  This is the engine behind
(2.7) and the zero-extension observation in Lemma 2.5. -/

/-- Row quadratic form `v P v^*`. -/
noncomputable def qf87B2 {I : Type*} [Fintype I] (v : I → ℂ)
    (P : Matrix I I ℂ) : ℂ :=
  ∑ ξ, ∑ η, v ξ * P ξ η * star (v η)

/-- Squared norm of a row, as a real number. -/
noncomputable def normSq87B2 {I : Type*} [Fintype I] (v : I → ℂ) :
    ℝ :=
  ∑ ξ, Complex.normSq (v ξ)

theorem normSq87B2_nonneg {I : Type*} [Fintype I] (v : I → ℂ) :
    0 ≤ normSq87B2 v :=
  Finset.sum_nonneg fun ξ _ => Complex.normSq_nonneg _

theorem normSq87B2_eq_zero_iff {I : Type*} [Fintype I] (v : I → ℂ) :
    normSq87B2 v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext ξ
    have hξ := (Finset.sum_eq_zero_iff_of_nonneg
      (fun ξ _ => Complex.normSq_nonneg (v ξ))).mp h ξ
      (Finset.mem_univ ξ)
    simpa [Complex.normSq_eq_zero] using hξ
  · intro h
    simp [normSq87B2, h]

theorem normSq87B2_cast {I : Type*} [Fintype I] (v : I → ℂ) :
    (normSq87B2 v : ℂ) = ∑ ξ, v ξ * star (v ξ) := by
  rw [normSq87B2, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro ξ _
  rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
  push_cast
  ring

theorem qf87B2_one {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → ℂ) :
    qf87B2 v 1 = ∑ ξ, v ξ * star (v ξ) := by
  simp [qf87B2, Matrix.one_apply, Finset.sum_ite_eq,
    Finset.mem_univ]

theorem qf87B2_sub {I : Type*} [Fintype I] (v : I → ℂ)
    (P Q : Matrix I I ℂ) :
    qf87B2 v (P - Q) = qf87B2 v P - qf87B2 v Q := by
  simp only [qf87B2, Matrix.sub_apply]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ξ _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro η _
  ring

/-- `vPv^* = ∑_η (vP)_η · star (v_η)`. -/
theorem qf87B2_eq_sum_vecMul {I : Type*} [Fintype I] (v : I → ℂ)
    (P : Matrix I I ℂ) :
    qf87B2 v P = ∑ η, Matrix.vecMul v P η * star (v η) := by
  simp only [qf87B2]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro η _
  simp only [Matrix.vecMul, dotProduct]
  exact (Finset.sum_mul _ _ _).symm

theorem qf87B2_eq_dotProduct {I : Type*} [Fintype I] (v : I → ℂ)
    (P : Matrix I I ℂ) :
    qf87B2 v P = dotProduct (Matrix.vecMul v P) (star v) := by
  rw [qf87B2_eq_sum_vecMul]
  simp [dotProduct, Pi.star_apply]

theorem star_vecMul87B2 {I : Type*} [Fintype I] (v : I → ℂ)
    (A : Matrix I I ℂ) :
    star (Matrix.vecMul v A) = Matrix.mulVec Aᴴ (star v) := by
  funext η
  simp [Matrix.mulVec, Matrix.vecMul, dotProduct,
    Matrix.conjTranspose_apply, star_sum, star_mul, Pi.star_apply,
    mul_comm]

/-- `qf (vA) 1 = qf v (A Aᴴ)`: norm of a transformed row. -/
theorem qf87B2_vecMul_one {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → ℂ) (A : Matrix I I ℂ) :
    qf87B2 (Matrix.vecMul v A) 1 = qf87B2 v (A * Aᴴ) := by
  calc qf87B2 (Matrix.vecMul v A) 1
      = dotProduct (Matrix.vecMul v A) (star (Matrix.vecMul v A)) := by
        rw [qf87B2_eq_dotProduct, Matrix.vecMul_one]
    _ = dotProduct (Matrix.vecMul v A) (Matrix.mulVec Aᴴ (star v)) := by
        rw [star_vecMul87B2]
    _ = dotProduct (Matrix.vecMul (Matrix.vecMul v A) Aᴴ) (star v) :=
        Matrix.dotProduct_mulVec _ _ _
    _ = qf87B2 v (A * Aᴴ) := by
        rw [qf87B2_eq_dotProduct, Matrix.vecMul_vecMul]

/-- For an orthogonal projection `P`, `‖v - vP‖^2 = v(I-P)v^*`
(paper §2.1 / Lemma 2.5 zero-extension computation). -/
theorem normSq87B2_sub_vecMul_of_isProj {I : Type*} [Fintype I]
    [DecidableEq I] {P : Matrix I I ℂ} (hPh : Pᴴ = P)
    (hP : P * P = P) (v : I → ℂ) :
    (normSq87B2 (v - Matrix.vecMul v P) : ℂ)
      = qf87B2 v 1 - qf87B2 v P := by
  have hvec : v - Matrix.vecMul v P = Matrix.vecMul v (1 - P) := by
    rw [Matrix.vecMul_sub, Matrix.vecMul_one]
  have hAA : (1 - P) * (1 - P)ᴴ = 1 - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh]
    simp [Matrix.sub_mul, Matrix.mul_sub, hP]
  rw [hvec, normSq87B2_cast, ← qf87B2_one, qf87B2_vecMul_one, hAA,
    qf87B2_sub]

/-- A row fixed by an orthogonal projection iff its quadratic form
attains the full norm: `vP = v ↔ vPv^* = ‖v‖^2`.  (⇒ is direct;
⇐ is the norm identity above.) -/
theorem vecMul_eq_self_iff_qf87B2 {I : Type*} [Fintype I]
    [DecidableEq I] {P : Matrix I I ℂ} (hPh : Pᴴ = P)
    (hP : P * P = P) (v : I → ℂ) :
    Matrix.vecMul v P = v ↔ qf87B2 v P = (normSq87B2 v : ℂ) := by
  constructor
  · intro h
    rw [qf87B2_eq_sum_vecMul, h, normSq87B2_cast]
  · intro h
    have hnorm := normSq87B2_sub_vecMul_of_isProj hPh hP v
    have hzeroC : (normSq87B2 (v - Matrix.vecMul v P) : ℂ) = 0 := by
      rw [hnorm, h, qf87B2_one, ← normSq87B2_cast, sub_self]
    have hzero : normSq87B2 (v - Matrix.vecMul v P) = 0 := by
      exact_mod_cast hzeroC
    have hsub := (normSq87B2_eq_zero_iff _).mp hzero
    rw [sub_eq_zero] at hsub
    exact hsub.symm

/-! ## §2.2 Changing the ambient group

Paper: `L ∣ n`, `supp w ⊆ x₀ + (n/L)Z_n`, `φ(t) = x₀ + (n/L)t`,
`w̃(t) = w(φ(t))`, `F̃` = frequencies reduced mod `L` (same indices),
`u_{φ(t)} = v_t D_{x₀}` (2.5) with `D_{x₀}` diagonal unitary, hence
`P(F,w) = D_{x₀}^* P(F̃,w̃) D_{x₀}`, adjacency/components/total and
component weights preserved, `R_d` equivalent.
Here `n = L·m`, `m = n/L`, representatives `x₀ < m`, `t < L`,
reduced root `ζ^m` (the paper's `ζ_L` when `ζ = ζ_n`), and the
frequency integers `z_ξ` are kept (reduction mod `L` does not
change `(ζ^m)^{t z_ξ}`). -/

/-- Diagonal phase matrix `D_{x₀} = diag_ξ(ζ^{x₀ z_ξ})` (2.5). -/
noncomputable def phaseDiag87B2 {I : Type*} [DecidableEq I] (ζ : ℂ) (z : I → ℤ)
    (x₀ : ℤ) : Matrix I I ℂ :=
  Matrix.diagonal (fun ξ => ζ ^ (x₀ * z ξ))

/-- Restricted weight `w̃(t) = w(x₀ + m·t)` (§2.2). -/
noncomputable def restrictWeight87B2 (x₀ m : ℕ) (w : ℕ → ℚ) :
    ℕ → ℚ :=
  fun t => w (x₀ + m * t)

/-- Row factorisation (2.5), entrywise:
`u_{x₀+mt}(ξ) = v_t(ξ) · ζ^{x₀ z_ξ}` where `v_t` is the row for
the reduced root `ζ^m`. -/
theorem row_ambient87B2 {I : Type*} {ζ : ℂ} (hζ : ζ ≠ 0)
    (z : I → ℤ) (x₀ m t : ℤ) (ξ : I) :
    row87B2 ζ z (x₀ + m * t) ξ
      = row87B2 (ζ ^ m) z t ξ * ζ ^ (x₀ * z ξ) := by
  simp only [row87B2]
  rw [← _root_.zpow_mul, ← zpow_add₀ hζ]
  congr 1
  ring

/-- Mask reduction `F̃[d] = F[md]` in exponent form: the reduced
mask at `d` is the original mask at `m·d` (§2.2: `F̃[r] = F[r]`
for `r ∣ L`, since `ζ_r^L = 1`). -/
theorem mask_pow87B2 {I : Type*} [Fintype I] (ζ : ℂ) (z : I → ℤ)
    (m d : ℤ) :
    mask87B2 (ζ ^ m) z d = mask87B2 ζ z (m * d) := by
  apply Finset.sum_congr rfl
  intro ξ _
  rw [← _root_.zpow_mul]
  congr 1
  ring

/-- `D_{x₀}` is unitary for a unit root `ζ`. -/
theorem phaseDiag87B2_unitary {I : Type*} [Fintype I] [DecidableEq I]
    {ζ : ℂ} (hζ : ζ ≠ 0) (hstar : star ζ = ζ⁻¹) (z : I → ℤ)
    (x₀ : ℤ) :
    (phaseDiag87B2 ζ z x₀)ᴴ * phaseDiag87B2 ζ z x₀ = 1
      ∧ phaseDiag87B2 ζ z x₀ * (phaseDiag87B2 ζ z x₀)ᴴ = 1 := by
  have hphase : ∀ ξ : I, star (ζ ^ (x₀ * z ξ)) * ζ ^ (x₀ * z ξ) = 1
      ∧ ζ ^ (x₀ * z ξ) * star (ζ ^ (x₀ * z ξ)) = 1 := by
    intro ξ
    rw [← starRingEnd_apply, map_zpow₀, starRingEnd_apply, hstar, _root_.inv_zpow]
    constructor
    · exact inv_mul_cancel₀ (zpow_ne_zero _ hζ)
    · exact mul_inv_cancel₀ (zpow_ne_zero _ hζ)
  constructor
  · rw [phaseDiag87B2, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1
    funext ξ
    exact (hphase ξ).1
  · rw [phaseDiag87B2, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1
    funext ξ
    exact (hphase ξ).2

/-- Sum over the coset representatives: a function on `range (L·m)`
vanishing off `{x₀ + m·t : t < L}` sums to the sum over `t < L`. -/
theorem sum_coset87B2 {M : Type*} [AddCommMonoid M] {L m x₀ : ℕ}
    (hx₀ : x₀ < m) (hm : 0 < m) (f : ℕ → M)
    (hf : ∀ x ∈ range (L * m), (∀ t ∈ range L, x ≠ x₀ + m * t) →
      f x = 0) :
    ∑ x ∈ range (L * m), f x = ∑ t ∈ range L, f (x₀ + m * t) := by
  rw [← Finset.sum_image (s := range L) (g := fun t => x₀ + m * t)
    (by
      intro a _ b _ hab
      simp only at hab
      have : m * a = m * b := by omega
      exact Nat.eq_of_mul_eq_mul_left hm this)]
  refine (Finset.sum_subset ?_ ?_).symm
  · intro x hx
    simp only [Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    simp only [Finset.mem_range]
    have h1 : x₀ + m * t < m * (t + 1) := by
      rw [Nat.mul_succ]
      omega
    have h2 : m * (t + 1) ≤ m * L :=
      Nat.mul_le_mul_left m ht
    rw [Nat.mul_comm L m]
    omega
  · intro x hx hxnot
    apply hf x hx
    intro t ht hxt
    apply hxnot
    simp only [Finset.mem_image, Finset.mem_range]
    exact ⟨t, Finset.mem_range.mp ht, hxt.symm⟩

/-- **§2.2 conjugation identity**: if `supp w` lies in the coset
`x₀ + m·Z` (representatives), then
`P(F,w) = D_{x₀}^* P(F̃,w̃) D_{x₀}` with reduced root `ζ^m`,
restricted weights `w̃(t) = w(x₀+mt)`, same frequency list. -/
theorem proj_ambient87B2 {I : Type*} [Fintype I] [DecidableEq I] {ζ : ℂ}
    (hζ : ζ ≠ 0) (hstar : star ζ = ζ⁻¹) (z : I → ℤ)
    {L m x₀ : ℕ} (hx₀ : x₀ < m) (hm : 0 < m) (w : ℕ → ℚ)
    (hsupp : ∀ x ∈ range (L * m),
      (∀ t ∈ range L, x ≠ x₀ + m * t) → w x = 0) :
    proj87B2 ζ z (L * m) w
      = (phaseDiag87B2 ζ z (x₀ : ℤ))ᴴ
        * proj87B2 (ζ ^ (m : ℤ)) z L (restrictWeight87B2 x₀ m w)
        * phaseDiag87B2 ζ z (x₀ : ℤ) := by
  ext ξ η
  have hterm : ∀ t : ℕ,
      (w (x₀ + m * t) : ℂ)
          * ζ ^ (((x₀ + m * t : ℕ) : ℤ) * (z η - z ξ))
        = star (ζ ^ ((x₀ : ℤ) * z ξ))
          * ((restrictWeight87B2 x₀ m w t : ℂ)
            * (ζ ^ (m : ℤ)) ^ ((t : ℤ) * (z η - z ξ)))
          * ζ ^ ((x₀ : ℤ) * z η) := by
    intro t
    have hpow : ζ ^ (((x₀ + m * t : ℕ) : ℤ) * (z η - z ξ))
        = star (ζ ^ ((x₀ : ℤ) * z ξ))
          * (ζ ^ (m : ℤ)) ^ ((t : ℤ) * (z η - z ξ))
          * ζ ^ ((x₀ : ℤ) * z η) := by
      rw [← starRingEnd_apply, map_zpow₀, starRingEnd_apply, hstar, _root_.inv_zpow, ← _root_.zpow_neg, ← _root_.zpow_mul, ← zpow_add₀ hζ,
        ← zpow_add₀ hζ]
      congr 1
      push_cast
      ring
    rw [hpow]
    simp only [restrictWeight87B2]
    ring
  rw [proj87B2_apply, sum_coset87B2 hx₀ hm
    (fun x => (w x : ℂ) * ζ ^ ((x : ℤ) * (z η - z ξ)))
    (fun x hx hnot => by rw [hsupp x hx hnot]; simp)]
  rw [Finset.sum_congr rfl (fun t _ => hterm t)]
  simp only [phaseDiag87B2, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Pi.star_apply,
    proj87B2_apply]
  rw [Finset.mul_sum, Finset.sum_mul]

/-- Total weight is preserved by the ambient reduction:
`w̃(Z_L) = w(Z_n)` (§2.2). -/
theorem total_ambient87B2 {L m x₀ : ℕ} (hx₀ : x₀ < m) (hm : 0 < m)
    (w : ℕ → ℚ)
    (hsupp : ∀ x ∈ range (L * m),
      (∀ t ∈ range L, x ≠ x₀ + m * t) → w x = 0) :
    total87B2 L (restrictWeight87B2 x₀ m w)
      = total87B2 (L * m) w := by
  rw [total87B2, total87B2,
    sum_coset87B2 hx₀ hm w hsupp]
  rfl

/-- Hence the reduced model is an orthogonal projection iff the
original is (§2.2: "Hence `P(F̃,w̃)` is an orthogonal
projection"); both directions via unitary conjugation
(Batch82C1 `conjProj_isProj` / `conjProj_recover`). -/
theorem proj_ambient87B2_isProj {I : Type*} [Fintype I]
    [DecidableEq I] {ζ : ℂ} (hζ : ζ ≠ 0) (hstar : star ζ = ζ⁻¹)
    (z : I → ℤ) {L m x₀ : ℕ} (hx₀ : x₀ < m) (hm : 0 < m) (w : ℕ → ℚ)
    (hsupp : ∀ x ∈ range (L * m),
      (∀ t ∈ range L, x ≠ x₀ + m * t) → w x = 0)
    (hPh : (proj87B2 ζ z (L * m) w)ᴴ = proj87B2 ζ z (L * m) w)
    (hP : proj87B2 ζ z (L * m) w * proj87B2 ζ z (L * m) w
      = proj87B2 ζ z (L * m) w) :
    (proj87B2 (ζ ^ (m : ℤ)) z L (restrictWeight87B2 x₀ m w))ᴴ
        = proj87B2 (ζ ^ (m : ℤ)) z L (restrictWeight87B2 x₀ m w)
      ∧ proj87B2 (ζ ^ (m : ℤ)) z L (restrictWeight87B2 x₀ m w)
        * proj87B2 (ζ ^ (m : ℤ)) z L (restrictWeight87B2 x₀ m w)
        = proj87B2 (ζ ^ (m : ℤ)) z L (restrictWeight87B2 x₀ m w) := by
  set D := phaseDiag87B2 ζ z (x₀ : ℤ) with hD
  set P := proj87B2 ζ z (L * m) w with hPdef
  set Pt := proj87B2 (ζ ^ (m : ℤ)) z L (restrictWeight87B2 x₀ m w)
    with hPtdef
  have hunit := phaseDiag87B2_unitary hζ hstar z (x₀ : ℤ)
  have hconj : P = Dᴴ * Pt * D :=
    proj_ambient87B2 hζ hstar z hx₀ hm w hsupp
  have hrec : Pt = D * P * Dᴴ := by
    have h := Paqbr82C1.conjProj_recover (U := D) (P := Pt) hunit.2
    rw [← hconj] at h
    exact h.symm
  have h := Paqbr82C1.conjProj_isProj (U := Dᴴ) (P := P)
    (by rw [Matrix.conjTranspose_conjTranspose]; exact hunit.2)
    (by rw [Matrix.conjTranspose_conjTranspose]; exact hunit.1)
    hPh hP
  rw [Matrix.conjTranspose_conjTranspose] at h
  rw [hrec]
  exact h

/-- Adjacency is preserved by `φ(t) = x₀ + m·t` (§2.2:
`u_{φ(t)}u_{φ(s)}^* = v_t v_s^*`), in Batch83C1's row-graph
language. -/
theorem rowAdj_ambient87B2 {I : Type*} [Fintype I] (ζ : ℂ)
    (z : I → ℤ) {m x₀ : ℕ} (hm : 0 < m) (t s : ℕ) :
    Paqbr83C1.RowAdj83C1 z (fun x : ℕ => (x : ℤ)) (ζ ^ (m : ℤ)) t s
      ↔ Paqbr83C1.RowAdj83C1 z (fun x : ℕ => (x : ℤ)) ζ
        (x₀ + m * t) (x₀ + m * s) := by
  have hmask : (∑ ξ, (ζ ^ (m : ℤ)) ^ (((t : ℤ) - (s : ℤ)) * z ξ))
      = ∑ ξ, ζ ^ ((((x₀ + m * t : ℕ) : ℤ)
          - ((x₀ + m * s : ℕ) : ℤ)) * z ξ) := by
    apply Finset.sum_congr rfl
    intro ξ _
    rw [← _root_.zpow_mul]
    congr 1
    push_cast
    ring
  constructor
  · rintro ⟨hne, hsum⟩
    refine ⟨fun h => hne ?_, ?_⟩
    · have : m * t = m * s := by omega
      exact Nat.eq_of_mul_eq_mul_left hm this
    · rw [← hmask]
      exact hsum
  · rintro ⟨hne, hsum⟩
    refine ⟨fun h => hne (by rw [h]), ?_⟩
    rw [hmask]
    exact hsum

/-- Row-graph adjacency restricted to the support (paper §2.1:
vertex set `supp w`), representatives `x < n`. -/
def adjSupp87B2 {I : Type*} [Fintype I] (ζ : ℂ) (z : I → ℤ)
    (n : ℕ) (w : ℕ → ℚ) (x y : ℕ) : Prop :=
  x < n ∧ y < n ∧ 0 < w x ∧ 0 < w y
    ∧ Paqbr83C1.RowAdj83C1 z (fun x : ℕ => (x : ℤ)) ζ x y

/-- Connected-component relation of the support row graph. -/
def compSupp87B2 {I : Type*} [Fintype I] (ζ : ℂ) (z : I → ℤ)
    (n : ℕ) (w : ℕ → ℚ) (x y : ℕ) : Prop :=
  Relation.ReflTransGen (adjSupp87B2 ζ z n w) x y

theorem coset_lt87B2 {L m x₀ t : ℕ} (hx₀ : x₀ < m) (ht : t < L) :
    x₀ + m * t < L * m := by
  have h1 : x₀ + m * t < m * (t + 1) := by
    rw [Nat.mul_succ]
    omega
  have h2 : m * (t + 1) ≤ m * L := Nat.mul_le_mul_left m ht
  rw [Nat.mul_comm L m]
  omega

/-- **Components correspond under `φ`** (§2.2), for support
vertices: `t, s` in the reduced support graph are connected iff
`φ t, φ s` are connected in the original.  The support
restriction is essential (paper's vertex set is `supp w`, contained
in the coset). -/
theorem compSupp_ambient87B2 {I : Type*} [Fintype I] (ζ : ℂ)
    (z : I → ℤ) {L m x₀ : ℕ} (hx₀ : x₀ < m) (hm : 0 < m) (w : ℕ → ℚ)
    (hsupp : ∀ x ∈ range (L * m),
      (∀ t ∈ range L, x ≠ x₀ + m * t) → w x = 0)
    {t s : ℕ} (ht : t < L) (hs : s < L) :
    compSupp87B2 (ζ ^ (m : ℤ)) z L (restrictWeight87B2 x₀ m w) t s
      ↔ compSupp87B2 ζ z (L * m) w (x₀ + m * t) (x₀ + m * s) := by
  have hadj : ∀ a b : ℕ,
      adjSupp87B2 (ζ ^ (m : ℤ)) z L (restrictWeight87B2 x₀ m w) a b
        → adjSupp87B2 ζ z (L * m) w (x₀ + m * a) (x₀ + m * b) := by
    rintro a b ⟨ha, hb, hwa, hwb, hrow⟩
    exact ⟨coset_lt87B2 hx₀ ha, coset_lt87B2 hx₀ hb, hwa, hwb,
      (rowAdj_ambient87B2 ζ z hm a b).mp hrow⟩
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hadj' ih =>
      exact Relation.ReflTransGen.trans (ih hadj'.1)
        (Relation.ReflTransGen.single (hadj _ _ hadj'))
  · intro h
    have key : ∀ x : ℕ,
        compSupp87B2 ζ z (L * m) w (x₀ + m * t) x
          → ∃ s' : ℕ, x = x₀ + m * s' ∧ s' < L
            ∧ compSupp87B2 (ζ ^ (m : ℤ)) z L
              (restrictWeight87B2 x₀ m w) t s' := by
      intro x hx
      induction hx with
      | refl => exact ⟨t, rfl, ht, Relation.ReflTransGen.refl⟩
      | tail _ hadj' ih =>
        rename_i b y hpath
        obtain ⟨a, rfl, ha, hcomp⟩ := ih
        obtain ⟨-, hxlt, hwa, hwx, hrow⟩ := hadj'
        have hex : ∃ s' ∈ range L, x₀ + m * s' = y := by
          by_contra hcon
          push Not at hcon
          have hw0 := hsupp y (Finset.mem_range.mpr hxlt)
            (fun s' hs' hxs' => hcon s' hs' hxs'.symm)
          rw [hw0] at hwx
          exact lt_irrefl 0 hwx
        obtain ⟨s', hs', rfl⟩ := hex
        refine ⟨s', rfl, Finset.mem_range.mp hs', ?_⟩
        refine Relation.ReflTransGen.trans hcomp
          (Relation.ReflTransGen.single ⟨ha,
            Finset.mem_range.mp hs', ?_, ?_, ?_⟩)
        · exact hwa
        · exact hwx
        · exact (rowAdj_ambient87B2 ζ z hm a s').mpr hrow
    obtain ⟨s', hs'eq, -, hcomp⟩ := key _ h
    have : s' = s := by
      have hmul : m * s' = m * s := by omega
      exact Nat.eq_of_mul_eq_mul_left hm hmul
    rwa [this] at hcomp

/-! ## §2.4 Repeated frequencies and saturation (2.7)

For an occurring frequency `a`, `I_a = {ξ : z_ξ = a}`, `c_a = |I_a|`,
`e_a = c_a^{-1/2} 1_{I_a}`.  Paper (2.7):
`e_a P e_a^* = c_a σ ≤ 1`, and `e_a P = e_a ↔ c_a σ = 1`
(saturated).  We use the unnormalised indicator row `1_{I_a}`
(`qf = c_a^2 σ`, `‖·‖^2 = c_a`), which is equivalent and avoids
square roots. -/

/-- Frequency fiber `I_a = {ξ : z_ξ = a}` (§2.4). -/
noncomputable def fiber87B2 {I : Type*} [Fintype I] [DecidableEq I]
    (z : I → ℤ) (a : ℤ) : Finset I :=
  Finset.univ.filter (fun ξ => z ξ = a)

theorem mem_fiber87B2 {I : Type*} [Fintype I] [DecidableEq I]
    {z : I → ℤ} {a : ℤ} {ξ : I} :
    ξ ∈ fiber87B2 z a ↔ z ξ = a := by
  simp [fiber87B2]

/-- Indicator row of a finset of indices. -/
noncomputable def indRow87B2 {I : Type*} [DecidableEq I]
    (s : Finset I) : I → ℂ :=
  fun ξ => if ξ ∈ s then 1 else 0

theorem qf_indRow87B2 {I : Type*} [Fintype I] [DecidableEq I]
    (s : Finset I) (P : Matrix I I ℂ) :
    qf87B2 (indRow87B2 s) P = ∑ ξ ∈ s, ∑ η ∈ s, P ξ η := by
  simp [qf87B2, indRow87B2, Finset.sum_ite_mem, Finset.univ_inter,
    mul_ite, ite_mul]

theorem normSq_indRow87B2 {I : Type*} [Fintype I] [DecidableEq I]
    (s : Finset I) :
    normSq87B2 (indRow87B2 s) = s.card := by
  simp [normSq87B2, indRow87B2, Finset.sum_ite_mem,
    Finset.univ_inter]

/-- **(2.7), bound**: for an orthogonal projection whose entries on
the fiber `I_a` are all `σ` (real), `c_a · σ ≤ 1`.  For
`P = P(F,w)` the entry hypothesis is `proj87B2_apply_of_freq_eq`
with `σ = total87B2 n w`. -/
theorem card_mul_le_one87B2 {I : Type*} [Fintype I] [DecidableEq I]
    {P : Matrix I I ℂ} (hPh : Pᴴ = P) (hP : P * P = P)
    (z : I → ℤ) (a : ℤ) {σ : ℝ}
    (hPσ : ∀ ξ η : I, z ξ = a → z η = a → P ξ η = (σ : ℂ)) :
    ((fiber87B2 z a).card : ℝ) * σ ≤ 1 := by
  by_cases hc : (fiber87B2 z a).card = 0
  · simp [hc]
  · have hcpos : (0 : ℝ) < (fiber87B2 z a).card := by
      exact_mod_cast Nat.pos_of_ne_zero hc
    have hqf : qf87B2 (indRow87B2 (fiber87B2 z a)) P
        = ((fiber87B2 z a).card : ℂ) ^ 2 * (σ : ℂ) := by
      rw [qf_indRow87B2]
      rw [Finset.sum_congr rfl (g := fun _ => ∑ _η ∈ fiber87B2 z a,
        (σ : ℂ)) (by
        intro ξ hξ
        apply Finset.sum_congr rfl
        intro η hη
        exact hPσ ξ η (mem_fiber87B2.mp hξ) (mem_fiber87B2.mp hη))]
      simp [Finset.sum_const, nsmul_eq_mul, sq]
      ring
    have hnorm := normSq87B2_sub_vecMul_of_isProj hPh hP
      (indRow87B2 (fiber87B2 z a))
    rw [hqf, qf87B2_one, ← normSq87B2_cast, normSq_indRow87B2] at hnorm
    have hnonneg := normSq87B2_nonneg
      (indRow87B2 (fiber87B2 z a)
        - Matrix.vecMul (indRow87B2 (fiber87B2 z a)) P)
    have hreal : (0 : ℝ) ≤ (fiber87B2 z a).card
        - ((fiber87B2 z a).card : ℝ) ^ 2 * σ := by
      have hcast : ((normSq87B2 (indRow87B2 (fiber87B2 z a)
            - Matrix.vecMul (indRow87B2 (fiber87B2 z a)) P) : ℝ) : ℂ)
          = (((fiber87B2 z a).card
            - ((fiber87B2 z a).card : ℝ) ^ 2 * σ : ℝ) : ℂ) := by
        rw [hnorm]
        push_cast
        ring
      have hre := congrArg Complex.re hcast
      simp only [Complex.ofReal_re] at hre
      rw [← hre]
      exact hnonneg
    have hle : ((fiber87B2 z a).card : ℝ) ^ 2 * σ
        ≤ (fiber87B2 z a).card := by linarith
    have := le_of_mul_le_mul_left (by
      calc ((fiber87B2 z a).card : ℝ)
            * (((fiber87B2 z a).card : ℝ) * σ)
          = ((fiber87B2 z a).card : ℝ) ^ 2 * σ := by ring
        _ ≤ (fiber87B2 z a).card := hle
        _ = ((fiber87B2 z a).card : ℝ) * 1 := by ring) hcpos
    exact this

/-- **(2.7), fixed-row criterion**: `1_{I_a} P = 1_{I_a}` iff
`a` is saturated, `c_a · σ = 1` (for occurring `a`). -/
theorem indRow_fixed_iff_saturated87B2 {I : Type*} [Fintype I]
    [DecidableEq I] {P : Matrix I I ℂ} (hPh : Pᴴ = P)
    (hP : P * P = P) (z : I → ℤ) (a : ℤ) {σ : ℝ}
    (hPσ : ∀ ξ η : I, z ξ = a → z η = a → P ξ η = (σ : ℂ))
    (hc : 0 < (fiber87B2 z a).card) :
    Matrix.vecMul (indRow87B2 (fiber87B2 z a)) P
        = indRow87B2 (fiber87B2 z a)
      ↔ ((fiber87B2 z a).card : ℝ) * σ = 1 := by
  have hqf : qf87B2 (indRow87B2 (fiber87B2 z a)) P
      = ((fiber87B2 z a).card : ℂ) ^ 2 * (σ : ℂ) := by
    rw [qf_indRow87B2]
    rw [Finset.sum_congr rfl (g := fun _ => ∑ _η ∈ fiber87B2 z a,
      (σ : ℂ)) (by
      intro ξ hξ
      apply Finset.sum_congr rfl
      intro η hη
      exact hPσ ξ η (mem_fiber87B2.mp hξ) (mem_fiber87B2.mp hη))]
    simp [Finset.sum_const, nsmul_eq_mul, sq]
    ring
  rw [vecMul_eq_self_iff_qf87B2 hPh hP, hqf, normSq_indRow87B2]
  constructor
  · intro h
    have hreal : ((fiber87B2 z a).card : ℝ) ^ 2 * σ
        = (fiber87B2 z a).card := by
      have hcast : ((((fiber87B2 z a).card : ℝ) ^ 2 * σ : ℝ) : ℂ)
          = (((fiber87B2 z a).card : ℝ) : ℂ) := by
        push_cast
        push_cast at h
        exact h
      exact_mod_cast hcast
    have hcpos : (0 : ℝ) < (fiber87B2 z a).card := by exact_mod_cast hc
    have := mul_left_cancel₀ (ne_of_gt hcpos) (by
      calc ((fiber87B2 z a).card : ℝ)
            * (((fiber87B2 z a).card : ℝ) * σ)
          = ((fiber87B2 z a).card : ℝ) ^ 2 * σ := by ring
        _ = (fiber87B2 z a).card := hreal
        _ = ((fiber87B2 z a).card : ℝ) * 1 := by ring)
    exact this
  · intro h
    have hreal : ((fiber87B2 z a).card : ℝ) ^ 2 * σ
        = (fiber87B2 z a).card := by
      calc ((fiber87B2 z a).card : ℝ) ^ 2 * σ
          = ((fiber87B2 z a).card : ℝ)
            * (((fiber87B2 z a).card : ℝ) * σ) := by ring
        _ = (fiber87B2 z a).card := by rw [h]; ring
    have hcast : ((((fiber87B2 z a).card : ℝ) ^ 2 * σ : ℝ) : ℂ)
        = (((fiber87B2 z a).card : ℝ) : ℂ) := by exact_mod_cast hreal
    push_cast at hcast
    exact hcast

/-- (2.7) for the actual weighted projection `P(F,w)`, assuming it
is an orthogonal projection (paper §2.1 standing assumption):
`c_a · σ ≤ 1` with `σ = w(Z_n)`, and saturation iff the fiber
indicator row is fixed. -/
theorem saturated_proj87B2 {I : Type*} [Fintype I] [DecidableEq I]
    (ζ : ℂ) (z : I → ℤ) (n : ℕ) (w : ℕ → ℚ) (a : ℤ)
    (hPh : (proj87B2 ζ z n w)ᴴ = proj87B2 ζ z n w)
    (hP : proj87B2 ζ z n w * proj87B2 ζ z n w = proj87B2 ζ z n w) :
    ((fiber87B2 z a).card : ℝ) * (total87B2 n w : ℝ) ≤ 1
      ∧ (0 < (fiber87B2 z a).card →
        (Matrix.vecMul (indRow87B2 (fiber87B2 z a))
            (proj87B2 ζ z n w)
          = indRow87B2 (fiber87B2 z a)
        ↔ ((fiber87B2 z a).card : ℝ) * (total87B2 n w : ℝ) = 1)) := by
  have hPσ : ∀ ξ η : I, z ξ = a → z η = a →
      proj87B2 ζ z n w ξ η = ((total87B2 n w : ℝ) : ℂ) := by
    intro ξ η hξ hη
    rw [proj87B2_apply_of_freq_eq ζ z n w (hξ.trans hη.symm)]
    push_cast
    ring
  exact ⟨card_mul_le_one87B2 hPh hP z a hPσ,
    fun hc => indRow_fixed_iff_saturated87B2 hPh hP z a hPσ hc⟩

/-! ## §2.5 Fixed rows: zero-extension and the final saturation step

Paper Lemma 2.5, first paragraph: for `r` supported on `J`,
`rP = r` iff `r_J P[J,J] = r_J` (the `⇐` direction is the norm
identity `‖r(I-P)‖^2 = r_J(I-P[J,J])r_J^* = 0`).  Final step: at
level `j = k` the class is `I_z`, the restricted row is a nonzero
multiple of `e_z`, fixedness gives saturation by (2.7).  The
induction step (coefficient comparison in the basis
`1, η, …, η^{q-1}` over `Q(ζ_{q^{ℓ-1}})`, `η = ζ_{q^ℓ}`) is the
remaining residual, stated precisely in the module footer. -/

/-- Restriction of a fixed row: if `vP = v` and `v` is supported
on `J`, then `∑_{ξ∈J} v_ξ P_{ξη} = v_η` for `η ∈ J`
(Lemma 2.5, `⇒`). -/
theorem restrict_fixed87B2 {I : Type*} [Fintype I] [DecidableEq I]
    {P : Matrix I I ℂ} {v : I → ℂ} {J : Finset I}
    (hv : ∀ ξ ∉ J, v ξ = 0) (hfix : Matrix.vecMul v P = v)
    {η : I} (_hη : η ∈ J) :
    ∑ ξ ∈ J, v ξ * P ξ η = v η := by
  have hη := congrFun hfix η
  simp only [Matrix.vecMul, dotProduct] at hη
  rw [← hη]
  exact (Finset.sum_subset (f := fun ξ => v ξ * P ξ η)
    (Finset.subset_univ J)
    (fun ξ _ hξ => by rw [hv ξ hξ]; simp))

/-- **Zero-extension** (Lemma 2.5, `⇐`): if `v` is supported on
`J` and the restricted fixed-row equation holds on `J`, then
`vP = v` for an orthogonal projection `P`. -/
theorem fixed_of_restrict87B2 {I : Type*} [Fintype I]
    [DecidableEq I] {P : Matrix I I ℂ} (hPh : Pᴴ = P)
    (hP : P * P = P) {v : I → ℂ} {J : Finset I}
    (hv : ∀ ξ ∉ J, v ξ = 0)
    (hrestrict : ∀ η ∈ J, ∑ ξ ∈ J, v ξ * P ξ η = v η) :
    Matrix.vecMul v P = v := by
  rw [vecMul_eq_self_iff_qf87B2 hPh hP, qf87B2_eq_sum_vecMul]
  have hsum : ∑ η, Matrix.vecMul v P η * star (v η)
      = ∑ η ∈ J, v η * star (v η) := by
    rw [← Finset.sum_subset (Finset.subset_univ J)
      (s₁ := J) (f := fun η => Matrix.vecMul v P η * star (v η))
      (fun η _ hη => by rw [hv η hη]; simp)]
    apply Finset.sum_congr rfl
    intro η hη
    have hvec : Matrix.vecMul v P η = ∑ ξ ∈ J, v ξ * P ξ η := by
      simp only [Matrix.vecMul, dotProduct]
      exact (Finset.sum_subset (f := fun ξ => v ξ * P ξ η)
        (Finset.subset_univ J)
        (fun ξ _ hξ => by rw [hv ξ hξ]; simp)).symm
    rw [hvec, hrestrict η hη]
  rw [hsum, normSq87B2_cast]
  exact (Finset.sum_subset (f := fun η => v η * star (v η))
    (Finset.subset_univ J)
    (fun η _ hη => by rw [hv η hη]; simp))

/-- **Lemma 2.5 final step**: a fixed row supported on a single
frequency fiber `I_a`, constant `α ≠ 0` there, forces saturation
`c_a · σ = 1` (paper: `v^{[k,z]}` is a nonzero multiple of `e_z`,
fixed by `P`, hence `z` saturated by (2.7)). -/
theorem saturated_of_fixed_fiber87B2 {I : Type*} [Fintype I]
    [DecidableEq I] {P : Matrix I I ℂ} {z : I → ℤ} {a : ℤ}
    {σ : ℝ} (hPσ : ∀ ξ η : I, z ξ = a → z η = a → P ξ η = (σ : ℂ))
    {v : I → ℂ} {α : ℂ} (hα : α ≠ 0)
    (hv : ∀ ξ : I, v ξ = if z ξ = a then α else 0)
    (hfix : Matrix.vecMul v P = v)
    {ξ₀ : I} (hξ₀ : z ξ₀ = a) :
    ((fiber87B2 z a).card : ℝ) * σ = 1 := by
  have hentry := restrict_fixed87B2 (J := fiber87B2 z a)
    (v := v) (P := P)
    (fun ξ hξ => by
      rw [hv ξ, if_neg (fun h => hξ (mem_fiber87B2.mpr h))])
    hfix (mem_fiber87B2.mpr hξ₀)
  have hsum : ∑ ξ ∈ fiber87B2 z a, v ξ * P ξ ξ₀
      = ((fiber87B2 z a).card : ℂ) * α * (σ : ℂ) := by
    rw [Finset.sum_congr rfl (g := fun _ => α * (σ : ℂ)) (by
      intro ξ hξ
      rw [hv ξ, if_pos (mem_fiber87B2.mp hξ),
        hPσ ξ ξ₀ (mem_fiber87B2.mp hξ) hξ₀])]
    simp [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hsum, hv ξ₀, if_pos hξ₀] at hentry
  have hcomplex : ((fiber87B2 z a).card : ℂ) * (σ : ℂ) = 1 := by
    have h : α * (((fiber87B2 z a).card : ℂ) * (σ : ℂ))
        = α * 1 := by
      linear_combination hentry
    exact mul_left_cancel₀ hα h
  have hcast : ((((fiber87B2 z a).card : ℝ) * σ : ℝ) : ℂ)
      = ((1 : ℝ) : ℂ) := by
    push_cast
    exact hcomplex
  exact_mod_cast hcast


/-! ## §2.3 The `q`-point Fourier splitting (Lemma 2.3)

Paper: `L = qT` (`T = L/q`), `F[L] = 0`, columns matched into
groups with frequencies `z_g + jT` (`0 ≤ j < q`), `F' = (z_g)` in
`Z_T`, channel weights `w_s(t) = q·w(s+qt)`, and `P` is unitarily
equivalent to `⊕_s Q_s`, `Q_s = P(F', w_s)`.  The matching is taken
as the index presentation `G × Fin q` with frequencies
`z_g + jT` (the paper's "for any such matching"); existence of the
matching from `F[L] = 0` is the multiplicity step below.
We use the unnormalised DFT (paper's `H_q` has `q^{-1/2}`), so the
transformed row is `q·u'_t` in its channel instead of `√q·u'_t`,
and the transformed Gram matrix carries a compensating `q^{-1}`.
Ambient root `ζ` is primitive of order `L = qT`; reduced root
`ζ^q` (paper `ζ_T`), channel root `ζ^T` (paper `ζ_q`). -/

/-- Matched-group frequency list: index `(g, j)`, frequency
`z_g + jT` (Lemma 2.3 matching). -/
noncomputable def matchedFreq87B2 {G : Type*} (z : G → ℤ) (q T : ℕ) :
    G × Fin q → ℤ :=
  fun p => z p.1 + (p.2 : ℕ) * (T : ℤ)

/-- Channel weight `w_s(t) = q·w(s + q·t)` (Lemma 2.3). -/
noncomputable def channelWeight87B2 (q : ℕ) (w : ℕ → ℚ) (s : ℕ) :
    ℕ → ℚ :=
  fun t => q * w (s + q * t)

/-- Row entry in a matched group, eq. (2.6):
`u_{s+qt}(g,j) = ζ^{s z_g} (ζ^q)^{t z_g} (ζ^T)^{sj}`. -/
theorem row_channel87B2 {G : Type*} {ζ : ℂ} {q T : ℕ}
    (hζ : IsPrimitiveRoot ζ (q * T)) (hζ0 : ζ ≠ 0)
    (z : G → ℤ) (s t j : ℕ) (g : G) :
    ζ ^ (((s + q * t : ℕ) : ℤ) * (z g + (j : ℤ) * (T : ℤ)))
      = ζ ^ ((s : ℤ) * z g) * (ζ ^ q) ^ ((t : ℤ) * z g)
        * (ζ ^ T) ^ ((s : ℤ) * (j : ℤ)) := by
  have hζL : ζ ^ ((q * T : ℕ) : ℤ) = 1 := by
    rw [zpow_natCast]
    exact hζ.pow_eq_one
  have hexp : ((s + q * t : ℕ) : ℤ) * (z g + (j : ℤ) * (T : ℤ))
      = ((s : ℤ) * z g + (q : ℤ) * ((t : ℤ) * z g)
          + (T : ℤ) * ((s : ℤ) * (j : ℤ)))
        + ((q * T : ℕ) : ℤ) * ((t : ℤ) * (j : ℤ)) := by
    push_cast
    ring
  rw [hexp, zpow_add₀ hζ0, _root_.zpow_mul, hζL, _root_.one_zpow,
    mul_one, zpow_add₀ hζ0, zpow_add₀ hζ0]
  congr 1
  · congr 1
    exact _root_.zpow_mul ζ (q : ℤ) ((t : ℤ) * z g)
  · exact _root_.zpow_mul ζ (T : ℤ) ((s : ℤ) * (j : ℤ))

/-- Transformed row entry (paper `u_{s+qt}U`, unnormalised):
phase correction `ζ^{-k z_g}` times the DFT over the matched
group `∑_j (ζ^T)^{-jk} u_{s+qt}(g,j)`. -/
noncomputable def transRow87B2 {G : Type*} (ζ : ℂ) (z : G → ℤ)
    (q T k s t : ℕ) (g : G) : ℂ :=
  ζ ^ (-((k : ℤ) * z g))
    * ∑ j ∈ range q, (ζ ^ T) ^ (-((j : ℤ) * (k : ℤ)))
      * ζ ^ (((s + q * t : ℕ) : ℤ) * (z g + (j : ℤ) * (T : ℤ)))

/-- **Fourier splitting of character rows** (Lemma 2.3 proof):
the transformed row is `q·(ζ^q)^{t z_g}` in channel `k = s` and
`0` in every other channel.  No rank hypothesis. -/
theorem transRow87B2_eq {G : Type*} {ζ : ℂ} {q T : ℕ}
    (hq : 0 < q) (hT : 0 < T) (hζ : IsPrimitiveRoot ζ (q * T))
    (hζ0 : ζ ≠ 0)
    (z : G → ℤ) {k s : ℕ} (hk : k < q) (hs : s < q) (t : ℕ)
    (g : G) :
    transRow87B2 ζ z q T k s t g
      = if k = s then (q : ℂ) * (ζ ^ q) ^ ((t : ℤ) * z g) else 0 := by
  have hprim : IsPrimitiveRoot (ζ ^ T) q := by
    have h := hζ.pow_of_dvd (p := T) hT.ne' ⟨q, mul_comm q T⟩
    rwa [show q * T / T = q from by
      rw [mul_comm]; exact Nat.mul_div_cancel_left q hT] at h
  have hterm : ∀ j : ℕ,
      (ζ ^ T) ^ (-((j : ℤ) * (k : ℤ)))
          * ζ ^ (((s + q * t : ℕ) : ℤ) * (z g + (j : ℤ) * (T : ℤ)))
        = (ζ ^ ((s : ℤ) * z g) * (ζ ^ q) ^ ((t : ℤ) * z g))
          * (ζ ^ T) ^ ((j : ℤ) * ((s : ℤ) - (k : ℤ))) := by
    intro j
    rw [row_channel87B2 hζ hζ0 z s t j g]
    have hpow : (ζ ^ T) ^ (-((j : ℤ) * (k : ℤ)))
          * (ζ ^ T) ^ ((s : ℤ) * (j : ℤ))
        = (ζ ^ T) ^ ((j : ℤ) * ((s : ℤ) - (k : ℤ))) := by
      rw [← zpow_add₀ (pow_ne_zero T hζ0)]
      congr 1
      ring
    calc (ζ ^ T) ^ (-((j : ℤ) * (k : ℤ)))
          * (ζ ^ ((s : ℤ) * z g) * (ζ ^ q) ^ ((t : ℤ) * z g)
            * (ζ ^ T) ^ ((s : ℤ) * (j : ℤ)))
        = (ζ ^ ((s : ℤ) * z g) * (ζ ^ q) ^ ((t : ℤ) * z g))
          * ((ζ ^ T) ^ (-((j : ℤ) * (k : ℤ)))
            * (ζ ^ T) ^ ((s : ℤ) * (j : ℤ))) := by ring
      _ = (ζ ^ ((s : ℤ) * z g) * (ζ ^ q) ^ ((t : ℤ) * z g))
          * (ζ ^ T) ^ ((j : ℤ) * ((s : ℤ) - (k : ℤ))) := by
          rw [hpow]
  rw [transRow87B2, Finset.sum_congr rfl (fun j _ => hterm j),
    ← Finset.mul_sum,
    Paqbr82B1.orth_sum hprim hs hk]
  by_cases hks : k = s
  · rw [if_pos hks, if_pos hks.symm, ← hks]
    have hphase : ζ ^ (-((k : ℤ) * z g)) * ζ ^ ((k : ℤ) * z g) = 1 := by
      rw [← zpow_add₀ hζ0]
      simp
    calc ζ ^ (-((k : ℤ) * z g))
          * ((ζ ^ ((k : ℤ) * z g) * (ζ ^ q) ^ ((t : ℤ) * z g))
            * (q : ℂ))
        = (ζ ^ (-((k : ℤ) * z g)) * ζ ^ ((k : ℤ) * z g))
          * ((q : ℂ) * (ζ ^ q) ^ ((t : ℤ) * z g)) := by ring
      _ = (q : ℂ) * (ζ ^ q) ^ ((t : ℤ) * z g) := by
          rw [hphase, one_mul]
  · rw [if_neg hks, if_neg (fun h => hks h.symm)]
    simp

/-- Transformed Gram entry with the compensating `q^{-1}`
normalisation (paper `U^*PU` block entry). -/
noncomputable def transGram87B2 {G : Type*} (ζ : ℂ) (z : G → ℤ)
    (q T : ℕ) (w : ℕ → ℚ) (k : ℕ) (g : G) (k' : ℕ) (g' : G) : ℂ :=
  (q : ℂ)⁻¹ * ∑ s ∈ range q, ∑ t ∈ range T,
    (w (s + q * t) : ℂ) * star (transRow87B2 ζ z q T k s t g)
      * transRow87B2 ζ z q T k' s t g'

/-- **Exact `q`-channel splitting** (Lemma 2.3): the transformed
Gram matrix is block diagonal over channels, and the `k`-th block
is exactly `Q_k = P(F', w_k)` with reduced root `ζ^q`, base list
`z`, channel weights `w_k(t) = q·w(k+qt)`. -/
theorem transGram87B2_eq {G : Type*} {ζ : ℂ} {q T : ℕ}
    (hq : 0 < q) (hT : 0 < T) (hζ : IsPrimitiveRoot ζ (q * T))
    (hζ0 : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : G → ℤ) (w : ℕ → ℚ)
    {k k' : ℕ} (hk : k < q) (hk' : k' < q) (g g' : G) :
    transGram87B2 ζ z q T w k g k' g'
      = if k = k' then
          proj87B2 (ζ ^ q) z T (channelWeight87B2 q w k) g g'
        else 0 := by
  have hstarq : star (ζ ^ q) = (ζ ^ q)⁻¹ := by
    rw [star_pow, hstar, inv_pow]
  have hterm : ∀ s t : ℕ, s < q →
      (w (s + q * t) : ℂ) * star (transRow87B2 ζ z q T k s t g)
          * transRow87B2 ζ z q T k' s t g'
        = if s = k ∧ s = k' then
            (q : ℂ) * ((channelWeight87B2 q w k t : ℂ)
              * (ζ ^ q) ^ ((t : ℤ) * (z g' - z g)))
          else 0 := by
    intro s t hs
    rw [transRow87B2_eq hq hT hζ hζ0 z hk hs t g,
      transRow87B2_eq hq hT hζ hζ0 z hk' hs t g']
    by_cases h1 : k = s <;> by_cases h2 : k' = s
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1.symm, h2.symm⟩, h1]
      have hstarterm : star ((q : ℂ) * (ζ ^ q) ^ ((t : ℤ) * z g))
          = (q : ℂ) * (ζ ^ q) ^ (-((t : ℤ) * z g)) := by
        have h1 : star ((ζ ^ q) ^ ((t : ℤ) * z g))
            = (ζ ^ q) ^ (-((t : ℤ) * z g)) := by
          rw [← starRingEnd_apply, map_zpow₀, starRingEnd_apply,
            hstarq, _root_.inv_zpow, ← _root_.zpow_neg]
        have h2 : star (q : ℂ) = (q : ℂ) := by simp
        rw [star_mul, h1, h2, mul_comm]
      rw [hstarterm]
      have hpow : (ζ ^ q) ^ (-((t : ℤ) * z g))
            * (ζ ^ q) ^ ((t : ℤ) * z g')
          = (ζ ^ q) ^ ((t : ℤ) * (z g' - z g)) := by
        rw [← zpow_add₀ (pow_ne_zero q hζ0)]
        congr 1
        ring
      simp only [channelWeight87B2]
      push_cast
      linear_combination (norm := ring_nf)
        ((q : ℂ) * (q : ℂ) * (w (s + q * t) : ℂ)) * hpow
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2.symm)]
      simp
    · rw [if_neg h1, if_pos h2, if_neg (fun h => h1 h.1.symm)]
      simp
    · rw [if_neg h1, if_neg h2, if_neg (fun h => h1 h.1.symm)]
      simp
  rw [transGram87B2]
  by_cases hkk : k = k'
  · subst hkk
    rw [if_pos rfl]
    have hsum : ∑ s ∈ range q, ∑ t ∈ range T,
          (w (s + q * t) : ℂ) * star (transRow87B2 ζ z q T k s t g)
            * transRow87B2 ζ z q T k s t g'
        = ∑ t ∈ range T, (q : ℂ)
            * ((channelWeight87B2 q w k t : ℂ)
              * (ζ ^ q) ^ ((t : ℤ) * (z g' - z g))) := by
      rw [Finset.sum_eq_single k]
      · apply Finset.sum_congr rfl
        intro t _
        rw [hterm k t hk, if_pos ⟨rfl, rfl⟩]
      · intro s hs hsk
        apply Finset.sum_eq_zero
        intro t _
        rw [hterm s t (Finset.mem_range.mp hs),
          if_neg (fun h => hsk h.1)]
      · intro hcon
        exact absurd (Finset.mem_range.mpr hk) hcon
    rw [hsum, ← Finset.mul_sum, proj87B2_apply]
    have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    field_simp
  · rw [if_neg hkk]
    have hsum : ∑ s ∈ range q, ∑ t ∈ range T,
          (w (s + q * t) : ℂ) * star (transRow87B2 ζ z q T k s t g)
            * transRow87B2 ζ z q T k' s t g' = 0 := by
      apply Finset.sum_eq_zero
      intro s hs
      apply Finset.sum_eq_zero
      intro t _
      rw [hterm s t (Finset.mem_range.mp hs),
        if_neg (fun h => hkk (h.1.symm.trans h.2))]
    rw [hsum, mul_zero]

/-- Channel totals: `∑_s σ_s = q·σ` where `σ_s = w_s(Z_T)`
(Lemma 2.4 proof: `∑_s cσ_s = cqσ`). -/
theorem channel_total_sum87B2 (q T : ℕ) (w : ℕ → ℚ) :
    ∑ s ∈ range q, total87B2 T (channelWeight87B2 q w s)
      = q * total87B2 (q * T) w := by
  rw [total87B2, Paqbr82B1.sum_range_mul_top q T w]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [total87B2, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [channelWeight87B2]
  rw [mul_comm q t]

/-- **Lemma 2.4 channel arithmetic**: if every channel satisfies
`c·σ_s ≤ 1` (by (2.7) in the channel) and `∑_s c·σ_s = q`, then
every channel is saturated, `c·σ_s = 1` (paper: "Each of the `q`
terms must therefore equal `1`"). -/
theorem saturated_of_channel_sum87B2 {q : ℕ} {c : ℝ} {σs : ℕ → ℝ}
    (hle : ∀ s ∈ range q, c * σs s ≤ 1)
    (hsum : ∑ s ∈ range q, c * σs s = q) :
    ∀ s ∈ range q, c * σs s = 1 := by
  have hzero : ∑ s ∈ range q, (1 - c * σs s) = 0 := by
    rw [Finset.sum_sub_distrib, hsum]
    simp
  have hnonneg : ∀ s ∈ range q, 0 ≤ 1 - c * σs s :=
    fun s hs => by have := hle s hs; linarith
  intro s hs
  have h := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero s hs
  linarith


/-- Signed form of (2.6), for row inner products. -/
theorem row_channel_int87B2 {G : Type*} {ζ : ℂ} {q T : ℕ}
    (hζ : IsPrimitiveRoot ζ (q * T)) (hζ0 : ζ ≠ 0)
    (z : G → ℤ) (a b j : ℤ) (g : G) :
    ζ ^ ((a + (q : ℤ) * b) * (z g + j * (T : ℤ)))
      = ζ ^ (a * z g) * (ζ ^ q) ^ (b * z g)
        * (ζ ^ T) ^ (a * j) := by
  have hζL : ζ ^ ((q * T : ℕ) : ℤ) = 1 := by
    rw [zpow_natCast]
    exact hζ.pow_eq_one
  have hexp : (a + (q : ℤ) * b) * (z g + j * (T : ℤ))
      = (a * z g + (q : ℤ) * (b * z g) + (T : ℤ) * (a * j))
        + ((q * T : ℕ) : ℤ) * (b * j) := by
    push_cast
    ring
  rw [hexp, zpow_add₀ hζ0, _root_.zpow_mul, hζL, _root_.one_zpow,
    mul_one, zpow_add₀ hζ0, zpow_add₀ hζ0]
  congr 1
  · congr 1
    exact _root_.zpow_mul ζ (q : ℤ) (b * z g)
  · exact _root_.zpow_mul ζ (T : ℤ) (a * j)

/-- **Channel inner product** (Lemma 2.3, components paragraph):
`u_{s+qt} u_{r+qh}^* = q·δ_{s,r}·u'_t u'^*_h`, in mask form. -/
theorem mask_matched87B2 {G : Type*} [Fintype G] {ζ : ℂ} {q T : ℕ}
    (hq : 0 < q) (hT : 0 < T) (hζ : IsPrimitiveRoot ζ (q * T))
    (hζ0 : ζ ≠ 0) (z : G → ℤ) {s r : ℕ} (hs : s < q) (hr : r < q)
    (t h : ℕ) :
    mask87B2 ζ (matchedFreq87B2 z q T)
        (((s + q * t : ℕ) : ℤ) - ((r + q * h : ℕ) : ℤ))
      = if s = r then
          (q : ℂ) * mask87B2 (ζ ^ q) z ((t : ℤ) - (h : ℤ))
        else 0 := by
  have hprim : IsPrimitiveRoot (ζ ^ T) q := by
    have h := hζ.pow_of_dvd (p := T) hT.ne' ⟨q, mul_comm q T⟩
    rwa [show q * T / T = q from by
      rw [mul_comm]; exact Nat.mul_div_cancel_left q hT] at h
  set d : ℤ := ((s + q * t : ℕ) : ℤ) - ((r + q * h : ℕ) : ℤ) with hd
  have hd_eq : d = ((s : ℤ) - (r : ℤ))
      + (q : ℤ) * ((t : ℤ) - (h : ℤ)) := by
    rw [hd]
    push_cast
    ring
  have hsum : mask87B2 ζ (matchedFreq87B2 z q T) d
      = ∑ g, ∑ j ∈ range q, ζ ^ (d * (z g + (j : ℤ) * (T : ℤ))) := by
    simp only [mask87B2, matchedFreq87B2]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro g _
    exact Fin.sum_univ_eq_sum_range
      (fun j => ζ ^ (d * (z g + (j : ℤ) * (T : ℤ)))) q
  have hterm : ∀ (g : G) (j : ℕ),
      ζ ^ (d * (z g + (j : ℤ) * (T : ℤ)))
        = (ζ ^ (((s : ℤ) - (r : ℤ)) * z g)
            * (ζ ^ q) ^ (((t : ℤ) - (h : ℤ)) * z g))
          * (ζ ^ T) ^ ((j : ℤ) * ((s : ℤ) - (r : ℤ))) := by
    intro g j
    rw [hd_eq, row_channel_int87B2 hζ hζ0 z _ _ _ g]
    congr 1
    rw [mul_comm ((s : ℤ) - (r : ℤ)) (j : ℤ)]
  rw [hsum]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [← Finset.sum_mul, Paqbr82B1.orth_sum hprim hs hr]
  by_cases hsr : s = r
  · subst hsr
    rw [if_pos rfl, if_pos rfl]
    simp only [mask87B2, sub_self, zero_mul, zpow_zero, one_mul]
    rw [mul_comm]
  · rw [if_neg hsr, if_neg hsr, mul_zero]

/-- Adjacency in a channel iff adjacency of the lifted points;
cross-channel points are never adjacent (Lemma 2.3 components). -/
theorem adjSupp_channel87B2 {G : Type*} [Fintype G] [DecidableEq G]
    {ζ : ℂ} {q T : ℕ} (hq : 0 < q) (hT : 0 < T)
    (hζ : IsPrimitiveRoot ζ (q * T)) (hζ0 : ζ ≠ 0) (z : G → ℤ)
    (w : ℕ → ℚ) {s t h : ℕ} (hs : s < q) (ht : t < T) (hh : h < T) :
    adjSupp87B2 (ζ ^ q) z T (channelWeight87B2 q w s) t h
      ↔ adjSupp87B2 ζ (matchedFreq87B2 z q T) (q * T) w
        (s + q * t) (s + q * h) := by
  have hbound : ∀ u : ℕ, u < T → s + q * u < q * T := by
    intro u hu
    have h1 : s + q * u < q * (u + 1) := by
      rw [Nat.mul_succ]
      omega
    have h2 : q * (u + 1) ≤ q * T := Nat.mul_le_mul_left q hu
    omega
  have hpos : ∀ u : ℕ, 0 < channelWeight87B2 q w s u
      ↔ 0 < w (s + q * u) := by
    intro u
    simp only [channelWeight87B2]
    constructor
    · intro hpos
      by_contra hcon
      push Not at hcon
      have : (q : ℚ) * w (s + q * u) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hq.le) hcon
      linarith
    · intro hpos
      exact mul_pos (by exact_mod_cast hq) hpos
  have hmask : mask87B2 ζ (matchedFreq87B2 z q T)
        (((s + q * t : ℕ) : ℤ) - ((s + q * h : ℕ) : ℤ))
      = (q : ℂ) * mask87B2 (ζ ^ q) z ((t : ℤ) - (h : ℤ)) := by
    rw [mask_matched87B2 hq hT hζ hζ0 z hs hs t h, if_pos rfl]
  constructor
  · rintro ⟨-, -, hwt, hwh, hne, hsum⟩
    refine ⟨hbound t ht, hbound h hh, (hpos t).mp hwt,
      (hpos h).mp hwh, fun heq => hne ?_, ?_⟩
    · have : q * t = q * h := by omega
      exact Nat.eq_of_mul_eq_mul_left hq this
    · show mask87B2 ζ (matchedFreq87B2 z q T)
          (((s + q * t : ℕ) : ℤ) - ((s + q * h : ℕ) : ℤ)) ≠ 0
      rw [hmask]
      exact mul_ne_zero (by exact_mod_cast hq.ne') hsum
  · rintro ⟨-, -, hwt, hwh, hne, hsum⟩
    refine ⟨ht, hh, (hpos t).mpr hwt, (hpos h).mpr hwh,
      fun heq => hne (by rw [heq]), ?_⟩
    have hsum' : mask87B2 ζ (matchedFreq87B2 z q T)
        (((s + q * t : ℕ) : ℤ) - ((s + q * h : ℕ) : ℤ)) ≠ 0 := hsum
    rw [hmask] at hsum'
    show mask87B2 (ζ ^ q) z ((t : ℤ) - (h : ℤ)) ≠ 0
    exact fun hzero => hsum' (by rw [hzero, mul_zero])

/-- Cross-channel points have zero row inner product, hence are
not adjacent (Lemma 2.3: "zero inner products between
channels"). -/
theorem not_adjSupp_cross_channel87B2 {G : Type*} [Fintype G]
    [DecidableEq G] {ζ : ℂ} {q T : ℕ} (hq : 0 < q) (hT : 0 < T)
    (hζ : IsPrimitiveRoot ζ (q * T)) (hζ0 : ζ ≠ 0) (z : G → ℤ)
    (w : ℕ → ℚ) {s r t h : ℕ} (hs : s < q) (hr : r < q)
    (hsr : s ≠ r) :
    ¬ adjSupp87B2 ζ (matchedFreq87B2 z q T) (q * T) w
      (s + q * t) (r + q * h) := by
  rintro ⟨-, -, -, -, -, hsum⟩
  have hsum' : mask87B2 ζ (matchedFreq87B2 z q T)
      (((s + q * t : ℕ) : ℤ) - ((r + q * h : ℕ) : ℤ)) ≠ 0 := hsum
  rw [mask_matched87B2 hq hT hζ hζ0 z hs hr t h, if_neg hsr] at hsum'
  exact hsum' rfl

/-- Component weight in a channel is `q` times the original
weight: `w_s(C') = q·w(C)` (Lemma 2.3). -/
theorem channel_weight_image87B2 {q : ℕ} (hq : 0 < q) (w : ℕ → ℚ)
    (s : ℕ) (C : Finset ℕ) :
    ∑ t ∈ C, channelWeight87B2 q w s t
      = q * ∑ x ∈ C.image (fun t => s + q * t), w x := by
  rw [Finset.sum_image (by
    intro a _ b _ hab
    simp only at hab
    have : q * a = q * b := by omega
    exact Nat.eq_of_mul_eq_mul_left hq this), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rfl

/-- `R_d` transfer across a channel (Lemma 2.3 conclusion):
`q` is a unit in `Z_(p)` for `p ∤ q`, so the channel component
weight lies in `p^{-d}Z_(p)` iff the original does. -/
theorem inLocal_channel87B2 {p d q : ℕ} (hp : p.Prime)
    (hq : 0 < q) (hpq : ¬ p ∣ q) (w : ℕ → ℚ) (s : ℕ)
    (C : Finset ℕ) :
    Paqbr83C1.InLocal83C1 p d (∑ t ∈ C, channelWeight87B2 q w s t)
      ↔ Paqbr83C1.InLocal83C1 p d
        (∑ x ∈ C.image (fun t => s + q * t), w x) := by
  rw [channel_weight_image87B2 hq w s C]
  constructor
  · intro h
    have hdiv := Paqbr83C1.inLocal_div_nat83C1 hp hpq h
    have heq : (q * ∑ x ∈ C.image (fun t => s + q * t), w x) / q
        = ∑ x ∈ C.image (fun t => s + q * t), w x := by
      field_simp
    rwa [heq] at hdiv
  · intro h
    have hmul := Paqbr83C1.inLocal_mul_int83C1 (q := (q : ℤ)) h
    have heq : ((q : ℤ) : ℚ)
          * ∑ x ∈ C.image (fun t => s + q * t), w x
        = q * ∑ x ∈ C.image (fun t => s + q * t), w x := by
      push_cast
      ring
    rwa [heq] at hmul


/-- **Component correspondence across channels** (Lemma 2.3):
`t, h` are connected in channel `s` iff `s+qt, s+qh` are connected
in the original support graph.  A path in the original graph
cannot leave channel `s`, by cross-channel orthogonality. -/
theorem compSupp_channel87B2 {G : Type*} [Fintype G]
    [DecidableEq G] {ζ : ℂ} {q T : ℕ} (hq : 0 < q) (hT : 0 < T)
    (hζ : IsPrimitiveRoot ζ (q * T)) (hζ0 : ζ ≠ 0) (z : G → ℤ)
    (w : ℕ → ℚ) {s t h : ℕ} (hs : s < q) (ht : t < T) (hh : h < T) :
    compSupp87B2 (ζ ^ q) z T (channelWeight87B2 q w s) t h
      ↔ compSupp87B2 ζ (matchedFreq87B2 z q T) (q * T) w
        (s + q * t) (s + q * h) := by
  constructor
  · intro hcomp
    induction hcomp with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hadj ih =>
      rename_i a b
      exact Relation.ReflTransGen.trans (ih hadj.1)
        (Relation.ReflTransGen.single
          ((adjSupp_channel87B2 hq hT hζ hζ0 z w hs hadj.1
            hadj.2.1).mp hadj))
  · intro hcomp
    have key : ∀ x : ℕ,
        compSupp87B2 ζ (matchedFreq87B2 z q T) (q * T) w
            (s + q * t) x
          → ∃ u : ℕ, x = s + q * u ∧ u < T
            ∧ compSupp87B2 (ζ ^ q) z T (channelWeight87B2 q w s)
              t u := by
      intro x hx
      induction hx with
      | refl => exact ⟨t, rfl, ht, Relation.ReflTransGen.refl⟩
      | tail _ hadj ih =>
        rename_i a y hpath
        obtain ⟨u, rfl, hu, hcomp'⟩ := ih
        have hadj0 := hadj
        obtain ⟨-, hylt, -, -, -⟩ := hadj
        -- decompose `y = s' + q·u'`
        set s' := y % q with hs'def
        set u' := y / q with hu'def
        have hs' : s' < q := Nat.mod_lt y hq
        have hu' : u' < T := by
          rw [hu'def, Nat.div_lt_iff_lt_mul hq]
          calc y < q * T := hylt
            _ = T * q := by ring
        have hy_eq : y = s' + q * u' := by
          rw [hs'def, hu'def]
          exact (Nat.mod_add_div y q).symm
        have hss' : s' = s := by
          by_contra hne
          have hadj' : adjSupp87B2 ζ (matchedFreq87B2 z q T)
              (q * T) w (s + q * u) (s' + q * u') := by
            rwa [hy_eq] at hadj0
          exact not_adjSupp_cross_channel87B2 hq hT hζ hζ0 z w hs
            hs' (fun h => hne h.symm) hadj'
        refine ⟨u', by rw [hy_eq, hss'], hu', ?_⟩
        refine Relation.ReflTransGen.trans hcomp'
          (Relation.ReflTransGen.single ?_)
        have hadj' : adjSupp87B2 ζ (matchedFreq87B2 z q T)
            (q * T) w (s + q * u) (s + q * u') := by
          rwa [hy_eq, hss'] at hadj0
        exact (adjSupp_channel87B2 hq hT hζ hζ0 z w hs hu hu').mpr
          hadj'
    obtain ⟨u, hu_eq, -, hcomp'⟩ := key _ hcomp
    have : u = h := by
      have hmul : q * u = q * h := by omega
      exact Nat.eq_of_mul_eq_mul_left hq hmul
    rwa [this] at hcomp'

/-! ## Lemma 2.3 matching multiplicity: `F[L] = 0` forces equal
multiplicities in each matched group -/

/-- Multiplicity of residue `t` in the frequency list modulo `L`. -/
noncomputable def cnt87B2 {I : Type*} [Fintype I] [DecidableEq I]
    (z : I → ℤ) (L t : ℕ) : ℕ :=
  (Finset.univ.filter (fun ξ => (z ξ % (L : ℤ)).toNat = t)).card

/-- Mask as count sum: `M_F(ζ) = ∑_{t<L} c_t ζ^t` when `ζ^L = 1`. -/
theorem mask_eq_sum_cnt87B2 {I : Type*} [Fintype I] [DecidableEq I]
    {ζ : ℂ} {L : ℕ} (hL : 0 < L) (hζL : ζ ^ (L : ℤ) = 1)
    (hζ0 : ζ ≠ 0) (z : I → ℤ) :
    mask87B2 ζ z 1
      = ∑ t ∈ range L, (cnt87B2 z L t : ℂ) * ζ ^ (t : ℤ) := by
  have hterm : ∀ ξ : I, ζ ^ ((1 : ℤ) * z ξ)
      = ζ ^ (((z ξ % (L : ℤ)).toNat : ℕ) : ℤ) := by
    intro ξ
    have hdecomp : z ξ = (L : ℤ) * (z ξ / (L : ℤ))
        + ((z ξ % (L : ℤ)).toNat : ℤ) := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _
        (by exact_mod_cast hL.ne'))]
      have h := Int.ediv_mul_add_emod (z ξ) (L : ℤ)
      linear_combination -h
    have hexp : (1 : ℤ) * z ξ
        = (L : ℤ) * (z ξ / (L : ℤ))
          + ((z ξ % (L : ℤ)).toNat : ℤ) := by
      rw [one_mul]
      exact hdecomp
    rw [hexp, zpow_add₀ hζ0, _root_.zpow_mul, hζL,
      _root_.one_zpow, one_mul]
  rw [mask87B2, Finset.sum_congr rfl (fun ξ _ => hterm ξ)]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun ξ => (z ξ % (L : ℤ)).toNat) (t := range L)
    (by
      intro ξ _
      simp only [Finset.mem_range]
      have h1 : z ξ % (L : ℤ) < (L : ℤ) :=
        Int.emod_lt_of_pos _ (by exact_mod_cast hL)
      have h2 := Int.emod_nonneg (z ξ)
        (by exact_mod_cast hL.ne' : (L : ℤ) ≠ 0)
      omega)]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_congr rfl (g := fun _ => ζ ^ (t : ℤ)) (by
    intro ξ hξ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hξ
    rw [hξ])]
  simp [cnt87B2, Finset.sum_const, nsmul_eq_mul]

/-- **Equal multiplicities in matched groups** (Lemma 2.3 proof,
first paragraph, via Lemma 1.1 / Batch83C1): if `ζ` is primitive
of order `L = q^{k+1}` and `F[L] = M_F(ζ) = 0`, then for every
base residue `r < q^k = T` the frequencies `r + jT` (`0 ≤ j < q`)
all have the same multiplicity `c_r`. -/
theorem cnt_eq_of_mask_eq_zero87B2 {I : Type*} [Fintype I]
    [DecidableEq I] {q k : ℕ} (hq : q.Prime) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (q ^ (k + 1))) (hζ0 : ζ ≠ 0)
    (z : I → ℤ) (hmask : mask87B2 ζ z 1 = 0)
    {r : ℕ} (hr : r < q ^ k) {j j' : ℕ} (hj : j < q)
    (hj' : j' < q) :
    cnt87B2 z (q ^ (k + 1)) (r + j * q ^ k)
      = cnt87B2 z (q ^ (k + 1)) (r + j' * q ^ k) := by
  have hL : 0 < q ^ (k + 1) := pow_pos hq.pos _
  have hζL : ζ ^ ((q ^ (k + 1) : ℕ) : ℤ) = 1 := by
    rw [zpow_natCast]
    exact hζ.pow_eq_one
  have hsum : ∑ t ∈ range (q ^ (k + 1)),
      (cnt87B2 z (q ^ (k + 1)) t : ℂ) * ζ ^ t = 0 := by
    have h := mask_eq_sum_cnt87B2 hL hζL hζ0 z
    rw [hmask] at h
    simpa only [zpow_natCast] using h.symm
  have hr' : r < q ^ (k + 1 - 1) := by
    have : k + 1 - 1 = k := by omega
    rwa [this]
  have h := Paqbr83C1.count_eq_of_mask_eq_zero83C1 hq
    (s := k + 1) (by omega) hζ (cnt87B2 z (q ^ (k + 1))) hsum
    hr' hj hj'
  have hkk : k + 1 - 1 = k := by omega
  rwa [hkk] at h


/-! ## Regression (true calls) and residual

**Proved in this module** (Song–Wang arXiv:2611.38476v1):
§2.2 ambient change (2.5) with conjugation
`P(F,w) = D_{x₀}^* P(F̃,w̃) D_{x₀}`, projection/adjacency/
component/total-weight preservation; Lemma 2.3 matched-group row
splitting (2.6), exact block-diagonal channel Gram identity with
blocks `Q_s = P(F', w_s)`, `w_s(t) = q·w(s+qt)`, channel inner
product `q·δ_{s,r}`, adjacency/component correspondence,
`w_s(C') = q·w(C)`, `R_d` transfer, equal multiplicities from
`F[L] = 0` via Lemma 1.1; (2.7) repeated-frequency bound and
saturation criterion; Lemma 2.4 channel saturation arithmetic;
Lemma 2.5 zero-extension and final fiber saturation step.

**Residual (exact, not assumed anywhere above):**
1. Lemma 2.3 matching *existence* as an index equivalence
   `I ≃ G × Fin q` constructed from the equal multiplicities
   `cnt_eq_of_mask_eq_zero87B2`; the splitting identities are
   proved for the matched presentation `matchedFreq87B2`, which
   is the paper's "for any such matching" form.
2. Lemma 2.4 induction assembly: Lemma 2.2 (least coset size,
   `F[L] = 0` when the row graph has ≥2 components) plus
   induction on the `q`-exponent combining §2.2, Lemma 2.3
   components and the channel arithmetic proved here, to get
   `w(C) = q^{-r_C}σ` for every component.
3. Lemma 2.5 induction step: coefficient comparison in the basis
   `1, η, …, η^{q-1}` of `Q(η)`, `η = ζ_{q^ℓ}`, over
   `Q(ζ_{q^{ℓ-1}})`, splitting `J_{j,c}` into the `J_e` classes
   (paper eq. (2.8) and following); zero-extension and the final
   saturation step are proved, the cyclotomic basis step is not.
4. §3 block-diagonal/diagonal-phase lemmas, §§4–5 row compression
   and proportions, Malikiosis §1.2 structure: other lines /
   later batches.  `hTwoPrimary'` and PAQBR remain unproved;
   no full-row-rank hypothesis was used. -/

/-- Regression: concrete evaluations plus true specialisations of
the ambient, splitting, saturation and multiplicity theorems. -/
theorem regression87B2 :
    channelWeight87B2 2 (fun x => (x : ℚ)) 1 3 = 14
      ∧ total87B2 4 (fun _ => (1 : ℚ) / 2) = 2
      ∧ (∀ s ∈ range 2, (1 : ℝ) * (fun _ => (1 : ℝ)) s = 1) := by
  refine ⟨by norm_num [channelWeight87B2], by norm_num [total87B2], ?_⟩
  exact saturated_of_channel_sum87B2 (q := 2) (c := 1)
    (σs := fun _ => 1) (fun s _ => by norm_num) (by norm_num)

theorem regression87B2_abstract {G : Type*} [Fintype G]
    [DecidableEq G] {ζ : ℂ} {q T : ℕ} (hq : 0 < q) (hT : 0 < T)
    (hζ : IsPrimitiveRoot ζ (q * T)) (hζ0 : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : G → ℤ) (w : ℕ → ℚ)
    {k : ℕ} (hk : k < q) (g : G) :
    transGram87B2 ζ z q T w k g k g
        = proj87B2 (ζ ^ q) z T (channelWeight87B2 q w k) g g
      ∧ mask87B2 ζ (matchedFreq87B2 z q T)
          (((k + q * 0 : ℕ) : ℤ) - ((k + q * 0 : ℕ) : ℤ))
        = (q : ℂ) * mask87B2 (ζ ^ q) z ((0 : ℤ) - (0 : ℤ)) := by
  constructor
  · rw [transGram87B2_eq hq hT hζ hζ0 hstar z w hk hk g g,
      if_pos rfl]
  · rw [mask_matched87B2 hq hT hζ hζ0 z hk hk 0 0, if_pos rfl]
    norm_num

#print axioms proj_ambient87B2
#print axioms proj_ambient87B2_isProj
#print axioms compSupp_ambient87B2
#print axioms transRow87B2_eq
#print axioms transGram87B2_eq
#print axioms mask_matched87B2
#print axioms compSupp_channel87B2
#print axioms cnt_eq_of_mask_eq_zero87B2
#print axioms card_mul_le_one87B2
#print axioms indRow_fixed_iff_saturated87B2
#print axioms saturated_proj87B2
#print axioms fixed_of_restrict87B2
#print axioms saturated_of_fixed_fiber87B2
#print axioms saturated_of_channel_sum87B2
#print axioms regression87B2
#print axioms regression87B2_abstract


end Paqbr87B2
