module

public import Mathlib

@[expose] public section

namespace Paqbr82C1

open Matrix Finset

/-!
# Batch 82, line C1: P3 odd exponent-one absent prime receiver

Paper: PAQBR-main §3.  Contents:
* `halmos_commute82C1`: the Halmos commutation core.  Two orthogonal
  projections `A B`, a partition of unity `E t` (`t : Fin s`, `s ≥ 3`)
  commuting with `A - B`, and the compression identity
  `A * E t * B = (s:ℂ)⁻¹ • (A * B)` for every `t`, force `A * B = B * A`.
  The proof is purely algebraic (no spectral theorem needed): for
  `X = A * B - B * A` one gets `E t * X + X * E t = (2/s) • X`, hence
  `E t * X * E t = 0` (as `2/s ≠ 2`) and then `E t * X = 0` (as
  `2/s ≠ 1`, i.e. `s ≠ 2`); summing over `t` gives `X = 0`.  This is the
  algebraic shadow of the paper's `±u` eigenspace argument, where the
  same two numerical facts `s > 2` exclude the generic Halmos block.
* `proj_add_eq_smul_one_eq_zero`: two orthogonal projections with
  `P + Q = c • 1`, `c < 1` real, are both zero (the paper's
  `E_t⁺ + E_t⁻ = 2I/s` impossibility, in standalone form).
* Dephased projections `A_i = D^{-i} P_i D^i` for
  `D = Σ_t ζ^t E_t`, and relative Galois coefficient separation.
-/

/-- **Halmos commutation core (P3).**  If `A B` are orthogonal projections,
`E : Fin s → Matrix n n ℂ` is a partition of unity into orthogonal
projections commuting with `A - B`, `s ≥ 3`, and every compression
`A * E t * B` equals `(s:ℂ)⁻¹ • (A * B)`, then `A` and `B` commute. -/
theorem halmos_commute82C1 {n : Type*} [Fintype n] [DecidableEq n]
    {s : ℕ} (hs : 3 ≤ s)
    (A B : Matrix n n ℂ)
    (hAh : Aᴴ = A) (hA : A * A = A)
    (hBh : Bᴴ = B) (hB : B * B = B)
    (E : Fin s → Matrix n n ℂ)
    (hEh : ∀ t, (E t)ᴴ = E t) (hE : ∀ t, E t * E t = E t)
    (hsum : ∑ t, E t = 1)
    (hcomm : ∀ t, (A - B) * E t = E t * (A - B))
    (hcross : ∀ t, A * E t * B = (s : ℂ)⁻¹ • (A * B)) :
    A * B = B * A := by
  set c : ℂ := (s : ℂ)⁻¹ with hc
  have hs0 : (s : ℂ) ≠ 0 := by
    exact_mod_cast (by omega : s ≠ 0)
  have hc1 : c ≠ 1 := by
    intro h
    rw [hc, inv_eq_one] at h
    have : s = 1 := by exact_mod_cast h
    omega
  have h2c1 : 2 * c ≠ 1 := by
    intro h
    rw [hc] at h
    field_simp at h
    have : s = 2 := by exact_mod_cast h.symm
    omega
  -- Adjoint compression identity.
  have hcross' : ∀ t, B * E t * A = c • (B * A) := by
    intro t
    have h := congrArg Matrix.conjTranspose (hcross t)
    simp only [Matrix.conjTranspose_mul, hAh, hBh, hEh t,
      Matrix.conjTranspose_smul] at h
    simpa [mul_assoc, hc] using h
  -- Key identity for `X = A * B - B * A`.
  set X : Matrix n n ℂ := A * B - B * A with hX
  have hkey : ∀ t, E t * X + X * E t = (2 * c) • X := by
    intro t
    have hid : E t * X + X * E t
        = (A * E t * B + A * E t * B) - (B * E t * A + B * E t * A) := by
      rw [hX]
      linear_combination (norm := noncomm_ring)
        hcomm t - hcomm t * B - A * hcomm t - hcomm t * A - B * hcomm t
          + hA * E t - E t * hA - hB * E t + E t * hB
    rw [hid, hcross t, hcross' t, hX]
    module
  -- Hence `E t * X * E t = 0`, using `2 * c ≠ 2`.
  have hEXE : ∀ t, E t * X * E t = 0 := by
    intro t
    have h : E t * X * E t + E t * X * E t = (2 * c) • (E t * X * E t) := by
      calc E t * X * E t + E t * X * E t
          = E t * (E t * X + X * E t) * E t := by
            rw [Matrix.mul_add, Matrix.add_mul]
            congr 1
            · rw [← mul_assoc (E t) (E t) X, hE t]
            · rw [← mul_assoc (E t) X (E t), mul_assoc (E t * X) (E t) (E t),
                hE t]
        _ = E t * ((2 * c) • X) * E t := by rw [hkey t]
        _ = (2 * c) • (E t * X * E t) := by
            simp [mul_assoc]
    have h' : ((2 : ℂ) - 2 * c) • (E t * X * E t) = 0 := by
      rw [sub_smul, two_smul, h, sub_self]
    rcases smul_eq_zero.mp h' with h0 | h0
    · exfalso
      apply hc1
      have : (2 : ℂ) * c = 2 := by linear_combination -h0
      linear_combination this / 2
    · exact h0
  -- Hence `E t * X = 0`, using `2 * c ≠ 1` (this is where `s ≥ 3` bites).
  have hEX : ∀ t, E t * X = 0 := by
    intro t
    have h : E t * X = (2 * c) • (E t * X) := by
      calc E t * X = E t * (E t * X + X * E t) := by
            simp [Matrix.mul_add, ← mul_assoc, hE t, hEXE t]
        _ = E t * ((2 * c) • X) := by rw [hkey t]
        _ = (2 * c) • (E t * X) := by
            simp
    have h' : (1 - 2 * c) • (E t * X) = 0 := by
      rw [sub_smul, one_smul, ← h, sub_self]
    rcases smul_eq_zero.mp h' with h0 | h0
    · exfalso
      apply h2c1
      linear_combination -h0
    · exact h0
  -- Sum over `t`.
  have hX0 : X = 0 := by
    calc X = (∑ t, E t) * X := by rw [hsum, Matrix.one_mul]
      _ = ∑ t, E t * X := by rw [Finset.sum_mul]
      _ = 0 := by simp [hEX]
  rw [hX] at hX0
  exact eq_of_sub_eq_zero hX0

/-- **Projection-sum lemma.**  Two orthogonal projections `P Q` with
`P + Q = c • 1` for a real `c < 1` are both zero.  (In the paper this is
the impossibility of `E_t⁺ + E_t⁻ = (2/s) I` for `s > 2`.) -/
theorem proj_add_eq_smul_one_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    (P Q : Matrix n n ℂ)
    (_hPh : Pᴴ = P) (hP : P * P = P)
    (_hQh : Qᴴ = Q) (hQ : Q * Q = Q)
    {c : ℝ} (hc : c < 1)
    (hsum : P + Q = (c : ℂ) • (1 : Matrix n n ℂ)) :
    P = 0 ∧ Q = 0 := by
  have hc1 : (c : ℂ) - 1 ≠ 0 := by
    intro h
    have : c = 1 := by
      have h' : (c : ℂ) = 1 := by linear_combination h
      exact_mod_cast h'
    linarith
  -- `P * Q = (c - 1) • P` and `P * Q = (c - 1) • Q`, so `P = Q`.
  have hPQ1 : P * Q = ((c : ℂ) - 1) • P := by
    have h : P * (P + Q) = P * ((c : ℂ) • (1 : Matrix n n ℂ)) := by rw [hsum]
    simp only [Matrix.mul_add, hP, Matrix.mul_smul, Matrix.mul_one] at h
    rw [sub_smul, one_smul, eq_sub_iff_add_eq, add_comm]
    exact h
  have hPQ2 : P * Q = ((c : ℂ) - 1) • Q := by
    have h : (P + Q) * Q = ((c : ℂ) • (1 : Matrix n n ℂ)) * Q := by rw [hsum]
    simp only [Matrix.add_mul, hQ, Matrix.smul_mul, Matrix.one_mul] at h
    rw [sub_smul, one_smul, eq_sub_iff_add_eq]
    exact h
  have hPQ : P = Q := by
    have h : ((c : ℂ) - 1) • P = ((c : ℂ) - 1) • Q := by rw [← hPQ1, hPQ2]
    exact smul_right_injective _ hc1 h
  -- Then `P = P * P = P * Q = (c - 1) • P`, and `c - 1 ≠ 1` as `c < 1 < 2`.
  have hP0 : P = 0 := by
    have h : ((c : ℂ) - 2) • P = 0 := by
      have h1 : P = ((c : ℂ) - 1) • P := by
        calc P = P * P := hP.symm
          _ = P * Q := by rw [hPQ]
          _ = ((c : ℂ) - 1) • P := hPQ1
      rw [show ((c : ℂ) - 2) • P = ((c : ℂ) - 1) • P - P by module]
      rw [← h1, sub_self]
    rcases smul_eq_zero.mp h with h0 | h0
    · exfalso
      have : c = 2 := by
        have h' : (c : ℂ) = 2 := by linear_combination h0
        exact_mod_cast h'
      linarith
    · exact h0
  exact ⟨hP0, hPQ ▸ hP0⟩

/-! ## Dephased projections

`E : Fin s → Matrix n n ℂ` is a partition of unity into pairwise
orthogonal orthogonal projections (the physical column-tag masks of
PAQBR-main §3), `ζ` a primitive `s`-th root of unity, and
`D = Σ_t ζ^t • E t` the dephasing unitary.  The dephased projections are
`A_i = D^{-i} P_i D^i`, written `(D^i)ᴴ * P i * D^i`. -/

section Dephased

variable {n : Type*} [Fintype n] [DecidableEq n] {s : ℕ}

/-- Multiplication in the diagonal algebra spanned by a pairwise
orthogonal family of projections. -/
theorem sum_smul_proj_mul {E : Fin s → Matrix n n ℂ}
    (hE : ∀ t, E t * E t = E t)
    (hortho : ∀ t u, t ≠ u → E t * E u = 0)
    (f g : Fin s → ℂ) :
    (∑ t, f t • E t) * (∑ t, g t • E t) = ∑ t, (f t * g t) • E t := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  trans (f t • E t) * (g t • E t)
  · refine Finset.sum_eq_single t (fun u _ hut => ?_) (by simp)
    simp [hortho t u (Ne.symm hut)]
  · calc (f t • E t) * (g t • E t) = (f t * g t) • (E t * E t) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = (f t * g t) • E t := by rw [hE t]

/-- The dephasing unitary `D = Σ_t ζ^t • E t`. -/
noncomputable def dephaseUnitary (E : Fin s → Matrix n n ℂ) (ζ : ℂ) :
    Matrix n n ℂ :=
  ∑ t : Fin s, ζ ^ (t : ℕ) • E t

theorem dephaseUnitary_pow {E : Fin s → Matrix n n ℂ}
    (hE : ∀ t, E t * E t = E t)
    (hortho : ∀ t u, t ≠ u → E t * E u = 0)
    (hsum : ∑ t, E t = 1) (ζ : ℂ) (k : ℕ) :
    (dephaseUnitary E ζ) ^ k = ∑ t : Fin s, (ζ ^ (t : ℕ)) ^ k • E t := by
  induction k with
  | zero => simp [hsum]
  | succ k ih =>
    rw [pow_succ, ih]
    unfold dephaseUnitary
    rw [sum_smul_proj_mul hE hortho]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [pow_succ', mul_comm]

/-- `D ^ s = 1` for `ζ` a primitive `s`-th root of unity. -/
theorem dephaseUnitary_pow_card {E : Fin s → Matrix n n ℂ}
    (hE : ∀ t, E t * E t = E t)
    (hortho : ∀ t u, t ≠ u → E t * E u = 0)
    (hsum : ∑ t, E t = 1) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ s) :
    (dephaseUnitary E ζ) ^ s = 1 := by
  rw [dephaseUnitary_pow hE hortho hsum]
  calc (∑ t : Fin s, (ζ ^ (t : ℕ)) ^ s • E t) = ∑ t, E t := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← pow_mul, mul_comm (t : ℕ) s, pow_mul, hζ.pow_eq_one, one_pow,
          one_smul]
    _ = 1 := hsum

/-- `D` is unitary: `Dᴴ * D = 1` and `D * Dᴴ = 1`. -/
theorem dephaseUnitary_unitary {E : Fin s → Matrix n n ℂ}
    (hEh : ∀ t, (E t)ᴴ = E t) (hE : ∀ t, E t * E t = E t)
    (hortho : ∀ t u, t ≠ u → E t * E u = 0)
    (hsum : ∑ t, E t = 1) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ s) (hs : s ≠ 0) :
    (dephaseUnitary E ζ)ᴴ * dephaseUnitary E ζ = 1 ∧
      dephaseUnitary E ζ * (dephaseUnitary E ζ)ᴴ = 1 := by
  have hnorm : ∀ t : Fin s, ‖ζ ^ (t : ℕ)‖ = 1 := fun t => by
    rw [norm_pow, hζ.norm'_eq_one hs, one_pow]
  have hne : ∀ t : Fin s, ζ ^ (t : ℕ) ≠ 0 := fun t h0 => by
    have h1 := hnorm t
    rw [h0, norm_zero] at h1
    exact one_ne_zero h1.symm
  have hDh : (dephaseUnitary E ζ)ᴴ
      = ∑ t : Fin s, (starRingEnd ℂ (ζ ^ (t : ℕ))) • E t := by
    unfold dephaseUnitary
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.conjTranspose_smul, hEh t]
    rfl
  constructor
  · rw [hDh]
    unfold dephaseUnitary
    rw [sum_smul_proj_mul hE hortho]
    calc (∑ t : Fin s, (starRingEnd ℂ (ζ ^ (t : ℕ)) * ζ ^ (t : ℕ)) • E t)
        = ∑ t, E t := by
          refine Finset.sum_congr rfl fun t _ => ?_
          have h1 : starRingEnd ℂ (ζ ^ (t : ℕ)) * ζ ^ (t : ℕ) = 1 := by
            rw [← Complex.inv_eq_conj (hnorm t)]
            exact inv_mul_cancel₀ (hne t)
          rw [h1, one_smul]
      _ = 1 := hsum
  · rw [hDh]
    unfold dephaseUnitary
    rw [sum_smul_proj_mul hE hortho]
    calc (∑ t : Fin s, (ζ ^ (t : ℕ) * starRingEnd ℂ (ζ ^ (t : ℕ))) • E t)
        = ∑ t, E t := by
          refine Finset.sum_congr rfl fun t _ => ?_
          have h1 : ζ ^ (t : ℕ) * starRingEnd ℂ (ζ ^ (t : ℕ)) = 1 := by
            rw [← Complex.inv_eq_conj (hnorm t)]
            exact mul_inv_cancel₀ (hne t)
          rw [h1, one_smul]
      _ = 1 := hsum

/-- `D` acts on the `t`-th mask by the scalar `ζ^t`. -/
theorem dephaseUnitary_mul_E {E : Fin s → Matrix n n ℂ}
    (hE : ∀ t, E t * E t = E t)
    (hortho : ∀ t u, t ≠ u → E t * E u = 0) (ζ : ℂ) (t : Fin s) :
    dephaseUnitary E ζ * E t = ζ ^ (t : ℕ) • E t := by
  unfold dephaseUnitary
  rw [Finset.sum_mul]
  trans (ζ ^ (t : ℕ) • E t) * E t
  · refine Finset.sum_eq_single t (fun u _ hut => ?_) (by simp)
    simp [hortho u t hut]
  · simp [hE t]

/-- `D` acts on the `t`-th mask by the scalar `ζ^t` (other side). -/
theorem E_mul_dephaseUnitary {E : Fin s → Matrix n n ℂ}
    (hE : ∀ t, E t * E t = E t)
    (hortho : ∀ t u, t ≠ u → E t * E u = 0) (ζ : ℂ) (t : Fin s) :
    E t * dephaseUnitary E ζ = ζ ^ (t : ℕ) • E t := by
  unfold dephaseUnitary
  rw [Finset.mul_sum]
  trans E t * (ζ ^ (t : ℕ) • E t)
  · refine Finset.sum_eq_single t (fun u _ hut => ?_) (by simp)
    simp [hortho t u (Ne.symm hut)]
  · simp [hE t]

/-- Conjugating an orthogonal projection by a unitary matrix. -/
theorem conjProj_isProj {U P : Matrix n n ℂ}
    (_hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (hPh : Pᴴ = P) (hP : P * P = P) :
    (Uᴴ * P * U)ᴴ = Uᴴ * P * U ∧ (Uᴴ * P * U) * (Uᴴ * P * U) = Uᴴ * P * U := by
  constructor
  · simp [Matrix.conjTranspose_mul, hPh, mul_assoc]
  · linear_combination (norm := noncomm_ring)
      (Uᴴ * P) * hU2 * (P * U) + Uᴴ * hP * U

/-- The cross identity: `P * Q = 0` implies
`(Uᴴ P U) * (Uᴴ V) * (Vᴴ Q V) = 0` for unitaries `U V`.  With
`U = D^i`, `V = D^j` this is `A_i D^{j-i} A_j = 0` of PAQBR-main §3. -/
theorem conjProj_cross {U V P Q : Matrix n n ℂ}
    (hU2 : U * Uᴴ = 1) (hV2 : V * Vᴴ = 1) (hPQ : P * Q = 0) :
    (Uᴴ * P * U) * (Uᴴ * V) * (Vᴴ * Q * V) = 0 := by
  linear_combination (norm := noncomm_ring)
    (Uᴴ * P) * hU2 * (V * Vᴴ * Q * V) + (Uᴴ * P) * hV2 * (Q * V)
      + Uᴴ * hPQ * V

/-- Undoing a unitary conjugation. -/
theorem conjProj_recover {U P : Matrix n n ℂ} (hU2 : U * Uᴴ = 1) :
    U * (Uᴴ * P * U) * Uᴴ = P := by
  linear_combination (norm := noncomm_ring)
    hU2 * (P * (U * Uᴴ)) + P * hU2

/-- Powers of a unitary matrix are unitary. -/
theorem unitary_pow {U : Matrix n n ℂ}
    (h1 : Uᴴ * U = 1) (h2 : U * Uᴴ = 1) (i : ℕ) :
    (U ^ i)ᴴ * U ^ i = 1 ∧ U ^ i * (U ^ i)ᴴ = 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    constructor
    · rw [pow_succ', Matrix.conjTranspose_mul]
      calc ((U ^ i)ᴴ * Uᴴ) * (U * U ^ i)
          = (U ^ i)ᴴ * (Uᴴ * U) * U ^ i := by simp only [mul_assoc]
        _ = 1 := by rw [h1, Matrix.mul_one]; exact ih.1
    · rw [pow_succ, Matrix.conjTranspose_mul]
      calc (U ^ i * U) * (Uᴴ * (U ^ i)ᴴ)
          = U ^ i * (U * Uᴴ) * (U ^ i)ᴴ := by simp only [mul_assoc]
        _ = 1 := by rw [h2, Matrix.mul_one]; exact ih.2

/-- The dephased projection `A_i = D^{-i} P_i D^i`. -/
noncomputable def dephasedProj (D : Matrix n n ℂ)
    (P : Fin s → Matrix n n ℂ) (i : Fin s) : Matrix n n ℂ :=
  (D ^ (i : ℕ))ᴴ * P i * D ^ (i : ℕ)

/-- Dephased projections are orthogonal projections. -/
theorem dephasedProj_isProj {D : Matrix n n ℂ} {P : Fin s → Matrix n n ℂ}
    (hD1 : Dᴴ * D = 1) (hD2 : D * Dᴴ = 1)
    (hPh : ∀ i, (P i)ᴴ = P i) (hP : ∀ i, P i * P i = P i) (i : Fin s) :
    (dephasedProj D P i)ᴴ = dephasedProj D P i ∧
      dephasedProj D P i * dephasedProj D P i = dephasedProj D P i :=
  conjProj_isProj (unitary_pow hD1 hD2 (i : ℕ)).1
    (unitary_pow hD1 hD2 (i : ℕ)).2 (hPh i) (hP i)

/-- `P_i * P_j = 0` implies `A_i D^{j-i} A_j = 0`, where
`D^{j-i}` is written `(D^i)ᴴ * D^j`. -/
theorem dephasedProj_cross {D : Matrix n n ℂ} {P : Fin s → Matrix n n ℂ}
    (hD1 : Dᴴ * D = 1) (hD2 : D * Dᴴ = 1)
    {i j : Fin s} (hPQ : P i * P j = 0) :
    dephasedProj D P i * ((D ^ (i : ℕ))ᴴ * D ^ (j : ℕ)) *
        dephasedProj D P j = 0 :=
  conjProj_cross (unitary_pow hD1 hD2 (i : ℕ)).2
    (unitary_pow hD1 hD2 (j : ℕ)).2 hPQ

/-- Completeness is preserved by dephasing:
`Σ_i D^i A_i D^{-i} = Σ_i P_i`. -/
theorem dephasedProj_recover_sum {D : Matrix n n ℂ}
    {P : Fin s → Matrix n n ℂ}
    (hD1 : Dᴴ * D = 1) (hD2 : D * Dᴴ = 1) :
    (∑ i : Fin s, D ^ (i : ℕ) * dephasedProj D P i * (D ^ (i : ℕ))ᴴ)
      = ∑ i, P i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  exact conjProj_recover (unitary_pow hD1 hD2 (i : ℕ)).2

/-- Inverse finite Fourier transform: the mask `E t` is recovered from
the powers of the dephasing unitary,
`E t = (s:ℂ)⁻¹ • Σ_k (ζ^t)⁻¹^k • D^k`.  This is the step that, combined
with Galois coefficient separation, turns `A_i D^{j-i} A_j = 0` into
`A_i E_t A_j = A_i A_j / s` in PAQBR-main §3. -/
theorem E_eq_smul_sum_dephaseUnitary_pow {E : Fin s → Matrix n n ℂ}
    (hE : ∀ t, E t * E t = E t)
    (hortho : ∀ t u, t ≠ u → E t * E u = 0)
    (hsum : ∑ t, E t = 1) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ s) (hs : 0 < s)
    (t : Fin s) :
    E t = (s : ℂ)⁻¹ • ∑ k : Fin s,
      ((ζ ^ (t : ℕ))⁻¹) ^ (k : ℕ) • (dephaseUnitary E ζ) ^ (k : ℕ) := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hs.ne'
  -- Character orthogonality for the ratio `η = (ζ^t)⁻¹ * ζ^u`.
  have hchar : ∀ u : Fin s,
      (∑ k : Fin s, ((ζ ^ (t : ℕ))⁻¹ * ζ ^ (u : ℕ)) ^ (k : ℕ))
        = if u = t then (s : ℂ) else 0 := by
    intro u
    by_cases hut : u = t
    · simp only [hut, ↓reduceIte]
      have hη : (ζ ^ (t : ℕ))⁻¹ * ζ ^ (t : ℕ) = 1 :=
        inv_mul_cancel₀ (pow_ne_zero _ hζ0)
      simp [hη]
    · simp only [hut, ↓reduceIte]
      set η : ℂ := (ζ ^ (t : ℕ))⁻¹ * ζ ^ (u : ℕ) with hηdef
      have hηs : η ^ s = 1 := by
        have h1 : (ζ ^ (t : ℕ)) ^ s = 1 := by
          rw [← pow_mul, mul_comm (t : ℕ) s, pow_mul, hζ.pow_eq_one, one_pow]
        have h2 : (ζ ^ (u : ℕ)) ^ s = 1 := by
          rw [← pow_mul, mul_comm (u : ℕ) s, pow_mul, hζ.pow_eq_one, one_pow]
        rw [hηdef, mul_pow, inv_pow, h1, h2, inv_one, mul_one]
      have hη1 : η ≠ 1 := by
        intro h
        apply hut
        apply Fin.ext
        apply hζ.pow_inj u.isLt t.isLt
        have h' : ζ ^ (u : ℕ) = ζ ^ (t : ℕ) := by
          have h2 := congrArg (ζ ^ (t : ℕ) * ·) h
          rw [hηdef, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hζ0),
            one_mul, mul_one] at h2
          exact h2
        exact h'
      rw [Fin.sum_univ_eq_sum_range (fun k => η ^ k) s]
      have h := geom_sum_mul η s
      rw [hηs, sub_self] at h
      rcases mul_eq_zero.mp h with h0 | h0
      · exact h0
      · exact absurd h0 (sub_ne_zero.mpr hη1)
  -- Expand `D^k`, swap sums, apply orthogonality.
  have hexpand : (∑ k : Fin s,
        ((ζ ^ (t : ℕ))⁻¹) ^ (k : ℕ) • (dephaseUnitary E ζ) ^ (k : ℕ))
      = ∑ u : Fin s, (if u = t then (s : ℂ) else 0) • E u := by
    calc (∑ k : Fin s,
          ((ζ ^ (t : ℕ))⁻¹) ^ (k : ℕ) • (dephaseUnitary E ζ) ^ (k : ℕ))
        = ∑ k : Fin s, ∑ u : Fin s,
            (((ζ ^ (t : ℕ))⁻¹) ^ (k : ℕ) * (ζ ^ (u : ℕ)) ^ (k : ℕ)) • E u := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [dephaseUnitary_pow hE hortho hsum, smul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [smul_smul]
      _ = ∑ u : Fin s, ∑ k : Fin s,
            (((ζ ^ (t : ℕ))⁻¹) ^ (k : ℕ) * (ζ ^ (u : ℕ)) ^ (k : ℕ)) • E u :=
          Finset.sum_comm
      _ = ∑ u : Fin s, (if u = t then (s : ℂ) else 0) • E u := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_smul]
          congr 1
          rw [← hchar u]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_pow]
  rw [hexpand]
  have hsingle : (∑ u : Fin s, (if u = t then (s : ℂ) else 0) • E u)
      = (s : ℂ) • E t := by
    trans (if t = t then (s : ℂ) else 0) • E t
    · refine Finset.sum_eq_single t (fun u _ hut => ?_) (by simp)
      simp [hut]
    · simp
  rw [hsingle, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hs.ne'), one_smul]

end Dephased

/-! ## Relative Galois coefficient separation

For a prime-order root `ζ` over a coefficient field `K`, a relation
`Σ_t c_t ζ^t = 0` with `c_t ∈ K` forces all `c_t` equal, provided the
powers `1, ζ, …, ζ^{s-2}` are linearly independent over `K`.  That
independence is the actual content of `[K(ζ) : K] = s - 1`: it holds
iff the `s`-th cyclotomic polynomial is irreducible over `K` (its degree
is `s - 1` for `s` prime, and `ζ` is a root), e.g. for `K = ℚ` by
`Polynomial.cyclotomic.irreducible_rat`, and more generally whenever `K`
is linearly disjoint from `ℚ(ζ)` over `ℚ` — in PAQBR-main §3,
`K = ℚ(ζ_H)` with `s ∤ |H|`.  The hypothesis is stated in this
linear-independence form, not as the conclusion. -/

/-- **Relative Galois coefficient separation.** -/
theorem galois_coeff_eq {K L : Type*} [Field K] [Field L] [Algebra K L]
    {s : ℕ} (hs : 2 ≤ s) {ζ : L} (hζ : IsPrimitiveRoot ζ s)
    (hindep : LinearIndependent K (fun t : Fin (s - 1) => ζ ^ (t : ℕ)))
    (c : Fin s → K)
    (hsum : ∑ t, algebraMap K L (c t) * ζ ^ (t : ℕ) = 0) :
    ∀ t, c t = c ⟨s - 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 2 := ⟨s - 2, by omega⟩
  -- `Σ_t ζ^t = 0`.
  have hζsum : ∑ t : Fin (m + 2), ζ ^ (t : ℕ) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => ζ ^ k) (m + 2)]
    have h := geom_sum_mul ζ (m + 2)
    rw [hζ.pow_eq_one, sub_self] at h
    rcases mul_eq_zero.mp h with h0 | h0
    · exact h0
    · exact absurd h0 (sub_ne_zero.mpr (hζ.ne_one (by omega)))
  -- Split both sums at the last index.
  have hA : (∑ t : Fin (m + 1),
        algebraMap K L (c t.castSucc) * ζ ^ (t : ℕ))
      = -algebraMap K L (c (Fin.last (m + 1))) * ζ ^ (m + 1) := by
    have h := hsum
    rw [Fin.sum_univ_castSucc] at h
    simp only [Fin.val_castSucc, Fin.val_last] at h
    have h' := add_eq_zero_iff_eq_neg.mp h
    rw [h', neg_mul]
  have hZ : (∑ t : Fin (m + 1), ζ ^ (t : ℕ)) = -ζ ^ (m + 1) := by
    have h := hζsum
    rw [Fin.sum_univ_castSucc] at h
    simp only [Fin.val_castSucc, Fin.val_last] at h
    exact add_eq_zero_iff_eq_neg.mp h
  -- The difference coefficients give a vanishing combination of
  -- `1, ζ, …, ζ^m`, hence are all zero.
  have hkey : ∑ t : Fin (m + 1),
      (c t.castSucc - c (Fin.last (m + 1))) • ζ ^ (t : ℕ) = 0 := by
    calc (∑ t : Fin (m + 1),
          (c t.castSucc - c (Fin.last (m + 1))) • ζ ^ (t : ℕ))
        = (∑ t : Fin (m + 1),
            (algebraMap K L (c t.castSucc) * ζ ^ (t : ℕ)
              - algebraMap K L (c (Fin.last (m + 1))) * ζ ^ (t : ℕ))) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Algebra.smul_def, map_sub, sub_mul]
      _ = (∑ t : Fin (m + 1),
            algebraMap K L (c t.castSucc) * ζ ^ (t : ℕ))
          - algebraMap K L (c (Fin.last (m + 1)))
            * (∑ t : Fin (m + 1), ζ ^ (t : ℕ)) := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum]
      _ = 0 := by rw [hA, hZ]; ring
  have hdiff : ∀ t : Fin (m + 1), c t.castSucc = c (Fin.last (m + 1)) := by
    intro t
    have h := linearIndependent_iff'.mp hindep Finset.univ
      (fun t => c t.castSucc - c (Fin.last (m + 1))) hkey t
      (Finset.mem_univ t)
    exact sub_eq_zero.mp h
  intro u
  rcases u.eq_castSucc_or_eq_last with ⟨t, rfl⟩ | rfl
  · exact hdiff t
  · rfl

/-- **Galois coefficient separation over `ℚ`.**  Here the independence
hypothesis is discharged by irreducibility of the cyclotomic polynomial
over `ℚ`: `minpoly ℚ ζ = cyclotomic s ℚ` has degree `φ(s) = s - 1`. -/
theorem galois_coeff_eq_rat {s : ℕ} (hs : s.Prime) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ s) (c : Fin s → ℚ)
    (hsum : ∑ t, (c t : ℂ) * ζ ^ (t : ℕ) = 0) :
    ∀ t, c t = c ⟨s - 1, by have := hs.pos; omega⟩ := by
  haveI : NeZero (s : ℚ) := ⟨by exact_mod_cast hs.pos.ne'⟩
  have hdeg : (minpoly ℚ ζ).natDegree = s - 1 := by
    rw [← hζ.minpoly_eq_cyclotomic_of_irreducible
      (Polynomial.cyclotomic.irreducible_rat hs.pos),
      Polynomial.natDegree_cyclotomic, Nat.totient_prime hs]
  have hindep : LinearIndependent ℚ (fun t : Fin (s - 1) => ζ ^ (t : ℕ)) := by
    rw [← hdeg]
    exact linearIndependent_pow ζ
  refine galois_coeff_eq hs.two_le hζ hindep c ?_
  simpa using hsum


/-! ## Regression examples -/

/-- Halmos core, nontrivial instance: `A = B` the rank-one all-ones
projection `(1/3) J` on `Fin 3`, `E t` the diagonal masks.  Here
`A * E t * A = (1/9) J = (1/3) • (A * A)`, as required. -/
example :
    Matrix.of (fun (_ : Fin 3) (_ : Fin 3) => (1 / 3 : ℂ)) * Matrix.of (fun (_ : Fin 3) (_ : Fin 3) => (1 / 3 : ℂ))
      = Matrix.of (fun (_ : Fin 3) (_ : Fin 3) => (1 / 3 : ℂ))
        * Matrix.of (fun (_ : Fin 3) (_ : Fin 3) => (1 / 3 : ℂ)) := by
  refine halmos_commute82C1 (s := 3) (by norm_num) _ _ ?_ ?_ ?_ ?_
    (fun t => Matrix.diagonal (fun i => if i = t then 1 else 0))
    ?_ ?_ ?_ ?_ ?_
  · ext i j
    simp [Matrix.conjTranspose_apply]
  · ext i j
    simp [Matrix.mul_apply]
  · ext i j
    simp [Matrix.conjTranspose_apply]
  · ext i j
    simp [Matrix.mul_apply]
  · intro t
    ext i j
    by_cases h : i = j
    · subst h
      simp [Matrix.conjTranspose_apply, Matrix.diagonal]
    · simp [Matrix.conjTranspose_apply, Matrix.diagonal, h, Ne.symm h]
  · intro t
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : i = t <;> simp [h]
  · ext i j
    by_cases h : i = j
    · subst h
      simp [Matrix.sum_apply, Matrix.diagonal]
    · simp [Matrix.sum_apply, Matrix.diagonal, h]
  · intro t
    simp
  · intro t
    fin_cases t <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.diagonal]

/-- Projection-sum lemma, zero instance. -/
example : (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ∧
    (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 :=
  proj_add_eq_smul_one_eq_zero 0 0 (by simp) (by simp) (by simp) (by simp)
    (c := 0) (by norm_num) (by simp)

/-- Galois coefficient separation over `ℚ` at `s = 3`. -/
example {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (c : Fin 3 → ℚ)
    (h : ∑ t, (c t : ℂ) * ζ ^ (t : ℕ) = 0) :
    ∀ t, c t = c ⟨2, by norm_num⟩ :=
  galois_coeff_eq_rat (by norm_num) hζ c h

/-- Dephased cross identity and `D^3 = 1`, abstract instance. -/
example {n : Type*} [Fintype n] [DecidableEq n]
    {E : Fin 3 → Matrix n n ℂ}
    (hEh : ∀ t, (E t)ᴴ = E t) (hE : ∀ t, E t * E t = E t)
    (hortho : ∀ t u, t ≠ u → E t * E u = 0) (hsum : ∑ t, E t = 1)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {P : Fin 3 → Matrix n n ℂ} {i j : Fin 3} (hPQ : P i * P j = 0) :
    dephasedProj (dephaseUnitary E ζ) P i
        * (((dephaseUnitary E ζ) ^ (i : ℕ))ᴴ
          * (dephaseUnitary E ζ) ^ (j : ℕ))
        * dephasedProj (dephaseUnitary E ζ) P j = 0 ∧
      (dephaseUnitary E ζ) ^ 3 = 1 := by
  have hunit := dephaseUnitary_unitary hEh hE hortho hsum hζ (by norm_num)
  exact ⟨dephasedProj_cross hunit.1 hunit.2 hPQ,
    dephaseUnitary_pow_card hE hortho hsum hζ⟩

#print axioms halmos_commute82C1
#print axioms proj_add_eq_smul_one_eq_zero
#print axioms dephaseUnitary_unitary
#print axioms dephasedProj_cross
#print axioms E_eq_smul_sum_dephaseUnitary_pow
#print axioms galois_coeff_eq
#print axioms galois_coeff_eq_rat

end Paqbr82C1
