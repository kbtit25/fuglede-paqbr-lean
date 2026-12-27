module
public import Mathlib
@[expose] public section

/-!
Batch83 B3: P5 lift of actual invertible complex blocks with cross row
equality (paper §4, final paragraph).

Self-contained interface (B1/B2 in parallel; inputs taken verbatim, the
goal is NOT packaged as a hypothesis):
* `s ≥ 3` literal source/target tags (`Fin s`), chart size `m`;
* `M l j : Matrix (Fin m) (Fin m) ℂ` the actual invertible complex
  horizontal blocks (B2 output: square, invertible over ℂ);
* cross row equality: for distinct source labels `l ≠ l'`,
  `M l j * (M l' j)ᴴ` is independent of the target label `j`
  (relative primitive-`s` coefficient law, B1 output);
* original same-tag Gram sum: `∑ j, M l j * (M l j)ᴴ = (s*m : ℂ) • 1`
  (the `nI` row Gram, `n = s*m`).

Proved here: `T_l = (M l j)⁻¹ * M l k` satisfies `T_l * (T_l')ᴴ = 1`
for `l ≠ l'`; a third literal label (`s ≥ 3`) forces all `T_l` equal to
one unitary; hence every block Gram `M l j * (M l j)ᴴ = m • 1` and
`(M l j)ᴴ * M l j = m • 1` — each `(l, j)` block is a true ordinary
horizontal chart pair Gram, over ℂ directly (no mod-only spectrum
conversion). Arbitrary horizontal exponents `b, c` and no cardinal
smoothness are used: the horizontal group enters only through the
consumer divisibility. The moving prime `s ≥ 3` is odd; a horizontal
prime `2` is allowed (binary *moving* `s` is outside PAQBR and is not
claimed: with two labels the `T` relation does not force unitarity).

Conditional consumer (named, endpoint not yet proved in Lean): the
two-primary ordinary endpoint gives `m ∣ H`; with `s` prime, `s ∤ H`,
`0 < m`, this yields `padicValNat s (s * m) = 1`, i.e. `ν_s(n) = 1`.
-/

namespace Paqbr83B3

open Finset Matrix

/-- Transition block `T_l = (M l j)⁻¹ * M l k` between target charts. -/
noncomputable def Tblock {s m : ℕ} (M : Fin s → Fin s → Matrix (Fin m) (Fin m) ℂ)
    (j k l : Fin s) : Matrix (Fin m) (Fin m) ℂ :=
  (M l j)⁻¹ * M l k

/-- Right cancellation by a matrix with unit determinant. -/
theorem eq_of_mul_eq_mul_of_isUnit_det {m : ℕ} {X Y Z : Matrix (Fin m) (Fin m) ℂ}
    (hZ : IsUnit Z.det) (h : X * Z = Y * Z) : X = Y := by
  have h1 : (X * Z) * Z⁻¹ = (Y * Z) * Z⁻¹ := by rw [h]
  rwa [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv Z hZ,
    Matrix.mul_one, Matrix.mul_one] at h1

/-- Left cancellation by a matrix with unit determinant. -/
theorem eq_of_mul_eq_mul_left_of_isUnit_det {m : ℕ} {X Y Z : Matrix (Fin m) (Fin m) ℂ}
    (hZ : IsUnit Z.det) (h : Z * X = Z * Y) : X = Y := by
  have h1 : Z⁻¹ * (Z * X) = Z⁻¹ * (Z * Y) := by rw [h]
  rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul Z hZ,
    Matrix.one_mul, Matrix.one_mul] at h1

/-- Unit determinant is preserved by conjugate transpose. -/
theorem isUnit_det_conjTranspose {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : IsUnit A.det) : IsUnit Aᴴ.det := by
  rw [Matrix.det_conjTranspose]
  exact hA.map (starRingEnd ℂ)

/-- Unit determinant of a product of unit-determinant matrices, via the
inverse: if `A * B = 1` then `B.det` is a unit. -/
theorem isUnit_det_of_mul_eq_one {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ}
    (h : A * B = 1) : IsUnit B.det := by
  have hd : A.det * B.det = 1 := by
    have := congrArg Matrix.det h
    rwa [Matrix.det_mul, Matrix.det_one] at this
  exact ⟨⟨B.det, A.det, by rw [mul_comm]; exact hd, hd⟩, rfl⟩

section
variable {s m : ℕ} {M : Fin s → Fin s → Matrix (Fin m) (Fin m) ℂ}
  (hInv : ∀ l j, IsUnit (M l j).det)
  (hcross : ∀ l l' j k, l ≠ l' →
    M l j * (M l' j)ᴴ = M l k * (M l' k)ᴴ)

include hInv hcross in
/-- Pair relation: for distinct source labels `l ≠ l'`,
`T_l * (T_l')ᴴ = 1`, from cross row equality alone. -/
theorem Tblock_mul_conjTranspose (j k l l' : Fin s) (hne : l ≠ l') :
    Tblock M j k l * (Tblock M j k l')ᴴ = 1 := by
  apply eq_of_mul_eq_mul_left_of_isUnit_det (hInv l j)
  rw [Matrix.mul_one]
  have hAT : M l j * Tblock M j k l = M l k := by
    rw [Tblock, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hInv l j),
      Matrix.one_mul]
  calc M l j * (Tblock M j k l * (Tblock M j k l')ᴴ)
      = M l k * (Tblock M j k l')ᴴ := by
        rw [← Matrix.mul_assoc, hAT]
    _ = (M l k * (M l' k)ᴴ) * ((M l' j)⁻¹)ᴴ := by
        rw [Tblock, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (M l j * (M l' j)ᴴ) * ((M l' j)⁻¹)ᴴ := by
        rw [hcross l l' j k hne]
    _ = M l j * (((M l' j)⁻¹ * M l' j)ᴴ) := by
        rw [Matrix.mul_assoc, ← Matrix.conjTranspose_mul]
    _ = M l j := by
        rw [Matrix.nonsing_inv_mul _ (hInv l' j), Matrix.conjTranspose_one,
          Matrix.mul_one]

include hInv in
/-- Unit determinant of every transition block. -/
theorem isUnit_det_Tblock (j k l : Fin s) : IsUnit (Tblock M j k l).det := by
  rw [Tblock, Matrix.det_mul]
  exact (isUnit_det_of_mul_eq_one (Matrix.mul_nonsing_inv _ (hInv l j))).mul
    (hInv l k)

variable (hs : 3 ≤ s)

include hs in
/-- A third literal label distinct from two given labels (`s ≥ 3`). -/
theorem exists_third_label (l l' : Fin s) : ∃ t : Fin s, t ≠ l ∧ t ≠ l' := by
  by_contra h
  push Not at h
  have hsub : (Finset.univ : Finset (Fin s)) ⊆ {l, l'} := by
    intro t _
    by_cases ht : t = l
    · simp [ht]
    · simp [h t ht]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  have h2 : ({l, l'} : Finset (Fin s)).card ≤ 2 := by
    calc ({l, l'} : Finset (Fin s)).card
        ≤ ({l'} : Finset (Fin s)).card + 1 := Finset.card_insert_le _ _
      _ = 2 := by rw [Finset.card_singleton]
  omega

include hInv hcross hs in
/-- All transition blocks coincide: choose a third literal label `t`
(`s ≥ 3`), apply the pair relation against `t`, and cancel `(T_t)ᴴ`. -/
theorem Tblock_eq (j k l l' : Fin s) :
    Tblock M j k l = Tblock M j k l' := by
  obtain ⟨t, ht1, ht2⟩ := exists_third_label hs l l'
  apply eq_of_mul_eq_mul_of_isUnit_det
    (isUnit_det_conjTranspose (isUnit_det_Tblock hInv j k t))
  rw [Tblock_mul_conjTranspose hInv hcross j k l t ht1.symm,
    Tblock_mul_conjTranspose hInv hcross j k l' t ht2.symm]

include hInv hcross hs in
/-- The common transition block is unitary. -/
theorem Tblock_unitary (j k l : Fin s) :
    Tblock M j k l * (Tblock M j k l)ᴴ = 1 ∧
      (Tblock M j k l)ᴴ * Tblock M j k l = 1 := by
  obtain ⟨l', hl'⟩ := exists_third_label hs l l
  have h1 : Tblock M j k l * (Tblock M j k l)ᴴ = 1 := by
    have hpair := Tblock_mul_conjTranspose hInv hcross j k l l' hl'.1.symm
    rwa [Tblock_eq hInv hcross hs j k l' l] at hpair
  refine ⟨h1, ?_⟩
  apply eq_of_mul_eq_mul_left_of_isUnit_det
    (isUnit_det_Tblock hInv j k l)
  rw [Matrix.mul_one, ← Matrix.mul_assoc, h1, Matrix.one_mul]

include hInv hcross hs in
/-- Block Gram is independent of the target label. -/
theorem gram_indep (l j k : Fin s) :
    M l j * (M l j)ᴴ = M l k * (M l k)ᴴ := by
  have hAT : M l j * Tblock M j k l = M l k := by
    rw [Tblock, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hInv l j),
      Matrix.one_mul]
  have hunit := (Tblock_unitary hInv hcross hs j k l).1
  symm
  calc M l k * (M l k)ᴴ
      = (M l j * Tblock M j k l) * (M l j * Tblock M j k l)ᴴ := by rw [hAT]
    _ = M l j * ((Tblock M j k l * (Tblock M j k l)ᴴ) * (M l j)ᴴ) := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
          ← Matrix.mul_assoc (Tblock M j k l)]
    _ = M l j * (M l j)ᴴ := by rw [hunit, Matrix.one_mul]

variable (hGram : ∀ l, ∑ j, M l j * (M l j)ᴴ = ((s * m : ℕ) : ℂ) • 1)

include hInv hcross hs hGram in
/-- Individual block Gram: `M l j * (M l j)ᴴ = m • 1`, from target-label
independence and the original same-tag Gram sum `nI`, `n = s * m`. -/
theorem gram_eq (l j : Fin s) : M l j * (M l j)ᴴ = (m : ℂ) • 1 := by
  have hsum : (s : ℂ) • (M l j * (M l j)ᴴ) = (s : ℂ) • ((m : ℂ) • 1) := by
    have h1 : ∑ j', M l j' * (M l j')ᴴ = s • (M l j * (M l j)ᴴ) := by
      rw [Finset.sum_eq_card_nsmul (fun j' _ => gram_indep hInv hcross hs l j' j),
        Finset.card_univ, Fintype.card_fin]
    rw [hGram l, ← Nat.cast_smul_eq_nsmul ℂ] at h1
    rw [← h1]
    push_cast
    rw [smul_smul]
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  have h2 := congrArg ((s : ℂ)⁻¹ • ·) hsum
  rwa [smul_smul, smul_smul, inv_mul_cancel₀ hs0, one_smul, one_smul] at h2

include hInv hcross hs hGram in
/-- Adjoint block Gram: `(M l j)ᴴ * M l j = m • 1`. -/
theorem gram_eq' (l j : Fin s) : (M l j)ᴴ * M l j = (m : ℂ) • 1 := by
  apply eq_of_mul_eq_mul_left_of_isUnit_det (hInv l j)
  rw [← Matrix.mul_assoc, gram_eq hInv hcross hs hGram l j]
  simp

include hInv hcross hs hGram in
/-- **B3 main**: every literal `(l, j)` block is a true ordinary
horizontal chart pair at the Gram level over `ℂ`:
`M l j * (M l j)ᴴ = m • 1` and `(M l j)ᴴ * M l j = m • 1`. -/
theorem ordinary_pair_gram (l j : Fin s) :
    M l j * (M l j)ᴴ = (m : ℂ) • 1 ∧ (M l j)ᴴ * M l j = (m : ℂ) • 1 :=
  ⟨gram_eq hInv hcross hs hGram l j, gram_eq' hInv hcross hs hGram l j⟩


/-- **Conditional consumer** (two-primary ordinary endpoint NOT yet
proved in Lean; it enters only as the named hypothesis
`hEndpoint_m_dvd_H : m ∣ H`): with `s` prime, `s ∤ H` (horizontal
group coprime to the moving prime; a horizontal prime `2` is allowed),
and `0 < m`, one gets `ν_s(n) = 1` for `n = s * m`. -/
theorem padicValNat_eq_one_of_endpoint {s m H : ℕ} (hps : s.Prime)
    (hm : 0 < m) (hEndpoint_m_dvd_H : m ∣ H) (hsH : ¬ s ∣ H) :
    padicValNat s (s * m) = 1 := by
  have : Fact s.Prime := ⟨hps⟩
  have hsm : ¬ s ∣ m := fun h => hsH (dvd_trans h hEndpoint_m_dvd_H)
  rw [padicValNat.mul hps.ne_zero (by omega), padicValNat.self hps.one_lt,
    padicValNat.eq_zero_of_not_dvd hsm]

include hInv hcross hs hGram in
/-- Conditional assembly: the (named, unproved) two-primary ordinary
endpoint applied to the proved ordinary pair Grams gives `m ∣ H`,
hence `ν_s(n) = 1`. This is conditional on `hEndpoint` only. -/
theorem nu_eq_one_conditional {H : ℕ} (hps : s.Prime) (hm : 0 < m)
    (hEndpoint : (∀ l j, M l j * (M l j)ᴴ = (m : ℂ) • 1 ∧
        (M l j)ᴴ * M l j = (m : ℂ) • 1) → m ∣ H)
    (hsH : ¬ s ∣ H) :
    padicValNat s (s * m) = 1 :=
  padicValNat_eq_one_of_endpoint hps hm
    (hEndpoint (ordinary_pair_gram hInv hcross hs hGram)) hsH

end

/-- Regression phase blocks: `s = 3`, `m = 1`, `M l j = c j • 1` with
unit phases `c = ![1, I, -I]` (independent of source label `l`). -/
noncomputable def Mreg : Fin 3 → Fin 3 → Matrix (Fin 1) (Fin 1) ℂ :=
  fun _ j => (![1, Complex.I, -Complex.I] j) • 1

theorem Mreg_gram (l j : Fin 3) : Mreg l j * (Mreg l j)ᴴ = 1 := by
  fin_cases j <;>
    simp [Mreg, Matrix.conjTranspose_smul, smul_smul, Complex.I_mul_I]

/-- Regression: the main theorem and the conditional consumer truly
called on the phase blocks; horizontal size `H = 2` (prime `2`
allowed horizontally), moving prime `s = 3`. -/
theorem regression_phase_blocks :
    (∀ l j, Mreg l j * (Mreg l j)ᴴ = ((1 : ℕ) : ℂ) • 1 ∧
        (Mreg l j)ᴴ * Mreg l j = ((1 : ℕ) : ℂ) • 1) ∧
      padicValNat 3 (3 * 1) = 1 := by
  have hInv : ∀ l j, IsUnit (Mreg l j).det := by
    intro l j
    fin_cases j <;> simp [Mreg]
  have hcross : ∀ l l' j k, l ≠ l' →
      Mreg l j * (Mreg l' j)ᴴ = Mreg l k * (Mreg l' k)ᴴ := by
    intro l l' j k _
    rw [show Mreg l' j = Mreg l j from rfl,
      show Mreg l' k = Mreg l k from rfl, Mreg_gram, Mreg_gram]
  have hGram : ∀ l, ∑ j, Mreg l j * (Mreg l j)ᴴ = ((3 * 1 : ℕ) : ℂ) • 1 := by
    intro l
    rw [Finset.sum_congr rfl (fun j _ => Mreg_gram l j)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ]
  refine ⟨ordinary_pair_gram hInv hcross (by norm_num) hGram, ?_⟩
  exact nu_eq_one_conditional hInv hcross (by norm_num) hGram
    (by norm_num) (by norm_num) (fun _ => one_dvd 2) (by norm_num)

#print axioms Tblock_mul_conjTranspose
#print axioms Tblock_eq
#print axioms Tblock_unitary
#print axioms gram_indep
#print axioms ordinary_pair_gram
#print axioms padicValNat_eq_one_of_endpoint
#print axioms nu_eq_one_conditional
#print axioms regression_phase_blocks


end Paqbr83B3
