module

public import Mathlib

@[expose] public section

namespace Paqbr83C2

open Polynomial Finset

/-!
# Batch83 C2: P0 reverse terminal digit theorem (R1 kernels + assembly)

Paper: `coordination/papers/paqbr/PAQBR-terminal-reverse.md` R1/R2/R3.

## Audit (two-primary tiling → CM endpoint)
The repo has NO general two-primary tiling→CM proof: batch82 D2 audit
records `SongWangTwoPrime` as a declared `Prop`, reverse only in
square scope (`cyclic_tiles_reverse79`, exponents `(2,2,2)`) and under
the threshold `p^(a-1)q^(b-1) < r`.  No Hu et al. (arXiv:2609.14026v2)
general cyclic tiling⇒spectral theorem is in Lean.  Hence R2's lift is
NOT claimed here; see residual list at the end of this header.

## What is proved here (unconditional)
1. `binary_rectangle_dichotomy83C2`: binary `s×s` integer matrix with
   rectangle identity and every cyclic diagonal summing to `1` is
   exactly one all-one row (rest zero) or exactly one all-one column.
2. `squarefree_dvd_of_dvd_sq83C2` + `separable_X_pow_sub_one83C2`:
   exact reduced-algebra square-zero argument.  `T^N-1` is separable
   over `ZMod s` when `s ∤ N` (explicit Bézout with derivative), hence
   squarefree, hence `(T^N-1) ∣ F² → (T^N-1) ∣ F`.
3. `reduced_cyclic83C2`: in `F_s[C_N]` (`s` prime, `s ∤ N`), `y*y=0`
   implies `y=0`, via the polynomial representative of degree `< N`.
4. `slice_tiling83`: slice convolution identity
   `Σ_i E_i * C_{c-i} = J` from the actual tiling `P ⊕ Q = C_s × H`
   (unique representation counting), binary coefficients, and the R1
   assembly `terminal_common_complement83C2` /
   `terminal_digit_cyclic83C2`: given the
   actual slice tiling equations, the rectangle identity (named
   cyclotomic input, see residuals), equal `C_j` cardinalities
   (named pure-`s`-moment input), and reducedness of `F_s[H]`
   (discharged for cyclic `H` by (3) in the corollary), the `E_i` are
   pairwise disjoint and their union `D` satisfies `D ⊕ C_j = H` for
   every `j` — a genuine common complement, `P` a graph over `D`.

## Residuals (explicit, not assumed away)
* (R-a) Rectangle identity derivation: for each `H`-character `χ`,
  relative cyclotomic separation over `ℚ(χ)` (degree `s-1` of
  `Φ_s` over `ℚ(ζ_H)`, `s ∤ |H|`) forcing all `E`-slice or all
  `C`-slice `χ`-moments equal.  Batch82C1 `galois_coeff_eq` is the
  separation step given linear independence of `1,ζ,…,ζ^{s-2}` over
  the coefficient field; discharging that independence for
  `K = ℚ(ζ_H)` and Fourier inversion on `H` remain.
* (R-b) Choice of shore with equal slice cardinalities: vanishing
  primitive `s`-moment ⇒ `s ∣ |Q|` (relative prime cyclotomic
  comparison), both shores impossible since `|P||Q| = sN`.
* (R-c) Two-primary tiling→CM (Coven–Meyerowitz necessity / Hu §§2–5
  digit reduction with carry/shift interpolation): not in repo at
  general scope (audit above); R2 CM lift and digit spectrum depend
  on it and are not claimed.
-/

/-- **Binary rectangle dichotomy** (R1, pointwise step).  A binary
`s × s` integer matrix satisfying the rectangle identity and with every
cyclic diagonal summing to `1` is a single all-one row or a single
all-one column. -/
theorem binary_rectangle_dichotomy83C2 {s : ℕ} [NeZero s]
    (u : ZMod s → ZMod s → ℤ)
    (hbin : ∀ i j, u i j = 0 ∨ u i j = 1)
    (hrect : ∀ i i' j j', u i j - u i' j - u i j' + u i' j' = 0)
    (hdiag : ∀ c : ZMod s, ∑ i, u i (c - i) = 1) :
    (∃ i₀, ∀ i j, u i j = if i = i₀ then 1 else 0) ∨
    (∃ j₀, ∀ i j, u i j = if j = j₀ then 1 else 0) := by
  -- Additive form: `u i j = a i + b j`.
  set a : ZMod s → ℤ := fun i => u i 0 with ha
  set b : ZMod s → ℤ := fun j => u 0 j - u 0 0 with hb
  have hadd : ∀ i j, u i j = a i + b j := by
    intro i j
    have h := hrect i 0 j 0
    simp only [ha, hb]
    linarith
  have ha01 : ∀ i, a i = 0 ∨ a i = 1 := fun i => hbin i 0
  -- Diagonal sums in additive form.
  have hsum_a : (∑ i, a i) + (∑ j, b j) = 1 := by
    have h := hdiag 0
    simp only [zero_sub] at h
    rw [Finset.sum_congr rfl (fun i _ => hadd i (-i))] at h
    rw [Finset.sum_add_distrib] at h
    have hbij : ∑ i : ZMod s, b (-i) = ∑ j, b j :=
      Finset.sum_bij (fun i _ => -i) (fun i _ => Finset.mem_univ _)
        (fun i _ i' _ h' => by simpa using congrArg Neg.neg h')
        (fun j _ => ⟨-j, Finset.mem_univ _, by simp⟩) (fun i _ => rfl)
    rw [hbij] at h
    exact h
  rcases hbin 0 0 with h00 | h00
  · -- `u 0 0 = 0`: `a, b` are `0/1`-valued, `a i + b j ≤ 1`.
    have hb01 : ∀ j, b j = 0 ∨ b j = 1 := by
      intro j
      rcases hbin 0 j with h | h <;> simp [hb, h00, h]
    by_cases hA : ∀ i, a i = 0
    · right
      -- Column type: `u i j = b j`, exactly one `b j = 1`.
      have hcol : ∀ i j, u i j = b j := by
        intro i j; rw [hadd i j, hA i, zero_add]
      have hsum_b : ∑ j, b j = 1 := by
        have : ∑ i, a i = 0 := Finset.sum_eq_zero fun i _ => hA i
        omega
      obtain ⟨j₀, hj₀⟩ : ∃ j₀, b j₀ = 1 := by
        by_contra hcon
        push Not at hcon
        have : ∑ j, b j = 0 := Finset.sum_eq_zero fun j _ => by
          rcases hb01 j with h | h
          · exact h
          · exact absurd h (hcon j)
        omega
      refine ⟨j₀, fun i j => ?_⟩
      rw [hcol i j]
      by_cases hj : j = j₀
      · simp [hj, hj₀]
      · have hbj : b j = 0 := by
          rcases hb01 j with h | h
          · exact h
          · -- two ones contradict the sum
            have hle : b j + b j₀ ≤ ∑ k, b k := by
              calc b j + b j₀ = ∑ k ∈ {j, j₀}, b k :=
                    (Finset.sum_pair hj).symm
                _ ≤ ∑ k, b k := Finset.sum_le_sum_of_subset_of_nonneg
                    (Finset.subset_univ _) (fun k _ _ => by
                      rcases hb01 k with h' | h' <;> omega)
            omega
        simp [hj, hbj]
    · left
      push Not at hA
      obtain ⟨i₁, hi₁⟩ := hA
      have hai₁ : a i₁ = 1 := by
        rcases ha01 i₁ with h | h
        · exact absurd h hi₁
        · exact h
      have hb0 : ∀ j, b j = 0 := by
        intro j
        rcases hb01 j with h | h
        · exact h
        · have := hbin i₁ j
          rw [hadd i₁ j, hai₁, h] at this
          omega
      have hrow : ∀ i j, u i j = a i := by
        intro i j; rw [hadd i j, hb0 j, add_zero]
      have hsum_a' : ∑ i, a i = 1 := by
        have : ∑ j, b j = 0 := Finset.sum_eq_zero fun j _ => hb0 j
        omega
      refine ⟨i₁, fun i j => ?_⟩
      rw [hrow i j]
      by_cases hi : i = i₁
      · simp [hi, hai₁]
      · have hai : a i = 0 := by
          rcases ha01 i with h | h
          · exact h
          · have hle : a i + a i₁ ≤ ∑ k, a k := by
              calc a i + a i₁ = ∑ k ∈ {i, i₁}, a k :=
                    (Finset.sum_pair (f := a) hi).symm
                _ ≤ ∑ k, a k := Finset.sum_le_sum_of_subset_of_nonneg
                    (Finset.subset_univ _) (fun k _ _ => by
                      rcases ha01 k with h' | h' <;> omega)
            omega
        simp [hi, hai]
  · -- `u 0 0 = 1`: `b j ∈ {-1, 0}`, `a i + b j ≥ 0`.
    have hb01 : ∀ j, b j = -1 ∨ b j = 0 := by
      intro j
      rcases hbin 0 j with h | h <;> simp [hb, h00, h]
    by_cases hA : ∀ i, a i = 1
    · right
      have hcol : ∀ i j, u i j = 1 + b j := by
        intro i j; rw [hadd i j, hA i]
      -- `b 0 = 0`; diagonal sum forces exactly one column all-ones.
      have hb0 : b 0 = 0 := by simp [hb, h00]
      have hsum_b : ∑ j, b j = 1 - s := by
        have hsum_a1 : ∑ i, a i = s := by
          rw [Finset.sum_congr rfl (fun i _ => hA i)]
          simp
        omega
      -- Exactly one `j` with `b j = 0`: count of `-1`s is `s - 1`.
      obtain ⟨j₀, hj₀, huniq⟩ : ∃ j₀, b j₀ = 0 ∧ ∀ j, j ≠ j₀ → b j = -1 := by
        by_contra hcon
        push Not at hcon
        -- Either no zero (sum `-s`) or two zeros (sum `≥ 2 - s`).
        by_cases hz : ∃ j, b j = 0
        · obtain ⟨j₁, hj₁⟩ := hz
          obtain ⟨j₂, hj₂, hj₂'⟩ := hcon j₁ hj₁
          have hge : ∑ j, b j ≥ 2 - s := by
            have h1 : ∀ j, b j ≥ -1 := fun j => by
              rcases hb01 j with h | h <;> omega
            have hsplit := Finset.sum_le_sum_of_subset_of_nonneg
              (s := {j₁, j₂}) (t := Finset.univ) (f := fun j => b j + 1)
              (Finset.subset_univ _)
              (fun j _ _ => by have := h1 j; omega)
            have hj₂0 : b j₂ = 0 := by
              rcases hb01 j₂ with h | h
              · exact absurd h hj₂'
              · exact h
            rw [Finset.sum_pair (Ne.symm hj₂)] at hsplit
            simp only [Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_univ, ZMod.card s, nsmul_eq_mul, mul_one,
              hj₁, hj₂0] at hsplit
            omega
          omega
        · push Not at hz
          have : ∑ j, b j = -s := by
            rw [Finset.sum_congr rfl (fun j _ => by
              rcases hb01 j with h | h
              · exact h
              · exact absurd h (hz j))]
            simp
          omega
      refine ⟨j₀, fun i j => ?_⟩
      rw [hcol i j]
      by_cases hj : j = j₀
      · simp [hj, hj₀]
      · simp [hj, huniq j hj]
    · left
      push Not at hA
      obtain ⟨i₁, hi₁⟩ := hA
      have hai₁ : a i₁ = 0 := by
        rcases ha01 i₁ with h | h
        · exact h
        · exact absurd h hi₁
      have hb0 : ∀ j, b j = 0 := by
        intro j
        rcases hb01 j with h | h
        · have := hbin i₁ j
          rw [hadd i₁ j, hai₁, h] at this
          omega
        · exact h
      have hrow : ∀ i j, u i j = a i := by
        intro i j; rw [hadd i j, hb0 j, add_zero]
      have ha0 : a 0 = 1 := h00
      have hsum_a' : ∑ i, a i = 1 := by
        have : ∑ j, b j = 0 := Finset.sum_eq_zero fun j _ => hb0 j
        omega
      refine ⟨0, fun i j => ?_⟩
      rw [hrow i j]
      by_cases hi : i = 0
      · simp [hi, ha0]
      · have hai : a i = 0 := by
          rcases ha01 i with h | h
          · exact h
          · have hle : a i + a 0 ≤ ∑ k, a k := by
              calc a i + a 0 = ∑ k ∈ ({i, 0} : Finset (ZMod s)), a k :=
                    (Finset.sum_pair (f := a) hi).symm
                _ ≤ ∑ k, a k := Finset.sum_le_sum_of_subset_of_nonneg
                    (Finset.subset_univ _) (fun k _ _ => by
                      rcases ha01 k with h' | h' <;> omega)
            omega
        simp [hi, hai]

/-- Squarefree divisor of a square divides the base (exact
reduced-algebra step): in a Euclidean domain, `p` squarefree and
`p ∣ F²` imply `p ∣ F`. -/
theorem squarefree_dvd_of_dvd_sq83C2 {K : Type*} [Field K] {p F : K[X]}
    (hp : Squarefree p) (h : p ∣ F ^ 2) : p ∣ F := by
  classical
  by_cases hF : F = 0
  · simp [hF]
  have hp0 : p ≠ 0 := by
    rintro rfl
    have := hp 0 (by simp)
    simp at this
  set d := EuclideanDomain.gcd p F with hd
  obtain ⟨p', hp'⟩ := EuclideanDomain.gcd_dvd_left p F
  obtain ⟨F', hF'⟩ := EuclideanDomain.gcd_dvd_right p F
  rw [← hd] at hp' hF'
  have hd0 : d ≠ 0 := by
    rintro h0
    apply hp0
    rw [hp', h0, zero_mul]
  -- Bézout divided by `d`: `p', F'` coprime.
  have hcop : IsCoprime p' F' := by
    refine ⟨EuclideanDomain.gcdA p F, EuclideanDomain.gcdB p F, ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab p F
    rw [← hd] at hbez
    have key : d * (EuclideanDomain.gcdA p F * p'
        + EuclideanDomain.gcdB p F * F') = d * 1 := by
      linear_combination -hbez - EuclideanDomain.gcdA p F * hp'
        - EuclideanDomain.gcdB p F * hF'
    have := mul_left_cancel₀ hd0 key
    exact this
  -- `p' ∣ d * F'²`, coprime to `F'²`, so `p' ∣ d`.
  have hp'd : p' ∣ d := by
    obtain ⟨Q, hQ⟩ := h
    have h1 : d * p' ∣ d * (d * F' ^ 2) := by
      refine ⟨Q, ?_⟩
      calc d * (d * F' ^ 2) = (d * F') ^ 2 := by ring
        _ = F ^ 2 := by rw [← hF']
        _ = p * Q := hQ
        _ = d * p' * Q := by rw [hp']
    have h2 : p' ∣ F' ^ 2 * d :=
      mul_comm d (F' ^ 2) ▸ (mul_dvd_mul_iff_left hd0).mp h1
    exact (hcop.pow_right (n := 2)).dvd_of_dvd_mul_left h2
  -- `p'² ∣ p`, squarefree ⇒ `p'` unit ⇒ `p ∣ d ∣ F`.
  have hp'unit : IsUnit p' := by
    apply hp
    obtain ⟨e, he⟩ := hp'd
    refine ⟨e, ?_⟩
    rw [hp', he]; ring
  obtain ⟨u, hu⟩ := hp'unit
  refine ⟨↑u⁻¹ * F', ?_⟩
  rw [hF', hp', ← hu, mul_assoc d ↑u (↑u⁻¹ * F'),
    ← mul_assoc ↑u ↑u⁻¹ F', Units.mul_inv, one_mul]

/-- `T^N - 1` is separable over `ZMod s` when `s ∤ N`: explicit
Bézout `-(T^N-1) + (T/N)·(N T^{N-1}) = 1` with the derivative. -/
theorem separable_X_pow_sub_one83C2 {s N : ℕ} [Fact s.Prime]
    (hN : 0 < N) (h : ¬ s ∣ N) :
    (X ^ N - 1 : (ZMod s)[X]).Separable := by
  rw [Polynomial.separable_def]
  have hNunit : IsUnit (N : ZMod s) := by
    rw [ZMod.isUnit_iff_coprime]
    exact ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr h).symm
  obtain ⟨u, hu⟩ := hNunit
  refine ⟨-1, C (↑(u⁻¹) : ZMod s) * X, ?_⟩
  have hderiv : derivative (X ^ N - 1 : (ZMod s)[X])
      = C (N : ZMod s) * X ^ (N - 1) := by
    rw [derivative_sub, derivative_X_pow, derivative_one, sub_zero]
  rw [hderiv]
  have hXN : X * X ^ (N - 1) = (X : (ZMod s)[X]) ^ N := by
    rw [← pow_succ']
    congr 1
    omega
  calc -1 * (X ^ N - 1) + C (↑(u⁻¹) : ZMod s) * X * (C (N : ZMod s) * X ^ (N - 1))
      = -(X ^ N - 1) + (C (↑(u⁻¹) : ZMod s) * C (N : ZMod s))
          * (X * X ^ (N - 1)) := by ring
    _ = 1 := by
        rw [← C_mul, hXN, ← hu]
        simp only [Units.inv_mul, map_one, one_mul]
        ring

/-- Indicator mask of a finset in the integer group algebra. -/
noncomputable def mask83 {H : Type*} [AddCommGroup H] [DecidableEq H] (A : Finset H) :
    AddMonoidAlgebra ℤ H :=
  ∑ a ∈ A, AddMonoidAlgebra.single a 1

/-- All-ones mask `J` (not the algebra identity). -/
noncomputable def allOnes83 {H : Type*} [AddCommGroup H] [DecidableEq H] [Fintype H] :
    AddMonoidAlgebra ℤ H :=
  ∑ h, AddMonoidAlgebra.single h 1

/-- Actual translational tiling with named complement. -/
def TilesWith83 {H : Type*} [AddCommGroup H] (D C : Finset H) : Prop :=
  ∀ z : H, ∃! a : D × C, a.1.val + a.2.val = z

theorem coeff_single83 {R H : Type*} [Semiring R] [AddCommGroup H]
    [DecidableEq H] (a h : H) (r : R) :
    (AddMonoidAlgebra.single a r).coeff h = if a = h then r else 0 := by
  show (Finsupp.single a r) h = if a = h then r else 0
  exact Finsupp.single_apply

theorem coeff_sum83 {R H ι : Type*} [Semiring R] [AddCommGroup H]
    [DecidableEq H] (t : Finset ι) (f : ι → AddMonoidAlgebra R H) (h : H) :
    (∑ i ∈ t, f i).coeff h = ∑ i ∈ t, (f i).coeff h := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      show (f a).coeff h + (∑ i ∈ t, f i).coeff h = _
      rw [ih]

theorem coeff_mask83 {H : Type*} [AddCommGroup H] [DecidableEq H]
    (A : Finset H) (h : H) :
    (mask83 A).coeff h = if h ∈ A then 1 else 0 := by
  rw [mask83, coeff_sum83]
  rw [Finset.sum_congr rfl (fun a _ => coeff_single83 a h 1)]
  by_cases hh : h ∈ A
  · rw [if_pos hh]
    rw [Finset.sum_eq_single h]
    · simp
    · intro a _ hah; simp [hah]
    · simp [hh]
  · rw [if_neg hh]
    apply Finset.sum_eq_zero
    intro a ha
    simp only [ite_eq_right_iff, one_ne_zero, imp_false]
    exact fun h' => hh (h' ▸ ha)

theorem coeff_allOnes83 {H : Type*} [AddCommGroup H] [DecidableEq H]
    [Fintype H] (h : H) : (allOnes83 (H := H)).coeff h = 1 := by
  rw [allOnes83, coeff_sum83]
  rw [Finset.sum_congr rfl (fun a _ => coeff_single83 a h 1)]
  rw [Finset.sum_eq_single h]
  · simp
  · intro a _ hah; simp [hah]
  · simp

/-- Convolution coefficient of two masks as a pair count. -/
theorem coeff_mask_mul83 {H : Type*} [AddCommGroup H] [DecidableEq H]
    (A B : Finset H) (z : H) :
    (mask83 A * mask83 B).coeff z
      = ∑ a ∈ A, ∑ b ∈ B, (if a + b = z then 1 else 0) := by
  have hprod : mask83 A * mask83 B
      = ∑ a ∈ A, ∑ b ∈ B, AddMonoidAlgebra.single (a + b) 1 := by
    rw [mask83, mask83, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [AddMonoidAlgebra.single_mul_single]; simp
  rw [hprod, coeff_sum83]
  apply Finset.sum_congr rfl
  intro a _
  rw [coeff_sum83]
  apply Finset.sum_congr rfl
  intro b _
  exact coeff_single83 (a + b) z 1

theorem coeff_mask_mul_nonneg83 {H : Type*} [AddCommGroup H] [DecidableEq H]
    (A B : Finset H) (z : H) : 0 ≤ (mask83 A * mask83 B).coeff z := by
  rw [coeff_mask_mul83]
  apply Finset.sum_nonneg
  intro a _
  apply Finset.sum_nonneg
  intro b _
  split <;> omega

/-- Total mass of a mask product is the product of cardinalities. -/
theorem mass_mask_mul83 {H : Type*} [AddCommGroup H] [DecidableEq H]
    [Fintype H] (A B : Finset H) :
    ∑ z, (mask83 A * mask83 B).coeff z = A.card * B.card := by
  rw [Finset.sum_congr rfl (fun z _ => coeff_mask_mul83 A B z)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm)]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Coefficientwise cast of an integer mask to `ZMod s`. -/
noncomputable def castMask83 {s : ℕ} {H : Type*} [AddCommGroup H] [DecidableEq H]
    [Fintype H] (x : AddMonoidAlgebra ℤ H) :
    AddMonoidAlgebra (ZMod s) H :=
  ∑ h, AddMonoidAlgebra.single h ((x.coeff h : ℤ) : ZMod s)

theorem coeff_castMask83 {s : ℕ} {H : Type*} [AddCommGroup H]
    [DecidableEq H] [Fintype H] (x : AddMonoidAlgebra ℤ H) (h : H) :
    (castMask83 x).coeff h = ((x.coeff h : ℤ) : ZMod s) := by
  rw [castMask83, coeff_sum83]
  rw [Finset.sum_congr rfl (fun a _ => coeff_single83 a h _)]
  rw [Finset.sum_eq_single h]
  · simp
  · intro a _ hah; simp [hah]
  · simp

theorem coeff_castMask_mul83 {s : ℕ} {H : Type*} [AddCommGroup H]
    [DecidableEq H] [Fintype H] (x y : AddMonoidAlgebra ℤ H) (z : H) :
    (castMask83 x * castMask83 y).coeff z
      = (((x * y).coeff z : ℤ) : ZMod s) := by
  have hprod : castMask83 (s := s) x * castMask83 y
      = ∑ a, ∑ b, AddMonoidAlgebra.single (a + b)
          (((x.coeff a * y.coeff b : ℤ)) : ZMod s) := by
    rw [castMask83, castMask83, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [AddMonoidAlgebra.single_mul_single]
    congr 1
    exact (Int.cast_mul _ _).symm
  rw [hprod, coeff_sum83]
  rw [Finset.sum_congr rfl (fun a _ => coeff_sum83 Finset.univ _ z)]
  rw [AddMonoidAlgebra.coeff_mul]
  rw [Finsupp.sum_fintype _ _ (fun a => by simp)]
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finsupp.sum_fintype _ _ (fun b => by simp)]
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hab : a + b = z
  · simp [coeff_single83, hab]
  · simp [coeff_single83, hab]

/-- Coefficient of the algebra identity. -/
theorem coeff_one83 {R H : Type*} [Semiring R] [AddCommGroup H]
    [DecidableEq H] (h : H) :
    (1 : AddMonoidAlgebra R H).coeff h = if h = 0 then 1 else 0 := by
  show (Finsupp.single (0 : H) (1 : R)) h = if h = 0 then 1 else 0
  rw [Finsupp.single_apply]
  by_cases hh : h = 0 <;> simp [hh, eq_comm]

/-- Polynomial representative `∑_{i<N} c_i T^i` of a cyclic mask. -/
noncomputable def polyRep83 {s N : ℕ} (c : ZMod N → ZMod s) : (ZMod s)[X] :=
  ∑ i : Fin N, C (c (i.val : ZMod N)) * X ^ (i.val)

theorem coeff_polyRep83 {s N : ℕ} (c : ZMod N → ZMod s) {k : ℕ} (hk : k < N) :
    (polyRep83 c).coeff k = c (k : ZMod N) := by
  rw [polyRep83, Polynomial.finset_sum_coeff]
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro i _ hik
    simp [Polynomial.coeff_C_mul_X_pow,
      show ¬ k = i.val from fun h => hik (Fin.ext h.symm)]
  · simp

theorem natDegree_polyRep83_lt {s N : ℕ} (hN : 0 < N) (c : ZMod N → ZMod s) :
    (polyRep83 c).natDegree < N := by
  have hle : (polyRep83 c).natDegree ≤ N - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [polyRep83, Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro i _
    simp [show ¬ k = i.val by have := i.isLt; omega]
  omega

/-- Evaluation at the generator `single 1 1` sends the polynomial
representative back to the mask. -/
theorem aeval_polyRep83 {s N : ℕ} [NeZero N] (c : ZMod N → ZMod s) :
    Polynomial.aeval (AddMonoidAlgebra.single (1 : ZMod N) (1 : ZMod s))
        (polyRep83 c)
      = ∑ i : Fin N, AddMonoidAlgebra.single (i.val : ZMod N)
          (c (i.val : ZMod N)) := by
  rw [polyRep83, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
  have hpow : (AddMonoidAlgebra.single (1 : ZMod N) (1 : ZMod s)) ^ i.val
      = AddMonoidAlgebra.single (i.val : ZMod N) 1 := by
    induction i.val with
    | zero =>
        simp only [pow_zero, Nat.cast_zero]
        ext h
        by_cases hh : h = 0 <;> simp [hh, coeff_single83, coeff_one83]
    | succ k ih =>
        rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single]
        simp [Nat.cast_succ, add_comm]
  rw [hpow]
  -- scalar action: `algebraMap` of coeff times single
  rw [Algebra.algebraMap_eq_smul_one]
  simp [smul_eq_mul, AddMonoidAlgebra.single_mul_single]

theorem coeff_sum_single_fin83 {s N : ℕ} [NeZero N] (c : ZMod N → ZMod s)
    (h : ZMod N) :
    (∑ i : Fin N, AddMonoidAlgebra.single (i.val : ZMod N)
        (c (i.val : ZMod N))).coeff h = c h := by
  classical
  rw [coeff_sum83]
  rw [Finset.sum_congr rfl (fun i _ => coeff_single83 _ h _)]
  rw [Finset.sum_eq_single ⟨h.val, ZMod.val_lt h⟩]
  · simp [ZMod.natCast_val, ZMod.cast_id]
  · intro i _ hik
    have : (i.val : ZMod N) ≠ h := by
      intro hcon
      apply hik
      apply Fin.ext
      have := congrArg ZMod.val hcon
      rwa [ZMod.val_natCast_of_lt i.isLt] at this
    simp [this]
  · simp

/-- **Reduced cyclic group algebra** (R1): `F_s[C_N]` has no nonzero
square-zero element when `s` is prime and `s ∤ N`.  Exact argument:
the degree-`<N` representative `F` satisfies `(T^N-1) ∣ F²`;
`T^N-1` separable (hence squarefree) gives `(T^N-1) ∣ F`, and degree
forces `F = 0`. -/
theorem reduced_cyclic83C2 {s N : ℕ} [Fact s.Prime] (hN : 0 < N)
    (h : ¬ s ∣ N) (y : AddMonoidAlgebra (ZMod s) (ZMod N))
    (hy : y * y = 0) : y = 0 := by
  haveI : NeZero N := ⟨by omega⟩
  classical
  set F := polyRep83 (fun h => y.coeff h) with hF
  set p : (ZMod s)[X] := X ^ N - 1 with hp
  have hpdeg : p.natDegree = N := by
    rw [hp, show (1 : (ZMod s)[X]) = C 1 from (map_one C).symm]
    exact Polynomial.natDegree_X_pow_sub_C
  have hp0 : p ≠ 0 := by
    intro hcon
    rw [hcon] at hpdeg
    simp at hpdeg
    omega
  -- `p ∣ F^2`: remainder has degree `< N` and evaluates to `y*y = 0`.
  have hdvd : p ∣ F ^ 2 := by
    have hψp : Polynomial.aeval
        (AddMonoidAlgebra.single (1 : ZMod N) (1 : ZMod s)) p = 0 := by
      rw [hp, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_one]
      have hpow : (AddMonoidAlgebra.single (1 : ZMod N) (1 : ZMod s)) ^ N
          = 1 := by
        have h1 : ∀ k : ℕ, (AddMonoidAlgebra.single (1 : ZMod N)
            (1 : ZMod s)) ^ k
            = AddMonoidAlgebra.single (k : ZMod N) 1 := by
          intro k
          induction k with
          | zero =>
              simp only [pow_zero, Nat.cast_zero]
              ext h
              by_cases hh : h = 0 <;> simp [hh, coeff_single83, coeff_one83]
          | succ k ih =>
              rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single]
              simp [Nat.cast_succ, add_comm]
        rw [h1 N]
        simp only [ZMod.natCast_self]
        ext h
        by_cases hh : h = 0 <;> simp [hh, coeff_single83, coeff_one83]
      rw [hpow, sub_self]
    have hψF : Polynomial.aeval
        (AddMonoidAlgebra.single (1 : ZMod N) (1 : ZMod s)) F = y := by
      rw [hF, aeval_polyRep83]
      ext h
      rw [coeff_sum_single_fin83]
    have hrem : (F ^ 2) % p = 0 := by
      have hdeg : ((F ^ 2) % p).natDegree < N := by
        have := Polynomial.natDegree_mod_lt (F ^ 2) (by rw [hpdeg]; omega)
        rwa [hpdeg] at this
      -- remainder is its own polynomial representative
      have hrep : (F ^ 2) % p
          = polyRep83 (fun h : ZMod N => ((F ^ 2) % p).coeff h.val) := by
        ext k
        by_cases hk : k < N
        · rw [coeff_polyRep83 _ hk]
          simp [ZMod.val_natCast_of_lt hk]
        · have h1 : ((F ^ 2) % p).coeff k = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          have h2 : (polyRep83
              (fun h : ZMod N => ((F ^ 2) % p).coeff h.val)).coeff k = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt
              (lt_of_lt_of_le (natDegree_polyRep83_lt hN _) (by omega))
          rw [h1, h2]
      have hψR : Polynomial.aeval
          (AddMonoidAlgebra.single (1 : ZMod N) (1 : ZMod s))
          ((F ^ 2) % p) = 0 := by
        have hdiv := EuclideanDomain.mod_add_div (F ^ 2) p
        have := congrArg (Polynomial.aeval
          (AddMonoidAlgebra.single (1 : ZMod N) (1 : ZMod s))) hdiv
        simp only [map_add, map_mul, map_pow] at this
        have hy2 : y ^ 2 = 0 := by rw [pow_two]; exact hy
        rw [hψF, hψp, hy2] at this
        simpa using this
      ext k
      by_cases hk : k < N
      · have hcoeff : ((F ^ 2) % p).coeff k = 0 := by
          have h0 := congrArg (fun x : AddMonoidAlgebra (ZMod s) (ZMod N) =>
            x.coeff (k : ZMod N)) hψR
          rw [hrep, aeval_polyRep83,
            coeff_sum_single_fin83 (fun h : ZMod N => ((F ^ 2) % p).coeff h.val)
              (k : ZMod N)] at h0
          simpa [ZMod.val_natCast_of_lt hk] using h0
        rw [hcoeff]
        simp
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
    refine ⟨(F ^ 2) / p, ?_⟩
    have hdiv := EuclideanDomain.mod_add_div (F ^ 2) p
    rw [hrem, zero_add] at hdiv
    exact hdiv.symm
  have hdvdF : p ∣ F :=
    squarefree_dvd_of_dvd_sq83C2
      (separable_X_pow_sub_one83C2 hN h).squarefree hdvd
  have hF0 : F = 0 := by
    obtain ⟨Q, hQ⟩ := hdvdF
    by_contra hne
    have hQ0 : Q ≠ 0 := by
      rintro rfl
      simp at hQ
      exact hne hQ
    have hdeg := natDegree_polyRep83_lt hN (fun h => y.coeff h)
    rw [← hF] at hdeg
    rw [hQ, Polynomial.natDegree_mul hp0 hQ0, hpdeg] at hdeg
    omega
  ext h
  have : y.coeff h = F.coeff h.val := by
    rw [hF, coeff_polyRep83 _ (ZMod.val_lt h)]
    simp [ZMod.natCast_val, ZMod.cast_id]
  rw [this, hF0]
  simp

theorem coeff_add83 {R H : Type*} [Ring R] [AddCommGroup H] [DecidableEq H]
    (x y : AddMonoidAlgebra R H) (h : H) :
    (x + y).coeff h = x.coeff h + y.coeff h := rfl

theorem coeff_sub83 {R H : Type*} [Ring R] [AddCommGroup H] [DecidableEq H]
    (x y : AddMonoidAlgebra R H) (h : H) :
    (x - y).coeff h = x.coeff h - y.coeff h := rfl

theorem coeff_nsmul83 {H : Type*} [AddCommGroup H] [DecidableEq H]
    (n : ℕ) (x : AddMonoidAlgebra ℤ H) (h : H) :
    (n • x).coeff h = n * x.coeff h := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [succ_nsmul, coeff_add83, ih]
      push_cast
      ring

theorem mass_mask83 {H : Type*} [AddCommGroup H] [DecidableEq H] [Fintype H]
    (A : Finset H) : ∑ h, (mask83 A).coeff h = A.card := by
  rw [Finset.sum_congr rfl (fun h _ => coeff_mask83 A h)]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  simp

theorem coeff_mask_mul_allOnes83 {H : Type*} [AddCommGroup H]
    [DecidableEq H] [Fintype H] (A : Finset H) (z : H) :
    (mask83 A * allOnes83).coeff z = (A.card : ℤ) := by
  have hall : (allOnes83 (H := H)) = mask83 Finset.univ := rfl
  rw [hall, coeff_mask_mul83]
  have hinner : ∀ a : H, ∑ b, (if a + b = z then (1 : ℤ) else 0) = 1 := by
    intro a
    calc ∑ b, (if a + b = z then (1 : ℤ) else 0)
        = ∑ b, (if b = z - a then (1 : ℤ) else 0) := by
          apply Finset.sum_congr rfl
          intro b _
          by_cases hb : b = z - a
          · simp [hb, show a + b = z by rw [hb]; abel]
          · simp [hb, show ¬ a + b = z from fun h => hb (by
              rw [eq_sub_iff_add_eq, add_comm]; exact h)]
      _ = 1 := by simp
  rw [Finset.sum_congr rfl (fun a _ => hinner a)]
  simp

/-- **R1 assembly** (terminal digit theorem, downstream of the named
cyclotomic rectangle identity): actual slice tiling equations
`Σ_i E_i * C_{c-i} = J`, rectangle identity for the slice convolutions
`U_ij = E_i * C_j`, equal `C_j` cardinalities, and reducedness of
`F_s[H]` imply the `E_i` are pairwise disjoint and their union `D`
is a genuine common complement: `D ⊕ C_j = H` for every `j`.
The rectangle identity and equal-cardinality choice are residuals
(R-a)/(R-b) in the header; reducedness is discharged for cyclic `H`
by `reduced_cyclic83C2` in the corollary below. -/
theorem terminal_common_complement83C2 {s : ℕ} [Fact s.Prime]
    {H : Type*} [AddCommGroup H] [DecidableEq H] [Fintype H]
    (E C : ZMod s → Finset H) (m : ℕ)
    (htile : ∀ c : ZMod s,
      ∑ i, mask83 (E i) * mask83 (C (c - i)) = allOnes83)
    (hrect : ∀ i i' j j' : ZMod s,
      mask83 (E i) * mask83 (C j) - mask83 (E i') * mask83 (C j)
        - mask83 (E i) * mask83 (C j')
        + mask83 (E i') * mask83 (C j') = 0)
    (hCcard : ∀ j, (C j).card = m) (hm : 0 < m)
    (hred : ∀ y : AddMonoidAlgebra (ZMod s) H, y * y = 0 → y = 0) :
    ∃ D : Finset H, (∀ j, TilesWith83 D (C j))
      ∧ (∀ i i', i ≠ i' → Disjoint (E i) (E i'))
      ∧ D = Finset.univ.biUnion E ∧ ∀ i, E i ⊆ D := by
  classical
  have hs2 : 2 ≤ s := (Fact.out : s.Prime).two_le
  haveI : NeZero s := ⟨by omega⟩
  haveI : Fact (1 < s) := ⟨by omega⟩
  -- Slice convolutions and their coefficients.
  set U : ZMod s → ZMod s → AddMonoidAlgebra ℤ H :=
    fun i j => mask83 (E i) * mask83 (C j) with hU
  have hUdiag : ∀ (c : ZMod s) (h : H),
      ∑ i, (U i (c - i)).coeff h = 1 := by
    intro c h
    have := congrArg (fun x : AddMonoidAlgebra ℤ H => x.coeff h) (htile c)
    rw [coeff_sum83, coeff_allOnes83] at this
    exact this
  have hUbin : ∀ i j h, (U i j).coeff h = 0 ∨ (U i j).coeff h = 1 := by
    intro i j h
    have hnonneg : 0 ≤ (U i j).coeff h :=
      coeff_mask_mul_nonneg83 _ _ _
    have hle : (U i j).coeff h ≤ 1 := by
      have hsum := hUdiag (i + j) h
      have hterm : (U i j).coeff h
          ≤ ∑ i', (U i' (i + j - i')).coeff h := by
        have h := Finset.single_le_sum
          (f := fun i' => (U i' (i + j - i')).coeff h)
          (fun i' _ => coeff_mask_mul_nonneg83 _ _ _) (Finset.mem_univ i)
        rwa [show i + j - i = j by abel] at h
      omega
    omega
  have hUrect : ∀ i i' j j' h,
      (U i j).coeff h - (U i' j).coeff h - (U i j').coeff h
        + (U i' j').coeff h = 0 := by
    intro i i' j j' h
    have := congrArg (fun x : AddMonoidAlgebra ℤ H => x.coeff h)
      (hrect i i' j j')
    simpa [coeff_add83, coeff_sub83] using this
  -- Row/column type sets.
  set Xset : ZMod s → Finset H :=
    fun i => Finset.univ.filter (fun h => ∀ j, (U i j).coeff h = 1) with hXset
  set Yset : ZMod s → Finset H :=
    fun j => Finset.univ.filter (fun h => ∀ i, (U i j).coeff h = 1) with hYset
  have hXmem : ∀ i h, h ∈ Xset i ↔ ∀ j, (U i j).coeff h = 1 := by
    intro i h; simp [hXset]
  have hYmem : ∀ j h, h ∈ Yset j ↔ ∀ i, (U i j).coeff h = 1 := by
    intro j h; simp [hYset]
  -- Dichotomy at each `h`, in membership form.
  have hdich : ∀ h, (∃ i₀, ∀ i, h ∈ Xset i ↔ i = i₀)
      ∧ (∀ j, h ∉ Yset j)
      ∨ (∃ j₀, ∀ j, h ∈ Yset j ↔ j = j₀)
      ∧ (∀ i, h ∉ Xset i) := by
    intro h
    rcases binary_rectangle_dichotomy83C2 (fun i j => (U i j).coeff h)
      (fun i j => hUbin i j h) (fun i i' j j' => hUrect i i' j j' h)
      (fun c => hUdiag c h) with ⟨i₀, hi₀⟩ | ⟨j₀, hj₀⟩
    · left
      constructor
      · refine ⟨i₀, fun i => ?_⟩
        rw [hXmem]
        constructor
        · intro hall
          by_contra hne
          have := hall 0
          rw [hi₀ i 0] at this
          simp [hne] at this
        · intro hi_eq j
          rw [hi_eq, hi₀ i₀ j]; simp
      · intro j hj
        rw [hYmem] at hj
        obtain ⟨i₁, hi₁⟩ : ∃ i₁, i₁ ≠ i₀ := by
          by_contra hcon
          push Not at hcon
          have : Fintype.card (ZMod s) = 1 := by
            rw [Fintype.card_eq_one_iff]
            exact ⟨i₀, hcon⟩
          rw [ZMod.card s] at this
          omega
        have := hj i₁
        rw [hi₀ i₁ j] at this
        simp [hi₁] at this
    · right
      constructor
      · refine ⟨j₀, fun j => ?_⟩
        rw [hYmem]
        constructor
        · intro hall
          by_contra hne
          have := hall 0
          rw [hj₀ 0 j] at this
          simp [hne] at this
        · intro hj_eq i
          rw [hj_eq, hj₀ i j₀]; simp
      · intro i hi
        rw [hXmem] at hi
        obtain ⟨j₁, hj₁⟩ : ∃ j₁, j₁ ≠ j₀ := by
          by_contra hcon
          push Not at hcon
          have : Fintype.card (ZMod s) = 1 := by
            rw [Fintype.card_eq_one_iff]
            exact ⟨j₀, hcon⟩
          rw [ZMod.card s] at this
          omega
        have := hi j₁
        rw [hj₀ i j₁] at this
        simp [hj₁] at this
  -- `U i j = F i + G j` for the type masks.
  set F : ZMod s → AddMonoidAlgebra ℤ H := fun i => mask83 (Xset i) with hF
  set G : ZMod s → AddMonoidAlgebra ℤ H := fun j => mask83 (Yset j) with hG
  have hUFG : ∀ i j, U i j = F i + G j := by
    intro i j
    ext h
    rw [coeff_add83, coeff_mask83, coeff_mask83]
    rcases hdich h with ⟨⟨i₀, hi₀⟩, hY⟩ | ⟨⟨j₀, hj₀⟩, hX⟩
    · have hGj : (if h ∈ Yset j then (1 : ℤ) else 0) = 0 := by
        simp [hY j]
      rw [hGj, add_zero]
      by_cases hi : i = i₀
      · rw [if_pos ((hi₀ i).mpr hi)]
        exact ((hXmem i h).mp ((hi₀ i).mpr hi)) j
      · rw [if_neg (fun hmem => hi ((hi₀ i).mp hmem))]
        rcases hUbin i j h with h0 | h1
        · exact h0
        · exfalso
          apply hi
          -- coeff 1 at one j plus rectangle/diag forces row type;
          -- use dichotomy data: `h ∈ Xset i` would follow from
          -- `U i j = 1` and row form; instead use `hi₀` contrapositive
          -- via the diagonal: term `i` is 1, term `i₀` is 1.
          have hdiag := hUdiag (i + j) h
          have hterm_i : (U i j).coeff h
              ≤ ∑ i', (U i' (i + j - i')).coeff h := by
            have h := Finset.single_le_sum
              (f := fun i' => (U i' (i + j - i')).coeff h)
              (fun i' _ => coeff_mask_mul_nonneg83 _ _ _) (Finset.mem_univ i)
            rwa [show i + j - i = j by abel] at h
          have hterm_i₀ : (U i₀ (i + j - i₀)).coeff h = 1 :=
            ((hXmem i₀ h).mp ((hi₀ i₀).mpr rfl)) _
          have hle2 : (U i j).coeff h + (U i₀ (i + j - i₀)).coeff h
              ≤ ∑ i', (U i' (i + j - i')).coeff h := by
            calc (U i j).coeff h + (U i₀ (i + j - i₀)).coeff h
                = (U i (i + j - i)).coeff h
                  + (U i₀ (i + j - i₀)).coeff h := by
                  congr 1
                  have : i + j - i = j := by abel
                  rw [this]
              _ = ∑ i' ∈ ({i, i₀} : Finset (ZMod s)),
                    (U i' (i + j - i')).coeff h :=
                  (Finset.sum_pair (f := fun i' =>
                    (U i' (i + j - i')).coeff h) hi).symm
              _ ≤ ∑ i', (U i' (i + j - i')).coeff h :=
                  Finset.sum_le_sum_of_subset_of_nonneg
                    (Finset.subset_univ _) (fun i' _ _ =>
                      coeff_mask_mul_nonneg83 _ _ _)
          omega
    · have hFi : (if h ∈ Xset i then (1 : ℤ) else 0) = 0 := by
        simp [hX i]
      rw [hFi, zero_add]
      by_cases hj : j = j₀
      · rw [if_pos ((hj₀ j).mpr hj)]
        exact ((hYmem j h).mp ((hj₀ j).mpr hj)) i
      · rw [if_neg (fun hmem => hj ((hj₀ j).mp hmem))]
        rcases hUbin i j h with h0 | h1
        · exact h0
        · exfalso
          have hdiag := hUdiag (i + j) h
          have hterm_j₀ : (U (i + j - j₀) j₀).coeff h = 1 :=
            ((hYmem j₀ h).mp ((hj₀ j₀).mpr rfl)) _
          have hle2 : (U i j).coeff h + (U (i + j - j₀) j₀).coeff h
              ≤ ∑ i', (U i' (i + j - i')).coeff h := by
            calc (U i j).coeff h + (U (i + j - j₀) j₀).coeff h
                = (U i (i + j - i)).coeff h
                  + (U (i + j - j₀) (i + j - (i + j - j₀))).coeff h := by
                  congr 1
                  · have : i + j - i = j := by abel
                    rw [this]
                  · have : i + j - (i + j - j₀) = j₀ := by abel
                    rw [this]
              _ = ∑ i' ∈ ({i, i + j - j₀} : Finset (ZMod s)),
                    (U i' (i + j - i')).coeff h := by
                  apply (Finset.sum_pair (f := fun i' =>
                    (U i' (i + j - i')).coeff h) _).symm
                  intro hcon
                  apply hj
                  have h3 : i + j = i + j₀ := by
                    calc i + j = (i + j - j₀) + j₀ := by abel
                      _ = i + j₀ := by rw [← hcon]
                  exact add_left_cancel h3
              _ ≤ ∑ i', (U i' (i + j - i')).coeff h :=
                  Finset.sum_le_sum_of_subset_of_nonneg
                    (Finset.subset_univ _) (fun i' _ _ =>
                      coeff_mask_mul_nonneg83 _ _ _)
          omega
  -- Total type masks.
  set Xstar : AddMonoidAlgebra ℤ H := ∑ i, F i with hXstar
  set Ystar : AddMonoidAlgebra ℤ H := ∑ j, G j with hYstar
  have hXYcoeff : ∀ h, Xstar.coeff h + Ystar.coeff h = 1 := by
    intro h
    rw [hXstar, hYstar, coeff_sum83, coeff_sum83]
    rcases hdich h with ⟨⟨i₀, hi₀⟩, hY⟩ | ⟨⟨j₀, hj₀⟩, hX⟩
    · have hX1 : ∑ i, (F i).coeff h = 1 := by
        rw [Finset.sum_eq_single i₀]
        · simp [hF, coeff_mask83, (hi₀ i₀).mpr rfl]
        · intro i _ hi
          simp only [hF, coeff_mask83, if_neg (fun hmem => hi ((hi₀ i).mp hmem))]
        · simp
      have hY0 : ∑ j, (G j).coeff h = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        simp [hG, coeff_mask83, hY j]
      rw [hX1, hY0, add_zero]
    · have hX0 : ∑ i, (F i).coeff h = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        simp [hF, coeff_mask83, hX i]
      have hY1 : ∑ j, (G j).coeff h = 1 := by
        rw [Finset.sum_eq_single j₀]
        · simp [hG, coeff_mask83, (hj₀ j₀).mpr rfl]
        · intro j _ hj
          simp only [hG, coeff_mask83, if_neg (fun hmem => hj ((hj₀ j).mp hmem))]
        · simp
      rw [hX0, hY1, zero_add]
  have hYcoeff01 : ∀ h, Ystar.coeff h = 0 ∨ Ystar.coeff h = 1 := by
    intro h
    rcases hdich h with ⟨⟨i₀, hi₀⟩, hY⟩ | ⟨⟨j₀, hj₀⟩, hX⟩
    · left
      rw [hYstar, coeff_sum83]
      apply Finset.sum_eq_zero
      intro j _
      simp [hG, coeff_mask83, hY j]
    · right
      rw [hYstar, coeff_sum83, Finset.sum_eq_single j₀]
      · simp [hG, coeff_mask83, (hj₀ j₀).mpr rfl]
      · intro j _ hj
        simp only [hG, coeff_mask83, if_neg (fun hmem => hj ((hj₀ j).mp hmem))]
      · simp
  -- Mass: `|Xset i| + |Yset j| = |E i| * m`, so `|Yset j|` is constant.
  have hmass : ∀ i j, (Xset i).card + (Yset j).card = (E i).card * m := by
    intro i j
    have h1 : ∑ h, (U i j).coeff h = (E i).card * m := by
      have := mass_mask_mul83 (E i) (C j)
      rw [hCcard j] at this
      exact this
    rw [hUFG i j] at h1
    rw [Finset.sum_congr rfl (fun h _ => coeff_add83 (F i) (G j) h),
      Finset.sum_add_distrib] at h1
    have hFmass : ∑ h, (F i).coeff h = (Xset i).card := mass_mask83 _
    have hGmass : ∑ h, (G j).coeff h = (Yset j).card := mass_mask83 _
    rw [hFmass, hGmass] at h1
    exact_mod_cast h1
  have hYcard_const : ∀ j, (Yset j).card = (Yset 0).card := by
    intro j
    have h1 := hmass 0 j
    have h2 := hmass 0 0
    omega
  -- `Ystar` is the mask of the disjoint union of the `Yset j`.
  set Yall : Finset H := Finset.univ.biUnion Yset with hYall
  have hYstar_mask : Ystar = mask83 Yall := by
    ext h
    rw [coeff_mask83]
    rcases hdich h with ⟨⟨i₀, hi₀⟩, hY⟩ | ⟨⟨j₀, hj₀⟩, hX⟩
    · have hnot : h ∉ Yall := by
        simp only [hYall, Finset.mem_biUnion, Finset.mem_univ, true_and,
          not_exists]
        exact hY
      rw [if_neg hnot]
      rcases hYcoeff01 h with h0 | h1
      · exact h0
      · exfalso
        have := hXYcoeff h
        rw [hYstar, coeff_sum83] at h1
        have : ∑ j, (G j).coeff h = 0 := by
          apply Finset.sum_eq_zero
          intro j _
          simp [hG, coeff_mask83, hY j]
        omega
    · have hmem : h ∈ Yall := by
        simp only [hYall, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨j₀, (hj₀ j₀).mpr rfl⟩
      rw [if_pos hmem]
      rcases hYcoeff01 h with h0 | h1
      · exfalso
        rw [hYstar, coeff_sum83] at h0
        have hge : (1 : ℤ) ≤ ∑ j, (G j).coeff h := by
          have hle := Finset.single_le_sum
            (f := fun j => (G j).coeff h)
            (fun j _ => by
              simp only [hG, coeff_mask83]
              split <;> omega) (Finset.mem_univ j₀)
          have hterm : (G j₀).coeff h = 1 := by
            simp [hG, coeff_mask83, (hj₀ j₀).mpr rfl]
          rw [hterm] at hle
          exact hle
        omega
      · exact h1
  have hs_dvd_Yall : s ∣ Yall.card := by
    have hmassY : (Yall.card : ℤ) = s * (Yset 0).card := by
      have h1 : ∑ h, (mask83 Yall).coeff h = (Yall.card : ℤ) :=
        mass_mask83 _
      rw [← hYstar_mask, hYstar] at h1
      rw [Finset.sum_congr rfl (fun h _ => coeff_sum83 Finset.univ G h),
        Finset.sum_comm] at h1
      rw [Finset.sum_congr rfl (fun j _ => mass_mask83 (Yset j))] at h1
      rw [Finset.sum_congr rfl (fun j _ => by
        rw [hYcard_const j])] at h1
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card s,
        nsmul_eq_mul] at h1
      rw [← h1]
    have h2 : (s : ℤ) ∣ (Yall.card : ℤ) := ⟨(Yset 0).card, by
      rw [hmassY]⟩
    exact_mod_cast h2
  -- Rectangle algebra identity summed: `(Xstar - s F₀)(Ystar - s G₀) = 0`.
  have hFG0 : ∀ i j, (F i - F 0) * (G j - G 0) = 0 := by
    intro i j
    have hprod : U i 0 * U 0 j = U i j * U 0 0 := by
      show mask83 (E i) * mask83 (C 0) * (mask83 (E 0) * mask83 (C j))
          = mask83 (E i) * mask83 (C j) * (mask83 (E 0) * mask83 (C 0))
      ring
    rw [hUFG i 0, hUFG 0 j, hUFG i j, hUFG 0 0] at hprod
    linear_combination hprod
  have hsumFG : (Xstar - s • F 0) * (Ystar - s • G 0) = 0 := by
    have hXsum : ∑ i, (F i - F 0) = Xstar - s • F 0 := by
      rw [Finset.sum_sub_distrib]
      congr 1
      simp [Finset.sum_const, Finset.card_univ]
    have hYsum : ∑ j, (G j - G 0) = Ystar - s • G 0 := by
      rw [Finset.sum_sub_distrib]
      congr 1
      simp [Finset.sum_const, Finset.card_univ]
    rw [← hXsum, ← hYsum, Finset.sum_mul_sum]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    exact hFG0 i j
  -- Hence every coefficient of `Ystar * Ystar` is divisible by `s`:
  -- `Ystar² = Ystar * J - Ystar * Xstar`, `Ystar * J = |Yall| • J`
  -- coefficientwise, and `Xstar * Ystar ≡ 0 (mod s)` from `hsumFG`.
  have hXY_dvd : ∀ z, (s : ℤ) ∣ (Xstar * Ystar).coeff z := by
    intro z
    have hexp : Xstar * Ystar
        = s • (Xstar * G 0 + F 0 * Ystar - s • (F 0 * G 0)) := by
      have h := hsumFG
      have h2 : (Xstar - s • F 0) * (Ystar - s • G 0)
          = Xstar * Ystar
            - s • (Xstar * G 0 + F 0 * Ystar - s • (F 0 * G 0)) := by
        simp only [nsmul_eq_mul]
        push_cast
        ring
      rw [h2] at h
      exact eq_of_sub_eq_zero h
    rw [hexp, coeff_nsmul83]
    exact Dvd.intro _ rfl
  have hYY_dvd : ∀ z, (s : ℤ) ∣ (Ystar * Ystar).coeff z := by
    intro z
    have hYJ : (Ystar * allOnes83).coeff z = (Yall.card : ℤ) := by
      rw [hYstar_mask]
      exact coeff_mask_mul_allOnes83 Yall z
    have hdecomp : Ystar * Ystar
        = Ystar * allOnes83 - Ystar * Xstar := by
      have hsum : Xstar + Ystar = allOnes83 := by
        ext h
        rw [coeff_add83, coeff_allOnes83]
        exact hXYcoeff h
      calc Ystar * Ystar = Ystar * (allOnes83 - Xstar) := by
            congr 1
            rw [← hsum]
            abel
        _ = Ystar * allOnes83 - Ystar * Xstar := by ring
    rw [hdecomp, coeff_sub83, hYJ, mul_comm Ystar Xstar]
    obtain ⟨a, ha⟩ := hXY_dvd z
    obtain ⟨b, hb⟩ := hs_dvd_Yall
    refine ⟨b - a, ?_⟩
    rw [ha]
    have : (Yall.card : ℤ) = s * b := by
      rw [hb]; push_cast; ring
    rw [this]
    ring
  -- Reduced algebra kills the column type.
  have hcast0 : castMask83 (s := s) Ystar = 0 := by
    apply hred
    ext z
    rw [coeff_castMask_mul83]
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hYY_dvd z
  have hY0 : ∀ h, Ystar.coeff h = 0 := by
    intro h
    have h0 := congrArg (fun x : AddMonoidAlgebra (ZMod s) H => x.coeff h)
      hcast0
    rw [coeff_castMask83] at h0
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h0
    rcases hYcoeff01 h with h' | h'
    · exact h'
    · rw [h'] at h0
      simp at h0
  have hG0 : ∀ j, G j = 0 := by
    intro j
    ext h
    simp only [hG, coeff_mask83, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply]
    by_cases hmem : h ∈ Yset j
    · exfalso
      have hge : (1 : ℤ) ≤ Ystar.coeff h := by
        rw [hYstar, coeff_sum83]
        have hle := Finset.single_le_sum (f := fun j => (G j).coeff h)
          (fun j _ => by
            simp only [hG, coeff_mask83]
            split <;> omega) (Finset.mem_univ j)
        have hterm : (G j).coeff h = 1 := by
          simp [hG, coeff_mask83, hmem]
        rw [hterm] at hle
        exact hle
      rw [hY0 h] at hge
      omega
    · simp [hmem]
  have hUF : ∀ i j, U i j = F i := by
    intro i j
    rw [hUFG i j, hG0 j, add_zero]
  have hXstarJ : Xstar = allOnes83 := by
    ext h
    rw [coeff_allOnes83]
    have := hXYcoeff h
    rw [hY0 h, add_zero] at this
    exact this
  -- `Σ_i U i j = J` for every `j`.
  have hsumU : ∀ j, ∑ i, U i j = allOnes83 := by
    intro j
    rw [Finset.sum_congr rfl (fun i _ => hUF i j)]
    exact hXstarJ
  -- The `E i` are pairwise disjoint.
  have hEdisj : ∀ i i', i ≠ i' → Disjoint (E i) (E i') := by
    intro i i' hii'
    rw [Finset.disjoint_left]
    intro h hi hi'
    obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ ∈ C 0 := by
      have : (C 0).Nonempty := by
        rw [← Finset.card_pos, hCcard 0]
        exact hm
      exact this
    have hcoeff : ∑ i'', (U i'' 0).coeff (h + c₀) = 1 := by
      have := congrArg (fun x : AddMonoidAlgebra ℤ H => x.coeff (h + c₀))
        (hsumU 0)
      rw [coeff_sum83, coeff_allOnes83] at this
      exact this
    have hge : ∀ i'', h ∈ E i'' → 1 ≤ (U i'' 0).coeff (h + c₀) := by
      intro i'' hi''
      rw [show U i'' 0 = mask83 (E i'') * mask83 (C 0) from rfl,
        coeff_mask_mul83]
      calc (1 : ℤ) = ∑ b ∈ C 0, (if h + b = h + c₀ then (1 : ℤ) else 0) := by
            rw [Finset.sum_eq_single c₀]
            · simp
            · intro b _ hb
              simp [show ¬ h + b = h + c₀ from fun hcon =>
                hb (add_left_cancel hcon)]
            · simp [hc₀]
        _ ≤ ∑ a ∈ E i'', ∑ b ∈ C 0,
              (if a + b = h + c₀ then (1 : ℤ) else 0) := by
            apply Finset.single_le_sum
              (f := fun a => ∑ b ∈ C 0,
                (if a + b = h + c₀ then (1 : ℤ) else 0))
            · intro a _
              apply Finset.sum_nonneg
              intro b _
              split <;> omega
            · exact hi''
    have hle2 : (U i 0).coeff (h + c₀) + (U i' 0).coeff (h + c₀)
        ≤ ∑ i'', (U i'' 0).coeff (h + c₀) := by
      calc (U i 0).coeff (h + c₀) + (U i' 0).coeff (h + c₀)
          = ∑ i'' ∈ ({i, i'} : Finset (ZMod s)),
              (U i'' 0).coeff (h + c₀) :=
            (Finset.sum_pair (f := fun i'' =>
              (U i'' 0).coeff (h + c₀)) hii').symm
        _ ≤ ∑ i'', (U i'' 0).coeff (h + c₀) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun i'' _ _ => coeff_mask_mul_nonneg83 _ _ _)
    have h1 := hge i hi
    have h2 := hge i' hi'
    omega
  -- Common complement `D = ⋃ E i`.
  refine ⟨Finset.univ.biUnion E, ?_, hEdisj, rfl, fun i =>
    Finset.subset_biUnion_of_mem E (Finset.mem_univ i)⟩
  intro j z
  -- Coefficient of `mask D * mask (C j)` at `z` is `1`.
  have hmaskD : mask83 (Finset.univ.biUnion E) = ∑ i, mask83 (E i) := by
    ext h
    rw [coeff_mask83, coeff_sum83]
    by_cases hmem : h ∈ Finset.univ.biUnion E
    · obtain ⟨i₀, _, hi₀⟩ := Finset.mem_biUnion.mp hmem
      rw [if_pos hmem, Finset.sum_eq_single i₀]
      · simp [coeff_mask83, hi₀]
      · intro i _ hi
        have hnot : h ∉ E i := by
          intro hmem_i
          exact (Finset.disjoint_left.mp (hEdisj i i₀ hi)) hmem_i hi₀
        simp [coeff_mask83, hnot]
      · simp
    · rw [if_neg hmem]
      symm
      apply Finset.sum_eq_zero
      intro i _
      have hnot : h ∉ E i := fun hmem_i =>
        hmem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hmem_i⟩)
      simp [coeff_mask83, hnot]
  have hcoeff1 : (mask83 (Finset.univ.biUnion E) * mask83 (C j)).coeff z
      = 1 := by
    rw [hmaskD, Finset.sum_mul]
    have h : ∑ i, mask83 (E i) * mask83 (C j) = allOnes83 := hsumU j
    rw [h, coeff_allOnes83]
  rw [coeff_mask_mul83] at hcoeff1
  -- Pair count `1` gives unique representation.
  set P : Finset (H × H) :=
    (Finset.univ.biUnion E ×ˢ C j).filter (fun p => p.1 + p.2 = z) with hP
  have hcardP : P.card = 1 := by
    have hsum : P.card = ∑ a ∈ Finset.univ.biUnion E, ∑ b ∈ C j,
        (if a + b = z then 1 else 0) := by
      rw [hP, Finset.card_filter, Finset.sum_product]
    rw [hsum]
    exact_mod_cast hcoeff1
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcardP
  have hpP : p ∈ P := by rw [hp]; simp
  rw [hP, Finset.mem_filter, Finset.mem_product] at hpP
  obtain ⟨⟨hp1, hp2⟩, hpz⟩ := hpP
  refine ⟨⟨⟨p.1, hp1⟩, ⟨p.2, hp2⟩⟩, hpz, ?_⟩
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ hab
  have hmem : (a, b) ∈ P := by
    rw [hP, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨ha, hb⟩, hab⟩
  rw [hp] at hmem
  simp only [Finset.mem_singleton] at hmem
  obtain ⟨rfl, rfl⟩ : a = p.1 ∧ b = p.2 := by
    have h1 := congrArg Prod.fst hmem
    have h2 := congrArg Prod.snd hmem
    exact ⟨h1, h2⟩
  rfl

/-- **Actual slice convolution identity** (R1, first step): if
`P ⊕ Q = C_s × H` uniquely, the residue slices
`E_i = {h | (i,h) ∈ P}`, `C_j = {h | (j,h) ∈ Q}` satisfy
`Σ_i E_i * C_{c-i} = J` in the integer group algebra of `H`, for
every `c`.  In particular every coefficient of `E_i * C_j` is `0/1`
(as used in the assembly). -/
theorem slice_tiling83 {s : ℕ} [NeZero s] {H : Type*} [AddCommGroup H]
    [DecidableEq H] [Fintype H] (P Q : Finset (ZMod s × H))
    (htile : TilesWith83 P Q) (c : ZMod s) :
    ∑ i, mask83 ((P.filter (fun p => p.1 = i)).image Prod.snd)
        * mask83 ((Q.filter (fun q => q.1 = c - i)).image Prod.snd)
      = allOnes83 := by
  classical
  ext z
  rw [coeff_sum83, coeff_allOnes83]
  have hmemE : ∀ (i : ZMod s) (a : H),
      a ∈ (P.filter (fun p => p.1 = i)).image Prod.snd ↔ (i, a) ∈ P := by
    intro i a
    constructor
    · intro hmem
      obtain ⟨p, hp, hpa⟩ := Finset.mem_image.mp hmem
      rw [Finset.mem_filter] at hp
      obtain ⟨hpP, hpi⟩ := hp
      have : p = (i, a) := Prod.ext hpi hpa
      rwa [this] at hpP
    · intro hmem
      exact Finset.mem_image.mpr
        ⟨(i, a), Finset.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩
  have hmemC : ∀ (j : ZMod s) (b : H),
      b ∈ (Q.filter (fun q => q.1 = j)).image Prod.snd ↔ (j, b) ∈ Q := by
    intro j b
    constructor
    · intro hmem
      obtain ⟨q, hq, hqb⟩ := Finset.mem_image.mp hmem
      rw [Finset.mem_filter] at hq
      obtain ⟨hqQ, hqj⟩ := hq
      have : q = (j, b) := Prod.ext hqj hqb
      rwa [this] at hqQ
    · intro hmem
      exact Finset.mem_image.mpr
        ⟨(j, b), Finset.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩
  -- Coefficient as a triple indicator sum.
  have hcoeff : ∀ i, (mask83 ((P.filter (fun p => p.1 = i)).image Prod.snd)
        * mask83 ((Q.filter (fun q => q.1 = c - i)).image Prod.snd)).coeff z
      = ∑ a, ∑ b, (if (i, a) ∈ P ∧ (c - i, b) ∈ Q ∧ a + b = z
          then (1 : ℤ) else 0) := by
    intro i
    rw [coeff_mask_mul83]
    have hsum1 := Finset.sum_ite_mem Finset.univ
      ((P.filter (fun p => p.1 = i)).image Prod.snd)
      (fun a => ∑ b ∈ (Q.filter (fun q => q.1 = c - i)).image Prod.snd,
        (if a + b = z then (1 : ℤ) else 0))
    simp only [Finset.univ_inter] at hsum1
    rw [← hsum1]
    apply Finset.sum_congr rfl
    intro a _
    have hsum2 := Finset.sum_ite_mem Finset.univ
      ((Q.filter (fun q => q.1 = c - i)).image Prod.snd)
      (fun b => (if a + b = z then (1 : ℤ) else 0))
    simp only [Finset.univ_inter] at hsum2
    rw [← hsum2]
    by_cases ha : (i, a) ∈ P
    · rw [if_pos ((hmemE i a).mpr ha)]
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : (c - i, b) ∈ Q
      · rw [if_pos ((hmemC (c - i) b).mpr hb)]
        by_cases hab : a + b = z <;> simp [hab, ha, hb]
      · rw [if_neg (fun hmem => hb ((hmemC (c - i) b).mp hmem))]
        simp [hb]
    · rw [if_neg (fun hmem => ha ((hmemE i a).mp hmem))]
      symm
      apply Finset.sum_eq_zero
      intro b _
      simp [ha]
  rw [Finset.sum_congr rfl (fun i _ => hcoeff i)]
  -- Reindex as a sum over pairs `(p, q)`.
  have hreindex : (∑ i, ∑ a, ∑ b,
        (if (i, a) ∈ P ∧ (c - i, b) ∈ Q ∧ a + b = z then (1 : ℤ) else 0))
      = ∑ p : ZMod s × H, ∑ q : ZMod s × H,
        (if p ∈ P ∧ q ∈ Q ∧ p + q = (c, z) then (1 : ℤ) else 0) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro a _
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (c - i)]
    · apply Finset.sum_congr rfl
      intro b _
      by_cases hcon : (i, a) ∈ P ∧ (c - i, b) ∈ Q ∧ a + b = z
      · have hcon' := hcon
        obtain ⟨h1, h2, h3⟩ := hcon
        have hsum : (i, a) + (c - i, b) = (c, z) := by
          apply Prod.ext
          · simp
          · simp [h3]
        rw [if_pos hcon', if_pos ⟨h1, h2, hsum⟩]
      · have hnot : ¬ ((i, a) ∈ P ∧ (c - i, b) ∈ Q
            ∧ (i, a) + (c - i, b) = (c, z)) := by
          rintro ⟨h1, h2, h3⟩
          apply hcon
          refine ⟨h1, h2, ?_⟩
          have := congrArg Prod.snd h3
          simpa using this
        rw [if_neg hcon, if_neg hnot]
    · intro j _ hj
      apply Finset.sum_eq_zero
      intro b _
      have hnot : ¬ ((i, a) ∈ P ∧ (j, b) ∈ Q
          ∧ (i, a) + (j, b) = (c, z)) := by
        rintro ⟨h1, h2, h3⟩
        apply hj
        have hfst := congrArg Prod.fst h3
        simp only [Prod.fst_add] at hfst
        have : j = c - i := by
          rw [eq_sub_iff_add_eq, add_comm]
          exact hfst
        exact this
      rw [if_neg hnot]
    · simp
  rw [hreindex]
  -- Unique representation gives exactly one contributing pair.
  obtain ⟨⟨⟨p₀, hp₀⟩, ⟨q₀, hq₀⟩⟩, hpq₀, huniq⟩ := htile (c, z)
  rw [Finset.sum_eq_single p₀]
  · rw [Finset.sum_eq_single q₀]
    · simp [hp₀, hq₀, hpq₀]
    · intro q _ hq
      have hnot : ¬ (p₀ ∈ P ∧ q ∈ Q ∧ p₀ + q = (c, z)) := by
        rintro ⟨h1, h2, h3⟩
        apply hq
        have heq := huniq ⟨⟨p₀, h1⟩, ⟨q, h2⟩⟩ h3
        have := congrArg (fun a : P × Q => a.2.val) heq
        simpa using this
      simp [hnot]
    · simp
  · intro p _ hp
    apply Finset.sum_eq_zero
    intro q _
    have hnot : ¬ (p ∈ P ∧ q ∈ Q ∧ p + q = (c, z)) := by
      rintro ⟨h1, h2, h3⟩
      apply hp
      have heq := huniq ⟨⟨p, h1⟩, ⟨q, h2⟩⟩ h3
      have := congrArg (fun a : P × Q => a.1.val) heq
      simpa using this
    simp [hnot]
  · simp

/-- **R1 for cyclic `H = C_N`**: reducedness discharged by
`reduced_cyclic83C2`; the rectangle identity and equal `C_j`
cardinalities remain the named residuals (R-a)/(R-b). -/
theorem terminal_common_complement_cyclic83C2 {s N : ℕ} [Fact s.Prime] [NeZero N]
    (hN : 0 < N) (h : ¬ s ∣ N)
    (E C : ZMod s → Finset (ZMod N)) (m : ℕ)
    (htile : ∀ c : ZMod s,
      ∑ i, mask83 (E i) * mask83 (C (c - i)) = allOnes83)
    (hrect : ∀ i i' j j' : ZMod s,
      mask83 (E i) * mask83 (C j) - mask83 (E i') * mask83 (C j)
        - mask83 (E i) * mask83 (C j')
        + mask83 (E i') * mask83 (C j') = 0)
    (hCcard : ∀ j, (C j).card = m) (hm : 0 < m) :
    ∃ D : Finset (ZMod N), (∀ j, TilesWith83 D (C j))
      ∧ (∀ i i', i ≠ i' → Disjoint (E i) (E i'))
      ∧ D = Finset.univ.biUnion E ∧ ∀ i, E i ⊆ D :=
  terminal_common_complement83C2 E C m htile hrect hCcard hm
    (fun y hy => reduced_cyclic83C2 hN h y hy)

/-- **Terminal digit theorem from an actual tiling** `P ⊕ Q = C_s × C_N`:
slice identity proved by `slice_tiling83`; conclusion is the genuine
common complement `D` to all `C_j` slices and disjointness of the
`E_i` slices (`P` a graph over `D`).  Remaining named inputs are
exactly the rectangle identity (R-a) and equal `C_j` cardinalities
(R-b); two-primary tiling→CM (R-c) is not used or claimed here. -/
theorem terminal_digit_cyclic83C2 {s N : ℕ} [Fact s.Prime] [NeZero N]
    (hN : 0 < N) (h : ¬ s ∣ N)
    (P Q : Finset (ZMod s × ZMod N)) (htilePQ : TilesWith83 P Q) (m : ℕ)
    (hrect : ∀ i i' j j' : ZMod s,
      mask83 ((P.filter (fun p => p.1 = i)).image Prod.snd)
          * mask83 ((Q.filter (fun q => q.1 = j)).image Prod.snd)
        - mask83 ((P.filter (fun p => p.1 = i')).image Prod.snd)
          * mask83 ((Q.filter (fun q => q.1 = j)).image Prod.snd)
        - mask83 ((P.filter (fun p => p.1 = i)).image Prod.snd)
          * mask83 ((Q.filter (fun q => q.1 = j')).image Prod.snd)
        + mask83 ((P.filter (fun p => p.1 = i')).image Prod.snd)
          * mask83 ((Q.filter (fun q => q.1 = j')).image Prod.snd) = 0)
    (hCcard : ∀ j, ((Q.filter (fun q => q.1 = j)).image Prod.snd).card = m)
    (hm : 0 < m) :
    ∃ D : Finset (ZMod N),
      (∀ j, TilesWith83 D ((Q.filter (fun q => q.1 = j)).image Prod.snd))
      ∧ (∀ i i', i ≠ i' → Disjoint
          ((P.filter (fun p => p.1 = i)).image Prod.snd)
          ((P.filter (fun p => p.1 = i')).image Prod.snd))
      ∧ D = Finset.univ.biUnion
          (fun i => (P.filter (fun p => p.1 = i)).image Prod.snd)
      ∧ ∀ i, (P.filter (fun p => p.1 = i)).image Prod.snd ⊆ D := by
  haveI : NeZero s := ⟨(Fact.out : s.Prime).pos.ne'⟩
  exact terminal_common_complement_cyclic83C2 hN h _ _ m
    (fun c => slice_tiling83 P Q htilePQ c) hrect hCcard hm

/-! ## Regression: concrete instance truly calling the assembly.
`s = 2`, `H = C_3`, `E_0 = univ`, `E_1 = ∅`, `C_j = {0}`:
`U_0j = J`, `U_1j = 0`, rectangle and slice tiling hold, common
complement `D = univ`. -/
example : ∃ D : Finset (ZMod 3),
    (∀ j : ZMod 2, TilesWith83 D ({0} : Finset (ZMod 3)))
    ∧ (∀ i i' : ZMod 2, i ≠ i' →
        Disjoint (if i = 0 then Finset.univ else (∅ : Finset (ZMod 3)))
          (if i' = 0 then Finset.univ else (∅ : Finset (ZMod 3))))
    ∧ D = Finset.univ.biUnion
        (fun i : ZMod 2 => if i = 0 then Finset.univ
          else (∅ : Finset (ZMod 3)))
    ∧ ∀ i : ZMod 2,
        (if i = 0 then Finset.univ else (∅ : Finset (ZMod 3))) ⊆ D := by
  apply terminal_common_complement_cyclic83C2 (s := 2) (N := 3)
    (by norm_num) (by norm_num)
    (fun i => if i = 0 then Finset.univ else ∅) (fun _ => {0}) 1
  · intro c
    ext z
    rw [coeff_sum83, coeff_allOnes83]
    have hterm : ∀ i : ZMod 2,
        (mask83 (if i = 0 then Finset.univ else (∅ : Finset (ZMod 3)))
          * mask83 ({0} : Finset (ZMod 3))).coeff z
        = if i = 0 then 1 else 0 := by
      intro i
      by_cases hi : i = 0
      · simp only [hi, if_true]
        rw [coeff_mask_mul83]
        simp only [Finset.sum_singleton, add_zero]
        simp
      · simp only [hi, if_false]
        rw [coeff_mask_mul83]
        simp
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    decide
  · intro i i' j j'
    have hU : ∀ i : ZMod 2,
        mask83 (if i = 0 then Finset.univ else (∅ : Finset (ZMod 3)))
          * mask83 ({0} : Finset (ZMod 3))
        = if i = 0 then allOnes83 else 0 := by
      intro i
      by_cases hi : i = 0
      · simp only [hi, if_true]
        ext z
        rw [coeff_mask_mul83, coeff_allOnes83]
        simp only [Finset.sum_singleton, add_zero]
        simp
      · simp only [hi, if_false]
        ext z
        rw [coeff_mask_mul83]
        simp
    rw [hU i, hU i']
    by_cases hi : i = 0 <;> by_cases hi' : i' = 0 <;> simp [hi, hi']
  · intro j
    simp
  · norm_num

#print axioms binary_rectangle_dichotomy83C2
#print axioms squarefree_dvd_of_dvd_sq83C2
#print axioms separable_X_pow_sub_one83C2
#print axioms reduced_cyclic83C2
#print axioms slice_tiling83
#print axioms terminal_common_complement83C2
#print axioms terminal_common_complement_cyclic83C2
#print axioms terminal_digit_cyclic83C2

end Paqbr83C2
