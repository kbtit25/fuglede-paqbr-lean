module
public import Mathlib
@[expose] public section

/-!
Batch82 A1: P1 one-primary integer weighted pure-zero / prefix identities and
homogeneous subtree through any support point. Self-contained (Mathlib only).
-/

namespace Paqbr82A1

open Finset Polynomial

/-- Mass of the fibre of `x ↦ x % q^e` over `u`, for `x < q^b`, weighted by `μ`. -/
def prefixMass (q b e u : ℕ) (μ : ℕ → ℕ) : ℕ :=
  ∑ x ∈ Finset.range (q ^ b), if x % q ^ e = u then μ x else 0

/-- Weighted moment at frequency `d` for a root `ξ` (zpow convention). -/
noncomputable def momentZ (q b : ℕ) (μ : ℕ → ℕ) (ξ : ℂ) (d : ℤ) : ℂ :=
  ∑ x ∈ Finset.range (q ^ b), (μ x : ℂ) * ξ ^ (d * (x : ℤ))

/-- Digit decomposition: `x % q^e = x % q^(e-1) + digit_{e-1}(x) * q^(e-1)`. -/
theorem mod_pow_eq (q e x : ℕ) (hq : 0 < q) (he : 1 ≤ e) :
    x % q ^ e = x % q ^ (e - 1) + ((x / q ^ (e - 1)) % q) * q ^ (e - 1) := by
  obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hM : 0 < q ^ f := pow_pos hq f
  have h1 : x = x % q ^ f + ((x / q ^ f) % q) * q ^ f + q ^ (f + 1) * (x / q ^ f / q) := by
    have h2 := Nat.div_add_mod x (q ^ f)
    have h3 := Nat.div_add_mod (x / q ^ f) q
    rw [pow_succ]
    nlinarith [h2, h3]
  conv_lhs => rw [h1]
  rw [Nat.add_mul_mod_self_left]
  apply Nat.mod_eq_of_lt
  have ha : x % q ^ f < q ^ f := Nat.mod_lt _ hM
  have hb : (x / q ^ f) % q < q := Nat.mod_lt _ (hq)
  rw [pow_succ]
  nlinarith [ha, hb, hM, Nat.mul_lt_mul_of_pos_right hb hM]

/-- A single support point lower-bounds its prefix mass at every level. -/
theorem le_prefixMass (q b e : ℕ) (μ : ℕ → ℕ) {x : ℕ} (hx : x < q ^ b) :
    μ x ≤ prefixMass q b e (x % q ^ e) μ := by
  unfold prefixMass
  have h := Finset.single_le_sum (s := Finset.range (q ^ b))
    (f := fun y => if y % q ^ e = x % q ^ e then μ y else 0)
    (fun y _ => Nat.zero_le _) (Finset.mem_range.mpr hx)
  simpa using h

/-- Parent mass is the sum of the `q` child masses. -/
theorem prefixMass_parent_eq_sum_child (q b e u : ℕ) (μ : ℕ → ℕ)
    (hq : 0 < q) (he : 1 ≤ e) (hu : u < q ^ (e - 1)) :
    prefixMass q b (e - 1) u μ
      = ∑ i ∈ Finset.range q, prefixMass q b e (u + i * q ^ (e - 1)) μ := by
  unfold prefixMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x % q ^ (e - 1) = u
  · rw [ite_eq_left hx]
    symm
    calc (∑ i ∈ Finset.range q, if x % q ^ e = u + i * q ^ (e - 1) then μ x else 0)
        = (if x % q ^ e = u + ((x / q ^ (e - 1)) % q) * q ^ (e - 1) then μ x else 0) := by
          apply Finset.sum_eq_single
          · intro i _ hi
            rw [ite_eq_right]
            intro hcon
            apply hi
            have hdec := mod_pow_eq q e x hq he
            rw [hx] at hdec
            rw [hdec] at hcon
            have hM : 0 < q ^ (e - 1) := pow_pos hq _
            have := Nat.add_left_cancel hcon
            exact (Nat.mul_right_cancel hM this).symm
          · intro hnot
            exact absurd (Finset.mem_range.mpr (Nat.mod_lt _ hq)) hnot
      _ = μ x := by
          rw [ite_eq_left]
          rw [mod_pow_eq q e x hq he, hx]
  · rw [ite_eq_right hx]
    symm
    apply Finset.sum_eq_zero
    intro i _
    rw [ite_eq_right]
    intro hcon
    apply hx
    have hdvd : q ^ (e - 1) ∣ q ^ e := by
      apply pow_dvd_pow
      omega
    have h1 : x % q ^ (e - 1) = (u + i * q ^ (e - 1)) % q ^ (e - 1) := by
      rw [← hcon, Nat.mod_mod_of_dvd x hdvd]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu] at h1
    exact h1

/-- At the top level the prefix mass of `x < q^b` is exactly `μ x`. -/
theorem prefixMass_self (q b x : ℕ) (μ : ℕ → ℕ) (hx : x < q ^ b) :
    prefixMass q b b x μ = μ x := by
  unfold prefixMass
  rw [Finset.sum_eq_single x]
  · rw [ite_eq_left (Nat.mod_eq_of_lt hx)]
  · intro y hy hyx
    rw [ite_eq_right]
    intro hcon
    apply hyx
    have hy' : y < q ^ b := Finset.mem_range.mp hy
    rw [Nat.mod_eq_of_lt hy'] at hcon
    exact hcon
  · intro hnot
    exact absurd (Finset.mem_range.mpr hx) hnot

/-- Level `0` prefix mass is the total mass. -/
theorem prefixMass_zero (q b : ℕ) (μ : ℕ → ℕ) :
    prefixMass q b 0 0 μ = ∑ x ∈ Finset.range (q ^ b), μ x := by
  unfold prefixMass
  apply Finset.sum_congr rfl
  intro x _
  simp [Nat.mod_one]

/-- P1 pure zero: a vanishing weighted moment at a primitive `q^e`-th root
forces all `q` child masses over each lower prefix to be equal. -/
theorem childMass_eq_of_moment_zero82A1 (q b e : ℕ) (μ : ℕ → ℕ)
    (hq : q.Prime) (he1 : 1 ≤ e) (_heb : e ≤ b) (η : ℂ)
    (hη : IsPrimitiveRoot η (q ^ e))
    (hmom : ∑ x ∈ Finset.range (q ^ b), (μ x : ℂ) * η ^ x = 0)
    (u : ℕ) (hu : u < q ^ (e - 1)) (i j : ℕ) (hi : i < q) (hj : j < q) :
    prefixMass q b e (u + i * q ^ (e - 1)) μ
      = prefixMass q b e (u + j * q ^ (e - 1)) μ := by
  set M := q ^ (e - 1) with hMdef
  set N := q ^ e with hNdef
  have hqpos : 0 < q := hq.pos
  have hMpos : 0 < M := pow_pos hqpos _
  have hNpos : 0 < N := pow_pos hqpos _
  have hNM : N = q * M := by
    rw [hNdef, hMdef, ← pow_succ']
    congr 1
    omega
  -- Aggregate the moment by `x % N`.
  have hpow : ∀ x : ℕ, η ^ x = η ^ (x % N) := by
    intro x
    conv_lhs => rw [← Nat.div_add_mod x N]
    have hηN : η ^ N = 1 := hη.pow_eq_one
    rw [pow_add, pow_mul, hηN, one_pow, one_mul]
  have hsum : ∑ t ∈ Finset.range N, (prefixMass q b e t μ : ℂ) * η ^ t = 0 := by
    have step1 : ∀ t ∈ Finset.range N,
        (prefixMass q b e t μ : ℂ) * η ^ t
          = ∑ x ∈ Finset.range (q ^ b) with x % N = t, (μ x : ℂ) * η ^ (x % N) := by
      intro t _
      rw [Finset.sum_filter]
      unfold prefixMass
      rw [Nat.cast_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x % N = t
      · have hx' : x % q ^ e = t := hx
        simp [hx, hx']
      · have hx' : ¬ x % q ^ e = t := hx
        simp [hx, hx']
    rw [Finset.sum_congr rfl step1,
      Finset.sum_fiberwise_of_maps_to (s := Finset.range (q ^ b)) (t := Finset.range N)
        (g := fun x => x % N)
        (fun x _ => Finset.mem_range.mpr (Nat.mod_lt x hNpos))]
    rw [← hmom]
    apply Finset.sum_congr rfl
    intro x _
    rw [hpow x]
  -- The aggregated polynomial over ℚ vanishes at η, so cyclotomic divides it.
  set P : ℚ[X] := ∑ t ∈ Finset.range N, monomial t (prefixMass q b e t μ : ℚ) with hPdef
  have hPcoeff : ∀ s : ℕ, P.coeff s
      = if s ∈ Finset.range N then (prefixMass q b e s μ : ℚ) else 0 := by
    intro s
    rw [hPdef, finsetSum_coeff]
    simp [coeff_monomial, Finset.sum_ite_eq']
  have haeval : aeval η P = 0 := by
    have h1 : aeval η P
        = ∑ t ∈ Finset.range N, (prefixMass q b e t μ : ℂ) * η ^ t := by
      simp [hPdef, map_sum, aeval_monomial]
    rw [h1, hsum]
  letI : NeZero N := ⟨pow_ne_zero e hq.ne_zero⟩
  have hmin : cyclotomic N ℚ = minpoly ℚ η :=
    hη.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hNpos)
  obtain ⟨Q, hQ⟩ : cyclotomic N ℚ ∣ P := by
    rw [hmin]
    exact minpoly.dvd ℚ η haeval
  have hPhi : cyclotomic N ℚ = ∑ i ∈ Finset.range q, (X ^ M : ℚ[X]) ^ i := by
    have h := cyclotomic_prime_pow_eq_geom_sum (R := ℚ) (n := e - 1) hq
    rwa [show e - 1 + 1 = e by omega] at h
  -- Coefficient formula for `P = Φ * Q`.
  have hformula : ∀ s : ℕ, P.coeff s
      = ∑ i ∈ Finset.range q, if i * M ≤ s then Q.coeff (s - i * M) else 0 := by
    intro s
    rw [hQ, hPhi, Finset.sum_mul, finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro i _
    rw [← pow_mul, coeff_X_pow_mul']
    by_cases hle : M * i ≤ s <;> simp [Nat.mul_comm M i]
  -- Hence `Q` has no coefficients at or above `M`.
  have hQbound : ∀ n : ℕ, M ≤ n → Q.coeff n = 0 := by
    intro n hn
    by_contra hne
    -- top coefficient of Q
    have hQne : Q ≠ 0 := by
      rintro rfl
      simp at hne
    have htop : Q.coeff Q.natDegree ≠ 0 := by
      rw [coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hQne
    have hdeg : M ≤ Q.natDegree := by
      by_contra hlt
      push Not at hlt
      exact hne (coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt hn))
    set n₀ := Q.natDegree with hn₀
    have hsN : N ≤ n₀ + (q - 1) * M := by
      rw [hNM]
      have hq1 : 1 ≤ q := hqpos
      nlinarith [hdeg, hMpos, Nat.sub_add_cancel hq1]
    have hP0 : P.coeff (n₀ + (q - 1) * M) = 0 := by
      rw [hPcoeff]
      simp [Finset.mem_range, not_lt.mpr hsN]
    rw [hformula] at hP0
    rw [Finset.sum_eq_single (q - 1)] at hP0
    · rw [ite_eq_left (Nat.le_add_left _ _), Nat.add_sub_cancel] at hP0
      exact htop hP0
    · intro i hiq hi
      have hi' : i < q - 1 := by
        have := Finset.mem_range.mp hiq
        omega
      rw [ite_eq_left]
      · apply coeff_eq_zero_of_natDegree_lt
        have h1 : i * M + (q - 1 - i) * M = (q - 1) * M := by
          rw [← Nat.add_mul, Nat.add_sub_cancel' (le_of_lt hi')]
        have h2 : 0 < (q - 1 - i) * M :=
          Nat.mul_pos (by omega) hMpos
        omega
      · have h1 : i * M ≤ (q - 1) * M :=
          Nat.mul_le_mul_right M (le_of_lt hi')
        omega
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by have := hq.two_le; omega)) hnot
  -- Coefficient at `u + i*M` equals `Q.coeff u`, for every child digit `i`.
  have hchild : ∀ i : ℕ, i < q →
      P.coeff (u + i * M) = Q.coeff u := by
    intro i hiq
    rw [hformula, Finset.sum_eq_single i]
    · rw [ite_eq_left (Nat.le_add_left _ _), Nat.add_sub_cancel]
    · intro k hkq hk
      have hk' : k < q := Finset.mem_range.mp hkq
      by_cases hki : k < i
      · rw [ite_eq_left]
        · apply hQbound
          have h1 : k * M + (i - k) * M = i * M := by
            rw [← Nat.add_mul, Nat.add_sub_cancel' (le_of_lt hki)]
          have h2 : M ≤ (i - k) * M := Nat.le_mul_of_pos_left M (by omega)
          omega
        · have h1 : k * M ≤ i * M := Nat.mul_le_mul_right M (le_of_lt hki)
          omega
      · have hik : i < k := by omega
        rw [ite_eq_right]
        push Not
        have h1 : (i + 1) * M ≤ k * M := Nat.mul_le_mul_right M hik
        have h2 : (i + 1) * M = i * M + M := by ring
        omega
    · intro hnot
      exact absurd (Finset.mem_range.mpr hiq) hnot
  have hlt : ∀ i : ℕ, i < q → u + i * M ∈ Finset.range N := by
    intro i hiq
    rw [Finset.mem_range, hNM]
    have h1 : (i + 1) * M ≤ q * M := Nat.mul_le_mul_right M hiq
    have h2 : (i + 1) * M = i * M + M := by ring
    omega
  have e1 := hchild i hi
  have e2 := hchild j hj
  rw [hPcoeff, ite_eq_left (hlt i hi)] at e1
  rw [hPcoeff, ite_eq_left (hlt j hj)] at e2
  have hcast : (prefixMass q b e (u + i * M) μ : ℚ)
      = (prefixMass q b e (u + j * M) μ : ℚ) := by rw [e1, e2]
  exact_mod_cast hcast

/-- Pure zero at frequency `d` (with `ξ^d` of exact order `q^e`) forces the
same child-mass equalities. -/
theorem pureZero_child_eq82A1 (q b e : ℕ) (μ : ℕ → ℕ)
    (hq : q.Prime) (he1 : 1 ≤ e) (heb : e ≤ b) (ξ : ℂ) (d : ℤ)
    (_hξ : IsPrimitiveRoot ξ (q ^ b)) (hord : orderOf (ξ ^ d) = q ^ e)
    (hmom : momentZ q b μ ξ d = 0)
    (u : ℕ) (hu : u < q ^ (e - 1)) (i j : ℕ) (hi : i < q) (hj : j < q) :
    prefixMass q b e (u + i * q ^ (e - 1)) μ
      = prefixMass q b e (u + j * q ^ (e - 1)) μ := by
  apply childMass_eq_of_moment_zero82A1 q b e μ hq he1 heb (ξ ^ d)
    (IsPrimitiveRoot.iff_orderOf.mpr hord) _ u hu i j hi hj
  rw [← hmom]
  unfold momentZ
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  rw [← zpow_natCast, ← zpow_mul]

/-- Prefix mass vanishes above the range of residues. -/
theorem prefixMass_eq_zero_of_ge (q b e u : ℕ) (μ : ℕ → ℕ)
    (hq : 0 < q) (hu : q ^ e ≤ u) :
    prefixMass q b e u μ = 0 := by
  unfold prefixMass
  apply Finset.sum_eq_zero
  intro x _
  rw [ite_eq_right]
  intro hcon
  have hlt : x % q ^ e < q ^ e := Nat.mod_lt x (pow_pos hq e)
  omega

/-- Existence of an occupied child digit, following `b0` on its own path. -/
theorem exists_choiceDigit (q b : ℕ) (μ : ℕ → ℕ) (hq : 0 < q)
    (b0 : ℕ) (hb0 : b0 < q ^ b) (hμ0 : μ b0 ≠ 0) (e u : ℕ) (he : 1 ≤ e) :
    ∃ i : ℕ, i < q ∧ (u = b0 % q ^ (e - 1) → i = (b0 / q ^ (e - 1)) % q)
      ∧ (0 < prefixMass q b (e - 1) u μ
          → 0 < prefixMass q b e (u + i * q ^ (e - 1)) μ) := by
  by_cases hu0 : u = b0 % q ^ (e - 1)
  · refine ⟨(b0 / q ^ (e - 1)) % q, Nat.mod_lt _ hq, fun _ => rfl, fun _ => ?_⟩
    have hle := le_prefixMass q b e μ hb0
    rw [mod_pow_eq q e b0 hq he, ← hu0] at hle
    omega
  · by_cases hparent : 0 < prefixMass q b (e - 1) u μ
    · have hu : u < q ^ (e - 1) := by
        by_contra hge
        push Not at hge
        rw [prefixMass_eq_zero_of_ge q b (e - 1) u μ hq hge] at hparent
        exact lt_irrefl 0 hparent
      have hsum := prefixMass_parent_eq_sum_child q b e u μ hq he hu
      rw [hsum] at hparent
      obtain ⟨i, hiq, hi⟩ : ∃ i ∈ Finset.range q,
          prefixMass q b e (u + i * q ^ (e - 1)) μ ≠ 0 := by
        by_contra hcon
        push Not at hcon
        rw [Finset.sum_eq_zero hcon] at hparent
        exact lt_irrefl 0 hparent
      exact ⟨i, Finset.mem_range.mp hiq, fun h => absurd h hu0,
        fun _ => Nat.pos_of_ne_zero hi⟩
    · exact ⟨0, hq, fun h => absurd h hu0, fun h => absurd h hparent⟩

/-- Chosen occupied child digit at level `e` over prefix `u`
(following `b0` when `u` is `b0`'s prefix). -/
noncomputable def choiceDigit (q b : ℕ) (μ : ℕ → ℕ) (b0 e u : ℕ) : ℕ :=
  if h : ∃ i : ℕ, i < q ∧ (u = b0 % q ^ (e - 1) → i = (b0 / q ^ (e - 1)) % q)
      ∧ (0 < prefixMass q b (e - 1) u μ
          → 0 < prefixMass q b e (u + i * q ^ (e - 1)) μ)
  then Classical.choose h else 0

theorem choiceDigit_spec (q b : ℕ) (μ : ℕ → ℕ) (hq : 0 < q)
    (b0 : ℕ) (hb0 : b0 < q ^ b) (hμ0 : μ b0 ≠ 0) (e u : ℕ) (he : 1 ≤ e) :
    choiceDigit q b μ b0 e u < q
      ∧ (u = b0 % q ^ (e - 1) → choiceDigit q b μ b0 e u = (b0 / q ^ (e - 1)) % q)
      ∧ (0 < prefixMass q b (e - 1) u μ
          → 0 < prefixMass q b e (u + choiceDigit q b μ b0 e u * q ^ (e - 1)) μ) := by
  have h := exists_choiceDigit q b μ hq b0 hb0 hμ0 e u he
  unfold choiceDigit
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- Prefixes of the homogeneous subtree at each level: full `q`-branching at
marked levels `e ∈ T`, a single chosen child at unmarked levels. -/
noncomputable def subtreePrefixes (q b : ℕ) (μ : ℕ → ℕ) (T : Finset ℕ) (b0 : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | (e + 1) => (subtreePrefixes q b μ T b0 e).biUnion fun u =>
      if e + 1 ∈ T then (Finset.range q).image (fun i => u + i * q ^ e)
      else {u + choiceDigit q b μ b0 (e + 1) u * q ^ e}

theorem mem_subtreePrefixes_succ_iff (q b : ℕ) (μ : ℕ → ℕ) (T : Finset ℕ)
    (b0 : ℕ) (hq : 0 < q) (hb0 : b0 < q ^ b) (hμ0 : μ b0 ≠ 0) (e v : ℕ) :
    v ∈ subtreePrefixes q b μ T b0 (e + 1)
      ↔ ∃ u ∈ subtreePrefixes q b μ T b0 e, ∃ i : ℕ, i < q
          ∧ (e + 1 ∉ T → i = choiceDigit q b μ b0 (e + 1) u)
          ∧ v = u + i * q ^ e := by
  constructor
  · intro hv
    simp only [subtreePrefixes, Finset.mem_biUnion] at hv
    obtain ⟨u, hu, hv⟩ := hv
    by_cases hT : e + 1 ∈ T
    · rw [ite_eq_left hT, Finset.mem_image] at hv
      obtain ⟨i, hiq, hiv⟩ := hv
      exact ⟨u, hu, i, Finset.mem_range.mp hiq, fun h => absurd hT h, hiv.symm⟩
    · rw [ite_eq_right hT, Finset.mem_singleton] at hv
      exact ⟨u, hu, choiceDigit q b μ b0 (e + 1) u,
        (choiceDigit_spec q b μ hq b0 hb0 hμ0 (e + 1) u (by omega)).1,
        fun _ => rfl, hv⟩
  · rintro ⟨u, hu, i, hiq, hchoice, rfl⟩
    simp only [subtreePrefixes, Finset.mem_biUnion]
    refine ⟨u, hu, ?_⟩
    by_cases hT : e + 1 ∈ T
    · rw [ite_eq_left hT, Finset.mem_image]
      exact ⟨i, Finset.mem_range.mpr hiq, rfl⟩
    · rw [ite_eq_right hT, Finset.mem_singleton, hchoice hT]

theorem subtreePrefixes_mem_lt (q b : ℕ) (μ : ℕ → ℕ) (T : Finset ℕ)
    (b0 : ℕ) (hq : 0 < q) (hb0 : b0 < q ^ b) (hμ0 : μ b0 ≠ 0) :
    ∀ e : ℕ, ∀ v ∈ subtreePrefixes q b μ T b0 e, v < q ^ e := by
  intro e
  induction e with
  | zero =>
    intro v hv
    simp [subtreePrefixes] at hv
    simp [hv]
  | succ e ih =>
    intro v hv
    rw [mem_subtreePrefixes_succ_iff q b μ T b0 hq hb0 hμ0 e v] at hv
    obtain ⟨u, hu, i, hi, -, rfl⟩ := hv
    have hu' := ih u hu
    have h1 : (i + 1) * q ^ e ≤ q * q ^ e := Nat.mul_le_mul_right _ hi
    have h2 : (i + 1) * q ^ e = i * q ^ e + q ^ e := by ring
    rw [pow_succ']
    omega

theorem prefixMass_pos_of_mem_subtreePrefixes (q b : ℕ) (μ : ℕ → ℕ)
    (T : Finset ℕ) (b0 : ℕ) (hq : 0 < q) (hb0 : b0 < q ^ b) (hμ0 : μ b0 ≠ 0)
    (hTchild : ∀ e ∈ T, ∀ u < q ^ (e - 1), ∀ i j : ℕ, i < q → j < q →
      prefixMass q b e (u + i * q ^ (e - 1)) μ
        = prefixMass q b e (u + j * q ^ (e - 1)) μ) :
    ∀ e : ℕ, e ≤ b → ∀ v ∈ subtreePrefixes q b μ T b0 e,
      0 < prefixMass q b e v μ := by
  intro e
  induction e with
  | zero =>
    intro _ v hv
    simp [subtreePrefixes] at hv
    subst hv
    have hle := le_prefixMass q b 0 μ hb0
    simpa [Nat.mod_one] using lt_of_lt_of_le (Nat.pos_of_ne_zero hμ0) hle
  | succ e ih =>
    intro heb v hv
    rw [mem_subtreePrefixes_succ_iff q b μ T b0 hq hb0 hμ0 e v] at hv
    obtain ⟨u, hu, i, hi, hchoice, rfl⟩ := hv
    have hparent := ih (by omega) u hu
    have hu_lt := subtreePrefixes_mem_lt q b μ T b0 hq hb0 hμ0 e u hu
    by_cases hT : e + 1 ∈ T
    · by_contra hnot
      have hzero : prefixMass q b (e + 1) (u + i * q ^ e) μ = 0 :=
        Nat.eq_zero_of_not_pos hnot
      have hsum := prefixMass_parent_eq_sum_child q b (e + 1) u μ hq
        (by omega) (by simpa using hu_lt)
      simp only [Nat.add_sub_cancel] at hsum
      rw [hsum] at hparent
      have hsum0 : (∑ k ∈ Finset.range q,
          prefixMass q b (e + 1) (u + k * q ^ e) μ) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have heq := hTchild (e + 1) hT u (by simpa using hu_lt) k i
          (Finset.mem_range.mp hk) hi
        simp only [Nat.add_sub_cancel] at heq
        rw [heq, hzero]
      omega
    · rw [hchoice hT]
      simpa using (choiceDigit_spec q b μ hq b0 hb0 hμ0 (e + 1) u
        (by omega)).2.2 (by simpa using hparent)

theorem b0_mod_mem_subtreePrefixes (q b : ℕ) (μ : ℕ → ℕ) (T : Finset ℕ)
    (b0 : ℕ) (hq : 0 < q) (hb0 : b0 < q ^ b) (hμ0 : μ b0 ≠ 0) :
    ∀ e : ℕ, b0 % q ^ e ∈ subtreePrefixes q b μ T b0 e := by
  intro e
  induction e with
  | zero => simp [subtreePrefixes, Nat.mod_one]
  | succ e ih =>
    rw [mem_subtreePrefixes_succ_iff q b μ T b0 hq hb0 hμ0 e]
    refine ⟨b0 % q ^ e, ih, (b0 / q ^ e) % q, Nat.mod_lt _ hq, ?_, ?_⟩
    · intro _
      have hspec := (choiceDigit_spec q b μ hq b0 hb0 hμ0 (e + 1)
        (b0 % q ^ e) (by omega)).2.1
      simp only [Nat.add_sub_cancel] at hspec
      exact (hspec trivial).symm
    · have h := mod_pow_eq q (e + 1) b0 hq (by omega)
      simpa using h

theorem subtreePrefixes_mem_mod_of_mem (q b : ℕ) (μ : ℕ → ℕ) (T : Finset ℕ)
    (b0 : ℕ) (hq : 0 < q) (hb0 : b0 < q ^ b) (hμ0 : μ b0 ≠ 0) :
    ∀ k e : ℕ, e ≤ k → ∀ v ∈ subtreePrefixes q b μ T b0 k,
      v % q ^ e ∈ subtreePrefixes q b μ T b0 e := by
  intro k
  induction k with
  | zero =>
    intro e he v hv
    have he0 : e = 0 := by omega
    subst he0
    simp [subtreePrefixes] at hv ⊢
    simp [hv]
  | succ k ih =>
    intro e he v hv
    by_cases hek : e = k + 1
    · subst hek
      rwa [Nat.mod_eq_of_lt
        (subtreePrefixes_mem_lt q b μ T b0 hq hb0 hμ0 (k + 1) v hv)]
    · have hek' : e ≤ k := by omega
      rw [mem_subtreePrefixes_succ_iff q b μ T b0 hq hb0 hμ0 k v] at hv
      obtain ⟨u, hu, i, -, -, rfl⟩ := hv
      have hmod : (u + i * q ^ k) % q ^ e = u % q ^ e := by
        obtain ⟨c, hc⟩ := pow_dvd_pow q hek'
        rw [hc, show i * (q ^ e * c) = (i * c) * q ^ e by ring,
          Nat.add_mul_mod_self_right]
      rw [hmod]
      exact ih e hek' u hu

theorem exists_extension_subtreePrefixes (q b : ℕ) (μ : ℕ → ℕ) (T : Finset ℕ)
    (b0 : ℕ) (hq : 0 < q) (hb0 : b0 < q ^ b) (hμ0 : μ b0 ≠ 0) :
    ∀ d e : ℕ, e + d = b → ∀ v ∈ subtreePrefixes q b μ T b0 e,
      ∃ x ∈ subtreePrefixes q b μ T b0 b, x % q ^ e = v := by
  intro d
  induction d with
  | zero =>
    intro e hb v hv
    have heb : e = b := by omega
    refine ⟨v, ?_, Nat.mod_eq_of_lt
      (subtreePrefixes_mem_lt q b μ T b0 hq hb0 hμ0 e v hv)⟩
    rw [heb] at hv
    exact hv
  | succ d ih =>
    intro e hb v hv
    have hv_lt := subtreePrefixes_mem_lt q b μ T b0 hq hb0 hμ0 e v hv
    have hmod_step : ∀ x : ℕ, x % q ^ (e + 1) = v → x % q ^ e = v := by
      intro x hx
      have h1 : x % q ^ e = (x % q ^ (e + 1)) % q ^ e :=
        (Nat.mod_mod_of_dvd x (pow_dvd_pow q (by omega : e ≤ e + 1))).symm
      rw [h1, hx]
      exact Nat.mod_eq_of_lt hv_lt
    by_cases hT : e + 1 ∈ T
    · obtain ⟨x, hx, hxmod⟩ := ih (e + 1) (by omega) v (by
        rw [mem_subtreePrefixes_succ_iff q b μ T b0 hq hb0 hμ0 e v]
        exact ⟨v, hv, 0, hq, fun h => absurd hT h, by simp⟩)
      exact ⟨x, hx, hmod_step x hxmod⟩
    · set i := choiceDigit q b μ b0 (e + 1) v with hi_def
      have hi : i < q :=
        (choiceDigit_spec q b μ hq b0 hb0 hμ0 (e + 1) v (by omega)).1
      obtain ⟨x, hx, hxmod⟩ := ih (e + 1) (by omega) (v + i * q ^ e) (by
        rw [mem_subtreePrefixes_succ_iff q b μ T b0 hq hb0 hμ0 e]
        exact ⟨v, hv, i, hi, fun _ => rfl, rfl⟩)
      refine ⟨x, hx, ?_⟩
      have h1 : x % q ^ e = (x % q ^ (e + 1)) % q ^ e :=
        (Nat.mod_mod_of_dvd x (pow_dvd_pow q (by omega : e ≤ e + 1))).symm
      rw [h1, hxmod, Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt hv_lt

/-- P1 homogeneous subtree: through any support point `b0` there is a subset
`B'` of the support branching fully at marked levels `e ∈ T` and along a
single chosen child at unmarked levels. -/
theorem homogeneous_subtree82A1 (q b : ℕ) (μ : ℕ → ℕ) (hq : q.Prime)
    (T : Finset ℕ) (_hTsub : T ⊆ Finset.Icc 1 b)
    (hTchild : ∀ e ∈ T, ∀ u < q ^ (e - 1), ∀ i j : ℕ, i < q → j < q →
      prefixMass q b e (u + i * q ^ (e - 1)) μ
        = prefixMass q b e (u + j * q ^ (e - 1)) μ)
    (b0 : ℕ) (hb0 : b0 < q ^ b) (hμ0 : μ b0 ≠ 0) :
    ∃ B' : Finset ℕ, b0 ∈ B' ∧ (∀ x ∈ B', x < q ^ b ∧ μ x ≠ 0)
      ∧ ∀ e : ℕ, 1 ≤ e → e ≤ b → ∀ u < q ^ (e - 1),
          (∃ x ∈ B', x % q ^ (e - 1) = u)
          → (e ∈ T → ∀ i < q, ∃ x ∈ B', x % q ^ e = u + i * q ^ (e - 1))
            ∧ (e ∉ T → ∃! i : ℕ, i < q
                ∧ ∃ x ∈ B', x % q ^ e = u + i * q ^ (e - 1)) := by
  have hqpos : 0 < q := hq.pos
  refine ⟨subtreePrefixes q b μ T b0 b, ?_, ?_, ?_⟩
  · have h := b0_mod_mem_subtreePrefixes q b μ T b0 hqpos hb0 hμ0 b
    rwa [Nat.mod_eq_of_lt hb0] at h
  · intro x hx
    have hx_lt := subtreePrefixes_mem_lt q b μ T b0 hqpos hb0 hμ0 b x hx
    refine ⟨hx_lt, ?_⟩
    have hpos := prefixMass_pos_of_mem_subtreePrefixes q b μ T b0 hqpos hb0 hμ0
      hTchild b le_rfl x hx
    rw [prefixMass_self q b x μ hx_lt] at hpos
    omega
  · intro e he1 heb u hu hx0
    obtain ⟨x0, hx0mem, hx0mod⟩ := hx0
    obtain ⟨f, rfl⟩ : ∃ f : ℕ, e = f + 1 := ⟨e - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hu hx0mod
    have huS : u ∈ subtreePrefixes q b μ T b0 f := by
      have h := subtreePrefixes_mem_mod_of_mem q b μ T b0 hqpos hb0 hμ0
        b f (by omega) x0 hx0mem
      rwa [hx0mod] at h
    constructor
    · intro hT i hi
      have hv : u + i * q ^ f ∈ subtreePrefixes q b μ T b0 (f + 1) :=
        (mem_subtreePrefixes_succ_iff q b μ T b0 hqpos hb0 hμ0 f _).mpr
          ⟨u, huS, i, hi, fun h => absurd hT h, rfl⟩
      obtain ⟨x, hx, hxmod⟩ := exists_extension_subtreePrefixes q b μ T b0
        hqpos hb0 hμ0 (b - (f + 1)) (f + 1) (by omega) _ hv
      exact ⟨x, hx, by simpa using hxmod⟩
    · intro hTnot
      refine ⟨choiceDigit q b μ b0 (f + 1) u,
        ⟨(choiceDigit_spec q b μ hqpos b0 hb0 hμ0 (f + 1) u (by omega)).1,
          ?_⟩, ?_⟩
      · have hv : u + choiceDigit q b μ b0 (f + 1) u * q ^ f
            ∈ subtreePrefixes q b μ T b0 (f + 1) :=
          (mem_subtreePrefixes_succ_iff q b μ T b0 hqpos hb0 hμ0 f _).mpr
            ⟨u, huS, choiceDigit q b μ b0 (f + 1) u,
              (choiceDigit_spec q b μ hqpos b0 hb0 hμ0 (f + 1) u
                (by omega)).1, fun _ => rfl, rfl⟩
        obtain ⟨x, hx, hxmod⟩ := exists_extension_subtreePrefixes q b μ T b0
          hqpos hb0 hμ0 (b - (f + 1)) (f + 1) (by omega) _ hv
        exact ⟨x, hx, by simpa using hxmod⟩
      · intro i hi
        obtain ⟨-, x, hx, hxmod⟩ := hi
        simp only [Nat.add_sub_cancel] at hxmod
        have hxS : x % q ^ (f + 1) ∈ subtreePrefixes q b μ T b0 (f + 1) :=
          subtreePrefixes_mem_mod_of_mem q b μ T b0 hqpos hb0 hμ0
            b (f + 1) heb x hx
        rw [mem_subtreePrefixes_succ_iff q b μ T b0 hqpos hb0 hμ0 f] at hxS
        obtain ⟨u', hu', k, -, hkchoice, hxv⟩ := hxS
        have hu'_lt := subtreePrefixes_mem_lt q b μ T b0 hqpos hb0 hμ0 f u' hu'
        have hu'eq : u' = u := by
          have h1 : u' = (x % q ^ (f + 1)) % q ^ f := by
            rw [hxv, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu'_lt]
          have h2 : (x % q ^ (f + 1)) % q ^ f = u := by
            rw [hxmod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu]
          rw [h1, h2]
        have hk_eq : k = choiceDigit q b μ b0 (f + 1) u := by
          have h := hkchoice hTnot
          rwa [hu'eq] at h
        have h3 : u + i * q ^ f = u + k * q ^ f := by
          rw [← hxmod, hxv, hu'eq]
        have hik : i = k :=
          Nat.mul_right_cancel (pow_pos hqpos f) (Nat.add_left_cancel h3)
        rw [hik, hk_eq]

/-- Regression example: `q = 2`, `b = 2`, `μ ≡ 1`, `T = {2}`, truly calling
the three main theorems. -/
theorem regression82A1 :
    prefixMass 2 2 2 (0 + 0 * 2 ^ (2 - 1)) (fun _ => 1)
        = prefixMass 2 2 2 (0 + 1 * 2 ^ (2 - 1)) (fun _ => 1)
      ∧ prefixMass 2 2 2 (1 + 0 * 2 ^ (2 - 1)) (fun _ => 1)
        = prefixMass 2 2 2 (1 + 1 * 2 ^ (2 - 1)) (fun _ => 1)
      ∧ ∃ B' : Finset ℕ, 0 ∈ B' ∧ (∀ x ∈ B', x < 2 ^ 2 ∧ (fun _ => 1) x ≠ 0)
          ∧ (∀ i < 2, ∃ x ∈ B', x % 2 ^ 2 = 0 + i * 2 ^ (2 - 1))
          ∧ (∃! i : ℕ, i < 2 ∧ ∃ x ∈ B', x % 2 ^ 1 = 0 + i * 2 ^ (1 - 1)) := by
  have hmom : ∑ x ∈ Finset.range (2 ^ 2), (((fun _ => 1) x : ℕ) : ℂ)
      * Complex.I ^ x = 0 := by
    norm_num [Finset.sum_range_succ, pow_succ, Complex.I_mul_I]
  have hη : IsPrimitiveRoot Complex.I (2 ^ 2) := by
    norm_num
    exact Complex.isPrimitiveRoot_I
  have hchild : ∀ u < 2 ^ (2 - 1), ∀ i j : ℕ, i < 2 → j < 2 →
      prefixMass 2 2 2 (u + i * 2 ^ (2 - 1)) (fun _ => 1)
        = prefixMass 2 2 2 (u + j * 2 ^ (2 - 1)) (fun _ => 1) :=
    fun u hu i j hi hj => childMass_eq_of_moment_zero82A1 2 2 2 (fun _ => 1)
      Nat.prime_two (by norm_num) le_rfl Complex.I hη hmom u hu i j hi hj
  refine ⟨hchild 0 (by norm_num) 0 1 (by norm_num) (by norm_num), ?_, ?_⟩
  · apply pureZero_child_eq82A1 2 2 2 (fun _ => 1) Nat.prime_two (by norm_num) le_rfl
      Complex.I 1 hη _ _ 1 (by norm_num) 0 1 (by norm_num) (by norm_num)
    · have h := IsPrimitiveRoot.iff_orderOf.mp Complex.isPrimitiveRoot_I
      simpa using h
    · unfold momentZ
      norm_num [Finset.sum_range_succ, pow_succ, Complex.I_mul_I]
  · obtain ⟨B', hB0, hBsupp, hBbranch⟩ := homogeneous_subtree82A1 2 2
      (fun _ => 1) Nat.prime_two {2}
      (by intro e he; simp at he ⊢; omega)
      (by
        intro e he u hu i j hi hj
        simp at he
        subst he
        exact hchild u hu i j hi hj)
      0 (by norm_num) (by norm_num)
    refine ⟨B', hB0, hBsupp, ?_, ?_⟩
    · intro i hi
      exact (hBbranch 2 (by norm_num) le_rfl 0 (by norm_num)
        ⟨0, hB0, by norm_num⟩).1 (by simp) i hi
    · exact (hBbranch 1 le_rfl (by norm_num) 0 (by norm_num)
        ⟨0, hB0, by norm_num⟩).2 (by simp)

#print axioms childMass_eq_of_moment_zero82A1
#print axioms pureZero_child_eq82A1
#print axioms homogeneous_subtree82A1
#print axioms regression82A1

end Paqbr82A1
