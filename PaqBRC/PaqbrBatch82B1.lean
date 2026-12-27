module
public import Mathlib
@[expose] public section
namespace Paqbr82B1

open Finset Polynomial

/-!
Batch82 B1: P2 two-primary FULL comparison.
`μ : ℕ → ℕ → ℕ` is a nonnegative integer weight; all moments sum only over
`x < Q`, `y < R` (values of `μ` outside the rectangle are irrelevant for the
moment / additive-table statements; the line decomposition additionally
assumes `μ` vanishes outside the rectangle).
-/

/-- Two-primary weighted moment over the rectangle `x < Q`, `y < R`. -/
def moment2 (μ : ℕ → ℕ → ℕ) (Q R : ℕ) (α β : ℂ) : ℂ :=
  ∑ x ∈ range Q, ∑ y ∈ range R, (μ x y : ℂ) * α ^ x * β ^ y

/-- Orthogonality of primitive-root characters, in `zpow` form. -/
lemma orth_sum {Q : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ Q) {a b : ℕ}
    (ha : a < Q) (hb : b < Q) :
    ∑ s ∈ range Q, ζ ^ ((s : ℤ) * ((a : ℤ) - b)) = if a = b then (Q : ℂ) else 0 := by
  by_cases hab : a = b
  · subst hab; simp
  · rw [ite_eq_right hab]
    have hQpos : 0 < Q := lt_of_le_of_lt (Nat.zero_le a) ha
    set w := ζ ^ ((a : ℤ) - b) with hw
    have hterm : ∀ s : ℕ, ζ ^ ((s : ℤ) * ((a : ℤ) - b)) = w ^ s := by
      intro s
      rw [hw, ← zpow_natCast, ← zpow_mul]
      congr 1
      ring
    simp only [hterm]
    have hwQ : w ^ Q = 1 := by
      rw [hw, ← zpow_natCast, ← zpow_mul, mul_comm ((a : ℤ) - b) (Q : ℤ), zpow_mul,
        zpow_natCast, hζ.pow_eq_one, one_zpow]
    have hw1 : w ≠ 1 := by
      intro h
      rw [hw] at h
      have hdvd : (Q : ℤ) ∣ (a : ℤ) - b := (hζ.zpow_eq_one_iff_dvd _).mp h
      obtain ⟨k, hk⟩ := hdvd
      have hne : (a : ℤ) - b ≠ 0 := by
        have : (a : ℤ) ≠ b := by exact_mod_cast hab
        exact sub_ne_zero.mpr this
      have hk0 : k ≠ 0 := by
        rintro rfl
        simp at hk
        exact hne hk
      have habs : |(a : ℤ) - b| < Q := by
        have ha' : (a : ℤ) < Q := by exact_mod_cast ha
        have hb' : (b : ℤ) < Q := by exact_mod_cast hb
        have ha0 : (0 : ℤ) ≤ a := by positivity
        have hb0 : (0 : ℤ) ≤ b := by positivity
        rw [abs_lt]
        constructor <;> omega
      have hge : (Q : ℤ) ≤ |(a : ℤ) - b| := by
        rw [hk, abs_mul]
        have h1 : (1 : ℤ) ≤ |k| := by have := abs_pos.mpr hk0; omega
        have h2 : |(Q : ℤ)| = Q := abs_of_nonneg (by positivity)
        rw [h2]
        have hQ' : (0 : ℤ) ≤ Q := by positivity
        calc (Q : ℤ) = Q * 1 := (mul_one _).symm
          _ ≤ Q * |k| := by exact mul_le_mul_of_nonneg_left h1 hQ'
      omega
    have hgeom := mul_geom_sum w Q
    rw [hwQ, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hw1)

/-- DFT extraction: if all frequency-`u'` transforms vanish, so does `F u0`. -/
lemma dft_extract {Q : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ Q) (hQ : 0 < Q)
    (F : ℕ → ℂ) (h : ∀ u' < Q, ∑ u ∈ range Q, ζ ^ (u' * u) * F u = 0)
    {u0 : ℕ} (hu0 : u0 < Q) : F u0 = 0 := by
  have hζne : ζ ≠ 0 := hζ.ne_zero hQ.ne'
  have hS : ∑ u' ∈ range Q, ζ ^ (-((u' : ℤ) * u0)) *
      (∑ u ∈ range Q, ζ ^ (u' * u) * F u) = 0 := by
    apply Finset.sum_eq_zero
    intro u' hu'
    rw [h u' (mem_range.mp hu'), mul_zero]
  have key : ∀ u' u : ℕ, ζ ^ (-((u' : ℤ) * u0)) * (ζ ^ (u' * u) * F u)
      = F u * ζ ^ ((u' : ℤ) * ((u : ℤ) - u0)) := by
    intro u' u
    rw [← zpow_natCast ζ (u' * u), ← mul_assoc, ← zpow_add₀ hζne, mul_comm]
    congr 1
    push_cast
    ring
  have hS2 : ∑ u ∈ range Q, F u * (∑ u' ∈ range Q, ζ ^ ((u' : ℤ) * ((u : ℤ) - u0))) = 0 := by
    have heq : (∑ u ∈ range Q, F u * ∑ u' ∈ range Q, ζ ^ ((u' : ℤ) * ((u : ℤ) - u0)))
        = ∑ u' ∈ range Q, ζ ^ (-((u' : ℤ) * u0)) * (∑ u ∈ range Q, ζ ^ (u' * u) * F u) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u' _
      apply Finset.sum_congr rfl
      intro u _
      exact (key u' u).symm
    rw [heq]
    exact hS
  have hS3 : F u0 * Q = 0 := by
    have heq : (∑ u ∈ range Q, F u * ∑ u' ∈ range Q, ζ ^ ((u' : ℤ) * ((u : ℤ) - u0)))
        = F u0 * Q := by
      rw [Finset.sum_eq_single u0]
      · rw [orth_sum hζ hu0 hu0, ite_eq_left rfl]
      · intro u hu huu
        rw [orth_sum hζ (mem_range.mp hu) hu0, ite_eq_right huu, mul_zero]
      · intro hcon
        exact absurd (mem_range.mpr hu0) hcon
    rw [← heq]
    exact hS2
  exact (mul_eq_zero.mp hS3).resolve_right (by exact_mod_cast hQ.ne')

/-- If all nontrivial Fourier coefficients of `n` vanish, `n` is constant
on `range q`. This is the anchored-contrast step: the `s = 0` coefficient
cancels in the difference. -/
lemma eq_of_mixed_zero {q : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ q) (hq : 0 < q)
    (n : ℕ → ℂ) (h : ∀ s, 1 ≤ s → s < q → ∑ i ∈ range q, n i * ζ ^ (s * i) = 0)
    {i i' : ℕ} (hi : i < q) (hi' : i' < q) : n i = n i' := by
  have hζne : ζ ≠ 0 := hζ.ne_zero hq.ne'
  have hS : ∑ s ∈ range q, (ζ ^ (-((s : ℤ) * i)) - ζ ^ (-((s : ℤ) * i'))) *
      (∑ k ∈ range q, n k * ζ ^ (s * k)) = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    rcases Nat.eq_zero_or_pos s with rfl | hspos
    · simp
    · rw [h s hspos (mem_range.mp hs), mul_zero]
  have key : ∀ s k : ℕ, (ζ ^ (-((s : ℤ) * i)) - ζ ^ (-((s : ℤ) * i'))) * (n k * ζ ^ (s * k))
      = n k * (ζ ^ ((s : ℤ) * ((k : ℤ) - i)) - ζ ^ ((s : ℤ) * ((k : ℤ) - i'))) := by
    intro s k
    rw [sub_mul, mul_sub]
    congr 1
    · rw [← zpow_natCast ζ (s * k), mul_comm (n k), ← mul_assoc, ← zpow_add₀ hζne, mul_comm]
      congr 1
      push_cast
      ring
    · rw [← zpow_natCast ζ (s * k), mul_comm (n k), ← mul_assoc, ← zpow_add₀ hζne, mul_comm]
      congr 1
      push_cast
      ring
  have hexp : (q : ℂ) * (n i - n i')
      = ∑ s ∈ range q, (ζ ^ (-((s : ℤ) * i)) - ζ ^ (-((s : ℤ) * i'))) *
          (∑ k ∈ range q, n k * ζ ^ (s * k)) := by
    calc (q : ℂ) * (n i - n i')
        = ∑ k ∈ range q, n k * ((if k = i then (q : ℂ) else 0)
            - (if k = i' then (q : ℂ) else 0)) := by
          have hterm : ∀ k : ℕ, n k * ((if k = i then (q : ℂ) else 0)
                - (if k = i' then (q : ℂ) else 0))
              = (if k = i then n k * q else 0) - (if k = i' then n k * q else 0) := by
            intro k
            split_ifs <;> simp
          rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_sub_distrib,
            Finset.sum_ite_eq', Finset.sum_ite_eq']
          simp [hi, hi']
          ring
      _ = ∑ k ∈ range q, ∑ s ∈ range q, n k *
            (ζ ^ ((s : ℤ) * ((k : ℤ) - i)) - ζ ^ ((s : ℤ) * ((k : ℤ) - i'))) := by
          apply Finset.sum_congr rfl
          intro k hk
          symm
          rw [← Finset.mul_sum, Finset.sum_sub_distrib,
            orth_sum hζ (mem_range.mp hk) hi, orth_sum hζ (mem_range.mp hk) hi']
      _ = ∑ s ∈ range q, (ζ ^ (-((s : ℤ) * i)) - ζ ^ (-((s : ℤ) * i'))) *
            (∑ k ∈ range q, n k * ζ ^ (s * k)) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro s _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          exact (key s k).symm
  rw [hS] at hexp
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have := (mul_eq_zero.mp hexp).resolve_left hq0
  exact sub_eq_zero.mp this

/-- Decompose a sum over `range (Q * q)` by penult residue and top digit. -/
lemma sum_range_mul_top {M : Type*} [AddCommMonoid M] (Q q : ℕ) (f : ℕ → M) :
    ∑ x ∈ range (Q * q), f x = ∑ u ∈ range Q, ∑ i ∈ range q, f (u + i * Q) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : Q * (q + 1) = Q * q + Q := by ring
    rw [h1, Finset.sum_range_add, ih]
    simp only [Finset.sum_range_succ]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    congr 1
    congr 1
    ring

lemma coprime_of_modEq_coprime {k u Q : ℕ} (h : k ≡ u [MOD Q]) (hu : u.Coprime Q)
    (hQ : 1 < Q) : k.Coprime Q := by
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hu hQ
  apply Nat.coprime_of_mul_modEq_one m
  have h1 : u * m ≡ 1 [MOD Q] := by
    rw [Nat.ModEq, hm, Nat.mod_eq_of_lt hQ]
  exact (h.mul_right m).trans h1

/-- Galois conjugation of a two-primary FULL moment: one primitive
cyclotomic zero implies every unit-conjugate moment vanishes, with the two
axes conjugated independently (CRT). -/
theorem moment2_conj {μ : ℕ → ℕ → ℕ} {Q R : ℕ} (hQ : 1 < Q) (hR : 1 < R)
    (hcop : Q.Coprime R) {α β : ℂ} (hα : IsPrimitiveRoot α Q)
    (hβ : IsPrimitiveRoot β R) (h0 : moment2 μ Q R α β = 0)
    {u v : ℕ} (hu : u.Coprime Q) (hv : v.Coprime R) :
    moment2 μ Q R (α ^ u) (β ^ v) = 0 := by
  -- Choose `s, t` with `R*s ≡ 1 [MOD Q]`, `Q*t ≡ 1 [MOD R]`, and set
  -- `η = α^s * β^t`, so `η^R = α`, `η^Q = β`, `η` primitive `Q*R`.
  obtain ⟨s, -, hs⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop.symm hQ
  obtain ⟨t, -, ht⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hR
  have hsmod : s * R ≡ 1 [MOD Q] := by
    rw [Nat.ModEq, mul_comm, hs, Nat.mod_eq_of_lt hQ]
  have htmod : t * Q ≡ 1 [MOD R] := by
    rw [Nat.ModEq, mul_comm, ht, Nat.mod_eq_of_lt hR]
  have hsQ : s.Coprime Q := Nat.coprime_of_mul_modEq_one R hsmod
  have htR : t.Coprime R := Nat.coprime_of_mul_modEq_one Q htmod
  set η := α ^ s * β ^ t with hηdef
  have hηR : η ^ R = α := by
    have hβ1 : β ^ (t * R) = 1 := by
      rw [mul_comm, pow_mul, hβ.pow_eq_one, one_pow]
    rw [hηdef, mul_pow, ← pow_mul, ← pow_mul, hβ1, mul_one,
      pow_eq_pow_of_modEq hsmod hα.pow_eq_one, pow_one]
  have hηQ : η ^ Q = β := by
    have hα1 : α ^ (s * Q) = 1 := by
      rw [mul_comm, pow_mul, hα.pow_eq_one, one_pow]
    rw [hηdef, mul_pow, ← pow_mul, ← pow_mul, hα1, one_mul,
      pow_eq_pow_of_modEq htmod hβ.pow_eq_one, pow_one]
  have hη : IsPrimitiveRoot η (Q * R) := by
    rw [IsPrimitiveRoot.iff_orderOf, hηdef]
    have h1 := (Commute.all (α ^ s) (β ^ t)).orderOf_mul_eq_mul_orderOf_of_coprime
      (by rw [← (hα.pow_of_coprime s hsQ).eq_orderOf, ← (hβ.pow_of_coprime t htR).eq_orderOf];
          exact hcop)
    rw [h1, ← (hα.pow_of_coprime s hsQ).eq_orderOf, ← (hβ.pow_of_coprime t htR).eq_orderOf]
  -- Moment polynomial over `ℚ`.
  set P : ℚ[X] := ∑ x ∈ range Q, ∑ y ∈ range R, monomial (x * R + y * Q) (μ x y : ℚ) with hP
  have heval : ∀ θ : ℂ, aeval θ P
      = ∑ x ∈ range Q, ∑ y ∈ range R, (μ x y : ℂ) * (θ ^ R) ^ x * (θ ^ Q) ^ y := by
    intro θ
    rw [hP, map_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [aeval_monomial]
    have hcast : algebraMap ℚ ℂ (μ x y : ℚ) = (μ x y : ℂ) := by simp
    rw [hcast, pow_add, pow_mul', pow_mul']
    ring
  have hPη : aeval η P = 0 := by
    rw [heval, hηR, hηQ]
    exact h0
  have hdvd : cyclotomic (Q * R) ℚ ∣ P := by
    rw [cyclotomic_eq_minpoly_rat hη (by positivity)]
    exact minpoly.dvd ℚ η hPη
  obtain ⟨S, hS⟩ := hdvd
  -- CRT multiplier `k ≡ u [MOD Q]`, `k ≡ v [MOD R]`.
  obtain ⟨k, hkQ, hkR⟩ := Nat.chineseRemainder hcop u v
  have hkcopQ : k.Coprime Q := coprime_of_modEq_coprime hkQ hu hQ
  have hkcopR : k.Coprime R := coprime_of_modEq_coprime hkR hv hR
  have hkcop : k.Coprime (Q * R) := hkcopQ.mul_right hkcopR
  have hroot : aeval (η ^ k) (cyclotomic (Q * R) ℚ) = 0 := by
    have hprimk : IsPrimitiveRoot (η ^ k) (Q * R) := hη.pow_of_coprime k hkcop
    have h1 := hprimk.isRoot_cyclotomic (R := ℂ) (by positivity)
    rw [IsRoot.def] at h1
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact h1
  have heq : moment2 μ Q R (α ^ u) (β ^ v) = aeval (η ^ k) P := by
    rw [heval]
    unfold moment2
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    have hαk : (η ^ k) ^ R = α ^ u := by
      rw [← pow_mul, mul_comm k R, pow_mul, hηR]
      exact pow_eq_pow_of_modEq hkQ hα.pow_eq_one
    have hβk : (η ^ k) ^ Q = β ^ v := by
      rw [← pow_mul, mul_comm k Q, pow_mul, hηQ]
      exact pow_eq_pow_of_modEq hkR hβ.pow_eq_one
    rw [hαk, hβk]
  rw [heq, hS, map_mul, hroot, zero_mul]

/-- Penult separation: a FULL moment zero implies, for every literal penult
`(u, v)` and every nontrivial top frequencies `s < q`, `t < r`, the inner
`q × r` top-table Fourier coefficient vanishes. -/
theorem penult_inner_eq_zero {μ : ℕ → ℕ → ℕ} {q r b c : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) (hb : 1 ≤ b) (hc : 1 ≤ c)
    {α β : ℂ} (hα : IsPrimitiveRoot α (q ^ b)) (hβ : IsPrimitiveRoot β (r ^ c))
    (h0 : moment2 μ (q ^ b) (r ^ c) α β = 0)
    {s t u v : ℕ} (hs1 : 1 ≤ s) (hsq : s < q) (ht1 : 1 ≤ t) (htr : t < r)
    (hu : u < q ^ (b - 1)) (hv : v < r ^ (c - 1)) :
    ∑ i ∈ range q, ∑ j ∈ range r,
      (μ (u + i * q ^ (b - 1)) (v + j * r ^ (c - 1)) : ℂ)
        * (α ^ q ^ (b - 1)) ^ (s * i) * (β ^ r ^ (c - 1)) ^ (t * j) = 0 := by
  set Q0 := q ^ (b - 1) with hQ0def
  set R0 := r ^ (c - 1) with hR0def
  have hqb : q ^ b = Q0 * q := by
    conv_lhs => rw [← Nat.sub_add_cancel hb]
    rw [pow_succ', hQ0def]
    ring
  have hrc : r ^ c = R0 * r := by
    conv_lhs => rw [← Nat.sub_add_cancel hc]
    rw [pow_succ', hR0def]
    ring
  have hQ0pos : 0 < Q0 := pow_pos hq.pos _
  have hR0pos : 0 < R0 := pow_pos hr.pos _
  have hαq : IsPrimitiveRoot (α ^ q) Q0 := by
    have h1 := hα.pow_of_dvd hq.pos.ne' (dvd_pow_self q (by omega))
    rwa [show q ^ b / q = Q0 by rw [hqb, Nat.mul_div_cancel _ hq.pos]] at h1
  have hβr : IsPrimitiveRoot (β ^ r) R0 := by
    have h1 := hβ.pow_of_dvd hr.pos.ne' (dvd_pow_self r (by omega))
    rwa [show r ^ c / r = R0 by rw [hrc, Nat.mul_div_cancel _ hr.pos]] at h1
  have hαne : α ≠ 0 := hα.ne_zero (pow_pos hq.pos b).ne'
  have hβne : β ≠ 0 := hβ.ne_zero (pow_pos hr.pos c).ne'
  -- The two-dimensional DFT of `G u v = α^(s u) β^(t v) * inner u v` vanishes.
  have hclaim : ∀ u' v' : ℕ, u' < Q0 → v' < R0 →
      ∑ u1 ∈ range Q0, ∑ v1 ∈ range R0, (α ^ q) ^ (u' * u1) * ((β ^ r) ^ (v' * v1) *
        (α ^ (s * u1) * β ^ (t * v1) *
          ∑ i ∈ range q, ∑ j ∈ range r,
            (μ (u1 + i * Q0) (v1 + j * R0) : ℂ)
              * (α ^ Q0) ^ (s * i) * (β ^ R0) ^ (t * j))) = 0 := by
    intro u' v' hu' hv'
    have hUq : (s + q * u').Coprime q := by
      apply coprime_of_modEq_coprime (Q := q) (u := s) _ _ hq.one_lt
      · show (s + q * u') % q = s % q
        rw [Nat.add_mul_mod_self_left]
      · exact ((hq.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hs1 hsq)).symm
    have hVr : (t + r * v').Coprime r := by
      apply coprime_of_modEq_coprime (Q := r) (u := t) _ _ hr.one_lt
      · show (t + r * v') % r = t % r
        rw [Nat.add_mul_mod_self_left]
      · exact ((hr.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt ht1 htr)).symm
    have hmom : moment2 μ (q ^ b) (r ^ c) (α ^ (s + q * u')) (β ^ (t + r * v')) = 0 :=
      moment2_conj (one_lt_pow₀ hq.one_lt (by omega)) (one_lt_pow₀ hr.one_lt (by omega))
        (((Nat.coprime_primes hq hr).mpr hqr).pow b c) hα hβ h0
        (hUq.pow_right b) (hVr.pow_right c)
    have hαterm : ∀ u1 i : ℕ, (α ^ (s + q * u')) ^ (u1 + i * Q0)
        = α ^ (s * u1) * (α ^ q) ^ (u' * u1) * (α ^ Q0) ^ (s * i) := by
      intro u1 i
      have hexp : (s + q * u') * (u1 + i * Q0)
          = s * u1 + q * (u' * u1) + (s * i) * Q0 + (q ^ b) * (u' * i) := by
        rw [hqb]; ring
      rw [← pow_mul, hexp, pow_add, pow_add, pow_add, pow_mul α q (u' * u1),
        pow_mul' α (s * i) Q0, pow_mul α (q ^ b) (u' * i), hα.pow_eq_one, one_pow, mul_one]
    have hβterm : ∀ v1 j : ℕ, (β ^ (t + r * v')) ^ (v1 + j * R0)
        = β ^ (t * v1) * (β ^ r) ^ (v' * v1) * (β ^ R0) ^ (t * j) := by
      intro v1 j
      have hexp : (t + r * v') * (v1 + j * R0)
          = t * v1 + r * (v' * v1) + (t * j) * R0 + (r ^ c) * (v' * j) := by
        rw [hrc]; ring
      rw [← pow_mul, hexp, pow_add, pow_add, pow_add, pow_mul β r (v' * v1),
        pow_mul' β (t * j) R0, pow_mul β (r ^ c) (v' * j), hβ.pow_eq_one, one_pow, mul_one]
    have hexp : (∑ u1 ∈ range Q0, ∑ v1 ∈ range R0, (α ^ q) ^ (u' * u1) * ((β ^ r) ^ (v' * v1) *
          (α ^ (s * u1) * β ^ (t * v1) *
            ∑ i ∈ range q, ∑ j ∈ range r,
              (μ (u1 + i * Q0) (v1 + j * R0) : ℂ)
                * (α ^ Q0) ^ (s * i) * (β ^ R0) ^ (t * j))))
        = moment2 μ (q ^ b) (r ^ c) (α ^ (s + q * u')) (β ^ (t + r * v')) := by
      unfold moment2
      rw [hqb, hrc, sum_range_mul_top]
      simp only [sum_range_mul_top, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u1 _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro v1 _
      apply Finset.sum_congr rfl
      intro j _
      rw [hαterm, hβterm]
      ring
    rw [hexp]
    exact hmom
  -- Extract the `(u, v)` coefficient by DFT in each axis.
  have hstep : ∀ u1 : ℕ, u1 < Q0 → ∀ v' : ℕ, v' < R0 →
      ∑ v1 ∈ range R0, (β ^ r) ^ (v' * v1) *
        (α ^ (s * u1) * β ^ (t * v1) *
          ∑ i ∈ range q, ∑ j ∈ range r,
            (μ (u1 + i * Q0) (v1 + j * R0) : ℂ)
              * (α ^ Q0) ^ (s * i) * (β ^ R0) ^ (t * j)) = 0 := by
    intro u1 hu1 v' hv'
    apply dft_extract hαq hQ0pos _ _ hu1
    intro u' hu'
    have h2 := hclaim u' v' hu' hv'
    simp only [Finset.mul_sum] at h2 ⊢
    exact h2
  have hG : α ^ (s * u) * β ^ (t * v) *
      (∑ i ∈ range q, ∑ j ∈ range r,
        (μ (u + i * Q0) (v + j * R0) : ℂ)
          * (α ^ Q0) ^ (s * i) * (β ^ R0) ^ (t * j)) = 0 := by
    have h1 := dft_extract hβr hR0pos
      (fun v1 => α ^ (s * u) * β ^ (t * v1) *
        ∑ i ∈ range q, ∑ j ∈ range r,
          (μ (u + i * Q0) (v1 + j * R0) : ℂ)
            * (α ^ Q0) ^ (s * i) * (β ^ R0) ^ (t * j))
      (fun v' hv' => hstep u hu v' hv') hv
    exact h1
  have h2 := (mul_eq_zero.mp hG).resolve_left
    (mul_ne_zero (pow_ne_zero _ hαne) (pow_ne_zero _ hβne))
  exact h2

/-- **Additive native top table.** From one FULL two-primary comparison
(`α` primitive `q^b`, `β` primitive `r^c`, moment zero), every literal
penult `(u, v)` table `m i j = μ (u + i*q^(b-1)) (v + j*r^(c-1))` has a
nonnegative integer decomposition `m i j = A i + B j`, normalized by
`A i0 = 0` for some `i0 < q`. No CM is assumed. -/
theorem full_table_additive82B1 {μ : ℕ → ℕ → ℕ} {q r b c : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) (hb : 1 ≤ b) (hc : 1 ≤ c)
    {α β : ℂ} (hα : IsPrimitiveRoot α (q ^ b)) (hβ : IsPrimitiveRoot β (r ^ c))
    (h0 : moment2 μ (q ^ b) (r ^ c) α β = 0)
    {u v : ℕ} (hu : u < q ^ (b - 1)) (hv : v < r ^ (c - 1)) :
    ∃ A B : ℕ → ℕ,
      (∀ i < q, ∀ j < r, μ (u + i * q ^ (b - 1)) (v + j * r ^ (c - 1)) = A i + B j)
      ∧ ∃ i0 < q, A i0 = 0 := by
  set Q0 := q ^ (b - 1) with hQ0def
  set R0 := r ^ (c - 1) with hR0def
  have hqb : q ^ b = Q0 * q := by
    conv_lhs => rw [← Nat.sub_add_cancel hb]
    rw [pow_succ', hQ0def]
    ring
  have hrc : r ^ c = R0 * r := by
    conv_lhs => rw [← Nat.sub_add_cancel hc]
    rw [pow_succ', hR0def]
    ring
  have hωq : IsPrimitiveRoot (α ^ Q0) q := by
    have h1 := hα.pow_of_dvd (pow_pos hq.pos _).ne' ⟨q, hqb⟩
    rwa [show q ^ b / Q0 = q by rw [hqb, Nat.mul_div_cancel_left _ (pow_pos hq.pos _)]] at h1
  have hωr : IsPrimitiveRoot (β ^ R0) r := by
    have h1 := hβ.pow_of_dvd (pow_pos hr.pos _).ne' ⟨r, hrc⟩
    rwa [show r ^ c / R0 = r by rw [hrc, Nat.mul_div_cancel_left _ (pow_pos hr.pos _)]] at h1
  -- Row sums against `ωr^t` are independent of the row `i`.
  have hstep1 : ∀ i i' : ℕ, i < q → i' < q → ∀ t : ℕ, 1 ≤ t → t < r →
      (∑ j ∈ range r, (μ (u + i * Q0) (v + j * R0) : ℂ) * (β ^ R0) ^ (t * j))
        = ∑ j ∈ range r, (μ (u + i' * Q0) (v + j * R0) : ℂ) * (β ^ R0) ^ (t * j) := by
    intro i i' hi hi' t ht1 htr
    apply eq_of_mixed_zero hωq hq.pos _ _ hi hi'
    intro s hs1 hsq
    have hinner := penult_inner_eq_zero hq hr hqr hb hc hα hβ h0 hs1 hsq ht1 htr hu hv
    rw [← hinner]
    apply Finset.sum_congr rfl
    intro i1 _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  -- Hence anchored rectangle contrasts vanish.
  have hrect : ∀ i : ℕ, i < q → ∀ j : ℕ, j < r →
      (μ (u + i * Q0) (v + j * R0) : ℤ) - μ (u + (q - 1) * Q0) (v + j * R0)
        = μ (u + i * Q0) (v + (r - 1) * R0) - μ (u + (q - 1) * Q0) (v + (r - 1) * R0) := by
    intro i hi j hj
    have hC : (μ (u + i * Q0) (v + j * R0) : ℂ) - μ (u + (q - 1) * Q0) (v + j * R0)
        = μ (u + i * Q0) (v + (r - 1) * R0) - μ (u + (q - 1) * Q0) (v + (r - 1) * R0) := by
      apply eq_of_mixed_zero hωr hr.pos
        (fun j1 => (μ (u + i * Q0) (v + j1 * R0) : ℂ)
          - μ (u + (q - 1) * Q0) (v + j1 * R0)) _ hj (by omega)
      intro t ht1 htr
      have h1 : ∀ j1 : ℕ, ((μ (u + i * Q0) (v + j1 * R0) : ℂ)
            - μ (u + (q - 1) * Q0) (v + j1 * R0)) * (β ^ R0) ^ (t * j1)
          = (μ (u + i * Q0) (v + j1 * R0) : ℂ) * (β ^ R0) ^ (t * j1)
            - (μ (u + (q - 1) * Q0) (v + j1 * R0) : ℂ) * (β ^ R0) ^ (t * j1) := by
        intro j1
        ring
      rw [Finset.sum_congr rfl (fun j1 _ => h1 j1), Finset.sum_sub_distrib,
        hstep1 i (q - 1) hi (by omega) t ht1 htr, sub_self]
    exact_mod_cast hC
  -- Normalize by a minimizing row `i0` for the anchored column.
  obtain ⟨i0, hi0mem, hmin⟩ := Finset.exists_min_image (range q)
    (fun i => μ (u + i * Q0) (v + (r - 1) * R0))
    ⟨0, mem_range.mpr hq.pos⟩
  have hi0 : i0 < q := mem_range.mp hi0mem
  refine ⟨fun i => μ (u + i * Q0) (v + (r - 1) * R0)
      - μ (u + i0 * Q0) (v + (r - 1) * R0),
    fun j => μ (u + i0 * Q0) (v + j * R0), ?_, i0, hi0, Nat.sub_self _⟩
  intro i hi j hj
  have h1 := hrect i hi j hj
  have h2 := hrect i0 hi0 j hj
  have h3 := hmin i (mem_range.mpr hi)
  show μ (u + i * Q0) (v + j * R0)
    = (μ (u + i * Q0) (v + (r - 1) * R0) - μ (u + i0 * Q0) (v + (r - 1) * R0))
      + μ (u + i0 * Q0) (v + j * R0)
  omega

/-- `full_table_additive82B1` in the literal frequency form: `ξq` primitive
`q^b`, `ξr` primitive `r^c`, frequencies `d, f : ℤ` of FULL order. -/
theorem full_table_additive82B1_zpow {μ : ℕ → ℕ → ℕ} {q r b c : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) (hb : 1 ≤ b) (hc : 1 ≤ c)
    {ξq ξr : ℂ} (_hξq : IsPrimitiveRoot ξq (q ^ b)) (_hξr : IsPrimitiveRoot ξr (r ^ c))
    {d f : ℤ} (hd : orderOf (ξq ^ d) = q ^ b) (hf : orderOf (ξr ^ f) = r ^ c)
    (h0 : ∑ x ∈ range (q ^ b), ∑ y ∈ range (r ^ c),
      (μ x y : ℂ) * ξq ^ (d * x) * ξr ^ (f * y) = 0)
    {u v : ℕ} (hu : u < q ^ (b - 1)) (hv : v < r ^ (c - 1)) :
    ∃ A B : ℕ → ℕ,
      (∀ i < q, ∀ j < r, μ (u + i * q ^ (b - 1)) (v + j * r ^ (c - 1)) = A i + B j)
      ∧ ∃ i0 < q, A i0 = 0 := by
  apply full_table_additive82B1 hq hr hqr hb hc
    (IsPrimitiveRoot.iff_orderOf.mpr hd) (IsPrimitiveRoot.iff_orderOf.mpr hf) _ hu hv
  unfold moment2
  rw [← h0]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [← zpow_natCast (ξq ^ d) x, ← zpow_natCast (ξr ^ f) y, ← zpow_mul, ← zpow_mul]


/-- **Fixed LOW compression.** Given the line-constancy data
`μQ (u + i*q^(b-1)) y = νQ u y` (constant along full qTOP lines) and
`μR x (v + j*r^(c-1)) = νR x v` (constant along full rTOP lines):

* same-qLOW comparison (`q ∣ δq` frequency difference, written `q * δq`):
  the `μQ` moment equals `q` times the compressed `νQ` moment on
  `C_{q^(b-1)} × C_{r^c}` (source frequency `δq`, i.e. `e = i + q * e'`);
* cross-rLOW comparison (`r ∤ δr`): the `μR` contribution is automatically
  zero by the full rTOP line DFT;
* and the two dual statements with `q, r` swapped. -/
theorem fixed_low_compression82B1 {q r b c : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hb : 1 ≤ b) (hc : 1 ≤ c)
    {α β : ℂ} (hα : IsPrimitiveRoot α (q ^ b)) (hβ : IsPrimitiveRoot β (r ^ c))
    {μQ μR νQ νR : ℕ → ℕ → ℕ}
    (hQline : ∀ u < q ^ (b - 1), ∀ i < q, ∀ y < r ^ c,
      μQ (u + i * q ^ (b - 1)) y = νQ u y)
    (hRline : ∀ v < r ^ (c - 1), ∀ j < r, ∀ x < q ^ b,
      μR x (v + j * r ^ (c - 1)) = νR x v) :
    (∀ δq δr : ℤ,
      (∑ x ∈ range (q ^ b), ∑ y ∈ range (r ^ c),
        (μQ x y : ℂ) * α ^ (((q : ℤ) * δq) * x) * β ^ (δr * y))
      = q * ∑ u ∈ range (q ^ (b - 1)), ∑ y ∈ range (r ^ c),
          (νQ u y : ℂ) * (α ^ q) ^ (δq * u) * β ^ (δr * y))
    ∧ (∀ δq δr : ℤ, ¬ (r : ℤ) ∣ δr →
      (∑ x ∈ range (q ^ b), ∑ y ∈ range (r ^ c),
        (μR x y : ℂ) * α ^ (δq * x) * β ^ (δr * y)) = 0)
    ∧ (∀ δq δr : ℤ,
      (∑ x ∈ range (q ^ b), ∑ y ∈ range (r ^ c),
        (μR x y : ℂ) * α ^ (δq * x) * β ^ (((r : ℤ) * δr) * y))
      = r * ∑ x ∈ range (q ^ b), ∑ v ∈ range (r ^ (c - 1)),
          (νR x v : ℂ) * α ^ (δq * x) * (β ^ r) ^ (δr * v))
    ∧ (∀ δq δr : ℤ, ¬ (q : ℤ) ∣ δq →
      (∑ x ∈ range (q ^ b), ∑ y ∈ range (r ^ c),
        (μQ x y : ℂ) * α ^ (δq * x) * β ^ (δr * y)) = 0) := by
  set Q0 := q ^ (b - 1) with hQ0def
  set R0 := r ^ (c - 1) with hR0def
  have hqb : q ^ b = Q0 * q := by
    conv_lhs => rw [← Nat.sub_add_cancel hb]
    rw [pow_succ', hQ0def]
    ring
  have hrc : r ^ c = R0 * r := by
    conv_lhs => rw [← Nat.sub_add_cancel hc]
    rw [pow_succ', hR0def]
    ring
  have hαne : α ≠ 0 := hα.ne_zero (pow_pos hq.pos b).ne'
  have hβne : β ≠ 0 := hβ.ne_zero (pow_pos hr.pos c).ne'
  have hωq : IsPrimitiveRoot (α ^ Q0) q := by
    have h1 := hα.pow_of_dvd (pow_pos hq.pos _).ne' ⟨q, hqb⟩
    rwa [show q ^ b / Q0 = q by rw [hqb, Nat.mul_div_cancel_left _ (pow_pos hq.pos _)]] at h1
  have hωr : IsPrimitiveRoot (β ^ R0) r := by
    have h1 := hβ.pow_of_dvd (pow_pos hr.pos _).ne' ⟨r, hrc⟩
    rwa [show r ^ c / R0 = r by rw [hrc, Nat.mul_div_cancel_left _ (pow_pos hr.pos _)]] at h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- q-compression of μQ
    intro δq δr
    have hαexp : ∀ u i : ℕ, α ^ (((q : ℤ) * δq) * ((u + i * Q0 : ℕ) : ℤ))
        = (α ^ q) ^ (δq * u) := by
      intro u i
      have hqbZ : ((q ^ b : ℕ) : ℤ) = (Q0 : ℤ) * q := by exact_mod_cast hqb
      have hexp : ((q : ℤ) * δq) * ((u + i * Q0 : ℕ) : ℤ)
          = (q : ℤ) * (δq * u) + ((q ^ b : ℕ) : ℤ) * (δq * i) := by
        rw [hqbZ]
        push_cast
        ring
      rw [hexp, zpow_add₀ hαne, zpow_mul α ((q ^ b : ℕ) : ℤ) (δq * i),
        zpow_natCast α (q ^ b), hα.pow_eq_one, one_zpow, mul_one,
        zpow_mul α (q : ℤ) (δq * u), zpow_natCast α q]
    rw [hqb, sum_range_mul_top, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.mul_sum, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y hy
    have hterm : ∀ i ∈ range q,
        (μQ (u + i * Q0) y : ℂ) * α ^ (((q : ℤ) * δq) * ((u + i * Q0 : ℕ) : ℤ))
            * β ^ (δr * y)
          = (νQ u y : ℂ) * (α ^ q) ^ (δq * u) * β ^ (δr * y) := by
      intro i hi
      rw [hQline u (mem_range.mp hu) i (mem_range.mp hi) y (mem_range.mp hy), hαexp]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · -- μR vanishes on cross-rLOW comparisons
    intro δq δr hδr
    have hβexp : ∀ v j : ℕ, β ^ (δr * ((v + j * R0 : ℕ) : ℤ))
        = β ^ (δr * v) * ((β ^ R0) ^ δr) ^ j := by
      intro v j
      have h1 : ((β ^ R0) ^ δr) ^ j = β ^ ((R0 : ℤ) * (δr * j)) := by
        rw [← zpow_natCast ((β ^ R0) ^ δr) j, ← zpow_mul, ← zpow_natCast β R0, ← zpow_mul]
      rw [h1, ← zpow_add₀ hβne]
      congr 1
      push_cast
      ring
    have hgeom : ∑ j ∈ range r, ((β ^ R0) ^ δr) ^ j = 0 := by
      have hw1 : (β ^ R0) ^ δr ≠ 1 := by
        rw [Ne, hωr.zpow_eq_one_iff_dvd]
        exact hδr
      have hwQ : ((β ^ R0) ^ δr) ^ r = 1 := by
        rw [← zpow_natCast ((β ^ R0) ^ δr) r, ← zpow_mul, mul_comm δr (r : ℤ),
          zpow_mul, zpow_natCast, hωr.pow_eq_one, one_zpow]
      have h2 := mul_geom_sum ((β ^ R0) ^ δr) r
      rw [hwQ, sub_self] at h2
      exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hw1)
    simp only [hrc, sum_range_mul_top]
    apply Finset.sum_eq_zero
    intro x hx
    apply Finset.sum_eq_zero
    intro v hv
    have hfactor : (∑ j ∈ range r, (μR x (v + j * R0) : ℂ) * α ^ (δq * x)
          * β ^ (δr * ((v + j * R0 : ℕ) : ℤ)))
        = ((νR x v : ℂ) * α ^ (δq * x) * β ^ (δr * v))
          * ∑ j ∈ range r, ((β ^ R0) ^ δr) ^ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hRline v (mem_range.mp hv) j (mem_range.mp hj) x (mem_range.mp hx), hβexp]
      ring
    rw [hfactor, hgeom, mul_zero]
  · -- r-compression of μR (dual)
    intro δq δr
    have hβexp : ∀ v j : ℕ, β ^ (((r : ℤ) * δr) * ((v + j * R0 : ℕ) : ℤ))
        = (β ^ r) ^ (δr * v) := by
      intro v j
      have hrcZ : ((r ^ c : ℕ) : ℤ) = (R0 : ℤ) * r := by exact_mod_cast hrc
      have hexp : ((r : ℤ) * δr) * ((v + j * R0 : ℕ) : ℤ)
          = (r : ℤ) * (δr * v) + ((r ^ c : ℕ) : ℤ) * (δr * j) := by
        rw [hrcZ]
        push_cast
        ring
      rw [hexp, zpow_add₀ hβne, zpow_mul β ((r ^ c : ℕ) : ℤ) (δr * j),
        zpow_natCast β (r ^ c), hβ.pow_eq_one, one_zpow, mul_one,
        zpow_mul β (r : ℤ) (δr * v), zpow_natCast β r]
    simp only [hrc, sum_range_mul_top]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    have hterm : ∀ j ∈ range r,
        (μR x (v + j * R0) : ℂ) * α ^ (δq * x)
            * β ^ (((r : ℤ) * δr) * ((v + j * R0 : ℕ) : ℤ))
          = (νR x v : ℂ) * α ^ (δq * x) * (β ^ r) ^ (δr * v) := by
      intro j hj
      rw [hRline v (mem_range.mp hv) j (mem_range.mp hj) x (mem_range.mp hx), hβexp]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · -- μQ vanishes on cross-qLOW comparisons (dual)
    intro δq δr hδq
    have hαexp : ∀ u i : ℕ, α ^ (δq * ((u + i * Q0 : ℕ) : ℤ))
        = α ^ (δq * u) * ((α ^ Q0) ^ δq) ^ i := by
      intro u i
      have h1 : ((α ^ Q0) ^ δq) ^ i = α ^ ((Q0 : ℤ) * (δq * i)) := by
        rw [← zpow_natCast ((α ^ Q0) ^ δq) i, ← zpow_mul, ← zpow_natCast α Q0, ← zpow_mul]
      rw [h1, ← zpow_add₀ hαne]
      congr 1
      push_cast
      ring
    have hgeom : ∑ i ∈ range q, ((α ^ Q0) ^ δq) ^ i = 0 := by
      have hw1 : (α ^ Q0) ^ δq ≠ 1 := by
        rw [Ne, hωq.zpow_eq_one_iff_dvd]
        exact hδq
      have hwQ : ((α ^ Q0) ^ δq) ^ q = 1 := by
        rw [← zpow_natCast ((α ^ Q0) ^ δq) q, ← zpow_mul, mul_comm δq (q : ℤ),
          zpow_mul, zpow_natCast, hωq.pow_eq_one, one_zpow]
      have h2 := mul_geom_sum ((α ^ Q0) ^ δq) q
      rw [hwQ, sub_self] at h2
      exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hw1)
    rw [hqb, sum_range_mul_top]
    apply Finset.sum_eq_zero
    intro u hu
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro y hy
    have hfactor : (∑ i ∈ range q, (μQ (u + i * Q0) y : ℂ)
          * α ^ (δq * ((u + i * Q0 : ℕ) : ℤ)) * β ^ (δr * y))
        = ((νQ u y : ℂ) * α ^ (δq * u) * β ^ (δr * y))
          * ∑ i ∈ range q, ((α ^ Q0) ^ δq) ^ i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hQline u (mem_range.mp hu) i (mem_range.mp hi) y (mem_range.mp hy), hαexp]
      ring
    rw [hfactor, hgeom, mul_zero]

/-- **Positive integer weighted Q/R line decomposition.** From one FULL
two-primary comparison, `μ = μQ + μR` pointwise, where `μQ` is a nonnegative
integer weighted union of full qTOP lines (constant weight `B u (y%R0) (y/R0)`
along the line over penult `u` at exact `y`, `R0 = r^(c-1)`) and `μR` is a
nonnegative integer weighted union of full rTOP lines (constant weight
`A (x%Q0) v (x/Q0)` along the line over penult `v` at exact `x`,
`Q0 = q^(b-1)`). `νQ u y` is the q-line weight at the actual base `(u, y)`,
`νR x v` the r-line weight at the actual base `(x, v)`; these are the
compressed weights consumed by `fixed_low_compression82B1`.
Support union: `μ x y ≠ 0 ↔ μQ x y ≠ 0 ∨ μR x y ≠ 0`. No CM is assumed.
Assumes `μ` vanishes outside the rectangle (needed for pointwise equality
everywhere). -/
theorem line_decomposition82B1 {μ : ℕ → ℕ → ℕ} {q r b c : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) (hb : 1 ≤ b) (hc : 1 ≤ c)
    {α β : ℂ} (hα : IsPrimitiveRoot α (q ^ b)) (hβ : IsPrimitiveRoot β (r ^ c))
    (h0 : moment2 μ (q ^ b) (r ^ c) α β = 0)
    (hsupp : ∀ x y, q ^ b ≤ x ∨ r ^ c ≤ y → μ x y = 0) :
    ∃ μQ μR νQ νR : ℕ → ℕ → ℕ, ∃ A B : ℕ → ℕ → ℕ → ℕ,
      (∀ x y, μ x y = μQ x y + μR x y)
      ∧ (∀ u < q ^ (b - 1), ∀ i < q, ∀ y < r ^ c, μQ (u + i * q ^ (b - 1)) y = νQ u y)
      ∧ (∀ v < r ^ (c - 1), ∀ j < r, ∀ x < q ^ b, μR x (v + j * r ^ (c - 1)) = νR x v)
      ∧ (∀ u < q ^ (b - 1), ∀ y < r ^ c, νQ u y = B u (y % r ^ (c - 1)) (y / r ^ (c - 1)))
      ∧ (∀ x < q ^ b, ∀ v < r ^ (c - 1), νR x v = A (x % q ^ (b - 1)) v (x / q ^ (b - 1)))
      ∧ (∀ u < q ^ (b - 1), ∀ i < q, ∀ y < r ^ c,
          μQ (u + i * q ^ (b - 1)) y = B u (y % r ^ (c - 1)) (y / r ^ (c - 1)))
      ∧ (∀ v < r ^ (c - 1), ∀ j < r, ∀ x < q ^ b,
          μR x (v + j * r ^ (c - 1)) = A (x % q ^ (b - 1)) v (x / q ^ (b - 1)))
      ∧ (∀ x y, μ x y ≠ 0 ↔ μQ x y ≠ 0 ∨ μR x y ≠ 0)
      ∧ (∀ u < q ^ (b - 1), ∀ v < r ^ (c - 1), ∃ i0 < q, A u v i0 = 0)
      ∧ (∀ x y, q ^ b ≤ x ∨ r ^ c ≤ y → μQ x y = 0 ∧ μR x y = 0)
      ∧ (∀ u y, q ^ (b - 1) ≤ u ∨ r ^ c ≤ y → νQ u y = 0)
      ∧ (∀ x v, q ^ b ≤ x ∨ r ^ (c - 1) ≤ v → νR x v = 0) := by
  set Q0 := q ^ (b - 1) with hQ0def
  set R0 := r ^ (c - 1) with hR0def
  have hqb : q ^ b = Q0 * q := by
    conv_lhs => rw [← Nat.sub_add_cancel hb]
    rw [pow_succ', hQ0def]
    ring
  have hrc : r ^ c = R0 * r := by
    conv_lhs => rw [← Nat.sub_add_cancel hc]
    rw [pow_succ', hR0def]
    ring
  have hQ0pos : 0 < Q0 := pow_pos hq.pos _
  have hR0pos : 0 < R0 := pow_pos hr.pos _
  have hAB : ∀ u v : ℕ, ∃ A B : ℕ → ℕ,
      (u < Q0 → v < R0 → ∀ i < q, ∀ j < r, μ (u + i * Q0) (v + j * R0) = A i + B j)
      ∧ ∃ i0 < q, A i0 = 0 := by
    intro u v
    by_cases hu : u < Q0
    · by_cases hv : v < R0
      · obtain ⟨A, B, h1, h2⟩ := full_table_additive82B1 hq hr hqr hb hc hα hβ h0 hu hv
        exact ⟨A, B, fun _ _ => h1, h2⟩
      · exact ⟨0, 0, fun _ h => absurd h hv, 0, hq.pos, rfl⟩
    · exact ⟨0, 0, fun h => absurd h hu, 0, hq.pos, rfl⟩
  choose A B hAB using hAB
  refine ⟨fun x y => if x < q ^ b ∧ y < r ^ c then B (x % Q0) (y % R0) (y / R0) else 0,
    fun x y => if x < q ^ b ∧ y < r ^ c then A (x % Q0) (y % R0) (x / Q0) else 0,
    fun u y => if u < Q0 ∧ y < r ^ c then B u (y % R0) (y / R0) else 0,
    fun x v => if x < q ^ b ∧ v < R0 then A (x % Q0) v (x / Q0) else 0,
    A, B, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- pointwise decomposition
    intro x y
    by_cases hx : x < q ^ b
    · by_cases hy : y < r ^ c
      · have hxmod : x % Q0 < Q0 := Nat.mod_lt _ hQ0pos
        have hymod : y % R0 < R0 := Nat.mod_lt _ hR0pos
        have hxdiv : x / Q0 < q := by
          rw [Nat.div_lt_iff_lt_mul hQ0pos, mul_comm]
          rwa [hqb] at hx
        have hydiv : y / R0 < r := by
          rw [Nat.div_lt_iff_lt_mul hR0pos, mul_comm]
          rwa [hrc] at hy
        have hxeq : x = x % Q0 + (x / Q0) * Q0 := by
          have h1 := Nat.mod_add_div x Q0
          rw [mul_comm] at h1
          exact h1.symm
        have hyeq : y = y % R0 + (y / R0) * R0 := by
          have h1 := Nat.mod_add_div y R0
          rw [mul_comm] at h1
          exact h1.symm
        have htab := (hAB (x % Q0) (y % R0)).1 hxmod hymod (x / Q0) hxdiv (y / R0) hydiv
        show μ x y = (if x < q ^ b ∧ y < r ^ c then B (x % Q0) (y % R0) (y / R0) else 0)
          + (if x < q ^ b ∧ y < r ^ c then A (x % Q0) (y % R0) (x / Q0) else 0)
        rw [ite_eq_left ⟨hx, hy⟩, ite_eq_left ⟨hx, hy⟩]
        conv_lhs => rw [hxeq, hyeq]
        rw [htab, add_comm]
      · show μ x y = (if x < q ^ b ∧ y < r ^ c then B (x % Q0) (y % R0) (y / R0) else 0)
          + (if x < q ^ b ∧ y < r ^ c then A (x % Q0) (y % R0) (x / Q0) else 0)
        rw [hsupp x y (Or.inr (le_of_not_gt hy)),
          ite_eq_right (fun h => hy h.2), ite_eq_right (fun h => hy h.2)]
    · show μ x y = (if x < q ^ b ∧ y < r ^ c then B (x % Q0) (y % R0) (y / R0) else 0)
        + (if x < q ^ b ∧ y < r ^ c then A (x % Q0) (y % R0) (x / Q0) else 0)
      rw [hsupp x y (Or.inl (le_of_not_gt hx)),
        ite_eq_right (fun h => hx h.1), ite_eq_right (fun h => hx h.1)]
  · -- μQ constant along qTOP lines
    intro u hu i hi y hy
    have hlt : u + i * Q0 < q ^ b := by
      calc u + i * Q0 < Q0 + i * Q0 := by omega
        _ = (i + 1) * Q0 := by ring
        _ ≤ q * Q0 := Nat.mul_le_mul_right Q0 (by omega)
        _ = q ^ b := by rw [hqb]; ring
    show (if u + i * Q0 < q ^ b ∧ y < r ^ c
        then B ((u + i * Q0) % Q0) (y % R0) (y / R0) else 0)
      = (if u < Q0 ∧ y < r ^ c then B u (y % R0) (y / R0) else 0)
    rw [ite_eq_left ⟨hlt, hy⟩, ite_eq_left ⟨hu, hy⟩, Nat.add_comm u (i * Q0),
      Nat.mul_add_mod_of_lt hu]
  · -- μR constant along rTOP lines
    intro v hv j hj x hx
    have hlt : v + j * R0 < r ^ c := by
      calc v + j * R0 < R0 + j * R0 := by omega
        _ = (j + 1) * R0 := by ring
        _ ≤ r * R0 := Nat.mul_le_mul_right R0 (by omega)
        _ = r ^ c := by rw [hrc]; ring
    show (if x < q ^ b ∧ v + j * R0 < r ^ c
        then A (x % Q0) ((v + j * R0) % R0) (x / Q0) else 0)
      = (if x < q ^ b ∧ v < R0 then A (x % Q0) v (x / Q0) else 0)
    rw [ite_eq_left ⟨hx, hlt⟩, ite_eq_left ⟨hx, hv⟩, Nat.add_comm v (j * R0),
      Nat.mul_add_mod_of_lt hv]
  · intro u hu y hy
    show (if u < Q0 ∧ y < r ^ c then B u (y % R0) (y / R0) else 0) = _
    rw [ite_eq_left ⟨hu, hy⟩]
  · intro x hx v hv
    show (if x < q ^ b ∧ v < R0 then A (x % Q0) v (x / Q0) else 0) = _
    rw [ite_eq_left ⟨hx, hv⟩]
  · intro u hu i hi y hy
    have hlt : u + i * Q0 < q ^ b := by
      calc u + i * Q0 < Q0 + i * Q0 := by omega
        _ = (i + 1) * Q0 := by ring
        _ ≤ q * Q0 := Nat.mul_le_mul_right Q0 (by omega)
        _ = q ^ b := by rw [hqb]; ring
    show (if u + i * Q0 < q ^ b ∧ y < r ^ c
        then B ((u + i * Q0) % Q0) (y % R0) (y / R0) else 0) = _
    rw [ite_eq_left ⟨hlt, hy⟩, Nat.add_comm u (i * Q0), Nat.mul_add_mod_of_lt hu]
  · intro v hv j hj x hx
    have hlt : v + j * R0 < r ^ c := by
      calc v + j * R0 < R0 + j * R0 := by omega
        _ = (j + 1) * R0 := by ring
        _ ≤ r * R0 := Nat.mul_le_mul_right R0 (by omega)
        _ = r ^ c := by rw [hrc]; ring
    show (if x < q ^ b ∧ v + j * R0 < r ^ c
        then A (x % Q0) ((v + j * R0) % R0) (x / Q0) else 0) = _
    rw [ite_eq_left ⟨hx, hlt⟩, Nat.add_comm v (j * R0), Nat.mul_add_mod_of_lt hv]
  · -- support union, from the pointwise decomposition proved above
    intro x y
    by_cases hx : x < q ^ b
    · by_cases hy : y < r ^ c
      · have hxmod : x % Q0 < Q0 := Nat.mod_lt _ hQ0pos
        have hymod : y % R0 < R0 := Nat.mod_lt _ hR0pos
        have hxdiv : x / Q0 < q := by
          rw [Nat.div_lt_iff_lt_mul hQ0pos, mul_comm]
          rwa [hqb] at hx
        have hydiv : y / R0 < r := by
          rw [Nat.div_lt_iff_lt_mul hR0pos, mul_comm]
          rwa [hrc] at hy
        have hxeq : x = x % Q0 + (x / Q0) * Q0 := by
          have h1 := Nat.mod_add_div x Q0
          rw [mul_comm] at h1
          exact h1.symm
        have hyeq : y = y % R0 + (y / R0) * R0 := by
          have h1 := Nat.mod_add_div y R0
          rw [mul_comm] at h1
          exact h1.symm
        have htab := (hAB (x % Q0) (y % R0)).1 hxmod hymod (x / Q0) hxdiv (y / R0) hydiv
        show μ x y ≠ 0 ↔ (if x < q ^ b ∧ y < r ^ c
            then B (x % Q0) (y % R0) (y / R0) else 0) ≠ 0
          ∨ (if x < q ^ b ∧ y < r ^ c then A (x % Q0) (y % R0) (x / Q0) else 0) ≠ 0
        rw [ite_eq_left ⟨hx, hy⟩, ite_eq_left ⟨hx, hy⟩]
        conv_lhs => rw [hxeq, hyeq, htab]
        omega
      · show μ x y ≠ 0 ↔ (if x < q ^ b ∧ y < r ^ c
            then B (x % Q0) (y % R0) (y / R0) else 0) ≠ 0
          ∨ (if x < q ^ b ∧ y < r ^ c then A (x % Q0) (y % R0) (x / Q0) else 0) ≠ 0
        rw [hsupp x y (Or.inr (le_of_not_gt hy)),
          ite_eq_right (fun h => hy h.2), ite_eq_right (fun h => hy h.2)]
        simp
    · show μ x y ≠ 0 ↔ (if x < q ^ b ∧ y < r ^ c
          then B (x % Q0) (y % R0) (y / R0) else 0) ≠ 0
        ∨ (if x < q ^ b ∧ y < r ^ c then A (x % Q0) (y % R0) (x / Q0) else 0) ≠ 0
      rw [hsupp x y (Or.inl (le_of_not_gt hx)),
        ite_eq_right (fun h => hx h.1), ite_eq_right (fun h => hx h.1)]
      simp
  · intro u hu v hv
    exact (hAB u v).2
  · intro x y h
    constructor
    · show (if x < q ^ b ∧ y < r ^ c then B (x % Q0) (y % R0) (y / R0) else 0) = 0
      apply ite_eq_right
      rcases h with h | h
      · exact fun h1 => absurd h1.1 (not_lt.mpr h)
      · exact fun h1 => absurd h1.2 (not_lt.mpr h)
    · show (if x < q ^ b ∧ y < r ^ c then A (x % Q0) (y % R0) (x / Q0) else 0) = 0
      apply ite_eq_right
      rcases h with h | h
      · exact fun h1 => absurd h1.1 (not_lt.mpr h)
      · exact fun h1 => absurd h1.2 (not_lt.mpr h)
  · intro u y h
    show (if u < Q0 ∧ y < r ^ c then B u (y % R0) (y / R0) else 0) = 0
    apply ite_eq_right
    rcases h with h | h
    · exact fun h1 => absurd h1.1 (not_lt.mpr h)
    · exact fun h1 => absurd h1.2 (not_lt.mpr h)
  · intro x v h
    show (if x < q ^ b ∧ v < R0 then A (x % Q0) v (x / Q0) else 0) = 0
    apply ite_eq_right
    rcases h with h | h
    · exact fun h1 => absurd h1.1 (not_lt.mpr h)
    · exact fun h1 => absurd h1.2 (not_lt.mpr h)

/-- Regression example: `q = 2, r = 3, b = c = 1`,
`μ x y = x + 2y` on the rectangle (additive table `A = (0,1)`, `B = (0,2,4)`
up to normalization), truly calling the additive table, the line
decomposition, and the fixed-LOW compression. -/
example (α β : ℂ) (hα : IsPrimitiveRoot α 2) (hβ : IsPrimitiveRoot β 3) :
    (∃ A B : ℕ → ℕ, (∀ i < 2, ∀ j < 3,
        (fun x y => if x < 2 ∧ y < 3 then x + 2 * y else 0) i j = A i + B j)
      ∧ ∃ i0 < 2, A i0 = 0)
    ∧ ∃ μQ μR : ℕ → ℕ → ℕ,
        (∀ x y, (fun x y => if x < 2 ∧ y < 3 then x + 2 * y else 0) x y
          = μQ x y + μR x y)
        ∧ (∑ x ∈ range (2 ^ 1), ∑ y ∈ range (3 ^ 1),
            (μR x y : ℂ) * α ^ ((0 : ℤ) * x) * β ^ ((1 : ℤ) * y)) = 0 := by
  set μ : ℕ → ℕ → ℕ := fun x y => if x < 2 ∧ y < 3 then x + 2 * y else 0 with hμdef
  have hα' : α = -1 := hα.eq_neg_one_of_two_right
  have hβsum : (1 : ℂ) + β + β ^ 2 = 0 := by
    have h1 := hβ.geom_sum_eq_zero (by norm_num)
    simp only [Finset.sum_range_succ] at h1
    linear_combination h1
  have hmom : moment2 μ (2 ^ 1) (3 ^ 1) α β = 0 := by
    unfold moment2
    norm_num [Finset.sum_range_succ, hα', hμdef]
    linear_combination -hβsum
  have hα1 : IsPrimitiveRoot α (2 ^ 1) := by simpa using hα
  have hβ1 : IsPrimitiveRoot β (3 ^ 1) := by simpa using hβ
  obtain ⟨A, B, htab, hnorm⟩ := full_table_additive82B1 (by norm_num) (by norm_num)
    (by norm_num) (le_refl 1) (le_refl 1) hα1 hβ1 hmom
    (u := 0) (v := 0) (by norm_num) (by norm_num)
  have hsupp : ∀ x y, 2 ^ 1 ≤ x ∨ 3 ^ 1 ≤ y → μ x y = 0 := by
    intro x y h
    show (if x < 2 ∧ y < 3 then x + 2 * y else 0) = 0
    apply ite_eq_right
    rcases h with h | h <;> omega
  obtain ⟨μQ, μR, νQ, νR, A', B', hdecomp, hQline, hRline, -⟩ :=
    line_decomposition82B1 (by norm_num) (by norm_num) (by norm_num)
      (le_refl 1) (le_refl 1) hα1 hβ1 hmom hsupp
  have hcomp := (fixed_low_compression82B1 (by norm_num) (by norm_num)
    (le_refl 1) (le_refl 1) hα1 hβ1 hQline hRline).2.1 0 1 (by norm_num)
  refine ⟨⟨A, B, ?_, hnorm⟩, μQ, μR, hdecomp, hcomp⟩
  intro i hi j hj
  have h1 := htab i hi j hj
  simpa using h1

#print axioms moment2_conj
#print axioms penult_inner_eq_zero
#print axioms full_table_additive82B1
#print axioms full_table_additive82B1_zpow
#print axioms fixed_low_compression82B1
#print axioms line_decomposition82B1


end Paqbr82B1
