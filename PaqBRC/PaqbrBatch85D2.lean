module

public import Mathlib
public import PaqBRC.PaqbrBatch84C1

@[expose] public section

/-!
# Batch85 D2: two-primary spectral⇒tile, mixed-level additive table

Dispatch: batch85 D (Song–Wang endpoint advance).  Batch84C1
proved the literal (1.1) difference zeros, pure-level child-count
equidistribution and `q ∣ |X|`, the P2 rank bound, and tiling
cardinal arithmetic, with `hSongWang` (the full two-primary
arbitrary-exponent spectral⇒tile statement) as the exact
residual.  This file proves the next load-bearing Song–Wang /
paper §2+§5 step on top of that, unconditionally:

* **Unit (Galois) invariance of two-axis count zeros**: a count
  mask vanishing at `(ζ^e, η^f)`, `ζ` primitive `q^s`-th,
  `η` primitive `r^t`-th root, distinct primes `q r` (either
  may be `2`), also vanishes at `(ζ^(a e), η^(b f))` for every
  `a` prime to `q` and `b` prime to `r`
  (`sum_cnt_pow_mul_eq_zero85D2`).  Proof: the count polynomial
  over `ℚ` in a primitive `q^s r^t`-th root is divisible by the
  cyclotomic polynomial; CRT chooses the simultaneous Galois
  exponent.  In particular Fourier zeros of a set are invariant
  under independent unit scaling of the two frequency axes
  (`fourier2_unit_mul_eq_zero85D2`).
* **Mixed-level additive table** (paper §5 step 3, §2 relative
  primitive separation): if the count mask vanishes at a mixed
  level `(s,t)`, `s,t ≥ 1` (frequency exponents prime to the
  respective primes), then for every lower-prefix pair
  `(g,h)`, `g < q^(s-1)`, `h < r^(t-1)`, the `q × r` child
  table is additive: every rectangle contrast vanishes
  (`cnt_rectangle_eq_of_mixed_zero85D2`).  Proof: unit invariance
  at the cosets `a + qα`, `b + rβ` plus discrete Fourier
  extraction over `α, β` isolates each `(g,h)` table at all
  primitive child phases; a polynomial vanishing at all
  primitive `q`-th (resp. `r`-th) roots has constant
  coefficients, giving additivity.  Applied to a literal
  `SpectralPair2`, a mixed spectral difference forces the
  additive table on the point shore
  (`rectangle_eq_of_spectralPair2_mixedDiff85D2`).
* **Empty-row consumption** (paper §5 step 5): an additive table
  with one empty row has constant columns
  (`col_const_of_rectangle_of_empty_row85D2`).

Residual (exact, NOT assumed): the full Song–Wang endpoint
`hSongWang` of Batch84C1 remains open; remaining obligations
include Malikiosis minimal-counterexample structure, Lemmas
2.2–2.5, 3.1–3.2, §4 Lam–Leung cycle decomposition/periodicity,
§5.1 proportion denominator derivation, and final assembly of
equidistribution + additive tables + rank + proportions into an
actual complement.  No unconditional two-primary endpoint is
claimed and no supply Prop is introduced.
-/

namespace Paqbr85D2

open Finset Polynomial


theorem pow_eq_pow_of_modEq85D2 {z : ℂ} {n x y : ℕ}
    (hz : z ^ n = 1) (h : x ≡ y [MOD n]) : z ^ x = z ^ y := by
  have hred : ∀ m : ℕ, z ^ m = z ^ (m % n) := by
    intro m
    conv_lhs => rw [← Nat.div_add_mod m n]
    rw [pow_add, pow_mul, hz, one_pow, one_mul]
  rw [hred x, hred y, h]

/-- **Unit invariance of two-axis count zeros** (Galois step):
if `∑_{i<q^s, j<r^t} cnt i j ζ^(e i) η^(f j) = 0` with `ζ, η`
primitive `q^s`-th / `r^t`-th roots and distinct primes `q, r`
(either may be `2`), then the same sum with `e, f` scaled by
units `a` (prime to `q`) and `b` (prime to `r`) also vanishes. -/
theorem sum_cnt_pow_mul_eq_zero85D2 {q r s t : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {ζ η : ℂ} (hζ : IsPrimitiveRoot ζ (q ^ s))
    (hη : IsPrimitiveRoot η (r ^ t))
    (cnt : ℕ → ℕ → ℕ) (e f a b : ℕ)
    (ha : Nat.Coprime a q) (hb : Nat.Coprime b r)
    (hsum : ∑ i ∈ Finset.range (q ^ s), ∑ j ∈ Finset.range (r ^ t),
        (cnt i j : ℂ) * ζ ^ (e * i) * η ^ (f * j) = 0) :
    ∑ i ∈ Finset.range (q ^ s), ∑ j ∈ Finset.range (r ^ t),
        (cnt i j : ℂ) * ζ ^ (a * e * i) * η ^ (b * f * j) = 0 := by
  classical
  set M := q ^ s with hMdef
  set N := r ^ t with hNdef
  have hMpos : 0 < M := pow_pos hq.pos s
  have hNpos : 0 < N := pow_pos hr.pos t
  have hcopMN : Nat.Coprime M N :=
    ((Nat.coprime_primes hq hr).mpr hqr).pow s t
  -- A primitive `M * N`-th root `w`; `ζ, η` are unit powers of
  -- `w ^ N, w ^ M`.
  set w : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((M * N : ℕ) : ℂ)) with hwdef
  have hw : IsPrimitiveRoot w (M * N) := by
    rw [hwdef]
    exact Complex.isPrimitiveRoot_exp _ (by exact_mod_cast (Nat.mul_pos hMpos hNpos).ne')
  have hwN : IsPrimitiveRoot (w ^ N) M :=
    IsPrimitiveRoot.pow (Nat.mul_pos hMpos hNpos) hw (mul_comm M N)
  have hwM : IsPrimitiveRoot (w ^ M) N :=
    IsPrimitiveRoot.pow (Nat.mul_pos hMpos hNpos) hw rfl
  haveI : NeZero M := ⟨hMpos.ne'⟩
  haveI : NeZero N := ⟨hNpos.ne'⟩
  obtain ⟨u0, hu0lt, hu0eq⟩ := hwN.eq_pow_of_pow_eq_one hζ.pow_eq_one
  obtain ⟨v0, hv0lt, hv0eq⟩ := hwM.eq_pow_of_pow_eq_one hη.pow_eq_one
  -- Count polynomial over `ℚ`.
  set P : ℚ[X] := ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N,
    monomial (N * u0 * e * i + M * v0 * f * j) (cnt i j : ℚ) with hPdef
  have hterm : ∀ (z : ℂ) (i j : ℕ),
      (cnt i j : ℂ) * z ^ (N * u0 * e * i + M * v0 * f * j)
        = (cnt i j : ℂ) * ((z ^ N) ^ u0) ^ (e * i)
          * ((z ^ M) ^ v0) ^ (f * j) := by
    intro z i j
    rw [pow_add, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    ring_nf
  have haeval : aeval w P = 0 := by
    have h1 : aeval w P
        = ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N,
            (cnt i j : ℂ) * w ^ (N * u0 * e * i + M * v0 * f * j) := by
      simp [hPdef, map_sum, aeval_monomial]
    rw [h1, ← hsum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hterm, hu0eq, hv0eq]
  -- Cyclotomic divisibility.
  have hmin : cyclotomic (M * N) ℚ = minpoly ℚ w :=
    hw.minpoly_eq_cyclotomic_of_irreducible
      (cyclotomic.irreducible_rat (Nat.mul_pos hMpos hNpos))
  obtain ⟨Q, hQ⟩ : cyclotomic (M * N) ℚ ∣ P := by
    rw [hmin]
    exact minpoly.dvd ℚ w haeval
  -- CRT exponent `k ≡ a [MOD M]`, `k ≡ b [MOD N]`, coprime to `M * N`.
  obtain ⟨k, hkM, hkN⟩ := Nat.chineseRemainder hcopMN a b
  have hkcopM : Nat.Coprime k M := by
    have h1 : Nat.Coprime a M := ha.pow_right s
    rw [Nat.coprime_iff_gcd_eq_one, hkM.gcd_eq]
    exact Nat.coprime_iff_gcd_eq_one.mp h1
  have hkcopN : Nat.Coprime k N := by
    have h1 : Nat.Coprime b N := hb.pow_right t
    rw [Nat.coprime_iff_gcd_eq_one, hkN.gcd_eq]
    exact Nat.coprime_iff_gcd_eq_one.mp h1
  have hkcop : Nat.Coprime k (M * N) := hkcopM.mul_right hkcopN
  have hwk : IsPrimitiveRoot (w ^ k) (M * N) :=
    hw.pow_of_coprime k hkcop
  have haevalk : aeval (w ^ k) P = 0 := by
    rw [hQ, map_mul]
    have hroot : aeval (w ^ k) (cyclotomic (M * N) ℚ) = 0 := by
      rw [aeval_def, ← eval_map, map_cyclotomic]
      exact hwk.isRoot_cyclotomic (Nat.mul_pos hMpos hNpos)
    rw [hroot, zero_mul]
  have h2 : aeval (w ^ k) P
      = ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N,
          (cnt i j : ℂ) * (w ^ k) ^ (N * u0 * e * i + M * v0 * f * j) := by
    simp [hPdef, map_sum, aeval_monomial]
  rw [h2] at haevalk
  rw [← haevalk]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hterm]
  have hζk : ((w ^ k) ^ N) ^ u0 = ζ ^ a := by
    have e1 : ((w ^ k) ^ N) ^ u0 = ζ ^ k := by
      rw [← hu0eq, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
      congr 1
      ring
    rw [e1]
    exact pow_eq_pow_of_modEq85D2 hζ.pow_eq_one hkM
  have hηk : ((w ^ k) ^ M) ^ v0 = η ^ b := by
    have e1 : ((w ^ k) ^ M) ^ v0 = η ^ k := by
      rw [← hv0eq, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
      congr 1
      ring
    rw [e1]
    exact pow_eq_pow_of_modEq85D2 hη.pow_eq_one hkN
  rw [hζk, hηk, ← pow_mul, ← pow_mul]
  congr 2 <;> ring


/-- **Constant coefficients from primitive-root vanishing**: if
`∑_{j<ℓ} c j ω^(a j) = 0` for every `1 ≤ a < ℓ`, `ω` a primitive
`ℓ`-th root, `ℓ` prime, then all `c j` (`j < ℓ`) are equal.
The polynomial `∑ c j X^j - c (ℓ-1) ∑_{i<ℓ} X^i` has degree
`< ℓ - 1` and the `ℓ - 1` distinct roots `ω^a`. -/
theorem coeff_eq_of_forall_prim_pow_sum_eq_zero85D2 {ℓ : ℕ}
    (hℓ : ℓ.Prime) {ω : ℂ} (hω : IsPrimitiveRoot ω ℓ)
    (c : ℕ → ℂ)
    (h : ∀ a : ℕ, 1 ≤ a → a < ℓ →
      ∑ j ∈ Finset.range ℓ, c j * ω ^ (a * j) = 0)
    {j j' : ℕ} (hj : j < ℓ) (hj' : j' < ℓ) : c j = c j' := by
  classical
  have hℓ2 : 2 ≤ ℓ := hℓ.two_le
  set P : ℂ[X] := ∑ j ∈ Finset.range ℓ, monomial j (c j) with hPdef
  set G : ℂ[X] := ∑ i ∈ Finset.range ℓ, X ^ i with hGdef
  have hPcoeff : ∀ n : ℕ, P.coeff n = if n < ℓ then c n else 0 := by
    intro n
    rw [hPdef, finsetSum_coeff]
    by_cases hn : n < ℓ
    · rw [if_pos hn, Finset.sum_eq_single n]
      · simp
      · intro u _ hun
        rw [coeff_monomial, if_neg hun]
      · intro hnot
        exact absurd (Finset.mem_range.mpr hn) hnot
    · rw [if_neg hn]
      apply Finset.sum_eq_zero
      intro u hu
      rw [Finset.mem_range] at hu
      simp [coeff_monomial, show u ≠ n by omega]
  have hGcoeff : ∀ n : ℕ, G.coeff n = if n < ℓ then 1 else 0 := by
    intro n
    rw [hGdef, finsetSum_coeff]
    by_cases hn : n < ℓ
    · rw [if_pos hn, Finset.sum_eq_single n]
      · simp
      · intro u _ hun
        simp [coeff_X_pow, Ne.symm hun]
      · intro hnot
        exact absurd (Finset.mem_range.mpr hn) hnot
    · rw [if_neg hn]
      apply Finset.sum_eq_zero
      intro u hu
      rw [Finset.mem_range] at hu
      simp [coeff_X_pow, show n ≠ u by omega]
  set P' : ℂ[X] := P - C (c (ℓ - 1)) * G with hP'def
  have hP'coeff : ∀ n : ℕ, n < ℓ → P'.coeff n = c n - c (ℓ - 1) := by
    intro n hn
    rw [hP'def, coeff_sub, coeff_C_mul, hPcoeff, hGcoeff,
      if_pos hn, if_pos hn, mul_one]
  have hP'0 : P' = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P'
      (f := fun i : Fin (ℓ - 1) => ω ^ (i.val + 1))
    · intro i i' hii'
      have h1 : i.val + 1 < ℓ := by
        have := i.isLt; omega
      have h2 : i'.val + 1 < ℓ := by
        have := i'.isLt; omega
      have := hω.pow_inj h1 h2 hii'
      exact Fin.ext (by omega)
    · intro i
      have ha1 : 1 ≤ i.val + 1 := by omega
      have ha2 : i.val + 1 < ℓ := by
        have := i.isLt; omega
      have hevP : P.eval (ω ^ (i.val + 1)) = 0 := by
        rw [hPdef, eval_finset_sum]
        rw [← h (i.val + 1) ha1 ha2]
        apply Finset.sum_congr rfl
        intro j _
        simp [eval_monomial, ← pow_mul, mul_comm]
      have hevG : G.eval (ω ^ (i.val + 1)) = 0 := by
        rw [hGdef, eval_finset_sum]
        simp only [eval_pow, eval_X]
        have hcop : Nat.Coprime (i.val + 1) ℓ :=
          ((hℓ.coprime_iff_not_dvd).mpr (fun hdvd => by
            have hle := Nat.le_of_dvd (by omega) hdvd
            omega)).symm
        have hprim : IsPrimitiveRoot (ω ^ (i.val + 1)) ℓ :=
          hω.pow_of_coprime (i.val + 1) hcop
        exact hprim.geom_sum_eq_zero (by omega)
      rw [hP'def, eval_sub, eval_mul, eval_C, hevP, hevG,
        mul_zero, sub_zero]
    · rw [Fintype.card_fin]
      rw [Nat.lt_iff_le_pred (by omega : 0 < ℓ - 1),
        natDegree_le_iff_coeff_eq_zero]
      intro n hn
      by_cases hnℓ : n < ℓ
      · have hn' : n = ℓ - 1 := by omega
        rw [hP'coeff n hnℓ, hn', sub_self]
      · rw [hP'def, coeff_sub, coeff_C_mul, hPcoeff, hGcoeff,
          if_neg hnℓ, if_neg hnℓ, mul_zero, sub_zero]
  have e1 : c j - c (ℓ - 1) = 0 := by
    have := congrArg (fun p : ℂ[X] => p.coeff j) hP'0
    rw [hP'coeff j hj] at this
    simpa using this
  have e2 : c j' - c (ℓ - 1) = 0 := by
    have := congrArg (fun p : ℂ[X] => p.coeff j') hP'0
    rw [hP'coeff j' hj'] at this
    simpa using this
  have : c j = c (ℓ - 1) := sub_eq_zero.mp e1
  rw [this, sub_eq_zero.mp e2]

/-- **Additive table from primitive child phases**: a `q × r`
table of naturals whose phase sums vanish at all primitive
child phases `(ω^a, η^b)`, `1 ≤ a < q`, `1 ≤ b < r`, is
additive (every rectangle contrast vanishes). -/
theorem rectangle_eq_of_forall_prim_phase_sum_eq_zero85D2
    {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    {ω η : ℂ} (hω : IsPrimitiveRoot ω q)
    (hη : IsPrimitiveRoot η r) (m : ℕ → ℕ → ℕ)
    (h : ∀ a b : ℕ, 1 ≤ a → a < q → 1 ≤ b → b < r →
      ∑ j ∈ Finset.range q, ∑ k ∈ Finset.range r,
        (m j k : ℂ) * ω ^ (a * j) * η ^ (b * k) = 0)
    {j j' k k' : ℕ} (hj : j < q) (hj' : j' < q)
    (hk : k < r) (hk' : k' < r) :
    m j k + m j' k' = m j k' + m j' k := by
  classical
  -- Row phase sums are independent of the row, for each `b`.
  have hrow : ∀ b : ℕ, 1 ≤ b → b < r →
      (∑ k ∈ Finset.range r, (m j k : ℂ) * η ^ (b * k))
        = ∑ k ∈ Finset.range r, (m j' k : ℂ) * η ^ (b * k) := by
    intro b hb1 hb2
    apply coeff_eq_of_forall_prim_pow_sum_eq_zero85D2 hq hω
      (fun j => ∑ k ∈ Finset.range r, (m j k : ℂ) * η ^ (b * k))
      _ hj hj'
    intro a ha1 ha2
    rw [← h a b ha1 ha2 hb1 hb2]
    apply Finset.sum_congr rfl
    intro j0 _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k0 _
    ring
  -- Hence the row difference has constant entries.
  have hdiff : (m j k : ℂ) - m j' k = (m j k' : ℂ) - m j' k' := by
    apply coeff_eq_of_forall_prim_pow_sum_eq_zero85D2 hr hη
      (fun k => (m j k : ℂ) - m j' k) _ hk hk'
    intro b hb1 hb2
    have h1 := hrow b hb1 hb2
    rw [← sub_eq_zero] at h1
    rw [← h1, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k0 _
    ring
  have hcast : ((m j k + m j' k' : ℕ) : ℂ)
      = ((m j k' + m j' k : ℕ) : ℂ) := by
    push_cast
    linear_combination hdiff
  exact_mod_cast hcast


/-- **Discrete Fourier extraction**: if `ξ` is a primitive
`n`-th root and `∑_{g0<n} F g0 (ξ^α)^g0 = 0` for every
`α < n`, then `F g = 0` for every `g < n`. -/
theorem eq_zero_of_forall_dft_sum_eq_zero85D2 {n : ℕ} (hn : 0 < n)
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ n) (F : ℕ → ℂ)
    (h : ∀ α : ℕ, α < n →
      ∑ g0 ∈ Finset.range n, F g0 * (ξ ^ α) ^ g0 = 0)
    {g : ℕ} (hg : g < n) : F g = 0 := by
  classical
  have hξ0 : ξ ≠ 0 := hξ.ne_zero hn.ne'
  have hsum : ∑ α ∈ Finset.range n, ((ξ ^ g)⁻¹) ^ α
        * (∑ g0 ∈ Finset.range n, F g0 * (ξ ^ α) ^ g0) = 0 := by
    apply Finset.sum_eq_zero
    intro α hα
    rw [Finset.mem_range] at hα
    rw [h α hα, mul_zero]
  have hsum' : ∑ α ∈ Finset.range n, ∑ g0 ∈ Finset.range n,
        ((ξ ^ g)⁻¹) ^ α * (F g0 * (ξ ^ α) ^ g0) = 0 := by
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro α _
    rw [Finset.mul_sum]
  rw [Finset.sum_comm] at hsum'
  have hinner : ∀ g0 : ℕ, g0 < n →
      (∑ α ∈ Finset.range n, ((ξ ^ g)⁻¹) ^ α * (F g0 * (ξ ^ α) ^ g0))
        = if g0 = g then n * F g else 0 := by
    intro g0 hg0
    by_cases hgg : g0 = g
    · subst hgg
      rw [if_pos rfl]
      have hterm : ∀ α : ℕ,
          ((ξ ^ g0)⁻¹) ^ α * (F g0 * (ξ ^ α) ^ g0) = F g0 := by
        intro α
        have hne : ξ ^ (g0 * α) ≠ 0 := pow_ne_zero _ hξ0
        rw [inv_pow, ← pow_mul, ← pow_mul, mul_comm α g0]
        field_simp
      rw [Finset.sum_congr rfl (fun α _ => hterm α)]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    · rw [if_neg hgg]
      set ρ : ℂ := ξ ^ g0 * (ξ ^ g)⁻¹ with hρdef
      have hρ1 : ρ ≠ 1 := by
        intro hρ
        apply hgg
        have : ξ ^ g0 = ξ ^ g := by
          have h1 : ξ ^ g0 * (ξ ^ g)⁻¹ = 1 := hρ
          field_simp at h1
          linear_combination h1
        exact hξ.pow_inj hg0 hg this
      have hρn : ρ ^ n = 1 := by
        have e1 : (ξ ^ g0) ^ n = 1 := by
          rw [← pow_mul, mul_comm g0 n, pow_mul, hξ.pow_eq_one,
            one_pow]
        have e2 : ((ξ ^ g)⁻¹) ^ n = 1 := by
          rw [inv_pow, ← pow_mul, mul_comm g n, pow_mul,
            hξ.pow_eq_one, one_pow, inv_one]
        rw [hρdef, mul_pow, e1, e2, mul_one]
      have hgeom : ∑ α ∈ Finset.range n, ρ ^ α = 0 := by
        have hmul := geom_sum_mul ρ n
        rw [hρn] at hmul
        have : (∑ α ∈ Finset.range n, ρ ^ α) * (ρ - 1) = 0 := by
          rw [hmul, sub_self]
        exact (mul_eq_zero.mp this).resolve_right
          (sub_ne_zero.mpr hρ1)
      rw [← mul_zero (F g0), ← hgeom, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro α _
      have e : ρ ^ α = ξ ^ (α * g0) * ((ξ ^ g)⁻¹) ^ α := by
        rw [hρdef, mul_pow, ← pow_mul, mul_comm g0 α]
      rw [e]
      ring
  rw [Finset.sum_congr rfl (fun g0 hg0 =>
    hinner g0 (Finset.mem_range.mp hg0))] at hsum'
  rw [Finset.sum_eq_single g] at hsum'
  · have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [if_pos rfl] at hsum'
    exact (mul_eq_zero.mp hsum').resolve_left hn'
  · intro g0 _ hgg
    rw [if_neg hgg]
  · intro hnot
    exact absurd (Finset.mem_range.mpr hg) hnot


/-- Child decomposition of a prime-power range sum:
`∑_{i<ℓ^s} F i = ∑_{g0<ℓ^(s-1)} ∑_{j<ℓ} F (g0 + j ℓ^(s-1))`. -/
theorem sum_range_pow_decomp85D2 {ℓ s : ℕ} (hℓ : ℓ.Prime)
    (hs : 1 ≤ s) (F : ℕ → ℂ) :
    ∑ i ∈ Finset.range (ℓ ^ s), F i
      = ∑ g0 ∈ Finset.range (ℓ ^ (s - 1)), ∑ j ∈ Finset.range ℓ,
          F (g0 + j * ℓ ^ (s - 1)) := by
  classical
  set M := ℓ ^ (s - 1) with hMdef
  have hMpos : 0 < M := pow_pos hℓ.pos _
  have hpow : ℓ ^ s = M * ℓ := by
    rw [hMdef, ← pow_succ, Nat.sub_add_cancel hs]
  rw [hpow, ← Finset.sum_product']
  apply Finset.sum_nbij' (fun i => (i % M, i / M))
    (fun p => p.1 + p.2 * M)
  · intro i hi
    rw [Finset.mem_range] at hi
    simp only [Finset.mem_product, Finset.mem_range]
    refine ⟨Nat.mod_lt i hMpos, ?_⟩
    rw [Nat.div_lt_iff_lt_mul hMpos, Nat.mul_comm]
    exact hi
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    rw [Finset.mem_range]
    calc p.1 + p.2 * M < M + (ℓ - 1) * M := by
          have h1 : p.2 * M ≤ (ℓ - 1) * M :=
            Nat.mul_le_mul_right M (by omega)
          omega
      _ = M * ℓ := by
          have h1 : M + (ℓ - 1) * M = (1 + (ℓ - 1)) * M := by ring
          rw [h1, Nat.add_sub_cancel' hℓ.pos, Nat.mul_comm]
  · intro i _
    show i % M + i / M * M = i
    rw [Nat.mul_comm]
    exact Nat.mod_add_div i M
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    have hmod : (p.1 + p.2 * M) % M = p.1 := by
      rw [Nat.mul_comm _ M, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hp.1]
    have hdiv : (p.1 + p.2 * M) / M = p.2 := by
      rw [Nat.mul_comm _ M, Nat.add_mul_div_left _ _ hMpos,
        Nat.div_eq_of_lt hp.1, zero_add]
    exact Prod.ext hmod hdiv
  · intro i _
    show F i = F (i % M + i / M * M)
    rw [show i % M + i / M * M = i by
      rw [Nat.mul_comm]; exact Nat.mod_add_div i M]


/-- Phase factorisation at a child decomposition: scaling the
frequency exponent by `a + ℓα` separates the lower-prefix phase,
the child phase, and the DFT phase in `α`. -/
theorem pow_mul_add_mul_child85D2 {ℓ s : ℕ} (hs : 1 ≤ s)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (ℓ ^ s))
    (a u α g0 j : ℕ) :
    ζ ^ ((a + ℓ * α) * u * (g0 + j * ℓ ^ (s - 1)))
      = ζ ^ (a * u * g0) * (ζ ^ (ℓ ^ (s - 1) * u)) ^ (a * j)
        * ((ζ ^ (ℓ * u)) ^ α) ^ g0 := by
  have hℓQ : ℓ * ℓ ^ (s - 1) = ℓ ^ s := by
    rw [← pow_succ', Nat.sub_add_cancel hs]
  have hexp : (a + ℓ * α) * u * (g0 + j * ℓ ^ (s - 1))
      = a * u * g0 + (ℓ ^ (s - 1) * u) * (a * j)
        + ((ℓ * u) * α) * g0 + (α * u * j) * ℓ ^ s := by
    linear_combination (α * u * j) * hℓQ
  have e1 : ζ ^ ((ℓ ^ (s - 1) * u) * (a * j))
      = (ζ ^ (ℓ ^ (s - 1) * u)) ^ (a * j) := by rw [pow_mul]
  have e2 : ζ ^ (((ℓ * u) * α) * g0)
      = ((ζ ^ (ℓ * u)) ^ α) ^ g0 := by rw [pow_mul, pow_mul]
  have e3 : ζ ^ ((α * u * j) * ℓ ^ s) = 1 := by
    rw [mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  rw [hexp, pow_add, pow_add, pow_add, e1, e2, e3, mul_one]


/-- **Mixed-level additive table** (paper §5 step 3 / §2
relative primitive separation): if the count mask vanishes at
mixed level `(s, t)`, `s, t ≥ 1`, with frequency exponents
`u, v` prime to `q, r` respectively (distinct primes, either
may be `2`), then for every lower-prefix pair `(g, h)` the
`q × r` child table is additive. -/
theorem cnt_rectangle_eq_of_mixed_zero85D2 {q r s t : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (hs : 1 ≤ s) (ht : 1 ≤ t)
    {ζ η : ℂ} (hζ : IsPrimitiveRoot ζ (q ^ s))
    (hη : IsPrimitiveRoot η (r ^ t))
    (cnt : ℕ → ℕ → ℕ) (u v : ℕ)
    (hu : Nat.Coprime u q) (hv : Nat.Coprime v r)
    (hsum : ∑ i ∈ Finset.range (q ^ s), ∑ j ∈ Finset.range (r ^ t),
        (cnt i j : ℂ) * ζ ^ (u * i) * η ^ (v * j) = 0)
    {g h : ℕ} (hg : g < q ^ (s - 1)) (hh : h < r ^ (t - 1))
    {j j' k k' : ℕ} (hj : j < q) (hj' : j' < q)
    (hk : k < r) (hk' : k' < r) :
    cnt (g + j * q ^ (s - 1)) (h + k * r ^ (t - 1))
        + cnt (g + j' * q ^ (s - 1)) (h + k' * r ^ (t - 1))
      = cnt (g + j * q ^ (s - 1)) (h + k' * r ^ (t - 1))
        + cnt (g + j' * q ^ (s - 1)) (h + k * r ^ (t - 1)) := by
  classical
  -- Child roots and DFT roots.
  have hζQ : IsPrimitiveRoot (ζ ^ (q ^ (s - 1) * u)) q := by
    have h1 : IsPrimitiveRoot (ζ ^ q ^ (s - 1)) q := by
      apply IsPrimitiveRoot.pow (pow_pos hq.pos s) hζ
      rw [← pow_succ, Nat.sub_add_cancel hs]
    have h2 : (ζ ^ q ^ (s - 1)) ^ u = ζ ^ (q ^ (s - 1) * u) := by
      rw [← pow_mul, mul_comm]
    rw [← h2]
    exact h1.pow_of_coprime u hu
  have hηR : IsPrimitiveRoot (η ^ (r ^ (t - 1) * v)) r := by
    have h1 : IsPrimitiveRoot (η ^ r ^ (t - 1)) r := by
      apply IsPrimitiveRoot.pow (pow_pos hr.pos t) hη
      rw [← pow_succ, Nat.sub_add_cancel ht]
    have h2 : (η ^ r ^ (t - 1)) ^ v = η ^ (r ^ (t - 1) * v) := by
      rw [← pow_mul, mul_comm]
    rw [← h2]
    exact h1.pow_of_coprime v hv
  have hζdft : IsPrimitiveRoot (ζ ^ (q * u)) (q ^ (s - 1)) := by
    have h1 : IsPrimitiveRoot (ζ ^ q) (q ^ (s - 1)) := by
      apply IsPrimitiveRoot.pow (pow_pos hq.pos s) hζ
      rw [← pow_succ', Nat.sub_add_cancel hs]
    have h2 : (ζ ^ q) ^ u = ζ ^ (q * u) := by
      rw [← pow_mul]
    rw [← h2]
    exact h1.pow_of_coprime u (hu.pow_right (s - 1))
  have hηdft : IsPrimitiveRoot (η ^ (r * v)) (r ^ (t - 1)) := by
    have h1 : IsPrimitiveRoot (η ^ r) (r ^ (t - 1)) := by
      apply IsPrimitiveRoot.pow (pow_pos hr.pos t) hη
      rw [← pow_succ', Nat.sub_add_cancel ht]
    have h2 : (η ^ r) ^ v = η ^ (r * v) := by
      rw [← pow_mul]
    rw [← h2]
    exact h1.pow_of_coprime v (hv.pow_right (t - 1))
  -- Phase sums of the `(g, h)` child table vanish.
  have hphase : ∀ a b : ℕ, 1 ≤ a → a < q → 1 ≤ b → b < r →
      ∑ j0 ∈ Finset.range q, ∑ k0 ∈ Finset.range r,
        (cnt (g + j0 * q ^ (s - 1)) (h + k0 * r ^ (t - 1)) : ℂ)
          * (ζ ^ (q ^ (s - 1) * u)) ^ (a * j0)
          * (η ^ (r ^ (t - 1) * v)) ^ (b * k0) = 0 := by
    intro a b ha1 ha2 hb1 hb2
    have hcopA : ∀ α : ℕ, Nat.Coprime (a + q * α) q := by
      intro α
      apply Nat.Coprime.symm
      rw [hq.coprime_iff_not_dvd]
      intro hdvd
      have hqa : q ∣ a := by
        rw [add_comm] at hdvd
        exact (Nat.dvd_add_iff_right (dvd_mul_right q α)).mpr hdvd
      have := Nat.le_of_dvd (by omega) hqa
      omega
    have hcopB : ∀ β : ℕ, Nat.Coprime (b + r * β) r := by
      intro β
      apply Nat.Coprime.symm
      rw [hr.coprime_iff_not_dvd]
      intro hdvd
      have hrb : r ∣ b := by
        rw [add_comm] at hdvd
        exact (Nat.dvd_add_iff_right (dvd_mul_right r β)).mpr hdvd
      have := Nat.le_of_dvd (by omega) hrb
      omega
    -- First extraction (q-axis): for each `β`, the `g`-slice is 0.
    have hG : ∀ β : ℕ, β < r ^ (t - 1) →
        ∑ j0 ∈ Finset.range q, ∑ h0 ∈ Finset.range (r ^ (t - 1)),
          ∑ k0 ∈ Finset.range r,
            (cnt (g + j0 * q ^ (s - 1)) (h0 + k0 * r ^ (t - 1)) : ℂ)
              * ζ ^ (a * u * g)
              * (ζ ^ (q ^ (s - 1) * u)) ^ (a * j0)
              * η ^ ((b + r * β) * v * (h0 + k0 * r ^ (t - 1))) = 0 := by
      intro β hβ
      apply eq_zero_of_forall_dft_sum_eq_zero85D2
        (pow_pos hq.pos (s - 1)) hζdft
        (fun g0 => ∑ j0 ∈ Finset.range q,
          ∑ h0 ∈ Finset.range (r ^ (t - 1)), ∑ k0 ∈ Finset.range r,
            (cnt (g0 + j0 * q ^ (s - 1)) (h0 + k0 * r ^ (t - 1)) : ℂ)
              * ζ ^ (a * u * g0)
              * (ζ ^ (q ^ (s - 1) * u)) ^ (a * j0)
              * η ^ ((b + r * β) * v * (h0 + k0 * r ^ (t - 1))))
        _ hg
      intro α hα
      have hscaled := sum_cnt_pow_mul_eq_zero85D2 hq hr hqr hζ hη
        cnt u v (a + q * α) (b + r * β) (hcopA α) (hcopB β) hsum
      rw [sum_range_pow_decomp85D2 hq hs] at hscaled
      rw [Finset.sum_congr rfl (fun g0 _ =>
        Finset.sum_congr rfl (fun j0 _ =>
          sum_range_pow_decomp85D2 hr ht _))] at hscaled
      rw [← hscaled]
      apply Finset.sum_congr rfl
      intro g0 _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j0 _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro h0 _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k0 _
      rw [pow_mul_add_mul_child85D2 hs hζ a u α g0 j0]
      ring
    -- Second extraction (r-axis).
    have hH : ∑ j0 ∈ Finset.range q, ∑ k0 ∈ Finset.range r,
        (cnt (g + j0 * q ^ (s - 1)) (h + k0 * r ^ (t - 1)) : ℂ)
          * ζ ^ (a * u * g)
          * (ζ ^ (q ^ (s - 1) * u)) ^ (a * j0)
          * (η ^ (b * v * h)
            * (η ^ (r ^ (t - 1) * v)) ^ (b * k0)) = 0 := by
      apply eq_zero_of_forall_dft_sum_eq_zero85D2
        (pow_pos hr.pos (t - 1)) hηdft
        (fun h0 => ∑ j0 ∈ Finset.range q, ∑ k0 ∈ Finset.range r,
          (cnt (g + j0 * q ^ (s - 1)) (h0 + k0 * r ^ (t - 1)) : ℂ)
            * ζ ^ (a * u * g)
            * (ζ ^ (q ^ (s - 1) * u)) ^ (a * j0)
            * (η ^ (b * v * h0)
              * (η ^ (r ^ (t - 1) * v)) ^ (b * k0)))
        _ hh
      intro β hβ
      rw [← hG β hβ]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h0 _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j0 _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k0 _
      rw [pow_mul_add_mul_child85D2 ht hη b v β h0 k0]
      ring
    -- Cancel the nonzero constant phases.
    have hζ0 : ζ ≠ 0 := hζ.ne_zero (pow_pos hq.pos s).ne'
    have hη0 : η ≠ 0 := hη.ne_zero (pow_pos hr.pos t).ne'
    have hfact : (ζ ^ (a * u * g) * η ^ (b * v * h))
          * (∑ j0 ∈ Finset.range q, ∑ k0 ∈ Finset.range r,
              (cnt (g + j0 * q ^ (s - 1)) (h + k0 * r ^ (t - 1)) : ℂ)
                * (ζ ^ (q ^ (s - 1) * u)) ^ (a * j0)
                * (η ^ (r ^ (t - 1) * v)) ^ (b * k0)) = 0 := by
      rw [← hH, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j0 _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k0 _
      ring
    exact (mul_eq_zero.mp hfact).resolve_left
      (mul_ne_zero (pow_ne_zero _ hζ0) (pow_ne_zero _ hη0))
  exact rectangle_eq_of_forall_prim_phase_sum_eq_zero85D2 hq hr
    hζQ hηR _ hphase hj hj' hk hk'


/-- Fourier transform as a two-axis count mask sum over the
residue counts of `X`. -/
theorem fourier2_eq_sum_cnt85D2 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (X : Finset (ZMod (q ^ b) × ZMod (r ^ c))) (e f : ℕ) :
    Paqbr83C3.fourier2 X (((e : ℕ) : ZMod (q ^ b)),
        ((f : ℕ) : ZMod (r ^ c)))
      = ∑ i ∈ Finset.range (q ^ b), ∑ j ∈ Finset.range (r ^ c),
          ((X.filter (fun x => x.1.val = i ∧ x.2.val = j)).card : ℂ)
            * (ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ (e * i)
            * (ZMod.stdAddChar (1 : ZMod (r ^ c))) ^ (f * j) := by
  classical
  have hterm : ∀ x : ZMod (q ^ b) × ZMod (r ^ c),
      Paqbr83C3.char2 x (((e : ℕ) : ZMod (q ^ b)),
          ((f : ℕ) : ZMod (r ^ c)))
        = (ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ (e * x.1.val)
          * (ZMod.stdAddChar (1 : ZMod (r ^ c))) ^ (f * x.2.val) := by
    intro x
    unfold Paqbr83C3.char2
    have h1 : x.1 * ((e : ℕ) : ZMod (q ^ b))
        = (((e * x.1.val : ℕ)) : ZMod (q ^ b)) := by
      nth_rewrite 1 [← ZMod.natCast_zmod_val x.1]
      rw [← Nat.cast_mul, Nat.mul_comm]
    have h2 : x.2 * ((f : ℕ) : ZMod (r ^ c))
        = (((f * x.2.val : ℕ)) : ZMod (r ^ c)) := by
      nth_rewrite 1 [← ZMod.natCast_zmod_val x.2]
      rw [← Nat.cast_mul, Nat.mul_comm]
    rw [h1, h2, Paqbr84C1.stdAddChar_natCast,
      Paqbr84C1.stdAddChar_natCast]
  unfold Paqbr83C3.fourier2
  rw [Finset.sum_congr rfl (fun x _ => hterm x)]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun x : ZMod (q ^ b) × ZMod (r ^ c) => (x.1.val, x.2.val))
    (t := Finset.range (q ^ b) ×ˢ Finset.range (r ^ c))
    (fun x _ => Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (ZMod.val_lt x.1),
        Finset.mem_range.mpr (ZMod.val_lt x.2)⟩)]
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_congr rfl (g := fun _ =>
      (ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ (e * i)
        * (ZMod.stdAddChar (1 : ZMod (r ^ c))) ^ (f * j))
    (fun x hx => by
      rw [Finset.mem_filter] at hx
      obtain ⟨h1, h2⟩ := Prod.mk.injEq _ _ _ _ |>.mp hx.2
      rw [h1, h2])]
  rw [Finset.sum_const, nsmul_eq_mul]
  have hfilter : X.filter (fun x => (x.1.val, x.2.val) = (i, j))
      = X.filter (fun x => x.1.val = i ∧ x.2.val = j) := by
    apply Finset.filter_congr
    intro x _
    simp [Prod.ext_iff]
  rw [hfilter]
  ring

/-- **Unit invariance of Fourier zeros** (Galois step, literal
form): if `fourier2 X ξ = 0` then scaling each frequency axis
by a unit (`a` prime to `q`, `b` prime to `r`; distinct
primes, either may be `2`) preserves the zero. -/
theorem fourier2_unit_mul_eq_zero85D2 {q r b c : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (X : Finset (ZMod (q ^ b) × ZMod (r ^ c)))
    (ξ : ZMod (q ^ b) × ZMod (r ^ c)) (a b' : ℕ)
    (ha : Nat.Coprime a q) (hb : Nat.Coprime b' r)
    (hzero : Paqbr83C3.fourier2 X ξ = 0) :
    Paqbr83C3.fourier2 X (a • ξ.1, b' • ξ.2) = 0 := by
  have hξ : ξ = (((ξ.1.val : ℕ) : ZMod (q ^ b)),
      ((ξ.2.val : ℕ) : ZMod (r ^ c))) := by
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Prod.mk.eta]
  have hscale : (a • ξ.1, b' • ξ.2)
      = (((a * ξ.1.val : ℕ) : ZMod (q ^ b)),
          ((b' * ξ.2.val : ℕ) : ZMod (r ^ c))) := by
    congr 1
    · rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val ξ.1, ← Nat.cast_mul]
      simp
    · rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val ξ.2, ← Nat.cast_mul]
      simp
  rw [hscale, fourier2_eq_sum_cnt85D2]
  rw [hξ, fourier2_eq_sum_cnt85D2] at hzero
  set cnt : ℕ → ℕ → ℕ :=
    fun i j => (X.filter (fun x => x.1.val = i ∧ x.2.val = j)).card
    with hcntdef
  set ζ0 : ℂ := ZMod.stdAddChar (1 : ZMod (q ^ b)) with hζ0def
  set η0 : ℂ := ZMod.stdAddChar (1 : ZMod (r ^ c)) with hη0def
  have hζ0 : IsPrimitiveRoot ζ0 (q ^ b) :=
    Paqbr84C1.isPrimitiveRoot_stdAddChar_one
  have hη0 : IsPrimitiveRoot η0 (r ^ c) :=
    Paqbr84C1.isPrimitiveRoot_stdAddChar_one
  have hzero' : ∑ i ∈ Finset.range (q ^ b),
        ∑ j ∈ Finset.range (r ^ c),
          (cnt i j : ℂ) * ζ0 ^ (ξ.1.val * i) * η0 ^ (ξ.2.val * j)
      = 0 := hzero
  have h := sum_cnt_pow_mul_eq_zero85D2 (s := b) (t := c) hq hr hqr
    hζ0 hη0 cnt ξ.1.val ξ.2.val a b' ha hb hzero'
  exact h


/-- **Mixed Fourier zero ⇒ additive child table** (literal
set form): if `X ⊆ ZMod (q^b) × ZMod (r^c)` vanishes at the
mixed frequency of levels `1 ≤ s ≤ b`, `1 ≤ t ≤ c` with unit
exponents `u, v`, then for every lower-prefix pair `(g, h)`
the `q × r` table of residue counts of `X` modulo
`(q^s, r^t)` is additive.  Distinct primes, either may be
`2`. -/
theorem rectangle_eq_of_fourier2_mixed_zero85D2 {q r b c s t : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (hs : 1 ≤ s) (hsb : s ≤ b) (ht : 1 ≤ t) (htc : t ≤ c)
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (X : Finset (ZMod (q ^ b) × ZMod (r ^ c))) (u v : ℕ)
    (hu : Nat.Coprime u q) (hv : Nat.Coprime v r)
    (hzero : Paqbr83C3.fourier2 X
        (((q ^ (b - s) * u : ℕ) : ZMod (q ^ b)),
          ((r ^ (c - t) * v : ℕ) : ZMod (r ^ c))) = 0)
    {g h : ℕ} (hg : g < q ^ (s - 1)) (hh : h < r ^ (t - 1))
    {j j' k k' : ℕ} (hj : j < q) (hj' : j' < q)
    (hk : k < r) (hk' : k' < r) :
    (X.filter (fun x => x.1.val % q ^ s = g + j * q ^ (s - 1)
        ∧ x.2.val % r ^ t = h + k * r ^ (t - 1))).card
      + (X.filter (fun x => x.1.val % q ^ s = g + j' * q ^ (s - 1)
        ∧ x.2.val % r ^ t = h + k' * r ^ (t - 1))).card
    = (X.filter (fun x => x.1.val % q ^ s = g + j * q ^ (s - 1)
        ∧ x.2.val % r ^ t = h + k' * r ^ (t - 1))).card
      + (X.filter (fun x => x.1.val % q ^ s = g + j' * q ^ (s - 1)
        ∧ x.2.val % r ^ t = h + k * r ^ (t - 1))).card := by
  classical
  set cnt : ℕ → ℕ → ℕ := fun i j =>
    (X.filter (fun x => x.1.val % q ^ s = i
      ∧ x.2.val % r ^ t = j)).card with hcntdef
  set ζs : ℂ := (ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ (q ^ (b - s))
    with hζsdef
  set ηt : ℂ := (ZMod.stdAddChar (1 : ZMod (r ^ c))) ^ (r ^ (c - t))
    with hηtdef
  have hζs : IsPrimitiveRoot ζs (q ^ s) := by
    apply IsPrimitiveRoot.pow (pow_pos hq.pos b)
      Paqbr84C1.isPrimitiveRoot_stdAddChar_one
    rw [← pow_add, Nat.sub_add_cancel hsb]
  have hηt : IsPrimitiveRoot ηt (r ^ t) := by
    apply IsPrimitiveRoot.pow (pow_pos hr.pos c)
      Paqbr84C1.isPrimitiveRoot_stdAddChar_one
    rw [← pow_add, Nat.sub_add_cancel htc]
  have hsum : ∑ i ∈ Finset.range (q ^ s),
        ∑ j ∈ Finset.range (r ^ t),
          (cnt i j : ℂ) * ζs ^ (u * i) * ηt ^ (v * j) = 0 := by
    rw [← hzero]
    unfold Paqbr83C3.fourier2
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun x : ZMod (q ^ b) × ZMod (r ^ c) =>
        (x.1.val % q ^ s, x.2.val % r ^ t))
      (t := Finset.range (q ^ s) ×ˢ Finset.range (r ^ t))
      (fun x _ => Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt _ (pow_pos hq.pos s)),
          Finset.mem_range.mpr (Nat.mod_lt _ (pow_pos hr.pos t))⟩)]
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hterm : ∀ x ∈ X.filter
          (fun x => (x.1.val % q ^ s, x.2.val % r ^ t) = (i, j)),
        Paqbr83C3.char2 x (((q ^ (b - s) * u : ℕ) : ZMod (q ^ b)),
            ((r ^ (c - t) * v : ℕ) : ZMod (r ^ c)))
          = ζs ^ (u * i) * ηt ^ (v * j) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      obtain ⟨h1, h2⟩ := Prod.mk.injEq _ _ _ _ |>.mp hx.2
      have hphase1 : (ZMod.stdAddChar (1 : ZMod (q ^ b)))
            ^ (q ^ (b - s) * u * x.1.val)
          = ζs ^ (u * i) := by
        rw [← h1]
        obtain ⟨m, hm⟩ : ∃ m, x.1.val = x.1.val % q ^ s + q ^ s * m :=
          ⟨x.1.val / q ^ s, (Nat.mod_add_div _ _).symm⟩
        have hexp : q ^ (b - s) * u * x.1.val
            = (q ^ (b - s)) * (u * (x.1.val % q ^ s))
              + (u * m) * q ^ b := by
          nth_rewrite 1 [hm]
          have hqb : q ^ (b - s) * q ^ s = q ^ b := by
            rw [← pow_add, Nat.sub_add_cancel hsb]
          linear_combination (u * m) * hqb
        have e1 : (ZMod.stdAddChar (1 : ZMod (q ^ b)))
              ^ (q ^ (b - s) * (u * (x.1.val % q ^ s)))
            = ζs ^ (u * (x.1.val % q ^ s)) := by
          rw [hζsdef, pow_mul]
        have e3 : (ZMod.stdAddChar (1 : ZMod (q ^ b)))
              ^ ((u * m) * q ^ b) = 1 := by
          rw [mul_comm, pow_mul,
            Paqbr84C1.isPrimitiveRoot_stdAddChar_one.pow_eq_one,
            one_pow]
        rw [hexp, pow_add, e1, e3, mul_one]
      have hphase2 : (ZMod.stdAddChar (1 : ZMod (r ^ c)))
            ^ (r ^ (c - t) * v * x.2.val)
          = ηt ^ (v * j) := by
        rw [← h2]
        obtain ⟨m, hm⟩ : ∃ m, x.2.val = x.2.val % r ^ t + r ^ t * m :=
          ⟨x.2.val / r ^ t, (Nat.mod_add_div _ _).symm⟩
        have hexp : r ^ (c - t) * v * x.2.val
            = (r ^ (c - t)) * (v * (x.2.val % r ^ t))
              + (v * m) * r ^ c := by
          nth_rewrite 1 [hm]
          have hrc : r ^ (c - t) * r ^ t = r ^ c := by
            rw [← pow_add, Nat.sub_add_cancel htc]
          linear_combination (v * m) * hrc
        have e1 : (ZMod.stdAddChar (1 : ZMod (r ^ c)))
              ^ (r ^ (c - t) * (v * (x.2.val % r ^ t)))
            = ηt ^ (v * (x.2.val % r ^ t)) := by
          rw [hηtdef, pow_mul]
        have e3 : (ZMod.stdAddChar (1 : ZMod (r ^ c)))
              ^ ((v * m) * r ^ c) = 1 := by
          rw [mul_comm, pow_mul,
            Paqbr84C1.isPrimitiveRoot_stdAddChar_one.pow_eq_one,
            one_pow]
        rw [hexp, pow_add, e1, e3, mul_one]
      unfold Paqbr83C3.char2
      have e1 : x.1 * ((q ^ (b - s) * u : ℕ) : ZMod (q ^ b))
          = (((q ^ (b - s) * u * x.1.val : ℕ)) : ZMod (q ^ b)) := by
        nth_rewrite 1 [← ZMod.natCast_zmod_val x.1]
        rw [← Nat.cast_mul, Nat.mul_comm]
      have e2 : x.2 * ((r ^ (c - t) * v : ℕ) : ZMod (r ^ c))
          = (((r ^ (c - t) * v * x.2.val : ℕ)) : ZMod (r ^ c)) := by
        nth_rewrite 1 [← ZMod.natCast_zmod_val x.2]
        rw [← Nat.cast_mul, Nat.mul_comm]
      rw [e1, e2, Paqbr84C1.stdAddChar_natCast,
        Paqbr84C1.stdAddChar_natCast, hphase1, hphase2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hfilter : X.filter
          (fun x => (x.1.val % q ^ s, x.2.val % r ^ t) = (i, j))
        = X.filter (fun x => x.1.val % q ^ s = i
            ∧ x.2.val % r ^ t = j) := by
      apply Finset.filter_congr
      intro x _
      simp [Prod.ext_iff]
    rw [hfilter]
    ring
  exact cnt_rectangle_eq_of_mixed_zero85D2 hq hr hqr hs ht hζs hηt
    cnt u v hu hv hsum hg hh hj hj' hk hk'

/-- **Mixed spectral difference ⇒ additive child table**: for a
genuine `SpectralPair2 X Y`, a mixed-level difference of two
distinct spectrum points forces the additive `q × r` residue
table on the point shore `X` (paper §5 step 3 applied via
(1.1)).  Distinct primes, either may be `2`. -/
theorem rectangle_eq_of_spectralPair2_mixedDiff85D2 {q r b c s t : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (hs : 1 ≤ s) (hsb : s ≤ b) (ht : 1 ≤ t) (htc : t ≤ c)
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    {X Y : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr83C3.SpectralPair2 X Y)
    {y z : ZMod (q ^ b) × ZMod (r ^ c)}
    (hy : y ∈ Y) (hz : z ∈ Y) (hyz : y ≠ z)
    (u v : ℕ) (hu : Nat.Coprime u q) (hv : Nat.Coprime v r)
    (hdiff : z - y = (((q ^ (b - s) * u : ℕ) : ZMod (q ^ b)),
      ((r ^ (c - t) * v : ℕ) : ZMod (r ^ c))))
    {g hh : ℕ} (hg : g < q ^ (s - 1)) (hhh : hh < r ^ (t - 1))
    {j j' k k' : ℕ} (hj : j < q) (hj' : j' < q)
    (hk : k < r) (hk' : k' < r) :
    (X.filter (fun x => x.1.val % q ^ s = g + j * q ^ (s - 1)
        ∧ x.2.val % r ^ t = hh + k * r ^ (t - 1))).card
      + (X.filter (fun x => x.1.val % q ^ s = g + j' * q ^ (s - 1)
        ∧ x.2.val % r ^ t = hh + k' * r ^ (t - 1))).card
    = (X.filter (fun x => x.1.val % q ^ s = g + j * q ^ (s - 1)
        ∧ x.2.val % r ^ t = hh + k' * r ^ (t - 1))).card
      + (X.filter (fun x => x.1.val % q ^ s = g + j' * q ^ (s - 1)
        ∧ x.2.val % r ^ t = hh + k * r ^ (t - 1))).card := by
  have hzero := Paqbr84C1.fourier2_sub_eq_zero_of_spectralPair2
    h hy hz hyz
  rw [hdiff] at hzero
  exact rectangle_eq_of_fourier2_mixed_zero85D2 hq hr hqr hs hsb
    ht htc X u v hu hv hzero hg hhh hj hj' hk hk'

/-- **Empty-row consumption** (paper §5 step 5): an additive
table with one empty row has constant columns. -/
theorem col_const_of_rectangle_of_empty_row85D2 {q r : ℕ}
    (m : ℕ → ℕ → ℕ)
    (hrect : ∀ j j' k k' : ℕ, j < q → j' < q → k < r → k' < r →
      m j k + m j' k' = m j k' + m j' k)
    {j0 : ℕ} (hj0 : j0 < q)
    (hempty : ∀ k : ℕ, k < r → m j0 k = 0)
    {j k k' : ℕ} (hj : j < q) (hk : k < r) (hk' : k' < r) :
    m j k = m j k' := by
  have h := hrect j j0 k k' hj hj0 hk hk'
  rw [hempty k' hk', hempty k hk] at h
  omega


/-- Regression, truly calling the main steps at `q = 2, r = 3`:
(1) mixed zero of the count table `cnt i j = if j < 2 then 1
else 0` at `(ζ, η) = (-1, stdAddChar 1)` gives the additive
rectangle `1 + 1 = 1 + 1`; (2) unit scaling `(a, b) = (3, 2)`
preserves the zero; (3) an additive table with empty first
row has constant columns. -/
theorem regression85D2 :
    (fun i j : ℕ => if j < 2 then 1 else 0) (0 + 0 * 2 ^ (1 - 1))
        (0 + 0 * 3 ^ (1 - 1))
      + (fun i j : ℕ => if j < 2 then 1 else 0) (0 + 1 * 2 ^ (1 - 1))
        (0 + 1 * 3 ^ (1 - 1))
    = (fun i j : ℕ => if j < 2 then 1 else 0) (0 + 0 * 2 ^ (1 - 1))
        (0 + 1 * 3 ^ (1 - 1))
      + (fun i j : ℕ => if j < 2 then 1 else 0) (0 + 1 * 2 ^ (1 - 1))
        (0 + 0 * 3 ^ (1 - 1))
    ∧ (∑ i ∈ Finset.range (2 ^ 1), ∑ j ∈ Finset.range (3 ^ 1),
        (((fun i j : ℕ => if j < 2 then 1 else 0) i j : ℕ) : ℂ)
          * (-1 : ℂ) ^ (3 * 1 * i)
          * (ZMod.stdAddChar (1 : ZMod (3 ^ 1))) ^ (2 * 1 * j) = 0)
    ∧ (fun j k : ℕ => if j = 0 then 0 else 1) 1 0
      = (fun j k : ℕ => if j = 0 then 0 else 1) 1 2 := by
  have hη : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod (3 ^ 1)))
      (3 ^ 1) := Paqbr84C1.isPrimitiveRoot_stdAddChar_one
  have hζ : IsPrimitiveRoot (-1 : ℂ) (2 ^ 1) := by
    rw [pow_one]
    constructor
    · norm_num
    · intro l hl
      by_contra hdvd
      have hodd : Odd l := by
        rw [Nat.odd_iff]
        omega
      rw [hodd.neg_one_pow] at hl
      norm_num at hl
  have hsum : ∑ i ∈ Finset.range (2 ^ 1), ∑ j ∈ Finset.range (3 ^ 1),
        (((fun i j : ℕ => if j < 2 then 1 else 0) i j : ℕ) : ℂ)
          * (-1 : ℂ) ^ (1 * i)
          * (ZMod.stdAddChar (1 : ZMod (3 ^ 1))) ^ (1 * j) = 0 := by
    norm_num [Finset.sum_range_succ]
    ring
  set cnt : ℕ → ℕ → ℕ := fun i j => if j < 2 then 1 else 0
    with hcntdef
  have hsum' : ∑ i ∈ Finset.range (2 ^ 1),
        ∑ j ∈ Finset.range (3 ^ 1),
          (cnt i j : ℂ) * (-1 : ℂ) ^ (1 * i)
            * (ZMod.stdAddChar (1 : ZMod (3 ^ 1))) ^ (1 * j) = 0 :=
    hsum
  have hrect := cnt_rectangle_eq_of_mixed_zero85D2 (s := 1) (t := 1)
    Nat.prime_two (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hζ hη cnt 1 1 (by norm_num) (by norm_num) hsum'
    (g := 0) (h := 0) (j := 0) (j' := 1) (k := 0) (k' := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hunit := sum_cnt_pow_mul_eq_zero85D2 (s := 1) (t := 1)
    Nat.prime_two (by norm_num) (by norm_num) hζ hη cnt 1 1 3 2
    (by norm_num) (by norm_num) hsum'
  refine ⟨hrect, hunit, ?_⟩
  apply col_const_of_rectangle_of_empty_row85D2 (q := 2) (r := 3)
    (j0 := 0) (j := 1) (k := 0) (k' := 2)
    (fun j k : ℕ => if j = 0 then 0 else 1) _ (by norm_num) _
    (by norm_num) (by norm_num) (by norm_num)
  · intro j j' k k' hj hj' _ _
    interval_cases j <;> interval_cases j' <;> simp
  · intro k _
    simp

#check @sum_cnt_pow_mul_eq_zero85D2
#check @cnt_rectangle_eq_of_mixed_zero85D2
#check @fourier2_unit_mul_eq_zero85D2
#check @rectangle_eq_of_fourier2_mixed_zero85D2
#check @rectangle_eq_of_spectralPair2_mixedDiff85D2
#check @col_const_of_rectangle_of_empty_row85D2
#check @regression85D2
#print axioms sum_cnt_pow_mul_eq_zero85D2
#print axioms coeff_eq_of_forall_prim_pow_sum_eq_zero85D2
#print axioms rectangle_eq_of_forall_prim_phase_sum_eq_zero85D2
#print axioms eq_zero_of_forall_dft_sum_eq_zero85D2
#print axioms sum_range_pow_decomp85D2
#print axioms pow_mul_add_mul_child85D2
#print axioms cnt_rectangle_eq_of_mixed_zero85D2
#print axioms fourier2_eq_sum_cnt85D2
#print axioms fourier2_unit_mul_eq_zero85D2
#print axioms rectangle_eq_of_fourier2_mixed_zero85D2
#print axioms rectangle_eq_of_spectralPair2_mixedDiff85D2
#print axioms col_const_of_rectangle_of_empty_row85D2
#print axioms regression85D2

end Paqbr85D2
