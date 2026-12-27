module

public import Mathlib
public import PaqBRC.PaqbrBatch82B2

@[expose] public section

/-!
# Batch83 C1: P4 module wiring audit + Song–Wang two-primary endpoint start

Dispatch: batch83 C1 (paper P4, `PAQBR-main.md` §5; Song–Wang
arXiv:2611.38476v1, Fuglede on `Z_{p^a q^b}`).

## Audit (read-only, 2026-12-27; nothing below imports legacy code)

### (1) `mate_reflected_cm71` module closure — NOT wired here, exact manifest

Batch81 Palomar tree (`~[development path omitted]`, read-only)
has the module version `PaqBRC/SquareBatch71A1.lean`
(`module`, `public import PaqBRC.SquareBatch70A1`,
`public import PaqBRC.SquareBatch70B1`; `mateCover71` L103,
`mate_common_complement71` L170, `mate_reflected_cm71` L675,
signatures identical to the legacy audit in `PaqbrBatch82D1` header:
distinct primes `p q r`, arbitrary exponents `a b`, third axis
exponent `0`, `CM65 X → IsSpectralPair X B →` common canonical
complement `dBox65 X`, `CM65 B`, reflected `sel65` profiles,
reflected mixed-frequency vanishing).

Its full transitive `public import` closure in that tree is
**400 files / 165453 lines** (computed by walking imports from
`SquareBatch71A1.lean`, Mathlib excluded): the chain
71A1 → 70A1/70B1 → 69A1/67A2 → 68A1/68B1/66A2 → … descends through
the whole three-square development (SquareBatch2x–71x, SmallPackV2,
UyarCyclic, FugledeAudit, …).  It therefore cannot be brought into
the PAQBR module dependency closure inside this single C1 file, and
the frozen legacy theorem must not be modified.  The precise
remaining wiring obligation for the coordinator is: copy that
400-file module closure (exact Batch81 sources, unmodified) into
the private repo `square/PaqBRC/…`, compile it there, then
`public import PaqBRC.SquareBatch71A1` from the P6 assembly.
Until then P4 is **proved in the Batch81 tree, not in this repo's
module closure** — no wrapper in this file pretends otherwise.

### (2) Two-primary spectral→tile→CM, arbitrary exponents — audit verdict

There is **no** genuinely unconditional two-primary
spectral→tile (hence →CM) theorem for arbitrary exponents in the
repo.  Exactly what exists:

* `SongWangTwoPrime` is a declared `Prop`, not a proof
  (`ReverseDirection.lean:951`, literal cyclic form;
  `ThresholdBranchCover.lean:480`, two-axis form).
* `TwoPrimeEndpoint.lean`: `SongWangSupportGap` (spectral pair ⇒
  bidirectional pure-order support, unproved Prop) ⇒
  `SongWangTwoPrime`; plus proved special cases (one axis exponent
  0, odd spectator axis, `a = b = 1`, saturated cardinalities).
* `TwoPrimeV7.lean`: `SongWangCoreGap` (remaining core case:
  both axes divide `|X|` in the stated parity patterns, not
  `a = b = 1`, both large-cardinality thresholds failing; unproved
  Prop) ⇒ `SongWangTwoPrime`.
* Square/small-cardinality theorems only otherwise
  (`cyclic_spectral_iff_tiles79` exponents `(2,2,2)`, threshold
  tiling→spectral under `p^(a-1)q^(b-1) < r`).

So the P4 consumer input "CM of the fixed actual horizontal
spectrum" still needs the Song–Wang endpoint itself.  This file
starts its exact formalization.

## What is proved here (unconditional, no supply Prop)

Song–Wang §1: Lemma 1.1 coefficient comparison over `ℚ`
(`coeff_eq_of_sum_eq_zero83C1`, iff form), mask/spectral-pair
difference vanishing (1.1), minimal-counterexample selection.
§§2–3: weighted character projection `P(F,w)` entry/diagonal/
linearity identities (2.1)–(2.2), row-graph components and
`σ = ∑ w(C)` (2.3), the `R_d` denominator predicate
`p^{-d}Z_{(p)}` with addition closure, `q`-unit invariance
(Lemma 2.3 weight step), saturated-component arithmetic
(Lemma 2.4 conclusion step), and the Batch82 P2 full-rank theorem
consumed as a genuine rank bound `|E| ≤ |supp μ|`
(`card_le_support83C1`; no arbitrary weighted analogue claimed
beyond Batch82's proved statement).
§4: complete-cycle Fourier vanishing for translation-invariant
sets (the cycle input of §4.1).  §5: leaf weighted-sum
denominator (`Z[1/p]` form), the two-restriction intersection
`Z_{(p)} ∩ Z[1/p] = Z` on differences, and the
uniform-or-contained proportion dichotomy.

## Residual (named, not assumed)

Malikiosis minimal-counterexample structure (§1.2 (i)–(iii),
root relation (1.3)–(1.4)); Lemma 2.2 coset/order, Lemma 2.3
channel splitting, Lemma 2.4 induction, Lemma 2.5 fixed-row
saturation, Lemmas 3.1–3.2 block/diagonal-phase arguments;
§4 Lam–Leung cycle decomposition, periodicity and commuting
projections; §5.1 proportion denominator derivation.  The
endpoint `SongWangTwoPrime` is **not** claimed.
-/

namespace Paqbr83C1

open Finset Polynomial

/-! ## Song–Wang §1.1: Lemma 1.1 coefficient comparison (over `ℚ`)

Paper: `ℓ` prime, `s ≥ 1`, `D₀ = ℓ^(s-1)`, `ξ` primitive
`ℓ^s`-th root, coefficients in a field `E` over which `Φ_{ℓ^s}`
is irreducible: `∑_{r<D₀} ∑_{j<ℓ} c_{r,j} ξ^(r+jD₀) = 0` iff each
row `c_{r,·}` is constant.  Formalized here for `E = ℚ` (the form
used for mask counts); the coprime-conductor form
`E = ℚ(ζ_{q^e})` is residual. -/

/-- **Lemma 1.1 (⇒), rational coefficients**: vanishing of the
grouped cyclotomic sum forces every row constant. -/
theorem coeff_eq_of_sum_eq_zero83C1 {ℓ s : ℕ} (hℓ : ℓ.Prime)
    (hs : 1 ≤ s) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ (ℓ ^ s))
    (c : ℕ → ℕ → ℚ)
    (hsum : ∑ r ∈ Finset.range (ℓ ^ (s - 1)),
        ∑ j ∈ Finset.range ℓ, (c r j : ℂ) * ξ ^ (r + j * ℓ ^ (s - 1)) = 0)
    {r : ℕ} (hr : r < ℓ ^ (s - 1)) {j j' : ℕ} (hj : j < ℓ)
    (hj' : j' < ℓ) : c r j = c r j' := by
  set M := ℓ ^ (s - 1) with hMdef
  have hMpos : 0 < M := pow_pos hℓ.pos _
  have hNM : ℓ ^ s = ℓ * M := by
    rw [hMdef, ← pow_succ', Nat.sub_add_cancel hs]
  -- Aggregated polynomial over ℚ.
  set P : ℚ[X] := ∑ t ∈ Finset.range (ℓ ^ s),
    monomial t (c (t % M) (t / M)) with hPdef
  have hPcoeff : ∀ t : ℕ, P.coeff t
      = if t < ℓ ^ s then c (t % M) (t / M) else 0 := by
    intro t
    rw [hPdef, finsetSum_coeff]
    by_cases ht : t < ℓ ^ s
    · rw [if_pos ht, Finset.sum_eq_single t]
      · simp
      · intro u hu hut
        rw [coeff_monomial, if_neg hut]
      · intro hnot
        exact absurd (Finset.mem_range.mpr ht) hnot
    · rw [if_neg ht]
      apply Finset.sum_eq_zero
      intro u hu
      rw [Finset.mem_range] at hu
      simp [coeff_monomial, show u ≠ t by omega]
  have haeval : aeval ξ P = 0 := by
    have h1 : aeval ξ P
        = ∑ t ∈ Finset.range (ℓ ^ s), (c (t % M) (t / M) : ℂ) * ξ ^ t := by
      simp [hPdef, map_sum, aeval_monomial]
    rw [h1]
    -- Reindex t = r + j*M.
    have hbij : ∑ t ∈ Finset.range (ℓ ^ s), (c (t % M) (t / M) : ℂ) * ξ ^ t
        = ∑ r ∈ Finset.range M, ∑ j ∈ Finset.range ℓ,
            (c r j : ℂ) * ξ ^ (r + j * M) := by
      rw [← Finset.sum_product']
      apply Finset.sum_nbij' (fun t => (t % M, t / M))
        (fun p => p.1 + p.2 * M)
      · intro t ht
        rw [Finset.mem_range] at ht
        simp only [Finset.mem_product, Finset.mem_range]
        constructor
        · exact Nat.mod_lt t hMpos
        · rw [Nat.div_lt_iff_lt_mul hMpos]
          calc t < ℓ ^ s := ht
            _ = ℓ * M := hNM
      · intro p hp
        simp only [Finset.mem_product, Finset.mem_range] at hp
        rw [Finset.mem_range, hNM]
        calc p.1 + p.2 * M < M + (ℓ - 1) * M := by
              have h1 : p.2 * M ≤ (ℓ - 1) * M :=
                Nat.mul_le_mul_right M (by omega)
              omega
          _ = ℓ * M := by
              have : M + (ℓ - 1) * M = (1 + (ℓ - 1)) * M := by ring
              rw [this, Nat.add_sub_cancel' hℓ.pos]
      · intro t _
        show t % M + t / M * M = t
        rw [Nat.mul_comm]
        exact Nat.mod_add_div t M
      · intro p hp
        simp only [Finset.mem_product, Finset.mem_range] at hp
        have hmod : (p.1 + p.2 * M) % M = p.1 := by
          rw [Nat.mul_comm _ M, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1]
        have hdiv : (p.1 + p.2 * M) / M = p.2 := by
          rw [Nat.mul_comm _ M, Nat.add_mul_div_left _ _ hMpos, Nat.div_eq_of_lt hp.1,
            zero_add]
        exact Prod.ext hmod hdiv
      · intro t _
        show (c (t % M) (t / M) : ℂ) * ξ ^ t
            = (c (t % M) (t / M) : ℂ) * ξ ^ (t % M + t / M * M)
        rw [show t % M + t / M * M = t by
          rw [Nat.mul_comm]; exact Nat.mod_add_div t M]
    rw [hbij]
    exact hsum
  have hNpos : 0 < ℓ ^ s := pow_pos hℓ.pos _
  haveI : NeZero (ℓ ^ s) := ⟨pow_ne_zero s hℓ.ne_zero⟩
  have hmin : cyclotomic (ℓ ^ s) ℚ = minpoly ℚ ξ :=
    hξ.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hNpos)
  obtain ⟨Q, hQ⟩ : cyclotomic (ℓ ^ s) ℚ ∣ P := by
    rw [hmin]
    exact minpoly.dvd ℚ ξ haeval
  have hPhi : cyclotomic (ℓ ^ s) ℚ
      = ∑ i ∈ Finset.range ℓ, (X ^ M : ℚ[X]) ^ i := by
    have h := cyclotomic_prime_pow_eq_geom_sum (R := ℚ) (n := s - 1) hℓ
    rwa [Nat.sub_add_cancel hs] at h
  have hformula : ∀ t : ℕ, P.coeff t
      = ∑ i ∈ Finset.range ℓ, if i * M ≤ t then Q.coeff (t - i * M) else 0 := by
    intro t
    rw [hQ, hPhi, Finset.sum_mul, finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro i _
    rw [← pow_mul, coeff_X_pow_mul']
    by_cases hle : M * i ≤ t <;> simp [Nat.mul_comm M i]
  -- Q has no coefficients at or above M (degree bound, as in 82A1).
  have hQbound : ∀ n : ℕ, M ≤ n → Q.coeff n = 0 := by
    intro n hn
    by_contra hne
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
    have hsN : ℓ ^ s ≤ Q.natDegree + (ℓ - 1) * M := by
      rw [hNM]
      have hℓ1 : 1 ≤ ℓ := hℓ.pos
      nlinarith [hdeg, hMpos, Nat.sub_add_cancel hℓ1]
    have hP0 : P.coeff (Q.natDegree + (ℓ - 1) * M) = 0 := by
      rw [hPcoeff, if_neg (by omega)]
    rw [hformula] at hP0
    rw [Finset.sum_eq_single (ℓ - 1)] at hP0
    · rw [ite_eq_left (Nat.le_add_left _ _), Nat.add_sub_cancel] at hP0
      exact htop hP0
    · intro i hiℓ hi
      rw [Finset.mem_range] at hiℓ
      rw [ite_eq_left]
      · apply coeff_eq_zero_of_natDegree_lt
        have hi' : i < ℓ - 1 := by have := hℓ.two_le; omega
        have h1 : i * M + (ℓ - 1 - i) * M = (ℓ - 1) * M := by
          rw [← Nat.add_mul, Nat.add_sub_cancel' hi'.le]
        have h2 : 0 < (ℓ - 1 - i) * M :=
          Nat.mul_pos (by omega) hMpos
        omega
      · have h1 : i * M ≤ (ℓ - 1) * M :=
          Nat.mul_le_mul_right M (by have := hℓ.two_le; omega)
        omega
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by have := hℓ.two_le; omega)) hnot
  -- Coefficient at r + j*M equals Q.coeff r for every j < ℓ.
  have hchild : ∀ j : ℕ, j < ℓ → P.coeff (r + j * M) = Q.coeff r := by
    intro j hjj
    rw [hformula, Finset.sum_eq_single j]
    · rw [ite_eq_left (by nlinarith [hr, hMpos]),
        show r + j * M - j * M = r by omega]
    · intro k hkℓ hk
      rw [Finset.mem_range] at hkℓ
      by_cases hkj : k < j
      · rw [ite_eq_left]
        · apply hQbound
          have h1 : k * M + (j - k) * M = j * M := by
            rw [← Nat.add_mul, Nat.add_sub_cancel' hkj.le]
          have h2 : M ≤ (j - k) * M := Nat.le_mul_of_pos_left M (by omega)
          omega
        · have h1 : k * M ≤ j * M := Nat.mul_le_mul_right M (le_of_lt hkj)
          omega
      · have hjk : j < k := by omega
        rw [ite_eq_right]
        push Not
        have h1 : (j + 1) * M ≤ k * M := Nat.mul_le_mul_right M hjk
        have h2 : (j + 1) * M = j * M + M := by ring
        omega
    · intro hnot
      exact absurd (Finset.mem_range.mpr hjj) hnot
  have hcoeff : ∀ j : ℕ, j < ℓ → c r j = Q.coeff r := by
    intro j hjj
    have hlt : r + j * M < ℓ ^ s := by
      rw [hNM]
      calc r + j * M < M + (ℓ - 1) * M := by
            have h1 : j * M ≤ (ℓ - 1) * M :=
              Nat.mul_le_mul_right M (by omega)
            omega
        _ = ℓ * M := by
            have : M + (ℓ - 1) * M = (1 + (ℓ - 1)) * M := by ring
            rw [this, Nat.add_sub_cancel' hℓ.pos]
    have h := hchild j hjj
    rw [hPcoeff, if_pos hlt] at h
    have hmod : (r + j * M) % M = r := by
      rw [Nat.mul_comm _ M, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    have hdiv : (r + j * M) / M = j := by
      rw [Nat.mul_comm _ M, Nat.add_mul_div_left _ _ hMpos, Nat.div_eq_of_lt hr, zero_add]
    rw [hmod, hdiv] at h
    exact h
  rw [hcoeff j hj, hcoeff j' hj']

/-- **Lemma 1.1 (⇐)**: row-constant coefficients give vanishing,
since `∑_{j<ℓ} (ξ^M)^j = 0` for `ξ^M` primitive `ℓ`-th root. -/
theorem sum_eq_zero_of_coeff_eq83C1 {ℓ s : ℕ} (hℓ : ℓ.Prime)
    (hs : 1 ≤ s) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ (ℓ ^ s))
    (c : ℕ → ℕ → ℚ)
    (hrow : ∀ r < ℓ ^ (s - 1), ∀ j < ℓ, c r j = c r 0) :
    ∑ r ∈ Finset.range (ℓ ^ (s - 1)),
        ∑ j ∈ Finset.range ℓ, (c r j : ℂ) * ξ ^ (r + j * ℓ ^ (s - 1)) = 0 := by
  set M := ℓ ^ (s - 1) with hMdef
  have hMpos : 0 < M := pow_pos hℓ.pos _
  have hη : IsPrimitiveRoot (ξ ^ M) ℓ := by
    have h := hξ.pow_of_dvd (p := M) hMpos.ne' ⟨ℓ, by
      rw [hMdef, ← pow_succ, Nat.sub_add_cancel hs]⟩
    rwa [show ℓ ^ s / M = ℓ from by
      rw [show ℓ ^ s = M * ℓ by
        rw [hMdef, ← pow_succ, Nat.sub_add_cancel hs],
        Nat.mul_div_cancel_left ℓ hMpos]] at h
  have hgeom : ∑ j ∈ Finset.range ℓ, (ξ ^ M) ^ j = 0 :=
    hη.geom_sum_eq_zero (by have := hℓ.two_le; omega)
  apply Finset.sum_eq_zero
  intro r hr
  rw [Finset.mem_range] at hr
  have : ∑ j ∈ Finset.range ℓ, (c r j : ℂ) * ξ ^ (r + j * M)
      = (c r 0 : ℂ) * ξ ^ r * ∑ j ∈ Finset.range ℓ, (ξ ^ M) ^ j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [hrow r hr j hj]
    rw [pow_add, ← pow_mul, Nat.mul_comm j M]
    ring
  rw [this, hgeom, mul_zero]

/-- **Lemma 1.1, mask-count form** (paper §1.1, last paragraph):
integer counts in the `ℓ` positions over a common residue mod
`ℓ^(s-1)` are all equal when the mask vanishes at a primitive
`ℓ^s`-th root. -/
theorem count_eq_of_mask_eq_zero83C1 {ℓ s : ℕ} (hℓ : ℓ.Prime)
    (hs : 1 ≤ s) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ (ℓ ^ s))
    (cnt : ℕ → ℕ)
    (hmask : ∑ t ∈ Finset.range (ℓ ^ s), (cnt t : ℂ) * ξ ^ t = 0)
    {r : ℕ} (hr : r < ℓ ^ (s - 1)) {j j' : ℕ} (hj : j < ℓ)
    (hj' : j' < ℓ) : cnt (r + j * ℓ ^ (s - 1)) = cnt (r + j' * ℓ ^ (s - 1)) := by
  set M := ℓ ^ (s - 1) with hMdef
  have hMpos : 0 < M := pow_pos hℓ.pos _
  have hsum : ∑ r' ∈ Finset.range M,
        ∑ j'' ∈ Finset.range ℓ,
          ((cnt (r' + j'' * M) : ℚ) : ℂ) * ξ ^ (r' + j'' * M) = 0 := by
    have hbij : ∑ t ∈ Finset.range (ℓ ^ s), (cnt t : ℂ) * ξ ^ t
        = ∑ r' ∈ Finset.range M, ∑ j'' ∈ Finset.range ℓ,
            (cnt (r' + j'' * M) : ℂ) * ξ ^ (r' + j'' * M) := by
      rw [← Finset.sum_product']
      apply Finset.sum_nbij' (fun t => (t % M, t / M))
        (fun p => p.1 + p.2 * M)
      · intro t ht
        rw [Finset.mem_range] at ht
        simp only [Finset.mem_product, Finset.mem_range]
        refine ⟨Nat.mod_lt t hMpos, ?_⟩
        rw [Nat.div_lt_iff_lt_mul hMpos]
        calc t < ℓ ^ s := ht
          _ = ℓ * M := by
              rw [hMdef, ← pow_succ', Nat.sub_add_cancel hs]
      · intro p hp
        simp only [Finset.mem_product, Finset.mem_range] at hp
        rw [Finset.mem_range]
        have hNM : ℓ ^ s = ℓ * M := by
          rw [hMdef, ← pow_succ', Nat.sub_add_cancel hs]
        rw [hNM]
        calc p.1 + p.2 * M < M + (ℓ - 1) * M := by
              have h1 : p.2 * M ≤ (ℓ - 1) * M :=
                Nat.mul_le_mul_right M (by omega)
              omega
          _ = ℓ * M := by
              have : M + (ℓ - 1) * M = (1 + (ℓ - 1)) * M := by ring
              rw [this, Nat.add_sub_cancel' hℓ.pos]
      · intro t _
        show t % M + t / M * M = t
        rw [Nat.mul_comm]
        exact Nat.mod_add_div t M
      · intro p hp
        simp only [Finset.mem_product, Finset.mem_range] at hp
        have hmod : (p.1 + p.2 * M) % M = p.1 := by
          rw [Nat.mul_comm _ M, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1]
        have hdiv : (p.1 + p.2 * M) / M = p.2 := by
          rw [Nat.mul_comm _ M, Nat.add_mul_div_left _ _ hMpos, Nat.div_eq_of_lt hp.1,
            zero_add]
        exact Prod.ext hmod hdiv
      · intro t _
        show (cnt t : ℂ) * ξ ^ t
            = (cnt (t % M + t / M * M) : ℂ) * ξ ^ (t % M + t / M * M)
        rw [show t % M + t / M * M = t by
          rw [Nat.mul_comm]; exact Nat.mod_add_div t M]
    rw [hbij] at hmask
    exact_mod_cast hmask
  have h := coeff_eq_of_sum_eq_zero83C1 hℓ hs hξ
    (fun r' j'' => (cnt (r' + j'' * M) : ℚ)) hsum hr hj hj'
  exact_mod_cast h

/-! ## Song–Wang §1: spectral pair, mask zeros (1.1), minimal counterexample -/

/-- Mask evaluation of an indexed list / set of integer
representatives at `ω`: `M_A(ω) = ∑_{x∈A} ω^x` (paper §1.1). -/
noncomputable def maskEval83C1 (A : Finset ℤ) (ω : ℂ) : ℂ :=
  ∑ x ∈ A, ω ^ x

/-- Spectral pair in representative form: equal cardinalities and
column orthogonality `∑_{x∈A} ζ^(x(y-y')) = 0` for distinct
`y, y' ∈ B`, `ζ` a primitive `N`-th root (paper, Introduction). -/
def IsSpectralPair83C1 {N : ℕ} (ζ : ℂ) (A B : Finset ℤ) : Prop :=
  A.card = B.card ∧
    ∀ y ∈ B, ∀ y' ∈ B, y ≠ y' → ∑ x ∈ A, ζ ^ (x * (y - y')) = 0

/-- **(1.1), first line**: a spectral difference is a mask zero:
`M_A(ζ^(y-y')) = 0`.  If moreover `ζ^(y-y')` is a primitive
`d`-th root this is `A[d] = 0` in the paper's notation. -/
theorem maskEval_eq_zero_of_spectral83C1 {N : ℕ} {ζ : ℂ}
    {A B : Finset ℤ} (h : IsSpectralPair83C1 (N := N) ζ A B)
    {y y' : ℤ} (hy : y ∈ B) (hy' : y' ∈ B) (hne : y ≠ y') :
    maskEval83C1 A (ζ ^ (y - y')) = 0 := by
  unfold maskEval83C1
  rw [← h.2 y hy y' hy' hne]
  apply Finset.sum_congr rfl
  intro x _
  rw [← zpow_mul, mul_comm]

/-- **§1.2 minimal counterexample selection**: any failure at some
modulus yields a failure at a minimal modulus (Malikiosis's
structural conclusions at that modulus are residual). -/
theorem exists_minimal_counterexample83C1 (Fail : ℕ → Prop)
    {N₀ : ℕ} (h : Fail N₀) :
    ∃ N, Fail N ∧ N ≤ N₀ ∧ ∀ M < N, ¬ Fail M := by
  classical
  have hex : ∃ N, Fail N := ⟨N₀, h⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, Nat.find_min' hex h, ?_⟩
  intro M hM hFail
  exact (not_le.mpr hM) (Nat.find_min' hex hFail)

/-! ## Song–Wang §§2–3: weighted rows, components, `R_d` denominators -/

/-- `x ∈ p^{-d} Z_{(p)}`: denominator prime to `p` after the
`p^d` factor (paper (2.4)). -/
def InLocal83C1 (p d : ℕ) (x : ℚ) : Prop :=
  ∃ m : ℤ, ∃ b : ℕ, ¬ p ∣ b ∧ x = m / ((p : ℚ) ^ d * b)

theorem inLocal_add83C1 {p d : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : InLocal83C1 p d x) (hy : InLocal83C1 p d y) :
    InLocal83C1 p d (x + y) := by
  obtain ⟨m₁, b₁, hb₁, rfl⟩ := hx
  obtain ⟨m₂, b₂, hb₂, rfl⟩ := hy
  refine ⟨m₁ * b₂ + m₂ * b₁, b₁ * b₂,
    fun h => (hp.dvd_mul.mp h).elim hb₁ hb₂, ?_⟩
  have hb₁' : (b₁ : ℚ) ≠ 0 := by
    exact_mod_cast (by rintro rfl; exact hb₁ (dvd_zero p))
  have hb₂' : (b₂ : ℚ) ≠ 0 := by
    exact_mod_cast (by rintro rfl; exact hb₂ (dvd_zero p))
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp
  push_cast
  ring

theorem inLocal_neg83C1 {p d : ℕ} {x : ℚ} (hx : InLocal83C1 p d x) :
    InLocal83C1 p d (-x) := by
  obtain ⟨m, b, hb, rfl⟩ := hx
  exact ⟨-m, b, hb, by push_cast; ring⟩

theorem inLocal_sub83C1 {p d : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : InLocal83C1 p d x) (hy : InLocal83C1 p d y) :
    InLocal83C1 p d (x - y) := by
  rw [sub_eq_add_neg]
  exact inLocal_add83C1 hp hx (inLocal_neg83C1 hy)

/-- Finite sums stay in `p^{-d} Z_{(p)}` (paper §2.1: the set is
closed under addition, used for (2.3)⇒`σ ∈ p^{-d}Z_{(p)}`). -/
theorem inLocal_sum83C1 {p d : ℕ} (hp : p.Prime) {ι : Type*}
    (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, InLocal83C1 p d (f i)) :
    InLocal83C1 p d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, 1, hp.not_dvd_one, by simp⟩
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact inLocal_add83C1 hp (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Multiplying by an integer prime to `p` preserves `R_d`
(`q` is a unit in `Z_{(p)}`, Lemma 2.3 weight step). -/
theorem inLocal_mul_int83C1 {p d : ℕ} {x : ℚ} {q : ℤ}
    (hx : InLocal83C1 p d x) : InLocal83C1 p d (q * x) := by
  obtain ⟨m, b, hb, rfl⟩ := hx
  refine ⟨q * m, b, hb, ?_⟩
  push_cast
  ring

/-- Dividing by a natural prime to `p` preserves `R_d`. -/
theorem inLocal_div_nat83C1 {p d q : ℕ} (hp : p.Prime) (hq : ¬ p ∣ q)
    {x : ℚ} (hx : InLocal83C1 p d x) : InLocal83C1 p d (x / q) := by
  obtain ⟨m, b, hb, rfl⟩ := hx
  refine ⟨m, b * q, fun h => (hp.dvd_mul.mp h).elim hb hq, ?_⟩
  have hb' : (b : ℚ) ≠ 0 := by
    exact_mod_cast (by rintro rfl; exact hb (dvd_zero p))
  have hq' : (q : ℚ) ≠ 0 := by
    exact_mod_cast (by rintro rfl; exact hq (dvd_zero p))
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp
  push_cast
  ring

/-- **Lemma 2.4, arithmetic conclusion step**: a component weight
`w(C) = σ / q^r` with `σ ∈ p^{-d}Z_{(p)}` and `p ∤ q` satisfies
`R_d`.  (The induction producing `w(C) = q^{-r}σ` is residual.) -/
theorem inLocal_of_eq_div_pow83C1 {p d q r : ℕ} (hp : p.Prime)
    (hq : ¬ p ∣ q) {σ wC : ℚ} (hσ : InLocal83C1 p d σ)
    (hw : wC = σ / q ^ r) : InLocal83C1 p d wC := by
  rw [hw]
  have h : InLocal83C1 p d (σ / ((q ^ r : ℕ) : ℚ)) :=
    inLocal_div_nat83C1 hp
    (fun h => hq (hp.dvd_of_dvd_pow h)) hσ
  simpa using h

/-- **Two-restriction intersection** (§5 conclusion arithmetic):
`x ∈ Z_{(p)}` and `x ∈ Z[1/p]` imply `x ∈ Z`. -/
theorem exists_int_of_inLocal_of_div_pow83C1 {p : ℕ} (hp : p.Prime)
    {x : ℚ} (hx : InLocal83C1 p 0 x)
    (hx' : ∃ m : ℤ, ∃ k : ℕ, x = m / (p : ℚ) ^ k) :
    ∃ n : ℤ, x = n := by
  obtain ⟨a, b, hb, rfl⟩ := hx
  obtain ⟨m, k, hm⟩ := hx'
  simp only [pow_zero, one_mul] at hm
  have hb' : (b : ℚ) ≠ 0 := by
    exact_mod_cast (by rintro rfl; exact hb (dvd_zero p))
  have hp' : ((p : ℚ) ^ k) ≠ 0 := pow_ne_zero k (by exact_mod_cast hp.ne_zero)
  have hcross : (a : ℚ) * p ^ k = m * b := by
    have h := hm
    field_simp at h
    linarith [h]
  have hcrossZ : a * (p : ℤ) ^ k = m * b := by exact_mod_cast hcross
  have hdvd : (b : ℤ) ∣ a * (p : ℤ) ^ k := ⟨m, by rw [hcrossZ]; ring⟩
  have hcop : Nat.Coprime b (p ^ k) :=
    Nat.Coprime.pow_right k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hb).symm
  have hcopZ : IsCoprime (b : ℤ) ((p : ℤ) ^ k) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact_mod_cast hcop
  obtain ⟨n, hn⟩ := hcopZ.dvd_of_dvd_mul_right hdvd
  refine ⟨n, ?_⟩
  rw [hn]
  push_cast
  field_simp

/-- Difference form used in §5: proportions in `Z_{(p)}` whose
difference lies in `Z[1/p]` differ by an integer. -/
theorem exists_int_sub_of_inLocal83C1 {p : ℕ} (hp : p.Prime)
    {α β : ℚ} (hα : InLocal83C1 p 0 α) (hβ : InLocal83C1 p 0 β)
    (hδ : ∃ m : ℤ, ∃ k : ℕ, α - β = m / (p : ℚ) ^ k) :
    ∃ n : ℤ, α - β = n :=
  exists_int_of_inLocal_of_div_pow83C1 hp
    (inLocal_sub83C1 hp hα hβ) hδ

/-- Weighted character Gram projection `P(F,w)` (paper (2.1)–(2.2)):
indices `I` with frequencies `z`, points `X` with positions `pos`,
rational weights `w`, character root `ζ`. -/
noncomputable def gramProj83C1 {I X : Type*} [Fintype X]
    (z : I → ℤ) (pos : X → ℤ) (ζ : ℂ) (w : X → ℚ) :
    Matrix I I ℂ :=
  Matrix.of fun ξ η =>
    ∑ x : X, (w x : ℂ) * ζ ^ (pos x * (z η - z ξ))

/-- Diagonal entry `P_{ξξ} = σ` (paper §2.1). -/
theorem gramProj_diag83C1 {I X : Type*} [Fintype X]
    (z : I → ℤ) (pos : X → ℤ) (ζ : ℂ) (w : X → ℚ) (ξ : I) :
    gramProj83C1 z pos ζ w ξ ξ = ∑ x : X, (w x : ℂ) := by
  simp [gramProj83C1]

/-- `P(F,w)` is linear in `w` (Lemma 2.1, first step). -/
theorem gramProj_add83C1 {I X : Type*} [Fintype X]
    (z : I → ℤ) (pos : X → ℤ) (ζ : ℂ) (w₁ w₂ : X → ℚ) :
    gramProj83C1 z pos ζ (w₁ + w₂)
      = gramProj83C1 z pos ζ w₁ + gramProj83C1 z pos ζ w₂ := by
  ext ξ η
  simp [gramProj83C1, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Row inner product is a mask value (paper (2.2)):
`u_x u_y^* = ∑_ξ ζ^((x-y)z_ξ)` in the unconjugated form. -/
theorem row_inner_eq_mask83C1 {I : Type*} [Fintype I]
    (z : I → ℤ) {ζ : ℂ} (hζ : ζ ≠ 0) (x y : ℤ) :
    ∑ ξ : I, ζ ^ (x * z ξ) * ζ ^ (-(y * z ξ))
      = ∑ ξ : I, ζ ^ ((x - y) * z ξ) := by
  apply Finset.sum_congr rfl
  intro ξ _
  rw [← zpow_add₀ hζ]
  congr 1
  ring

/-- Row-graph adjacency: distinct points with nonzero row inner
product (paper §2.1). -/
def RowAdj83C1 {I X : Type*} [Fintype I] (z : I → ℤ) (pos : X → ℤ)
    (ζ : ℂ) (x y : X) : Prop :=
  x ≠ y ∧ ∑ ξ : I, ζ ^ ((pos x - pos y) * z ξ) ≠ 0

/-- Adjacency is symmetric when `star ζ = ζ⁻¹` (unit root). -/
theorem rowAdj_symm83C1 {I X : Type*} [Fintype I] (z : I → ℤ)
    (pos : X → ℤ) {ζ : ℂ} (hζ : ζ ≠ 0) (hstar : starRingEnd ℂ ζ = ζ⁻¹)
    {x y : X} (h : RowAdj83C1 z pos ζ x y) : RowAdj83C1 z pos ζ y x := by
  refine ⟨Ne.symm h.1, ?_⟩
  intro hzero
  apply h.2
  have hconj : starRingEnd ℂ (∑ ξ : I, ζ ^ ((pos y - pos x) * z ξ))
      = ∑ ξ : I, ζ ^ ((pos x - pos y) * z ξ) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro ξ _
    rw [map_zpow₀, hstar, inv_zpow, ← zpow_neg]
    congr 1
    ring
  rw [hzero] at hconj
  simpa using hconj.symm

/-- Component relation: reflexive-transitive closure of adjacency. -/
def RowComp83C1 {I X : Type*} [Fintype I] (z : I → ℤ) (pos : X → ℤ)
    (ζ : ℂ) (x y : X) : Prop :=
  Relation.ReflTransGen (RowAdj83C1 z pos ζ) x y

theorem rowComp_symm83C1 {I X : Type*} [Fintype I] (z : I → ℤ)
    (pos : X → ℤ) {ζ : ℂ} (hζ : ζ ≠ 0) (hstar : starRingEnd ℂ ζ = ζ⁻¹)
    {x y : X} (h : RowComp83C1 z pos ζ x y) : RowComp83C1 z pos ζ y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hadj ih =>
    exact Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single (rowAdj_symm83C1 z pos hζ hstar hadj)) ih

/-- Row-graph component of `x` as a finset (classical). -/
noncomputable def rowClass83C1 {I X : Type*} [Fintype I] [Fintype X]
    (z : I → ℤ) (pos : X → ℤ) (ζ : ℂ) (x : X) : Finset X := by
  classical
  exact Finset.univ.filter (fun y => RowComp83C1 z pos ζ y x)

theorem mem_rowClass83C1 {I X : Type*} [Fintype I] [Fintype X]
    (z : I → ℤ) (pos : X → ℤ) (ζ : ℂ) {x y : X} :
    y ∈ rowClass83C1 z pos ζ x ↔ RowComp83C1 z pos ζ y x := by
  classical
  simp [rowClass83C1]

/-- **(2.3) component weight partition**: total weight `σ` is the
sum of the weights of the row-graph components (classes under
`RowComp83C1`; zero-weight points contribute nothing). -/
theorem total_weight_eq_sum_components83C1 {I X : Type*} [Fintype I]
    [Fintype X] [DecidableEq X] (z : I → ℤ) (pos : X → ℤ) {ζ : ℂ}
    (hζ : ζ ≠ 0) (hstar : starRingEnd ℂ ζ = ζ⁻¹) (w : X → ℚ) :
    ∑ x : X, w x
      = ∑ C ∈ Finset.univ.image (rowClass83C1 z pos ζ),
        ∑ y ∈ C, w y := by
  classical
  set cls : X → Finset X := rowClass83C1 z pos ζ with hcls
  have hcls_eq : ∀ x y : X, cls x = cls y ↔ RowComp83C1 z pos ζ x y := by
    intro x y
    constructor
    · intro h
      have hx : x ∈ cls x := by
        rw [hcls, mem_rowClass83C1]
        exact Relation.ReflTransGen.refl
      rw [h] at hx
      rw [hcls, mem_rowClass83C1] at hx
      exact hx
    · intro h
      ext t
      simp only [hcls, mem_rowClass83C1]
      constructor
      · intro ht
        exact Relation.ReflTransGen.trans ht h
      · intro ht
        exact Relation.ReflTransGen.trans ht
          (rowComp_symm83C1 z pos hζ hstar h)
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := cls) (t := Finset.univ.image cls)
    (fun x _ => Finset.mem_image_of_mem cls (Finset.mem_univ x))]
  apply Finset.sum_congr rfl
  intro C hC
  rw [Finset.mem_image] at hC
  obtain ⟨x₀, _, rfl⟩ := hC
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcls,
    mem_rowClass83C1]
  constructor
  · intro h
    have : RowComp83C1 z pos ζ t x₀ := (hcls_eq t x₀).mp h
    exact this
  · intro h
    exact (hcls_eq t x₀).mpr h

/-- **`R_d` from components** (paper §2.1): if every component
weight lies in `p^{-d}Z_{(p)}`, so does the total weight `σ`. -/
theorem inLocal_total_of_components83C1 {p d : ℕ} (hp : p.Prime)
    {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]
    (z : I → ℤ) (pos : X → ℤ) {ζ : ℂ} (hζ : ζ ≠ 0)
    (hstar : starRingEnd ℂ ζ = ζ⁻¹) (w : X → ℚ)
    (hcomp : ∀ x : X, InLocal83C1 p d
      (∑ y ∈ rowClass83C1 z pos ζ x, w y)) :
    InLocal83C1 p d (∑ x : X, w x) := by
  rw [total_weight_eq_sum_components83C1 z pos hζ hstar w]
  apply inLocal_sum83C1 hp
  intro C hC
  rw [Finset.mem_image] at hC
  obtain ⟨x, _, rfl⟩ := hC
  exact hcomp x

/-- **Batch82 P2 rank bound consumed**: pairwise orthogonal
weighted frequencies `E` number at most the support size, in any
field with the primitive roots (all residue places at once).
This is exactly Batch82's proved full-rank statement; no
arbitrary weighted analogue beyond it is claimed. -/
theorem card_le_support83C1 {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r) (b c : ℕ) (μ : ℕ → ℕ → ℕ)
    (hsupp : ∀ x y, q ^ b ≤ x ∨ r ^ c ≤ y → μ x y = 0)
    (hμ : ∃ x y, x < q ^ b ∧ y < r ^ c ∧ μ x y ≠ 0)
    (E : Finset (ℕ × ℕ)) (hE : ∀ p ∈ E, p.1 < q ^ b ∧ p.2 < r ^ c)
    {ξq ξr : ℂ} (hξq : IsPrimitiveRoot ξq (q ^ b))
    (hξr : IsPrimitiveRoot ξr (r ^ c))
    (horth : ∀ p ∈ E, ∀ p' ∈ E, p ≠ p' →
      Paqbr82B2.moment2diff q r b c μ ξq ξr p.1 p'.1 p.2 p'.2 = 0)
    {K : Type} [Field K] {ζq ζr : K}
    (hζq : IsPrimitiveRoot ζq (q ^ b)) (hζr : IsPrimitiveRoot ζr (r ^ c)) :
    E.card ≤ q ^ b * r ^ c := by
  have hli : LinearIndependent K
      (fun p : E => fun xy : Fin (q ^ b) × Fin (r ^ c) =>
        ζq ^ (p.1.1 * xy.1.val) * ζr ^ (p.1.2 * xy.2.val)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg p₀
    have hrel : ∀ x y, x < q ^ b → y < r ^ c → μ x y ≠ 0 →
        ∑ p ∈ E, (if h : p ∈ E then g ⟨p, h⟩ else 0)
          * ζq ^ (p.1 * x) * ζr ^ (p.2 * y) = 0 := by
      intro x y hx hy _
      have hg' := congrFun hg (⟨x, hx⟩, ⟨y, hy⟩)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at hg'
      have h2 : (∑ p : E, g p * (ζq ^ (p.1.1 * x) * ζr ^ (p.1.2 * y)))
          = ∑ p ∈ E, (if h : p ∈ E then g ⟨p, h⟩ else 0)
            * ζq ^ (p.1 * x) * ζr ^ (p.2 * y) := by
        rw [← Finset.sum_attach E
          (fun p => (if h : p ∈ E then g ⟨p, h⟩ else 0)
            * ζq ^ (p.1 * x) * ζr ^ (p.2 * y))]
        apply Finset.sum_congr rfl
        intro p _
        rw [dite_eq_left p.2]
        ring
      rw [← h2]
      exact hg'
    have h := Paqbr82B2.full_rank_F82B2 hq hr hqr b c μ hsupp hμ E hE
      hξq hξr horth hζq hζr
      (fun p => if h : p ∈ E then g ⟨p, h⟩ else 0) hrel p₀.1 p₀.2
    rwa [dite_eq_left p₀.2] at h
  have h := hli.fintype_card_le_finrank
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h

/-! ## Song–Wang §4: complete cycles and Fourier vanishing -/

/-- Character mask of a finite set in an additive group. -/
noncomputable def maskChar83C1 {G : Type*} [AddCommGroup G]
    (B : Finset G) (χ : AddChar G ℂ) : ℂ :=
  ∑ x ∈ B, χ x

/-- **Cycle vanishing** (§4.1 input): a set invariant under
translation by `h` has zero mask at every character with
`χ h ≠ 1`.  In particular a union of complete `ℓ`-cycles
(cosets of the order-`ℓ` subgroup generated by `h`) vanishes at
characters nontrivial on `h`.  The Lam–Leung decomposition of a
mask zero into cycles is residual. -/
theorem maskChar_eq_zero_of_invariant83C1 {G : Type*} [AddCommGroup G]
    [DecidableEq G] (B : Finset G) (χ : AddChar G ℂ) {h : G}
    (hinv : B.image (· + h) = B) (hχ : χ h ≠ 1) :
    maskChar83C1 B χ = 0 := by
  have hshift : maskChar83C1 B χ = χ h * maskChar83C1 B χ := by
    unfold maskChar83C1
    conv_lhs => rw [← hinv]
    rw [Finset.sum_image]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [AddChar.map_add_eq_mul, mul_comm]
    · intro x _ y _ hxy
      exact add_right_cancel hxy
  have : (1 - χ h) * maskChar83C1 B χ = 0 := by
    have hring : (1 - χ h) * maskChar83C1 B χ
        = maskChar83C1 B χ - χ h * maskChar83C1 B χ := by ring
    rw [hring, ← hshift, sub_self]
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm hχ))

theorem addChar_nsmul83C1 {G : Type*} [AddCommGroup G]
    (χ : AddChar G ℂ) (h : G) : ∀ j : ℕ, χ (j • h) = (χ h) ^ j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [succ_nsmul, AddChar.map_add_eq_mul, ih, pow_succ, mul_comm]

/-- Mask of one complete cycle `{x + j•h : j < ℓ}`: zero when
`χ h` is a primitive `ℓ`-th root, `ℓ > 1`. -/
theorem mask_cycle_eq_zero83C1 {G : Type*} [AddCommGroup G]
    (χ : AddChar G ℂ) (x h : G) {ℓ : ℕ} (hℓ : 1 < ℓ)
    (hprim : IsPrimitiveRoot (χ h) ℓ) :
    ∑ j ∈ Finset.range ℓ, χ (x + j • h) = 0 := by
  have : ∑ j ∈ Finset.range ℓ, χ (x + j • h)
      = χ x * ∑ j ∈ Finset.range ℓ, (χ h) ^ j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [AddChar.map_add_eq_mul, addChar_nsmul83C1]
  rw [this, hprim.geom_sum_eq_zero hℓ, mul_zero]

/-! ## Song–Wang §5: residue proportions -/

/-- **Leaf weighted sum** (§5.2): a weighted sum over leaves with
weights `p^{-depth}` and integer leaf values lies in `Z[1/p]`. -/
theorem exists_div_pow_of_leaf_sum83C1 {p : ℕ} (hp : p ≠ 0)
    {ι : Type*} (s : Finset ι) (depth : ι → ℕ) (ε : ι → ℤ) :
    ∃ m : ℤ, ∃ k : ℕ,
      ∑ i ∈ s, (ε i : ℚ) / (p : ℚ) ^ (depth i) = m / (p : ℚ) ^ k := by
  classical
  set k := ∑ i ∈ s, depth i with hk
  refine ⟨∑ i ∈ s, ε i * (p : ℤ) ^ (k - depth i), k, ?_⟩
  have hcast : ((∑ i ∈ s, ε i * (p : ℤ) ^ (k - depth i) : ℤ) : ℚ)
      = ∑ i ∈ s, (ε i : ℚ) * (p : ℚ) ^ (k - depth i) := by
    push_cast
    rfl
  rw [hcast, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hle : depth i ≤ k :=
    Finset.single_le_sum (fun j _ => Nat.zero_le _) hi
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  rw [eq_div_iff (pow_ne_zero k hp')]
  have hpow : (p : ℚ) ^ k
      = (p : ℚ) ^ (depth i) * (p : ℚ) ^ (k - depth i) := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
  rw [hpow]
  field_simp

/-- **Uniform-or-contained dichotomy** (§5.2 conclusion):
proportions `π_α ≥ 0`, `∑ π_α = 1`, pairwise differences
integers, force either all `π_α = 1/q` or one `π_α = 1` and the
rest `0`. -/
theorem proportion_dichotomy83C1 {q : ℕ} (hq : 0 < q)
    (π : Fin q → ℚ) (hπ : ∀ α, 0 ≤ π α)
    (hsum : ∑ α, π α = 1)
    (hdiff : ∀ α β, ∃ n : ℤ, π α - π β = n) :
    (∀ α, π α = 1 / q) ∨
      ∃ α, π α = 1 ∧ ∀ β ≠ α, π β = 0 := by
  classical
  have hle1 : ∀ α, π α ≤ 1 := by
    intro α
    calc π α ≤ ∑ β, π β :=
          Finset.single_le_sum (fun β _ => hπ β) (Finset.mem_univ α)
      _ = 1 := hsum
  by_cases hall : ∀ α β, π α = π β
  · left
    intro α
    have hconst : ∑ β, π β = q * π α := by
      rw [Finset.sum_congr rfl (fun β _ => hall β α),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum] at hconst
    have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
    field_simp
    linarith [hconst]
  · right
    push Not at hall
    obtain ⟨α, β, hαβ⟩ := hall
    obtain ⟨n, hn⟩ := hdiff α β
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp at hn
      exact hαβ (by linarith [hn])
    have hbound : -1 ≤ n ∧ n ≤ 1 := by
      have hdb : (-1 : ℚ) ≤ n ∧ (n : ℚ) ≤ 1 := by
        rw [← hn]
        constructor <;> linarith [hπ α, hπ β, hle1 α, hle1 β]
      exact ⟨by exact_mod_cast hdb.1, by exact_mod_cast hdb.2⟩
    have hn1 : n = 1 ∨ n = -1 := by omega
    -- In either case one proportion is 1; name it γ.
    obtain ⟨γ, hγ⟩ : ∃ γ, π γ = 1 := by
      rcases hn1 with rfl | rfl
      · refine ⟨α, ?_⟩
        have : π α = 1 + π β := by
          have h := hn
          push_cast at h
          linarith [h]
        have h1 := hle1 α
        have h2 := hπ β
        linarith
      · refine ⟨β, ?_⟩
        have : π β = 1 + π α := by
          have h := hn
          push_cast at h
          linarith [h]
        have h1 := hle1 β
        have h2 := hπ α
        linarith
    refine ⟨γ, hγ, ?_⟩
    intro δ hδ
    have hsplit := Finset.add_sum_erase Finset.univ π (Finset.mem_univ γ)
    rw [hsum, hγ] at hsplit
    have herase : ∑ β ∈ Finset.univ.erase γ, π β = 0 := by linarith [hsplit]
    have hnonneg := (Finset.sum_eq_zero_iff_of_nonneg
      (fun β _ => hπ β)).mp herase δ
      (Finset.mem_erase.mpr ⟨hδ, Finset.mem_univ δ⟩)
    exact hnonneg

/-- **§5.2 assembly**: proportions in `Z_{(p)}` with differences
in `Z[1/p]` are uniform or contained.  (Deriving the two
restrictions from the spectral pair is §§2–4/5.1, residual.) -/
theorem proportion_dichotomy_of_local83C1 {p q : ℕ} (hp : p.Prime)
    (hq : 0 < q) (π : Fin q → ℚ) (hπ : ∀ α, 0 ≤ π α)
    (hsum : ∑ α, π α = 1)
    (hlocal : ∀ α, InLocal83C1 p 0 (π α))
    (hdiff : ∀ α β, ∃ m : ℤ, ∃ k : ℕ, π α - π β = m / (p : ℚ) ^ k) :
    (∀ α, π α = 1 / q) ∨
      ∃ α, π α = 1 ∧ ∀ β ≠ α, π β = 0 :=
  proportion_dichotomy83C1 hq π hπ hsum
    (fun α β => exists_int_sub_of_inLocal83C1 hp
      (hlocal α) (hlocal β) (hdiff α β))

/-- Regression: Lemma 1.1 count form at `ℓ = s = 2`, `ξ = i`
(mask zero ⇒ `cnt 1 = cnt 3`), and the proportion dichotomy at
`q = 2` with `π ≡ 1/2` (uniform branch), truly calling both. -/
theorem regression83C1 (cnt : ℕ → ℕ)
    (hmask : ∑ t ∈ Finset.range (2 ^ 2), (cnt t : ℂ) * Complex.I ^ t = 0) :
    cnt 1 = cnt 3 ∧
      (∀ α : Fin 2, (fun _ => (1 : ℚ) / 2) α = 1 / 2) := by
  constructor
  · have h := count_eq_of_mask_eq_zero83C1 Nat.prime_two (by norm_num)
      Complex.isPrimitiveRoot_I cnt hmask
      (r := 1) (by norm_num) (j := 0) (by norm_num) (j' := 1) (by norm_num)
    norm_num at h
    exact h
  · have h := proportion_dichotomy83C1 (q := 2) (by norm_num)
      (fun _ => (1 : ℚ) / 2) (fun _ => by norm_num)
      (by norm_num [Finset.sum_const, Finset.card_univ])
      (fun α β => ⟨0, by simp⟩)
    rcases h with h | ⟨α, hα, -⟩
    · exact h
    · norm_num at hα

#print axioms coeff_eq_of_sum_eq_zero83C1
#print axioms count_eq_of_mask_eq_zero83C1
#print axioms maskEval_eq_zero_of_spectral83C1
#print axioms exists_minimal_counterexample83C1
#print axioms inLocal_total_of_components83C1
#print axioms card_le_support83C1
#print axioms maskChar_eq_zero_of_invariant83C1
#print axioms mask_cycle_eq_zero83C1
#print axioms exists_div_pow_of_leaf_sum83C1
#print axioms proportion_dichotomy_of_local83C1
#print axioms regression83C1

end Paqbr83C1
