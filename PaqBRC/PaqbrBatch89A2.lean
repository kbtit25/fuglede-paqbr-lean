module

public import Mathlib
public import PaqBRC.PaqbrBatch88A1
public import PaqBRC.PaqbrBatch88A2
public import PaqBRC.PaqbrBatch88A3

@[expose] public section

/-!
# Batch89 A2: Malikiosis R7 exact layer (Lemma 10.2 equidistribution
# production + Lemma 5.6), Proposition 8.2 primitivity and
# Proposition 8.4 exclusivity at a divisibility-minimal modulus

Dispatch: batch89 line A2.  Sources: Malikiosis, *On the structure
of spectral and tiling subsets of cyclic groups*, Forum Math.
Sigma 10:e23 (2022), arXiv:2005.05800 (numbering his);
Song–Wang arXiv:2611.38476v1 §1.2 mask notation via 87A2
(`mask87 X s t = X[p^s q^t]`, CRT coordinates
`ZMod (p^a) × ZMod (q^b)`, distinct primes `p q`, either may be
`2`).  This module closes residual R7 of 88A3 (Lemma 5.6 mixed
differences for Proposition 10.4) by *producing* the
equidistribution hypothesis of 88A1's Lemma 5.6 from the
maximal-layer mask zeros (the scaled Lemma 10.2 step), and proves
Proposition 8.2 (both shores primitive at a minimal modulus) and
Proposition 8.4 (the nontiling shore is not exclusively a union
of `p`- or `q`-cycles) by explicit coset / cycle-quotient descent
to the smaller modulus, consuming 87A1 minimality, the 87A3
prime-power boundary, 88A1 Lemma 5.6 / cycle vanishing, 88A2
Lemma 10.2 / one-sided spectral criterion, and 88A3's Lemma 5.4
trichotomy.  No new supply `Prop` is introduced; every remaining
input is a literal hypothesis identified with its source lemma.
`hTwoPrimary'` is NOT proved here; PAQBR is not unconditional.

## What is proved here

* **Equidistribution production (scaled Lemma 10.2)**
  (`equidistQ_of_mask_zeros89`, `equidistP_of_mask_zeros89`):
  if `mask87 X s b = 0` for every `s ≤ a - m - 1` (`m < a`),
  then `EquidistQ88A1 X m` — the count form of
  "`p^(m+1) · X` is a union of `q`-cycles as a multiset".
  Proof: aggregate `X` over the first-coordinate prefix
  mod `p^(a-m-1)`; the aggregated Fourier transform at
  `(α, η)` is `fourier2 X ((p^(m+1) α.val), η)`, which
  vanishes whenever `η` is a unit (level `b` on the `q`-axis
  and level `≤ a-m-1` on the `p`-axis, by the mask zeros and
  Galois/unit invariance); weighted Fourier inversion then
  shows the aggregated count depends only on the second
  coordinate mod `q^(b-1)`, i.e. is independent of the top
  `q`-digit.  Symmetric form by axis swap.
* **R7 / Proposition 10.4 mixed zeros**
  (`mask_eq_zero_exact_layer89`, `mask_eq_zero_exact_layer_swap89`,
  `prop104_mixed_zero89`, `prop104_mixed_zero_swap89`): at the
  maximal layer `m = m_p(B)` (produced by 87A2 `exists_m87`
  from `¬ qCycleUnion87 B` and `B[q^b] = 0`, both literal
  inputs), a spectral pair `(A, B)` satisfies
  `A[p^(m+1) q] = 0`; symmetrically `A[p q^(m_q(B)+1)] = 0`
  from `¬ pCycleUnion87 B` and `B[p^a] = 0`.  This is exactly
  the Lemma 5.6 consumption in Malikiosis's proof of
  Proposition 10.4, with the equidistribution input now
  derived, not assumed.
* **Coset descent** (`exists_descent_of_inPCoset89`): if a
  spectral pair `(X, Y)` has `X` contained in a `p`-coset
  (88A3 `InPCoset88A3`), there is a spectral pair
  `(X', Y')` in `ZMod (p^(a-1)) × ZMod (q^b)` with the same
  cardinalities, and tiling of either descended shore lifts
  to tiling of the corresponding original shore.  `X'` is
  the divided coset, `Y'` the projected mate (projection is
  injective because a collision would give a pure order-`p`
  difference in `Y`, forcing `X[p] = 0`, contradicting the
  coset mask nonvanishing).  Symmetric `q`-coset form by swap.
* **Proposition 8.2** (`primitive_of_minimal89`): at a
  modulus minimal in the 87A1 sense (every nonempty spectral
  pair at smaller exponent sum `a'+b'`, `a', b' ≥ 1`, tiles
  on both shores; exponent-zero boundary from 87A3), a
  nonempty nontiling spectral shore `A` and its mate `B` are
  both primitive (87A1 `Primitive2`).  Via the 88A3
  trichotomy and coset descent: a coset alternative descends
  to a smaller spectral pair, both of whose shores tile,
  and either tiling lifts back — for `A` directly, for `B`
  through the projected mate.
* **Cycle-quotient descent + Proposition 8.4**
  (`exists_descent_of_pCycleUnion89`,
  `not_exclusive_of_minimal89`): if `X` is exclusively a
  union of `p`-cycles, projecting the first coordinate
  mod `p^(a-1)` gives `X'` with `p ∣ |X|`, `|X'| = |X|/p`,
  and the sub-spectrum `{y ∈ Y : p ∣ y.1.val}` divided by
  `p` is a spectrum of `X'` (its cardinality is `|Y|/p`
  because `Y[p] = 0`, from the pure order-`p` difference in
  `X`); tiling of `X'` lifts to tiling of `X`.  Hence at a
  minimal modulus the nontiling shore `A` is not exclusively
  `p`- or `q`-cycles (Proposition 8.4).  Exclusivity of the
  *mate* `B` is Malikiosis Corollary 10.8 and is NOT proved
  here (it needs mate nontiling, 88A3 residual R1).

## Residuals (exact, NOT assumed)

* `B[q^b] = 0`, `B[p^a] = 0` and mate non-exclusivity
  (`¬ qCycleUnion87 B`, `¬ pCycleUnion87 B`) remain literal
  inputs of the Proposition 10.4 packages (Theorem 10.9(2)/(3)
  for the mate; Corollary 10.8 / R1).
* Lemma 10.3 (10.4)/(10.5) comparison and the rest of
  Theorem 10.9 are other lines; nothing here assumes them.
-/

namespace Paqbr89A2

open Finset

/-! ## Cross-modulus character identity and weighted inversion -/

/-- Cross-modulus character identity at prime-power levels:
the standard character at `m` modulo `ℓ^e` equals that at
`ℓ^(a-e) * m` modulo `ℓ^a` (`e ≤ a`).  Generalises 86B1's
one-step `stdAddChar_cast_divQ86B1`. -/
theorem stdAddChar_cast_pow89 {ℓ a e : ℕ} [NeZero (ℓ ^ a)]
    [NeZero (ℓ ^ e)] (hℓ : 0 < ℓ) (he : e ≤ a) (m : ℕ) :
    ZMod.stdAddChar ((m : ℕ) : ZMod (ℓ ^ e))
      = ZMod.stdAddChar (((ℓ ^ (a - e) * m : ℕ)) : ZMod (ℓ ^ a)) := by
  have hpow : (ℓ : ℂ) ^ a = ℓ ^ (a - e) * (ℓ : ℂ) ^ e := by
    rw [← pow_add, Nat.sub_add_cancel he]
  have e1 : ((m : ℕ) : ZMod (ℓ ^ e)) = ((m : ℤ) : ZMod (ℓ ^ e)) := by
    simp
  have e2 : (((ℓ ^ (a - e) * m : ℕ)) : ZMod (ℓ ^ a))
      = (((ℓ ^ (a - e) * m : ℕ) : ℤ) : ZMod (ℓ ^ a)) := by
    push_cast; ring
  rw [e1, e2, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  rw [hpow]
  field_simp [show (ℓ : ℂ) ≠ 0 by exact_mod_cast hℓ.ne']

/-- Weighted Fourier inversion on `ZMod m × ZMod n`: for
`f : ZMod m × ZMod n → ℂ` with transform
`F ξ = ∑ w, f w * char2 w ξ`, one has
`∑ ξ, F ξ * char2 (-z) ξ = (m * n) * f z`.  Generalises
87A2's indicator inversion `sum_fourier2_mul_char2_neg87`. -/
theorem sum_transform_mul_char2_neg89 {m n : ℕ} [NeZero m]
    [NeZero n] (f : ZMod m × ZMod n → ℂ)
    (z : ZMod m × ZMod n) :
    ∑ ξ : ZMod m × ZMod n,
        (∑ w : ZMod m × ZMod n, f w * Paqbr83C3.char2 w ξ)
          * Paqbr83C3.char2 (-z) ξ
      = (m * n : ℂ) * f z := by
  classical
  rw [Finset.sum_congr rfl (fun ξ _ => Finset.sum_mul _ _ _),
    Finset.sum_comm]
  have hinner : ∀ w : ZMod m × ZMod n,
      ∑ ξ : ZMod m × ZMod n,
          f w * Paqbr83C3.char2 w ξ * Paqbr83C3.char2 (-z) ξ
        = f w * (if w = z then (m * n : ℂ) else 0) := by
    intro w
    rw [Finset.sum_congr rfl (fun ξ _ => by ring :
      ∀ ξ ∈ Finset.univ, f w * Paqbr83C3.char2 w ξ
          * Paqbr83C3.char2 (-z) ξ
        = f w * (Paqbr83C3.char2 w ξ
          * Paqbr83C3.char2 (-z) ξ)), ← Finset.mul_sum]
    congr 1
    have hterm : ∀ ξ : ZMod m × ZMod n,
        Paqbr83C3.char2 w ξ * Paqbr83C3.char2 (-z) ξ
          = Paqbr83C3.char2 (w - z) ξ := by
      intro ξ
      have h := Paqbr86C1.char2_add_left86C1 w (-z) ξ
      rw [show w + (-z) = w - z from by abel] at h
      exact h.symm
    rw [Finset.sum_congr rfl (fun ξ _ => hterm ξ),
      Paqbr87A2.sum_char2_87]
    by_cases hwz : w = z
    · rw [ite_eq_left hwz, ite_eq_left (by rw [hwz, sub_self])]
    · rw [ite_eq_right hwz,
        ite_eq_right (fun h => hwz (eq_of_sub_eq_zero h))]
  rw [Finset.sum_congr rfl (fun w _ => hinner w),
    Finset.sum_eq_single z
      (fun w _ hwz => by rw [ite_eq_right hwz, mul_zero])
      (fun h => absurd (Finset.mem_univ z) h),
    ite_eq_left rfl]
  ring

/-! ## Aggregated counts and their transform -/

/-- Aggregated count of `X` over the first-coordinate prefix
mod `p^e`: `aggCount89 X e (g, y)` counts points of `X` with
`x.1.val % p^e = g.val` and `x.2 = y`, as a complex number. -/
noncomputable def aggCount89 {p q a b : ℕ} [NeZero (p ^ a)]
    [NeZero (q ^ b)] (X : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (e : ℕ) : ZMod (p ^ e) × ZMod (q ^ b) → ℂ :=
  fun w => ∑ x ∈ X,
    if x.1.val % p ^ e = w.1.val ∧ x.2 = w.2 then 1 else 0

theorem aggCount89_eq_card89 {p q a b e : ℕ} [NeZero (p ^ a)]
    [NeZero (q ^ b)] [NeZero (p ^ e)]
    (X : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (w : ZMod (p ^ e) × ZMod (q ^ b)) :
    aggCount89 X e w
      = ((X.filter (fun x => x.1.val % p ^ e = w.1.val
          ∧ x.2 = w.2)).card : ℂ) := by
  classical
  unfold aggCount89
  rw [Finset.sum_boole]

/-- The aggregated transform at `(α, η)` is the original
Fourier transform at the lifted frequency
`((p^(a-e) * α.val : ℕ), η)`. -/
theorem agg_transform89 {p q a b e : ℕ} (hp : p.Prime)
    (he : e ≤ a) [NeZero (p ^ a)] [NeZero (q ^ b)]
    [NeZero (p ^ e)]
    (X : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (α : ZMod (p ^ e)) (η : ZMod (q ^ b)) :
    (∑ w : ZMod (p ^ e) × ZMod (q ^ b),
        aggCount89 X e w * Paqbr83C3.char2 w (α, η))
      = Paqbr83C3.fourier2 X
          (((p ^ (a - e) * α.val : ℕ) : ZMod (p ^ a)), η) := by
  classical
  unfold aggCount89 Paqbr83C3.fourier2
  rw [Finset.sum_congr rfl (fun w _ => Finset.sum_mul _ _ _),
    Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  -- Inner sum over `w` picks out `w = ((x.1.val % p^e), x.2)`.
  set w₀ : ZMod (p ^ e) × ZMod (q ^ b) :=
    (((x.1.val % p ^ e : ℕ) : ZMod (p ^ e)), x.2) with hw₀
  have hw₀val : w₀.1.val = x.1.val % p ^ e :=
    ZMod.val_natCast_of_lt
      (Nat.mod_lt _ (pow_pos hp.pos e))
  rw [Finset.sum_eq_single w₀]
  · rw [ite_eq_left ⟨hw₀val.symm, rfl⟩, one_mul]
    unfold Paqbr83C3.char2
    congr 1
    · -- First-axis phase identity.
      have h1 : w₀.1 * α
          = (((x.1.val % p ^ e) * α.val : ℕ) : ZMod (p ^ e)) := by
        rw [hw₀]
        simp only
        nth_rewrite 1 [← ZMod.natCast_zmod_val α]
        rw [← Nat.cast_mul]
      rw [h1, stdAddChar_cast_pow89 hp.pos he]
      congr 1
      have hdecomp : x.1.val
          = x.1.val % p ^ e + p ^ e * (x.1.val / p ^ e) :=
        (Nat.mod_add_div _ _).symm
      have hpow : p ^ (a - e) * p ^ e = p ^ a := by
        rw [← pow_add, Nat.sub_add_cancel he]
      have hmodeq : p ^ (a - e) * ((x.1.val % p ^ e) * α.val)
          ≡ x.1.val * (p ^ (a - e) * α.val) [MOD p ^ a] := by
        conv_rhs => rw [hdecomp]
        rw [add_mul]
        have hdvd : p ^ a ∣ p ^ e * (x.1.val / p ^ e)
            * (p ^ (a - e) * α.val) := by
          rw [show p ^ e * (x.1.val / p ^ e)
                * (p ^ (a - e) * α.val)
              = (p ^ (a - e) * p ^ e)
                * ((x.1.val / p ^ e) * α.val) by ring, hpow]
          exact dvd_mul_right _ _
        have h := Nat.ModEq.add_left
          (x.1.val % p ^ e * (p ^ (a - e) * α.val))
          (Nat.modEq_zero_iff_dvd.mpr hdvd)
        rw [add_zero] at h
        have heq : p ^ (a - e) * (x.1.val % p ^ e * α.val)
            = x.1.val % p ^ e * (p ^ (a - e) * α.val) := by
          ring
        rw [heq]
        exact h.symm
      -- Match the two sides' shapes.
      have harg : x.1 * (((p ^ (a - e) * α.val : ℕ))
            : ZMod (p ^ a))
          = ((x.1.val * (p ^ (a - e) * α.val) : ℕ)
            : ZMod (p ^ a)) := by
        nth_rewrite 1 [← ZMod.natCast_zmod_val x.1]
        rw [← Nat.cast_mul]
      show ((p ^ (a - e) * (x.1.val % p ^ e * α.val) : ℕ)
          : ZMod (p ^ a)) = x.1 * (((p ^ (a - e) * α.val : ℕ))
          : ZMod (p ^ a))
      rw [harg]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmodeq
  · intro w _ hwne
    rw [ite_eq_right, zero_mul]
    rintro ⟨h1, h2⟩
    apply hwne
    apply Prod.ext
    · show w.1 = w₀.1
      rw [← ZMod.natCast_zmod_val w.1, ← h1, hw₀]
    · show w.2 = w₀.2
      rw [← h2, hw₀]
  · intro h
    exact absurd (Finset.mem_univ w₀) h

/-- Vanishing of the aggregated transform at unit `q`-level:
if `mask87 X s b = 0` for all `s ≤ e` and `η` is a unit of
`ZMod (q^b)`, the aggregated transform at `(α, η)` is `0`
for every `α`. -/
theorem agg_transform_eq_zero89 {p q a b e : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (he : e ≤ a)
    [NeZero (p ^ a)] [NeZero (q ^ b)] [NeZero (p ^ e)]
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hzero : ∀ s : ℕ, s ≤ e → Paqbr87A2.mask87 X s b = 0)
    (α : ZMod (p ^ e)) {η : ZMod (q ^ b)} (hη : ¬ q ∣ η.val) :
    (∑ w : ZMod (p ^ e) × ZMod (q ^ b),
        aggCount89 X e w * Paqbr83C3.char2 w (α, η)) = 0 := by
  rw [agg_transform89 hp he X α η]
  have hv : Nat.Coprime η.val q :=
    ((Nat.Prime.coprime_iff_not_dvd hq).mpr hη).symm
  have hηeq : η = ((q ^ (b - b) * η.val : ℕ) : ZMod (q ^ b)) := by
    simp [ZMod.natCast_zmod_val]
  by_cases hα : α = 0
  · -- Level `s = 0` on the `p`-axis.
    have hfreq : (((p ^ (a - e) * α.val : ℕ)) : ZMod (p ^ a))
        = ((p ^ (a - 0) * 1 : ℕ) : ZMod (p ^ a)) := by
      rw [hα]
      simp
    rw [hfreq, hηeq]
    exact (Paqbr87A2.mask87_eq_zero_iff_unit87 hp hq hpq ha hb
      X 0 b 1 η.val (Nat.coprime_one_left p) hv).mp
      (hzero 0 (Nat.zero_le e))
  · -- `α` has exact level `s ∈ [1, e]` on the `p`-axis.
    have he1 : 1 ≤ e := by
      by_contra h
      interval_cases e
      apply hα
      exact Subsingleton.elim _ _
    obtain ⟨s, u, hs1, hse, hu, hαeq⟩ :=
      Paqbr86C1.exists_level_repr86C1 hp hα
    have hfreq : (((p ^ (a - e) * α.val : ℕ)) : ZMod (p ^ a))
        = ((p ^ (a - s) * u : ℕ) : ZMod (p ^ a)) := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      have hαval : α.val ≡ p ^ (e - s) * u [MOD p ^ e] := by
        rw [hαeq]
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by
          rw [ZMod.natCast_zmod_val])
      have hpow : p ^ (a - e) * p ^ e = p ^ a := by
        rw [← pow_add, Nat.sub_add_cancel he]
      have hmod : p ^ (a - e) * α.val
          ≡ p ^ (a - e) * (p ^ (e - s) * u) [MOD p ^ a] := by
        rw [← hpow]
        unfold Nat.ModEq at hαval ⊢
        rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hαval]
      refine hmod.trans ?_
      have hexp : p ^ (a - e) * (p ^ (e - s) * u)
          = p ^ (a - s) * u := by
        rw [← mul_assoc, ← pow_add]
        congr 2
        omega
      rw [hexp]
    rw [hfreq, hηeq]
    exact (Paqbr87A2.mask87_eq_zero_iff_unit87 hp hq hpq ha hb
      X s b u η.val hu hv).mp (hzero s hse)

/-- The aggregated count depends only on the second coordinate
mod `q^(b-1)`, given the mask zeros at levels `s ≤ e`. -/
theorem aggCount89_eq_of_mod_eq89 {p q a b e : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (he : e ≤ a)
    [NeZero (p ^ a)] [NeZero (q ^ b)] [NeZero (p ^ e)]
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hzero : ∀ s : ℕ, s ≤ e → Paqbr87A2.mask87 X s b = 0)
    (g : ZMod (p ^ e)) {y y' : ZMod (q ^ b)}
    (hyy' : y.val % q ^ (b - 1) = y'.val % q ^ (b - 1)) :
    aggCount89 X e (g, y) = aggCount89 X e (g, y') := by
  classical
  have hscale : (((p ^ e * q ^ b : ℕ)) : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (pow_ne_zero e hp.ne_zero)
      (pow_ne_zero b hq.ne_zero)
  apply mul_left_cancel₀ hscale
  have hcast : (((p ^ e * q ^ b : ℕ)) : ℂ)
      = ((p ^ e : ℕ) : ℂ) * ((q ^ b : ℕ) : ℂ) := by
    push_cast
    ring
  rw [hcast,
    ← sum_transform_mul_char2_neg89 (aggCount89 X e) (g, y),
    ← sum_transform_mul_char2_neg89 (aggCount89 X e) (g, y')]
  apply Finset.sum_congr rfl
  rintro ⟨α, η⟩ _
  by_cases hη : q ∣ η.val
  · -- Non-unit `η`: the phase sees only `y mod q^(b-1)`.
    congr 1
    unfold Paqbr83C3.char2
    simp only [Prod.neg_mk, Prod.fst, Prod.snd]
    congr 1
    obtain ⟨v, hv⟩ := hη
    have hmul : (-y) * η = (-y') * η := by
      have hηeq : η = ((q * v : ℕ) : ZMod (q ^ b)) := by
        rw [← hv, ZMod.natCast_zmod_val]
      have hy : (-y) * η
          = -(((y.val * (q * v) : ℕ)) : ZMod (q ^ b)) := by
        rw [hηeq]
        nth_rewrite 1 [← ZMod.natCast_zmod_val y]
        rw [neg_mul, ← Nat.cast_mul]
      have hy' : (-y') * η
          = -(((y'.val * (q * v) : ℕ)) : ZMod (q ^ b)) := by
        rw [hηeq]
        nth_rewrite 1 [← ZMod.natCast_zmod_val y']
        rw [neg_mul, ← Nat.cast_mul]
      rw [hy, hy']
      congr 1
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      have hmod : y.val ≡ y'.val [MOD q ^ (b - 1)] := hyy'
      have h2 : y.val * (q * v) ≡ y'.val * (q * v)
          [MOD q ^ b] := by
        have hscaled : (q * v) * y.val ≡ (q * v) * y'.val
            [MOD (q * v) * q ^ (b - 1)] := by
          unfold Nat.ModEq at hmod ⊢
          rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left,
            hmod]
        have hdvd : q ^ b ∣ (q * v) * q ^ (b - 1) := by
          rw [show q ^ b = q * q ^ (b - 1) by
            rw [← pow_succ', Nat.sub_add_cancel hb]]
          exact ⟨v, by ring⟩
        have h3 := Nat.ModEq.of_dvd hdvd hscaled
        rwa [Nat.mul_comm (q * v) y.val,
          Nat.mul_comm (q * v) y'.val] at h3
      exact h2
    rw [hmul]
  · rw [agg_transform_eq_zero89 hp hq hpq ha hb he hzero α hη,
      zero_mul, zero_mul]

/-! ## Equidistribution production (scaled Lemma 10.2) -/

/-- Digit bound: `h + j * ℓ^(b-1) < ℓ^b` for `h < ℓ^(b-1)`,
`j < ℓ`, `1 ≤ b`. -/
theorem digit_lt_pow89 {ℓ b h j : ℕ} (hℓ : 0 < ℓ) (hb : 1 ≤ b)
    (hh : h < ℓ ^ (b - 1)) (hj : j < ℓ) :
    h + j * ℓ ^ (b - 1) < ℓ ^ b := by
  calc h + j * ℓ ^ (b - 1)
      < ℓ ^ (b - 1) + j * ℓ ^ (b - 1) :=
        Nat.add_lt_add_right hh _
    _ ≤ ℓ ^ (b - 1) + (ℓ - 1) * ℓ ^ (b - 1) :=
        Nat.add_le_add_left
          (Nat.mul_le_mul_right _ (by omega)) _
    _ = ℓ * ℓ ^ (b - 1) := by
        have h1 : ℓ ^ (b - 1) + (ℓ - 1) * ℓ ^ (b - 1)
            = (1 + (ℓ - 1)) * ℓ ^ (b - 1) := by
          rw [add_mul, one_mul]
        rw [h1]
        congr 1
        omega
    _ = ℓ ^ b := by
        rw [← pow_succ', Nat.sub_add_cancel hb]

/-- **Equidistribution production, `q`-axis (scaled
Malikiosis Lemma 10.2):** if `mask87 X s b = 0` for every
`s ≤ a - m - 1` (`m < a`), then `EquidistQ88A1 X m`, the
count form of "`p^(m+1) · X` is a union of `q`-cycles as a
multiset" consumed by 88A1's Lemma 5.6. -/
theorem equidistQ_of_mask_zeros89 {p q a b m : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hm : m < a)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hzero : ∀ s : ℕ, s ≤ a - m - 1
      → Paqbr87A2.mask87 X s b = 0) :
    Paqbr88A1.EquidistQ88A1 X m := by
  classical
  intro g h k k' hk hk'
  set e := a - m - 1 with he
  haveI : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  by_cases hg : g < p ^ e
  · by_cases hh : h < q ^ (b - 1)
    · -- Both counts are aggregated counts at `(g, h + k q^(b-1))`.
      have hcount : ∀ j : ℕ, j < q →
          (X.filter (fun x => x.1.val % p ^ e = g
              ∧ x.2.val % q ^ (b - 1) = h
              ∧ x.2.val / q ^ (b - 1) = j)).card
            = (X.filter (fun x => x.1.val % p ^ e
                = ((g : ℕ) : ZMod (p ^ e)).val
                ∧ x.2 = ((h + j * q ^ (b - 1) : ℕ)
                    : ZMod (q ^ b)))).card := by
        intro j hj
        congr 1
        ext x
        simp only [Finset.mem_filter, and_assoc]
        have hgval : ((g : ℕ) : ZMod (p ^ e)).val = g :=
          ZMod.val_natCast_of_lt hg
        have hyval : ((h + j * q ^ (b - 1) : ℕ)
            : ZMod (q ^ b)).val = h + j * q ^ (b - 1) := by
          apply ZMod.val_natCast_of_lt
          exact digit_lt_pow89 hq.pos hb hh hj
        constructor
        · rintro ⟨hx, h1, h2, h3⟩
          refine ⟨hx, by rw [hgval]; exact h1, ?_⟩
          rw [← ZMod.natCast_zmod_val x.2]
          congr 1
          have hdecomp : x.2.val
              = x.2.val % q ^ (b - 1)
                + q ^ (b - 1) * (x.2.val / q ^ (b - 1)) :=
            (Nat.mod_add_div _ _).symm
          rw [h2, h3] at hdecomp
          rw [hdecomp]
          ring
        · rintro ⟨hx, h1, h2⟩
          rw [hgval] at h1
          have hval : x.2.val = h + j * q ^ (b - 1) := by
            rw [h2, hyval]
          refine ⟨hx, h1, ?_, ?_⟩
          · rw [hval, Nat.mul_comm j (q ^ (b - 1)),
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hh]
          · rw [hval, Nat.mul_comm j (q ^ (b - 1)),
              Nat.add_mul_div_left _ _ (pow_pos hq.pos _),
              Nat.div_eq_of_lt hh, zero_add]
      have hagg := aggCount89_eq_of_mod_eq89 hp hq hpq ha hb
        (e := e) (by omega) hzero ((g : ℕ) : ZMod (p ^ e))
        (y := ((h + k * q ^ (b - 1) : ℕ) : ZMod (q ^ b)))
        (y' := ((h + k' * q ^ (b - 1) : ℕ) : ZMod (q ^ b)))
        (by
          have hval : ∀ j : ℕ, j < q →
              ((h + j * q ^ (b - 1) : ℕ) : ZMod (q ^ b)).val
                % q ^ (b - 1) = h := by
            intro j hj
            have hlt : h + j * q ^ (b - 1) < q ^ b :=
              digit_lt_pow89 hq.pos hb hh hj
            rw [ZMod.val_natCast_of_lt hlt,
              Nat.mul_comm j (q ^ (b - 1)),
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hh]
          rw [hval k hk, hval k' hk'])
      rw [aggCount89_eq_card89, aggCount89_eq_card89] at hagg
      have hcard : (X.filter (fun x => x.1.val % p ^ e
              = ((g : ℕ) : ZMod (p ^ e)).val
              ∧ x.2 = ((h + k * q ^ (b - 1) : ℕ)
                  : ZMod (q ^ b)))).card
            = (X.filter (fun x => x.1.val % p ^ e
              = ((g : ℕ) : ZMod (p ^ e)).val
              ∧ x.2 = ((h + k' * q ^ (b - 1) : ℕ)
                  : ZMod (q ^ b)))).card := by
        exact_mod_cast hagg
      rw [hcount k hk, hcount k' hk']
      exact hcard
    · -- `h ≥ q^(b-1)`: both filters are empty.
      have hempty : ∀ j : ℕ,
          (X.filter (fun x => x.1.val % p ^ e = g
              ∧ x.2.val % q ^ (b - 1) = h
              ∧ x.2.val / q ^ (b - 1) = j)).card = 0 := by
        intro j
        rw [Finset.card_eq_zero, Finset.filter_false_of_mem]
        intro x _ hx
        obtain ⟨-, h2, -⟩ := hx
        have := Nat.mod_lt x.2.val (pow_pos hq.pos (b - 1))
        omega
      rw [hempty k, hempty k']
  · have hempty : ∀ j : ℕ,
        (X.filter (fun x => x.1.val % p ^ e = g
            ∧ x.2.val % q ^ (b - 1) = h
            ∧ x.2.val / q ^ (b - 1) = j)).card = 0 := by
      intro j
      rw [Finset.card_eq_zero, Finset.filter_false_of_mem]
      intro x _ hx
      obtain ⟨h1, -, -⟩ := hx
      have := Nat.mod_lt x.1.val (pow_pos hp.pos e)
      omega
    rw [hempty k, hempty k']

/-- **Equidistribution production, `p`-axis** (axis swap of
the above): if `mask87 X a s = 0` for every `s ≤ b - t - 1`
(`t < b`), then `EquidistP88A1 X t`. -/
theorem equidistP_of_mask_zeros89 {p q a b t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (ht : t < b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hzero : ∀ s : ℕ, s ≤ b - t - 1
      → Paqbr87A2.mask87 X a s = 0) :
    Paqbr88A1.EquidistP88A1 X t := by
  classical
  have heq : Paqbr88A1.EquidistQ88A1
      (Paqbr86B1.swapSet86B1 X) t := by
    apply equidistQ_of_mask_zeros89 hq hp (Ne.symm hpq) hb ha ht
    intro s hs
    have h := hzero s hs
    have hswap : Paqbr87A2.mask87 (Paqbr86B1.swapSet86B1 X) s a
        = Paqbr87A2.mask87 X a s := by
      have h1 := Paqbr88A2.mask_swap88 X a s
      simpa [Paqbr86B1.swapSet86B1, Paqbr88A2.swap88] using h1
    rw [hswap]
    exact h
  intro h g l l' hl hl'
  have hcard : ∀ j : ℕ,
      ((Paqbr86B1.swapSet86B1 X).filter (fun x =>
        x.1.val % q ^ (b - t - 1) = h
          ∧ x.2.val % p ^ (a - 1) = g
          ∧ x.2.val / p ^ (a - 1) = j)).card
      = (X.filter (fun x => x.2.val % q ^ (b - t - 1) = h
          ∧ x.1.val % p ^ (a - 1) = g
          ∧ x.1.val / p ^ (a - 1) = j)).card := by
    intro j
    rw [Paqbr86B1.swapSet86B1, Finset.filter_image]
    exact Finset.card_image_of_injective _ Prod.swap_injective
  rw [← hcard l, ← hcard l']
  exact heq h g l l' hl hl'

/-! ## R7: exact layer and Proposition 10.4 mixed zeros -/

/-- **R7 exact layer (Malikiosis Lemma 5.6 at the maximal
layer):** if `m < a`, `mask87 X (a-m) b ≠ 0` and
`mask87 X (a-j) b = 0` for all `m < j ≤ a` (i.e. `m = m_p(X)`
in the sense of Def. 10.1, with the zeros above the layer),
then every spectrum `Y` of `X` satisfies
`mask87 Y (m+1) 1 = 0`, i.e. `Y[p^(m+1) q] = 0`.  The
equidistribution input of Lemma 5.6 is produced from the
zeros above the layer, not assumed. -/
theorem mask_eq_zero_exact_layer89 {p q a b m : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hm : m < a)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {X Y : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 X Y)
    (hne : Paqbr87A2.mask87 X (a - m) b ≠ 0)
    (hzero : ∀ j : ℕ, m < j → j ≤ a
      → Paqbr87A2.mask87 X (a - j) b = 0) :
    Paqbr87A2.mask87 Y (m + 1) 1 = 0 := by
  apply Paqbr88A1.lemma56_mask87_eq_zero88A1 hp hq hpq hm hb
    hspec hne
  apply equidistQ_of_mask_zeros89 hp hq hpq ha hb hm
  intro s hs
  have h := hzero (a - s) (by omega) (by omega)
  rwa [Nat.sub_sub_self (by omega : s ≤ a)] at h

/-- Symmetric exact layer: `mask87 Y 1 (t+1) = 0` at the
maximal `q`-layer `t = m_q(X)`. -/
theorem mask_eq_zero_exact_layer_swap89 {p q a b t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (ht : t < b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {X Y : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 X Y)
    (hne : Paqbr87A2.mask87 X a (b - t) ≠ 0)
    (hzero : ∀ j : ℕ, t < j → j ≤ b
      → Paqbr87A2.mask87 X a (b - j) = 0) :
    Paqbr87A2.mask87 Y 1 (t + 1) = 0 := by
  apply Paqbr88A1.lemma56_mask87_eq_zero_swap88A1 hp hq hpq ht
    ha hspec hne
  apply equidistP_of_mask_zeros89 hp hq hpq ha hb ht
  intro s hs
  have h := hzero (b - s) (by omega) (by omega)
  rwa [Nat.sub_sub_self (by omega : s ≤ b)] at h

/-- **Proposition 10.4 mixed zero, `p`-layer:** for a spectral
pair `(A, B)` with `B` not exclusively `q`-cycles and
`B[q^b] = 0` (literal Theorem 10.9(2)/(3) inputs for the
mate), Song–Wang's `m = m_p(B)` exists, `m < a`,
`B[N/p^m] ≠ 0` with maximality, and `A[p^(m+1) q] = 0`. -/
theorem prop104_mixed_zero89 {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B)
    (hBq : ¬ Paqbr87A2.qCycleUnion87 B)
    (hBqb : Paqbr87A2.mask87 B 0 b = 0) :
    ∃ m : ℕ, m < a ∧ Paqbr87A2.mask87 B (a - m) b ≠ 0
      ∧ (∀ j : ℕ, m < j → j ≤ a
          → Paqbr87A2.mask87 B (a - j) b = 0)
      ∧ Paqbr87A2.mask87 A (m + 1) 1 = 0 := by
  obtain ⟨m, hm, hne, hmax⟩ :=
    Paqbr87A2.exists_m87 hp hq hpq ha hb hBq hBqb
  exact ⟨m, hm, hne, hmax,
    mask_eq_zero_exact_layer89 hp hq hpq ha hb hm hspec.symm
      hne hmax⟩

/-- Existence of the maximal `q`-layer `t = m_q(B)` from
`¬ pCycleUnion87 B` and `B[p^a] = 0` (mirror of 87A2
`exists_m87`, via 88A2 Lemma 10.2 `p`-axis form). -/
theorem exists_mq89 {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hBp : ¬ Paqbr87A2.pCycleUnion87 B)
    (hBpa : Paqbr87A2.mask87 B a 0 = 0) :
    ∃ t : ℕ, t < b ∧ Paqbr87A2.mask87 B a (b - t) ≠ 0
      ∧ ∀ j : ℕ, t < j → j ≤ b
          → Paqbr87A2.mask87 B a (b - j) = 0 := by
  classical
  set S : Finset ℕ := (Finset.range (b + 1)).filter
    (fun j => Paqbr87A2.mask87 B a (b - j) ≠ 0) with hS
  have hSne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hBp
    apply Paqbr88A2.pCycleUnion88_of_mask87 hp hq hpq ha hb
    intro s hsb
    by_contra hne
    have hmem : b - s ∈ S := by
      rw [hS, Finset.mem_filter]
      refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
      rwa [Nat.sub_sub_self hsb]
    rw [hempty] at hmem
    simp at hmem
  refine ⟨S.max' hSne, ?_, ?_, ?_⟩
  · have hmem := Finset.mem_filter.mp (Finset.max'_mem S hSne)
    have hle : S.max' hSne ≤ b :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem.1)
    rcases eq_or_lt_of_le hle with heq | hlt
    · exfalso
      apply hmem.2
      have hsub : b - S.max' hSne = 0 := by omega
      rw [hsub]
      exact hBpa
    · exact hlt
  · exact (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  · intro j hmj hjb
    by_contra hne
    have hmem : j ∈ S := by
      rw [hS, Finset.mem_filter]
      exact ⟨Finset.mem_range.mpr (by omega), hne⟩
    have hle := Finset.le_max' S j hmem
    omega

/-- **Proposition 10.4 mixed zero, `q`-layer:** for a spectral
pair `(A, B)` with `B` not exclusively `p`-cycles and
`B[p^a] = 0`, `t = m_q(B)` exists, `t < b`,
`B[N/q^t] ≠ 0` with maximality, and `A[p q^(t+1)] = 0`. -/
theorem prop104_mixed_zero_swap89 {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B)
    (hBp : ¬ Paqbr87A2.pCycleUnion87 B)
    (hBpa : Paqbr87A2.mask87 B a 0 = 0) :
    ∃ t : ℕ, t < b ∧ Paqbr87A2.mask87 B a (b - t) ≠ 0
      ∧ (∀ j : ℕ, t < j → j ≤ b
          → Paqbr87A2.mask87 B a (b - j) = 0)
      ∧ Paqbr87A2.mask87 A 1 (t + 1) = 0 := by
  obtain ⟨t, ht, hne, hmax⟩ :=
    exists_mq89 hp hq hpq ha hb hBp hBpa
  exact ⟨t, ht, hne, hmax,
    mask_eq_zero_exact_layer_swap89 hp hq hpq ha hb ht
      hspec.symm hne hmax⟩


/-! ## Coset descent (Proposition 8.2 engine) -/

/-- `(u + v).val % m = (u.val + v.val) % m` when `m ∣ ℓ^a`. -/
theorem val_add_mod89 {ℓ a m : ℕ} [NeZero (ℓ ^ a)]
    (hm : m ∣ ℓ ^ a) (u v : ZMod (ℓ ^ a)) :
    (u + v).val % m = (u.val + v.val) % m := by
  have hmodeq : (u + v).val ≡ u.val + v.val [MOD ℓ ^ a] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [ZMod.natCast_zmod_val, Nat.cast_add,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  exact Nat.ModEq.of_dvd hm hmodeq

/-- Divided first coordinate: `x ↦ (x.1 / p, x.2)` into
`ZMod (p^(a-1)) × ZMod (q^b)` (86B1 `divQ86B1` on the first
axis). -/
def divFirst89 {p q a b : ℕ}
    (x : ZMod (p ^ a) × ZMod (q ^ b)) :
    ZMod (p ^ (a - 1)) × ZMod (q ^ b) :=
  (Paqbr86B1.divQ86B1 x.1, x.2)

/-- Projected first coordinate: `y ↦ (y.1 mod p^(a-1), y.2)`. -/
def projFirst89 {p q a b : ℕ}
    (y : ZMod (p ^ a) × ZMod (q ^ b)) :
    ZMod (p ^ (a - 1)) × ZMod (q ^ b) :=
  (((y.1.val % p ^ (a - 1) : ℕ) : ZMod (p ^ (a - 1))), y.2)

/-- Phase identity for coset descent: if `x.1.val % p = i`,
then `char2 x y` is the coset phase `stdAddChar (i * y.1)`
times `char2 (divFirst89 x) (projFirst89 y)`. -/
theorem char2_divFirst_projFirst89 {p q a b : ℕ}
    (hp : p.Prime) (ha : 1 ≤ a)
    [NeZero (p ^ a)] [NeZero (q ^ b)] [NeZero (p ^ (a - 1))]
    {x y : ZMod (p ^ a) × ZMod (q ^ b)} {i : ℕ}
    (hx : x.1.val % p = i) :
    Paqbr83C3.char2 x y
      = ZMod.stdAddChar (((i : ℕ) : ZMod (p ^ a)) * y.1)
        * Paqbr83C3.char2 (divFirst89 x) (projFirst89 y) := by
  have hfirst : ZMod.stdAddChar (x.1 * y.1)
      = ZMod.stdAddChar (((i : ℕ) : ZMod (p ^ a)) * y.1)
        * ZMod.stdAddChar ((Paqbr86B1.divQ86B1 x.1)
            * (((y.1.val % p ^ (a - 1) : ℕ))
              : ZMod (p ^ (a - 1)))) := by
    have ea : x.1 = ((i : ℕ) : ZMod (p ^ a))
        + (p : ZMod (p ^ a))
          * (((Paqbr86B1.divQ86B1 x.1).val : ℕ)
            : ZMod (p ^ a)) := by
      have h5 := Paqbr86B1.eq_mod_add_mul_divQ86B1 hp.pos ha x.1
      rwa [hx] at h5
    have harg : x.1 * y.1
        = ((i : ℕ) : ZMod (p ^ a)) * y.1
          + (((p * ((Paqbr86B1.divQ86B1 x.1).val * y.1.val)
              : ℕ)) : ZMod (p ^ a)) := by
      have hy1cast : y.1 = (((y.1.val : ℕ)) : ZMod (p ^ a)) := by
        rw [ZMod.natCast_val, ZMod.cast_id]
      conv_lhs => rw [ea, hy1cast]
      conv_rhs => rw [hy1cast]
      push_cast
      rw [ZMod.val_natCast_of_lt (ZMod.val_lt y.1)]
      ring
    rw [harg, AddChar.map_add_eq_mul]
    congr 1
    rw [← Paqbr86B1.stdAddChar_cast_divQ86B1 hp.pos ha
      ((Paqbr86B1.divQ86B1 x.1).val * y.1.val)]
    congr 1
    have hdivcast : Paqbr86B1.divQ86B1 x.1
        = (((Paqbr86B1.divQ86B1 x.1).val : ℕ)
          : ZMod (p ^ (a - 1))) := by
      rw [ZMod.natCast_val, ZMod.cast_id]
    rw [hdivcast, ← Nat.cast_mul,
      ZMod.val_natCast_of_lt (ZMod.val_lt _)]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    exact Nat.ModEq.mul_left _
      (Nat.mod_modEq y.1.val (p ^ (a - 1))).symm
  unfold Paqbr83C3.char2 divFirst89 projFirst89
  rw [hfirst]
  ring

/-- **Coset descent, `p`-axis:** if `(X, Y)` is a spectral
pair, `X` nonempty and contained in a `p`-coset, then the
divided set `X'` and projected mate `Y'` form a spectral
pair in `ZMod (p^(a-1)) × ZMod (q^b)` with the same
cardinalities, `X'` nonempty, and tiling of either descended
shore lifts to tiling of the corresponding original shore.
This is the descent step in Malikiosis's Proposition 8.2. -/
theorem exists_descent_of_inPCoset89 {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)] [NeZero (p ^ (a - 1))]
    {X Y : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 X Y)
    (hXne : X.Nonempty)
    (hcoset : Paqbr88A3.InPCoset88A3 X) :
    ∃ X' Y' : Finset (ZMod (p ^ (a - 1)) × ZMod (q ^ b)),
      Paqbr83C3.SpectralPair2 X' Y'
        ∧ X'.card = X.card ∧ Y'.card = Y.card ∧ X'.Nonempty
        ∧ ((∃ D, Paqbr82D2.TilesWith X' D)
            → ∃ D, Paqbr82D2.TilesWith X D)
        ∧ ((∃ D, Paqbr82D2.TilesWith Y' D)
            → ∃ D, Paqbr82D2.TilesWith Y D) := by
  classical
  obtain ⟨x0, hx0⟩ := hXne
  have hXne : X.Nonempty := ⟨x0, hx0⟩
  set i := x0.1.val % p with hi
  have hi_lt : i < p := Nat.mod_lt _ hp.pos
  have hXi : ∀ x ∈ X, x.1.val % p = i :=
    fun x hx => hcoset x hx x0 hx0
  refine ⟨X.image divFirst89, Y.image projFirst89, ?_, ?_, ?_,
    ⟨divFirst89 x0, by exact Finset.mem_image.mpr ⟨x0, hx0, rfl⟩⟩,
    ?_, ?_⟩
  · -- Spectral pair via one-sided orthogonality.
    have hinjX : Set.InjOn (divFirst89 (p := p) (q := q) (a := a) (b := b)) ↑X := by
      intro x hx x' hx' hxx'
      rw [Finset.mem_coe] at hx hx'
      have h1 : Paqbr86B1.divQ86B1 x.1
          = Paqbr86B1.divQ86B1 x'.1 := congrArg (fun w => w.1) hxx'
      have h2 : x.2 = x'.2 := congrArg (fun w => w.2) hxx'
      have hval : x.1.val = x'.1.val := by
        have e1 : x.1.val = i + p * (x.1.val / p) := by
          rw [← hXi x hx]
          exact (Nat.mod_add_div _ _).symm
        have e2 : x'.1.val = i + p * (x'.1.val / p) := by
          rw [← hXi x' hx']
          exact (Nat.mod_add_div _ _).symm
        have hdiv : x.1.val / p = x'.1.val / p := by
          have hv := congrArg ZMod.val h1
          rwa [Paqbr86B1.val_divQ86B1 hp.pos ha,
            Paqbr86B1.val_divQ86B1 hp.pos ha] at hv
        rw [e1, e2, hdiv]
      apply Prod.ext
      · rw [← ZMod.natCast_zmod_val x.1,
          ← ZMod.natCast_zmod_val x'.1, hval]
      · exact h2
    have hinjY : Set.InjOn (projFirst89 (p := p) (q := q) (a := a) (b := b)) ↑Y := by
      intro y hy z hz hyz
      rw [Finset.mem_coe] at hy hz
      by_contra hne
      have h1 : y.1.val % p ^ (a - 1)
          = z.1.val % p ^ (a - 1) := by
        have hv := congrArg (fun w => w.1.val) hyz
        simp only [projFirst89] at hv
        rwa [ZMod.val_natCast_of_lt
              (Nat.mod_lt _ (pow_pos hp.pos _)),
            ZMod.val_natCast_of_lt
              (Nat.mod_lt _ (pow_pos hp.pos _))] at hv
      have h2 : y.2 = z.2 := congrArg (fun w => w.2) hyz
      have hz1y1 : z.1 ≠ y.1 := by
        intro he
        apply hne
        exact Prod.ext he.symm h2
      have hdvd : p ^ (a - 1) ∣ (z.1 - y.1).val :=
        Paqbr88A1.dvd_val_sub88A1
          (pow_dvd_pow p (by omega)) h1.symm
      obtain ⟨u, hu, hu_eq⟩ :=
        Paqbr88A1.exists_coprime_mul_eq_of_val88A1 (ℓ := p)
          (B := a) (L := 1) hp (z := z.1 - y.1)
          (by
            have : a - 1 = a - 1 := rfl
            exact Nat.mod_eq_zero_of_dvd hdvd)
          (by
            have hsub : a - 1 + 1 = a := by omega
            rw [hsub, Nat.mod_eq_of_lt (ZMod.val_lt _)]
            intro h0
            apply hz1y1
            have : z.1 - y.1 = 0 := by
              rw [← ZMod.natCast_zmod_val (z.1 - y.1), h0]
              simp
            exact eq_of_sub_eq_zero this)
      have hdiff : z - y
          = (((p ^ (a - 1) * u : ℕ) : ZMod (p ^ a)),
            ((q ^ (b - 0) * 1 : ℕ) : ZMod (q ^ b))) := by
        apply Prod.ext
        · show z.1 - y.1 = _
          have : a - 1 = a - 1 := rfl
          exact hu_eq
        · show z.2 - y.2 = _
          rw [h2, sub_self]
          simp
      have hmask0 : Paqbr87A2.mask87 X 1 0 = 0 :=
        Paqbr87A2.mask87_eq_zero_of_diff87 hp hq hpq ha hb
          hspec hy hz hne hu
          (Nat.coprime_one_left q) hdiff
      exact Paqbr88A3.mask87_one_zero_ne_zero_of_inPCoset88A3
        hp ha hXne hcoset hmask0
    have hcardX : (X.image divFirst89).card = X.card :=
      Finset.card_image_of_injOn hinjX
    have hcardY : (Y.image projFirst89).card = Y.card :=
      Finset.card_image_of_injOn hinjY
    -- Stash injectivity/cardinality for later goals via
    -- `have` in each remaining branch is impossible, so
    -- recompute there; here finish orthogonality.
    apply Paqbr88A2.spectralPair2_of_one_sided88
    · rw [hcardX, hcardY]
      exact hspec.1
    · intro y' hy' z' hz' hyz'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hz'
      have hyz : y ≠ z := fun he => hyz' (by rw [he])
      have hsum0 : ∑ x ∈ X,
          star (Paqbr83C3.char2 x y)
            * Paqbr83C3.char2 x z = 0 :=
        hspec.2.1 y hy z hz hyz
      have hterm : ∀ x ∈ X,
          star (Paqbr83C3.char2 x y)
              * Paqbr83C3.char2 x z
            = (star (ZMod.stdAddChar
                  (((i : ℕ) : ZMod (p ^ a)) * y.1))
                * ZMod.stdAddChar
                  (((i : ℕ) : ZMod (p ^ a)) * z.1))
              * (star (Paqbr83C3.char2 (divFirst89 x)
                    (projFirst89 y))
                  * Paqbr83C3.char2 (divFirst89 x)
                    (projFirst89 z)) := by
        intro x hx
        rw [char2_divFirst_projFirst89 hp ha (hXi x hx),
          char2_divFirst_projFirst89 hp ha (hXi x hx),
          star_mul]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        at hsum0
      rcases mul_eq_zero.mp hsum0 with h | h
      · exfalso
        rcases mul_eq_zero.mp h with h1 | h1
        · exact (star_ne_zero.mpr
            (Paqbr87A2.stdAddChar_ne_zero87 _)) h1
        · exact Paqbr87A2.stdAddChar_ne_zero87 _ h1
      · rw [Finset.sum_image hinjX]
        exact h
  · -- `X'` card: injectivity of division on the coset.
    apply Finset.card_image_of_injOn
    intro x hx x' hx' hxx'
    rw [Finset.mem_coe] at hx hx'
    have h1 : Paqbr86B1.divQ86B1 x.1
        = Paqbr86B1.divQ86B1 x'.1 := congrArg (fun w => w.1) hxx'
    have h2 : x.2 = x'.2 := congrArg (fun w => w.2) hxx'
    have hval : x.1.val = x'.1.val := by
      have e1 : x.1.val = i + p * (x.1.val / p) := by
        rw [← hXi x hx]
        exact (Nat.mod_add_div _ _).symm
      have e2 : x'.1.val = i + p * (x'.1.val / p) := by
        rw [← hXi x' hx']
        exact (Nat.mod_add_div _ _).symm
      have hdiv : x.1.val / p = x'.1.val / p := by
        have hv := congrArg ZMod.val h1
        rwa [Paqbr86B1.val_divQ86B1 hp.pos ha,
          Paqbr86B1.val_divQ86B1 hp.pos ha] at hv
      rw [e1, e2, hdiv]
    apply Prod.ext
    · rw [← ZMod.natCast_zmod_val x.1,
        ← ZMod.natCast_zmod_val x'.1, hval]
    · exact h2
  · -- `Y'` card: projection injectivity (mask argument).
    apply Finset.card_image_of_injOn
    intro y hy z hz hyz
    rw [Finset.mem_coe] at hy hz
    by_contra hne
    have h1 : y.1.val % p ^ (a - 1)
        = z.1.val % p ^ (a - 1) := by
      have hv := congrArg (fun w => w.1.val) hyz
      simp only [projFirst89] at hv
      rwa [ZMod.val_natCast_of_lt
            (Nat.mod_lt _ (pow_pos hp.pos _)),
          ZMod.val_natCast_of_lt
            (Nat.mod_lt _ (pow_pos hp.pos _))] at hv
    have h2 : y.2 = z.2 := congrArg (fun w => w.2) hyz
    have hz1y1 : z.1 ≠ y.1 := by
      intro he
      apply hne
      exact Prod.ext he.symm h2
    have hdvd : p ^ (a - 1) ∣ (z.1 - y.1).val :=
      Paqbr88A1.dvd_val_sub88A1
        (pow_dvd_pow p (by omega)) h1.symm
    obtain ⟨u, hu, hu_eq⟩ :=
      Paqbr88A1.exists_coprime_mul_eq_of_val88A1 (ℓ := p)
        (B := a) (L := 1) hp (z := z.1 - y.1)
        (Nat.mod_eq_zero_of_dvd hdvd)
        (by
          have hsub : a - 1 + 1 = a := by omega
          rw [hsub, Nat.mod_eq_of_lt (ZMod.val_lt _)]
          intro h0
          apply hz1y1
          have : z.1 - y.1 = 0 := by
            rw [← ZMod.natCast_zmod_val (z.1 - y.1), h0]
            simp
          exact eq_of_sub_eq_zero this)
    have hdiff : z - y
        = (((p ^ (a - 1) * u : ℕ) : ZMod (p ^ a)),
          ((q ^ (b - 0) * 1 : ℕ) : ZMod (q ^ b))) := by
      apply Prod.ext
      · show z.1 - y.1 = _
        exact hu_eq
      · show z.2 - y.2 = _
        rw [h2, sub_self]
        simp
    have hmask0 : Paqbr87A2.mask87 X 1 0 = 0 :=
      Paqbr87A2.mask87_eq_zero_of_diff87 hp hq hpq ha hb
        hspec hy hz hne hu
        (Nat.coprime_one_left q) hdiff
    exact Paqbr88A3.mask87_one_zero_ne_zero_of_inPCoset88A3
      hp ha hXne hcoset hmask0
  · -- Tiling lift for `X'`.
    rintro ⟨D', hD'⟩
    -- Complement: residues `j < p` times embedded `D'`.
    set D : Finset (ZMod (p ^ a) × ZMod (q ^ b)) :=
      (Finset.range p ×ˢ D').image
        (fun jd => (((jd.1 + p * jd.2.1.val : ℕ)
          : ZMod (p ^ a)), jd.2.2)) with hD
    have hDval : ∀ j : ℕ, j < p →
        ∀ d0 : ZMod (p ^ (a - 1)) × ZMod (q ^ b),
        (((j + p * d0.1.val : ℕ) : ZMod (p ^ a))).val
          = j + p * d0.1.val := by
      intro j hj d0
      apply ZMod.val_natCast_of_lt
      calc j + p * d0.1.val
          < p + p * d0.1.val := by omega
        _ = p * (d0.1.val + 1) := by ring
        _ ≤ p * p ^ (a - 1) :=
            Nat.mul_le_mul_left p (ZMod.val_lt d0.1)
        _ = p ^ a := by
            rw [← pow_succ', Nat.sub_add_cancel ha]
    have hDcard : D.card = p * D'.card := by
      rw [hD, Finset.card_image_of_injOn]
      · rw [Finset.card_product, Finset.card_range]
      · rintro ⟨j, d0⟩ hjd ⟨j', d0'⟩ hjd' heq
        rw [Finset.mem_coe, Finset.mem_product,
          Finset.mem_range] at hjd hjd'
        have hval : j + p * d0.1.val = j' + p * d0'.1.val := by
          have hv := congrArg (fun w => w.1.val) heq
          simp only [] at hv
          rwa [hDval j hjd.1 d0, hDval j' hjd'.1 d0'] at hv
        have hjj : j = j' := by
          have hmod := congrArg (· % p) hval
          rwa [Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hjd.1,
            Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hjd'.1] at hmod
        have hd1 : d0.1.val = d0'.1.val := by
          have hdiv := congrArg (· / p) hval
          rwa [Nat.add_mul_div_left _ _ hp.pos,
            Nat.div_eq_of_lt hjd.1, zero_add,
            Nat.add_mul_div_left _ _ hp.pos,
            Nat.div_eq_of_lt hjd'.1, zero_add] at hdiv
        have hd2 : d0.2 = d0'.2 := congrArg (fun w => w.2) heq
        apply Prod.ext hjj
        apply Prod.ext _ hd2
        rw [← ZMod.natCast_zmod_val d0.1,
          ← ZMod.natCast_zmod_val d0'.1, hd1]
    refine ⟨D, ?_⟩
    apply Paqbr82D2.tilesWith_of_injective_card
    · -- Sum injectivity.
      rintro ⟨x, d⟩ ⟨x', d'⟩ hsum
      simp only [] at hsum
      have hx := x.2
      have hd := d.2
      have hx' := x'.2
      have hd' := d'.2
      obtain ⟨⟨j, d0⟩, hjd, hd_eq⟩ := Finset.mem_image.mp hd
      obtain ⟨⟨j', d0'⟩, hjd', hd'_eq⟩ :=
        Finset.mem_image.mp hd'
      rw [Finset.mem_product, Finset.mem_range] at hjd hjd'
      have hd0 := hjd.2
      have hd0' := hjd'.2
      -- First-coordinate residues mod `p` give `j = j'`.
      have hfirst : x.1.1 + d.1.1 = x'.1.1 + d'.1.1 := by
        have h := congrArg (fun w => w.1) hsum
        simpa [Prod.fst_add] using h
      have hmodp : (i + j) % p = (i + j') % p := by
        have h1 : (x.1.1 + d.1.1).val % p = (i + j) % p := by
          rw [val_add_mod89 (dvd_pow_self p (by omega : a ≠ 0))]
          have hd1 : d.1.1.val % p = j := by
            rw [← hd_eq]
            simp only []
            rw [hDval j hjd.1 d0, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt hjd.1]
          rw [Nat.add_mod, hXi x.1 hx, hd1]
        have h2 : (x'.1.1 + d'.1.1).val % p = (i + j') % p := by
          rw [val_add_mod89 (dvd_pow_self p (by omega : a ≠ 0))]
          have hd1 : d'.1.1.val % p = j' := by
            rw [← hd'_eq]
            simp only []
            rw [hDval j' hjd'.1 d0',
              Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt hjd'.1]
          rw [Nat.add_mod, hXi x'.1 hx', hd1]
        rw [← h1, ← h2, hfirst]
      have hjj : j = j' := by
        have hmodeq : i + j ≡ i + j' [MOD p] := hmodp
        have h := Nat.ModEq.add_left_cancel' i hmodeq
        unfold Nat.ModEq at h
        rwa [Nat.mod_eq_of_lt hjd.1,
          Nat.mod_eq_of_lt hjd'.1] at h
      -- Divided equality in the smaller group.
      have hdiv_eq : divFirst89 x.1 + d0
          = divFirst89 x'.1 + d0' := by
        apply Prod.ext
        · -- First coordinate via mod-`p^a` congruence.
          show (divFirst89 x.1).1 + d0.1
            = (divFirst89 x'.1).1 + d0'.1
          have hxval : x.1.1.val
              = i + p * (Paqbr86B1.divQ86B1 x.1.1).val := by
            rw [Paqbr86B1.val_divQ86B1 hp.pos ha, ← hXi x.1 hx]
            exact (Nat.mod_add_div _ _).symm
          have hx'val : x'.1.1.val
              = i + p * (Paqbr86B1.divQ86B1 x'.1.1).val := by
            rw [Paqbr86B1.val_divQ86B1 hp.pos ha,
              ← hXi x'.1 hx']
            exact (Nat.mod_add_div _ _).symm
          have hdval : d.1.1.val = j + p * d0.1.val := by
            rw [← hd_eq]
            simp only []
            exact hDval j hjd.1 d0
          have hd'val : d'.1.1.val = j' + p * d0'.1.val := by
            rw [← hd'_eq]
            simp only []
            exact hDval j' hjd'.1 d0'
          have hmodeq : (i + j)
                + p * ((Paqbr86B1.divQ86B1 x.1.1).val
                  + d0.1.val)
              ≡ (i + j')
                + p * ((Paqbr86B1.divQ86B1 x'.1.1).val
                  + d0'.1.val) [MOD p ^ a] := by
            apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
            have e1 : (((i + j)
                  + p * ((Paqbr86B1.divQ86B1 x.1.1).val
                    + d0.1.val) : ℕ) : ZMod (p ^ a))
                = x.1.1 + d.1.1 := by
              rw [show (i + j)
                    + p * ((Paqbr86B1.divQ86B1 x.1.1).val
                      + d0.1.val)
                  = x.1.1.val + d.1.1.val by
                rw [hxval, hdval]; ring,
                Nat.cast_add, ZMod.natCast_zmod_val,
                ZMod.natCast_zmod_val]
            have e2 : (((i + j')
                  + p * ((Paqbr86B1.divQ86B1 x'.1.1).val
                    + d0'.1.val) : ℕ) : ZMod (p ^ a))
                = x'.1.1 + d'.1.1 := by
              rw [show (i + j')
                    + p * ((Paqbr86B1.divQ86B1 x'.1.1).val
                      + d0'.1.val)
                  = x'.1.1.val + d'.1.1.val by
                rw [hx'val, hd'val]; ring,
                Nat.cast_add, ZMod.natCast_zmod_val,
                ZMod.natCast_zmod_val]
            rw [e1, e2, hfirst]
          rw [hjj] at hmodeq
          have hcancel := Nat.ModEq.add_left_cancel' (i + j')
            hmodeq
          have hpa : p ^ a = p * p ^ (a - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel ha]
          have hcancel2 : (p * ((Paqbr86B1.divQ86B1 x.1.1).val
                + d0.1.val)) % (p * p ^ (a - 1))
              = (p * ((Paqbr86B1.divQ86B1 x'.1.1).val
                + d0'.1.val)) % (p * p ^ (a - 1)) := by
            rw [← hpa]
            exact hcancel
          rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
            at hcancel2
          have hmodeq2 : (Paqbr86B1.divQ86B1 x.1.1).val
                + d0.1.val
              ≡ (Paqbr86B1.divQ86B1 x'.1.1).val
                + d0'.1.val [MOD p ^ (a - 1)] :=
            Nat.mul_left_cancel hp.pos hcancel2
          have e1 : (divFirst89 x.1).1 + d0.1
              = ((((Paqbr86B1.divQ86B1 x.1.1).val
                  + d0.1.val : ℕ)) : ZMod (p ^ (a - 1))) := by
            unfold divFirst89
            simp only []
            rw [Nat.cast_add, ZMod.natCast_zmod_val,
              ZMod.natCast_zmod_val]
          have e2 : (divFirst89 x'.1).1 + d0'.1
              = ((((Paqbr86B1.divQ86B1 x'.1.1).val
                  + d0'.1.val : ℕ)) : ZMod (p ^ (a - 1))) := by
            unfold divFirst89
            simp only []
            rw [Nat.cast_add, ZMod.natCast_zmod_val,
              ZMod.natCast_zmod_val]
          rw [e1, e2]
          exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr
            hmodeq2
        · show (divFirst89 x.1).2 + d0.2
            = (divFirst89 x'.1).2 + d0'.2
          have hsecond : x.1.2 + d.1.2 = x'.1.2 + d'.1.2 := by
            have h := congrArg (fun w => w.2) hsum
            simpa [Prod.snd_add] using h
          have hd2 : d.1.2 = d0.2 := by
            rw [← hd_eq]
          have hd'2 : d'.1.2 = d0'.2 := by
            rw [← hd'_eq]
          unfold divFirst89
          simp only []
          rw [hd2, hd'2] at hsecond
          exact hsecond
      -- Uniqueness in the smaller tiling.
      have huniq := (hD' (divFirst89 x.1 + d0)).unique
        (y₁ := (⟨divFirst89 x.1,
          Finset.mem_image.mpr ⟨x.1, hx, rfl⟩⟩,
          ⟨d0, hd0⟩))
        (y₂ := (⟨divFirst89 x'.1,
          Finset.mem_image.mpr ⟨x'.1, hx', rfl⟩⟩,
          ⟨d0', hd0'⟩))
        rfl hdiv_eq.symm
      have hdivx : divFirst89 x.1 = divFirst89 x'.1 :=
        congrArg (fun u => u.1.1) huniq
      have hd0eq : d0 = d0' :=
        congrArg (fun u => u.2.1) huniq
      have hxx : x.1 = x'.1 := by
        have h1 : Paqbr86B1.divQ86B1 x.1.1
            = Paqbr86B1.divQ86B1 x'.1.1 :=
          congrArg (fun w => w.1) hdivx
        have h2 : x.1.2 = x'.1.2 := congrArg (fun w => w.2) hdivx
        have hval : x.1.1.val = x'.1.1.val := by
          have e1 : x.1.1.val = i + p * (x.1.1.val / p) := by
            rw [← hXi x.1 hx]
            exact (Nat.mod_add_div _ _).symm
          have e2 : x'.1.1.val = i + p * (x'.1.1.val / p) := by
            rw [← hXi x'.1 hx']
            exact (Nat.mod_add_div _ _).symm
          have hdiv : x.1.1.val / p = x'.1.1.val / p := by
            have hv := congrArg ZMod.val h1
            rwa [Paqbr86B1.val_divQ86B1 hp.pos ha,
              Paqbr86B1.val_divQ86B1 hp.pos ha] at hv
          rw [e1, e2, hdiv]
        apply Prod.ext
        · rw [← ZMod.natCast_zmod_val x.1.1,
            ← ZMod.natCast_zmod_val x'.1.1, hval]
        · exact h2
      have hdd : d.1 = d'.1 := by
        rw [← hd_eq, ← hd'_eq, hjj, hd0eq]
      exact Prod.ext (Subtype.ext hxx) (Subtype.ext hdd)
    · -- Cardinality.
      have hcardX' : (X.image divFirst89).card = X.card := by
        apply Finset.card_image_of_injOn
        intro x hx x' hx' hxx'
        rw [Finset.mem_coe] at hx hx'
        have h1 : Paqbr86B1.divQ86B1 x.1
            = Paqbr86B1.divQ86B1 x'.1 := congrArg (fun w => w.1) hxx'
        have h2 : x.2 = x'.2 := congrArg (fun w => w.2) hxx'
        have hval : x.1.val = x'.1.val := by
          have e1 : x.1.val = i + p * (x.1.val / p) := by
            rw [← hXi x hx]
            exact (Nat.mod_add_div _ _).symm
          have e2 : x'.1.val = i + p * (x'.1.val / p) := by
            rw [← hXi x' hx']
            exact (Nat.mod_add_div _ _).symm
          have hdiv : x.1.val / p = x'.1.val / p := by
            have hv := congrArg ZMod.val h1
            rwa [Paqbr86B1.val_divQ86B1 hp.pos ha,
              Paqbr86B1.val_divQ86B1 hp.pos ha] at hv
          rw [e1, e2, hdiv]
        apply Prod.ext
        · rw [← ZMod.natCast_zmod_val x.1,
            ← ZMod.natCast_zmod_val x'.1, hval]
        · exact h2
      have htilecard := Paqbr82D2.card_mul_of_tilesWith hD'
      rw [Fintype.card_prod, ZMod.card, ZMod.card] at htilecard
      rw [hDcard, Fintype.card_prod, ZMod.card, ZMod.card]
      have hpa : p ^ a = p * p ^ (a - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel ha]
      calc X.card * (p * D'.card)
          = p * ((X.image divFirst89).card * D'.card) := by
            rw [hcardX']; ring
        _ = p * (p ^ (a - 1) * q ^ b) := by rw [htilecard]
        _ = p ^ a * q ^ b := by rw [hpa]; ring
  · -- Tiling lift for `Y'` (projected mate).
    rintro ⟨D', hD'⟩
    set D : Finset (ZMod (p ^ a) × ZMod (q ^ b)) :=
      (Finset.range p ×ˢ D').image
        (fun jd => (((jd.2.1.val + jd.1 * p ^ (a - 1) : ℕ)
          : ZMod (p ^ a)), jd.2.2)) with hD
    have hDval : ∀ j : ℕ, j < p →
        ∀ d0 : ZMod (p ^ (a - 1)) × ZMod (q ^ b),
        (((d0.1.val + j * p ^ (a - 1) : ℕ)
            : ZMod (p ^ a))).val
          = d0.1.val + j * p ^ (a - 1) := by
      intro j hj d0
      apply ZMod.val_natCast_of_lt
      have h := digit_lt_pow89 hp.pos ha (ZMod.val_lt d0.1) hj
      have hpa : p ^ a = p * p ^ (a - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel ha]
      exact h
    have hDcard : D.card = p * D'.card := by
      rw [hD, Finset.card_image_of_injOn]
      · rw [Finset.card_product, Finset.card_range]
      · rintro ⟨j, d0⟩ hjd ⟨j', d0'⟩ hjd' heq
        rw [Finset.mem_coe, Finset.mem_product,
          Finset.mem_range] at hjd hjd'
        have hval : d0.1.val + j * p ^ (a - 1)
            = d0'.1.val + j' * p ^ (a - 1) := by
          have hv := congrArg (fun w => w.1.val) heq
          simp only [] at hv
          rwa [hDval j hjd.1 d0, hDval j' hjd'.1 d0'] at hv
        have hd1 : d0.1.val = d0'.1.val := by
          have hmod := congrArg (· % p ^ (a - 1)) hval
          rwa [Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (ZMod.val_lt d0.1),
            Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (ZMod.val_lt d0'.1)] at hmod
        have hjj : j = j' := by
          have hdiv := congrArg (· / p ^ (a - 1)) hval
          rwa [Nat.mul_comm j (p ^ (a - 1)),
            Nat.add_mul_div_left _ _ (pow_pos hp.pos _),
            Nat.div_eq_of_lt (ZMod.val_lt d0.1), zero_add,
            Nat.mul_comm j' (p ^ (a - 1)),
            Nat.add_mul_div_left _ _ (pow_pos hp.pos _),
            Nat.div_eq_of_lt (ZMod.val_lt d0'.1),
            zero_add] at hdiv
        have hd2 : d0.2 = d0'.2 := congrArg (fun w => w.2) heq
        apply Prod.ext hjj
        apply Prod.ext _ hd2
        rw [← ZMod.natCast_zmod_val d0.1,
          ← ZMod.natCast_zmod_val d0'.1, hd1]
    refine ⟨D, ?_⟩
    apply Paqbr82D2.tilesWith_of_injective_card
    · rintro ⟨y, d⟩ ⟨y', d'⟩ hsum
      have hy := y.2
      have hd := d.2
      have hy' := y'.2
      have hd' := d'.2
      obtain ⟨⟨j, d0⟩, hjd, hd_eq⟩ := Finset.mem_image.mp hd
      obtain ⟨⟨j', d0'⟩, hjd', hd'_eq⟩ :=
        Finset.mem_image.mp hd'
      rw [Finset.mem_product, Finset.mem_range] at hjd hjd'
      have hd0 := hjd.2
      have hd0' := hjd'.2
      have hfirst : y.1.1 + d.1.1 = y'.1.1 + d'.1.1 := by
        have h := congrArg (fun w => w.1) hsum
        simpa [Prod.fst_add] using h
      -- Projected equality in the smaller group.
      have hproj_eq : projFirst89 y.1 + d0
          = projFirst89 y'.1 + d0' := by
        apply Prod.ext
        · show (projFirst89 y.1).1 + d0.1
            = (projFirst89 y'.1).1 + d0'.1
          have hmodeq : (y.1.1.val % p ^ (a - 1)) + d0.1.val
              ≡ (y'.1.1.val % p ^ (a - 1)) + d0'.1.val
              [MOD p ^ (a - 1)] := by
            have hdval : d.1.1.val
                = d0.1.val + j * p ^ (a - 1) := by
              rw [← hd_eq]
              simp only []
              exact hDval j hjd.1 d0
            have hd'val : d'.1.1.val
                = d0'.1.val + j' * p ^ (a - 1) := by
              rw [← hd'_eq]
              simp only []
              exact hDval j' hjd'.1 d0'
            have h1 : (y.1.1 + d.1.1).val % p ^ (a - 1)
                = ((y.1.1.val % p ^ (a - 1)) + d0.1.val)
                  % p ^ (a - 1) := by
              rw [val_add_mod89 (pow_dvd_pow p (by omega)),
                hdval, ← Nat.add_assoc,
                Nat.add_mul_mod_self_right]
              simp only [Nat.add_mod, Nat.mod_mod]
            have h2 : (y'.1.1 + d'.1.1).val % p ^ (a - 1)
                = ((y'.1.1.val % p ^ (a - 1)) + d0'.1.val)
                  % p ^ (a - 1) := by
              rw [val_add_mod89 (pow_dvd_pow p (by omega)),
                hd'val, ← Nat.add_assoc,
                Nat.add_mul_mod_self_right]
              simp only [Nat.add_mod, Nat.mod_mod]
            unfold Nat.ModEq
            rw [← h1, ← h2, hfirst]
          have e1 : (projFirst89 y.1).1 + d0.1
              = ((((y.1.1.val % p ^ (a - 1)) + d0.1.val : ℕ))
                : ZMod (p ^ (a - 1))) := by
            unfold projFirst89
            simp only []
            rw [Nat.cast_add, ZMod.natCast_zmod_val]
          have e2 : (projFirst89 y'.1).1 + d0'.1
              = ((((y'.1.1.val % p ^ (a - 1)) + d0'.1.val : ℕ))
                : ZMod (p ^ (a - 1))) := by
            unfold projFirst89
            simp only []
            rw [Nat.cast_add, ZMod.natCast_zmod_val]
          rw [e1, e2]
          exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr
            hmodeq
        · show (projFirst89 y.1).2 + d0.2
            = (projFirst89 y'.1).2 + d0'.2
          have hsecond : y.1.2 + d.1.2 = y'.1.2 + d'.1.2 := by
            have h := congrArg (fun w => w.2) hsum
            simpa [Prod.snd_add] using h
          have hd2 : d.1.2 = d0.2 := by rw [← hd_eq]
          have hd'2 : d'.1.2 = d0'.2 := by rw [← hd'_eq]
          unfold projFirst89
          simp only []
          rw [hd2, hd'2] at hsecond
          exact hsecond
      have huniq := (hD' (projFirst89 y.1 + d0)).unique
        (y₁ := (⟨projFirst89 y.1,
          Finset.mem_image.mpr ⟨y.1, hy, rfl⟩⟩,
          ⟨d0, hd0⟩))
        (y₂ := (⟨projFirst89 y'.1,
          Finset.mem_image.mpr ⟨y'.1, hy', rfl⟩⟩,
          ⟨d0', hd0'⟩))
        rfl hproj_eq.symm
      have hprojy : projFirst89 y.1 = projFirst89 y'.1 :=
        congrArg (fun u => u.1.1) huniq
      have hd0eq : d0 = d0' :=
        congrArg (fun u => u.2.1) huniq
      have hyy : y.1 = y'.1 := by
        by_contra hne
        have h1 : y.1.1.val % p ^ (a - 1)
            = y'.1.1.val % p ^ (a - 1) := by
          have hv := congrArg (fun w => w.1.val) hprojy
          simp only [projFirst89] at hv
          rwa [ZMod.val_natCast_of_lt
                (Nat.mod_lt _ (pow_pos hp.pos _)),
              ZMod.val_natCast_of_lt
                (Nat.mod_lt _ (pow_pos hp.pos _))] at hv
        have h2 : y.1.2 = y'.1.2 := congrArg (fun w => w.2) hprojy
        have hz1y1 : y'.1.1 ≠ y.1.1 := by
          intro he
          apply hne
          exact Prod.ext he.symm h2
        have hdvd : p ^ (a - 1) ∣ (y'.1.1 - y.1.1).val :=
          Paqbr88A1.dvd_val_sub88A1
            (pow_dvd_pow p (by omega)) h1.symm
        obtain ⟨u, hu, hu_eq⟩ :=
          Paqbr88A1.exists_coprime_mul_eq_of_val88A1 (ℓ := p)
            (B := a) (L := 1) hp (z := y'.1.1 - y.1.1)
            (Nat.mod_eq_zero_of_dvd hdvd)
            (by
              have hsub : a - 1 + 1 = a := by omega
              rw [hsub, Nat.mod_eq_of_lt (ZMod.val_lt _)]
              intro h0
              apply hz1y1
              have : y'.1.1 - y.1.1 = 0 := by
                rw [← ZMod.natCast_zmod_val (y'.1.1 - y.1.1),
                  h0]
                simp
              exact eq_of_sub_eq_zero this)
        have hdiff : y'.1 - y.1
            = (((p ^ (a - 1) * u : ℕ) : ZMod (p ^ a)),
              ((q ^ (b - 0) * 1 : ℕ) : ZMod (q ^ b))) := by
          apply Prod.ext
          · show y'.1.1 - y.1.1 = _
            exact hu_eq
          · show y'.1.2 - y.1.2 = _
            rw [h2, sub_self]
            simp
        have hmask0 : Paqbr87A2.mask87 X 1 0 = 0 :=
          Paqbr87A2.mask87_eq_zero_of_diff87 hp hq hpq ha hb
            hspec hy hy' hne hu
            (Nat.coprime_one_left q) hdiff
        exact Paqbr88A3.mask87_one_zero_ne_zero_of_inPCoset88A3
          hp ha hXne hcoset hmask0
      have hdd : d.1 = d'.1 := by
        have hd1eq : d.1.1 = d'.1.1 := by
          have h := hfirst
          rw [hyy] at h
          exact add_left_cancel h
        have hdval : d.1.1.val = d0.1.val + j * p ^ (a - 1) := by
          rw [← hd_eq]
          simp only []
          exact hDval j hjd.1 d0
        have hd'val : d'.1.1.val
            = d0'.1.val + j' * p ^ (a - 1) := by
          rw [← hd'_eq]
          simp only []
          exact hDval j' hjd'.1 d0'
        have hjj : j = j' := by
          have hval : d0.1.val + j * p ^ (a - 1)
              = d0'.1.val + j' * p ^ (a - 1) := by
            rw [← hdval, ← hd'val, hd1eq]
          have hdiv := congrArg (· / p ^ (a - 1)) hval
          rwa [Nat.mul_comm j (p ^ (a - 1)),
            Nat.add_mul_div_left _ _ (pow_pos hp.pos _),
            Nat.div_eq_of_lt (ZMod.val_lt d0.1), zero_add,
            Nat.mul_comm j' (p ^ (a - 1)),
            Nat.add_mul_div_left _ _ (pow_pos hp.pos _),
            Nat.div_eq_of_lt (ZMod.val_lt d0'.1),
            zero_add] at hdiv
        rw [← hd_eq, ← hd'_eq, hjj, hd0eq]
      exact Prod.ext (Subtype.ext hyy) (Subtype.ext hdd)
    · have hcardY' : (Y.image projFirst89).card = Y.card := by
        apply Finset.card_image_of_injOn
        intro y hy z hz hyz
        rw [Finset.mem_coe] at hy hz
        by_contra hne
        have h1 : y.1.val % p ^ (a - 1)
            = z.1.val % p ^ (a - 1) := by
          have hv := congrArg (fun w => w.1.val) hyz
          simp only [projFirst89] at hv
          rwa [ZMod.val_natCast_of_lt
                (Nat.mod_lt _ (pow_pos hp.pos _)),
              ZMod.val_natCast_of_lt
                (Nat.mod_lt _ (pow_pos hp.pos _))] at hv
        have h2 : y.2 = z.2 := congrArg (fun w => w.2) hyz
        have hz1y1 : z.1 ≠ y.1 := by
          intro he
          apply hne
          exact Prod.ext he.symm h2
        have hdvd : p ^ (a - 1) ∣ (z.1 - y.1).val :=
          Paqbr88A1.dvd_val_sub88A1
            (pow_dvd_pow p (by omega)) h1.symm
        obtain ⟨u, hu, hu_eq⟩ :=
          Paqbr88A1.exists_coprime_mul_eq_of_val88A1 (ℓ := p)
            (B := a) (L := 1) hp (z := z.1 - y.1)
            (Nat.mod_eq_zero_of_dvd hdvd)
            (by
              have hsub : a - 1 + 1 = a := by omega
              rw [hsub, Nat.mod_eq_of_lt (ZMod.val_lt _)]
              intro h0
              apply hz1y1
              have : z.1 - y.1 = 0 := by
                rw [← ZMod.natCast_zmod_val (z.1 - y.1), h0]
                simp
              exact eq_of_sub_eq_zero this)
        have hdiff : z - y
            = (((p ^ (a - 1) * u : ℕ) : ZMod (p ^ a)),
              ((q ^ (b - 0) * 1 : ℕ) : ZMod (q ^ b))) := by
          apply Prod.ext
          · show z.1 - y.1 = _
            exact hu_eq
          · show z.2 - y.2 = _
            rw [h2, sub_self]
            simp
        have hmask0 : Paqbr87A2.mask87 X 1 0 = 0 :=
          Paqbr87A2.mask87_eq_zero_of_diff87 hp hq hpq ha hb
            hspec hy hz hne hu
            (Nat.coprime_one_left q) hdiff
        exact Paqbr88A3.mask87_one_zero_ne_zero_of_inPCoset88A3
          hp ha hXne hcoset hmask0
      have htilecard := Paqbr82D2.card_mul_of_tilesWith hD'
      rw [Fintype.card_prod, ZMod.card, ZMod.card] at htilecard
      rw [hDcard, Fintype.card_prod, ZMod.card, ZMod.card]
      have hpa : p ^ a = p * p ^ (a - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel ha]
      calc Y.card * (p * D'.card)
          = p * ((Y.image projFirst89).card * D'.card) := by
            rw [hcardY']; ring
        _ = p * (p ^ (a - 1) * q ^ b) := by rw [htilecard]
        _ = p ^ a * q ^ b := by rw [hpa]; ring


/-- Tiling transports under axis swap. -/
theorem tilesWith_swap89 {p q a b : ℕ} [NeZero (p ^ a)]
    [NeZero (q ^ b)]
    {X D : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (h : Paqbr82D2.TilesWith X D) :
    Paqbr82D2.TilesWith (Paqbr88A2.swap88 X)
      (Paqbr88A2.swap88 D) := by
  intro z
  obtain ⟨⟨⟨x, hx⟩, ⟨d, hd⟩⟩, hsum, huniq⟩ := h z.swap
  refine ⟨⟨⟨x.swap, Paqbr88A2.mem_swap88.mpr (by
      simpa using hx)⟩,
    ⟨d.swap, Paqbr88A2.mem_swap88.mpr (by
      simpa using hd)⟩⟩, ?_, ?_⟩
  · show x.swap + d.swap = z
    have h1 := congrArg Prod.swap hsum
    simpa [Prod.swap_add] using h1
  · rintro ⟨⟨x', hx'⟩, ⟨d', hd'⟩⟩ hsum'
    have hswap : x'.swap + d'.swap = z.swap := by
      have h1 := congrArg Prod.swap hsum'
      simpa [Prod.swap_add] using h1
    have hpair := huniq
      (⟨x'.swap, Paqbr88A2.mem_swap88.mp hx'⟩,
        ⟨d'.swap, Paqbr88A2.mem_swap88.mp hd'⟩) hswap
    have hxeq : x' = x.swap :=
      Prod.swap_injective (congrArg (fun u => u.1.1) hpair)
    have hdeq : d' = d.swap :=
      Prod.swap_injective (congrArg (fun u => u.2.1) hpair)
    exact Prod.ext (Subtype.ext hxeq) (Subtype.ext hdeq)

/-- Existence of a tiling complement transports under swap. -/
theorem exists_tilesWith_swap89 {p q a b : ℕ} [NeZero (p ^ a)]
    [NeZero (q ^ b)]
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))} :
    (∃ D, Paqbr82D2.TilesWith (Paqbr88A2.swap88 X) D)
      ↔ ∃ D, Paqbr82D2.TilesWith X D := by
  constructor
  · rintro ⟨D, hD⟩
    refine ⟨Paqbr88A2.swap88 D, ?_⟩
    have h := tilesWith_swap89 hD
    rwa [Paqbr88A2.swap_swap88] at h
  · rintro ⟨D, hD⟩
    exact ⟨Paqbr88A2.swap88 D, tilesWith_swap89 hD⟩

/-- **Coset descent, `q`-axis** (axis swap of the `p`-axis
descent): spectral pair with `X` nonempty in a `q`-coset
descends to `ZMod (p^a) × ZMod (q^(b-1))`, same
cardinalities, tiling of either descended shore lifts. -/
theorem exists_descent_of_inQCoset89 {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)] [NeZero (q ^ (b - 1))]
    {X Y : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 X Y)
    (hXne : X.Nonempty)
    (hcoset : Paqbr88A3.InQCoset88A3 X) :
    ∃ X' Y' : Finset (ZMod (p ^ a) × ZMod (q ^ (b - 1))),
      Paqbr83C3.SpectralPair2 X' Y'
        ∧ X'.card = X.card ∧ Y'.card = Y.card ∧ X'.Nonempty
        ∧ ((∃ D, Paqbr82D2.TilesWith X' D)
            → ∃ D, Paqbr82D2.TilesWith X D)
        ∧ ((∃ D, Paqbr82D2.TilesWith Y' D)
            → ∃ D, Paqbr82D2.TilesWith Y D) := by
  classical
  have hcoset' : Paqbr88A3.InPCoset88A3 (Paqbr88A2.swap88 X) := by
    intro u hu v hv
    have hu' : u.swap ∈ X := Paqbr88A2.mem_swap88.mp hu
    have hv' : v.swap ∈ X := Paqbr88A2.mem_swap88.mp hv
    exact hcoset u.swap hu' v.swap hv'
  obtain ⟨x0, hx0⟩ := hXne
  have hXne' : (Paqbr88A2.swap88 X).Nonempty :=
    ⟨x0.swap, Paqbr88A2.mem_swap88.mpr (by simpa using hx0)⟩
  obtain ⟨X1, Y1, hspec1, hcardX1, hcardY1, hX1ne,
    hliftX1, hliftY1⟩ :=
    exists_descent_of_inPCoset89 hq hp (Ne.symm hpq) hb ha
      (Paqbr88A2.spectral_swap88.mpr hspec) hXne' hcoset'
  refine ⟨Paqbr88A2.swap88 X1, Paqbr88A2.swap88 Y1,
    Paqbr88A2.spectral_swap88.mpr hspec1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Paqbr88A2.card_swap88, hcardX1, Paqbr88A2.card_swap88]
  · rw [Paqbr88A2.card_swap88, hcardY1, Paqbr88A2.card_swap88]
  · obtain ⟨x1, hx1⟩ := hX1ne
    exact ⟨x1.swap,
      Paqbr88A2.mem_swap88.mpr (by simpa using hx1)⟩
  · intro h
    apply exists_tilesWith_swap89.mp
    apply hliftX1
    exact exists_tilesWith_swap89.mp h
  · intro h
    apply exists_tilesWith_swap89.mp
    apply hliftY1
    exact exists_tilesWith_swap89.mp h

/-- Minimality hypothesis shape of 87A1
`exists_maximal_counterexample87A1`: every nonempty spectral
pair at smaller exponent sum (both exponents `≥ 1`) tiles on
both shores. -/
def MinimalModulus89 (p q a b : ℕ) : Prop :=
  ∀ a' b' : ℕ, 1 ≤ a' → 1 ≤ b' → a' + b' < a + b →
    ∀ _ : NeZero (p ^ a'), ∀ _ : NeZero (q ^ b'),
    ∀ X Y : Finset (ZMod (p ^ a') × ZMod (q ^ b')),
      Paqbr83C3.SpectralPair2 X Y → X.Nonempty →
      (∃ D, Paqbr82D2.TilesWith X D)
        ∧ ∃ D, Paqbr82D2.TilesWith Y D

/-- A descended spectral pair in `ZMod (p^(a-1)) × ZMod (q^b)`
tiles on both shores: by minimality if `a ≥ 2`, by the 87A3
prime-power boundary if `a = 1`. -/
theorem tiles_both_descentP89 {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ (a - 1))] [NeZero (q ^ b)]
    (hmin : MinimalModulus89 p q a b)
    {X' Y' : Finset (ZMod (p ^ (a - 1)) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 X' Y')
    (hX'ne : X'.Nonempty) :
    (∃ D, Paqbr82D2.TilesWith X' D)
      ∧ ∃ D, Paqbr82D2.TilesWith Y' D := by
  by_cases ha1 : a = 1
  · subst ha1
    exact Paqbr87A3.tiles_both_of_exp_zero_left87A3 hq hb
      hX'ne hspec
  · exact hmin (a - 1) b (by omega) hb (by omega)
      inferInstance inferInstance X' Y' hspec hX'ne

/-- Symmetric: descended pair in `ZMod (p^a) × ZMod (q^(b-1))`
tiles on both shores. -/
theorem tiles_both_descentQ89 {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ (b - 1))]
    (hmin : MinimalModulus89 p q a b)
    {X' Y' : Finset (ZMod (p ^ a) × ZMod (q ^ (b - 1)))}
    (hspec : Paqbr83C3.SpectralPair2 X' Y')
    (hX'ne : X'.Nonempty) :
    (∃ D, Paqbr82D2.TilesWith X' D)
      ∧ ∃ D, Paqbr82D2.TilesWith Y' D := by
  by_cases hb1 : b = 1
  · subst hb1
    exact Paqbr87A3.tiles_both_of_exp_zero_right87A3 hp ha
      hX'ne hspec
  · exact hmin a (b - 1) ha (by omega) (by omega)
      inferInstance inferInstance X' Y' hspec hX'ne

/-- **Proposition 8.2 (Malikiosis):** at a divisibility-minimal
modulus (87A1 minimality), a nonempty nontiling spectral
shore `A` and its mate `B` are both primitive.  Proof: the
88A3 Lemma 5.4 trichotomy; a coset alternative for either
shore descends (coset descent above) to a smaller spectral
pair, both of whose shores tile (minimality / prime-power
boundary), and the tiling of the descended `A`-shore —
directly for `A`, through the projected mate for `B` —
lifts back to a tiling of `A`, contradiction. -/
theorem primitive_of_minimal89 {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B)
    (hAne : A.Nonempty)
    (hAnotile : ¬ ∃ D, Paqbr82D2.TilesWith A D)
    (hmin : MinimalModulus89 p q a b) :
    Paqbr87A1.Primitive2 A ∧ Paqbr87A1.Primitive2 B := by
  classical
  haveI : NeZero (p ^ (a - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  haveI : NeZero (q ^ (b - 1)) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have hBne : B.Nonempty := by
    rw [← Finset.card_pos, ← hspec.1, Finset.card_pos]
    exact hAne
  constructor
  · rcases Paqbr88A3.primitive_or_inPCoset_or_inQCoset88A3
        hp hq ha hb A with h | h | h
    · exact h
    · obtain ⟨A', B', hspec', -, -, hA'ne, hliftA, -⟩ :=
        exists_descent_of_inPCoset89 hp hq hpq ha hb hspec
          hAne h
      exact absurd (hliftA
        (tiles_both_descentP89 hp hq ha hb hmin hspec'
          hA'ne).1) hAnotile
    · obtain ⟨A', B', hspec', -, -, hA'ne, hliftA, -⟩ :=
        exists_descent_of_inQCoset89 hp hq hpq ha hb hspec
          hAne h
      exact absurd (hliftA
        (tiles_both_descentQ89 hp hq ha hb hmin hspec'
          hA'ne).1) hAnotile
  · rcases Paqbr88A3.primitive_or_inPCoset_or_inQCoset88A3
        hp hq ha hb B with h | h | h
    · exact h
    · obtain ⟨B', A', hspec', -, -, hB'ne, -, hliftA⟩ :=
        exists_descent_of_inPCoset89 hp hq hpq ha hb hspec.symm
          hBne h
      exact absurd (hliftA
        (tiles_both_descentP89 hp hq ha hb hmin hspec'
          hB'ne).2) hAnotile
    · obtain ⟨B', A', hspec', -, -, hB'ne, -, hliftA⟩ :=
        exists_descent_of_inQCoset89 hp hq hpq ha hb hspec.symm
          hBne h
      exact absurd (hliftA
        (tiles_both_descentQ89 hp hq ha hb hmin hspec'
          hB'ne).2) hAnotile


/-! ## Cycle-quotient descent (Proposition 8.4 engine) -/

/-- Phase identity for cycle quotient: if `p ∣ y.1.val`, then
`char2 x y = char2 (projFirst89 x) (divFirst89 y)`. -/
theorem char2_projFirst_divFirst89 {p q a b : ℕ}
    (hp : p.Prime) (ha : 1 ≤ a)
    [NeZero (p ^ a)] [NeZero (q ^ b)] [NeZero (p ^ (a - 1))]
    {x y : ZMod (p ^ a) × ZMod (q ^ b)}
    (hy : p ∣ y.1.val) :
    Paqbr83C3.char2 x y
      = Paqbr83C3.char2 (projFirst89 x) (divFirst89 y) := by
  have hy1 : y.1
      = ((p * (Paqbr86B1.divQ86B1 y.1).val : ℕ)
        : ZMod (p ^ a)) := by
    have h1 : p * (Paqbr86B1.divQ86B1 y.1).val = y.1.val := by
      rw [Paqbr86B1.val_divQ86B1 hp.pos ha]
      exact Nat.mul_div_cancel' hy
    rw [h1, ZMod.natCast_zmod_val]
  unfold Paqbr83C3.char2 projFirst89 divFirst89
  congr 1
  · have harg : x.1 * y.1
        = ((p * (x.1.val * (Paqbr86B1.divQ86B1 y.1).val)
            : ℕ) : ZMod (p ^ a)) := by
      nth_rewrite 1 [hy1]
      nth_rewrite 1 [← ZMod.natCast_zmod_val x.1]
      rw [← Nat.cast_mul]
      congr 1
      ring
    rw [harg,
      ← Paqbr86B1.stdAddChar_cast_divQ86B1 hp.pos ha
        (x.1.val * (Paqbr86B1.divQ86B1 y.1).val)]
    congr 1
    have hdivcast : Paqbr86B1.divQ86B1 y.1
        = (((Paqbr86B1.divQ86B1 y.1).val : ℕ)
          : ZMod (p ^ (a - 1))) := by
      rw [ZMod.natCast_val, ZMod.cast_id]
    rw [hdivcast, ← Nat.cast_mul,
      ZMod.val_natCast_of_lt (ZMod.val_lt _)]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    exact (Nat.ModEq.mul_right _
      (Nat.mod_modEq x.1.val (p ^ (a - 1)))).symm

/-- Fibers of the projection of a `p`-cycle union have exactly
`p` points. -/
theorem card_fiber_projFirst89 {p q a b : ℕ}
    (hp : p.Prime) (ha : 1 ≤ a)
    [NeZero (p ^ a)] [NeZero (q ^ b)] [NeZero (p ^ (a - 1))]
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hcyc : Paqbr87A2.pCycleUnion87 X)
    {x' : ZMod (p ^ (a - 1)) × ZMod (q ^ b)}
    (hx' : x' ∈ X.image projFirst89) :
    (X.filter (fun x => projFirst89 x = x')).card = p := by
  classical
  obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hx'
  set τ : ZMod (p ^ a) × ZMod (q ^ b) :=
    (((p ^ (a - 1) : ℕ) : ZMod (p ^ a)), 0) with hτ
  have hτ1 : ∀ j : ℕ, (j • τ).1
      = ((j * p ^ (a - 1) : ℕ) : ZMod (p ^ a)) := by
    intro j
    rw [hτ]
    simp only [Prod.smul_fst]
    rw [nsmul_eq_mul, ← Nat.cast_mul]
  have hmem : ∀ j : ℕ, x0 + j • τ ∈ X := by
    intro j
    induction j with
    | zero => simpa using hx0
    | succ j ih =>
      have h : x0 + (j + 1) • τ = (x0 + j • τ) + τ := by
        rw [add_nsmul, one_nsmul]
        abel
      rw [h]
      exact (hcyc (x0 + j • τ)).mp ih
  have hproj : ∀ j : ℕ,
      projFirst89 (x0 + j • τ) = projFirst89 x0 := by
    intro j
    apply Prod.ext
    · show (((x0 + j • τ).1.val % p ^ (a - 1) : ℕ)
          : ZMod (p ^ (a - 1)))
        = ((x0.1.val % p ^ (a - 1) : ℕ)
          : ZMod (p ^ (a - 1)))
      congr 1
      have h1 : (x0 + j • τ).1 = x0.1 + (j • τ).1 := by
        simp [Prod.fst_add]
      have h0 : (j * p ^ (a - 1)) % p ^ (a - 1) = 0 :=
        Nat.dvd_iff_mod_eq_zero.mp ⟨j, by ring⟩
      rw [h1, val_add_mod89 (pow_dvd_pow p (by omega))
          x0.1 ((j • τ).1), hτ1 j,
        ZMod.val_natCast, Nat.add_mod,
        Nat.mod_mod_of_dvd _ (pow_dvd_pow p (by omega)),
        h0, add_zero, Nat.mod_mod]
    · show (x0 + j • τ).2 = x0.2
      simp [hτ, Prod.snd_add]
  have hcard : (Finset.range p).card
      = (X.filter (fun x => projFirst89 x
          = projFirst89 x0)).card := by
    apply Finset.card_bij (fun j _ => x0 + j • τ)
    · intro j hj
      rw [Finset.mem_filter]
      exact ⟨hmem j, hproj j⟩
    · intro j hj j' hj' heq
      rw [Finset.mem_range] at hj hj'
      have hτeq : j • τ = j' • τ := add_left_cancel heq
      have h1 : ((j * p ^ (a - 1) : ℕ) : ZMod (p ^ a))
          = ((j' * p ^ (a - 1) : ℕ) : ZMod (p ^ a)) := by
        have h := congrArg (fun w => w.1) hτeq
        rwa [hτ1 j, hτ1 j'] at h
      have hmodeq : j * p ^ (a - 1) ≡ j' * p ^ (a - 1)
          [MOD p ^ a] :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
      have hpa : p ^ a = p ^ (a - 1) * p := by
        rw [← pow_succ, Nat.sub_add_cancel ha]
      rw [hpa, Nat.mul_comm j (p ^ (a - 1)),
        Nat.mul_comm j' (p ^ (a - 1))] at hmodeq
      unfold Nat.ModEq at hmodeq
      rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
        at hmodeq
      have h2 := Nat.mul_left_cancel (pow_pos hp.pos _)
        hmodeq
      rwa [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at h2
    · intro x hx
      rw [Finset.mem_filter] at hx
      obtain ⟨hxX, hxproj⟩ := hx
      have h1 : x.1.val % p ^ (a - 1)
          = x0.1.val % p ^ (a - 1) := by
        have hv := congrArg (fun w => w.1.val) hxproj
        simp only [projFirst89] at hv
        rwa [ZMod.val_natCast_of_lt
              (Nat.mod_lt _ (pow_pos hp.pos _)),
            ZMod.val_natCast_of_lt
              (Nat.mod_lt _ (pow_pos hp.pos _))] at hv
      have h2 : x.2 = x0.2 := congrArg (fun w => w.2) hxproj
      have hdvd : p ^ (a - 1) ∣ (x.1 - x0.1).val :=
        Paqbr88A1.dvd_val_sub88A1
          (pow_dvd_pow p (by omega)) h1
      set j := (x.1 - x0.1).val / p ^ (a - 1) with hj
      have hj_lt : j < p := by
        rw [hj, Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)]
        calc (x.1 - x0.1).val < p ^ a := ZMod.val_lt _
          _ = p * p ^ (a - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel ha]
      refine ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩
      apply Prod.ext
      · show x0.1 + (j • τ).1 = x.1
        rw [hτ1 j]
        have hd1 : ((j * p ^ (a - 1) : ℕ) : ZMod (p ^ a))
            = x.1 - x0.1 := by
          rw [hj, Nat.mul_comm,
            Nat.mul_div_cancel' hdvd,
            ZMod.natCast_zmod_val]
        rw [hd1]
        abel
      · show x0.2 + (j • τ).2 = x.2
        simp [hτ, h2]
  rw [Finset.card_range] at hcard
  exact hcard.symm

/-- **Cycle-quotient descent, `p`-axis:** if `(X, Y)` is a
spectral pair and `X` is exclusively a union of `p`-cycles,
then the projection `X'` and the divided sub-spectrum
`Y' = {y ∈ Y : p ∣ y.1.val} / p` form a spectral pair in
`ZMod (p^(a-1)) × ZMod (q^b)`, with `|X| = p|X'|`,
`|Y| = p|Y'|` (the latter from `Y[p] = 0`, forced by the pure
order-`p` difference in `X`), `X'` nonempty, and tiling of
`X'` lifts to tiling of `X`.  This is the descent step in
Malikiosis's Proposition 8.4. -/
theorem exists_descent_of_pCycleUnion89 {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)] [NeZero (p ^ (a - 1))]
    {X Y : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 X Y)
    (hXne : X.Nonempty)
    (hcyc : Paqbr87A2.pCycleUnion87 X) :
    ∃ X' Y' : Finset (ZMod (p ^ (a - 1)) × ZMod (q ^ b)),
      Paqbr83C3.SpectralPair2 X' Y'
        ∧ X.card = p * X'.card ∧ Y.card = p * Y'.card
        ∧ X'.Nonempty
        ∧ ((∃ D, Paqbr82D2.TilesWith X' D)
            → ∃ D, Paqbr82D2.TilesWith X D) := by
  classical
  obtain ⟨x0, hx0⟩ := hXne
  have hXne' : X.Nonempty := ⟨x0, hx0⟩
  -- `Y[p] = 0` from the pure order-`p` difference in `X`.
  have hmaskY : Paqbr87A2.mask87 Y 1 0 = 0 := by
    set τ : ZMod (p ^ a) × ZMod (q ^ b) :=
      (((p ^ (a - 1) : ℕ) : ZMod (p ^ a)), 0) with hτ
    have hxτ : x0 + τ ∈ X := (hcyc x0).mp hx0
    have hne : x0 ≠ x0 + τ := by
      intro he
      have h1 : (0 : ZMod (p ^ a))
          = ((p ^ (a - 1) : ℕ) : ZMod (p ^ a)) := by
        have h := congrArg (fun w => w.1) he
        simp only [Prod.fst_add, hτ] at h
        have h2 : x0.1 + 0
            = x0.1 + ((p ^ (a - 1) : ℕ) : ZMod (p ^ a)) := by
          simpa using h
        exact add_left_cancel h2
      exact Paqbr87A1.pure_freq_ne_zero87A1 hp ha h1.symm
    apply Paqbr87A2.mask87_eq_zero_of_diff87 hp hq hpq ha hb
      hspec.symm hx0 hxτ hne (Nat.coprime_one_left p)
      (Nat.coprime_one_left q)
    apply Prod.ext <;> simp [hτ]
  -- Cardinalities.
  have hXcard : X.card = p * (X.image projFirst89).card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := projFirst89 (p := p) (q := q) (a := a) (b := b))
      (t := X.image projFirst89)
      (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩)]
    rw [Finset.sum_congr rfl
      (fun x' hx' => card_fiber_projFirst89 hp ha hcyc hx'),
      Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hYfilter : (Y.filter (fun y => p ∣ y.1.val)).card
      = (Y.filter (fun y => y.1.val % p = 0)).card := by
    congr 1
  have hYcard : Y.card
      = p * (Y.filter (fun y => p ∣ y.1.val)).card := by
    have hchild : ∀ j : ℕ, j < p →
        (Y.filter (fun y => y.1.val % p = j)).card
          = (Y.filter (fun y => y.1.val % p = 0)).card := by
      intro j hj
      have hzero : Paqbr83C3.fourier2 Y
          (((p ^ (a - 1) * 1 : ℕ) : ZMod (p ^ a)), 0) = 0 := by
        have h := hmaskY
        rw [Paqbr88A3.mask87_one_zero88A3] at h
        simpa using h
      have h := Paqbr84C1.childCountQ_eq_of_pureZero hp
        (le_refl 1) ha Y (u := 1) (Nat.coprime_one_left p)
        hzero (r₀ := 0) (by simp) hj hp.pos
      simpa using h
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun y : ZMod (p ^ a) × ZMod (q ^ b) => y.1.val % p)
      (t := Finset.range p)
      (fun y _ => Finset.mem_range.mpr
        (Nat.mod_lt _ hp.pos))]
    rw [Finset.sum_congr rfl
      (fun j hj => hchild j (Finset.mem_range.mp hj)),
      Finset.sum_const, Finset.card_range, smul_eq_mul,
      ← hYfilter]
  have hinjY : Set.InjOn (divFirst89 (p := p) (q := q)
        (a := a) (b := b))
      ↑(Y.filter (fun y => p ∣ y.1.val)) := by
    intro y hy z hz hyz
    rw [Finset.mem_coe, Finset.mem_filter] at hy hz
    have h1 : Paqbr86B1.divQ86B1 y.1
        = Paqbr86B1.divQ86B1 z.1 := congrArg (fun w => w.1) hyz
    have h2 : y.2 = z.2 := congrArg (fun w => w.2) hyz
    have hval : y.1.val = z.1.val := by
      have e1 : y.1.val = p * (y.1.val / p) :=
        (Nat.mul_div_cancel' hy.2).symm
      have e2 : z.1.val = p * (z.1.val / p) :=
        (Nat.mul_div_cancel' hz.2).symm
      have hdiv : y.1.val / p = z.1.val / p := by
        have hv := congrArg ZMod.val h1
        rwa [Paqbr86B1.val_divQ86B1 hp.pos ha,
          Paqbr86B1.val_divQ86B1 hp.pos ha] at hv
      rw [e1, e2, hdiv]
    apply Prod.ext
    · rw [← ZMod.natCast_zmod_val y.1,
        ← ZMod.natCast_zmod_val z.1, hval]
    · exact h2
  have hY'card : ((Y.filter (fun y => p ∣ y.1.val)).image
        divFirst89).card
      = (Y.filter (fun y => p ∣ y.1.val)).card :=
    Finset.card_image_of_injOn hinjY
  refine ⟨X.image projFirst89,
    (Y.filter (fun y => p ∣ y.1.val)).image divFirst89,
    ?_, hXcard, by rw [hY'card]; exact hYcard,
    ⟨projFirst89 x0, by
      exact Finset.mem_image.mpr ⟨x0, hx0, rfl⟩⟩, ?_⟩
  · -- Spectral pair via one-sided orthogonality.
    apply Paqbr88A2.spectralPair2_of_one_sided88
    · apply Nat.mul_left_cancel hp.pos
      rw [← hXcard, hY'card, ← hYcard]
      exact hspec.1
    · intro y' hy' z' hz' hyz'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hz'
      rw [Finset.mem_filter] at hy hz
      have hyz : y ≠ z := fun he => hyz' (by rw [he])
      have hsum0 : ∑ x ∈ X,
          star (Paqbr83C3.char2 x y)
            * Paqbr83C3.char2 x z = 0 :=
        hspec.2.1 y hy.1 z hz.1 hyz
      have hphase : ∀ x ∈ X,
          star (Paqbr83C3.char2 x y)
              * Paqbr83C3.char2 x z
            = star (Paqbr83C3.char2 (projFirst89 x)
                  (divFirst89 y))
                * Paqbr83C3.char2 (projFirst89 x)
                  (divFirst89 z) := by
        intro x _
        rw [char2_projFirst_divFirst89 hp ha hy.2,
          char2_projFirst_divFirst89 hp ha hz.2]
      rw [Finset.sum_congr rfl hphase] at hsum0
      -- Fiber sum: `p` times the descended sum.
      have hfiber : ∑ x ∈ X,
            star (Paqbr83C3.char2 (projFirst89 x)
                (divFirst89 y))
              * Paqbr83C3.char2 (projFirst89 x)
                (divFirst89 z)
          = (p : ℂ) * ∑ x' ∈ X.image projFirst89,
              star (Paqbr83C3.char2 x' (divFirst89 y))
                * Paqbr83C3.char2 x' (divFirst89 z) := by
        rw [← Finset.sum_fiberwise_of_maps_to
          (g := projFirst89 (p := p) (q := q) (a := a) (b := b))
          (t := X.image projFirst89)
          (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩),
          Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x' hx'
        have hconst : (∑ x ∈ X.filter
              (fun x => projFirst89 x = x'),
              star (Paqbr83C3.char2 (projFirst89 x)
                  (divFirst89 y))
                * Paqbr83C3.char2 (projFirst89 x)
                  (divFirst89 z))
            = ∑ _x ∈ X.filter (fun x => projFirst89 x = x'),
              star (Paqbr83C3.char2 x' (divFirst89 y))
                * Paqbr83C3.char2 x' (divFirst89 z) :=
          Finset.sum_congr rfl
            (fun x hx => by
              rw [(Finset.mem_filter.mp hx).2])
        rw [hconst, Finset.sum_const,
          card_fiber_projFirst89 hp ha hcyc hx', nsmul_eq_mul]
      rw [hfiber] at hsum0
      rcases mul_eq_zero.mp hsum0 with h | h
      · exfalso
        have hp0 : p = 0 := by exact_mod_cast h
        exact hp.ne_zero hp0
      · exact h
  · -- Tiling lift.
    rintro ⟨D', hD'⟩
    set D : Finset (ZMod (p ^ a) × ZMod (q ^ b)) :=
      D'.image (fun d0 =>
        (((d0.1.val : ℕ) : ZMod (p ^ a)), d0.2)) with hD
    have hDcard : D.card = D'.card := by
      apply Finset.card_image_of_injOn
      intro d0 _ d0' _ heq
      have h1 : d0.1.val = d0'.1.val := by
        have hv := congrArg (fun w => w.1.val) heq
        simp only [] at hv
        rwa [ZMod.val_natCast_of_lt
              (lt_of_lt_of_le (ZMod.val_lt d0.1)
                (Nat.pow_le_pow_right hp.pos (by omega))),
            ZMod.val_natCast_of_lt
              (lt_of_lt_of_le (ZMod.val_lt d0'.1)
                (Nat.pow_le_pow_right hp.pos (by omega)))] at hv
      have h2 : d0.2 = d0'.2 := congrArg (fun w => w.2) heq
      apply Prod.ext _ h2
      rw [← ZMod.natCast_zmod_val d0.1,
        ← ZMod.natCast_zmod_val d0'.1, h1]
    refine ⟨D, ?_⟩
    apply Paqbr82D2.tilesWith_of_injective_card
    · rintro ⟨x, d⟩ ⟨x', d'⟩ hsum
      have hx := x.2
      have hd := d.2
      have hx' := x'.2
      have hd' := d'.2
      obtain ⟨d0, hd0, hd_eq⟩ := Finset.mem_image.mp hd
      obtain ⟨d0', hd0', hd'_eq⟩ := Finset.mem_image.mp hd'
      have hfirst : x.1.1 + d.1.1 = x'.1.1 + d'.1.1 := by
        have h := congrArg (fun w => w.1) hsum
        simpa [Prod.fst_add] using h
      have hsecond : x.1.2 + d.1.2 = x'.1.2 + d'.1.2 := by
        have h := congrArg (fun w => w.2) hsum
        simpa [Prod.snd_add] using h
      have hdval : d.1.1.val = d0.1.val := by
        rw [← hd_eq]
        simp only []
        exact ZMod.val_natCast_of_lt
          (lt_of_lt_of_le (ZMod.val_lt d0.1)
            (Nat.pow_le_pow_right hp.pos (by omega)))
      have hd'val : d'.1.1.val = d0'.1.val := by
        rw [← hd'_eq]
        simp only []
        exact ZMod.val_natCast_of_lt
          (lt_of_lt_of_le (ZMod.val_lt d0'.1)
            (Nat.pow_le_pow_right hp.pos (by omega)))
      have hproj_eq : projFirst89 x.1 + d0
          = projFirst89 x'.1 + d0' := by
        apply Prod.ext
        · show (projFirst89 x.1).1 + d0.1
            = (projFirst89 x'.1).1 + d0'.1
          have hmodeq : (x.1.1.val % p ^ (a - 1)) + d0.1.val
              ≡ (x'.1.1.val % p ^ (a - 1)) + d0'.1.val
              [MOD p ^ (a - 1)] := by
            have h1 : (x.1.1 + d.1.1).val % p ^ (a - 1)
                = ((x.1.1.val % p ^ (a - 1)) + d0.1.val)
                  % p ^ (a - 1) := by
              rw [val_add_mod89 (pow_dvd_pow p (by omega)),
                hdval]
              simp only [Nat.add_mod, Nat.mod_mod]
            have h2 : (x'.1.1 + d'.1.1).val % p ^ (a - 1)
                = ((x'.1.1.val % p ^ (a - 1)) + d0'.1.val)
                  % p ^ (a - 1) := by
              rw [val_add_mod89 (pow_dvd_pow p (by omega)),
                hd'val]
              simp only [Nat.add_mod, Nat.mod_mod]
            unfold Nat.ModEq
            rw [← h1, ← h2, hfirst]
          have e1 : (projFirst89 x.1).1 + d0.1
              = ((((x.1.1.val % p ^ (a - 1)) + d0.1.val : ℕ))
                : ZMod (p ^ (a - 1))) := by
            unfold projFirst89
            simp only []
            rw [Nat.cast_add, ZMod.natCast_zmod_val]
          have e2 : (projFirst89 x'.1).1 + d0'.1
              = ((((x'.1.1.val % p ^ (a - 1)) + d0'.1.val : ℕ))
                : ZMod (p ^ (a - 1))) := by
            unfold projFirst89
            simp only []
            rw [Nat.cast_add, ZMod.natCast_zmod_val]
          rw [e1, e2]
          exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr
            hmodeq
        · show (projFirst89 x.1).2 + d0.2
            = (projFirst89 x'.1).2 + d0'.2
          have hd2 : d.1.2 = d0.2 := by rw [← hd_eq]
          have hd'2 : d'.1.2 = d0'.2 := by rw [← hd'_eq]
          unfold projFirst89
          simp only []
          rw [hd2, hd'2] at hsecond
          exact hsecond
      have huniq := (hD' (projFirst89 x.1 + d0)).unique
        (y₁ := (⟨projFirst89 x.1,
          Finset.mem_image.mpr ⟨x.1, hx, rfl⟩⟩,
          ⟨d0, hd0⟩))
        (y₂ := (⟨projFirst89 x'.1,
          Finset.mem_image.mpr ⟨x'.1, hx', rfl⟩⟩,
          ⟨d0', hd0'⟩))
        rfl hproj_eq.symm
      have hd0eq : d0 = d0' :=
        congrArg (fun u => u.2.1) huniq
      have hdd : d.1 = d'.1 := by
        rw [← hd_eq, ← hd'_eq, hd0eq]
      have hxx : x.1 = x'.1 := by
        have h : x.1 + d.1 = x'.1 + d'.1 := hsum
        rw [hdd] at h
        exact add_right_cancel h
      exact Prod.ext (Subtype.ext hxx) (Subtype.ext hdd)
    · have htilecard := Paqbr82D2.card_mul_of_tilesWith hD'
      rw [Fintype.card_prod, ZMod.card, ZMod.card] at htilecard
      rw [hDcard, Fintype.card_prod, ZMod.card, ZMod.card]
      have hpa : p ^ a = p * p ^ (a - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel ha]
      calc X.card * D'.card
          = p * ((X.image projFirst89).card * D'.card) := by
            rw [hXcard]; ring
        _ = p * (p ^ (a - 1) * q ^ b) := by rw [htilecard]
        _ = p ^ a * q ^ b := by rw [hpa]; ring

/-- **Cycle-quotient descent, `q`-axis** (axis swap). -/
theorem exists_descent_of_qCycleUnion89 {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)] [NeZero (q ^ (b - 1))]
    {X Y : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 X Y)
    (hXne : X.Nonempty)
    (hcyc : Paqbr87A2.qCycleUnion87 X) :
    ∃ X' Y' : Finset (ZMod (p ^ a) × ZMod (q ^ (b - 1))),
      Paqbr83C3.SpectralPair2 X' Y'
        ∧ X.card = q * X'.card ∧ Y.card = q * Y'.card
        ∧ X'.Nonempty
        ∧ ((∃ D, Paqbr82D2.TilesWith X' D)
            → ∃ D, Paqbr82D2.TilesWith X D) := by
  classical
  have hcyc' : Paqbr87A2.pCycleUnion87 (Paqbr88A2.swap88 X) := by
    have h := (Paqbr88A2.pCycleUnion_iff_swap88
      (p := q) (q := p) (a := b) (b := a)
      (X := Paqbr88A2.swap88 X)).mpr
    rw [Paqbr88A2.swap_swap88] at h
    exact h hcyc
  obtain ⟨x0, hx0⟩ := hXne
  have hXne' : (Paqbr88A2.swap88 X).Nonempty :=
    ⟨x0.swap, Paqbr88A2.mem_swap88.mpr (by simpa using hx0)⟩
  obtain ⟨X1, Y1, hspec1, hcardX1, hcardY1, hX1ne, hliftX1⟩ :=
    exists_descent_of_pCycleUnion89 hq hp (Ne.symm hpq) hb ha
      (Paqbr88A2.spectral_swap88.mpr hspec) hXne' hcyc'
  refine ⟨Paqbr88A2.swap88 X1, Paqbr88A2.swap88 Y1,
    Paqbr88A2.spectral_swap88.mpr hspec1, ?_, ?_, ?_, ?_⟩
  · rw [Paqbr88A2.card_swap88, ← Paqbr88A2.card_swap88 X]
    exact hcardX1
  · rw [Paqbr88A2.card_swap88, ← Paqbr88A2.card_swap88 Y]
    exact hcardY1
  · obtain ⟨x1, hx1⟩ := hX1ne
    exact ⟨x1.swap,
      Paqbr88A2.mem_swap88.mpr (by simpa using hx1)⟩
  · intro h
    apply exists_tilesWith_swap89.mp
    apply hliftX1
    exact exists_tilesWith_swap89.mp h

/-- **Proposition 8.4 (Malikiosis):** at a divisibility-minimal
modulus, the nonempty nontiling spectral shore `A` is not
exclusively a union of `p`-cycles and not exclusively a union
of `q`-cycles.  Proof: cycle-quotient descent to a smaller
spectral pair, which tiles by minimality / prime-power
boundary, and the tiling lifts back to `A`.  (Exclusivity of
the mate is Corollary 10.8, not proved here.) -/
theorem not_exclusive_of_minimal89 {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B)
    (hAne : A.Nonempty)
    (hAnotile : ¬ ∃ D, Paqbr82D2.TilesWith A D)
    (hmin : MinimalModulus89 p q a b) :
    ¬ Paqbr87A2.pCycleUnion87 A
      ∧ ¬ Paqbr87A2.qCycleUnion87 A := by
  classical
  haveI : NeZero (p ^ (a - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  haveI : NeZero (q ^ (b - 1)) := ⟨pow_ne_zero _ hq.ne_zero⟩
  constructor
  · intro hcyc
    obtain ⟨A', B', hspec', -, -, hA'ne, hliftA⟩ :=
      exists_descent_of_pCycleUnion89 hp hq hpq ha hb hspec
        hAne hcyc
    exact hAnotile (hliftA
      (tiles_both_descentP89 hp hq ha hb hmin hspec'
        hA'ne).1)
  · intro hcyc
    obtain ⟨A', B', hspec', -, -, hA'ne, hliftA⟩ :=
      exists_descent_of_qCycleUnion89 hp hq hpq ha hb hspec
        hAne hcyc
    exact hAnotile (hliftA
      (tiles_both_descentQ89 hp hq ha hb hmin hspec'
        hA'ne).1)

/-- **Theorem 10.9 prerequisites package (this line's part):**
at a minimal modulus, a nonempty nontiling spectral shore
`A` with mate `B` satisfies: both shores primitive
(Proposition 8.2), `A` not exclusively `p`- or `q`-cycles
(Proposition 8.4), and `A[N] = B[N] = 0` (Corollary 8.3 via
88A1).  The remaining Theorem 10.9 inputs — mate nontiling /
non-exclusivity and the pure zeros `A[p], A[q], B[p], B[q]` —
are not claimed here. -/
theorem theorem10_9_prereq89 {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B)
    (hAne : A.Nonempty)
    (hAnotile : ¬ ∃ D, Paqbr82D2.TilesWith A D)
    (hmin : MinimalModulus89 p q a b) :
    Paqbr87A1.Primitive2 A ∧ Paqbr87A1.Primitive2 B
      ∧ ¬ Paqbr87A2.pCycleUnion87 A
      ∧ ¬ Paqbr87A2.qCycleUnion87 A
      ∧ Paqbr87A2.mask87 A a b = 0
      ∧ Paqbr87A2.mask87 B a b = 0 := by
  obtain ⟨hAprim, hBprim⟩ :=
    primitive_of_minimal89 hp hq hpq ha hb hspec hAne
      hAnotile hmin
  obtain ⟨hAp, hAq⟩ :=
    not_exclusive_of_minimal89 hp hq hpq ha hb hspec hAne
      hAnotile hmin
  obtain ⟨hAN, hBN⟩ :=
    Paqbr88A1.cor83_mask87_full_eq_zero88A1 hp hq hpq ha hb
      hspec hAprim hBprim
  exact ⟨hAprim, hBprim, hAp, hAq, hAN, hBN⟩

/-! ## Regression (`p = 2` included, genuine calls) -/

/-- Regression:
(1) equidistribution production genuinely called on the
`q`-cycle `{(0,0),(0,1),(0,2)} ⊆ ZMod (2^2) × ZMod (3^1)`
at layer `m = 0` (mask zeros from 88A2 Lemma 10.2 converse);
(2) the Theorem 10.9 prerequisites package genuinely called
at `p = 2, q = 3` under minimal-counterexample hypotheses;
(3) Proposition 10.4 mixed-zero packages genuinely called
under their literal mate inputs. -/
theorem regression89A2 :
    Paqbr88A1.EquidistQ88A1
        ({(0, 0), (0, 1), (0, 2)} :
          Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))) 0
      ∧ (∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
          ∀ _ : NeZero (2 ^ a), ∀ _ : NeZero (3 ^ b),
          ∀ A B : Finset (ZMod (2 ^ a) × ZMod (3 ^ b)),
            Paqbr83C3.SpectralPair2 A B → A.Nonempty
            → (¬ ∃ D, Paqbr82D2.TilesWith A D)
            → MinimalModulus89 2 3 a b
            → Paqbr87A1.Primitive2 A ∧ Paqbr87A1.Primitive2 B
              ∧ ¬ Paqbr87A2.pCycleUnion87 A
              ∧ ¬ Paqbr87A2.qCycleUnion87 A
              ∧ Paqbr87A2.mask87 A a b = 0
              ∧ Paqbr87A2.mask87 B a b = 0)
      ∧ (∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
          ∀ _ : NeZero (2 ^ a), ∀ _ : NeZero (3 ^ b),
          ∀ A B : Finset (ZMod (2 ^ a) × ZMod (3 ^ b)),
            Paqbr83C3.SpectralPair2 A B
            → ¬ Paqbr87A2.qCycleUnion87 B
            → Paqbr87A2.mask87 B 0 b = 0
            → ¬ Paqbr87A2.pCycleUnion87 B
            → Paqbr87A2.mask87 B a 0 = 0
            → (∃ m : ℕ, m < a
                ∧ Paqbr87A2.mask87 A (m + 1) 1 = 0)
              ∧ ∃ t : ℕ, t < b
                ∧ Paqbr87A2.mask87 A 1 (t + 1) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · apply equidistQ_of_mask_zeros89 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    intro s _
    apply Paqbr87A2.mask87_eq_zero_of_qCycleUnion87
      (by norm_num) (by norm_num)
    show ∀ x : ZMod (2 ^ 2) × ZMod (3 ^ 1),
      x ∈ ({(0, 0), (0, 1), (0, 2)} :
        Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1)))
        ↔ x + (0, ((3 ^ (1 - 1) : ℕ) : ZMod (3 ^ 1)))
          ∈ ({(0, 0), (0, 1), (0, 2)} :
            Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1)))
    decide
  · intro a b ha hb i1 i2 A B hspec hAne hAnotile hmin
    exact theorem10_9_prereq89 (by norm_num) (by norm_num)
      (by norm_num) ha hb hspec hAne hAnotile hmin
  · intro a b ha hb i1 i2 A B hspec hBq hBqb hBp hBpa
    obtain ⟨m, hm, -, -, hAm⟩ :=
      prop104_mixed_zero89 (by norm_num) (by norm_num)
        (by norm_num) ha hb hspec hBq hBqb
    obtain ⟨t, ht, -, -, hAt⟩ :=
      prop104_mixed_zero_swap89 (by norm_num) (by norm_num)
        (by norm_num) ha hb hspec hBp hBpa
    exact ⟨⟨m, hm, hAm⟩, ⟨t, ht, hAt⟩⟩

#check @equidistQ_of_mask_zeros89
#check @equidistP_of_mask_zeros89
#check @mask_eq_zero_exact_layer89
#check @mask_eq_zero_exact_layer_swap89
#check @prop104_mixed_zero89
#check @prop104_mixed_zero_swap89
#check @exists_descent_of_inPCoset89
#check @exists_descent_of_inQCoset89
#check @primitive_of_minimal89
#check @exists_descent_of_pCycleUnion89
#check @exists_descent_of_qCycleUnion89
#check @not_exclusive_of_minimal89
#check @theorem10_9_prereq89
#check @regression89A2

#print axioms stdAddChar_cast_pow89
#print axioms sum_transform_mul_char2_neg89
#print axioms agg_transform89
#print axioms agg_transform_eq_zero89
#print axioms aggCount89_eq_of_mod_eq89
#print axioms equidistQ_of_mask_zeros89
#print axioms equidistP_of_mask_zeros89
#print axioms mask_eq_zero_exact_layer89
#print axioms mask_eq_zero_exact_layer_swap89
#print axioms prop104_mixed_zero89
#print axioms exists_mq89
#print axioms prop104_mixed_zero_swap89
#print axioms char2_divFirst_projFirst89
#print axioms exists_descent_of_inPCoset89
#print axioms tilesWith_swap89
#print axioms exists_descent_of_inQCoset89
#print axioms primitive_of_minimal89
#print axioms char2_projFirst_divFirst89
#print axioms card_fiber_projFirst89
#print axioms exists_descent_of_pCycleUnion89
#print axioms exists_descent_of_qCycleUnion89
#print axioms not_exclusive_of_minimal89
#print axioms theorem10_9_prereq89
#print axioms regression89A2

/-!
## Residuals restated (end of module)

Not proved here, and not assumed anywhere above except as
literal named hypotheses:

* Mate non-exclusivity and pure full-level zeros
  (`¬ qCycleUnion87 B`, `¬ pCycleUnion87 B`,
  `B[q^b] = B[p^a] = 0`): inputs of
  `prop104_mixed_zero89` / `prop104_mixed_zero_swap89`
  (Theorem 10.9(2)/(3) for the mate; Corollary 10.8 needs
  mate nontiling, 88A3 residual R1).  With them supplied,
  R7 is closed: `A[p^(m+1) q] = A[p q^(m_q(B)+1)] = 0` at
  the maximal layers, equidistribution derived from the
  zeros above the layer (scaled Lemma 10.2), not assumed.
* Proposition 8.2 and 8.4 are proved for the nontiling
  shore at a minimal modulus (both shores primitive;
  `A` not exclusively cycles).  Mate exclusivity
  (Corollary 10.8) remains open here.
* Lemma 10.3 comparison, absorption-freeness at all levels
  (Lemma 9.6 + maximality, 88A2), and the endpoint
  `hTwoPrimary'` are other lines / still open.  PAQBR is
  not unconditional.
-/

end Paqbr89A2
