module

public import Mathlib
public import PaqBRC.PaqbrBatch88C2
public import PaqBRC.PaqbrBatch88C3

@[expose] public section

/-!
# Batch89 C2: audit and strengthening of the 88C3
# contradiction wiring

Audit of the three 88C3 residuals and their exact
consumption points (all verified against the compiled
88C3/87C3/88C2 sources):

* `hThm109_88` is consumed exactly once per maximal
  counterexample (87A1 package), all five components used:
  `¬ qCycleUnion87 B`, `mask87 B 0 b = 0`, `mask87 A 1 0 = 0`
  feed 87A2 `exists_m_k_K87`; `mask87 A 0 1 = 0` and
  `AbsFreeP A` feed 88C3 `false_of_mask_data88`.  No
  component is unused and none can be dropped from this
  chain without a new argument.
* `hMalikiosis88` is consumed exactly once, as the `hres`
  argument of `exists_m_k_K87`, at the single `m < a`
  produced inside that lemma (with `mask87 B (a-m) b ≠ 0`
  and maximality).  Its stated form already matches this
  consumption exactly.
* `hWeight88` is **overstated**: 88C3 states it for
  `v ≤ a`, but 87C3 `false_of_minimal_counterexample87`
  consumes `hweight` only for `v ≤ k`, and the produced
  `k` satisfies `k < K ≤ a`, hence `k < a` and `v = a` is
  never consumed.  Moreover 88C2 `hweight88` discharges
  `v = 0`, empty classes and contained classes, so the
  only genuine Lemma 4.4 input is total-weight `R_v`
  (`InLocal83C1 p v (totalWeight87C2 …)`) for interior
  classes `1 ≤ v ≤ k` with strict count
  `0 < qCnt87 … < card`.  Since `k` is produced inside
  the argument, the exact a-priori scope is `1 ≤ v < a`.

## What is proved here

* Nonempty/card transfer across shores and axis swap
  (unconditional): `A.Nonempty ↔ B.Nonempty` for a
  spectral pair, swapped sets nonempty, card preserved.
* `false_of_thm109_data89`: single-instance elimination
  with `hWeight88` replaced by the exact interior
  total-weight `R_v` input at `1 ≤ v < a` (strict count),
  via 88C2 `hweight88` + 88C3 `false_of_mask_data88`.
  Also the intermediate `v < a` weight form.
* Conditional tops (`tiles_both_ordered_conditional89`,
  `hTwoPrimary'_conditional89`,
  `paqbr_cyclic_iff_conditional89`) with the third
  residual weakened to that exact interior `R_v`
  hypothesis (explicit, literal, no supply `Prop`), so
  the Lemma 4.4 line (89C1) only has to prove interior
  classes `1 ≤ v < a`, never `v = a`, `v = 0`, empty or
  contained classes.
* Axis order both directions explicitly (`p < q` and
  `q < p`), `p = 2` on either axis, and the
  `B.Nonempty` shore variant.
* The weakening is genuine, not a relabelling: by 88C2
  `hweight_body_iff_inLocal_total88` the weight body at
  an interior class is, under the (4.2) count (derived
  from the mask zeros in the chain), exactly the
  total-weight `R_v` statement, while `v = a`, `v = 0`,
  empty and contained classes are simply never needed.

`hTwoPrimary'` and PAQBR are **not** claimed
unconditional: `hThm109_88`, `hMalikiosis88` and the
interior `R_v` input remain explicit hypotheses in
every conditional theorem below.
-/

namespace Paqbr89C2

open Finset

variable {p q a b : ℕ} [NeZero (p ^ a)] [NeZero (q ^ b)]
  {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}

/-! ## Nonempty / card transfer (unconditional) -/

/-- The mate shore is nonempty iff the first shore is:
cardinalities of a spectral pair are equal.  This is the
transfer 88C3 uses when `B` is the nontiling shore, and
the reason the single `A.Nonempty` premise of
`hTwoPrimary'` suffices for both shores. -/
theorem nonempty_snd_iff89 (hspec : Paqbr83C3.SpectralPair2 A B) :
    A.Nonempty ↔ B.Nonempty := by
  rw [← Finset.card_pos, ← Finset.card_pos, hspec.1]

theorem nonempty_snd89 (hspec : Paqbr83C3.SpectralPair2 A B)
    (hA : A.Nonempty) : B.Nonempty :=
  (nonempty_snd_iff89 hspec).mp hA

theorem nonempty_fst89 (hspec : Paqbr83C3.SpectralPair2 A B)
    (hB : B.Nonempty) : A.Nonempty :=
  (nonempty_snd_iff89 hspec).mpr hB

/-- Both shores nonempty from either one (the exact
premise shape the maximal-counterexample production and
the both-shores conclusion need). -/
theorem nonempty_both89 (hspec : Paqbr83C3.SpectralPair2 A B)
    (hA : A.Nonempty) : A.Nonempty ∧ B.Nonempty :=
  ⟨hA, nonempty_snd89 hspec hA⟩

omit [NeZero (p ^ a)] [NeZero (q ^ b)] in
/-- Axis swap preserves nonemptiness (the `q < p`
direction of `hTwoPrimary'` feeds the ordered case
exactly this). -/
theorem nonempty_swap89 (hA : A.Nonempty) :
    (Paqbr86B1.swapSet86B1 A).Nonempty :=
  hA.image Prod.swap

omit [NeZero (p ^ a)] [NeZero (q ^ b)] in
theorem card_swap89 :
    (Paqbr86B1.swapSet86B1 A).card = A.card :=
  Finset.card_image_of_injective A Prod.swap_injective

/-! ## Single-instance elimination with the exact
interior `R_v` input (Lemma 4.4 scope corrected) -/

/-- **Minimal counterexample does not exist, interior
`R_v` form**: exactly 88C3 `false_of_thm109_data88` with
the overstated `hweight` at `v ≤ a` replaced by
total-weight `R_v` for interior classes `1 ≤ v < a`
with strict count `0 < qCnt87 … < card`.  The produced
`k` satisfies `k < a`, so `v ≤ k` classes are covered;
`v = 0`, empty and contained classes are discharged by
88C2 `hweight88`; `v = a` is never consumed.  The other
inputs are verbatim: Theorem 10.9 items and the
Malikiosis 10.3/10.4 residual `hres`. -/
theorem false_of_thm109_data89 (hp : p.Prime) (hq : q.Prime)
    (hpq_lt : p < q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hspec : Paqbr83C3.SpectralPair2 A B) (hA : A.Nonempty)
    (hBq : ¬ Paqbr87A2.qCycleUnion87 B)
    (hBqb : Paqbr87A2.mask87 B 0 b = 0)
    (hAp : Paqbr87A2.mask87 A 1 0 = 0)
    (hAq : Paqbr87A2.mask87 A 0 1 = 0)
    (habs : Paqbr87A1.AbsFreeP A)
    (hres : ∀ m : ℕ, m < a →
      Paqbr87A2.mask87 B (a - m) b ≠ 0 →
      (∀ j : ℕ, m < j → j ≤ a →
        Paqbr87A2.mask87 B (a - j) b = 0) →
      ∃ mqB : ℕ, Paqbr87A2.Malikiosis103_10487 A B m mqB)
    (hRv : ∀ v : ℕ, 1 ≤ v → v < a → ∀ ε : ℕ, ε < p ^ v →
      ∀ α : ℕ, α < q →
      0 < Paqbr87C3.qCnt87 (Paqbr87C3.pClass87 A v ε) α →
      Paqbr87C3.qCnt87 (Paqbr87C3.pClass87 A v ε) α
        < (Paqbr87C3.pClass87 A v ε).card →
      Paqbr83C1.InLocal83C1 p v
        (Paqbr87C2.totalWeight87C2 A
          (Paqbr87C2.rowClass87C2 A v ε α))) :
    False := by
  obtain ⟨m, k, K, -, hK, hk1, hkK, hKa, -, hcomp, hkzero,
    hk1ne, -, hAKne, hAKq⟩ :=
    Paqbr87A2.exists_m_k_K87 hp hq (ne_of_lt hpq_lt) ha hb
      hBq hBqb hAp hres
  have hka : k < a := by omega
  refine Paqbr88C3.false_of_mask_data88 hp hq hpq_lt hb hspec
    hA hK hk1 hkK hKa hcomp hkzero hk1ne hAKne hAKq hAq habs ?_
  exact Paqbr88C2.hweight88 hp hq hb hA hka.le
    (fun j hj hjk =>
      Paqbr88C3.maskP87_iff_mask87_88.mpr (hkzero j hj hjk))
    (Paqbr88C3.maskQ_iff_mask87_88.mpr hAq)
    (fun v hv1 hvk ε hε α hα hpos hlt =>
      hRv v hv1 (by omega) ε hε α hα hpos hlt)

/-- Intermediate form: weight body only at `v < a`
(`v = a` dropped from 88C3's `hWeight88`), everything
else verbatim 88C3. -/
theorem false_of_thm109_data_weight_lt89 (hp : p.Prime)
    (hq : q.Prime) (hpq_lt : p < q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hspec : Paqbr83C3.SpectralPair2 A B) (hA : A.Nonempty)
    (hBq : ¬ Paqbr87A2.qCycleUnion87 B)
    (hBqb : Paqbr87A2.mask87 B 0 b = 0)
    (hAp : Paqbr87A2.mask87 A 1 0 = 0)
    (hAq : Paqbr87A2.mask87 A 0 1 = 0)
    (habs : Paqbr87A1.AbsFreeP A)
    (hres : ∀ m : ℕ, m < a →
      Paqbr87A2.mask87 B (a - m) b ≠ 0 →
      (∀ j : ℕ, m < j → j ≤ a →
        Paqbr87A2.mask87 B (a - j) b = 0) →
      ∃ mqB : ℕ, Paqbr87A2.Malikiosis103_10487 A B m mqB)
    (hweight : ∀ v : ℕ, v < a → ∀ ε : ℕ, ε < p ^ v →
      (Paqbr87C3.pClass87 A v ε).Nonempty → ∀ α : ℕ, α < q →
      ∃ wtot μ cA : ℚ, Paqbr83C1.InLocal83C1 p v wtot
        ∧ wtot = (Paqbr87C3.qCnt87
            (Paqbr87C3.pClass87 A v ε) α : ℚ) / μ
        ∧ μ = cA / q
        ∧ cA = (p : ℚ) ^ v * (Paqbr87C3.pClass87 A v ε).card
        ∧ cA ≠ 0) :
    False := by
  obtain ⟨m, k, K, -, hK, hk1, hkK, hKa, -, hcomp, hkzero,
    hk1ne, -, hAKne, hAKq⟩ :=
    Paqbr87A2.exists_m_k_K87 hp hq (ne_of_lt hpq_lt) ha hb
      hBq hBqb hAp hres
  exact Paqbr88C3.false_of_mask_data88 hp hq hpq_lt hb hspec
    hA hK hk1 hkK hKa hcomp hkzero hk1ne hAKne hAKq hAq habs
    (fun v hv => hweight v (by omega))

/-! ## Conditional tops with the weakened third residual

The three hypotheses below are stated literally (no new
`Prop` definition packaging the goal); the antecedent is
exactly the maximal-counterexample package of 87A1
`exists_maximal_counterexample87A1`, verbatim as in
88C3.  `hThm109_88` and `hMalikiosis88` are byte-identical
in shape to 88C3; `hRv89` replaces `hWeight88`: interior
total-weight `R_v` at `1 ≤ v < a` with strict count only.
**Conditional** throughout. -/

variable
  (hThm109_88 : ∀ p q a b : ℕ, p.Prime → q.Prime → p < q →
    1 ≤ a → 1 ≤ b → ∀ [NeZero (p ^ a)] [NeZero (q ^ b)],
    ∀ A B : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
      Paqbr83C3.SpectralPair2 A B → A.Nonempty →
      (¬ ∃ D, Paqbr82D2.TilesWith A D) →
      (∀ X : Finset (ZMod (p ^ a) × ZMod (q ^ b)), X.Nonempty →
        (∃ Y, Paqbr83C3.SpectralPair2 X Y) →
        (¬ ∃ D, Paqbr82D2.TilesWith X D) → X.card ≤ A.card) →
      (∀ a' b' : ℕ, 1 ≤ a' → 1 ≤ b' → a' + b' < a + b →
        ∀ _ : NeZero (p ^ a'), ∀ _ : NeZero (q ^ b'),
        ∀ X Y : Finset (ZMod (p ^ a') × ZMod (q ^ b')),
          Paqbr83C3.SpectralPair2 X Y → X.Nonempty →
          (∃ D, Paqbr82D2.TilesWith X D)
            ∧ ∃ D, Paqbr82D2.TilesWith Y D) →
      ¬ Paqbr87A2.qCycleUnion87 B
        ∧ Paqbr87A2.mask87 B 0 b = 0
        ∧ Paqbr87A2.mask87 A 1 0 = 0
        ∧ Paqbr87A2.mask87 A 0 1 = 0
        ∧ Paqbr87A1.AbsFreeP A)
  (hMalikiosis88 : ∀ p q a b : ℕ, p.Prime → q.Prime → p < q →
    1 ≤ a → 1 ≤ b → ∀ [NeZero (p ^ a)] [NeZero (q ^ b)],
    ∀ A B : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
      Paqbr83C3.SpectralPair2 A B → A.Nonempty →
      (¬ ∃ D, Paqbr82D2.TilesWith A D) →
      (∀ X : Finset (ZMod (p ^ a) × ZMod (q ^ b)), X.Nonempty →
        (∃ Y, Paqbr83C3.SpectralPair2 X Y) →
        (¬ ∃ D, Paqbr82D2.TilesWith X D) → X.card ≤ A.card) →
      (∀ a' b' : ℕ, 1 ≤ a' → 1 ≤ b' → a' + b' < a + b →
        ∀ _ : NeZero (p ^ a'), ∀ _ : NeZero (q ^ b'),
        ∀ X Y : Finset (ZMod (p ^ a') × ZMod (q ^ b')),
          Paqbr83C3.SpectralPair2 X Y → X.Nonempty →
          (∃ D, Paqbr82D2.TilesWith X D)
            ∧ ∃ D, Paqbr82D2.TilesWith Y D) →
      ∀ m : ℕ, m < a →
        Paqbr87A2.mask87 B (a - m) b ≠ 0 →
        (∀ j : ℕ, m < j → j ≤ a →
          Paqbr87A2.mask87 B (a - j) b = 0) →
        ∃ mqB : ℕ, Paqbr87A2.Malikiosis103_10487 A B m mqB)
  (hRv89 : ∀ p q a b : ℕ, p.Prime → q.Prime → p < q →
    1 ≤ a → 1 ≤ b → ∀ [NeZero (p ^ a)] [NeZero (q ^ b)],
    ∀ A B : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
      Paqbr83C3.SpectralPair2 A B → A.Nonempty →
      (¬ ∃ D, Paqbr82D2.TilesWith A D) →
      (∀ X : Finset (ZMod (p ^ a) × ZMod (q ^ b)), X.Nonempty →
        (∃ Y, Paqbr83C3.SpectralPair2 X Y) →
        (¬ ∃ D, Paqbr82D2.TilesWith X D) → X.card ≤ A.card) →
      (∀ a' b' : ℕ, 1 ≤ a' → 1 ≤ b' → a' + b' < a + b →
        ∀ _ : NeZero (p ^ a'), ∀ _ : NeZero (q ^ b'),
        ∀ X Y : Finset (ZMod (p ^ a') × ZMod (q ^ b')),
          Paqbr83C3.SpectralPair2 X Y → X.Nonempty →
          (∃ D, Paqbr82D2.TilesWith X D)
            ∧ ∃ D, Paqbr82D2.TilesWith Y D) →
      ∀ v : ℕ, 1 ≤ v → v < a → ∀ ε : ℕ, ε < p ^ v →
        ∀ α : ℕ, α < q →
        0 < Paqbr87C3.qCnt87 (Paqbr87C3.pClass87 A v ε) α →
        Paqbr87C3.qCnt87 (Paqbr87C3.pClass87 A v ε) α
          < (Paqbr87C3.pClass87 A v ε).card →
        Paqbr83C1.InLocal83C1 p v
          (Paqbr87C2.totalWeight87C2 A
            (Paqbr87C2.rowClass87C2 A v ε α)))

include hThm109_88 hMalikiosis88 hRv89 in
/-- Ordered case `p < q` of conditional `hTwoPrimary'`
with the weakened third residual: a nontiling shore
produces (87A1, swapping shores if `B` is nontiling,
nonemptiness transferred by `nonempty_snd89`) a maximal
counterexample, eliminated by `false_of_thm109_data89`.
**Conditional** on the three named residuals. -/
theorem tiles_both_ordered_conditional89
    (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (ha : 0 < a) (hb : 0 < b) [NeZero (p ^ a)] [NeZero (q ^ b)]
    (A B : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (hA : A.Nonempty) (hspec : Paqbr83C3.SpectralPair2 A B) :
    (∃ D, Paqbr82D2.TilesWith A D)
      ∧ ∃ D, Paqbr82D2.TilesWith B D := by
  by_cases htileA : ∃ D, Paqbr82D2.TilesWith A D
  · by_cases htileB : ∃ D, Paqbr82D2.TilesWith B D
    · exact ⟨htileA, htileB⟩
    · exfalso
      obtain ⟨a', b', ha', hb', i1, i2, A', B', hspec', hA', -,
        hnotile', -, -, -, hmax', hmin'⟩ :=
        Paqbr87A1.exists_maximal_counterexample87A1 hp hq hpq
          ⟨a, b, ha, hb, ⟨pow_ne_zero a hp.ne_zero⟩,
            ⟨pow_ne_zero b hq.ne_zero⟩, B, A, hspec.symm,
            nonempty_snd89 hspec hA, htileB⟩
      haveI := i1
      haveI := i2
      obtain ⟨hBq, hBqb, hAp, hAq, habs⟩ :=
        hThm109_88 p q a' b' hp hq hpq ha' hb' A' B' hspec' hA'
          hnotile' hmax' hmin'
      exact false_of_thm109_data89 hp hq hpq ha' hb' hspec' hA'
        hBq hBqb hAp hAq habs
        (hMalikiosis88 p q a' b' hp hq hpq ha' hb' A' B' hspec'
          hA' hnotile' hmax' hmin')
        (hRv89 p q a' b' hp hq hpq ha' hb' A' B' hspec'
          hA' hnotile' hmax' hmin')
  · exfalso
    obtain ⟨a', b', ha', hb', i1, i2, A', B', hspec', hA', -,
      hnotile', -, -, -, hmax', hmin'⟩ :=
      Paqbr87A1.exists_maximal_counterexample87A1 hp hq hpq
        ⟨a, b, ha, hb, ⟨pow_ne_zero a hp.ne_zero⟩,
          ⟨pow_ne_zero b hq.ne_zero⟩, A, B, hspec, hA, htileA⟩
    haveI := i1
    haveI := i2
    obtain ⟨hBq, hBqb, hAp, hAq, habs⟩ :=
      hThm109_88 p q a' b' hp hq hpq ha' hb' A' B' hspec' hA'
        hnotile' hmax' hmin'
    exact false_of_thm109_data89 hp hq hpq ha' hb' hspec' hA'
      hBq hBqb hAp hAq habs
      (hMalikiosis88 p q a' b' hp hq hpq ha' hb' A' B' hspec'
        hA' hnotile' hmax' hmin')
      (hRv89 p q a' b' hp hq hpq ha' hb' A' B' hspec'
        hA' hnotile' hmax' hmin')

include hThm109_88 hMalikiosis88 hRv89 in
/-- **Conditional `hTwoPrimary'`** (verbatim 87A3/88C3
endpoint shape: nonempty, distinct primes including
`2`, arbitrary positive exponents, both shores tile),
modulo exactly `hThm109_88`, `hMalikiosis88` and the
weakened interior `hRv89`.  Unordered case is 87A3 axis
swap.  **Not** unconditional. -/
theorem hTwoPrimary'_conditional89
    (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 0 < a) (hb : 0 < b) [NeZero (p ^ a)] [NeZero (q ^ b)]
    (A B : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (hA : A.Nonempty) (hspec : Paqbr83C3.SpectralPair2 A B) :
    (∃ D, Paqbr82D2.TilesWith A D)
      ∧ ∃ D, Paqbr82D2.TilesWith B D :=
  Paqbr87A3.hTwoPrimary'_of_ordered87A3
    (fun p q a b hp hq hpq ha hb _ _ A B hA hspec =>
      tiles_both_ordered_conditional89 hThm109_88
        hMalikiosis88 hRv89 p q a b hp hq hpq ha hb A B
        hA hspec)
    p q a b hp hq hpq ha hb A B hA hspec

include hThm109_88 hMalikiosis88 hRv89 in
/-- Axis order `q < p` explicitly (the direction where
the smaller prime is on the second axis): same
conditional conclusion, via axis swap inside
`hTwoPrimary'_conditional89`.  **Conditional**. -/
theorem tiles_both_of_gt_conditional89
    (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime) (hqp : q < p)
    (ha : 0 < a) (hb : 0 < b) [NeZero (p ^ a)] [NeZero (q ^ b)]
    (A B : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (hA : A.Nonempty) (hspec : Paqbr83C3.SpectralPair2 A B) :
    (∃ D, Paqbr82D2.TilesWith A D)
      ∧ ∃ D, Paqbr82D2.TilesWith B D :=
  hTwoPrimary'_conditional89 hThm109_88 hMalikiosis88 hRv89
    p q a b hp hq (ne_of_gt hqp) ha hb A B hA hspec

include hThm109_88 hMalikiosis88 hRv89 in
/-- `B.Nonempty` shore variant: the nonempty premise may
be placed on either shore (transfer by
`nonempty_fst89`).  **Conditional**. -/
theorem tiles_both_of_snd_nonempty_conditional89
    (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 0 < a) (hb : 0 < b) [NeZero (p ^ a)] [NeZero (q ^ b)]
    (A B : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (hB : B.Nonempty) (hspec : Paqbr83C3.SpectralPair2 A B) :
    (∃ D, Paqbr82D2.TilesWith A D)
      ∧ ∃ D, Paqbr82D2.TilesWith B D :=
  hTwoPrimary'_conditional89 hThm109_88 hMalikiosis88 hRv89
    p q a b hp hq hpq ha hb A B (nonempty_fst89 hspec hB) hspec

include hThm109_88 hMalikiosis88 hRv89 in
/-- `p = 2` on the first axis (`2 < q`), arbitrary
positive exponents.  **Conditional** on the three
residuals; no step in the chain excludes `p = 2`
(87A1/87A2/87C3/88C2 all allow it). -/
theorem tiles_both_two_lt_conditional89
    (q a b : ℕ) (hq : q.Prime) (h2q : 2 < q)
    (ha : 0 < a) (hb : 0 < b) [NeZero (2 ^ a)] [NeZero (q ^ b)]
    (A B : Finset (ZMod (2 ^ a) × ZMod (q ^ b)))
    (hA : A.Nonempty) (hspec : Paqbr83C3.SpectralPair2 A B) :
    (∃ D, Paqbr82D2.TilesWith A D)
      ∧ ∃ D, Paqbr82D2.TilesWith B D :=
  tiles_both_ordered_conditional89 hThm109_88 hMalikiosis88
    hRv89 2 q a b (by norm_num) hq h2q ha hb A B hA hspec

include hThm109_88 hMalikiosis88 hRv89 in
/-- `2` on the second axis (`2 < p`): the `q = 2`
boundary, reached by axis swap.  **Conditional**. -/
theorem tiles_both_gt_two_conditional89
    (p a b : ℕ) (hp : p.Prime) (h2p : 2 < p)
    (ha : 0 < a) (hb : 0 < b) [NeZero (p ^ a)] [NeZero (2 ^ b)]
    (A B : Finset (ZMod (p ^ a) × ZMod (2 ^ b)))
    (hA : A.Nonempty) (hspec : Paqbr83C3.SpectralPair2 A B) :
    (∃ D, Paqbr82D2.TilesWith A D)
      ∧ ∃ D, Paqbr82D2.TilesWith B D :=
  tiles_both_of_gt_conditional89 hThm109_88 hMalikiosis88
    hRv89 p 2 a b hp (by norm_num) h2p ha hb A B hA hspec

include hThm109_88 hMalikiosis88 hRv89 in
/-- **Conditional literal cyclic PAQBR iff** (ordered
`p < q < r`, `p = 2` allowed): 86E1
`paqbr_cyclic_iff_ordered86E1` fed with
`hTwoPrimary'_conditional89`; sole remaining inputs are
`hThm109_88`, `hMalikiosis88`, interior `hRv89`.
**Not** unconditional. -/
theorem paqbr_cyclic_iff_conditional89 {p q r a b : ℕ}
    [NeZero (p ^ a)] [NeZero (q ^ b)] [NeZero r]
    [NeZero (p ^ a * q ^ b * r)]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq_lt : p < q) (hqr_lt : q < r) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∀ X : Finset (ZMod (p ^ a * q ^ b * r)), X.Nonempty →
      ((∃ Y, Y.Nonempty ∧ Paqbr83C3.CyclicSpectralPair X Y) ↔
        ∃ D, Paqbr82D2.TilesWith X D) :=
  Paqbr86E1.paqbr_cyclic_iff_ordered86E1 hp hq hr hpq_lt
    hqr_lt ha hb
    (fun A B hA hspec =>
      hTwoPrimary'_conditional89 hThm109_88 hMalikiosis88
        hRv89 p q a b hp hq (ne_of_lt hpq_lt) ha hb A B
        hA hspec)

/-! ## Regression (`p = 2` genuinely called, both axes) -/

include hThm109_88 hMalikiosis88 hRv89 in
/-- Regression: (1) nonempty/card transfer on the
concrete singleton spectral pair in
`ZMod (2^1) × ZMod (3^1)`; (2) conditional literal
PAQBR iff at `(2, 3, 5)`, arbitrary positive exponents,
from exactly the three residuals with the weakened
interior `hRv89`; (3) `2` on the second axis
(`ZMod (3^a) × ZMod (2^b)`) and on the first axis
(`ZMod (2^a) × ZMod (3^b)`), both genuinely called. -/
theorem regression89 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (({(0, 1)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))).Nonempty
      ∧ Finset.Nonempty (Paqbr86B1.swapSet86B1
          ({(1, 0)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))))
      ∧ (Paqbr86B1.swapSet86B1
          ({(1, 0)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1)))).card
          = 1)
    ∧ (∀ X : Finset (ZMod (2 ^ a * 3 ^ b * 5)), X.Nonempty →
        ((∃ Y, Y.Nonempty ∧ Paqbr83C3.CyclicSpectralPair X Y)
          ↔ ∃ D, Paqbr82D2.TilesWith X D))
    ∧ (∀ A B : Finset (ZMod (3 ^ a) × ZMod (2 ^ b)),
        A.Nonempty → Paqbr83C3.SpectralPair2 A B →
        (∃ D, Paqbr82D2.TilesWith A D)
          ∧ ∃ D, Paqbr82D2.TilesWith B D)
    ∧ (∀ A B : Finset (ZMod (2 ^ a) × ZMod (3 ^ b)),
        A.Nonempty → Paqbr83C3.SpectralPair2 A B →
        (∃ D, Paqbr82D2.TilesWith A D)
          ∧ ∃ D, Paqbr82D2.TilesWith B D) := by
  have hspec : Paqbr83C3.SpectralPair2
      ({(1, 0)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1)))
      ({(0, 1)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))) := by
    refine ⟨rfl, ?_, ?_⟩
    · intro y hy z hz hyz
      simp only [Finset.mem_singleton] at hy hz
      exact absurd (hy.trans hz.symm) hyz
    · intro y hy z hz hyz
      simp only [Finset.mem_singleton] at hy hz
      exact absurd (hy.trans hz.symm) hyz
  haveI : NeZero (2 ^ a) := ⟨pow_ne_zero a (by norm_num)⟩
  haveI : NeZero (3 ^ b) := ⟨pow_ne_zero b (by norm_num)⟩
  haveI : NeZero (3 ^ a) := ⟨pow_ne_zero a (by norm_num)⟩
  haveI : NeZero (2 ^ b) := ⟨pow_ne_zero b (by norm_num)⟩
  haveI : NeZero (5 : ℕ) := ⟨by norm_num⟩
  haveI : NeZero (2 ^ a * 3 ^ b * 5) := ⟨by positivity⟩
  refine ⟨⟨nonempty_snd89 hspec (by simp),
      nonempty_swap89 (by simp), by rw [card_swap89]; simp⟩,
    paqbr_cyclic_iff_conditional89 hThm109_88 hMalikiosis88
      hRv89 (p := 2) (q := 3) (r := 5) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ha hb,
    fun A B hA hspec =>
      tiles_both_gt_two_conditional89 hThm109_88
        hMalikiosis88 hRv89 3 a b (by norm_num) (by norm_num)
        ha hb A B hA hspec,
    fun A B hA hspec =>
      tiles_both_two_lt_conditional89 hThm109_88
        hMalikiosis88 hRv89 3 a b (by norm_num) (by norm_num)
        ha hb A B hA hspec⟩

#check @nonempty_snd_iff89
#check @nonempty_snd89
#check @nonempty_fst89
#check @nonempty_both89
#check @nonempty_swap89
#check @card_swap89
#check @false_of_thm109_data89
#check @false_of_thm109_data_weight_lt89
#check @tiles_both_ordered_conditional89
#check @hTwoPrimary'_conditional89
#check @tiles_both_of_gt_conditional89
#check @tiles_both_of_snd_nonempty_conditional89
#check @tiles_both_two_lt_conditional89
#check @tiles_both_gt_two_conditional89
#check @paqbr_cyclic_iff_conditional89
#check @regression89

#print axioms nonempty_snd_iff89
#print axioms nonempty_snd89
#print axioms nonempty_fst89
#print axioms nonempty_both89
#print axioms nonempty_swap89
#print axioms card_swap89
#print axioms false_of_thm109_data89
#print axioms false_of_thm109_data_weight_lt89
#print axioms tiles_both_ordered_conditional89
#print axioms hTwoPrimary'_conditional89
#print axioms tiles_both_of_gt_conditional89
#print axioms tiles_both_of_snd_nonempty_conditional89
#print axioms tiles_both_two_lt_conditional89
#print axioms tiles_both_gt_two_conditional89
#print axioms paqbr_cyclic_iff_conditional89
#print axioms regression89

end Paqbr89C2
