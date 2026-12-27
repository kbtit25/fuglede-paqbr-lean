module

public import Mathlib
public import PaqBRC.PaqbrBatch90A1
public import PaqBRC.PaqbrBatch90A2
public import PaqBRC.PaqbrBatch90A3
public import PaqBRC.PaqbrBatch90B1
public import PaqBRC.PaqbrBatch90B2

@[expose] public section

/-!
# Batch90 E1: integration — A-chain closed, B-chain modulo `hJ90`

Five lines consumed: 90A1 (mate nontiling modulo
`mask87 A 0 b = 0`), 90A2 (thin pure zeros), 90A3 (full pure
zeros from thin), 90B1 (Lemma 2.5 `J_{j,c}` assembly body),
90B2 (Theorem 2 interior induction modulo `hJ`, `hmaskQ`,
pinned `k`/`hBzero`).  89E1's three residuals are
`hMate89`, `hPure89`, `hRv89` (variable block there).

## A-chain: `hMate89` and `hPure89` closed unconditionally

At the exact maximal-counterexample antecedent (ordered
primes `p < q`, `1 ≤ a`, `1 ≤ b`, spectral pair `A B`,
`A.Nonempty`, `A` nontiling, `A` maximum-cardinality
nontiling spectral, both shores tiling at every smaller
exponent sum):

1. 90A2 `pureB_thin90`: mate thin zeros
   `mask87 B 1 0 = 0 ∧ mask87 B 0 1 = 0`, no mate
   hypothesis (Malikiosis (10.1) for shore `A`).
2. 90A3 `pureB_of_thin90` with shores swapped
   (`A := B`, `B := A`, `hspec.symm`, nonempty shore `A`,
   thin inputs from step 1): `A`-shore full zeros
   `mask87 A 0 b = 0 ∧ mask87 A a 0 = 0`
   (Proposition 10.4 pure part for `A`).  No axis swap is
   involved; `p`/`q` and `a`/`b` are unchanged, only the
   two shores exchange roles.
3. 90A1 `hMate90_of_maskA_zero_b90` fed `mask87 A 0 b = 0`
   from step 2: `hMate90`, verbatim the 89E1 `hMate89`
   statement (Corollary 10.7, mate nontiling).
4. 90A2 `pureA90` fed mate nontiling from step 3 as its
   explicit `hBnotile`: `A`-shore thin zeros
   `mask87 A 1 0 = 0 ∧ mask87 A 0 1 = 0`.
5. 90A3 `pureB90` fed step 4 as `hAp`/`hAq`: `B`-shore
   full zeros `mask87 B 0 b = 0 ∧ mask87 B a 0 = 0`.

Steps 4+5 are `hPure90`, verbatim the 89E1 `hPure89`
statement.  Hence 89E1's assembled `hThm109_88` and
`hMalikiosis88` inputs are also unconditional here
(`hThm109_88_90`, `hMalikiosis88_90`).

## B-chain: everything fed except Lemma 2.5 saturation `hJ`

90B2 `hRv90` (paper scope `1 ≤ v ≤ k`) has three residual
inputs; two are discharged here and one is not:

* `hmaskQ : fourier2 A (0, q^(b-1)) = 0` is
  `mask87 A 0 1 = 0` (step 4) via 88C3
  `maskQ_iff_mask87_88`.  Discharged.
* Pinned `k` + `hBzero`: inside the elimination
  (`false_of_thm109_data90`) `k` is produced by 87A2
  `exists_m_k_K87` (so `1 ≤ k < K ≤ a`, in particular
  `k < a`), `mask87 A j 0 = 0` for `1 ≤ j ≤ k`,
  `mask87 A (k+1) 0 ≠ 0`, and `hBzero` for `h < k` is
  `mask87 B (a-h) b = 0` translated by 88C3
  `maskB87_iff_mask87_88`.  Discharged.  The literal
  89E1 `hRv89` shape (`1 ≤ v < a`, before `k` is known)
  is *not* claimed: 89C2's audit shows the consumer only
  ever uses `v ≤ k` (89C2 `false_of_thm109_data89` feeds
  `hweight88` at `v ≤ k < a`), so the elimination here
  is the `v ≤ k` form directly, with the strict-count
  side condition of `hRv89` retained.
* `hJ` (Lemma 2.5 `J_{j,c}` fixed-row assembly conclusion
  in saturated form): **not discharged**.  It is carried
  as the single explicit hypothesis `hJ90` below,
  quantified over the maximal-counterexample antecedent,
  the pinned `k`, and parent-strict interior steps
  `v + 1 ≤ k` (parent strictness is exactly what the
  strict-count induction needs: child strict implies
  parent strict, `strict_parent90`).  The conclusion is
  90B2's `hJ` conclusion verbatim: if every
  `freq88C1`-fiber of `F_{v+1,0}` lies in a single part,
  some `c < q^(b-1)` is nonempty and saturated for every
  child, `cnt(c) · σ_i = 1`.

  Why 90B1 does not close `hJ` on the actual
  `F_{v+1,0}`/`w_child` data: 90B1's saturation routes
  need, at level `q^(b-1)` with `ζ'`, `z = freq88C1`,
  `w = w_child`, either (i) a full progression of support
  rows (`saturated_of_progression90`: every
  `t < q^(b-1)` in the support of `w_child`, i.e. every
  `t`-fiber of the child row class nonempty — not known
  and not implied by the maximal antecedent), or (ii)
  fiber block-diagonality of `P(F_{v+1,0}, w_child)`
  (`saturated_of_blockDiag90`: entries vanish across
  distinct frequency residues — but those entries depend
  only on the frequency difference, so this would force
  the child weight's Fourier transform to vanish at every
  nonzero difference, i.e. `w_child` constant — again not
  available), or (iii) a fixed restriction row
  (`saturated_of_fixed_J90`), whose equality at a fiber
  point is itself equivalent to `cnt(c) · σ_i = 1`, so
  assuming it would be circular.  Deriving (i) or (ii),
  or the fixed row directly, from the Theorem 2 Case-2
  `B_st`-diagonal data at the fiber level (paper §2.5
  (2.8) assembly, including the `ℓ = 1`
  coefficient-comparison finish where 89B2 gives equality
  of `J_e` coefficients rather than vanishing) is the
  exact remaining source step; 90B1's footer records the
  same residual.  Note `hJ90` also asserts every child
  total is `1 / cnt(c) > 0`; ruling out an empty child
  class at a parent-strict step is part of that same
  Lemma 2.5 step, not a consequence of 90B1/90B2 alone.
  No `σ ∈ R_v` is assumed and no supply `Prop` is
  introduced: `hJ90` is a literal hypothesis in the
  theorem statements, in the style of 89E1's variable
  residuals.

## Tops (conditional on `hJ90` only)

`hTwoPrimary'_conditional90E1` (distinct primes, either
may be `2`, either axis order, both shores tile),
`paqbr_cyclic_iff_conditional90E1` (ordered `p < q < r`),
and `paqbr_cyclic_iff_conditional90E1_terminal`
(arbitrary odd terminal, via 86E1) are proved modulo
exactly `hJ90`; every other input is discharged above.
**PAQBR is not claimed unconditional.**  With `hJ90`
proved (Lemma 2.5 Case-2 fiber assembly), these become
the unconditional two-primary endpoint and literal PAQBR
iff with no external proof propositions.
-/

namespace Paqbr90E1

open Finset

/-! ## A-chain: `hMate90` and `hPure90` (89E1 residuals,
verbatim, unconditional) -/

/-- **Mate nontiling at the maximal counterexample**
(Malikiosis Corollary 10.7): verbatim the 89E1 `hMate89`
statement, now proved.  Chain: 90A2 `pureB_thin90` (mate
thin zeros, no mate hypothesis) → 90A3 `pureB_of_thin90`
with shores swapped (`mask87 A 0 b = 0`) → 90A1
`hMate90_of_maskA_zero_b90`. -/
theorem hMate90 :
    ∀ p q a b : ℕ, p.Prime → q.Prime → p < q →
      1 ≤ a → 1 ≤ b → ∀ [NeZero (p ^ a)] [NeZero (q ^ b)],
      ∀ A B : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
        Paqbr83C3.SpectralPair2 A B → A.Nonempty →
        (¬ ∃ D, Paqbr82D2.TilesWith A D) →
        (∀ X : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
          X.Nonempty →
          (∃ Y, Paqbr83C3.SpectralPair2 X Y) →
          (¬ ∃ D, Paqbr82D2.TilesWith X D) →
          X.card ≤ A.card) →
        (∀ a' b' : ℕ, 1 ≤ a' → 1 ≤ b' → a' + b' < a + b →
          ∀ _ : NeZero (p ^ a'), ∀ _ : NeZero (q ^ b'),
          ∀ X Y : Finset (ZMod (p ^ a') × ZMod (q ^ b')),
            Paqbr83C3.SpectralPair2 X Y → X.Nonempty →
            (∃ D, Paqbr82D2.TilesWith X D)
              ∧ ∃ D, Paqbr82D2.TilesWith Y D) →
        ¬ ∃ D, Paqbr82D2.TilesWith B D := by
  intro p q a b hp hq hpq ha hb _ _ A B hspec hAne
    hAnotile hmax hsmaller
  obtain ⟨hBp, hBq⟩ := Paqbr90A2.pureB_thin90 hp hq hpq
    ha hb hspec hAne hAnotile hmax hsmaller
  obtain ⟨hA0b, -⟩ := Paqbr90A3.pureB_of_thin90 hp hq
    (ne_of_lt hpq) ha hb hspec.symm hAne hBp hBq
  exact Paqbr90A1.hMate90_of_maskA_zero_b90 p q a b hp hq
    hpq ha hb A B hspec hAne hAnotile hmax hsmaller hA0b

/-- **Four pure zeros at the maximal counterexample**
(Theorem 10.9(3)/(10.8), Proposition 10.4 pure part):
verbatim the 89E1 `hPure89` statement, now proved.
Chain: `hMate90` above → 90A2 `pureA90` (`A`-shore thin
zeros, mate nontiling fed as `hBnotile`) → 90A3 `pureB90`
(`B`-shore full zeros, thin zeros fed as `hAp`/`hAq`). -/
theorem hPure90 :
    ∀ p q a b : ℕ, p.Prime → q.Prime → p < q →
      1 ≤ a → 1 ≤ b → ∀ [NeZero (p ^ a)] [NeZero (q ^ b)],
      ∀ A B : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
        Paqbr83C3.SpectralPair2 A B → A.Nonempty →
        (¬ ∃ D, Paqbr82D2.TilesWith A D) →
        (∀ X : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
          X.Nonempty →
          (∃ Y, Paqbr83C3.SpectralPair2 X Y) →
          (¬ ∃ D, Paqbr82D2.TilesWith X D) →
          X.card ≤ A.card) →
        (∀ a' b' : ℕ, 1 ≤ a' → 1 ≤ b' → a' + b' < a + b →
          ∀ _ : NeZero (p ^ a'), ∀ _ : NeZero (q ^ b'),
          ∀ X Y : Finset (ZMod (p ^ a') × ZMod (q ^ b')),
            Paqbr83C3.SpectralPair2 X Y → X.Nonempty →
            (∃ D, Paqbr82D2.TilesWith X D)
              ∧ ∃ D, Paqbr82D2.TilesWith Y D) →
        Paqbr87A2.mask87 A 1 0 = 0
          ∧ Paqbr87A2.mask87 A 0 1 = 0
          ∧ Paqbr87A2.mask87 B 0 b = 0
          ∧ Paqbr87A2.mask87 B a 0 = 0 := by
  intro p q a b hp hq hpq ha hb _ _ A B hspec hAne
    hAnotile hmax hsmaller
  have hmate : ¬ ∃ D, Paqbr82D2.TilesWith B D :=
    hMate90 p q a b hp hq hpq ha hb A B hspec hAne
      hAnotile hmax hsmaller
  obtain ⟨hAp, hAq⟩ := Paqbr90A2.pureA90 hp hq hpq ha hb
    hspec hAne hAnotile hmax hsmaller hmate
  obtain ⟨hBqb, hBpa⟩ := Paqbr90A3.pureB90 hp hq hpq ha hb
    hspec hAne hAnotile hmax hsmaller hAp hAq
  exact ⟨hAp, hAq, hBqb, hBpa⟩

/-- **`hThm109_88` unconditional**: 89E1's assembly fed
`hMate90`/`hPure90`. -/
theorem hThm109_88_90 :
    ∀ p q a b : ℕ, p.Prime → q.Prime → p < q →
      1 ≤ a → 1 ≤ b → ∀ [NeZero (p ^ a)] [NeZero (q ^ b)],
      ∀ A B : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
        Paqbr83C3.SpectralPair2 A B → A.Nonempty →
        (¬ ∃ D, Paqbr82D2.TilesWith A D) →
        (∀ X : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
          X.Nonempty →
          (∃ Y, Paqbr83C3.SpectralPair2 X Y) →
          (¬ ∃ D, Paqbr82D2.TilesWith X D) →
          X.card ≤ A.card) →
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
          ∧ Paqbr87A1.AbsFreeP A :=
  Paqbr89E1.hThm10988_of_mate_pure89 hMate90 hPure90

/-- **`hMalikiosis88` unconditional**: 89E1's assembly fed
`hMate90`/`hPure90`. -/
theorem hMalikiosis88_90 :
    ∀ p q a b : ℕ, p.Prime → q.Prime → p < q →
      1 ≤ a → 1 ≤ b → ∀ [NeZero (p ^ a)] [NeZero (q ^ b)],
      ∀ A B : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
        Paqbr83C3.SpectralPair2 A B → A.Nonempty →
        (¬ ∃ D, Paqbr82D2.TilesWith A D) →
        (∀ X : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
          X.Nonempty →
          (∃ Y, Paqbr83C3.SpectralPair2 X Y) →
          (¬ ∃ D, Paqbr82D2.TilesWith X D) →
          X.card ≤ A.card) →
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
          ∃ mqB : ℕ, Paqbr87A2.Malikiosis103_10487 A B m mqB :=
  Paqbr89E1.hMalikiosis88_of_mate_pure89 hMate90 hPure90

/-! ## B-chain: strict-count interior `R_v` at `v ≤ k`,
modulo the single Lemma 2.5 saturation hypothesis `hJ90` -/

/-- Child strict count implies parent strict count: a
point of the child class in residue `α` (resp. outside
`α`) is such a point of the parent class. -/
theorem strict_parent90 {p q a b v ε α i : ℕ}
    (hp : 0 < p) (hε : ε < p ^ v) (hi : i < p)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hpos : 0 < Paqbr87C3.qCnt87
      (Paqbr87C3.pClass87 A (v + 1) (ε + i * p ^ v)) α)
    (hlt : Paqbr87C3.qCnt87
        (Paqbr87C3.pClass87 A (v + 1) (ε + i * p ^ v)) α
      < (Paqbr87C3.pClass87 A (v + 1) (ε + i * p ^ v)).card) :
    0 < Paqbr87C3.qCnt87 (Paqbr87C3.pClass87 A v ε) α
      ∧ Paqbr87C3.qCnt87 (Paqbr87C3.pClass87 A v ε) α
        < (Paqbr87C3.pClass87 A v ε).card := by
  classical
  have hsub : Paqbr87C3.pClass87 A (v + 1) (ε + i * p ^ v)
      ⊆ Paqbr87C3.pClass87 A v ε := by
    intro x hx
    exact ((Paqbr87C3.mem_pClass_child_iff87 hp hε hi).mp
      hx).1
  constructor
  · obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at hx
    exact Finset.card_pos.mpr
      ⟨x, Finset.mem_filter.mpr ⟨hsub hx.1, hx.2⟩⟩
  · obtain ⟨x, hxchild, hxα⟩ :
        ∃ x ∈ Paqbr87C3.pClass87 A (v + 1) (ε + i * p ^ v),
          x.2.val % q ≠ α := by
      by_contra hcon
      push_neg at hcon
      have hfilter :
          (Paqbr87C3.pClass87 A (v + 1)
              (ε + i * p ^ v)).filter
            (fun x => x.2.val % q = α)
            = Paqbr87C3.pClass87 A (v + 1) (ε + i * p ^ v) :=
        Finset.filter_true_of_mem hcon
      exact absurd (congrArg Finset.card hfilter)
        (ne_of_lt hlt)
    have hxpar := hsub hxchild
    have hss : (Paqbr87C3.pClass87 A v ε).filter
          (fun x => x.2.val % q = α)
        ⊂ Paqbr87C3.pClass87 A v ε := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      intro heq
      apply hxα
      have hxmem : x ∈ (Paqbr87C3.pClass87 A v ε).filter
          (fun x => x.2.val % q = α) := by
        rw [heq]; exact hxpar
      exact (Finset.mem_filter.mp hxmem).2
    exact Finset.card_lt_card hss

/- The single remaining B-chain input, stated literally
(no supply `Prop` definition): Lemma 2.5 `J_{j,c}`
fixed-row assembly in saturated form (90B2's `hJ`
conclusion verbatim), quantified over the maximal
counterexample, the pinned `k` (`1 ≤ k < a`,
`mask87 A j 0 = 0` for `1 ≤ j ≤ k`,
`mask87 A (k + 1) 0 ≠ 0`), and parent-strict interior
steps `v + 1 ≤ k`.  See the module header for why 90B1's
progression/block-diagonal/fixed-row routes do not
discharge it on the actual `F_{v+1,0}`/`w_child` data,
and for the exact source step (Theorem 2 Case-2
`B_st`-diagonal fiber assembly, §2.5 (2.8), `ℓ = 1`
finish). -/
variable
  (hJ90 : ∀ p q a b : ℕ, ∀ (hp : p.Prime), q.Prime →
    p < q → 1 ≤ a → 1 ≤ b →
    ∀ [NeZero (p ^ a)] [NeZero (q ^ b)],
    ∀ A B : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
      Paqbr83C3.SpectralPair2 A B → A.Nonempty →
      (¬ ∃ D, Paqbr82D2.TilesWith A D) →
      (∀ X : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
        X.Nonempty →
        (∃ Y, Paqbr83C3.SpectralPair2 X Y) →
        (¬ ∃ D, Paqbr82D2.TilesWith X D) →
        X.card ≤ A.card) →
      (∀ a' b' : ℕ, 1 ≤ a' → 1 ≤ b' → a' + b' < a + b →
        ∀ _ : NeZero (p ^ a'), ∀ _ : NeZero (q ^ b'),
        ∀ X Y : Finset (ZMod (p ^ a') × ZMod (q ^ b')),
          Paqbr83C3.SpectralPair2 X Y → X.Nonempty →
          (∃ D, Paqbr82D2.TilesWith X D)
            ∧ ∃ D, Paqbr82D2.TilesWith Y D) →
      ∀ k : ℕ, 1 ≤ k → k < a →
        (∀ j : ℕ, 1 ≤ j → j ≤ k →
          Paqbr87A2.mask87 A j 0 = 0) →
        Paqbr87A2.mask87 A (k + 1) 0 ≠ 0 →
        ∀ v ε α : ℕ, v + 1 ≤ k → ε < p ^ v → α < q →
          0 < Paqbr87C3.qCnt87
              (Paqbr87C3.pClass87 A v ε) α →
          Paqbr87C3.qCnt87 (Paqbr87C3.pClass87 A v ε) α
            < (Paqbr87C3.pClass87 A v ε).card →
          (∀ ξ η : Paqbr88C1.repSet88C1 q b
                (Paqbr88C1.cycleCol88C1 (v + 1) 0 B),
              Paqbr88C1.freq88C1 ξ = Paqbr88C1.freq88C1 η
                → Paqbr90B2.part90 hp.pos ξ
                  = Paqbr90B2.part90 hp.pos η) →
          ∃ c : ℕ, c < q ^ (b - 1)
            ∧ 0 < Paqbr87B2.cnt87B2
                (Paqbr88C1.freq88C1 (p := p) (a := a)
                  (q := q) (b := b)
                  (D := Paqbr88C1.cycleCol88C1 (v + 1) 0 B))
                (q ^ (b - 1)) c
            ∧ ∀ i : Fin p,
              (Paqbr87B2.cnt87B2
                  (Paqbr88C1.freq88C1 (p := p) (a := a)
                    (q := q) (b := b)
                    (D := Paqbr88C1.cycleCol88C1
                      (v + 1) 0 B))
                  (q ^ (b - 1)) c : ℚ)
                * Paqbr87B2.total87B2 (q ^ (b - 1))
                    (fun t : ℕ => Paqbr87C2.rowWeight87C2 A
                      (Paqbr87C2.rowClass87C2 A (v + 1)
                        (ε + (i : ℕ) * p ^ v) α) t) = 1)

include hJ90 in
/-- **Interior total `R_v` at paper scope `1 ≤ v ≤ k`,
strict-count form**, at a maximal counterexample with
pinned `k`: 90B2's Theorem 2 induction
(`inLocal_child_of_parent90`) run only at strict classes
(child strict ⇒ parent strict, `strict_parent90`, so
`hJ90` is only ever invoked at parent-strict steps).
`hmaskQ` is discharged from `hPure90`
(`mask87 A 0 1 = 0` via 88C3 `maskQ_iff_mask87_88`);
`hBzero` is the pinned-`k` Lemma 4.3 input, fed by the
elimination below.  Sole remaining input: `hJ90`. -/
theorem hRv90_strict90 {p q a b k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B) (hA : A.Nonempty)
    (hnotile : ¬ ∃ D, Paqbr82D2.TilesWith A D)
    (hmax : ∀ X : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
      X.Nonempty → (∃ Y, Paqbr83C3.SpectralPair2 X Y) →
      (¬ ∃ D, Paqbr82D2.TilesWith X D) → X.card ≤ A.card)
    (hsmaller : ∀ a' b' : ℕ, 1 ≤ a' → 1 ≤ b' →
      a' + b' < a + b →
      ∀ _ : NeZero (p ^ a'), ∀ _ : NeZero (q ^ b'),
      ∀ X Y : Finset (ZMod (p ^ a') × ZMod (q ^ b')),
        Paqbr83C3.SpectralPair2 X Y → X.Nonempty →
        (∃ D, Paqbr82D2.TilesWith X D)
          ∧ ∃ D, Paqbr82D2.TilesWith Y D)
    (hk1 : 1 ≤ k) (hka : k < a)
    (hkzero : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      Paqbr87A2.mask87 A j 0 = 0)
    (hk1ne : Paqbr87A2.mask87 A (k + 1) 0 ≠ 0)
    (hBzero : ∀ h < k, Paqbr83C3.fourier2 B
      (((p ^ h : ℕ) : ZMod (p ^ a)), 1) = 0) :
    ∀ v : ℕ, 1 ≤ v → v ≤ k → ∀ ε : ℕ, ε < p ^ v →
      ∀ α : ℕ, α < q →
      0 < Paqbr87C3.qCnt87 (Paqbr87C3.pClass87 A v ε) α →
      Paqbr87C3.qCnt87 (Paqbr87C3.pClass87 A v ε) α
        < (Paqbr87C3.pClass87 A v ε).card →
      Paqbr83C1.InLocal83C1 p v
        (Paqbr87C2.totalWeight87C2 A
          (Paqbr87C2.rowClass87C2 A v ε α)) := by
  classical
  obtain ⟨-, hAq, -, -⟩ := hPure90 p q a b hp hq hpq ha hb
    A B hspec hA hnotile hmax hsmaller
  have hmaskQ : Paqbr83C3.fourier2 A
      (0, ((q ^ (b - 1) : ℕ) : ZMod (q ^ b))) = 0 :=
    Paqbr88C3.maskQ_iff_mask87_88.mpr hAq
  have key : ∀ v : ℕ, v ≤ k → ∀ ε : ℕ, ε < p ^ v →
      ∀ α : ℕ, α < q →
      0 < Paqbr87C3.qCnt87 (Paqbr87C3.pClass87 A v ε) α →
      Paqbr87C3.qCnt87 (Paqbr87C3.pClass87 A v ε) α
        < (Paqbr87C3.pClass87 A v ε).card →
      Paqbr83C1.InLocal83C1 p v
        (Paqbr87C2.totalWeight87C2 A
          (Paqbr87C2.rowClass87C2 A v ε α)) := by
    intro v
    induction v with
    | zero =>
      intro _ ε hε α hα _ _
      have hε0 : ε = 0 := by simpa using hε
      subst hε0
      apply Paqbr88C2.inLocal_total_zero_level88 hp hq.pos hb
        hA.card_pos.ne' hα
      rw [Paqbr88C2.rowClass87C2_zero_zero]
      exact Paqbr87C1.card_rowClassQ87C1 hq hb hmaskQ hα
    | succ v ih =>
      intro hvk ε hε α hα hpos hlt
      have hε0 : ε % p ^ v < p ^ v :=
        Nat.mod_lt _ (pow_pos hp.pos v)
      have hdigit : ε / p ^ v < p := by
        rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos v)]
        calc ε < p ^ (v + 1) := hε
          _ = p * p ^ v := by rw [pow_succ']
      have hdecomp : ε % p ^ v + (ε / p ^ v) * p ^ v = ε := by
        rw [Nat.mul_comm]
        exact Nat.mod_add_div ε (p ^ v)
      have hpos' : 0 < Paqbr87C3.qCnt87
          (Paqbr87C3.pClass87 A (v + 1)
            (ε % p ^ v + (ε / p ^ v) * p ^ v)) α := by
        rw [hdecomp]; exact hpos
      have hlt' : Paqbr87C3.qCnt87
            (Paqbr87C3.pClass87 A (v + 1)
              (ε % p ^ v + (ε / p ^ v) * p ^ v)) α
          < (Paqbr87C3.pClass87 A (v + 1)
              (ε % p ^ v + (ε / p ^ v) * p ^ v)).card := by
        rw [hdecomp]; exact hlt
      obtain ⟨hparpos, hparlt⟩ :=
        strict_parent90 hp.pos hε0 hdigit hpos' hlt'
      have h := Paqbr90B2.inLocal_child_of_parent90 hp hq
        (ne_of_lt hpq) hb hk1 hka.le hspec hA hBzero hvk
        hε0 hα
        (hJ90 p q a b hp hq hpq ha hb A B hspec hA hnotile
          hmax hsmaller k hk1 hka hkzero hk1ne v
          (ε % p ^ v) α hvk hε0 hα hparpos hparlt)
        (ih (by omega) (ε % p ^ v) hε0 α hα hparpos
          hparlt)
        ⟨ε / p ^ v, hdigit⟩
      rwa [hdecomp] at h
  intro v _ hvk ε hε α hα hpos hlt
  exact key v hvk ε hε α hα hpos hlt

include hJ90 in
/-- **Maximal counterexample elimination, `v ≤ k` form**:
89C2 `false_of_thm109_data89` with the interior input
supplied at paper scope only.  Theorem 10.9 data and the
Malikiosis residual are unconditional (`hThm109_88_90`,
`hMalikiosis88_90`); `k` is pinned by 87A2
`exists_m_k_K87` (`1 ≤ k < K ≤ a`), `hBzero` (`h < k`)
is translated from `mask87 B (a - h) b = 0` by 88C3
`maskB87_iff_mask87_88`, and the weight body is 88C2
`hweight88` fed `hRv90_strict90` at `v ≤ k` (depth
`v = a`, and the literal `v < a` quantification of
89E1 `hRv89` before `k` is known, are never needed).
Sole remaining input: `hJ90`. -/
theorem false_of_thm109_data90 {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq_lt : p < q)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B) (hA : A.Nonempty)
    (hnotile : ¬ ∃ D, Paqbr82D2.TilesWith A D)
    (hmax : ∀ X : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
      X.Nonempty → (∃ Y, Paqbr83C3.SpectralPair2 X Y) →
      (¬ ∃ D, Paqbr82D2.TilesWith X D) → X.card ≤ A.card)
    (hsmaller : ∀ a' b' : ℕ, 1 ≤ a' → 1 ≤ b' →
      a' + b' < a + b →
      ∀ _ : NeZero (p ^ a'), ∀ _ : NeZero (q ^ b'),
      ∀ X Y : Finset (ZMod (p ^ a') × ZMod (q ^ b')),
        Paqbr83C3.SpectralPair2 X Y → X.Nonempty →
        (∃ D, Paqbr82D2.TilesWith X D)
          ∧ ∃ D, Paqbr82D2.TilesWith Y D) :
    False := by
  obtain ⟨hBq, hBqb, hAp, hAq, habs⟩ :=
    hThm109_88_90 p q a b hp hq hpq_lt ha hb A B hspec hA
      hnotile hmax hsmaller
  have hres := hMalikiosis88_90 p q a b hp hq hpq_lt ha hb
    A B hspec hA hnotile hmax hsmaller
  obtain ⟨m, k, K, -, hK, hk1, hkK, hKa, -, hcomp, hkzero,
    hk1ne, hBmask, hAKne, hAKq⟩ :=
    Paqbr87A2.exists_m_k_K87 hp hq (ne_of_lt hpq_lt) ha hb
      hBq hBqb hAp hres
  have hka : k < a := by omega
  have hBzero : ∀ h < k, Paqbr83C3.fourier2 B
      (((p ^ h : ℕ) : ZMod (p ^ a)), 1) = 0 := by
    intro h hh
    exact (Paqbr88C3.maskB87_iff_mask87_88
      (le_trans hh.le hka.le)).mpr (hBmask h hh)
  have hRv := hRv90_strict90 hJ90 hp hq hpq_lt ha hb hspec
    hA hnotile hmax hsmaller hk1 hka hkzero hk1ne hBzero
  refine Paqbr88C3.false_of_mask_data88 hp hq hpq_lt hb
    hspec hA hK hk1 hkK hKa hcomp hkzero hk1ne hAKne hAKq
    hAq habs ?_
  exact Paqbr88C2.hweight88 hp hq hb hA hka.le
    (fun j hj hjk =>
      Paqbr88C3.maskP87_iff_mask87_88.mpr (hkzero j hj hjk))
    (Paqbr88C3.maskQ_iff_mask87_88.mpr hAq)
    (fun v hv1 hvk ε hε α hα hpos hlt =>
      hRv v hv1 hvk ε hε α hα hpos hlt)

include hJ90 in
/-- **Ordered two-primary endpoint modulo `hJ90`**
(`p < q`): a nontiling shore produces (87A1, swapping
shores if `B` is nontiling) a maximal counterexample,
eliminated by `false_of_thm109_data90`.  Every input
other than `hJ90` is discharged in this module. -/
theorem tiles_both_ordered90
    (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (ha : 0 < a) (hb : 0 < b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    (A B : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (hA : A.Nonempty) (hspec : Paqbr83C3.SpectralPair2 A B) :
    (∃ D, Paqbr82D2.TilesWith A D)
      ∧ ∃ D, Paqbr82D2.TilesWith B D := by
  by_cases htileA : ∃ D, Paqbr82D2.TilesWith A D
  · by_cases htileB : ∃ D, Paqbr82D2.TilesWith B D
    · exact ⟨htileA, htileB⟩
    · exfalso
      have hB : B.Nonempty := by
        rw [← Finset.card_pos, ← hspec.1, Finset.card_pos]
        exact hA
      obtain ⟨a', b', ha', hb', i1, i2, A', B', hspec', hA',
        -, hnotile', -, -, -, hmax', hmin'⟩ :=
        Paqbr87A1.exists_maximal_counterexample87A1 hp hq hpq
          ⟨a, b, ha, hb, ⟨pow_ne_zero a hp.ne_zero⟩,
            ⟨pow_ne_zero b hq.ne_zero⟩, B, A, hspec.symm, hB,
            htileB⟩
      haveI := i1
      haveI := i2
      exact false_of_thm109_data90 hJ90 hp hq hpq ha' hb'
        hspec' hA' hnotile' hmax' hmin'
  · exfalso
    obtain ⟨a', b', ha', hb', i1, i2, A', B', hspec', hA',
      -, hnotile', -, -, -, hmax', hmin'⟩ :=
      Paqbr87A1.exists_maximal_counterexample87A1 hp hq hpq
        ⟨a, b, ha, hb, ⟨pow_ne_zero a hp.ne_zero⟩,
          ⟨pow_ne_zero b hq.ne_zero⟩, A, B, hspec, hA,
          htileA⟩
    haveI := i1
    haveI := i2
    exact false_of_thm109_data90 hJ90 hp hq hpq ha' hb'
      hspec' hA' hnotile' hmax' hmin'

include hJ90 in
/-- **Two-primary endpoint modulo `hJ90` only**
(distinct primes, either may be `2`, either axis order,
both shores tile; unordered case by 87A3 axis swap).
**Not** unconditional: the sole remaining input is the
Lemma 2.5 saturation hypothesis `hJ90`. -/
theorem hTwoPrimary'_conditional90E1
    (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 0 < a) (hb : 0 < b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    (A B : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (hA : A.Nonempty) (hspec : Paqbr83C3.SpectralPair2 A B) :
    (∃ D, Paqbr82D2.TilesWith A D)
      ∧ ∃ D, Paqbr82D2.TilesWith B D :=
  Paqbr87A3.hTwoPrimary'_of_ordered87A3
    (fun p q a b hp hq hpq ha hb _ _ A B hA hspec =>
      tiles_both_ordered90 hJ90 p q a b hp hq hpq ha hb
        A B hA hspec)
    p q a b hp hq hpq ha hb A B hA hspec

include hJ90 in
/-- **Literal cyclic PAQBR iff, ordered `p < q < r`**
(`p = 2` allowed), modulo `hJ90` only (86E1 fed the
conditional endpoint).  **Not** unconditional. -/
theorem paqbr_cyclic_iff_conditional90E1 {p q r a b : ℕ}
    [NeZero (p ^ a)] [NeZero (q ^ b)] [NeZero r]
    [NeZero (p ^ a * q ^ b * r)]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq_lt : p < q) (hqr_lt : q < r) (ha : 1 ≤ a)
    (hb : 1 ≤ b) :
    ∀ X : Finset (ZMod (p ^ a * q ^ b * r)), X.Nonempty →
      ((∃ Y, Y.Nonempty ∧ Paqbr83C3.CyclicSpectralPair X Y)
        ↔ ∃ D, Paqbr82D2.TilesWith X D) :=
  Paqbr86E1.paqbr_cyclic_iff_ordered86E1 hp hq hr hpq_lt
    hqr_lt ha hb
    (fun A B hA hspec =>
      hTwoPrimary'_conditional90E1 hJ90 p q a b hp hq
        (ne_of_lt hpq_lt) ha hb A B hA hspec)

include hJ90 in
/-- **Literal cyclic PAQBR iff, arbitrary odd terminal**
(86E1 unordered-terminal shape: odd terminal `s` need not
be largest, either horizontal prime may be `2`), modulo
`hJ90` only.  **Not** unconditional. -/
theorem paqbr_cyclic_iff_conditional90E1_terminal
    {s q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)] [NeZero s]
    [NeZero (q ^ b * r ^ c * s)]
    (hs : s.Prime) (hq : q.Prime) (hr : r.Prime)
    (hsq : s ≠ q) (hsr : s ≠ r) (hqr : q ≠ r)
    (hsodd : Odd s) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    ∀ X : Finset (ZMod (q ^ b * r ^ c * s)), X.Nonempty →
      ((∃ Y, Y.Nonempty ∧ Paqbr83C3.CyclicSpectralPair X Y)
        ↔ ∃ D, Paqbr82D2.TilesWith X D) :=
  Paqbr86E1.paqbr_cyclic_iff_of_corrected_endpoint86E1
    hs hq hr hsq hsr hqr hsodd hb hc
    (fun A B hA hspec =>
      hTwoPrimary'_conditional90E1 hJ90 q r b c hq hr hqr
        hb hc A B hA hspec)

/-! ## Regression (`p = 2` genuinely called) -/

include hJ90 in
/-- Regression, arbitrary exponents `a, b ≥ 1`:
(1) `hMate90` genuinely called at `p = 2, q = 3`
(unconditional); (2) `hPure90` genuinely called at
`p = 2, q = 3` (unconditional); (3) ordered conditional
literal PAQBR iff at `(2, 3, 5)` modulo `hJ90`;
(4) terminal conditional iff at `s = 3, q = 5, r = 2`
(`2` on a horizontal axis, terminal not largest) modulo
`hJ90`. -/
theorem regression90E1 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (∀ A B : Finset (ZMod (2 ^ a) × ZMod (3 ^ b)),
      Paqbr83C3.SpectralPair2 A B → A.Nonempty →
      (¬ ∃ D, Paqbr82D2.TilesWith A D) →
      (∀ X : Finset (ZMod (2 ^ a) × ZMod (3 ^ b)),
        X.Nonempty → (∃ Y, Paqbr83C3.SpectralPair2 X Y) →
        (¬ ∃ D, Paqbr82D2.TilesWith X D) → X.card ≤ A.card) →
      (∀ a' b' : ℕ, 1 ≤ a' → 1 ≤ b' → a' + b' < a + b →
        ∀ _ : NeZero (2 ^ a'), ∀ _ : NeZero (3 ^ b'),
        ∀ X Y : Finset (ZMod (2 ^ a') × ZMod (3 ^ b')),
          Paqbr83C3.SpectralPair2 X Y → X.Nonempty →
          (∃ D, Paqbr82D2.TilesWith X D)
            ∧ ∃ D, Paqbr82D2.TilesWith Y D) →
      ¬ ∃ D, Paqbr82D2.TilesWith B D)
    ∧ (∀ A B : Finset (ZMod (2 ^ a) × ZMod (3 ^ b)),
        Paqbr83C3.SpectralPair2 A B → A.Nonempty →
        (¬ ∃ D, Paqbr82D2.TilesWith A D) →
        (∀ X : Finset (ZMod (2 ^ a) × ZMod (3 ^ b)),
          X.Nonempty → (∃ Y, Paqbr83C3.SpectralPair2 X Y) →
          (¬ ∃ D, Paqbr82D2.TilesWith X D) →
          X.card ≤ A.card) →
        (∀ a' b' : ℕ, 1 ≤ a' → 1 ≤ b' → a' + b' < a + b →
          ∀ _ : NeZero (2 ^ a'), ∀ _ : NeZero (3 ^ b'),
          ∀ X Y : Finset (ZMod (2 ^ a') × ZMod (3 ^ b')),
            Paqbr83C3.SpectralPair2 X Y → X.Nonempty →
            (∃ D, Paqbr82D2.TilesWith X D)
              ∧ ∃ D, Paqbr82D2.TilesWith Y D) →
        Paqbr87A2.mask87 A 1 0 = 0
          ∧ Paqbr87A2.mask87 A 0 1 = 0
          ∧ Paqbr87A2.mask87 B 0 b = 0
          ∧ Paqbr87A2.mask87 B a 0 = 0)
    ∧ (∀ X : Finset (ZMod (2 ^ a * 3 ^ b * 5)), X.Nonempty →
        ((∃ Y, Y.Nonempty
            ∧ Paqbr83C3.CyclicSpectralPair X Y)
          ↔ ∃ D, Paqbr82D2.TilesWith X D))
    ∧ (∀ X : Finset (ZMod (5 ^ a * 2 ^ b * 3)), X.Nonempty →
        ((∃ Y, Y.Nonempty
            ∧ Paqbr83C3.CyclicSpectralPair X Y)
          ↔ ∃ D, Paqbr82D2.TilesWith X D)) := by
  haveI : NeZero (2 ^ a) := ⟨pow_ne_zero a (by norm_num)⟩
  haveI : NeZero (3 ^ b) := ⟨pow_ne_zero b (by norm_num)⟩
  haveI : NeZero (5 ^ a) := ⟨pow_ne_zero a (by norm_num)⟩
  haveI : NeZero (2 ^ b) := ⟨pow_ne_zero b (by norm_num)⟩
  haveI : NeZero (5 : ℕ) := ⟨by norm_num⟩
  haveI : NeZero (3 : ℕ) := ⟨by norm_num⟩
  haveI : NeZero (2 ^ a * 3 ^ b * 5) := ⟨by positivity⟩
  haveI : NeZero (5 ^ a * 2 ^ b * 3) := ⟨by positivity⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B hspec hA hnotile hmax hsmaller
    exact hMate90 2 3 a b (by norm_num) (by norm_num)
      (by norm_num) ha hb A B hspec hA hnotile hmax
      hsmaller
  · intro A B hspec hA hnotile hmax hsmaller
    exact hPure90 2 3 a b (by norm_num) (by norm_num)
      (by norm_num) ha hb A B hspec hA hnotile hmax
      hsmaller
  · exact paqbr_cyclic_iff_conditional90E1 hJ90
      (p := 2) (q := 3) (r := 5) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ha hb
  · exact paqbr_cyclic_iff_conditional90E1_terminal hJ90
      (s := 3) (q := 5) (r := 2) (b := a) (c := b)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ⟨1, rfl⟩
      ha hb

#check @hMate90
#check @hPure90
#check @hThm109_88_90
#check @hMalikiosis88_90
#check @strict_parent90
#check @hRv90_strict90
#check @false_of_thm109_data90
#check @tiles_both_ordered90
#check @hTwoPrimary'_conditional90E1
#check @paqbr_cyclic_iff_conditional90E1
#check @paqbr_cyclic_iff_conditional90E1_terminal
#check @regression90E1

#print axioms hMate90
#print axioms hPure90
#print axioms hThm109_88_90
#print axioms hMalikiosis88_90
#print axioms strict_parent90
#print axioms hRv90_strict90
#print axioms false_of_thm109_data90
#print axioms tiles_both_ordered90
#print axioms hTwoPrimary'_conditional90E1
#print axioms paqbr_cyclic_iff_conditional90E1
#print axioms paqbr_cyclic_iff_conditional90E1_terminal
#print axioms regression90E1

/-!
## Residual restated (end of module)

Closed unconditionally: `hMate90` (= 89E1 `hMate89`
verbatim), `hPure90` (= 89E1 `hPure89` verbatim), hence
`hThm109_88_90` and `hMalikiosis88_90`.  Discharged in
the B-chain: `hmaskQ` (from `mask87 A 0 1 = 0`, 88C3
`maskQ_iff_mask87_88`), pinned `k` with `1 ≤ k < a` and
`hBzero` for `h < k` (87A2 `exists_m_k_K87` + 88C3
`maskB87_iff_mask87_88`), and the Theorem 2 induction at
paper scope `v ≤ k` with strict counts
(`hRv90_strict90`, via 90B2 `inLocal_child_of_parent90`).
The literal 89E1 `hRv89` (`1 ≤ v < a` before `k` is
known) is not claimed and not needed: the consumer
(88C2 `hweight88` inside 88C3 `false_of_mask_data88`)
only uses `v ≤ k < a`.

Not closed: `hJ90`, the Lemma 2.5 `J_{j,c}` saturation
conclusion at parent-strict interior steps (fiber in a
single part ⇒ some nonempty fiber `c` with
`cnt(c) · σ_i = 1` for every child).  Source step:
Theorem 2 Case 2, deriving the fiber-level fixed row
(paper §2.5 (2.8) `J_{j,c}` assembly) from the
`B_st`-diagonal data, including the `ℓ = 1`
coefficient-comparison finish; 90B1 proves the assembly
body but its progression-support and fiber
block-diagonal hypotheses are not available on the
actual `F_{v+1,0}`/`w_child` data (see module header).
Tops are conditional on exactly `hJ90`; PAQBR is not
claimed unconditional.
-/

end Paqbr90E1
