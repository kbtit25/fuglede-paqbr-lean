module

public import Mathlib
public import PaqBRC.PaqbrBatch89A1
public import PaqBRC.PaqbrBatch89A2
public import PaqBRC.PaqbrBatch89A3
public import PaqBRC.PaqbrBatch89B1
public import PaqBRC.PaqbrBatch89B2
public import PaqBRC.PaqbrBatch89B3
public import PaqBRC.PaqbrBatch89C1
public import PaqBRC.PaqbrBatch89C2
public import PaqBRC.PaqbrBatch89C3
public import PaqBRC.PaqbrBatch88C3
public import PaqBRC.PaqbrBatch86E1

@[expose] public section

/-!
# Batch89 E1: integration — nine-line wiring, minimal residuals

This module genuinely wires the nine batch89 lines together and
shrinks the three 88C3/89C2 residuals
(`hThm109_88`, `hMalikiosis88`, interior `hRv89`) to the
following literal inputs, quantified over the exact
maximal-counterexample antecedent (ordered primes `p < q`,
`1 ≤ a`, `1 ≤ b`, spectral pair `A B`, `A.Nonempty`, `A`
nontiling, `A` maximum-cardinality nontiling spectral, both
shores tiling at every smaller exponent sum).  No new
wrapper/supply `Prop` is defined; every residual below is an
explicit hypothesis in the theorem statements.

## What is discharged here

* **Lemma 10.3 comparison (10.4)** (`comparison89`): 89A1
  `malikiosis10_4_89A1`, fed the corrected thin-mask input
  `mask87 A 0 1 = 0`.  **Warning (89A1 report): the 88A3
  `hPart` shape as originally stated is FALSE without
  `mask87 A 0 1 = 0`** (its conclusion forces `q ∣ B.card`;
  counterexample `p = 2, q = 3, a = b = 1`,
  `A = {(0,0),(1,0)}`, `B = {(0,0),(1,1)}`, where
  `mask87 A 0 1 = 2 ≠ 0`).  This module never cites the false
  shape; the comparison is only ever used with
  `mask87 A 0 1 = 0` supplied from the pure-zero residual.
* **Mate non-exclusivity** (`not_exclusive_mate89`): from mate
  nontiling alone, 89A2 Proposition 8.4 applied to the swapped
  pair `(B, A)` at the same minimal modulus (the smaller-modulus
  tiling antecedent is exactly 89A2 `MinimalModulus89`) gives
  `¬ pCycleUnion87 B ∧ ¬ qCycleUnion87 B`, both shores
  primitive (Proposition 8.2), and `mask87 A a b =
  mask87 B a b = 0` (Corollary 8.3).  So Corollary 10.8's two
  `¬cycleUnion B` inputs are NOT separate residuals once mate
  nontiling is present.
* **`hThm109_88` and `hMalikiosis88` assembled**
  (`hThm10988_of_mate_pure89`, `hMalikiosis88_of_mate_pure89`):
  89A3's assemblies fed with the comparison above, mate
  non-exclusivity above, and 89A3's derived `AbsFreeP A`.
  The only remaining A-line inputs are mate nontiling and the
  four pure zeros below.
* **Interior component `R_v` from Lemma 2.4**
  (`Rd87_interior_of_saturated89`): 89B2
  `lemma24_RdSupp89` applied to the actual interior data
  `F_{v,u}`, `w_X`, `ζ' = (stdAddChar 1)^q` (primitive
  `q^(b-1)`-th root), with the orthogonal-projection input
  derived from 88C1 Lemma 4.3 (`lemma43_weighted_projection88C1`,
  via the entry identification
  `weightProj88C1 = proj87B2 ζ' (freq88C1 …) (q^(b-1)) w_X`
  proved here), then transported from support components
  (`RdSupp88`) to row-graph components (`Rd87`) by
  `Rd87_of_RdSupp89` (a row class is a union of support
  components plus zero-weight points).  This is conditional on
  the two literal inputs Lemma 2.4 needs and the interior data
  does not supply for free: saturation
  `cnt87B2 (freq88C1 …) (q^(b-1)) c · σ = 1` for some
  `c < q^(b-1)`, and `σ ∈ R_v`
  (`InLocal83C1 p v (totalWeight87C2 …)`).
* **Conditional tops** (`hTwoPrimary'_conditional89E1`,
  `paqbr_cyclic_iff_conditional89E1` ordered `p < q < r`,
  `paqbr_cyclic_iff_conditional89E1_terminal` arbitrary odd
  terminal via 86E1): 89C2's conditional chain fed with the
  assembled residuals.  **Conditional throughout; PAQBR is
  NOT claimed unconditional.**

## Exact remaining residuals (NOT proved here)

1. **Mate nontiling** (Malikiosis Corollary 10.7, via
   Lemma 10.5 (wT1); 88A3 residual R1): at a maximal
   counterexample, `¬ ∃ D, TilesWith B D`.  This does not
   follow from 89A2's minimal-modulus descent: that descent
   shows a nontiling shore is primitive/non-exclusive, but
   `B` tiling is not excluded by `A` maximal nontiling plus
   smaller-modulus tiling alone in anything proved in ≤89.
2. **Pure zeros** (Theorem 10.9(i) / Proposition 10.4 pure
   part; 88A3 residual R2): at a maximal counterexample,
   `mask87 A 1 0 = 0 ∧ mask87 A 0 1 = 0 ∧
    mask87 B 0 b = 0 ∧ mask87 B a 0 = 0`.
   (`mask87 A 0 1 = 0` also feeds the corrected Lemma 10.3
   comparison above.)  Primitivity/non-exclusivity from 89A2
   do not imply these: e.g. primitivity is implied by, not
   equivalent to, the thin pure zeros (88A3
   `primitive_of_pure_zeros88A3` is one direction only).
3. **Interior `R_v` production** (Song–Wang Lemma 4.4 /
   Theorem 2, §§2–3): the interior total
   `InLocal83C1 p v (totalWeight87C2 …)`, `1 ≤ v < a`,
   strict count — 89C2's `hRv89` verbatim.  89B2's Lemma 2.4
   does **not** discharge it: applied to `F_{v,u}` it needs
   saturation `c·σ = 1` and `σ ∈ R_v`, and `σ ∈ R_v` is
   exactly this residual's conclusion, so that route is
   circular for the total.  The missing step is precisely
   the Theorem 2 induction producing `σ ∈ R_v` (and the
   saturated base) at interior depth: Lemma 2.5's
   `J_{j,c}` fixed-row assembly (89B2 residual; coefficient
   comparison itself is proved there) feeding the
   Lemma 3.1/3.2 loss-of-one-`p` step, with 89B1/89B3
   matched-presentation/channel identifications.  What E1
   proves is that saturation + `σ ∈ R_v` do give the
   component statement `Rd87` (`Rd87_interior_of_saturated89`,
   `hRv89_of_saturated89`), so no further Lemma 2.4 wiring
   is missing.
-/

namespace Paqbr89E1

open Finset

/-! ## A-line: mate nontiling ⇒ non-exclusivity, primitivity -/

/-- **Corollary 10.8 from mate nontiling**: at a minimal
modulus (smaller-modulus both-shores tiling, exactly
89A2 `MinimalModulus89`), if the mate `B` of a spectral pair
`(A, B)` with `A` nonempty is nontiling, then `B` is not
exclusively a union of `p`- or `q`-cycles (89A2
Proposition 8.4 applied to the swapped pair), both shores are
primitive (Proposition 8.2), and both full masks vanish
(Corollary 8.3). -/
theorem not_exclusive_mate89 {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B) (hA : A.Nonempty)
    (hBnotile : ¬ ∃ D, Paqbr82D2.TilesWith B D)
    (hmin : Paqbr89A2.MinimalModulus89 p q a b) :
    ¬ Paqbr87A2.pCycleUnion87 B
      ∧ ¬ Paqbr87A2.qCycleUnion87 B
      ∧ Paqbr87A1.Primitive2 A ∧ Paqbr87A1.Primitive2 B
      ∧ Paqbr87A2.mask87 A a b = 0
      ∧ Paqbr87A2.mask87 B a b = 0 := by
  have hB : B.Nonempty := by
    rw [← Finset.card_pos, ← hspec.1, Finset.card_pos]
    exact hA
  obtain ⟨hBprim, hAprim, hBp, hBq, hBN, hAN⟩ :=
    Paqbr89A2.theorem10_9_prereq89 hp hq hpq ha hb hspec.symm
      hB hBnotile hmin
  exact ⟨hBp, hBq, hAprim, hBprim, hAN, hBN⟩

/-- **Lemma 10.3 comparison (10.4), corrected form**: for
`x ≤ m < a` with `mask87 B (a-m) b ≠ 0`, under the thin-mask
input `mask87 A 0 1 = 0` (without which 88A3's `hPart` shape
is false, see module header),
`mask87 B (a-x) b = 0 ↔ mask87 A (x+1) 0 = 0` (89A1). -/
theorem comparison89 {p q a b m : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B) (hA : A.Nonempty)
    (hm : m < a)
    (hmne : Paqbr87A2.mask87 B (a - m) b ≠ 0)
    (hAq : Paqbr87A2.mask87 A 0 1 = 0) :
    ∀ x : ℕ, x ≤ m →
      (Paqbr87A2.mask87 B (a - x) b = 0
        ↔ Paqbr87A2.mask87 A (x + 1) 0 = 0) := by
  have hB : B.Nonempty := by
    rw [← Finset.card_pos, ← hspec.1, Finset.card_pos]
    exact hA
  intro x hx
  exact Paqbr89A1.malikiosis10_4_89A1 hp hq hpq ha hb hspec
    hB hm hmne hx hAq

/-! ## Quantified residuals and assembly of the 88C3 inputs

The two A-line residuals, stated literally (no `Prop`
definition): mate nontiling and the four pure zeros, each
quantified over the exact maximal-counterexample antecedent.
`hRv89` is 89C2's interior residual verbatim. -/

variable
  (hMate89 : ∀ p q a b : ℕ, p.Prime → q.Prime → p < q →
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
      ¬ ∃ D, Paqbr82D2.TilesWith B D)
  (hPure89 : ∀ p q a b : ℕ, p.Prime → q.Prime → p < q →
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
      Paqbr87A2.mask87 A 1 0 = 0
        ∧ Paqbr87A2.mask87 A 0 1 = 0
        ∧ Paqbr87A2.mask87 B 0 b = 0
        ∧ Paqbr87A2.mask87 B a 0 = 0)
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

include hMate89 hPure89 in
/-- **`hThm109_88` assembled** from mate nontiling + pure
zeros: `¬ qCycleUnion87 B` is derived (89A2 via
`not_exclusive_mate89`), `AbsFreeP A` is derived (89A3);
the pure zeros are the residual inputs.  Conclusion shape
is verbatim 88C3/89C2's `hThm109_88`. -/
theorem hThm10988_of_mate_pure89 :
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
          ∧ Paqbr87A1.AbsFreeP A := by
  intro p q a b hp hq hpq ha hb _ _ A B hspec hA hnotile
    hmax hmin
  obtain ⟨hAp, hAq, hBqb, -⟩ :=
    hPure89 p q a b hp hq hpq ha hb A B hspec hA hnotile
      hmax hmin
  have hBq : ¬ Paqbr87A2.qCycleUnion87 B :=
    (not_exclusive_mate89 hp hq (ne_of_lt hpq) ha hb hspec hA
      (hMate89 p q a b hp hq hpq ha hb A B hspec hA hnotile
        hmax hmin) hmin).2.1
  exact Paqbr89A3.thm109_of_inputs89 hp hq hpq ha hb hspec hA
    hnotile hmax hBq hBqb hAp hAq

include hMate89 hPure89 in
/-- **`hMalikiosis88` assembled** from mate nontiling + pure
zeros: the Lemma 10.3 comparison is 89A1 fed
`mask87 A 0 1 = 0` (corrected `hPart`, see header),
`¬ pCycleUnion87 B` is derived (89A2), both Proposition 10.4
mixed zeros and `m_q(B)` are derived (89A3).  Conclusion
shape is verbatim 88C3/89C2's `hMalikiosis88`. -/
theorem hMalikiosis88_of_mate_pure89 :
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
          ∃ mqB : ℕ, Paqbr87A2.Malikiosis103_10487 A B m mqB := by
  intro p q a b hp hq hpq ha hb _ _ A B hspec hA hnotile
    hmax hmin m hm hmne hmmax
  obtain ⟨-, hAq, hBqb, hBpa⟩ :=
    hPure89 p q a b hp hq hpq ha hb A B hspec hA hnotile
      hmax hmin
  have hBp : ¬ Paqbr87A2.pCycleUnion87 B :=
    (not_exclusive_mate89 hp hq (ne_of_lt hpq) ha hb hspec hA
      (hMate89 p q a b hp hq hpq ha hb A B hspec hA hnotile
        hmax hmin) hmin).1
  exact Paqbr89A3.malikiosis103_104_of_inputs89 hp hq
    (ne_of_lt hpq) ha hb hspec hm hmne hmmax
    (comparison89 hp hq (ne_of_lt hpq) ha hb hspec hA hm hmne
      hAq)
    hBqb hBpa hBp

/-! ## Conditional tops (89C2 chain, residuals shrunk) -/

include hMate89 hPure89 hRv89 in
/-- **Conditional `hTwoPrimary'`** modulo exactly mate
nontiling, the four pure zeros, and interior `hRv89`
(89C2's chain fed the assembled residuals).  Distinct
primes, either may be `2`, either axis order.
**Not** unconditional. -/
theorem hTwoPrimary'_conditional89E1
    (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 0 < a) (hb : 0 < b) [NeZero (p ^ a)] [NeZero (q ^ b)]
    (A B : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (hA : A.Nonempty) (hspec : Paqbr83C3.SpectralPair2 A B) :
    (∃ D, Paqbr82D2.TilesWith A D)
      ∧ ∃ D, Paqbr82D2.TilesWith B D :=
  Paqbr89C2.hTwoPrimary'_conditional89
    (hThm10988_of_mate_pure89 hMate89 hPure89)
    (hMalikiosis88_of_mate_pure89 hMate89 hPure89)
    hRv89 p q a b hp hq hpq ha hb A B hA hspec

include hMate89 hPure89 hRv89 in
/-- **Conditional literal cyclic PAQBR iff, ordered**
`p < q < r` (`p = 2` allowed), modulo exactly mate
nontiling, the four pure zeros, and interior `hRv89`.
**Not** unconditional. -/
theorem paqbr_cyclic_iff_conditional89E1 {p q r a b : ℕ}
    [NeZero (p ^ a)] [NeZero (q ^ b)] [NeZero r]
    [NeZero (p ^ a * q ^ b * r)]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq_lt : p < q) (hqr_lt : q < r) (ha : 1 ≤ a)
    (hb : 1 ≤ b) :
    ∀ X : Finset (ZMod (p ^ a * q ^ b * r)), X.Nonempty →
      ((∃ Y, Y.Nonempty ∧ Paqbr83C3.CyclicSpectralPair X Y) ↔
        ∃ D, Paqbr82D2.TilesWith X D) :=
  Paqbr89C2.paqbr_cyclic_iff_conditional89
    (hThm10988_of_mate_pure89 hMate89 hPure89)
    (hMalikiosis88_of_mate_pure89 hMate89 hPure89)
    hRv89 hp hq hr hpq_lt hqr_lt ha hb

include hMate89 hPure89 hRv89 in
/-- **Conditional literal cyclic PAQBR iff, arbitrary odd
terminal** (89C3/86E1 unordered-terminal shape: odd terminal
`s` need not be largest, either horizontal prime may be `2`),
modulo exactly mate nontiling, the four pure zeros, and
interior `hRv89`.  **Not** unconditional. -/
theorem paqbr_cyclic_iff_conditional89E1_terminal
    {s q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)] [NeZero s]
    [NeZero (q ^ b * r ^ c * s)]
    (hs : s.Prime) (hq : q.Prime) (hr : r.Prime)
    (hsq : s ≠ q) (hsr : s ≠ r) (hqr : q ≠ r) (hsodd : Odd s)
    (hb : 1 ≤ b) (hc : 1 ≤ c) :
    ∀ X : Finset (ZMod (q ^ b * r ^ c * s)), X.Nonempty →
      ((∃ Y, Y.Nonempty ∧ Paqbr83C3.CyclicSpectralPair X Y) ↔
        ∃ D, Paqbr82D2.TilesWith X D) :=
  Paqbr86E1.paqbr_cyclic_iff_of_corrected_endpoint86E1
    hs hq hr hsq hsr hqr hsodd hb hc
    (fun A B hA hspec =>
      hTwoPrimary'_conditional89E1 hMate89 hPure89 hRv89
        q r b c hq hr hqr hb hc A B hA hspec)

/-! ## B-line: Lemma 2.4 ⇒ interior component `R_v` -/

/-- Sum over a support-closed set of representatives is in
`R_d`, given `R_d` on support components (`RdSupp88`):
split off one component class at a time. -/
theorem inLocal_sum_closed89 {I : Type*} [Fintype I]
    [DecidableEq I] {p d n : ℕ} (hp : p.Prime)
    {ζ : ℂ} (hζ : ζ ≠ 0) (hstar : star ζ = ζ⁻¹)
    (z : I → ℤ) (w : ℕ → ℚ)
    (hRd : Paqbr88B2.RdSupp88 p d ζ z n w) :
    ∀ k : ℕ, ∀ S : Finset ℕ, S.card ≤ k → S ⊆ range n →
      (∀ x ∈ S, 0 < w x) →
      (∀ x ∈ S, ∀ y : ℕ,
        Paqbr87B2.compSupp87B2 ζ z n w x y → y ∈ S) →
      Paqbr83C1.InLocal83C1 p d (∑ x ∈ S, w x) := by
  intro k
  induction k with
  | zero =>
    intro S hcard _ _ _
    have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hS]
    simp only [Finset.sum_empty]
    exact ⟨0, 1, hp.not_dvd_one, by simp⟩
  | succ k ih =>
    intro S hcard hSsub hSpos hSclosed
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hxS⟩
    · simp only [Finset.sum_empty]
      exact ⟨0, 1, hp.not_dvd_one, by simp⟩
    · classical
      set C := Paqbr88B2.compClass88 ζ z n w x with hC
      have hxC : x ∈ C :=
        Paqbr88B2.self_mem_compClass88 ζ z w
          (Finset.mem_range.mp (hSsub hxS))
      have hCS : C ⊆ S := by
        intro y hy
        rw [hC, Paqbr88B2.mem_compClass88] at hy
        exact hSclosed x hxS y hy.2
      have hsum : ∑ y ∈ S, w y
          = Paqbr88B2.compWeight88 ζ z n w x
            + ∑ y ∈ S \ C, w y := by
        rw [Paqbr88B2.compWeight88, ← hC,
          ← Finset.sum_sdiff hCS, add_comm]
      rw [hsum]
      apply Paqbr83C1.inLocal_add83C1 hp
      · exact hRd x (Finset.mem_range.mp (hSsub hxS))
      · apply ih (S \ C)
        · have hcardC : 0 < C.card := Finset.card_pos.mpr ⟨x, hxC⟩
          have h1 := Finset.card_sdiff_of_subset hCS
          omega
        · exact Finset.Subset.trans Finset.sdiff_subset hSsub
        · intro y hy
          exact hSpos y (Finset.mem_sdiff.mp hy).1
        · intro y hy t hyt
          rw [Finset.mem_sdiff] at hy ⊢
          refine ⟨hSclosed y hy.1 t hyt, fun htC => hy.2 ?_⟩
          rw [hC, Paqbr88B2.mem_compClass88] at htC ⊢
          refine ⟨Finset.mem_range.mp (hSsub hy.1), ?_⟩
          exact Relation.ReflTransGen.trans htC.2
            (Paqbr88B2.compSupp_symm88 hζ hstar z n w hyt)

/-- **`RdSupp88` ⇒ `Rd87`**: support-component `R_d` (89B2
Lemma 2.4 output form) gives row-graph component `R_d`
(87B3/C1 consumption form) on representatives `Fin n`: a row
class is a union of support components plus zero-weight
points, which contribute nothing. -/
theorem Rd87_of_RdSupp89 {I : Type*} [Fintype I]
    [DecidableEq I] {p d n : ℕ} (hp : p.Prime)
    {ζ : ℂ} (hζ : ζ ≠ 0) (hstar : star ζ = ζ⁻¹)
    (z : I → ℤ) (w : ℕ → ℚ) (hw : ∀ x, 0 ≤ w x)
    (hRd : Paqbr88B2.RdSupp88 p d ζ z n w) :
    Paqbr87B3.Rd87 p d z (fun t : Fin n => (t.val : ℤ)) ζ
      (fun t : Fin n => w t.val) := by
  classical
  intro x
  -- Support points of the row class of `x`, as naturals.
  set S : Finset ℕ := (Finset.univ.filter
    (fun y : Fin n =>
      Paqbr83C1.RowComp83C1 z (fun t : Fin n => (t.val : ℤ)) ζ
        y x ∧ 0 < w y.val)).image Fin.val with hS
  have hsum : (∑ y ∈ Paqbr83C1.rowClass83C1 z
        (fun t : Fin n => (t.val : ℤ)) ζ x, w y.val)
      = ∑ y ∈ S, w y := by
    rw [hS, Finset.sum_image]
    · apply Eq.symm
      apply Finset.sum_subset
      · intro y hy
        rw [Finset.mem_filter] at hy
        exact (Paqbr83C1.mem_rowClass83C1 z _ ζ).mpr hy.2.1
      · intro y hy hy'
        rw [Paqbr83C1.mem_rowClass83C1] at hy
        by_contra hw0
        exact hy' (Finset.mem_filter.mpr
          ⟨Finset.mem_univ y, hy,
            lt_of_le_of_ne (hw y.val) (Ne.symm hw0)⟩)
    · intro y _ y' _ h
      exact Fin.val_injective h
  rw [hsum]
  apply inLocal_sum_closed89 hp hζ hstar z w hRd S.card S le_rfl
  · intro y hy
    rw [hS, Finset.mem_image] at hy
    obtain ⟨y', -, rfl⟩ := hy
    exact Finset.mem_range.mpr y'.isLt
  · intro y hy
    rw [hS, Finset.mem_image] at hy
    obtain ⟨y', hy', rfl⟩ := hy
    exact (Finset.mem_filter.mp hy').2.2
  · intro y hy t hyt
    rw [hS, Finset.mem_image] at hy ⊢
    obtain ⟨y', hy', rfl⟩ := hy
    rw [Finset.mem_filter] at hy'
    -- `t < n` and `0 < w t` from the support path.
    have htpos : 0 < w t := by
      rcases eq_or_ne t y'.val with rfl | hne
      · exact hy'.2.2
      · induction hyt with
        | refl => exact absurd rfl hne
        | tail _ hadj _ => exact hadj.2.2.2.1
    have htn : t < n := by
      rcases eq_or_ne t y'.val with rfl | hne
      · exact y'.isLt
      · induction hyt with
        | refl => exact absurd rfl hne
        | tail _ hadj _ => exact hadj.2.1
    refine ⟨⟨t, htn⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ?_, htpos⟩, rfl⟩
    -- Support path `y'.val ⇝ t` gives row path `⟨t,_⟩ ⇝ y'`.
    have hrow : Paqbr83C1.RowComp83C1 z
        (fun s : Fin n => (s.val : ℤ)) ζ ⟨t, htn⟩ y' := by
      have hgen : ∀ u v : ℕ, ∀ (hu : u < n) (hv : v < n),
          Paqbr87B2.compSupp87B2 ζ z n w u v →
          Paqbr83C1.RowComp83C1 z
            (fun s : Fin n => (s.val : ℤ)) ζ ⟨v, hv⟩ ⟨u, hu⟩ := by
        intro u v hu hv huv
        induction huv with
        | refl => exact Relation.ReflTransGen.refl
        | @tail b c _ hadj ih =>
          refine Relation.ReflTransGen.trans ?_
            (ih hadj.1)
          apply Relation.ReflTransGen.single
          obtain ⟨hb, hc, -, -, hadj'⟩ := hadj
          exact ⟨fun h => hadj'.1 (congrArg Fin.val h).symm,
            by
              have hstar' : starRingEnd ℂ ζ = ζ⁻¹ := by
                rw [starRingEnd_apply]; exact hstar
              simpa using Paqbr83C1.rowAdj_symm83C1 z
                (fun x : ℕ => (x : ℤ)) hζ hstar' hadj' |>.2⟩
      exact hgen y'.val t y'.isLt htn hyt
    exact Relation.ReflTransGen.trans hrow hy'.2.1

/-- Entry identification: 88C1's `weightProj88C1` is 87B2's
`proj87B2` at `ζ'`, `F_{v,u}`, `q^(b-1)`, `w_X` extended to
`ℕ`.  This is the bridge feeding Lemma 4.3's orthogonal
projection into 89B2 Lemma 2.4. -/
theorem weightProj88C1_eq_proj89 {p q a b : ℕ} [NeZero (q ^ b)]
    (A X D : Finset (ZMod (p ^ a) × ZMod (q ^ b))) :
    Paqbr88C1.weightProj88C1 A X D
      = Paqbr87B2.proj87B2
          ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
          (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q)
            (b := b) (D := D))
          (q ^ (b - 1))
          (fun t : ℕ => Paqbr87C2.rowWeight87C2 A X t) := by
  ext ξ η
  rw [Paqbr88C1.weightProj88C1,
    Paqbr87B1.weightProj_entry Paqbr88C1.zeta'_ne_zero88C1
      Paqbr88C1.star_zeta'88C1,
    Paqbr87B2.proj87B2_apply]
  exact Fin.sum_univ_eq_sum_range
    (fun t : ℕ => (Paqbr87C2.rowWeight87C2 A X t : ℂ)
      * ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
          ^ ((t : ℤ) * (Paqbr88C1.freq88C1 η
              - Paqbr88C1.freq88C1 ξ))) (q ^ (b - 1))

/-- **Interior component `R_v` from Lemma 2.4** (89B2 + 88C1
Lemma 4.3 + `Rd87_of_RdSupp89`): for interior `1 ≤ v ≤ k`,
the actual `F_{v,u}`/`w_X` data satisfies `Rd87 p v …`
provided the two literal Lemma 2.4 inputs hold: saturation
`cnt · σ = 1` and `σ ∈ R_v`.  Neither is supplied by the
interior data alone — producing them is the Theorem 2
induction (Lemma 2.5 `J` assembly + Lemma 3.1 loss step),
see module header residual 3. -/
theorem Rd87_interior_of_saturated89 {p q a b k v ε α u : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hb : 1 ≤ b)
    (hk : 1 ≤ k) (hka : k ≤ a)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B) (hA : A.Nonempty)
    (hBzero : ∀ h < k, Paqbr83C3.fourier2 B
      (((p ^ h : ℕ) : ZMod (p ^ a)), 1) = 0)
    (hv1 : 1 ≤ v) (hvk : v ≤ k) (hu : u < p ^ (a - v))
    (hα : α < q)
    (hsat : ∃ c : ℕ, c < q ^ (b - 1)
      ∧ (Paqbr87B2.cnt87B2
            (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q)
              (b := b)
              (D := Paqbr88C1.cycleCol88C1 v u B))
            (q ^ (b - 1)) c : ℚ)
          * Paqbr87C2.totalWeight87C2 A
              (Paqbr87C2.rowClass87C2 A v ε α) = 1)
    (hσ : Paqbr83C1.InLocal83C1 p v
      (Paqbr87C2.totalWeight87C2 A
        (Paqbr87C2.rowClass87C2 A v ε α))) :
    Paqbr87B3.Rd87 p v
      (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q) (b := b)
        (D := Paqbr88C1.cycleCol88C1 v u B))
      (fun t : Fin (q ^ (b - 1)) => (t.val : ℤ))
      ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
      (fun t : Fin (q ^ (b - 1)) =>
        Paqbr87C2.rowWeight87C2 A
          (Paqbr87C2.rowClass87C2 A v ε α) t.val) := by
  have hproj : Paqbr87B1.IsOrthProj
      (Paqbr88C1.weightProj88C1 A
        (Paqbr87C2.rowClass87C2 A v ε α)
        (Paqbr88C1.cycleCol88C1 v u B)) :=
    (Paqbr88C1.lemma43_weighted_projection88C1 (ε := ε)
      hp hq hpq hb hk hka hspec hA hBzero hv1 hvk hu hα).1
  rw [weightProj88C1_eq_proj89] at hproj
  have hprim : IsPrimitiveRoot
      ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
      (q ^ (b - 1)) := by
    have h := Paqbr88B1.isPrimitiveRoot_pow_q88 hq
      (Paqbr84C1.isPrimitiveRoot_stdAddChar_one (N := q ^ b)) hb
    simpa using h
  have hpdvdq : ¬ p ∣ q := by
    intro h
    rcases (Nat.dvd_prime hq).mp h with h1 | h1
    · exact hp.ne_one h1
    · exact hpq h1
  have hRdSupp := Paqbr89B2.lemma24_RdSupp89 hp hq hpdvdq
    ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
    (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q) (b := b)
      (D := Paqbr88C1.cycleCol88C1 v u B))
    (fun t : ℕ => Paqbr87C2.rowWeight87C2 A
      (Paqbr87C2.rowClass87C2 A v ε α) t)
    hprim Paqbr88C1.zeta'_ne_zero88C1
    Paqbr88C1.star_zeta'88C1
    (fun t => Paqbr87C2.rowWeight_nonneg87C2 A _ t)
    hproj.2 hsat hσ
  exact Rd87_of_RdSupp89 hp Paqbr88C1.zeta'_ne_zero88C1
    Paqbr88C1.star_zeta'88C1 _ _
    (fun t => Paqbr87C2.rowWeight_nonneg87C2 A _ t) hRdSupp

/-! ## Regression (`p = 2` genuinely called) -/

include hMate89 hPure89 hRv89 in
/-- Regression, arbitrary exponents `a, b ≥ 1`, from exactly
mate nontiling + pure zeros + interior `hRv89`:
(1) ordered conditional literal PAQBR iff at `(2, 3, 5)`;
(2) terminal conditional iff at `s = 3, q = 5, r = 2`
(`2` on a horizontal axis, terminal not largest);
(3) mate non-exclusivity genuinely called at `p = 2, q = 3`
conditional on mate nontiling + minimal modulus;
(4) Lemma 10.3 comparison genuinely called at `p = 2, q = 3`
conditional on `mask87 A 0 1 = 0`. -/
theorem regression89E1 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (∀ X : Finset (ZMod (2 ^ a * 3 ^ b * 5)), X.Nonempty →
      ((∃ Y, Y.Nonempty ∧ Paqbr83C3.CyclicSpectralPair X Y)
        ↔ ∃ D, Paqbr82D2.TilesWith X D))
    ∧ (∀ X : Finset (ZMod (5 ^ a * 2 ^ b * 3)), X.Nonempty →
        ((∃ Y, Y.Nonempty ∧ Paqbr83C3.CyclicSpectralPair X Y)
          ↔ ∃ D, Paqbr82D2.TilesWith X D))
    ∧ (∀ A B : Finset (ZMod (2 ^ a) × ZMod (3 ^ b)),
        Paqbr83C3.SpectralPair2 A B → A.Nonempty →
        (¬ ∃ D, Paqbr82D2.TilesWith B D) →
        Paqbr89A2.MinimalModulus89 2 3 a b →
        ¬ Paqbr87A2.pCycleUnion87 B
          ∧ ¬ Paqbr87A2.qCycleUnion87 B)
    ∧ (∀ A B : Finset (ZMod (2 ^ a) × ZMod (3 ^ b)),
        Paqbr83C3.SpectralPair2 A B → A.Nonempty →
        ∀ m : ℕ, m < a →
          Paqbr87A2.mask87 B (a - m) b ≠ 0 →
          Paqbr87A2.mask87 A 0 1 = 0 →
          ∀ x : ℕ, x ≤ m →
            (Paqbr87A2.mask87 B (a - x) b = 0
              ↔ Paqbr87A2.mask87 A (x + 1) 0 = 0)) := by
  haveI : NeZero (2 ^ a) := ⟨pow_ne_zero a (by norm_num)⟩
  haveI : NeZero (3 ^ b) := ⟨pow_ne_zero b (by norm_num)⟩
  haveI : NeZero (5 ^ a) := ⟨pow_ne_zero a (by norm_num)⟩
  haveI : NeZero (2 ^ b) := ⟨pow_ne_zero b (by norm_num)⟩
  haveI : NeZero (5 : ℕ) := ⟨by norm_num⟩
  haveI : NeZero (3 : ℕ) := ⟨by norm_num⟩
  haveI : NeZero (2 ^ a * 3 ^ b * 5) := ⟨by positivity⟩
  haveI : NeZero (5 ^ a * 2 ^ b * 3) := ⟨by positivity⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact paqbr_cyclic_iff_conditional89E1 hMate89 hPure89
      hRv89 (p := 2) (q := 3) (r := 5) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ha hb
  · exact paqbr_cyclic_iff_conditional89E1_terminal hMate89
      hPure89 hRv89 (s := 3) (q := 5) (r := 2) (b := a)
      (c := b) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ⟨1, rfl⟩ ha hb
  · intro A B hspec hA hBnotile hmin
    have h := not_exclusive_mate89 (by norm_num) (by norm_num)
      (by norm_num) ha hb hspec hA hBnotile hmin
    exact ⟨h.1, h.2.1⟩
  · intro A B hspec hA m hm hmne hAq
    exact comparison89 (by norm_num) (by norm_num)
      (by norm_num) ha hb hspec hA hm hmne hAq

#check @not_exclusive_mate89
#check @comparison89
#check @hThm10988_of_mate_pure89
#check @hMalikiosis88_of_mate_pure89
#check @hTwoPrimary'_conditional89E1
#check @paqbr_cyclic_iff_conditional89E1
#check @paqbr_cyclic_iff_conditional89E1_terminal
#check @inLocal_sum_closed89
#check @Rd87_of_RdSupp89
#check @weightProj88C1_eq_proj89
#check @Rd87_interior_of_saturated89
#check @regression89E1

#print axioms not_exclusive_mate89
#print axioms comparison89
#print axioms hThm10988_of_mate_pure89
#print axioms hMalikiosis88_of_mate_pure89
#print axioms hTwoPrimary'_conditional89E1
#print axioms paqbr_cyclic_iff_conditional89E1
#print axioms paqbr_cyclic_iff_conditional89E1_terminal
#print axioms inLocal_sum_closed89
#print axioms Rd87_of_RdSupp89
#print axioms weightProj88C1_eq_proj89
#print axioms Rd87_interior_of_saturated89
#print axioms regression89E1

end Paqbr89E1
