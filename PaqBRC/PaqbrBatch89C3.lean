module

public import Mathlib
public import PaqBRC.PaqbrBatch88C3
public import PaqBRC.PaqbrBatch86E1

@[expose] public section

/-!
# Batch89 C3: top-level reconciliation — 86E1 literal PAQBR iff,
# 88C3 export chain, exact `hTwoPrimary'` shape, residual graph

This line proves no source residual and assumes none proved.
It audits the two top signatures verbatim, records the exact
dependency graph of the three 88C3 residuals, and proves the
top-level bridges that are actually provable from them
(explicitly **conditional** on the three residuals).

## 1. Signature audit (read off the actual statements)

### 86E1 ordered top
`Paqbr86E1.paqbr_cyclic_iff_ordered86E1 {p q r a b}`
`[NeZero (p^a)] [NeZero (q^b)] [NeZero r] [NeZero (p^a*q^b*r)]`
`(hp : p.Prime) (hq : q.Prime) (hr : r.Prime)`
`(hpq_lt : p < q) (hqr_lt : q < r) (ha : 1 ≤ a) (hb : 1 ≤ b)`
`(hTwoPrimary' : ∀ A B : Finset (ZMod (p^a) × ZMod (q^b)),`
`  A.Nonempty → Paqbr83C3.SpectralPair2 A B →`
`  (∃ D, Paqbr82D2.TilesWith A D) ∧ ∃ D, Paqbr82D2.TilesWith B D)`
`: ∀ X : Finset (ZMod (p^a * q^b * r)), X.Nonempty →`
`  ((∃ Y, Y.Nonempty ∧ Paqbr83C3.CyclicSpectralPair X Y) ↔`
`    ∃ D, Paqbr82D2.TilesWith X D)`.
Notes: `p = 2` is allowed (only primality + order are used;
terminal `r` is odd because `2 ≤ p < q < r`); `X.Nonempty`
is an outer hypothesis and the spectral side additionally
requires a nonempty mate `Y`; both shores tile in the
endpoint conclusion.  `hMixed` does not occur (discharged
in 86E1 via 86B3).

### 86E1 unordered-terminal top
`Paqbr86E1.paqbr_cyclic_iff_of_corrected_endpoint86E1 {s q r b c}`
`[NeZero (q^b)] [NeZero (r^c)] [NeZero s] [NeZero (q^b*r^c*s)]`
`(hs : s.Prime) (hq : q.Prime) (hr : r.Prime)`
`(hsq : s ≠ q) (hsr : s ≠ r) (hqr : q ≠ r) (hsodd : Odd s)`
`(hb : 1 ≤ b) (hc : 1 ≤ c)`
`(hTwoPrimary' : ∀ A B : Finset (ZMod (q^b) × ZMod (r^c)),`
`  A.Nonempty → SpectralPair2 A B → tiles A ∧ tiles B)`
`: ∀ X : Finset (ZMod (q^b * r^c * s)), X.Nonempty →`
`  ((∃ Y, Y.Nonempty ∧ CyclicSpectralPair X Y) ↔ ∃ D, TilesWith X D)`.
No ordering: the odd terminal `s` need not be largest, and
either horizontal prime `q, r` may be `2` (not both, by
`q ≠ r`).  This is strictly the shape 88C3 did **not** export
(88C3 exported only the ordered corollary); §3 below feeds
it from the three residuals — that is this file's main bridge.

### 88C3 export chain (rechecked)
* `tiles_both_ordered_conditional88`: three residuals (as
  explicit leading arguments, in the order `hThm109_88`,
  `hMalikiosis88`, `hWeight88`) + `(p q a b)`, primes,
  `p < q`, `0 < a`, `0 < b`, instances, `(A B)`,
  `A.Nonempty`, spectral ⟹ both shores tile.
* `hTwoPrimary'_conditional88`: same residuals + primes,
  `p ≠ q` (unordered; axis swap is 87A3
  `hTwoPrimary'_of_ordered87A3` via `swapSet86B1`), `0 < a`,
  `0 < b`, `A.Nonempty`, spectral ⟹ both shores tile.
  Pointwise form: the primes/exponents/sets are explicit
  arguments, not a `∀ A B` hypothesis — but it instantiates
  exactly the `∀ A B` endpoint shape of both 86E1 tops
  (`1 ≤ a` is `0 < a` for `ℕ`; no hypothesis is added or
  dropped in the conversion, proved in §2).
* `paqbr_cyclic_iff_conditional88`: residuals + ordered
  `p < q < r`, `1 ≤ a`, `1 ≤ b` ⟹ literal iff, by feeding
  the previous item into 86E1 ordered.  Conditional.

## 2. Exact `hTwoPrimary'` shape; `Nonempty` and `p = 2`

The corrected endpoint is, for distinct primes (either may
be `2`), exponents `≥ 1`, `[NeZero (p^a)] [NeZero (q^b)]`:
`∀ A B : Finset (ZMod (p^a) × ZMod (q^b)), A.Nonempty →`
`SpectralPair2 A B → (∃ D, TilesWith A D) ∧ ∃ D, TilesWith B D`.
* `A.Nonempty` cannot be dropped: without it the statement
  is false (empty pair; 86E1 `not_hTwoPrimary_literal86E1`,
  rechecked as `nonempty_sharp89` below).  Any iff conditional
  on the uncorrected shape would be vacuous.
* No `B.Nonempty` hypothesis is needed: spectrality forces
  `B.card = A.card`, so `A.Nonempty` gives `B.Nonempty`
  (used inside 88C3 when the nontiling shore is `B`).
* Axis order: the endpoint is symmetric in the two axes
  only after swapping exponents with the primes
  (`(p,a) ↔ (q,b)`); 87A3 performs this swap, so the
  residuals — stated only for ordered `p < q` — suffice for
  both axis orders (§2, `hTwoPrimary'_both_axes_conditional89`).
* Unconditional partial cases already known (not reproved):
  `A.card = 1` or full cardinality (86E1
  `hTwoPrimary'_of_card_one_or_full86E1`).

## 3. The three residuals and the dependency graph

All three residuals have the same antecedent scope: ordered
primes `p < q`, `1 ≤ a`, `1 ≤ b`, a spectral pair `A B`
with `A.Nonempty`, `A` nontiling, `A` of maximum card among
nontiling spectral sets at that modulus, and both-shores
tiling at every smaller exponent sum `a'+b' < a+b` (the
induction hypothesis supplied by 87A1
`exists_maximal_counterexample87A1`).  So each residual is
weaker in scope than the corresponding global source theorem
(it is only needed at a maximal counterexample), with one
flagged strengthening: `hWeight88` is stated for depths
`v ≤ a`, while 87C3 consumes only `v ≤ k` (`k` is produced
inside the argument, `k < K ≤ a`).
* `hThm109_88` (Malikiosis Thm 10.9 items) ⟹ five outputs:
  `¬ qCycleUnion87 B`, `mask87 B 0 b = 0` (`B[q^b]=0`),
  `mask87 A 1 0 = 0` (`A[p]=0`), `mask87 A 0 1 = 0`
  (`A[q]=0`), `AbsFreeP A`.
* `hMalikiosis88` (Lemma 10.3 / Prop 10.4) ⟹ only under the
  extra mask conditions `m < a`, `mask87 B (a-m) b ≠ 0`,
  vanishing above `m`: `∃ mqB, Malikiosis103_10487 A B m mqB`.
* `hWeight88` (Song–Wang Lemma 4.4 weight) ⟹ for `v ≤ a`,
  nonempty depth-`v` `p`-class, `α < q`: the `InLocal83C1`
  weight identity package.
None of the three is, or packages, `hTwoPrimary'` itself.

```
hThm109_88 ──┐
hMalikiosis88 ┼─> 88C3 false_of_thm109_data88
hWeight88 ───┘     (via 87A2 exists_m_k_K87 (1.3)/(1.4),
                    88C3 mask translation + habsorb,
                    87C3 false_of_minimal_counterexample87)
                   └─> tiles_both_ordered_conditional88
                         (87A1 maximal counterexample, shore swap)
                       └─> hTwoPrimary'_conditional88
                             (87A3 axis swap, p ≠ q, p = 2 allowed)
                           ├─> 86E1 ordered top
                           │     = 88C3 paqbr_cyclic_iff_conditional88
                           └─> 86E1 unordered-terminal top
                                 = §3 below (new bridge, conditional)
```
Removing any one residual breaks the chain at
`false_of_thm109_data88`: `hThm109_88` supplies its five
named inputs, `hMalikiosis88` supplies `hres` for
`exists_m_k_K87`, `hWeight88` supplies `hweight`.  No other
unproved input enters: `hMixed`, P3/P4/P5/P6, R1 and the CRT
transport are discharged inside 86E1 and below.

**Status: PAQBR literal iff is conditional on exactly these
three residuals.  Nothing below is unconditional except
`nonempty_sharp89`.**
-/

namespace Paqbr89C3

open Finset

/- The three residuals, copied verbatim from 88C3's `variable`
block (same names, same shapes, same order). -/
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
  (hWeight88 : ∀ p q a b : ℕ, p.Prime → q.Prime → p < q →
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
      ∀ v : ℕ, v ≤ a → ∀ ε : ℕ, ε < p ^ v →
        (Paqbr87C3.pClass87 A v ε).Nonempty → ∀ α : ℕ, α < q →
        ∃ wtot μ cA : ℚ, Paqbr83C1.InLocal83C1 p v wtot
          ∧ wtot = (Paqbr87C3.qCnt87
              (Paqbr87C3.pClass87 A v ε) α : ℚ) / μ
          ∧ μ = cA / q
          ∧ cA = (p : ℚ) ^ v * (Paqbr87C3.pClass87 A v ε).card
          ∧ cA ≠ 0)


include hThm109_88 hMalikiosis88 hWeight88 in
/-- **Global conditional `hTwoPrimary'`, exact endpoint shape**
(§2): from the three residuals, for all distinct primes
(either may be `2`, either axis order), exponents `≥ 1`,
every nonempty spectral pair has both shores tiling.
This is precisely the `∀ A B` hypothesis shape of both 86E1
tops; the conversion from 88C3's pointwise form adds and
drops nothing (`1 ≤ a` is `0 < a`).  **Conditional** on the
three residuals. -/
theorem hTwoPrimary'_forall_conditional89 :
    ∀ p q a b : ℕ, p.Prime → q.Prime → p ≠ q →
      1 ≤ a → 1 ≤ b → ∀ [NeZero (p ^ a)] [NeZero (q ^ b)],
      ∀ A B : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
        A.Nonempty → Paqbr83C3.SpectralPair2 A B →
        (∃ D, Paqbr82D2.TilesWith A D)
          ∧ ∃ D, Paqbr82D2.TilesWith B D := by
  intro p q a b hp hq hpq ha hb _ _ A B hA hspec
  exact Paqbr88C3.hTwoPrimary'_conditional88 hThm109_88
    hMalikiosis88 hWeight88 p q a b hp hq hpq ha hb A B hA hspec

include hThm109_88 hMalikiosis88 hWeight88 in
/-- **Both axis orders** of the endpoint hypothesis shape,
verbatim as 86E1 consumes it: `(p^a × q^b)` and the swapped
`(q^b × p^a)` (exponents swap with the primes).  The
residuals are stated only for ordered primes; the swapped
order comes from 87A3 inside 88C3, not from a fourth
residual.  **Conditional** on the three residuals. -/
theorem hTwoPrimary'_both_axes_conditional89 {p q a b : ℕ}
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (∀ A B : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
      A.Nonempty → Paqbr83C3.SpectralPair2 A B →
      (∃ D, Paqbr82D2.TilesWith A D)
        ∧ ∃ D, Paqbr82D2.TilesWith B D)
    ∧ (∀ A B : Finset (ZMod (q ^ b) × ZMod (p ^ a)),
      A.Nonempty → Paqbr83C3.SpectralPair2 A B →
      (∃ D, Paqbr82D2.TilesWith A D)
        ∧ ∃ D, Paqbr82D2.TilesWith B D) :=
  ⟨hTwoPrimary'_forall_conditional89 hThm109_88 hMalikiosis88
      hWeight88 p q a b hp hq hpq ha hb,
   hTwoPrimary'_forall_conditional89 hThm109_88 hMalikiosis88
      hWeight88 q p b a hq hp (Ne.symm hpq) hb ha⟩

include hThm109_88 hMalikiosis88 hWeight88 in
/-- **Conditional literal PAQBR iff, arbitrary odd terminal**
(main bridge): 86E1's unordered-terminal top fed with the
conditional endpoint above.  No ordering is assumed: the
odd terminal `s` need not be largest and either horizontal
prime may be `2`.  88C3 exported only the ordered case;
this is the same three residuals, no new input.
**Conditional** on `hThm109_88`, `hMalikiosis88`,
`hWeight88`; PAQBR is not closed here. -/
theorem paqbr_cyclic_iff_conditional89_terminal {s q r b c : ℕ}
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
    (hTwoPrimary'_forall_conditional89 hThm109_88
      hMalikiosis88 hWeight88 q r b c hq hr hqr hb hc)

/-- **`Nonempty` is sharp** (unconditional): the endpoint
without `A.Nonempty` is false for every `q, r, b, c`
(empty spectral pair), so the corrected shape in §2 is the
weakest honest form and no iff may be conditioned on the
uncorrected shape.  Genuine call to 86E1. -/
theorem nonempty_sharp89 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)] :
    ¬ (∀ A B : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      Paqbr83C3.SpectralPair2 A B →
      (∃ D, Paqbr82D2.TilesWith A D)
        ∧ ∃ D, Paqbr82D2.TilesWith B D) :=
  Paqbr86E1.not_hTwoPrimary_literal86E1

/-! ## Regression: both tops genuinely called, `p = 2` in
each position, axis swap, terminal not largest -/

include hThm109_88 hMalikiosis88 hWeight88 in
/-- Regression from exactly the three residuals, arbitrary
exponents `a, b ≥ 1`:
(1) 88C3 ordered top at `(2, 3, 5)`;
(2) §3 terminal top at `s = 3, q = 5, r = 2` (`2` on the
    second horizontal axis, terminal not largest);
(3) §3 terminal top at `s = 5, q = 3, r = 2` (axis swap of
    the ordered horizontal pair);
(4) 86E1 ordered example at `(2, 3, 5)` fed the endpoint
    derived from the residuals (true call to the 86E1 top);
(5) `Nonempty` sharpness at `(2, 3)`. -/
theorem regression89 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (∀ X : Finset (ZMod (2 ^ a * 3 ^ b * 5)), X.Nonempty →
      ((∃ Y, Y.Nonempty ∧ Paqbr83C3.CyclicSpectralPair X Y)
        ↔ ∃ D, Paqbr82D2.TilesWith X D))
    ∧ (∀ X : Finset (ZMod (5 ^ a * 2 ^ b * 3)), X.Nonempty →
      ((∃ Y, Y.Nonempty ∧ Paqbr83C3.CyclicSpectralPair X Y)
        ↔ ∃ D, Paqbr82D2.TilesWith X D))
    ∧ (∀ X : Finset (ZMod (3 ^ b * 2 ^ a * 5)), X.Nonempty →
      ((∃ Y, Y.Nonempty ∧ Paqbr83C3.CyclicSpectralPair X Y)
        ↔ ∃ D, Paqbr82D2.TilesWith X D))
    ∧ (∀ X : Finset (ZMod (2 ^ a * 3 ^ b * 5)), X.Nonempty →
      ((∃ Y, Y.Nonempty ∧ Paqbr83C3.CyclicSpectralPair X Y)
        ↔ ∃ D, Paqbr82D2.TilesWith X D))
    ∧ ¬ (∀ A B : Finset (ZMod (2 ^ a) × ZMod (3 ^ b)),
        Paqbr83C3.SpectralPair2 A B →
        (∃ D, Paqbr82D2.TilesWith A D)
          ∧ ∃ D, Paqbr82D2.TilesWith B D) := by
  haveI : NeZero (2 ^ a) := ⟨pow_ne_zero a (by norm_num)⟩
  haveI : NeZero (3 ^ b) := ⟨pow_ne_zero b (by norm_num)⟩
  haveI : NeZero (5 ^ a) := ⟨pow_ne_zero a (by norm_num)⟩
  haveI : NeZero (2 ^ b) := ⟨pow_ne_zero b (by norm_num)⟩
  haveI : NeZero (3 ^ a) := ⟨pow_ne_zero a (by norm_num)⟩
  haveI : NeZero (5 : ℕ) := ⟨by norm_num⟩
  haveI : NeZero (3 : ℕ) := ⟨by norm_num⟩
  haveI : NeZero (2 ^ a * 3 ^ b * 5) := ⟨by positivity⟩
  haveI : NeZero (5 ^ a * 2 ^ b * 3) := ⟨by positivity⟩
  haveI : NeZero (3 ^ b * 2 ^ a * 5) := ⟨by positivity⟩
  refine ⟨?_, ?_, ?_, ?_, nonempty_sharp89⟩
  · exact Paqbr88C3.paqbr_cyclic_iff_conditional88 hThm109_88
      hMalikiosis88 hWeight88 (p := 2) (q := 3) (r := 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ha hb
  · exact paqbr_cyclic_iff_conditional89_terminal hThm109_88
      hMalikiosis88 hWeight88 (s := 3) (q := 5) (r := 2)
      (b := a) (c := b) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ⟨1, rfl⟩ ha hb
  · exact paqbr_cyclic_iff_conditional89_terminal hThm109_88
      hMalikiosis88 hWeight88 (s := 5) (q := 3) (r := 2)
      (b := b) (c := a) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ⟨2, rfl⟩ hb ha
  · exact Paqbr86E1.example_paqbr_ordered86E1 ha hb
      (hTwoPrimary'_forall_conditional89 hThm109_88
        hMalikiosis88 hWeight88 2 3 a b (by norm_num)
        (by norm_num) (by norm_num) ha hb)

#check @hTwoPrimary'_forall_conditional89
#check @hTwoPrimary'_both_axes_conditional89
#check @paqbr_cyclic_iff_conditional89_terminal
#check @nonempty_sharp89
#check @regression89

#print axioms hTwoPrimary'_forall_conditional89
#print axioms hTwoPrimary'_both_axes_conditional89
#print axioms paqbr_cyclic_iff_conditional89_terminal
#print axioms nonempty_sharp89
#print axioms regression89

end Paqbr89C3
