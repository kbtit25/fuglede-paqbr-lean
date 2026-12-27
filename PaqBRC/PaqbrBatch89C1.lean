module

public import Mathlib
public import PaqBRC.PaqbrBatch88C1
public import PaqBRC.PaqbrBatch88C2
public import PaqBRC.PaqbrBatch88C3

@[expose] public section

/-!
# Batch89 C1: Lemma 4.4 interior total — exact residual and
# paper-scope (`v ≤ k`, not `v = a`) consumer

Source: Song–Wang, arXiv:2611.38476v1, Lemma 4.4 (`R_v`
for `w_X`, §4.4) at interior depths `1 ≤ v ≤ k`, consuming
88C1 Lemma 4.3 (`lemma43_weighted_projection88C1`: actual
compression `P(F_{v,u}, w_X)` is an orthogonal projection)
and 88C2's exact equivalence (`hweight_body_iff_inLocal_total88`,
`inLocal_total_of_component_Rv88`, `hweight88`).

## What is proved

* `inLocal_total_interior89`: for an interior class
  `1 ≤ v ≤ k`, the 88C1 projection package for the actual
  `F_{v,u}` (some `u < p^{a-v}`) plus literal component
  `R_v` (`Paqbr87B3.Rd87 p v (freq88C1 …) pos ζ' w_X`, the
  Theorem 2 / Lemma 4.4 component output, stated verbatim —
  no new supply `Prop`) gives the interior total
  `InLocal83C1 p v (totalWeight87C2 A (rowClass87C2 A v ε α))`.
* `hweight_of_Rd89`: the 87C3 `hweight` body at paper scope
  `v ≤ k` from interior `Rd87` only (`v = 0`, empty and
  contained classes discharged by 88C2).
* `false_of_thm109_data89_of_Rd`: 88C3's minimal-counterexample
  elimination with `hweight` at `v ≤ a` **replaced** by the
  interior `Rd87` input at `1 ≤ v ≤ k`, where `k` is produced
  by 87A2 `exists_m_k_K87` (so `k < K ≤ a`): depth `v = a`
  is never needed, resolving the scope strengthening flagged
  in 88C3.  The Lemma 4.3 input `B[N/p^h] = 0` (`h < k`) is
  derived from the (1.4) output by mask translation.
* `tiles_both_ordered89`, `hTwoPrimary'_conditional89`,
  `paqbr_cyclic_iff_conditional89`: the 88C3 conditional
  chain with `hWeight88` (`v ≤ a`) replaced by `hRd89`
  (maximal-counterexample-quantified interior `Rd87`,
  `1 ≤ v ≤ k < a`, `k` pinned by its mask data).

## Exact remaining residual (NOT proved here)

Component `R_v` itself: `Rd87 p v (freq88C1 (cycleCol88C1
v u B)) (fun t : Fin (q^{b-1}) => t.val) ζ' w_X` for some
`u < p^{a-v}`, at interior classes `1 ≤ v ≤ k`.  By 88C2's
exact equivalence this is also necessary for the `hweight`
slot.  Its paper proof is §4.4 induction on `v` consuming
Theorem 2 (§§2–3: Lemma 2.4 component formula at the base,
Lemma 2.5 / Lemma 3.1 loss-of-one-`p` step) — the B-line
residual, not in ≤88.  `hTwoPrimary'` / PAQBR are **not**
claimed unconditional; the other two named inputs
(`hThm109_88`, `hMalikiosis88`) are 88C3's verbatim.
-/

namespace Paqbr89C1

open Finset

variable {p q a b k v ε α u : ℕ}
  {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}

/-- Interior total from literal component `R_v` for the actual
frequency list `F_{v,u}` of 88C1, together with the 88C1
projection package. -/
theorem inLocal_total_interior89 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hb : 1 ≤ b) (hk : 1 ≤ k) (hka : k ≤ a)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    (hspec : Paqbr83C3.SpectralPair2 A B) (hA : A.Nonempty)
    (hBzero : ∀ h < k, Paqbr83C3.fourier2 B
      (((p ^ h : ℕ) : ZMod (p ^ a)), 1) = 0)
    (hv1 : 1 ≤ v) (hvk : v ≤ k) (hu : u < p ^ (a - v))
    (hα : α < q)
    (hRd : Paqbr87B3.Rd87 p v
      (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q) (b := b)
        (D := Paqbr88C1.cycleCol88C1 v u B))
      (fun t : Fin (q ^ (b - 1)) => (t.val : ℤ))
      ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
      (fun t : Fin (q ^ (b - 1)) =>
        Paqbr87C2.rowWeight87C2 A
          (Paqbr87C2.rowClass87C2 A v ε α) t.val)) :
    Paqbr87B1.IsOrthProj
        (Paqbr88C1.weightProj88C1 A
          (Paqbr87C2.rowClass87C2 A v ε α)
          (Paqbr88C1.cycleCol88C1 v u B))
    ∧ Paqbr83C1.InLocal83C1 p v
        (Paqbr87C2.totalWeight87C2 A
          (Paqbr87C2.rowClass87C2 A v ε α)) := by
  refine ⟨(Paqbr88C1.lemma43_weighted_projection88C1 hp hq hpq hb
    hk hka hspec hA hBzero hv1 hvk hu hα).1, ?_⟩
  exact Paqbr88C2.inLocal_total_of_component_Rv88 hp
    (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q) (b := b)
      (D := Paqbr88C1.cycleCol88C1 v u B))
    Paqbr88C1.zeta'_ne_zero88C1
    (by rw [starRingEnd_apply]; exact Paqbr88C1.star_zeta'88C1)
    v ε α hRd

/-- **`hweight` body at paper scope `v ≤ k`** from component
`R_v` for interior classes only: 88C2 `hweight88` discharges
`v = 0` (via `A[q] = 0`), empty and contained classes; the
interior case is `inLocal_total_interior89` (88C1 compression
+ 88C2 exact equivalence).  No depth `v > k`, in particular
not `v = a`, is ever invoked. -/
theorem hweight_of_Rd89 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hb : 1 ≤ b) (hk : 1 ≤ k) (hka : k ≤ a)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    (hspec : Paqbr83C3.SpectralPair2 A B) (hA : A.Nonempty)
    (hBzero : ∀ h < k, Paqbr83C3.fourier2 B
      (((p ^ h : ℕ) : ZMod (p ^ a)), 1) = 0)
    (hmaskP : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      Paqbr83C3.fourier2 A
        (((p ^ (a - j) : ℕ) : ZMod (p ^ a)), 0) = 0)
    (hmaskQ : Paqbr83C3.fourier2 A
      (0, ((q ^ (b - 1) : ℕ) : ZMod (q ^ b))) = 0)
    (hRd : ∀ v : ℕ, 1 ≤ v → v ≤ k → ∀ ε : ℕ, ε < p ^ v →
      ∀ α : ℕ, α < q →
      0 < Paqbr87C3.qCnt87 (Paqbr87C3.pClass87 A v ε) α →
      Paqbr87C3.qCnt87 (Paqbr87C3.pClass87 A v ε) α
        < (Paqbr87C3.pClass87 A v ε).card →
      ∃ u : ℕ, u < p ^ (a - v) ∧ Paqbr87B3.Rd87 p v
        (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q) (b := b)
          (D := Paqbr88C1.cycleCol88C1 v u B))
        (fun t : Fin (q ^ (b - 1)) => (t.val : ℤ))
        ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
        (fun t : Fin (q ^ (b - 1)) =>
          Paqbr87C2.rowWeight87C2 A
            (Paqbr87C2.rowClass87C2 A v ε α) t.val)) :
    ∀ v : ℕ, v ≤ k → ∀ ε : ℕ, ε < p ^ v →
      (Paqbr87C3.pClass87 A v ε).Nonempty → ∀ α : ℕ, α < q →
      ∃ wtot μ cA : ℚ, Paqbr83C1.InLocal83C1 p v wtot
        ∧ wtot
            = (Paqbr87C3.qCnt87 (Paqbr87C3.pClass87 A v ε) α : ℚ)
              / μ
        ∧ μ = cA / q
        ∧ cA = (p : ℚ) ^ v * (Paqbr87C3.pClass87 A v ε).card
        ∧ cA ≠ 0 := by
  apply Paqbr88C2.hweight88 hp hq hb hA hka hmaskP hmaskQ
  intro v hv1 hvk ε hε α hα hpos hlt
  obtain ⟨u, hu, hRdu⟩ := hRd v hv1 hvk ε hε α hα hpos hlt
  exact (inLocal_total_interior89 hp hq hpq hb hk hka hspec hA
    hBzero hv1 hvk hu hα hRdu).2

/-- **Minimal counterexample elimination, paper-scope weight**:
88C3 `false_of_thm109_data88` with its `hweight` hypothesis
(at depths `v ≤ a`, a strengthening flagged there) replaced
by component `R_v` for interior classes at `1 ≤ v ≤ k` only,
where `k` is the depth produced by 87A2 `exists_m_k_K87`
from the (1.3)/(1.4) data — hence `k < K ≤ a` and depth
`v = a` is never needed.  The `B[N/p^h] = 0` (`h < k`) input
of Lemma 4.3 is derived from the (1.4) output
`mask87 B (a-h) b = 0` by 88C3 mask translation.  The sole
remaining Lemma 4.4 input is the displayed `Rd87` statement
for the actual frequency list `F_{v,u}` (Theorem 2 output);
everything else is derived. -/
theorem false_of_thm109_data89_of_Rd (hp : p.Prime) (hq : q.Prime)
    (hpq_lt : p < q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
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
    (hRd : ∀ k : ℕ, 1 ≤ k → k < a →
      (∀ j : ℕ, 1 ≤ j → j ≤ k →
        Paqbr87A2.mask87 A j 0 = 0) →
      Paqbr87A2.mask87 A (k + 1) 0 ≠ 0 →
      ∀ v : ℕ, 1 ≤ v → v ≤ k → ∀ ε : ℕ, ε < p ^ v →
        ∀ α : ℕ, α < q →
        0 < Paqbr87C3.qCnt87 (Paqbr87C3.pClass87 A v ε) α →
        Paqbr87C3.qCnt87 (Paqbr87C3.pClass87 A v ε) α
          < (Paqbr87C3.pClass87 A v ε).card →
        ∃ u : ℕ, u < p ^ (a - v) ∧ Paqbr87B3.Rd87 p v
          (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q) (b := b)
            (D := Paqbr88C1.cycleCol88C1 v u B))
          (fun t : Fin (q ^ (b - 1)) => (t.val : ℤ))
          ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
          (fun t : Fin (q ^ (b - 1)) =>
            Paqbr87C2.rowWeight87C2 A
              (Paqbr87C2.rowClass87C2 A v ε α) t.val)) :
    False := by
  obtain ⟨m, k, K, -, hK, hk1, hkK, hKa, -, hcomp, hkzero,
    hk1ne, hBmask, hAKne, hAKq⟩ :=
    Paqbr87A2.exists_m_k_K87 hp hq (ne_of_lt hpq_lt) ha hb
      hBq hBqb hAp hres
  have hka : k ≤ a := le_trans hkK.le hKa
  have hBzero : ∀ h < k, Paqbr83C3.fourier2 B
      (((p ^ h : ℕ) : ZMod (p ^ a)), 1) = 0 := by
    intro h hh
    exact (Paqbr88C3.maskB87_iff_mask87_88
      (le_trans hh.le hka)).mpr (hBmask h hh)
  have hmaskP : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      Paqbr83C3.fourier2 A
        (((p ^ (a - j) : ℕ) : ZMod (p ^ a)), 0) = 0 :=
    fun j hj hjk =>
      Paqbr88C3.maskP87_iff_mask87_88.mpr (hkzero j hj hjk)
  have hweight := hweight_of_Rd89 hp hq (ne_of_lt hpq_lt) hb
    hk1 hka hspec hA hBzero hmaskP
    (Paqbr88C3.maskQ_iff_mask87_88.mpr hAq)
    (hRd k hk1 (by omega) hkzero hk1ne)
  exact Paqbr88C3.false_of_mask_data88 hp hq hpq_lt hb hspec hA
    hK hk1 hkK hKa hcomp hkzero hk1ne hAKne hAKq hAq habs
    hweight

/-! ## Maximal-counterexample quantification: `hWeight88`
(`v ≤ a`) replaced by interior `Rd87` at paper scope -/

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
  (hRd89 : ∀ p q a b : ℕ, p.Prime → q.Prime → p < q →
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
      ∀ k : ℕ, 1 ≤ k → k < a →
        (∀ j : ℕ, 1 ≤ j → j ≤ k →
          Paqbr87A2.mask87 A j 0 = 0) →
        Paqbr87A2.mask87 A (k + 1) 0 ≠ 0 →
        ∀ v : ℕ, 1 ≤ v → v ≤ k → ∀ ε : ℕ, ε < p ^ v →
          ∀ α : ℕ, α < q →
          0 < Paqbr87C3.qCnt87 (Paqbr87C3.pClass87 A v ε) α →
          Paqbr87C3.qCnt87 (Paqbr87C3.pClass87 A v ε) α
            < (Paqbr87C3.pClass87 A v ε).card →
          ∃ u : ℕ, u < p ^ (a - v) ∧ Paqbr87B3.Rd87 p v
            (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q)
              (b := b)
              (D := Paqbr88C1.cycleCol88C1 v u B))
            (fun t : Fin (q ^ (b - 1)) => (t.val : ℤ))
            ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
            (fun t : Fin (q ^ (b - 1)) =>
              Paqbr87C2.rowWeight87C2 A
                (Paqbr87C2.rowClass87C2 A v ε α) t.val))

include hThm109_88 hMalikiosis88 hRd89 in
/-- Ordered case: 88C3 `tiles_both_ordered_conditional88`
with `hWeight88` replaced by `hRd89` (interior component
`R_v` for the actual `F_{v,u}`, `1 ≤ v ≤ k < a`). -/
theorem tiles_both_ordered89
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
      have hB : B.Nonempty := by
        rw [← Finset.card_pos, ← hspec.1, Finset.card_pos]
        exact hA
      obtain ⟨a', b', ha', hb', i1, i2, A', B', hspec', hA', -,
        hnotile', -, -, -, hmax', hmin'⟩ :=
        Paqbr87A1.exists_maximal_counterexample87A1 hp hq hpq
          ⟨a, b, ha, hb, ⟨pow_ne_zero a hp.ne_zero⟩,
            ⟨pow_ne_zero b hq.ne_zero⟩, B, A, hspec.symm, hB,
            htileB⟩
      haveI := i1
      haveI := i2
      obtain ⟨hBq, hBqb, hAp, hAq, habs⟩ :=
        hThm109_88 p q a' b' hp hq hpq ha' hb' A' B' hspec' hA'
          hnotile' hmax' hmin'
      exact false_of_thm109_data89_of_Rd hp hq hpq ha' hb' hspec' hA'
        hBq hBqb hAp hAq habs
        (hMalikiosis88 p q a' b' hp hq hpq ha' hb' A' B' hspec'
          hA' hnotile' hmax' hmin')
        (hRd89 p q a' b' hp hq hpq ha' hb' A' B' hspec'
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
    exact false_of_thm109_data89_of_Rd hp hq hpq ha' hb' hspec' hA'
      hBq hBqb hAp hAq habs
      (hMalikiosis88 p q a' b' hp hq hpq ha' hb' A' B' hspec'
        hA' hnotile' hmax' hmin')
      (hRd89 p q a' b' hp hq hpq ha' hb' A' B' hspec'
        hA' hnotile' hmax' hmin')

include hThm109_88 hMalikiosis88 hRd89 in
/-- **Conditional `hTwoPrimary'`** modulo exactly
`hThm109_88`, `hMalikiosis88` and interior `hRd89`
(Theorem 2 / Lemma 4.4 component output).  **Not**
unconditional. -/
theorem hTwoPrimary'_conditional89
    (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 0 < a) (hb : 0 < b) [NeZero (p ^ a)] [NeZero (q ^ b)]
    (A B : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (hA : A.Nonempty) (hspec : Paqbr83C3.SpectralPair2 A B) :
    (∃ D, Paqbr82D2.TilesWith A D)
      ∧ ∃ D, Paqbr82D2.TilesWith B D :=
  Paqbr87A3.hTwoPrimary'_of_ordered87A3
    (fun p q a b hp hq hpq ha hb _ _ A B hA hspec =>
      tiles_both_ordered89 hThm109_88
        hMalikiosis88 hRd89 p q a b hp hq hpq ha hb A B
        hA hspec)
    p q a b hp hq hpq ha hb A B hA hspec

include hThm109_88 hMalikiosis88 hRd89 in
/-- **Conditional literal cyclic PAQBR iff** (ordered
primes `p < q < r`, `p = 2` allowed): 86E1
`paqbr_cyclic_iff_ordered86E1` fed with the conditional
`hTwoPrimary'` above; sole remaining inputs are the three
named residuals.  **Not** unconditional. -/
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
        hRd89 p q a b hp hq (ne_of_lt hpq_lt) ha hb A B
        hA hspec)


/-! ## Regression (`p = 2` genuinely called) -/

include hThm109_88 hMalikiosis88 hRd89 in
/-- Regression at `p = 2, q = 3, a = 2, b = 1, k = v = 1`,
`A = B = univ`: component `R_1` for the actual `F_{1,0}` and
`w_X` is proved directly (`w_X(0) = 1/2`, support in `Fin 1`,
so every component sum is `0` or `1/2`), then
`inLocal_total_interior89` is truly called (88C1 compression
projection + interior total `InLocal 2 1`), and the
conditional literal PAQBR iff at `(2, 3, 5)` is called from
exactly `hThm109_88`, `hMalikiosis88`, `hRd89`. -/
theorem regression89 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Paqbr87B1.IsOrthProj
        (Paqbr88C1.weightProj88C1 (p := 2) (q := 3) (a := 2)
          (b := 1) Finset.univ
          (Paqbr87C2.rowClass87C2 Finset.univ 1 0 0)
          (Paqbr88C1.cycleCol88C1 (p := 2) (q := 3) (a := 2)
            (b := 1) 1 0 Finset.univ))
    ∧ Paqbr83C1.InLocal83C1 2 1
        (Paqbr87C2.totalWeight87C2 (p := 2) (q := 3) (a := 2)
          (b := 1) Finset.univ
          (Paqbr87C2.rowClass87C2 Finset.univ 1 0 0))
    ∧ ∀ X : Finset (ZMod (2 ^ a * 3 ^ b * 5)), X.Nonempty →
        ((∃ Y, Y.Nonempty ∧ Paqbr83C3.CyclicSpectralPair X Y)
          ↔ ∃ D, Paqbr82D2.TilesWith X D) := by
  have hw : ∀ y : Fin (3 ^ (1 - 1)),
      Paqbr87C2.rowWeight87C2 (p := 2) (q := 3) (a := 2)
          (b := 1) Finset.univ
          (Paqbr87C2.rowClass87C2 Finset.univ 1 0 0) y.val
        = 1 / 2 := by
    intro y
    have hy : y.val = 0 := Nat.lt_one_iff.mp y.isLt
    rw [hy]
    unfold Paqbr87C2.rowWeight87C2 Paqbr87C2.mu87C2
    norm_num [show ((Paqbr87C2.rowClass87C2
        (Finset.univ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1)))
        1 0 0).filter
        (fun x => Paqbr87C2.tCoord87C2 x = 0)).card = 2 from
        by decide,
      show (Finset.univ :
        Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))).card = 12 from
        by decide]
  have hRd : Paqbr87B3.Rd87 2 1
      (Paqbr88C1.freq88C1 (p := 2) (a := 2) (q := 3) (b := 1)
        (D := Paqbr88C1.cycleCol88C1 (p := 2) (q := 3) (a := 2)
          (b := 1) 1 0 Finset.univ))
      (fun t : Fin (3 ^ (1 - 1)) => (t.val : ℤ))
      ((ZMod.stdAddChar (1 : ZMod (3 ^ 1))) ^ 3)
      (fun t : Fin (3 ^ (1 - 1)) =>
        Paqbr87C2.rowWeight87C2 (p := 2) (q := 3) (a := 2)
          (b := 1) Finset.univ
          (Paqbr87C2.rowClass87C2 Finset.univ 1 0 0) t.val) := by
    intro x
    have hsum : (∑ y ∈ Paqbr83C1.rowClass83C1
          (Paqbr88C1.freq88C1 (p := 2) (a := 2) (q := 3) (b := 1)
            (D := Paqbr88C1.cycleCol88C1 (p := 2) (q := 3)
              (a := 2) (b := 1) 1 0 Finset.univ))
          (fun t : Fin (3 ^ (1 - 1)) => (t.val : ℤ))
          ((ZMod.stdAddChar (1 : ZMod (3 ^ 1))) ^ 3) x,
        Paqbr87C2.rowWeight87C2 (p := 2) (q := 3) (a := 2)
          (b := 1) Finset.univ
          (Paqbr87C2.rowClass87C2 Finset.univ 1 0 0) y.val)
        = (Paqbr83C1.rowClass83C1
            (Paqbr88C1.freq88C1 (p := 2) (a := 2) (q := 3)
              (b := 1)
              (D := Paqbr88C1.cycleCol88C1 (p := 2) (q := 3)
                (a := 2) (b := 1) 1 0 Finset.univ))
            (fun t : Fin (3 ^ (1 - 1)) => (t.val : ℤ))
            ((ZMod.stdAddChar (1 : ZMod (3 ^ 1))) ^ 3)
            x).card • (1 / 2 : ℚ) := by
      rw [Finset.sum_congr rfl (fun y _ => hw y),
        Finset.sum_const]
    have hcard : (Paqbr83C1.rowClass83C1
          (Paqbr88C1.freq88C1 (p := 2) (a := 2) (q := 3) (b := 1)
            (D := Paqbr88C1.cycleCol88C1 (p := 2) (q := 3)
              (a := 2) (b := 1) 1 0 Finset.univ))
          (fun t : Fin (3 ^ (1 - 1)) => (t.val : ℤ))
          ((ZMod.stdAddChar (1 : ZMod (3 ^ 1))) ^ 3) x).card
        ≤ 1 := by
      calc _ ≤ (Finset.univ : Finset (Fin (3 ^ (1 - 1)))).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = 1 := by simp
    rw [hsum]
    interval_cases h :
      (Paqbr83C1.rowClass83C1
        (Paqbr88C1.freq88C1 (p := 2) (a := 2) (q := 3) (b := 1)
          (D := Paqbr88C1.cycleCol88C1 (p := 2) (q := 3)
            (a := 2) (b := 1) 1 0 Finset.univ))
        (fun t : Fin (3 ^ (1 - 1)) => (t.val : ℤ))
        ((ZMod.stdAddChar (1 : ZMod (3 ^ 1))) ^ 3) x).card
    · exact ⟨0, 1, by norm_num, by norm_num⟩
    · exact ⟨1, 1, by norm_num, by norm_num⟩
  have hmain := inLocal_total_interior89 (p := 2) (q := 3)
    (a := 2) (b := 1) (k := 1) (v := 1) (ε := 0) (α := 0)
    (u := 0) (A := Finset.univ) (B := Finset.univ)
    (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl
    (by norm_num) Paqbr88C1.spectralPair2_univ88C1
    ⟨0, Finset.mem_univ 0⟩
    (fun h hh => by
      interval_cases h
      have hξ : (((2 ^ 0 : ℕ) : ZMod (2 ^ 2)),
          (1 : ZMod (3 ^ 1))) ≠ 0 := by
        intro h0
        have := congrArg Prod.snd h0
        simp at this
      exact Paqbr88C1.fourier2_univ_eq_zero88C1 hξ)
    le_rfl le_rfl (by norm_num) (by norm_num) hRd
  haveI : NeZero (2 ^ a) := ⟨pow_ne_zero a (by norm_num)⟩
  haveI : NeZero (3 ^ b) := ⟨pow_ne_zero b (by norm_num)⟩
  haveI : NeZero (5 : ℕ) := ⟨by norm_num⟩
  haveI : NeZero (2 ^ a * 3 ^ b * 5) := ⟨by positivity⟩
  exact ⟨hmain.1, hmain.2,
    paqbr_cyclic_iff_conditional89 hThm109_88 hMalikiosis88
      hRd89 (p := 2) (q := 3) (r := 5) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ha hb⟩

#check @inLocal_total_interior89
#check @hweight_of_Rd89
#check @false_of_thm109_data89_of_Rd
#check @tiles_both_ordered89
#check @hTwoPrimary'_conditional89
#check @paqbr_cyclic_iff_conditional89
#check @regression89

#print axioms inLocal_total_interior89
#print axioms hweight_of_Rd89
#print axioms false_of_thm109_data89_of_Rd
#print axioms tiles_both_ordered89
#print axioms hTwoPrimary'_conditional89
#print axioms paqbr_cyclic_iff_conditional89
#print axioms regression89

end Paqbr89C1
