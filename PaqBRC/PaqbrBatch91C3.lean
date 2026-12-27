module

public import Mathlib
public import PaqBRC.PaqbrBatch88B2
public import PaqBRC.PaqbrBatch88C1
public import PaqBRC.PaqbrBatch88C2
public import PaqBRC.PaqbrBatch88C3
public import PaqBRC.PaqbrBatch89E1
public import PaqBRC.PaqbrBatch90E1

@[expose] public section

/-!
# Batch91 C3: Lemma 4.4 full-`v` component induction assembly
# and conditional tops modulo the total input `hRv91`

Source: Song–Wang, arXiv:2611.38476v1, Theorem 2 (§3.3) and
Lemma 4.4 (§4.4), as reconstructed in the batch91 dispatch
(C section).  This line is assembly only: the base `R_0`
and the one-step parent `R_v` ⇒ child `R_{v+1}` (Theorem 2
on the actual projection family) are consumed as literal
hypotheses, written out in full; the A-line
(`Paqbr90E1.hMate90`/`hPure90`/`hThm109_88_90`/
`hMalikiosis88_90`), the pinned-`k`/actual-mask machinery
(87A2 `exists_m_k_K87`, 88C2 `hweight88`, 88C3
`false_of_mask_data88`) are reused unchanged.

## Component form chosen (aligned with C1 / 89C1)

Component `R_v` for the row class `X = rowClass87C2 A v ε α`
at column parameter `u` is the 87B3 row-graph form

  `Paqbr87B3.Rd87 p v
     (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q) (b := b)
       (D := Paqbr88C1.cycleCol88C1 v u B))
     (fun t : Fin (q ^ (b - 1)) => (t.val : ℤ))
     ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
     (fun t : Fin (q ^ (b - 1)) =>
       Paqbr87C2.rowWeight87C2 A
         (Paqbr87C2.rowClass87C2 A v ε α) t.val)`,

i.e. frequency list `F_{v,u}` = `freq88C1` on the
representatives `repSet88C1 q b (cycleCol88C1 v u B)`,
root `ζ' = (stdAddChar 1)^q`, weights `w_X` on
`Fin (q^(b-1))` — verbatim the 89C1 `hRd89` component
statement, except that `u` is universally quantified
(`u < p^(a-v)`, all `u`, as Lemma 4.4 requires) instead of
existential.  The support form `Paqbr88B2.RdSupp88` is
accepted by `inLocal_total_of_RdSupp91` below (conversion
89E1 `Rd87_of_RdSupp89`, then 88C2 component extraction),
so a C1/B output in either form feeds the total.

## Empty-class semantics

Base and step are quantified over *all* row classes
(`ε < p^v`, `α < q`, every child digit `i < p`, every
`u`), with no nonempty and no strict-count side condition:
an empty row class has `w_X = 0` and its component
statement is still the displayed `Rd87` statement (all
component weights `0`); discharging that case is part of
proving the base/step inputs, exactly as Theorem 2
explicitly permits zero children.  Consequently the total
conclusion below needs no strict-count hypothesis either;
the strict form is recorded separately only because it is
the exact shape 88C2 `hweight88` / 90E1 consume.

## Correction draft (for the integration line; docs not
## edited here)

hJ90 source attribution, one-sentence correction:
"`hJ90` (all child totals equal via a common saturated
fiber) is not a conclusion of Song–Wang Theorem 2 — the
published theorem is the component-weight statement
`R_d ⇒ R_{d+1}`, explicitly permits zero children, and
handles the zero-mask case by `q`-channel induction, not
by common saturation of all child totals; `hJ90` was a
stronger shortcut introduced in batch90, not a source
statement."
Historical conditional 90E1 retention: 90E1's
`hTwoPrimary'_conditional90E1` /
`paqbr_cyclic_iff_conditional90E1(_terminal)` remain valid
conditional theorems modulo `hJ90` and are retained as
history; batch91 supersedes their *route* (faithful
component `R_v` induction feeding `hRv91` below), it does
not retract their statements, and neither route is an
unconditional top until its named input is proved.

## Tops

`hTwoPrimary'_conditional91`,
`paqbr_cyclic_iff_conditional91` (ordered `p < q < r`) and
`paqbr_cyclic_iff_conditional91_terminal` are proved
modulo exactly the literal total input `hRv91` (maximal
antecedent + pinned `k` + strict total `R_v` at
`1 ≤ v ≤ k`, the `hRv90_strict90` conclusion shape).
**PAQBR is not claimed unconditional**: with `hRv91`
proved — via `hRv_strict91_of_base_step` from the Lemma
4.4 base/step inputs — these become the unconditional
two-primary endpoint and literal PAQBR iff.
-/

namespace Paqbr91C3

open Finset

/-! ## (1) Full-`v` component induction: base `R_0` +
one-step parent `R_v` ⇒ child `R_{v+1}` (literal
hypotheses) ⇒ component `R_v` for all `v ≤ k`, all
`ε < p^v`, all `α < q`, all `u < p^(a-v)` -/

/-- **Lemma 4.4 component induction assembly.**  The two
inputs are literal hypotheses, written in full:

* `hbase`: component `R_0` for every `α < q` and every
  `u < p^a` (row class `rowClass87C2 A 0 0 α`, frequency
  list `F_{0,u}`; paper: `P = I` at `v = 0` by Lemma 4.3,
  component `R_0` by Lemma 2.4);
* `hstep`: for every `v` with `v + 1 ≤ k`, every parent
  class `ε < p^v`, `α < q`, if the parent weight has
  component `R_v` at *every* `u' < p^(a-v)` (frequency
  lists `F_{v,u'}`), then every child class
  `rowClass87C2 A (v+1) (ε + i*p^v) α`, `i < p`, has
  component `R_{v+1}` at every `u < p^(a-(v+1))`
  (frequency lists `F_{v+1,u}`; paper: Theorem 2 applied
  to the actual child projection family on `F_{v+1,u}`,
  parent sublists `F_{v,u+β*p^(a-v-1)}`).

No nonempty/strict side conditions: empty parent/child
classes are included (see module header).  Conclusion:
component `R_v` for all `v ≤ k`, `ε < p^v`, `α < q`,
`u < p^(a-v)`.  Pure digit induction; no spectral/mask
hypothesis is needed at this layer — those live in the
proofs of `hbase`/`hstep` at a maximal instance. -/
theorem component_Rv_of_base_step91 {p q a b k : ℕ}
    (hp : 0 < p) [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hbase : ∀ α : ℕ, α < q → ∀ u : ℕ, u < p ^ a →
      Paqbr87B3.Rd87 p 0
        (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q)
          (b := b) (D := Paqbr88C1.cycleCol88C1 0 u B))
        (fun t : Fin (q ^ (b - 1)) => (t.val : ℤ))
        ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
        (fun t : Fin (q ^ (b - 1)) =>
          Paqbr87C2.rowWeight87C2 A
            (Paqbr87C2.rowClass87C2 A 0 0 α) t.val))
    (hstep : ∀ v : ℕ, v + 1 ≤ k → ∀ ε : ℕ, ε < p ^ v →
      ∀ α : ℕ, α < q →
      (∀ u' : ℕ, u' < p ^ (a - v) →
        Paqbr87B3.Rd87 p v
          (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q)
            (b := b)
            (D := Paqbr88C1.cycleCol88C1 v u' B))
          (fun t : Fin (q ^ (b - 1)) => (t.val : ℤ))
          ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
          (fun t : Fin (q ^ (b - 1)) =>
            Paqbr87C2.rowWeight87C2 A
              (Paqbr87C2.rowClass87C2 A v ε α) t.val)) →
      ∀ i : ℕ, i < p → ∀ u : ℕ, u < p ^ (a - (v + 1)) →
        Paqbr87B3.Rd87 p (v + 1)
          (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q)
            (b := b)
            (D := Paqbr88C1.cycleCol88C1 (v + 1) u B))
          (fun t : Fin (q ^ (b - 1)) => (t.val : ℤ))
          ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
          (fun t : Fin (q ^ (b - 1)) =>
            Paqbr87C2.rowWeight87C2 A
              (Paqbr87C2.rowClass87C2 A (v + 1)
                (ε + i * p ^ v) α) t.val)) :
    ∀ v : ℕ, v ≤ k → ∀ ε : ℕ, ε < p ^ v →
      ∀ α : ℕ, α < q → ∀ u : ℕ, u < p ^ (a - v) →
      Paqbr87B3.Rd87 p v
        (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q)
          (b := b) (D := Paqbr88C1.cycleCol88C1 v u B))
        (fun t : Fin (q ^ (b - 1)) => (t.val : ℤ))
        ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
        (fun t : Fin (q ^ (b - 1)) =>
          Paqbr87C2.rowWeight87C2 A
            (Paqbr87C2.rowClass87C2 A v ε α) t.val) := by
  intro v
  induction v with
  | zero =>
    intro _ ε hε α hα u hu
    have hε0 : ε = 0 := by simpa using hε
    subst hε0
    exact hbase α hα u (by simpa using hu)
  | succ v ih =>
    intro hvk ε hε α hα u hu
    have hε0 : ε % p ^ v < p ^ v :=
      Nat.mod_lt _ (pow_pos hp v)
    have hdigit : ε / p ^ v < p := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos hp v)]
      calc ε < p ^ (v + 1) := hε
        _ = p * p ^ v := by rw [pow_succ']
    have hdecomp : ε % p ^ v + (ε / p ^ v) * p ^ v = ε := by
      rw [Nat.mul_comm]
      exact Nat.mod_add_div ε (p ^ v)
    have h := hstep v hvk (ε % p ^ v) hε0 α hα
      (fun u' hu' => ih (by omega) (ε % p ^ v) hε0 α hα
        u' hu')
      (ε / p ^ v) hdigit u hu
    rwa [hdecomp] at h

/-! ## Component `R_v` ⇒ total `InLocal` (88C2 extraction) -/

/-- **Total extraction from component `R_v`** (88C2
`inLocal_total_of_component_Rv88` at the actual frequency
list `F_{v,u}`, root `ζ'`): component `R_v` at any single
`u` gives total `InLocal83C1 p v (totalWeight87C2 A
(rowClass87C2 A v ε α))`. -/
theorem inLocal_total_of_component91 {p q a b v ε α u : ℕ}
    (hp : p.Prime) [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hRd : Paqbr87B3.Rd87 p v
      (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q)
        (b := b) (D := Paqbr88C1.cycleCol88C1 v u B))
      (fun t : Fin (q ^ (b - 1)) => (t.val : ℤ))
      ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
      (fun t : Fin (q ^ (b - 1)) =>
        Paqbr87C2.rowWeight87C2 A
          (Paqbr87C2.rowClass87C2 A v ε α) t.val)) :
    Paqbr83C1.InLocal83C1 p v
      (Paqbr87C2.totalWeight87C2 A
        (Paqbr87C2.rowClass87C2 A v ε α)) :=
  Paqbr88C2.inLocal_total_of_component_Rv88 hp
    (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q) (b := b)
      (D := Paqbr88C1.cycleCol88C1 v u B))
    Paqbr88C1.zeta'_ne_zero88C1
    (by rw [starRingEnd_apply]; exact Paqbr88C1.star_zeta'88C1)
    v ε α hRd

/-- **Total extraction from support-form component `R_v`**:
`Paqbr88B2.RdSupp88` at `F_{v,u}`/`ζ'`/`q^(b-1)`/`w_X`
(extended to `ℕ`) converts to `Rd87` by 89E1
`Rd87_of_RdSupp89` (weights nonnegative by 87C2
`rowWeight_nonneg87C2`), then total extraction as above.
This is the alignment lemma if the C1/B lines deliver the
support form instead of the row-graph form. -/
theorem inLocal_total_of_RdSupp91 {p q a b v ε α u : ℕ}
    (hp : p.Prime) [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hRd : Paqbr88B2.RdSupp88 p v
      ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
      (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q)
        (b := b) (D := Paqbr88C1.cycleCol88C1 v u B))
      (q ^ (b - 1))
      (fun t : ℕ => Paqbr87C2.rowWeight87C2 A
        (Paqbr87C2.rowClass87C2 A v ε α) t)) :
    Paqbr83C1.InLocal83C1 p v
      (Paqbr87C2.totalWeight87C2 A
        (Paqbr87C2.rowClass87C2 A v ε α)) := by
  apply inLocal_total_of_component91 hp
  exact Paqbr89E1.Rd87_of_RdSupp89 hp
    Paqbr88C1.zeta'_ne_zero88C1 Paqbr88C1.star_zeta'88C1
    (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q) (b := b)
      (D := Paqbr88C1.cycleCol88C1 v u B))
    (fun t : ℕ => Paqbr87C2.rowWeight87C2 A
      (Paqbr87C2.rowClass87C2 A v ε α) t)
    (fun t => Paqbr87C2.rowWeight_nonneg87C2 A
      (Paqbr87C2.rowClass87C2 A v ε α) t)
    hRd

/-- **Total `R_v` for all `v ≤ k` from component `R_v`**
(component-sum extraction at `u = 0`; no strict-count or
nonempty side condition — empty/contained classes are
included, unlike the `hJ90` route).  Compose with
`component_Rv_of_base_step91` for the full Lemma 4.4
assembly from base+step. -/
theorem inLocal_total_of_component_all91 {p q a b k : ℕ}
    (hp : p.Prime) [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hcomp : ∀ v : ℕ, v ≤ k → ∀ ε : ℕ, ε < p ^ v →
      ∀ α : ℕ, α < q → ∀ u : ℕ, u < p ^ (a - v) →
      Paqbr87B3.Rd87 p v
        (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q)
          (b := b) (D := Paqbr88C1.cycleCol88C1 v u B))
        (fun t : Fin (q ^ (b - 1)) => (t.val : ℤ))
        ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
        (fun t : Fin (q ^ (b - 1)) =>
          Paqbr87C2.rowWeight87C2 A
            (Paqbr87C2.rowClass87C2 A v ε α) t.val)) :
    ∀ v : ℕ, v ≤ k → ∀ ε : ℕ, ε < p ^ v →
      ∀ α : ℕ, α < q →
      Paqbr83C1.InLocal83C1 p v
        (Paqbr87C2.totalWeight87C2 A
          (Paqbr87C2.rowClass87C2 A v ε α)) :=
  fun v hvk ε hε α hα =>
    inLocal_total_of_component91 hp
      (hcomp v hvk ε hε α hα 0 (pow_pos hp.pos _))

/-- **Strict-count total form from base+step** (the exact
90E1/`hweight88` consumption shape: `1 ≤ v ≤ k`, strict
`qCnt`): full Lemma 4.4 assembly
`component_Rv_of_base_step91` + extraction.  The strict
hypotheses are not used — faithful component induction
covers empty/contained classes too.  At a maximal
instance with pinned `k`, proving the two literal inputs
below (base `R_0`, Theorem 2 step) therefore proves the
`hRv91` instance consumed by the tops. -/
theorem hRv_strict91_of_base_step {p q a b k : ℕ}
    (hp : p.Prime) [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hbase : ∀ α : ℕ, α < q → ∀ u : ℕ, u < p ^ a →
      Paqbr87B3.Rd87 p 0
        (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q)
          (b := b) (D := Paqbr88C1.cycleCol88C1 0 u B))
        (fun t : Fin (q ^ (b - 1)) => (t.val : ℤ))
        ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
        (fun t : Fin (q ^ (b - 1)) =>
          Paqbr87C2.rowWeight87C2 A
            (Paqbr87C2.rowClass87C2 A 0 0 α) t.val))
    (hstep : ∀ v : ℕ, v + 1 ≤ k → ∀ ε : ℕ, ε < p ^ v →
      ∀ α : ℕ, α < q →
      (∀ u' : ℕ, u' < p ^ (a - v) →
        Paqbr87B3.Rd87 p v
          (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q)
            (b := b)
            (D := Paqbr88C1.cycleCol88C1 v u' B))
          (fun t : Fin (q ^ (b - 1)) => (t.val : ℤ))
          ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
          (fun t : Fin (q ^ (b - 1)) =>
            Paqbr87C2.rowWeight87C2 A
              (Paqbr87C2.rowClass87C2 A v ε α) t.val)) →
      ∀ i : ℕ, i < p → ∀ u : ℕ, u < p ^ (a - (v + 1)) →
        Paqbr87B3.Rd87 p (v + 1)
          (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q)
            (b := b)
            (D := Paqbr88C1.cycleCol88C1 (v + 1) u B))
          (fun t : Fin (q ^ (b - 1)) => (t.val : ℤ))
          ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
          (fun t : Fin (q ^ (b - 1)) =>
            Paqbr87C2.rowWeight87C2 A
              (Paqbr87C2.rowClass87C2 A (v + 1)
                (ε + i * p ^ v) α) t.val)) :
    ∀ v : ℕ, 1 ≤ v → v ≤ k → ∀ ε : ℕ, ε < p ^ v →
      ∀ α : ℕ, α < q →
      0 < Paqbr87C3.qCnt87 (Paqbr87C3.pClass87 A v ε) α →
      Paqbr87C3.qCnt87 (Paqbr87C3.pClass87 A v ε) α
        < (Paqbr87C3.pClass87 A v ε).card →
      Paqbr83C1.InLocal83C1 p v
        (Paqbr87C2.totalWeight87C2 A
          (Paqbr87C2.rowClass87C2 A v ε α)) :=
  fun v _ hvk ε hε α hα _ _ =>
    inLocal_total_of_component_all91 hp
      (component_Rv_of_base_step91 hp.pos hbase hstep)
      v hvk ε hε α hα

/-! ## (2) Conditional tops modulo the literal total
input `hRv91` (90E1 assembly, `hJ90` replaced) -/

/- The single remaining input, stated literally (no supply
`Prop` definition): total `R_v` in strict-count form at
`1 ≤ v ≤ k`, quantified over the maximal-counterexample
antecedent and the pinned `k` (`1 ≤ k < a`,
`mask87 A j 0 = 0` for `1 ≤ j ≤ k`,
`mask87 A (k + 1) 0 ≠ 0`) — exactly the
`Paqbr90E1.hRv90_strict90` conclusion shape.  By
`hRv_strict91_of_base_step` it follows at each instance
from the Lemma 4.4 base `R_0` + Theorem 2 step inputs;
those are the batch91 A/B/C-line deliverables, not proved
here. -/
variable
  (hRv91 : ∀ p q a b : ℕ, p.Prime → q.Prime → p < q →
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
      ∀ k : ℕ, 1 ≤ k → k < a →
        (∀ j : ℕ, 1 ≤ j → j ≤ k →
          Paqbr87A2.mask87 A j 0 = 0) →
        Paqbr87A2.mask87 A (k + 1) 0 ≠ 0 →
        ∀ v : ℕ, 1 ≤ v → v ≤ k → ∀ ε : ℕ, ε < p ^ v →
          ∀ α : ℕ, α < q →
          0 < Paqbr87C3.qCnt87
              (Paqbr87C3.pClass87 A v ε) α →
          Paqbr87C3.qCnt87 (Paqbr87C3.pClass87 A v ε) α
            < (Paqbr87C3.pClass87 A v ε).card →
          Paqbr83C1.InLocal83C1 p v
            (Paqbr87C2.totalWeight87C2 A
              (Paqbr87C2.rowClass87C2 A v ε α)))

include hRv91 in
/-- **Maximal counterexample elimination modulo `hRv91`**:
90E1 `false_of_thm109_data90` with the interior input
supplied directly by `hRv91` at the pinned `k` (87A2
`exists_m_k_K87`); Theorem 10.9/Malikiosis data are
unconditional (90E1 `hThm109_88_90`/`hMalikiosis88_90`,
A-line unchanged), weight body 88C2 `hweight88`, finish
88C3 `false_of_mask_data88`.  No `hBzero`/`hmaskQ`
discharge is needed at this layer — they belong to the
proof of `hRv91` via base+step. -/
theorem false_of_thm109_data91 {p q a b : ℕ}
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
    Paqbr90E1.hThm109_88_90 p q a b hp hq hpq_lt ha hb A B
      hspec hA hnotile hmax hsmaller
  have hres := Paqbr90E1.hMalikiosis88_90 p q a b hp hq
    hpq_lt ha hb A B hspec hA hnotile hmax hsmaller
  obtain ⟨m, k, K, -, hK, hk1, hkK, hKa, -, hcomp, hkzero,
    hk1ne, -, hAKne, hAKq⟩ :=
    Paqbr87A2.exists_m_k_K87 hp hq (ne_of_lt hpq_lt) ha hb
      hBq hBqb hAp hres
  have hka : k < a := by omega
  have hRv := hRv91 p q a b hp hq hpq_lt ha hb A B hspec hA
    hnotile hmax hsmaller k hk1 hka hkzero hk1ne
  refine Paqbr88C3.false_of_mask_data88 hp hq hpq_lt hb
    hspec hA hK hk1 hkK hKa hcomp hkzero hk1ne hAKne hAKq
    hAq habs ?_
  exact Paqbr88C2.hweight88 hp hq hb hA hka.le
    (fun j hj hjk =>
      Paqbr88C3.maskP87_iff_mask87_88.mpr (hkzero j hj hjk))
    (Paqbr88C3.maskQ_iff_mask87_88.mpr hAq)
    (fun v hv1 hvk ε hε α hα hpos hlt =>
      hRv v hv1 hvk ε hε α hα hpos hlt)

include hRv91 in
/-- **Ordered two-primary endpoint modulo `hRv91`**
(`p < q`): 90E1 `tiles_both_ordered90` route with
`false_of_thm109_data91`. -/
theorem tiles_both_ordered91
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
      exact false_of_thm109_data91 hRv91 hp hq hpq ha' hb'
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
    exact false_of_thm109_data91 hRv91 hp hq hpq ha' hb'
      hspec' hA' hnotile' hmax' hmin'

include hRv91 in
/-- **Two-primary endpoint modulo `hRv91` only**
(distinct primes, either may be `2`, either axis order,
both shores tile; unordered case by 87A3 axis swap).
**Not** unconditional: sole remaining input `hRv91`. -/
theorem hTwoPrimary'_conditional91
    (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 0 < a) (hb : 0 < b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    (A B : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (hA : A.Nonempty) (hspec : Paqbr83C3.SpectralPair2 A B) :
    (∃ D, Paqbr82D2.TilesWith A D)
      ∧ ∃ D, Paqbr82D2.TilesWith B D :=
  Paqbr87A3.hTwoPrimary'_of_ordered87A3
    (fun p q a b hp hq hpq ha hb _ _ A B hA hspec =>
      tiles_both_ordered91 hRv91 p q a b hp hq hpq ha hb
        A B hA hspec)
    p q a b hp hq hpq ha hb A B hA hspec

include hRv91 in
/-- **Literal cyclic PAQBR iff, ordered `p < q < r`**
(`p = 2` allowed), modulo `hRv91` only (86E1 fed the
conditional endpoint).  **Not** unconditional. -/
theorem paqbr_cyclic_iff_conditional91 {p q r a b : ℕ}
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
      hTwoPrimary'_conditional91 hRv91 p q a b hp hq
        (ne_of_lt hpq_lt) ha hb A B hA hspec)

include hRv91 in
/-- **Literal cyclic PAQBR iff, arbitrary odd terminal**
(86E1 unordered-terminal shape), modulo `hRv91` only.
**Not** unconditional. -/
theorem paqbr_cyclic_iff_conditional91_terminal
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
      hTwoPrimary'_conditional91 hRv91 q r b c hq hr hqr
        hb hc A B hA hspec)

/-! ## Regression (`p = 2` genuinely called) -/

include hRv91 in
/-- Regression, arbitrary exponents `a, b ≥ 1`:
(1) 90E1 `hMate90` genuinely called at `p = 2, q = 3`
(unconditional); (2) 90E1 `hPure90` genuinely called at
`p = 2, q = 3` (unconditional); (3) ordered conditional
literal PAQBR iff at `(2, 3, 5)` modulo `hRv91`;
(4) terminal conditional iff at `s = 3, q = 5, r = 2`
modulo `hRv91`. -/
theorem regression91 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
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
    exact Paqbr90E1.hMate90 2 3 a b (by norm_num)
      (by norm_num) (by norm_num) ha hb A B hspec hA
      hnotile hmax hsmaller
  · intro A B hspec hA hnotile hmax hsmaller
    exact Paqbr90E1.hPure90 2 3 a b (by norm_num)
      (by norm_num) (by norm_num) ha hb A B hspec hA
      hnotile hmax hsmaller
  · exact paqbr_cyclic_iff_conditional91 hRv91
      (p := 2) (q := 3) (r := 5) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ha hb
  · exact paqbr_cyclic_iff_conditional91_terminal hRv91
      (s := 3) (q := 5) (r := 2) (b := a) (c := b)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ⟨1, rfl⟩
      ha hb

#check @component_Rv_of_base_step91
#check @inLocal_total_of_component91
#check @inLocal_total_of_RdSupp91
#check @inLocal_total_of_component_all91
#check @hRv_strict91_of_base_step
#check @false_of_thm109_data91
#check @tiles_both_ordered91
#check @hTwoPrimary'_conditional91
#check @paqbr_cyclic_iff_conditional91
#check @paqbr_cyclic_iff_conditional91_terminal
#check @regression91

#print axioms component_Rv_of_base_step91
#print axioms inLocal_total_of_component91
#print axioms inLocal_total_of_RdSupp91
#print axioms inLocal_total_of_component_all91
#print axioms hRv_strict91_of_base_step
#print axioms false_of_thm109_data91
#print axioms tiles_both_ordered91
#print axioms hTwoPrimary'_conditional91
#print axioms paqbr_cyclic_iff_conditional91
#print axioms paqbr_cyclic_iff_conditional91_terminal
#print axioms regression91

/-!
## Residual restated (end of module)

Proved here: Lemma 4.4 component induction assembly from
literal base `R_0` + Theorem 2 step inputs (all `u`, all
row classes including empty, no strict side condition),
total extraction (row-graph and support forms), strict
total form, and conditional tops modulo exactly `hRv91`
(A-line/pinned-`k`/actual-mask assembly reused from 90E1
unchanged).  Not proved here: the base/step inputs
themselves (Lemma 2.4 base, Theorem 2 step on the actual
projection family — batch91 A/B/C lines), hence `hRv91`
itself.  PAQBR is not claimed unconditional.
-/

end Paqbr91C3
