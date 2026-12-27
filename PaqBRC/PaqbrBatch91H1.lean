module

public import Mathlib
public import PaqBRC.PaqbrBatch91F4
public import PaqBRC.PaqbrBatch91G1
public import PaqBRC.PaqbrBatch91G2

@[expose] public section

/-!
# Batch91 H1: unconditional final assembly of PAQBR
# (`p^a q^b r`, three distinct primes, either `2`-position)

This module only wires already-proved pieces together; it
introduces no new supply `Prop` and no residual hypothesis.
The full chain, following Song–Wang arXiv:2611.38476v1:

* **Lemma 2.5** (§2.4): 91A1/91A2 (fixed-row saturation
  arithmetic) and 91F1 `lemma25_fixed_row91F1` /
  `hR1_91F1` (the `e = 0` base).
* **Theorem 2** (§3.3), four branches: 91B1 (Lemma 3.1
  skeleton / zero-child reduction shape), 91B2
  `theorem2_mask_zero91` (Case 1, common mask zero),
  91B3 `theorem2_mask_nonzero91` (Case 2, full frequency,
  consuming Lemma 2.5 per disconnected child via 91F3
  `h25_of_sat91`), 91C2 (the literal `hZero` branch shape),
  91F2 `reduce91` (common-coset reduction), 91F3
  `mask_dichotomy_refined91`, 91G1 `hZero91G1` (Lemma 3.1
  extension `h31_91`, discharging the zero-child branch
  unconditionally), and 91G2 `theorem2_91G2` (strong
  induction on the `q`-exponent assembling all branches,
  relative to `hZero` only).  Feeding 91G1 into 91G2 gives
  `theorem2_91H1` and the literal family form
  `hThm2_91H1` below, with **no residual hypothesis**.
  The batch90 hypothesis `hJ90` (common saturated frequency
  forcing equal child totals) is abandoned: 91E1 gives a
  concrete countercontrol showing it is false as a generic
  supplier and stronger than the published Theorem 2, which
  explicitly permits zero children; no `hJ90`-shaped premise
  survives anywhere in this chain.
* **Lemma 4.4** (§4.4): 91C1 (single Lemma 4.4 step and
  base), 91C3 (conditional tops relative to `hRv91`), and
  91F4 (`step_single91F4`, the nested complete-`q`-cycle
  column-chain induction giving `hRv91_of_hThm2`, and the
  conditional tops relative to `hThm2` only).  91F4's
  `hThm2` variable carries the primality hypotheses
  `p.Prime → q.Prime → p ≠ q` (H1 correction, matching the
  proved Theorem 2 shape), and its type is verbatim the
  conclusion type of 91G2 `hThm2_91G2` / `hThm2_91H1`
  below — checked textually, no conversion needed.
* **Tops**: feeding `hThm2_91H1` into 91F4 gives
  `hRv91H1`, the two-primary endpoint `hTwoPrimary91H1`
  (distinct primes, either may be `2`, either axis order,
  both sides tile), the literal cyclic PAQBR iff
  `paqbr_cyclic_iff91H1` (ordered `p < q < r`, `p = 2`
  allowed), and `paqbr_cyclic_iff91H1_terminal` (arbitrary
  odd terminal prime).  All unconditional: no residual
  supply, no `sorry`/`admit`/custom axioms.
-/

namespace Paqbr91H1

open Finset

attribute [local instance] Classical.propDecidable

/-! ## Theorem 2, unconditional (91G2 fed 91G1 `hZero`) -/

/-- **Song–Wang Theorem 2, unconditional**: 91G2
`theorem2_91G2` with its sole residual `hZero` discharged
by 91G1 `hZero91G1` at the same `ω`.  Signature verbatim
the 91G2 conclusion; no residual hypothesis. -/
theorem theorem2_91H1.{u} {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) {ω : ℂ}
    (hω : IsPrimitiveRoot ω p)
    (hωstar : starRingEnd ℂ ω = ω⁻¹) :
    ∀ (e : ℕ) (ζ : ℂ), IsPrimitiveRoot ζ (q ^ e) →
      ∀ {I : Type u} [Fintype I] [DecidableEq I]
      (part : I → Fin p) (z : I → ℤ)
      (w : Fin p → ℕ → ℚ) (β0 : Fin p) (d : ℕ),
      (∀ i x, 0 ≤ w i x) →
      (∀ i, Paqbr87B3.IsProj87
        (Paqbr87B2.proj87B2 ζ z (q ^ e) (w i))) →
      (∀ i j : Fin p, i ≠ j →
        Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω i part)
            (Paqbr87B2.proj87B2 ζ z (q ^ e) (w i))
          * Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω j part)
              (Paqbr87B2.proj87B2 ζ z (q ^ e) (w j)) = 0) →
      (∀ β : Fin p, Paqbr87B3.IsProj87
        (Paqbr87B3.block87 part β
          (∑ i, Paqbr87B2.proj87B2 ζ z (q ^ e) (w i)))) →
      (∃ ξ, part ξ = β0) →
      Paqbr88B2.RdSupp88 p d ζ
        (fun ξ : {ξ : I // part ξ = β0} => z ξ.1)
        (q ^ e) (∑ i, w i) →
      ∀ i, Paqbr88B2.RdSupp88 p (d + 1) ζ z (q ^ e) (w i) :=
  Paqbr91G2.theorem2_91G2 hp hq hpq hω hωstar
    (Paqbr91G1.hZero91G1 hp hq hpq hω hωstar)

/-- **91F4 `hThm2` family statement, unconditional**: 91G2
`hThm2_91G2` with `hZero` discharged pointwise by 91G1
`hZero91G1`.  The type is verbatim the (primality-corrected)
91F4 `hThm2` variable, so it feeds the 91F4 tops directly
with no conversion. -/
theorem hThm2_91H1 :
    ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
    ∀ a b v : ℕ, ∀ [NeZero (p ^ a)] [NeZero (q ^ b)],
    ∀ {I : Type} [Fintype I] [DecidableEq I]
      (part : I → Fin p) (z : I → ℤ) (w : Fin p → ℕ → ℚ),
      IsPrimitiveRoot
          ((ZMod.stdAddChar (1 : ZMod (p ^ a))) ^ p ^ (a - 1)) p
        → starRingEnd ℂ
            ((ZMod.stdAddChar (1 : ZMod (p ^ a))) ^ p ^ (a - 1))
          = ((ZMod.stdAddChar (1 : ZMod (p ^ a)))
              ^ p ^ (a - 1))⁻¹
        → IsPrimitiveRoot
            ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
            (q ^ (b - 1))
        → (∀ i t, 0 ≤ w i t)
        → (∀ i : Fin p, Paqbr87B3.IsProj87
            (Paqbr87B2.proj87B2
              ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q) z
              (q ^ (b - 1)) (w i)))
        → (∀ i j : Fin p, i ≠ j →
            Paqbr87B3.conjPhase87
                (Paqbr87B3.omegaPhase87
                  ((ZMod.stdAddChar (1 : ZMod (p ^ a)))
                    ^ p ^ (a - 1)) i part)
                (Paqbr87B2.proj87B2
                  ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q) z
                  (q ^ (b - 1)) (w i))
              * Paqbr87B3.conjPhase87
                  (Paqbr87B3.omegaPhase87
                    ((ZMod.stdAddChar (1 : ZMod (p ^ a)))
                      ^ p ^ (a - 1)) j part)
                  (Paqbr87B2.proj87B2
                    ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q) z
                    (q ^ (b - 1)) (w j)) = 0)
        → (∀ β : Fin p, Paqbr87B3.IsProj87
            (Paqbr87B3.block87 part β
              (∑ i : Fin p, Paqbr87B2.proj87B2
                ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q) z
                (q ^ (b - 1)) (w i))))
        → ∀ β₀ : Fin p, (∃ ξ : I, part ξ = β₀)
          → Paqbr88B2.RdSupp88 p v
              ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
              (fun ξ : {ξ : I // part ξ = β₀} => z ξ.1)
              (q ^ (b - 1)) (fun t : ℕ => ∑ i : Fin p, w i t)
          → ∀ i : Fin p, Paqbr88B2.RdSupp88 p (v + 1)
              ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q) z
              (q ^ (b - 1)) (w i) :=
  Paqbr91G2.hThm2_91G2
    (fun p q hp hq hpq ω hω hωstar =>
      Paqbr91G1.hZero91G1 (p := p) (q := q) (ω := ω)
        hp hq hpq hω hωstar)

/-! ## `hRv91` and the tops, unconditional (91F4 fed
`hThm2_91H1`) -/

/-- **`hRv91` (91C3 statement verbatim), unconditional**:
91F4 `hRv91_of_hThm2` fed `hThm2_91H1`. -/
theorem hRv91H1 :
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
              (Paqbr87C2.rowClass87C2 A v ε α)) :=
  Paqbr91F4.hRv91_of_hThm2 hThm2_91H1

/-- Alias of `hRv91H1` under the `theorem2_91H1`-style name. -/
theorem hRv91_91H1 :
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
              (Paqbr87C2.rowClass87C2 A v ε α)) :=
  hRv91H1

/-- **Two-primary endpoint, unconditional** (distinct
primes, either may be `2`, either axis order; both sides
tile): 91F4 `hTwoPrimary_of_hThm2` fed `hThm2_91H1`.
Signature verbatim 91F4's, minus the `hThm2` parameter. -/
theorem hTwoPrimary91H1
    (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 0 < a) (hb : 0 < b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    (A B : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (hA : A.Nonempty) (hspec : Paqbr83C3.SpectralPair2 A B) :
    (∃ D, Paqbr82D2.TilesWith A D)
      ∧ ∃ D, Paqbr82D2.TilesWith B D :=
  Paqbr91F4.hTwoPrimary_of_hThm2 hThm2_91H1
    p q a b hp hq hpq ha hb A B hA hspec

/-- **Literal cyclic PAQBR iff, ordered `p < q < r`**
(`p = 2` allowed), **unconditional**: 91F4
`paqbr_cyclic_iff_of_hThm2` fed `hThm2_91H1`.  Signature
verbatim 91F4's, minus the `hThm2` parameter. -/
theorem paqbr_cyclic_iff91H1 {p q r a b : ℕ}
    [NeZero (p ^ a)] [NeZero (q ^ b)] [NeZero r]
    [NeZero (p ^ a * q ^ b * r)]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq_lt : p < q) (hqr_lt : q < r) (ha : 1 ≤ a)
    (hb : 1 ≤ b) :
    ∀ X : Finset (ZMod (p ^ a * q ^ b * r)), X.Nonempty →
      ((∃ Y, Y.Nonempty ∧ Paqbr83C3.CyclicSpectralPair X Y)
        ↔ ∃ D, Paqbr82D2.TilesWith X D) :=
  Paqbr91F4.paqbr_cyclic_iff_of_hThm2 hThm2_91H1
    hp hq hr hpq_lt hqr_lt ha hb

/-- **Literal cyclic PAQBR iff, arbitrary odd terminal**,
**unconditional**: 91F4
`paqbr_cyclic_iff_of_hThm2_terminal` fed `hThm2_91H1`.
Signature verbatim 91F4's, minus the `hThm2` parameter. -/
theorem paqbr_cyclic_iff91H1_terminal
    {s q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)] [NeZero s]
    [NeZero (q ^ b * r ^ c * s)]
    (hs : s.Prime) (hq : q.Prime) (hr : r.Prime)
    (hsq : s ≠ q) (hsr : s ≠ r) (hqr : q ≠ r)
    (hsodd : Odd s) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    ∀ X : Finset (ZMod (q ^ b * r ^ c * s)), X.Nonempty →
      ((∃ Y, Y.Nonempty ∧ Paqbr83C3.CyclicSpectralPair X Y)
        ↔ ∃ D, Paqbr82D2.TilesWith X D) :=
  Paqbr91F4.paqbr_cyclic_iff_of_hThm2_terminal hThm2_91H1
    hs hq hr hsq hsr hqr hsodd hb hc

/-! ## Regression (truly called, unconditional; after
91F4 `regression91F4`) -/

/-- Regression, arbitrary exponents `a, b ≥ 1`,
unconditional: (1) two-primary endpoint at `p = 2, q = 3`;
(2) ordered literal PAQBR iff at `(2, 3, 5)`;
(3) terminal iff at `s = 3, q = 5, r = 2`. -/
theorem regression91H1 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (∀ A B : Finset (ZMod (2 ^ a) × ZMod (3 ^ b)),
      A.Nonempty → Paqbr83C3.SpectralPair2 A B →
      (∃ D, Paqbr82D2.TilesWith A D)
        ∧ ∃ D, Paqbr82D2.TilesWith B D)
    ∧ (∀ X : Finset (ZMod (2 ^ a * 3 ^ b * 5)), X.Nonempty →
        ((∃ Y, Y.Nonempty
            ∧ Paqbr83C3.CyclicSpectralPair X Y)
          ↔ ∃ D, Paqbr82D2.TilesWith X D))
    ∧ (∀ X : Finset (ZMod (5 ^ a * 2 ^ b * 3)), X.Nonempty →
        ((∃ Y, Y.Nonempty
            ∧ Paqbr83C3.CyclicSpectralPair X Y)
          ↔ ∃ D, Paqbr82D2.TilesWith X D)) := by
  have : NeZero (2 ^ a) := ⟨pow_ne_zero a (by norm_num)⟩
  have : NeZero (3 ^ b) := ⟨pow_ne_zero b (by norm_num)⟩
  have : NeZero (5 ^ a) := ⟨pow_ne_zero a (by norm_num)⟩
  have : NeZero (2 ^ b) := ⟨pow_ne_zero b (by norm_num)⟩
  have : NeZero (5 : ℕ) := ⟨by norm_num⟩
  have : NeZero (3 : ℕ) := ⟨by norm_num⟩
  have : NeZero (2 ^ a * 3 ^ b * 5) := ⟨by positivity⟩
  have : NeZero (5 ^ a * 2 ^ b * 3) := ⟨by positivity⟩
  refine ⟨?_, ?_, ?_⟩
  · intro A B hA hspec
    exact hTwoPrimary91H1 2 3 a b (by norm_num)
      (by norm_num) (by norm_num) ha hb A B hA hspec
  · exact paqbr_cyclic_iff91H1
      (p := 2) (q := 3) (r := 5) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ha hb
  · exact paqbr_cyclic_iff91H1_terminal
      (s := 3) (q := 5) (r := 2) (b := a) (c := b)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ⟨1, rfl⟩
      ha hb

#check @theorem2_91H1
#check @hThm2_91H1
#check @hRv91H1
#check @hRv91_91H1
#check @hTwoPrimary91H1
#check @paqbr_cyclic_iff91H1
#check @paqbr_cyclic_iff91H1_terminal
#check @regression91H1

#print axioms theorem2_91H1
#print axioms hThm2_91H1
#print axioms hRv91H1
#print axioms hRv91_91H1
#print axioms hTwoPrimary91H1
#print axioms paqbr_cyclic_iff91H1
#print axioms paqbr_cyclic_iff91H1_terminal
#print axioms regression91H1

/-!
## Residual restated (end of module)

None.  Theorem 2 (`theorem2_91H1`, `hThm2_91H1`), `hRv91`
(`hRv91H1`), the two-primary endpoint
(`hTwoPrimary91H1`), and both literal cyclic PAQBR iffs
(`paqbr_cyclic_iff91H1`, `paqbr_cyclic_iff91H1_terminal`)
are unconditional: every hypothesis of every consumed
piece is discharged inside the batch91 chain
(Lemma 2.5 A1/A2/F1 → Theorem 2 B1/B2/B3/C2/F2/F3/G1/G2 →
Lemma 4.4 C1/C3/F4 → tops), and the abandoned batch90
hypothesis `hJ90` (91E1 countercontrol) appears nowhere.
-/

end Paqbr91H1
