module

public import Mathlib
public import PaqBRC.PaqbrBatch85C1
public import PaqBRC.PaqbrBatch85D3
public import PaqBRC.PaqbrBatch85E1

@[expose] public section

/-!
# Batch86 A: order-free `hChartsOrTile` and the literal PAQBR wrapper
# with only the two true two-primary endpoints remaining

Paper: `coordination/papers/paqbr/PAQBR-main.md` §0 (statement:
`s` an odd prime, `q, r` distinct other primes, `b, c ≥ 1`, no
ordering between `s` and the horizontal primes; in particular for
ordered `p < q < r` the terminal prime `r` is the **largest**),
§3 (P3), §4 (P5), §5 (P4), §6 (assembly).  Dispatch Batch86 §A.

## (1) Order-free chart theorem

Batch85 B2's `hChartsOrTile85B2` carries hypotheses
`_hqr_lt : q < r` and `_hsr_lt : s < r` (and `_hb`, `_hc`) that its
proof body never uses — verified by reading the actual proof: it
is `Paqbr84A2.hChartsOrTile_of_dvd_branches84A2` applied to the P5
branch (physical shores, `Paqbr85B2.charts_spectralPair2_85B2`,
whose own signature has no ordering hypothesis), the P3 input and
the two-primary endpoint.  Batch85 E1's `hChartsOrTile_85E1`
inherited both inequalities, so it cannot be fed the ordered
PAQBR call where the terminal prime is largest (`s < r` is false
there).

`hChartsOrTile86A` below is the same literal conclusion with
**no ordering hypothesis at all**: distinct primes, `s` odd,
`1 ≤ b`, `1 ≤ c` retained.  Its proof replays B2's actual block
argument verbatim (physical-shore conversion, row/column
orthogonality, `charts_spectralPair2_85B2` chart pairs, chart
identification), with the determinant input supplied by E1's
unconditional `hDet85E1` and the P3 input by E1's unconditional
`hP3_85E1` (84A1).  The only remaining explicit input is the true
two-primary endpoint `hTwoPrimaryCM`, verbatim 84A2 shape.  No
false `s < r` is instantiated anywhere.

## (2) Literal cyclic iff, endpoint-only

`paqbr_cyclic_iff_of_endpoints86A` combines, in the exact shapes
consumed by Batch85 D3's `paqbr_cyclic_iff_conditional85D3`:

* `hP4` ← E1 `hP4_85E1` (unconditional);
* `hChartsOrTile` ← `hChartsOrTile86A` above, its
  `hTwoPrimaryCM` input built by D3
  `twoPrimaryCM_of_endpoints85D3` from the two endpoints;
* `hR1` ← C1 `hR1_top85C1` (unconditional);
* D3 itself (which discharges `hTileCM` from `hMixed` via 84C3).

The result is the literal cyclic iff on `ZMod (q ^ b * r ^ c * s)`
for an arbitrary odd terminal prime `s` distinct from the
horizontal primes `q, r` (paper §0, no ordering), `1 ≤ b`,
`1 ≤ c`, with **only** the two true two-primary endpoints as
explicit `Prop` parameters: `hTwoPrimary` (Song–Wang
spectral⇒tile, both shores) and `hMixed` (mixed T2,
Coven–Meyerowitz necessity), each verbatim in its D3 shape.
`paqbr_cyclic_iff_ordered86A` is the ordered corollary
`p < q < r`, `1 ≤ a`, `1 ≤ b` (terminal `r` largest, `p = 2`
allowed) on `ZMod (p ^ a * q ^ b * r)`, same two endpoints.

**Conditional**: PAQBR is not closed until `hTwoPrimary` and
`hMixed` are proved; nothing here is labelled unconditional and
no new supply `Prop` packages either endpoint.
-/

namespace Paqbr86A

open Finset

/-! ## (1) Order-free `hChartsOrTile` -/

/-- **Order-free literal `hChartsOrTile`** (paper §3+§4+§6):
Batch85 B2/E1's conclusion verbatim, with the unused ordering
hypotheses `q < r`, `s < r` removed.  Distinct primes, `s` odd,
`1 ≤ b`, `1 ≤ c` retained; the P5 branch is B2's actual block
proof (`charts_spectralPair2_85B2` on the physical shores) with
E1's unconditional determinant input `hDet85E1`, the P3 branch is
E1's unconditional `hP3_85E1`, assembled by 84A2.  Sole explicit
input: the true two-primary endpoint `hTwoPrimaryCM`.  In
particular this applies with `s` the **largest** prime, as the
ordered PAQBR top requires. -/
theorem hChartsOrTile86A {s q r b c : ℕ}
    (hs : s.Prime) (hq : q.Prime) (hr : r.Prime)
    (hsq : s ≠ q) (hsr : s ≠ r) (hqr : q ≠ r) (hsodd : Odd s)
    (hb : 1 ≤ b) (hc : 1 ≤ c)
    [NeZero s] [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hTwoPrimaryCM :
      ∀ A B : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
        Paqbr83C3.SpectralPair2 A B →
        ∃ (D : Finset (ZMod (q ^ b) × ZMod (r ^ c))) (I J : Finset ℕ),
          Paqbr82D2.TilesWith B D ∧ Paqbr83C3.CMProfile2 B I J
            ∧ Paqbr83C3.ExactPureProfile2 B I J) :
    ∀ X Y : Finset (ZMod s × (ZMod (q ^ b) × ZMod (r ^ c))),
      Paqbr83C3.SpectralPair3 X Y → X.Nonempty →
      (∀ l j : ZMod s, Paqbr83C3.SpectralPair2
          (Paqbr83C3.chartOf X l) (Paqbr83C3.chartOf Y j))
        ∨ ∃ D, Paqbr82D2.TilesWith X D := by
  refine Paqbr84A2.hChartsOrTile_of_dvd_branches84A2 ?_
    (Paqbr85E1.hP3_85E1 hs hq hr hsq hsr hqr hsodd hb hc)
    hTwoPrimaryCM
  intro X Y hspec hXne hdvd
  have hYne : Y.Nonempty := by
    rcases Y.eq_empty_or_nonempty with h | h
    · obtain ⟨x, hx⟩ := hXne
      have h0 : X.card = 0 := by rw [hspec.1, h]; simp
      rw [Finset.card_eq_zero] at h0
      rw [h0] at hx
      simp at hx
    · exact h
  have hrow' := Paqbr85B2.hrow_of_spectralPair3_85B2 hspec
  have hcol' := Paqbr85B2.hcol_of_spectralPair3_85B2 hspec
  have hcard' : (Paqbr85B2.shoreFin85B2 X).card
      = (Paqbr85B2.shoreFin85B2 Y).card := by
    rw [Paqbr85B2.card_shoreFin85B2, Paqbr85B2.card_shoreFin85B2]
    exact hspec.1
  have hsn' : s ∣ (Paqbr85B2.shoreFin85B2 Y).card := by
    rw [Paqbr85B2.card_shoreFin85B2, ← hspec.1]
    exact hdvd
  obtain ⟨mm, -, -, -, -, hcharts, -, -⟩ :=
    Paqbr85B2.charts_spectralPair2_85B2 hs hq hr hsq hsr hqr hsodd
      (Paqbr85B2.bounds_shoreFin85B2 X)
      (Paqbr85B2.bounds_shoreFin85B2 Y)
      (Paqbr85B2.nonempty_shoreFin85B2 hXne)
      (Paqbr85B2.nonempty_shoreFin85B2 hYne)
      hcard' hrow' hcol' hsn'
      (Paqbr85E1.hDet85E1 hs hq hr hsq hsr hqr
        (Paqbr85B2.shoreFin85B2 X) (Paqbr85B2.shoreFin85B2 Y)
        (Paqbr85B2.bounds_shoreFin85B2 X)
        (Paqbr85B2.bounds_shoreFin85B2 Y)
        (Paqbr85B2.nonempty_shoreFin85B2 hXne)
        (Paqbr85B2.nonempty_shoreFin85B2 hYne)
        hcard' hrow' hcol' hsn')
  intro l j
  obtain ⟨i, hi⟩ : ∃ i : Fin s, (i.val : ZMod s) = l :=
    ⟨⟨l.val, ZMod.val_lt l⟩, ZMod.natCast_zmod_val l⟩
  obtain ⟨i', hi'⟩ : ∃ i' : Fin s, (i'.val : ZMod s) = j :=
    ⟨⟨j.val, ZMod.val_lt j⟩, ZMod.natCast_zmod_val j⟩
  rw [← hi, ← hi', ← Paqbr85B2.chartH_shoreFin85B2 X i,
    ← Paqbr85B2.chartH_shoreFin85B2 Y i']
  exact hcharts i i'

/-! ## (2) Literal cyclic iff with only the two endpoints -/

/-- **Literal PAQBR cyclic iff, arbitrary odd terminal prime**
(paper §0): `s` odd prime distinct from the horizontal primes
`q, r`, `1 ≤ b`, `1 ≤ c`, no ordering between `s` and `q, r`.
Assembled from D3 `paqbr_cyclic_iff_conditional85D3` with
`hP4` ← E1 `hP4_85E1` (unconditional), `hChartsOrTile` ←
`hChartsOrTile86A` (its endpoint built by D3
`twoPrimaryCM_of_endpoints85D3`), `hR1` ← C1 `hR1_top85C1`
(unconditional).  The **only** remaining explicit `Prop`
parameters are the two true two-primary endpoints, verbatim in
their D3 shapes: `hTwoPrimary` (Song–Wang spectral⇒tile, both
shores) and `hMixed` (mixed T2).  **Conditional** on those two;
PAQBR is not closed here. -/
theorem paqbr_cyclic_iff_of_endpoints86A {s q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)] [NeZero s]
    [NeZero (q ^ b * r ^ c * s)]
    (hs : s.Prime) (hq : q.Prime) (hr : r.Prime)
    (hsq : s ≠ q) (hsr : s ≠ r) (hqr : q ≠ r) (hsodd : Odd s)
    (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hTwoPrimary :
      ∀ A B : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
        Paqbr83C3.SpectralPair2 A B →
        (∃ D, Paqbr82D2.TilesWith A D) ∧
          ∃ D, Paqbr82D2.TilesWith B D)
    (hMixed : ∀ A D : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      Paqbr82D2.TilesWith A D →
      ∀ ξ : ZMod (q ^ b) × ZMod (r ^ c), ξ.1 ≠ 0 → ξ.2 ≠ 0 →
        (∃ i ∈ Paqbr84C3.selQ A, addOrderOf ξ.1 = q ^ i) →
        (∃ j ∈ Paqbr84C3.selR A, addOrderOf ξ.2 = r ^ j) →
        Paqbr83C3.fourier2 A ξ = 0) :
    ∀ X : Finset (ZMod (q ^ b * r ^ c * s)), X.Nonempty →
      ((∃ Y, Y.Nonempty ∧ Paqbr83C3.CyclicSpectralPair X Y) ↔
        ∃ D, Paqbr82D2.TilesWith X D) := by
  exact Paqbr85D3.paqbr_cyclic_iff_conditional85D3
    (p := q) (q := r) (r := s) (a := b) (b := c)
    hq hr hs hqr (fun h => hsq h.symm) (fun h => hsr h.symm)
    hTwoPrimary hMixed
    (Paqbr85E1.hP4_85E1 hq hr hqr)
    (hChartsOrTile86A hs hq hr hsq hsr hqr hsodd hb hc
      (Paqbr85D3.twoPrimaryCM_of_endpoints85D3 hq hr hqr
        hTwoPrimary hMixed))
    (Paqbr85C1.hR1_top85C1 hq hr hs hqr
      (fun h => hsq h.symm) (fun h => hsr h.symm))

/-- **Literal PAQBR cyclic iff, ordered primes** (paper §0,
`p < q < r`, terminal `r` the largest prime, `p = 2` allowed,
`1 ≤ a`, `1 ≤ b`): corollary of
`paqbr_cyclic_iff_of_endpoints86A` at terminal `s := r`
(odd since `r > q > p ≥ 2`), horizontal primes `p, q`.
**Only** `hTwoPrimary` and `hMixed` remain, verbatim.
**Conditional** on those two; PAQBR is not closed here. -/
theorem paqbr_cyclic_iff_ordered86A {p q r a b : ℕ}
    [NeZero (p ^ a)] [NeZero (q ^ b)] [NeZero r]
    [NeZero (p ^ a * q ^ b * r)]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq_lt : p < q) (hqr_lt : q < r) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hTwoPrimary :
      ∀ A B : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
        Paqbr83C3.SpectralPair2 A B →
        (∃ D, Paqbr82D2.TilesWith A D) ∧
          ∃ D, Paqbr82D2.TilesWith B D)
    (hMixed : ∀ A D : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
      Paqbr82D2.TilesWith A D →
      ∀ ξ : ZMod (p ^ a) × ZMod (q ^ b), ξ.1 ≠ 0 → ξ.2 ≠ 0 →
        (∃ i ∈ Paqbr84C3.selQ A, addOrderOf ξ.1 = p ^ i) →
        (∃ j ∈ Paqbr84C3.selR A, addOrderOf ξ.2 = q ^ j) →
        Paqbr83C3.fourier2 A ξ = 0) :
    ∀ X : Finset (ZMod (p ^ a * q ^ b * r)), X.Nonempty →
      ((∃ Y, Y.Nonempty ∧ Paqbr83C3.CyclicSpectralPair X Y) ↔
        ∃ D, Paqbr82D2.TilesWith X D) := by
  have hp2 := hp.two_le
  exact paqbr_cyclic_iff_of_endpoints86A
    (s := r) (q := p) (r := q) (b := a) (c := b)
    hr hp hq (ne_of_gt (lt_trans hpq_lt hqr_lt)) (ne_of_gt hqr_lt)
    (ne_of_lt hpq_lt) (hr.odd_of_ne_two (by omega)) ha hb
    hTwoPrimary hMixed

/-! ## Regression examples (literal, true calls) -/

/-- Order-free chart theorem genuinely called with the terminal
prime **largest**: `s = 5`, horizontal `q = 2`, `r = 3`,
arbitrary exponents `b, c ≥ 1` — the call Batch85 E1's
`hChartsOrTile_85E1` could not serve (`s < r` false).  The
two-primary endpoint remains an explicit hypothesis. -/
theorem example_hChartsOrTile86A {b c : ℕ} (hb : 1 ≤ b)
    (hc : 1 ≤ c)
    (hTwoPrimaryCM :
      ∀ A B : Finset (ZMod (2 ^ b) × ZMod (3 ^ c)),
        Paqbr83C3.SpectralPair2 A B →
        ∃ (D : Finset (ZMod (2 ^ b) × ZMod (3 ^ c))) (I J : Finset ℕ),
          Paqbr82D2.TilesWith B D ∧ Paqbr83C3.CMProfile2 B I J
            ∧ Paqbr83C3.ExactPureProfile2 B I J) :
    ∀ X Y : Finset (ZMod 5 × (ZMod (2 ^ b) × ZMod (3 ^ c))),
      Paqbr83C3.SpectralPair3 X Y → X.Nonempty →
      (∀ l j : ZMod 5, Paqbr83C3.SpectralPair2
          (Paqbr83C3.chartOf X l) (Paqbr83C3.chartOf Y j))
        ∨ ∃ D, Paqbr82D2.TilesWith X D := by
  haveI : NeZero (2 ^ b) := ⟨pow_ne_zero b (by norm_num)⟩
  haveI : NeZero (3 ^ c) := ⟨pow_ne_zero c (by norm_num)⟩
  exact hChartsOrTile86A (s := 5) (q := 2) (r := 3)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ⟨2, rfl⟩ hb hc
    hTwoPrimaryCM

/-- Literal ordered top genuinely called at `p = 2, q = 3,
r = 5` (terminal largest) with **arbitrary** positive exponents
`a, b`: the cyclic iff on `ZMod (2 ^ a * 3 ^ b * 5)` from
exactly `hTwoPrimary` and `hMixed`. -/
theorem example_paqbr_ordered86A {a b : ℕ} (ha : 1 ≤ a)
    (hb : 1 ≤ b)
    (hTwoPrimary :
      ∀ A B : Finset (ZMod (2 ^ a) × ZMod (3 ^ b)),
        Paqbr83C3.SpectralPair2 A B →
        (∃ D, Paqbr82D2.TilesWith A D) ∧
          ∃ D, Paqbr82D2.TilesWith B D)
    (hMixed : ∀ A D : Finset (ZMod (2 ^ a) × ZMod (3 ^ b)),
      Paqbr82D2.TilesWith A D →
      ∀ ξ : ZMod (2 ^ a) × ZMod (3 ^ b), ξ.1 ≠ 0 → ξ.2 ≠ 0 →
        (∃ i ∈ Paqbr84C3.selQ A, addOrderOf ξ.1 = 2 ^ i) →
        (∃ j ∈ Paqbr84C3.selR A, addOrderOf ξ.2 = 3 ^ j) →
        Paqbr83C3.fourier2 A ξ = 0) :
    ∀ X : Finset (ZMod (2 ^ a * 3 ^ b * 5)), X.Nonempty →
      ((∃ Y, Y.Nonempty ∧ Paqbr83C3.CyclicSpectralPair X Y) ↔
        ∃ D, Paqbr82D2.TilesWith X D) :=
  paqbr_cyclic_iff_ordered86A (p := 2) (q := 3) (r := 5)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ha hb hTwoPrimary hMixed

/-- Arbitrary-order odd terminal genuinely called: terminal
`s = 3` (not largest), horizontal `q = 5`, `r = 2` (prime `2`
on the second axis), arbitrary exponents `b, c ≥ 1`, cyclic iff
on `ZMod (5 ^ b * 2 ^ c * 3)` from exactly the two endpoints. -/
theorem example_paqbr_terminal86A {b c : ℕ} (hb : 1 ≤ b)
    (hc : 1 ≤ c)
    (hTwoPrimary :
      ∀ A B : Finset (ZMod (5 ^ b) × ZMod (2 ^ c)),
        Paqbr83C3.SpectralPair2 A B →
        (∃ D, Paqbr82D2.TilesWith A D) ∧
          ∃ D, Paqbr82D2.TilesWith B D)
    (hMixed : ∀ A D : Finset (ZMod (5 ^ b) × ZMod (2 ^ c)),
      Paqbr82D2.TilesWith A D →
      ∀ ξ : ZMod (5 ^ b) × ZMod (2 ^ c), ξ.1 ≠ 0 → ξ.2 ≠ 0 →
        (∃ i ∈ Paqbr84C3.selQ A, addOrderOf ξ.1 = 5 ^ i) →
        (∃ j ∈ Paqbr84C3.selR A, addOrderOf ξ.2 = 2 ^ j) →
        Paqbr83C3.fourier2 A ξ = 0) :
    ∀ X : Finset (ZMod (5 ^ b * 2 ^ c * 3)), X.Nonempty →
      ((∃ Y, Y.Nonempty ∧ Paqbr83C3.CyclicSpectralPair X Y) ↔
        ∃ D, Paqbr82D2.TilesWith X D) :=
  paqbr_cyclic_iff_of_endpoints86A (s := 3) (q := 5) (r := 2)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ⟨1, rfl⟩ hb hc
    hTwoPrimary hMixed

#check @hChartsOrTile86A
#check @paqbr_cyclic_iff_of_endpoints86A
#check @paqbr_cyclic_iff_ordered86A
#check @example_hChartsOrTile86A
#check @example_paqbr_ordered86A
#check @example_paqbr_terminal86A

#print axioms hChartsOrTile86A
#print axioms paqbr_cyclic_iff_of_endpoints86A
#print axioms paqbr_cyclic_iff_ordered86A
#print axioms example_hChartsOrTile86A
#print axioms example_paqbr_ordered86A
#print axioms example_paqbr_terminal86A

end Paqbr86A
