module

public import Mathlib
public import PaqBRC.PaqbrBatch86A
public import PaqBRC.PaqbrBatch86B3
public import PaqBRC.PaqbrBatch86C1
public import PaqBRC.PaqbrBatch86C3

@[expose] public section

/-!
# Batch86 E1: endpoint discharge integration — `hMixed` discharged,
# literal PAQBR iff with only the corrected `hTwoPrimary'`

## Signature audit (verified by reading the actual statements)

* `Paqbr86B3.hMixed86B3 {q r b c} [NeZero (q^b)] [NeZero (r^c)]
  (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)` concludes exactly,
  verbatim, the `hMixed` parameter shape of
  `Paqbr86A.paqbr_cyclic_iff_of_endpoints86A` /
  `paqbr_cyclic_iff_ordered86A` (same quantifiers
  `∀ A D, TilesWith A D → ∀ ξ, ξ.1 ≠ 0 → ξ.2 ≠ 0 →
  (∃ i ∈ selQ A, addOrderOf ξ.1 = q^i) →
  (∃ j ∈ selR A, addOrderOf ξ.2 = r^j) → fourier2 A ξ = 0`).
  So `hMixed` is discharged unconditionally (distinct primes,
  either may be `2`, arbitrary exponents).
* The `hTwoPrimary` parameter shape of the 86A wrappers (and of
  85D3/84D2/83C3 below them) is **false as stated**: it has no
  nonempty hypothesis, and `Paqbr86C3.not_hTwoPrimary_literal`
  refutes it by the empty pair (`SpectralPair2 ∅ ∅` holds,
  `TilesWith ∅ D` is impossible).  Feeding the 86A wrappers would
  therefore produce a vacuous conditional on a false hypothesis;
  this file does **not** do that.  Instead it rebuilds the three
  consumption points of the false shape with the corrected
  endpoint `hTwoPrimary'` (same statement plus `A.Nonempty`,
  verbatim `Paqbr86C3.twoPrimaryCM_nonempty_of_endpoints86C3`'s
  hypothesis), supplying nonemptiness at each actual call site:
  1. P3 graph branch (84A2 `graph_tiling_fourier84A2` /
     `hChartsOrTile_of_dvd_branches84A2`): the mate shore is
     `Y.image Prod.snd` with `Y` nonempty (equal cards with the
     nonempty `X` in a `SpectralPair3`);
  2. P6 fixed mate (83C3 `p6_forward_of_fixed_mate`): the endpoint
     is applied once, at `chartOf X 0, chartOf Y 0`; all charts
     have equal card (every chart pair is spectral) and `X`
     nonempty gives some chart nonempty, hence `chartOf X 0`
     nonempty;
  3. the combined CM endpoint (85D3
     `twoPrimaryCM_of_endpoints85D3`): replaced by C3's
     nonempty version with `hMixed` discharged by B3.
  Everything else is consumed unchanged: 86A's order-free P5
  chart argument (replayed, since 86A's packaged
  `hChartsOrTile86A` takes the false combined shape), E1's
  unconditional `hP3_85E1`/`hDet85E1`/`hP4_85E1`, C1's
  `hR1_top85C1`, B3's unconditional `tileCM86B3` (tiling ⇒ CM,
  via discharged `hMixed`), 84D2's `reverse_of_r1_data` and CRT
  transport, 83C3's `p6_assembly`.

## Result

`paqbr_cyclic_iff_of_corrected_endpoint86E1` (arbitrary odd
terminal prime `s`, horizontal distinct primes `q, r`, `1 ≤ b`,
`1 ≤ c`, no ordering) and `paqbr_cyclic_iff_ordered86E1`
(`p < q < r`, `p = 2` allowed, `1 ≤ a`, `1 ≤ b`): the literal
cyclic iff with **only** the corrected two-primary endpoint
`hTwoPrimary'` as an explicit hypothesis, written out literally
(no new supply `Prop`).  `hMixed` no longer appears.
**Conditional** on `hTwoPrimary'` (Song–Wang spectral ⇒ tile,
nonempty form); PAQBR is not closed here.  C1/C2 do not prove
`hTwoPrimary'` in general: C1 proves its conclusion for
cardinality `1` and full cardinality (re-exported below as a
genuine partial discharge) plus minimal-counterexample
structure; C2 proves additive-table/cardinality-semigroup
blocks.  Neither is relabelled as the endpoint.
-/

namespace Paqbr86E1

open Finset

/-! ## (0) The literal endpoint shape is false; corrected shape -/

/-- The `hTwoPrimary` shape consumed by the 86A/85D3/84D2/83C3
wrappers is false (empty-shore counterexample, C3).  Any iff
conditional on that shape alone would be vacuous; the corrected
endpoint below adds `A.Nonempty`. -/
theorem not_hTwoPrimary_literal86E1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)] :
    ¬ (∀ A B : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      Paqbr83C3.SpectralPair2 A B →
      (∃ D, Paqbr82D2.TilesWith A D) ∧
        ∃ D, Paqbr82D2.TilesWith B D) :=
  Paqbr86C3.not_hTwoPrimary_literal

/-- Partial discharge of the corrected endpoint from C1: its
conclusion holds when `A.card = 1` or `A.card = q^b * r^c`
(genuine calls to `tiles_both_of_card_eq_one86C1` /
`tiles_both_of_card_eq_full86C1`).  The general corrected
endpoint is **not** proved by C1/C2. -/
theorem hTwoPrimary'_of_card_one_or_full86E1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    {A B : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (_hA : A.Nonempty) (hAB : Paqbr83C3.SpectralPair2 A B)
    (hcard : A.card = 1 ∨ A.card = q ^ b * r ^ c) :
    (∃ D, Paqbr82D2.TilesWith A D) ∧
      ∃ D, Paqbr82D2.TilesWith B D := by
  rcases hcard with h | h
  · exact Paqbr86C1.tiles_both_of_card_eq_one86C1 hAB h
  · exact Paqbr86C1.tiles_both_of_card_eq_full86C1 hAB h

/-! ## (1) Combined CM endpoint, nonempty, `hMixed` discharged -/

/-- Combined two-primary CM endpoint with the necessary nonempty
hypothesis, from the corrected endpoint `hTwoPrimary'` alone:
`hMixed` is discharged by `Paqbr86B3.hMixed86B3` (verbatim shape
match), via C3's `twoPrimaryCM_nonempty_of_endpoints86C3`. -/
theorem twoPrimaryCM_nonempty86E1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (hTwoPrimary' : ∀ A B : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      A.Nonempty → Paqbr83C3.SpectralPair2 A B →
      (∃ D, Paqbr82D2.TilesWith A D) ∧
        ∃ D, Paqbr82D2.TilesWith B D) :
    ∀ A B : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      A.Nonempty → Paqbr83C3.SpectralPair2 A B →
      ∃ (D : Finset (ZMod (q ^ b) × ZMod (r ^ c))) (I J : Finset ℕ),
        Paqbr82D2.TilesWith B D ∧ Paqbr83C3.CMProfile2 B I J ∧
          Paqbr83C3.ExactPureProfile2 B I J :=
  Paqbr86C3.twoPrimaryCM_nonempty_of_endpoints86C3 hq hr hqr
    hTwoPrimary' (Paqbr86B3.hMixed86B3 hq hr hqr)

/-! ## (2) P3 graph branch and branch assembly, nonempty form -/

/-- 84A2 `graph_tiling_fourier84A2` with the corrected combined
endpoint: the mate shore `B` is required nonempty (at the call
site `B = Y.image Prod.snd`, `Y` nonempty). -/
theorem graph_tiling_nonempty86E1 {s q r b c : ℕ} [NeZero s]
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    {X : Finset (ZMod s × (ZMod (q ^ b) × ZMod (r ^ c)))}
    {B : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (hinj : ∀ x ∈ X, ∀ y ∈ X, x.2 = y.2 → x = y)
    (hspec : Paqbr83C3.SpectralPair2 (X.image Prod.snd) B)
    (hBne : B.Nonempty)
    (hTwoPrimaryCM' :
      ∀ A B : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
        A.Nonempty → Paqbr83C3.SpectralPair2 A B →
        ∃ (D : Finset (ZMod (q ^ b) × ZMod (r ^ c))) (I J : Finset ℕ),
          Paqbr82D2.TilesWith B D ∧ Paqbr83C3.CMProfile2 B I J
            ∧ Paqbr83C3.ExactPureProfile2 B I J) :
    ∃ (D : Finset (ZMod (q ^ b) × ZMod (r ^ c))) (I J : Finset ℕ),
      Paqbr82D2.TilesWith (X.image Prod.snd) D
        ∧ Paqbr83C3.CMProfile2 (X.image Prod.snd) I J
        ∧ Paqbr83C3.ExactPureProfile2 (X.image Prod.snd) I J
        ∧ Paqbr82D2.TilesWith X (Finset.univ ×ˢ D)
        ∧ X.card = (X.image Prod.snd).card
        ∧ ((Finset.univ : Finset (ZMod s)) ×ˢ D).card
            = s * D.card := by
  obtain ⟨D, I, J, htile, hCM, hExact⟩ :=
    hTwoPrimaryCM' B (X.image Prod.snd) hBne hspec.symm
  refine ⟨D, I, J, htile, hCM, hExact,
    Paqbr84A2.tilesWith_graph_of_tilesWith_proj84A2 hinj htile, ?_, ?_⟩
  · exact (Finset.card_image_of_injOn hinj).symm
  · rw [Finset.card_product, Finset.card_univ, ZMod.card]

/-- 84A2 `hChartsOrTile_of_dvd_branches84A2` with the corrected
combined endpoint.  In the P3 branch the mate projection
`Y.image Prod.snd` is nonempty because `Y` is (equal cards with
nonempty `X`). -/
theorem hChartsOrTile_of_dvd_branches_nonempty86E1 {s q r b c : ℕ}
    [NeZero s] [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hP5 : ∀ X Y : Finset (ZMod s × (ZMod (q ^ b) × ZMod (r ^ c))),
      Paqbr83C3.SpectralPair3 X Y → X.Nonempty → s ∣ X.card →
      ∀ l j : ZMod s, Paqbr83C3.SpectralPair2
        (Paqbr83C3.chartOf X l) (Paqbr83C3.chartOf Y j))
    (hP3 : ∀ X Y : Finset (ZMod s × (ZMod (q ^ b) × ZMod (r ^ c))),
      Paqbr83C3.SpectralPair3 X Y → X.Nonempty → ¬ s ∣ X.card →
      (∀ x ∈ X, ∀ y ∈ X, x.2 = y.2 → x = y)
        ∧ Paqbr83C3.SpectralPair2 (X.image Prod.snd)
            (Y.image Prod.snd))
    (hTwoPrimaryCM' :
      ∀ A B : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
        A.Nonempty → Paqbr83C3.SpectralPair2 A B →
        ∃ (D : Finset (ZMod (q ^ b) × ZMod (r ^ c))) (I J : Finset ℕ),
          Paqbr82D2.TilesWith B D ∧ Paqbr83C3.CMProfile2 B I J
            ∧ Paqbr83C3.ExactPureProfile2 B I J) :
    ∀ X Y : Finset (ZMod s × (ZMod (q ^ b) × ZMod (r ^ c))),
      Paqbr83C3.SpectralPair3 X Y → X.Nonempty →
      (∀ l j : ZMod s, Paqbr83C3.SpectralPair2
          (Paqbr83C3.chartOf X l) (Paqbr83C3.chartOf Y j)) ∨
        ∃ D, Paqbr82D2.TilesWith X D := by
  intro X Y hspec hXne
  by_cases hdvd : s ∣ X.card
  · exact Or.inl (hP5 X Y hspec hXne hdvd)
  · obtain ⟨hinj, hproj⟩ := hP3 X Y hspec hXne hdvd
    have hYne : Y.Nonempty := by
      rw [← Finset.card_pos, ← hspec.1, Finset.card_pos]
      exact hXne
    obtain ⟨D, -, -, -, -, -, htile, -, -⟩ :=
      graph_tiling_nonempty86E1 hinj hproj (hYne.image _)
        hTwoPrimaryCM'
    exact Or.inr ⟨Finset.univ ×ˢ D, htile⟩

/-! ## (3) Order-free `hChartsOrTile` from `hTwoPrimary'` alone -/

/-- Order-free literal `hChartsOrTile` (86A conclusion verbatim,
no ordering hypothesis, terminal prime may be largest) from the
corrected endpoint `hTwoPrimary'` alone: P5 branch is 86A's
actual block argument replayed (`charts_spectralPair2_85B2` on
physical shores, E1 `hDet85E1`), P3 branch is E1 `hP3_85E1`,
combined endpoint is `twoPrimaryCM_nonempty86E1` (`hMixed`
discharged by B3). -/
theorem hChartsOrTile86E1 {s q r b c : ℕ}
    (hs : s.Prime) (hq : q.Prime) (hr : r.Prime)
    (hsq : s ≠ q) (hsr : s ≠ r) (hqr : q ≠ r) (hsodd : Odd s)
    (hb : 1 ≤ b) (hc : 1 ≤ c)
    [NeZero s] [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hTwoPrimary' : ∀ A B : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      A.Nonempty → Paqbr83C3.SpectralPair2 A B →
      (∃ D, Paqbr82D2.TilesWith A D) ∧
        ∃ D, Paqbr82D2.TilesWith B D) :
    ∀ X Y : Finset (ZMod s × (ZMod (q ^ b) × ZMod (r ^ c))),
      Paqbr83C3.SpectralPair3 X Y → X.Nonempty →
      (∀ l j : ZMod s, Paqbr83C3.SpectralPair2
          (Paqbr83C3.chartOf X l) (Paqbr83C3.chartOf Y j))
        ∨ ∃ D, Paqbr82D2.TilesWith X D := by
  refine hChartsOrTile_of_dvd_branches_nonempty86E1 ?_
    (Paqbr85E1.hP3_85E1 hs hq hr hsq hsr hqr hsodd hb hc)
    (twoPrimaryCM_nonempty86E1 hq hr hqr hTwoPrimary')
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

/-! ## (4) P6 fixed mate, nonempty form -/

/-- 83C3 `p6_forward_of_fixed_mate` with the corrected endpoint.
The endpoint is applied once, at `chartOf X 0, chartOf Y 0`;
`chartOf X 0` is nonempty because every chart pair is spectral
(all charts have equal card) and `X.Nonempty` gives a nonempty
chart.  `hTileCM`/`hP4` shapes verbatim from 83C3. -/
theorem p6_forward_nonempty86E1 {s q r b c : ℕ} [NeZero s]
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hs : s.Prime) (hq : q.Prime) (hr : r.Prime)
    (hsq : s ≠ q) (hsr : s ≠ r)
    {X Y : Finset (ZMod s × (ZMod (q ^ b) × ZMod (r ^ c)))}
    (hXne : X.Nonempty)
    (hspec : ∀ l j : ZMod s,
      Paqbr83C3.SpectralPair2 (Paqbr83C3.chartOf X l)
        (Paqbr83C3.chartOf Y j))
    (hTwoPrimary' : ∀ A B : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      A.Nonempty → Paqbr83C3.SpectralPair2 A B →
      (∃ D, Paqbr82D2.TilesWith A D) ∧
        ∃ D, Paqbr82D2.TilesWith B D)
    (hTileCM : ∀ A : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      (∃ D, Paqbr82D2.TilesWith A D) →
      ∃ I J, Paqbr83C3.CMProfile2 A I J ∧
        Paqbr83C3.ExactPureProfile2 A I J)
    (hP4 : ∀ (A : Finset (ZMod (q ^ b) × ZMod (r ^ c)))
        (IA JA : Finset ℕ), Paqbr83C3.CMProfile2 A IA JA →
      ∃ D IB JB, ∀ B : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
        Paqbr83C3.SpectralPair2 A B → Paqbr82D2.TilesWith B D ∧
          Paqbr83C3.CMProfile2 B IB JB ∧
          Paqbr83C3.ExactPureProfile2 B IB JB) :
    ∃ D I J D' I' J',
      Paqbr82D2.TilesWith X (Paqbr82D2.zeroSlice D) ∧
      Paqbr83C3.CMProfile3 X {1} I J ∧
      Paqbr82D2.TilesWith Y (Paqbr82D2.zeroSlice D') ∧
      Paqbr83C3.CMProfile3 Y {1} I' J' ∧
      (∀ l : ZMod s, Paqbr83C3.ExactPureProfile2
        (Paqbr83C3.chartOf X l) I J) ∧
      (∀ j : ZMod s, Paqbr83C3.ExactPureProfile2
        (Paqbr83C3.chartOf Y j) I' J') ∧
      ∃ m : ℕ, 0 < m ∧ ¬ s ∣ m ∧ X.card = s * m ∧ Y.card = s * m := by
  classical
  -- `chartOf X 0` is nonempty: all charts share one card.
  obtain ⟨x, hx⟩ := hXne
  have hchart_ne : (Paqbr83C3.chartOf X x.1).Nonempty :=
    ⟨x.2, Paqbr83C3.mem_chartOf.mpr (by simpa using hx)⟩
  have hchart0_ne : (Paqbr83C3.chartOf X 0).Nonempty := by
    rw [← Finset.card_pos]
    have h1 : (Paqbr83C3.chartOf X x.1).card
        = (Paqbr83C3.chartOf Y 0).card := (hspec x.1 0).1
    have h2 : (Paqbr83C3.chartOf X 0).card
        = (Paqbr83C3.chartOf Y 0).card := (hspec 0 0).1
    rw [h2, ← h1]
    exact Finset.card_pos.mpr hchart_ne
  -- `Y_0` tiles (corrected endpoint), hence is CM.
  obtain ⟨-, hY0tile⟩ := hTwoPrimary' (Paqbr83C3.chartOf X 0)
    (Paqbr83C3.chartOf Y 0) hchart0_ne (hspec 0 0)
  obtain ⟨I0, J0, hY0CM, -⟩ := hTileCM (Paqbr83C3.chartOf Y 0) hY0tile
  obtain ⟨D, I, J, hmateX⟩ := hP4 (Paqbr83C3.chartOf Y 0) I0 J0 hY0CM
  have hX : ∀ l : ZMod s,
      Paqbr82D2.TilesWith (Paqbr83C3.chartOf X l) D ∧
        Paqbr83C3.CMProfile2 (Paqbr83C3.chartOf X l) I J ∧
        Paqbr83C3.ExactPureProfile2 (Paqbr83C3.chartOf X l) I J :=
    fun l => hmateX (Paqbr83C3.chartOf X l) (hspec l 0).symm
  obtain ⟨D', I', J', hmateY⟩ :=
    hP4 (Paqbr83C3.chartOf X 0) I J (hX 0).2.1
  have hY : ∀ j : ZMod s,
      Paqbr82D2.TilesWith (Paqbr83C3.chartOf Y j) D' ∧
        Paqbr83C3.CMProfile2 (Paqbr83C3.chartOf Y j) I' J' ∧
        Paqbr83C3.ExactPureProfile2 (Paqbr83C3.chartOf Y j) I' J' :=
    fun j => hmateY (Paqbr83C3.chartOf Y j) (hspec 0 j)
  obtain ⟨⟨m, hmpos, hsm, -, -, hXcard, hYcard⟩,
    hXtile, hXCM, hYtile, hYCM⟩ :=
    Paqbr83C3.p6_assembly hs hq hr hsq hsr hspec hX hY
  rw [Paqbr83C3.chartSet_chartOf] at hXtile hXCM hXcard
  rw [Paqbr83C3.chartSet_chartOf] at hYtile hYCM hYcard
  exact ⟨D, I, J, D', I', J', hXtile, hXCM, hYtile, hYCM,
    fun l => (hX l).2.2, fun j => (hY j).2.2,
    m, hmpos, hsm, hXcard, hYcard⟩

/-! ## (5) Literal cyclic iff, only `hTwoPrimary'` remaining -/

/-- **Literal PAQBR cyclic iff, arbitrary odd terminal prime,
only the corrected endpoint remaining** (paper §0): `s` odd
prime distinct from horizontal primes `q, r`, `1 ≤ b`, `1 ≤ c`,
no ordering.  `hMixed` is discharged (B3, via
`tileCM86B3`/`twoPrimaryCM_nonempty86E1`); `hP4` ← E1
`hP4_85E1`, `hChartsOrTile` ← `hChartsOrTile86E1`, `hR1` ← C1
`hR1_top85C1`, reverse ← 84D2 `reverse_of_r1_data`, forward ←
`p6_forward_nonempty86E1`.  Sole explicit hypothesis:
`hTwoPrimary'` (nonempty Song–Wang spectral ⇒ tile, both
shores), written out literally.  **Conditional** on it; PAQBR
is not closed here. -/
theorem paqbr_cyclic_iff_of_corrected_endpoint86E1 {s q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)] [NeZero s]
    [NeZero (q ^ b * r ^ c * s)]
    (hs : s.Prime) (hq : q.Prime) (hr : r.Prime)
    (hsq : s ≠ q) (hsr : s ≠ r) (hqr : q ≠ r) (hsodd : Odd s)
    (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hTwoPrimary' :
      ∀ A B : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
        A.Nonempty → Paqbr83C3.SpectralPair2 A B →
        (∃ D, Paqbr82D2.TilesWith A D) ∧
          ∃ D, Paqbr82D2.TilesWith B D) :
    ∀ X : Finset (ZMod (q ^ b * r ^ c * s)), X.Nonempty →
      ((∃ Y, Y.Nonempty ∧ Paqbr83C3.CyclicSpectralPair X Y) ↔
        ∃ D, Paqbr82D2.TilesWith X D) := by
  classical
  have hTileCM : ∀ A : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      (∃ D, Paqbr82D2.TilesWith A D) →
      ∃ I J, Paqbr83C3.CMProfile2 A I J ∧
        Paqbr83C3.ExactPureProfile2 A I J :=
    Paqbr86B3.tileCM86B3 hq hr hqr
  have hP4 := Paqbr85E1.hP4_85E1 (q := q) (r := r) (b := b)
    (c := c) hq hr hqr
  have hChartsOrTile := hChartsOrTile86E1 hs hq hr hsq hsr hqr
    hsodd hb hc hTwoPrimary'
  have hR1 := Paqbr85C1.hR1_top85C1 (p := q) (q := r) (r := s)
    (a := b) (b := c) hq hr hs hqr (fun h => hsq h.symm)
    (fun h => hsr h.symm)
  have hcop_qr : (q ^ b).Coprime (r ^ c) :=
    Nat.Coprime.pow b c ((Nat.coprime_primes hq hr).mpr hqr)
  have hcop_s : (q ^ b * r ^ c).Coprime s :=
    Nat.coprime_mul_iff_left.mpr
      ⟨Nat.Coprime.pow_left b
          ((Nat.coprime_primes hq hs).mpr (fun h => hsq h.symm)),
       Nat.Coprime.pow_left c
          ((Nat.coprime_primes hr hs).mpr (fun h => hsr h.symm))⟩
  -- reverse endpoint in product form, from R1 data + hTileCM
  have hReverse : ∀ X : Finset (ZMod s × (ZMod (q ^ b) × ZMod (r ^ c))),
      X.Nonempty → (∃ D, Paqbr82D2.TilesWith X D) →
      ∃ Y, Y.Nonempty ∧ Paqbr83C3.SpectralPair3 X Y := by
    intro X hXne htileX
    obtain ⟨E, C, D, hXcase, hdisj, hunion, htileD⟩ :=
      hR1 X hXne htileX
    have hTileCM_D := hTileCM D ⟨C 0, htileD 0⟩
    have hTileCM_C : ∀ j, ∃ I J, Paqbr83C3.CMProfile2 (C j) I J ∧
        Paqbr83C3.ExactPureProfile2 (C j) I J :=
      fun j => hTileCM (C j) ⟨D, Paqbr84D2.tilesWith_symm (htileD j)⟩
    obtain ⟨ID, JD, -, -, -, -, -, hspecE, hspecC⟩ :=
      Paqbr84D2.reverse_of_r1_data hs hq hr hqr hdisj hunion htileD
        hTileCM_D hTileCM_C
    rcases hXcase with rfl | rfl
    · refine ⟨Paqbr84D2.digitSpectrum s q r b c ∅ ID JD, ?_, hspecE⟩
      rw [← Finset.card_pos, ← hspecE.1]
      exact Finset.card_pos.mpr hXne
    · refine ⟨Paqbr84D2.digitSpectrum s q r b c {1}
          (Finset.Icc 1 b \ ID) (Finset.Icc 1 c \ JD), ?_, hspecC⟩
      rw [← Finset.card_pos, ← hspecC.1]
      exact Finset.card_pos.mpr hXne
  intro X hXne
  constructor
  · rintro ⟨Y, -, hspec⟩
    have hspec3 : Paqbr83C3.SpectralPair3
        (X.image (Paqbr83C3.crtPhi3 hcop_s hcop_qr))
        (Y.image (Paqbr83C3.crtPsi3 hcop_s hcop_qr)) :=
      (Paqbr83C3.cyclicSpectralPair_crt3_iff hcop_s hcop_qr).mp hspec
    have hX'ne : (X.image (Paqbr83C3.crtPhi3 hcop_s hcop_qr)).Nonempty :=
      hXne.image _
    have htile' : Paqbr83C3.Tiles
        (X.image (Paqbr83C3.crtPhi3 hcop_s hcop_qr)) := by
      rcases hChartsOrTile _ _ hspec3 hX'ne with hcharts | htile
      · obtain ⟨D, I, J, D', I', J', hXtile, -⟩ :=
          p6_forward_nonempty86E1 hs hq hr hsq hsr hX'ne
            hcharts hTwoPrimary' hTileCM hP4
        exact ⟨Paqbr82D2.zeroSlice D, hXtile⟩
      · exact htile
    exact (Paqbr83C3.tiles_crt3_iff hcop_s hcop_qr).mpr htile'
  · intro htile
    have htile' : Paqbr83C3.Tiles
        (X.image (Paqbr83C3.crtPhi3 hcop_s hcop_qr)) :=
      (Paqbr83C3.tiles_crt3_iff hcop_s hcop_qr).mp htile
    obtain ⟨Y', hY'ne, hspec3⟩ :=
      hReverse _ (hXne.image _) htile'
    refine ⟨Y'.image (Paqbr83C3.crtPsi3 hcop_s hcop_qr).symm,
      hY'ne.image _, ?_⟩
    have hspec : Paqbr83C3.SpectralTable
        (fun x y : ZMod (q ^ b * r ^ c * s) =>
          ZMod.stdAddChar (x * y))
        ((X.image (Paqbr83C3.crtPhi3 hcop_s hcop_qr)).image
          (Paqbr83C3.crtPhi3 hcop_s hcop_qr).symm)
        (Y'.image (Paqbr83C3.crtPsi3 hcop_s hcop_qr).symm) := by
      apply Paqbr83C3.spectralTable_image_equiv
        (Paqbr83C3.crtPhi3 hcop_s hcop_qr).symm.toEquiv
        (Paqbr83C3.crtPsi3 hcop_s hcop_qr).symm.toEquiv _ hspec3
      intro u v
      show ZMod.stdAddChar
          ((Paqbr83C3.crtPhi3 hcop_s hcop_qr).symm u
            * (Paqbr83C3.crtPsi3 hcop_s hcop_qr).symm v)
        = Paqbr83C3.char3 u v
      rw [← Paqbr83C3.char3_crtPhi3_crtPsi3 hcop_s hcop_qr
        ((Paqbr83C3.crtPhi3 hcop_s hcop_qr).symm u)
        ((Paqbr83C3.crtPsi3 hcop_s hcop_qr).symm v),
        AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    have hXX : (X.image (Paqbr83C3.crtPhi3 hcop_s hcop_qr)).image
        (Paqbr83C3.crtPhi3 hcop_s hcop_qr).symm = X := by
      simp [Finset.image_image]
    rw [hXX] at hspec
    exact hspec

/-- **Literal PAQBR cyclic iff, ordered primes, only the
corrected endpoint remaining** (paper §0, `p < q < r`, terminal
`r` largest, `p = 2` allowed, `1 ≤ a`, `1 ≤ b`): corollary of
`paqbr_cyclic_iff_of_corrected_endpoint86E1` at terminal
`s := r`.  `hMixed` discharged; sole hypothesis
`hTwoPrimary'`.  **Conditional** on it. -/
theorem paqbr_cyclic_iff_ordered86E1 {p q r a b : ℕ}
    [NeZero (p ^ a)] [NeZero (q ^ b)] [NeZero r]
    [NeZero (p ^ a * q ^ b * r)]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq_lt : p < q) (hqr_lt : q < r) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hTwoPrimary' :
      ∀ A B : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
        A.Nonempty → Paqbr83C3.SpectralPair2 A B →
        (∃ D, Paqbr82D2.TilesWith A D) ∧
          ∃ D, Paqbr82D2.TilesWith B D) :
    ∀ X : Finset (ZMod (p ^ a * q ^ b * r)), X.Nonempty →
      ((∃ Y, Y.Nonempty ∧ Paqbr83C3.CyclicSpectralPair X Y) ↔
        ∃ D, Paqbr82D2.TilesWith X D) := by
  have hp2 := hp.two_le
  exact paqbr_cyclic_iff_of_corrected_endpoint86E1
    (s := r) (q := p) (r := q) (b := a) (c := b)
    hr hp hq (ne_of_gt (lt_trans hpq_lt hqr_lt)) (ne_of_gt hqr_lt)
    (ne_of_lt hpq_lt) (hr.odd_of_ne_two (by omega)) ha hb
    hTwoPrimary'

/-! ## Regression examples (literal, true calls) -/

/-- Ordered top genuinely called at `p = 2, q = 3, r = 5`
(terminal largest), arbitrary positive exponents `a, b`, from
exactly the corrected endpoint `hTwoPrimary'` (`hMixed`
discharged inside). -/
theorem example_paqbr_ordered86E1 {a b : ℕ} (ha : 1 ≤ a)
    (hb : 1 ≤ b)
    (hTwoPrimary' :
      ∀ A B : Finset (ZMod (2 ^ a) × ZMod (3 ^ b)),
        A.Nonempty → Paqbr83C3.SpectralPair2 A B →
        (∃ D, Paqbr82D2.TilesWith A D) ∧
          ∃ D, Paqbr82D2.TilesWith B D) :
    ∀ X : Finset (ZMod (2 ^ a * 3 ^ b * 5)), X.Nonempty →
      ((∃ Y, Y.Nonempty ∧ Paqbr83C3.CyclicSpectralPair X Y) ↔
        ∃ D, Paqbr82D2.TilesWith X D) :=
  paqbr_cyclic_iff_ordered86E1 (p := 2) (q := 3) (r := 5)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ha hb hTwoPrimary'

/-- Arbitrary-order odd terminal genuinely called: terminal
`s = 3`, horizontal `q = 5`, `r = 2`, arbitrary exponents
`b, c ≥ 1`, from exactly `hTwoPrimary'`. -/
theorem example_paqbr_terminal86E1 {b c : ℕ} (hb : 1 ≤ b)
    (hc : 1 ≤ c)
    (hTwoPrimary' :
      ∀ A B : Finset (ZMod (5 ^ b) × ZMod (2 ^ c)),
        A.Nonempty → Paqbr83C3.SpectralPair2 A B →
        (∃ D, Paqbr82D2.TilesWith A D) ∧
          ∃ D, Paqbr82D2.TilesWith B D) :
    ∀ X : Finset (ZMod (5 ^ b * 2 ^ c * 3)), X.Nonempty →
      ((∃ Y, Y.Nonempty ∧ Paqbr83C3.CyclicSpectralPair X Y) ↔
        ∃ D, Paqbr82D2.TilesWith X D) :=
  paqbr_cyclic_iff_of_corrected_endpoint86E1 (s := 3) (q := 5)
    (r := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ⟨1, rfl⟩ hb hc
    hTwoPrimary'

#check @not_hTwoPrimary_literal86E1
#check @hTwoPrimary'_of_card_one_or_full86E1
#check @twoPrimaryCM_nonempty86E1
#check @graph_tiling_nonempty86E1
#check @hChartsOrTile_of_dvd_branches_nonempty86E1
#check @hChartsOrTile86E1

#check @p6_forward_nonempty86E1
#check @paqbr_cyclic_iff_of_corrected_endpoint86E1
#check @paqbr_cyclic_iff_ordered86E1
#check @example_paqbr_ordered86E1
#check @example_paqbr_terminal86E1

#print axioms not_hTwoPrimary_literal86E1
#print axioms hTwoPrimary'_of_card_one_or_full86E1
#print axioms twoPrimaryCM_nonempty86E1
#print axioms graph_tiling_nonempty86E1
#print axioms hChartsOrTile_of_dvd_branches_nonempty86E1
#print axioms hChartsOrTile86E1
#print axioms p6_forward_nonempty86E1
#print axioms paqbr_cyclic_iff_of_corrected_endpoint86E1
#print axioms paqbr_cyclic_iff_ordered86E1
#print axioms example_paqbr_ordered86E1
#print axioms example_paqbr_terminal86E1

end Paqbr86E1
