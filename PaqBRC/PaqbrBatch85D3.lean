module

public import Mathlib
public import PaqBRC.PaqbrBatch84A2
public import PaqBRC.PaqbrBatch84C3
public import PaqBRC.PaqbrBatch84D2

@[expose] public section

namespace Paqbr85D3

open Finset

/-!
# Batch85 D3: ordinary tile ⇒ CM/T2 assembly and literal PAQBR top
# reconciliation

Paper: `coordination/papers/paqbr/PAQBR-main.md` §6 (P6/top) and P0
(two-primary CM for tiling sets, Coven–Meyerowitz [1]); dispatch
`coordination/BATCH85.md` §C–D.  This line consumes Batch84 C3
(`Paqbr84C3`: T1 + exact pure profile + pure-level partition,
unconditional for distinct primes including `2`), Batch84 A2
(branch assembly of `hChartsOrTile`), and Batch84 D2
(`paqbr_cyclic_iff_conditional84D2`, the literal cyclic iff
conditional on `hTwoPrimary`, `hTileCM`, `hP4`, `hChartsOrTile`,
`hR1`).

## (1) Tile ⇒ CM/T2: what is proved here

* Complement selected profiles as finset identities
  (`selQ_compl85D3`, `selR_compl85D3`): for an actual tiling
  `A ⊕ D` of `ZMod (q^b) × ZMod (r^c)`, `selQ D = Icc 1 b \ selQ A`
  and `selR D = Icc 1 c \ selR A` (from 84C3's exact partition).
* The mixed-frequency condition is *exactly* the residual:
  `cmProfile2_iff_mixed85D3` (per tiling) and
  `tileCM_iff_mixed85D3` (global): the `hTileCM` endpoint shape of
  the 84D2 top is equivalent, given 84C3's unconditional T1/exact/
  partition, to the single named mixed T2 statement `hMixed`
  (verbatim the hypothesis shape of `Paqbr84C3.tileCM_of_mixed84C3`,
  attacked in parallel by the D1 line).  No strength is added or
  lost in either direction; in particular `hMixed` is not a new
  supply `Prop` packaging more than the endpoint.
* Both shores CM with complementary exact profiles from `hMixed`
  (`tileCM_both_of_mixed85D3`), and the adapter
  `hTileCM_of_mixed85D3` producing the 84D2 top's `hTileCM` input
  verbatim from `hMixed`.

## (2) Top reconciliation: 84D2 inputs ← Batch85 lines

`paqbr_cyclic_iff_conditional85D3` is the literal PAQBR iff
(`ZMod (p^a * q^b * r)`, distinct primes, `p = 2` allowed) with the
84D2 inputs supplied as follows, each in its exact 84D2 shape:

* `hP4` ← A3 line (§5 mate-difference OR ⇒ common complement);
* `hChartsOrTile` ← B2 line (§4 P5 chart entrance composed with
  §3 P3; branch-shape variant `paqbr_cyclic_iff_of_branches85D3`
  via 84A2);
* `hR1` ← C1 line (terminal CRT / R1 data, no supply function);
* `hTileCM` ← this line + D1: proved here from `hMixed`
  (`hTileCM_of_mixed85D3`), so it is **not** an input any more;
* `hTwoPrimary` ← D2 line: the true two-primary spectral⇒tile
  endpoint (Song–Wang), verbatim.

Hence once A3/B2/C1 deliver their shapes unconditionally, the
remaining inputs of the literal top are exactly the true
two-primary endpoint `hTwoPrimary` and the mixed T2 statement
`hMixed`.  The top is **conditional**; nothing here is labelled
unconditional, and no new supply `Prop` is introduced — every
remaining input is a named hypothesis in its literal shape.
-/

/-! ## (1) Ordinary tile ⇒ CM/T2: complement profiles, exact residual -/

/-- Complement selected `q`-profile as a finset identity: in an
actual two-primary tiling the complement shore selects exactly the
pure `q`-levels the first shore does not (84C3 partition, distinct
primes including `2`). -/
theorem selQ_compl85D3 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {A D : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr82D2.TilesWith A D) :
    Paqbr84C3.selQ D = Finset.Icc 1 b \ Paqbr84C3.selQ A := by
  obtain ⟨-, -, -, -, -, hpartQ, -⟩ :=
    Paqbr84C3.tilesWith_partition84C3 hq hr hqr h
  ext i
  rw [Paqbr84C3.mem_selQ, Finset.mem_sdiff, Finset.mem_Icc,
    Paqbr84C3.mem_selQ]
  constructor
  · rintro ⟨hi1, hib, hpureD⟩
    refine ⟨⟨hi1, hib⟩, fun hA => ?_⟩
    rcases hpartQ i hi1 hib with ⟨-, hnotD⟩ | ⟨hnotA, -⟩
    · exact hnotD hpureD
    · exact hnotA hA.2.2
  · rintro ⟨⟨hi1, hib⟩, hnotA⟩
    rcases hpartQ i hi1 hib with ⟨hpureA, -⟩ | ⟨-, hpureD⟩
    · exact absurd ⟨hi1, hib, hpureA⟩ hnotA
    · exact ⟨hi1, hib, hpureD⟩

/-- Complement selected `r`-profile as a finset identity. -/
theorem selR_compl85D3 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {A D : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr82D2.TilesWith A D) :
    Paqbr84C3.selR D = Finset.Icc 1 c \ Paqbr84C3.selR A := by
  obtain ⟨-, -, -, -, -, -, hpartR⟩ :=
    Paqbr84C3.tilesWith_partition84C3 hq hr hqr h
  ext j
  rw [Paqbr84C3.mem_selR, Finset.mem_sdiff, Finset.mem_Icc,
    Paqbr84C3.mem_selR]
  constructor
  · rintro ⟨hj1, hjc, hpureD⟩
    refine ⟨⟨hj1, hjc⟩, fun hA => ?_⟩
    rcases hpartR j hj1 hjc with ⟨-, hnotD⟩ | ⟨hnotA, -⟩
    · exact hnotD hpureD
    · exact hnotA hA.2.2
  · rintro ⟨⟨hj1, hjc⟩, hnotA⟩
    rcases hpartR j hj1 hjc with ⟨hpureA, -⟩ | ⟨-, hpureD⟩
    · exact absurd ⟨hj1, hjc, hpureA⟩ hnotA
    · exact ⟨hj1, hjc, hpureD⟩

/-- **Per-tiling exact residual.**  For an actual tiling `A ⊕ D`,
full CM with the selected exact profile is *equivalent* to the
mixed-frequency vanishing `hMixed` for this shore (verbatim shape
of `Paqbr84C3.cmProfile2_of_mixed84C3`'s hypothesis).  Forward is
the T2 clause of `CMProfile2`; backward is 84C3 (T1/exact/pure T2
unconditional). -/
theorem cmProfile2_iff_mixed85D3 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {A D : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr82D2.TilesWith A D) :
    (Paqbr83C3.CMProfile2 A (Paqbr84C3.selQ A) (Paqbr84C3.selR A) ∧
      Paqbr83C3.ExactPureProfile2 A (Paqbr84C3.selQ A)
        (Paqbr84C3.selR A)) ↔
    ∀ ξ : ZMod (q ^ b) × ZMod (r ^ c), ξ.1 ≠ 0 → ξ.2 ≠ 0 →
      (∃ i ∈ Paqbr84C3.selQ A, addOrderOf ξ.1 = q ^ i) →
      (∃ j ∈ Paqbr84C3.selR A, addOrderOf ξ.2 = r ^ j) →
      Paqbr83C3.fourier2 A ξ = 0 := by
  constructor
  · rintro ⟨hCM, -⟩ ξ hξ1 hξ2 hsel1 hsel2
    exact hCM.2.2.2 ξ (fun h0 => hξ1 (by rw [h0]; rfl))
      (Or.inr hsel1) (Or.inr hsel2)
  · intro hMixed
    exact Paqbr84C3.cmProfile2_of_mixed84C3 hq hr hqr h hMixed

/-- **Adapter D1 + this line → `hTileCM`.**  The exact `hTileCM`
input shape of `Paqbr84D2.paqbr_cyclic_iff_conditional84D2`,
proved from the single named mixed T2 hypothesis `hMixed`
(verbatim `Paqbr84C3.tileCM_of_mixed84C3` shape; distinct primes
including `2`, arbitrary exponents). -/
theorem hTileCM_of_mixed85D3 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (hMixed : ∀ A D : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      Paqbr82D2.TilesWith A D →
      ∀ ξ : ZMod (q ^ b) × ZMod (r ^ c), ξ.1 ≠ 0 → ξ.2 ≠ 0 →
        (∃ i ∈ Paqbr84C3.selQ A, addOrderOf ξ.1 = q ^ i) →
        (∃ j ∈ Paqbr84C3.selR A, addOrderOf ξ.2 = r ^ j) →
        Paqbr83C3.fourier2 A ξ = 0) :
    ∀ A : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      (∃ D, Paqbr82D2.TilesWith A D) →
      ∃ I J, Paqbr83C3.CMProfile2 A I J ∧
        Paqbr83C3.ExactPureProfile2 A I J :=
  fun A hA => Paqbr84C3.tileCM_of_mixed84C3 hq hr hqr hMixed A hA

/-- Converse: the `hTileCM` endpoint shape implies `hMixed`
verbatim.  The exact pure profile forces `I = selQ A`,
`J = selR A`, and the T2 clause of `CMProfile2` is then exactly
the mixed vanishing.  So `hMixed` packages no more than the
endpoint it replaces. -/
theorem mixed_of_hTileCM85D3 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hTileCM : ∀ A : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      (∃ D, Paqbr82D2.TilesWith A D) →
      ∃ I J, Paqbr83C3.CMProfile2 A I J ∧
        Paqbr83C3.ExactPureProfile2 A I J) :
    ∀ A D : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      Paqbr82D2.TilesWith A D →
      ∀ ξ : ZMod (q ^ b) × ZMod (r ^ c), ξ.1 ≠ 0 → ξ.2 ≠ 0 →
        (∃ i ∈ Paqbr84C3.selQ A, addOrderOf ξ.1 = q ^ i) →
        (∃ j ∈ Paqbr84C3.selR A, addOrderOf ξ.2 = r ^ j) →
        Paqbr83C3.fourier2 A ξ = 0 := by
  intro A D h ξ hξ1 hξ2 hsel1 hsel2
  obtain ⟨I, J, hCM, hExact⟩ := hTileCM A ⟨D, h⟩
  have hI : I = Paqbr84C3.selQ A := by
    ext i
    constructor
    · intro hi
      obtain ⟨hi1, hib⟩ := Finset.mem_Icc.mp (hCM.1 hi)
      exact Paqbr84C3.mem_selQ.mpr
        ⟨hi1, hib, (hExact.1 i hi1 hib).mpr hi⟩
    · intro hi
      obtain ⟨hi1, hib, hpure⟩ := Paqbr84C3.mem_selQ.mp hi
      exact (hExact.1 i hi1 hib).mp hpure
  have hJ : J = Paqbr84C3.selR A := by
    ext j
    constructor
    · intro hj
      obtain ⟨hj1, hjc⟩ := Finset.mem_Icc.mp (hCM.2.1 hj)
      exact Paqbr84C3.mem_selR.mpr
        ⟨hj1, hjc, (hExact.2 j hj1 hjc).mpr hj⟩
    · intro hj
      obtain ⟨hj1, hjc, hpure⟩ := Paqbr84C3.mem_selR.mp hj
      exact (hExact.2 j hj1 hjc).mp hpure
  subst hI
  subst hJ
  exact hCM.2.2.2 ξ (fun h0 => hξ1 (by rw [h0]; rfl))
    (Or.inr hsel1) (Or.inr hsel2)

/-- **Global exact residual:** given 84C3's unconditional
T1/exact/partition, the two-primary tiling⇒CM endpoint `hTileCM`
is equivalent to the mixed T2 statement `hMixed`.  This is the
precise remaining lemma for the D1 line; neither side is proved
unconditionally here. -/
theorem tileCM_iff_mixed85D3 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) :
    (∀ A : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      (∃ D, Paqbr82D2.TilesWith A D) →
      ∃ I J, Paqbr83C3.CMProfile2 A I J ∧
        Paqbr83C3.ExactPureProfile2 A I J) ↔
    ∀ A D : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      Paqbr82D2.TilesWith A D →
      ∀ ξ : ZMod (q ^ b) × ZMod (r ^ c), ξ.1 ≠ 0 → ξ.2 ≠ 0 →
        (∃ i ∈ Paqbr84C3.selQ A, addOrderOf ξ.1 = q ^ i) →
        (∃ j ∈ Paqbr84C3.selR A, addOrderOf ξ.2 = r ^ j) →
        Paqbr83C3.fourier2 A ξ = 0 :=
  ⟨mixed_of_hTileCM85D3, hTileCM_of_mixed85D3 hq hr hqr⟩

/-- Both shores of an actual tiling are CM with complementary
exact selected profiles, from `hMixed` alone (the complement
shore uses the symmetric tiling). -/
theorem tileCM_both_of_mixed85D3 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (hMixed : ∀ A D : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      Paqbr82D2.TilesWith A D →
      ∀ ξ : ZMod (q ^ b) × ZMod (r ^ c), ξ.1 ≠ 0 → ξ.2 ≠ 0 →
        (∃ i ∈ Paqbr84C3.selQ A, addOrderOf ξ.1 = q ^ i) →
        (∃ j ∈ Paqbr84C3.selR A, addOrderOf ξ.2 = r ^ j) →
        Paqbr83C3.fourier2 A ξ = 0)
    {A D : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr82D2.TilesWith A D) :
    (Paqbr83C3.CMProfile2 A (Paqbr84C3.selQ A) (Paqbr84C3.selR A) ∧
      Paqbr83C3.ExactPureProfile2 A (Paqbr84C3.selQ A)
        (Paqbr84C3.selR A)) ∧
    Paqbr83C3.CMProfile2 D (Finset.Icc 1 b \ Paqbr84C3.selQ A)
        (Finset.Icc 1 c \ Paqbr84C3.selR A) ∧
      Paqbr83C3.ExactPureProfile2 D (Finset.Icc 1 b \ Paqbr84C3.selQ A)
        (Finset.Icc 1 c \ Paqbr84C3.selR A) := by
  have hA := Paqbr84C3.cmProfile2_of_mixed84C3 hq hr hqr h
    (hMixed A D h)
  have hD := Paqbr84C3.cmProfile2_of_mixed84C3 hq hr hqr
    (Paqbr84D2.tilesWith_symm h)
    (hMixed D A (Paqbr84D2.tilesWith_symm h))
  rw [selQ_compl85D3 hq hr hqr h, selR_compl85D3 hq hr hqr h] at hD
  exact ⟨hA, hD⟩

/-! ## (2) Top reconciliation: 84D2 inputs ← Batch85 lines -/

/-- Combined two-primary endpoint (84A2 shape) from the two true
remaining endpoints: `hTwoPrimary` (D2, spectral⇒tile) and
`hMixed` (D1, mixed T2), via `hTileCM_of_mixed85D3` and
`Paqbr84A2.twoPrimaryCM_of_twoPrimary_tileCM84A2`. -/
theorem twoPrimaryCM_of_endpoints85D3 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (hTwoPrimary : ∀ A B : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      Paqbr83C3.SpectralPair2 A B →
      (∃ D, Paqbr82D2.TilesWith A D) ∧
        ∃ D, Paqbr82D2.TilesWith B D)
    (hMixed : ∀ A D : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      Paqbr82D2.TilesWith A D →
      ∀ ξ : ZMod (q ^ b) × ZMod (r ^ c), ξ.1 ≠ 0 → ξ.2 ≠ 0 →
        (∃ i ∈ Paqbr84C3.selQ A, addOrderOf ξ.1 = q ^ i) →
        (∃ j ∈ Paqbr84C3.selR A, addOrderOf ξ.2 = r ^ j) →
        Paqbr83C3.fourier2 A ξ = 0) :
    ∀ A B : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      Paqbr83C3.SpectralPair2 A B →
      ∃ (D : Finset (ZMod (q ^ b) × ZMod (r ^ c))) (I J : Finset ℕ),
        Paqbr82D2.TilesWith B D ∧ Paqbr83C3.CMProfile2 B I J ∧
          Paqbr83C3.ExactPureProfile2 B I J :=
  Paqbr84A2.twoPrimaryCM_of_twoPrimary_tileCM84A2 hTwoPrimary
    (hTileCM_of_mixed85D3 hq hr hqr hMixed)

/-- **Literal PAQBR iff, Batch85 D3 conditional assembly.**
`Paqbr84D2.paqbr_cyclic_iff_conditional84D2` with its `hTileCM`
input discharged here from `hMixed` (D1 line; 84C3 T1/exact/
partition unconditional).  Remaining inputs, each verbatim in
its 84D2 shape and named by its supplying Batch85 line:
`hTwoPrimary` (D2, true two-primary spectral⇒tile endpoint),
`hMixed` (D1, mixed T2), `hP4` (A3, common complement),
`hChartsOrTile` (B2, P5/P3 chart-or-tile), `hR1` (C1, terminal
R1 data).  Once A3/B2/C1 deliver unconditionally, only
`hTwoPrimary` and `hMixed` remain.  **Conditional** — not an
unconditional top, and no input is packaged in a new supply
`Prop`. -/
theorem paqbr_cyclic_iff_conditional85D3 {p q r a b : ℕ}
    [NeZero (p ^ a)] [NeZero (q ^ b)] [NeZero r]
    [NeZero (p ^ a * q ^ b * r)]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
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
        Paqbr83C3.fourier2 A ξ = 0)
    (hP4 : ∀ (A : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
        (IA JA : Finset ℕ), Paqbr83C3.CMProfile2 A IA JA →
      ∃ D IB JB, ∀ B : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
        Paqbr83C3.SpectralPair2 A B → Paqbr82D2.TilesWith B D ∧
          Paqbr83C3.CMProfile2 B IB JB ∧
          Paqbr83C3.ExactPureProfile2 B IB JB)
    (hChartsOrTile :
      ∀ X Y : Finset (ZMod r × (ZMod (p ^ a) × ZMod (q ^ b))),
        Paqbr83C3.SpectralPair3 X Y → X.Nonempty →
        (∀ l j : ZMod r,
          Paqbr83C3.SpectralPair2 (Paqbr83C3.chartOf X l)
            (Paqbr83C3.chartOf Y j)) ∨
        ∃ D, Paqbr82D2.TilesWith X D)
    (hR1 :
      ∀ X : Finset (ZMod r × (ZMod (p ^ a) × ZMod (q ^ b))),
        X.Nonempty → (∃ D, Paqbr82D2.TilesWith X D) →
        ∃ (E C : ZMod r → Finset (ZMod (p ^ a) × ZMod (q ^ b)))
          (D : Finset (ZMod (p ^ a) × ZMod (q ^ b))),
          (X = Paqbr82D2.chartSet E ∨ X = Paqbr82D2.chartSet C) ∧
          (∀ i i', i ≠ i' → Disjoint (E i) (E i')) ∧
          D = Finset.univ.biUnion E ∧
          ∀ j, Paqbr82D2.TilesWith D (C j)) :
    ∀ X : Finset (ZMod (p ^ a * q ^ b * r)), X.Nonempty →
      ((∃ Y, Y.Nonempty ∧ Paqbr83C3.CyclicSpectralPair X Y) ↔
        ∃ D, Paqbr82D2.TilesWith X D) :=
  Paqbr84D2.paqbr_cyclic_iff_conditional84D2 hp hq hr hpq hpr hqr
    hTwoPrimary (hTileCM_of_mixed85D3 hp hq hpq hMixed) hP4
    hChartsOrTile hR1

/-- Branch-shape variant: `hChartsOrTile` itself is assembled
here (84A2) from the P5 chart conclusion `hP5` (B2 line), the P3
graph conclusion `hP3`, and the combined endpoint built from
`hTwoPrimary` + `hMixed`.  Remaining inputs: `hTwoPrimary`,
`hMixed`, `hP4` (A3), `hP5`, `hP3`, `hR1` (C1).  Conditional. -/
theorem paqbr_cyclic_iff_of_branches85D3 {p q r a b : ℕ}
    [NeZero (p ^ a)] [NeZero (q ^ b)] [NeZero r]
    [NeZero (p ^ a * q ^ b * r)]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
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
        Paqbr83C3.fourier2 A ξ = 0)
    (hP4 : ∀ (A : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
        (IA JA : Finset ℕ), Paqbr83C3.CMProfile2 A IA JA →
      ∃ D IB JB, ∀ B : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
        Paqbr83C3.SpectralPair2 A B → Paqbr82D2.TilesWith B D ∧
          Paqbr83C3.CMProfile2 B IB JB ∧
          Paqbr83C3.ExactPureProfile2 B IB JB)
    (hP5 : ∀ X Y : Finset (ZMod r × (ZMod (p ^ a) × ZMod (q ^ b))),
      Paqbr83C3.SpectralPair3 X Y → X.Nonempty → r ∣ X.card →
      ∀ l j : ZMod r,
        Paqbr83C3.SpectralPair2 (Paqbr83C3.chartOf X l)
          (Paqbr83C3.chartOf Y j))
    (hP3 : ∀ X Y : Finset (ZMod r × (ZMod (p ^ a) × ZMod (q ^ b))),
      Paqbr83C3.SpectralPair3 X Y → X.Nonempty → ¬ r ∣ X.card →
      (∀ x ∈ X, ∀ y ∈ X, x.2 = y.2 → x = y)
        ∧ Paqbr83C3.SpectralPair2 (X.image Prod.snd)
            (Y.image Prod.snd))
    (hR1 :
      ∀ X : Finset (ZMod r × (ZMod (p ^ a) × ZMod (q ^ b))),
        X.Nonempty → (∃ D, Paqbr82D2.TilesWith X D) →
        ∃ (E C : ZMod r → Finset (ZMod (p ^ a) × ZMod (q ^ b)))
          (D : Finset (ZMod (p ^ a) × ZMod (q ^ b))),
          (X = Paqbr82D2.chartSet E ∨ X = Paqbr82D2.chartSet C) ∧
          (∀ i i', i ≠ i' → Disjoint (E i) (E i')) ∧
          D = Finset.univ.biUnion E ∧
          ∀ j, Paqbr82D2.TilesWith D (C j)) :
    ∀ X : Finset (ZMod (p ^ a * q ^ b * r)), X.Nonempty →
      ((∃ Y, Y.Nonempty ∧ Paqbr83C3.CyclicSpectralPair X Y) ↔
        ∃ D, Paqbr82D2.TilesWith X D) :=
  paqbr_cyclic_iff_conditional85D3 hp hq hr hpq hpr hqr
    hTwoPrimary hMixed hP4
    (Paqbr84A2.hChartsOrTile_of_dvd_branches84A2 hP5 hP3
      (twoPrimaryCM_of_endpoints85D3 hp hq hpq hTwoPrimary hMixed))
    hR1

/-! ## Literal tests (small primes, genuine calls) -/

/-- Complement profile computed literally: for the 84C3 tiling
`{(0,0),(1,0)} ⊕ {(0,0),(0,1),(0,2)}` in `ZMod 2 × ZMod 3`
(including prime `2`), the complement shore selects exactly
`{1}` on the `3`-axis, via `selR_compl85D3` and
`Paqbr84C3.example_selR_empty84C3`. -/
theorem example_selR_compl85D3 :
    Paqbr84C3.selR
        ({(0, 0), (0, 1), (0, 2)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1)))
      = {1} := by
  rw [selR_compl85D3 (by norm_num) (by norm_num) (by norm_num)
    Paqbr84C3.example_tiles84C3, Paqbr84C3.example_selR_empty84C3]
  decide

/-- The `hTileCM` adapter at literal primes `2, 3` (exponents
`2, 1`): `hMixed` in, exact 84D2 `hTileCM` shape out. -/
theorem example_hTileCM85D3
    (hMixed : ∀ A D : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1)),
      Paqbr82D2.TilesWith A D →
      ∀ ξ : ZMod (2 ^ 2) × ZMod (3 ^ 1), ξ.1 ≠ 0 → ξ.2 ≠ 0 →
        (∃ i ∈ Paqbr84C3.selQ A, addOrderOf ξ.1 = 2 ^ i) →
        (∃ j ∈ Paqbr84C3.selR A, addOrderOf ξ.2 = 3 ^ j) →
        Paqbr83C3.fourier2 A ξ = 0) :
    ∀ A : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1)),
      (∃ D, Paqbr82D2.TilesWith A D) →
      ∃ I J, Paqbr83C3.CMProfile2 A I J ∧
        Paqbr83C3.ExactPureProfile2 A I J :=
  hTileCM_of_mixed85D3 (by norm_num) (by norm_num) (by norm_num)
    hMixed

/-- Literal top at `p = 2, q = 3, r = 5, a = b = 1`
(`ZMod (2 * 3 * 5)`): the five named inputs in, the literal
spectral ⇔ tile iff out, genuinely calling
`paqbr_cyclic_iff_conditional85D3`. -/
theorem example_top85D3
    (hTwoPrimary :
      ∀ A B : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1)),
        Paqbr83C3.SpectralPair2 A B →
        (∃ D, Paqbr82D2.TilesWith A D) ∧
          ∃ D, Paqbr82D2.TilesWith B D)
    (hMixed : ∀ A D : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1)),
      Paqbr82D2.TilesWith A D →
      ∀ ξ : ZMod (2 ^ 1) × ZMod (3 ^ 1), ξ.1 ≠ 0 → ξ.2 ≠ 0 →
        (∃ i ∈ Paqbr84C3.selQ A, addOrderOf ξ.1 = 2 ^ i) →
        (∃ j ∈ Paqbr84C3.selR A, addOrderOf ξ.2 = 3 ^ j) →
        Paqbr83C3.fourier2 A ξ = 0)
    (hP4 : ∀ (A : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1)))
        (IA JA : Finset ℕ), Paqbr83C3.CMProfile2 A IA JA →
      ∃ D IB JB, ∀ B : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1)),
        Paqbr83C3.SpectralPair2 A B → Paqbr82D2.TilesWith B D ∧
          Paqbr83C3.CMProfile2 B IB JB ∧
          Paqbr83C3.ExactPureProfile2 B IB JB)
    (hChartsOrTile :
      ∀ X Y : Finset (ZMod 5 × (ZMod (2 ^ 1) × ZMod (3 ^ 1))),
        Paqbr83C3.SpectralPair3 X Y → X.Nonempty →
        (∀ l j : ZMod 5,
          Paqbr83C3.SpectralPair2 (Paqbr83C3.chartOf X l)
            (Paqbr83C3.chartOf Y j)) ∨
        ∃ D, Paqbr82D2.TilesWith X D)
    (hR1 :
      ∀ X : Finset (ZMod 5 × (ZMod (2 ^ 1) × ZMod (3 ^ 1))),
        X.Nonempty → (∃ D, Paqbr82D2.TilesWith X D) →
        ∃ (E C : ZMod 5 → Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1)))
          (D : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))),
          (X = Paqbr82D2.chartSet E ∨ X = Paqbr82D2.chartSet C) ∧
          (∀ i i', i ≠ i' → Disjoint (E i) (E i')) ∧
          D = Finset.univ.biUnion E ∧
          ∀ j, Paqbr82D2.TilesWith D (C j)) :
    ∀ X : Finset (ZMod (2 ^ 1 * 3 ^ 1 * 5)), X.Nonempty →
      ((∃ Y, Y.Nonempty ∧ Paqbr83C3.CyclicSpectralPair X Y) ↔
        ∃ D, Paqbr82D2.TilesWith X D) :=
  paqbr_cyclic_iff_conditional85D3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hTwoPrimary hMixed hP4 hChartsOrTile hR1

#check @selQ_compl85D3
#check @selR_compl85D3
#check @cmProfile2_iff_mixed85D3
#check @hTileCM_of_mixed85D3
#check @mixed_of_hTileCM85D3
#check @tileCM_iff_mixed85D3
#check @tileCM_both_of_mixed85D3
#check @twoPrimaryCM_of_endpoints85D3
#check @paqbr_cyclic_iff_conditional85D3
#check @paqbr_cyclic_iff_of_branches85D3
#check @example_selR_compl85D3
#check @example_hTileCM85D3
#check @example_top85D3

#print axioms selQ_compl85D3
#print axioms selR_compl85D3
#print axioms cmProfile2_iff_mixed85D3
#print axioms hTileCM_of_mixed85D3
#print axioms mixed_of_hTileCM85D3
#print axioms tileCM_iff_mixed85D3
#print axioms tileCM_both_of_mixed85D3
#print axioms twoPrimaryCM_of_endpoints85D3
#print axioms paqbr_cyclic_iff_conditional85D3
#print axioms paqbr_cyclic_iff_of_branches85D3
#print axioms example_selR_compl85D3
#print axioms example_hTileCM85D3
#print axioms example_top85D3

end Paqbr85D3
