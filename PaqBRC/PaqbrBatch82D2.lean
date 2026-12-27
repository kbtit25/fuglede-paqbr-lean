module

public import Mathlib

@[expose] public section

namespace Paqbr82D2

/-!
# Batch82 D2: P0 reverse / P6 common-complement lift — actual interfaces

Audit summary (repo `square/`, legacy non-module files; read-only grep,
2026-12-27).  This file is self-contained (Mathlib only) and does **not**
import or reprove any of the audited theorems; it formalizes only the
abstract §6 lift kernel stated below.

## P0 reverse audit (tiling ⇒ spectral)

* `PaqBRC.SquareBatch79C2.cyclic_tiles_reverse79`
  (`square/PaqBRC/SquareBatch79C2.lean`, legacy): three distinct primes
  `p q r`, nonempty `X : Finset (ZMod (p^2*q^2*r^2))`,
  `ReflectDigit.Tiles X → ∃ Y, Y.Nonempty ∧
  CRTBridge.IsCyclicSpectralPair X Y`.  **Square-only** (exponents
  exactly `(2,2,2)`); it is the reverse half of
  `cyclic_spectral_iff_tiles79`, not a general cyclic theorem.
* `PaqBRC.SquareBatch62C2.square_reverse_62`
  (`square/PaqBRC/SquareBatch62C2.lean`, legacy): same three-square
  scope in CRT form `Sq p q r = ZMod (p^2) × ZMod (q^2) × ZMod (r^2)`,
  `SquareMissing.TilesG X → ∃ Y, Y.Nonempty ∧ IsSpectralPair X Y`.
* `PaqBRC.SplittingHardCore.thresholdTilingSpectral_proved`
  (`square/PaqBRC/SplittingHardCore.lean`, legacy, **not** imported by
  `square/PaqBRC.lean`): proves `ThresholdTilingSpectral`, i.e. tiling
  ⇒ spectral in `CRTBox.Crt p q r a b c` only under the ordering
  `p < q < r`, `0 < a,b,c` and the large-prime threshold
  `p^(a-1) * q^(b-1) < r`.  PAQBR (`C_s × C_(q^b) × C_(r^c)`, `s` odd
  of exponent one, no threshold, `p = 2` allowed in the ordered form)
  is **not** covered: e.g. exponents `(1,b,c)` with the exponent-one
  prime smallest give threshold `q^(b-1) < r`, which fails in general.
* `PaqBRC.ReverseDirection` (`square/PaqBRC/ReverseDirection.lean`,
  legacy) contains general three-axis pieces
  (`isSpectralPair_iff_fourier`, `exists_complement_of_tiles`,
  `card_dvd_of_tiles`, digit spectrum from `FiniteT1 + FiniteT2`), but
  its assembled reverse theorems are conditional on the (T1)/(T2)
  necessity gaps, and the old `FiniteT2` there is unsatisfiable
  (deprecated in-file); `SongWangTwoPrime` is a declared `Prop`, not a
  proof.  No Hu–Li–Wang–Wang–Wu–Zhu general cyclic tiling⇒spectral
  theorem (paper §0, ref. [3], arXiv:2609.14026v2) exists in the repo:
  that input remains an external published-preprint citation, and the
  Lean reverse for PAQBR is therefore **not** currently covered.

## P6 common-complement audit

* `PaqBRC.SquareBatch71A1.mate_common_complement71` /
  `mate_reflected_cm71` (`square/PaqBRC/SquareBatch71A1.lean`, legacy):
  two-prime arbitrary exponents `a b` with third axis exponent `0`
  (`CRTBox.Crt p q r a b 0`, `r` a dummy prime distinct from `p q`):
  a CM source `X` (`CM65 X`) and a genuine spectral mate `B`
  (`IsSpectralPair X B`) share the single canonical complement
  `dBox65 X`, with `TilesWith B ↑(dBox65 X)`, unique representation,
  `CM65 B` and reflected selected profiles.  This is the actual P4
  dependency; it does **not** itself lift across the extra `C_s` axis.
* `PaqBRC.ComplementLift.tiles_of_canonical_complement_lift`
  (`square/PaqBRC/ComplementLift.lean`, legacy) is a different lift:
  deleting one base-`p` digit `d ≤ B` in `ZMod (p^(B+1))`, under
  digit-evidence and shift-invariance hypotheses.  It is not the §6
  `D_H × {0}` common-complement lift across `C_s × H`.
* Missing for §6 in Lean: (i) the abstract product lift proved here;
  (ii) wiring `mate_reflected_cm71`'s `dBox65` complement (CRT
  three-axis form, third exponent `0`) to the horizontal group
  `H = C_(q^b) × C_(r^c)` and to every chart `X_i` being a genuine mate
  of one fixed `Y_0` (that is P5 output, not D2); (iii) the CM
  conclusion for `X` in `C_s × H` (Fourier zeros of the digitbox
  complement, pure `s` zero from equal chart sizes, `s ∤ m`, T1) —
  none of that is claimed here.

## What is proved here

The literal abstract kernel of paper §6, first paragraph: if every
chart `X_i ⊆ H` tiles `H` with the **same** complement `D`, then the
assembled set `{(i, x) | x ∈ X_i} ⊆ S × H` tiles `S × H` with the
zero-slice complement `{(0, d) | d ∈ D}` (the paper's `D_H × {0}` with
the `S = C_s` coordinate written first), with unique representation;
and conversely.  Plus the cardinality consequences used around it
(tiling ⇒ cardinal product / divisibility; common complement ⇒ equal
chart sizes).  No spectral, CM, or prime hypothesis is used or claimed.
-/

/-- Actual translational tiling with a named finite complement:
every group element is uniquely `x + d`.  Same shape as the legacy
`SquareMissing.TilesWith`, with the complement a `Finset`. -/
def TilesWith {G : Type*} [AddCommGroup G] (X D : Finset G) : Prop :=
  ∀ z : G, ∃! a : X × D, a.1.val + a.2.val = z

/-- The assembled chart set `{(i, x) | i ∈ S, x ∈ X_i} ⊆ S × H`. -/
def chartSet {S H : Type*} [Fintype S] [DecidableEq S] [DecidableEq H]
    (Xi : S → Finset H) : Finset (S × H) :=
  Finset.univ.biUnion (fun i => (Xi i).image (Prod.mk i))

/-- The zero-slice complement `{(0, d) | d ∈ D} ⊆ S × H`
(paper §6: `D_H × {0}`, `S`-coordinate first). -/
def zeroSlice {S H : Type*} [Zero S] [DecidableEq S] [DecidableEq H]
    (D : Finset H) : Finset (S × H) :=
  D.image (fun d => (0, d))

theorem mem_chartSet {S H : Type*} [Fintype S] [DecidableEq S]
    [DecidableEq H] {Xi : S → Finset H} {i : S} {x : H} :
    (i, x) ∈ chartSet Xi ↔ x ∈ Xi i := by
  simp only [chartSet, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨j, x', hx', rfl, rfl⟩
    exact hx'
  · intro hx
    exact ⟨i, x, hx, rfl, rfl⟩

theorem mem_zeroSlice {S H : Type*} [Zero S] [DecidableEq S]
    [DecidableEq H] {D : Finset H} {i : S} {d : H} :
    (i, d) ∈ zeroSlice D ↔ i = 0 ∧ d ∈ D := by
  simp only [zeroSlice, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨d', hd', rfl, rfl⟩
    exact ⟨rfl, hd'⟩
  · rintro ⟨rfl, hd⟩
    exact ⟨d, hd, rfl, rfl⟩

/-- **§6 common-complement lift (forward).**  If every chart `X_i`
tiles `H` with the same complement `D`, the assembled chart set tiles
`S × H` with the zero-slice complement `{(0, d) | d ∈ D}`, uniquely. -/
theorem common_complement_lift {S H : Type*} [AddCommGroup S]
    [AddCommGroup H] [Fintype S] [DecidableEq S] [DecidableEq H]
    {Xi : S → Finset H} {D : Finset H}
    (h : ∀ i : S, TilesWith (Xi i) D) :
    TilesWith (chartSet Xi) (zeroSlice D) := by
  intro z
  obtain ⟨a, ha, huniq⟩ := h z.1 z.2
  refine ⟨(⟨(z.1, a.1.val), mem_chartSet.mpr a.1.property⟩,
    ⟨(0, a.2.val), mem_zeroSlice.mpr ⟨rfl, a.2.property⟩⟩), ?_, ?_⟩
  · show (z.1, a.1.val) + (0, a.2.val) = z
    rw [Prod.ext_iff]
    exact ⟨add_zero z.1, ha⟩
  · rintro ⟨⟨⟨j, x⟩, hxj⟩, ⟨⟨k, d⟩, hkd⟩⟩ hb
    rw [mem_chartSet] at hxj
    rw [mem_zeroSlice] at hkd
    obtain ⟨rfl, hd⟩ := hkd
    have hj : j = z.1 := by
      have := congrArg Prod.fst hb
      simpa using this
    have hsum : x + d = z.2 := by
      have := congrArg Prod.snd hb
      simpa using this
    subst hj
    have heq := huniq (⟨x, hxj⟩, ⟨d, hd⟩) hsum
    have hx : x = a.1.val := congrArg (fun b : Xi z.1 × D => b.1.val) heq
    have hd' : d = a.2.val := congrArg (fun b : Xi z.1 × D => b.2.val) heq
    subst hx; subst hd'
    rfl

/-- **§6 common-complement lift (converse).**  If the assembled chart
set tiles `S × H` with the zero-slice complement, every chart `X_i`
tiles `H` with `D`.  Together with `common_complement_lift` this pins
the exact interface: no chartwise hypothesis is lost or added. -/
theorem tilesWith_chart_of_lift {S H : Type*} [AddCommGroup S]
    [AddCommGroup H] [Fintype S] [DecidableEq S] [DecidableEq H]
    {Xi : S → Finset H} {D : Finset H}
    (h : TilesWith (chartSet Xi) (zeroSlice D)) (i : S) :
    TilesWith (Xi i) D := by
  intro t
  obtain ⟨a, ha, huniq⟩ := h (i, t)
  obtain ⟨⟨⟨j, x⟩, hxj⟩, ⟨⟨k, d⟩, hkd⟩⟩ := a
  rw [mem_chartSet] at hxj
  rw [mem_zeroSlice] at hkd
  obtain ⟨rfl, hd⟩ := hkd
  have hj : j = i := by
    have := congrArg Prod.fst ha
    simpa using this
  have hsum : x + d = t := by
    have := congrArg Prod.snd ha
    simpa using this
  rw [hj] at hxj
  refine ⟨(⟨x, hxj⟩, ⟨d, hd⟩), hsum, ?_⟩
  rintro ⟨⟨x', hx'⟩, ⟨d', hd'⟩⟩ hb
  have heq := huniq
    (⟨(i, x'), mem_chartSet.mpr hx'⟩,
      ⟨(0, d'), mem_zeroSlice.mpr ⟨rfl, hd'⟩⟩)
    (by show (i, x') + (0, d') = (i, t)
        rw [Prod.ext_iff]
        exact ⟨add_zero i, hb⟩)
  have hx : x' = x := by
    have := congrArg
      (fun b : chartSet Xi × zeroSlice D => b.1.val.2) heq
    simpa using this
  have hd'' : d' = d := by
    have := congrArg
      (fun b : chartSet Xi × zeroSlice D => b.2.val.2) heq
    simpa using this
  subst hx; subst hd''
  rfl

/-- Exact §6 lift interface as an iff. -/
theorem tilesWith_chartSet_zeroSlice_iff {S H : Type*}
    [AddCommGroup S] [AddCommGroup H] [Fintype S] [DecidableEq S]
    [DecidableEq H] {Xi : S → Finset H} {D : Finset H} :
    TilesWith (chartSet Xi) (zeroSlice D) ↔
      ∀ i : S, TilesWith (Xi i) D :=
  ⟨fun h i => tilesWith_chart_of_lift h i, common_complement_lift⟩

/-- Tiling with a named complement forces the cardinal product. -/
theorem card_mul_of_tilesWith {G : Type*} [AddCommGroup G] [Fintype G]
    {X D : Finset G} (h : TilesWith X D) :
    X.card * D.card = Fintype.card G := by
  have hbij : Function.Bijective
      (fun a : X × D => a.1.val + a.2.val) := by
    constructor
    · intro a b hab
      obtain ⟨c, -, huniq⟩ := h (a.1.val + a.2.val)
      exact (huniq a rfl).trans (huniq b hab.symm).symm
    · intro z
      obtain ⟨a, ha, -⟩ := h z
      exact ⟨a, ha⟩
  calc X.card * D.card = Fintype.card (X × D) := by
        rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
    _ = Fintype.card G :=
        Fintype.card_congr (Equiv.ofBijective _ hbij)

/-- Consumer criterion: injectivity of the sum map plus the cardinal
product gives tiling with the named complement. -/
theorem tilesWith_of_injective_card {G : Type*} [AddCommGroup G]
    [Fintype G] {X D : Finset G}
    (hinj : Function.Injective
      (fun a : X × D => a.1.val + a.2.val))
    (hcard : X.card * D.card = Fintype.card G) :
    TilesWith X D := by
  have hcard' : Fintype.card (X × D) = Fintype.card G := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
    exact hcard
  have hbij := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj, hcard'⟩
  intro z
  obtain ⟨a, ha⟩ := hbij.surjective z
  exact ⟨a, ha, fun b hb => hbij.injective (hb.trans ha.symm)⟩

/-- Tiling ⇒ the tile's cardinality divides the group order. -/
theorem card_dvd_of_tilesWith {G : Type*} [AddCommGroup G] [Fintype G]
    {X D : Finset G} (h : TilesWith X D) :
    X.card ∣ Fintype.card G :=
  ⟨D.card, (card_mul_of_tilesWith h).symm⟩

/-- Cardinality of the assembled chart set is the sum of chart sizes. -/
theorem card_chartSet {S H : Type*} [Fintype S] [DecidableEq S]
    [DecidableEq H] (Xi : S → Finset H) :
    (chartSet Xi).card = ∑ i : S, (Xi i).card := by
  rw [chartSet, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun i _ =>
      Finset.card_image_of_injective _
        (fun a b hab => congrArg Prod.snd hab)
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro a ha hb
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, -, hxy⟩ := Finset.mem_image.mp hb
    exact hij (congrArg Prod.fst hxy.symm)

/-- The zero-slice complement has the same size as `D`. -/
theorem card_zeroSlice {S H : Type*} [Zero S] [DecidableEq S]
    [DecidableEq H] (D : Finset H) :
    (zeroSlice (S := S) D).card = D.card := by
  show (D.image (fun d => ((0 : S), d))).card = D.card
  exact Finset.card_image_of_injective _
    (fun a b hab => congrArg Prod.snd hab)

/-- A common nonempty complement forces equal tile sizes
(the §6 charts all have the same size `m`). -/
theorem card_eq_of_common_complement {G : Type*} [AddCommGroup G]
    [Fintype G] {X Y D : Finset G} (hX : TilesWith X D)
    (hY : TilesWith Y D) (hD : D.Nonempty) :
    X.card = Y.card := by
  have h1 := card_mul_of_tilesWith hX
  have h2 := card_mul_of_tilesWith hY
  exact Nat.eq_of_mul_eq_mul_right (Finset.card_pos.mpr hD)
    (h1.trans h2.symm)

/-- All charts sharing one nonempty complement have equal size. -/
theorem chart_card_eq_of_common {S H : Type*} [AddCommGroup H]
    [Fintype H] {Xi : S → Finset H} {D : Finset H}
    (h : ∀ i : S, TilesWith (Xi i) D) (hD : D.Nonempty)
    (i j : S) : (Xi i).card = (Xi j).card :=
  card_eq_of_common_complement (h i) (h j) hD

/-- Cardinal form of the §6 lift: `|X| · |D_H| = |S| · |H|`. -/
theorem common_lift_card_mul {S H : Type*} [AddCommGroup S]
    [AddCommGroup H] [Fintype S] [Fintype H] [DecidableEq S]
    [DecidableEq H] {Xi : S → Finset H} {D : Finset H}
    (h : ∀ i : S, TilesWith (Xi i) D) :
    (chartSet Xi).card * D.card =
      Fintype.card S * Fintype.card H := by
  have hmul := card_mul_of_tilesWith (common_complement_lift h)
  rwa [card_zeroSlice, Fintype.card_prod] at hmul

/-- If every chart has size `m`, the assembled set has size `|S| · m`
(the equal tag sizes of paper §6). -/
theorem chartSet_card_of_forall_card_eq {S H : Type*} [Fintype S]
    [DecidableEq S] [DecidableEq H] {Xi : S → Finset H} {m : ℕ}
    (h : ∀ i : S, (Xi i).card = m) :
    (chartSet Xi).card = Fintype.card S * m := by
  rw [card_chartSet, Finset.sum_congr rfl (fun i _ => h i),
    Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-! ## Regression example (genuine calls, varying charts)

`S = ZMod 3`, `H = ZMod 6`, common complement `D = {0, 1}`; charts
`{0,2,4}`, `{1,3,5}`, `{0,2,4}` each tile `ZMod 6` with `D`. -/

/-- Regression charts in `ZMod 6`, indexed by `ZMod 3`. -/
def exampleXi : ZMod 3 → Finset (ZMod 6) :=
  fun i => if i = 1 then {1, 3, 5} else {0, 2, 4}

/-- Regression common complement `{0, 1} ⊆ ZMod 6`. -/
def exampleD : Finset (ZMod 6) := {0, 1}

theorem example_charts_tile :
    ∀ i : ZMod 3, TilesWith (exampleXi i) exampleD := by
  intro i
  fin_cases i <;>
    · apply tilesWith_of_injective_card
      · decide
      · decide

/-- Regression: the lift theorem genuinely applied. -/
theorem example_lift :
    TilesWith (chartSet exampleXi) (zeroSlice exampleD) :=
  common_complement_lift example_charts_tile

/-- Regression: the converse genuinely applied at chart `1`. -/
theorem example_chart_one :
    TilesWith (exampleXi 1) exampleD :=
  tilesWith_chart_of_lift example_lift 1

/-- Regression: cardinalities via the proved card lemmas. -/
theorem example_cards :
    (chartSet exampleXi).card = 9 ∧
      (zeroSlice (S := ZMod 3) exampleD).card = 2 ∧
      (chartSet exampleXi).card ∣
        Fintype.card (ZMod 3 × ZMod 6) := by
  have hcard : ∀ i : ZMod 3, (exampleXi i).card = 3 := by
    intro i
    fin_cases i <;> decide
  refine ⟨?_, ?_, card_dvd_of_tilesWith example_lift⟩
  · rw [chartSet_card_of_forall_card_eq hcard]
    decide
  · rw [card_zeroSlice]
    decide

#check @common_complement_lift
#check @tilesWith_chart_of_lift
#check @tilesWith_chartSet_zeroSlice_iff
#check @card_mul_of_tilesWith
#check @card_dvd_of_tilesWith
#check @card_eq_of_common_complement
#check @common_lift_card_mul
#check @example_lift

#print axioms common_complement_lift
#print axioms tilesWith_chart_of_lift
#print axioms tilesWith_chartSet_zeroSlice_iff
#print axioms card_mul_of_tilesWith
#print axioms card_dvd_of_tilesWith
#print axioms card_eq_of_common_complement
#print axioms chart_card_eq_of_common
#print axioms common_lift_card_mul
#print axioms chartSet_card_of_forall_card_eq
#print axioms example_lift
#print axioms example_cards

end Paqbr82D2
