module

public import Mathlib
public import PaqBRC.PaqbrBatch84C3
public import PaqBRC.PaqbrBatch85D3
public import PaqBRC.UyarCyclic.MixedZeros

@[expose] public section

namespace Paqbr86B3

open Finset

/-!
# Batch86 B3: audit of existing compiled two-primary tiling ⇒ CM/T2
# theorems, and the definition bridge discharging `hMixed`

Dispatch: `coordination/BATCH86.md` §B.  Goal shape (verbatim the
`hMixed` hypothesis of `Paqbr84C3.tileCM_of_mixed84C3` /
`Paqbr85D3.hTileCM_of_mixed85D3`): distinct primes `q r` (either may
be `2`), arbitrary exponents `b c`, actual product tiling
`Paqbr82D2.TilesWith A D` in `ZMod (q^b) × ZMod (r^c)`, frequency
`ξ` with both coordinates nonzero and axis orders `q^i`, `r^j` at
levels `i ∈ selQ A`, `j ∈ selR A` selected by the first shore;
conclusion `fourier2 A ξ = 0`.  Both shores are covered by applying
the same statement with `A`/`D` swapped (tiling is symmetric), and
`tileCM_both86B3` below records both shores at once.

## Audit table (existing compiled candidates)

1. **`FugledeCyclic.two_prime_mixed`** (`PaqBRC/UyarCyclic/MixedZeros.lean`,
   module-native; dependency closure 15 modules:
   Defs, Pairing, Digits, Tiling, Cyclotomic, Orders, Partition,
   Reduction, Weighted, Dilation, Subgroup, LowerTiles,
   TwoPrimeStructure, PureTransfer, MixedZeros).
   Exact signature:
   `(hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hN : N ∣ p^n * q^a) :
   MixedRule N (p^n) (q^a)`, where
   `MixedRule N P Q := ∀ A D : Finset (ZMod N), TilesWith N A D →
   ∀ y : ZMod N, y ≠ 0 → (∑ d ∈ D, charPair N d (P • y)) ≠ 0 →
   (∑ d ∈ D, charPair N d (Q • y)) ≠ 0 → ∑ x ∈ A, charPair N x y = 0`
   with `FugledeCyclic.TilesWith N A D` = both shores nonempty +
   unique representation, and
   `charPair N x y = ZMod.stdAddChar (x * y)` (`charPair_std`).
   Scope: arbitrary distinct primes incl. `2`, arbitrary exponents
   (indeed any `N ∣ p^n * q^a`), both shores symmetric, no selected
   structure assumed — the two hypotheses are exactly partner-shore
   nonvanishing at the two pure-component multiples `p^n • y`,
   `q^a • y`.  **This is literally equivalent in strength to the
   mixed T2 residual once the pure partition (84C3) supplies the
   two nonvanishings**, and it is the theorem bridged below.
   It was missed by the Batch84 C3 / Batch85 D1 audits because the
   UyarCyclic tree lives in the square project, not in the paqbr
   module set; it is module-native and imports cleanly.
   Integration note: staging this file requires also staging the
   15 UyarCyclic closure modules above, unchanged, under
   `PaqBRC/UyarCyclic/`; no other square-tree file is needed.

2. **`SquareBatch65A1.cm65_of_tiles`** / **`SquareBatch62C2.tilingT2_60_unconditional62`**
   (legacy square tree): mathematically stronger (three distinct
   primes, arbitrary exponents incl. `0` and `2`, `CRTBox.Tiles X →
   CM65 X = FiniteT1 X ∧ FiniteT2' X`; general-`N` polynomial T2).
   Gap is purely interface: non-module files (`import
   PaqBRC.SquareBatch64A1` etc., no `module` header) in a legacy
   closure of hundreds of files, with `CRTBox.Crt`/`FiniteT2'`
   definitions; a module-native paqbr file cannot import them.
   Not used; no wrapper faked.

3. **`SquareBatch71A1.mate_reflected_cm71`** (legacy): assumes
   `CM65 X` and a spectral mate `IsSpectralPair X B` in
   `CRTBox.Crt p q r a b 0`, concludes reflected CM for the mate.
   Gap: CM of the source is assumed, the shore is a spectral mate
   not an arbitrary tiling shore, and it is legacy/non-module.
   Not a tiling ⇒ CM endpoint.  Not used.

4. **`FugledeP2Q2R.twoSquareMixedFlags_of_tiles`**
   (`PaqBRC/SmallPackV2/BoundedTwoSquareNecessity.lean`,
   module-native): distinct primes, but exponents are exactly
   `2, 2` (`A : Finset (ZMod (P^2 * Q^2))`, flags only for
   `i, j ≤ 2`, mask-polynomial divisibility form).  Gap: square-only
   exponents; does not cover arbitrary `b c`.  Not used, and not
   relabelled as a wide theorem.

5. **`PaqBRC.ReverseT2.TwoPrimeT2Necessary`** (legacy): this is
   exactly the Coven–Meyerowitz B2 statement, but as an unproved
   named `Prop` (`∀ p q a b, … ReflectDigit.Tiles A → MaskT2Two p q A`),
   only consumed conditionally (`t2NecessaryThreshold'_of_splittingCore`).
   Gap: no proof term exists for it in that tree.  Not used.

6. **Uyar tile ⇒ spectral endpoints**
   (`theoremA_tile_to_spectral`, `theoremB_tile_to_spectral`,
   `theoremC_tile_to_spectral`): conclusion is `IsSpectral`, not
   CM/T2 vanishing; scopes are `p^n * m` with `m` squarefree
   (A, C) or a prescribed cardinal split (B).  For a two-prime
   group these cover only squarefree cofactor / split-cardinal
   cases and do not state selected-order vanishing.  Not used;
   the usable Uyar input is `two_prime_mixed` (item 1), which is
   the structural mixed-zero core those endpoints also consume.

7. **Fan–Kiss / FKMS**: no compiled two-primary tiling ⇒ CM/T2
   theorem under that name exists in either tree (only references
   to Fallon–Kiss–Mayeli–Somlai Lemma 3.6 in legacy spectral-side
   files).  Nothing to bridge.

## Bridge proved here (definition alignment, no circularity)

* Product tiling ⇒ cyclic tiling of the CRT preimage shores
  (`tilesWith_cyclic86B3`): `Paqbr82D2.TilesWith A D` in
  `ZMod (q^b) × ZMod (r^c)` gives `FugledeCyclic.TilesWith (q^b*r^c)`
  for the images under `(crtPhi hcop).symm`, nonempty shores
  included.
* Fourier alignment (`sum_charPair_image86B3`):
  `∑ x ∈ X.image (crtPhi hcop).symm, charPair (q^b*r^c) x z
   = fourier2 X (crtPsi hcop z)`, via `charPair_std` and 83C3's
  `char2_crtPhi_crtPsi`.
* Selected levels ⇒ partner pure nonvanishing: `i ∈ selQ A` and the
  84C3 exact partition give `¬ PureZeroQ D i`; if `fourier2 D`
  vanished at the pure frequency `(r^c • ξ.1, 0)` (order `q^i`,
  unit multiple) the 84C3 cyclotomic mask bridge would give
  `PureZeroQ D i`, contradiction (`fourier2_pureQ_ne_zero86B3`,
  similarly `r`-axis).  Note `crtPsi hcop (r^c • y) = (r^c • ξ.1, 0)`
  and `crtPsi hcop (q^b • y) = (0, q^b • ξ.2)` for
  `y = (crtPsi hcop).symm ξ`, since `q^b • ξ.1 = 0` and
  `r^c • ξ.2 = 0` at the selected orders.  These are exactly the
  two `MixedRule` hypotheses at multipliers `q^b`, `r^c`.
* Hence **`hMixed86B3`: the literal `hMixed` shape, unconditional**
  (distinct primes incl. `2`, arbitrary exponents, both shores by
  symmetry), and via 85D3 **`tileCM86B3`** (the literal `hTileCM`
  endpoint) and **`tileCM_both86B3`** (both shores CM with
  complementary exact profiles).  No new supply `Prop`, no
  hypothesis packaging the conclusion: the only inputs are
  primality/distinctness and the actual tiling.
-/

/-! ## Auxiliary: unit multiples preserve additive order -/

/-- Multiplying by a unit preserves `addOrderOf` in a commutative
ring (used for the pure-component multiples `r^c • ξ.1`,
`q^b • ξ.2`, where the multiplier is coprime to the axis modulus). -/
theorem addOrderOf_unit_mul86B3 {R : Type*} [CommRing R]
    {u ξ : R} (hu : IsUnit u) :
    addOrderOf (u * ξ) = addOrderOf ξ := by
  obtain ⟨v, rfl⟩ := hu
  apply Nat.dvd_antisymm
  · apply addOrderOf_dvd_of_nsmul_eq_zero
    have h : addOrderOf ξ • ((v : R) * ξ)
        = (v : R) * (addOrderOf ξ • ξ) := by
      rw [nsmul_eq_mul, nsmul_eq_mul]; ring
    rw [h, addOrderOf_nsmul_eq_zero, mul_zero]
  · apply addOrderOf_dvd_of_nsmul_eq_zero
    have h : addOrderOf ((v : R) * ξ) • ξ
        = ((v⁻¹ : Rˣ) : R)
          * (addOrderOf ((v : R) * ξ) • ((v : R) * ξ)) := by
      have hinv : ((v⁻¹ : Rˣ) : R) * (v : R) = 1 := by
        rw [← Units.val_mul]; simp
      rw [nsmul_eq_mul, nsmul_eq_mul]
      calc ((addOrderOf ((v : R) * ξ) : ℕ) : R) * ξ
          = (((v⁻¹ : Rˣ) : R) * (v : R))
            * (((addOrderOf ((v : R) * ξ) : ℕ) : R) * ξ) := by
            rw [hinv, one_mul]
        _ = ((v⁻¹ : Rˣ) : R)
            * (((addOrderOf ((v : R) * ξ) : ℕ) : R) * ((v : R) * ξ)) := by
            ring
    rw [h, addOrderOf_nsmul_eq_zero, mul_zero]

/-! ## CRT transport: tiling and Fourier sums -/

/-- Product tiling ⇒ cyclic tiling of the CRT preimage shores, in
the literal `FugledeCyclic.TilesWith` shape (both shores nonempty,
unique representation). -/
theorem tilesWith_cyclic86B3 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hcop : (q ^ b).Coprime (r ^ c))
    {A D : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr82D2.TilesWith A D) :
    FugledeCyclic.TilesWith (q ^ b * r ^ c)
      (A.image (Paqbr83C3.crtPhi hcop).symm)
      (D.image (Paqbr83C3.crtPhi hcop).symm) := by
  classical
  obtain ⟨⟨⟨a0, ha0⟩, ⟨d0, hd0⟩⟩, -, -⟩ := h 0
  refine ⟨⟨(Paqbr83C3.crtPhi hcop).symm a0,
      mem_image.mpr ⟨a0, ha0, rfl⟩⟩,
    ⟨(Paqbr83C3.crtPhi hcop).symm d0,
      mem_image.mpr ⟨d0, hd0, rfl⟩⟩, fun g => ?_⟩
  obtain ⟨⟨⟨a, ha⟩, ⟨d, hd⟩⟩, hsum, huniq⟩ :=
    h (Paqbr83C3.crtPhi hcop g)
  refine ⟨⟨(Paqbr83C3.crtPhi hcop).symm a,
      (Paqbr83C3.crtPhi hcop).symm d⟩,
    ⟨mem_image.mpr ⟨a, ha, rfl⟩, mem_image.mpr ⟨d, hd, rfl⟩, ?_⟩,
    ?_⟩
  · have : (Paqbr83C3.crtPhi hcop).symm a
        + (Paqbr83C3.crtPhi hcop).symm d
        = (Paqbr83C3.crtPhi hcop).symm (a + d) := by
      rw [map_add]
    rw [this, hsum]
    exact RingEquiv.symm_apply_apply _ _
  · rintro ⟨z1, z2⟩ ⟨hz1, hz2, hzsum⟩
    obtain ⟨a', ha', rfl⟩ := mem_image.mp hz1
    obtain ⟨d', hd', rfl⟩ := mem_image.mp hz2
    have hsum' : a' + d' = Paqbr83C3.crtPhi hcop g := by
      have := congrArg (Paqbr83C3.crtPhi hcop) hzsum
      rwa [map_add, RingEquiv.apply_symm_apply,
        RingEquiv.apply_symm_apply] at this
    have hpair := huniq (⟨⟨a', ha'⟩, ⟨d', hd'⟩⟩ :
      A × D) hsum'
    have haa : a' = a := congrArg (fun p : A × D => p.1.val) hpair
    have hdd : d' = d := congrArg (fun p : A × D => p.2.val) hpair
    rw [haa, hdd]

/-- Fourier alignment: the cyclic `charPair` sum over the CRT
preimage shore at frequency `z` is the product `fourier2` at
`crtPsi hcop z`. -/
theorem sum_charPair_image86B3 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hcop : (q ^ b).Coprime (r ^ c))
    (X : Finset (ZMod (q ^ b) × ZMod (r ^ c)))
    (z : ZMod (q ^ b * r ^ c)) :
    (∑ x ∈ X.image (Paqbr83C3.crtPhi hcop).symm,
      FugledeCyclic.charPair (q ^ b * r ^ c) x z)
    = Paqbr83C3.fourier2 X (Paqbr83C3.crtPsi hcop z) := by
  classical
  rw [sum_image]
  · rw [Paqbr83C3.fourier2]
    apply sum_congr rfl
    intro a _
    rw [FugledeCyclic.charPair_std,
      ← Paqbr83C3.char2_crtPhi_crtPsi hcop
        ((Paqbr83C3.crtPhi hcop).symm a) z,
      RingEquiv.apply_symm_apply]
  · intro a _ a' _ hEq
    exact (Paqbr83C3.crtPhi hcop).symm.injective hEq

/-! ## Selected levels ⇒ partner pure nonvanishing -/

/-- If level `i` is not a pure `q`-zero level of `D`, then
`fourier2 D` does not vanish at any pure `q`-frequency of order
`q^i` (84C3 cyclotomic mask bridge, contrapositive). -/
theorem fourier2_pureQ_ne_zero86B3 {q r b c i : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)] (hq : q.Prime)
    {D : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (hi : 1 ≤ i) (hib : i ≤ b)
    (hnot : ¬ Paqbr83C3.PureZeroQ D i)
    {ξ1 : ZMod (q ^ b)} (hord : addOrderOf ξ1 = q ^ i) :
    Paqbr83C3.fourier2 D (ξ1, 0) ≠ 0 := by
  intro h0
  apply hnot
  rw [Paqbr84C3.fourier2_pureQ] at h0
  exact (Paqbr84C3.cyclotomic_dvd_maskQ_iff hq.pos hi hib D).mp
    (Paqbr84C3.cyclotomic_dvd_axisMask_of_sum_eq_zero hq.pos
      Prod.fst D hord h0)

/-- `r`-axis version. -/
theorem fourier2_pureR_ne_zero86B3 {q r b c j : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)] (hr : r.Prime)
    {D : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (hj : 1 ≤ j) (hjc : j ≤ c)
    (hnot : ¬ Paqbr83C3.PureZeroR D j)
    {ξ2 : ZMod (r ^ c)} (hord : addOrderOf ξ2 = r ^ j) :
    Paqbr83C3.fourier2 D (0, ξ2) ≠ 0 := by
  intro h0
  apply hnot
  rw [Paqbr84C3.fourier2_pureR] at h0
  exact (Paqbr84C3.cyclotomic_dvd_maskR_iff hr.pos hj hjc D).mp
    (Paqbr84C3.cyclotomic_dvd_axisMask_of_sum_eq_zero hr.pos
      Prod.snd D hord h0)

/-! ## The literal `hMixed`, unconditional -/

/-- **`hMixed` discharged.**  Verbatim the mixed T2 hypothesis
shape of `Paqbr84C3.tileCM_of_mixed84C3` /
`Paqbr85D3.hTileCM_of_mixed85D3`, proved unconditionally for
distinct primes `q r` (either may be `2`) and arbitrary exponents
`b c`: in an actual tiling `A ⊕ D` of
`ZMod (q^b) × ZMod (r^c)`, every mixed frequency whose axis orders
are selected pure orders of `A` is a Fourier zero of `A`.
Proof: CRT transport to `ZMod (q^b * r^c)`, partner pure
nonvanishing from the 84C3 exact partition + cyclotomic bridge,
then Uyar `two_prime_mixed`.  Applying it with the shores swapped
gives the same statement for `D`. -/
theorem hMixed86B3 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) :
    ∀ A D : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      Paqbr82D2.TilesWith A D →
      ∀ ξ : ZMod (q ^ b) × ZMod (r ^ c), ξ.1 ≠ 0 → ξ.2 ≠ 0 →
        (∃ i ∈ Paqbr84C3.selQ A, addOrderOf ξ.1 = q ^ i) →
        (∃ j ∈ Paqbr84C3.selR A, addOrderOf ξ.2 = r ^ j) →
        Paqbr83C3.fourier2 A ξ = 0 := by
  intro A D h ξ hξ1 hξ2 hsel1 hsel2
  obtain ⟨i, hiA, hord1⟩ := hsel1
  obtain ⟨j, hjA, hord2⟩ := hsel2
  obtain ⟨hi1, hib, -⟩ := Paqbr84C3.mem_selQ.mp hiA
  obtain ⟨hj1, hjc, -⟩ := Paqbr84C3.mem_selR.mp hjA
  obtain ⟨-, -, -, -, -, hpartQ, hpartR⟩ :=
    Paqbr84C3.tilesWith_partition84C3 hq hr hqr h
  have hnotQ : ¬ Paqbr83C3.PureZeroQ D i := by
    rcases hpartQ i hi1 hib with ⟨-, hnot⟩ | ⟨hnotA, -⟩
    · exact hnot
    · exact absurd (Paqbr84C3.mem_selQ.mp hiA).2.2 hnotA
  have hnotR : ¬ Paqbr83C3.PureZeroR D j := by
    rcases hpartR j hj1 hjc with ⟨-, hnot⟩ | ⟨hnotA, -⟩
    · exact hnot
    · exact absurd (Paqbr84C3.mem_selR.mp hjA).2.2 hnotA
  have hcop : (q ^ b).Coprime (r ^ c) :=
    (Nat.coprime_primes hq hr).mpr hqr |>.pow b c
  haveI : NeZero (q ^ b * r ^ c) :=
    ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  set y : ZMod (q ^ b * r ^ c) := (Paqbr83C3.crtPsi hcop).symm ξ
    with hy
  have hΨy : Paqbr83C3.crtPsi hcop y = ξ :=
    AddEquiv.apply_symm_apply _ _
  have hy0 : y ≠ 0 := by
    intro hyz
    apply hξ1
    have : ξ = 0 := by rw [← hΨy, hyz, map_zero]
    rw [this]; rfl
  -- pure-component multiples under Ψ
  have hqb1 : q ^ b • ξ.1 = 0 := by
    have h1 : q ^ i • ξ.1 = 0 := by
      rw [← hord1]; exact addOrderOf_nsmul_eq_zero ξ.1
    calc q ^ b • ξ.1 = q ^ (b - i) • (q ^ i • ξ.1) := by
          rw [← mul_nsmul, ← pow_add, Nat.add_sub_cancel' hib]
      _ = 0 := by rw [h1, smul_zero]
  have hrc2 : r ^ c • ξ.2 = 0 := by
    have h1 : r ^ j • ξ.2 = 0 := by
      rw [← hord2]; exact addOrderOf_nsmul_eq_zero ξ.2
    calc r ^ c • ξ.2 = r ^ (c - j) • (r ^ j • ξ.2) := by
          rw [← mul_nsmul, ← pow_add, Nat.add_sub_cancel' hjc]
      _ = 0 := by rw [h1, smul_zero]
  have hΨqb : Paqbr83C3.crtPsi hcop (q ^ b • y) = (0, q ^ b • ξ.2) := by
    rw [map_nsmul, hΨy]
    exact Prod.ext hqb1 rfl
  have hΨrc : Paqbr83C3.crtPsi hcop (r ^ c • y) = (r ^ c • ξ.1, 0) := by
    rw [map_nsmul, hΨy]
    exact Prod.ext rfl hrc2
  -- orders of the unit multiples
  have hordQ : addOrderOf (r ^ c • ξ.1) = q ^ i := by
    rw [nsmul_eq_mul]
    have hunit : IsUnit ((r ^ c : ℕ) : ZMod (q ^ b)) := by
      rw [ZMod.isUnit_iff_coprime]
      exact ((Nat.coprime_primes hr hq).mpr (Ne.symm hqr)).pow c b
    rw [Nat.cast_pow] at hunit ⊢
    rw [addOrderOf_unit_mul86B3 hunit, hord1]
  have hordR : addOrderOf (q ^ b • ξ.2) = r ^ j := by
    rw [nsmul_eq_mul]
    have hunit : IsUnit ((q ^ b : ℕ) : ZMod (r ^ c)) := by
      rw [ZMod.isUnit_iff_coprime]
      exact hcop
    rw [Nat.cast_pow] at hunit ⊢
    rw [addOrderOf_unit_mul86B3 hunit, hord2]
  -- the two MixedRule hypotheses, via Fourier alignment
  have hP : (∑ d ∈ D.image (Paqbr83C3.crtPhi hcop).symm,
      FugledeCyclic.charPair (q ^ b * r ^ c) d (q ^ b • y)) ≠ 0 := by
    rw [sum_charPair_image86B3 hcop D (q ^ b • y), hΨqb]
    exact fourier2_pureR_ne_zero86B3 hr hj1 hjc hnotR hordR
  have hQ : (∑ d ∈ D.image (Paqbr83C3.crtPhi hcop).symm,
      FugledeCyclic.charPair (q ^ b * r ^ c) d (r ^ c • y)) ≠ 0 := by
    rw [sum_charPair_image86B3 hcop D (r ^ c • y), hΨrc]
    exact fourier2_pureQ_ne_zero86B3 hq hi1 hib hnotQ hordQ
  have hvanish := FugledeCyclic.two_prime_mixed hq hr hqr
    (dvd_refl (q ^ b * r ^ c))
    (A.image (Paqbr83C3.crtPhi hcop).symm)
    (D.image (Paqbr83C3.crtPhi hcop).symm)
    (tilesWith_cyclic86B3 hcop h) y hy0 hP hQ
  rw [sum_charPair_image86B3 hcop A y, hΨy] at hvanish
  exact hvanish

/-- **Literal two-primary tiling ⇒ CM endpoint `hTileCM`,
unconditional** (distinct primes incl. `2`, arbitrary exponents):
every tiling shore of `ZMod (q^b) × ZMod (r^c)` is CM with its
exact selected pure profile.  Via `hMixed86B3` and 85D3's adapter;
this is verbatim the `hTileCM` input shape of the 84D2/85D3 top. -/
theorem tileCM86B3 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) :
    ∀ A : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      (∃ D, Paqbr82D2.TilesWith A D) →
      ∃ I J, Paqbr83C3.CMProfile2 A I J ∧
        Paqbr83C3.ExactPureProfile2 A I J :=
  Paqbr85D3.hTileCM_of_mixed85D3 hq hr hqr (hMixed86B3 hq hr hqr)

/-- Both shores of an actual two-primary tiling are CM with
complementary exact selected profiles, unconditional. -/
theorem tileCM_both86B3 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {A D : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr82D2.TilesWith A D) :
    (Paqbr83C3.CMProfile2 A (Paqbr84C3.selQ A) (Paqbr84C3.selR A) ∧
      Paqbr83C3.ExactPureProfile2 A (Paqbr84C3.selQ A)
        (Paqbr84C3.selR A)) ∧
    Paqbr83C3.CMProfile2 D (Finset.Icc 1 b \ Paqbr84C3.selQ A)
        (Finset.Icc 1 c \ Paqbr84C3.selR A) ∧
      Paqbr83C3.ExactPureProfile2 D (Finset.Icc 1 b \ Paqbr84C3.selQ A)
        (Finset.Icc 1 c \ Paqbr84C3.selR A) :=
  Paqbr85D3.tileCM_both_of_mixed85D3 hq hr hqr
    (hMixed86B3 hq hr hqr) h

/-! ## Literal regression (genuine calls, prime `2` included) -/

/-- Both-shores CM for the concrete tiling
`{(0,0),(1,0)} ⊕ {(0,0),(0,1),(0,2)}` of `ZMod 2 × ZMod 3`,
through `tileCM_both86B3` (hence through `hMixed86B3` and Uyar
`two_prime_mixed`): the complement shore is CM with selected
profile `Icc 1 1 \ selQ A`, `Icc 1 1 \ selR A`. -/
theorem example_both86B3 :
    (Paqbr83C3.CMProfile2
        ({(0, 0), (1, 0)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1)))
        (Paqbr84C3.selQ ({(0, 0), (1, 0)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))))
        (Paqbr84C3.selR ({(0, 0), (1, 0)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1)))) ∧
      Paqbr83C3.ExactPureProfile2
        ({(0, 0), (1, 0)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1)))
        (Paqbr84C3.selQ ({(0, 0), (1, 0)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))))
        (Paqbr84C3.selR ({(0, 0), (1, 0)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))))) ∧
    Paqbr83C3.CMProfile2
        ({(0, 0), (0, 1), (0, 2)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1)))
        (Finset.Icc 1 1 \ Paqbr84C3.selQ ({(0, 0), (1, 0)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))))
        (Finset.Icc 1 1 \ Paqbr84C3.selR ({(0, 0), (1, 0)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1)))) ∧
      Paqbr83C3.ExactPureProfile2
        ({(0, 0), (0, 1), (0, 2)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1)))
        (Finset.Icc 1 1 \ Paqbr84C3.selQ ({(0, 0), (1, 0)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))))
        (Finset.Icc 1 1 \ Paqbr84C3.selR ({(0, 0), (1, 0)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1)))) :=
  tileCM_both86B3 (by norm_num) (by norm_num) (by norm_num)
    Paqbr84C3.example_tiles84C3

/-- The literal `hMixed` at primes `2, 3` with exponents `2, 1`
(non-square, binary axis included), genuinely calling
`hMixed86B3`. -/
theorem example_hMixed86B3 :
    ∀ A D : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1)),
      Paqbr82D2.TilesWith A D →
      ∀ ξ : ZMod (2 ^ 2) × ZMod (3 ^ 1), ξ.1 ≠ 0 → ξ.2 ≠ 0 →
        (∃ i ∈ Paqbr84C3.selQ A, addOrderOf ξ.1 = 2 ^ i) →
        (∃ j ∈ Paqbr84C3.selR A, addOrderOf ξ.2 = 3 ^ j) →
        Paqbr83C3.fourier2 A ξ = 0 :=
  hMixed86B3 (by norm_num) (by norm_num) (by norm_num)

#check @FugledeCyclic.two_prime_mixed
#check @addOrderOf_unit_mul86B3
#check @tilesWith_cyclic86B3
#check @sum_charPair_image86B3
#check @fourier2_pureQ_ne_zero86B3
#check @fourier2_pureR_ne_zero86B3
#check @hMixed86B3
#check @tileCM86B3
#check @tileCM_both86B3
#check @example_both86B3
#check @example_hMixed86B3

#print axioms addOrderOf_unit_mul86B3
#print axioms tilesWith_cyclic86B3
#print axioms sum_charPair_image86B3
#print axioms fourier2_pureQ_ne_zero86B3
#print axioms fourier2_pureR_ne_zero86B3
#print axioms hMixed86B3
#print axioms tileCM86B3
#print axioms tileCM_both86B3
#print axioms example_both86B3
#print axioms example_hMixed86B3

end Paqbr86B3
