module
public import Mathlib
public import PaqBRC.PaqbrBatch83B1
public import PaqBRC.PaqbrBatch83B3
public import PaqBRC.PaqbrBatch83C3
public import PaqBRC.PaqbrBatch84A1
public import PaqBRC.PaqbrBatch84A2
public import PaqBRC.PaqbrBatch84B1
public import PaqBRC.PaqbrBatch84B2
@[expose] public section

/-!
# Batch85 B2: P5 chart cross/row identity and `char2` entries proved
# from the actual three-axis spectral pair; `hChartsOrTile` assembly

Paper §4 (P5, `s ∣ n`, `s` odd prime distinct from the horizontal
primes `q, r`, `r` the largest prime) and §6 assembly.  Dispatch
Batch85 §B, line B2.

## Actual matrices (self-contained definitions, B1 reconciliation point)

The complex chart block is defined here, literally, as the Batch83 B1
horizontal Fourier block at the **canonical** primitive roots
`ξq = root84A1 (q^b) = exp(2πi/q^b)`, `ξr = root84A1 (r^c)`, reindexed
per chart by Batch84 B1's physical enumerations `eX84`/`eY84` to
`Fin (m83B1 X l) × Fin (bj83B1 Y j)`:

  `blockC85B2 q r b c X Y l j
     = Matrix.reindex (eX84 X l) (eY84 Y j)
         (Mlj83B1 (root84A1 (q^b)) (root84A1 (r^c)) X Y l j)`,

i.e. entry `(i, t)` is `horiz83B1 ξq ξr p t.1` for the physical
labels `p = ((eX84 X l).symm i).1 ∈ chart83B1 X l`,
`t.1 = ((eY84 Y j).symm t).1 ∈ chart83B1 Y j` — the same physical
`Fin s × ℕ × ℕ` labels as `fourier83B1` and as B1's residue blocks
`M84 ζq ζr X Y l j` (84B1), which are the same reindexing of
`Mlj83B1 ζq ζr X Y l j` at residue roots.  The canonical choice of
complex roots is forced by the entry identity: 83C3 `char2` is the
`stdAddChar` kernel, and `stdAddChar (a * b) = root84A1 m ^ (a.val *
b.val)` (84A1); an arbitrary primitive `ξq` would give `char2`
entries only after a unit relabeling.  **Reconciliation point with
the parallel B1 line:** B1's cyclotomic chart matrices / determinant
transport must land on exactly `blockC85B2` above (same labels, same
canonical roots, same `eX84`/`eY84` reindexing); the only B1 output
consumed here is the literal determinant-unit hypothesis `hDet`
below.  No `hblock`, `hcrossC`, `hrowGramC` or `hentry`
hypothesis is assumed anywhere: cross, row Gram and entries are
proved from the actual pair.

## Proved here

* `entry85B2`: literal `char2` entries of `blockC85B2` at the
  physical horizontal labels `horPt85B2 q r b c p = ((p.1 : ZMod (q^b)),
  (p.2 : ZMod (r^c)))`.
* `cross85B2`: for `l ≠ l'`, `blockC85B2 q r b c X Y l j *
  (blockC85B2 q r b c X Y l' j)ᴴ` is independent of `j` (84B2 `hcrossC`
  shape, at the actual chart sizes), from row orthogonality of the
  actual three-axis pair via 83B1
  `cross_row_gram_indep_complex83B1`.
* `rowGram85B2`: `∑ j, blockC85B2 q r b c X Y l j * (blockC85B2 q r b c X Y l j)ᴴ
  = (Y.card : ℂ) • 1` (84B2 `hrowGramC` shape), from 83B1
  `sum_Mlj_mul_adjMlj83B1` at `K = ℂ`.
* `charts_spectralPair2_85B2`: P5 branch — under `s ∣ Y.card`, every
  literal chart pair `chartH85B2 X l, chartH85B2 Y j` (the 83C3
  horizontal charts, see `chartH_shoreFin85B2`) is a genuine
  `SpectralPair2` of common size `mm = Y.card / s > 0`, via 84B1
  `p5_s_dvd_actual84B1` (common chart size), the proved cross/row/
  entry identities, 83B3 `ordinary_pair_gram` (`s ≥ 3` from `s` odd
  prime) and 84B2 `spectralPair2_of_gram84B2`.  The sole explicit
  residual input is the literal determinant-unit statement for the
  reindexed `blockC85B2` (B1 line: cyclotomic determinant transport
  from the residue place); it is stated inline, not packaged.
* `hChartsOrTile85B2`: the literal `hChartsOrTile` statement of
  83C3/84A2 (`s` odd, `r` largest), assembled by
  `Paqbr84A2.hChartsOrTile_of_dvd_branches84A2` from the proved P5
  branch above, the P3 branch input (A line, verbatim 84A2 shape),
  the determinant input, and **only** the true two-primary endpoint
  `hTwoPrimaryCM` (verbatim 84A2 shape: genuine `SpectralPair2`
  gives `TilesWith B D ∧ CMProfile2 B I J ∧ ExactPureProfile2 B I
  J`).  The old arbitrary-Gram endpoint
  (`Paqbr84A2.gram_endpoint_false84A2`, false) is not consumed; no
  arbitrary Gram matrix appears.

## Residuals (explicit inline hypotheses, NOT proved here)

* `hDet` — determinant of every reindexed complex chart block
  `blockC85B2` is a unit (B1 line).
* `hP3` — P3 branch conclusion when `s ∤ |X|` (A line).
* `hTwoPrimaryCM` — true two-primary spectral⇒tile + tile⇒CM/exact
  profile endpoint (D line).
-/

namespace Paqbr85B2

open Finset Matrix

attribute [local instance] Classical.propDecidable

/-- Physical horizontal label of a box point `p : ℕ × ℕ` in
`H = ZMod (q^b) × ZMod (r^c)`. -/
def horPt85B2 (q r b c : ℕ) (p : ℕ × ℕ) :
    ZMod (q ^ b) × ZMod (r ^ c) :=
  ((p.1 : ZMod (q ^ b)), (p.2 : ZMod (r ^ c)))

/-- Literal horizontal chart of a `Fin s × ℕ × ℕ` shore at tag `l`,
as a finset of `H`: the physical labels of `chart83B1 Z l`.  Equals
83C3 `chartOf` of the corresponding `ZMod s` shore
(`chartH_shoreFin85B2`). -/
def chartH85B2 {s : ℕ} (q r b c : ℕ) (Z : Finset (Fin s × ℕ × ℕ))
    (l : Fin s) : Finset (ZMod (q ^ b) × ZMod (r ^ c)) :=
  (Paqbr83B1.chart83B1 Z l).image (horPt85B2 q r b c)

/-- Actual complex chart block `M_lj`: 83B1 horizontal Fourier block
at the canonical roots `root84A1 (q^b)`, `root84A1 (r^c)`, reindexed
by 84B1's physical chart enumerations `eX84`/`eY84`.  Same physical
labels as B1's residue block `M84` (see module header). -/
noncomputable def blockC85B2 {s : ℕ} (q r b c : ℕ)
    (X Y : Finset (Fin s × ℕ × ℕ)) (l j : Fin s) :
    Matrix (Fin (Paqbr83B1.m83B1 X l)) (Fin (Paqbr83B1.bj83B1 Y j)) ℂ :=
  Matrix.reindex (Paqbr84B1.eX84 X l) (Paqbr84B1.eY84 Y j)
    (Paqbr83B1.Mlj83B1 (Paqbr84A1.root84A1 (q ^ b))
      (Paqbr84A1.root84A1 (r ^ c)) X Y l j)

/-- Actual adjoint chart block: inverse-character roots
`ξq⁻¹, ξr⁻¹` (83B1 `adjMlj83B1`), same physical reindexing.  Proved
equal to `(blockC85B2 q r b c X Y l j)ᴴ` in `adjC_eq_conjTranspose85B2`. -/
noncomputable def adjC85B2 {s : ℕ} (q r b c : ℕ)
    (X Y : Finset (Fin s × ℕ × ℕ)) (l j : Fin s) :
    Matrix (Fin (Paqbr83B1.bj83B1 Y j)) (Fin (Paqbr83B1.m83B1 X l)) ℂ :=
  Matrix.reindex (Paqbr84B1.eY84 Y j) (Paqbr84B1.eX84 X l)
    (Paqbr83B1.adjMlj83B1 (Paqbr84A1.root84A1 (q ^ b))
      (Paqbr84A1.root84A1 (r ^ c)) X Y l j)

theorem blockC_apply85B2 {s q r b c : ℕ}
    (X Y : Finset (Fin s × ℕ × ℕ)) (l j : Fin s)
    (i : Fin (Paqbr83B1.m83B1 X l)) (t : Fin (Paqbr83B1.bj83B1 Y j)) :
    blockC85B2 q r b c X Y l j i t
      = Paqbr83B1.horiz83B1 (Paqbr84A1.root84A1 (q ^ b))
          (Paqbr84A1.root84A1 (r ^ c))
          ((Paqbr84B1.eX84 X l).symm i).1
          ((Paqbr84B1.eY84 Y j).symm t).1 := rfl

theorem adjC_apply85B2 {s q r b c : ℕ}
    (X Y : Finset (Fin s × ℕ × ℕ)) (l j : Fin s)
    (t : Fin (Paqbr83B1.bj83B1 Y j)) (i : Fin (Paqbr83B1.m83B1 X l)) :
    adjC85B2 q r b c X Y l j t i
      = Paqbr83B1.horiz83B1 (Paqbr84A1.root84A1 (q ^ b))⁻¹
          (Paqbr84A1.root84A1 (r ^ c))⁻¹
          ((Paqbr84B1.eY84 Y j).symm t).1
          ((Paqbr84B1.eX84 X l).symm i).1 := rfl

/-- The inverse-character adjoint block is the literal conjugate
transpose of the complex chart block (canonical roots are unit
modulus, `star ξ = ξ⁻¹`). -/
theorem adjC_eq_conjTranspose85B2 {s q r b c : ℕ}
    (hq : q.Prime) (hr : r.Prime)
    (X Y : Finset (Fin s × ℕ × ℕ)) (l j : Fin s) :
    adjC85B2 q r b c X Y l j = (blockC85B2 q r b c X Y l j)ᴴ := by
  ext t i
  rw [adjC_apply85B2, Matrix.conjTranspose_apply, blockC_apply85B2]
  set p := ((Paqbr84B1.eX84 X l).symm i).1 with hp
  set u := ((Paqbr84B1.eY84 Y j).symm t).1 with hu
  have hξq : IsPrimitiveRoot (Paqbr84A1.root84A1 (q ^ b)) (q ^ b) :=
    Paqbr84A1.root84A1_primitive (pow_ne_zero b hq.ne_zero)
  have hξr : IsPrimitiveRoot (Paqbr84A1.root84A1 (r ^ c)) (r ^ c) :=
    Paqbr84A1.root84A1_primitive (pow_ne_zero c hr.ne_zero)
  unfold Paqbr83B1.horiz83B1
  rw [star_mul, star_pow, star_pow,
    Paqbr83B1.star_primitive83B1 hξq (pow_pos hq.pos b),
    Paqbr83B1.star_primitive83B1 hξr (pow_pos hr.pos c),
    mul_comm p.1 u.1, mul_comm p.2 u.2, mul_comm]

/-- **Literal `char2` entries** (`hentry` shape of 84B2, proved):
the `(i, t)` entry of the actual complex chart block is exactly
83C3 `char2` of the physical horizontal labels.  Uses that the
roots are canonical: `stdAddChar (a * b) = root84A1 m ^ (a.val *
b.val)` (84A1) and box bounds `p.1 < q^b` etc. -/
theorem entry85B2 {s q r b c : ℕ} [NeZero (q ^ b)] [NeZero (r ^ c)]
    {X Y : Finset (Fin s × ℕ × ℕ)}
    (hXb : ∀ z ∈ X, z.2.1 < q ^ b ∧ z.2.2 < r ^ c)
    (hYb : ∀ z ∈ Y, z.2.1 < q ^ b ∧ z.2.2 < r ^ c)
    (l j : Fin s) (i : Fin (Paqbr83B1.m83B1 X l))
    (t : Fin (Paqbr83B1.bj83B1 Y j)) :
    blockC85B2 q r b c X Y l j i t
      = Paqbr83C3.char2 (horPt85B2 q r b c ((Paqbr84B1.eX84 X l).symm i).1)
          (horPt85B2 q r b c ((Paqbr84B1.eY84 Y j).symm t).1) := by
  set p := ((Paqbr84B1.eX84 X l).symm i).1 with hp
  set u := ((Paqbr84B1.eY84 Y j).symm t).1 with hu
  have hp1 : p.1 < q ^ b :=
    (Paqbr83B1.chart_bounds83B1 hXb l p
      ((Paqbr84B1.eX84 X l).symm i).2).1
  have hp2 : p.2 < r ^ c :=
    (Paqbr83B1.chart_bounds83B1 hXb l p
      ((Paqbr84B1.eX84 X l).symm i).2).2
  have hu1 : u.1 < q ^ b :=
    (Paqbr83B1.chart_bounds83B1 hYb j u
      ((Paqbr84B1.eY84 Y j).symm t).2).1
  have hu2 : u.2 < r ^ c :=
    (Paqbr83B1.chart_bounds83B1 hYb j u
      ((Paqbr84B1.eY84 Y j).symm t).2).2
  rw [blockC_apply85B2, Paqbr83C3.char2, horPt85B2, horPt85B2]
  simp only []
  rw [Paqbr84A1.stdAddChar_mul_eq_root_pow84A1,
    Paqbr84A1.stdAddChar_mul_eq_root_pow84A1,
    ZMod.val_natCast_of_lt hp1, ZMod.val_natCast_of_lt hu1,
    ZMod.val_natCast_of_lt hp2, ZMod.val_natCast_of_lt hu2]
  rfl

section Actual

variable {s q r b c : ℕ} (hs : s.Prime) (hq : q.Prime) (hr : r.Prime)
  (hsq : s ≠ q) (hsr : s ≠ r) (hqr : q ≠ r)
  {X Y : Finset (Fin s × ℕ × ℕ)}
  (hXb : ∀ z ∈ X, z.2.1 < q ^ b ∧ z.2.2 < r ^ c)
  (hYb : ∀ z ∈ Y, z.2.1 < q ^ b ∧ z.2.2 < r ^ c)
  (hrow : ∀ z ∈ X, ∀ z' ∈ X, z ≠ z' →
    ∑ w ∈ Y, Paqbr83B1.fourier83B1 (Paqbr84A1.root84A1 s)
        (Paqbr84A1.root84A1 (q ^ b)) (Paqbr84A1.root84A1 (r ^ c)) z w
      * star (Paqbr83B1.fourier83B1 (Paqbr84A1.root84A1 s)
        (Paqbr84A1.root84A1 (q ^ b)) (Paqbr84A1.root84A1 (r ^ c)) z' w)
      = 0)

include hs hq hr hsq hsr hqr hXb hYb hrow in
/-- **Chart cross-row Gram identity** (`hcrossC` shape of 84B2,
proved from the actual pair): for `l ≠ l'`, `M_lj * M_l'jᴴ` is
independent of the target tag `j`, at the actual chart sizes.
Relative primitive-`s` coefficient law (83B1) applied to row
orthogonality at the canonical roots. -/
theorem cross85B2 {l l' : Fin s} (hne : l ≠ l') (j k : Fin s) :
    blockC85B2 q r b c X Y l j * (blockC85B2 q r b c X Y l' j)ᴴ
      = blockC85B2 q r b c X Y l k * (blockC85B2 q r b c X Y l' k)ᴴ := by
  rw [← adjC_eq_conjTranspose85B2 hq hr X Y l' j,
    ← adjC_eq_conjTranspose85B2 hq hr X Y l' k]
  unfold blockC85B2 adjC85B2
  rw [Paqbr84B1.reindex_mul84, Paqbr84B1.reindex_mul84]
  ext i i'
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Paqbr83B1.cross_row_gram_indep_complex83B1 hs hq hr hsq hsr hqr
    hXb hYb
    (Paqbr84A1.root84A1_primitive hs.ne_zero)
    (Paqbr84A1.root84A1_primitive (pow_ne_zero b hq.ne_zero))
    (Paqbr84A1.root84A1_primitive (pow_ne_zero c hr.ne_zero))
    hrow hne j k ((Paqbr84B1.eX84 X l).symm i)
    ((Paqbr84B1.eX84 X l').symm i')

include hs hq hr hqr hXb hYb hrow in
/-- **Same-tag row Gram sum** (`hrowGramC` shape of 84B2, proved
from the actual pair): `∑ j, M_lj * M_ljᴴ = (Y.card : ℂ) • 1` at
the actual chart size, `n = Y.card`. -/
theorem rowGram85B2 (l : Fin s) :
    ∑ j, blockC85B2 q r b c X Y l j * (blockC85B2 q r b c X Y l j)ᴴ
      = (Y.card : ℂ) • (1 : Matrix (Fin (Paqbr83B1.m83B1 X l))
          (Fin (Paqbr83B1.m83B1 X l)) ℂ) := by
  have hterm : ∀ j : Fin s,
      blockC85B2 q r b c X Y l j * (blockC85B2 q r b c X Y l j)ᴴ
        = Matrix.reindex (Paqbr84B1.eX84 X l) (Paqbr84B1.eX84 X l)
            (Paqbr83B1.Mlj83B1 (Paqbr84A1.root84A1 (q ^ b))
                (Paqbr84A1.root84A1 (r ^ c)) X Y l j
              * Paqbr83B1.adjMlj83B1 (Paqbr84A1.root84A1 (q ^ b))
                (Paqbr84A1.root84A1 (r ^ c)) X Y l j) := by
    intro j
    rw [← adjC_eq_conjTranspose85B2 hq hr X Y l j]
    unfold blockC85B2 adjC85B2
    rw [Paqbr84B1.reindex_mul84]
  rw [Finset.sum_congr rfl (fun j _ => hterm j),
    Paqbr84B1.reindex_sum84,
    Paqbr83B1.sum_Mlj_mul_adjMlj83B1 hs hq hr hqr hXb hYb
      (Paqbr84A1.root84A1_primitive hs.ne_zero)
      (Paqbr84A1.root84A1_primitive (pow_ne_zero b hq.ne_zero))
      (Paqbr84A1.root84A1_primitive (pow_ne_zero c hr.ne_zero))
      hrow l
      (Paqbr84A1.root84A1_primitive (pow_ne_zero b hq.ne_zero))
      (Paqbr84A1.root84A1_primitive (pow_ne_zero c hr.ne_zero)),
    Paqbr84B1.reindex_smul_one84]

end Actual

/-- Physical horizontal labels are injective on a box chart. -/
theorem horPt_injOn85B2 {s q r b c : ℕ} {Z : Finset (Fin s × ℕ × ℕ)}
    (hZb : ∀ z ∈ Z, z.2.1 < q ^ b ∧ z.2.2 < r ^ c) (l : Fin s) :
    Set.InjOn (horPt85B2 q r b c) (Paqbr83B1.chart83B1 Z l) := by
  intro p hp p' hp' h
  have hpb := Paqbr83B1.chart_bounds83B1 hZb l p (Finset.mem_coe.mp hp)
  have hp'b := Paqbr83B1.chart_bounds83B1 hZb l p' (Finset.mem_coe.mp hp')
  have h1 : (p.1 : ZMod (q ^ b)) = (p'.1 : ZMod (q ^ b)) :=
    congrArg Prod.fst h
  have h2 : (p.2 : ZMod (r ^ c)) = (p'.2 : ZMod (r ^ c)) :=
    congrArg Prod.snd h
  have e1 : p.1 = p'.1 := by
    have := congrArg ZMod.val h1
    rwa [ZMod.val_natCast_of_lt hpb.1, ZMod.val_natCast_of_lt hp'b.1] at this
  have e2 : p.2 = p'.2 := by
    have := congrArg ZMod.val h2
    rwa [ZMod.val_natCast_of_lt hpb.2, ZMod.val_natCast_of_lt hp'b.2] at this
  exact Prod.ext e1 e2

/-- Physical enumeration of the horizontal chart: box chart points
biject with their `H` labels. -/
noncomputable def chartHEquiv85B2 {s q r b c : ℕ}
    {Z : Finset (Fin s × ℕ × ℕ)}
    (hZb : ∀ z ∈ Z, z.2.1 < q ^ b ∧ z.2.2 < r ^ c) (l : Fin s) :
    ↥(Paqbr83B1.chart83B1 Z l) ≃ ↥(chartH85B2 q r b c Z l) :=
  Equiv.ofBijective
    (fun p => ⟨horPt85B2 q r b c p.1,
      Finset.mem_image.mpr ⟨p.1, p.2, rfl⟩⟩)
    ⟨fun p p' h => Subtype.ext
        (horPt_injOn85B2 hZb l (Finset.mem_coe.mpr p.2)
          (Finset.mem_coe.mpr p'.2) (congrArg Subtype.val h)),
      fun h => by
        obtain ⟨p, hp, hph⟩ := Finset.mem_image.mp h.2
        exact ⟨⟨p, hp⟩, Subtype.ext hph⟩⟩

theorem chartHEquiv_apply85B2 {s q r b c : ℕ}
    {Z : Finset (Fin s × ℕ × ℕ)}
    (hZb : ∀ z ∈ Z, z.2.1 < q ^ b ∧ z.2.2 < r ^ c) (l : Fin s)
    (p : ↥(Paqbr83B1.chart83B1 Z l)) :
    ((chartHEquiv85B2 hZb l p : ↥(chartH85B2 q r b c Z l)) :
        ZMod (q ^ b) × ZMod (r ^ c))
      = horPt85B2 q r b c p.1 := rfl

theorem card_chartH85B2 {s q r b c : ℕ} {Z : Finset (Fin s × ℕ × ℕ)}
    (hZb : ∀ z ∈ Z, z.2.1 < q ^ b ∧ z.2.2 < r ^ c) (l : Fin s) :
    (chartH85B2 q r b c Z l).card = (Paqbr83B1.chart83B1 Z l).card :=
  Finset.card_image_of_injOn (horPt_injOn85B2 hZb l)

/-- Physical `Fin`-enumeration of the source horizontal chart
(84B1 `eX84` followed by physical labels). -/
noncomputable def enumX85B2 {s q r b c : ℕ} {X : Finset (Fin s × ℕ × ℕ)}
    (hXb : ∀ z ∈ X, z.2.1 < q ^ b ∧ z.2.2 < r ^ c) (l : Fin s) :
    Fin (Paqbr83B1.m83B1 X l) ≃ ↥(chartH85B2 q r b c X l) :=
  (Paqbr84B1.eX84 X l).symm.trans (chartHEquiv85B2 hXb l)

/-- Physical `Fin`-enumeration of the target horizontal chart. -/
noncomputable def enumY85B2 {s q r b c : ℕ} {Y : Finset (Fin s × ℕ × ℕ)}
    (hYb : ∀ z ∈ Y, z.2.1 < q ^ b ∧ z.2.2 < r ^ c) (j : Fin s) :
    Fin (Paqbr83B1.bj83B1 Y j) ≃ ↥(chartH85B2 q r b c Y j) :=
  (Paqbr84B1.eY84 Y j).symm.trans (chartHEquiv85B2 hYb j)

theorem enumX_apply85B2 {s q r b c : ℕ} {X : Finset (Fin s × ℕ × ℕ)}
    (hXb : ∀ z ∈ X, z.2.1 < q ^ b ∧ z.2.2 < r ^ c) (l : Fin s)
    (i : Fin (Paqbr83B1.m83B1 X l)) :
    ((enumX85B2 hXb l i : ↥(chartH85B2 q r b c X l)) :
        ZMod (q ^ b) × ZMod (r ^ c))
      = horPt85B2 q r b c ((Paqbr84B1.eX84 X l).symm i).1 := rfl

theorem enumY_apply85B2 {s q r b c : ℕ} {Y : Finset (Fin s × ℕ × ℕ)}
    (hYb : ∀ z ∈ Y, z.2.1 < q ^ b ∧ z.2.2 < r ^ c) (j : Fin s)
    (t : Fin (Paqbr83B1.bj83B1 Y j)) :
    ((enumY85B2 hYb j t : ↥(chartH85B2 q r b c Y j)) :
        ZMod (q ^ b) × ZMod (r ^ c))
      = horPt85B2 q r b c ((Paqbr84B1.eY84 Y j).symm t).1 := rfl

/-- **P5 branch (paper §4)**: actual three-axis spectral pair in
`Fin s × ℕ × ℕ` physical labels (canonical roots), `s` odd prime
distinct from `q, r`, `s ∣ Y.card`.  Every literal chart pair is a
genuine horizontal `SpectralPair2` of common size `mm > 0`,
`s * mm = Y.card`.  Cross/row/entry are the proved identities
above; common chart size is 84B1 `p5_s_dvd_actual84B1`; block Grams
are 83B3 (`s ≥ 3`).  Sole explicit residual input: `hDet`, the
literal determinant-unit statement for the reindexed actual complex
blocks `blockC85B2` (B1 line), stated inline at the exact shape B1
must supply. -/
theorem charts_spectralPair2_85B2 {s q r b c : ℕ}
    (hs : s.Prime) (hq : q.Prime) (hr : r.Prime)
    (hsq : s ≠ q) (hsr : s ≠ r) (hqr : q ≠ r) (hsodd : Odd s)
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    {X Y : Finset (Fin s × ℕ × ℕ)}
    (hXb : ∀ z ∈ X, z.2.1 < q ^ b ∧ z.2.2 < r ^ c)
    (hYb : ∀ z ∈ Y, z.2.1 < q ^ b ∧ z.2.2 < r ^ c)
    (hXne : X.Nonempty) (hYne : Y.Nonempty) (hcard : X.card = Y.card)
    (hrow : ∀ z ∈ X, ∀ z' ∈ X, z ≠ z' →
      ∑ w ∈ Y, Paqbr83B1.fourier83B1 (Paqbr84A1.root84A1 s)
          (Paqbr84A1.root84A1 (q ^ b)) (Paqbr84A1.root84A1 (r ^ c)) z w
        * star (Paqbr83B1.fourier83B1 (Paqbr84A1.root84A1 s)
          (Paqbr84A1.root84A1 (q ^ b)) (Paqbr84A1.root84A1 (r ^ c)) z' w)
        = 0)
    (hcol : ∀ w ∈ Y, ∀ w' ∈ Y, w ≠ w' →
      ∑ z ∈ X, star (Paqbr83B1.fourier83B1 (Paqbr84A1.root84A1 s)
          (Paqbr84A1.root84A1 (q ^ b)) (Paqbr84A1.root84A1 (r ^ c)) z w)
        * Paqbr83B1.fourier83B1 (Paqbr84A1.root84A1 s)
          (Paqbr84A1.root84A1 (q ^ b)) (Paqbr84A1.root84A1 (r ^ c)) z w'
        = 0)
    (hsn : s ∣ Y.card)
    (hDet : ∀ mm : ℕ, ∀ hm : ∀ l, Paqbr83B1.m83B1 X l = mm,
      ∀ hb : ∀ j, Paqbr83B1.bj83B1 Y j = mm, ∀ l j,
        IsUnit (Matrix.reindex (finCongr (hm l)) (finCongr (hb j))
          (blockC85B2 q r b c X Y l j)).det) :
    ∃ mm : ℕ, 0 < mm ∧ s * mm = Y.card
      ∧ (∀ l, Paqbr83B1.m83B1 X l = mm)
      ∧ (∀ j, Paqbr83B1.bj83B1 Y j = mm)
      ∧ (∀ l j, Paqbr83C3.SpectralPair2 (chartH85B2 q r b c X l)
          (chartH85B2 q r b c Y j))
      ∧ (∀ l, (chartH85B2 q r b c X l).card = mm)
      ∧ (∀ j, (chartH85B2 q r b c Y j).card = mm) := by
  haveI : Fact s.Prime := ⟨hs⟩
  have hs3 : 3 ≤ s := by
    obtain ⟨k, hk⟩ := hsodd
    have h2 := hs.two_le
    omega
  obtain ⟨ζq, ζr, mm, -, -, hpos, hsm, -, hm, hb, -⟩ :=
    Paqbr84B1.p5_s_dvd_actual84B1 hs hq hr hsq hsr hqr hXb hYb hXne hYne
      hcard (Paqbr84A1.root84A1_primitive hs.ne_zero)
      (Paqbr84A1.root84A1_primitive (pow_ne_zero b hq.ne_zero))
      (Paqbr84A1.root84A1_primitive (pow_ne_zero c hr.ne_zero))
      hrow hcol hsn
  set M : Fin s → Fin s → Matrix (Fin mm) (Fin mm) ℂ :=
    fun l j => Matrix.reindex (finCongr (hm l)) (finCongr (hb j))
      (blockC85B2 q r b c X Y l j) with hM
  have hInv : ∀ l j, IsUnit (M l j).det :=
    fun l j => hDet mm hm hb l j
  have hcrossM : ∀ l l' j k, l ≠ l' →
      M l j * (M l' j)ᴴ = M l k * (M l' k)ᴴ := by
    intro l l' j k hne
    simp only [hM, Matrix.conjTranspose_reindex,
      Paqbr84B2.reindex_mul84B2]
    rw [cross85B2 hs hq hr hsq hsr hqr hXb hYb hrow hne j k]
  have hGramM : ∀ l, ∑ j, M l j * (M l j)ᴴ
      = ((s * mm : ℕ) : ℂ) • 1 := by
    intro l
    have hterm : ∀ j, M l j * (M l j)ᴴ
        = Matrix.reindex (finCongr (hm l)) (finCongr (hm l))
            (blockC85B2 q r b c X Y l j
              * (blockC85B2 q r b c X Y l j)ᴴ) := by
      intro j
      simp only [hM, Matrix.conjTranspose_reindex,
        Paqbr84B2.reindex_mul84B2]
    rw [Finset.sum_congr rfl (fun j _ => hterm j)]
    have hsum : (∑ j, Matrix.reindex (finCongr (hm l)) (finCongr (hm l))
          (blockC85B2 q r b c X Y l j
            * (blockC85B2 q r b c X Y l j)ᴴ))
        = Matrix.reindex (finCongr (hm l)) (finCongr (hm l))
            (∑ j, blockC85B2 q r b c X Y l j
              * (blockC85B2 q r b c X Y l j)ᴴ) := by
      ext i i'
      simp [Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.sum_apply]
    rw [hsum, rowGram85B2 hs hq hr hqr hXb hYb hrow l]
    have hnC : ((s * mm : ℕ) : ℂ) = (Y.card : ℂ) := by
      exact_mod_cast hsm
    rw [hnC]
    ext i i'
    by_cases hii : i = i' <;> simp [Matrix.reindex_apply, hii]
  have hgram : ∀ l j, M l j * (M l j)ᴴ = (mm : ℂ) • 1
      ∧ (M l j)ᴴ * M l j = (mm : ℂ) • 1 :=
    fun l j => Paqbr83B3.ordinary_pair_gram hInv hcrossM hs3 hGramM l j
  have hspec : ∀ l j, Paqbr83C3.SpectralPair2 (chartH85B2 q r b c X l)
        (chartH85B2 q r b c Y j)
      ∧ (chartH85B2 q r b c X l).card = mm
      ∧ (chartH85B2 q r b c Y j).card = mm := by
    intro l j
    refine Paqbr84B2.spectralPair2_of_gram84B2
      ((finCongr (hm l)).symm.trans (enumX85B2 hXb l))
      ((finCongr (hb j)).symm.trans (enumY85B2 hYb j))
      (M l j) ?_ (hgram l j).1 (hgram l j).2
    intro i i'
    have h := entry85B2 hXb hYb l j ((finCongr (hm l)).symm i)
      ((finCongr (hb j)).symm i')
    simpa [hM, Matrix.reindex_apply, enumX_apply85B2,
      enumY_apply85B2] using h
  obtain ⟨l₀⟩ : Nonempty (Fin s) := ⟨⟨0, hs.pos⟩⟩
  exact ⟨mm, hpos, hsm, hm, hb, fun l j => (hspec l j).1,
    fun l => (hspec l l₀).2.1, fun j => (hspec l₀ j).2.2⟩


/-! ## Conversion between `ZMod s × H` shores and physical
`Fin s × ℕ × ℕ` shores -/

/-- Physical label of a `ZMod s × H` point: tag value and horizontal
coordinate values. -/
def tagFin85B2 {s q r b c : ℕ} [NeZero s] [NeZero (q ^ b)]
    [NeZero (r ^ c)]
    (z : ZMod s × (ZMod (q ^ b) × ZMod (r ^ c))) : Fin s × ℕ × ℕ :=
  (⟨z.1.val, ZMod.val_lt z.1⟩, z.2.1.val, z.2.2.val)

/-- Physical-label shore of a `ZMod s × H` shore. -/
def shoreFin85B2 {s q r b c : ℕ} [NeZero s] [NeZero (q ^ b)]
    [NeZero (r ^ c)]
    (X : Finset (ZMod s × (ZMod (q ^ b) × ZMod (r ^ c)))) :
    Finset (Fin s × ℕ × ℕ) :=
  X.image tagFin85B2

theorem tagFin_injective85B2 {s q r b c : ℕ} [NeZero s]
    [NeZero (q ^ b)] [NeZero (r ^ c)] :
    Function.Injective
      (tagFin85B2 (s := s) (q := q) (r := r) (b := b) (c := c)) := by
  intro z w h
  have h1 : z.1.val = w.1.val := congrArg (fun t => t.1.val) h
  have h2 : z.2.1.val = w.2.1.val := congrArg (fun t => t.2.1) h
  have h3 : z.2.2.val = w.2.2.val := congrArg (fun t => t.2.2) h
  apply Prod.ext
  · rw [← ZMod.natCast_zmod_val z.1, ← ZMod.natCast_zmod_val w.1, h1]
  · apply Prod.ext
    · rw [← ZMod.natCast_zmod_val z.2.1, ← ZMod.natCast_zmod_val w.2.1,
        h2]
    · rw [← ZMod.natCast_zmod_val z.2.2, ← ZMod.natCast_zmod_val w.2.2,
        h3]

theorem card_shoreFin85B2 {s q r b c : ℕ} [NeZero s] [NeZero (q ^ b)]
    [NeZero (r ^ c)]
    (X : Finset (ZMod s × (ZMod (q ^ b) × ZMod (r ^ c)))) :
    (shoreFin85B2 X).card = X.card :=
  Finset.card_image_of_injective X tagFin_injective85B2

theorem bounds_shoreFin85B2 {s q r b c : ℕ} [NeZero s] [NeZero (q ^ b)]
    [NeZero (r ^ c)]
    (X : Finset (ZMod s × (ZMod (q ^ b) × ZMod (r ^ c)))) :
    ∀ z ∈ shoreFin85B2 X, z.2.1 < q ^ b ∧ z.2.2 < r ^ c := by
  intro z hz
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hz
  exact ⟨ZMod.val_lt w.2.1, ZMod.val_lt w.2.2⟩

theorem nonempty_shoreFin85B2 {s q r b c : ℕ} [NeZero s]
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    {X : Finset (ZMod s × (ZMod (q ^ b) × ZMod (r ^ c)))}
    (hX : X.Nonempty) : (shoreFin85B2 X).Nonempty := by
  obtain ⟨z, hz⟩ := hX
  exact ⟨tagFin85B2 z, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩

/-- Canonical-root `fourier83B1` at physical labels is exactly 83C3
`char3`. -/
theorem fourier_tagFin85B2 {s q r b c : ℕ} [NeZero s] [NeZero (q ^ b)]
    [NeZero (r ^ c)]
    (z w : ZMod s × (ZMod (q ^ b) × ZMod (r ^ c))) :
    Paqbr83B1.fourier83B1 (Paqbr84A1.root84A1 s)
        (Paqbr84A1.root84A1 (q ^ b)) (Paqbr84A1.root84A1 (r ^ c))
        (tagFin85B2 z) (tagFin85B2 w)
      = Paqbr83C3.char3 z w := by
  simp only [Paqbr83B1.fourier83B1, Paqbr83B1.horiz83B1, tagFin85B2,
    Paqbr83C3.char3, Paqbr83C3.char2,
    Paqbr84A1.stdAddChar_mul_eq_root_pow84A1]

/-- The physical horizontal chart of the physical shore is 83C3
`chartOf` at the corresponding `ZMod s` tag. -/
theorem chartH_shoreFin85B2 {s q r b c : ℕ} [NeZero s] [NeZero (q ^ b)]
    [NeZero (r ^ c)]
    (X : Finset (ZMod s × (ZMod (q ^ b) × ZMod (r ^ c)))) (i : Fin s) :
    chartH85B2 q r b c (shoreFin85B2 X) i
      = Paqbr83C3.chartOf X (i.val : ZMod s) := by
  ext h
  constructor
  · intro hh
    obtain ⟨p, hp, hph⟩ := Finset.mem_image.mp hh
    rw [Paqbr83B1.mem_chart83B1] at hp
    obtain ⟨z, hzX, hzi⟩ := Finset.mem_image.mp hp
    have hz1 : z.1 = (i.val : ZMod s) := by
      have hv : z.1.val = i.val := congrArg (fun t => t.1.val) hzi
      rw [← ZMod.natCast_zmod_val z.1, hv]
    have hz2 : z.2 = h := by
      have hp_eq : p = (z.2.1.val, z.2.2.val) :=
        (congrArg Prod.snd hzi).symm
      rw [← hph, hp_eq]
      exact Prod.ext (ZMod.natCast_zmod_val z.2.1).symm
        (ZMod.natCast_zmod_val z.2.2).symm
    rw [Paqbr83C3.mem_chartOf]
    have heq : ((i.val : ZMod s), h) = z := Prod.ext hz1.symm hz2.symm
    rw [heq]
    exact hzX
  · intro hh
    rw [Paqbr83C3.mem_chartOf] at hh
    refine Finset.mem_image.mpr ⟨(h.1.val, h.2.val), ?_, ?_⟩
    · rw [Paqbr83B1.mem_chart83B1]
      refine Finset.mem_image.mpr ⟨((i.val : ZMod s), h), hh, ?_⟩
      apply Prod.ext
      · apply Fin.ext
        show ((i.val : ZMod s)).val = i.val
        exact ZMod.val_natCast_of_lt i.isLt
      · rfl
    · exact Prod.ext (ZMod.natCast_zmod_val h.1)
        (ZMod.natCast_zmod_val h.2)

/-- Row orthogonality of the physical shores from `SpectralPair3`
(canonical roots). -/
theorem hrow_of_spectralPair3_85B2 {s q r b c : ℕ} [NeZero s]
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    {X Y : Finset (ZMod s × (ZMod (q ^ b) × ZMod (r ^ c)))}
    (hspec : Paqbr83C3.SpectralPair3 X Y) :
    ∀ z ∈ shoreFin85B2 X, ∀ z' ∈ shoreFin85B2 X, z ≠ z' →
      ∑ w ∈ shoreFin85B2 Y, Paqbr83B1.fourier83B1 (Paqbr84A1.root84A1 s)
          (Paqbr84A1.root84A1 (q ^ b)) (Paqbr84A1.root84A1 (r ^ c)) z w
        * star (Paqbr83B1.fourier83B1 (Paqbr84A1.root84A1 s)
          (Paqbr84A1.root84A1 (q ^ b)) (Paqbr84A1.root84A1 (r ^ c)) z' w)
        = 0 := by
  intro z hz z' hz' hzz
  obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨x', hx'X, rfl⟩ := Finset.mem_image.mp hz'
  have hxx : x ≠ x' := fun h => hzz (by rw [h])
  rw [shoreFin85B2,
    Finset.sum_image (fun a _ b' _ hab => tagFin_injective85B2 hab)]
  simp only [fourier_tagFin85B2]
  have h := hspec.2.2 x hxX x' hx'X hxx
  have hconj : (∑ w ∈ Y, Paqbr83C3.char3 x w
        * star (Paqbr83C3.char3 x' w))
      = star (∑ w ∈ Y, star (Paqbr83C3.char3 x w)
          * Paqbr83C3.char3 x' w) := by
    rw [star_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [star_mul, star_star, mul_comm]
  rw [hconj, h, star_zero]

/-- Column orthogonality of the physical shores from
`SpectralPair3` (canonical roots). -/
theorem hcol_of_spectralPair3_85B2 {s q r b c : ℕ} [NeZero s]
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    {X Y : Finset (ZMod s × (ZMod (q ^ b) × ZMod (r ^ c)))}
    (hspec : Paqbr83C3.SpectralPair3 X Y) :
    ∀ w ∈ shoreFin85B2 Y, ∀ w' ∈ shoreFin85B2 Y, w ≠ w' →
      ∑ z ∈ shoreFin85B2 X, star (Paqbr83B1.fourier83B1
          (Paqbr84A1.root84A1 s) (Paqbr84A1.root84A1 (q ^ b))
          (Paqbr84A1.root84A1 (r ^ c)) z w)
        * Paqbr83B1.fourier83B1 (Paqbr84A1.root84A1 s)
          (Paqbr84A1.root84A1 (q ^ b)) (Paqbr84A1.root84A1 (r ^ c)) z w'
        = 0 := by
  intro w hw w' hw' hww
  obtain ⟨y, hyY, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨y', hy'Y, rfl⟩ := Finset.mem_image.mp hw'
  have hyy : y ≠ y' := fun h => hww (by rw [h])
  rw [shoreFin85B2,
    Finset.sum_image (fun a _ b' _ hab => tagFin_injective85B2 hab)]
  simp only [fourier_tagFin85B2]
  exact hspec.2.1 y hyY y' hy'Y hyy

/-- **Literal `hChartsOrTile` assembly** (paper §4+§6, `s` odd,
`r` largest prime, `b c ≥ 1`): the verbatim `hChartsOrTile`
statement of 83C3/84A2.  The P5 disjunct (`s ∣ |X|`) is proved here
from the actual pair (`charts_spectralPair2_85B2`, with cross/row/
entry proved, not assumed); the P3 disjunct uses the P3 branch input
`hP3` (A line, verbatim 84A2 shape) and **only** the true
two-primary endpoint `hTwoPrimaryCM` (verbatim 84A2 shape).  The
false arbitrary-Gram endpoint
(`Paqbr84A2.gram_endpoint_false84A2`) is not consumed.  Remaining
explicit inputs: `hP3`, `hDet` (B1 determinant transport, exact
literal shape), `hTwoPrimaryCM` (D line).  The hypotheses
`q < r`, `s < r`, `1 ≤ b`, `1 ≤ c` record the ambient PAQBR shape;
the P5 argument itself needs only `s` odd prime distinct from
`q, r`. -/
theorem hChartsOrTile85B2 {s q r b c : ℕ}
    (hs : s.Prime) (hq : q.Prime) (hr : r.Prime)
    (hsq : s ≠ q) (hsr : s ≠ r) (hqr : q ≠ r) (hsodd : Odd s)
    (_hqr_lt : q < r) (_hsr_lt : s < r) (_hb : 1 ≤ b) (_hc : 1 ≤ c)
    [NeZero s] [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hP3 : ∀ X Y : Finset (ZMod s × (ZMod (q ^ b) × ZMod (r ^ c))),
      Paqbr83C3.SpectralPair3 X Y → X.Nonempty → ¬ s ∣ X.card →
      (∀ x ∈ X, ∀ y ∈ X, x.2 = y.2 → x = y)
        ∧ Paqbr83C3.SpectralPair2 (X.image Prod.snd) (Y.image Prod.snd))
    (hDet : ∀ X Y : Finset (Fin s × ℕ × ℕ),
      (∀ z ∈ X, z.2.1 < q ^ b ∧ z.2.2 < r ^ c) →
      (∀ z ∈ Y, z.2.1 < q ^ b ∧ z.2.2 < r ^ c) →
      X.Nonempty → Y.Nonempty → X.card = Y.card →
      (∀ z ∈ X, ∀ z' ∈ X, z ≠ z' →
        ∑ w ∈ Y, Paqbr83B1.fourier83B1 (Paqbr84A1.root84A1 s)
            (Paqbr84A1.root84A1 (q ^ b)) (Paqbr84A1.root84A1 (r ^ c)) z w
          * star (Paqbr83B1.fourier83B1 (Paqbr84A1.root84A1 s)
            (Paqbr84A1.root84A1 (q ^ b)) (Paqbr84A1.root84A1 (r ^ c))
            z' w)
          = 0) →
      (∀ w ∈ Y, ∀ w' ∈ Y, w ≠ w' →
        ∑ z ∈ X, star (Paqbr83B1.fourier83B1 (Paqbr84A1.root84A1 s)
            (Paqbr84A1.root84A1 (q ^ b)) (Paqbr84A1.root84A1 (r ^ c))
            z w)
          * Paqbr83B1.fourier83B1 (Paqbr84A1.root84A1 s)
            (Paqbr84A1.root84A1 (q ^ b)) (Paqbr84A1.root84A1 (r ^ c))
            z w'
          = 0) →
      s ∣ Y.card →
      ∀ mm : ℕ, ∀ hm : ∀ l, Paqbr83B1.m83B1 X l = mm,
        ∀ hb' : ∀ j, Paqbr83B1.bj83B1 Y j = mm, ∀ l j,
          IsUnit (Matrix.reindex (finCongr (hm l)) (finCongr (hb' j))
            (blockC85B2 q r b c X Y l j)).det)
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
  refine Paqbr84A2.hChartsOrTile_of_dvd_branches84A2 ?_ hP3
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
  have hrow' := hrow_of_spectralPair3_85B2 hspec
  have hcol' := hcol_of_spectralPair3_85B2 hspec
  have hcard' : (shoreFin85B2 X).card = (shoreFin85B2 Y).card := by
    rw [card_shoreFin85B2, card_shoreFin85B2]
    exact hspec.1
  have hsn' : s ∣ (shoreFin85B2 Y).card := by
    rw [card_shoreFin85B2, ← hspec.1]
    exact hdvd
  obtain ⟨mm, -, -, -, -, hcharts, -, -⟩ :=
    charts_spectralPair2_85B2 hs hq hr hsq hsr hqr hsodd
      (bounds_shoreFin85B2 X) (bounds_shoreFin85B2 Y)
      (nonempty_shoreFin85B2 hXne) (nonempty_shoreFin85B2 hYne)
      hcard' hrow' hcol' hsn'
      (hDet (shoreFin85B2 X) (shoreFin85B2 Y)
        (bounds_shoreFin85B2 X) (bounds_shoreFin85B2 Y)
        (nonempty_shoreFin85B2 hXne) (nonempty_shoreFin85B2 hYne)
        hcard' hrow' hcol' hsn')
  intro l j
  obtain ⟨i, hi⟩ : ∃ i : Fin s, (i.val : ZMod s) = l :=
    ⟨⟨l.val, ZMod.val_lt l⟩, ZMod.natCast_zmod_val l⟩
  obtain ⟨i', hi'⟩ : ∃ i' : Fin s, (i'.val : ZMod s) = j :=
    ⟨⟨j.val, ZMod.val_lt j⟩, ZMod.natCast_zmod_val j⟩
  rw [← hi, ← hi', ← chartH_shoreFin85B2 X i,
    ← chartH_shoreFin85B2 Y i']
  exact hcharts i i'


/-! ## Regression examples (literal, true calls) -/

/-- Concrete horizontal chart: `s = 3, q = 2, r = 5, b = c = 1`,
chart at tag `0` of `{(0,(0,0)), (1,(1,2))}` is `{(0,0)}`. -/
theorem regression_chartH85B2 :
    chartH85B2 2 5 1 1 ({(0, (0, 0)), (1, (1, 2))} :
      Finset (Fin 3 × ℕ × ℕ)) 0 = {(0, 0)} := by
  decide

/-- Concrete entry value: singleton shores, the actual complex chart
block entry is `1` (via `blockC_apply85B2`; the `char2` form is
`entry85B2`). -/
theorem regression_entry85B2
    (i : Fin (Paqbr83B1.m83B1 ({(0, (0, 0))} :
      Finset (Fin 3 × ℕ × ℕ)) 0))
    (t : Fin (Paqbr83B1.bj83B1 ({(0, (0, 0))} :
      Finset (Fin 3 × ℕ × ℕ)) 0)) :
    blockC85B2 2 5 1 1 ({(0, (0, 0))} : Finset (Fin 3 × ℕ × ℕ))
        ({(0, (0, 0))} : Finset (Fin 3 × ℕ × ℕ)) 0 0 i t = 1 := by
  have hchart : Paqbr83B1.chart83B1 ({(0, (0, 0))} :
      Finset (Fin 3 × ℕ × ℕ)) 0 = {(0, 0)} := by decide
  have hp : ((Paqbr84B1.eX84 ({(0, (0, 0))} :
      Finset (Fin 3 × ℕ × ℕ)) 0).symm i).1 = (0, 0) := by
    have hmem : ((Paqbr84B1.eX84 ({(0, (0, 0))} :
        Finset (Fin 3 × ℕ × ℕ)) 0).symm i).1
        ∈ Paqbr83B1.chart83B1 ({(0, (0, 0))} :
          Finset (Fin 3 × ℕ × ℕ)) 0 :=
      ((Paqbr84B1.eX84 ({(0, (0, 0))} :
        Finset (Fin 3 × ℕ × ℕ)) 0).symm i).2
    rw [hchart] at hmem
    exact Finset.mem_singleton.mp hmem
  have hu : ((Paqbr84B1.eY84 ({(0, (0, 0))} :
      Finset (Fin 3 × ℕ × ℕ)) 0).symm t).1 = (0, 0) := by
    have hmem : ((Paqbr84B1.eY84 ({(0, (0, 0))} :
        Finset (Fin 3 × ℕ × ℕ)) 0).symm t).1
        ∈ Paqbr83B1.chart83B1 ({(0, (0, 0))} :
          Finset (Fin 3 × ℕ × ℕ)) 0 :=
      ((Paqbr84B1.eY84 ({(0, (0, 0))} :
        Finset (Fin 3 × ℕ × ℕ)) 0).symm t).2
    rw [hchart] at hmem
    exact Finset.mem_singleton.mp hmem
  rw [blockC_apply85B2, hp, hu]
  simp [Paqbr83B1.horiz83B1]

/-- Cross/row/entry genuinely called at concrete primes
`s = 3, q = 2, r = 5, b = c = 1` (abstract actual shores, row
orthogonality at canonical roots as hypothesis). -/
theorem regression_cross_row_entry85B2 {X Y : Finset (Fin 3 × ℕ × ℕ)}
    (hXb : ∀ z ∈ X, z.2.1 < 2 ^ 1 ∧ z.2.2 < 5 ^ 1)
    (hYb : ∀ z ∈ Y, z.2.1 < 2 ^ 1 ∧ z.2.2 < 5 ^ 1)
    (hrow : ∀ z ∈ X, ∀ z' ∈ X, z ≠ z' →
      ∑ w ∈ Y, Paqbr83B1.fourier83B1 (Paqbr84A1.root84A1 3)
          (Paqbr84A1.root84A1 (2 ^ 1)) (Paqbr84A1.root84A1 (5 ^ 1)) z w
        * star (Paqbr83B1.fourier83B1 (Paqbr84A1.root84A1 3)
          (Paqbr84A1.root84A1 (2 ^ 1)) (Paqbr84A1.root84A1 (5 ^ 1)) z' w)
        = 0)
    {l l' : Fin 3} (hne : l ≠ l') (j k : Fin 3) :
    (blockC85B2 2 5 1 1 X Y l j * (blockC85B2 2 5 1 1 X Y l' j)ᴴ
      = blockC85B2 2 5 1 1 X Y l k * (blockC85B2 2 5 1 1 X Y l' k)ᴴ)
    ∧ (∑ j, blockC85B2 2 5 1 1 X Y l j
        * (blockC85B2 2 5 1 1 X Y l j)ᴴ
      = (Y.card : ℂ) • (1 : Matrix (Fin (Paqbr83B1.m83B1 X l))
          (Fin (Paqbr83B1.m83B1 X l)) ℂ))
    ∧ ∀ (i : Fin (Paqbr83B1.m83B1 X l))
        (t : Fin (Paqbr83B1.bj83B1 Y j)),
        blockC85B2 2 5 1 1 X Y l j i t
          = Paqbr83C3.char2
              (horPt85B2 2 5 1 1 ((Paqbr84B1.eX84 X l).symm i).1)
              (horPt85B2 2 5 1 1 ((Paqbr84B1.eY84 Y j).symm t).1) :=
  ⟨cross85B2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hXb hYb hrow hne j k,
    rowGram85B2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hXb hYb hrow l,
    fun i t => entry85B2 hXb hYb l j i t⟩

/-- P5 core genuinely called at concrete primes `s = 3, q = 2,
r = 5, b = c = 1`, with the literal determinant input as the named
residual hypothesis. -/
theorem regression_charts85B2 {X Y : Finset (Fin 3 × ℕ × ℕ)}
    (hXb : ∀ z ∈ X, z.2.1 < 2 ^ 1 ∧ z.2.2 < 5 ^ 1)
    (hYb : ∀ z ∈ Y, z.2.1 < 2 ^ 1 ∧ z.2.2 < 5 ^ 1)
    (hXne : X.Nonempty) (hYne : Y.Nonempty) (hcard : X.card = Y.card)
    (hrow : ∀ z ∈ X, ∀ z' ∈ X, z ≠ z' →
      ∑ w ∈ Y, Paqbr83B1.fourier83B1 (Paqbr84A1.root84A1 3)
          (Paqbr84A1.root84A1 (2 ^ 1)) (Paqbr84A1.root84A1 (5 ^ 1)) z w
        * star (Paqbr83B1.fourier83B1 (Paqbr84A1.root84A1 3)
          (Paqbr84A1.root84A1 (2 ^ 1)) (Paqbr84A1.root84A1 (5 ^ 1)) z' w)
        = 0)
    (hcol : ∀ w ∈ Y, ∀ w' ∈ Y, w ≠ w' →
      ∑ z ∈ X, star (Paqbr83B1.fourier83B1 (Paqbr84A1.root84A1 3)
          (Paqbr84A1.root84A1 (2 ^ 1)) (Paqbr84A1.root84A1 (5 ^ 1)) z w)
        * Paqbr83B1.fourier83B1 (Paqbr84A1.root84A1 3)
          (Paqbr84A1.root84A1 (2 ^ 1)) (Paqbr84A1.root84A1 (5 ^ 1)) z w'
        = 0)
    (hsn : 3 ∣ Y.card)
    (hDet : ∀ mm : ℕ, ∀ hm : ∀ l, Paqbr83B1.m83B1 X l = mm,
      ∀ hb : ∀ j, Paqbr83B1.bj83B1 Y j = mm, ∀ l j,
        IsUnit (Matrix.reindex (finCongr (hm l)) (finCongr (hb j))
          (blockC85B2 2 5 1 1 X Y l j)).det) :
    ∃ mm : ℕ, 0 < mm ∧ 3 * mm = Y.card
      ∧ ∀ l j, Paqbr83C3.SpectralPair2 (chartH85B2 2 5 1 1 X l)
          (chartH85B2 2 5 1 1 Y j) := by
  obtain ⟨mm, hpos, hsm, -, -, hcharts, -, -⟩ :=
    charts_spectralPair2_85B2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by decide)
      hXb hYb hXne hYne hcard hrow hcol hsn hDet
  exact ⟨mm, hpos, hsm, hcharts⟩

/-- Literal `hChartsOrTile` genuinely called at concrete primes
`s = 3` (odd), `q = 2`, `r = 5` (largest), `b = c = 1`, with the
P3/determinant/two-primary-endpoint inputs as named residual
hypotheses in their exact literal shapes. -/
theorem regression_hChartsOrTile85B2
    (hP3 : ∀ X Y : Finset (ZMod 3 × (ZMod (2 ^ 1) × ZMod (5 ^ 1))),
      Paqbr83C3.SpectralPair3 X Y → X.Nonempty → ¬ 3 ∣ X.card →
      (∀ x ∈ X, ∀ y ∈ X, x.2 = y.2 → x = y)
        ∧ Paqbr83C3.SpectralPair2 (X.image Prod.snd) (Y.image Prod.snd))
    (hDet : ∀ X Y : Finset (Fin 3 × ℕ × ℕ),
      (∀ z ∈ X, z.2.1 < 2 ^ 1 ∧ z.2.2 < 5 ^ 1) →
      (∀ z ∈ Y, z.2.1 < 2 ^ 1 ∧ z.2.2 < 5 ^ 1) →
      X.Nonempty → Y.Nonempty → X.card = Y.card →
      (∀ z ∈ X, ∀ z' ∈ X, z ≠ z' →
        ∑ w ∈ Y, Paqbr83B1.fourier83B1 (Paqbr84A1.root84A1 3)
            (Paqbr84A1.root84A1 (2 ^ 1)) (Paqbr84A1.root84A1 (5 ^ 1))
            z w
          * star (Paqbr83B1.fourier83B1 (Paqbr84A1.root84A1 3)
            (Paqbr84A1.root84A1 (2 ^ 1)) (Paqbr84A1.root84A1 (5 ^ 1))
            z' w)
          = 0) →
      (∀ w ∈ Y, ∀ w' ∈ Y, w ≠ w' →
        ∑ z ∈ X, star (Paqbr83B1.fourier83B1 (Paqbr84A1.root84A1 3)
            (Paqbr84A1.root84A1 (2 ^ 1)) (Paqbr84A1.root84A1 (5 ^ 1))
            z w)
          * Paqbr83B1.fourier83B1 (Paqbr84A1.root84A1 3)
            (Paqbr84A1.root84A1 (2 ^ 1)) (Paqbr84A1.root84A1 (5 ^ 1))
            z w'
          = 0) →
      3 ∣ Y.card →
      ∀ mm : ℕ, ∀ hm : ∀ l, Paqbr83B1.m83B1 X l = mm,
        ∀ hb' : ∀ j, Paqbr83B1.bj83B1 Y j = mm, ∀ l j,
          IsUnit (Matrix.reindex (finCongr (hm l)) (finCongr (hb' j))
            (blockC85B2 2 5 1 1 X Y l j)).det)
    (hTwoPrimaryCM :
      ∀ A B : Finset (ZMod (2 ^ 1) × ZMod (5 ^ 1)),
        Paqbr83C3.SpectralPair2 A B →
        ∃ (D : Finset (ZMod (2 ^ 1) × ZMod (5 ^ 1))) (I J : Finset ℕ),
          Paqbr82D2.TilesWith B D ∧ Paqbr83C3.CMProfile2 B I J
            ∧ Paqbr83C3.ExactPureProfile2 B I J) :
    ∀ X Y : Finset (ZMod 3 × (ZMod (2 ^ 1) × ZMod (5 ^ 1))),
      Paqbr83C3.SpectralPair3 X Y → X.Nonempty →
      (∀ l j : ZMod 3, Paqbr83C3.SpectralPair2
          (Paqbr83C3.chartOf X l) (Paqbr83C3.chartOf Y j))
        ∨ ∃ D, Paqbr82D2.TilesWith X D :=
  hChartsOrTile85B2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hP3 hDet hTwoPrimaryCM

#check @blockC85B2
#check @adjC_eq_conjTranspose85B2
#check @entry85B2
#check @cross85B2
#check @rowGram85B2
#check @chartHEquiv85B2
#check @charts_spectralPair2_85B2
#check @fourier_tagFin85B2
#check @chartH_shoreFin85B2
#check @hrow_of_spectralPair3_85B2
#check @hcol_of_spectralPair3_85B2
#check @hChartsOrTile85B2
#check @regression_chartH85B2
#check @regression_entry85B2
#check @regression_cross_row_entry85B2
#check @regression_charts85B2
#check @regression_hChartsOrTile85B2

#print axioms adjC_eq_conjTranspose85B2
#print axioms entry85B2
#print axioms cross85B2
#print axioms rowGram85B2
#print axioms charts_spectralPair2_85B2
#print axioms fourier_tagFin85B2
#print axioms chartH_shoreFin85B2
#print axioms hChartsOrTile85B2
#print axioms regression_chartH85B2
#print axioms regression_entry85B2
#print axioms regression_cross_row_entry85B2
#print axioms regression_charts85B2
#print axioms regression_hChartsOrTile85B2


end Paqbr85B2
