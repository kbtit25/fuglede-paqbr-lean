module

public import Mathlib
public import PaqBRC.PaqbrBatch83A2
public import PaqBRC.PaqbrBatch83C3

@[expose] public section

namespace Paqbr84A2

open Finset Matrix Paqbr83C3

/-!
# Batch84 A2: literal Fourier consumer for the P3 graph tiling, and the
# P3/P5 (`hChartsOrTile`) assembly layer

Paper §3 (P3, `s ∤ n`) and §4 (P5, `s ∣ n`), §6 assembly.  This module
is the Batch84 replacement for the Batch83 A2 endpoint consumption.

## Why `Paqbr83A2.graph_tiling_conditional83A2` is deprecated / not consumed

That theorem's named hypothesis `hTwoPrimarySpectralTileEndpoint` is

  `∀ A Y, A.Nonempty → (∃ M : Matrix A Y ℂ, M * Mᴴ = A.card • 1) →
     ∃ D : Set H, A tiles H by D`.

The matrix `M` there is an **arbitrary** Gram matrix: nothing ties its
entries to the Fourier characters of `A` and `Y`.  Such an `M` always
exists — take `Y = A` and `M = √|A| • I` (`gram_exists_any84A2` below) —
for *every* finset `A`, spectral or not.  Hence that endpoint hypothesis
is not the two-primary spectral⇒tile theorem at all: it asserts that
every nonempty `A ⊆ H` tiles `H`, which is false
(`gram_endpoint_false84A2`: a 3-element subset of `ZMod 2 × ZMod 2`
cannot tile, `3 ∤ 4`).  An arbitrary Gram identity cannot certify a
spectral set, and no ordinary (Fourier) endpoint can discharge that
hypothesis.  It is therefore **explicitly abandoned**: nothing in this
module consumes `graph_tiling_conditional83A2`, and it must not be cited
as the P3 consumption step.  (The theorem itself is not false — it is a
conditional whose hypothesis is false at the stated generality, hence
useless for the assembly.)

What a genuine spectral pair gives is strictly more: the Gram matrix
with **literal Fourier entries** `M x y = star (char2 x y)`
(`spectralPair2_gram84A2`, Fourier ⇒ Gram).  The converse direction
fails by the counterexample above: Gram existence holds for the
3-element non-tile, while no Fourier spectral pair / tiling conclusion
is available for it.  So the arbitrary-Gram endpoint is strictly
stronger (indeed false) than the Fourier endpoint.

## The literal consumer proved here

The sole explicit endpoint hypothesis is the true two-primary
spectral⇒tile endpoint in the exact conclusion shape used by Batch83
C3's fixed-mate wiring (`p6_forward_of_fixed_mate`): for a genuine
`SpectralPair2 A B` there are `D I J` with

  `TilesWith B D ∧ CMProfile2 B I J ∧ ExactPureProfile2 B I J`,

i.e. the `TilesWith B D ∧ CMProfile2 B IB JB ∧ ExactPureProfile2 B IB JB`
conclusion of C3's `hP4`, but with `D I J` existential per pair (the
uniformity of one `D` over all mates of a fixed `A` is C3's `hP4`
itself, a separate residual, not needed for P3).  This combined form is
exactly C3's `hTwoPrimary` + `hTileCM` composed
(`twoPrimaryCM_of_twoPrimary_tileCM84A2`), and it implies C3's
`hTwoPrimary` both-shores form (`twoPrimary_of_twoPrimaryCM84A2`), so
no strength is added or lost relative to the C3 interface.

`graph_tiling_fourier84A2`: from a genuine horizontal
`SpectralPair2 (X.image Prod.snd) B` (the P3 output: `X ⊆ C_s × H` a
graph over its horizontal projection, projections a genuine spectral
pair in `H = ZMod (q^b) × ZMod (r^c)`) and that endpoint alone, `X`
tiles `C_s × H` by the full-fibre complement `univ ×ˢ D`
(the `C_s × D` form; the right-hand disjunct shape of `hChartsOrTile`),
with the horizontal CM / exact pure profile retained.

## Assembly layer (B3)

`hChartsOrTile_of_dvd_branches84A2` proves the `hChartsOrTile`
statement of `Paqbr83C3.paqbr_cyclic_iff_conditional` from the two
branches' actual `SpectralPair2` conclusions — P5 (`s ∣ |X|`): every
literal chart pair is a genuine horizontal spectral pair; P3
(`s ∤ |X|`): `X` is a graph and the horizontal projections are a
genuine spectral pair — plus the true endpoint.  `hChartsOrTile`
itself is not assumed.  `paqbr_cyclic_iff_of_branches84A2` plugs this
into C3's conditional cyclic iff.

## Residuals (named hypotheses, NOT proved here)

* `hTwoPrimaryCM` — two-primary spectral⇒tile + tiling⇒CM/exact
  profile (Song–Wang + Coven–Meyerowitz necessity; C1/C3 lines).
  Equivalent to C3's `hTwoPrimary ∧ hTileCM` by the two composition
  lemmas below.
* P3 branch input (`hP3`): graph injectivity + horizontal projections
  `SpectralPair2` when `s ∤ |X|` (A1 line: dephased chart law).
* P5 branch input (`hP5`): all chart pairs `SpectralPair2` when
  `s ∣ |X|` (B1/B2 lines).
* For the cyclic corollary only: C3's `hTileCM`, `hP4` (common
  complement uniformity) and `hReverse`, verbatim.

No new supply predicate is introduced; every residual is an inline
named hypothesis.  No unconditional PAQBR top theorem is claimed.
-/

/-- Literal Fourier entries are unit-modulus: `star (char2 x y) * char2 x y = 1`. -/
theorem star_char2_mul_self84A2 {q r b c : ℕ} [NeZero (q ^ b)]
    [NeZero (r ^ c)] (x y : ZMod (q ^ b) × ZMod (r ^ c)) :
    star (char2 x y) * char2 x y = 1 := by
  have h1 : ∀ {n : ℕ} [NeZero n] (u : ZMod n),
      star (ZMod.stdAddChar u) * ZMod.stdAddChar u = 1 := by
    intro n _ u
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq]
    simp [ZMod.stdAddChar_apply, Circle.norm_coe]
  rw [char2, star_mul]
  calc (star (ZMod.stdAddChar (x.2 * y.2))
        * star (ZMod.stdAddChar (x.1 * y.1)))
        * (ZMod.stdAddChar (x.1 * y.1) * ZMod.stdAddChar (x.2 * y.2))
      = (star (ZMod.stdAddChar (x.1 * y.1)) * ZMod.stdAddChar (x.1 * y.1))
        * (star (ZMod.stdAddChar (x.2 * y.2))
          * ZMod.stdAddChar (x.2 * y.2)) := by ring
    _ = 1 := by rw [h1, h1, mul_one]

/-- **Fourier ⇒ Gram, with literal entries.**  A genuine horizontal
spectral pair `SpectralPair2 A B` yields a Gram matrix whose entries
are exactly the (conjugated) Fourier characters — not an arbitrary
matrix.  This is the direction that is true; the converse (arbitrary
Gram existence ⇒ spectral/tile) is false, see
`gram_endpoint_false84A2`. -/
theorem spectralPair2_gram84A2 {q r b c : ℕ} [NeZero (q ^ b)]
    [NeZero (r ^ c)] {A B : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : SpectralPair2 A B) :
    ∃ M : Matrix A B ℂ,
      M * Mᴴ = (A.card : ℂ) • (1 : Matrix A A ℂ)
        ∧ ∀ x y, M x y = star (char2 x.1 y.1) := by
  refine ⟨Matrix.of (fun x y => star (char2 x.1 y.1)), ?_,
    fun _ _ => rfl⟩
  ext x x'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  have hsum : (∑ y : B, star (char2 x.1 y.1) * star (star (char2 x'.1 y.1)))
      = ∑ y ∈ B, star (char2 x.1 y) * char2 x'.1 y := by
    simp only [star_star]
    exact Finset.sum_coe_sort B (fun y => star (char2 x.1 y) * char2 x'.1 y)
  rw [hsum]
  by_cases hxx : x = x'
  · subst hxx
    have hdiag : (∑ y ∈ B, star (char2 x.1 y) * char2 x.1 y)
        = (B.card : ℂ) := by
      rw [Finset.sum_congr rfl (fun y _ => star_char2_mul_self84A2 x.1 y),
        Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hdiag, ← h.1]
    simp
  · have hne : x.1 ≠ x'.1 := fun hh => hxx (Subtype.ext hh)
    rw [h.2.2 x.1 x.2 x'.1 x'.2 hne]
    simp [Matrix.one_apply_ne hxx]

/-- **Arbitrary Gram matrices always exist.**  For *every* finset `A`
(spectral or not, tiling or not) there is a matrix indexed by `A × A`
with Gram `|A| • I`, namely `√|A| • I`.  Hence an endpoint quantified
over arbitrary Gram matrices (Batch83 A2's
`hTwoPrimarySpectralTileEndpoint`) says every nonempty set tiles —
strictly stronger than, and not implied by, the Fourier endpoint. -/
theorem gram_exists_any84A2 {H : Type*} [DecidableEq H] (A : Finset H) :
    ∃ M : Matrix A A ℂ, M * Mᴴ = (A.card : ℂ) • (1 : Matrix A A ℂ) := by
  classical
  set c : ℂ := ((Real.sqrt A.card : ℝ) : ℂ) with hc
  have hstar : star c = c := by simp [hc]
  have hcc : c * star c = (A.card : ℂ) := by
    rw [hstar, hc, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg A.card)]
    push_cast
    ring
  refine ⟨c • 1, ?_⟩
  calc (c • (1 : Matrix A A ℂ)) * (c • 1)ᴴ
      = (c * star c) • (1 : Matrix A A ℂ) := by
        rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    _ = (A.card : ℂ) • 1 := by rw [hcc]

/-- **Graph tiling lift (unconditional kernel).**  If `X ⊆ S × H` is a
graph over its horizontal projection (second coordinate injective on
`X`) and the projection tiles `H` with complement `D`, then `X` tiles
`S × H` with the full-fibre complement `univ ×ˢ D` (the `C_s × D`
form).  Finset-complement form of Batch82C2's `graph_tiling_prod82C2`. -/
theorem tilesWith_graph_of_tilesWith_proj84A2 {S H : Type*}
    [AddCommGroup S] [AddCommGroup H] [Fintype S] [DecidableEq S]
    [DecidableEq H] {X : Finset (S × H)} {D : Finset H}
    (hinj : ∀ x ∈ X, ∀ y ∈ X, x.2 = y.2 → x = y)
    (hD : Paqbr82D2.TilesWith (X.image Prod.snd) D) :
    Paqbr82D2.TilesWith X (Finset.univ ×ˢ D) := by
  intro z
  obtain ⟨⟨⟨a, ha⟩, ⟨d, hd⟩⟩, hsum, huniq⟩ := hD z.2
  obtain ⟨x, hxX, hxa⟩ := Finset.mem_image.mp ha
  refine ⟨(⟨x, hxX⟩, ⟨(z.1 - x.1, d),
    Finset.mem_product.mpr ⟨Finset.mem_univ _, hd⟩⟩), ?_, ?_⟩
  · apply Prod.ext
    · show x.1 + (z.1 - x.1) = z.1
      abel
    · show x.2 + d = z.2
      rw [hxa]
      exact hsum
  · rintro ⟨⟨x', hx'⟩, ⟨⟨u, d'⟩, hud'⟩⟩ hb
    have hd' : d' ∈ D := (Finset.mem_product.mp hud').2
    have h1 : x'.1 + u = z.1 := by
      have := congrArg Prod.fst hb
      simpa using this
    have h2 : x'.2 + d' = z.2 := by
      have := congrArg Prod.snd hb
      simpa using this
    have heq := huniq
      (⟨x'.2, Finset.mem_image.mpr ⟨x', hx', rfl⟩⟩, ⟨d', hd'⟩) h2
    have hx2 : x'.2 = a :=
      congrArg (fun p : (X.image Prod.snd) × D => p.1.val) heq
    have hd2 : d' = d :=
      congrArg (fun p : (X.image Prod.snd) × D => p.2.val) heq
    have hxx : x' = x := hinj x' hx' x hxX (by rw [hx2, hxa])
    apply Prod.ext
    · exact Subtype.ext hxx
    · apply Subtype.ext
      apply Prod.ext
      · show u = z.1 - x.1
        rw [← h1, hxx]
        abel
      · exact hd2

/-- **Literal actual Fourier consumer (P3 graph tiling).**  Sole
explicit endpoint hypothesis `hTwoPrimaryCM`: the true two-primary
spectral⇒tile endpoint with CM conclusion, in the exact
`TilesWith B D ∧ CMProfile2 B I J ∧ ExactPureProfile2 B I J` shape of
Batch83 C3's fixed-mate wiring.  From a genuine horizontal
`SpectralPair2 (X.image Prod.snd) B` and graph injectivity of `X`,
the projection tiles `H` with CM/exact profile and `X` tiles
`C_s × H` by `univ ×ˢ D` (right-disjunct shape of `hChartsOrTile`).
No arbitrary Gram matrix is used anywhere. -/
theorem graph_tiling_fourier84A2 {s q r b c : ℕ} [NeZero s]
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    {X : Finset (ZMod s × (ZMod (q ^ b) × ZMod (r ^ c)))}
    {B : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (hinj : ∀ x ∈ X, ∀ y ∈ X, x.2 = y.2 → x = y)
    (hspec : SpectralPair2 (X.image Prod.snd) B)
    (hTwoPrimaryCM :
      ∀ A B : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
        SpectralPair2 A B →
        ∃ (D : Finset (ZMod (q ^ b) × ZMod (r ^ c))) (I J : Finset ℕ), Paqbr82D2.TilesWith B D ∧ CMProfile2 B I J
          ∧ ExactPureProfile2 B I J) :
    ∃ (D : Finset (ZMod (q ^ b) × ZMod (r ^ c))) (I J : Finset ℕ),
      Paqbr82D2.TilesWith (X.image Prod.snd) D
        ∧ CMProfile2 (X.image Prod.snd) I J
        ∧ ExactPureProfile2 (X.image Prod.snd) I J
        ∧ Paqbr82D2.TilesWith X (Finset.univ ×ˢ D)
        ∧ X.card = (X.image Prod.snd).card
        ∧ ((Finset.univ : Finset (ZMod s)) ×ˢ D).card = s * D.card := by
  obtain ⟨D, I, J, htile, hCM, hExact⟩ :=
    hTwoPrimaryCM B (X.image Prod.snd) hspec.symm
  refine ⟨D, I, J, htile, hCM, hExact,
    tilesWith_graph_of_tilesWith_proj84A2 hinj htile, ?_, ?_⟩
  · exact (Finset.card_image_of_injOn hinj).symm
  · rw [Finset.card_product, Finset.card_univ, ZMod.card]

/-- Both-shores form: projections of `X` and `Y` a genuine horizontal
spectral pair, both graphs, gives both product tilings (each shore
with its own full-fibre complement and CM/exact profile). -/
theorem graph_tiling_both_fourier84A2 {s q r b c : ℕ} [NeZero s]
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    {X Y : Finset (ZMod s × (ZMod (q ^ b) × ZMod (r ^ c)))}
    (hinjX : ∀ x ∈ X, ∀ y ∈ X, x.2 = y.2 → x = y)
    (hinjY : ∀ x ∈ Y, ∀ y ∈ Y, x.2 = y.2 → x = y)
    (hspec : SpectralPair2 (X.image Prod.snd) (Y.image Prod.snd))
    (hTwoPrimaryCM :
      ∀ A B : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
        SpectralPair2 A B →
        ∃ (D : Finset (ZMod (q ^ b) × ZMod (r ^ c))) (I J : Finset ℕ), Paqbr82D2.TilesWith B D ∧ CMProfile2 B I J
          ∧ ExactPureProfile2 B I J) :
    (∃ (D : Finset (ZMod (q ^ b) × ZMod (r ^ c))) (I J : Finset ℕ), Paqbr82D2.TilesWith X (Finset.univ ×ˢ D)
      ∧ CMProfile2 (X.image Prod.snd) I J
      ∧ ExactPureProfile2 (X.image Prod.snd) I J)
    ∧ ∃ (D : Finset (ZMod (q ^ b) × ZMod (r ^ c))) (I J : Finset ℕ), Paqbr82D2.TilesWith Y (Finset.univ ×ˢ D)
      ∧ CMProfile2 (Y.image Prod.snd) I J
      ∧ ExactPureProfile2 (Y.image Prod.snd) I J := by
  obtain ⟨D, I, J, -, hCM, hExact, htile, -, -⟩ :=
    graph_tiling_fourier84A2 hinjX hspec hTwoPrimaryCM
  obtain ⟨D', I', J', -, hCM', hExact', htile', -, -⟩ :=
    graph_tiling_fourier84A2 hinjY hspec.symm hTwoPrimaryCM
  exact ⟨⟨D, I, J, htile, hCM, hExact⟩,
    ⟨D', I', J', htile', hCM', hExact'⟩⟩

/-- The combined endpoint is exactly C3's `hTwoPrimary` + `hTileCM`
composed (verbatim shapes from `p6_forward_of_fixed_mate`): no extra
strength is smuggled into `hTwoPrimaryCM`. -/
theorem twoPrimaryCM_of_twoPrimary_tileCM84A2 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hTwoPrimary : ∀ A B : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      SpectralPair2 A B →
      (∃ D, Paqbr82D2.TilesWith A D) ∧
        ∃ D, Paqbr82D2.TilesWith B D)
    (hTileCM : ∀ A : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      (∃ D, Paqbr82D2.TilesWith A D) →
      ∃ I J, CMProfile2 A I J ∧ ExactPureProfile2 A I J) :
    ∀ A B : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      SpectralPair2 A B →
      ∃ (D : Finset (ZMod (q ^ b) × ZMod (r ^ c))) (I J : Finset ℕ), Paqbr82D2.TilesWith B D ∧ CMProfile2 B I J
        ∧ ExactPureProfile2 B I J := by
  intro A B hspec
  obtain ⟨-, ⟨D, hD⟩⟩ := hTwoPrimary A B hspec
  obtain ⟨I, J, hCM, hExact⟩ := hTileCM B ⟨D, hD⟩
  exact ⟨D, I, J, hD, hCM, hExact⟩

/-- Conversely the combined endpoint implies C3's `hTwoPrimary`
both-shores form (apply it to the pair and to its symmetric pair). -/
theorem twoPrimary_of_twoPrimaryCM84A2 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hTwoPrimaryCM :
      ∀ A B : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
        SpectralPair2 A B →
        ∃ (D : Finset (ZMod (q ^ b) × ZMod (r ^ c))) (I J : Finset ℕ), Paqbr82D2.TilesWith B D ∧ CMProfile2 B I J
          ∧ ExactPureProfile2 B I J) :
    ∀ A B : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      SpectralPair2 A B →
      (∃ D, Paqbr82D2.TilesWith A D) ∧
        ∃ D, Paqbr82D2.TilesWith B D := by
  intro A B hspec
  obtain ⟨D, -, -, hD, -, -⟩ := hTwoPrimaryCM B A hspec.symm
  obtain ⟨D', -, -, hD', -, -⟩ := hTwoPrimaryCM A B hspec
  exact ⟨⟨D, hD⟩, ⟨D', hD'⟩⟩

/-- **B3 assembly layer: `hChartsOrTile` from the two branches.**
Inputs are the branches' actual `SpectralPair2` conclusions, split by
the cardinality dichotomy of the paper — P5 (`s ∣ |X|`): every literal
chart pair `chartOf X l, chartOf Y j` is a genuine horizontal spectral
pair; P3 (`s ∤ |X|`): `X` is a graph over its horizontal projection
and the projections form a genuine horizontal spectral pair — plus the
true two-primary endpoint.  Conclusion is verbatim the
`hChartsOrTile` hypothesis shape of
`Paqbr83C3.paqbr_cyclic_iff_conditional` (with `s` for its `r`).
`hChartsOrTile` itself is not assumed; the P3 disjunct is discharged
by `graph_tiling_fourier84A2`, the P5 disjunct is the chart input. -/
theorem hChartsOrTile_of_dvd_branches84A2 {s q r b c : ℕ} [NeZero s]
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hP5 : ∀ X Y : Finset (ZMod s × (ZMod (q ^ b) × ZMod (r ^ c))),
      SpectralPair3 X Y → X.Nonempty → s ∣ X.card →
      ∀ l j : ZMod s, SpectralPair2 (chartOf X l) (chartOf Y j))
    (hP3 : ∀ X Y : Finset (ZMod s × (ZMod (q ^ b) × ZMod (r ^ c))),
      SpectralPair3 X Y → X.Nonempty → ¬ s ∣ X.card →
      (∀ x ∈ X, ∀ y ∈ X, x.2 = y.2 → x = y)
        ∧ SpectralPair2 (X.image Prod.snd) (Y.image Prod.snd))
    (hTwoPrimaryCM :
      ∀ A B : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
        SpectralPair2 A B →
        ∃ (D : Finset (ZMod (q ^ b) × ZMod (r ^ c))) (I J : Finset ℕ), Paqbr82D2.TilesWith B D ∧ CMProfile2 B I J
          ∧ ExactPureProfile2 B I J) :
    ∀ X Y : Finset (ZMod s × (ZMod (q ^ b) × ZMod (r ^ c))),
      SpectralPair3 X Y → X.Nonempty →
      (∀ l j : ZMod s, SpectralPair2 (chartOf X l) (chartOf Y j)) ∨
        ∃ D, Paqbr82D2.TilesWith X D := by
  intro X Y hspec hXne
  by_cases hdvd : s ∣ X.card
  · exact Or.inl (hP5 X Y hspec hXne hdvd)
  · obtain ⟨hinj, hproj⟩ := hP3 X Y hspec hXne hdvd
    obtain ⟨D, -, -, -, -, -, htile, -, -⟩ :=
      graph_tiling_fourier84A2 hinj hproj hTwoPrimaryCM
    exact Or.inr ⟨Finset.univ ×ˢ D, htile⟩

/-- The 3-element subset of `ZMod 2 × ZMod 2` used to refute the
arbitrary-Gram endpoint: it admits an arbitrary Gram matrix
(`gram_exists_any84A2`) but cannot tile, since `3 ∤ 4`. -/
def gramCounterexample84A2 : Finset (ZMod (2 ^ 1) × ZMod (2 ^ 1)) :=
  {(0, 0), (1, 0), (0, 1)}

theorem gramCounterexample_card84A2 : gramCounterexample84A2.card = 3 := by
  decide

/-- **The arbitrary-Gram endpoint is false.**  This is verbatim the
hypothesis shape of `Paqbr83A2.graph_tiling_conditional83A2`'s
`hTwoPrimarySpectralTileEndpoint` at `H = ZMod (2^1) × ZMod (2^1)`:
every nonempty `A` admitting an arbitrary Gram matrix over some `Y`
tiles.  Taking `A = Y = gramCounterexample84A2` and
`M = √3 • I` (`gram_exists_any84A2`) satisfies the Gram hypothesis,
but a 3-element set cannot tile a 4-element group.  Hence that
endpoint is strictly stronger than the Fourier endpoint — indeed
unprovable, because false — and `graph_tiling_conditional83A2` is
deprecated as a consumption step (see module header).  Contrast
`spectralPair2_gram84A2`: a genuine Fourier spectral pair does give a
Gram matrix, with literal character entries. -/
theorem gram_endpoint_false84A2 :
    ¬ ∀ (A Y : Finset (ZMod (2 ^ 1) × ZMod (2 ^ 1))), A.Nonempty →
      (∃ M : Matrix A Y ℂ,
        M * Mᴴ = (A.card : ℂ) • (1 : Matrix A A ℂ)) →
      ∃ D : Set (ZMod (2 ^ 1) × ZMod (2 ^ 1)),
        ∀ h : ZMod (2 ^ 1) × ZMod (2 ^ 1),
          ∃! pair : (↑A : Set (ZMod (2 ^ 1) × ZMod (2 ^ 1))) × D,
            pair.1.val + pair.2.val = h := by
  intro hEnd
  obtain ⟨D, hD⟩ := hEnd gramCounterexample84A2 gramCounterexample84A2
    ⟨(0, 0), by decide⟩ (gram_exists_any84A2 gramCounterexample84A2)
  haveI : Fintype D := Fintype.ofFinite D
  have htile : Paqbr82D2.TilesWith gramCounterexample84A2 D.toFinset := by
    intro z
    obtain ⟨⟨⟨a, ha⟩, ⟨d, hd⟩⟩, hsum, huniq⟩ := hD z
    have ha' : a ∈ gramCounterexample84A2 := Finset.mem_coe.mp ha
    have hd' : d ∈ D.toFinset := Set.mem_toFinset.mpr hd
    refine ⟨(⟨a, ha'⟩, ⟨d, hd'⟩), hsum, ?_⟩
    rintro ⟨⟨a', ha''⟩, ⟨d', hd''⟩⟩ hb
    have heq := huniq
      (⟨a', Finset.mem_coe.mpr ha''⟩, ⟨d', Set.mem_toFinset.mp hd''⟩) hb
    have haa : a' = a := congrArg
      (fun p : (↑gramCounterexample84A2
          : Set (ZMod (2 ^ 1) × ZMod (2 ^ 1))) × D => p.1.val) heq
    have hdd : d' = d := congrArg
      (fun p : (↑gramCounterexample84A2
          : Set (ZMod (2 ^ 1) × ZMod (2 ^ 1))) × D => p.2.val) heq
    exact Prod.ext (Subtype.ext haa) (Subtype.ext hdd)
  have hmul := Paqbr82D2.card_mul_of_tilesWith htile
  rw [gramCounterexample_card84A2] at hmul
  have hcard : Fintype.card (ZMod (2 ^ 1) × ZMod (2 ^ 1)) = 4 := by
    simp [Fintype.card_prod]
  rw [hcard] at hmul
  omega

/-- **Cyclic assembly with branch inputs instead of `hChartsOrTile`.**
Plugs `hChartsOrTile_of_dvd_branches84A2` and
`twoPrimary_of_twoPrimaryCM84A2` into Batch83 C3's
`paqbr_cyclic_iff_conditional`: the P3/P5 chart hypothesis is replaced
by the two branches' `SpectralPair2` conclusions (split by
`r ∣ |X|`) plus the true two-primary endpoint.  Remaining residuals,
verbatim from C3: `hTileCM`, `hP4`, `hReverse`, and the branch inputs
`hP5`/`hP3` themselves.  Conditional assembly, not an unconditional
top theorem. -/
theorem paqbr_cyclic_iff_of_branches84A2 {p q r a b : ℕ}
    [NeZero (p ^ a)] [NeZero (q ^ b)] [NeZero r]
    [NeZero (p ^ a * q ^ b * r)]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hP5 : ∀ X Y : Finset (ZMod r × (ZMod (p ^ a) × ZMod (q ^ b))),
      SpectralPair3 X Y → X.Nonempty → r ∣ X.card →
      ∀ l j : ZMod r, SpectralPair2 (chartOf X l) (chartOf Y j))
    (hP3 : ∀ X Y : Finset (ZMod r × (ZMod (p ^ a) × ZMod (q ^ b))),
      SpectralPair3 X Y → X.Nonempty → ¬ r ∣ X.card →
      (∀ x ∈ X, ∀ y ∈ X, x.2 = y.2 → x = y)
        ∧ SpectralPair2 (X.image Prod.snd) (Y.image Prod.snd))
    (hTwoPrimaryCM :
      ∀ A B : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
        SpectralPair2 A B →
        ∃ (D : Finset (ZMod (p ^ a) × ZMod (q ^ b))) (I J : Finset ℕ),
          Paqbr82D2.TilesWith B D ∧ CMProfile2 B I J
            ∧ ExactPureProfile2 B I J)
    (hTileCM : ∀ A : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
      (∃ D, Paqbr82D2.TilesWith A D) →
      ∃ I J, CMProfile2 A I J ∧ ExactPureProfile2 A I J)
    (hP4 : ∀ (A : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
        (IA JA : Finset ℕ), CMProfile2 A IA JA →
      ∃ D IB JB, ∀ B : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
        SpectralPair2 A B → Paqbr82D2.TilesWith B D ∧
          CMProfile2 B IB JB ∧ ExactPureProfile2 B IB JB)
    (hReverse :
      ∀ X : Finset (ZMod r × (ZMod (p ^ a) × ZMod (q ^ b))),
        X.Nonempty → (∃ D, Paqbr82D2.TilesWith X D) →
        ∃ Y, Y.Nonempty ∧ SpectralPair3 X Y) :
    ∀ X : Finset (ZMod (p ^ a * q ^ b * r)), X.Nonempty →
      ((∃ Y, Y.Nonempty ∧ CyclicSpectralPair X Y) ↔
        ∃ D, Paqbr82D2.TilesWith X D) :=
  paqbr_cyclic_iff_conditional hp hq hr hpq hpr hqr
    (twoPrimary_of_twoPrimaryCM84A2 hTwoPrimaryCM) hTileCM hP4
    (hChartsOrTile_of_dvd_branches84A2 hP5 hP3 hTwoPrimaryCM) hReverse

/-! ## Regression examples (true calls of the main theorems) -/

/-- Fourier ⇒ Gram at the C3 singleton spectral pair
(`s = 3` ambient, `H = ZMod (2^1) × ZMod (5^1)`): literal-entry Gram
matrix exists. -/
example :
    ∃ M : Matrix ({(0, 0)} : Finset (ZMod (2 ^ 1) × ZMod (5 ^ 1)))
        ({(0, 0)} : Finset (ZMod (2 ^ 1) × ZMod (5 ^ 1))) ℂ,
      M * Mᴴ = (({(0, 0)} : Finset (ZMod (2 ^ 1) × ZMod (5 ^ 1))).card : ℂ)
          • (1 : Matrix ({(0, 0)} : Finset (ZMod (2 ^ 1) × ZMod (5 ^ 1)))
              ({(0, 0)} : Finset (ZMod (2 ^ 1) × ZMod (5 ^ 1))) ℂ)
        ∧ ∀ x y, M x y = star (char2 x.1 y.1) :=
  spectralPair2_gram84A2 example_spectralPair2_singleton

/-- Arbitrary Gram matrix at the 3-element counterexample, card `3`:
Gram existence holds although tiling is impossible. -/
example :
    (∃ M : Matrix gramCounterexample84A2 gramCounterexample84A2 ℂ,
      M * Mᴴ = (gramCounterexample84A2.card : ℂ)
        • (1 : Matrix gramCounterexample84A2 gramCounterexample84A2 ℂ))
    ∧ gramCounterexample84A2.card = 3 :=
  ⟨gram_exists_any84A2 _, gramCounterexample_card84A2⟩

/-- Graph lift, unconditional: singleton graph over `ZMod 3` with
horizontal projection `{(0, 0)}` tiling `H` by `univ` tiles
`ZMod 3 × H` by `univ ×ˢ univ`. -/
example :
    Paqbr82D2.TilesWith
      ({(0, (0, 0))} : Finset (ZMod 3 × (ZMod (2 ^ 1) × ZMod (5 ^ 1))))
      (Finset.univ ×ˢ Finset.univ) := by
  apply tilesWith_graph_of_tilesWith_proj84A2
  · intro x hx y hy _
    simp only [Finset.mem_singleton] at hx hy
    rw [hx, hy]
  · simpa using example_tilesWith_singleton_univ

/-- Literal Fourier consumer genuinely applied at the singleton
graph, under the named endpoint hypothesis (the endpoint is the
residual; everything else is concrete). -/
example
    (hTwoPrimaryCM :
      ∀ A B : Finset (ZMod (2 ^ 1) × ZMod (5 ^ 1)),
        SpectralPair2 A B →
        ∃ (D : Finset (ZMod (2 ^ 1) × ZMod (5 ^ 1))) (I J : Finset ℕ),
          Paqbr82D2.TilesWith B D ∧ CMProfile2 B I J
            ∧ ExactPureProfile2 B I J) :
    ∃ (D : Finset (ZMod (2 ^ 1) × ZMod (5 ^ 1))) (I J : Finset ℕ),
      Paqbr82D2.TilesWith
          ({(0, (0, 0))} : Finset (ZMod 3 × (ZMod (2 ^ 1) × ZMod (5 ^ 1))))
          (Finset.univ ×ˢ D)
        ∧ CMProfile2 ({(0, 0)} : Finset (ZMod (2 ^ 1) × ZMod (5 ^ 1))) I J
        ∧ ExactPureProfile2
            ({(0, 0)} : Finset (ZMod (2 ^ 1) × ZMod (5 ^ 1))) I J := by
  obtain ⟨D, I, J, -, hCM, hExact, htile, -, -⟩ :=
    graph_tiling_fourier84A2
      (X := ({(0, (0, 0))}
        : Finset (ZMod 3 × (ZMod (2 ^ 1) × ZMod (5 ^ 1)))))
      (B := ({(0, 0)} : Finset (ZMod (2 ^ 1) × ZMod (5 ^ 1))))
      (by
        intro x hx y hy _
        simp only [Finset.mem_singleton] at hx hy
        rw [hx, hy])
      (by simpa using example_spectralPair2_singleton)
      hTwoPrimaryCM
  exact ⟨D, I, J, htile, by simpa using hCM, by simpa using hExact⟩

/-- B3 assembly genuinely applied: branch inputs + endpoint give the
`hChartsOrTile` shape at `s = 3, H = ZMod (2^1) × ZMod (5^1)`. -/
example
    (hP5 : ∀ X Y : Finset (ZMod 3 × (ZMod (2 ^ 1) × ZMod (5 ^ 1))),
      SpectralPair3 X Y → X.Nonempty → 3 ∣ X.card →
      ∀ l j : ZMod 3, SpectralPair2 (chartOf X l) (chartOf Y j))
    (hP3 : ∀ X Y : Finset (ZMod 3 × (ZMod (2 ^ 1) × ZMod (5 ^ 1))),
      SpectralPair3 X Y → X.Nonempty → ¬ 3 ∣ X.card →
      (∀ x ∈ X, ∀ y ∈ X, x.2 = y.2 → x = y)
        ∧ SpectralPair2 (X.image Prod.snd) (Y.image Prod.snd))
    (hTwoPrimaryCM :
      ∀ A B : Finset (ZMod (2 ^ 1) × ZMod (5 ^ 1)),
        SpectralPair2 A B →
        ∃ (D : Finset (ZMod (2 ^ 1) × ZMod (5 ^ 1))) (I J : Finset ℕ),
          Paqbr82D2.TilesWith B D ∧ CMProfile2 B I J
            ∧ ExactPureProfile2 B I J) :
    ∀ X Y : Finset (ZMod 3 × (ZMod (2 ^ 1) × ZMod (5 ^ 1))),
      SpectralPair3 X Y → X.Nonempty →
      (∀ l j : ZMod 3, SpectralPair2 (chartOf X l) (chartOf Y j)) ∨
        ∃ D, Paqbr82D2.TilesWith X D :=
  hChartsOrTile_of_dvd_branches84A2 hP5 hP3 hTwoPrimaryCM

#check @star_char2_mul_self84A2
#check @spectralPair2_gram84A2
#check @gram_exists_any84A2
#check @tilesWith_graph_of_tilesWith_proj84A2
#check @graph_tiling_fourier84A2
#check @graph_tiling_both_fourier84A2
#check @twoPrimaryCM_of_twoPrimary_tileCM84A2
#check @twoPrimary_of_twoPrimaryCM84A2
#check @hChartsOrTile_of_dvd_branches84A2
#check @gram_endpoint_false84A2
#check @paqbr_cyclic_iff_of_branches84A2

#print axioms star_char2_mul_self84A2
#print axioms spectralPair2_gram84A2
#print axioms gram_exists_any84A2
#print axioms tilesWith_graph_of_tilesWith_proj84A2
#print axioms graph_tiling_fourier84A2
#print axioms graph_tiling_both_fourier84A2
#print axioms twoPrimaryCM_of_twoPrimary_tileCM84A2
#print axioms twoPrimary_of_twoPrimaryCM84A2
#print axioms hChartsOrTile_of_dvd_branches84A2
#print axioms gram_endpoint_false84A2
#print axioms paqbr_cyclic_iff_of_branches84A2

end Paqbr84A2
