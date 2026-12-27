module

public import Mathlib
public import PaqBRC.PaqbrBatch85A1
public import PaqBRC.PaqbrBatch85A2
public import PaqBRC.PaqbrBatch85A3
public import PaqBRC.PaqbrBatch85B1
public import PaqBRC.PaqbrBatch85B2

@[expose] public section

/-!
# Batch85 E1: A/B integration — P4 unconditional, P5 `hDet` unconditional

## (1) P4 (paper §5, steps 1–6 assembled)

A1 (steps 1–2) and A2 (steps 3–5) use two digit conventions, checked
verbatim here:

* A1 `digitAt85A1 x d = (x.val % q^d) / q^(d-1)`;
* A2 `digit85A2 q x d = (x.val / q^(d-1)) % q`.

They agree at every depth `d ≥ 1` (`digit85A2_eq_digitAt85E1`, via
A2's `digit_eq_through_div85A2`, whose right-hand side is literally
the A1 definition).  At `d = 0` they differ, but every use below is
at a selected depth `d ∈ I ⊆ Icc 1 b` (resp. `J ⊆ Icc 1 c`) or at
`1 ≤ e < d`, so no depth-`0` value is ever consumed.

With that alignment layer:

* `hOnePer85E1`: A1 `existsUnique_mem_selectedWord85A1` supplies
  A2's `hOnePer85A2` hypothesis verbatim (`word85A2` on each axis is
  the corresponding component of A1's `selectedWord85A1`,
  `word85A2_fst_eq85E1` / `word85A2_snd_eq85E1`);
* `hDiffOR85E1`: A1 `difference_depth_OR85A1` supplies A2's
  `hDiffOR85A2` hypothesis verbatim: the first-difference depth
  `d ∈ I` (resp. `J`) has agreeing digits below `d`
  (`digitAt_eq_of_lt_diffDepth85A1`) and differing digits at `d`
  (`digitAt_ne_diffDepth85A1`; the difference is nonzero since
  `d ≤ b < b + 1 = diffDepth` of `0`).

Hence `noBothUnmarked85E1` (steps 1–5 conclusion, quantified over
every CM shore, no residual hypothesis) by A2
`mixed_zero_marked85A2`, and `hP4_85E1`: the Batch84D2 top-level
`hP4` hypothesis shape verbatim, unconditional for `q ≠ r` primes
(either may be `2`) and arbitrary exponents `b, c`, via A3
`hP4_of_noBothUnmarkedMixed85A3`.  `mateDiffOR85E1` is the
unconditional mate-difference OR.

## (2) P5 determinant input and `hChartsOrTile` assembly

`hDet85E1` is B2's `hDet` hypothesis verbatim (unit determinant in
`ℂ` of `blockC85B2` reindexed by `finCongr` of the chart-size
equalities), proved from B1 `p5_hblock85B1`:

* the determinant-unit component of B1's `hblock` gives, for every
  `l j`, equivs `e₁ e₂` with
  `IsUnit (Matrix.reindex e₁ e₂ ((A85B1 X Y l j).map φK)).det` at
  the residue place `φK = phiK85B1 η hη hcop`;
* a square matrix over a field with unit determinant has surjective
  `mulVec` (`surjective_of_isUnit_det85E1`), surjectivity transports
  back along `e₁ e₂` and forward along the `finCongr` reindexing
  (84B2 `surjective_mulVec_reindex84B2`), so the `finCongr`-reindexed
  residue block has unit determinant
  (84B2 `isUnit_det_of_surjective_mulVec84B2`);
* 83B2 `isUnit_det_complex_of_reduction` with `phiC85B1_injective`
  lifts this to `ℂ`, and B1's map identity
  `(A85B1 X Y l j).map (phiC85B1 _) = M84 (root84A1 (q^b))
  (root84A1 (r^c)) X Y l j` identifies the complex block with
  `blockC85B2 q r b c X Y l j` — definitionally the same
  `eX84`/`eY84` reindexing of `Mlj83B1` at the canonical roots
  (`blockC_eq_M84_85E1`, `rfl`).

`hP3_85E1` supplies B2's `hP3` input from 84A1
`p3_coprime_s_horizontal84A1` (its conclusion's horizontal
`SpectralPair2` and first-projection injectivity components, in
B2's order; `3 ≤ s` from `s` odd prime, `0 < b`, `0 < c` from
`1 ≤ b`, `1 ≤ c`).

`hChartsOrTile_85E1` is therefore B2's `hChartsOrTile85B2`
conclusion (the literal `hChartsOrTile` shape) with **only** the
true two-primary endpoint `hTwoPrimaryCM` remaining.
`charts_spectralPair2_85E1` is the unconditional P5 branch
(B2 `charts_spectralPair2_85B2` with `hDet85E1` supplied).

Residuals after E1: for P4 none; for `hChartsOrTile` exactly
`hTwoPrimaryCM` (genuine two-primary `SpectralPair2` ⇒ tiling +
CM + exact pure profile of the mate).  No new supply `Prop` is
introduced anywhere; every supplied hypothesis is stated verbatim
in the consuming theorem's signature.
-/

namespace Paqbr85E1

open Finset Matrix Paqbr83C3 Paqbr84C2 Paqbr85A1 Paqbr85A2 Paqbr85A3
  Paqbr85B1 Paqbr85B2

/-! ## (1) Digit/word alignment layer (A1 ↔ A2) -/

/-- **Digit alignment**: A2's digit `(x.val / p^(d-1)) % p` equals
A1's digit `(x.val % p^d) / p^(d-1)` at every depth `d ≥ 1`.
(A2 `digit_eq_through_div85A2`; its right-hand side is literally
the definition of `digitAt85A1`.) -/
theorem digit85A2_eq_digitAt85E1 {p e : ℕ} (hp : 0 < p) {d : ℕ}
    (hd : 1 ≤ d) (x : ZMod (p ^ e)) :
    digit85A2 p x d = digitAt85A1 x d :=
  digit_eq_through_div85A2 hp hd x

/-- **Word alignment, q-axis**: A2's selected word `word85A2` is
the first component of A1's `selectedWord85A1` (selected depths
are `≥ 1` since `I ⊆ Icc 1 b`). -/
theorem word85A2_fst_eq85E1 {q r b c : ℕ} (hq : q.Prime)
    (hr : r.Prime) {I J : Finset ℕ} (hI : I ⊆ Finset.Icc 1 b)
    (a : ZMod (q ^ b) × ZMod (r ^ c)) :
    word85A2 hq.pos I a.1
      = (selectedWord85A1 hq.pos hr.pos I J a).1 := by
  funext d
  apply Fin.ext
  show digit85A2 q a.1 d.1 = digitAt85A1 a.1 d.1
  exact digit85A2_eq_digitAt85E1 hq.pos
    (Finset.mem_Icc.mp (hI d.2)).1 a.1

/-- **Word alignment, r-axis**: A2's selected word `word85A2` is
the second component of A1's `selectedWord85A1`. -/
theorem word85A2_snd_eq85E1 {q r b c : ℕ} (hq : q.Prime)
    (hr : r.Prime) {I J : Finset ℕ} (hJ : J ⊆ Finset.Icc 1 c)
    (a : ZMod (q ^ b) × ZMod (r ^ c)) :
    word85A2 hr.pos J a.2
      = (selectedWord85A1 hq.pos hr.pos I J a).2 := by
  funext d
  apply Fin.ext
  show digit85A2 r a.2 d.1 = digitAt85A1 a.2 d.1
  exact digit85A2_eq_digitAt85E1 hr.pos
    (Finset.mem_Icc.mp (hJ d.2)).1 a.2

/-! ## A1 supplies A2's two step 1–2 hypotheses verbatim -/

/-- **A2's `hOnePer85A2`, supplied by A1**: exact one point of a CM
set per selected word pair, in A2's `word85A2` form. -/
theorem hOnePer85E1 {q r b c : ℕ} [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime)
    {A : Finset (ZMod (q ^ b) × ZMod (r ^ c))} {I J : Finset ℕ}
    (hCM : CMProfile2 A I J) :
    ∀ α : I → Fin q, ∀ β : J → Fin r,
      ∃! a, a ∈ A ∧ word85A2 hq.pos I a.1 = α
        ∧ word85A2 hr.pos J a.2 = β := by
  intro α β
  obtain ⟨a, ⟨haA, hw⟩, huniq⟩ :=
    existsUnique_mem_selectedWord85A1 hq hr hCM (α, β)
  refine ⟨a, ⟨haA, ?_, ?_⟩, ?_⟩
  · rw [word85A2_fst_eq85E1 hq hr hCM.1]
    exact congrArg Prod.fst hw
  · rw [word85A2_snd_eq85E1 hq hr hCM.2.1]
    exact congrArg Prod.snd hw
  · rintro a' ⟨ha'A, hwQ, hwR⟩
    apply huniq
    refine ⟨ha'A, Prod.ext_iff.mpr ⟨?_, ?_⟩⟩
    · rw [← word85A2_fst_eq85E1 hq hr hCM.1]
      exact hwQ
    · rw [← word85A2_snd_eq85E1 hq hr hCM.2.1]
      exact hwR

/-- **A2's `hDiffOR85A2`, supplied by A1**: distinct points of a CM
set first differ at a selected depth on some axis, in A2's
`digit85A2` first-difference form. -/
theorem hDiffOR85E1 {q r b c : ℕ} [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime)
    {A : Finset (ZMod (q ^ b) × ZMod (r ^ c))} {I J : Finset ℕ}
    (hCM : CMProfile2 A I J) :
    ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' →
      (∃ d ∈ I, (∀ e : ℕ, 1 ≤ e → e < d →
          digit85A2 q a.1 e = digit85A2 q a'.1 e)
        ∧ digit85A2 q a.1 d ≠ digit85A2 q a'.1 d)
      ∨ (∃ d ∈ J, (∀ e : ℕ, 1 ≤ e → e < d →
          digit85A2 r a.2 e = digit85A2 r a'.2 e)
        ∧ digit85A2 r a.2 d ≠ digit85A2 r a'.2 d) := by
  intro a ha a' ha' hne
  rcases difference_depth_OR85A1 hq hr hCM ha ha' hne with
    ⟨d, hdI, hd⟩ | ⟨d, hdJ, hd⟩
  · left
    have hdIcc := Finset.mem_Icc.mp (hCM.1 hdI)
    have hdiff : a'.1 - a.1 ≠ 0 := by
      intro h0
      rw [h0] at hd
      have hsent : diffDepth85A1 q b (0 : ZMod (q ^ b)) = b + 1 :=
        (diffDepth_eq_succ_iff85A1 hq).mpr rfl
      omega
    refine ⟨d, hdI, fun e he1 hed => ?_, ?_⟩
    · rw [digit85A2_eq_digitAt85E1 hq.pos he1,
        digit85A2_eq_digitAt85E1 hq.pos he1]
      exact digitAt_eq_of_lt_diffDepth85A1 hq (by omega)
    · rw [digit85A2_eq_digitAt85E1 hq.pos hdIcc.1,
        digit85A2_eq_digitAt85E1 hq.pos hdIcc.1, ← hd]
      exact digitAt_ne_diffDepth85A1 hq hdiff
  · right
    have hdJcc := Finset.mem_Icc.mp (hCM.2.1 hdJ)
    have hdiff : a'.2 - a.2 ≠ 0 := by
      intro h0
      rw [h0] at hd
      have hsent : diffDepth85A1 r c (0 : ZMod (r ^ c)) = c + 1 :=
        (diffDepth_eq_succ_iff85A1 hr).mpr rfl
      omega
    refine ⟨d, hdJ, fun e he1 hed => ?_, ?_⟩
    · rw [digit85A2_eq_digitAt85E1 hr.pos he1,
        digit85A2_eq_digitAt85E1 hr.pos he1]
      exact digitAt_eq_of_lt_diffDepth85A1 hr (by omega)
    · rw [digit85A2_eq_digitAt85E1 hr.pos hdJcc.1,
        digit85A2_eq_digitAt85E1 hr.pos hdJcc.1, ← hd]
      exact digitAt_ne_diffDepth85A1 hr hdiff

/-! ## P4 unconditional (steps 1–6) -/

/-- **Steps 1–5 conclusion, unconditional**: a mixed Fourier zero
of a CM shore at orders `q^i, r^j` (`1 ≤ i ≤ b`, `1 ≤ j ≤ c`) has
a marked component order.  This is exactly the quantified input
of A3 `hP4_of_noBothUnmarkedMixed85A3`. -/
theorem noBothUnmarked85E1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) :
    ∀ (A : Finset (ZMod (q ^ b) × ZMod (r ^ c)))
      (IA JA : Finset ℕ), CMProfile2 A IA JA →
      ∀ ξ : ZMod (q ^ b) × ZMod (r ^ c), fourier2 A ξ = 0 →
      ∀ i j : ℕ, 1 ≤ i → i ≤ b → 1 ≤ j → j ≤ c →
      addOrderOf ξ.1 = q ^ i → addOrderOf ξ.2 = r ^ j →
      i ∈ IA ∨ j ∈ JA :=
  fun _A _IA _JA hCM _ξ hzero _i _j hi hib hj hjc hξq hξr =>
    mixed_zero_marked85A2 hq hr hqr hCM.1 hCM.2.1 hi hib hj hjc
      (hOnePer85E1 hq hr hCM) (hDiffOR85E1 hq hr hCM) hξq hξr hzero

/-- **Mate-difference OR, unconditional** (paper §5 step 6, first
part): every nonzero difference of a genuine mate of a CM shore
has a marked order on some axis. -/
theorem mateDiffOR85E1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {A : Finset (ZMod (q ^ b) × ZMod (r ^ c))} {IA JA : Finset ℕ}
    (hA : CMProfile2 A IA JA)
    {B : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (hspec : SpectralPair2 A B) :
    ∀ x ∈ B, ∀ x' ∈ B, x ≠ x' →
      (∃ i ∈ IA, addOrderOf (x'.1 - x.1) = q ^ i)
        ∨ ∃ j ∈ JA, addOrderOf (x'.2 - x.2) = r ^ j :=
  mateDiffOR85A3 hq hr hqr hA
    (noBothUnmarked85E1 hq hr hqr A IA JA hA) hspec

/-- **P4 common complement, unconditional**: the Batch84D2
top-level `hP4` hypothesis shape verbatim — from a CM shore `A`
with lists `IA, JA`, one complement `D` and one reflected profile
`(IB, JB)` serve every genuine mate `B`.  `q ≠ r` primes (either
may be `2`), arbitrary exponents `b, c`, no residual hypothesis. -/
theorem hP4_85E1 {q r b c : ℕ} [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) :
    ∀ (A : Finset (ZMod (q ^ b) × ZMod (r ^ c))) (IA JA : Finset ℕ),
      CMProfile2 A IA JA →
      ∃ D IB JB, ∀ B : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
        SpectralPair2 A B → Paqbr82D2.TilesWith B D
          ∧ CMProfile2 B IB JB ∧ ExactPureProfile2 B IB JB :=
  hP4_of_noBothUnmarkedMixed85A3 hq hr hqr
    (noBothUnmarked85E1 hq hr hqr)

/-! ## (2) P5 determinant input, unconditional -/

/-- **Block alignment**: B2's complex chart block is definitionally
84B1's `M84` at the canonical roots (same `eX84`/`eY84`
reindexing of `Mlj83B1`). -/
theorem blockC_eq_M84_85E1 {s q r b c : ℕ}
    (X Y : Finset (Fin s × ℕ × ℕ)) (l j : Fin s) :
    blockC85B2 q r b c X Y l j
      = Paqbr84B1.M84 (Paqbr84A1.root84A1 (q ^ b))
          (Paqbr84A1.root84A1 (r ^ c)) X Y l j := rfl

/-- A square matrix over a field with unit determinant has
surjective `mulVec`. -/
theorem surjective_of_isUnit_det85E1 {K : Type*} [Field K] {mm : ℕ}
    {N : Matrix (Fin mm) (Fin mm) K} (h : IsUnit N.det) :
    Function.Surjective (N *ᵥ ·) := by
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det N).mpr h
  intro y
  refine ⟨u.inv *ᵥ y, ?_⟩
  show N *ᵥ (u.inv *ᵥ y) = y
  rw [Matrix.mulVec_mulVec, ← hu]
  simp


/-- Surjectivity of `mulVec` transports along arbitrary reindexing
(generalising 84B2 `surjective_mulVec_reindex84B2`, which only
reindexes both axes to a common size; here the transport back
along B1's `e₁ e₂` needs distinct target sizes). -/
theorem surjective_mulVec_reindex_gen85E1 {K : Type*} [Field K]
    {a c a' c' : ℕ} (e₁ : Fin a ≃ Fin a') (e₂ : Fin c ≃ Fin c')
    {M : Matrix (Fin a) (Fin c) K}
    (hM : Function.Surjective (M *ᵥ ·)) :
    Function.Surjective ((Matrix.reindex e₁ e₂ M) *ᵥ ·) := by
  intro x
  obtain ⟨v, hv⟩ := hM (x ∘ e₁)
  refine ⟨v ∘ e₂.symm, ?_⟩
  funext i
  have h := congrFun hv (e₁.symm i)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
  rw [← h]
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply,
    Function.comp_apply]
  exact Equiv.sum_comp e₂.symm (fun j' => M (e₁.symm i) j' * v j')

/-- **B2's `hDet` input, supplied by B1**: for actual shores with
complex row/column orthogonality at the canonical roots and
`s ∣ Y.card`, every chart block `blockC85B2` reindexed by
`finCongr` of the chart-size equalities has unit determinant in
`ℂ`.  From the determinant-unit component of B1
`p5_hblock85B1`'s `hblock`, transported along reindexings at the
residue place and lifted to `ℂ` by `phiC85B1_injective` and the
map identity `(A85B1 ..).map (phiC85B1 _) = M84 (root ..) (root
..) .. = blockC85B2 ..`. -/
theorem hDet85E1 {s q r b c : ℕ}
    (hs : s.Prime) (hq : q.Prime) (hr : r.Prime)
    (hsq : s ≠ q) (hsr : s ≠ r) (hqr : q ≠ r) :
    ∀ X Y : Finset (Fin s × ℕ × ℕ),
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
        ∀ hb : ∀ j, Paqbr83B1.bj83B1 Y j = mm, ∀ l j,
          IsUnit (Matrix.reindex (finCongr (hm l)) (finCongr (hb j))
            (blockC85B2 q r b c X Y l j)).det := by
  intro X Y hXb hYb hXne hYne hcard hrow hcol hsn mm hm hb l j
  haveI : Fact s.Prime := ⟨hs⟩
  obtain ⟨η, _ζq, _ζr, _mmB, hη, -, -, -, -, -, -, -, -, -, hblock, -, -,
    hmapC, -⟩ :=
    p5_hblock85B1 hs hq hr hsq hsr hqr hXb hYb hXne hYne hcard
      (Paqbr84A1.root84A1_primitive hs.ne_zero)
      (Paqbr84A1.root84A1_primitive (pow_ne_zero b hq.ne_zero))
      (Paqbr84A1.root84A1_primitive (pow_ne_zero c hr.ne_zero))
      hrow hcol hsn
  obtain ⟨_mm', -, -, -, -, -, -, -, -, -, hdetB⟩ := hblock
  obtain ⟨e₁, e₂, hdet⟩ := hdetB l j
  -- Residue place: unit determinant ⇒ surjective, transported to
  -- the `finCongr` reindexing B2 consumes.
  have hsurj : Function.Surjective
      (((A85B1 X Y l j).map (phiK85B1 η hη
        ((((Nat.coprime_primes hs hq).mpr hsq).pow_right b).mul_right
          (((Nat.coprime_primes hs hr).mpr hsr).pow_right c)))) *ᵥ ·) := by
    have h := surjective_mulVec_reindex_gen85E1 e₁.symm e₂.symm
      (surjective_of_isUnit_det85E1 hdet)
    have hre : Matrix.reindex e₁.symm e₂.symm
        (Matrix.reindex e₁ e₂ ((A85B1 X Y l j).map (phiK85B1 η hη
          ((((Nat.coprime_primes hs hq).mpr hsq).pow_right b).mul_right
            (((Nat.coprime_primes hs hr).mpr hsr).pow_right c)))))
        = (A85B1 X Y l j).map (phiK85B1 η hη
          ((((Nat.coprime_primes hs hq).mpr hsq).pow_right b).mul_right
            (((Nat.coprime_primes hs hr).mpr hsr).pow_right c))) := by
      ext i t
      simp [Matrix.reindex_apply]
    rwa [hre] at h
  have hres : IsUnit (Matrix.reindex (finCongr (hm l))
      (finCongr (hb j)) ((A85B1 X Y l j).map (phiK85B1 η hη
        ((((Nat.coprime_primes hs hq).mpr hsq).pow_right b).mul_right
          (((Nat.coprime_primes hs hr).mpr hsr).pow_right c))))).det :=
    Paqbr84B2.isUnit_det_of_surjective_mulVec84B2
      (Paqbr84B2.surjective_mulVec_reindex84B2 _ _ hsurj)
  -- Lift to `ℂ` along the injective cyclotomic embedding.
  have hC := Paqbr83B2.isUnit_det_complex_of_reduction
    (phiC85B1 (Nat.mul_ne_zero (pow_ne_zero b hq.pos.ne')
      (pow_ne_zero c hr.pos.ne')))
    (phiK85B1 η hη
      ((((Nat.coprime_primes hs hq).mpr hsq).pow_right b).mul_right
        (((Nat.coprime_primes hs hr).mpr hsr).pow_right c)))
    (phiC85B1_injective _)
    (Matrix.reindex (finCongr (hm l)) (finCongr (hb j))
      (A85B1 X Y l j))
    (by rw [← Paqbr84B2.reindex_map84B2]; exact hres)
  rw [← Paqbr84B2.reindex_map84B2, hmapC l j,
    ← blockC_eq_M84_85E1] at hC
  exact hC

/-- **P5 branch, unconditional**: B2 `charts_spectralPair2_85B2`
with `hDet85E1` supplied — every literal chart pair is a genuine
horizontal `SpectralPair2` of common size `mm > 0`, `s * mm =
Y.card`, under `s ∣ Y.card`. -/
theorem charts_spectralPair2_85E1 {s q r b c : ℕ}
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
    (hsn : s ∣ Y.card) :
    ∃ mm : ℕ, 0 < mm ∧ s * mm = Y.card
      ∧ (∀ l, Paqbr83B1.m83B1 X l = mm)
      ∧ (∀ j, Paqbr83B1.bj83B1 Y j = mm)
      ∧ (∀ l j, SpectralPair2 (chartH85B2 q r b c X l)
          (chartH85B2 q r b c Y j))
      ∧ (∀ l, (chartH85B2 q r b c X l).card = mm)
      ∧ (∀ j, (chartH85B2 q r b c Y j).card = mm) :=
  charts_spectralPair2_85B2 hs hq hr hsq hsr hqr hsodd hXb hYb
    hXne hYne hcard hrow hcol hsn
    (hDet85E1 hs hq hr hsq hsr hqr X Y hXb hYb hXne hYne hcard
      hrow hcol hsn)

/-! ## P3 input supplied by 84A1; `hChartsOrTile` assembly -/

/-- **B2's `hP3` input, supplied by 84A1**
`p3_coprime_s_horizontal84A1`: if `s ∤ X.card` then the horizontal
projection is injective on `X` and the projected shores form a
genuine `SpectralPair2`. -/
theorem hP3_85E1 {s q r b c : ℕ}
    (hs : s.Prime) (hq : q.Prime) (hr : r.Prime)
    (hsq : s ≠ q) (hsr : s ≠ r) (hqr : q ≠ r) (hsodd : Odd s)
    (hb : 1 ≤ b) (hc : 1 ≤ c)
    [NeZero s] [NeZero (q ^ b)] [NeZero (r ^ c)] :
    ∀ X Y : Finset (ZMod s × (ZMod (q ^ b) × ZMod (r ^ c))),
      SpectralPair3 X Y → X.Nonempty → ¬ s ∣ X.card →
      (∀ x ∈ X, ∀ y ∈ X, x.2 = y.2 → x = y)
        ∧ SpectralPair2 (X.image Prod.snd) (Y.image Prod.snd) := by
  intro X Y hspec hXne hsn
  have hs3 : 3 ≤ s := by
    obtain ⟨k, hk⟩ := hsodd
    have h2 := hs.two_le
    omega
  have h := Paqbr84A1.p3_coprime_s_horizontal84A1 hs hq hr hsq hsr
    hqr hs3 (by omega) (by omega) hXne hspec hsn
  exact ⟨h.2.1, h.1⟩

/-- **`hChartsOrTile` assembly**: B2's `hChartsOrTile85B2`
conclusion verbatim (the literal `hChartsOrTile` shape of
83C3/84A2, `s` odd, `r` largest), with the P3 input supplied by
84A1 (`hP3_85E1`), the determinant input supplied by B1
(`hDet85E1`), and **only** the true two-primary endpoint
`hTwoPrimaryCM` remaining. -/
theorem hChartsOrTile_85E1 {s q r b c : ℕ}
    (hs : s.Prime) (hq : q.Prime) (hr : r.Prime)
    (hsq : s ≠ q) (hsr : s ≠ r) (hqr : q ≠ r) (hsodd : Odd s)
    (hqr_lt : q < r) (hsr_lt : s < r) (hb : 1 ≤ b) (hc : 1 ≤ c)
    [NeZero s] [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hTwoPrimaryCM :
      ∀ A B : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
        SpectralPair2 A B →
        ∃ (D : Finset (ZMod (q ^ b) × ZMod (r ^ c))) (I J : Finset ℕ),
          Paqbr82D2.TilesWith B D ∧ CMProfile2 B I J
            ∧ ExactPureProfile2 B I J) :
    ∀ X Y : Finset (ZMod s × (ZMod (q ^ b) × ZMod (r ^ c))),
      SpectralPair3 X Y → X.Nonempty →
      (∀ l j : ZMod s, SpectralPair2 (chartOf X l) (chartOf Y j))
        ∨ ∃ D, Paqbr82D2.TilesWith X D :=
  hChartsOrTile85B2 hs hq hr hsq hsr hqr hsodd hqr_lt hsr_lt hb hc
    (hP3_85E1 hs hq hr hsq hsr hqr hsodd hb hc)
    (hDet85E1 hs hq hr hsq hsr hqr)
    hTwoPrimaryCM

/-! ## Literal regression tests (true calls, including `2`) -/

/-- Steps 1–5 conclusion genuinely called at `q = 2, r = 3` on
A3's literal CM shore `{(0,0), (1,0)}`, profile `({1}, ∅)`, at the
genuine mixed zero `ξ = (1, 1)` of orders `2^1, 3^1`: the
q-order is marked. -/
theorem example_noBothUnmarked85E1 :
    (1 : ℕ) ∈ ({1} : Finset ℕ) ∨ (1 : ℕ) ∈ (∅ : Finset ℕ) :=
  noBothUnmarked85E1 (q := 2) (r := 3) (b := 1) (c := 1)
    (by norm_num) (by norm_num) (by norm_num)
    {(0, 0), (1, 0)} {1} ∅ cmProfile2_exampleQ85A3
    (1, 1) (fourier2_exampleQ85A3 (1, 1) rfl)
    1 1 le_rfl le_rfl le_rfl le_rfl (by simp) (by simp)

/-- `hP4_85E1` genuinely called at `q = 2`: a common complement
and reflected exact CM profile for the literal shore
`{(0,0), (1,0)}` and its mate itself. -/
theorem example_hP4_Q85E1 :
    ∃ (D : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))) (IB JB : Finset ℕ),
      Paqbr82D2.TilesWith
          ({(0, 0), (1, 0)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))) D
        ∧ CMProfile2
          ({(0, 0), (1, 0)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1)))
          IB JB
        ∧ ExactPureProfile2
          ({(0, 0), (1, 0)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1)))
          IB JB := by
  obtain ⟨D, IB, JB, h⟩ := hP4_85E1 (q := 2) (r := 3) (b := 1)
    (c := 1) (by norm_num) (by norm_num) (by norm_num)
    {(0, 0), (1, 0)} {1} ∅ cmProfile2_exampleQ85A3
  exact ⟨D, IB, JB, h _ spectralPair2_exampleQ85A3⟩

/-- `hP4_85E1` genuinely called at `q = 2, b = 3, I = {1, 3}`
(noncontiguous), `r = 3, c = 2, J = {2}` on A1's digit-box CM
shore: one complement/profile serve every genuine mate. -/
theorem example_hP4_digitBox85E1 :
    ∃ D IB JB,
      ∀ B : Finset (ZMod (2 ^ 3) × ZMod (3 ^ 2)),
        SpectralPair2
            (axisBox 2 3 {1, 3} ×ˢ axisBox 3 2 {2}) B
          → Paqbr82D2.TilesWith B D ∧ CMProfile2 B IB JB
            ∧ ExactPureProfile2 B IB JB := by
  obtain ⟨D, IB, JB, h⟩ := hP4_85E1 (q := 2) (r := 3) (b := 3)
    (c := 2) (by norm_num) (by norm_num) (by norm_num)
    (axisBox 2 3 {1, 3} ×ˢ axisBox 3 2 {2}) {1, 3} {2}
    example_cmProfile85A1
  exact ⟨D, IB, JB, h⟩

/-- `hDet85E1` genuinely called at `s = 3` (odd), `q = 2`,
`r = 5` (largest), `b = c = 1`, abstract actual shores with
canonical-root orthogonality and `3 ∣ Y.card`: unit determinant
of every `finCongr`-reindexed complex chart block. -/
theorem example_hDet85E1 {X Y : Finset (Fin 3 × ℕ × ℕ)}
    (hXb : ∀ z ∈ X, z.2.1 < 2 ^ 1 ∧ z.2.2 < 5 ^ 1)
    (hYb : ∀ z ∈ Y, z.2.1 < 2 ^ 1 ∧ z.2.2 < 5 ^ 1)
    (hXne : X.Nonempty) (hYne : Y.Nonempty) (hcard : X.card = Y.card)
    (hrow : ∀ z ∈ X, ∀ z' ∈ X, z ≠ z' →
      ∑ w ∈ Y, Paqbr83B1.fourier83B1 (Paqbr84A1.root84A1 3)
          (Paqbr84A1.root84A1 (2 ^ 1)) (Paqbr84A1.root84A1 (5 ^ 1)) z w
        * star (Paqbr83B1.fourier83B1 (Paqbr84A1.root84A1 3)
          (Paqbr84A1.root84A1 (2 ^ 1)) (Paqbr84A1.root84A1 (5 ^ 1))
          z' w)
        = 0)
    (hcol : ∀ w ∈ Y, ∀ w' ∈ Y, w ≠ w' →
      ∑ z ∈ X, star (Paqbr83B1.fourier83B1 (Paqbr84A1.root84A1 3)
          (Paqbr84A1.root84A1 (2 ^ 1)) (Paqbr84A1.root84A1 (5 ^ 1))
          z w)
        * Paqbr83B1.fourier83B1 (Paqbr84A1.root84A1 3)
          (Paqbr84A1.root84A1 (2 ^ 1)) (Paqbr84A1.root84A1 (5 ^ 1))
          z w'
        = 0)
    (hsn : 3 ∣ Y.card) :
    ∀ mm : ℕ, ∀ hm : ∀ l, Paqbr83B1.m83B1 X l = mm,
      ∀ hb : ∀ j, Paqbr83B1.bj83B1 Y j = mm, ∀ l j,
        IsUnit (Matrix.reindex (finCongr (hm l)) (finCongr (hb j))
          (blockC85B2 2 5 1 1 X Y l j)).det :=
  hDet85E1 (s := 3) (q := 2) (r := 5) (b := 1) (c := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    X Y hXb hYb hXne hYne hcard hrow hcol hsn

/-- `hChartsOrTile_85E1` genuinely called at `s = 3` (odd),
`q = 2`, `r = 5` (largest), `b = c = 1`, with only the
two-primary endpoint as residual hypothesis. -/
theorem example_hChartsOrTile85E1
    (hTwoPrimaryCM :
      ∀ A B : Finset (ZMod (2 ^ 1) × ZMod (5 ^ 1)),
        SpectralPair2 A B →
        ∃ (D : Finset (ZMod (2 ^ 1) × ZMod (5 ^ 1))) (I J : Finset ℕ),
          Paqbr82D2.TilesWith B D ∧ CMProfile2 B I J
            ∧ ExactPureProfile2 B I J)
    {X Y : Finset (ZMod 3 × (ZMod (2 ^ 1) × ZMod (5 ^ 1)))}
    (hspec : SpectralPair3 X Y) (hXne : X.Nonempty) :
    (∀ l j : ZMod 3, SpectralPair2 (chartOf X l) (chartOf Y j))
      ∨ ∃ D, Paqbr82D2.TilesWith X D := by
  haveI : NeZero (3 : ℕ) := ⟨by norm_num⟩
  haveI : NeZero (2 ^ 1) := ⟨by norm_num⟩
  haveI : NeZero (5 ^ 1) := ⟨by norm_num⟩
  exact hChartsOrTile_85E1 (s := 3) (q := 2) (r := 5) (b := 1)
    (c := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by norm_num) le_rfl le_rfl hTwoPrimaryCM
    X Y hspec hXne

#check @digit85A2_eq_digitAt85E1
#check @word85A2_fst_eq85E1
#check @word85A2_snd_eq85E1
#check @hOnePer85E1
#check @hDiffOR85E1
#check @noBothUnmarked85E1
#check @mateDiffOR85E1
#check @hP4_85E1
#check @blockC_eq_M84_85E1
#check @surjective_of_isUnit_det85E1
#check @surjective_mulVec_reindex_gen85E1
#check @hDet85E1
#check @charts_spectralPair2_85E1
#check @hP3_85E1
#check @hChartsOrTile_85E1
#check @example_noBothUnmarked85E1
#check @example_hP4_Q85E1
#check @example_hP4_digitBox85E1
#check @example_hDet85E1
#check @example_hChartsOrTile85E1

#print axioms digit85A2_eq_digitAt85E1
#print axioms hOnePer85E1
#print axioms hDiffOR85E1
#print axioms noBothUnmarked85E1
#print axioms mateDiffOR85E1
#print axioms hP4_85E1
#print axioms hDet85E1
#print axioms charts_spectralPair2_85E1
#print axioms hP3_85E1
#print axioms hChartsOrTile_85E1
#print axioms example_noBothUnmarked85E1
#print axioms example_hP4_Q85E1
#print axioms example_hP4_digitBox85E1
#print axioms example_hDet85E1
#print axioms example_hChartsOrTile85E1

end Paqbr85E1
