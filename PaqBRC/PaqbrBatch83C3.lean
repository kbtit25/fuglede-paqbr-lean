module

public import Mathlib
public import PaqBRC.PaqbrBatch82D2

@[expose] public section

namespace Paqbr83C3

open Finset

/-!
# Batch83 C3: P6 common-complement / CM wiring and CRT assembly

Paper §6 (P6): in the `s ∣ n` branch every literal chart `X_l, Y_j`
(`l, j ∈ C_s`) is a genuine horizontal spectral pair in
`H = C_{q^b} × C_{r^c}` of one size `m = n / s` (P5/B3 output).
Fixing one target chart `Y_0`, P4 supplies a single common horizontal
complement `D_H` and one reflected pure profile `(I, J)` serving every
`X_l`; `D_H × {0}` then tiles `C_s × H` against the assembled `X`
(Batch82D2 `common_complement_lift`), and `X` is CM with profile
`({1}, I, J)`.  Swapping shores (fix `X_0`) gives the same for `Y`.
CRT transport (point side plain residues, frequency side unit-scaled)
moves spectral pairs and tilings between `C_s × H` and the literal
cyclic group; in ordered form `ZMod (p^a * q^b * r)`, `p q r` distinct
primes, `a b ≥ 1`, nonempty sets.

## What is proved here (unconditional)

* Concrete two-axis / three-axis character, Fourier transform and
  genuine spectral-pair predicates (equal cards, both row and column
  orthogonality), CM profile predicate (T1 card + T2 mixed vanishing
  at selected pure orders, strong form) and exact pure-profile
  predicate.
* Chart decomposition of a subset of `C_s × H` and reassembly.
* Fourier factorisation over charts; pure `s`-zero from equal chart
  sizes (character sum over `C_s`); CM profile lift
  `({1}, I, J)` for the assembled set; `s ∤ m` from the common
  complement cardinal equation; product tiling via Batch82D2.
* Shore swap: the `Y` conclusions from fixing `X_0`.
* Two-axis CRT character identity (Bézout partial fractions, frequency
  side unit-scaled — plain residues on both sides would be wrong),
  iterated to `ZMod (p^a * q^b * r)`; spectral-pair and tiling
  transport both ways; nonempty preserved.

## Conditional endpoints (named hypotheses, NOT proved here)

* `hTwoPrimary` — Song–Wang two-primary spectral ⇒ both shores tile
  in `H` (C1 line; arXiv:2611.38476v1).  Not yet Lean at this scope.
* `hTileCM` — two-primary tiling ⇒ CM profile with exact pure
  profile (C1/C2 lines; Coven–Meyerowitz necessity).  Not yet Lean
  in this module interface.
* `hP4` — P4 common complement: a CM shore `A` determines one
  complement `D` and one reflected profile serving every genuine
  mate `B` (C1 line, legacy `mate_reflected_cm71` module migration).
* `hChartsOrTile` — P3/P5 chart restriction: a genuine spectral pair
  in `C_s × H` either has every literal chart pair `X_l, Y_j` a
  genuine horizontal spectral pair (P5/B3, `s ∣ n`) or the source
  shore already tiles (P3, `s ∤ n`).  A/B lines, parallel.
* `hReverse` — general tiling ⇒ spectral in `C_s × H`
  (C2 line; Hu et al. arXiv:2609.14026v2).  Not yet Lean at general
  scope.

The final cyclic iff is therefore a **conditional assembly**:
`paqbr_cyclic_iff_conditional`.  No unconditional PAQBR top theorem
is claimed in this batch.
-/

/-- Two-axis product character on `ZMod m × ZMod n`. -/
noncomputable def char2 {m n : ℕ} [NeZero m] [NeZero n]
    (x y : ZMod m × ZMod n) : ℂ :=
  ZMod.stdAddChar (x.1 * y.1) * ZMod.stdAddChar (x.2 * y.2)

/-- Three-axis product character on `ZMod s × (ZMod m × ZMod n)`
(the `C_s × H` form of paper §6). -/
noncomputable def char3 {s m n : ℕ} [NeZero s] [NeZero m] [NeZero n]
    (x y : ZMod s × (ZMod m × ZMod n)) : ℂ :=
  ZMod.stdAddChar (x.1 * y.1) * char2 x.2 y.2

/-- Fourier transform of a finite set at a frequency, two axes. -/
noncomputable def fourier2 {m n : ℕ} [NeZero m] [NeZero n]
    (X : Finset (ZMod m × ZMod n)) (ξ : ZMod m × ZMod n) : ℂ :=
  ∑ x ∈ X, char2 x ξ

/-- Fourier transform of a finite set at a frequency, three axes. -/
noncomputable def fourier3 {s m n : ℕ} [NeZero s] [NeZero m] [NeZero n]
    (X : Finset (ZMod s × (ZMod m × ZMod n)))
    (ξ : ZMod s × (ZMod m × ZMod n)) : ℂ :=
  ∑ x ∈ X, char3 x ξ

theorem char2_zero_right {m n : ℕ} [NeZero m] [NeZero n]
    (x : ZMod m × ZMod n) : char2 x 0 = 1 := by
  simp [char2]

theorem fourier2_zero {m n : ℕ} [NeZero m] [NeZero n]
    (X : Finset (ZMod m × ZMod n)) :
    fourier2 X 0 = (X.card : ℂ) := by
  simp [fourier2, char2_zero_right]

/-- Genuine horizontal spectral pair in `H = ZMod (q^b) × ZMod (r^c)`:
equal cardinalities and both column orthogonality (frequencies `Y`
against points `X`) and row orthogonality.  This is the B3 output
shape: each literal chart pair `X_l, Y_j` satisfies it. -/
def SpectralPair2 {q r b c : ℕ} [NeZero (q ^ b)] [NeZero (r ^ c)]
    (X Y : Finset (ZMod (q ^ b) × ZMod (r ^ c))) : Prop :=
  X.card = Y.card ∧
  (∀ y ∈ Y, ∀ z ∈ Y, y ≠ z →
    ∑ x ∈ X, star (char2 x y) * char2 x z = 0) ∧
  (∀ x ∈ X, ∀ x' ∈ X, x ≠ x' →
    ∑ y ∈ Y, star (char2 x y) * char2 x' y = 0)

theorem char2_comm {m n : ℕ} [NeZero m] [NeZero n]
    (x y : ZMod m × ZMod n) : char2 x y = char2 y x := by
  simp only [char2, mul_comm x.1 y.1, mul_comm x.2 y.2]

theorem char3_comm {s m n : ℕ} [NeZero s] [NeZero m] [NeZero n]
    (x y : ZMod s × (ZMod m × ZMod n)) : char3 x y = char3 y x := by
  simp only [char3, mul_comm x.1 y.1, char2_comm x.2 y.2]

theorem SpectralPair2.symm {q r b c : ℕ} [NeZero (q ^ b)]
    [NeZero (r ^ c)] {X Y : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : SpectralPair2 X Y) : SpectralPair2 Y X := by
  refine ⟨h.1.symm, ?_, ?_⟩
  · intro y hy z hz hyz
    have := h.2.2 y hy z hz hyz
    rwa [Finset.sum_congr rfl (fun w _ => by
      rw [char2_comm y w, char2_comm z w])] at this
  · intro y hy z hz hyz
    have := h.2.1 y hy z hz hyz
    rwa [Finset.sum_congr rfl (fun w _ => by
      rw [char2_comm w y, char2_comm w z])] at this

/-- Genuine spectral pair in `C_s × H`, `H = ZMod (q^b) × ZMod (r^c)`. -/
def SpectralPair3 {s q r b c : ℕ} [NeZero s] [NeZero (q ^ b)]
    [NeZero (r ^ c)]
    (X Y : Finset (ZMod s × (ZMod (q ^ b) × ZMod (r ^ c)))) : Prop :=
  X.card = Y.card ∧
  (∀ y ∈ Y, ∀ z ∈ Y, y ≠ z →
    ∑ x ∈ X, star (char3 x y) * char3 x z = 0) ∧
  (∀ x ∈ X, ∀ x' ∈ X, x ≠ x' →
    ∑ y ∈ Y, star (char3 x y) * char3 x' y = 0)

theorem SpectralPair3.symm {s q r b c : ℕ} [NeZero s]
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    {X Y : Finset (ZMod s × (ZMod (q ^ b) × ZMod (r ^ c)))}
    (h : SpectralPair3 X Y) : SpectralPair3 Y X := by
  refine ⟨h.1.symm, ?_, ?_⟩
  · intro y hy z hz hyz
    have := h.2.2 y hy z hz hyz
    rwa [Finset.sum_congr rfl (fun w _ => by
      rw [char3_comm y w, char3_comm z w])] at this
  · intro y hy z hz hyz
    have := h.2.1 y hy z hz hyz
    rwa [Finset.sum_congr rfl (fun w _ => by
      rw [char3_comm w y, char3_comm w z])] at this

/-- CM profile in `H` with named selected pure levels `I` (q-axis)
and `J` (r-axis): T1 cardinal equation plus T2 strong mixed
vanishing — every frequency whose axis orders are `1` or selected
pure orders, not both trivial, is a Fourier zero. -/
def CMProfile2 {q r b c : ℕ} [NeZero (q ^ b)] [NeZero (r ^ c)]
    (X : Finset (ZMod (q ^ b) × ZMod (r ^ c)))
    (I J : Finset ℕ) : Prop :=
  I ⊆ Finset.Icc 1 b ∧ J ⊆ Finset.Icc 1 c ∧
  X.card = q ^ I.card * r ^ J.card ∧
  ∀ ξ : ZMod (q ^ b) × ZMod (r ^ c), ξ ≠ 0 →
    (addOrderOf ξ.1 = 1 ∨ ∃ i ∈ I, addOrderOf ξ.1 = q ^ i) →
    (addOrderOf ξ.2 = 1 ∨ ∃ j ∈ J, addOrderOf ξ.2 = r ^ j) →
    fourier2 X ξ = 0

/-- Pure zero at q-level `i`: vanishing at every pure q-frequency of
order `q ^ i` (strong form, matching T2). -/
def PureZeroQ {q r b c : ℕ} [NeZero (q ^ b)] [NeZero (r ^ c)]
    (X : Finset (ZMod (q ^ b) × ZMod (r ^ c))) (i : ℕ) : Prop :=
  ∀ ξ : ZMod (q ^ b) × ZMod (r ^ c), ξ.2 = 0 →
    addOrderOf ξ.1 = q ^ i → fourier2 X ξ = 0

/-- Pure zero at r-level `j`. -/
def PureZeroR {q r b c : ℕ} [NeZero (q ^ b)] [NeZero (r ^ c)]
    (X : Finset (ZMod (q ^ b) × ZMod (r ^ c))) (j : ℕ) : Prop :=
  ∀ ξ : ZMod (q ^ b) × ZMod (r ^ c), ξ.1 = 0 →
    addOrderOf ξ.2 = r ^ j → fourier2 X ξ = 0

/-- Exact pure profile: selected levels are exactly the pure zero
levels in range, on both axes.  This is the `sel65` equality part of
the P4 endpoint conclusion. -/
def ExactPureProfile2 {q r b c : ℕ} [NeZero (q ^ b)] [NeZero (r ^ c)]
    (X : Finset (ZMod (q ^ b) × ZMod (r ^ c)))
    (I J : Finset ℕ) : Prop :=
  (∀ i : ℕ, 1 ≤ i → i ≤ b → (PureZeroQ X i ↔ i ∈ I)) ∧
  (∀ j : ℕ, 1 ≤ j → j ≤ c → (PureZeroR X j ↔ j ∈ J))

/-- CM profile in `C_s × H` with named selected levels `Is` (s-axis,
exponent one so `Is ⊆ {1}` in use), `I`, `J`: T1 + T2 strong form. -/
def CMProfile3 {s q r b c : ℕ} [NeZero s] [NeZero (q ^ b)]
    [NeZero (r ^ c)]
    (X : Finset (ZMod s × (ZMod (q ^ b) × ZMod (r ^ c))))
    (Is I J : Finset ℕ) : Prop :=
  Is ⊆ Finset.Icc 1 1 ∧ I ⊆ Finset.Icc 1 b ∧ J ⊆ Finset.Icc 1 c ∧
  X.card = s ^ Is.card * (q ^ I.card * r ^ J.card) ∧
  ∀ ξ : ZMod s × (ZMod (q ^ b) × ZMod (r ^ c)), ξ ≠ 0 →
    (addOrderOf ξ.1 = 1 ∨ ∃ i ∈ Is, addOrderOf ξ.1 = s ^ i) →
    (addOrderOf ξ.2.1 = 1 ∨ ∃ i ∈ I, addOrderOf ξ.2.1 = q ^ i) →
    (addOrderOf ξ.2.2 = 1 ∨ ∃ j ∈ J, addOrderOf ξ.2.2 = r ^ j) →
    fourier3 X ξ = 0

/-- Literal chart of `X ⊆ C_s × H` at tag `l`: `{h | (l, h) ∈ X}`. -/
def chartOf {s : ℕ} {H : Type*} [DecidableEq H]
    (X : Finset (ZMod s × H)) (l : ZMod s) : Finset H :=
  (X.filter (fun x => x.1 = l)).image Prod.snd

theorem mem_chartOf {s : ℕ} {H : Type*} [DecidableEq H]
    {X : Finset (ZMod s × H)} {l : ZMod s} {h : H} :
    h ∈ chartOf X l ↔ (l, h) ∈ X := by
  simp only [chartOf, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨hx, rfl⟩, rfl⟩
    exact hx
  · intro hx
    exact ⟨(l, h), ⟨hx, rfl⟩, rfl⟩

/-- Reassembly: the chart set of the literal charts is `X` itself. -/
theorem chartSet_chartOf {s : ℕ} [NeZero s] {H : Type*} [DecidableEq H]
    (X : Finset (ZMod s × H)) :
    Paqbr82D2.chartSet (chartOf X) = X := by
  ext ⟨l, h⟩
  rw [Paqbr82D2.mem_chartSet, mem_chartOf]

/-- Fourier factorisation over charts (paper §6, last paragraph):
`fourier3 (chartSet Xl) (τ, ξ) = ∑ l, ζ_s^{lτ} · fourier2 (Xl l) ξ`. -/
theorem fourier3_chartSet {s q r b c : ℕ} [NeZero s]
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (Xl : ZMod s → Finset (ZMod (q ^ b) × ZMod (r ^ c)))
    (τ : ZMod s) (ξ : ZMod (q ^ b) × ZMod (r ^ c)) :
    fourier3 (Paqbr82D2.chartSet Xl) (τ, ξ)
      = ∑ l : ZMod s, ZMod.stdAddChar (l * τ) * fourier2 (Xl l) ξ := by
  classical
  rw [fourier3, Paqbr82D2.chartSet, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro l _
    rw [fourier2, Finset.mul_sum]
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro h _
      rfl
    · intro a _ b _ hab
      exact congrArg Prod.snd hab
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro a ha hb
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, -, hxy⟩ := Finset.mem_image.mp hb
    exact hij (congrArg Prod.fst hxy.symm)

/-- Character sum over `C_s` at a nonzero frequency vanishes
(the pure `s`-zero input: equal chart sizes). -/
theorem sum_stdAddChar_mul_eq_zero {s : ℕ} [NeZero s]
    {τ : ZMod s} (hτ : τ ≠ 0) :
    ∑ l : ZMod s, ZMod.stdAddChar (l * τ) = 0 := by
  have hne : ZMod.stdAddChar τ ≠ 1 := by
    intro h
    have h0 : ZMod.stdAddChar (0 : ZMod s) = 1 := by simp
    have := ZMod.injective_stdAddChar (h.trans h0.symm)
    exact hτ this
  have hshift : (∑ l : ZMod s, ZMod.stdAddChar (l * τ))
      = ZMod.stdAddChar τ * ∑ l : ZMod s, ZMod.stdAddChar (l * τ) := by
    rw [Finset.mul_sum]
    have h := Equiv.sum_comp (Equiv.addRight (1 : ZMod s))
      (fun l => ZMod.stdAddChar (l * τ))
    rw [← h]
    apply Finset.sum_congr rfl
    intro l _
    rw [show (Equiv.addRight (1 : ZMod s)) l = l + 1 from rfl,
      add_mul, one_mul, AddChar.map_add_eq_mul]
    exact mul_comm _ _
  have : (1 - ZMod.stdAddChar τ)
      * (∑ l : ZMod s, ZMod.stdAddChar (l * τ)) = 0 := by
    rw [sub_mul, one_mul]; exact sub_eq_zero.mpr hshift
  rcases mul_eq_zero.mp this with h | h
  · exact absurd (sub_eq_zero.mp h).symm hne
  · exact h

/-- **CM lift (paper §6, last paragraph).**  If every chart `X_l`
is CM in `H` with the *same* pure profile `(I, J)`, the assembled
set in `C_s × H` is CM with profile `({1}, I, J)`: T1 from equal
chart sizes, T2 by Fourier factorisation — horizontal frequencies
vanish chartwise, the pure `s` frequency vanishes by the character
sum over `C_s` against the common chart size. -/
theorem cmProfile3_chartSet {s q r b c : ℕ} [NeZero s]
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    {Xl : ZMod s → Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    {I J : Finset ℕ}
    (hCM : ∀ l : ZMod s, CMProfile2 (Xl l) I J) :
    CMProfile3 (Paqbr82D2.chartSet Xl) {1} I J := by
  classical
  obtain ⟨hI, hJ, hcard0, -⟩ := hCM 0
  refine ⟨by simp, hI, hJ, ?_, ?_⟩
  · have hcards : ∀ l : ZMod s, (Xl l).card
        = q ^ I.card * r ^ J.card := fun l => (hCM l).2.2.1
    rw [Paqbr82D2.chartSet_card_of_forall_card_eq hcards]
    simp [ZMod.card]
  · rintro ⟨τ, ξ⟩ hξne - hξq hξr
    rw [fourier3_chartSet]
    by_cases hξ : ξ = 0
    · subst hξ
      have hτ : τ ≠ 0 := by
        intro hτ
        apply hξne
        exact Prod.ext hτ rfl
      have hsum : ∀ l : ZMod s,
          ZMod.stdAddChar (l * τ) * fourier2 (Xl l) 0
            = (q ^ I.card * r ^ J.card : ℕ)
              * ZMod.stdAddChar (l * τ) := by
        intro l
        rw [fourier2_zero, (hCM l).2.2.1]
        push_cast
        ring
      rw [Finset.sum_congr rfl (fun l _ => hsum l), ← Finset.mul_sum,
        sum_stdAddChar_mul_eq_zero hτ, mul_zero]
    · apply Finset.sum_eq_zero
      intro l _
      rw [(hCM l).2.2.2 ξ hξ hξq hξr, mul_zero]

/-- `s ∤ m` (paper §6: `ν_s(n) = 1` is automatic): a chart of size
`m` tiling `H = C_{q^b} × C_{r^c}` with a common complement forces
`m ∣ q^b * r^c`, and `s` is a prime distinct from `q, r`. -/
theorem not_dvd_card_of_tilesWith {s q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hs : s.Prime) (hq : q.Prime) (hr : r.Prime)
    (hsq : s ≠ q) (hsr : s ≠ r)
    {A D : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr82D2.TilesWith A D) : ¬ s ∣ A.card := by
  intro hdvd
  have hmul := Paqbr82D2.card_mul_of_tilesWith h
  rw [Fintype.card_prod, ZMod.card, ZMod.card] at hmul
  have hdvd2 : s ∣ q ^ b * r ^ c := hmul ▸ Dvd.dvd.mul_right hdvd D.card
  rcases (Nat.Prime.dvd_mul hs).mp hdvd2 with h1 | h1
  · rcases (Nat.Prime.dvd_of_dvd_pow hs h1) with h2
    exact hsq ((Nat.prime_dvd_prime_iff_eq hs hq).mp h2)
  · rcases (Nat.Prime.dvd_of_dvd_pow hs h1) with h2
    exact hsr ((Nat.prime_dvd_prime_iff_eq hs hr).mp h2)

/-- **P6 assembly from chart data.**  Genuine chart pairs (B3 shape),
one common complement and one exact pure profile per shore (P4
shape): both assembled shores tile `C_s × H` with zero-slice
complements, are CM with profile `({1}, ·, ·)`, all charts have one
positive size `m` with `s ∤ m`.  Unconditional given the chart
data; the endpoints producing the chart data are named separately
in `p6_forward_of_fixed_mate`. -/
theorem p6_assembly {s q r b c : ℕ} [NeZero s] [NeZero (q ^ b)]
    [NeZero (r ^ c)]
    (hs : s.Prime) (hq : q.Prime) (hr : r.Prime)
    (hsq : s ≠ q) (hsr : s ≠ r)
    {Xl Yj : ZMod s → Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (hspec : ∀ l j : ZMod s, SpectralPair2 (Xl l) (Yj j))
    {D : Finset (ZMod (q ^ b) × ZMod (r ^ c))} {I J : Finset ℕ}
    (hX : ∀ l : ZMod s, Paqbr82D2.TilesWith (Xl l) D ∧
      CMProfile2 (Xl l) I J ∧ ExactPureProfile2 (Xl l) I J)
    {D' : Finset (ZMod (q ^ b) × ZMod (r ^ c))} {I' J' : Finset ℕ}
    (hY : ∀ j : ZMod s, Paqbr82D2.TilesWith (Yj j) D' ∧
      CMProfile2 (Yj j) I' J' ∧ ExactPureProfile2 (Yj j) I' J') :
    (∃ m : ℕ, 0 < m ∧ ¬ s ∣ m ∧
      (∀ l : ZMod s, (Xl l).card = m) ∧
      (∀ j : ZMod s, (Yj j).card = m) ∧
      (Paqbr82D2.chartSet Xl).card = s * m ∧
      (Paqbr82D2.chartSet Yj).card = s * m) ∧
    Paqbr82D2.TilesWith (Paqbr82D2.chartSet Xl)
      (Paqbr82D2.zeroSlice D) ∧
    CMProfile3 (Paqbr82D2.chartSet Xl) {1} I J ∧
    Paqbr82D2.TilesWith (Paqbr82D2.chartSet Yj)
      (Paqbr82D2.zeroSlice D') ∧
    CMProfile3 (Paqbr82D2.chartSet Yj) {1} I' J' := by
  classical
  set m := q ^ I.card * r ^ J.card with hm
  have hmpos : 0 < m :=
    Nat.mul_pos (pow_pos hq.pos _) (pow_pos hr.pos _)
  have hXcard : ∀ l : ZMod s, (Xl l).card = m :=
    fun l => (hX l).2.1.2.2.1
  have hYcard : ∀ j : ZMod s, (Yj j).card = m := by
    intro j
    rw [← (hspec 0 j).1]
    exact hXcard 0
  refine ⟨⟨m, hmpos, ?_, hXcard, hYcard, ?_, ?_⟩,
    Paqbr82D2.common_complement_lift (fun l => (hX l).1),
    cmProfile3_chartSet (fun l => (hX l).2.1),
    Paqbr82D2.common_complement_lift (fun j => (hY j).1),
    cmProfile3_chartSet (fun j => (hY j).2.1)⟩
  · rw [← hXcard 0]
    exact not_dvd_card_of_tilesWith hs hq hr hsq hsr (hX 0).1
  · rw [Paqbr82D2.chartSet_card_of_forall_card_eq hXcard, ZMod.card]
  · rw [Paqbr82D2.chartSet_card_of_forall_card_eq hYcard, ZMod.card]

/-- **P6 forward wiring from one fixed mate (paper §6, first
paragraph).**  Input: every literal chart pair is a genuine
horizontal spectral pair (B3 output shape).  Fix `Y_0`: two-primary
spectral ⇒ tile (`hTwoPrimary`, Song–Wang endpoint, C1) and tiling
⇒ CM (`hTileCM`, CM-necessity endpoint, C1/C2) make `Y_0` CM; P4
(`hP4`, common-complement endpoint, C1) then gives one complement
`D` and one exact pure profile `(I, J)` for every `X_l`, since each
`X_l` is a genuine mate of the fixed `Y_0`.  Fixing `X_0` and
swapping shores gives `D', (I', J')` for every `Y_j`.  The product
tilings and CM profiles follow from `p6_assembly`.  The three
endpoint hypotheses are exact named gaps, not proved here. -/
theorem p6_forward_of_fixed_mate {s q r b c : ℕ} [NeZero s]
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hs : s.Prime) (hq : q.Prime) (hr : r.Prime)
    (hsq : s ≠ q) (hsr : s ≠ r)
    {X Y : Finset (ZMod s × (ZMod (q ^ b) × ZMod (r ^ c)))}
    (hspec : ∀ l j : ZMod s,
      SpectralPair2 (chartOf X l) (chartOf Y j))
    (hTwoPrimary : ∀ A B : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      SpectralPair2 A B →
      (∃ D, Paqbr82D2.TilesWith A D) ∧
        ∃ D, Paqbr82D2.TilesWith B D)
    (hTileCM : ∀ A : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      (∃ D, Paqbr82D2.TilesWith A D) →
      ∃ I J, CMProfile2 A I J ∧ ExactPureProfile2 A I J)
    (hP4 : ∀ (A : Finset (ZMod (q ^ b) × ZMod (r ^ c)))
        (IA JA : Finset ℕ), CMProfile2 A IA JA →
      ∃ D IB JB, ∀ B : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
        SpectralPair2 A B → Paqbr82D2.TilesWith B D ∧
          CMProfile2 B IB JB ∧ ExactPureProfile2 B IB JB) :
    ∃ D I J D' I' J',
      Paqbr82D2.TilesWith X (Paqbr82D2.zeroSlice D) ∧
      CMProfile3 X {1} I J ∧
      Paqbr82D2.TilesWith Y (Paqbr82D2.zeroSlice D') ∧
      CMProfile3 Y {1} I' J' ∧
      (∀ l : ZMod s, ExactPureProfile2 (chartOf X l) I J) ∧
      (∀ j : ZMod s, ExactPureProfile2 (chartOf Y j) I' J') ∧
      ∃ m : ℕ, 0 < m ∧ ¬ s ∣ m ∧ X.card = s * m ∧ Y.card = s * m := by
  classical
  -- `Y_0` tiles (two-primary endpoint), hence is CM (CM necessity).
  obtain ⟨-, hY0tile⟩ := hTwoPrimary (chartOf X 0) (chartOf Y 0)
    (hspec 0 0)
  obtain ⟨I0, J0, hY0CM, -⟩ := hTileCM (chartOf Y 0) hY0tile
  -- P4 at the fixed mate `Y_0`: one `D`, one profile, all `X_l`.
  obtain ⟨D, I, J, hmateX⟩ := hP4 (chartOf Y 0) I0 J0 hY0CM
  have hX : ∀ l : ZMod s,
      Paqbr82D2.TilesWith (chartOf X l) D ∧
        CMProfile2 (chartOf X l) I J ∧
        ExactPureProfile2 (chartOf X l) I J :=
    fun l => hmateX (chartOf X l) (hspec l 0).symm
  -- Shore swap: fix `X_0`, now known CM with profile `(I, J)`.
  obtain ⟨D', I', J', hmateY⟩ :=
    hP4 (chartOf X 0) I J (hX 0).2.1
  have hY : ∀ j : ZMod s,
      Paqbr82D2.TilesWith (chartOf Y j) D' ∧
        CMProfile2 (chartOf Y j) I' J' ∧
        ExactPureProfile2 (chartOf Y j) I' J' :=
    fun j => hmateY (chartOf Y j) (hspec 0 j)
  obtain ⟨⟨m, hmpos, hsm, -, -, hXcard, hYcard⟩,
    hXtile, hXCM, hYtile, hYCM⟩ :=
    p6_assembly hs hq hr hsq hsr hspec hX hY
  rw [chartSet_chartOf] at hXtile hXCM hXcard
  rw [chartSet_chartOf] at hYtile hYCM hYcard
  exact ⟨D, I, J, D', I', J', hXtile, hXCM, hYtile, hYCM,
    fun l => (hX l).2.2, fun j => (hY j).2.2,
    m, hmpos, hsm, hXcard, hYcard⟩

/-! ## CRT transport

Point side plain residues `Φ`, frequency side unit-scaled `Ψ`
(each axis scaled by the inverse of the complementary modulus);
plain residues on both sides give the wrong phase.  Two-axis
identity by Bézout partial fractions `1/(mn) = a/m + b/n`, then
iterated to the ordered three-prime form. -/

/-- Generic spectral table for a kernel `χ` (equal cards, both
orthogonalities). -/
def SpectralTable {R C : Type*} (χ : R → C → ℂ)
    (X : Finset R) (Y : Finset C) : Prop :=
  X.card = Y.card ∧
  (∀ y ∈ Y, ∀ z ∈ Y, y ≠ z →
    ∑ x ∈ X, star (χ x y) * χ x z = 0) ∧
  (∀ x ∈ X, ∀ x' ∈ X, x ≠ x' →
    ∑ y ∈ Y, star (χ x y) * χ x' y = 0)

/-- Spectral tables transport along bijections on both shores
whenever the kernels agree on transported entries. -/
theorem spectralTable_image_equiv {R C R' C' : Type*}
    [DecidableEq R] [DecidableEq C] [DecidableEq R'] [DecidableEq C']
    {χ : R → C → ℂ} {χ' : R' → C' → ℂ}
    (eR : R ≃ R') (eC : C ≃ C')
    (he : ∀ x y, χ' (eR x) (eC y) = χ x y)
    {X : Finset R} {Y : Finset C} :
    SpectralTable χ X Y →
      SpectralTable χ' (X.image eR) (Y.image eC) := by
  classical
  rintro ⟨hcard, hcol, hrow⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ eR.injective,
      Finset.card_image_of_injective _ eC.injective, hcard]
  · intro y hy z hz hyz
    obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨z0, hz0, rfl⟩ := Finset.mem_image.mp hz
    have hne : y0 ≠ z0 := fun h => hyz (by rw [h])
    rw [Finset.sum_image (fun a _ b _ hab => eR.injective hab)]
    rw [Finset.sum_congr rfl (fun x _ => by rw [he x y0, he x z0])]
    exact hcol y0 hy0 z0 hz0 hne
  · intro x hx x' hx' hxx'
    obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨x'0, hx'0, rfl⟩ := Finset.mem_image.mp hx'
    have hne : x0 ≠ x'0 := fun h => hxx' (by rw [h])
    rw [Finset.sum_image (fun a _ b _ hab => eC.injective hab)]
    rw [Finset.sum_congr rfl (fun y _ => by rw [he x0 y, he x'0 y])]
    exact hrow x0 hx0 x'0 hx'0 hne

theorem spectralTable_image_equiv_iff {R C R' C' : Type*}
    [DecidableEq R] [DecidableEq C] [DecidableEq R'] [DecidableEq C']
    {χ : R → C → ℂ} {χ' : R' → C' → ℂ}
    (eR : R ≃ R') (eC : C ≃ C')
    (he : ∀ x y, χ' (eR x) (eC y) = χ x y)
    {X : Finset R} {Y : Finset C} :
    SpectralTable χ X Y ↔
      SpectralTable χ' (X.image eR) (Y.image eC) := by
  classical
  constructor
  · exact spectralTable_image_equiv eR eC he
  · intro h
    have h' : SpectralTable χ ((X.image eR).image eR.symm)
        ((Y.image eC).image eC.symm) :=
      spectralTable_image_equiv eR.symm eC.symm
        (χ := χ') (χ' := χ) (fun x y => by
          rw [← he (eR.symm x) (eC.symm y), eR.apply_symm_apply,
            eC.apply_symm_apply]) h
    simpa [Finset.image_image] using h'

/-- Tiling with some named complement. -/
def Tiles {G : Type*} [AddCommGroup G] (X : Finset G) : Prop :=
  ∃ D : Finset G, Paqbr82D2.TilesWith X D

/-- Unique-representation tiling transports along an additive
equivalence (complement transported by the same map). -/
theorem tilesWith_image_addEquiv {G H : Type*}
    [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
    (e : G ≃+ H) {X D : Finset G} :
    Paqbr82D2.TilesWith X D →
      Paqbr82D2.TilesWith (X.image e) (D.image e) := by
  classical
  intro h z
  obtain ⟨a, ha, huniq⟩ := h (e.symm z)
  refine ⟨(⟨e a.1.val, Finset.mem_image.mpr
      ⟨a.1.val, a.1.property, rfl⟩⟩,
    ⟨e a.2.val, Finset.mem_image.mpr
      ⟨a.2.val, a.2.property, rfl⟩⟩), ?_, ?_⟩
  · show e a.1.val + e a.2.val = z
    rw [← map_add, ha, e.apply_symm_apply]
  · rintro ⟨⟨x, hx⟩, ⟨d, hd⟩⟩ hb
    obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨d0, hd0, rfl⟩ := Finset.mem_image.mp hd
    have hb' : x0 + d0 = e.symm z := by
      apply e.injective
      rw [map_add, e.apply_symm_apply]
      exact hb
    have heq := huniq (⟨x0, hx0⟩, ⟨d0, hd0⟩) hb'
    have hx1 : x0 = a.1.val :=
      congrArg (fun b : X × D => b.1.val) heq
    have hd1 : d0 = a.2.val :=
      congrArg (fun b : X × D => b.2.val) heq
    subst hx1; subst hd1; rfl

theorem tilesWith_image_addEquiv_iff {G H : Type*}
    [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
    (e : G ≃+ H) {X D : Finset G} :
    Paqbr82D2.TilesWith X D ↔
      Paqbr82D2.TilesWith (X.image e) (D.image e) := by
  classical
  constructor
  · exact tilesWith_image_addEquiv e
  · intro h
    have h' := tilesWith_image_addEquiv e.symm
      (X := X.image e) (D := D.image e) h
    simpa [Finset.image_image] using h'

theorem tiles_image_addEquiv_iff {G H : Type*}
    [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
    (e : G ≃+ H) {X : Finset G} :
    Tiles X ↔ Tiles (X.image e) := by
  constructor
  · rintro ⟨D, hD⟩
    exact ⟨D.image e, (tilesWith_image_addEquiv_iff e).mp hD⟩
  · rintro ⟨D, hD⟩
    refine ⟨D.image e.symm, ?_⟩
    have h' := tilesWith_image_addEquiv e.symm hD
    simpa [Finset.image_image] using h'

/-- Point-side CRT map `Φ : ZMod (m * n) ≃+* ZMod m × ZMod n`. -/
def crtPhi {m n : ℕ} (h : m.Coprime n) :
    ZMod (m * n) ≃+* ZMod m × ZMod n :=
  ZMod.chineseRemainder h

/-- Frequency-side axis scaling by complementary-modulus inverses. -/
def crtScale {m n : ℕ} (h : m.Coprime n) :
    (ZMod m × ZMod n) ≃+ (ZMod m × ZMod n) where
  toFun p := ((n : ZMod m)⁻¹ * p.1, (m : ZMod n)⁻¹ * p.2)
  invFun p := ((n : ZMod m) * p.1, (m : ZMod n) * p.2)
  left_inv := by
    rintro ⟨a, b⟩
    simp only [Prod.mk.injEq]
    constructor
    · rw [← mul_assoc, ZMod.coe_mul_inv_eq_one n h.symm, one_mul]
    · rw [← mul_assoc, ZMod.coe_mul_inv_eq_one m h, one_mul]
  right_inv := by
    rintro ⟨a, b⟩
    have h1 : (n : ZMod m)⁻¹ * (n : ZMod m) = 1 := by
      rw [mul_comm]; exact ZMod.coe_mul_inv_eq_one n h.symm
    have h2 : (m : ZMod n)⁻¹ * (m : ZMod n) = 1 := by
      rw [mul_comm]; exact ZMod.coe_mul_inv_eq_one m h
    simp only [Prod.mk.injEq]
    constructor
    · rw [← mul_assoc, h1, one_mul]
    · rw [← mul_assoc, h2, one_mul]
  map_add' := by
    rintro ⟨a, b⟩ ⟨c, d⟩
    exact Prod.ext (mul_add _ _ _) (mul_add _ _ _)

/-- Frequency-side CRT map `Ψ = crtScale ∘ Φ`. -/
def crtPsi {m n : ℕ} (h : m.Coprime n) :
    ZMod (m * n) ≃+ (ZMod m × ZMod n) :=
  (crtPhi h).toAddEquiv.trans (crtScale h)

theorem crtPhi_apply {m n : ℕ} [NeZero m] [NeZero n]
    (h : m.Coprime n) (x : ZMod (m * n)) :
    crtPhi h x = ((x.val : ZMod m), (x.val : ZMod n)) := by
  have key : ∀ k : ℕ, crtPhi h (k : ZMod (m * n)) =
      ((k : ZMod m), (k : ZMod n)) := by
    intro k
    rw [map_natCast]
    rfl
  calc crtPhi h x = crtPhi h (x.val : ZMod (m * n)) := by
        rw [ZMod.natCast_zmod_val]
    _ = _ := key x.val

theorem crtPsi_apply {m n : ℕ} [NeZero m] [NeZero n]
    (h : m.Coprime n) (y : ZMod (m * n)) :
    crtPsi h y = ((n : ZMod m)⁻¹ * (y.val : ZMod m),
      (m : ZMod n)⁻¹ * (y.val : ZMod n)) := by
  show crtScale h (crtPhi h y) = _
  rw [crtPhi_apply]
  rfl

theorem bezout {m n : ℕ} (h : m.Coprime n) :
    (n : ℤ) * Nat.gcdA n m + (m : ℤ) * Nat.gcdB n m = 1 := by
  have hg := Nat.gcd_eq_gcd_ab n m
  rw [h.symm] at hg
  simpa using hg.symm

theorem inv_natCast_eq_gcdA {m n : ℕ} (h : m.Coprime n) :
    (n : ZMod m)⁻¹ = (Nat.gcdA n m : ZMod m) := by
  apply ZMod.inv_eq_of_mul_eq_one
  have hb := congrArg (fun z : ℤ => (z : ZMod m)) (bezout h)
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at hb
  rw [ZMod.natCast_self, zero_mul, add_zero] at hb
  simpa using hb

theorem inv_natCast_eq_gcdB {m n : ℕ} (h : m.Coprime n) :
    (m : ZMod n)⁻¹ = (Nat.gcdB n m : ZMod n) := by
  apply ZMod.inv_eq_of_mul_eq_one
  have hb := congrArg (fun z : ℤ => (z : ZMod n)) (bezout h)
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at hb
  rw [ZMod.natCast_self, zero_mul, zero_add] at hb
  simpa using hb

/-- **Character identity, two axes.**  Points by `Φ`, frequencies by
the unit-scaled `Ψ`: `char2 (Φ x) (Ψ y) = stdAddChar (x * y)`.
This is `1/(mn) = a/m + b/n` at the level of phases. -/
theorem char2_crtPhi_crtPsi {m n : ℕ} [NeZero m] [NeZero n]
    (h : m.Coprime n) (x y : ZMod (m * n)) :
    char2 (crtPhi h x) (crtPsi h y) = ZMod.stdAddChar (x * y) := by
  have hbez := bezout h
  have e1 : (x.val : ZMod m) * ((Nat.gcdA n m : ZMod m) * (y.val : ZMod m))
      = (((x.val * y.val : ℕ) * Nat.gcdA n m : ℤ) : ZMod m) := by
    push_cast
    ring
  have e2 : (x.val : ZMod n) * ((Nat.gcdB n m : ZMod n) * (y.val : ZMod n))
      = (((x.val * y.val : ℕ) * Nat.gcdB n m : ℤ) : ZMod n) := by
    push_cast
    ring
  have e3 : x * y = (((x.val * y.val : ℕ) : ℤ) : ZMod (m * n)) := by
    simp
  rw [char2, crtPhi_apply, crtPsi_apply, inv_natCast_eq_gcdA h,
    inv_natCast_eq_gcdB h]
  rw [e1, e2, e3, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe,
    ZMod.stdAddChar_coe, ← Complex.exp_add]
  congr 1
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hbezC : (n : ℂ) * (Nat.gcdA n m : ℂ)
      + (m : ℂ) * (Nat.gcdB n m : ℂ) = 1 := by
    exact_mod_cast hbez
  push_cast
  rw [div_add_div _ _ hm hn]
  congr 1
  linear_combination
    (2 * Real.pi * Complex.I * (x.val : ℂ) * (y.val : ℂ)) * hbezC

/-- Genuine spectral pair in the literal cyclic group `ZMod N`
with kernel `stdAddChar (x * y)`. -/
def CyclicSpectralPair {N : ℕ} [NeZero N]
    (X Y : Finset (ZMod N)) : Prop :=
  SpectralTable (fun x y => ZMod.stdAddChar (x * y)) X Y

/-- Point-side three-axis CRT map for the ordered form:
`Φ₃ : ZMod (p^a * q^b * r) ≃+ ZMod r × (ZMod (p^a) × ZMod (q^b))`,
plain residues, exponent-one axis first (the `C_s × H` form with
`s = r`). -/
def crtPhi3 {p q r a b : ℕ}
    (h1 : (p ^ a * q ^ b).Coprime r) (h2 : (p ^ a).Coprime (q ^ b)) :
    ZMod (p ^ a * q ^ b * r) ≃+
      ZMod r × (ZMod (p ^ a) × ZMod (q ^ b)) where
  toFun x := ((crtPhi h1 x).2, crtPhi h2 (crtPhi h1 x).1)
  invFun z := (crtPhi h1).symm ((crtPhi h2).symm z.2, z.1)
  left_inv x := by
    simp only [RingEquiv.symm_apply_apply, Prod.mk.eta]
  right_inv z := by
    simp only [RingEquiv.apply_symm_apply]
  map_add' x y := by
    simp [map_add]

/-- Frequency-side three-axis CRT map `Ψ₃`: unit-scaled residues. -/
def crtPsi3 {p q r a b : ℕ}
    (h1 : (p ^ a * q ^ b).Coprime r) (h2 : (p ^ a).Coprime (q ^ b)) :
    ZMod (p ^ a * q ^ b * r) ≃+
      ZMod r × (ZMod (p ^ a) × ZMod (q ^ b)) where
  toFun y := ((crtPsi h1 y).2, crtPsi h2 (crtPsi h1 y).1)
  invFun z := (crtPsi h1).symm ((crtPsi h2).symm z.2, z.1)
  left_inv y := by
    simp only [AddEquiv.symm_apply_apply, Prod.mk.eta]
  right_inv z := by
    simp only [AddEquiv.apply_symm_apply]
  map_add' x y := by
    simp [map_add]

/-- **Character identity, three axes** (ordered form): points by
`Φ₃`, frequencies by `Ψ₃`,
`char3 (Φ₃ x) (Ψ₃ y) = stdAddChar (x * y)`, by iterating the
two-axis identity. -/
theorem char3_crtPhi3_crtPsi3 {p q r a b : ℕ}
    [NeZero (p ^ a)] [NeZero (q ^ b)] [NeZero r]
    (h1 : (p ^ a * q ^ b).Coprime r) (h2 : (p ^ a).Coprime (q ^ b))
    (x y : ZMod (p ^ a * q ^ b * r)) :
    char3 (crtPhi3 h1 h2 x) (crtPsi3 h1 h2 y)
      = ZMod.stdAddChar (x * y) := by
  haveI : NeZero (p ^ a * q ^ b) :=
    ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  show ZMod.stdAddChar ((crtPhi h1 x).2 * (crtPsi h1 y).2)
      * char2 (crtPhi h2 (crtPhi h1 x).1) (crtPsi h2 (crtPsi h1 y).1)
    = ZMod.stdAddChar (x * y)
  rw [char2_crtPhi_crtPsi h2]
  have h := char2_crtPhi_crtPsi h1 x y
  rw [char2] at h
  rw [mul_comm] at h
  exact h

/-- Spectral transport, literal cyclic ↔ `C_r × H` product form. -/
theorem cyclicSpectralPair_crt3_iff {p q r a b : ℕ}
    [NeZero (p ^ a)] [NeZero (q ^ b)] [NeZero r]
    [NeZero (p ^ a * q ^ b * r)]
    (h1 : (p ^ a * q ^ b).Coprime r) (h2 : (p ^ a).Coprime (q ^ b))
    {X Y : Finset (ZMod (p ^ a * q ^ b * r))} :
    CyclicSpectralPair X Y ↔
      SpectralPair3 (X.image (crtPhi3 h1 h2))
        (Y.image (crtPsi3 h1 h2)) :=
  spectralTable_image_equiv_iff (crtPhi3 h1 h2).toEquiv
    (crtPsi3 h1 h2).toEquiv
    (fun x y => char3_crtPhi3_crtPsi3 h1 h2 x y)

/-- Tiling transport, literal cyclic ↔ `C_r × H` product form. -/
theorem tiles_crt3_iff {p q r a b : ℕ}
    (h1 : (p ^ a * q ^ b).Coprime r) (h2 : (p ^ a).Coprime (q ^ b))
    {X : Finset (ZMod (p ^ a * q ^ b * r))} :
    Tiles X ↔ Tiles (X.image (crtPhi3 h1 h2)) :=
  tiles_image_addEquiv_iff (crtPhi3 h1 h2)

/-- **PAQBR literal cyclic iff, conditional assembly.**  For
distinct primes `p q r` and `a b ≥ 1`, every nonempty
`X ⊆ ZMod (p^a * q^b * r)` is spectral (some nonempty mate) iff it
tiles — *conditional* on the five named endpoints: two-primary
spectral ⇒ tile (`hTwoPrimary`, Song–Wang, C1), two-primary tiling
⇒ CM (`hTileCM`, C1/C2), P4 common complement (`hP4`, C1), P3/P5
chart restriction or direct tiling (`hChartsOrTile`, A/B lines),
and general tiling ⇒ spectral in product form (`hReverse`, Hu et
al., C2).  The P6 wiring and CRT transport between the endpoints
are proved in this file.  This is not an unconditional top theorem. -/
theorem paqbr_cyclic_iff_conditional {p q r a b : ℕ}
    [NeZero (p ^ a)] [NeZero (q ^ b)] [NeZero r]
    [NeZero (p ^ a * q ^ b * r)]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hTwoPrimary :
      ∀ A B : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
        SpectralPair2 A B →
        (∃ D, Paqbr82D2.TilesWith A D) ∧
          ∃ D, Paqbr82D2.TilesWith B D)
    (hTileCM : ∀ A : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
      (∃ D, Paqbr82D2.TilesWith A D) →
      ∃ I J, CMProfile2 A I J ∧ ExactPureProfile2 A I J)
    (hP4 : ∀ (A : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
        (IA JA : Finset ℕ), CMProfile2 A IA JA →
      ∃ D IB JB, ∀ B : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
        SpectralPair2 A B → Paqbr82D2.TilesWith B D ∧
          CMProfile2 B IB JB ∧ ExactPureProfile2 B IB JB)
    (hChartsOrTile :
      ∀ X Y : Finset (ZMod r × (ZMod (p ^ a) × ZMod (q ^ b))),
        SpectralPair3 X Y → X.Nonempty →
        (∀ l j : ZMod r,
          SpectralPair2 (chartOf X l) (chartOf Y j)) ∨
        ∃ D, Paqbr82D2.TilesWith X D)
    (hReverse :
      ∀ X : Finset (ZMod r × (ZMod (p ^ a) × ZMod (q ^ b))),
        X.Nonempty → (∃ D, Paqbr82D2.TilesWith X D) →
        ∃ Y, Y.Nonempty ∧ SpectralPair3 X Y) :
    ∀ X : Finset (ZMod (p ^ a * q ^ b * r)), X.Nonempty →
      ((∃ Y, Y.Nonempty ∧ CyclicSpectralPair X Y) ↔
        ∃ D, Paqbr82D2.TilesWith X D) := by
  classical
  have hcop_pq : (p ^ a).Coprime (q ^ b) :=
    Nat.Coprime.pow a b ((Nat.coprime_primes hp hq).mpr hpq)
  have hcop_r : (p ^ a * q ^ b).Coprime r :=
    Nat.coprime_mul_iff_left.mpr
      ⟨Nat.Coprime.pow_left a ((Nat.coprime_primes hp hr).mpr hpr),
       Nat.Coprime.pow_left b ((Nat.coprime_primes hq hr).mpr hqr)⟩
  intro X hXne
  constructor
  · -- Forward: cyclic spectral ⇒ product spectral ⇒ (P3 tile, or
    -- P5 charts + P6 wiring) ⇒ product tile ⇒ cyclic tile.
    rintro ⟨Y, -, hspec⟩
    have hspec3 : SpectralPair3 (X.image (crtPhi3 hcop_r hcop_pq))
        (Y.image (crtPsi3 hcop_r hcop_pq)) :=
      (cyclicSpectralPair_crt3_iff hcop_r hcop_pq).mp hspec
    have hX'ne : (X.image (crtPhi3 hcop_r hcop_pq)).Nonempty :=
      hXne.image _
    have htile' : Tiles (X.image (crtPhi3 hcop_r hcop_pq)) := by
      rcases hChartsOrTile _ _ hspec3 hX'ne with hcharts | htile
      · obtain ⟨D, I, J, D', I', J', hXtile, -⟩ :=
          p6_forward_of_fixed_mate hr hp hq
            (fun h => hpr h.symm) (fun h => hqr h.symm)
            hcharts hTwoPrimary hTileCM hP4
        exact ⟨Paqbr82D2.zeroSlice D, hXtile⟩
      · exact htile
    exact (tiles_crt3_iff hcop_r hcop_pq).mpr htile'
  · -- Reverse: cyclic tile ⇒ product tile ⇒ (reverse endpoint)
    -- product spectral ⇒ cyclic spectral by pullback along Ψ₃.
    intro htile
    have htile' : Tiles (X.image (crtPhi3 hcop_r hcop_pq)) :=
      (tiles_crt3_iff hcop_r hcop_pq).mp htile
    obtain ⟨Y', hY'ne, hspec3⟩ :=
      hReverse _ (hXne.image _) htile'
    refine ⟨Y'.image (crtPsi3 hcop_r hcop_pq).symm,
      hY'ne.image _, ?_⟩
    have hspec : SpectralTable
        (fun x y : ZMod (p ^ a * q ^ b * r) =>
          ZMod.stdAddChar (x * y))
        ((X.image (crtPhi3 hcop_r hcop_pq)).image
          (crtPhi3 hcop_r hcop_pq).symm)
        (Y'.image (crtPsi3 hcop_r hcop_pq).symm) := by
      apply spectralTable_image_equiv
        (crtPhi3 hcop_r hcop_pq).symm.toEquiv
        (crtPsi3 hcop_r hcop_pq).symm.toEquiv _ hspec3
      intro u v
      show ZMod.stdAddChar
          ((crtPhi3 hcop_r hcop_pq).symm u
            * (crtPsi3 hcop_r hcop_pq).symm v) = char3 u v
      rw [← char3_crtPhi3_crtPsi3 hcop_r hcop_pq
        ((crtPhi3 hcop_r hcop_pq).symm u)
        ((crtPsi3 hcop_r hcop_pq).symm v),
        AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    have hXX : (X.image (crtPhi3 hcop_r hcop_pq)).image
        (crtPhi3 hcop_r hcop_pq).symm = X := by
      simp [Finset.image_image]
    rw [hXX] at hspec
    exact hspec

/-! ## Regression example

`s = 3`, `H = ZMod (2^1) × ZMod (5^1)`, every chart the singleton
`{(0, 0)}` (genuine spectral pair with itself, CM profile
`(∅, ∅)` exact, common complement `univ`).  `p6_assembly` is
genuinely applied; CRT transport is applied at
`ZMod (2^1 * 3^1 * 5)`. -/

theorem example_spectralPair2_singleton :
    SpectralPair2 (q := 2) (r := 5) (b := 1) (c := 1)
      {(0, 0)} {(0, 0)} := by
  refine ⟨rfl, ?_, ?_⟩ <;> intro y hy z hz hyz <;>
    simp only [Finset.mem_singleton] at hy hz <;>
    exact absurd (hy.trans hz.symm) hyz

theorem example_tilesWith_singleton_univ :
    Paqbr82D2.TilesWith ({(0, 0)} :
      Finset (ZMod (2 ^ 1) × ZMod (5 ^ 1))) Finset.univ := by
  intro z
  refine ⟨(⟨(0, 0), Finset.mem_singleton_self _⟩,
    ⟨z, Finset.mem_univ z⟩), by simp, ?_⟩
  intro b hb
  have hx : b.1.val = (0, 0) := Finset.mem_singleton.mp b.1.property
  have hb' : b.1.val + b.2.val = z := hb
  have hb2 : b.2.val = z := by
    calc b.2.val = (0 : ZMod (2 ^ 1) × ZMod (5 ^ 1)) + b.2.val :=
          (zero_add _).symm
      _ = b.1.val + b.2.val := congrArg (· + b.2.val) hx.symm
      _ = z := hb'
  exact Prod.ext (Subtype.ext hx) (Subtype.ext hb2)

theorem example_cmProfile2_singleton :
    CMProfile2 (q := 2) (r := 5) (b := 1) (c := 1)
      {(0, 0)} ∅ ∅ := by
  refine ⟨Finset.empty_subset _, Finset.empty_subset _, by simp, ?_⟩
  intro ξ hξne hq hr
  simp only [Finset.notMem_empty, false_and, exists_false,
    or_false] at hq hr
  rw [AddMonoid.addOrderOf_eq_one_iff] at hq hr
  exact absurd (Prod.ext hq hr) hξne

theorem example_exactPureProfile2_singleton :
    ExactPureProfile2 (q := 2) (r := 5) (b := 1) (c := 1)
      {(0, 0)} ∅ ∅ := by
  constructor
  · intro i hi1 hi2
    interval_cases i
    simp only [Finset.notMem_empty, iff_false]
    intro h
    have h0 := h (1, 0) rfl (ZMod.addOrderOf_one (2 ^ 1))
    simp [fourier2, char2] at h0
  · intro j hj1 hj2
    interval_cases j
    simp only [Finset.notMem_empty, iff_false]
    intro h
    have h0 := h (0, 1) rfl (ZMod.addOrderOf_one (5 ^ 1))
    simp [fourier2, char2] at h0

/-- Regression: `p6_assembly` genuinely applied — assembled
singleton charts over `ZMod 3` tile with the zero-slice complement,
are CM with profile `({1}, ∅, ∅)`, chart size `m = 1`, `3 ∤ 1`. -/
theorem example_p6_assembly :
    (∃ m : ℕ, 0 < m ∧ ¬ 3 ∣ m ∧
      (Paqbr82D2.chartSet
        (fun _ : ZMod 3 => ({(0, 0)} :
          Finset (ZMod (2 ^ 1) × ZMod (5 ^ 1))))).card = 3 * m) ∧
    Paqbr82D2.TilesWith
      (Paqbr82D2.chartSet
        (fun _ : ZMod 3 => ({(0, 0)} :
          Finset (ZMod (2 ^ 1) × ZMod (5 ^ 1)))))
      (Paqbr82D2.zeroSlice Finset.univ) ∧
    CMProfile3
      (Paqbr82D2.chartSet
        (fun _ : ZMod 3 => ({(0, 0)} :
          Finset (ZMod (2 ^ 1) × ZMod (5 ^ 1)))))
      {1} ∅ ∅ := by
  obtain ⟨⟨m, hmpos, hsm, -, -, hcard, -⟩, htile, hCM, -, -⟩ :=
    p6_assembly (s := 3) (q := 2) (r := 5) (b := 1) (c := 1)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (fun _ _ => example_spectralPair2_singleton)
      (fun _ => ⟨example_tilesWith_singleton_univ,
        example_cmProfile2_singleton,
        example_exactPureProfile2_singleton⟩)
      (fun _ => ⟨example_tilesWith_singleton_univ,
        example_cmProfile2_singleton,
        example_exactPureProfile2_singleton⟩)
  exact ⟨⟨m, hmpos, hsm, hcard⟩, htile, hCM⟩

/-- Regression: CRT spectral transport genuinely applied at
`ZMod (2^1 * 3^1 * 5)`, singleton spectral pair. -/
theorem example_crt3_transport :
    SpectralPair3
      (({0} : Finset (ZMod (2 ^ 1 * 3 ^ 1 * 5))).image
        (crtPhi3 (p := 2) (q := 3) (r := 5) (a := 1) (b := 1)
          (by decide) (by decide)))
      (({0} : Finset (ZMod (2 ^ 1 * 3 ^ 1 * 5))).image
        (crtPsi3 (p := 2) (q := 3) (r := 5) (a := 1) (b := 1)
          (by decide) (by decide))) := by
  apply (cyclicSpectralPair_crt3_iff (p := 2) (q := 3) (r := 5)
    (a := 1) (b := 1) (by decide) (by decide)).mp
  refine ⟨rfl, ?_, ?_⟩ <;> intro y hy z hz hyz <;>
    simp only [Finset.mem_singleton] at hy hz <;>
    exact absurd (hy.trans hz.symm) hyz

#check @p6_assembly
#check @p6_forward_of_fixed_mate
#check @paqbr_cyclic_iff_conditional
#check @cmProfile3_chartSet
#check @char3_crtPhi3_crtPsi3
#check @example_p6_assembly

#print axioms fourier3_chartSet
#print axioms sum_stdAddChar_mul_eq_zero
#print axioms cmProfile3_chartSet
#print axioms not_dvd_card_of_tilesWith
#print axioms p6_assembly
#print axioms p6_forward_of_fixed_mate
#print axioms spectralTable_image_equiv_iff
#print axioms tiles_image_addEquiv_iff
#print axioms char2_crtPhi_crtPsi
#print axioms char3_crtPhi3_crtPsi3
#print axioms cyclicSpectralPair_crt3_iff
#print axioms tiles_crt3_iff
#print axioms paqbr_cyclic_iff_conditional
#print axioms example_p6_assembly
#print axioms example_crt3_transport

end Paqbr83C3
