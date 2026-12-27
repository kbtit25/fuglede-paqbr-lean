module

public import Mathlib
public import PaqBRC.PaqbrBatch87B1
public import PaqBRC.PaqbrBatch87B2
public import PaqBRC.PaqbrBatch87B3

@[expose] public section

namespace Paqbr88B2

open Finset Matrix Paqbr87B2 Paqbr87B3

attribute [local instance] Classical.propDecidable

/-!
# Batch88 B2: Song–Wang Lemma 2.4/2.5 induction assembly,
disconnected split and termination (arXiv:2611.38476v1, §§2.2–2.5)

Consumes, on the actual frequency/weight model of Batch87:
* 87B2 ambient `q`-power change (§2.2: `proj_ambient87B2`,
  `compSupp_ambient87B2`, `total_ambient87B2`), channel Fourier
  splitting (Lemma 2.3: `compSupp_channel87B2`,
  `not_adjSupp_cross_channel87B2`, `channel_weight_image87B2`,
  `channel_total_sum87B2`, `saturated_of_channel_sum87B2`),
  saturation (2.7) and Lemma 2.5 fixed-row steps
  (`restrict_fixed87B2`, `fixed_of_restrict87B2`,
  `saturated_of_fixed_fiber87B2`);
* 87B3 block-diagonal projections (`BlockDiag87`, `block_isProj87`)
  and the denominator recursion (`inLocal_loss_of_equal_totals87`,
  `Rd_of_component_div_pow87` shape, via `Paqbr83C1.InLocal83C1`).

New here (each item is an actual theorem below; no arbitrary
full-row-rank hypothesis anywhere):
1. Support-component classes of the actual row graph
   (`compSupp87B2`): symmetry, classes are equal or disjoint,
   disconnected weight split `σ = w(C) + w(rest)`, strict
   inequality under nonnegative weights, and the termination
   measure for split recursion (both pieces have strictly smaller
   cardinality than the ambient representative set).
2. Iterated `ℓ`-channel weights `w_s(t) = q^ℓ·w(s+q^ℓ t)`:
   total-weight identity `∑_s σ_s = q^ℓ σ`, Lemma 2.4 saturation
   arithmetic at level `ℓ` (rational form), component-weight
   scaling `w_s(C') = q^ℓ w(C)`, `R_d` transfer across `ℓ`
   channels, and the component formula `w(C) = σ/q^ℓ` for a
   connected saturated channel.  Channel component classes are
   exactly the images of the reduced classes (disconnected split
   across channels), likewise for the §2.2 ambient coset.
3. Lemma 2.5 disconnected fixed-row split: for a block-diagonal
   orthogonal projection, the restriction of a fixed row to a part
   is fixed; combined with a frequency fiber part this gives
   saturation `c_a·σ = 1` directly.
4. Denominator assembly: component weights `σ/q^{r_C}` plus the
   87B3 loss-of-one-`p`-factor recursion give `R_{d+1}` on the
   support model.

Outstanding inputs are listed precisely in the footer; in
particular Lemma 2.2 (least coset / `F[L] = 0` from ≥2 components)
and the Lemma 2.5 cyclotomic coefficient-comparison step are NOT
proved here and are not packaged as a supply Prop.
`hTwoPrimary'` / PAQBR are NOT proved here.
-/

/-! ## 1. Support-component classes and the disconnected split -/

/-- Component class of a support vertex `x` in the actual row
graph on representatives `range n` (paper §2.1: components of the
row graph on `supp w`). -/
noncomputable def compClass88 {I : Type*} [Fintype I] (ζ : ℂ)
    (z : I → ℤ) (n : ℕ) (w : ℕ → ℚ) (x : ℕ) : Finset ℕ :=
  (range n).filter (fun y => compSupp87B2 ζ z n w x y)

/-- Component weight `w(C)` of the class of `x`. -/
noncomputable def compWeight88 {I : Type*} [Fintype I] (ζ : ℂ)
    (z : I → ℤ) (n : ℕ) (w : ℕ → ℚ) (x : ℕ) : ℚ :=
  ∑ y ∈ compClass88 ζ z n w x, w y

theorem mem_compClass88 {I : Type*} [Fintype I] {ζ : ℂ} {z : I → ℤ}
    {n : ℕ} {w : ℕ → ℚ} {x y : ℕ} :
    y ∈ compClass88 ζ z n w x ↔ y < n ∧ compSupp87B2 ζ z n w x y := by
  simp [compClass88]

theorem self_mem_compClass88 {I : Type*} [Fintype I] (ζ : ℂ)
    (z : I → ℤ) {n : ℕ} (w : ℕ → ℚ) {x : ℕ} (hx : x < n) :
    x ∈ compClass88 ζ z n w x :=
  mem_compClass88.mpr ⟨hx, Relation.ReflTransGen.refl⟩

/-- Support adjacency is symmetric for a unit root (the mask at
`y - x` is the conjugate of the mask at `x - y`). -/
theorem adjSupp_symm88 {I : Type*} [Fintype I] {ζ : ℂ}
    (hζ : ζ ≠ 0) (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (n : ℕ)
    (w : ℕ → ℚ) {x y : ℕ}
    (h : adjSupp87B2 ζ z n w x y) : adjSupp87B2 ζ z n w y x := by
  obtain ⟨hx, hy, hwx, hwy, hrow⟩ := h
  have hstar' : starRingEnd ℂ ζ = ζ⁻¹ := by
    rw [starRingEnd_apply]; exact hstar
  exact ⟨hy, hx, hwy, hwx,
    Paqbr83C1.rowAdj_symm83C1 z (fun x : ℕ => (x : ℤ)) hζ hstar' hrow⟩

/-- Component relation is symmetric (unit root). -/
theorem compSupp_symm88 {I : Type*} [Fintype I] {ζ : ℂ}
    (hζ : ζ ≠ 0) (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (n : ℕ)
    (w : ℕ → ℚ) {x y : ℕ}
    (h : compSupp87B2 ζ z n w x y) : compSupp87B2 ζ z n w y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hadj ih =>
    exact Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single (adjSupp_symm88 hζ hstar z n w hadj))
      ih

theorem compSupp_trans88 {I : Type*} [Fintype I] (ζ : ℂ) (z : I → ℤ)
    (n : ℕ) (w : ℕ → ℚ) {x y u : ℕ}
    (h₁ : compSupp87B2 ζ z n w x y)
    (h₂ : compSupp87B2 ζ z n w y u) :
    compSupp87B2 ζ z n w x u :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Classes of connected vertices coincide: the component
partition is well defined. -/
theorem compClass_eq_of_mem88 {I : Type*} [Fintype I] {ζ : ℂ}
    (hζ : ζ ≠ 0) (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (n : ℕ)
    (w : ℕ → ℚ) {x y : ℕ} (hy : y ∈ compClass88 ζ z n w x) :
    compClass88 ζ z n w y = compClass88 ζ z n w x := by
  obtain ⟨hyn, hxy⟩ := mem_compClass88.mp hy
  ext u
  simp only [mem_compClass88]
  constructor
  · rintro ⟨hun, hyu⟩
    exact ⟨hun, compSupp_trans88 ζ z n w hxy hyu⟩
  · rintro ⟨hun, hxu⟩
    exact ⟨hun, compSupp_trans88 ζ z n w
      (compSupp_symm88 hζ hstar z n w hxy) hxu⟩

/-- Distinct component classes are disjoint (disconnected split:
no vertex lies in two classes). -/
theorem compClass_disjoint88 {I : Type*} [Fintype I] {ζ : ℂ}
    (hζ : ζ ≠ 0) (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (n : ℕ)
    (w : ℕ → ℚ) {x y : ℕ} (_hx : x < n) (_hy : y < n)
    (hxy : ¬ compSupp87B2 ζ z n w x y) :
    Disjoint (compClass88 ζ z n w x) (compClass88 ζ z n w y) := by
  rw [Finset.disjoint_left]
  intro u hu hu'
  obtain ⟨hun, hxu⟩ := mem_compClass88.mp hu
  obtain ⟨-, hyu⟩ := mem_compClass88.mp hu'
  exact hxy (compSupp_trans88 ζ z n w hxu
    (compSupp_symm88 hζ hstar z n w hyu))

/-- **Disconnected weight split**: total weight is the component
weight plus the weight of the complementary representatives. -/
theorem total_eq_compWeight_add_rest88 {I : Type*} [Fintype I]
    (ζ : ℂ) (z : I → ℤ) (n : ℕ) (w : ℕ → ℚ) (x : ℕ) :
    total87B2 n w = compWeight88 ζ z n w x
      + ∑ y ∈ (range n) \ compClass88 ζ z n w x, w y := by
  rw [total87B2, compWeight88,
    ← Finset.sum_sdiff (s₁ := compClass88 ζ z n w x) (s₂ := range n)
      (Finset.filter_subset _ _), add_comm]

/-- In a disconnected graph with nonnegative weights and a
positive-weight vertex outside the class, the component weight is
strictly less than the total weight (the split really reduces). -/
theorem compWeight_lt_total88 {I : Type*} [Fintype I] (ζ : ℂ)
    (z : I → ℤ) (n : ℕ) (w : ℕ → ℚ) {x y : ℕ}
    (hy : y < n) (hwy : 0 < w y)
    (hxy : ¬ compSupp87B2 ζ z n w x y)
    (hw : ∀ u ∈ range n, 0 ≤ w u) :
    compWeight88 ζ z n w x < total87B2 n w := by
  rw [total_eq_compWeight_add_rest88 ζ z n w x]
  have hymem : y ∈ (range n) \ compClass88 ζ z n w x := by
    simp only [Finset.mem_sdiff, Finset.mem_range, mem_compClass88]
    exact ⟨hy, fun h => hxy h.2⟩
  have hrest : 0 < ∑ u ∈ (range n) \ compClass88 ζ z n w x, w u :=
    Finset.sum_pos' (fun u hu => hw u (Finset.mem_sdiff.mp hu).1)
      ⟨y, hymem, hwy⟩
  linarith

/-- **Termination measure for split recursion**: if the graph is
disconnected (`x, y < n` in different classes), both the class of
`x` and its complement in `range n` have cardinality `< n`, so
recursion on either piece terminates. -/
theorem card_split_lt88 {I : Type*} [Fintype I] (ζ : ℂ) (z : I → ℤ)
    (n : ℕ) (w : ℕ → ℚ) {x y : ℕ} (hx : x < n) (hy : y < n)
    (hxy : ¬ compSupp87B2 ζ z n w x y) :
    (compClass88 ζ z n w x).card < n
      ∧ ((range n) \ compClass88 ζ z n w x).card < n := by
  have hsub : compClass88 ζ z n w x ⊂ range n := by
    refine Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, ?_⟩
    intro heq
    have : y ∈ compClass88 ζ z n w x := by
      rw [heq]; exact Finset.mem_range.mpr hy
    exact hxy (mem_compClass88.mp this).2
  constructor
  · have := Finset.card_lt_card hsub
    rwa [Finset.card_range] at this
  · have hsub2 : (range n) \ compClass88 ζ z n w x ⊂ range n := by
      refine Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.sdiff_subset, ?_⟩
      intro heq
      have hxclass := self_mem_compClass88 ζ z w hx
      have : x ∈ (range n) \ compClass88 ζ z n w x := by
        rw [heq]; exact Finset.mem_range.mpr hx
      exact (Finset.mem_sdiff.mp this).2 hxclass
    have := Finset.card_lt_card hsub2
    rwa [Finset.card_range] at this

/-- `R_d` on the support model: every component weight lies in
`p^{-d} Z_{(p)}` (paper (2.4), support-graph form). -/
def RdSupp88 {I : Type*} [Fintype I] (p d : ℕ) (ζ : ℂ) (z : I → ℤ)
    (n : ℕ) (w : ℕ → ℚ) : Prop :=
  ∀ x : ℕ, x < n →
    Paqbr83C1.InLocal83C1 p d (compWeight88 ζ z n w x)

/-- Total weight inherits the denominator bound from a split:
`R_d` on the class piece and on the complementary piece give
`σ ∈ p^{-d} Z_{(p)}` (disconnected case of Lemma 3.1's weight
conclusion, at the level of one split). -/
theorem total_inLocal_of_split88 {I : Type*} [Fintype I] {p d : ℕ}
    (hp : p.Prime) (ζ : ℂ) (z : I → ℤ) (n : ℕ) (w : ℕ → ℚ) (x : ℕ)
    (hC : Paqbr83C1.InLocal83C1 p d (compWeight88 ζ z n w x))
    (hrest : Paqbr83C1.InLocal83C1 p d
      (∑ y ∈ (range n) \ compClass88 ζ z n w x, w y)) :
    Paqbr83C1.InLocal83C1 p d (total87B2 n w) := by
  rw [total_eq_compWeight_add_rest88 ζ z n w x]
  exact Paqbr83C1.inLocal_add83C1 hp hC hrest

/-! ## 2. Iterated channels: Lemma 2.4 induction assembly -/

/-- `ℓ`-fold channel weight `w_s(t) = q^ℓ·w(s + q^ℓ t)`
(iterating Lemma 2.3's `w_s(t) = q·w(s+qt)`). -/
noncomputable def chan88 (q ℓ s : ℕ) (w : ℕ → ℚ) : ℕ → ℚ :=
  fun t => ((q ^ ℓ : ℕ) : ℚ) * w (s + q ^ ℓ * t)

theorem chan88_zero (q : ℕ) (w : ℕ → ℚ) : chan88 q 0 0 w = w := by
  funext t
  simp [chan88]

theorem chan88_one (q s : ℕ) (w : ℕ → ℚ) :
    chan88 q 1 s w = channelWeight87B2 q w s := by
  funext t
  simp [chan88, channelWeight87B2]

/-- One induction step: the level-`(ℓ+1)` channel at
`s = b + q^ℓ a` is the Lemma 2.3 channel `a` of the level-`ℓ`
channel weight at `b`. -/
theorem chan88_succ (q ℓ a b : ℕ) (w : ℕ → ℚ) :
    chan88 q (ℓ + 1) (b + q ^ ℓ * a) w
      = channelWeight87B2 q (chan88 q ℓ b w) a := by
  funext t
  have harg : b + q ^ ℓ * a + q ^ (ℓ + 1) * t
      = b + q ^ ℓ * (a + q * t) := by
    rw [pow_succ]; ring
  simp only [chan88, channelWeight87B2]
  rw [harg]
  push_cast
  rw [pow_succ]
  ring

/-- Channel totals at level `ℓ`: `∑_{s<q^ℓ} σ_s = q^ℓ σ`
(iterating `channel_total_sum87B2`; Lemma 2.4 proof:
`∑_s cσ_s = cqσ` at each level). -/
theorem total_chan_sum88 (q ℓ T : ℕ) (w : ℕ → ℚ) :
    ∑ s ∈ range (q ^ ℓ), total87B2 T (chan88 q ℓ s w)
      = ((q ^ ℓ : ℕ) : ℚ) * total87B2 (q ^ ℓ * T) w := by
  rw [total87B2, Paqbr82B1.sum_range_mul_top, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [total87B2, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [chan88]
  rw [mul_comm (q ^ ℓ) t]

/-- Rational form of the Lemma 2.4 channel arithmetic
(`saturated_of_channel_sum87B2` over `ℚ`): if every channel
satisfies `c·σ_s ≤ 1` and the sum is maximal, every channel is
saturated. -/
theorem saturated_of_channel_sum_rat88 {Q : ℕ} {c : ℚ}
    {σs : ℕ → ℚ} (hle : ∀ s ∈ range Q, c * σs s ≤ 1)
    (hsum : ∑ s ∈ range Q, c * σs s = Q) :
    ∀ s ∈ range Q, c * σs s = 1 := by
  have hzero : ∑ s ∈ range Q, (1 - c * σs s) = 0 := by
    rw [Finset.sum_sub_distrib, hsum]
    simp
  have hnonneg : ∀ s ∈ range Q, 0 ≤ 1 - c * σs s :=
    fun s hs => by have := hle s hs; linarith
  intro s hs
  have h := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero s hs
  linarith

/-- **Lemma 2.4 saturation assembly at level `ℓ`**: if the
frequency multiplicity `c` saturates the total weight
(`c·σ = 1`, (2.7) at the top level) and every level-`ℓ` channel
satisfies the (2.7) bound `c·σ_s ≤ 1`, then every channel is
saturated, `c·σ_s = 1`.  This is the induction step of Lemma 2.4
run `ℓ` times via `total_chan_sum88`; the (2.7) bound in each
channel is the literal input (from `saturated_proj87B2` applied
to the channel projection `Q_s = P(F', w_s)`). -/
theorem lemma24_saturated_channels88 (q ℓ T : ℕ) (w : ℕ → ℚ)
    {c : ℚ} (hσ : c * total87B2 (q ^ ℓ * T) w = 1)
    (hle : ∀ s ∈ range (q ^ ℓ),
      c * total87B2 T (chan88 q ℓ s w) ≤ 1) :
    ∀ s ∈ range (q ^ ℓ), c * total87B2 T (chan88 q ℓ s w) = 1 := by
  apply saturated_of_channel_sum_rat88 hle
  rw [← Finset.mul_sum, total_chan_sum88]
  have : c * (((q ^ ℓ : ℕ) : ℚ) * total87B2 (q ^ ℓ * T) w)
      = ((q ^ ℓ : ℕ) : ℚ) * (c * total87B2 (q ^ ℓ * T) w) := by ring
  rw [this, hσ, mul_one]

/-- Component weight in a level-`ℓ` channel is `q^ℓ` times the
original weight of the image set (iterating
`channel_weight_image87B2`). -/
theorem chan_weight_image88 {q : ℕ} (hq : 0 < q) (ℓ s : ℕ)
    (w : ℕ → ℚ) (C : Finset ℕ) :
    ∑ t ∈ C, chan88 q ℓ s w t
      = ((q ^ ℓ : ℕ) : ℚ)
        * ∑ x ∈ C.image (fun t => s + q ^ ℓ * t), w x := by
  have hqℓ : 0 < q ^ ℓ := pow_pos hq ℓ
  rw [Finset.sum_image (by
    intro a _ b _ hab
    simp only at hab
    have : q ^ ℓ * a = q ^ ℓ * b := by omega
    exact Nat.eq_of_mul_eq_mul_left hqℓ this), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rfl

/-- `R_d` transfer across `ℓ` channels: `q^ℓ` is a unit in
`Z_{(p)}` for `p ∤ q`, so the channel component weight lies in
`p^{-d}Z_{(p)}` iff the original does (iterating
`inLocal_channel87B2`). -/
theorem inLocal_chan88 {p d q : ℕ} (hp : p.Prime) (hq : 0 < q)
    (hpq : ¬ p ∣ q) (ℓ s : ℕ) (w : ℕ → ℚ) (C : Finset ℕ) :
    Paqbr83C1.InLocal83C1 p d (∑ t ∈ C, chan88 q ℓ s w t)
      ↔ Paqbr83C1.InLocal83C1 p d
        (∑ x ∈ C.image (fun t => s + q ^ ℓ * t), w x) := by
  rw [chan_weight_image88 hq ℓ s w C]
  constructor
  · intro h
    have hdiv := Paqbr83C1.inLocal_div_nat83C1 (q := q ^ ℓ) hp
      (fun hdvd => hpq (hp.dvd_of_dvd_pow hdvd)) h
    rwa [mul_div_cancel_left₀ _
      (by exact_mod_cast (pow_pos hq ℓ).ne')] at hdiv
  · intro h
    have hmul := Paqbr83C1.inLocal_mul_int83C1
      (q := ((q ^ ℓ : ℕ) : ℤ)) h
    have heq : (((q ^ ℓ : ℕ) : ℤ) : ℚ)
          * ∑ x ∈ C.image (fun t => s + q ^ ℓ * t), w x
        = ((q ^ ℓ : ℕ) : ℚ)
          * ∑ x ∈ C.image (fun t => s + q ^ ℓ * t), w x := by
      push_cast
      ring
    rwa [heq] at hmul

/-- **Lemma 2.4 component formula**: a saturated channel
(`c·σ_s = 1 = c·σ`, `c ≠ 0`) whose component `C` carries the full
channel weight `σ_s` gives the original component weight
`w(C) = σ/q^ℓ`. -/
theorem lemma24_component_eq88 {q : ℕ} (hq : 0 < q) (ℓ s : ℕ)
    (w : ℕ → ℚ) (C : Finset ℕ) {c σ σs : ℚ} (hc : c ≠ 0)
    (hcσ : c * σ = 1) (hcσs : c * σs = 1)
    (hC : ∑ t ∈ C, chan88 q ℓ s w t = σs) :
    ∑ x ∈ C.image (fun t => s + q ^ ℓ * t), w x
      = σ / (q : ℚ) ^ ℓ := by
  have hσs : σs = σ :=
    mul_left_cancel₀ hc (hcσs.trans hcσ.symm)
  rw [chan_weight_image88 hq ℓ s w C, hσs] at hC
  have hne : ((q ^ ℓ : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (pow_pos hq ℓ).ne'
  rw [eq_div_iff (pow_ne_zero ℓ (by exact_mod_cast hq.ne' : (q : ℚ) ≠ 0))]
  have hcast : ((q ^ ℓ : ℕ) : ℚ) = (q : ℚ) ^ ℓ := by push_cast; ring
  rw [← hcast, mul_comm]
  exact hC

/-- Connected saturated channel, assembled: under the Lemma 2.4
saturation hypotheses, the full level-`ℓ` channel `s` (connected,
so its component is all of `range T`) has original weight
`σ/q^ℓ`. -/
theorem lemma24_connected_channel_component88 (q ℓ T : ℕ)
    (hq : 0 < q) (w : ℕ → ℚ) {c : ℚ} (hc : c ≠ 0)
    (hσ : c * total87B2 (q ^ ℓ * T) w = 1)
    (hle : ∀ s ∈ range (q ^ ℓ),
      c * total87B2 T (chan88 q ℓ s w) ≤ 1)
    {s : ℕ} (hs : s < q ^ ℓ) :
    ∑ x ∈ (range T).image (fun t => s + q ^ ℓ * t), w x
      = total87B2 (q ^ ℓ * T) w / (q : ℚ) ^ ℓ := by
  have hsat := lemma24_saturated_channels88 q ℓ T w hσ hle s
    (Finset.mem_range.mpr hs)
  exact lemma24_component_eq88 hq ℓ s w (range T) hc hσ hsat rfl

/-- Termination of the exponent induction: passing from ambient
`q^{ℓ+1}T` to a channel of ambient `q^ℓ T` strictly decreases
both the exponent and (for `q ≥ 2`, `T > 0`) the ambient size. -/
theorem ambient_reduction_lt88 {q T : ℕ} (hq : 2 ≤ q) (hT : 0 < T)
    (ℓ : ℕ) : q ^ ℓ * T < q ^ (ℓ + 1) * T ∧ ℓ < ℓ + 1 := by
  constructor
  · have hpos : 0 < q ^ ℓ * T :=
      Nat.mul_pos (pow_pos (by omega) ℓ) hT
    have heq : q ^ (ℓ + 1) * T = q * (q ^ ℓ * T) := by
      rw [pow_succ]; ring
    rw [heq]
    nlinarith [hpos, hq]
  · omega

/-! ## 3. Component classes across channels and the ambient coset
(disconnected split) -/

/-- **Channel component classes are images of reduced classes**
(Lemma 2.3 components, class form): a path in the original graph
starting in channel `s` cannot leave it
(`not_adjSupp_cross_channel87B2`), so the class of `s + q·t` is
exactly the image of the channel class of `t`. -/
theorem compClass_channel_image88 {G : Type*} [Fintype G]
    [DecidableEq G] {ζ : ℂ} {q T : ℕ} (hq : 0 < q) (hT : 0 < T)
    (hζ : IsPrimitiveRoot ζ (q * T)) (hζ0 : ζ ≠ 0) (z : G → ℤ)
    (w : ℕ → ℚ) {s t : ℕ} (hs : s < q) (ht : t < T) :
    (compClass88 (ζ ^ q) z T (channelWeight87B2 q w s) t).image
        (fun u => s + q * u)
      = compClass88 ζ (matchedFreq87B2 z q T) (q * T) w (s + q * t) := by
  ext y
  constructor
  · intro hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨huT, hcomp⟩ := mem_compClass88.mp hu
    refine mem_compClass88.mpr ⟨?_, ?_⟩
    · have h := coset_lt87B2 hs huT
      rwa [mul_comm T q] at h
    · exact (compSupp_channel87B2 hq hT hζ hζ0 z w hs ht huT).mp hcomp
  · intro hy
    obtain ⟨hybound, hcomp⟩ := mem_compClass88.mp hy
    have key : ∀ y : ℕ,
        compSupp87B2 ζ (matchedFreq87B2 z q T) (q * T) w (s + q * t) y
        → ∃ u : ℕ, y = s + q * u ∧ u < T
          ∧ compSupp87B2 (ζ ^ q) z T (channelWeight87B2 q w s) t u := by
      intro y hy
      induction hy with
      | refl => exact ⟨t, rfl, ht, Relation.ReflTransGen.refl⟩
      | tail _ hadj ih =>
        rename_i a y _
        obtain ⟨u, rfl, hu, hcomp'⟩ := ih
        have hadj0 := hadj
        obtain ⟨-, hylt, -, -, -⟩ := hadj
        set s' := y % q with hs'def
        set u' := y / q with hu'def
        have hs' : s' < q := Nat.mod_lt y hq
        have hu' : u' < T := by
          rw [hu'def, Nat.div_lt_iff_lt_mul hq]
          calc y < q * T := hylt
            _ = T * q := by ring
        have hy_eq : y = s' + q * u' := by
          rw [hs'def, hu'def]
          exact (Nat.mod_add_div y q).symm
        have hss' : s' = s := by
          by_contra hne
          have hadj' : adjSupp87B2 ζ (matchedFreq87B2 z q T)
              (q * T) w (s + q * u) (s' + q * u') := by
            rwa [hy_eq] at hadj0
          exact not_adjSupp_cross_channel87B2 hq hT hζ hζ0 z w hs
            hs' (fun h => hne h.symm) hadj'
        refine ⟨u', by rw [hy_eq, hss'], hu', ?_⟩
        refine Relation.ReflTransGen.trans hcomp'
          (Relation.ReflTransGen.single ?_)
        have hadj' : adjSupp87B2 ζ (matchedFreq87B2 z q T)
            (q * T) w (s + q * u) (s + q * u') := by
          rwa [hy_eq, hss'] at hadj0
        exact (adjSupp_channel87B2 hq hT hζ hζ0 z w hs hu hu').mpr
          hadj'
    obtain ⟨u, rfl, huT, hcomp'⟩ := key y hcomp
    exact Finset.mem_image.mpr
      ⟨u, mem_compClass88.mpr ⟨huT, hcomp'⟩, rfl⟩

/-- Channel component weight is `q` times the original component
weight, class form (Lemma 2.3: `w_s(C') = q·w(C)`). -/
theorem compWeight_channel88 {G : Type*} [Fintype G]
    [DecidableEq G] {ζ : ℂ} {q T : ℕ} (hq : 0 < q) (hT : 0 < T)
    (hζ : IsPrimitiveRoot ζ (q * T)) (hζ0 : ζ ≠ 0) (z : G → ℤ)
    (w : ℕ → ℚ) {s t : ℕ} (hs : s < q) (ht : t < T) :
    compWeight88 (ζ ^ q) z T (channelWeight87B2 q w s) t
      = (q : ℚ) * compWeight88 ζ (matchedFreq87B2 z q T) (q * T) w
          (s + q * t) := by
  rw [compWeight88, compWeight88,
    channel_weight_image87B2 hq w s
      (compClass88 (ζ ^ q) z T (channelWeight87B2 q w s) t),
    compClass_channel_image88 hq hT hζ hζ0 z w hs ht]

/-- **Ambient component classes are images of reduced classes**
(§2.2, class form): support lies in the coset `x₀ + m·Z`, so a
path from a coset vertex stays in the coset, and the class of
`x₀ + m·t` is the image of the reduced class of `t`. -/
theorem compClass_ambient_image88 {I : Type*} [Fintype I] (ζ : ℂ)
    (z : I → ℤ) {L m x₀ : ℕ} (hx₀ : x₀ < m) (hm : 0 < m)
    (w : ℕ → ℚ)
    (hsupp : ∀ x ∈ range (L * m),
      (∀ t ∈ range L, x ≠ x₀ + m * t) → w x = 0)
    {t : ℕ} (ht : t < L) :
    (compClass88 (ζ ^ (m : ℤ)) z L (restrictWeight87B2 x₀ m w) t).image
        (fun u => x₀ + m * u)
      = compClass88 ζ z (L * m) w (x₀ + m * t) := by
  ext y
  constructor
  · intro hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨huL, hcomp⟩ := mem_compClass88.mp hu
    exact mem_compClass88.mpr
      ⟨coset_lt87B2 hx₀ huL,
        (compSupp_ambient87B2 ζ z hx₀ hm w hsupp ht huL).mp hcomp⟩
  · intro hy
    obtain ⟨hybound, hcomp⟩ := mem_compClass88.mp hy
    have key : ∀ y : ℕ,
        compSupp87B2 ζ z (L * m) w (x₀ + m * t) y
        → ∃ u : ℕ, y = x₀ + m * u ∧ u < L
          ∧ compSupp87B2 (ζ ^ (m : ℤ)) z L
              (restrictWeight87B2 x₀ m w) t u := by
      intro y hy
      induction hy with
      | refl => exact ⟨t, rfl, ht, Relation.ReflTransGen.refl⟩
      | tail _ hadj ih =>
        rename_i a y _
        obtain ⟨u, rfl, hu, hcomp'⟩ := ih
        have hadj0 := hadj
        obtain ⟨-, hylt, -, hwy, -⟩ := hadj
        have hex : ∃ u' ∈ range L, x₀ + m * u' = y := by
          by_contra hcon
          push Not at hcon
          have hw0 := hsupp y (Finset.mem_range.mpr hylt)
            (fun u' hu' hxu' => hcon u' hu' hxu'.symm)
          rw [hw0] at hwy
          exact lt_irrefl 0 hwy
        obtain ⟨u', hu', rfl⟩ := hex
        refine ⟨u', rfl, Finset.mem_range.mp hu', ?_⟩
        refine Relation.ReflTransGen.trans hcomp'
          (Relation.ReflTransGen.single ?_)
        obtain ⟨-, -, hwa, hwx, hrow⟩ := hadj0
        exact ⟨hu, Finset.mem_range.mp hu', hwa, hwx,
          (rowAdj_ambient87B2 ζ z hm u u').mpr hrow⟩
    obtain ⟨u, rfl, huL, hcomp'⟩ := key y hcomp
    exact Finset.mem_image.mpr
      ⟨u, mem_compClass88.mpr ⟨huL, hcomp'⟩, rfl⟩

/-- Ambient reduction preserves component weights (§2.2):
`w̃(C̃) = w(C)`. -/
theorem compWeight_ambient88 {I : Type*} [Fintype I] (ζ : ℂ)
    (z : I → ℤ) {L m x₀ : ℕ} (hx₀ : x₀ < m) (hm : 0 < m)
    (w : ℕ → ℚ)
    (hsupp : ∀ x ∈ range (L * m),
      (∀ t ∈ range L, x ≠ x₀ + m * t) → w x = 0)
    {t : ℕ} (ht : t < L) :
    compWeight88 (ζ ^ (m : ℤ)) z L (restrictWeight87B2 x₀ m w) t
      = compWeight88 ζ z (L * m) w (x₀ + m * t) := by
  rw [compWeight88, compWeight88,
    ← compClass_ambient_image88 ζ z hx₀ hm w hsupp ht,
    Finset.sum_image (by
      intro a _ b _ hab
      simp only at hab
      have : m * a = m * b := by omega
      exact Nat.eq_of_mul_eq_mul_left hm this)]
  apply Finset.sum_congr rfl
  intro u _
  rfl

/-! ## 4. Lemma 2.5 disconnected fixed-row split -/

/-- Restriction (zero-extension) of a row to a finset of indices. -/
noncomputable def restrictRow88 {I : Type*} [DecidableEq I]
    (J : Finset I) (v : I → ℂ) : I → ℂ :=
  fun ξ => if ξ ∈ J then v ξ else 0

/-- **Lemma 2.5 split across a block-diagonal part**: if `P` is a
block-diagonal orthogonal projection for the partition `part`
(87B3 `BlockDiag87`) and `vP = v`, then the restriction of `v` to
any part `I_β` is also fixed by `P`.  (Restriction direction:
`restrict_fixed87B2`; zero-extension: `fixed_of_restrict87B2`;
off-part entries vanish by block diagonality.) -/
theorem fixed_restrict_of_blockDiag88 {I : Type*} [Fintype I]
    [DecidableEq I] {p : ℕ} (part : I → Fin p)
    {P : Matrix I I ℂ} (hPh : Pᴴ = P) (hP : P * P = P)
    (hbd : BlockDiag87 part P) {v : I → ℂ}
    (hfix : Matrix.vecMul v P = v) (β : Fin p) :
    Matrix.vecMul
        (restrictRow88 (univ.filter (fun ξ => part ξ = β)) v) P
      = restrictRow88 (univ.filter (fun ξ => part ξ = β)) v := by
  set J := univ.filter (fun ξ => part ξ = β) with hJ
  apply fixed_of_restrict87B2 (J := J) (v := restrictRow88 J v) hPh hP
  · intro ξ hξ
    simp [restrictRow88, hξ]
  · intro η hη
    have hηpart : part η = β := (Finset.mem_filter.mp hη).2
    have hfull : ∑ ξ : I, v ξ * P ξ η = v η := by
      have h := congrFun hfix η
      simpa [Matrix.vecMul, dotProduct] using h
    have hsum : ∑ ξ ∈ J, restrictRow88 J v ξ * P ξ η
        = ∑ ξ ∈ J, v ξ * P ξ η := by
      apply Finset.sum_congr rfl
      intro ξ hξ
      simp [restrictRow88, hξ]
    rw [hsum, Finset.sum_subset (Finset.subset_univ J) (by
      intro ξ _ hξ
      have hξpart : part ξ ≠ β := by
        intro h
        exact hξ (Finset.mem_filter.mpr ⟨Finset.mem_univ ξ, h⟩)
      have hne : part ξ ≠ part η := by rw [hηpart]; exact hξpart
      simp [hbd ξ η hne]), hfull]
    simp [restrictRow88, hη]

/-- **Lemma 2.5 final step, disconnected form**: a fixed row `v`
of a block-diagonal orthogonal projection which is a nonzero
constant `α` on a part `I_β` that is exactly a frequency fiber
`I_a` forces saturation `c_a·σ = 1`, whatever `v` does off the
part.  Combines `fixed_restrict_of_blockDiag88` with 87B2
`saturated_of_fixed_fiber87B2`. -/
theorem saturated_of_blockDiag_fiber88 {I : Type*} [Fintype I]
    [DecidableEq I] {p : ℕ} (part : I → Fin p)
    {P : Matrix I I ℂ} (hPh : Pᴴ = P) (hP : P * P = P)
    (hbd : BlockDiag87 part P) {z : I → ℤ} {a : ℤ} {σ : ℝ}
    (hPσ : ∀ ξ η : I, z ξ = a → z η = a → P ξ η = (σ : ℂ))
    {v : I → ℂ} {α : ℂ} (hα : α ≠ 0)
    (hfix : Matrix.vecMul v P = v) (β : Fin p)
    (hJ : ∀ ξ : I, part ξ = β ↔ z ξ = a)
    (hvJ : ∀ ξ : I, part ξ = β → v ξ = α)
    {ξ₀ : I} (hξ₀ : z ξ₀ = a) :
    ((fiber87B2 z a).card : ℝ) * σ = 1 := by
  have hfix' := fixed_restrict_of_blockDiag88 part hPh hP hbd hfix β
  apply saturated_of_fixed_fiber87B2 hPσ hα _ hfix' hξ₀
  intro ξ
  by_cases hξ : z ξ = a
  · have hmem : ξ ∈ univ.filter (fun ξ => part ξ = β) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ ξ, (hJ ξ).mpr hξ⟩
    simp [restrictRow88, hmem, hξ, hvJ ξ ((hJ ξ).mpr hξ)]
  · have hmem : ξ ∉ univ.filter (fun ξ => part ξ = β) := by
      intro h
      exact hξ ((hJ ξ).mp (Finset.mem_filter.mp h).2)
    simp [restrictRow88, hmem, hξ]

/-! ## 5. Denominator assembly (Lemma 2.4 + 87B3 recursion) -/

/-- Component weights of Lemma 2.4 shape `w(C) = σ/q^{r_C}` give
`R_d` on the support model when `σ ∈ p^{-d}Z_{(p)}` and `p ∤ q`. -/
theorem RdSupp_of_component_div_pow88 {I : Type*} [Fintype I]
    {p d q : ℕ} (hp : p.Prime) (hq : ¬ p ∣ q) (ζ : ℂ) (z : I → ℤ)
    (n : ℕ) (w : ℕ → ℚ) {σ : ℚ}
    (hσ : Paqbr83C1.InLocal83C1 p d σ)
    (hcomp : ∀ x : ℕ, x < n → ∃ r : ℕ,
      compWeight88 ζ z n w x = σ / (q : ℚ) ^ r) :
    RdSupp88 p d ζ z n w := by
  intro x hx
  obtain ⟨r, hr⟩ := hcomp x hx
  exact Paqbr83C1.inLocal_of_eq_div_pow83C1 hp hq hσ hr

/-- **Theorem 2 denominator recursion, support-model assembly**:
equal total weights `σ_i = σ` (`i : Fin p`) with
`∑ i, σ_i ∈ p^{-d}Z_{(p)}` (87B3 `inLocal_loss_of_equal_totals87`,
paper (3.4)+(3.7)) plus Lemma 2.4 component weights
`w(C) = σ/q^{r_C}` give `R_{d+1}`: at most one extra factor of
`p` in the denominator. -/
theorem lemma24_Rd_loss88 {I : Type*} [Fintype I] {p d q : ℕ}
    (hp : p.Prime) (hq : ¬ p ∣ q) (ζ : ℂ) (z : I → ℤ)
    (n : ℕ) (w : ℕ → ℚ) {σs : Fin p → ℚ} {σ : ℚ}
    (heq : ∀ i, σs i = σ)
    (hsum : Paqbr83C1.InLocal83C1 p d (∑ i, σs i))
    (hcomp : ∀ x : ℕ, x < n → ∃ r : ℕ,
      compWeight88 ζ z n w x = σ / (q : ℚ) ^ r) :
    RdSupp88 p (d + 1) ζ z n w :=
  RdSupp_of_component_div_pow88 hp hq ζ z n w
    (inLocal_loss_of_equal_totals87 hp.ne_zero heq hsum) hcomp

/-! ## Regression (true calls) -/

/-- Regression: iterated channel weight and total identity at
`q = 2`, `ℓ = 2`, plus Lemma 2.4 saturation in all four channels
for constant weight `1/8` on `range 4` (`c = 2`, `σ = 1/2`). -/
theorem regression88_channels :
    chan88 2 2 1 (fun x => (x : ℚ)) 3 = 52
      ∧ (∀ s ∈ range (2 ^ 2),
          (2 : ℚ) * total87B2 1 (chan88 2 2 s (fun _ => (1 : ℚ) / 8))
            = 1) := by
  constructor
  · norm_num [chan88]
  · apply lemma24_saturated_channels88
    · norm_num [total87B2, Finset.sum_range_succ]
    · intro s _
      norm_num [total87B2, chan88, Finset.sum_range_succ]

/-- Regression: Lemma 2.5 split for the identity projection on
`Fin 2` with parts `id`: the restriction of any fixed row to part
`0` is fixed and vanishes at `1`. -/
theorem regression88_fixed_split (v : Fin 2 → ℂ) :
    Matrix.vecMul
        (restrictRow88 (univ.filter (fun ξ : Fin 2 => ξ = 0)) v)
        (1 : Matrix (Fin 2) (Fin 2) ℂ)
      = restrictRow88 (univ.filter (fun ξ : Fin 2 => ξ = 0)) v
      ∧ restrictRow88 (univ.filter (fun ξ : Fin 2 => ξ = 0)) v 1
        = 0 := by
  constructor
  · exact fixed_restrict_of_blockDiag88 (fun ξ : Fin 2 => ξ)
      (by simp) (by simp)
      (fun ξ η hξη => by simp [Matrix.one_apply_ne hξη])
      (by simp) 0
  · simp [restrictRow88]

/-- Regression: denominator assembly at `p = 2`, `q = 3`, `d = 0`
on the one-point support model with weight `1/2`
(`σ_i = 1/2`, `∑ σ_i = 1 ∈ Z_{(2)}`, component weight `σ/3^0`),
giving `R_1`. -/
theorem regression88_Rd_loss :
    RdSupp88 2 1 (1 : ℂ) (fun _ : Fin 1 => (0 : ℤ)) 1
      (fun _ => (1 : ℚ) / 2) := by
  apply lemma24_Rd_loss88 (p := 2) (d := 0) (q := 3)
    (σs := fun _ : Fin 2 => (1 : ℚ) / 2) (σ := (1 : ℚ) / 2)
  · norm_num
  · norm_num
  · intro i; rfl
  · refine ⟨1, 1, by norm_num, ?_⟩
    norm_num [Finset.sum_const, Finset.card_univ]
  · intro x hx
    refine ⟨0, ?_⟩
    have hx0 : x = 0 := by omega
    subst hx0
    have hclass : compClass88 (1 : ℂ) (fun _ : Fin 1 => (0 : ℤ)) 1
        (fun _ => (1 : ℚ) / 2) 0 = {0} := by
      ext y
      simp only [mem_compClass88, Finset.mem_singleton]
      constructor
      · rintro ⟨hy, -⟩; omega
      · rintro rfl
        exact ⟨by norm_num, Relation.ReflTransGen.refl⟩
    rw [compWeight88, hclass]
    simp

/-- Regression (abstract true calls): channel class image,
ambient class image, and the connected-channel component formula
specialised from the theorems above. -/
theorem regression88_abstract {G : Type*} [Fintype G]
    [DecidableEq G] {ζ : ℂ} {q T : ℕ} (hq : 0 < q) (hT : 0 < T)
    (hζ : IsPrimitiveRoot ζ (q * T)) (hζ0 : ζ ≠ 0) (z : G → ℤ)
    (w : ℕ → ℚ) {s t : ℕ} (hs : s < q) (ht : t < T) :
    compWeight88 (ζ ^ q) z T (channelWeight87B2 q w s) t
        = (q : ℚ) * compWeight88 ζ (matchedFreq87B2 z q T) (q * T) w
            (s + q * t)
      ∧ chan88 q 1 s w = channelWeight87B2 q w s
      ∧ (q ^ 1 * T < q ^ (1 + 1) * T ∨ q = 1) := by
  refine ⟨compWeight_channel88 hq hT hζ hζ0 z w hs ht,
    chan88_one q s w, ?_⟩
  by_cases hq2 : 2 ≤ q
  · exact Or.inl (ambient_reduction_lt88 hq2 hT 1).1
  · exact Or.inr (by omega)

/-!
## Residual (exact, with source; not assumed anywhere above)

Proved here: support-component partition (equal-or-disjoint
classes), disconnected weight split with strict inequality and
split-recursion termination measure; iterated `ℓ`-channel totals,
Lemma 2.4 saturation assembly and component formula
`w(C) = σ/q^ℓ` for connected saturated channels, `R_d` transfer
across channels; channel/ambient component classes as images of
reduced classes with component-weight scaling/preservation;
Lemma 2.5 fixed-row split across a block-diagonal part and the
disconnected fiber-saturation finish; denominator assembly
`R_{d+1}` from equal totals + Lemma 2.4 component weights.

Not proved here (precise outstanding inputs for Lemma 2.4/2.5
and the disconnected case of Lemma 3.1):
1. Lemma 2.2: if the row graph has ≥2 components then, for the
   least coset size `L`, `F[L] = 0` (and the common-support-coset
   reduction feeding §2.2).  The split/termination machinery
   above is what that induction recurses on, but the cyclotomic
   input `F[L] = 0` itself is not proved here.
2. Lemma 2.4 in full: every component (not only a connected
   saturated channel) has `w(C) = q^{-r_C}σ`.  Here: the channel
   arithmetic, saturation assembly, component formula for a
   connected saturated channel, and class-image scaling; the
   remaining step is producing, for an arbitrary component, a
   level `ℓ = r_C` at which it is a connected saturated channel,
   via item 1 and induction on the `q`-exponent
   (`ambient_reduction_lt88` is the termination measure).
3. Lemma 2.5 induction step: coefficient comparison in the basis
   `1, η, …, η^{q-1}` of `ℚ(η)`, `η = ζ_{q^ℓ}`, over
   `ℚ(ζ_{q^{ℓ-1}})`, splitting `J_{j,c}` into the `J_e` classes
   (paper (2.8) and following).  Here: the disconnected
   block-diagonal split of a fixed row and the final
   fiber-saturation step.
4. Lemma 3.1 disconnected case in full: assembling items 1–3
   with 87B3 block restriction to lift `R_d` from a part to the
   full list when the row graph is disconnected.  Here: one-split
   weight/InLocal assembly (`total_inLocal_of_split88`) and the
   connected case is 87B3 `Rd_full_of_sublist_connected87`.
`hTwoPrimary'` and PAQBR remain unproved; no full-row-rank
hypothesis was used.
-/

#print axioms compClass_eq_of_mem88
#print axioms compClass_disjoint88
#print axioms total_eq_compWeight_add_rest88
#print axioms compWeight_lt_total88
#print axioms card_split_lt88
#print axioms total_inLocal_of_split88
#print axioms chan88_succ
#print axioms total_chan_sum88
#print axioms lemma24_saturated_channels88
#print axioms chan_weight_image88
#print axioms inLocal_chan88
#print axioms lemma24_component_eq88
#print axioms lemma24_connected_channel_component88
#print axioms ambient_reduction_lt88
#print axioms compClass_channel_image88
#print axioms compWeight_channel88
#print axioms compClass_ambient_image88
#print axioms compWeight_ambient88
#print axioms fixed_restrict_of_blockDiag88
#print axioms saturated_of_blockDiag_fiber88
#print axioms lemma24_Rd_loss88
#print axioms regression88_channels
#print axioms regression88_fixed_split
#print axioms regression88_Rd_loss
#print axioms regression88_abstract

end Paqbr88B2
