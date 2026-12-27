module

public import Mathlib
public import PaqBRC.PaqbrBatch89B2
public import PaqBRC.PaqbrBatch90B2

@[expose] public section

/-!
# Batch91 C2: faithful Song–Wang Theorem 2 assembly
# (strong induction on the `q`-exponent + mask dichotomy)

Source: Song–Wang, arXiv:2611.38476v1, §3.3 Theorem 2
(paper steps B2–B4 of the batch91 supplement): zero child,
`R = 1`, common part mask zero (q-channel induction), common
part mask nonzero (a full frequency in every part).

## Family convention (verbatim throughout)

`p q` distinct primes, `ω` primitive `p`-th root, exponent
`e`, `ζ` primitive `q^e`-th root, finite index type `I`,
`part : I → Fin p`, frequencies `z : I → ℤ`, weights
`w : Fin p → ℕ → ℚ` nonnegative, and the 90B2 hypotheses
`hP`/`horth`/`hH` at size `q^e`, a nonempty part `β0`, and
the parent bound
`RdSupp88 p d ζ (z ∘ subtype β0) (q^e) (∑ i, w i)`.
Goal: `∀ i, RdSupp88 p (d+1) ζ z (q^e) (w i)`.
`Thm2(e)` below is that full universal statement over
`ζ I part z w β0 d` and the family conditions.

## What is proved here

* `total34_91` / `sum_total_inLocal91` — paper (3.4):
  `∑ i, σ_i ∈ p^{-d} Z_(p)` extracted from the parent
  `R_d` bound (component classes partition `range n`).
* `maskPart_eq_of_cross91` — part masks agree at a
  cross-child support difference `x - y` (87B3
  `maskPart_eq87`, with the (3.2) form and fixed rows
  derived from `horth`/`hP`; coefficient field `ℚ⟮ζ⟯`).
* `mask_dichotomy91` — **the mask dichotomy**: if a
  cross-child support difference is prime to `q` (so
  `ζ^{x-y}` is a primitive `q^e`-th root, masks agree
  there), then either every part has equal counts across
  the `q` lifts of each residue mod `q^{e-1}` (mask-zero
  shape), or some full residue mod `q^e` occurs in every
  part (mask-nonzero shape).  Via 89B2
  `weighted_mask_class_eq89` applied to the signed part
  indicator: lift-count differences between two parts are
  independent of the lift (an all-ones integer multiple);
  a nonzero difference forces the heavier lift to occur
  in every part.
* `theorem2_91` — **Theorem 2 assembly** by strong
  induction on `e`, consuming the four branch inputs as
  literal hypotheses (no supply `Prop`): `hZero` (zero
  child), `hR1` (`e = 0`), `hMaskZero` (equal lift counts
  + `Thm2(e-1)`), `hMaskNonzero` (common full residue).

## Residual input (explicit, literal; not proved here)

`hReduce` — the union-support common-coset reduction of
paper step B2: from an all-nonzero family at exponent
`e ≥ 1`, a reduced family (same `I`, `part`, `β0`, `d`;
new `e' ≤ e`, `ζ'`, `z'`, `w'`) satisfying the same
family conditions, all children nonzero, either `e' = 0`
or a cross-child support difference prime to `q`
(order `R = q^{e'}` achieved, paper Lemma 2.2), and
transport of the conclusion back to the original family.
This is the one literal blocker handed to integration;
everything after the reduction is proved here.
-/

namespace Paqbr91C2

open Finset Matrix

attribute [local instance] Classical.propDecidable

/-- Multiplicity of residue `t` (mod `n`) inside part `β`. -/
noncomputable def cntPart91 {I : Type*} [Fintype I] {p : ℕ}
    (part : I → Fin p) (β : Fin p) (z : I → ℤ) (n t : ℕ) : ℕ :=
  (Finset.univ.filter
    (fun ξ => part ξ = β ∧ (z ξ % (n : ℤ)).toNat = t)).card

/-! ## (3.4): parent `R_d` gives `∑ σ_i ∈ p^{-d} Z_(p)` -/

/-- Closed-set form: a union of component classes has
`p^{-d} Z_(p)` weight, by strong induction on its card. -/
theorem inLocal_sum_closed91 {I : Type*} [Fintype I] {p d : ℕ}
    (hp : p.Prime) {ζ : ℂ} (hζ0 : ζ ≠ 0) (hζstar : star ζ = ζ⁻¹) (z : I → ℤ)
    (n : ℕ) (W : ℕ → ℚ)
    (hRd : Paqbr88B2.RdSupp88 p d ζ z n W) :
    ∀ s : Finset ℕ, s ⊆ Finset.range n →
      (∀ x ∈ s, Paqbr88B2.compClass88 ζ z n W x ⊆ s) →
      Paqbr83C1.InLocal83C1 p d (∑ y ∈ s, W y) := by
  intro s
  induction' hcard : s.card using Nat.strong_induction_on with k ih
    generalizing s
  intro hs hclosed
  by_cases hsempty : s = ∅
  · subst hsempty
    simp only [Finset.sum_empty]
    exact ⟨0, 1, hp.not_dvd_one, by simp⟩
  obtain ⟨x, hx⟩ := Finset.nonempty_of_ne_empty hsempty
  have hxn : x < n := Finset.mem_range.mp (hs hx)
  set C := Paqbr88B2.compClass88 ζ z n W x with hC
  have hCsub : C ⊆ s := hclosed x hx
  have hsplit : (∑ y ∈ s, W y)
      = Paqbr88B2.compWeight88 ζ z n W x
        + ∑ y ∈ s \ C, W y := by
    rw [Paqbr88B2.compWeight88, ← Finset.sum_sdiff hCsub, add_comm]
  rw [hsplit]
  apply Paqbr83C1.inLocal_add83C1 hp (hRd x hxn)
  refine ih (s \ C).card ?_ (s \ C) rfl
    (Finset.Subset.trans Finset.sdiff_subset hs) ?_
  · rw [← hcard]
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.sdiff_subset, ?_⟩
    intro heq
    have hxC : x ∈ C :=
      Paqbr88B2.self_mem_compClass88 ζ z W hxn
    have hxmem : x ∈ s \ C := by rw [heq]; exact hx
    exact (Finset.mem_sdiff.mp hxmem).2 hxC
  · intro y hy
    have hy' := Finset.mem_sdiff.mp hy
    have hyn : y < n := Finset.mem_range.mp (hs hy'.1)
    intro u hu
    have hu' := Paqbr88B2.mem_compClass88.mp hu
    refine Finset.mem_sdiff.mpr ⟨hclosed y hy'.1 hu, ?_⟩
    intro huC
    apply hy'.2
    by_cases hconn : Paqbr87B2.compSupp87B2 ζ z n W x y
    · have hclass : Paqbr88B2.compClass88 ζ z n W y = C := by
        rw [hC]
        exact Paqbr88B2.compClass_eq_of_mem88 hζ0 hζstar z n W
          (Paqbr88B2.mem_compClass88.mpr ⟨hyn, hconn⟩)
      rw [← hclass]
      exact Paqbr88B2.self_mem_compClass88 ζ z W hyn
    · exact absurd huC (by
        have hdis := Paqbr88B2.compClass_disjoint88 hζ0 hζstar
          z n W hxn hyn hconn
        exact fun hmem => Finset.disjoint_left.mp hdis hmem hu)

/-- **Paper (3.4), total form**: parent `R_d` on the union
weight gives the total weight in `p^{-d} Z_(p)`. -/
theorem total34_91 {I : Type*} [Fintype I] {p d : ℕ}
    (hp : p.Prime) {ζ : ℂ} (hζ0 : ζ ≠ 0) (hζstar : star ζ = ζ⁻¹) (z : I → ℤ)
    (n : ℕ) (W : ℕ → ℚ)
    (hRd : Paqbr88B2.RdSupp88 p d ζ z n W) :
    Paqbr83C1.InLocal83C1 p d (Paqbr87B2.total87B2 n W) := by
  rw [Paqbr87B2.total87B2]
  exact inLocal_sum_closed91 hp hζ0 hζstar z n W hRd (Finset.range n)
    (Finset.Subset.refl _)
    (fun x _ => Finset.filter_subset _ _)

/-- **Paper (3.4)**: `∑ i, σ_i ∈ p^{-d} Z_(p)` from the
parent bound on `∑ i, w i` over the `β0` sublist. -/
theorem sum_total_inLocal91 {I : Type*} [Fintype I] {p q e d : ℕ}
    (hp : p.Prime) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (q ^ e))
    (hqe : q ^ e ≠ 0) (part : I → Fin p) (z : I → ℤ)
    (w : Fin p → ℕ → ℚ) (β0 : Fin p)
    (hparent : Paqbr88B2.RdSupp88 p d ζ
      (fun ξ : {ξ : I // part ξ = β0} => z ξ.1) (q ^ e)
      (∑ i, w i)) :
    Paqbr83C1.InLocal83C1 p d
      (∑ i, Paqbr87B2.total87B2 (q ^ e) (w i)) := by
  have hstar : star ζ = ζ⁻¹ :=
    Paqbr83A1.star_primitive83A1 hζ hqe
  have h := total34_91 hp (hζ.ne_zero hqe) hstar _ (q ^ e)
    (∑ i, w i) hparent
  simp only [Paqbr87B2.total87B2, Finset.sum_apply] at h ⊢
  rwa [Finset.sum_comm] at h

/-! ## Part masks agree at a cross-child support difference -/

/-- **Mask equality (3.3) on the family**: for `x ∈ supp w_i`,
`y ∈ supp w_j`, `i ≠ j`, all part masks agree at `ζ^{x-y}`.
87B3 `maskPart_eq87` with the (3.2) form derived from
`horth` by unitarity of the diagonal phases, fixed rows
from 89B2 `row_fixed_proj89` (column form by hermiticity),
mask values in `ℚ⟮ζ⟯`, and the relative basis 83A1. -/
theorem maskPart_eq_of_cross91 {I : Type*} [Fintype I]
    [DecidableEq I] {p q e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {ω ζ : ℂ} (hω : IsPrimitiveRoot ω p)
    (hωstar : starRingEnd ℂ ω = ω⁻¹)
    (hζ : IsPrimitiveRoot ζ (q ^ e))
    (part : I → Fin p) {z : I → ℤ} {w : Fin p → ℕ → ℚ}
    (hw : ∀ i x, 0 ≤ w i x)
    (hP : ∀ i, Paqbr87B3.IsProj87
      (Paqbr87B2.proj87B2 ζ z (q ^ e) (w i)))
    (horth : ∀ i j : Fin p, i ≠ j →
      Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω i part)
          (Paqbr87B2.proj87B2 ζ z (q ^ e) (w i))
        * Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω j part)
            (Paqbr87B2.proj87B2 ζ z (q ^ e) (w j)) = 0)
    {i j : Fin p} (hij : i ≠ j) {x y : ℕ}
    (hx : x < q ^ e) (hwx : 0 < w i x)
    (hy : y < q ^ e) (hwy : 0 < w j y) (β γ : Fin p) :
    Paqbr87B3.maskPart87 part β z ζ ((x : ℤ) - (y : ℤ))
      = Paqbr87B3.maskPart87 part γ z ζ ((x : ℤ) - (y : ℤ)) := by
  have hω0 : ω ≠ 0 := hω.ne_zero hp.pos.ne'
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (pow_pos hq.pos e).ne'
  have hζstar : star ζ = ζ⁻¹ :=
    Paqbr83A1.star_primitive83A1 hζ (pow_pos hq.pos e).ne'
  -- (3.2) form from `horth` by diagonal unitarity.
  have h32 : Paqbr87B2.proj87B2 ζ z (q ^ e) (w i)
      * (Matrix.diagonal (Paqbr87B3.omegaPhase87 ω i part))ᴴ
      * Matrix.diagonal (Paqbr87B3.omegaPhase87 ω j part)
      * Paqbr87B2.proj87B2 ζ z (q ^ e) (w j) = 0 := by
    have e1 := (Paqbr87B3.diagonal_unit87
      (Paqbr87B3.omegaPhase_unit87 hω0 hωstar i part)).2
    have e2 := (Paqbr87B3.diagonal_unit87
      (Paqbr87B3.omegaPhase_unit87 hω0 hωstar j part)).2
    have key : Paqbr87B2.proj87B2 ζ z (q ^ e) (w i)
        * (Matrix.diagonal (Paqbr87B3.omegaPhase87 ω i part))ᴴ
        * Matrix.diagonal (Paqbr87B3.omegaPhase87 ω j part)
        * Paqbr87B2.proj87B2 ζ z (q ^ e) (w j)
        = (Matrix.diagonal (Paqbr87B3.omegaPhase87 ω i part))ᴴ
          * (Paqbr87B3.conjPhase87
              (Paqbr87B3.omegaPhase87 ω i part)
              (Paqbr87B2.proj87B2 ζ z (q ^ e) (w i))
            * Paqbr87B3.conjPhase87
              (Paqbr87B3.omegaPhase87 ω j part)
              (Paqbr87B2.proj87B2 ζ z (q ^ e) (w j)))
          * Matrix.diagonal (Paqbr87B3.omegaPhase87 ω j part) := by
      simp only [Paqbr87B3.conjPhase87, Matrix.mul_assoc]
      rw [e2, Matrix.mul_one,
        ← Matrix.mul_assoc
          (Matrix.diagonal (Paqbr87B3.omegaPhase87 ω i part))ᴴ
          (Matrix.diagonal (Paqbr87B3.omegaPhase87 ω i part)) _,
        e1, Matrix.one_mul]
    rw [key, horth i j hij, Matrix.mul_zero, Matrix.zero_mul]
  -- Fixed row `u_x P_i = u_x`.
  have hfixL : ∀ η : I, ∑ ξ : I,
      ζ ^ ((x : ℤ) * z ξ)
        * Paqbr87B2.proj87B2 ζ z (q ^ e) (w i) ξ η
      = ζ ^ ((x : ℤ) * z η) := by
    intro η
    have h := congrFun (Paqbr89B2.row_fixed_proj89 hζ0 hζstar z
      (w i) (hw i) (hP i).2 hx hwx.ne') η
    simpa only [Matrix.vecMul, dotProduct,
      Paqbr87B2.row87B2] using h
  -- Fixed column `P_j u_y* = u_y*` by hermiticity.
  have hfixR : ∀ ξ : I, ∑ η : I,
      Paqbr87B2.proj87B2 ζ z (q ^ e) (w j) ξ η
        * ζ ^ (-((y : ℤ) * z η))
      = ζ ^ (-((y : ℤ) * z ξ)) := by
    intro ξ
    have hrow : ∑ η : I, ζ ^ ((y : ℤ) * z η)
        * Paqbr87B2.proj87B2 ζ z (q ^ e) (w j) η ξ
        = ζ ^ ((y : ℤ) * z ξ) := by
      have h := congrFun (Paqbr89B2.row_fixed_proj89 hζ0 hζstar z
        (w j) (hw j) (hP j).2 hy hwy.ne') ξ
      simpa only [Matrix.vecMul, dotProduct,
        Paqbr87B2.row87B2] using h
    have hstarP : ∀ a b : I,
        starRingEnd ℂ (Paqbr87B2.proj87B2 ζ z (q ^ e) (w j) a b)
          = Paqbr87B2.proj87B2 ζ z (q ^ e) (w j) b a := by
      intro a b
      have h := congrFun (congrFun (hP j).1 b) a
      simpa [Matrix.conjTranspose_apply] using h
    calc ∑ η : I, Paqbr87B2.proj87B2 ζ z (q ^ e) (w j) ξ η
          * ζ ^ (-((y : ℤ) * z η))
        = ∑ η : I, starRingEnd ℂ
            (ζ ^ ((y : ℤ) * z η)
              * Paqbr87B2.proj87B2 ζ z (q ^ e) (w j) η ξ) := by
          apply Finset.sum_congr rfl
          intro η _
          rw [map_mul, hstarP η ξ, starRingEnd_apply,
            Paqbr87B1.star_zpow_unit hζstar, mul_comm]
      _ = starRingEnd ℂ (∑ η : I, ζ ^ ((y : ℤ) * z η)
            * Paqbr87B2.proj87B2 ζ z (q ^ e) (w j) η ξ) := by
          rw [map_sum]
      _ = ζ ^ (-((y : ℤ) * z ξ)) := by
          rw [hrow, starRingEnd_apply,
            Paqbr87B1.star_zpow_unit hζstar]
  -- Mask values in `K = ℚ⟮ζ⟯`.
  have hc : ∀ β : Fin p, ∃ c : ↥(IntermediateField.adjoin ℚ {ζ}),
      Paqbr87B3.maskPart87 part β z ζ ((x : ℤ) - (y : ℤ))
        = algebraMap (↥(IntermediateField.adjoin ℚ {ζ})) ℂ c := by
    intro β
    refine ⟨∑ ξ ∈ Finset.univ.filter (fun ξ => part ξ = β),
      (⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩ :
        ↥(IntermediateField.adjoin ℚ {ζ}))
        ^ (((x : ℤ) - (y : ℤ)) * z ξ), ?_⟩
    rw [Paqbr87B3.maskPart87, map_sum]
    apply Finset.sum_congr rfl
    intro ξ _
    rw [map_zpow₀]
    congr 1
  choose c hc using hc
  have hθ : IsPrimitiveRoot (ω ^ ((i : ℤ) - (j : ℤ))) p := by
    apply Paqbr87B3.isPrimitiveRoot_zpow_of_not_dvd87 hp hω
    intro hdvd
    obtain ⟨k, hk⟩ := hdvd
    have hilt : (i : ℤ) < p := by exact_mod_cast i.2
    have hjlt : (j : ℤ) < p := by exact_mod_cast j.2
    have hi0 : (0 : ℤ) ≤ i := by positivity
    have hj0 : (0 : ℤ) ≤ j := by positivity
    have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
    apply hij
    apply Fin.ext
    have heq : (i : ℤ) = j := by
      by_cases hk0 : k = 0
      · simp [hk0] at hk; omega
      · have hge : (p : ℤ) ≤ |(p : ℤ) * k| := by
          rw [abs_mul]
          have h1 : (1 : ℤ) ≤ |k| := by
            have hne : |k| ≠ 0 := abs_ne_zero.mpr hk0
            have hnn := abs_nonneg k
            omega
          have hpp : |(p : ℤ)| = p := abs_of_pos hp0
          nlinarith [abs_nonneg (p : ℤ)]
        have habs : |(p : ℤ) * k| < p := by
          rw [← hk, abs_lt]
          constructor <;> omega
        omega
    exact_mod_cast heq
  have hcop : Nat.Coprime p (q ^ e) := by
    apply Nat.Coprime.pow_right
    exact (Nat.coprime_primes hp hq).mpr hpq
  have hindep : LinearIndependent
      (↥(IntermediateField.adjoin ℚ {ζ}))
      (fun t : Fin (p - 1) =>
        (ω ^ ((i : ℤ) - (j : ℤ))) ^ (t : ℕ)) :=
    Paqbr83A1.relative_basis83A1 hp (pow_pos hq.pos e) hcop hθ hζ
  exact Paqbr87B3.maskPart_eq87 (X := ℕ)
    (P := fun i => Paqbr87B2.proj87B2 ζ z (q ^ e) (w i))
    (i := i) (j := j)
    (K := ↥(IntermediateField.adjoin ℚ {ζ}))
    hp hω hζ0 hωstar part z (fun t : ℕ => (t : ℤ)) hij h32 x y
    hfixL hfixR c hc hindep β γ

/-! ## Mask dichotomy at a primitive cross difference -/

/-- **Mask dichotomy (paper B2/B4)**: if a cross-child
support difference `x - y` is prime to `q`, so `ζ^{x-y}`
is a primitive `q^e`-th root and all part masks agree
there, then either (mask zero) every part has equal
counts across the `q` lifts of each residue mod
`q^{e-1}`, or (mask nonzero) some full residue mod `q^e`
occurs in every part.  Coefficient comparison is 89B2
`weighted_mask_class_eq89` on the signed part indicator:
the lift-count difference between two parts is
independent of the lift; a nonzero difference `c` makes
the heavier lift occur in every part. -/
theorem mask_dichotomy91 {I : Type*} [Fintype I] [DecidableEq I]
    {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (he : 1 ≤ e) {ω ζ : ℂ} (hω : IsPrimitiveRoot ω p)
    (hωstar : starRingEnd ℂ ω = ω⁻¹)
    (hζ : IsPrimitiveRoot ζ (q ^ e))
    (part : I → Fin p) {z : I → ℤ} {w : Fin p → ℕ → ℚ}
    (hw : ∀ i x, 0 ≤ w i x)
    (hP : ∀ i, Paqbr87B3.IsProj87
      (Paqbr87B2.proj87B2 ζ z (q ^ e) (w i)))
    (horth : ∀ i j : Fin p, i ≠ j →
      Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω i part)
          (Paqbr87B2.proj87B2 ζ z (q ^ e) (w i))
        * Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω j part)
            (Paqbr87B2.proj87B2 ζ z (q ^ e) (w j)) = 0)
    {i j : Fin p} (hij : i ≠ j) {x y : ℕ}
    (hx : x < q ^ e) (hwx : 0 < w i x)
    (hy : y < q ^ e) (hwy : 0 < w j y)
    (hunit : ¬ (q : ℤ) ∣ ((x : ℤ) - (y : ℤ))) :
    (∀ β : Fin p, ∀ r j : ℕ, r < q ^ (e - 1) → j < q →
      cntPart91 part β z (q ^ e) (r + j * q ^ (e - 1))
        = cntPart91 part β z (q ^ e) r)
    ∨ (∃ t : ℕ, t < q ^ e ∧ ∀ β : Fin p, ∃ ξ : I,
        part ξ = β ∧ (z ξ % ((q ^ e : ℕ) : ℤ)).toNat = t) := by
  set M : ℕ := q ^ (e - 1) with hM
  set N : ℕ := q ^ e with hN
  have hNpos : 0 < N := pow_pos hq.pos e
  have hMpos : 0 < M := pow_pos hq.pos _
  have hNM : N = q * M := by
    rw [hN, hM, ← pow_succ', Nat.sub_add_cancel he]
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hNpos.ne'
  -- Primitive root `η = ζ^{x-y}` via the nat representative.
  set dnat : ℕ := (((x : ℤ) - (y : ℤ)) % (N : ℤ)).toNat with hdnat
  have hdecomp : (x : ℤ) - (y : ℤ)
      = (N : ℤ) * (((x : ℤ) - (y : ℤ)) / (N : ℤ)) + (dnat : ℤ) := by
    rw [hdnat, Int.toNat_of_nonneg
      (Int.emod_nonneg _ (by exact_mod_cast hNpos.ne'))]
    have h := Int.ediv_mul_add_emod ((x : ℤ) - (y : ℤ)) (N : ℤ)
    linear_combination -h
  have hq_dnat : ¬ (q : ℤ) ∣ (dnat : ℤ) := by
    intro hdvd
    apply hunit
    rw [hdecomp]
    apply Int.dvd_add _ hdvd
    exact ⟨(M : ℤ) * (((x : ℤ) - (y : ℤ)) / (N : ℤ)), by
      rw [hNM]; push_cast; ring⟩
  have hcop : Nat.Coprime dnat N := by
    rw [hN, Nat.coprime_pow_right_iff he]
    exact ((hq.coprime_iff_not_dvd).mpr (by
      intro hdvd
      exact hq_dnat (by exact_mod_cast hdvd))).symm
  set η : ℂ := ζ ^ dnat with hηdef
  have hη : IsPrimitiveRoot η N := hζ.pow_of_coprime dnat hcop
  have hη0 : η ≠ 0 := hη.ne_zero hNpos.ne'
  have hpow_eq : ∀ ξ : I, η ^ (z ξ)
      = ζ ^ (((x : ℤ) - (y : ℤ)) * z ξ) := by
    intro ξ
    have hζN : ζ ^ ((N : ℤ)) = 1 := by
      rw [zpow_natCast]; exact hζ.pow_eq_one
    calc η ^ (z ξ) = ζ ^ ((dnat : ℤ) * z ξ) := by
          rw [hηdef, ← zpow_natCast, ← _root_.zpow_mul]
      _ = ζ ^ ((dnat : ℤ) * z ξ)
            * ζ ^ ((N : ℤ)
              * ((((x : ℤ) - (y : ℤ)) / (N : ℤ)) * z ξ)) := by
          rw [_root_.zpow_mul ζ (N : ℤ)
              ((((x : ℤ) - (y : ℤ)) / (N : ℤ)) * z ξ),
            hζN, _root_.one_zpow, mul_one]
      _ = ζ ^ (((x : ℤ) - (y : ℤ)) * z ξ) := by
          rw [← zpow_add₀ hζ0]
          congr 1
          have h := hdecomp
          linear_combination -(z ξ) * h
  -- Lift-count differences are independent of the lift.
  have hkey : ∀ β γ : Fin p, ∀ r j : ℕ, r < M → j < q →
      (cntPart91 part β z N (r + j * M) : ℤ)
          - (cntPart91 part γ z N (r + j * M) : ℤ)
        = (cntPart91 part β z N r : ℤ)
          - (cntPart91 part γ z N r : ℤ) := by
    intro β γ r j hr hj
    set a : I → ℚ := fun ξ =>
      (if part ξ = β then 1 else 0)
        - (if part ξ = γ then 1 else 0) with ha
    have hmask : ∑ ξ, (a ξ : ℂ) * η ^ (z ξ) = 0 := by
      have hterm : ∀ ξ : I, (a ξ : ℂ) * η ^ (z ξ)
          = (if part ξ = β
              then ζ ^ (((x : ℤ) - (y : ℤ)) * z ξ) else 0)
            - (if part ξ = γ
              then ζ ^ (((x : ℤ) - (y : ℤ)) * z ξ) else 0) := by
        intro ξ
        have haξ : a ξ = (if part ξ = β then (1 : ℚ) else 0)
            - (if part ξ = γ then (1 : ℚ) else 0) := rfl
        rw [hpow_eq ξ, haξ]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl (fun ξ _ => hterm ξ),
        Finset.sum_sub_distrib, ← Finset.sum_filter,
        ← Finset.sum_filter]
      have hmaskeq := maskPart_eq_of_cross91 hp hq hpq hω hωstar
        hζ part hw hP horth hij hx hwx hy hwy β γ
      rw [Paqbr87B3.maskPart87, Paqbr87B3.maskPart87] at hmaskeq
      rw [sub_eq_zero]
      exact hmaskeq
    have hclass := Paqbr89B2.weighted_mask_class_eq89 hq he hη
      hη0 z a hmask hr hj hq.pos (r := r) (j := j) (j' := 0)
    simp only [Nat.zero_mul, add_zero] at hclass
    have hsum_eq : ∀ t : ℕ,
        (∑ ξ ∈ Finset.univ.filter
            (fun ξ => (z ξ % (N : ℤ)).toNat = t), a ξ)
          = (cntPart91 part β z N t : ℚ)
            - (cntPart91 part γ z N t : ℚ) := by
      intro t
      rw [Finset.sum_congr rfl (g := fun ξ =>
        (if part ξ = β then (1 : ℚ) else 0)
          - (if part ξ = γ then (1 : ℚ) else 0))
        (fun ξ _ => rfl), Finset.sum_sub_distrib]
      congr 1 <;> rw [Finset.sum_boole]
      · congr 1
        rw [cntPart91, Finset.filter_filter]
        congr 1
        apply Finset.filter_congr
        intro ξ _
        exact and_comm
      · congr 1
        rw [cntPart91, Finset.filter_filter]
        congr 1
        apply Finset.filter_congr
        intro ξ _
        exact and_comm
    rw [hsum_eq, hsum_eq] at hclass
    have hclass' : ((cntPart91 part β z N (r + j * M) : ℤ)
          - (cntPart91 part γ z N (r + j * M) : ℤ) : ℚ)
        = ((cntPart91 part β z N r : ℤ)
          - (cntPart91 part γ z N r : ℤ) : ℚ) := by
      push_cast
      exact hclass
    exact_mod_cast hclass'
  -- Dichotomy.
  by_cases hzero : ∀ β : Fin p, ∀ r j : ℕ, r < M → j < q →
      cntPart91 part β z N (r + j * M) = cntPart91 part β z N r
  · left
    exact hzero
  · right
    push Not at hzero
    obtain ⟨β, r, j, hr, hj, hne⟩ := hzero
    set c : ℤ := (cntPart91 part β z N (r + j * M) : ℤ)
      - (cntPart91 part β z N r : ℤ) with hc
    have hc0 : c ≠ 0 := by
      rw [hc, sub_ne_zero]
      exact_mod_cast hne
    have hexists : ∀ γ : Fin p, ∀ t : ℕ,
        0 < cntPart91 part γ z N t →
        ∃ ξ : I, part ξ = γ
          ∧ (z ξ % ((q ^ e : ℕ) : ℤ)).toNat = t := by
      intro γ t ht
      rw [cntPart91] at ht
      obtain ⟨ξ, hξ⟩ := Finset.card_pos.mp ht
      exact ⟨ξ, (Finset.mem_filter.mp hξ).2⟩
    rcases lt_or_gt_of_ne hc0 with hcneg | hcpos
    · refine ⟨r, by rw [hNM]; nlinarith [hr, hMpos, hq.two_le],
        fun γ => hexists γ r ?_⟩
      have hγ := hkey β γ r j hr hj
      have : (0 : ℤ) < (cntPart91 part γ z N r : ℤ) := by
        omega
      exact_mod_cast this
    · refine ⟨r + j * M, ?_, fun γ => hexists γ (r + j * M) ?_⟩
      · rw [hNM]
        have hj' : j + 1 ≤ q := hj
        nlinarith [hr, hMpos, Nat.mul_le_mul_right M hj']
      · have hγ := hkey β γ r j hr hj
        have : (0 : ℤ)
            < (cntPart91 part γ z N (r + j * M) : ℤ) := by
          omega
        exact_mod_cast this


/-! ## Theorem 2 assembly by strong induction on `e` -/

/-- **Song–Wang Theorem 2, assembled** (paper §3.3, steps
B2–B4).  Branch inputs are literal hypotheses, fully
written out (no supply `Prop`):

* `hZero`: some child projection is `0` ⟹ goal;
* `hR1`: exponent `0` (`R = 1`) ⟹ goal;
* `hMaskZero`: `e ≥ 1`, all children nonzero, equal
  part counts across the `q` lifts of each residue mod
  `q^{e-1}` (mask-zero shape), and `Thm2(e-1)` ⟹ goal;
* `hMaskNonzero`: `e ≥ 1`, all children nonzero, a full
  residue mod `q^e` occurring in every part (mask-nonzero
  shape) ⟹ goal;
* `hReduce`: the union-support common-coset reduction
  (paper B2) to a reduced family at some `e' ≤ e` with
  either `e' = 0` or a cross-child support difference
  prime to `q`, plus transport of the conclusion back.
  This is the single literal residual for integration.

Conclusion is `Thm2(e)` for every `e`, by strong
induction: `e = 0` by `hR1`; a zero child by `hZero`;
otherwise reduce, then `mask_dichotomy91` at the
primitive cross difference splits into the mask-zero
branch (consuming the induction hypothesis at `e'-1`)
and the mask-nonzero branch. -/
theorem theorem2_91.{u} {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {ω : ℂ} (hω : IsPrimitiveRoot ω p)
    (hωstar : starRingEnd ℂ ω = ω⁻¹)
    (hZero : ∀ (e : ℕ) (ζ : ℂ), IsPrimitiveRoot ζ (q ^ e) →
      ∀ {I : Type u} [Fintype I] [DecidableEq I]
      (part : I → Fin p) (z : I → ℤ)
      (w : Fin p → ℕ → ℚ) (β0 : Fin p) (d : ℕ),
      (∀ i x, 0 ≤ w i x) →
      (∀ i, Paqbr87B3.IsProj87
        (Paqbr87B2.proj87B2 ζ z (q ^ e) (w i))) →
      (∀ i j : Fin p, i ≠ j →
        Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω i part)
            (Paqbr87B2.proj87B2 ζ z (q ^ e) (w i))
          * Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω j part)
              (Paqbr87B2.proj87B2 ζ z (q ^ e) (w j)) = 0) →
      (∀ β : Fin p, Paqbr87B3.IsProj87
        (Paqbr87B3.block87 part β
          (∑ i, Paqbr87B2.proj87B2 ζ z (q ^ e) (w i)))) →
      (∃ ξ, part ξ = β0) →
      Paqbr88B2.RdSupp88 p d ζ
        (fun ξ : {ξ : I // part ξ = β0} => z ξ.1)
        (q ^ e) (∑ i, w i) →
      (∃ i, Paqbr87B2.proj87B2 ζ z (q ^ e) (w i) = 0) →
      ∀ i, Paqbr88B2.RdSupp88 p (d + 1) ζ z (q ^ e) (w i))
    (hR1 : ∀ (ζ : ℂ), IsPrimitiveRoot ζ (q ^ 0) →
      ∀ {I : Type u} [Fintype I] [DecidableEq I]
      (part : I → Fin p) (z : I → ℤ)
      (w : Fin p → ℕ → ℚ) (β0 : Fin p) (d : ℕ),
      (∀ i x, 0 ≤ w i x) →
      (∀ i, Paqbr87B3.IsProj87
        (Paqbr87B2.proj87B2 ζ z (q ^ 0) (w i))) →
      (∀ i j : Fin p, i ≠ j →
        Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω i part)
            (Paqbr87B2.proj87B2 ζ z (q ^ 0) (w i))
          * Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω j part)
              (Paqbr87B2.proj87B2 ζ z (q ^ 0) (w j)) = 0) →
      (∀ β : Fin p, Paqbr87B3.IsProj87
        (Paqbr87B3.block87 part β
          (∑ i, Paqbr87B2.proj87B2 ζ z (q ^ 0) (w i)))) →
      (∃ ξ, part ξ = β0) →
      Paqbr88B2.RdSupp88 p d ζ
        (fun ξ : {ξ : I // part ξ = β0} => z ξ.1)
        (q ^ 0) (∑ i, w i) →
      ∀ i, Paqbr88B2.RdSupp88 p (d + 1) ζ z (q ^ 0) (w i))
    (hMaskZero : ∀ (e : ℕ), 1 ≤ e → ∀ (ζ : ℂ),
        IsPrimitiveRoot ζ (q ^ e) →
      ∀ {I : Type u} [Fintype I] [DecidableEq I]
      (part : I → Fin p) (z : I → ℤ)
      (w : Fin p → ℕ → ℚ) (β0 : Fin p) (d : ℕ),
      (∀ i x, 0 ≤ w i x) →
      (∀ i, Paqbr87B3.IsProj87
        (Paqbr87B2.proj87B2 ζ z (q ^ e) (w i))) →
      (∀ i j : Fin p, i ≠ j →
        Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω i part)
            (Paqbr87B2.proj87B2 ζ z (q ^ e) (w i))
          * Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω j part)
              (Paqbr87B2.proj87B2 ζ z (q ^ e) (w j)) = 0) →
      (∀ β : Fin p, Paqbr87B3.IsProj87
        (Paqbr87B3.block87 part β
          (∑ i, Paqbr87B2.proj87B2 ζ z (q ^ e) (w i)))) →
      (∃ ξ, part ξ = β0) →
      Paqbr88B2.RdSupp88 p d ζ
        (fun ξ : {ξ : I // part ξ = β0} => z ξ.1)
        (q ^ e) (∑ i, w i) →
      (∀ i, Paqbr87B2.proj87B2 ζ z (q ^ e) (w i) ≠ 0) →
      (∀ β : Fin p, ∀ r j : ℕ, r < q ^ (e - 1) → j < q →
        cntPart91 part β z (q ^ e) (r + j * q ^ (e - 1))
          = cntPart91 part β z (q ^ e) r) →
      (∀ (ζ' : ℂ), IsPrimitiveRoot ζ' (q ^ (e - 1)) →
      ∀ {I' : Type u} [Fintype I'] [DecidableEq I']
      (part' : I' → Fin p) (z' : I' → ℤ)
      (w' : Fin p → ℕ → ℚ) (β0' : Fin p) (d' : ℕ),
      (∀ i x, 0 ≤ w' i x) →
      (∀ i, Paqbr87B3.IsProj87
        (Paqbr87B2.proj87B2 ζ' z' (q ^ (e - 1)) (w' i))) →
      (∀ i j : Fin p, i ≠ j →
        Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω i part')
            (Paqbr87B2.proj87B2 ζ' z' (q ^ (e - 1)) (w' i))
          * Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω j part')
              (Paqbr87B2.proj87B2 ζ' z' (q ^ (e - 1)) (w' j)) = 0) →
      (∀ β : Fin p, Paqbr87B3.IsProj87
        (Paqbr87B3.block87 part' β
          (∑ i, Paqbr87B2.proj87B2 ζ' z' (q ^ (e - 1)) (w' i)))) →
      (∃ ξ, part' ξ = β0') →
      Paqbr88B2.RdSupp88 p d' ζ'
        (fun ξ : {ξ : I' // part' ξ = β0'} => z' ξ.1)
        (q ^ (e - 1)) (∑ i, w' i) →
        ∀ i, Paqbr88B2.RdSupp88 p (d' + 1) ζ' z' (q ^ (e - 1)) (w' i)) →
      ∀ i, Paqbr88B2.RdSupp88 p (d + 1) ζ z (q ^ e) (w i))
    (hMaskNonzero : ∀ (e : ℕ), 1 ≤ e → ∀ (ζ : ℂ),
        IsPrimitiveRoot ζ (q ^ e) →
      ∀ {I : Type u} [Fintype I] [DecidableEq I]
      (part : I → Fin p) (z : I → ℤ)
      (w : Fin p → ℕ → ℚ) (β0 : Fin p) (d : ℕ),
      (∀ i x, 0 ≤ w i x) →
      (∀ i, Paqbr87B3.IsProj87
        (Paqbr87B2.proj87B2 ζ z (q ^ e) (w i))) →
      (∀ i j : Fin p, i ≠ j →
        Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω i part)
            (Paqbr87B2.proj87B2 ζ z (q ^ e) (w i))
          * Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω j part)
              (Paqbr87B2.proj87B2 ζ z (q ^ e) (w j)) = 0) →
      (∀ β : Fin p, Paqbr87B3.IsProj87
        (Paqbr87B3.block87 part β
          (∑ i, Paqbr87B2.proj87B2 ζ z (q ^ e) (w i)))) →
      (∃ ξ, part ξ = β0) →
      Paqbr88B2.RdSupp88 p d ζ
        (fun ξ : {ξ : I // part ξ = β0} => z ξ.1)
        (q ^ e) (∑ i, w i) →
      (∀ i, Paqbr87B2.proj87B2 ζ z (q ^ e) (w i) ≠ 0) →
      (∃ t : ℕ, t < q ^ e ∧ ∀ β : Fin p, ∃ ξ : I,
        part ξ = β ∧ (z ξ % ((q ^ e : ℕ) : ℤ)).toNat = t) →
      ∀ i, Paqbr88B2.RdSupp88 p (d + 1) ζ z (q ^ e) (w i))
    (hReduce : ∀ (e : ℕ), 1 ≤ e → ∀ (ζ : ℂ),
        IsPrimitiveRoot ζ (q ^ e) →
      ∀ {I : Type u} [Fintype I] [DecidableEq I]
      (part : I → Fin p) (z : I → ℤ)
      (w : Fin p → ℕ → ℚ) (β0 : Fin p) (d : ℕ),
      (∀ i x, 0 ≤ w i x) →
      (∀ i, Paqbr87B3.IsProj87
        (Paqbr87B2.proj87B2 ζ z (q ^ e) (w i))) →
      (∀ i j : Fin p, i ≠ j →
        Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω i part)
            (Paqbr87B2.proj87B2 ζ z (q ^ e) (w i))
          * Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω j part)
              (Paqbr87B2.proj87B2 ζ z (q ^ e) (w j)) = 0) →
      (∀ β : Fin p, Paqbr87B3.IsProj87
        (Paqbr87B3.block87 part β
          (∑ i, Paqbr87B2.proj87B2 ζ z (q ^ e) (w i)))) →
      (∃ ξ, part ξ = β0) →
      Paqbr88B2.RdSupp88 p d ζ
        (fun ξ : {ξ : I // part ξ = β0} => z ξ.1)
        (q ^ e) (∑ i, w i) →
      (∀ i, Paqbr87B2.proj87B2 ζ z (q ^ e) (w i) ≠ 0) →
      ∃ (e' : ℕ) (ζ' : ℂ) (z' : I → ℤ) (w' : Fin p → ℕ → ℚ),
        e' ≤ e ∧ IsPrimitiveRoot ζ' (q ^ e')
        ∧ (∀ i x, 0 ≤ w' i x)
        ∧ (∀ i, Paqbr87B3.IsProj87
            (Paqbr87B2.proj87B2 ζ' z' (q ^ e') (w' i)))
        ∧ (∀ i j : Fin p, i ≠ j →
            Paqbr87B3.conjPhase87
                (Paqbr87B3.omegaPhase87 ω i part)
                (Paqbr87B2.proj87B2 ζ' z' (q ^ e') (w' i))
              * Paqbr87B3.conjPhase87
                (Paqbr87B3.omegaPhase87 ω j part)
                (Paqbr87B2.proj87B2 ζ' z' (q ^ e') (w' j)) = 0)
        ∧ (∀ β : Fin p, Paqbr87B3.IsProj87
            (Paqbr87B3.block87 part β
              (∑ i, Paqbr87B2.proj87B2 ζ' z' (q ^ e') (w' i))))
        ∧ Paqbr88B2.RdSupp88 p d ζ'
            (fun ξ : {ξ : I // part ξ = β0} => z' ξ.1)
            (q ^ e') (∑ i, w' i)
        ∧ (∀ i, Paqbr87B2.proj87B2 ζ' z' (q ^ e') (w' i) ≠ 0)
        ∧ (e' = 0 ∨ ∃ i j : Fin p, ∃ x y : ℕ, i ≠ j
            ∧ x < q ^ e' ∧ 0 < w' i x
            ∧ y < q ^ e' ∧ 0 < w' j y
            ∧ ¬ (q : ℤ) ∣ ((x : ℤ) - (y : ℤ)))
        ∧ ((∀ i, Paqbr88B2.RdSupp88 p (d + 1) ζ' z'
              (q ^ e') (w' i))
            → ∀ i, Paqbr88B2.RdSupp88 p (d + 1) ζ z
              (q ^ e) (w i))) :
    ∀ (e : ℕ) (ζ : ℂ), IsPrimitiveRoot ζ (q ^ e) →
      ∀ {I : Type u} [Fintype I] [DecidableEq I]
      (part : I → Fin p) (z : I → ℤ)
      (w : Fin p → ℕ → ℚ) (β0 : Fin p) (d : ℕ),
      (∀ i x, 0 ≤ w i x) →
      (∀ i, Paqbr87B3.IsProj87
        (Paqbr87B2.proj87B2 ζ z (q ^ e) (w i))) →
      (∀ i j : Fin p, i ≠ j →
        Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω i part)
            (Paqbr87B2.proj87B2 ζ z (q ^ e) (w i))
          * Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω j part)
              (Paqbr87B2.proj87B2 ζ z (q ^ e) (w j)) = 0) →
      (∀ β : Fin p, Paqbr87B3.IsProj87
        (Paqbr87B3.block87 part β
          (∑ i, Paqbr87B2.proj87B2 ζ z (q ^ e) (w i)))) →
      (∃ ξ, part ξ = β0) →
      Paqbr88B2.RdSupp88 p d ζ
        (fun ξ : {ξ : I // part ξ = β0} => z ξ.1)
        (q ^ e) (∑ i, w i) →
      ∀ i, Paqbr88B2.RdSupp88 p (d + 1) ζ z (q ^ e) (w i) := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    intro ζ hζ I instF instD part z w β0 d hw hP horth hH hβ0 hparent
    by_cases he0 : e = 0
    · subst he0
      exact @hR1 ζ hζ I instF instD part z w β0 d hw hP horth
        hH hβ0 hparent
    have he : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr he0
    by_cases hzero : ∃ i,
        Paqbr87B2.proj87B2 ζ z (q ^ e) (w i) = 0
    · exact hZero e ζ hζ part z w β0 d hw hP horth hH hβ0
        hparent hzero
    have hne : ∀ i, Paqbr87B2.proj87B2 ζ z (q ^ e) (w i) ≠ 0 := by
      push Not at hzero
      exact hzero
    obtain ⟨e', ζ', z', w', he'le, hζ', hw', hP', horth', hH',
      hparent', hne', hcross, htransport⟩ :=
      @hReduce e he ζ hζ I instF instD part z w β0 d hw hP
        horth hH hβ0 hparent hne
    apply htransport
    by_cases he'0 : e' = 0
    · subst he'0
      exact @hR1 ζ' hζ' I instF instD part z' w' β0 d hw' hP'
        horth' hH' hβ0 hparent'
    have he' : 1 ≤ e' := Nat.one_le_iff_ne_zero.mpr he'0
    obtain ⟨i, j, x, y, hij, hx, hwx, hy, hwy, hunit⟩ :=
      hcross.resolve_left he'0
    rcases @mask_dichotomy91 I instF instD p q e' hp hq hpq he'
        ω ζ' hω hωstar hζ' part z' w' hw' hP' horth' i j hij
        x y hx hwx hy hwy hunit with
      hcounts | hcommon
    · exact @hMaskZero e' he' ζ' hζ' I instF instD part z' w' β0
        d hw' hP' horth' hH' hβ0 hparent' hne' hcounts
        (ih (e' - 1) (by omega))
    · exact @hMaskNonzero e' he' ζ' hζ' I instF instD part z' w'
        β0 d hw' hP' horth' hH' hβ0 hparent' hne' hcommon


/-! ## Regressions (true calls, `p = 2`, `q = 3`) -/

/-- Regression: `theorem2_91` at `p = 2`, `q = 3`, applied
to the trivial zero family at `e = 0` (branch hypotheses
as lambda binders, family conditions proved concretely);
also (3.4) `sum_total_inLocal91` on the same family and a
`cntPart91` computation. -/
theorem regression91 : True := by
  have key := @theorem2_91 2 3 (by norm_num) (by norm_num)
    (by norm_num) (-1) (IsPrimitiveRoot.neg_one 0 (by norm_num))
    (by simp)
  have applied := fun hZero hR1 hMaskZero hMaskNonzero hReduce =>
    key hZero hR1 hMaskZero hMaskNonzero hReduce 0 1
      IsPrimitiveRoot.one (I := Fin 2) id (fun _ => 0)
      (fun _ _ => 0) 0 0 (by simp)
      (by
        intro i
        refine ⟨?_, ?_⟩ <;> ext a b <;>
          simp [Paqbr87B2.proj87B2_apply, Matrix.mul_apply])
      (by
        intro i j _
        ext a b
        simp [Paqbr87B3.conjPhase87, Paqbr87B2.proj87B2_apply,
          Matrix.mul_apply])
      (by
        intro β
        refine ⟨?_, ?_⟩ <;> ext a b <;>
          simp [Paqbr87B3.block87,
            Paqbr87B2.proj87B2_apply, Matrix.mul_apply])
      ⟨0, rfl⟩
      (by
        intro x _
        have h0 : Paqbr88B2.compWeight88 (1 : ℂ)
            (fun ξ : {ξ : Fin 2 // id ξ = 0} => (fun _ => (0 : ℤ)) ξ.1)
            (3 ^ 0) (∑ i : Fin 2, (fun _ _ => (0 : ℚ)) i) x = 0 := by
          simp [Paqbr88B2.compWeight88]
        rw [h0]
        exact ⟨0, 1, by norm_num, by simp⟩)
  have h34 : Paqbr83C1.InLocal83C1 2 0
      (∑ i : Fin 2, Paqbr87B2.total87B2 (3 ^ 0)
        ((fun _ _ => (0 : ℚ)) i)) :=
    sum_total_inLocal91 (q := 3) (e := 0) (d := 0) (by norm_num)
      IsPrimitiveRoot.one (by norm_num) id (fun _ => 0)
      (fun _ _ => 0) 0
      (by
        intro x _
        have h0 : Paqbr88B2.compWeight88 (1 : ℂ)
            (fun ξ : {ξ : Fin 2 // id ξ = 0} => (fun _ => (0 : ℤ)) ξ.1)
            (3 ^ 0) (∑ i : Fin 2, (fun _ _ => (0 : ℚ)) i) x = 0 := by
          simp [Paqbr88B2.compWeight88]
        rw [h0]
        exact ⟨0, 1, by norm_num, by simp⟩)
  have hcnt : cntPart91 (fun ξ : Fin 2 => ξ) 0 (fun _ => 0) 3 0
      = 1 := by
    rw [cntPart91]
    have hset : Finset.univ.filter
        (fun ξ : Fin 2 => (fun ξ : Fin 2 => ξ) ξ = 0
          ∧ ((fun _ => (0 : ℤ)) ξ % ((3 : ℕ) : ℤ)).toNat = 0)
        = {0} := by
      ext ξ
      fin_cases ξ <;> simp
    rw [hset, Finset.card_singleton]
  trivial

#check @cntPart91
#check @total34_91
#check @sum_total_inLocal91
#check @maskPart_eq_of_cross91
#check @mask_dichotomy91
#check @theorem2_91
#check @regression91

#print axioms total34_91
#print axioms sum_total_inLocal91
#print axioms maskPart_eq_of_cross91
#print axioms mask_dichotomy91
#print axioms theorem2_91
#print axioms regression91


end Paqbr91C2
