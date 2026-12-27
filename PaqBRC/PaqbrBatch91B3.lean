module

public import Mathlib
public import PaqBRC.PaqbrBatch90B2

@[expose] public section

/-!
# Batch91 B3: Song–Wang Theorem 2, mask-nonzero branch (B4–B7)

Source: Song–Wang, arXiv:2611.38476v1, §3.3 Theorem 2, steps
4–7 of the batch91 paper supplement (mask nonzero): a full
frequency occurs in every part, all child totals `σ_i` are
equal, `(3.4)` gives `σ ∈ p^{-(d+1)}Z_(p)`; a connected
target child is done; a disconnected target child reduces by
its least support coset (Lemma 2.2) to `Z_L`, `L = q^{e-r} <
q^e`, and Lemma 2.5 saturation of the reduced projection plus
Lemma 2.4 gives `R_{d+1}`.

## Family convention (verbatim from the dispatch)

`p q` distinct primes, `ω` primitive `p`-th root, `e ≥ 1`,
`ζ` primitive `q^e`-th root, `I` finite, `part : I → Fin p`,
`z : I → ℤ`, `w : Fin p → ℕ → ℚ` nonnegative, `hP/horth/hH`
as in 90B2 `offPart_entry_eq90` with `q^(b-1)` replaced by
`q^e` (i.e. `b = e+1` there), a part `β0`, and the parent
`RdSupp88 p d ζ (z ∘ Subtype.val) (q^e) (∑ i, w i)`.
Goal: `∀ i, RdSupp88 p (d+1) ζ z (q^e) (w i)`.

## Extra hypotheses (literal, each named)

* `hfull` (supplement B4, "one actual full frequency occurs
  in all parts"): `∃ c < q^e, ∀ β, ∃ ξ, part ξ = β ∧
  z ξ ≡ c [ZMOD q^e]`.  Congruence, not literal equality:
  `totals_eq91` proves the congruence form of 90B2
  `totals_eq_of_sameFreq90` (the projection entry only sees
  `z η - z ξ`, and `ζ^(x·(z η - z ξ)) = 1` when
  `q^e ∣ z η - z ξ`).
* `hmaskNZ` (supplement B4, the branch assumption itself):
  `mask88 ζ z 1 ≠ 0`, the common part mask at the primitive
  root `ζ` is nonzero.  This does **not** follow from
  `hfull` alone (equal multiplicities in every part satisfy
  `hfull` with vanishing mask); in the supplement it is the
  case distinction of step 3 vs step 4, fed by step 2's
  part-mask equality.  Its only use here: the least-coset
  level `r` of a disconnected child satisfies `r ≥ 1`, i.e.
  `L = q^{e-r} < q^e` and the reduced root exponent
  `h = q^r > 1` of B7.
* `h25` (supplement B6–B7 + Lemma 2.5, A-line in parallel):
  for a disconnected child `i0` with least-coset data
  `1 ≤ r < e`, support point `x0`, support in the coset
  `x0 mod q^r` but not modulo `q^{r+1}`, and vanishing mask
  `F[q^r] = 0`, the reduced projection on `Z_{q^{e-r}}`
  (root `ζ^{q^r}`, weights `restrictWeight87B2 (x0 % q^r)
  (q^r) (w i0)`) has a saturated frequency:
  `∃ a < q^{e-r}, cnt87B2 z (q^{e-r}) a *
  total87B2 (q^{e-r}) (restrictWeight87B2 (x0 % q^r) (q^r)
  (w i0)) = 1`.  This is exactly the Lemma 2.5 conclusion
  shape consumed by 89B2 `lemma24_RdSupp89`; it does not
  assume `R_{d+1}` for any child, nor saturation of all
  children (no `hJ90` shape).  What remains inside `h25`:
  B5's mixed/unmixed fibre classification is proved here
  (`mixed_nonempty91`, `column_prop91`); B6's choice of a
  unit `y` (relative to the minimal union coset, after the
  supplement's translation — not performed in this frame,
  where a literal `q ∤ y` need not exist), the `E`-mask
  vanishing (which uses step 2's `q`-lift multiplicity
  structure, not part of this family frame), the fixed-row
  assembly on `J`, and Lemma 2.5 itself.

## What is proved

* `proj_entry_eq_total_of_congr91`, `totals_eq91` — B4:
  all `σ_i` equal from `hfull`.
* `parent_total_inLocal91`, `sigma_inLocal91` — `(3.4)`:
  parent `R_d` total extraction (89E1 closed-set sum) and
  `σ_i ∈ p^{-(d+1)}Z_(p)` (90B2 loss step).
* `connected_Rd91` — B4 connected target child.
* `mixed_nonempty91`, `column_prop91` — B5: the mixed
  residue classes modulo `L` are nonempty (the shared full
  frequency), and columns of `P_i0` at frequencies congruent
  modulo `L` are proportional by the coset phase
  `ζ^{a(z_ξ - z_η)}` (`a = x0 % q^r`; after the
  supplement's translation `a = 0` and the columns are
  literally equal).  Proved directly from the entry formula
  and the support coset, no norm argument needed.
* `theorem2_mask_nonzero91` — the goal above, consuming
  `h25` only in the disconnected branch, via 88B1
  `lemma22_88`, 89B2 `lemma24_RdSupp89` on the reduced
  model, and 88B2 ambient component-weight transport back.

No `sorry`/`admit`/custom axioms/new supply `Prop`.
Regression `regression91` truly calls the main theorem at
`p = 2, q = 3, e = 1` (there `h25` is vacuous: `1 ≤ r < 1`
is impossible).
-/

namespace Paqbr91B3

open Finset Matrix

attribute [local instance] Classical.propDecidable

/-- `star ζ = ζ⁻¹` for a primitive root of positive order. -/
theorem star_eq_inv_of_prim91 {ζ : ℂ} {n : ℕ}
    (hζ : IsPrimitiveRoot ζ n) (hn : n ≠ 0) :
    star ζ = ζ⁻¹ := by
  rw [Complex.star_def, ← Complex.inv_eq_conj (hζ.norm'_eq_one hn)]

/-- Projection entry at congruent frequencies is the total:
the congruence form of 87B2 `proj87B2_apply_of_freq_eq`
(the entry only depends on `z η - z ξ`). -/
theorem proj_entry_eq_total_of_congr91 {I : Type*} {q e : ℕ}
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (q ^ e)) (_hζ0 : ζ ≠ 0)
    (z : I → ℤ) (w : ℕ → ℚ) {ξ η : I}
    (h : ((q ^ e : ℕ) : ℤ) ∣ z η - z ξ) :
    Paqbr87B2.proj87B2 ζ z (q ^ e) w ξ η
      = (Paqbr87B2.total87B2 (q ^ e) w : ℂ) := by
  obtain ⟨k, hk⟩ := h
  rw [Paqbr87B2.proj87B2_apply, Paqbr87B2.total87B2]
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  have hpow : ζ ^ ((x : ℤ) * (z η - z ξ)) = 1 := by
    rw [hk, show (x : ℤ) * (((q ^ e : ℕ) : ℤ) * k)
        = ((q ^ e : ℕ) : ℤ) * ((x : ℤ) * k) by ring,
      _root_.zpow_mul, zpow_natCast, hζ.pow_eq_one, _root_.one_zpow]
  rw [hpow, mul_one]

/-- **B4, totals equal**: a full frequency occurring in every
part (congruence form) forces all child totals equal, via
90B2 Lemma 3.2 at an off-part congruent pair. -/
theorem totals_eq91 {I : Type*} [Fintype I] [DecidableEq I]
    {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {ω ζ : ℂ} (hω : IsPrimitiveRoot ω p)
    (hωstar : starRingEnd ℂ ω = ω⁻¹)
    (hζ : IsPrimitiveRoot ζ (q ^ e))
    (part : I → Fin p) {z : I → ℤ} {w : Fin p → ℕ → ℚ}
    (hP : ∀ i, Paqbr87B3.IsProj87
      (Paqbr87B2.proj87B2 ζ z (q ^ e) (w i)))
    (horth : ∀ i j : Fin p, i ≠ j →
      Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω i part)
          (Paqbr87B2.proj87B2 ζ z (q ^ e) (w i))
        * Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω j part)
            (Paqbr87B2.proj87B2 ζ z (q ^ e) (w j)) = 0)
    (hH : ∀ β : Fin p, Paqbr87B3.IsProj87
      (Paqbr87B3.block87 part β
        (∑ i, Paqbr87B2.proj87B2 ζ z (q ^ e) (w i))))
    (hfull : ∃ c : ℕ, c < q ^ e ∧ ∀ β : Fin p, ∃ ξ : I,
      part ξ = β ∧ z ξ ≡ (c : ℤ) [ZMOD ((q ^ e : ℕ) : ℤ)])
    (i j : Fin p) :
    Paqbr87B2.total87B2 (q ^ e) (w i)
      = Paqbr87B2.total87B2 (q ^ e) (w j) := by
  obtain ⟨c, _hc, hpart⟩ := hfull
  obtain ⟨ξ, hξpart, hξz⟩ := hpart ⟨0, hp.pos⟩
  obtain ⟨η, hηpart, hηz⟩ := hpart ⟨1, hp.two_le⟩
  have hξη : part ξ ≠ part η := by
    rw [hξpart, hηpart]
    intro h
    have := congrArg Fin.val h
    simp at this
  have hdvd : ((q ^ e : ℕ) : ℤ) ∣ z η - z ξ :=
    Int.modEq_iff_dvd.mp (hξz.trans hηz.symm)
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (pow_pos hq.pos e).ne'
  have hentry := Paqbr90B2.offPart_entry_eq90 (b := e + 1) hp hq
    hpq hω hωstar (by simpa using hζ) part
    (by simpa using hP) (by simpa using horth)
    (by simpa using hH) hξη i j
  rw [show q ^ (e + 1 - 1) = q ^ e by rw [Nat.add_sub_cancel]]
    at hentry
  rw [proj_entry_eq_total_of_congr91 hζ hζ0 z (w i) hdvd,
    proj_entry_eq_total_of_congr91 hζ hζ0 z (w j) hdvd] at hentry
  exact_mod_cast hentry

/-- A support path from a positive vertex stays at positive
vertices below `n`. -/
theorem compSupp_pos91 {I : Type*} [Fintype I] {ζ : ℂ}
    {z : I → ℤ} {n : ℕ} {w : ℕ → ℚ} {x y : ℕ}
    (h : Paqbr87B2.compSupp87B2 ζ z n w x y)
    (hx : x < n) (hwx : 0 < w x) : y < n ∧ 0 < w y := by
  induction h with
  | refl => exact ⟨hx, hwx⟩
  | tail _ hadj _ => exact ⟨hadj.2.1, hadj.2.2.2.1⟩

/-- **(3.4) parent total**: `∑ i, σ_i ∈ p^{-d}Z_(p)` from
the parent `R_d` on the `β0` sublist. -/
theorem parent_total_inLocal91 {I : Type*} [Fintype I]
    [DecidableEq I] {p q e d : ℕ} (hp : p.Prime) (hq : q.Prime)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (q ^ e))
    (part : I → Fin p) {w : Fin p → ℕ → ℚ}
    (hw : ∀ i x, 0 ≤ w i x) (β0 : Fin p) {z : I → ℤ}
    (hparent : Paqbr88B2.RdSupp88 p d ζ
      (fun ξ : {ξ : I // part ξ = β0} => z ξ.1) (q ^ e)
      (∑ i, w i)) :
    Paqbr83C1.InLocal83C1 p d
      (∑ i, Paqbr87B2.total87B2 (q ^ e) (w i)) := by
  classical
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (pow_pos hq.pos e).ne'
  have hstar : star ζ = ζ⁻¹ :=
    star_eq_inv_of_prim91 hζ (pow_pos hq.pos e).ne'
  set W : ℕ → ℚ := ∑ i, w i with hW
  have hWapply : ∀ x, W x = ∑ i, w i x := fun x =>
    Finset.sum_apply x Finset.univ w
  have hWnn : ∀ x, 0 ≤ W x := by
    intro x
    rw [hWapply]
    exact Finset.sum_nonneg fun i _ => hw i x
  have htotal : Paqbr87B2.total87B2 (q ^ e) W
      = ∑ i, Paqbr87B2.total87B2 (q ^ e) (w i) := by
    simp only [Paqbr87B2.total87B2, hWapply]
    exact Finset.sum_comm
  rw [← htotal]
  set S : Finset ℕ := (range (q ^ e)).filter (fun x => 0 < W x)
    with hS
  have hsumS : ∑ x ∈ S, W x = Paqbr87B2.total87B2 (q ^ e) W := by
    rw [Paqbr87B2.total87B2]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x hx hxS
    rw [Finset.mem_filter] at hxS
    push Not at hxS
    exact le_antisymm (hxS hx) (hWnn x)
  rw [← hsumS]
  refine Paqbr89E1.inLocal_sum_closed89 hp hζ0 hstar _ W
    hparent S.card S le_rfl ?_ ?_ ?_
  · exact Finset.Subset.trans (Finset.filter_subset _ _)
      (Finset.Subset.refl _)
  · intro x hx
    exact (Finset.mem_filter.mp hx).2
  · intro x hx y hxy
    have hx' := Finset.mem_filter.mp hx
    have hy := compSupp_pos91 hxy
      (Finset.mem_range.mp hx'.1) hx'.2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hy.1, hy.2⟩

/-- **B4, `σ ∈ R_{d+1}`**: equal totals plus (3.4) lose one
`p` (90B2 `inLocal_total_loss90`). -/
theorem sigma_inLocal91 {I : Type*} [Fintype I] [DecidableEq I]
    {p q e d : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {ω ζ : ℂ} (hω : IsPrimitiveRoot ω p)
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
    (hH : ∀ β : Fin p, Paqbr87B3.IsProj87
      (Paqbr87B3.block87 part β
        (∑ i, Paqbr87B2.proj87B2 ζ z (q ^ e) (w i))))
    (β0 : Fin p)
    (hparent : Paqbr88B2.RdSupp88 p d ζ
      (fun ξ : {ξ : I // part ξ = β0} => z ξ.1) (q ^ e)
      (∑ i, w i))
    (hfull : ∃ c : ℕ, c < q ^ e ∧ ∀ β : Fin p, ∃ ξ : I,
      part ξ = β ∧ z ξ ≡ (c : ℤ) [ZMOD ((q ^ e : ℕ) : ℤ)])
    (i : Fin p) :
    Paqbr83C1.InLocal83C1 p (d + 1)
      (Paqbr87B2.total87B2 (q ^ e) (w i)) :=
  Paqbr90B2.inLocal_total_loss90 hp
    (fun a b => totals_eq91 hp hq hpq hω hωstar hζ part hP
      horth hH hfull a b)
    (parent_total_inLocal91 hp hq hζ part hw β0 hparent) i

/-- **B4, connected target child**: component weight is `σ`
(or `0` off the support), and `σ ∈ R_{d+1}`. -/
theorem connected_Rd91 {I : Type*} [Fintype I] {p q e d : ℕ}
    (hp : p.Prime) {ζ : ℂ} {z : I → ℤ} {w : ℕ → ℚ}
    (hw : ∀ x, 0 ≤ w x)
    (hσ : Paqbr83C1.InLocal83C1 p (d + 1)
      (Paqbr87B2.total87B2 (q ^ e) w))
    (hconn : ∀ x y : ℕ, x < q ^ e → 0 < w x → y < q ^ e →
      0 < w y → Paqbr87B2.compSupp87B2 ζ z (q ^ e) w x y) :
    Paqbr88B2.RdSupp88 p (d + 1) ζ z (q ^ e) w := by
  intro x hx
  by_cases hwx : 0 < w x
  · rw [Paqbr89B1.compWeight_eq_total_of_connected89 ζ z
      (q ^ e) w (fun y _ => hw y) hx
      (fun y hy hwy => hconn x y hx hwx hy hwy)]
    exact hσ
  · have hx0 : w x = 0 := le_antisymm (le_of_not_gt hwx) (hw x)
    rw [Paqbr89B2.compWeight_eq_zero89 ζ z (q ^ e) w hx0]
    exact ⟨0, 1, hp.not_dvd_one, by simp⟩

/-! ## B5: mixed residue classes modulo `L = q^{e-r}` -/

/-- A residue class modulo `L` is mixed if it contains
frequencies from two different parts (supplement B5). -/
def MixedResidue91 {I : Type*} {p : ℕ} (part : I → Fin p)
    (z : I → ℤ) (L s : ℕ) : Prop :=
  ∃ ξ η : I, (z ξ % (L : ℤ)).toNat = s
    ∧ (z η % (L : ℤ)).toNat = s ∧ part ξ ≠ part η

/-- **B5, `J` nonempty**: the shared full frequency lies in
a mixed class modulo `L = q^{e-r}` for every `r ≤ e`. -/
theorem mixed_nonempty91 {I : Type*} {p q e r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (_hre : r ≤ e)
    (part : I → Fin p) {z : I → ℤ}
    (hfull : ∃ c : ℕ, c < q ^ e ∧ ∀ β : Fin p, ∃ ξ : I,
      part ξ = β ∧ z ξ ≡ (c : ℤ) [ZMOD ((q ^ e : ℕ) : ℤ)]) :
    ∃ s : ℕ, s < q ^ (e - r)
      ∧ MixedResidue91 part z (q ^ (e - r)) s := by
  obtain ⟨c, _hc, hpart⟩ := hfull
  obtain ⟨ξ, hξpart, hξz⟩ := hpart ⟨0, hp.pos⟩
  obtain ⟨η, hηpart, hηz⟩ := hpart ⟨1, hp.two_le⟩
  have hξη : part ξ ≠ part η := by
    rw [hξpart, hηpart]
    intro h
    have := congrArg Fin.val h
    simp at this
  have hdvd : ((q ^ (e - r) : ℕ) : ℤ) ∣ z η - z ξ := by
    apply dvd_trans _ (Int.modEq_iff_dvd.mp
      (hξz.trans hηz.symm))
    exact_mod_cast pow_dvd_pow q (Nat.sub_le e r)
  have hmod : z ξ % ((q ^ (e - r) : ℕ) : ℤ)
      = z η % ((q ^ (e - r) : ℕ) : ℤ) :=
    Int.modEq_iff_dvd.mpr hdvd
  refine ⟨(z ξ % ((q ^ (e - r) : ℕ) : ℤ)).toNat, ?_,
    ξ, η, rfl, by rw [← hmod], hξη⟩
  have hLpos : (0 : ℤ) < ((q ^ (e - r) : ℕ) : ℤ) := by
    exact_mod_cast pow_pos hq.pos _
  have h1 : 0 ≤ z ξ % ((q ^ (e - r) : ℕ) : ℤ) :=
    Int.emod_nonneg _ hLpos.ne'
  have h2 : z ξ % ((q ^ (e - r) : ℕ) : ℤ)
      < ((q ^ (e - r) : ℕ) : ℤ) :=
    Int.emod_lt_of_pos _ hLpos
  have h3 : (((z ξ % ((q ^ (e - r) : ℕ) : ℤ)).toNat : ℕ) : ℤ)
      = z ξ % ((q ^ (e - r) : ℕ) : ℤ) :=
    Int.toNat_of_nonneg h1
  omega

/-- **B5, columns in a mixed class**: if `supp w` lies in
the coset `a + q^r ℤ` (`a < q^r`, `q^{e-r} · q^r = q^e`)
and `z ξ ≡ z η (mod q^{e-r})`, then column `ξ` of `P(F,w)`
is the coset phase `ζ^{a(z_ξ - z_η)}` times column `η`.
After the supplement's translation `a = 0`: columns in a
mixed class are literally identical. -/
theorem column_prop91 {I : Type*} [Fintype I] {q e r : ℕ}
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (q ^ e)) (hζ0 : ζ ≠ 0)
    (z : I → ℤ) (w : ℕ → ℚ) {a : ℕ} (ha : a < q ^ r)
    (hm : 0 < q ^ r)
    (hsupp : ∀ x ∈ range (q ^ (e - r) * q ^ r),
      (∀ t ∈ range (q ^ (e - r)), x ≠ a + q ^ r * t)
        → w x = 0)
    (hLm : q ^ (e - r) * q ^ r = q ^ e)
    {ξ η : I}
    (hξη : ((q ^ (e - r) : ℕ) : ℤ) ∣ z ξ - z η) (κ : I) :
    Paqbr87B2.proj87B2 ζ z (q ^ e) w κ ξ
      = ζ ^ ((a : ℤ) * (z ξ - z η))
        * Paqbr87B2.proj87B2 ζ z (q ^ e) w κ η := by
  obtain ⟨k, hk⟩ := hξη
  have hcast : ((q ^ (e - r) : ℕ) : ℤ) * ((q ^ r : ℕ) : ℤ)
      = ((q ^ e : ℕ) : ℤ) := by exact_mod_cast hLm
  rw [Paqbr87B2.proj87B2_apply, Paqbr87B2.proj87B2_apply,
    ← hLm,
    Paqbr87B2.sum_coset87B2 ha hm
      (fun x => (w x : ℂ) * ζ ^ ((x : ℤ) * (z ξ - z κ)))
      (fun x hx hnot => by rw [hsupp x hx hnot]; simp),
    Paqbr87B2.sum_coset87B2 ha hm
      (fun x => (w x : ℂ) * ζ ^ ((x : ℤ) * (z η - z κ)))
      (fun x hx hnot => by rw [hsupp x hx hnot]; simp),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  have hexp : (((a + q ^ r * t : ℕ)) : ℤ) * (z ξ - z κ)
      = (a : ℤ) * (z ξ - z η)
        + (((a + q ^ r * t : ℕ)) : ℤ) * (z η - z κ)
        + ((q ^ e : ℕ) : ℤ) * ((t : ℤ) * k) := by
    push_cast
    push_cast at hk hcast
    linear_combination ((q : ℤ) ^ r * (t : ℤ)) * hk
      + ((t : ℤ) * k) * hcast
  have hone : ζ ^ (((q ^ e : ℕ) : ℤ) * ((t : ℤ) * k)) = 1 := by
    rw [_root_.zpow_mul, zpow_natCast, hζ.pow_eq_one, _root_.one_zpow]
  rw [hexp, zpow_add₀ hζ0, zpow_add₀ hζ0, hone, mul_one]
  ring

/-! ## Main theorem: mask-nonzero branch -/

/-- **Theorem 2, mask-nonzero branch (supplement B4–B7)**:
family data as in the header, full frequency in every part
(`hfull`), common mask nonzero (`hmaskNZ`), parent `R_d` on
the `β0` sublist, and the literal Lemma 2.5 saturation
input `h25` for disconnected children (see header for
exactly what `h25` packages).  Conclusion: every child has
`R_{d+1}` on the full list. -/
theorem theorem2_mask_nonzero91 {I : Type*} [Fintype I]
    [DecidableEq I] {p q e d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (_he : 1 ≤ e)
    {ω ζ : ℂ} (hω : IsPrimitiveRoot ω p)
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
    (hH : ∀ β : Fin p, Paqbr87B3.IsProj87
      (Paqbr87B3.block87 part β
        (∑ i, Paqbr87B2.proj87B2 ζ z (q ^ e) (w i))))
    (β0 : Fin p)
    (hparent : Paqbr88B2.RdSupp88 p d ζ
      (fun ξ : {ξ : I // part ξ = β0} => z ξ.1) (q ^ e)
      (∑ i, w i))
    (hfull : ∃ c : ℕ, c < q ^ e ∧ ∀ β : Fin p, ∃ ξ : I,
      part ξ = β ∧ z ξ ≡ (c : ℤ) [ZMOD ((q ^ e : ℕ) : ℤ)])
    (hmaskNZ : Paqbr88B1.mask88 ζ z 1 ≠ 0)
    (h25 : ∀ (i0 : Fin p) (x0 r : ℕ), 1 ≤ r → r < e →
      x0 < q ^ e → 0 < w i0 x0 →
      Paqbr88B1.InCoset88 (q ^ r) x0 (q ^ e) (w i0) →
      ¬ Paqbr88B1.InCoset88 (q ^ (r + 1)) x0 (q ^ e) (w i0) →
      Paqbr88B1.mask88 ζ z ((q ^ r : ℕ) : ℤ) = 0 →
      (∃ x y : ℕ, x < q ^ e ∧ 0 < w i0 x ∧ y < q ^ e
        ∧ 0 < w i0 y
        ∧ ¬ Paqbr87B2.compSupp87B2 ζ z (q ^ e) (w i0) x y) →
      ∃ a : ℕ, a < q ^ (e - r)
        ∧ (Paqbr87B2.cnt87B2 z (q ^ (e - r)) a : ℚ)
          * Paqbr87B2.total87B2 (q ^ (e - r))
              (Paqbr87B2.restrictWeight87B2 (x0 % q ^ r)
                (q ^ r) (w i0)) = 1)
    (i0 : Fin p) :
    Paqbr88B2.RdSupp88 p (d + 1) ζ z (q ^ e) (w i0) := by
  classical
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (pow_pos hq.pos e).ne'
  have hstar : star ζ = ζ⁻¹ :=
    star_eq_inv_of_prim91 hζ (pow_pos hq.pos e).ne'
  have hσi : Paqbr83C1.InLocal83C1 p (d + 1)
      (Paqbr87B2.total87B2 (q ^ e) (w i0)) :=
    sigma_inLocal91 hp hq hpq hω hωstar hζ part hw hP horth
      hH β0 hparent hfull i0
  by_cases hconn : ∀ x y : ℕ, x < q ^ e → 0 < w i0 x →
      y < q ^ e → 0 < w i0 y →
      Paqbr87B2.compSupp87B2 ζ z (q ^ e) (w i0) x y
  · exact connected_Rd91 hp (hw i0) hσi hconn
  · push Not at hconn
    obtain ⟨x0, y0, hx0, hwx0, hy0, hwy0, hdisxy⟩ := hconn
    have hdis : ∃ x y : ℕ, x < q ^ e ∧ 0 < w i0 x
        ∧ y < q ^ e ∧ 0 < w i0 y
        ∧ ¬ Paqbr87B2.compSupp87B2 ζ z (q ^ e) (w i0) x y :=
      ⟨x0, y0, hx0, hwx0, hy0, hwy0, hdisxy⟩
    obtain ⟨r, hr, hcoset, hnotnext, hmask, _hmask1, _hcnt⟩ :=
      Paqbr88B1.lemma22_88 hq hζ hζ0 hstar z (w i0) hx0 hwx0
        hdis
    have hr1 : 1 ≤ r := by
      by_contra hcon
      push Not at hcon
      interval_cases r
      exact hmaskNZ (by simpa using hmask)
    have hsat := h25 i0 x0 r hr1 hr hx0 hwx0 hcoset hnotnext
      hmask hdis
    -- Reduced model on `Z_L`, `L = q^{e-r}`, coset rep `a`.
    set a : ℕ := x0 % q ^ r with ha_def
    have hmpos : 0 < q ^ r := pow_pos hq.pos r
    have ha : a < q ^ r := Nat.mod_lt _ hmpos
    have hLm : q ^ (e - r) * q ^ r = q ^ e := by
      rw [← pow_add, Nat.sub_add_cancel hr.le]
    have hsupp : ∀ x ∈ range (q ^ (e - r) * q ^ r),
        (∀ t ∈ range (q ^ (e - r)), x ≠ a + q ^ r * t)
          → w i0 x = 0 := by
      intro x hx hnot
      by_contra hwne
      have hpos : 0 < w i0 x :=
        lt_of_le_of_ne (hw i0 x) (Ne.symm hwne)
      have hxlt : x < q ^ e := hLm ▸ Finset.mem_range.mp hx
      have hmod : x % q ^ r = a := hcoset x hxlt hpos
      have hxeq : x = a + q ^ r * (x / q ^ r) := by
        have h := Nat.mod_add_div x (q ^ r)
        omega
      have ht : x / q ^ r < q ^ (e - r) := by
        have h1 : q ^ r * (x / q ^ r) ≤ x :=
          Nat.mul_div_le x _
        have h2 : x < q ^ r * q ^ (e - r) := by
          rw [mul_comm]; exact Finset.mem_range.mp hx
        exact (Nat.mul_lt_mul_left hmpos).mp
          (lt_of_le_of_lt h1 h2)
      exact hnot (x / q ^ r) (Finset.mem_range.mpr ht) hxeq
    have hζred : IsPrimitiveRoot (ζ ^ ((q ^ r : ℕ) : ℤ))
        (q ^ (e - r)) := by
      rw [zpow_natCast]
      exact Paqbr88B1.isPrimitiveRoot_pow_q88 hq hζ hr.le
    have hζred0 : ζ ^ ((q ^ r : ℕ) : ℤ) ≠ 0 :=
      zpow_ne_zero _ hζ0
    have hstarred : star (ζ ^ ((q ^ r : ℕ) : ℤ))
        = (ζ ^ ((q ^ r : ℕ) : ℤ))⁻¹ :=
      star_eq_inv_of_prim91 hζred (pow_pos hq.pos _).ne'
    have hPred : Paqbr87B2.proj87B2 (ζ ^ ((q ^ r : ℕ) : ℤ)) z
          (q ^ (e - r))
          (Paqbr87B2.restrictWeight87B2 a (q ^ r) (w i0))
        * Paqbr87B2.proj87B2 (ζ ^ ((q ^ r : ℕ) : ℤ)) z
          (q ^ (e - r))
          (Paqbr87B2.restrictWeight87B2 a (q ^ r) (w i0))
        = Paqbr87B2.proj87B2 (ζ ^ ((q ^ r : ℕ) : ℤ)) z
          (q ^ (e - r))
          (Paqbr87B2.restrictWeight87B2 a (q ^ r) (w i0)) :=
      (Paqbr87B2.proj_ambient87B2_isProj hζ0 hstar z ha hmpos
        (w i0) hsupp (by rw [hLm]; exact (hP i0).1)
        (by rw [hLm]; exact (hP i0).2)).2
    have hσred : Paqbr87B2.total87B2 (q ^ (e - r))
          (Paqbr87B2.restrictWeight87B2 a (q ^ r) (w i0))
        = Paqbr87B2.total87B2 (q ^ e) (w i0) := by
      rw [← hLm]
      exact Paqbr87B2.total_ambient87B2 ha hmpos _ hsupp
    have hpq' : ¬ p ∣ q := by
      intro h
      have hcop : Nat.Coprime p q :=
        (Nat.coprime_primes hp hq).mpr hpq
      have h1 : p = 1 :=
        Nat.eq_one_of_dvd_coprimes hcop (dvd_refl p) h
      have := hp.two_le
      omega
    have hRdred : Paqbr88B2.RdSupp88 p (d + 1)
        (ζ ^ ((q ^ r : ℕ) : ℤ)) z (q ^ (e - r))
        (Paqbr87B2.restrictWeight87B2 a (q ^ r) (w i0)) :=
      Paqbr89B2.lemma24_RdSupp89 hp hq hpq'
        (ζ ^ ((q ^ r : ℕ) : ℤ)) z
        (Paqbr87B2.restrictWeight87B2 a (q ^ r) (w i0))
        hζred hζred0 hstarred (fun t => hw i0 _)
        hPred hsat (by rw [hσred]; exact hσi)
    -- Transport component weights back to `Z_{q^e}`.
    intro x hx
    by_cases hwx : 0 < w i0 x
    · have hmod : x % q ^ r = a := hcoset x hx hwx
      have hxeq : x = a + q ^ r * (x / q ^ r) := by
        have h := Nat.mod_add_div x (q ^ r)
        omega
      have ht : x / q ^ r < q ^ (e - r) := by
        have h1 : q ^ r * (x / q ^ r) ≤ x :=
          Nat.mul_div_le x _
        have h2 : x < q ^ r * q ^ (e - r) := by
          rw [mul_comm, hLm]; exact hx
        exact (Nat.mul_lt_mul_left hmpos).mp
          (lt_of_le_of_lt h1 h2)
      have hcomp := Paqbr88B2.compWeight_ambient88 ζ z ha
        hmpos (w i0) hsupp ht
      rw [hLm, ← hxeq] at hcomp
      rw [← hcomp]
      exact hRdred _ ht
    · have hx0' : w i0 x = 0 :=
        le_antisymm (le_of_not_gt hwx) (hw i0 x)
      rw [Paqbr89B2.compWeight_eq_zero89 ζ z (q ^ e) (w i0)
        hx0']
      exact ⟨0, 1, hp.not_dvd_one, by simp⟩


/-! ## Regression: main theorem at `p = 2, q = 3, e = 1` -/

/-- Regression (true call): `I = Fin 2`, `part = id`,
`z ≡ 0`, both children `w = (1/2)δ₀`, so `P_i = (1/2)J`,
`H_β = [1]`, parent total `1` saturated at frequency `0`;
`h25` is vacuous since `1 ≤ r < e = 1` is impossible.
Conclusion: `R_1` for both children. -/
theorem regression91 :
    ∃ ζ : ℂ, IsPrimitiveRoot ζ (3 ^ 1) ∧ ∀ i : Fin 2,
      Paqbr88B2.RdSupp88 2 1 ζ (fun _ : Fin 2 => (0 : ℤ))
        (3 ^ 1)
        ((fun _ x => if x = 0 then (1 : ℚ) / 2 else 0) i) := by
  classical
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ (3 ^ 1) :=
    ⟨_, Complex.isPrimitiveRoot_exp _ (by norm_num)⟩
  refine ⟨ζ, hζ, ?_⟩
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by norm_num)
  have hstar : star ζ = ζ⁻¹ :=
    star_eq_inv_of_prim91 hζ (by norm_num)
  have hω : IsPrimitiveRoot (-1 : ℂ) 2 := by
    refine ⟨by norm_num, ?_⟩
    intro l hl
    by_contra hcon
    have hodd : Odd l := Nat.not_even_iff_odd.mp
      (fun hev => hcon (even_iff_two_dvd.mp hev))
    rw [hodd.neg_one_pow] at hl
    norm_num at hl
  have hωstar : starRingEnd ℂ (-1 : ℂ) = (-1 : ℂ)⁻¹ := by
    simp
  set w : Fin 2 → ℕ → ℚ :=
    fun _ x => if x = 0 then (1 : ℚ) / 2 else 0 with hw_def
  have hw : ∀ i x, 0 ≤ w i x := by
    intro i x
    simp only [hw_def]
    split_ifs <;> norm_num
  have hentry : ∀ (i : Fin 2) (ξ η : Fin 2),
      Paqbr87B2.proj87B2 ζ (fun _ : Fin 2 => (0 : ℤ)) (3 ^ 1)
          (w i) ξ η = 1 / 2 := by
    intro i ξ η
    simp [Paqbr87B2.proj87B2_apply, hw_def,
      Finset.sum_range_succ]
  have hentry3 : ∀ (i : Fin 2) (ξ η : Fin 2),
      Paqbr87B2.proj87B2 ζ (fun _ : Fin 2 => (0 : ℤ)) 3
          (w i) ξ η = 1 / 2 :=
    fun i ξ η => hentry i ξ η
  have hP : ∀ i, Paqbr87B3.IsProj87
      (Paqbr87B2.proj87B2 ζ (fun _ : Fin 2 => (0 : ℤ)) (3 ^ 1)
        (w i)) := by
    intro i
    constructor
    · ext ξ η
      simp only [Matrix.conjTranspose_apply]
      rw [hentry i η ξ, hentry i ξ η]
      norm_num
    · ext ξ η
      rw [Matrix.mul_apply]
      simp only [Fin.sum_univ_two]
      rw [hentry i ξ 0, hentry i 0 η, hentry i ξ 1,
        hentry i 1 η, hentry i ξ η]
      norm_num
  have horth : ∀ i j : Fin 2, i ≠ j →
      Paqbr87B3.conjPhase87
          (Paqbr87B3.omegaPhase87 (-1 : ℂ) i id)
          (Paqbr87B2.proj87B2 ζ (fun _ : Fin 2 => (0 : ℤ))
            (3 ^ 1) (w i))
        * Paqbr87B3.conjPhase87
            (Paqbr87B3.omegaPhase87 (-1 : ℂ) j id)
            (Paqbr87B2.proj87B2 ζ (fun _ : Fin 2 => (0 : ℤ))
              (3 ^ 1) (w j)) = 0 := by
    intro i j hij
    ext ξ η
    fin_cases i <;> fin_cases j <;> simp at hij
    · fin_cases ξ <;> fin_cases η <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two,
          Paqbr87B3.omegaConj_entry87 (by norm_num : (-1 : ℂ) ≠ 0)
            hωstar, hentry3]
    · fin_cases ξ <;> fin_cases η <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two,
          Paqbr87B3.omegaConj_entry87 (by norm_num : (-1 : ℂ) ≠ 0)
            hωstar, hentry3]
  have hH : ∀ β : Fin 2, Paqbr87B3.IsProj87
      (Paqbr87B3.block87 id β
        (∑ i, Paqbr87B2.proj87B2 ζ (fun _ : Fin 2 => (0 : ℤ))
          (3 ^ 1) (w i))) := by
    intro β
    have hblock : ∀ ξ η : {ξ : Fin 2 // id ξ = β},
        Paqbr87B3.block87 id β
          (∑ i, Paqbr87B2.proj87B2 ζ (fun _ : Fin 2 => (0 : ℤ))
            (3 ^ 1) (w i)) ξ η = 1 := by
      intro ξ η
      simp only [Paqbr87B3.block87_apply,
        Fin.sum_univ_two, Matrix.add_apply]
      rw [hentry 0 ξ.1 η.1]
      norm_num
    constructor
    · ext ξ η
      simp only [Matrix.conjTranspose_apply, hblock]
      norm_num
    · ext ξ η
      rw [Matrix.mul_apply, Finset.sum_eq_single ξ]
      · simp only [hblock]
        norm_num
      · intro κ _ hκ
        exact absurd (Subtype.ext (by
          have h1 : κ.1 = β := κ.2
          have h2 : ξ.1 = β := ξ.2
          rw [h1, h2])) hκ
      · intro h
        exact absurd (Finset.mem_univ ξ) h
  have hW : ∀ x, (∑ i, w i) x
      = if x = 0 then (1 : ℚ) else 0 := by
    intro x
    rw [Finset.sum_apply, Fin.sum_univ_two]
    simp only [hw_def]
    split_ifs <;> norm_num
  have hparent : Paqbr88B2.RdSupp88 2 0 ζ
      (fun ξ : {ξ : Fin 2 // id ξ = 0} =>
        (fun _ : Fin 2 => (0 : ℤ)) ξ.1) (3 ^ 1) (∑ i, w i) := by
    have htot : Paqbr87B2.total87B2 (3 ^ 1) (∑ i, w i) = 1 := by
      simp [Paqbr87B2.total87B2, hW]
    refine Paqbr89B2.lemma24_RdSupp89 (by norm_num)
      (by norm_num) (by norm_num) ζ _ (∑ i, w i) hζ hζ0
      hstar ?_ ?_ ?_ ?_
    · intro x
      rw [hW]
      split_ifs <;> norm_num
    · ext ξ η
      rw [Matrix.mul_apply, Finset.sum_eq_single ξ]
      · simp only [Paqbr87B2.proj87B2_apply]
        simp [Finset.sum_range_succ, hW]
      · intro κ _ hκ
        exact absurd (Subtype.ext (by
          have h1 : κ.1 = 0 := κ.2
          have h2 : ξ.1 = 0 := ξ.2
          rw [h1, h2])) hκ
      · intro h
        exact absurd (Finset.mem_univ ξ) h
    · refine ⟨0, by norm_num, ?_⟩
      have hcnt : Paqbr87B2.cnt87B2
          (fun ξ : {ξ : Fin 2 // id ξ = 0} =>
            (fun _ : Fin 2 => (0 : ℤ)) ξ.1) (3 ^ 1) 0 = 1 := by
        decide
      rw [hcnt, htot]
      norm_num
    · rw [htot]
      exact ⟨1, 1, by norm_num, by norm_num⟩
  intro i0
  exact theorem2_mask_nonzero91 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hω hωstar hζ id hw hP horth
    hH 0 hparent
    ⟨0, by norm_num, fun β => ⟨β, rfl, by simp⟩⟩
    (by simp [Paqbr88B1.mask88, Paqbr87B2.mask87B2])
    (fun _ _ r hr1 hre => by omega) i0

#check @totals_eq91
#check @sigma_inLocal91
#check @connected_Rd91
#check @mixed_nonempty91
#check @column_prop91
#check @theorem2_mask_nonzero91
#check @regression91

#print axioms totals_eq91
#print axioms sigma_inLocal91
#print axioms connected_Rd91
#print axioms mixed_nonempty91
#print axioms column_prop91
#print axioms theorem2_mask_nonzero91
#print axioms regression91


end Paqbr91B3
