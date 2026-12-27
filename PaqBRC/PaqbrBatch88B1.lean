module

public import Mathlib
public import PaqBRC.PaqbrBatch87B1
public import PaqBRC.PaqbrBatch87B2
public import PaqBRC.PaqbrBatch87B3

@[expose] public section

/-!
# Batch88 B1: Song–Wang Lemma 2.2 actual assembly

Source: Song–Wang, *Fuglede's conjecture holds on `Z_{p^a q^b}`*,
arXiv:2611.38476v1, §2, Lemma 2.2 in the form recorded in the
Batch87 B-module notes: least coset size `L`, and `F[L] = 0` when
the support row graph has at least two components.  This module
proves it on the actual frequency/weight model (indexed frequency
list `z : I → ℤ`, repetitions allowed; weights `w : ℕ → ℚ` on
representatives in `Z_{q^b}`; support graph
`Paqbr87B2.compSupp87B2`), consuming 87B1 `charRow`/`weightProj`/
Gram denominator, 87B2 channel/ambient machinery and 87B3
connected `R_d` recursion.  No full-row-rank hypothesis anywhere;
`hTwoPrimary'` is not claimed.

Proved:
* `mask_eq_zero_of_cnt_eq88`: equal matched-group multiplicities
  force `F[L] = 0` (converse of 87B2's multiplicity step).
* `mask_eq_zero_iff_of_not_dvd88`: Galois transfer — mask at a
  primitive `q^{k+1}`-th root vanishes at `ω^u` (`q ∤ u`) iff at
  `ω`, via equal multiplicities both ways.
* `exists_least_coset88`: least coset exists (maximal `r ≤ b`
  with `supp w` in one class modulo `q^r`).
* `compSupp_of_mask_ne_zero88`: if `F[L] ≠ 0` at the least-coset
  level `L = q^{b-r}`, the support graph is connected (points in
  different classes modulo `q^{r+1}` are adjacent by Galois
  transfer; two hubs connect everything).
* `lemma22_88`: **Lemma 2.2** — disconnected support graph gives
  `r < b`, least coset modulo `q^r`, `F[L] = 0`, and equal
  frequency multiplicities in each matched group modulo `L`.
* `lemma22_assembly88`: additionally ambient reduction to `Z_L`
  (total weight preserved, reduced projection orthogonal),
  channel totals `∑_s σ_s = qσ`, `R_d` transfer across channels
  (`p ∤ q`), and a common denominator clearing Gram entries/`σ`
  (integer-locality output).
* Bridges `weightProj_eq_proj88` (87B1 = 87B2 projection),
  `satisfiesRd_iff_Rd88`, `satisfiesRd_of_connected88` (87B3
  connected recursion in 87B1 form), `totalWeight_inLocal_of_Rd88`.

Residual (exact, at end of file): Lemma 2.4 matched-presentation
construction + induction, Lemma 2.5, Lemma 3.1 disconnected /
Theorem 2 induction.
-/

namespace Paqbr88B1

open Finset Matrix

/-- Mask value `M_F(ζ^d) = ∑_ξ ζ^{d z_ξ}` (87B2's `mask87B2`). -/
noncomputable def mask88 {I : Type*} [Fintype I] (ζ : ℂ)
    (z : I → ℤ) (d : ℤ) : ℂ :=
  Paqbr87B2.mask87B2 ζ z d

/-- Support adjacency in mask form: distinct support points are
adjacent iff the mask at their difference is nonzero. -/
theorem adjSupp_iff_mask88 {I : Type*} [Fintype I] (ζ : ℂ)
    (z : I → ℤ) (n : ℕ) (w : ℕ → ℚ) (x y : ℕ) :
    Paqbr87B2.adjSupp87B2 ζ z n w x y
      ↔ x < n ∧ y < n ∧ 0 < w x ∧ 0 < w y ∧ x ≠ y
        ∧ mask88 ζ z ((x : ℤ) - (y : ℤ)) ≠ 0 :=
  Iff.rfl

/-- `ζ^{q^r}` is a primitive `q^{b-r}`-th root when `ζ` is a
primitive `q^b`-th root and `r ≤ b`. -/
theorem isPrimitiveRoot_pow_q88 {q b r : ℕ} (hq : q.Prime)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (q ^ b)) (hr : r ≤ b) :
    IsPrimitiveRoot (ζ ^ (q ^ r)) (q ^ (b - r)) := by
  have h := hζ.pow_of_dvd (p := q ^ r) (pow_pos hq.pos r).ne'
    (pow_dvd_pow q hr)
  have hdiv : q ^ b / q ^ r = q ^ (b - r) := by
    have hb : q ^ b = q ^ r * q ^ (b - r) := by
      rw [← pow_add, Nat.add_sub_cancel' hr]
    rw [hb, Nat.mul_div_cancel_left _ (pow_pos hq.pos r)]
  rwa [hdiv] at h

/-- Equal matched-group multiplicities force `F[L] = 0`
(converse direction of 87B2's `cnt_eq_of_mask_eq_zero87B2`,
via the geometric sum over each matched group). -/
theorem mask_eq_zero_of_cnt_eq88 {I : Type*} [Fintype I]
    [DecidableEq I] {q k : ℕ} (hq : q.Prime) {ω : ℂ}
    (hω : IsPrimitiveRoot ω (q ^ (k + 1))) (hω0 : ω ≠ 0)
    (z : I → ℤ)
    (hcnt : ∀ r : ℕ, r < q ^ k → ∀ j : ℕ, j < q →
      Paqbr87B2.cnt87B2 z (q ^ (k + 1)) (r + j * q ^ k)
        = Paqbr87B2.cnt87B2 z (q ^ (k + 1)) r) :
    Paqbr87B2.mask87B2 ω z 1 = 0 := by
  have hL : 0 < q ^ (k + 1) := pow_pos hq.pos _
  have hωL : ω ^ ((q ^ (k + 1) : ℕ) : ℤ) = 1 := by
    rw [zpow_natCast]
    exact hω.pow_eq_one
  rw [Paqbr87B2.mask_eq_sum_cnt87B2 hL hωL hω0 z]
  have hsplit : q ^ (k + 1) = q ^ k * q := by ring
  rw [hsplit, Paqbr82B1.sum_range_mul_top]
  apply Finset.sum_eq_zero
  intro r hr
  rw [Finset.mem_range] at hr
  have hprim : IsPrimitiveRoot (ω ^ (q ^ k)) q := by
    have h := hω.pow_of_dvd (p := q ^ k) (pow_pos hq.pos k).ne'
      (pow_dvd_pow q (Nat.le_succ k))
    have hdiv : q ^ (k + 1) / q ^ k = q := by
      rw [pow_succ, Nat.mul_div_cancel_left _ (pow_pos hq.pos k)]
    rwa [hdiv] at h
  have hgeom : ∑ j ∈ range q, (ω ^ (q ^ k)) ^ j = 0 :=
    hprim.geom_sum_eq_zero hq.one_lt
  calc ∑ j ∈ range q,
        (Paqbr87B2.cnt87B2 z (q ^ (k + 1)) (r + j * q ^ k) : ℂ)
          * ω ^ ((r + j * q ^ k : ℕ) : ℤ)
      = ((Paqbr87B2.cnt87B2 z (q ^ (k + 1)) r : ℂ) * ω ^ (r : ℤ))
          * ∑ j ∈ range q, (ω ^ (q ^ k)) ^ j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        rw [hcnt r hr j hj, zpow_natCast, zpow_natCast]
        have hpow : ω ^ (r + j * q ^ k)
            = ω ^ r * (ω ^ (q ^ k)) ^ j := by
          rw [pow_add, mul_comm j (q ^ k), pow_mul]
        rw [hpow]
        ring
    _ = 0 := by rw [hgeom, mul_zero]

/-- A power `ω^u` of a primitive `q^{k+1}`-th root with `q ∤ u`
is again primitive (Galois conjugate at the same level). -/
theorem isPrimitiveRoot_zpow_of_not_dvd88 {q k : ℕ} (hq : q.Prime)
    {ω : ℂ} (hω : IsPrimitiveRoot ω (q ^ (k + 1))) {u : ℤ}
    (hu : ¬ (q : ℤ) ∣ u) :
    IsPrimitiveRoot (ω ^ u) (q ^ (k + 1)) := by
  have hcop : Nat.Coprime u.natAbs (q ^ (k + 1)) := by
    rw [Nat.coprime_pow_right_iff (Nat.succ_pos k),
      Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hq]
    intro hdvd
    apply hu
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨if 0 ≤ u then (c : ℤ) else -(c : ℤ), ?_⟩
    by_cases hu0 : 0 ≤ u <;> simp [hu0] at hc ⊢ <;> omega
  by_cases hu0 : 0 ≤ u
  · have h : ω ^ u = ω ^ u.natAbs := by
      rw [← zpow_natCast, Int.natAbs_of_nonneg hu0]
    rw [h]
    exact hω.pow_of_coprime u.natAbs hcop
  · have h : ω ^ u = (ω ^ u.natAbs)⁻¹ := by
      rw [← zpow_natCast, ← _root_.zpow_neg]
      congr 1
      omega
    rw [h]
    exact (hω.pow_of_coprime u.natAbs hcop).inv

/-- **Galois transfer at a prime-power level**: for `ω` primitive
of order `q^{k+1}` and `q ∤ u`, the mask vanishes at `ω^u` iff it
vanishes at `ω`.  Both directions go through the equal
matched-group multiplicities (87B2 `cnt_eq_of_mask_eq_zero87B2`
and `mask_eq_zero_of_cnt_eq88` above); no rank hypothesis. -/
theorem mask_eq_zero_iff_of_not_dvd88 {I : Type*} [Fintype I]
    [DecidableEq I] {q k : ℕ} (hq : q.Prime) {ω : ℂ}
    (hω : IsPrimitiveRoot ω (q ^ (k + 1))) (hω0 : ω ≠ 0)
    (z : I → ℤ) {u : ℤ} (hu : ¬ (q : ℤ) ∣ u) :
    Paqbr87B2.mask87B2 ω z u = 0
      ↔ Paqbr87B2.mask87B2 ω z 1 = 0 := by
  have hωu : IsPrimitiveRoot (ω ^ u) (q ^ (k + 1)) :=
    isPrimitiveRoot_zpow_of_not_dvd88 hq hω hu
  have hωu0 : ω ^ u ≠ 0 := zpow_ne_zero u hω0
  have hmasku : Paqbr87B2.mask87B2 (ω ^ u) z 1
      = Paqbr87B2.mask87B2 ω z u := by
    rw [Paqbr87B2.mask_pow87B2 ω z u 1, mul_one]
  constructor
  · intro h
    apply mask_eq_zero_of_cnt_eq88 hq hω hω0 z
    intro r hr j hj
    have hcnt := Paqbr87B2.cnt_eq_of_mask_eq_zero87B2 hq hωu hωu0 z
      (by rw [hmasku]; exact h) hr hj (Nat.zero_lt_of_lt hj)
    simpa using hcnt
  · intro h
    rw [← hmasku]
    apply mask_eq_zero_of_cnt_eq88 hq hωu hωu0 z
    intro r hr j hj
    have hcnt := Paqbr87B2.cnt_eq_of_mask_eq_zero87B2 hq hω hω0 z
      h hr hj (Nat.zero_lt_of_lt hj)
    simpa using hcnt

/-- Mask at the negative difference is the conjugate mask
(unit root), so support adjacency is symmetric. -/
theorem mask88_neg {I : Type*} [Fintype I] {ζ : ℂ}
    (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (d : ℤ) :
    mask88 ζ z (-d) = star (mask88 ζ z d) := by
  unfold mask88 Paqbr87B2.mask87B2
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro ξ _
  rw [Paqbr87B1.star_zpow_unit hstar]
  congr 1
  ring

theorem adjSupp_symm88 {I : Type*} [Fintype I] {ζ : ℂ}
    (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (n : ℕ) (w : ℕ → ℚ)
    {x y : ℕ} (h : Paqbr87B2.adjSupp87B2 ζ z n w x y) :
    Paqbr87B2.adjSupp87B2 ζ z n w y x := by
  rw [adjSupp_iff_mask88] at h ⊢
  obtain ⟨hx, hy, hwx, hwy, hxy, hmask⟩ := h
  refine ⟨hy, hx, hwy, hwx, Ne.symm hxy, ?_⟩
  have hneg : (y : ℤ) - (x : ℤ) = -((x : ℤ) - (y : ℤ)) := by ring
  rw [hneg, mask88_neg hstar]
  intro h0
  apply hmask
  have := congrArg star h0
  simpa using this

theorem compSupp_symm88 {I : Type*} [Fintype I] {ζ : ℂ}
    (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (n : ℕ) (w : ℕ → ℚ)
    {x y : ℕ} (h : Paqbr87B2.compSupp87B2 ζ z n w x y) :
    Paqbr87B2.compSupp87B2 ζ z n w y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hadj ih =>
      exact Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single
          (adjSupp_symm88 hstar z n w hadj)) ih


/-! ## Least coset (Lemma 2.2 setup) -/

/-- Support of `w` (representatives `< n`) lies in the residue
class of `x₀` modulo `m`: the coset `x₀ + mℤ` in `Z_n`. -/
def InCoset88 (m x₀ n : ℕ) (w : ℕ → ℚ) : Prop :=
  ∀ x : ℕ, x < n → 0 < w x → x % m = x₀ % m

theorem dvd_sub_of_mod_eq88 {m a c : ℕ} (h : a % m = c % m) :
    (m : ℤ) ∣ (a : ℤ) - (c : ℤ) := by
  have hmod : (a : ℤ) ≡ (c : ℤ) [ZMOD (m : ℤ)] := by
    show (a : ℤ) % (m : ℤ) = (c : ℤ) % (m : ℤ)
    rw [← Int.natCast_mod, ← Int.natCast_mod, h]
  obtain ⟨u, hu⟩ := Int.modEq_iff_dvd.mp hmod
  exact ⟨-u, by linear_combination -hu⟩

theorem mod_eq_of_dvd_sub88 {m a c : ℕ}
    (h : (m : ℤ) ∣ (a : ℤ) - (c : ℤ)) : a % m = c % m := by
  have h' : (m : ℤ) ∣ (c : ℤ) - (a : ℤ) := by
    obtain ⟨u, hu⟩ := h
    exact ⟨-u, by linear_combination -hu⟩
  have hmod : (a : ℤ) ≡ (c : ℤ) [ZMOD (m : ℤ)] :=
    Int.modEq_iff_dvd.mpr h'
  have h1 : ((a % m : ℕ) : ℤ) = ((c % m : ℕ) : ℤ) := by
    rw [Int.natCast_mod, Int.natCast_mod]
    exact hmod
  exact_mod_cast h1

/-- **Least coset exists**: for a support point `x₀`, some maximal
`r ≤ b` has `supp w` in one class modulo `q^r` (coset of size
`q^{b-r}` in `Z_{q^b}`), and if `r < b` not in one class modulo
`q^{r+1}`. -/
theorem exists_least_coset88 {q b x₀ : ℕ} (_hq : q.Prime)
    (w : ℕ → ℚ) :
    ∃ r : ℕ, r ≤ b ∧ InCoset88 (q ^ r) x₀ (q ^ b) w
      ∧ (r < b → ¬ InCoset88 (q ^ (r + 1)) x₀ (q ^ b) w) := by
  classical
  set P : ℕ → Prop := fun r => InCoset88 (q ^ r) x₀ (q ^ b) w with hP
  set r := Nat.findGreatest P b with hr
  have hP0 : P 0 := by
    intro x _ _
    show x % 1 = x₀ % 1
    rw [Nat.mod_one, Nat.mod_one]
  have hrle : r ≤ b := Nat.findGreatest_le b
  have hPr : P r := Nat.findGreatest_spec (Nat.zero_le b) hP0
  refine ⟨r, hrle, hPr, ?_⟩
  intro hrb hnext
  have hle : r + 1 ≤ r :=
    Nat.le_findGreatest hrb hnext
  omega

/-- **Lemma 2.2, connected direction**: if `supp w` lies in a
least coset (modulo `q^r`, not modulo `q^{r+1}`, `r < b`) and the
mask at the primitive `q^{b-r}`-th root `ζ^{q^r}` does not vanish
(`F[L] ≠ 0`, `L = q^{b-r}`), then the support row graph is
connected.  Proof: two support points in different classes modulo
`q^{r+1}` differ by `q^r·u` with `q ∤ u`, so by Galois transfer
their mask is nonzero and they are adjacent; the two hubs `x₀`
and a point outside its `q^{r+1}`-class (leastness) connect
everything.  No rank hypothesis. -/
theorem compSupp_of_mask_ne_zero88 {I : Type*} [Fintype I]
    [DecidableEq I] {q b r x₀ : ℕ} (hq : q.Prime) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (q ^ b)) (hζ0 : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (w : ℕ → ℚ)
    (hr : r < b) (hx₀ : x₀ < q ^ b) (hwx₀ : 0 < w x₀)
    (hcoset : InCoset88 (q ^ r) x₀ (q ^ b) w)
    (hmax : ¬ InCoset88 (q ^ (r + 1)) x₀ (q ^ b) w)
    (hmask : mask88 ζ z ((q ^ r : ℕ) : ℤ) ≠ 0)
    {x y : ℕ} (hx : x < q ^ b) (hwx : 0 < w x)
    (hy : y < q ^ b) (hwy : 0 < w y) :
    Paqbr87B2.compSupp87B2 ζ z (q ^ b) w x y := by
  obtain ⟨t, htlt, hwt, htmod⟩ :
      ∃ t : ℕ, t < q ^ b ∧ 0 < w t
        ∧ t % (q ^ (r + 1)) ≠ x₀ % (q ^ (r + 1)) := by
    by_contra hcon
    push Not at hcon
    exact hmax (fun a ha hwa => hcon a ha hwa)
  have ht : t < q ^ b ∧ 0 < w t ∧ t % (q ^ (r + 1)) ≠ x₀ % (q ^ (r + 1)) :=
    ⟨htlt, hwt, htmod⟩
  have hadj : ∀ a c : ℕ, a < q ^ b → 0 < w a → c < q ^ b →
      0 < w c → a % (q ^ (r + 1)) ≠ c % (q ^ (r + 1)) →
      Paqbr87B2.adjSupp87B2 ζ z (q ^ b) w a c := by
    intro a c ha hwa hc hwc hmod
    rw [adjSupp_iff_mask88]
    refine ⟨ha, hc, hwa, hwc, fun hac => hmod (by rw [hac]), ?_⟩
    obtain ⟨u, hu⟩ := dvd_sub_of_mod_eq88
      ((hcoset a ha hwa).trans (hcoset c hc hwc).symm)
    have hqu : ¬ (q : ℤ) ∣ u := by
      rintro ⟨v, hv⟩
      apply hmod
      apply mod_eq_of_dvd_sub88
      refine ⟨v, ?_⟩
      rw [hu, hv]
      push_cast
      rw [pow_succ]
      ring
    intro h0
    apply hmask
    have hω : IsPrimitiveRoot (ζ ^ (q ^ r)) (q ^ (b - r)) :=
      isPrimitiveRoot_pow_q88 hq hζ hr.le
    have hk : b - r = (b - r - 1) + 1 := by omega
    have hω' : IsPrimitiveRoot (ζ ^ (q ^ r)) (q ^ ((b - r - 1) + 1)) := by
      rwa [hk] at hω
    have hmasku : Paqbr87B2.mask87B2 (ζ ^ (q ^ r)) z u = 0 := by
      have h1 : Paqbr87B2.mask87B2 (ζ ^ ((q ^ r : ℕ) : ℤ)) z u
          = mask88 ζ z ((a : ℤ) - (c : ℤ)) := by
        rw [Paqbr87B2.mask_pow87B2]
        unfold mask88
        congr 1
        rw [hu]
      rw [zpow_natCast] at h1
      rw [h1]
      exact h0
    have htransfer := (mask_eq_zero_iff_of_not_dvd88 hq hω'
      (pow_ne_zero _ hζ0) z hqu).mp hmasku
    have h2 : Paqbr87B2.mask87B2 (ζ ^ (q ^ r)) z 1
        = mask88 ζ z ((q ^ r : ℕ) : ℤ) := by
      have h3 : Paqbr87B2.mask87B2 (ζ ^ ((q ^ r : ℕ) : ℤ)) z 1
          = mask88 ζ z (((q ^ r : ℕ) : ℤ) * 1) := by
        rw [Paqbr87B2.mask_pow87B2]
        rfl
      rw [zpow_natCast] at h3
      rwa [mul_one] at h3
    rw [h2] at htransfer
    exact htransfer
  have hhub : ∀ a : ℕ, a < q ^ b → 0 < w a →
      Paqbr87B2.compSupp87B2 ζ z (q ^ b) w a x₀ := by
    intro a ha hwa
    by_cases hamod : a % (q ^ (r + 1)) = x₀ % (q ^ (r + 1))
    · exact Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single
          (hadj a t ha hwa ht.1 ht.2.1
            (by rw [hamod]; exact fun h => ht.2.2 h.symm)))
        (Relation.ReflTransGen.single
          (hadj t x₀ ht.1 ht.2.1 hx₀ hwx₀ ht.2.2))
    · exact Relation.ReflTransGen.single
        (hadj a x₀ ha hwa hx₀ hwx₀ hamod)
  exact Relation.ReflTransGen.trans (hhub x hx hwx)
    (compSupp_symm88 hstar z (q ^ b) w (hhub y hy hwy))

/-- **Song–Wang Lemma 2.2 (actual assembly)**: in `Z_{q^b}` with
primitive root `ζ`, frequency list `z` and weights `w` with a
support point `x₀`, if the support row graph has two points in
different components, then for the least coset size
`L = q^{b-r}` (`supp w` in one class modulo `q^r`, not modulo
`q^{r+1}`, `r < b`) one has `F[L] = 0`: the mask at the primitive
`L`-th root `ζ^{q^r}` vanishes, and consequently the frequency
multiplicities in each matched group modulo `L` are all equal
(the input Lemma 2.3's channel matching consumes). -/
theorem lemma22_88 {I : Type*} [Fintype I] [DecidableEq I]
    {q b x₀ : ℕ} (hq : q.Prime) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (q ^ b)) (hζ0 : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (w : ℕ → ℚ)
    (hx₀ : x₀ < q ^ b) (hwx₀ : 0 < w x₀)
    (hdis : ∃ x y : ℕ, x < q ^ b ∧ 0 < w x ∧ y < q ^ b ∧ 0 < w y
      ∧ ¬ Paqbr87B2.compSupp87B2 ζ z (q ^ b) w x y) :
    ∃ r : ℕ, r < b ∧ InCoset88 (q ^ r) x₀ (q ^ b) w
      ∧ ¬ InCoset88 (q ^ (r + 1)) x₀ (q ^ b) w
      ∧ mask88 ζ z ((q ^ r : ℕ) : ℤ) = 0
      ∧ Paqbr87B2.mask87B2 (ζ ^ (q ^ r)) z 1 = 0
      ∧ ∀ s : ℕ, s < q ^ (b - r - 1) → ∀ j : ℕ, j < q →
          Paqbr87B2.cnt87B2 z (q ^ (b - r)) (s + j * q ^ (b - r - 1))
            = Paqbr87B2.cnt87B2 z (q ^ (b - r)) s := by
  obtain ⟨r, hrle, hcoset, hmax⟩ := exists_least_coset88 hq w
  obtain ⟨x, y, hx, hwx, hy, hwy, hxy⟩ := hdis
  have hr : r < b := by
    by_contra hcon
    have hrb : r = b := le_antisymm hrle (Nat.le_of_not_lt hcon)
    subst hrb
    have hxx : x = x₀ := by
      have h := hcoset x hx hwx
      rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hx₀] at h
    have hyy : y = x₀ := by
      have h := hcoset y hy hwy
      rwa [Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hx₀] at h
    exact hxy (by rw [hxx, hyy]; exact Relation.ReflTransGen.refl)
  have hmask : mask88 ζ z ((q ^ r : ℕ) : ℤ) = 0 := by
    by_contra hne
    exact hxy (compSupp_of_mask_ne_zero88 hq hζ hζ0 hstar z w hr
      hx₀ hwx₀ hcoset (hmax hr) hne hx hwx hy hwy)
  have hω : IsPrimitiveRoot (ζ ^ (q ^ r)) (q ^ (b - r)) :=
    isPrimitiveRoot_pow_q88 hq hζ hr.le
  have hk : b - r = (b - r - 1) + 1 := by omega
  have hω' : IsPrimitiveRoot (ζ ^ (q ^ r)) (q ^ ((b - r - 1) + 1)) := by
    rwa [hk] at hω
  have hmask1 : Paqbr87B2.mask87B2 (ζ ^ (q ^ r)) z 1 = 0 := by
    have h3 : Paqbr87B2.mask87B2 (ζ ^ ((q ^ r : ℕ) : ℤ)) z 1
        = mask88 ζ z (((q ^ r : ℕ) : ℤ) * 1) := by
      rw [Paqbr87B2.mask_pow87B2]
      rfl
    rw [zpow_natCast, mul_one] at h3
    rw [h3]
    exact hmask
  refine ⟨r, hr, hcoset, hmax hr, hmask, hmask1, ?_⟩
  intro s hs j hj
  have hcnt := Paqbr87B2.cnt_eq_of_mask_eq_zero87B2 hq hω'
    (pow_ne_zero _ hζ0) z hmask1 hs hj (Nat.zero_lt_of_lt hj)
  have hk2 : (b - r - 1) + 1 = b - r := by omega
  rw [hk2] at hcnt
  simpa using hcnt


/-! ## Bridges to the 87B1/B3 models -/

/-- 87B1's `weightProj` on `Fin n` is 87B2's `proj87B2` on
representatives (same entry formula (2.2)). -/
theorem weightProj_eq_proj88 {I : Type*} [Fintype I] {ζ : ℂ}
    (hζ : ζ ≠ 0) (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (n : ℕ)
    (w : Fin n → ℚ) :
    Paqbr87B1.weightProj ζ z (fun x : Fin n => (x : ℤ)) w
      = Paqbr87B2.proj87B2 ζ z n
          (fun x => if h : x < n then w ⟨x, h⟩ else 0) := by
  ext ξ η
  rw [Paqbr87B1.weightProj_entry hζ hstar,
    Paqbr87B2.proj87B2_apply]
  have hterm : (∑ x : Fin n, (w x : ℂ)
        * ζ ^ ((x : ℤ) * (z η - z ξ)))
      = ∑ x : Fin n,
          ((if h : x.val < n then w ⟨x.val, h⟩ else 0 : ℚ) : ℂ)
            * ζ ^ ((x.val : ℤ) * (z η - z ξ)) := by
    apply Finset.sum_congr rfl
    intro x _
    simp [x.isLt]
  rw [hterm]
  exact Fin.sum_univ_eq_sum_range
    (fun x => ((if h : x < n then w ⟨x, h⟩ else 0 : ℚ) : ℂ)
      * ζ ^ ((x : ℤ) * (z η - z ξ))) n

/-- 87B1's `SatisfiesRd87` and 87B3's `Rd87` are the same
component-weight condition (2.4). -/
theorem satisfiesRd_iff_Rd88 {I X : Type*} [Fintype I] [Fintype X]
    (p d : ℕ) (ζ : ℂ) (z : I → ℤ) (pos : X → ℤ) (w : X → ℚ) :
    Paqbr87B1.SatisfiesRd87 p d ζ z pos w
      ↔ Paqbr87B3.Rd87 p d z pos ζ w :=
  Iff.rfl

/-- Connected case of the `R_d` recursion (87B3
`Rd_of_connected87`), in 87B1's `SatisfiesRd87` form: if the row
graph is connected and `σ ∈ p^{-d}Z_{(p)}` then `R_d` holds. -/
theorem satisfiesRd_of_connected88 {I X : Type*} [Fintype I]
    [Fintype X] {p d : ℕ} (ζ : ℂ) (z : I → ℤ) (pos : X → ℤ)
    (w : X → ℚ)
    (hconn : ∀ x y : X, Paqbr83C1.RowComp83C1 z pos ζ y x)
    (hσ : Paqbr83C1.InLocal83C1 p d (∑ x : X, w x)) :
    Paqbr87B1.SatisfiesRd87 p d ζ z pos w :=
  (satisfiesRd_iff_Rd88 p d ζ z pos w).mpr
    (Paqbr87B3.Rd_of_connected87 z pos ζ w hconn hσ)

/-- `R_d` gives `σ ∈ p^{-d}Z_{(p)}` (87B1 (2.3)+(2.4)), stated
for 87B3's `Rd87`. -/
theorem totalWeight_inLocal_of_Rd88 {I X : Type*} [Fintype I]
    [Fintype X] [DecidableEq X] {p d : ℕ} (hp : p.Prime) {ζ : ℂ}
    (hζ : ζ ≠ 0) (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (pos : X → ℤ)
    (w : X → ℚ) (hRd : Paqbr87B3.Rd87 p d z pos ζ w) :
    Paqbr83C1.InLocal83C1 p d (Paqbr87B1.totalWeight w) :=
  Paqbr87B1.totalWeight_inLocal_of_Rd hp hζ hstar z pos w
    ((satisfiesRd_iff_Rd88 p d ζ z pos w).mpr hRd)

/-! ## Lemma 2.2 assembly with ambient reduction and channels -/

/-- **Lemma 2.2 assembly**: under the disconnectedness hypothesis,
the least-coset level `L = q^{b-r} = q·T` from `lemma22_88`
additionally gives, on the actual model: ambient reduction to
`Z_L` (87B2 §2.2: total weight preserved, reduced weighted
projection still orthogonal), the channel total identity
`∑_s σ_s = qσ` and `R_d` transfer across channels (87B2 Lemma
2.3 denominator step, `p ∤ q`), and a common denominator clearing
the Gram projection entries and `σ` (87B1).  The remaining input
for Lemma 2.4's induction is exactly the matched presentation
`I ≃ G × Fin q` (from the equal multiplicities proved here) plus
induction on the `q`-exponent; it is not assumed. -/
theorem lemma22_assembly88 {I : Type*} [Fintype I] [DecidableEq I]
    {q b x₀ p d : ℕ} (hq : q.Prime) (hp : p.Prime) (hpq : ¬ p ∣ q)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (q ^ b)) (hζ0 : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (w : ℕ → ℚ)
    (hw : ∀ x : ℕ, x < q ^ b → 0 ≤ w x)
    (hx₀ : x₀ < q ^ b) (hwx₀ : 0 < w x₀)
    (hPh : (Paqbr87B2.proj87B2 ζ z (q ^ b) w)ᴴ
      = Paqbr87B2.proj87B2 ζ z (q ^ b) w)
    (hP : Paqbr87B2.proj87B2 ζ z (q ^ b) w
        * Paqbr87B2.proj87B2 ζ z (q ^ b) w
      = Paqbr87B2.proj87B2 ζ z (q ^ b) w)
    (hdis : ∃ x y : ℕ, x < q ^ b ∧ 0 < w x ∧ y < q ^ b ∧ 0 < w y
      ∧ ¬ Paqbr87B2.compSupp87B2 ζ z (q ^ b) w x y) :
    ∃ r : ℕ, r < b ∧ InCoset88 (q ^ r) x₀ (q ^ b) w
      ∧ ¬ InCoset88 (q ^ (r + 1)) x₀ (q ^ b) w
      ∧ mask88 ζ z ((q ^ r : ℕ) : ℤ) = 0
      ∧ (∀ s : ℕ, s < q ^ (b - r - 1) → ∀ j : ℕ, j < q →
          Paqbr87B2.cnt87B2 z (q ^ (b - r)) (s + j * q ^ (b - r - 1))
            = Paqbr87B2.cnt87B2 z (q ^ (b - r)) s)
      ∧ q ^ (b - r) = q * q ^ (b - r - 1)
      ∧ Paqbr87B2.total87B2 (q ^ (b - r))
          (Paqbr87B2.restrictWeight87B2 (x₀ % q ^ r) (q ^ r) w)
        = Paqbr87B2.total87B2 (q ^ b) w
      ∧ (Paqbr87B2.proj87B2 (ζ ^ ((q ^ r : ℕ) : ℤ)) z (q ^ (b - r))
            (Paqbr87B2.restrictWeight87B2 (x₀ % q ^ r) (q ^ r) w))ᴴ
          = Paqbr87B2.proj87B2 (ζ ^ ((q ^ r : ℕ) : ℤ)) z (q ^ (b - r))
            (Paqbr87B2.restrictWeight87B2 (x₀ % q ^ r) (q ^ r) w)
      ∧ Paqbr87B2.proj87B2 (ζ ^ ((q ^ r : ℕ) : ℤ)) z (q ^ (b - r))
            (Paqbr87B2.restrictWeight87B2 (x₀ % q ^ r) (q ^ r) w)
          * Paqbr87B2.proj87B2 (ζ ^ ((q ^ r : ℕ) : ℤ)) z (q ^ (b - r))
            (Paqbr87B2.restrictWeight87B2 (x₀ % q ^ r) (q ^ r) w)
        = Paqbr87B2.proj87B2 (ζ ^ ((q ^ r : ℕ) : ℤ)) z (q ^ (b - r))
            (Paqbr87B2.restrictWeight87B2 (x₀ % q ^ r) (q ^ r) w)
      ∧ (∑ s ∈ range q, Paqbr87B2.total87B2 (q ^ (b - r - 1))
            (Paqbr87B2.channelWeight87B2 q
              (Paqbr87B2.restrictWeight87B2 (x₀ % q ^ r) (q ^ r) w) s))
        = q * Paqbr87B2.total87B2 (q ^ (b - r))
            (Paqbr87B2.restrictWeight87B2 (x₀ % q ^ r) (q ^ r) w)
      ∧ (∀ s : ℕ, ∀ C : Finset ℕ,
          Paqbr83C1.InLocal83C1 p d
              (∑ t ∈ C, Paqbr87B2.channelWeight87B2 q
                (Paqbr87B2.restrictWeight87B2 (x₀ % q ^ r) (q ^ r) w)
                s t)
            ↔ Paqbr83C1.InLocal83C1 p d
              (∑ x ∈ C.image (fun t => s + q * t),
                Paqbr87B2.restrictWeight87B2 (x₀ % q ^ r) (q ^ r) w x))
      ∧ ∃ D : ℕ, 0 < D ∧ ∃ m : Fin (q ^ b) → ℤ,
          (∀ x : Fin (q ^ b), w x.val = m x / D)
          ∧ (∀ ξ η : I, (D : ℂ)
              * Paqbr87B1.weightProj ζ z
                  (fun x : Fin (q ^ b) => (x : ℤ))
                  (fun x : Fin (q ^ b) => w x.val) ξ η
              = ∑ x : Fin (q ^ b), (m x : ℂ)
                  * ζ ^ ((x : ℤ) * (z η - z ξ)))
          ∧ Paqbr87B1.totalWeight (fun x : Fin (q ^ b) => w x.val)
              = (∑ x : Fin (q ^ b), m x) / D := by
  obtain ⟨r, hr, hcoset, hmax, hmask, -, hcnt⟩ :=
    lemma22_88 hq hζ hζ0 hstar z w hx₀ hwx₀ hdis
  have hL : q ^ (b - r) = q * q ^ (b - r - 1) := by
    have hk : b - r = (b - r - 1) + 1 := by omega
    rw [hk]
    exact pow_succ' q _
  have hLm : q ^ (b - r) * q ^ r = q ^ b := by
    rw [← pow_add]
    congr 1
    omega
  have ha : x₀ % q ^ r < q ^ r :=
    Nat.mod_lt _ (pow_pos hq.pos r)
  have hsupp : ∀ x ∈ range (q ^ (b - r) * q ^ r),
      (∀ t ∈ range (q ^ (b - r)), x ≠ x₀ % q ^ r + q ^ r * t) →
      w x = 0 := by
    intro x hx hnot
    rw [Finset.mem_range, hLm] at hx
    by_contra hwx
    have hwpos : 0 < w x := lt_of_le_of_ne (hw x hx) (Ne.symm hwx)
    have hmod : x % q ^ r = x₀ % q ^ r := hcoset x hx hwpos
    apply hnot (x / q ^ r)
    · rw [Finset.mem_range]
      apply Nat.div_lt_of_lt_mul
      rw [mul_comm, hLm]
      exact hx
    · have hdecomp := Nat.div_add_mod x (q ^ r)
      rw [hmod] at hdecomp
      omega
  have htotal : Paqbr87B2.total87B2 (q ^ (b - r))
        (Paqbr87B2.restrictWeight87B2 (x₀ % q ^ r) (q ^ r) w)
      = Paqbr87B2.total87B2 (q ^ b) w := by
    have h := Paqbr87B2.total_ambient87B2 ha (pow_pos hq.pos r) w hsupp
    rwa [hLm] at h
  have hproj := Paqbr87B2.proj_ambient87B2_isProj hζ0 hstar z ha
    (pow_pos hq.pos r) w hsupp
    (by rwa [hLm]) (by rwa [hLm])
  have hchannel : (∑ s ∈ range q,
        Paqbr87B2.total87B2 (q ^ (b - r - 1))
          (Paqbr87B2.channelWeight87B2 q
            (Paqbr87B2.restrictWeight87B2 (x₀ % q ^ r) (q ^ r) w) s))
      = q * Paqbr87B2.total87B2 (q ^ (b - r))
          (Paqbr87B2.restrictWeight87B2 (x₀ % q ^ r) (q ^ r) w) := by
    have h := Paqbr87B2.channel_total_sum87B2 q (q ^ (b - r - 1))
      (Paqbr87B2.restrictWeight87B2 (x₀ % q ^ r) (q ^ r) w)
    rwa [← hL] at h
  refine ⟨r, hr, hcoset, hmax, hmask, hcnt, hL, htotal,
    hproj.1, hproj.2, hchannel, ?_, ?_⟩
  · intro s C
    exact Paqbr87B2.inLocal_channel87B2 hp hq.pos hpq _ s C
  · exact Paqbr87B1.exists_denom_clearing_entries hζ0 hstar z
      (fun x : Fin (q ^ b) => (x : ℤ)) (fun x : Fin (q ^ b) => w x.val)


/-! ## Regression (true calls) -/

/-- Regression: `q = 2`, `b = 1`, `ζ = -1`, frequencies `![0,1]`,
weights `1/2` on both points of `Z_2`.  The mask at difference
`1` is `1 + (-1) = 0`, so the support graph is disconnected;
`lemma22_88` must produce least coset `r = 0`, `L = 2`,
`F[2] = 0` and equal multiplicities modulo `2`. -/
theorem regression88B1 :
    mask88 (-1 : ℂ) ![0, 1] 1 = 0
      ∧ Paqbr87B2.cnt87B2 ![0, 1] 2 1
          = Paqbr87B2.cnt87B2 ![0, 1] 2 0
      ∧ InCoset88 1 0 2 (fun x => if x < 2 then (1 : ℚ) / 2 else 0)
      ∧ ¬ InCoset88 2 0 2 (fun x => if x < 2 then (1 : ℚ) / 2 else 0) := by
  set w : ℕ → ℚ := fun x => if x < 2 then (1 : ℚ) / 2 else 0 with hwdef
  have hζ : IsPrimitiveRoot (-1 : ℂ) (2 ^ 1) := by
    show IsPrimitiveRoot (-1 : ℂ) 2
    refine ⟨by norm_num, ?_⟩
    intro l hl
    rcases Nat.even_or_odd l with hev | hodd
    · exact hev.two_dvd
    · rw [hodd.neg_one_pow] at hl
      norm_num at hl
  have hstar : star (-1 : ℂ) = (-1 : ℂ)⁻¹ := by simp
  have hmask1 : mask88 (-1 : ℂ) ![0, 1] (-1) = 0 := by
    unfold mask88 Paqbr87B2.mask87B2
    rw [Fin.sum_univ_two]
    norm_num
  have hnotcomp : ¬ Paqbr87B2.compSupp87B2 (-1 : ℂ) ![0, 1]
      (2 ^ 1) w 0 1 := by
    have hinv : ∀ a : ℕ,
        Paqbr87B2.compSupp87B2 (-1 : ℂ) ![0, 1] (2 ^ 1) w 0 a
          → a = 0 := by
      intro a ha
      induction ha with
      | refl => rfl
      | @tail b c _ hadj ih =>
          subst ih
          rw [adjSupp_iff_mask88] at hadj
          obtain ⟨-, hc, -, -, hne, hmask⟩ := hadj
          have hc1 : c = 1 := by omega
          subst hc1
          exact absurd (by simpa using hmask1) hmask
    intro hcomp
    have := hinv 1 hcomp
    omega
  obtain ⟨r, hr, hcoset, hmax, hmask, -, hcnt⟩ := lemma22_88
    (q := 2) (b := 1) (x₀ := 0) (by norm_num) hζ (by norm_num) hstar ![0, 1] w
    (by norm_num) (by norm_num [hwdef])
    ⟨0, 1, by norm_num, by norm_num [hwdef], by norm_num,
      by norm_num [hwdef], hnotcomp⟩
  have hr0 : r = 0 := by omega
  subst hr0
  refine ⟨?_, ?_, hcoset, hmax⟩
  · simpa using hmask
  · have h := hcnt 0 (by norm_num) 1 (by norm_num)
    simpa using h

/-- Regression: connected `R_d` recursion (87B3) in 87B1 form,
frequencies `![0,0]` (mask identically `2`, graph connected). -/
example : Paqbr87B1.SatisfiesRd87 3 0 (-1 : ℂ) ![0, 0]
    (fun x : Fin 2 => (x : ℤ)) (fun _ => (1 : ℚ) / 2) := by
  apply satisfiesRd_of_connected88
  · intro x y
    by_cases hxy : x = y
    · subst hxy
      exact Relation.ReflTransGen.refl
    · apply Relation.ReflTransGen.single
      refine ⟨fun h => hxy h.symm, ?_⟩
      simp [Fin.sum_univ_two]
  · refine ⟨1, 1, by norm_num, ?_⟩
    norm_num [Fin.sum_univ_two]

/-! ## Residual (exact, not assumed)

Proved here: Song–Wang Lemma 2.2 in the form recorded in the
Batch87 B-module notes (least coset size `L = q^{b-r}`,
`F[L] = 0` when the support row graph has at least two
components), with the equal matched-group multiplicities,
ambient reduction to `Z_L`, channel totals, `R_d` channel
transfer and common-denominator clearing assembled on the actual
frequency/weight model.  No full-row-rank hypothesis was used;
`hTwoPrimary'` is not claimed.

Not proved here (precise remaining inputs for the next lines):
1. Lemma 2.4 induction assembly: constructing the matched
   presentation `I ≃ G × Fin q` from the equal multiplicities
   proved here, channel component correspondence in that
   presentation (87B2 `compSupp_channel87B2`), and induction on
   the `q`-exponent to `w(C) = q^{-r_C}σ` for every component.
2. Lemma 2.5 cyclotomic coefficient-comparison step.
3. Lemma 3.1 disconnected case and Theorem 2 induction, which
   consume Lemma 2.2/2.3/2.4/2.5 above.
-/

#print axioms mask_eq_zero_of_cnt_eq88
#print axioms mask_eq_zero_iff_of_not_dvd88
#print axioms exists_least_coset88
#print axioms compSupp_of_mask_ne_zero88
#print axioms lemma22_88
#print axioms lemma22_assembly88
#print axioms regression88B1


end Paqbr88B1
