module

public import Mathlib
public import PaqBRC.PaqbrBatch87B1
public import PaqBRC.PaqbrBatch87B2
public import PaqBRC.PaqbrBatch87B3
public import PaqBRC.PaqbrBatch87C1
public import PaqBRC.PaqbrBatch87C2
public import PaqBRC.PaqbrBatch87C3

@[expose] public section

/-!
# Batch88 C2: Song–Wang Lemma 4.4 `R_v` production interface and
# instantiation of the 87C3 `hweight` input

Source: Song–Wang, arXiv:2611.38476v1, §4.2–4.4 (row classes
`C_{v,ε}`, `X_{v,ε,α} = C_{v,ε} ∩ A_α`, weight (4.5)
`w_X(t) = |{x ∈ X : t(x) = t}| / μ`, `μ = c/q`, `c = p^v |C|`
by (4.2)), Lemma 4.4 (`R_v` for `w_X`: every row-graph component
weight lies in `p^{-v} Z_(p)`), §5.1 (total weight
`w_X(Z_{q^{b-1}}) = |C ∩ A_α| / μ`).

## What is proved here

* The three lines' row classes are literally the same finset:
  87C3 `pClass87 A v ε` = 87C2 `pClass87C2 A v ε` =
  87C1 `rowClassP87C1 p v ε A`, and
  `qCnt87 (pClass87 A v ε) α = (rowClass87C2 A v ε α).card`,
  `prop87 (pClass87 A v ε) α = prop87C2 (pClass87C2 A v ε) α`.
* **Total weight in `hweight` form** (Lemma 4.4 output shape):
  `totalWeight87C2 A (rowClass87C2 A v ε α)
     = qCnt87 (pClass87 A v ε) α / mu87C2 A`
  with `mu87C2 A = c / q`, `c = (p:ℚ)^v * (pClass87 A v ε).card`,
  whenever the (4.2) count `p^v * |C_{v,ε}| = |A|` holds; and
  (4.2) itself is *derived* from the mask zeros
  `A[p^j] = 0` (`1 ≤ j ≤ k`) via 87C1 `card_rowClassP87C1`,
  not assumed.
* **Exact equivalence**: under (4.2), the 87C3 `hweight` body
  for a single class `(v, ε, α)` is equivalent to the single
  statement `InLocal83C1 p v (totalWeight87C2 A
  (rowClass87C2 A v ε α))` — the `R_v` conclusion for the total
  weight.  No slack: `wtot`, `μ`, `c` in the existential are
  forced to be the total weight, `|A|/q`, `p^v |C|`.
* **Component production**: the total-weight `R_v` follows
  from the componentwise `R_v` in the exact form the §§2–3
  lines produce it (87B3 `Rd87` for a frequency list
  `z : I → ℤ`, root `ζ`, weights `w_X` on `Fin (q^{b-1})`),
  via 83C1 `inLocal_total_of_components83C1`.
* **Discharged cases**: `v = 0` needs no `R_0` input —
  `A[q] = 0` (87C1 `card_rowClassQ87C1`) gives total weight
  exactly `1`.  Empty row class (`qCnt = 0`) and contained
  class (`qCnt = |C|`) need no `R_v` input either (total
  weight `0`, resp. `q / p^v`).
* **Assembly**: `hweight88` produces the `hweight` hypothesis
  of 87C3 `false_of_minimal_counterexample87` *verbatim* from
  the mask zeros, `A[q] = 0`, and the remaining named gap
  below; `false_of_minimal_counterexample88` feeds it into
  87C3, so the §5 contradiction now rests on the A-line
  inputs plus that gap only.

## Remaining named gap (exact, NOT assumed as a supply Prop)

For `1 ≤ v ≤ k`, `ε < p^v`, `α < q` with
`0 < qCnt87 (pClass87 A v ε) α < (pClass87 A v ε).card`:
`InLocal83C1 p v (totalWeight87C2 A (rowClass87C2 A v ε α))`,
equivalently (component form, `hweight_of_component_Rv88`)
`Rd87 p v z (fun t : Fin (q^{b-1}) => t.val) ζ w_X` for the
actual frequency list `z = F_{v,u}` of Lemma 4.3.  This is
precisely Lemma 4.4's conclusion for `w_X`; its proof is
Lemma 4.3 (`P(F_{v,u}, w_X)` an orthogonal projection, line
C1) plus Theorem 2 (§§2–3, lines B).  By the equivalence
above it cannot be weakened for the `hweight` slot.
`hTwoPrimary'` / PAQBR are **not** claimed closed.
-/

namespace Paqbr88C2

open Finset

variable {p q a b : ℕ} {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}

/-! ## Identification of the three lines' row classes -/

theorem pClass87_eq_pClass87C2 (v ε : ℕ) :
    Paqbr87C3.pClass87 A v ε = Paqbr87C2.pClass87C2 A v ε :=
  rfl

theorem pClass87_eq_rowClassP87C1 (v ε : ℕ) :
    Paqbr87C3.pClass87 A v ε
      = Paqbr87C1.rowClassP87C1 p v ε A :=
  rfl

theorem rowClass87C2_zero_zero (α : ℕ) :
    Paqbr87C2.rowClass87C2 A 0 0 α
      = Paqbr87C1.rowClassQ87C1 q α A := by
  ext x
  rw [Paqbr87C2.mem_rowClass87C2, Paqbr87C1.mem_rowClassQ87C1]
  constructor
  · rintro ⟨hx, -, hα⟩
    exact ⟨hx, hα⟩
  · rintro ⟨hx, hα⟩
    exact ⟨hx, Nat.mod_one _, hα⟩

theorem qCnt87_eq_rowClass_card (v ε α : ℕ) :
    Paqbr87C3.qCnt87 (Paqbr87C3.pClass87 A v ε) α
      = (Paqbr87C2.rowClass87C2 A v ε α).card := by
  unfold Paqbr87C3.qCnt87
  rw [pClass87_eq_pClass87C2,
    Paqbr87C2.pClass_filter_q87C2]

theorem prop87_eq_prop87C2 (v ε α : ℕ) :
    Paqbr87C3.prop87 (Paqbr87C3.pClass87 A v ε) α
      = Paqbr87C2.prop87C2 (Paqbr87C2.pClass87C2 A v ε) α := by
  unfold Paqbr87C3.prop87 Paqbr87C2.prop87C2
  rw [qCnt87_eq_rowClass_card, pClass87_eq_pClass87C2,
    Paqbr87C2.pClass_filter_q87C2]

/-! ## Total weight `= |C ∩ A_α| / μ`, `μ = c / q`, `c = p^v |C|` -/

/-- **Weight equation in `hweight` form** (§4.3 after (4.5),
§5.1): the total weight of the actual row class is
`|C ∩ A_α| / μ` with `μ = mu87C2 A = |A| / q`. -/
theorem totalWeight_eq_qCnt_div_mu88 (hq : 0 < q) (hb : 1 ≤ b) [NeZero (q ^ b)]
    (hA : A.card ≠ 0) (v ε α : ℕ) (hα : α < q) :
    Paqbr87C2.totalWeight87C2 A (Paqbr87C2.rowClass87C2 A v ε α)
      = (Paqbr87C3.qCnt87 (Paqbr87C3.pClass87 A v ε) α : ℚ)
        / Paqbr87C2.mu87C2 A := by
  rw [Paqbr87C2.totalWeight_eq87C2 hq hb A hA v ε α hα,
    qCnt87_eq_rowClass_card]
  unfold Paqbr87C2.mu87C2
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have hA' : (A.card : ℚ) ≠ 0 := by exact_mod_cast hA
  field_simp

/-- `c = p^v |C|` equals `|A|` under the (4.2) count, as
rationals. -/
theorem c_eq_cardA88 {v ε : ℕ}
    (hCcard : p ^ v * (Paqbr87C3.pClass87 A v ε).card = A.card) :
    (p : ℚ) ^ v * (Paqbr87C3.pClass87 A v ε).card = A.card := by
  have h := congrArg (fun n : ℕ => (n : ℚ)) hCcard
  push_cast at h
  exact h

/-- `μ = c / q` with `c = p^v |C|` (paper (4.2)/(4.5)), under
the (4.2) count. -/
theorem mu_eq_c_div_q88 {v ε : ℕ}
    (hCcard : p ^ v * (Paqbr87C3.pClass87 A v ε).card = A.card) :
    Paqbr87C2.mu87C2 A
      = ((p : ℚ) ^ v * (Paqbr87C3.pClass87 A v ε).card) / q := by
  unfold Paqbr87C2.mu87C2
  rw [c_eq_cardA88 hCcard]

/-! ## The `hweight` body is exactly total-weight `R_v` -/

/-- **Lemma 4.4 output assembled into the 87C3 `hweight`
body**: given the (4.2) count and the total-weight `R_v`
conclusion `InLocal83C1 p v (totalWeight87C2 …)`, the
existential body of `hweight` in
`false_of_minimal_counterexample87` holds for this class,
with `wtot` the actual total weight, `μ = |A|/q = c/q`,
`c = p^v |C|`. -/
theorem hweight_body_of_inLocal_total88 (hp : p.Prime)
    (hq : 0 < q) (hb : 1 ≤ b) [NeZero (q ^ b)]
    (hA : A.card ≠ 0) {v ε α : ℕ} (hα : α < q)
    (hC : (Paqbr87C3.pClass87 A v ε).Nonempty)
    (hCcard : p ^ v * (Paqbr87C3.pClass87 A v ε).card = A.card)
    (hW : Paqbr83C1.InLocal83C1 p v
      (Paqbr87C2.totalWeight87C2 A
        (Paqbr87C2.rowClass87C2 A v ε α))) :
    ∃ wtot μ cA : ℚ, Paqbr83C1.InLocal83C1 p v wtot
      ∧ wtot = (Paqbr87C3.qCnt87 (Paqbr87C3.pClass87 A v ε) α : ℚ)
          / μ
      ∧ μ = cA / q
      ∧ cA = (p : ℚ) ^ v * (Paqbr87C3.pClass87 A v ε).card
      ∧ cA ≠ 0 := by
  refine ⟨Paqbr87C2.totalWeight87C2 A
      (Paqbr87C2.rowClass87C2 A v ε α),
    Paqbr87C2.mu87C2 A,
    (p : ℚ) ^ v * (Paqbr87C3.pClass87 A v ε).card,
    hW, totalWeight_eq_qCnt_div_mu88 hq hb hA v ε α hα,
    mu_eq_c_div_q88 hCcard, rfl, ?_⟩
  exact mul_ne_zero (pow_ne_zero v (by exact_mod_cast hp.ne_zero))
    (by exact_mod_cast hC.card_pos.ne')

/-- **Converse**: the `hweight` body forces `wtot` to be the
actual total weight, so it implies total-weight `R_v`.  The
gap for the `hweight` slot is therefore exactly `R_v`, with
no slack in the existential. -/
theorem inLocal_total_of_hweight_body88
    (hq : 0 < q) (hb : 1 ≤ b) [NeZero (q ^ b)]
    (hA : A.card ≠ 0) {v ε α : ℕ} (hα : α < q)
    (hCcard : p ^ v * (Paqbr87C3.pClass87 A v ε).card = A.card)
    (hbody : ∃ wtot μ cA : ℚ, Paqbr83C1.InLocal83C1 p v wtot
      ∧ wtot = (Paqbr87C3.qCnt87 (Paqbr87C3.pClass87 A v ε) α : ℚ)
          / μ
      ∧ μ = cA / q
      ∧ cA = (p : ℚ) ^ v * (Paqbr87C3.pClass87 A v ε).card
      ∧ cA ≠ 0) :
    Paqbr83C1.InLocal83C1 p v
      (Paqbr87C2.totalWeight87C2 A
        (Paqbr87C2.rowClass87C2 A v ε α)) := by
  obtain ⟨wtot, μ, cA, hwloc, hw, hμ, hcA, -⟩ := hbody
  have heq : wtot = Paqbr87C2.totalWeight87C2 A
      (Paqbr87C2.rowClass87C2 A v ε α) := by
    rw [hw, hμ, hcA, ← mu_eq_c_div_q88 hCcard,
      ← totalWeight_eq_qCnt_div_mu88 hq hb hA v ε α hα]
  rwa [heq] at hwloc

/-- **Exact equivalence** of the single-class `hweight` body
with total-weight `R_v`, under the (4.2) count. -/
theorem hweight_body_iff_inLocal_total88 (hp : p.Prime)
    (hq : 0 < q) (hb : 1 ≤ b) [NeZero (q ^ b)]
    (hA : A.card ≠ 0) {v ε α : ℕ} (hα : α < q)
    (hC : (Paqbr87C3.pClass87 A v ε).Nonempty)
    (hCcard : p ^ v * (Paqbr87C3.pClass87 A v ε).card = A.card) :
    (∃ wtot μ cA : ℚ, Paqbr83C1.InLocal83C1 p v wtot
      ∧ wtot = (Paqbr87C3.qCnt87 (Paqbr87C3.pClass87 A v ε) α : ℚ)
          / μ
      ∧ μ = cA / q
      ∧ cA = (p : ℚ) ^ v * (Paqbr87C3.pClass87 A v ε).card
      ∧ cA ≠ 0)
    ↔ Paqbr83C1.InLocal83C1 p v
        (Paqbr87C2.totalWeight87C2 A
          (Paqbr87C2.rowClass87C2 A v ε α)) :=
  ⟨inLocal_total_of_hweight_body88 hq hb hA hα hCcard,
    hweight_body_of_inLocal_total88 hp hq hb hA hα hC hCcard⟩

/-! ## Discharged cases: `v = 0`, empty, contained -/

theorem inLocal_total_of_qCnt_eq_zero88 (hp : p.Prime)
    (hq : 0 < q) (hb : 1 ≤ b) [NeZero (q ^ b)]
    (hA : A.card ≠ 0) {v ε α : ℕ} (hα : α < q)
    (h0 : Paqbr87C3.qCnt87 (Paqbr87C3.pClass87 A v ε) α = 0) :
    Paqbr83C1.InLocal83C1 p v
      (Paqbr87C2.totalWeight87C2 A
        (Paqbr87C2.rowClass87C2 A v ε α)) := by
  rw [totalWeight_eq_qCnt_div_mu88 hq hb hA v ε α hα, h0]
  exact ⟨0, 1, hp.not_dvd_one, by simp⟩

theorem inLocal_total_of_qCnt_eq_card88 (hp : p.Prime)
    (hq : 0 < q) (hb : 1 ≤ b) [NeZero (q ^ b)]
    (hA : A.card ≠ 0) {v ε α : ℕ} (hα : α < q)
    (hC : (Paqbr87C3.pClass87 A v ε).Nonempty)
    (hCcard : p ^ v * (Paqbr87C3.pClass87 A v ε).card = A.card)
    (hfull : Paqbr87C3.qCnt87 (Paqbr87C3.pClass87 A v ε) α
      = (Paqbr87C3.pClass87 A v ε).card) :
    Paqbr83C1.InLocal83C1 p v
      (Paqbr87C2.totalWeight87C2 A
        (Paqbr87C2.rowClass87C2 A v ε α)) := by
  have htotal : Paqbr87C2.totalWeight87C2 A
        (Paqbr87C2.rowClass87C2 A v ε α)
      = (q : ℚ) / (p : ℚ) ^ v := by
    rw [totalWeight_eq_qCnt_div_mu88 hq hb hA v ε α hα, hfull,
      mu_eq_c_div_q88 hCcard]
    have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
    have hcard : ((Paqbr87C3.pClass87 A v ε).card : ℚ) ≠ 0 := by
      exact_mod_cast hC.card_pos.ne'
    field_simp
  rw [htotal]
  exact ⟨(q : ℤ), 1, hp.not_dvd_one, by push_cast; simp⟩

/-- **`v = 0` discharged**: if `q * |A_α| = |A|` (the
`A[q] = 0` count (4.2)), the total weight at level `0` is
exactly `1`, so `R_0` holds with no Lemma 4.4 input. -/
theorem inLocal_total_zero_level88 (hp : p.Prime)
    (hq : 0 < q) (hb : 1 ≤ b) [NeZero (q ^ b)]
    (hA : A.card ≠ 0) {α : ℕ} (hα : α < q)
    (hqcard : q * (Paqbr87C2.rowClass87C2 A 0 0 α).card
      = A.card) :
    Paqbr83C1.InLocal83C1 p 0
      (Paqbr87C2.totalWeight87C2 A
        (Paqbr87C2.rowClass87C2 A 0 0 α)) := by
  have htotal : Paqbr87C2.totalWeight87C2 A
        (Paqbr87C2.rowClass87C2 A 0 0 α) = 1 := by
    rw [Paqbr87C2.totalWeight_eq87C2 hq hb A hA 0 0 α hα]
    have h := congrArg (fun n : ℕ => (n : ℚ)) hqcard
    push_cast at h
    rw [← h]
    refine div_self (mul_ne_zero (by exact_mod_cast hq.ne') ?_)
    exact_mod_cast (fun hc => hA (by rw [← hqcard, hc, mul_zero]))
  rw [htotal]
  exact ⟨1, 1, hp.not_dvd_one, by simp⟩

/-! ## Component `R_v` (Lemma 4.4 form) produces total `R_v` -/

theorem sum_fin_rowWeight88 (v ε α : ℕ) :
    (∑ t : Fin (q ^ (b - 1)),
        Paqbr87C2.rowWeight87C2 A
          (Paqbr87C2.rowClass87C2 A v ε α) t.val)
      = Paqbr87C2.totalWeight87C2 A
          (Paqbr87C2.rowClass87C2 A v ε α) := by
  unfold Paqbr87C2.totalWeight87C2
  exact Fin.sum_univ_eq_sum_range _ _

/-- **Lemma 4.4 production step**: componentwise `R_v` for
the weights `w_X` on `Fin (q^{b-1})`, in the exact 87B3
`Rd87` form produced by the §§2–3 weighted-projection lines
for a frequency list `z` (paper `F_{v,u}`) and root `ζ`,
implies total-weight `R_v`. -/
theorem inLocal_total_of_component_Rv88 (hp : p.Prime)
    {I : Type*} [Fintype I] (z : I → ℤ) {ζ : ℂ}
    (hζ : ζ ≠ 0) (hstar : starRingEnd ℂ ζ = ζ⁻¹)
    (v ε α : ℕ)
    (hRd : Paqbr87B3.Rd87 p v z
      (fun t : Fin (q ^ (b - 1)) => (t.val : ℤ)) ζ
      (fun t : Fin (q ^ (b - 1)) =>
        Paqbr87C2.rowWeight87C2 A
          (Paqbr87C2.rowClass87C2 A v ε α) t.val)) :
    Paqbr83C1.InLocal83C1 p v
      (Paqbr87C2.totalWeight87C2 A
        (Paqbr87C2.rowClass87C2 A v ε α)) := by
  have h := Paqbr83C1.inLocal_total_of_components83C1 hp z
    (fun t : Fin (q ^ (b - 1)) => (t.val : ℤ)) hζ hstar
    (fun t : Fin (q ^ (b - 1)) =>
      Paqbr87C2.rowWeight87C2 A
        (Paqbr87C2.rowClass87C2 A v ε α) t.val) hRd
  rwa [sum_fin_rowWeight88] at h

/-! ## Assembly: the `hweight` hypothesis verbatim -/

/-- **`hweight` instantiation**: the `hweight` hypothesis of
87C3 `false_of_minimal_counterexample87`, verbatim, from
the mask zeros `A[p^j] = 0` (`1 ≤ j ≤ k`, giving (4.2) via
87C1), `A[q] = 0` (discharging `v = 0`), and total-weight
`R_v` only for interior classes at `1 ≤ v ≤ k` (empty and
contained classes are discharged above).  The last
hypothesis is the exact remaining Lemma 4.4 gap; by
`hweight_body_iff_inLocal_total88` it is also necessary. -/
theorem hweight88 (hp : p.Prime) (hq : q.Prime) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)] (hA : A.Nonempty)
    {k : ℕ} (hka : k ≤ a)
    (hmaskP : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      Paqbr83C3.fourier2 A
        (((p ^ (a - j) : ℕ) : ZMod (p ^ a)), 0) = 0)
    (hmaskQ : Paqbr83C3.fourier2 A
      (0, ((q ^ (b - 1) : ℕ) : ZMod (q ^ b))) = 0)
    (hRv : ∀ v : ℕ, 1 ≤ v → v ≤ k → ∀ ε : ℕ, ε < p ^ v →
      ∀ α : ℕ, α < q →
      0 < Paqbr87C3.qCnt87 (Paqbr87C3.pClass87 A v ε) α →
      Paqbr87C3.qCnt87 (Paqbr87C3.pClass87 A v ε) α
        < (Paqbr87C3.pClass87 A v ε).card →
      Paqbr83C1.InLocal83C1 p v
        (Paqbr87C2.totalWeight87C2 A
          (Paqbr87C2.rowClass87C2 A v ε α))) :
    ∀ v : ℕ, v ≤ k → ∀ ε : ℕ, ε < p ^ v →
      (Paqbr87C3.pClass87 A v ε).Nonempty → ∀ α : ℕ, α < q →
      ∃ wtot μ cA : ℚ, Paqbr83C1.InLocal83C1 p v wtot
        ∧ wtot
            = (Paqbr87C3.qCnt87 (Paqbr87C3.pClass87 A v ε) α : ℚ)
              / μ
        ∧ μ = cA / q
        ∧ cA = (p : ℚ) ^ v * (Paqbr87C3.pClass87 A v ε).card
        ∧ cA ≠ 0 := by
  intro v hvk ε hε hC α hα
  have hCcard : p ^ v * (Paqbr87C3.pClass87 A v ε).card
      = A.card := by
    rw [pClass87_eq_rowClassP87C1]
    exact Paqbr87C1.card_rowClassP87C1 hp hka hmaskP v hvk ε hε
  apply hweight_body_of_inLocal_total88 hp hq.pos hb
    hA.card_pos.ne' hα hC hCcard
  rcases Nat.eq_zero_or_pos v with rfl | hv1
  · have hε0 : ε = 0 := by simpa using hε
    subst hε0
    apply inLocal_total_zero_level88 hp hq.pos hb
      hA.card_pos.ne' hα
    rw [rowClass87C2_zero_zero]
    exact Paqbr87C1.card_rowClassQ87C1 hq hb hmaskQ hα
  · by_cases h0 : Paqbr87C3.qCnt87 (Paqbr87C3.pClass87 A v ε) α
        = 0
    · exact inLocal_total_of_qCnt_eq_zero88 hp hq.pos hb
        hA.card_pos.ne' hα h0
    · by_cases hfull :
          Paqbr87C3.qCnt87 (Paqbr87C3.pClass87 A v ε) α
            = (Paqbr87C3.pClass87 A v ε).card
      · exact inLocal_total_of_qCnt_eq_card88 hp hq.pos hb
          hA.card_pos.ne' hα hC hCcard hfull
      · exact hRv v hv1 hvk ε hε α hα (Nat.pos_of_ne_zero h0)
          (lt_of_le_of_ne (Paqbr87C3.qCnt87_le _ α) hfull)

/-- **`hweight` from component `R_v`**: same conclusion,
with the remaining gap in Lemma 4.4's component form: for
each interior class at `1 ≤ v ≤ k`, some frequency list
`z` (paper `F_{v,u}`) and root `ζ` with 87B3 `Rd87` for
`w_X`. -/
theorem hweight_of_component_Rv88 (hp : p.Prime)
    (hq : q.Prime) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)] (hA : A.Nonempty)
    {k : ℕ} (hka : k ≤ a)
    (hmaskP : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      Paqbr83C3.fourier2 A
        (((p ^ (a - j) : ℕ) : ZMod (p ^ a)), 0) = 0)
    (hmaskQ : Paqbr83C3.fourier2 A
      (0, ((q ^ (b - 1) : ℕ) : ZMod (q ^ b))) = 0)
    (hcomp : ∀ v : ℕ, 1 ≤ v → v ≤ k → ∀ ε : ℕ, ε < p ^ v →
      ∀ α : ℕ, α < q →
      0 < Paqbr87C3.qCnt87 (Paqbr87C3.pClass87 A v ε) α →
      Paqbr87C3.qCnt87 (Paqbr87C3.pClass87 A v ε) α
        < (Paqbr87C3.pClass87 A v ε).card →
      ∃ (I : Type) (_ : Fintype I) (z : I → ℤ) (ζ : ℂ),
        ζ ≠ 0 ∧ starRingEnd ℂ ζ = ζ⁻¹
        ∧ Paqbr87B3.Rd87 p v z
            (fun t : Fin (q ^ (b - 1)) => (t.val : ℤ)) ζ
            (fun t : Fin (q ^ (b - 1)) =>
              Paqbr87C2.rowWeight87C2 A
                (Paqbr87C2.rowClass87C2 A v ε α) t.val)) :
    ∀ v : ℕ, v ≤ k → ∀ ε : ℕ, ε < p ^ v →
      (Paqbr87C3.pClass87 A v ε).Nonempty → ∀ α : ℕ, α < q →
      ∃ wtot μ cA : ℚ, Paqbr83C1.InLocal83C1 p v wtot
        ∧ wtot
            = (Paqbr87C3.qCnt87 (Paqbr87C3.pClass87 A v ε) α : ℚ)
              / μ
        ∧ μ = cA / q
        ∧ cA = (p : ℚ) ^ v * (Paqbr87C3.pClass87 A v ε).card
        ∧ cA ≠ 0 := by
  apply hweight88 hp hq hb hA hka hmaskP hmaskQ
  intro v hv1 hvk ε hε α hα hpos hlt
  obtain ⟨I, inst, z, ζ, hζ, hstar, hRd⟩ :=
    hcomp v hv1 hvk ε hε α hα hpos hlt
  letI := inst
  exact inLocal_total_of_component_Rv88 hp z hζ hstar v ε α hRd

/-- **§5 contradiction with `hweight` discharged to the
named `R_v` gap**: 87C3 `false_of_minimal_counterexample87`
with its `hweight` hypothesis replaced by total-weight
`R_v` for interior classes at `1 ≤ v ≤ k` only; every other
hypothesis is 87C3's verbatim (A-line inputs). -/
theorem false_of_minimal_counterexample88 (hp : p.Prime)
    (hq : q.Prime) (hpq_lt : p < q) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    (hspec : Paqbr83C3.SpectralPair2 A B) (hA : A.Nonempty)
    {k K : ℕ} (hk1 : 1 ≤ k) (hkK : k < K) (hKa : K ≤ a)
    (hmaskP_le : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      Paqbr87C3.maskP87 A j)
    (hmaskP_k1 : ¬ Paqbr87C3.maskP87 A (k + 1))
    (hmaskP_K : ¬ Paqbr87C3.maskP87 A K)
    (hmaskPQ_K : Paqbr87C3.maskPQ87 A K)
    (hmaskQ : Paqbr83C3.fourier2 A
      (0, ((q ^ (b - 1) : ℕ) : ZMod (q ^ b))) = 0)
    (h13 : ∀ j : ℕ, 1 ≤ j → j ≤ K →
      Paqbr87C3.maskB87 B (j - 1) → Paqbr87C3.maskP87 A j)
    (habsorb : ∃ ε : ℕ, ε < p ^ k ∧ ∃ i : ℕ, i < p ∧ ∃ i' : ℕ,
      i' < p ∧ i ≠ i'
        ∧ (Paqbr87C3.pClass87 A (k + 1) (ε + i * p ^ k)).Nonempty
        ∧ (Paqbr87C3.pClass87 A (k + 1)
            (ε + i' * p ^ k)).Nonempty)
    (hRv : ∀ v : ℕ, 1 ≤ v → v ≤ k → ∀ ε : ℕ, ε < p ^ v →
      ∀ α : ℕ, α < q →
      0 < Paqbr87C3.qCnt87 (Paqbr87C3.pClass87 A v ε) α →
      Paqbr87C3.qCnt87 (Paqbr87C3.pClass87 A v ε) α
        < (Paqbr87C3.pClass87 A v ε).card →
      Paqbr83C1.InLocal83C1 p v
        (Paqbr87C2.totalWeight87C2 A
          (Paqbr87C2.rowClass87C2 A v ε α))) :
    False :=
  Paqbr87C3.false_of_minimal_counterexample87 hp hq hpq_lt hb
    hspec hA hk1 hkK hKa hmaskP_le hmaskP_k1 hmaskP_K
    hmaskPQ_K hmaskQ h13 habsorb
    (hweight88 hp hq hb hA (le_trans hkK.le hKa)
      (fun j hj hjk => hmaskP_le j hj hjk) hmaskQ hRv)

/-! ## Regression (true calls at `p = 2, q = 3`) -/

/-- Regression: level-`0` total weight `= 1` and the
`hweight` body truly produced (and fed back through the
converse) for `A = {(0,0), (1,1), (2,2)}` in
`ZMod (2^2) × ZMod (3^1)`, `α = 0`; empty-class `R_5`
discharged for the singleton at `α = 1`. -/
theorem regression88 :
    (∃ wtot μ cA : ℚ, Paqbr83C1.InLocal83C1 2 0 wtot
      ∧ wtot = (Paqbr87C3.qCnt87
            (Paqbr87C3.pClass87
              ({(0, 0), (1, 1), (2, 2)} :
                Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))) 0 0) 0 : ℚ)
          / μ
      ∧ μ = cA / 3
      ∧ cA = (2 : ℚ) ^ 0 * (Paqbr87C3.pClass87
            ({(0, 0), (1, 1), (2, 2)} :
              Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))) 0 0).card
      ∧ cA ≠ 0)
    ∧ Paqbr87C2.totalWeight87C2
        ({(0, 0), (1, 1), (2, 2)} :
          Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1)))
        (Paqbr87C2.rowClass87C2
          ({(0, 0), (1, 1), (2, 2)} :
            Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))) 0 0 0) = 1
    ∧ Paqbr83C1.InLocal83C1 2 0
        (Paqbr87C2.totalWeight87C2
          ({(0, 0), (1, 1), (2, 2)} :
            Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1)))
          (Paqbr87C2.rowClass87C2
            ({(0, 0), (1, 1), (2, 2)} :
              Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))) 0 0 0))
    ∧ Paqbr83C1.InLocal83C1 2 5
        (Paqbr87C2.totalWeight87C2
          ({(0, 0)} : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1)))
          (Paqbr87C2.rowClass87C2
            ({(0, 0)} : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1)))
            5 0 1)) := by
  have hW : Paqbr83C1.InLocal83C1 2 0
      (Paqbr87C2.totalWeight87C2
        ({(0, 0), (1, 1), (2, 2)} :
          Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1)))
        (Paqbr87C2.rowClass87C2
          ({(0, 0), (1, 1), (2, 2)} :
            Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))) 0 0 0)) :=
    inLocal_total_zero_level88 (p := 2) (q := 3) (a := 2)
      (b := 1) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by norm_num) (by decide)
  have hbody := hweight_body_of_inLocal_total88 (p := 2)
    (q := 3) (a := 2) (b := 1) (by norm_num) (by norm_num)
    (by norm_num) (by decide) (by norm_num)
    ⟨(0, 0), by decide⟩ (by decide) hW
  refine ⟨hbody, ?_, ?_, ?_⟩
  · rw [Paqbr87C2.totalWeight_eq87C2 (by norm_num)
      (by norm_num) _ (by decide) 0 0 0 (by norm_num)]
    norm_num [show (Paqbr87C2.rowClass87C2
        ({(0, 0), (1, 1), (2, 2)} :
          Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))) 0 0 0).card
        = 1 from by decide,
      show ({(0, 0), (1, 1), (2, 2)} :
        Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))).card = 3
        from by decide]
  · exact inLocal_total_of_hweight_body88 (p := 2) (q := 3)
      (a := 2) (b := 1) (by norm_num) (by norm_num)
      (by decide) (by norm_num) (by decide) hbody
  · exact inLocal_total_of_qCnt_eq_zero88 (p := 2) (q := 3)
      (a := 2) (b := 1)
      (A := ({(0, 0)} : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))))
      (v := 5) (ε := 0) (α := 1)
      (by norm_num) (by norm_num) (by norm_num) (by decide)
      (by norm_num)
      (by rw [qCnt87_eq_rowClass_card]; decide)

#check @totalWeight_eq_qCnt_div_mu88
#check @mu_eq_c_div_q88
#check @hweight_body_iff_inLocal_total88
#check @inLocal_total_of_component_Rv88
#check @hweight88
#check @hweight_of_component_Rv88
#check @false_of_minimal_counterexample88
#check @regression88

#print axioms totalWeight_eq_qCnt_div_mu88
#print axioms mu_eq_c_div_q88
#print axioms hweight_body_of_inLocal_total88
#print axioms inLocal_total_of_hweight_body88
#print axioms hweight_body_iff_inLocal_total88
#print axioms inLocal_total_of_qCnt_eq_zero88
#print axioms inLocal_total_of_qCnt_eq_card88
#print axioms inLocal_total_zero_level88
#print axioms inLocal_total_of_component_Rv88
#print axioms hweight88
#print axioms hweight_of_component_Rv88
#print axioms false_of_minimal_counterexample88
#print axioms regression88


end Paqbr88C2
