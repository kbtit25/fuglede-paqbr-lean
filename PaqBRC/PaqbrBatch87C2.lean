module

public import Mathlib
public import PaqBRC.PaqbrBatch83C1

@[expose] public section

/-!
# Batch87 C2: Song–Wang §4 row-class weights, §5 proportion form

Dispatch: batch87 C (Song–Wang, arXiv:2611.38476v1, Fuglede on
`Z_{p^a q^b}`, `p < q`), line C2: the §4 weight equation
`w_X(Z_{q^{b-1}}) = q|X|/|A|`, refinement by `p`-prefix child,
and the §5 uniform-or-contained proportion dichotomy in its
actual row-class form, consuming Batch83C1's
`proportion_dichotomy_of_local83C1`.  `PAQBR` is **not**
unconditional and `hTwoPrimary'` is not claimed here.

Coordinates are the paper's two-axis (CRT) coordinates (§4.1):
a row point is `x = (x_p, x_q) ∈ ZMod (p^a) × ZMod (q^b)`.
For `0 ≤ v`, `ε < p^v`, `α < q` (§4.2)

* `C_{v,ε} = {x ∈ A : x_p ≡ ε (mod p^v)}` (`pClass87C2`),
* `A_α = {x ∈ A : x_q ≡ α (mod q)}` (`qClass87C2`),
* `X_{v,ε,α} = C_{v,ε} ∩ A_α` (`rowClass87C2`).

For `x ∈ A_α` the paper (§4.3) writes `x_q = α + q·t(x)` with
`t(x) ∈ Z_{q^{b-1}}`; here `tCoord87C2 q x = x.2.val / q`, and
`tCoord_spec87C2` proves `x.2.val = α + q * t(x)` and
`t(x) < q^{b-1}`.  With `μ = |A|/q` (paper (4.2), as a rational;
integrality of `μ` is *not* assumed) the §4.3 weight (4.5) is

`w_X(t) = |{x ∈ X : t(x) = t}| / μ`   (`rowWeight87C2`),

defined from the actual row class `X`, not postulated.

## What is proved here (unconditional counting, no supply Prop)

* **Weight equation** (§4.3, after (4.5); used in §5.1):
  `∑_{t<q^{b-1}} w_X(t) = q|X|/|A|`
  (`totalWeight_eq87C2`), by partitioning `X` into its
  `t(x)`-fibers.  Pointwise `w_X(t) = q·|fiber_t|/|A|`, weights
  are nonnegative rationals.
* **Projection link**: the diagonal of Batch83C1's weighted
  character Gram projection `P(F, w_X)` (`gramProj83C1`) on any
  frequency list `F` in `Z_{q^{b-1}}` equals `q|X|/|A|`
  (`gramProj_diag_rowWeight87C2`); so the §4.3 total weight is
  literally the diagonal entry whose component weights §§2–3
  control.
* **Refinement by `p`-prefix child** (§4.4): the children
  `X_i = X_{v+1, ε + i·p^v, α}`, `0 ≤ i < p`, partition
  `X_{v,ε,α}`, pointwise
  `w_{X_{v,ε,α}}(t) = ∑_{i<p} w_{X_i}(t)`
  (`rowWeight_parent_eq_sum_child87C2`, the identity
  `∑_i w_i(t) = w_{X_par}(t)` of §4.4), hence total weights and
  cardinalities add over children.
* **§5 proportion dichotomy, actual form**: for
  `π_α(C) = |C ∩ A_α|/|C|` (`prop87C2`) and `C = C_{v,ε}`
  nonempty with the (4.2) size `|C| = |A|/p^v`, the two paper
  restrictions — Lemma 4.4's `R_v` conclusion on the *total*
  weights `w_{X_{v,ε,α}}(Z_{q^{b-1}}) ∈ p^{-v}Z_{(p)}`
  (Batch83C1 `InLocal83C1 p v`) and Lemma 5.2's
  `π_α - π_β ∈ Z[1/p]` — imply `C` is uniform modulo `q`
  (every `π_α = 1/q`, equivalently `q|X_{v,ε,α}| = |C|`) or
  contained in one `A_α` (`C ⊆ A_α`)
  (`dichotomy_rowClass87C2`).  The bridge is (5.1):
  `π_α(C) = (p^v/q)·w_{X}(Z_{q^{b-1}})`
  (`prop_eq_weight87C2`), proved from the weight equation, so
  `π_α ∈ Z_{(p)}`; then Batch83C1's dichotomy is consumed.
* **Uniformity descends** (§5.2): if `p < q`, `C_{v,ε}` is
  uniform, its `p` children have equal size `|C|/p` ((4.2) at
  levels `v, v+1`) and each child satisfies the dichotomy
  conclusion, then every child is uniform
  (`uniform_child_of_uniform_parent87C2`), via the averaging
  identity `π_α(C) = (1/p)∑_i π_α(C_i)`: a contained child
  would force `π_α(C) ≥ 1/p > 1/q`.  A combined form
  (`uniform_child_of_weights87C2`) feeds the children's
  `R_{v+1}` total weights and Lemma 5.2 differences directly
  through `dichotomy_rowClass87C2`.

## Residual (exact, NOT assumed; no supply Prop introduced)

The hypotheses named above are the literal outputs of other
§§/lines, still to be supplied from an actual spectral pair:
(4.2) `|C_{v,ε}| = |A|/p^v` and `|A_α| = |A|/q` from
`A[p^j] = 0` (`1 ≤ j ≤ k`) and `A[q] = 0` via Lemma 1.1
(Batch86C1 has the pure-difference child equidistribution
`dvd_and_childCount_of_pureQ_mem86C1` at an exact level; the
iteration over `j ≤ k` in the Malikiosis setup is line A);
Lemma 4.3 (`P(F_{v,u}, w_X)` is an orthogonal projection, via
Lemma 4.2 commuting projections and the cycle Fourier
transform) and Lemma 4.4 (`R_v` for `w_X`, via §§2–3 weighted
projections, lines B/C1) — here only their total-weight
consequence `InLocal83C1 p v (totalWeight87C2 …)` is consumed;
Lemma 5.2 (`π_α - π_β ∈ Z[1/p]`, leaf argument from
`A[p^K] ≠ 0`, `A[p^K q] = 0`); and the Malikiosis
minimal-counterexample structure (§1.2: primitivity,
absorption-freeness, `k < K ≤ a`, root relation (1.3)–(1.4))
needed to iterate uniformity to depth `k` and contradict
absorption-freeness.  The endpoint `hTwoPrimary'` remains open.
-/

namespace Paqbr87C2

open Finset

/-! ## §4.2 row classes in two-axis coordinates -/

/-- `C_{v,ε} = {x ∈ A : x_p ≡ ε (mod p^v)}` (§4.2). -/
def pClass87C2 {p q a b : ℕ} (A : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (v ε : ℕ) : Finset (ZMod (p ^ a) × ZMod (q ^ b)) :=
  A.filter (fun x => x.1.val % p ^ v = ε)

/-- `A_α = {x ∈ A : x_q ≡ α (mod q)}` (§4.2). -/
def qClass87C2 {p q a b : ℕ} (A : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (α : ℕ) : Finset (ZMod (p ^ a) × ZMod (q ^ b)) :=
  A.filter (fun x => x.2.val % q = α)

/-- Row class `X_{v,ε,α} = C_{v,ε} ∩ A_α` (§4.2). -/
def rowClass87C2 {p q a b : ℕ} (A : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (v ε α : ℕ) : Finset (ZMod (p ^ a) × ZMod (q ^ b)) :=
  A.filter (fun x => x.1.val % p ^ v = ε ∧ x.2.val % q = α)

theorem mem_pClass87C2 {p q a b : ℕ}
    {A : Finset (ZMod (p ^ a) × ZMod (q ^ b))} {v ε : ℕ}
    {x : ZMod (p ^ a) × ZMod (q ^ b)} :
    x ∈ pClass87C2 A v ε ↔ x ∈ A ∧ x.1.val % p ^ v = ε := by
  simp [pClass87C2]

theorem mem_qClass87C2 {p q a b : ℕ}
    {A : Finset (ZMod (p ^ a) × ZMod (q ^ b))} {α : ℕ}
    {x : ZMod (p ^ a) × ZMod (q ^ b)} :
    x ∈ qClass87C2 A α ↔ x ∈ A ∧ x.2.val % q = α := by
  simp [qClass87C2]

theorem mem_rowClass87C2 {p q a b : ℕ}
    {A : Finset (ZMod (p ^ a) × ZMod (q ^ b))} {v ε α : ℕ}
    {x : ZMod (p ^ a) × ZMod (q ^ b)} :
    x ∈ rowClass87C2 A v ε α
      ↔ x ∈ A ∧ x.1.val % p ^ v = ε ∧ x.2.val % q = α := by
  simp [rowClass87C2]

/-- `X_{v,ε,α} = C_{v,ε} ∩ A_α` as finsets (§4.2). -/
theorem rowClass_eq_inter87C2 {p q a b : ℕ}
    (A : Finset (ZMod (p ^ a) × ZMod (q ^ b))) (v ε α : ℕ) :
    rowClass87C2 A v ε α = pClass87C2 A v ε ∩ qClass87C2 A α := by
  ext x
  simp [mem_rowClass87C2, mem_pClass87C2, mem_qClass87C2, and_assoc,
    and_left_comm]

theorem rowClass_subset_pClass87C2 {p q a b : ℕ}
    (A : Finset (ZMod (p ^ a) × ZMod (q ^ b))) (v ε α : ℕ) :
    rowClass87C2 A v ε α ⊆ pClass87C2 A v ε := by
  intro x hx
  rw [mem_rowClass87C2] at hx
  exact mem_pClass87C2.mpr ⟨hx.1, hx.2.1⟩

theorem rowClass_subset_qClass87C2 {p q a b : ℕ}
    (A : Finset (ZMod (p ^ a) × ZMod (q ^ b))) (v ε α : ℕ) :
    rowClass87C2 A v ε α ⊆ qClass87C2 A α := by
  intro x hx
  rw [mem_rowClass87C2] at hx
  exact mem_qClass87C2.mpr ⟨hx.1, hx.2.2⟩

/-! ## §4.3 the coordinate `t(x)` and the weight `w_X` (4.5) -/

/-- `t(x)`: for `x ∈ A_α`, `x_q = α + q·t(x)`, `t(x) ∈ Z_{q^{b-1}}`
(§4.3).  Defined for every row point as `x.2.val / q`. -/
def tCoord87C2 {p q a b : ℕ} (x : ZMod (p ^ a) × ZMod (q ^ b)) : ℕ :=
  x.2.val / q

/-- Specification of `t(x)` (§4.3): if `x_q ≡ α (mod q)`,
`α < q`, `b ≥ 1`, then `x.2.val = α + q * t(x)` and
`t(x) < q^{b-1}`. -/
theorem tCoord_spec87C2 {p q a b : ℕ} (hq : 0 < q) (hb : 1 ≤ b)
    [NeZero (q ^ b)] {x : ZMod (p ^ a) × ZMod (q ^ b)} {α : ℕ}
    (_hα : α < q) (hx : x.2.val % q = α) :
    x.2.val = α + q * tCoord87C2 x ∧ tCoord87C2 x < q ^ (b - 1) := by
  have hval : x.2.val < q ^ b := ZMod.val_lt x.2
  constructor
  · unfold tCoord87C2
    rw [← hx]
    exact (Nat.mod_add_div x.2.val q).symm
  · unfold tCoord87C2
    rw [Nat.div_lt_iff_lt_mul hq]
    have : q ^ (b - 1) * q = q ^ b := by
      rw [← pow_succ, Nat.sub_add_cancel hb]
    rw [this]
    exact hval

/-- `μ = |A|/q` as a rational (paper (4.2) writes `μ = c/q`;
integrality is derived there from `A[q] = 0`, not assumed). -/
def mu87C2 {p q a b : ℕ} (A : Finset (ZMod (p ^ a) × ZMod (q ^ b))) : ℚ :=
  A.card / q

/-- The §4.3 weight (4.5): `w_X(t) = |{x ∈ X : t(x) = t}| / μ`,
for an actual row class `X ⊆ A`. -/
def rowWeight87C2 {p q a b : ℕ}
    (A X : Finset (ZMod (p ^ a) × ZMod (q ^ b))) (t : ℕ) : ℚ :=
  (X.filter (fun x => tCoord87C2 x = t)).card / mu87C2 A

/-- Total weight `w_X(Z_{q^{b-1}}) = ∑_{t<q^{b-1}} w_X(t)`
(§4.3/§5.1 notation). -/
def totalWeight87C2 {p q a b : ℕ}
    (A X : Finset (ZMod (p ^ a) × ZMod (q ^ b))) : ℚ :=
  ∑ t ∈ Finset.range (q ^ (b - 1)), rowWeight87C2 A X t

theorem rowWeight_nonneg87C2 {p q a b : ℕ}
    (A X : Finset (ZMod (p ^ a) × ZMod (q ^ b))) (t : ℕ) :
    0 ≤ rowWeight87C2 A X t := by
  unfold rowWeight87C2 mu87C2
  positivity

/-- Pointwise form of (4.5): `w_X(t) = q·|{x ∈ X : t(x)=t}|/|A|`. -/
theorem rowWeight_eq87C2 {p q a b : ℕ} (hq : 0 < q)
    (A X : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (hA : A.card ≠ 0) (t : ℕ) :
    rowWeight87C2 A X t
      = q * (X.filter (fun x => tCoord87C2 x = t)).card / A.card := by
  unfold rowWeight87C2 mu87C2
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have hA' : (A.card : ℚ) ≠ 0 := by exact_mod_cast hA
  field_simp

/-- The `t(x)`-fibers partition a row class `X ⊆ A_α`:
`∑_{t<q^{b-1}} |{x ∈ X : t(x) = t}| = |X|` (§4.3: "each
`x ∈ X` is counted once in the sum over `t`"). -/
theorem sum_fiber_card87C2 {p q a b : ℕ} (hq : 0 < q) (hb : 1 ≤ b)
    [NeZero (q ^ b)] {A : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    {v ε α : ℕ} (hα : α < q) :
    (∑ t ∈ Finset.range (q ^ (b - 1)),
        (rowClass87C2 A v ε α |>.filter
          (fun x => tCoord87C2 x = t)).card)
      = (rowClass87C2 A v ε α).card := by
  symm
  apply Finset.card_eq_sum_card_fiberwise
  intro x hx
  rw [Finset.mem_coe, mem_rowClass87C2] at hx
  exact Finset.mem_coe.mpr (Finset.mem_range.mpr
    (tCoord_spec87C2 hq hb hα hx.2.2).2)

/-- **Weight equation** (§4.3 after (4.5), §5.1):
`w_X(Z_{q^{b-1}}) = |X|/μ = q|X|/|A|` for the actual row
class `X = X_{v,ε,α}`, `α < q`, `b ≥ 1`, `A` nonempty.
Proved by the fiber partition, not assumed. -/
theorem totalWeight_eq87C2 {p q a b : ℕ} (hq : 0 < q) (hb : 1 ≤ b)
    [NeZero (q ^ b)] (A : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (hA : A.card ≠ 0) (v ε α : ℕ) (hα : α < q) :
    totalWeight87C2 A (rowClass87C2 A v ε α)
      = q * (rowClass87C2 A v ε α).card / A.card := by
  unfold totalWeight87C2
  rw [Finset.sum_congr rfl
    (fun t _ => rowWeight_eq87C2 hq A (rowClass87C2 A v ε α) hA t)]
  rw [← Finset.sum_div, ← Finset.mul_sum, ← Nat.cast_sum,
    sum_fiber_card87C2 hq hb hα]

/-- **Projection diagonal** (§4.3 + §2.1): for any frequency
list `z : I → ℤ` (the paper's `F_{v,u}`) and root `ζ`, the
diagonal of Batch83C1's weighted character Gram projection
`P(F, w_X)` is the total weight `q|X|/|A|`. -/
theorem gramProj_diag_rowWeight87C2 {p q a b : ℕ} (hq : 0 < q)
    (hb : 1 ≤ b) [NeZero (q ^ b)]
    (A : Finset (ZMod (p ^ a) × ZMod (q ^ b))) (hA : A.card ≠ 0)
    (v ε α : ℕ) (hα : α < q)
    {I : Type*} (z : I → ℤ) (ζ : ℂ) (ξ : I) :
    Paqbr83C1.gramProj83C1 z (fun t : Fin (q ^ (b - 1)) => (t.val : ℤ)) ζ
        (fun t : Fin (q ^ (b - 1)) =>
          rowWeight87C2 A (rowClass87C2 A v ε α) t.val) ξ ξ
      = q * (rowClass87C2 A v ε α).card / A.card := by
  rw [Paqbr83C1.gramProj_diag83C1]
  have hsum : (∑ t : Fin (q ^ (b - 1)),
        ((rowWeight87C2 A (rowClass87C2 A v ε α) t.val : ℚ) : ℂ))
      = ((totalWeight87C2 A (rowClass87C2 A v ε α) : ℚ) : ℂ) := by
    unfold totalWeight87C2
    rw [Fin.sum_univ_eq_sum_range
      (fun t => ((rowWeight87C2 A (rowClass87C2 A v ε α) t : ℚ) : ℂ))
      (q ^ (b - 1))]
    push_cast
    rfl
  rw [hsum, totalWeight_eq87C2 hq hb A hA v ε α hα]
  push_cast
  ring

/-! ## §4.4 refinement by `p`-prefix child -/

/-- Child index arithmetic: for `ε < p^v`, `i < p`,
`m ≡ ε + i·p^v (mod p^{v+1})` iff `m ≡ ε (mod p^v)` and the
next `p`-digit `(m / p^v) % p` equals `i`. -/
theorem mod_pow_succ_iff87C2 {p v m ε i : ℕ} (hp : 0 < p)
    (hε : ε < p ^ v) (hi : i < p) :
    m % p ^ (v + 1) = ε + i * p ^ v
      ↔ m % p ^ v = ε ∧ (m / p ^ v) % p = i := by
  set P := p ^ v with hPdef
  have hP : 0 < P := pow_pos hp v
  have hpow : p ^ (v + 1) = P * p := by rw [pow_succ]
  constructor
  · intro h
    rw [hpow] at h
    constructor
    · have h1 : m % (P * p) % P = m % P :=
        Nat.mod_mod_of_dvd m (Dvd.intro p rfl)
      rw [h, mul_comm i P, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hε] at h1
      exact h1.symm
    · have hm1 : m = P * (m / P) + ε := by
        have e := Nat.div_add_mod m P
        have hmod : m % P = ε := by
          have h1 : m % (P * p) % P = m % P :=
            Nat.mod_mod_of_dvd m (Dvd.intro p rfl)
          rw [h, mul_comm i P, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hε] at h1
          exact h1.symm
        rw [hmod] at e
        exact e.symm
      have hm2 : m = (P * p) * (m / (P * p)) + (ε + i * P) := by
        have e := Nat.div_add_mod m (P * p)
        rw [h] at e
        exact e.symm
      have hcancel : P * (m / P) = P * (i + p * (m / (P * p))) := by
        have := hm1.symm.trans hm2
        ring_nf at this ⊢
        omega
      have hdiv : m / P = i + p * (m / (P * p)) :=
        Nat.mul_left_cancel hP hcancel
      rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  · rintro ⟨h1, h2⟩
    rw [hpow]
    have hm1 : m = P * (m / P) + ε := by
      have e := Nat.div_add_mod m P
      rw [h1] at e
      exact e.symm
    have hdiv : m / P = i + p * ((m / P) / p) := by
      have e := Nat.div_add_mod (m / P) p
      rw [h2] at e
      omega
    set k := (m / P) / p with hk
    have hm : m = (ε + i * P) + (P * p) * k := by
      rw [hm1]
      conv_lhs => rw [hdiv]
      ring
    rw [hm, Nat.add_mul_mod_self_left]
    apply Nat.mod_eq_of_lt
    calc ε + i * P < P + i * P := by omega
      _ = (i + 1) * P := by ring
      _ ≤ p * P := Nat.mul_le_mul_right P hi
      _ = P * p := by ring

/-- Child membership: `x ∈ X_{v+1, ε+i·p^v, α}` iff
`x ∈ X_{v,ε,α}` and the next `p`-digit of `x_p` is `i`
(§4.4 children `ε_i = ε + i·p^{v}` of a level-`v` parent;
the paper indexes from the parent at level `v-1`). -/
theorem mem_rowClass_child_iff87C2 {p q a b : ℕ} (hp : 0 < p)
    {A : Finset (ZMod (p ^ a) × ZMod (q ^ b))} {v ε α i : ℕ}
    (hε : ε < p ^ v) (hi : i < p)
    {x : ZMod (p ^ a) × ZMod (q ^ b)} :
    x ∈ rowClass87C2 A (v + 1) (ε + i * p ^ v) α
      ↔ x ∈ rowClass87C2 A v ε α ∧ (x.1.val / p ^ v) % p = i := by
  rw [mem_rowClass87C2, mem_rowClass87C2,
    mod_pow_succ_iff87C2 hp hε hi]
  tauto

/-- **Children partition the parent** (§4.4:
`X_par = ⊔_{i<p} X_i`), in the form needed for both
cardinalities (`Q = True`) and `t`-fibers (`Q = (t(x) = t)`):
for any predicate `Q`, the `Q`-part of the parent row class
has cardinality the sum over the `p` children. -/
theorem card_parent_filter_eq_sum_child87C2 {p q a b : ℕ}
    (hp : 0 < p) (A : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (v ε α : ℕ) (hε : ε < p ^ v)
    (Q : ZMod (p ^ a) × ZMod (q ^ b) → Prop) [DecidablePred Q] :
    ((rowClass87C2 A v ε α).filter Q).card
      = ∑ i ∈ Finset.range p,
          ((rowClass87C2 A (v + 1) (ε + i * p ^ v) α).filter Q).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun x => (x.1.val / p ^ v) % p)
    (t := Finset.range p)
    (fun x _ => Finset.mem_range.mpr (Nat.mod_lt _ hp))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  congr 1
  ext x
  simp only [Finset.mem_filter]
  rw [mem_rowClass_child_iff87C2 hp hε hi]
  tauto

/-- Cardinalities add over `p`-prefix children:
`|X_{v,ε,α}| = ∑_{i<p} |X_{v+1,ε+i·p^v,α}|`. -/
theorem card_parent_eq_sum_child87C2 {p q a b : ℕ} (hp : 0 < p)
    (A : Finset (ZMod (p ^ a) × ZMod (q ^ b))) (v ε α : ℕ)
    (hε : ε < p ^ v) :
    (rowClass87C2 A v ε α).card
      = ∑ i ∈ Finset.range p,
          (rowClass87C2 A (v + 1) (ε + i * p ^ v) α).card := by
  have h := card_parent_filter_eq_sum_child87C2 hp A v ε α hε
    (fun _ => True)
  simpa using h

/-- **Weight refinement** (§4.4): pointwise in `t`,
`w_{X_par}(t) = ∑_{i<p} w_{X_i}(t)`, the identity
`∑_i w_i(t) = w_{X_par}(t)` of the paper, from the fiber
partition (same `t(x)`, same normalization `μ`). -/
theorem rowWeight_parent_eq_sum_child87C2 {p q a b : ℕ}
    (hp : 0 < p) (A : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (v ε α : ℕ) (hε : ε < p ^ v) (t : ℕ) :
    rowWeight87C2 A (rowClass87C2 A v ε α) t
      = ∑ i ∈ Finset.range p,
          rowWeight87C2 A (rowClass87C2 A (v + 1) (ε + i * p ^ v) α) t := by
  unfold rowWeight87C2
  rw [← Finset.sum_div]
  congr 1
  have h := card_parent_filter_eq_sum_child87C2 hp A v ε α hε
    (fun x => tCoord87C2 x = t)
  rw [h, Nat.cast_sum]

/-- Total weights add over `p`-prefix children:
`w_{X_par}(Z_{q^{b-1}}) = ∑_{i<p} w_{X_i}(Z_{q^{b-1}})`. -/
theorem totalWeight_parent_eq_sum_child87C2 {p q a b : ℕ}
    (hp : 0 < p) (A : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (v ε α : ℕ) (hε : ε < p ^ v) :
    totalWeight87C2 A (rowClass87C2 A v ε α)
      = ∑ i ∈ Finset.range p,
          totalWeight87C2 A
            (rowClass87C2 A (v + 1) (ε + i * p ^ v) α) := by
  unfold totalWeight87C2
  rw [Finset.sum_congr rfl
    (fun t _ => rowWeight_parent_eq_sum_child87C2 hp A v ε α hε t),
    Finset.sum_comm]

/-! ## §5.1 proportions and the dichotomy in row-class form -/

/-- Residue proportion `π_α(C) = |C ∩ A_α|/|C|` (§5.1), for
any finset `C` of row points. -/
def prop87C2 {p q a b : ℕ} (C : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (α : ℕ) : ℚ :=
  (C.filter (fun x => x.2.val % q = α)).card / C.card

/-- For `C = C_{v,ε}`, the `α`-part is the row class
`X_{v,ε,α}`, so `π_α(C_{v,ε}) = |X_{v,ε,α}|/|C_{v,ε}|`. -/
theorem pClass_filter_q87C2 {p q a b : ℕ}
    (A : Finset (ZMod (p ^ a) × ZMod (q ^ b))) (v ε α : ℕ) :
    (pClass87C2 A v ε).filter (fun x => x.2.val % q = α)
      = rowClass87C2 A v ε α := by
  ext x
  simp [mem_pClass87C2, mem_rowClass87C2, and_assoc]

theorem prop_nonneg87C2 {p q a b : ℕ}
    (C : Finset (ZMod (p ^ a) × ZMod (q ^ b))) (α : ℕ) :
    0 ≤ prop87C2 C α := by
  unfold prop87C2
  positivity

theorem prop_le_one87C2 {p q a b : ℕ}
    {C : Finset (ZMod (p ^ a) × ZMod (q ^ b))} (hC : C.Nonempty)
    (α : ℕ) : prop87C2 C α ≤ 1 := by
  unfold prop87C2
  rw [div_le_one (by exact_mod_cast hC.card_pos)]
  exact_mod_cast Finset.card_filter_le C _

/-- Proportions over the `q` residues sum to `1` (§5.2:
`∑_γ π_γ(C) = |C|/|C| = 1`), for nonempty `C`. -/
theorem sum_prop87C2 {p q a b : ℕ} (hq : 0 < q)
    {C : Finset (ZMod (p ^ a) × ZMod (q ^ b))} (hC : C.Nonempty) :
    ∑ α ∈ Finset.range q, prop87C2 C α = 1 := by
  unfold prop87C2
  rw [← Finset.sum_div]
  have hpart : (∑ α ∈ Finset.range q,
        ((C.filter (fun x => x.2.val % q = α)).card : ℚ))
      = C.card := by
    rw [← Nat.cast_sum]
    congr 1
    symm
    apply Finset.card_eq_sum_card_fiberwise
    intro x _
    exact Finset.mem_range.mpr (Nat.mod_lt _ hq)
  rw [hpart]
  exact div_self (by exact_mod_cast hC.card_pos.ne')

/-- **(5.1) proportion = rescaled total weight**:
`π_α(C_{v,ε}) = (p^v/q)·w_{X_{v,ε,α}}(Z_{q^{b-1}})`,
given the (4.2) class size `|C_{v,ε}| = |A|/p^v`.  This is
the bridge from Lemma 4.4's `R_v` total weight to
`π_α ∈ Z_{(p)}` in Lemma 5.1. -/
theorem prop_eq_weight87C2 {p q a b : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hb : 1 ≤ b) [NeZero (q ^ b)]
    (A : Finset (ZMod (p ^ a) × ZMod (q ^ b))) (hA : A.card ≠ 0)
    (v ε α : ℕ) (hα : α < q)
    (hCcard : ((pClass87C2 A v ε).card : ℚ) = A.card / p ^ v) :
    prop87C2 (pClass87C2 A v ε) α
      = (p ^ v / q) * totalWeight87C2 A (rowClass87C2 A v ε α) := by
  unfold prop87C2
  rw [pClass_filter_q87C2, hCcard,
    totalWeight_eq87C2 hq hb A hA v ε α hα]
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have hA' : (A.card : ℚ) ≠ 0 := by exact_mod_cast hA
  field_simp

/-- **Lemma 5.1 conclusion from Lemma 4.4's total weight**:
if `w_{X_{v,ε,α}}(Z_{q^{b-1}}) ∈ p^{-v}Z_{(p)}`
(`InLocal83C1 p v`, the `R_v` conclusion summed over row-graph
components) and `|C_{v,ε}| = |A|/p^v` ((4.2)), then
`π_α(C_{v,ε}) ∈ Z_{(p)}`, via (5.1) and `1/q ∈ Z_{(p)}`
(`p ≠ q` primes). -/
theorem inLocal_prop87C2 {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hb : 1 ≤ b) [NeZero (q ^ b)]
    (A : Finset (ZMod (p ^ a) × ZMod (q ^ b))) (hA : A.card ≠ 0)
    (v ε α : ℕ) (hα : α < q)
    (hCcard : ((pClass87C2 A v ε).card : ℚ) = A.card / p ^ v)
    (hW : Paqbr83C1.InLocal83C1 p v
      (totalWeight87C2 A (rowClass87C2 A v ε α))) :
    Paqbr83C1.InLocal83C1 p 0 (prop87C2 (pClass87C2 A v ε) α) := by
  obtain ⟨m, b', hb', hW'⟩ := hW
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hscaled : Paqbr83C1.InLocal83C1 p 0
      ((p : ℚ) ^ v * totalWeight87C2 A (rowClass87C2 A v ε α)) := by
    refine ⟨m, b', hb', ?_⟩
    rw [hW']
    have hb'' : (b' : ℚ) ≠ 0 := by
      exact_mod_cast (fun h : b' = 0 => hb' (h.symm ▸ dvd_zero p))
    field_simp
  have hnotdvd : ¬ p ∣ q := by
    intro h
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have hdiv := Paqbr83C1.inLocal_div_nat83C1 hp hnotdvd hscaled
  rw [prop_eq_weight87C2 hp.pos hq.pos hb A hA v ε α hα hCcard]
  have heq : (p ^ v / (q : ℚ))
        * totalWeight87C2 A (rowClass87C2 A v ε α)
      = ((p : ℚ) ^ v
          * totalWeight87C2 A (rowClass87C2 A v ε α)) / q := by
    ring
  rw [heq]
  exact hdiv

/-- **§5 uniform-or-contained dichotomy, actual row-class
form** (§5.1–5.2): let `C = C_{v,ε}` be nonempty with
`|C| = |A|/p^v` ((4.2)).  If every total row-class weight
satisfies Lemma 4.4's `R_v` conclusion
`w_{X_{v,ε,α}}(Z_{q^{b-1}}) ∈ p^{-v}Z_{(p)}` and every
proportion difference satisfies Lemma 5.2's
`π_α(C) - π_β(C) ∈ Z[1/p]`, then `C` is uniform modulo `q`
(every `π_α = 1/q`, equivalently `q|X_{v,ε,α}| = |C|`) or
contained in a single `A_α` (`C ⊆ A_α`, other proportions
`0`).  Consumes Batch83C1's
`proportion_dichotomy_of_local83C1` through (5.1). -/
theorem dichotomy_rowClass87C2 {p q a b : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hb : 1 ≤ b) [NeZero (q ^ b)]
    (A : Finset (ZMod (p ^ a) × ZMod (q ^ b))) (hA : A.card ≠ 0)
    (v ε : ℕ) (hCne : (pClass87C2 A v ε).Nonempty)
    (hCcard : ((pClass87C2 A v ε).card : ℚ) = A.card / p ^ v)
    (hW : ∀ α : ℕ, α < q → Paqbr83C1.InLocal83C1 p v
      (totalWeight87C2 A (rowClass87C2 A v ε α)))
    (hdiff : ∀ α β : ℕ, α < q → β < q →
      ∃ m : ℤ, ∃ k : ℕ,
        prop87C2 (pClass87C2 A v ε) α
          - prop87C2 (pClass87C2 A v ε) β = m / (p : ℚ) ^ k) :
    (∀ α : ℕ, α < q →
        prop87C2 (pClass87C2 A v ε) α = 1 / q
          ∧ q * (rowClass87C2 A v ε α).card
            = (pClass87C2 A v ε).card)
      ∨ ∃ α : ℕ, α < q
          ∧ prop87C2 (pClass87C2 A v ε) α = 1
          ∧ pClass87C2 A v ε ⊆ qClass87C2 A α
          ∧ ∀ β : ℕ, β < q → β ≠ α →
              prop87C2 (pClass87C2 A v ε) β = 0 := by
  have hsum : ∑ α : Fin q, prop87C2 (pClass87C2 A v ε) α.val = 1 := by
    rw [Fin.sum_univ_eq_sum_range
      (fun α => prop87C2 (pClass87C2 A v ε) α) q]
    exact sum_prop87C2 hq.pos hCne
  have h := Paqbr83C1.proportion_dichotomy_of_local83C1 hp hq.pos
    (fun α : Fin q => prop87C2 (pClass87C2 A v ε) α.val)
    (fun α => prop_nonneg87C2 _ _) hsum
    (fun α => inLocal_prop87C2 hp hq hpq hb A hA v ε α.val α.isLt
      hCcard (hW α.val α.isLt))
    (fun α β => hdiff α.val β.val α.isLt β.isLt)
  rcases h with hunif | ⟨α₀, hα₀, hrest⟩
  · left
    intro α hα
    have hprop : prop87C2 (pClass87C2 A v ε) α = 1 / q :=
      hunif ⟨α, hα⟩
    refine ⟨hprop, ?_⟩
    have hCpos : ((pClass87C2 A v ε).card : ℚ) ≠ 0 := by
      exact_mod_cast hCne.card_pos.ne'
    have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
    have hcard : (q : ℚ) * (rowClass87C2 A v ε α).card
        = (pClass87C2 A v ε).card := by
      have h2 := hprop
      unfold prop87C2 at h2
      rw [pClass_filter_q87C2] at h2
      field_simp at h2
      linarith [h2]
    exact_mod_cast hcard
  · right
    refine ⟨α₀.val, α₀.isLt, hα₀, ?_, ?_⟩
    · -- `π = 1` forces `X_{v,ε,α₀} = C_{v,ε} ⊆ A_{α₀}`.
      have hCpos : ((pClass87C2 A v ε).card : ℚ) ≠ 0 := by
        exact_mod_cast hCne.card_pos.ne'
      have hcard : (rowClass87C2 A v ε α₀.val).card
          = (pClass87C2 A v ε).card := by
        have h2 := hα₀
        unfold prop87C2 at h2
        rw [pClass_filter_q87C2, div_eq_one_iff_eq hCpos] at h2
        exact_mod_cast h2
      have heq : rowClass87C2 A v ε α₀.val = pClass87C2 A v ε :=
        Finset.eq_of_subset_of_card_le
          (rowClass_subset_pClass87C2 A v ε α₀.val)
          (le_of_eq hcard.symm)
      intro x hx
      have hx' : x ∈ rowClass87C2 A v ε α₀.val := heq ▸ hx
      exact rowClass_subset_qClass87C2 A v ε α₀.val hx'
    · intro β hβ hβα
      have hne : (⟨β, hβ⟩ : Fin q) ≠ α₀ :=
        fun h => hβα (by rw [← Fin.val_inj] at h; exact h)
      exact hrest ⟨β, hβ⟩ hne

/-! ## §5.2 uniformity descends to `p`-prefix children -/

/-- **Averaging over children** (§5.2):
`π_α(C_{v,ε}) = (1/p)∑_{i<p} π_α(C_{v+1,ε+i·p^v})`,
given the children partition the parent (proved above) and
have equal size `|C_i| = |C|/p` ((4.2) at levels `v, v+1`). -/
theorem prop_parent_eq_avg_child87C2 {p q a b : ℕ} (hp : 0 < p)
    (A : Finset (ZMod (p ^ a) × ZMod (q ^ b))) (v ε α : ℕ)
    (hε : ε < p ^ v) (hCne : (pClass87C2 A v ε).Nonempty)
    (hchildcard : ∀ i : ℕ, i < p →
      ((pClass87C2 A (v + 1) (ε + i * p ^ v)).card : ℚ)
        = (pClass87C2 A v ε).card / p) :
    prop87C2 (pClass87C2 A v ε) α
      = (∑ i ∈ Finset.range p,
          prop87C2 (pClass87C2 A (v + 1) (ε + i * p ^ v)) α) / p := by
  have hCpos : ((pClass87C2 A v ε).card : ℚ) ≠ 0 := by
    exact_mod_cast hCne.card_pos.ne'
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hchildprop : ∀ i : ℕ, i < p →
      prop87C2 (pClass87C2 A (v + 1) (ε + i * p ^ v)) α
        = (rowClass87C2 A (v + 1) (ε + i * p ^ v) α).card
            * p / (pClass87C2 A v ε).card := by
    intro i hi
    unfold prop87C2
    rw [pClass_filter_q87C2, hchildcard i hi]
    field_simp
  have hsumX : (∑ i ∈ Finset.range p,
        ((rowClass87C2 A (v + 1) (ε + i * p ^ v) α).card : ℚ))
      = (rowClass87C2 A v ε α).card := by
    rw [← Nat.cast_sum,
      ← card_parent_eq_sum_child87C2 hp A v ε α hε]
  conv_lhs => unfold prop87C2
  rw [pClass_filter_q87C2,
    Finset.sum_congr rfl
      (fun i hi => hchildprop i (Finset.mem_range.mp hi)),
    ← Finset.sum_div, ← Finset.sum_mul, hsumX]
  field_simp

/-- **Uniform parent forces uniform children** (§5.2, `p < q`):
if `C_{v,ε}` is uniform modulo `q`, its `p` children have
equal size `|C|/p`, and each child satisfies the
uniform-or-contained dichotomy conclusion, then every child
is uniform.  A child contained in `A_α` would give
`π_α(C) ≥ 1/p > 1/q` by averaging, contradicting uniformity
(the paper's count `qn_α = p - t` in averaged form). -/
theorem uniform_child_of_uniform_parent87C2 {p q a b : ℕ}
    (hp : 0 < p) (hpq : p < q)
    (A : Finset (ZMod (p ^ a) × ZMod (q ^ b))) (v ε : ℕ)
    (hε : ε < p ^ v) (hCne : (pClass87C2 A v ε).Nonempty)
    (hchildcard : ∀ i : ℕ, i < p →
      ((pClass87C2 A (v + 1) (ε + i * p ^ v)).card : ℚ)
        = (pClass87C2 A v ε).card / p)
    (huniform : ∀ α : ℕ, α < q →
      prop87C2 (pClass87C2 A v ε) α = 1 / q)
    (hdich : ∀ i : ℕ, i < p →
      (∀ α : ℕ, α < q →
          prop87C2 (pClass87C2 A (v + 1) (ε + i * p ^ v)) α = 1 / q)
        ∨ ∃ α : ℕ, α < q
            ∧ prop87C2 (pClass87C2 A (v + 1) (ε + i * p ^ v)) α
              = 1) :
    ∀ i : ℕ, i < p → ∀ α : ℕ, α < q →
      prop87C2 (pClass87C2 A (v + 1) (ε + i * p ^ v)) α = 1 / q := by
  intro i hi
  rcases hdich i hi with h | ⟨α, hα, hcontained⟩
  · exact h
  · exfalso
    have havg := prop_parent_eq_avg_child87C2 hp A v ε α hε hCne
      hchildcard
    rw [huniform α hα] at havg
    have hsumge : (1 : ℚ) ≤ ∑ j ∈ Finset.range p,
        prop87C2 (pClass87C2 A (v + 1) (ε + j * p ^ v)) α := by
      calc (1 : ℚ)
          = prop87C2 (pClass87C2 A (v + 1) (ε + i * p ^ v)) α :=
            hcontained.symm
        _ ≤ ∑ j ∈ Finset.range p,
              prop87C2 (pClass87C2 A (v + 1) (ε + j * p ^ v)) α :=
            Finset.single_le_sum
              (fun j _ => prop_nonneg87C2 _ _)
              (Finset.mem_range.mpr hi)
    have hp' : (0 : ℚ) < p := by exact_mod_cast hp
    have hge : (1 : ℚ) / p ≤ 1 / q := by
      rw [havg]
      exact div_le_div_of_nonneg_right hsumge hp'.le
    have hlt : (1 : ℚ) / q < 1 / p :=
      one_div_lt_one_div_of_lt hp' (by exact_mod_cast hpq)
    linarith

/-- **Uniform descent from the §4 weights** (§5.2 combined):
a uniform parent `C_{v,ε}` (`p < q` primes) whose children
`C_{v+1,ε+i·p^v}` are nonempty, have the (4.2) sizes, satisfy
Lemma 4.4's `R_{v+1}` total-weight conclusion and Lemma 5.2's
proportion differences, has all children uniform.  This is
the induction step iterated to depth `k` in §5.2; the
absorption-freeness contradiction at depth `k` is line A's
Malikiosis input, not claimed here. -/
theorem uniform_child_of_weights87C2 {p q a b : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p < q) (hb : 1 ≤ b) [NeZero (q ^ b)]
    (A : Finset (ZMod (p ^ a) × ZMod (q ^ b))) (hA : A.card ≠ 0)
    (v ε : ℕ) (hε : ε < p ^ v)
    (hCne : (pClass87C2 A v ε).Nonempty)
    (hCcard : ((pClass87C2 A v ε).card : ℚ) = A.card / p ^ v)
    (huniform : ∀ α : ℕ, α < q →
      prop87C2 (pClass87C2 A v ε) α = 1 / q)
    (hchildne : ∀ i : ℕ, i < p →
      (pClass87C2 A (v + 1) (ε + i * p ^ v)).Nonempty)
    (hchildcard42 : ∀ i : ℕ, i < p →
      ((pClass87C2 A (v + 1) (ε + i * p ^ v)).card : ℚ)
        = A.card / p ^ (v + 1))
    (hW : ∀ i : ℕ, i < p → ∀ α : ℕ, α < q →
      Paqbr83C1.InLocal83C1 p (v + 1)
        (totalWeight87C2 A
          (rowClass87C2 A (v + 1) (ε + i * p ^ v) α)))
    (hdiff : ∀ i : ℕ, i < p → ∀ α β : ℕ, α < q → β < q →
      ∃ m : ℤ, ∃ k : ℕ,
        prop87C2 (pClass87C2 A (v + 1) (ε + i * p ^ v)) α
          - prop87C2 (pClass87C2 A (v + 1) (ε + i * p ^ v)) β
          = m / (p : ℚ) ^ k) :
    ∀ i : ℕ, i < p → ∀ α : ℕ, α < q →
      prop87C2 (pClass87C2 A (v + 1) (ε + i * p ^ v)) α = 1 / q := by
  have hpq' : p ≠ q := ne_of_lt hpq
  have hchildcard : ∀ i : ℕ, i < p →
      ((pClass87C2 A (v + 1) (ε + i * p ^ v)).card : ℚ)
        = (pClass87C2 A v ε).card / p := by
    intro i hi
    rw [hchildcard42 i hi, hCcard, pow_succ]
    have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp
  apply uniform_child_of_uniform_parent87C2 hp.pos hpq A v ε hε
    hCne hchildcard huniform
  intro i hi
  have h := dichotomy_rowClass87C2 hp hq hpq' hb A hA (v + 1)
    (ε + i * p ^ v) (hchildne i hi) (hchildcard42 i hi)
    (hW i hi) (hdiff i hi)
  rcases h with hunif | ⟨α, hα, h1, -, -⟩
  · exact Or.inl (fun α hα => (hunif α hα).1)
  · exact Or.inr ⟨α, hα, h1⟩

/-! ## Regression: `q = 2` uniform example and child refinement -/

/-- Regression at `q = 2` (uniform branch): `A = {(0,0), (0,1)}`
in `ZMod (3^1) × ZMod (2^2)`, `p = 3`, `v = 0`.  The weight
equation gives total weight `1 = 2·1/2` for `X_{0,0,0}`, and
the §5 dichotomy (with `R_0` total weights and Lemma 5.2
differences checked concretely) forces the uniform branch
`π_α = 1/2`, `α < 2`.  Truly calls
`totalWeight_eq87C2` and `dichotomy_rowClass87C2`. -/
theorem regression_q2_uniform87C2 :
    totalWeight87C2 ({(0, 0), (0, 1)} :
        Finset (ZMod (3 ^ 1) × ZMod (2 ^ 2)))
        (rowClass87C2 ({(0, 0), (0, 1)} :
          Finset (ZMod (3 ^ 1) × ZMod (2 ^ 2))) 0 0 0) = 1
      ∧ ∀ α : ℕ, α < 2 →
          prop87C2 (pClass87C2 ({(0, 0), (0, 1)} :
            Finset (ZMod (3 ^ 1) × ZMod (2 ^ 2))) 0 0) α = 1 / 2 := by
  letI : NeZero (2 ^ 2) := ⟨by norm_num⟩
  set A : Finset (ZMod (3 ^ 1) × ZMod (2 ^ 2)) := {(0, 0), (0, 1)}
    with hAdef
  have hAcard : A.card = 2 := by decide
  have hXcard : ∀ α : ℕ, α < 2 →
      (rowClass87C2 A 0 0 α).card = 1 := by
    intro α hα
    interval_cases α <;> decide
  have hCcard : (pClass87C2 A 0 0).card = 2 := by decide
  have hprop : ∀ α : ℕ, α < 2 → prop87C2 (pClass87C2 A 0 0) α
      = 1 / 2 := by
    intro α hα
    unfold prop87C2
    rw [pClass_filter_q87C2, hXcard α hα, hCcard]
    norm_num
  constructor
  · rw [totalWeight_eq87C2 (by norm_num) (by norm_num) A
      (by rw [hAcard]; norm_num) 0 0 0 (by norm_num),
      hXcard 0 (by norm_num), hAcard]
    norm_num
  · have h := dichotomy_rowClass87C2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) A (by rw [hAcard]; norm_num)
      0 0 ⟨(0, 0), by decide⟩
      (by rw [hCcard, hAcard]; norm_num)
      (fun α hα => by
        rw [totalWeight_eq87C2 (by norm_num) (by norm_num) A
          (by rw [hAcard]; norm_num) 0 0 α hα, hXcard α hα, hAcard]
        refine ⟨1, 1, by norm_num, ?_⟩
        norm_num)
      (fun α β hα hβ => ⟨0, 0, by
        rw [hprop α hα, hprop β hβ]; norm_num⟩)
    rcases h with hunif | ⟨α, hα, h1, -, -⟩
    · exact fun α hα => (hunif α hα).1
    · rw [hprop α hα] at h1
      norm_num at h1

/-- Regression: `p`-prefix child weight refinement at
`p = 2`, `q = 3`, `A = {(0,0), (1,1)}` in
`ZMod (2^2) × ZMod (3^1)`, parent `X_{0,0,0} = {(0,0)}`:
`w_parent(0) = ∑_{i<2} w_{child_i}(0) = 3/2`.  Truly calls
`rowWeight_parent_eq_sum_child87C2`. -/
theorem regression_child_refine87C2 :
    rowWeight87C2 ({(0, 0), (1, 1)} :
        Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1)))
        (rowClass87C2 ({(0, 0), (1, 1)} :
          Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))) 0 0 0) 0
      = ∑ i ∈ Finset.range 2,
          rowWeight87C2 ({(0, 0), (1, 1)} :
            Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1)))
            (rowClass87C2 ({(0, 0), (1, 1)} :
              Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1)))
              (0 + 1) (0 + i * 2 ^ 0) 0) 0
      ∧ rowWeight87C2 ({(0, 0), (1, 1)} :
          Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1)))
          (rowClass87C2 ({(0, 0), (1, 1)} :
            Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))) 0 0 0) 0
        = 3 / 2 := by
  constructor
  · exact rowWeight_parent_eq_sum_child87C2 (by norm_num) _ 0 0 0
      (by norm_num) 0
  · unfold rowWeight87C2 mu87C2
    have h1 : ((rowClass87C2 ({(0, 0), (1, 1)} :
        Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))) 0 0 0).filter
        (fun x => tCoord87C2 x = 0)).card = 1 := by decide
    have h2 : ({(0, 0), (1, 1)} :
        Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))).card = 2 := by decide
    rw [h1, h2]
    norm_num

#print axioms totalWeight_eq87C2
#print axioms gramProj_diag_rowWeight87C2
#print axioms rowWeight_parent_eq_sum_child87C2
#print axioms totalWeight_parent_eq_sum_child87C2
#print axioms prop_eq_weight87C2
#print axioms inLocal_prop87C2
#print axioms dichotomy_rowClass87C2
#print axioms prop_parent_eq_avg_child87C2
#print axioms uniform_child_of_uniform_parent87C2
#print axioms uniform_child_of_weights87C2
#print axioms regression_q2_uniform87C2
#print axioms regression_child_refine87C2

end Paqbr87C2
