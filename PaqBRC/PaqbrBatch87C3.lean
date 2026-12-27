module

public import Mathlib
public import PaqBRC.PaqbrBatch85D2

@[expose] public section

/-!
# Batch87 C3: Song–Wang §5 final contradiction engine

Source read in full for this line: Song–Wang, arXiv:2611.38476v1,
§1.2 (minimal counterexample, (1.3)–(1.4)), §5.1 (Lemmas 5.1–5.2),
§5.2 (proof of Theorem 1).  Notation follows the paper with
`p < q` distinct primes, `1 ≤ a, b`, spectral pair `(A, B)` in
`ZMod (p^a) × ZMod (q^b)` (CRT form of `Z_{p^a q^b}`), classes
`C_{v,ε} = {x ∈ A : x_p ≡ ε (mod p^v)}` written here as
`pClass87 A v ε` (first-coordinate value mod `p^v`), residue
proportions `π_α(C) = |C ∩ A_α| / |C|` as `prop87 C α`
(`α` = second-coordinate value mod `q`).  Mask zeros are written
in literal frequency form:

* `maskP87 A j` : `A[p^j] = 0`, frequency `(p^(a-j), 0)`;
* `maskB87 B j` : `B[N/p^j] = 0`, frequency `(p^j, 1)`;
* `maskPQ87 A K` : `A[p^K q] = 0`, frequency `(p^(a-K), q^(b-1))`.

## What is proved here (unconditional modulo the listed inputs)

* **Lemma 5.1 derivation step**: from the §4 projection-weight
  shape — total weight `w_X(Z_n) ∈ p^{-v} Z_(p)` (83C1
  `InLocal83C1 p v`, itself obtained from component weights via
  83C1 `inLocal_total_of_components83C1`), `w_X(Z_n) = |X|/μ`,
  `μ = c/q`, `|C| = c/p^v` ((4.2)/(4.5) shape) — the proportion
  `π_α(C) = (p^v/q) w_X(Z_n)` lies in `Z_(p)`
  (`prop_inLocal_of_weight87`, component form
  `prop_inLocal_of_component_weights87`).
* **Lemma 5.2 branching rules**: (a) `A[p^j] = 0` ⇒ the `p`
  children of a class have equal size (84C1 pure-level
  equidistribution, `child_card_eq_of_maskP87`); (b)
  `A[p^j] ≠ 0` + parent meeting two `q`-residues ⇒ at most one
  nonempty child (`child_unique_of_maskP_ne87`), proved from
  spectral row orthogonality at the difference of two points in
  distinct children with distinct residues, unit-scaling
  (85D2 `fourier2_unit_mul_eq_zero85D2` (86C3 wrapper)) to `B[N/p^{j-1}] = 0`, and the
  (1.3) implication supplied by the A line.  Depth-`K` leaf:
  `A[p^K q] = 0` + empty sibling ⇒ the remaining child is
  uniform mod `q` (`qCnt_const_of_maskPQ87`, via the 85D2 mixed
  additive rectangle + `col_const_of_rectangle_of_empty_row85D2`;
  this replaces the paper's Lemma 1.1 over `Q(ζ_q)` step).
  The leaf/tree induction itself is proved
  (`prop_sub_mem_div_pow87`): `π_α(C) - π_β(C) ∈ Z[1/p]` for
  every class at depth `v < K`, by strong induction on `K - v`
  following the paper's stopping rule (contained leaf /
  equal children / unique child / depth-`K` uniform leaf).
* **§5.2 assembly**: uniform-or-contained dichotomy per class
  at depth `≤ k` (83C1 `proportion_dichotomy_of_local83C1`
  consumed), root uniform from `A[q] = 0`, `p < q` uniform
  parent ⇒ every initial `p`-child uniform
  (`uniform_child_of_uniform_parent87`), induction to depth
  `k` (`uniform_class_depth87`), endpoint: every depth-`k`
  class has at most one nonempty child at depth `k+1`
  (rule (b), `A[p^{k+1}] ≠ 0`), contradicting absorption-free
  (iii) at `j = k`.  Packaged as
  `false_of_minimal_counterexample87`.

## Inputs, labelled by supplying line (NOT proved here)

A line (Malikiosis §1.2, Theorem 10.9 / Lemma 10.3 /
Proposition 10.4): the (1.3) implications
`B[N/p^{j-1}] = 0 → A[p^j] = 0` for `1 ≤ j ≤ K`; (1.4)
`A[p^j] = 0` for `1 ≤ j ≤ k`, `A[p^{k+1}] ≠ 0`, `A[p^K] ≠ 0`,
`A[p^K q] = 0`, `1 ≤ k < K ≤ a`; (i) `A[q] = 0`; (iii)
absorption-free at `j = k` (some depth-`k` class with two
nonempty children).  B/§4 line (Lemmas 4.1/4.4, (4.2), (4.5)):
per class at depth `v ≤ k` and residue `α`, a total weight in
`p^{-v} Z_(p)` equal to `|C ∩ A_α| / μ` with `μ = c/q`,
`c = p^v |C|`.  No other hypothesis is used; in particular
nothing here assumes `hTwoPrimary'`, and PAQBR is **not**
claimed closed: `false_of_minimal_counterexample87` is exactly
the §5 contradiction modulo those A/B inputs, for the
coordinator to connect.
-/

namespace Paqbr87C3

open Finset

variable {p q a b : ℕ} [NeZero (p ^ a)] [NeZero (q ^ b)]
  {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}

/-! ## Classes, counts, proportions, mask zeros (paper §5.1) -/

/-- Class `C_{v,ε} = {x ∈ A : x_p ≡ ε (mod p^v)}` (paper §4/§5.2;
for `v ≤ a` this is `{x ∈ A : x ≡ ε (mod p^v)}`). -/
def pClass87 (A : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (v ε : ℕ) : Finset (ZMod (p ^ a) × ZMod (q ^ b)) :=
  A.filter (fun x => x.1.val % p ^ v = ε)

/-- `|C ∩ A_α|`: points of `C` with second coordinate `≡ α (mod q)`. -/
def qCnt87 (C : Finset (ZMod (p ^ a) × ZMod (q ^ b))) (α : ℕ) : ℕ :=
  (C.filter (fun x => x.2.val % q = α)).card

/-- Residue proportion `π_α(C) = |C ∩ A_α| / |C|` (paper §5.1). -/
def prop87 (C : Finset (ZMod (p ^ a) × ZMod (q ^ b))) (α : ℕ) : ℚ :=
  (qCnt87 C α : ℚ) / C.card

/-- `A[p^j] = 0` in frequency form (order-`p^j` pure frequency). -/
def maskP87 (A : Finset (ZMod (p ^ a) × ZMod (q ^ b))) (j : ℕ) : Prop :=
  Paqbr83C3.fourier2 A (((p ^ (a - j) : ℕ) : ZMod (p ^ a)), 0) = 0

/-- `B[N/p^j] = 0` in frequency form (order `p^{a-j} q^b`). -/
def maskB87 (B : Finset (ZMod (p ^ a) × ZMod (q ^ b))) (j : ℕ) : Prop :=
  Paqbr83C3.fourier2 B (((p ^ j : ℕ) : ZMod (p ^ a)), 1) = 0

/-- `A[p^K q] = 0` in frequency form (order `p^K q`). -/
def maskPQ87 (A : Finset (ZMod (p ^ a) × ZMod (q ^ b))) (K : ℕ) : Prop :=
  Paqbr83C3.fourier2 A (((p ^ (a - K) : ℕ) : ZMod (p ^ a)),
    ((q ^ (b - 1) : ℕ) : ZMod (q ^ b))) = 0

/-- `C` uniform modulo `q`: every proportion is `1/q` (paper §5.2). -/
def Uniform87 (C : Finset (ZMod (p ^ a) × ZMod (q ^ b))) : Prop :=
  ∀ α : ℕ, α < q → prop87 C α = 1 / q

/-- `C` contained in one residue class modulo `q` (paper §5.2). -/
def Contained87 (C : Finset (ZMod (p ^ a) × ZMod (q ^ b))) : Prop :=
  ∃ γ : ℕ, γ < q ∧ ∀ x ∈ C, x.2.val % q = γ

theorem mem_pClass87 {v ε : ℕ}
    {x : ZMod (p ^ a) × ZMod (q ^ b)} :
    x ∈ pClass87 A v ε ↔ x ∈ A ∧ x.1.val % p ^ v = ε := by
  simp [pClass87]

theorem pClass87_subset (v ε : ℕ) : pClass87 A v ε ⊆ A :=
  Finset.filter_subset _ _

theorem qCnt87_le (C : Finset (ZMod (p ^ a) × ZMod (q ^ b))) (α : ℕ) :
    qCnt87 C α ≤ C.card :=
  Finset.card_filter_le _ _

theorem prop87_nonneg (C : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (α : ℕ) : 0 ≤ prop87 C α := by
  unfold prop87
  positivity

theorem sum_qCnt87 (hq : 0 < q)
    (C : Finset (ZMod (p ^ a) × ZMod (q ^ b))) :
    ∑ α ∈ Finset.range q, qCnt87 C α = C.card := by
  unfold qCnt87
  exact (Finset.card_eq_sum_card_fiberwise
    (s := C) (t := Finset.range q) (f := fun x => x.2.val % q)
    (fun x _ => Finset.mem_range.mpr (Nat.mod_lt _ hq))).symm

theorem sum_prop87 (hq : 0 < q)
    {C : Finset (ZMod (p ^ a) × ZMod (q ^ b))} (hC : C.Nonempty) :
    ∑ α ∈ Finset.range q, prop87 C α = 1 := by
  have hcard : (C.card : ℚ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hC).ne'
  unfold prop87
  rw [← Finset.sum_div]
  rw [← Nat.cast_sum, sum_qCnt87 hq C]
  exact div_self hcard

/-! ## Lemma 5.1: proportion in `Z_(p)` from the weight shape -/

/-- **Lemma 5.1 derivation step** (paper (5.1)): if the total
projection weight `wtot = w_X(Z_n)` lies in `p^{-v} Z_(p)`
(83C1 `InLocal83C1 p v`, the `R_v` conclusion of Lemma 4.4),
`wtot = |X| / μ` with `X = C ∩ A_α`, `μ = c / q` and
`c = p^v |C|` ((4.2): `|C| = c/p^v`), then
`π_α(C) = (p^v/q) wtot ∈ Z_(p)`.  The weight shape is the
B/§4-line input; the derivation is proved here. -/
theorem prop_inLocal_of_weight87 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {v : ℕ}
    {C : Finset (ZMod (p ^ a) × ZMod (q ^ b))} (hC : C.Nonempty)
    {α : ℕ} {wtot μ cA : ℚ}
    (hwloc : Paqbr83C1.InLocal83C1 p v wtot)
    (hw : wtot = (qCnt87 C α : ℚ) / μ)
    (hμ : μ = cA / q) (hcA : cA = (p : ℚ) ^ v * C.card)
    (hcA0 : cA ≠ 0) :
    Paqbr83C1.InLocal83C1 p 0 (prop87 C α) := by
  obtain ⟨m, d, hd, hwtot⟩ := hwloc
  have hcard : (C.card : ℚ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hC).ne'
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hd' : (d : ℚ) ≠ 0 := by
    exact_mod_cast (by rintro rfl; exact hd (dvd_zero p))
  have hπ : prop87 C α = (p : ℚ) ^ v / q * wtot := by
    rw [hw, hμ, hcA]
    unfold prop87
    field_simp
  refine ⟨m, q * d, ?_, ?_⟩
  · intro h
    rcases (hp.dvd_mul.mp h) with h1 | h1
    · exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h1)
    · exact hd h1
  · rw [hπ, hwtot]
    simp only [pow_zero, one_mul]
    field_simp
    push_cast
    ring

/-- **Lemma 5.1, component form**: the total weight is the sum
of row-graph component weights, each in `p^{-v} Z_(p)`
(`R_v`, paper (2.4)); 83C1 `inLocal_total_of_components83C1`
gives `wtot ∈ p^{-v} Z_(p)`, then the derivation above. -/
theorem prop_inLocal_of_component_weights87 (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) {v : ℕ}
    {C : Finset (ZMod (p ^ a) × ZMod (q ^ b))} (hC : C.Nonempty)
    {α : ℕ} {μ cA : ℚ}
    {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]
    (z : I → ℤ) (pos : X → ℤ) {ζ : ℂ} (hζ : ζ ≠ 0)
    (hstar : starRingEnd ℂ ζ = ζ⁻¹) (w : X → ℚ)
    (hcomp : ∀ x : X, Paqbr83C1.InLocal83C1 p v
      (∑ y ∈ Paqbr83C1.rowClass83C1 z pos ζ x, w y))
    (hw : (∑ x : X, w x) = (qCnt87 C α : ℚ) / μ)
    (hμ : μ = cA / q) (hcA : cA = (p : ℚ) ^ v * C.card)
    (hcA0 : cA ≠ 0) :
    Paqbr83C1.InLocal83C1 p 0 (prop87 C α) :=
  prop_inLocal_of_weight87 hp hq hpq hC
    (Paqbr83C1.inLocal_total_of_components83C1 hp z pos hζ hstar w
      hcomp) hw hμ hcA hcA0

/-! ## Child classes: index arithmetic and partition identities -/

/-- Child index arithmetic: `n ≡ ε (mod p^v)`, `ε < p^v` gives
`n mod p^{v+1} = ε + ((n / p^v) mod p) p^v`. -/
theorem val_mod_pow_succ87 {v n ε : ℕ} (hp : 0 < p)
    (hε : ε < p ^ v) (hn : n % p ^ v = ε) :
    n % p ^ (v + 1) = ε + ((n / p ^ v) % p) * p ^ v := by
  have hP : 0 < p ^ v := pow_pos hp v
  have hdecomp : n = ε + ((n / p ^ v) % p) * p ^ v
      + (n / p ^ v / p) * p ^ (v + 1) := by
    have h1 : n = p ^ v * (n / p ^ v) + ε := by
      rw [← hn]; exact (Nat.div_add_mod n (p ^ v)).symm
    have h2 : n / p ^ v = (n / p ^ v) % p + p * (n / p ^ v / p) := by
      rw [Nat.add_comm]; exact (Nat.div_add_mod _ p).symm
    conv_lhs => rw [h1, h2]
    rw [pow_succ]
    ring
  conv_lhs => rw [hdecomp, Nat.add_mul_mod_self_right]
  apply Nat.mod_eq_of_lt
  have hi : (n / p ^ v) % p < p := Nat.mod_lt _ hp
  calc ε + ((n / p ^ v) % p) * p ^ v
      < p ^ v + ((n / p ^ v) % p) * p ^ v :=
        Nat.add_lt_add_right hε _
    _ = ((n / p ^ v) % p + 1) * p ^ v := by ring
    _ ≤ p * p ^ v :=
        Nat.mul_le_mul_right _ hi
    _ = p ^ (v + 1) := by rw [pow_succ']

/-- Membership in a child class, via parent + child index. -/
theorem mem_pClass_child_iff87 {v ε i : ℕ} (hp : 0 < p)
    (hε : ε < p ^ v) (hi : i < p)
    {x : ZMod (p ^ a) × ZMod (q ^ b)} :
    x ∈ pClass87 A (v + 1) (ε + i * p ^ v)
      ↔ x ∈ pClass87 A v ε ∧ (x.1.val / p ^ v) % p = i := by
  constructor
  · intro hx
    rw [mem_pClass87] at hx ⊢
    refine ⟨⟨hx.1, ?_⟩, ?_⟩
    · have hmod : x.1.val % p ^ v
          = (ε + i * p ^ v) % p ^ v := by
        rw [← hx.2]
        exact (Nat.mod_mod_of_dvd _ (pow_dvd_pow p (Nat.le_succ v))).symm
      rw [hmod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hε]
    · have h1 := val_mod_pow_succ87 hp hε
        (n := x.1.val) (ε := ε) (by
          have hmod : x.1.val % p ^ v
              = (ε + i * p ^ v) % p ^ v := by
            rw [← hx.2]
            exact (Nat.mod_mod_of_dvd _
              (pow_dvd_pow p (Nat.le_succ v))).symm
          rw [hmod, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt hε])
      rw [hx.2] at h1
      have hP : 0 < p ^ v := pow_pos hp v
      have : i * p ^ v = ((x.1.val / p ^ v) % p) * p ^ v :=
        Nat.add_left_cancel h1
      exact (Nat.mul_right_cancel hP this).symm
  · intro hx
    rw [mem_pClass87] at hx ⊢
    exact ⟨hx.1.1, by
      rw [val_mod_pow_succ87 hp hε hx.1.2, hx.2]⟩

/-- Children partition the parent (cardinality form). -/
theorem sum_child_card87 {v ε : ℕ} (hp : 0 < p) (hε : ε < p ^ v) :
    ∑ i ∈ Finset.range p,
        (pClass87 A (v + 1) (ε + i * p ^ v)).card
      = (pClass87 A v ε).card := by
  have hchild : ∀ i : ℕ, i < p →
      pClass87 A (v + 1) (ε + i * p ^ v)
        = (pClass87 A v ε).filter
            (fun x => (x.1.val / p ^ v) % p = i) := by
    intro i hi
    ext x
    rw [mem_pClass_child_iff87 hp hε hi]
    simp [Finset.mem_filter]
  rw [Finset.sum_congr rfl (fun i hi =>
    congrArg Finset.card (hchild i (Finset.mem_range.mp hi)))]
  exact (Finset.card_eq_sum_card_fiberwise
    (fun x _ => Finset.mem_range.mpr (Nat.mod_lt _ hp))).symm

/-- Children partition the parent (residue-count form). -/
theorem sum_child_qCnt87 {v ε α : ℕ} (hp : 0 < p) (hε : ε < p ^ v) :
    ∑ i ∈ Finset.range p,
        qCnt87 (pClass87 A (v + 1) (ε + i * p ^ v)) α
      = qCnt87 (pClass87 A v ε) α := by
  have hchild : ∀ i : ℕ, i < p →
      (pClass87 A (v + 1) (ε + i * p ^ v)).filter
          (fun x => x.2.val % q = α)
        = ((pClass87 A v ε).filter
            (fun x => x.2.val % q = α)).filter
            (fun x => (x.1.val / p ^ v) % p = i) := by
    intro i hi
    ext x
    simp only [Finset.mem_filter]
    rw [mem_pClass_child_iff87 hp hε hi]
    tauto
  unfold qCnt87
  rw [Finset.sum_congr rfl (fun i hi =>
    congrArg Finset.card (hchild i (Finset.mem_range.mp hi)))]
  exact (Finset.card_eq_sum_card_fiberwise
    (fun x _ => Finset.mem_range.mpr (Nat.mod_lt _ hp))).symm

/-! ## Lemma 5.2 rule (a): equal children at a pure zero -/

/-- **Rule (a)** (paper Lemma 5.2 proof): `A[p^j] = 0` ⇒ the
`p` children of a depth-`j-1` class have equal size, by 84C1
pure-level equidistribution (Lemma 1.1 count form). -/
theorem child_card_eq_of_maskP87 (hp : p.Prime) {j : ℕ}
    (hj : 1 ≤ j) (hja : j ≤ a) (hzero : maskP87 A j)
    {ε : ℕ} (hε : ε < p ^ (j - 1)) {i i' : ℕ}
    (hi : i < p) (hi' : i' < p) :
    (pClass87 A j (ε + i * p ^ (j - 1))).card
      = (pClass87 A j (ε + i' * p ^ (j - 1))).card := by
  have h := Paqbr84C1.childCountQ_eq_of_pureZero (q := p) (r := q)
    (b := a) (c := b) (s := j) hp hj hja A (u := 1)
    (Nat.coprime_one_left p) (by simpa [maskP87] using hzero)
    hε hi hi'
  exact h

/-- Rule (a), nonempty form: a nonempty parent at a pure zero
has every child nonempty (equal sizes summing to the parent). -/
theorem child_nonempty_of_maskP87 (hp : p.Prime) {j : ℕ}
    (hj : 1 ≤ j) (hja : j ≤ a) (hzero : maskP87 A j)
    {ε : ℕ} (hε : ε < p ^ (j - 1))
    (hparent : (pClass87 A (j - 1) ε).Nonempty)
    {i : ℕ} (hi : i < p) :
    (pClass87 A j (ε + i * p ^ (j - 1))).Nonempty := by
  have hsum := sum_child_card87 (A := A) (v := j - 1) hp.pos hε
  rw [Nat.sub_add_cancel hj] at hsum
  have heq : ∀ i' ∈ Finset.range p,
      (pClass87 A j (ε + i' * p ^ (j - 1))).card
        = (pClass87 A j (ε + i * p ^ (j - 1))).card :=
    fun i' hi' => child_card_eq_of_maskP87 hp hj hja hzero hε
      (Finset.mem_range.mp hi') hi
  rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_range,
    smul_eq_mul] at hsum
  rw [← Finset.card_pos]
  by_contra hcon
  push Not at hcon
  interval_cases h : (pClass87 A j (ε + i * p ^ (j - 1))).card
  · rw [mul_zero] at hsum
    exact (Finset.card_pos.mpr hparent).ne' hsum.symm

/-- Equal-size children: proportions average to the parent's,
`∑_i π_α(child_i) = p π_α(parent)` (paper §5.2 counting). -/
theorem sum_prop_child87 (hp : p.Prime) {v : ℕ} (hv : v + 1 ≤ a)
    (hzero : maskP87 A (v + 1)) {ε : ℕ} (hε : ε < p ^ v)
    (hparent : (pClass87 A v ε).Nonempty) (α : ℕ) :
    ∑ i ∈ Finset.range p,
        prop87 (pClass87 A (v + 1) (ε + i * p ^ v)) α
      = p * prop87 (pClass87 A v ε) α := by
  have hp0 : 0 < p := hp.pos
  have hcard : ∀ i : ℕ, i < p →
      (pClass87 A (v + 1) (ε + i * p ^ v)).card
        = (pClass87 A (v + 1) (ε + 0 * p ^ v)).card := by
    intro i hi
    have h := child_card_eq_of_maskP87 (A := A) hp
      (j := v + 1) (Nat.le_add_left 1 v) hv hzero
      (ε := ε) (by simpa using hε) hi hp0
    simpa using h
  have hpsum : p * (pClass87 A (v + 1) (ε + 0 * p ^ v)).card
      = (pClass87 A v ε).card := by
    have hsum := sum_child_card87 (A := A) (v := v) hp0 hε
    rw [Finset.sum_congr rfl (fun i hi =>
      hcard i (Finset.mem_range.mp hi)), Finset.sum_const,
      Finset.card_range, smul_eq_mul] at hsum
    exact hsum
  have hc0 : ((pClass87 A (v + 1) (ε + 0 * p ^ v)).card : ℚ) ≠ 0 := by
    have hne := child_nonempty_of_maskP87 (A := A) hp
      (j := v + 1) (Nat.le_add_left 1 v) hv hzero
      (ε := ε) (by simpa using hε)
      (by simpa using hparent) hp0
    exact_mod_cast (Finset.card_pos.mpr (by simpa using hne)).ne'
  have hpar : ((pClass87 A v ε).card : ℚ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hparent).ne'
  unfold prop87
  rw [Finset.sum_congr rfl (fun i hi => by
    rw [hcard i (Finset.mem_range.mp hi)] :
    ∀ i ∈ Finset.range p,
      (qCnt87 (pClass87 A (v + 1) (ε + i * p ^ v)) α : ℚ)
        / (pClass87 A (v + 1) (ε + i * p ^ v)).card
      = (qCnt87 (pClass87 A (v + 1) (ε + i * p ^ v)) α : ℚ)
        / (pClass87 A (v + 1) (ε + 0 * p ^ v)).card),
    ← Finset.sum_div, ← Nat.cast_sum, sum_child_qCnt87 hp0 hε]
  rw [← hpsum]
  push_cast
  field_simp

/-! ## Contained / uniform classes -/

/-- Proportions of a contained class are `1` at its residue,
`0` elsewhere (paper Lemma 5.2 leaf, stopped before depth `K`). -/
theorem prop87_of_contained87
    {C : Finset (ZMod (p ^ a) × ZMod (q ^ b))} (hC : C.Nonempty)
    {γ : ℕ} (hγ : ∀ x ∈ C, x.2.val % q = γ) :
    prop87 C γ = 1 ∧ ∀ α : ℕ, α ≠ γ → prop87 C α = 0 := by
  have hcard : (C.card : ℚ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hC).ne'
  constructor
  · unfold prop87 qCnt87
    rw [Finset.filter_true_of_mem (fun x hx => hγ x hx)]
    exact div_self hcard
  · intro α hα
    unfold prop87 qCnt87
    have hempty : C.filter (fun x => x.2.val % q = α) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [Finset.mem_filter] at hx
      exact hα (by rw [← hx.2, hγ x hx.1])
    rw [hempty]
    simp

/-- A uniform class meets every residue; in particular two
distinct residues when `q ≥ 2` (paper §5.2 endpoint). -/
theorem exists_pair_res_ne_of_uniform87 (hq : 2 ≤ q)
    {C : Finset (ZMod (p ^ a) × ZMod (q ^ b))} (hC : C.Nonempty)
    (h : Uniform87 C) :
    ∃ x ∈ C, ∃ x' ∈ C, x.2.val % q ≠ x'.2.val % q := by
  have hmeet : ∀ α : ℕ, α < q → ∃ x ∈ C, x.2.val % q = α := by
    intro α hα
    have hprop := h α hα
    have hcnt : 0 < qCnt87 C α := by
      by_contra hcon
      push Not at hcon
      interval_cases h0 : qCnt87 C α
      · unfold prop87 at hprop
        rw [h0] at hprop
        simp only [Nat.cast_zero, zero_div] at hprop
        have hq0 : (q : ℚ) ≠ 0 := by
          exact_mod_cast (by omega : q ≠ 0)
        exact one_div_ne_zero hq0 hprop.symm
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hcnt
    simp only [qCnt87, Finset.mem_filter] at hx
    exact ⟨x, hx.1, hx.2⟩
  obtain ⟨x, hxC, hx⟩ := hmeet 0 (by omega)
  obtain ⟨x', hx'C, hx'⟩ := hmeet 1 (by omega)
  exact ⟨x, hxC, x', hx'C, by rw [hx, hx']; omega⟩

/-- A nonempty non-contained class meets two residues. -/
theorem exists_pair_res_ne_of_not_contained87 (hq : 0 < q)
    {C : Finset (ZMod (p ^ a) × ZMod (q ^ b))} (hC : C.Nonempty)
    (h : ¬ Contained87 C) :
    ∃ x ∈ C, ∃ x' ∈ C, x.2.val % q ≠ x'.2.val % q := by
  obtain ⟨x₀, hx₀⟩ := hC
  have hγ : x₀.2.val % q < q := Nat.mod_lt _ hq
  have hnot : ¬ ∀ x ∈ C, x.2.val % q = x₀.2.val % q :=
    fun hall => h ⟨x₀.2.val % q, hγ, hall⟩
  push Not at hnot
  obtain ⟨x', hx'C, hx'⟩ := hnot
  exact ⟨x₀, hx₀, x', hx'C, fun he => hx' he.symm⟩

/-- Constant residue counts ⇒ uniform (counts sum to `|C|`). -/
theorem uniform87_of_qCnt_const (hq : 0 < q)
    {C : Finset (ZMod (p ^ a) × ZMod (q ^ b))} (hC : C.Nonempty)
    (hconst : ∀ α : ℕ, α < q → ∀ α' : ℕ, α' < q →
      qCnt87 C α = qCnt87 C α') :
    Uniform87 C := by
  intro α hα
  have hsum : q * qCnt87 C α = C.card := by
    have h := sum_qCnt87 hq C
    rw [Finset.sum_congr rfl (fun α' hα' =>
      hconst α' (Finset.mem_range.mp hα') α hα),
      Finset.sum_const, Finset.card_range, smul_eq_mul] at h
    exact h
  have hcard : (C.card : ℚ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hC).ne'
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold prop87
  rw [div_eq_iff hcard]
  have hsum' : (q : ℚ) * qCnt87 C α = C.card := by
    exact_mod_cast hsum
  field_simp
  linarith [hsum']

/-! ## Depth-`K` uniform leaf from `A[p^K q] = 0` -/

/-- **Depth-`K` leaf uniformity, count form** (paper Lemma 5.2,
final paragraph): `A[p^K q] = 0` makes the residue-count table
over sibling classes additive (85D2 mixed rectangle at levels
`(K, 1)`); an empty sibling then forces the remaining child's
counts constant in the residue.  This replaces the paper's
Lemma 1.1 over `Q(ζ_q)` coefficient comparison. -/
theorem qCnt_const_of_maskPQ87 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {K : ℕ} (hK : 1 ≤ K) (hKa : K ≤ a) (hb : 1 ≤ b)
    (hzero : maskPQ87 A K) {ε : ℕ} (hε : ε < p ^ (K - 1))
    {i i0 : ℕ} (hi : i < p) (hi0 : i0 < p)
    (hempty : pClass87 A K (ε + i0 * p ^ (K - 1)) = ∅)
    {α α' : ℕ} (hα : α < q) (hα' : α' < q) :
    qCnt87 (pClass87 A K (ε + i * p ^ (K - 1))) α
      = qCnt87 (pClass87 A K (ε + i * p ^ (K - 1))) α' := by
  have hcnt_eq : ∀ j k : ℕ,
      qCnt87 (pClass87 A K (ε + j * p ^ (K - 1))) k
        = (A.filter (fun x => x.1.val % p ^ K = ε + j * p ^ (K - 1)
            ∧ x.2.val % q = k)).card := by
    intro j k
    unfold qCnt87 pClass87
    rw [Finset.filter_filter]
  have hrect : ∀ j j' k k' : ℕ, j < p → j' < p → k < q → k' < q →
      qCnt87 (pClass87 A K (ε + j * p ^ (K - 1))) k
        + qCnt87 (pClass87 A K (ε + j' * p ^ (K - 1))) k'
      = qCnt87 (pClass87 A K (ε + j * p ^ (K - 1))) k'
        + qCnt87 (pClass87 A K (ε + j' * p ^ (K - 1))) k := by
    intro j j' k k' hj hj' hk hk'
    rw [hcnt_eq, hcnt_eq, hcnt_eq, hcnt_eq]
    have h := Paqbr85D2.rectangle_eq_of_fourier2_mixed_zero85D2
      (q := p) (r := q) (b := a) (c := b) (s := K) (t := 1)
      hp hq hpq hK hKa (le_refl 1) hb A 1 1
      (Nat.coprime_one_left p) (Nat.coprime_one_left q)
      (by simpa [maskPQ87] using hzero)
      (g := ε) (h := 0) hε (by simp) hj hj' hk hk'
    simpa using h
  exact Paqbr85D2.col_const_of_rectangle_of_empty_row85D2
    (q := p) (r := q)
    (fun j k => qCnt87 (pClass87 A K (ε + j * p ^ (K - 1))) k)
    hrect hi0
    (fun k _ => by rw [hempty]; simp [qCnt87])
    hi hα hα'

/-- Depth-`K` leaf is uniform modulo `q` (paper: `π_γ(D) = 1/q`). -/
theorem uniform_of_maskPQ_of_empty_sibling87 (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) {K : ℕ} (hK : 1 ≤ K)
    (hKa : K ≤ a) (hb : 1 ≤ b) (hzero : maskPQ87 A K)
    {ε : ℕ} (hε : ε < p ^ (K - 1)) {i i0 : ℕ}
    (hi : i < p) (hi0 : i0 < p)
    (hempty : pClass87 A K (ε + i0 * p ^ (K - 1)) = ∅)
    (hchild : (pClass87 A K (ε + i * p ^ (K - 1))).Nonempty) :
    Uniform87 (pClass87 A K (ε + i * p ^ (K - 1))) :=
  uniform87_of_qCnt_const hq.pos hchild
    (fun α hα α' hα' =>
      qCnt_const_of_maskPQ87 hp hq hpq hK hKa hb hzero hε hi hi0
        hempty hα hα')

/-- Root class uniform from `A[q] = 0` (paper §5.2: (4.2) gives
`π_α(A) = 1/q`; here directly by Lemma 1.1 counts at level 1
on the `q`-axis, 84C1). -/
theorem uniform_root_of_maskQ87 (hq : q.Prime) (hb : 1 ≤ b)
    (hzero : Paqbr83C3.fourier2 A
      (0, ((q ^ (b - 1) : ℕ) : ZMod (q ^ b))) = 0)
    (hA : A.Nonempty) : Uniform87 A := by
  apply uniform87_of_qCnt_const hq.pos hA
  intro α hα α' hα'
  have h := Paqbr84C1.childCountR_eq_of_pureZero (q := p) (r := q)
    (b := a) (c := b) (s := 1) hq (le_refl 1) hb A (u := 1)
    (Nat.coprime_one_left q) (by simpa using hzero)
    (r₀ := 0) (by simp) hα hα'
  unfold qCnt87
  simpa using h

/-! ## Lemma 5.2 rule (b): unique child at a non-zero level -/

/-- Unit inverse representative: `u` coprime to `M` and to the
prime `ℓ ∣ M` has an inverse multiplier `a` coprime to `ℓ`
with `a * u ≡ 1 [MOD M]`. -/
theorem exists_inv_mul_modEq87 {ℓ M u : ℕ} (hℓ : ℓ.Prime)
    (hM : ℓ ∣ M) (hM0 : M ≠ 0) (hu : Nat.Coprime u M) :
    ∃ a : ℕ, Nat.Coprime a ℓ ∧ a * u ≡ 1 [MOD M] := by
  classical
  haveI : NeZero M := ⟨hM0⟩
  set U := ZMod.unitOfCoprime u hu with hU
  refine ⟨(U⁻¹ : (ZMod M)ˣ).val.val, ?_, ?_⟩
  · rw [Nat.coprime_comm, hℓ.coprime_iff_not_dvd]
    intro hdvd
    have hcast : (((U⁻¹ : (ZMod M)ˣ).val.val : ℕ) : ZMod M)
        * (u : ZMod M) = 1 := by
      rw [ZMod.natCast_zmod_val]
      have hUval : (U : ZMod M) = (u : ZMod M) := by
        simp [hU, ZMod.unitOfCoprime]
      rw [← hUval]
      exact Units.inv_mul U
    have hmodeq : (U⁻¹ : (ZMod M)ˣ).val.val * u ≡ 1 [MOD M] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      rw [hcast]
    have hℓmodeq : (U⁻¹ : (ZMod M)ˣ).val.val * u ≡ 1 [MOD ℓ] :=
      Nat.ModEq.of_dvd hM hmodeq
    have h0 : ((U⁻¹ : (ZMod M)ˣ).val.val * u) % ℓ = 0 :=
      Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left hdvd u)
    rw [Nat.ModEq, h0, Nat.mod_eq_of_lt hℓ.one_lt] at hℓmodeq
    exact absurd hℓmodeq (by norm_num)
  · rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]
    have hUval : (U : ZMod M) = (u : ZMod M) := by
      simp [hU, ZMod.unitOfCoprime]
    rw [← hUval]
    simp [Units.inv_mul]

/-- Paper Lemma 5.2 rule (b), combinatorial step: a mixed parent
with two nonempty children contains two points in distinct
children with distinct residues modulo `q`. -/
theorem exists_pair_distinct_child87 {j ε i i' : ℕ} (hp : 0 < p)
    (hj : 1 ≤ j) (hε : ε < p ^ (j - 1))
    (hmixed : ∃ x ∈ pClass87 A (j - 1) ε,
      ∃ x' ∈ pClass87 A (j - 1) ε, x.2.val % q ≠ x'.2.val % q)
    (hi : i < p) (hi' : i' < p) (hii : i ≠ i')
    (hchild : (pClass87 A j (ε + i * p ^ (j - 1))).Nonempty)
    (hchild' : (pClass87 A j (ε + i' * p ^ (j - 1))).Nonempty) :
    ∃ x ∈ pClass87 A (j - 1) ε, ∃ x' ∈ pClass87 A (j - 1) ε,
      (x.1.val / p ^ (j - 1)) % p ≠ (x'.1.val / p ^ (j - 1)) % p
        ∧ x.2.val % q ≠ x'.2.val % q := by
  have hmem : ∀ (x : ZMod (p ^ a) × ZMod (q ^ b)) (t : ℕ), t < p →
      (x ∈ pClass87 A j (ε + t * p ^ (j - 1))
        ↔ x ∈ pClass87 A (j - 1) ε
          ∧ (x.1.val / p ^ (j - 1)) % p = t) := by
    intro x t ht
    have h := mem_pClass_child_iff87 (A := A) (v := j - 1) hp hε ht
      (x := x) (i := t)
    rwa [Nat.sub_add_cancel hj] at h
  obtain ⟨u, hu, v, hv, hres⟩ := hmixed
  by_cases hgu : (u.1.val / p ^ (j - 1)) % p
      = (v.1.val / p ^ (j - 1)) % p
  · -- same child: use a point in a different nonempty child
    obtain ⟨z, hz, hgz⟩ :
        ∃ z ∈ pClass87 A (j - 1) ε,
          (z.1.val / p ^ (j - 1)) % p
            ≠ (u.1.val / p ^ (j - 1)) % p := by
      by_cases hi0 : i = (u.1.val / p ^ (j - 1)) % p
      · obtain ⟨z, hz⟩ := hchild'
        refine ⟨z, ((hmem z i' hi').mp hz).1, ?_⟩
        rw [((hmem z i' hi').mp hz).2, ← hi0]
        exact fun h => hii h.symm
      · obtain ⟨z, hz⟩ := hchild
        refine ⟨z, ((hmem z i hi).mp hz).1, ?_⟩
        rw [((hmem z i hi).mp hz).2]
        exact hi0
    by_cases hzu : z.2.val % q = u.2.val % q
    · refine ⟨z, hz, v, hv, ?_, ?_⟩
      · rw [hgu] at hgz; exact hgz
      · rw [hzu]; exact hres
    · exact ⟨z, hz, u, hu, hgz, hzu⟩
  · exact ⟨u, hu, v, hv, hgu, hres⟩

/-- Paper Lemma 5.2 rule (b), Fourier step: points in distinct
children with distinct `q`-residues give, by row orthogonality
at their difference and unit scaling, `B[N/p^{j-1}] = 0`.
The difference has exact shape `(p^{j-1} u, v)` with `u, v`
units at `p, q` respectively (paper: `h = p^{j-1} h₀`,
`gcd(h₀, N/p^{j-1}) = 1`). -/
theorem maskB_of_diff87 (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {j : ℕ} (hj : 1 ≤ j) (hja : j ≤ a) (hb : 1 ≤ b)
    {x x' : ZMod (p ^ a) × ZMod (q ^ b)}
    (hpar : x.1.val % p ^ (j - 1) = x'.1.val % p ^ (j - 1))
    (hg : (x.1.val / p ^ (j - 1)) % p
      ≠ (x'.1.val / p ^ (j - 1)) % p)
    (hres : x.2.val % q ≠ x'.2.val % q)
    (hzero : Paqbr83C3.fourier2 B (x' - x) = 0) :
    maskB87 B (j - 1) := by
  classical
  have hP : 0 < p ^ (j - 1) := pow_pos hp.pos _
  have hMP : p ^ (a - j + 1) * p ^ (j - 1) = p ^ a := by
    rw [← pow_add]
    congr 1
    omega
  -- first coordinate: difference is `p^{j-1} * w`, `p ∤ w`
  obtain ⟨w, hw⟩ : ((p ^ (j - 1) : ℕ) : ℤ)
      ∣ (x'.1.val : ℤ) - (x.1.val : ℤ) := by
    rw [← Int.modEq_iff_dvd, Int.natCast_modEq_iff]
    exact hpar
  have hwp : ¬ (p : ℤ) ∣ w := by
    intro hpw
    obtain ⟨t, ht⟩ := hpw
    have hdvd : ((p ^ j : ℕ) : ℤ)
        ∣ (x'.1.val : ℤ) - (x.1.val : ℤ) := by
      refine ⟨t, ?_⟩
      rw [hw, ht]
      have hpP : p * p ^ (j - 1) = p ^ j := by
        rw [← pow_succ', Nat.sub_add_cancel hj]
      have hpP' : ((p ^ j : ℕ) : ℤ)
          = ((p ^ (j - 1) : ℕ) : ℤ) * (p : ℤ) := by
        rw [← hpP]
        push_cast
        ring
      rw [hpP']
      ring
    have hmodj : x.1.val % p ^ j = x'.1.val % p ^ j := by
      have h1 : (x.1.val : ℤ) ≡ (x'.1.val : ℤ)
          [ZMOD ((p ^ j : ℕ) : ℤ)] :=
        Int.modEq_iff_dvd.mpr hdvd
      exact Int.natCast_modEq_iff.mp h1
    have hε : x.1.val % p ^ (j - 1) < p ^ (j - 1) :=
      Nat.mod_lt _ hP
    have e1 := val_mod_pow_succ87 (p := p) (v := j - 1) hp.pos hε
      (n := x.1.val) (ε := x.1.val % p ^ (j - 1)) rfl
    have e2 := val_mod_pow_succ87 (p := p) (v := j - 1) hp.pos hε
      (n := x'.1.val) (ε := x.1.val % p ^ (j - 1)) hpar.symm
    rw [Nat.sub_add_cancel hj] at e1 e2
    rw [e1, e2] at hmodj
    exact hg (Nat.mul_right_cancel hP (Nat.add_left_cancel hmodj))
  set u := (w % ((p ^ (a - j + 1) : ℕ) : ℤ)).toNat with hudef
  have hu_cast : (u : ℤ) = w % ((p ^ (a - j + 1) : ℕ) : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by
      exact_mod_cast (pow_pos hp.pos _).ne'))
  have hu_modEq : (u : ℤ) ≡ w [ZMOD ((p ^ (a - j + 1) : ℕ) : ℤ)] := by
    rw [hu_cast]
    exact Int.mod_modEq w _
  have hup : ¬ p ∣ u := by
    intro hpu
    apply hwp
    have hdvd1 : ((p ^ (a - j + 1) : ℕ) : ℤ) ∣ w - (u : ℤ) :=
      Int.modEq_iff_dvd.mp hu_modEq
    have hpdvdM : (p : ℤ) ∣ ((p ^ (a - j + 1) : ℕ) : ℤ) := by
      exact_mod_cast dvd_pow_self p (by omega : a - j + 1 ≠ 0)
    have h1 : (p : ℤ) ∣ w - (u : ℤ) := dvd_trans hpdvdM hdvd1
    have h2 : (p : ℤ) ∣ (u : ℤ) := by exact_mod_cast hpu
    have h3 := dvd_add h1 h2
    simpa using h3
  have hu_cop_p : Nat.Coprime u p :=
    ((hp.coprime_iff_not_dvd).mpr hup).symm
  have hu_cop_M : Nat.Coprime u (p ^ (a - j + 1)) :=
    (Nat.coprime_pow_right_iff (by omega) u p).mpr hu_cop_p
  have hh1 : (x' - x).1
      = u • (((p ^ (j - 1) : ℕ)) : ZMod (p ^ a)) := by
    have hcast1 : (x' - x).1
        = ((((x'.1.val : ℤ) - (x.1.val : ℤ)) : ℤ) : ZMod (p ^ a)) := by
      show x'.1 - x.1 = _
      conv_lhs => rw [← ZMod.natCast_zmod_val x'.1,
        ← ZMod.natCast_zmod_val x.1]
      simp only [Int.cast_sub, Int.cast_natCast]
    rw [hcast1]
    have hsmul : u • (((p ^ (j - 1) : ℕ)) : ZMod (p ^ a))
        = ((((u : ℤ) * ((p ^ (j - 1) : ℕ) : ℤ)) : ℤ)
            : ZMod (p ^ a)) := by
      rw [nsmul_eq_mul]
      simp only [Int.cast_mul, Int.cast_natCast]
    rw [hsmul, ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
    obtain ⟨t, ht⟩ : ((p ^ (a - j + 1) : ℕ) : ℤ) ∣ w - (u : ℤ) :=
      Int.modEq_iff_dvd.mp hu_modEq
    refine ⟨-t, ?_⟩
    have hw_eq : w = (u : ℤ) + ((p ^ (a - j + 1) : ℕ) : ℤ) * t := by
      linarith [ht]
    rw [hw, hw_eq]
    have hMP' : ((p ^ (a - j + 1) : ℕ) : ℤ)
        * ((p ^ (j - 1) : ℕ) : ℤ) = ((p ^ a : ℕ) : ℤ) := by
      exact_mod_cast hMP
    calc (u : ℤ) * ((p ^ (j - 1) : ℕ) : ℤ)
          - ((p ^ (j - 1) : ℕ) : ℤ)
            * ((u : ℤ) + ((p ^ (a - j + 1) : ℕ) : ℤ) * t)
        = -(((p ^ (a - j + 1) : ℕ) : ℤ)
            * ((p ^ (j - 1) : ℕ) : ℤ)) * t := by ring
      _ = ((p ^ a : ℕ) : ℤ) * (-t) := by rw [hMP']; ring
  -- second coordinate: difference is a `q`-unit
  set d2 : ℤ := (x'.2.val : ℤ) - (x.2.val : ℤ) with hd2def
  have hqd2 : ¬ (q : ℤ) ∣ d2 := by
    intro hqd
    apply hres
    have h1 : (x.2.val : ℤ) ≡ (x'.2.val : ℤ) [ZMOD ((q : ℕ) : ℤ)] :=
      Int.modEq_iff_dvd.mpr hqd
    exact Int.natCast_modEq_iff.mp h1
  set v := (d2 % ((q ^ b : ℕ) : ℤ)).toNat with hvdef
  have hv_cast : (v : ℤ) = d2 % ((q ^ b : ℕ) : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by
      exact_mod_cast (pow_pos hq.pos _).ne'))
  have hv_modEq : (v : ℤ) ≡ d2 [ZMOD ((q ^ b : ℕ) : ℤ)] := by
    rw [hv_cast]
    exact Int.mod_modEq d2 _
  have hvq : ¬ q ∣ v := by
    intro hqv
    apply hqd2
    have hdvd1 : ((q ^ b : ℕ) : ℤ) ∣ d2 - (v : ℤ) :=
      Int.modEq_iff_dvd.mp hv_modEq
    have hqdvd : (q : ℤ) ∣ ((q ^ b : ℕ) : ℤ) := by
      exact_mod_cast dvd_pow_self q (by omega : b ≠ 0)
    have h1 : (q : ℤ) ∣ d2 - (v : ℤ) := dvd_trans hqdvd hdvd1
    have h2 : (q : ℤ) ∣ (v : ℤ) := by exact_mod_cast hqv
    have h3 := dvd_add h1 h2
    simpa using h3
  have hv_cop_q : Nat.Coprime v q :=
    ((hq.coprime_iff_not_dvd).mpr hvq).symm
  have hv_cop_pow : Nat.Coprime v (q ^ b) :=
    (Nat.coprime_pow_right_iff (by omega) v q).mpr hv_cop_q
  have hh2 : (x' - x).2 = v • (1 : ZMod (q ^ b)) := by
    have hcast2 : (x' - x).2 = (d2 : ZMod (q ^ b)) := by
      show x'.2 - x.2 = _
      rw [hd2def]
      conv_lhs => rw [← ZMod.natCast_zmod_val x'.2,
        ← ZMod.natCast_zmod_val x.2]
      simp only [Int.cast_sub, Int.cast_natCast]
    rw [hcast2, nsmul_eq_mul, mul_one]
    have hcastv : ((v : ℕ) : ZMod (q ^ b)) = ((v : ℤ) : ZMod (q ^ b)) := by
      simp only [Int.cast_natCast]
    rw [hcastv, ZMod.intCast_eq_intCast_iff]
    exact hv_modEq.symm
  -- unit scaling back to the canonical frequency
  obtain ⟨a1, ha1cop, ha1⟩ := exists_inv_mul_modEq87 hp
    (dvd_pow_self p (by omega : a - j + 1 ≠ 0))
    (pow_pos hp.pos _).ne' hu_cop_M
  obtain ⟨b1, hb1cop, hb1⟩ := exists_inv_mul_modEq87 hq
    (dvd_pow_self q (by omega : b ≠ 0))
    (pow_pos hq.pos _).ne' hv_cop_pow
  have hscaled := Paqbr85D2.fourier2_unit_mul_eq_zero85D2
    (q := p) (r := q) (b := a) (c := b) hp hq hpq B (x' - x)
    a1 b1 ha1cop hb1cop hzero
  have hfreq : (a1 • (x' - x).1, b1 • (x' - x).2)
      = (((p ^ (j - 1) : ℕ) : ZMod (p ^ a)), 1) := by
    congr 1
    · rw [hh1, smul_smul]
      have hMge : 2 ≤ p ^ (a - j + 1) := by
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (a - j + 1) :=
            Nat.pow_le_pow_right hp.pos (by omega)
      have hau1 : 1 ≤ a1 * u := by
        by_contra hlt
        push Not at hlt
        interval_cases h0 : a1 * u
        have : (0 : ℕ) ≡ 1 [MOD p ^ (a - j + 1)] := ha1
        rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (by omega)]
          at this
        norm_num at this
      obtain ⟨t, ht⟩ : p ^ (a - j + 1) ∣ a1 * u - 1 :=
        (Nat.modEq_iff_dvd' hau1).mp ha1.symm
      have ht' : a1 * u = 1 + p ^ (a - j + 1) * t := by omega
      rw [ht', nsmul_eq_mul]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      have hMP0 : ((p ^ (a - j + 1) : ℕ) : ZMod (p ^ a))
          * ((p ^ (j - 1) : ℕ) : ZMod (p ^ a)) = 0 := by
        rw [← Nat.cast_mul, hMP]
        exact ZMod.natCast_self _
      linear_combination (t : ZMod (p ^ a)) * hMP0
    · rw [hh2, smul_smul, nsmul_eq_mul, mul_one]
      have h := (ZMod.natCast_eq_natCast_iff (b1 * v) 1 (q ^ b)).mpr hb1
      simpa using h
  unfold maskB87
  rw [← hfreq]
  exact hscaled

/-- **Rule (b)** (paper Lemma 5.2 proof): if `A[p^j] ≠ 0` and a
depth-`j-1` class meets two residues modulo `q`, it has at most
one nonempty child.  The (1.3) implication
`B[N/p^{j-1}] = 0 → A[p^j] = 0` is the A-line input
(Malikiosis Lemma 10.3 / Proposition 10.4). -/
theorem child_unique_of_maskP_ne87 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hspec : Paqbr83C3.SpectralPair2 A B)
    {j : ℕ} (hj : 1 ≤ j) (hja : j ≤ a) (hb : 1 ≤ b)
    (h13 : maskB87 B (j - 1) → maskP87 A j)
    (hne : ¬ maskP87 A j)
    {ε : ℕ} (hε : ε < p ^ (j - 1))
    (hmixed : ∃ x ∈ pClass87 A (j - 1) ε,
      ∃ x' ∈ pClass87 A (j - 1) ε, x.2.val % q ≠ x'.2.val % q)
    {i i' : ℕ} (hi : i < p) (hi' : i' < p)
    (hchild : (pClass87 A j (ε + i * p ^ (j - 1))).Nonempty)
    (hchild' : (pClass87 A j (ε + i' * p ^ (j - 1))).Nonempty) :
    i = i' := by
  by_contra hii
  obtain ⟨x, hx, x', hx', hg, hres⟩ :=
    exists_pair_distinct_child87 hp.pos hj hε hmixed hi hi' hii
      hchild hchild'
  have hxA : x ∈ A := pClass87_subset _ _ hx
  have hx'A : x' ∈ A := pClass87_subset _ _ hx'
  have hxx' : x ≠ x' := fun h => hg (by rw [h])
  have hzero : Paqbr83C3.fourier2 B (x' - x) = 0 :=
    Paqbr84C1.fourier2_sub_eq_zero_of_spectralPair2_symm
      hspec hxA hx'A hxx'
  have hpar : x.1.val % p ^ (j - 1) = x'.1.val % p ^ (j - 1) := by
    rw [(mem_pClass87.mp hx).2, (mem_pClass87.mp hx').2]
  exact hne (h13 (maskB_of_diff87 hp hq hpq hj hja hb hpar hg hres
    hzero))

/-! ## Lemma 5.2: proportion differences in `Z[1/p]` -/

/-- **Lemma 5.2** (paper §5.1): for a class at depth `v < K`,
`π_α(C) - π_β(C) ∈ Z[1/p]`.  Proof by strong induction on
`K - v`, following the paper's stopping rule: contained leaf
(difference in `{-1,0,1}`); split at a pure zero into `p`
equal children (rule (a), relative size `1/p` each, 83C1 leaf
sum); split at a non-zero level into a unique nonempty child
(rule (b), same proportions), which at depth `K` is uniform
modulo `q` by `A[p^K q] = 0`.  Inputs from the A line: the
(1.3) implications for `1 ≤ j ≤ K`, `A[p^K] ≠ 0`,
`A[p^K q] = 0`. -/
theorem prop_sub_mem_div_pow87 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hspec : Paqbr83C3.SpectralPair2 A B)
    {K : ℕ} (hK : 1 ≤ K) (hKa : K ≤ a) (hb : 1 ≤ b)
    (h13 : ∀ j : ℕ, 1 ≤ j → j ≤ K → maskB87 B (j - 1) → maskP87 A j)
    (hAK : ¬ maskP87 A K) (hAKq : maskPQ87 A K)
    {v ε : ℕ} (hv : v < K) (hε : ε < p ^ v)
    (hC : (pClass87 A v ε).Nonempty)
    {α β : ℕ} (hα : α < q) (hβ : β < q) :
    ∃ m : ℤ, ∃ e : ℕ,
      prop87 (pClass87 A v ε) α - prop87 (pClass87 A v ε) β
        = m / (p : ℚ) ^ e := by
  have key : ∀ d v ε : ℕ, K - v = d → v < K → ε < p ^ v →
      (pClass87 A v ε).Nonempty →
      ∃ m : ℤ, ∃ e : ℕ,
        prop87 (pClass87 A v ε) α - prop87 (pClass87 A v ε) β
          = m / (p : ℚ) ^ e := by
    intro d
    induction d with
    | zero =>
      intro v ε hd hv
      omega
    | succ d ih =>
      intro v ε hd hv hε hC
      have hεchild : ∀ i : ℕ, i < p → ε + i * p ^ v < p ^ (v + 1) := by
        intro i hi
        calc ε + i * p ^ v < p ^ v + i * p ^ v :=
              Nat.add_lt_add_right hε _
          _ = (i + 1) * p ^ v := by ring
          _ ≤ p * p ^ v := Nat.mul_le_mul_right _ hi
          _ = p ^ (v + 1) := (pow_succ' p v).symm
      by_cases hcont : Contained87 (pClass87 A v ε)
      · obtain ⟨γ, _hγ, hγmem⟩ := hcont
        obtain ⟨h1, h0⟩ := prop87_of_contained87 hC hγmem
        by_cases hαγ : α = γ <;> by_cases hβγ : β = γ
        · exact ⟨0, 0, by simp [hαγ, hβγ, h1]⟩
        · exact ⟨1, 0, by simp [hαγ, h1, h0 β hβγ]⟩
        · exact ⟨-1, 0, by simp [hβγ, h1, h0 α hαγ]⟩
        · exact ⟨0, 0, by simp [h0 α hαγ, h0 β hβγ]⟩
      · have hmixed := exists_pair_res_ne_of_not_contained87
          hq.pos hC hcont
        by_cases hmask : maskP87 A (v + 1)
        · -- rule (a): p equal children, depth v+1 < K
          have hv1 : v + 1 < K := by
            by_contra h
            push Not at h
            have hvK : v + 1 = K := by omega
            exact hAK (hvK ▸ hmask)
          have hchild_ne : ∀ i : ℕ, i < p →
              (pClass87 A (v + 1) (ε + i * p ^ v)).Nonempty := by
            intro i hi
            have h := child_nonempty_of_maskP87 (A := A) hp
              (j := v + 1) (by omega) (by omega) hmask
              (ε := ε) (by simpa using hε) (by simpa using hC) hi
            simpa using h
          have hdiff : ∀ i : ℕ, ∃ m : ℤ, ∃ e : ℕ, i < p →
              prop87 (pClass87 A (v + 1) (ε + i * p ^ v)) α
                - prop87 (pClass87 A (v + 1) (ε + i * p ^ v)) β
              = m / (p : ℚ) ^ e := by
            intro i
            by_cases hi : i < p
            · obtain ⟨m, e, hm⟩ := ih (v + 1) (ε + i * p ^ v)
                (by omega) hv1 (hεchild i hi) (hchild_ne i hi)
              exact ⟨m, e, fun _ => hm⟩
            · exact ⟨0, 0, fun h => absurd h hi⟩
          choose m e hm using hdiff
          have hsumα := sum_prop_child87 (A := A) hp (v := v)
            (by omega) hmask hε hC α
          have hsumβ := sum_prop_child87 (A := A) hp (v := v)
            (by omega) hmask hε hC β
          have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
          have h1 : (p : ℚ)
              * (prop87 (pClass87 A v ε) α
                - prop87 (pClass87 A v ε) β)
              = ∑ i ∈ Finset.range p, (m i : ℚ) / (p : ℚ) ^ (e i) := by
            rw [mul_sub, ← hsumα, ← hsumβ,
              ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl (fun i hi => hm i (Finset.mem_range.mp hi))
          have hdiff_eq : prop87 (pClass87 A v ε) α
                - prop87 (pClass87 A v ε) β
              = ∑ i ∈ Finset.range p,
                  (m i : ℚ) / (p : ℚ) ^ (e i + 1) := by
            calc prop87 (pClass87 A v ε) α
                    - prop87 (pClass87 A v ε) β
                = (∑ i ∈ Finset.range p,
                    (m i : ℚ) / (p : ℚ) ^ (e i)) / p := by
                  rw [← h1]
                  field_simp
              _ = ∑ i ∈ Finset.range p,
                    (m i : ℚ) / (p : ℚ) ^ (e i + 1) := by
                  rw [Finset.sum_div]
                  apply Finset.sum_congr rfl
                  intro i _
                  rw [pow_succ]
                  exact div_div _ _ _
          rw [hdiff_eq]
          exact Paqbr83C1.exists_div_pow_of_leaf_sum83C1 hp.ne_zero
            (Finset.range p) (fun i => e i + 1) m
        · -- rule (b): unique nonempty child
          obtain ⟨i0, hi0, hchild0⟩ : ∃ i : ℕ, i < p ∧
              (pClass87 A (v + 1) (ε + i * p ^ v)).Nonempty := by
            by_contra hcon
            push Not at hcon
            have hsum := sum_child_card87 (A := A) hp.pos hε
            have hzero : ∀ i ∈ Finset.range p,
                (pClass87 A (v + 1) (ε + i * p ^ v)).card = 0 := by
              intro i hi
              rw [Finset.card_eq_zero]
              exact hcon i (Finset.mem_range.mp hi)
            rw [Finset.sum_congr rfl hzero] at hsum
            simp at hsum
            exact (Finset.card_pos.mpr hC).ne' hsum.symm
          have huniq : ∀ i : ℕ, i < p → i ≠ i0 →
              pClass87 A (v + 1) (ε + i * p ^ v) = ∅ := by
            intro i hi hii
            by_contra hne
            have hchild_i : (pClass87 A (v + 1)
                (ε + i * p ^ v)).Nonempty :=
              Finset.nonempty_iff_ne_empty.mpr hne
            have h := child_unique_of_maskP_ne87 hp hq hpq hspec
              (j := v + 1) (by omega) (by omega) hb
              (h13 (v + 1) (by omega) (by omega)) hmask
              (ε := ε) (by simpa using hε) (by simpa using hmixed)
              hi hi0 (by simpa using hchild_i)
              (by simpa using hchild0)
            exact hii h
          have hparent_eq : pClass87 A v ε
              = pClass87 A (v + 1) (ε + i0 * p ^ v) := by
            ext x
            constructor
            · intro hx
              have hglt : (x.1.val / p ^ v) % p < p :=
                Nat.mod_lt _ hp.pos
              have hxchild : x ∈ pClass87 A (v + 1)
                  (ε + ((x.1.val / p ^ v) % p) * p ^ v) :=
                (mem_pClass_child_iff87 hp.pos hε hglt).mpr ⟨hx, rfl⟩
              by_cases hg : (x.1.val / p ^ v) % p = i0
              · rwa [hg] at hxchild
              · rw [huniq _ hglt hg] at hxchild
                exact absurd hxchild (Finset.notMem_empty x)
            · intro hx
              exact ((mem_pClass_child_iff87 hp.pos hε hi0).mp hx).1
          by_cases hv1 : v + 1 < K
          · have h := ih (v + 1) (ε + i0 * p ^ v) (by omega) hv1
              (hεchild i0 hi0) hchild0
            rwa [hparent_eq]
          · have hvK : v + 1 = K := by omega
            obtain ⟨i1, hi1, hi1ne⟩ : ∃ i1 : ℕ, i1 < p ∧ i1 ≠ i0 := by
              by_cases h : i0 = 0
              · exact ⟨1, hp.one_lt, by omega⟩
              · exact ⟨0, hp.pos, fun h0 => h h0.symm⟩
            have hunif : Uniform87
                (pClass87 A (v + 1) (ε + i0 * p ^ v)) := by
              have hK1 : K - 1 = v := by omega
              have h := uniform_of_maskPQ_of_empty_sibling87 hp hq hpq
                (K := K) hK hKa hb hAKq
                (ε := ε) (by rw [hK1]; exact hε)
                (i := i0) (i0 := i1) hi0 hi1
                (by rw [hK1, ← hvK]; exact huniq i1 hi1 hi1ne)
                (by rw [hK1, ← hvK]; exact hchild0)
              rwa [hK1, ← hvK] at h
            rw [hparent_eq, hunif α hα, hunif β hβ]
            exact ⟨0, 0, by simp⟩
  exact key (K - v) v ε rfl hv hε hC

/-! ## §5.2: uniform-or-contained, propagation, contradiction -/

/-- **Uniform-or-contained per class** (paper §5.2, first
paragraph): Lemma 5.1 (`Z_(p)`) + Lemma 5.2 (`Z[1/p]`
differences) + 83C1 proportion dichotomy. -/
theorem uniform_or_contained87 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q)
    {C : Finset (ZMod (p ^ a) × ZMod (q ^ b))} (hC : C.Nonempty)
    (hlocal : ∀ α : ℕ, α < q →
      Paqbr83C1.InLocal83C1 p 0 (prop87 C α))
    (hdiff : ∀ α : ℕ, α < q → ∀ β : ℕ, β < q →
      ∃ m : ℤ, ∃ e : ℕ, prop87 C α - prop87 C β = m / (p : ℚ) ^ e) :
    Uniform87 C ∨ Contained87 C := by
  have h := Paqbr83C1.proportion_dichotomy_of_local83C1 hp hq.pos
    (fun α : Fin q => prop87 C α.val)
    (fun α => prop87_nonneg C α.val)
    (by
      rw [Fin.sum_univ_eq_sum_range (fun α => prop87 C α) q]
      exact sum_prop87 hq.pos hC)
    (fun α => hlocal α.val α.isLt)
    (fun α β => hdiff α.val α.isLt β.val β.isLt)
  rcases h with hunif | ⟨α, hα1, _hα0⟩
  · exact Or.inl (fun α hα => hunif ⟨α, hα⟩)
  · refine Or.inr ⟨α.val, α.isLt, ?_⟩
    have hcard : (C.card : ℚ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr hC).ne'
    have hcnt : qCnt87 C α.val = C.card := by
      unfold prop87 at hα1
      rw [div_eq_one_iff_eq hcard] at hα1
      exact_mod_cast hα1
    intro x hx
    by_contra hne
    have hfilter : C.filter (fun x => x.2.val % q = α.val) = C :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        (by rw [← hcnt]; exact le_refl _)
    have hxmem : x ∈ C.filter (fun x => x.2.val % q = α.val) := by
      rw [hfilter]; exact hx
    exact hne (Finset.mem_filter.mp hxmem).2

/-- **`p < q` uniform parent ⇒ every child uniform** (paper
§5.2: `qn_α = p - t` counting; here in the sharper form
`∑_i π_γ(child_i) = p/q < 1`, so no child can be contained in
`A_γ` with proportion `1`). -/
theorem uniform_child_of_uniform_parent87 (hp : p.Prime)
    (hq : q.Prime) (hpq_lt : p < q) {v : ℕ} (hv : v + 1 ≤ a)
    (hmask : maskP87 A (v + 1)) {ε : ℕ} (hε : ε < p ^ v)
    (hparent : (pClass87 A v ε).Nonempty)
    (hunif : Uniform87 (pClass87 A v ε))
    (hdich : ∀ i : ℕ, i < p →
      Uniform87 (pClass87 A (v + 1) (ε + i * p ^ v))
        ∨ Contained87 (pClass87 A (v + 1) (ε + i * p ^ v)))
    {i : ℕ} (hi : i < p) :
    Uniform87 (pClass87 A (v + 1) (ε + i * p ^ v)) := by
  rcases hdich i hi with h | h
  · exact h
  · exfalso
    obtain ⟨γ, hγ, hγmem⟩ := h
    have hchild_ne : (pClass87 A (v + 1)
        (ε + i * p ^ v)).Nonempty := by
      have h := child_nonempty_of_maskP87 (A := A) hp
        (j := v + 1) (by omega) hv hmask
        (ε := ε) (by simpa using hε) (by simpa using hparent) hi
      simpa using h
    obtain ⟨hprop1, -⟩ := prop87_of_contained87 hchild_ne hγmem
    have hsum := sum_prop_child87 (A := A) hp hv hmask hε hparent γ
    rw [hunif γ hγ] at hsum
    have hle : prop87 (pClass87 A (v + 1) (ε + i * p ^ v)) γ
        ≤ ∑ i' ∈ Finset.range p,
            prop87 (pClass87 A (v + 1) (ε + i' * p ^ v)) γ :=
      Finset.single_le_sum (fun i' _ => prop87_nonneg _ γ)
        (Finset.mem_range.mpr hi)
    rw [hprop1, hsum] at hle
    have hq' : (0 : ℚ) < q := by exact_mod_cast hq.pos
    have hpq' : (p : ℚ) < q := by exact_mod_cast hpq_lt
    rw [mul_one_div, le_div_iff₀ hq'] at hle
    linarith

/-- **Uniformity propagates to depth `k`** (paper §5.2:
"By induction, every class at depth `k` is uniform"). -/
theorem uniform_class_depth87 (hp : p.Prime) (hq : q.Prime)
    (hpq_lt : p < q) {k : ℕ} (hk : k ≤ a)
    (hmask : ∀ j : ℕ, 1 ≤ j → j ≤ k → maskP87 A j)
    (hroot_ne : (pClass87 A 0 0).Nonempty)
    (hroot : Uniform87 (pClass87 A 0 0))
    (hdich : ∀ v : ℕ, v ≤ k → ∀ ε : ℕ, ε < p ^ v →
      (pClass87 A v ε).Nonempty →
      Uniform87 (pClass87 A v ε) ∨ Contained87 (pClass87 A v ε))
    {ε : ℕ} (hε : ε < p ^ k) :
    (pClass87 A k ε).Nonempty ∧ Uniform87 (pClass87 A k ε) := by
  have key : ∀ v : ℕ, v ≤ k → ∀ ε : ℕ, ε < p ^ v →
      (pClass87 A v ε).Nonempty ∧ Uniform87 (pClass87 A v ε) := by
    intro v
    induction v with
    | zero =>
      intro _ ε hε
      have hε0 : ε = 0 := by
        simp at hε
        omega
      subst hε0
      exact ⟨hroot_ne, hroot⟩
    | succ v ih =>
      intro hvk ε hε
      have hi : ε / p ^ v < p := by
        by_contra h
        push Not at h
        have hle : p ^ (v + 1) ≤ ε :=
          calc p ^ (v + 1) = p * p ^ v := pow_succ' p v
            _ ≤ (ε / p ^ v) * p ^ v := Nat.mul_le_mul_right _ h
            _ ≤ ε := Nat.div_mul_le_self ε (p ^ v)
        omega
      have hε0 : ε % p ^ v < p ^ v :=
        Nat.mod_lt _ (pow_pos hp.pos v)
      have hεeq : ε = ε % p ^ v + (ε / p ^ v) * p ^ v := by
        have h := Nat.div_add_mod ε (p ^ v)
        rw [mul_comm] at h
        omega
      obtain ⟨hpar_ne, hpar_unif⟩ := ih (by omega) (ε % p ^ v) hε0
      have hmaskv : maskP87 A (v + 1) := hmask (v + 1) (by omega) hvk
      have hchild_ne : ∀ i : ℕ, i < p →
          (pClass87 A (v + 1) (ε % p ^ v + i * p ^ v)).Nonempty := by
        intro i hi'
        have h := child_nonempty_of_maskP87 (A := A) hp
          (j := v + 1) (by omega) (by omega) hmaskv
          (ε := ε % p ^ v) (by simpa using hε0)
          (by simpa using hpar_ne) hi'
        simpa using h
      have hεchild : ∀ i : ℕ, i < p →
          ε % p ^ v + i * p ^ v < p ^ (v + 1) := by
        intro i hi'
        calc ε % p ^ v + i * p ^ v < p ^ v + i * p ^ v :=
              Nat.add_lt_add_right hε0 _
          _ = (i + 1) * p ^ v := by ring
          _ ≤ p * p ^ v := Nat.mul_le_mul_right _ hi'
          _ = p ^ (v + 1) := (pow_succ' p v).symm
      have hunif_child := uniform_child_of_uniform_parent87 hp hq
        hpq_lt (v := v) (by omega) hmaskv hε0 hpar_ne hpar_unif
        (fun i' hi' => hdich (v + 1) hvk (ε % p ^ v + i' * p ^ v)
          (hεchild i' hi') (hchild_ne i' hi')) hi
      rw [hεeq]
      exact ⟨hchild_ne _ hi, hunif_child⟩
  exact key k (le_refl k) ε hε

/-- **§5 final contradiction assembly** (paper §5.2, proof of
Theorem 1): no minimal counterexample exists, modulo exactly
the labelled A-line inputs (Malikiosis §1.2: (1.3) implications,
(1.4) mask pattern, `A[q] = 0`, absorption-free (iii) at
`j = k`) and the B/§4-line weight shape (Lemma 4.4 `R_v` total
weight `= |C ∩ A_α| / μ`, `μ = c/q`, `c = p^v |C|`).
This is **not** `hTwoPrimary'`: the coordinator must still
supply those inputs from the A/B lines. -/
theorem false_of_minimal_counterexample87 (hp : p.Prime)
    (hq : q.Prime) (hpq_lt : p < q) (hb : 1 ≤ b)
    (hspec : Paqbr83C3.SpectralPair2 A B) (hA : A.Nonempty)
    {k K : ℕ} (hk1 : 1 ≤ k) (hkK : k < K) (hKa : K ≤ a)
    (hmaskP_le : ∀ j : ℕ, 1 ≤ j → j ≤ k → maskP87 A j)
    (hmaskP_k1 : ¬ maskP87 A (k + 1))
    (hmaskP_K : ¬ maskP87 A K)
    (hmaskPQ_K : maskPQ87 A K)
    (hmaskQ : Paqbr83C3.fourier2 A
      (0, ((q ^ (b - 1) : ℕ) : ZMod (q ^ b))) = 0)
    (h13 : ∀ j : ℕ, 1 ≤ j → j ≤ K → maskB87 B (j - 1) → maskP87 A j)
    (habsorb : ∃ ε : ℕ, ε < p ^ k ∧ ∃ i : ℕ, i < p ∧ ∃ i' : ℕ,
      i' < p ∧ i ≠ i'
        ∧ (pClass87 A (k + 1) (ε + i * p ^ k)).Nonempty
        ∧ (pClass87 A (k + 1) (ε + i' * p ^ k)).Nonempty)
    (hweight : ∀ v : ℕ, v ≤ k → ∀ ε : ℕ, ε < p ^ v →
      (pClass87 A v ε).Nonempty → ∀ α : ℕ, α < q →
      ∃ wtot μ cA : ℚ, Paqbr83C1.InLocal83C1 p v wtot
        ∧ wtot = (qCnt87 (pClass87 A v ε) α : ℚ) / μ
        ∧ μ = cA / q
        ∧ cA = (p : ℚ) ^ v * (pClass87 A v ε).card
        ∧ cA ≠ 0) :
    False := by
  have hpq : p ≠ q := ne_of_lt hpq_lt
  have hdich : ∀ v : ℕ, v ≤ k → ∀ ε : ℕ, ε < p ^ v →
      (pClass87 A v ε).Nonempty →
      Uniform87 (pClass87 A v ε) ∨ Contained87 (pClass87 A v ε) := by
    intro v hvk ε hε hC
    apply uniform_or_contained87 hp hq hpq hC
    · intro α hα
      obtain ⟨wtot, μ, cA, hwloc, hw, hμ, hcA, hcA0⟩ :=
        hweight v hvk ε hε hC α hα
      exact prop_inLocal_of_weight87 hp hq hpq hC hwloc hw hμ hcA hcA0
    · intro α hα β hβ
      exact prop_sub_mem_div_pow87 hp hq hpq hspec (by omega) hKa hb
        h13 hmaskP_K hmaskPQ_K (by omega) hε hC hα hβ
  have hroot_eq : pClass87 A 0 0 = A := by
    ext x
    simp only [pClass87, pow_zero, Finset.mem_filter, Nat.mod_one,
      and_true]
  have hroot_ne : (pClass87 A 0 0).Nonempty := by
    rw [hroot_eq]; exact hA
  have hroot : Uniform87 (pClass87 A 0 0) := by
    rw [hroot_eq]
    exact uniform_root_of_maskQ87 hq hb hmaskQ hA
  obtain ⟨ε, hε, i, hi, i', hi', hii, hchild, hchild'⟩ := habsorb
  obtain ⟨hpar_ne, hpar_unif⟩ := uniform_class_depth87 hp hq hpq_lt
    (by omega) hmaskP_le hroot_ne hroot hdich hε
  have hmixed := exists_pair_res_ne_of_uniform87 (by omega)
    hpar_ne hpar_unif
  have h := child_unique_of_maskP_ne87 hp hq hpq hspec
    (j := k + 1) (by omega) (by omega) hb
    (h13 (k + 1) (by omega) (by omega)) hmaskP_k1 hε hmixed
    hi hi' hchild hchild'
  exact hii h

/-! ## Regression (true calls at `p = 2, q = 3`) -/

/-- Regression: Lemma 5.1 derivation, root uniformity from
`A[3] = 0`, and proportion sum, truly called at `p = 2, q = 3`
with arbitrary exponents. -/
theorem regression87 {a b : ℕ} [NeZero (2 ^ a)] [NeZero (3 ^ b)]
    {A : Finset (ZMod (2 ^ a) × ZMod (3 ^ b))} (hA : A.Nonempty)
    (hb : 1 ≤ b)
    {wtot μ cA : ℚ} (hwloc : Paqbr83C1.InLocal83C1 2 1 wtot)
    (hw : wtot = (qCnt87 A 0 : ℚ) / μ) (hμ : μ = cA / 3)
    (hcA : cA = (2 : ℚ) ^ 1 * A.card) (hcA0 : cA ≠ 0)
    (hmaskQ : Paqbr83C3.fourier2 A
      (0, ((3 ^ (b - 1) : ℕ) : ZMod (3 ^ b))) = 0) :
    Paqbr83C1.InLocal83C1 2 0 (prop87 A 0)
      ∧ Uniform87 A
      ∧ ∑ α ∈ Finset.range 3, prop87 A α = 1 :=
  ⟨prop_inLocal_of_weight87 (p := 2) (q := 3) (by norm_num)
      (by norm_num) (by norm_num) hA hwloc hw hμ hcA hcA0,
    uniform_root_of_maskQ87 (p := 2) (q := 3) (by norm_num) hb
      hmaskQ hA,
    sum_prop87 (by norm_num) hA⟩

#check @prop_inLocal_of_weight87
#check @prop_inLocal_of_component_weights87
#check @child_card_eq_of_maskP87
#check @child_unique_of_maskP_ne87
#check @uniform_of_maskPQ_of_empty_sibling87
#check @prop_sub_mem_div_pow87
#check @uniform_or_contained87
#check @uniform_child_of_uniform_parent87
#check @uniform_class_depth87
#check @false_of_minimal_counterexample87
#check @regression87

#print axioms prop_inLocal_of_weight87
#print axioms prop_inLocal_of_component_weights87
#print axioms child_card_eq_of_maskP87
#print axioms child_nonempty_of_maskP87
#print axioms sum_prop_child87
#print axioms qCnt_const_of_maskPQ87
#print axioms uniform_of_maskPQ_of_empty_sibling87
#print axioms uniform_root_of_maskQ87
#print axioms exists_pair_distinct_child87
#print axioms maskB_of_diff87
#print axioms child_unique_of_maskP_ne87
#print axioms prop_sub_mem_div_pow87
#print axioms uniform_or_contained87
#print axioms uniform_child_of_uniform_parent87
#print axioms uniform_class_depth87
#print axioms false_of_minimal_counterexample87
#print axioms regression87

end Paqbr87C3
