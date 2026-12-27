module

public import Mathlib
public import PaqBRC.PaqbrBatch87A1
public import PaqBRC.PaqbrBatch87A2
public import PaqBRC.PaqbrBatch87A3
public import PaqBRC.PaqbrBatch87C3
public import PaqBRC.PaqbrBatch86E1

@[expose] public section

/-!
# Batch88 C3: wiring the minimal-counterexample contradiction

Goal: instantiate every input of 87C3
`false_of_minimal_counterexample87` from the 87A2
`exists_m_k_K87` (1.3)/(1.4) output and the 87A1
absorption-free definition, item by item, so that the only
remaining inputs are the named source-level ones:

* **Malikiosis Lemma 10.3 / Proposition 10.4本体**, in the
  exact 87A2 residual form `Malikiosis103_10487` (hypothesis
  `hMalikiosis88` below, quantified over maximal
  counterexamples; NOT proved here);
* **Song–Wang Lemma 4.4 / §4 weight shape** (`hweight` of
  87C3, hypothesis `hWeight88` below; NOT proved here).
  Note: 87C3 consumes it only for depths `v ≤ k`; here it is
  stated for `v ≤ a` because `k` is produced inside the
  argument from `exists_m_k_K87`.  This is a (mild)
  strengthening of the consumed form and is flagged as such;
* **Malikiosis Theorem 10.9 unproved items** at a maximal
  counterexample (hypothesis `hThm109_88` below):
  (ii) `B` not exclusively `q`-cycles
  (`¬ qCycleUnion87 B`), (i) `B[q^b] = 0`, `A[p] = 0`,
  `A[q] = 0`, (iii) absorption-free at the `p`-levels
  (`AbsFreeP A`).  NOT proved here.

## What is derived here (no supply `Prop`, nothing labelled
## unconditional)

* Mask translation between 87A2 `mask87 X s t = X[p^s q^t]`
  and the 87C3 frequency forms: `maskP87 A j ↔ mask87 A j 0
  = 0`, `maskB87 B j ↔ mask87 B (a-j) b = 0` (`j ≤ a`),
  `maskPQ87 A K ↔ mask87 A K 1 = 0`, and the `A[q] = 0`
  form `↔ mask87 A 0 1 = 0`.
* `habsorb` of 87C3 from 87A1 `AbsFreeP A` at level `k < a`
  (`habsorb_of_absFreeP88`): the two points in one
  `p^k`-class but distinct `p^(k+1)`-classes give
  `ε = u mod p^k`, `i = (u/p^k) mod p`, `i' = (v/p^k) mod p`
  via `n % p^(k+1) = n % p^k + ((n/p^k) % p) * p^k`.
* `h13` of 87C3 from the (1.3) comparison output of
  `exists_m_k_K87`: for `1 ≤ j ≤ K = m+1`,
  `maskB87 B (j-1)` is `mask87 B (a-(j-1)) b = 0`, and
  (1.3) at `j-1 ≤ m` turns it into `mask87 A j 0 = 0`,
  i.e. `maskP87 A j`.
* `hmaskP_le`, `hmaskP_k1`, `hmaskP_K`, `hmaskPQ_K`,
  `hmaskQ` of 87C3 from the (1.4) output plus `A[q] = 0`,
  by the translations above.
* Hence `false_of_mask_data88` (mask-data form) and
  `false_of_thm109_data88` (single maximal-counterexample
  instance, consuming `exists_m_k_K87`): no such minimal
  counterexample exists, modulo exactly the named inputs.
* Conditional `hTwoPrimary'` (`hTwoPrimary'_conditional88`,
  signature verbatim the 87A3 ordered/unordered endpoint
  shape: nonempty, distinct primes including `2`, arbitrary
  positive exponents) from the three named hypotheses
  quantified over maximal counterexamples, via 87A1
  `exists_maximal_counterexample87A1` (both shores: if `B`
  is the nontiling shore, swap) and 87A3
  `hTwoPrimary'_of_ordered87A3`.
* Conditional literal cyclic PAQBR iff
  (`paqbr_cyclic_iff_conditional88`) by feeding that
  conditional `hTwoPrimary'` into 86E1
  `paqbr_cyclic_iff_ordered86E1`.

`hTwoPrimary'` and PAQBR are **not** claimed unconditional:
the three hypotheses above are exactly the remaining
source-level gaps (Malikiosis 10.3/10.4/10.9, Song–Wang
Lemma 4.4 weight).
-/

namespace Paqbr88C3

open Finset

variable {p q a b : ℕ} [NeZero (p ^ a)] [NeZero (q ^ b)]
  {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}

/-! ## Mask translation: 87A2 `mask87` ↔ 87C3 frequency forms -/

/-- `A[p^j] = 0`: 87C3 `maskP87` is 87A2 `mask87 A j 0 = 0`
(the second frequency component is `(q^b : ZMod (q^b)) = 0`). -/
theorem maskP87_iff_mask87_88 {j : ℕ} :
    Paqbr87C3.maskP87 A j ↔ Paqbr87A2.mask87 A j 0 = 0 := by
  simp only [Paqbr87C3.maskP87, Paqbr87A2.mask87,
    Paqbr87A2.freq87, Nat.sub_zero, ZMod.natCast_self]

/-- `B[N/p^j] = 0` (`j ≤ a`): 87C3 `maskB87` is 87A2
`mask87 B (a-j) b = 0`. -/
theorem maskB87_iff_mask87_88 {j : ℕ} (hj : j ≤ a) :
    Paqbr87C3.maskB87 B j ↔ Paqbr87A2.mask87 B (a - j) b = 0 := by
  have h1 : a - (a - j) = j := Nat.sub_sub_self hj
  simp only [Paqbr87C3.maskB87, Paqbr87A2.mask87,
    Paqbr87A2.freq87, h1, Nat.sub_self, pow_zero, Nat.cast_one]

/-- `A[p^K q] = 0`: 87C3 `maskPQ87` is 87A2
`mask87 A K 1 = 0`, literally. -/
theorem maskPQ87_iff_mask87_88 {K : ℕ} :
    Paqbr87C3.maskPQ87 A K ↔ Paqbr87A2.mask87 A K 1 = 0 :=
  Iff.rfl

/-- `A[q] = 0` in the 87C3 `hmaskQ` frequency form is 87A2
`mask87 A 0 1 = 0` (first component `(p^a : ZMod (p^a)) = 0`). -/
theorem maskQ_iff_mask87_88 :
    (Paqbr83C3.fourier2 A
      (0, ((q ^ (b - 1) : ℕ) : ZMod (q ^ b))) = 0)
      ↔ Paqbr87A2.mask87 A 0 1 = 0 := by
  simp only [Paqbr87A2.mask87, Paqbr87A2.freq87, Nat.sub_zero,
    ZMod.natCast_self]

/-! ## `habsorb` from 87A1 absorption-free -/

/-- Digit decomposition: `n % p^(k+1)` is `n % p^k` plus the
`k`-th base-`p` digit times `p^k`. -/
theorem mod_pow_succ88 {n k : ℕ} (hp : 0 < p) :
    n % p ^ (k + 1) = n % p ^ k + ((n / p ^ k) % p) * p ^ k := by
  have hpk : 0 < p ^ k := pow_pos hp k
  have hlt : n % p ^ k + ((n / p ^ k) % p) * p ^ k < p ^ (k + 1) := by
    have h1 : n % p ^ k < p ^ k := Nat.mod_lt _ hpk
    have h2 : (n / p ^ k) % p < p := Nat.mod_lt _ hp
    rw [pow_succ]
    nlinarith [h1, h2, hpk]
  have hdecomp : n = (n % p ^ k + ((n / p ^ k) % p) * p ^ k)
      + p ^ (k + 1) * (n / p ^ k / p) := by
    have e1 := Nat.div_add_mod n (p ^ k)
    have e2 := Nat.div_add_mod (n / p ^ k) p
    rw [pow_succ]
    nlinarith [e1, e2]
  conv_lhs => rw [hdecomp]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- **`habsorb` derived**: 87A1 `AbsFreeP A` (Malikiosis
Def. 9.5 / Song–Wang §1.2(iii)) at level `k < a` gives
exactly the 87C3 `habsorb` shape: a depth-`k` class with
two nonempty children at depth `k+1`. -/
theorem habsorb_of_absFreeP88 (hp : 0 < p) {k : ℕ} (hk : k < a)
    (habs : Paqbr87A1.AbsFreeP A) :
    ∃ ε : ℕ, ε < p ^ k ∧ ∃ i : ℕ, i < p ∧ ∃ i' : ℕ,
      i' < p ∧ i ≠ i'
        ∧ (Paqbr87C3.pClass87 A (k + 1) (ε + i * p ^ k)).Nonempty
        ∧ (Paqbr87C3.pClass87 A (k + 1)
            (ε + i' * p ^ k)).Nonempty := by
  obtain ⟨u, hu, v, hv, hsame, hdiff⟩ := habs k hk
  refine ⟨u.1.val % p ^ k, Nat.mod_lt _ (pow_pos hp k),
    (u.1.val / p ^ k) % p, Nat.mod_lt _ hp,
    (v.1.val / p ^ k) % p, Nat.mod_lt _ hp, ?_, ?_, ?_⟩
  · intro hii
    apply hdiff
    rw [mod_pow_succ88 hp, mod_pow_succ88 hp, hsame, hii]
  · exact ⟨u, Paqbr87C3.mem_pClass87.mpr
      ⟨hu, mod_pow_succ88 hp⟩⟩
  · refine ⟨v, Paqbr87C3.mem_pClass87.mpr ⟨hv, ?_⟩⟩
    rw [mod_pow_succ88 hp, hsame]

/-! ## Wiring: (1.3)/(1.4) mask data + absorption-free +
weight ⟹ `False` (87C3 consumption, item by item) -/

/-- **Minimal counterexample does not exist, mask-data
form**: from the (1.3) comparison and (1.4) package in
87A2 `mask87` form (the output shape of
`exists_m_k_K87`), `A[q] = 0`, 87A1 absorption-free, and
the 87C3 `hweight` shape at depths `v ≤ k`, every input
of 87C3 `false_of_minimal_counterexample87` is derived:
`hmaskP_le`/`hmaskP_k1`/`hmaskP_K`/`hmaskPQ_K`/`hmaskQ` by
mask translation, `h13` by (1.3) at `j-1 ≤ m`, `habsorb`
by `habsorb_of_absFreeP88`.  The only non-derived input
is `hweight` (Song–Wang Lemma 4.4). -/
theorem false_of_mask_data88 (hp : p.Prime) (hq : q.Prime)
    (hpq_lt : p < q) (hb : 1 ≤ b)
    (hspec : Paqbr83C3.SpectralPair2 A B) (hA : A.Nonempty)
    {m k K : ℕ} (hK : K = m + 1) (hk1 : 1 ≤ k) (hkK : k < K)
    (hKa : K ≤ a)
    (hcomp : ∀ j : ℕ, j ≤ m →
      (Paqbr87A2.mask87 B (a - j) b = 0
        ↔ Paqbr87A2.mask87 A (j + 1) 0 = 0))
    (hkzero : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      Paqbr87A2.mask87 A j 0 = 0)
    (hk1ne : Paqbr87A2.mask87 A (k + 1) 0 ≠ 0)
    (hAKne : Paqbr87A2.mask87 A K 0 ≠ 0)
    (hAKq : Paqbr87A2.mask87 A K 1 = 0)
    (hAq : Paqbr87A2.mask87 A 0 1 = 0)
    (habs : Paqbr87A1.AbsFreeP A)
    (hweight : ∀ v : ℕ, v ≤ k → ∀ ε : ℕ, ε < p ^ v →
      (Paqbr87C3.pClass87 A v ε).Nonempty → ∀ α : ℕ, α < q →
      ∃ wtot μ cA : ℚ, Paqbr83C1.InLocal83C1 p v wtot
        ∧ wtot = (Paqbr87C3.qCnt87
            (Paqbr87C3.pClass87 A v ε) α : ℚ) / μ
        ∧ μ = cA / q
        ∧ cA = (p : ℚ) ^ v * (Paqbr87C3.pClass87 A v ε).card
        ∧ cA ≠ 0) :
    False := by
  refine Paqbr87C3.false_of_minimal_counterexample87 hp hq
    hpq_lt hb hspec hA hk1 hkK hKa ?_ ?_ ?_ ?_ ?_ ?_ ?_ hweight
  · -- hmaskP_le from (1.4) initial zeros
    intro j hj1 hjk
    exact maskP87_iff_mask87_88.mpr (hkzero j hj1 hjk)
  · -- hmaskP_k1 from (1.4)
    exact fun h => hk1ne (maskP87_iff_mask87_88.mp h)
  · -- hmaskP_K from (1.4)
    exact fun h => hAKne (maskP87_iff_mask87_88.mp h)
  · -- hmaskPQ_K from (1.4)
    exact maskPQ87_iff_mask87_88.mpr hAKq
  · -- hmaskQ from A[q] = 0
    exact maskQ_iff_mask87_88.mpr hAq
  · -- h13 from (1.3) at j-1 ≤ m
    intro j hj1 hjK hBj
    have hjm : j - 1 ≤ m := by omega
    have hja : j - 1 ≤ a := by omega
    have hmaskB : Paqbr87A2.mask87 B (a - (j - 1)) b = 0 :=
      (maskB87_iff_mask87_88 hja).mp hBj
    have hmaskA : Paqbr87A2.mask87 A ((j - 1) + 1) 0 = 0 :=
      (hcomp (j - 1) hjm).mp hmaskB
    rw [Nat.sub_add_cancel hj1] at hmaskA
    exact maskP87_iff_mask87_88.mpr hmaskA
  · -- habsorb from absorption-free at k < a
    exact habsorb_of_absFreeP88 hp.pos (by omega) habs

/-! ## Single-instance elimination via 87A2
`exists_m_k_K87` -/

/-- **Minimal counterexample does not exist, Theorem 10.9
form**: a spectral pair at ordered primes `p < q`,
exponents `≥ 1`, satisfying the unproved Theorem 10.9
items (`B` not exclusively `q`-cycles, `B[q^b] = 0`,
`A[p] = 0`, `A[q] = 0`, absorption-free), the Malikiosis
10.3/10.4 residual for the resulting `m`, and the Lemma
4.4 weight shape at depths `v ≤ a` (87C3 consumes
`v ≤ k`; see header flag), is impossible.  The (1.3)/(1.4)
data come from 87A2 `exists_m_k_K87`; all 87C3 inputs are
then derived in `false_of_mask_data88`. -/
theorem false_of_thm109_data88 (hp : p.Prime) (hq : q.Prime)
    (hpq_lt : p < q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hspec : Paqbr83C3.SpectralPair2 A B) (hA : A.Nonempty)
    (hBq : ¬ Paqbr87A2.qCycleUnion87 B)
    (hBqb : Paqbr87A2.mask87 B 0 b = 0)
    (hAp : Paqbr87A2.mask87 A 1 0 = 0)
    (hAq : Paqbr87A2.mask87 A 0 1 = 0)
    (habs : Paqbr87A1.AbsFreeP A)
    (hres : ∀ m : ℕ, m < a →
      Paqbr87A2.mask87 B (a - m) b ≠ 0 →
      (∀ j : ℕ, m < j → j ≤ a →
        Paqbr87A2.mask87 B (a - j) b = 0) →
      ∃ mqB : ℕ, Paqbr87A2.Malikiosis103_10487 A B m mqB)
    (hweight : ∀ v : ℕ, v ≤ a → ∀ ε : ℕ, ε < p ^ v →
      (Paqbr87C3.pClass87 A v ε).Nonempty → ∀ α : ℕ, α < q →
      ∃ wtot μ cA : ℚ, Paqbr83C1.InLocal83C1 p v wtot
        ∧ wtot = (Paqbr87C3.qCnt87
            (Paqbr87C3.pClass87 A v ε) α : ℚ) / μ
        ∧ μ = cA / q
        ∧ cA = (p : ℚ) ^ v * (Paqbr87C3.pClass87 A v ε).card
        ∧ cA ≠ 0) :
    False := by
  obtain ⟨m, k, K, -, hK, hk1, hkK, hKa, -, hcomp, hkzero,
    hk1ne, -, hAKne, hAKq⟩ :=
    Paqbr87A2.exists_m_k_K87 hp hq (ne_of_lt hpq_lt) ha hb
      hBq hBqb hAp hres
  exact false_of_mask_data88 hp hq hpq_lt hb hspec hA hK hk1
    hkK hKa hcomp hkzero hk1ne hAKne hAKq hAq habs
    (fun v hv => hweight v (by omega))

/-! ## Named source-level residuals, quantified over
maximal counterexamples (87A1 output shape)

Each hypothesis below is stated literally (no new `Prop`
definition packaging the goal); the antecedent is exactly
the maximal-counterexample package of 87A1
`exists_maximal_counterexample87A1`: spectral, nonempty,
nontiling, maximum cardinality among nontiling spectral
sets at the modulus, and both-shores tiling at every
smaller exponent sum `≥ 1`. -/

variable
  (hThm109_88 : ∀ p q a b : ℕ, p.Prime → q.Prime → p < q →
    1 ≤ a → 1 ≤ b → ∀ [NeZero (p ^ a)] [NeZero (q ^ b)],
    ∀ A B : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
      Paqbr83C3.SpectralPair2 A B → A.Nonempty →
      (¬ ∃ D, Paqbr82D2.TilesWith A D) →
      (∀ X : Finset (ZMod (p ^ a) × ZMod (q ^ b)), X.Nonempty →
        (∃ Y, Paqbr83C3.SpectralPair2 X Y) →
        (¬ ∃ D, Paqbr82D2.TilesWith X D) → X.card ≤ A.card) →
      (∀ a' b' : ℕ, 1 ≤ a' → 1 ≤ b' → a' + b' < a + b →
        ∀ _ : NeZero (p ^ a'), ∀ _ : NeZero (q ^ b'),
        ∀ X Y : Finset (ZMod (p ^ a') × ZMod (q ^ b')),
          Paqbr83C3.SpectralPair2 X Y → X.Nonempty →
          (∃ D, Paqbr82D2.TilesWith X D)
            ∧ ∃ D, Paqbr82D2.TilesWith Y D) →
      ¬ Paqbr87A2.qCycleUnion87 B
        ∧ Paqbr87A2.mask87 B 0 b = 0
        ∧ Paqbr87A2.mask87 A 1 0 = 0
        ∧ Paqbr87A2.mask87 A 0 1 = 0
        ∧ Paqbr87A1.AbsFreeP A)
  (hMalikiosis88 : ∀ p q a b : ℕ, p.Prime → q.Prime → p < q →
    1 ≤ a → 1 ≤ b → ∀ [NeZero (p ^ a)] [NeZero (q ^ b)],
    ∀ A B : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
      Paqbr83C3.SpectralPair2 A B → A.Nonempty →
      (¬ ∃ D, Paqbr82D2.TilesWith A D) →
      (∀ X : Finset (ZMod (p ^ a) × ZMod (q ^ b)), X.Nonempty →
        (∃ Y, Paqbr83C3.SpectralPair2 X Y) →
        (¬ ∃ D, Paqbr82D2.TilesWith X D) → X.card ≤ A.card) →
      (∀ a' b' : ℕ, 1 ≤ a' → 1 ≤ b' → a' + b' < a + b →
        ∀ _ : NeZero (p ^ a'), ∀ _ : NeZero (q ^ b'),
        ∀ X Y : Finset (ZMod (p ^ a') × ZMod (q ^ b')),
          Paqbr83C3.SpectralPair2 X Y → X.Nonempty →
          (∃ D, Paqbr82D2.TilesWith X D)
            ∧ ∃ D, Paqbr82D2.TilesWith Y D) →
      ∀ m : ℕ, m < a →
        Paqbr87A2.mask87 B (a - m) b ≠ 0 →
        (∀ j : ℕ, m < j → j ≤ a →
          Paqbr87A2.mask87 B (a - j) b = 0) →
        ∃ mqB : ℕ, Paqbr87A2.Malikiosis103_10487 A B m mqB)
  (hWeight88 : ∀ p q a b : ℕ, p.Prime → q.Prime → p < q →
    1 ≤ a → 1 ≤ b → ∀ [NeZero (p ^ a)] [NeZero (q ^ b)],
    ∀ A B : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
      Paqbr83C3.SpectralPair2 A B → A.Nonempty →
      (¬ ∃ D, Paqbr82D2.TilesWith A D) →
      (∀ X : Finset (ZMod (p ^ a) × ZMod (q ^ b)), X.Nonempty →
        (∃ Y, Paqbr83C3.SpectralPair2 X Y) →
        (¬ ∃ D, Paqbr82D2.TilesWith X D) → X.card ≤ A.card) →
      (∀ a' b' : ℕ, 1 ≤ a' → 1 ≤ b' → a' + b' < a + b →
        ∀ _ : NeZero (p ^ a'), ∀ _ : NeZero (q ^ b'),
        ∀ X Y : Finset (ZMod (p ^ a') × ZMod (q ^ b')),
          Paqbr83C3.SpectralPair2 X Y → X.Nonempty →
          (∃ D, Paqbr82D2.TilesWith X D)
            ∧ ∃ D, Paqbr82D2.TilesWith Y D) →
      ∀ v : ℕ, v ≤ a → ∀ ε : ℕ, ε < p ^ v →
        (Paqbr87C3.pClass87 A v ε).Nonempty → ∀ α : ℕ, α < q →
        ∃ wtot μ cA : ℚ, Paqbr83C1.InLocal83C1 p v wtot
          ∧ wtot = (Paqbr87C3.qCnt87
              (Paqbr87C3.pClass87 A v ε) α : ℚ) / μ
          ∧ μ = cA / q
          ∧ cA = (p : ℚ) ^ v * (Paqbr87C3.pClass87 A v ε).card
          ∧ cA ≠ 0)

include hThm109_88 hMalikiosis88 hWeight88 in
/-- Ordered case of conditional `hTwoPrimary'`: if a shore
does not tile, 87A1 produces a maximal counterexample
(swapping shores if `B` is the nontiling one), the three
named residuals supply its Theorem 10.9 / 10.3–10.4 /
Lemma 4.4 data, and `false_of_thm109_data88` eliminates
it. -/
theorem tiles_both_ordered_conditional88
    (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (ha : 0 < a) (hb : 0 < b) [NeZero (p ^ a)] [NeZero (q ^ b)]
    (A B : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (hA : A.Nonempty) (hspec : Paqbr83C3.SpectralPair2 A B) :
    (∃ D, Paqbr82D2.TilesWith A D)
      ∧ ∃ D, Paqbr82D2.TilesWith B D := by
  by_cases htileA : ∃ D, Paqbr82D2.TilesWith A D
  · by_cases htileB : ∃ D, Paqbr82D2.TilesWith B D
    · exact ⟨htileA, htileB⟩
    · exfalso
      have hB : B.Nonempty := by
        rw [← Finset.card_pos, ← hspec.1, Finset.card_pos]
        exact hA
      obtain ⟨a', b', ha', hb', i1, i2, A', B', hspec', hA', -,
        hnotile', -, -, -, hmax', hmin'⟩ :=
        Paqbr87A1.exists_maximal_counterexample87A1 hp hq hpq
          ⟨a, b, ha, hb, ⟨pow_ne_zero a hp.ne_zero⟩,
            ⟨pow_ne_zero b hq.ne_zero⟩, B, A, hspec.symm, hB,
            htileB⟩
      haveI := i1
      haveI := i2
      obtain ⟨hBq, hBqb, hAp, hAq, habs⟩ :=
        hThm109_88 p q a' b' hp hq hpq ha' hb' A' B' hspec' hA'
          hnotile' hmax' hmin'
      exact false_of_thm109_data88 hp hq hpq ha' hb' hspec' hA'
        hBq hBqb hAp hAq habs
        (hMalikiosis88 p q a' b' hp hq hpq ha' hb' A' B' hspec'
          hA' hnotile' hmax' hmin')
        (hWeight88 p q a' b' hp hq hpq ha' hb' A' B' hspec'
          hA' hnotile' hmax' hmin')
  · exfalso
    obtain ⟨a', b', ha', hb', i1, i2, A', B', hspec', hA', -,
      hnotile', -, -, -, hmax', hmin'⟩ :=
      Paqbr87A1.exists_maximal_counterexample87A1 hp hq hpq
        ⟨a, b, ha, hb, ⟨pow_ne_zero a hp.ne_zero⟩,
          ⟨pow_ne_zero b hq.ne_zero⟩, A, B, hspec, hA, htileA⟩
    haveI := i1
    haveI := i2
    obtain ⟨hBq, hBqb, hAp, hAq, habs⟩ :=
      hThm109_88 p q a' b' hp hq hpq ha' hb' A' B' hspec' hA'
        hnotile' hmax' hmin'
    exact false_of_thm109_data88 hp hq hpq ha' hb' hspec' hA'
      hBq hBqb hAp hAq habs
      (hMalikiosis88 p q a' b' hp hq hpq ha' hb' A' B' hspec'
        hA' hnotile' hmax' hmin')
      (hWeight88 p q a' b' hp hq hpq ha' hb' A' B' hspec'
        hA' hnotile' hmax' hmin')

include hThm109_88 hMalikiosis88 hWeight88 in
/-- **Conditional `hTwoPrimary'`** (signature verbatim the
87A3 endpoint shape: nonempty, distinct primes including
`2`, arbitrary positive exponents, both shores tile),
modulo exactly `hThm109_88` (Theorem 10.9 items),
`hMalikiosis88` (Lemma 10.3 / Prop. 10.4本体) and
`hWeight88` (Lemma 4.4 weight).  Unordered case is 87A3
axis swap.  **Not** unconditional. -/
theorem hTwoPrimary'_conditional88
    (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 0 < a) (hb : 0 < b) [NeZero (p ^ a)] [NeZero (q ^ b)]
    (A B : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (hA : A.Nonempty) (hspec : Paqbr83C3.SpectralPair2 A B) :
    (∃ D, Paqbr82D2.TilesWith A D)
      ∧ ∃ D, Paqbr82D2.TilesWith B D :=
  Paqbr87A3.hTwoPrimary'_of_ordered87A3
    (fun p q a b hp hq hpq ha hb _ _ A B hA hspec =>
      tiles_both_ordered_conditional88 hThm109_88
        hMalikiosis88 hWeight88 p q a b hp hq hpq ha hb A B
        hA hspec)
    p q a b hp hq hpq ha hb A B hA hspec

include hThm109_88 hMalikiosis88 hWeight88 in
/-- **Conditional literal cyclic PAQBR iff** (ordered
primes `p < q < r`, `p = 2` allowed): 86E1
`paqbr_cyclic_iff_ordered86E1` fed with the conditional
`hTwoPrimary'` above; sole remaining inputs are the three
named residuals.  **Not** unconditional. -/
theorem paqbr_cyclic_iff_conditional88 {p q r a b : ℕ}
    [NeZero (p ^ a)] [NeZero (q ^ b)] [NeZero r]
    [NeZero (p ^ a * q ^ b * r)]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq_lt : p < q) (hqr_lt : q < r) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∀ X : Finset (ZMod (p ^ a * q ^ b * r)), X.Nonempty →
      ((∃ Y, Y.Nonempty ∧ Paqbr83C3.CyclicSpectralPair X Y) ↔
        ∃ D, Paqbr82D2.TilesWith X D) :=
  Paqbr86E1.paqbr_cyclic_iff_ordered86E1 hp hq hr hpq_lt
    hqr_lt ha hb
    (fun A B hA hspec =>
      hTwoPrimary'_conditional88 hThm109_88 hMalikiosis88
        hWeight88 p q a b hp hq (ne_of_lt hpq_lt) ha hb A B
        hA hspec)

/-! ## Regression (`p = 2` genuinely called) -/

include hThm109_88 hMalikiosis88 hWeight88 in
/-- Regression at `p = 2`: (1) `habsorb_of_absFreeP88`
genuinely called on `A = {(0,0), (1,0)}` in
`ZMod (2^1) × ZMod (3^1)` at `k = 0` (absorption-free
checked directly); (2) mask translation at `p = 2`;
(3) conditional literal PAQBR iff at `(2, 3, 5)`, arbitrary
positive exponents, from exactly the three named
residuals. -/
theorem regression88 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (∃ ε : ℕ, ε < 2 ^ 0 ∧ ∃ i : ℕ, i < 2 ∧ ∃ i' : ℕ,
      i' < 2 ∧ i ≠ i'
        ∧ (Paqbr87C3.pClass87
            ({(0, 0), (1, 0)} :
              Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1)))
            (0 + 1) (ε + i * 2 ^ 0)).Nonempty
        ∧ (Paqbr87C3.pClass87
            ({(0, 0), (1, 0)} :
              Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1)))
            (0 + 1) (ε + i' * 2 ^ 0)).Nonempty)
    ∧ (Paqbr87C3.maskP87
        ({(0, 0), (1, 0)} :
          Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))) 1
        ↔ Paqbr87A2.mask87
          ({(0, 0), (1, 0)} :
            Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))) 1 0 = 0)
    ∧ ∀ X : Finset (ZMod (2 ^ a * 3 ^ b * 5)), X.Nonempty →
        ((∃ Y, Y.Nonempty ∧ Paqbr83C3.CyclicSpectralPair X Y)
          ↔ ∃ D, Paqbr82D2.TilesWith X D) := by
  have habs : Paqbr87A1.AbsFreeP
      ({(0, 0), (1, 0)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))) := by
    intro j hj
    interval_cases j
    exact ⟨(0, 0), by decide, (1, 0), by decide, by decide,
      by decide⟩
  haveI : NeZero (2 ^ a) := ⟨pow_ne_zero a (by norm_num)⟩
  haveI : NeZero (3 ^ b) := ⟨pow_ne_zero b (by norm_num)⟩
  haveI : NeZero (5 : ℕ) := ⟨by norm_num⟩
  haveI : NeZero (2 ^ a * 3 ^ b * 5) :=
    ⟨by positivity⟩
  exact ⟨habsorb_of_absFreeP88 (by norm_num) (by norm_num) habs,
    maskP87_iff_mask87_88,
    paqbr_cyclic_iff_conditional88 hThm109_88 hMalikiosis88
      hWeight88 (p := 2) (q := 3) (r := 5) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ha hb⟩

#check @maskP87_iff_mask87_88
#check @maskB87_iff_mask87_88
#check @maskPQ87_iff_mask87_88
#check @maskQ_iff_mask87_88
#check @mod_pow_succ88
#check @habsorb_of_absFreeP88
#check @false_of_mask_data88
#check @false_of_thm109_data88
#check @tiles_both_ordered_conditional88
#check @hTwoPrimary'_conditional88
#check @paqbr_cyclic_iff_conditional88
#check @regression88

#print axioms maskP87_iff_mask87_88
#print axioms maskB87_iff_mask87_88
#print axioms maskPQ87_iff_mask87_88
#print axioms maskQ_iff_mask87_88
#print axioms mod_pow_succ88
#print axioms habsorb_of_absFreeP88
#print axioms false_of_mask_data88
#print axioms false_of_thm109_data88
#print axioms tiles_both_ordered_conditional88
#print axioms hTwoPrimary'_conditional88
#print axioms paqbr_cyclic_iff_conditional88
#print axioms regression88

end Paqbr88C3
