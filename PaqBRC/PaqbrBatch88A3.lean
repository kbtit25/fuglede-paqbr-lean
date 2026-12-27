module

public import Mathlib
public import PaqBRC.PaqbrBatch87A1
public import PaqBRC.PaqbrBatch87A2
public import PaqBRC.PaqbrBatch87A3

@[expose] public section

/-!
# Batch88 A3: Malikiosis Theorem 10.9 prerequisites actually
# derived, Lemma 10.3/Proposition 10.4 assembly skeleton, and
# strict shrinking of the `Malikiosis103_10487` residual

Dispatch: batch88 §1 (Malikiosis essential actual bridge),
line A3.  Sources: Malikiosis, *On the structure of spectral
and tiling subsets of cyclic groups*, Forum Math. Sigma 10
(2022), e23, arXiv:2005.05800 (numbering: Lemma 5.4/5.6,
Proposition 8.2/8.4, Corollary 8.3, Lemma 9.2/9.6,
Lemma 10.2/10.3, Proposition 10.4, Corollary 10.7/10.8,
Theorem 10.9); Song–Wang, arXiv:2611.38476v1, §1.2
(equations (1.3)/(1.4)).  Coordinates and notation are those
of 87A1/87A2: CRT `ZMod (p^a) × ZMod (q^b)`, `a, b ≥ 1`,
`mask87 X s t = X[p^s q^t]`, `Primitive2`, `AbsFreeP/Q`,
`pCycleUnion87`, `qCycleUnion87`.  The endpoint
`hTwoPrimary'` is NOT proved here; PAQBR is not
unconditional.  No residual is introduced as a `Prop`
definition packaging the goal: every remaining input below
is a literal hypothesis of a named theorem, identified with
the exact Malikiosis lemma it comes from.

## What is proved here (unconditional)

* **Lemma 5.4 trichotomy in coordinates**
  (`primitive_or_inPCoset_or_inQCoset88A3`): every
  `X ⊆ ZMod (p^a) × ZMod (q^b)` is primitive
  (87A1 `Primitive2`, Malikiosis Definition 5.3 via
  Lemma 5.4), or contained in a coset of the index-`p`
  subgroup (all first coordinates congruent mod `p`), or
  contained in a coset of the index-`q` subgroup.  This is
  the coordinate content of "not contained in a coset of a
  proper subgroup" for the two maximal subgroups.
* **Coset ⇒ pure mask nonzero**: a nonempty set in a
  `p`-coset has `mask87 X 1 0 ≠ 0` (`X[p] ≠ 0`), and
  symmetrically for `q`.  Hence the two pure zeros
  `X[p] = X[q] = 0` force primitivity
  (`primitive_of_pure_zeros88A3`) — the route by which
  Theorem 10.9(3) (10.8) implies 10.9(1), without assuming
  Proposition 8.2's subgroup induction.
* **Corollary 8.3 conditional form**: primitivity of one
  shore forces the `N`-zero of the other
  (`mask_ab_eq_zero_of_primitive88A3`, both shores), via
  87A1 difference zeros and the mask dictionary.
* **Theorem 10.9 partial package from the four pure zeros**
  (`theorem10_9_partial88A3`): from `A[p] = A[q] = B[p] =
  B[q] = 0` (the pure part of (10.8)) and a spectral pair,
  both shores are primitive, `A[N] = B[N] = 0`,
  `p ∣ |A|, q ∣ |A|, p ∣ |B|, q ∣ |B|` (equidistribution
  mod `p` and mod `q`, 84C1).  The maximal-counterexample
  package `theorem10_9_of_maximal88A3` adds mate
  maximality, not-exclusively-cycle conclusions, and
  absorption-free witnesses at level `0` on both axes for
  both shores (Theorem 10.9(4) at the bottom level).
  Which of the
  four pure zeros are themselves derivable, and from what,
  is tracked in the residual list: they are **not** proved
  here from maximality.
* **Lemma 10.2, both axes** (`pCycleUnion87_of_mask87_eq_zero88A3`
  plus 87A2's `q`-version): vanishing at every full-level
  mask `X[p^a q^t]`, `t ≤ b`, iff `X` is a union of
  `p`-cycles; symmetrically for `q`.  Consequently
  `¬ qCycleUnion87 X` iff some `mask87 X s b ≠ 0`, `s ≤ a`
  (Malikiosis `m_p(X) ≥ 0`, the input Song–Wang's `m`
  needs), and a cycle union has cardinality divisible by
  the cycle prime.
* **Absorption witness from a pure zero** (the
  equidistribution half of Lemma 9.2 / second part of
  Lemma 9.3): `mask87 X (k+1) 0 = 0` with `X` nonempty
  gives two points in one `p^k`-class in different
  `p^(k+1)`-children; hence pure zeros at every level
  `1 ≤ s ≤ a` (resp. `1 ≤ t ≤ b`) give `AbsFreeP X`
  (resp. `AbsFreeQ X`), i.e. absorption-freeness
  (Definition 9.5) from the full pure root pattern.
  Contrapositively, a level with no witness and `X`
  nonempty has nonzero pure mask (Lemma 9.3's
  `B(ζ_{p^(k+1)}) ≠ 0` under total absorption).
* **Lemma 10.3 reverse-direction class step**
  (`qContained_of_not_absorbed88A3`): in a spectral pair
  `(A, B)`, if `A[N/p^k] ≠ 0` (`mask87 A (a-k) b ≠ 0`)
  then every `p^k`-class of `B` that is not absorbed mod
  `p^(k+1)` is contained in a single residue class mod
  `q`.  This is the elementary difference argument in the
  proof of Lemma 10.3 (the `(10.6)` containment), proved
  here directly in coordinates; it is also the
  Proposition 5.5 input to Lemma 9.2.
* **Lemma 10.3 counting arithmetic**
  (`counting_contradiction88A3`): the `1/q = s/p^t`
  impossibility at the end of Lemma 10.3's proof, in exact
  integer form: a subfamily of pieces with
  `p^(e i) * c i = n > 0` cannot sum to `n / q`.
* **Strict shrinking of `Malikiosis103_10487`**
  (`malikiosis103_104_of_inputs88A3`,
  `exists_m_k_K_of_inputs88A3`): the 87A2 residual is
  derived from strictly smaller literal inputs, each
  identified with its source lemma (see the residual list
  at the end of the file): Lam–Leung (Theorem 5.2 via
  Proposition 5.5) pure-difference existence for the
  forward direction of (10.4); the partition data of
  Lemma 10.3's reverse-direction counting (the class step
  and the arithmetic above are proved; constructing the
  partition from absorption/equidistribution is the
  remaining input); Lemma 5.6 mixed-difference existence
  for Proposition 10.4's `A[p^(m+1) q] = A[p q^(mqB+1)] =
  0`; and pure unit differences in `A` (Corollary 8.3 /
  Proposition 8.4 cycle content) for `B[q^b] = B[p^a] = 0`.
  Feeding this into 87A2's `exists_m_k_K87` gives the full
  Song–Wang (1.3)/(1.4) package from those inputs plus
  `m_p(B) ≥ 0` (some `mask87 B s b ≠ 0`) and a pure
  order-`p` difference in `B` (for `A[p] = 0`).

## Residuals (exact, NOT assumed; see end of file)

R1 mate `B` nontiling/maximal (Corollary 10.7 via
Lemma 10.5 (wT1)); R2 the four pure zeros `A[p], A[q],
B[p], B[q]` at the maximal counterexample (Proposition 8.4
cycle containment in both shores + Corollary 10.8);
R3 absorption-freeness at all levels (Lemma 9.6 extension
+ maximality; here only pure-zero ⇒ witness);
R4 `B` not exclusively `p`- or `q`-cycles (Corollary 10.8;
here reduced to `m_p(B) ≥ 0` / `m_q(B) ≥ 0` mask
nonvanishing via Lemma 10.2); R5 Lam–Leung pure-difference
existence (forward (10.4)); R6 Lemma 10.3 reverse
partition construction; R7 Lemma 5.6 mixed differences
(Proposition 10.4); R8 pure unit differences in `A`
(`B[p^a] = B[q^b] = 0`).
-/

namespace Paqbr88A3

open Finset

/-! ## Mask dictionary for the (10.8) frequencies -/

/-- `mask87 X 1 0` is `X[p]`: Fourier value at
`(p^(a-1), 0)`. -/
theorem mask87_one_zero88A3 {p q a b : ℕ} [NeZero (p ^ a)]
    [NeZero (q ^ b)] (X : Finset (ZMod (p ^ a) × ZMod (q ^ b))) :
    Paqbr87A2.mask87 X 1 0
      = Paqbr83C3.fourier2 X
          (((p ^ (a - 1) : ℕ) : ZMod (p ^ a)), 0) := by
  simp [Paqbr87A2.mask87, Paqbr87A2.freq87]

/-- `mask87 X 0 1` is `X[q]`. -/
theorem mask87_zero_one88A3 {p q a b : ℕ} [NeZero (p ^ a)]
    [NeZero (q ^ b)] (X : Finset (ZMod (p ^ a) × ZMod (q ^ b))) :
    Paqbr87A2.mask87 X 0 1
      = Paqbr83C3.fourier2 X
          (0, ((q ^ (b - 1) : ℕ) : ZMod (q ^ b))) := by
  simp [Paqbr87A2.mask87, Paqbr87A2.freq87]

/-- `mask87 X a b` is `X[N]`: Fourier value at `(1, 1)`. -/
theorem mask87_ab88A3 {p q a b : ℕ} [NeZero (p ^ a)]
    [NeZero (q ^ b)] (X : Finset (ZMod (p ^ a) × ZMod (q ^ b))) :
    Paqbr87A2.mask87 X a b = Paqbr83C3.fourier2 X (1, 1) := by
  simp [Paqbr87A2.mask87, Paqbr87A2.freq87]

/-- `mask87 X 0 b` is `X[q^b]`: Fourier value at `(0, 1)`. -/
theorem mask87_zero_b88A3 {p q a b : ℕ} [NeZero (p ^ a)]
    [NeZero (q ^ b)] (X : Finset (ZMod (p ^ a) × ZMod (q ^ b))) :
    Paqbr87A2.mask87 X 0 b = Paqbr83C3.fourier2 X (0, 1) := by
  simp [Paqbr87A2.mask87, Paqbr87A2.freq87]

/-- `mask87 X a 0` is `X[p^a]`: Fourier value at `(1, 0)`. -/
theorem mask87_a_zero88A3 {p q a b : ℕ} [NeZero (p ^ a)]
    [NeZero (q ^ b)] (X : Finset (ZMod (p ^ a) × ZMod (q ^ b))) :
    Paqbr87A2.mask87 X a 0 = Paqbr83C3.fourier2 X (1, 0) := by
  simp [Paqbr87A2.mask87, Paqbr87A2.freq87]

/-! ## Units and residues mod the prime -/

/-- A unit of `ZMod (p^a)` (`p` prime, `a ≥ 1`) is exactly an
element whose value is not divisible by `p`. -/
theorem isUnit_iff_not_dvd_val88A3 {p a : ℕ} (hp : p.Prime)
    (ha : 1 ≤ a) (z : ZMod (p ^ a)) :
    IsUnit z ↔ ¬ p ∣ z.val := by
  haveI : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val z]
  rw [ZMod.isUnit_iff_coprime,
    (Nat.coprime_pow_right_iff ha) z.val p,
    Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]

/-- `p ∣ (x - y).val` iff `x ≡ y (mod p)` on values, in
`ZMod (p^a)`, `a ≥ 1`. -/
theorem dvd_val_sub_iff88A3 {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (x y : ZMod (p ^ a)) :
    p ∣ (x - y).val ↔ x.val % p = y.val % p := by
  haveI : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  have hcast : (((x - y).val + y.val : ℕ) : ZMod (p ^ a))
      = ((x.val : ℕ) : ZMod (p ^ a)) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      sub_add_cancel]
  have hmod : (x - y).val + y.val ≡ x.val [MOD p] :=
    Nat.ModEq.of_dvd (dvd_pow_self p (by omega : a ≠ 0))
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp hcast)
  constructor
  · intro hdvd
    have h1 : (x - y).val + y.val ≡ 0 + y.val [MOD p] :=
      Nat.ModEq.add_right _ ((Nat.modEq_zero_iff_dvd).mpr hdvd)
    rw [zero_add] at h1
    exact hmod.symm.trans h1
  · intro hres
    have h1 : (x - y).val + y.val ≡ 0 + y.val [MOD p] := by
      rw [zero_add]
      exact hmod.trans hres
    have h1' : y.val + (x - y).val ≡ y.val + 0 [MOD p] := by
      rwa [add_comm ((x - y).val) y.val, add_comm (0 : ℕ) y.val]
        at h1
    have h2 : (x - y).val ≡ 0 [MOD p] :=
      Nat.ModEq.add_left_cancel' y.val h1'
    exact (Nat.modEq_zero_iff_dvd).mp h2

/-- `x - y` is a unit of `ZMod (p^a)` iff `x ≢ y (mod p)` on
values. -/
theorem isUnit_sub_iff88A3 {p a : ℕ} (hp : p.Prime)
    (ha : 1 ≤ a) (x y : ZMod (p ^ a)) :
    IsUnit (x - y) ↔ x.val % p ≠ y.val % p := by
  rw [isUnit_iff_not_dvd_val88A3 hp ha, dvd_val_sub_iff88A3 hp ha]

/-! ## Lemma 5.4 trichotomy: primitive or in a maximal coset -/

/-- `X` is contained in a coset of the index-`p` subgroup:
all first coordinates are congruent mod `p`. -/
def InPCoset88A3 {p q a b : ℕ}
    (X : Finset (ZMod (p ^ a) × ZMod (q ^ b))) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x.1.val % p = y.1.val % p

/-- `X` is contained in a coset of the index-`q` subgroup:
all second coordinates are congruent mod `q`. -/
def InQCoset88A3 {p q a b : ℕ}
    (X : Finset (ZMod (p ^ a) × ZMod (q ^ b))) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x.2.val % q = y.2.val % q

/-- **Lemma 5.4 trichotomy (coordinate form):** every
`X ⊆ ZMod (p^a) × ZMod (q^b)` (`p, q` prime, `a, b ≥ 1`)
is primitive, or contained in a `p`-coset, or contained in
a `q`-coset.  The maximal subgroups of the cyclic group
`Z_{p^a q^b}` are exactly the index-`p` and index-`q`
subgroups, so this is Malikiosis's "primitive = not
contained in a coset of a proper subgroup"
(Definition 5.3) in the difference form of Lemma 5.4
(87A1 `Primitive2`). -/
theorem primitive_or_inPCoset_or_inQCoset88A3 {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (X : Finset (ZMod (p ^ a) × ZMod (q ^ b))) :
    Paqbr87A1.Primitive2 X ∨ InPCoset88A3 X
      ∨ InQCoset88A3 X := by
  classical
  by_cases hP : InPCoset88A3 X
  · exact Or.inr (Or.inl hP)
  by_cases hQ : InQCoset88A3 X
  · exact Or.inr (Or.inr hQ)
  left
  -- A base point exists since `X` is not vacuously in a coset.
  obtain ⟨x0, hx0⟩ : X.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hP
    intro x hx
    rw [hempty] at hx
    simp at hx
  obtain ⟨x1, hx1, hx1p⟩ :
      ∃ x ∈ X, x.1.val % p ≠ x0.1.val % p := by
    by_contra hcon
    push Not at hcon
    apply hP
    intro x hx y hy
    rw [hcon x hx, hcon y hy]
  obtain ⟨x2, hx2, hx2q⟩ :
      ∃ x ∈ X, x.2.val % q ≠ x0.2.val % q := by
    by_contra hcon
    push Not at hcon
    apply hQ
    intro x hx y hy
    rw [hcon x hx, hcon y hy]
  by_cases h1q : x1.2.val % q ≠ x0.2.val % q
  · exact ⟨x1, hx1, x0, hx0,
      (isUnit_sub_iff88A3 hp ha x1.1 x0.1).mpr hx1p,
      (isUnit_sub_iff88A3 hq hb x1.2 x0.2).mpr h1q⟩
  by_cases h2p : x2.1.val % p ≠ x0.1.val % p
  · exact ⟨x2, hx2, x0, hx0,
      (isUnit_sub_iff88A3 hp ha x2.1 x0.1).mpr h2p,
      (isUnit_sub_iff88A3 hq hb x2.2 x0.2).mpr hx2q⟩
  push Not at h1q h2p
  refine ⟨x1, hx1, x2, hx2,
    (isUnit_sub_iff88A3 hp ha x1.1 x2.1).mpr ?_,
    (isUnit_sub_iff88A3 hq hb x1.2 x2.2).mpr ?_⟩
  · rw [h2p]
    exact hx1p
  · rw [h1q]
    exact fun h => hx2q h.symm

/-- A set in a `p`-coset is not primitive. -/
theorem not_primitive_of_inPCoset88A3 {p q a b : ℕ}
    (hp : p.Prime) (ha : 1 ≤ a)
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hX : InPCoset88A3 X) : ¬ Paqbr87A1.Primitive2 X := by
  rintro ⟨x, hx, y, hy, hu, -⟩
  exact (isUnit_sub_iff88A3 hp ha x.1 y.1).mp hu (hX x hx y hy)

/-- A set in a `q`-coset is not primitive. -/
theorem not_primitive_of_inQCoset88A3 {p q a b : ℕ}
    (hq : q.Prime) (hb : 1 ≤ b)
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hX : InQCoset88A3 X) : ¬ Paqbr87A1.Primitive2 X := by
  rintro ⟨x, hx, y, hy, -, hu⟩
  exact (isUnit_sub_iff88A3 hq hb x.2 y.2).mp hu (hX x hx y hy)

/-! ## Coset ⇒ pure mask nonzero; pure zeros ⇒ primitive -/

/-- **A nonempty set in a `p`-coset has `X[p] ≠ 0`**: all
terms of the mask sum at `(p^(a-1), 0)` are equal, since the
phase depends only on the first coordinate mod `p`. -/
theorem mask87_one_zero_ne_zero_of_inPCoset88A3 {p q a b : ℕ}
    (hp : p.Prime) (ha : 1 ≤ a) [NeZero (p ^ a)] [NeZero (q ^ b)]
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hXne : X.Nonempty) (hX : InPCoset88A3 X) :
    Paqbr87A2.mask87 X 1 0 ≠ 0 := by
  obtain ⟨x0, hx0⟩ := hXne
  rw [mask87_one_zero88A3]
  have hterm : ∀ x ∈ X,
      Paqbr83C3.char2 x (((p ^ (a - 1) : ℕ) : ZMod (p ^ a)), 0)
        = Paqbr83C3.char2 x0
            (((p ^ (a - 1) : ℕ) : ZMod (p ^ a)), 0) := by
    intro x hx
    unfold Paqbr83C3.char2
    simp only [mul_zero, AddChar.map_zero_eq_one, mul_one]
    congr 1
    -- `(x.1 - x0.1) * p^(a-1) = 0` since `p ∣ (x.1 - x0.1).val`.
    have hdvd : p ∣ (x.1 - x0.1).val :=
      (dvd_val_sub_iff88A3 hp ha x.1 x0.1).mpr (hX x hx x0 hx0)
    obtain ⟨k, hk⟩ := hdvd
    have hdiff : x.1 - x0.1 = ((p * k : ℕ) : ZMod (p ^ a)) := by
      rw [← hk]
      exact (ZMod.natCast_zmod_val _).symm
    have hzero : (x.1 - x0.1)
        * ((p ^ (a - 1) : ℕ) : ZMod (p ^ a)) = 0 := by
      rw [hdiff, ← Nat.cast_mul]
      have hpa : p * k * p ^ (a - 1) = k * p ^ a := by
        rw [mul_comm p k, mul_assoc, ← pow_succ',
          Nat.sub_add_cancel ha]
      rw [hpa, Nat.cast_mul, ZMod.natCast_self, mul_zero]
    have := congrArg (· + x0.1 * ((p ^ (a - 1) : ℕ) : ZMod (p ^ a)))
      hzero
    simpa [sub_mul] using this
  unfold Paqbr83C3.fourier2
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  apply mul_ne_zero
  · exact_mod_cast (Finset.card_pos.mpr ⟨x0, hx0⟩).ne'
  · unfold Paqbr83C3.char2
    simp only [mul_zero, AddChar.map_zero_eq_one, mul_one]
    exact Paqbr87A2.stdAddChar_ne_zero87 _

/-- **A nonempty set in a `q`-coset has `X[q] ≠ 0`.** -/
theorem mask87_zero_one_ne_zero_of_inQCoset88A3 {p q a b : ℕ}
    (hq : q.Prime) (hb : 1 ≤ b) [NeZero (p ^ a)] [NeZero (q ^ b)]
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hXne : X.Nonempty) (hX : InQCoset88A3 X) :
    Paqbr87A2.mask87 X 0 1 ≠ 0 := by
  obtain ⟨x0, hx0⟩ := hXne
  rw [mask87_zero_one88A3]
  have hterm : ∀ x ∈ X,
      Paqbr83C3.char2 x (0, ((q ^ (b - 1) : ℕ) : ZMod (q ^ b)))
        = Paqbr83C3.char2 x0
            (0, ((q ^ (b - 1) : ℕ) : ZMod (q ^ b))) := by
    intro x hx
    unfold Paqbr83C3.char2
    simp only [mul_zero, AddChar.map_zero_eq_one, one_mul]
    congr 1
    have hdvd : q ∣ (x.2 - x0.2).val :=
      (dvd_val_sub_iff88A3 hq hb x.2 x0.2).mpr (hX x hx x0 hx0)
    obtain ⟨k, hk⟩ := hdvd
    have hdiff : x.2 - x0.2 = ((q * k : ℕ) : ZMod (q ^ b)) := by
      rw [← hk]
      exact (ZMod.natCast_zmod_val _).symm
    have hzero : (x.2 - x0.2)
        * ((q ^ (b - 1) : ℕ) : ZMod (q ^ b)) = 0 := by
      rw [hdiff, ← Nat.cast_mul]
      have hqb : q * k * q ^ (b - 1) = k * q ^ b := by
        rw [mul_comm q k, mul_assoc, ← pow_succ',
          Nat.sub_add_cancel hb]
      rw [hqb, Nat.cast_mul, ZMod.natCast_self, mul_zero]
    have := congrArg (· + x0.2 * ((q ^ (b - 1) : ℕ) : ZMod (q ^ b)))
      hzero
    simpa [sub_mul] using this
  unfold Paqbr83C3.fourier2
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  apply mul_ne_zero
  · exact_mod_cast (Finset.card_pos.mpr ⟨x0, hx0⟩).ne'
  · unfold Paqbr83C3.char2
    simp only [mul_zero, AddChar.map_zero_eq_one, one_mul]
    exact Paqbr87A2.stdAddChar_ne_zero87 _

/-- **Pure zeros force primitivity** (Theorem 10.9(3) ⇒
10.9(1) for one shore): if `X[p] = X[q] = 0` then `X` is
primitive.  No maximality or subgroup induction is used;
the inputs are exactly the two pure zeros. -/
theorem primitive_of_pure_zeros88A3 {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hXne : X.Nonempty)
    (hp0 : Paqbr87A2.mask87 X 1 0 = 0)
    (hq0 : Paqbr87A2.mask87 X 0 1 = 0) :
    Paqbr87A1.Primitive2 X := by
  rcases primitive_or_inPCoset_or_inQCoset88A3 hp hq ha hb X with
    h | h | h
  · exact h
  · exact absurd hp0
      (mask87_one_zero_ne_zero_of_inPCoset88A3 hp ha hXne h)
  · exact absurd hq0
      (mask87_zero_one_ne_zero_of_inQCoset88A3 hq hb hXne h)

/-- Contrapositive form: a non-primitive nonempty set has
`X[p] ≠ 0` or `X[q] ≠ 0`. -/
theorem pure_mask_ne_zero_of_not_primitive88A3 {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hXne : X.Nonempty) (hX : ¬ Paqbr87A1.Primitive2 X) :
    Paqbr87A2.mask87 X 1 0 ≠ 0
      ∨ Paqbr87A2.mask87 X 0 1 ≠ 0 := by
  by_contra hcon
  push Not at hcon
  exact hX (primitive_of_pure_zeros88A3 hp hq ha hb hXne
    hcon.1 hcon.2)

/-! ## Corollary 8.3 conditional form and Theorem 10.9 package -/

/-- **Corollary 8.3, one shore**: if `A` is primitive and
`(A, B)` is spectral, then `B[N] = 0`. -/
theorem mask87_ab_eq_zero_of_primitive88A3 {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (h : Paqbr83C3.SpectralPair2 A B)
    (hA : Paqbr87A1.Primitive2 A) :
    Paqbr87A2.mask87 B a b = 0 := by
  rw [mask87_ab88A3]
  exact Paqbr87A1.fourier2_one_one_eq_zero_of_primitive87A1
    hp hq hpq ha hb h.symm hA

/-- **Theorem 10.9 partial package from the four pure
zeros.**  Spectral pair `(A, B)`, both shores nonempty,
`A[p] = A[q] = B[p] = B[q] = 0` (pure part of (10.8)).
Then: both shores primitive (10.9(1)); `A[N] = B[N] = 0`
(Corollary 8.3); `p, q` divide both cardinalities
(equidistribution mod `p`/`q` in (10.8), via 84C1);
absorption-free witnesses at level `0` on both axes for
both shores (10.9(4) at the bottom level, via
equidistribution).  The four pure zeros themselves are
inputs here (residual R2), not derived from maximality. -/
theorem theorem10_9_partial88A3 {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (h : Paqbr83C3.SpectralPair2 A B)
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAp : Paqbr87A2.mask87 A 1 0 = 0)
    (hAq : Paqbr87A2.mask87 A 0 1 = 0)
    (hBp : Paqbr87A2.mask87 B 1 0 = 0)
    (hBq : Paqbr87A2.mask87 B 0 1 = 0) :
    Paqbr87A1.Primitive2 A ∧ Paqbr87A1.Primitive2 B
      ∧ Paqbr87A2.mask87 A a b = 0
      ∧ Paqbr87A2.mask87 B a b = 0
      ∧ p ∣ A.card ∧ q ∣ A.card ∧ p ∣ B.card ∧ q ∣ B.card := by
  have hAprim := primitive_of_pure_zeros88A3 hp hq ha hb hAne hAp hAq
  have hBprim := primitive_of_pure_zeros88A3 hp hq ha hb hBne hBp hBq
  have hdvd : ∀ X : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
      Paqbr87A2.mask87 X 1 0 = 0
        → Paqbr87A2.mask87 X 0 1 = 0
        → p ∣ X.card ∧ q ∣ X.card := by
    intro X hXp hXq
    constructor
    · apply Paqbr84C1.dvd_card_of_pureZeroQ hp (le_refl 1) ha X
        (u := 1) (Nat.coprime_one_left p)
      have h := hXp
      rw [mask87_one_zero88A3] at h
      simpa using h
    · apply Paqbr84C1.dvd_card_of_pureZeroR hq (le_refl 1) hb X
        (u := 1) (Nat.coprime_one_left q)
      have h := hXq
      rw [mask87_zero_one88A3] at h
      simpa using h
  exact ⟨hAprim, hBprim,
    mask87_ab_eq_zero_of_primitive88A3 hp hq hpq ha hb h.symm hBprim,
    mask87_ab_eq_zero_of_primitive88A3 hp hq hpq ha hb h hAprim,
    (hdvd A hAp hAq).1, (hdvd A hAp hAq).2,
    (hdvd B hBp hBq).1, (hdvd B hBp hBq).2⟩

/-! ## Lemma 10.2, both axes: cycle unions and full-level masks -/

/-- Mask values transport under axis swap:
`mask87 (swap X) t s = mask87 X s t`. -/
theorem mask87_swapSet88A3 {p q a b : ℕ} [NeZero (p ^ a)]
    [NeZero (q ^ b)] (X : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (s t : ℕ) :
    Paqbr87A2.mask87 (Paqbr86B1.swapSet86B1 X) t s
      = Paqbr87A2.mask87 X s t := by
  simp [Paqbr87A2.mask87, Paqbr87A2.freq87,
    Paqbr86B1.fourier2_swap86B1, Prod.swap]

/-- Membership in the swapped set, swap form. -/
theorem mem_swapSet_iff88A3 {p q a b : ℕ}
    (X : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (y : ZMod (q ^ b) × ZMod (p ^ a)) :
    y ∈ Paqbr86B1.swapSet86B1 X ↔ y.swap ∈ X := by
  rw [Paqbr86B1.swapSet86B1, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro hy
    exact ⟨y.swap, hy, Prod.swap_swap y⟩

/-- **Lemma 10.2, `p`-axis**: if `mask87 X a t = 0` for every
`t ≤ b` (i.e. `X` vanishes at every `ζ_d` with `p^a ∣ d ∣ N`)
then `X` is a union of `p`-cycles.  Via axis swap and
87A2's Fourier-inversion converse
(`qCycleUnion87_of_mask87_eq_zero87`). -/
theorem pCycleUnion87_of_mask87_eq_zero88A3 {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hzero : ∀ t : ℕ, t ≤ b → Paqbr87A2.mask87 X a t = 0) :
    Paqbr87A2.pCycleUnion87 X := by
  have hswap := Paqbr87A2.qCycleUnion87_of_mask87_eq_zero87
    hq hp (fun h => hpq h.symm) hb ha
    (B := Paqbr86B1.swapSet86B1 X)
    (fun t ht => by
      rw [mask87_swapSet88A3]
      exact hzero t ht)
  intro x
  have h := hswap x.swap
  rw [mem_swapSet_iff88A3, mem_swapSet_iff88A3] at h
  have hshift : (x.swap + (0, ((p ^ (a - 1) : ℕ) : ZMod (p ^ a)))).swap
      = x + (((p ^ (a - 1) : ℕ) : ZMod (p ^ a)), 0) := by
    apply Prod.ext <;> simp [Prod.swap]
  rw [hshift] at h
  simpa using h

/-- **Lemma 10.2, `p`-axis converse**: a union of `p`-cycles
has `mask87 X a t = 0` for every `t`. -/
theorem mask87_eq_zero_of_pCycleUnion87_88A3 {p q a b : ℕ}
    (hp : p.Prime) (ha : 1 ≤ a)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hX : Paqbr87A2.pCycleUnion87 X) (t : ℕ) :
    Paqbr87A2.mask87 X a t = 0 := by
  have hswap : Paqbr87A2.qCycleUnion87
      (Paqbr86B1.swapSet86B1 X) := by
    intro y
    rw [mem_swapSet_iff88A3, mem_swapSet_iff88A3]
    have hshift : (y + (0, ((p ^ (a - 1) : ℕ) : ZMod (p ^ a)))).swap
        = y.swap + (((p ^ (a - 1) : ℕ) : ZMod (p ^ a)), 0) := by
      apply Prod.ext <;> simp [Prod.swap]
    rw [hshift]
    exact hX y.swap
  have h := Paqbr87A2.mask87_eq_zero_of_qCycleUnion87 hp ha hswap t
  rwa [mask87_swapSet88A3] at h

/-- **`m_p(X) ≥ 0` form of not being a `q`-cycle union**
(Lemma 10.2 + Definition 10.1): `X` is not exclusively a
union of `q`-cycles iff some full-`q`-level mask
`mask87 X s b`, `s ≤ a`, is nonzero.  This is exactly the
input Song–Wang's index `m` needs. -/
theorem not_qCycleUnion87_iff_exists_mask_ne_zero88A3
    {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))} :
    ¬ Paqbr87A2.qCycleUnion87 X
      ↔ ∃ s : ℕ, s ≤ a ∧ Paqbr87A2.mask87 X s b ≠ 0 := by
  constructor
  · intro hnot
    by_contra hcon
    push Not at hcon
    exact hnot (Paqbr87A2.qCycleUnion87_of_mask87_eq_zero87
      hp hq hpq ha hb hcon)
  · rintro ⟨s, -, hs⟩ hcycle
    exact hs (Paqbr87A2.mask87_eq_zero_of_qCycleUnion87
      hq hb hcycle s)

/-- **`m_q(X) ≥ 0` form**: not exclusively `p`-cycles iff
some `mask87 X a t`, `t ≤ b`, is nonzero. -/
theorem not_pCycleUnion87_iff_exists_mask_ne_zero88A3
    {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))} :
    ¬ Paqbr87A2.pCycleUnion87 X
      ↔ ∃ t : ℕ, t ≤ b ∧ Paqbr87A2.mask87 X a t ≠ 0 := by
  constructor
  · intro hnot
    by_contra hcon
    push Not at hcon
    exact hnot (pCycleUnion87_of_mask87_eq_zero88A3
      hp hq hpq ha hb hcon)
  · rintro ⟨t, -, ht⟩ hcycle
    exact ht (mask87_eq_zero_of_pCycleUnion87_88A3 hp ha hcycle t)

/-- A union of `q`-cycles has cardinality divisible by `q`
(equidistribution at full `q`-level, 84C1). -/
theorem dvd_card_of_qCycleUnion87_88A3 {p q a b : ℕ}
    (hq : q.Prime) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hX : Paqbr87A2.qCycleUnion87 X) :
    q ∣ X.card := by
  apply Paqbr84C1.dvd_card_of_pureZeroR hq hb (le_refl b) X
    (u := 1) (Nat.coprime_one_left q)
  have h := Paqbr87A2.mask87_eq_zero_of_qCycleUnion87 hq hb hX 0
  rw [mask87_zero_b88A3] at h
  simpa using h

/-- A union of `p`-cycles has cardinality divisible by `p`. -/
theorem dvd_card_of_pCycleUnion87_88A3 {p q a b : ℕ}
    (hp : p.Prime) (ha : 1 ≤ a)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hX : Paqbr87A2.pCycleUnion87 X) :
    p ∣ X.card := by
  apply Paqbr84C1.dvd_card_of_pureZeroQ hp ha (le_refl a) X
    (u := 1) (Nat.coprime_one_left p)
  have h := mask87_eq_zero_of_pCycleUnion87_88A3 hp ha hX 0
  rw [mask87_a_zero88A3] at h
  simpa using h

/-! ## Absorption witness from a pure zero (Lemma 9.2/9.3) -/

/-- Child representation: `n % p^(k+1) = n % p^k + j * p^k`
for some `j < p`. -/
theorem exists_child_rep88A3 {p k : ℕ} (hp : p.Prime) (n : ℕ) :
    ∃ j : ℕ, j < p ∧ n % p ^ (k + 1) = n % p ^ k + j * p ^ k := by
  refine ⟨(n / p ^ k) % p, Nat.mod_lt _ hp.pos, ?_⟩
  have hM : 0 < p ^ k := pow_pos hp.pos k
  have hdecomp : n = (n % p ^ k + (n / p ^ k) % p * p ^ k)
      + p ^ (k + 1) * ((n / p ^ k) / p) := by
    have h1 : n % p ^ k + p ^ k * (n / p ^ k) = n :=
      Nat.mod_add_div n _
    have h2 : (n / p ^ k) % p + p * ((n / p ^ k) / p)
        = n / p ^ k := Nat.mod_add_div _ _
    have h3 : p ^ (k + 1) = p ^ k * p := by rw [pow_succ]
    calc n = n % p ^ k + p ^ k * (n / p ^ k) := h1.symm
      _ = n % p ^ k + p ^ k
            * ((n / p ^ k) % p + p * ((n / p ^ k) / p)) := by
            conv_lhs => rw [← h2]
      _ = (n % p ^ k + (n / p ^ k) % p * p ^ k)
            + p ^ (k + 1) * ((n / p ^ k) / p) := by
            rw [h3]; ring
  have hr : n % p ^ k < p ^ k := Nat.mod_lt _ hM
  have hj : (n / p ^ k) % p + 1 ≤ p :=
    Nat.succ_le_of_lt (Nat.mod_lt _ hp.pos)
  have hle : ((n / p ^ k) % p + 1) * p ^ k ≤ p * p ^ k :=
    Nat.mul_le_mul_right _ hj
  have hlt : n % p ^ k + (n / p ^ k) % p * p ^ k
      < p ^ (k + 1) := by
    calc n % p ^ k + (n / p ^ k) % p * p ^ k
        < p ^ k + (n / p ^ k) % p * p ^ k :=
          Nat.add_lt_add_right hr _
      _ = ((n / p ^ k) % p + 1) * p ^ k := by ring
      _ ≤ p * p ^ k := hle
      _ = p ^ (k + 1) := by rw [pow_succ']
  conv_lhs => rw [hdecomp, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hlt]

/-- **Absorption witness at `p`-level `k` from the pure
zero `X[p^(k+1)] = 0`** (equidistribution half of
Lemma 9.2; second part of Lemma 9.3): a nonempty `X` with
`mask87 X (k+1) 0 = 0`, `k < a`, has two points in one
class mod `p^k` lying in different children mod `p^(k+1)`,
i.e. that class is not absorbed (Definition 9.1) and `X`
is absorption-free at `p^k` (Definition 9.5). -/
theorem exists_absFreeP_witness_of_mask_eq_zero88A3
    {p q a b k : ℕ} (hp : p.Prime) (hk : k < a)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hXne : X.Nonempty)
    (hmask : Paqbr87A2.mask87 X (k + 1) 0 = 0) :
    ∃ u ∈ X, ∃ v ∈ X,
      u.1.val % p ^ k = v.1.val % p ^ k
        ∧ u.1.val % p ^ (k + 1) ≠ v.1.val % p ^ (k + 1) := by
  classical
  obtain ⟨x0, hx0⟩ := hXne
  obtain ⟨j0, hj0, hrep0⟩ := exists_child_rep88A3 hp x0.1.val
  obtain ⟨j1, hj1, hj01⟩ : ∃ j1 : ℕ, j1 < p ∧ j1 ≠ j0 := by
    by_cases h : j0 = 0
    · exact ⟨1, hp.one_lt, by omega⟩
    · exact ⟨0, hp.pos, fun h' => h h'.symm⟩
  have hcount := Paqbr84C1.childCountQ_eq_of_pureZero (s := k + 1) hp
    (by omega) hk X (u := 1) (Nat.coprime_one_left p)
    (by
      have h := hmask
      simp only [Paqbr87A2.mask87, Paqbr87A2.freq87] at h
      simpa using h)
    (r₀ := x0.1.val % p ^ k)
    (Nat.mod_lt _ (pow_pos hp.pos k)) hj0 hj1
  simp only [Nat.add_sub_cancel] at hcount
  have hx0mem : x0 ∈ X.filter (fun x =>
      x.1.val % p ^ (k + 1) = x0.1.val % p ^ k + j0 * p ^ k) :=
    Finset.mem_filter.mpr ⟨hx0, hrep0⟩
  have hpos : 0 < (X.filter (fun x =>
      x.1.val % p ^ (k + 1)
        = x0.1.val % p ^ k + j1 * p ^ k)).card := by
    rw [← hcount]
    exact Finset.card_pos.mpr ⟨x0, hx0mem⟩
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at hv
  refine ⟨x0, hx0, v, hv.1, ?_, ?_⟩
  · have hmod : v.1.val % p ^ k
        = (x0.1.val % p ^ k + j1 * p ^ k) % p ^ k := by
      rw [← hv.2]
      exact (Nat.mod_mod_of_dvd _ (pow_dvd_pow p
        (Nat.le_succ k))).symm
    rw [Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (Nat.mod_lt _ (pow_pos hp.pos k))] at hmod
    exact hmod.symm
  · rw [hrep0, hv.2]
    intro h
    have hM : 0 < p ^ k := pow_pos hp.pos k
    have : j0 * p ^ k = j1 * p ^ k :=
      Nat.add_left_cancel h
    exact hj01 (Nat.mul_right_cancel hM this).symm

/-- **Absorption witness at `q`-level `k` from
`X[q^(k+1)] = 0`.** -/
theorem exists_absFreeQ_witness_of_mask_eq_zero88A3
    {p q a b k : ℕ} (hq : q.Prime) (hk : k < b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hXne : X.Nonempty)
    (hmask : Paqbr87A2.mask87 X 0 (k + 1) = 0) :
    ∃ u ∈ X, ∃ v ∈ X,
      u.2.val % q ^ k = v.2.val % q ^ k
        ∧ u.2.val % q ^ (k + 1) ≠ v.2.val % q ^ (k + 1) := by
  classical
  obtain ⟨x0, hx0⟩ := hXne
  obtain ⟨j0, hj0, hrep0⟩ := exists_child_rep88A3 hq x0.2.val
  obtain ⟨j1, hj1, hj01⟩ : ∃ j1 : ℕ, j1 < q ∧ j1 ≠ j0 := by
    by_cases h : j0 = 0
    · exact ⟨1, hq.one_lt, by omega⟩
    · exact ⟨0, hq.pos, fun h' => h h'.symm⟩
  have hcount := Paqbr84C1.childCountR_eq_of_pureZero (s := k + 1) hq
    (by omega) hk X (u := 1) (Nat.coprime_one_left q)
    (by
      have h := hmask
      simp only [Paqbr87A2.mask87, Paqbr87A2.freq87] at h
      simpa using h)
    (r₀ := x0.2.val % q ^ k)
    (Nat.mod_lt _ (pow_pos hq.pos k)) hj0 hj1
  simp only [Nat.add_sub_cancel] at hcount
  have hx0mem : x0 ∈ X.filter (fun x =>
      x.2.val % q ^ (k + 1) = x0.2.val % q ^ k + j0 * q ^ k) :=
    Finset.mem_filter.mpr ⟨hx0, hrep0⟩
  have hpos : 0 < (X.filter (fun x =>
      x.2.val % q ^ (k + 1)
        = x0.2.val % q ^ k + j1 * q ^ k)).card := by
    rw [← hcount]
    exact Finset.card_pos.mpr ⟨x0, hx0mem⟩
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at hv
  refine ⟨x0, hx0, v, hv.1, ?_, ?_⟩
  · have hmod : v.2.val % q ^ k
        = (x0.2.val % q ^ k + j1 * q ^ k) % q ^ k := by
      rw [← hv.2]
      exact (Nat.mod_mod_of_dvd _ (pow_dvd_pow q
        (Nat.le_succ k))).symm
    rw [Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (Nat.mod_lt _ (pow_pos hq.pos k))] at hmod
    exact hmod.symm
  · rw [hrep0, hv.2]
    intro h
    have hM : 0 < q ^ k := pow_pos hq.pos k
    have : j0 * q ^ k = j1 * q ^ k :=
      Nat.add_left_cancel h
    exact hj01 (Nat.mul_right_cancel hM this).symm

/-- **Absorption-freeness at the `p`-levels from the full
pure root pattern**: pure zeros `X[p^s] = 0` for all
`1 ≤ s ≤ a` give `AbsFreeP X` (Definition 9.5). -/
theorem absFreeP_of_pure_zeros88A3 {p q a b : ℕ}
    (hp : p.Prime) [NeZero (p ^ a)] [NeZero (q ^ b)]
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hXne : X.Nonempty)
    (hzero : ∀ s : ℕ, 1 ≤ s → s ≤ a
      → Paqbr87A2.mask87 X s 0 = 0) :
    Paqbr87A1.AbsFreeP X := by
  intro k hk
  exact exists_absFreeP_witness_of_mask_eq_zero88A3 hp hk hXne
    (hzero (k + 1) (Nat.succ_pos k) hk)

/-- **Absorption-freeness at the `q`-levels from pure
zeros `X[q^t] = 0`, `1 ≤ t ≤ b`.** -/
theorem absFreeQ_of_pure_zeros88A3 {p q a b : ℕ}
    (hq : q.Prime) [NeZero (p ^ a)] [NeZero (q ^ b)]
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hXne : X.Nonempty)
    (hzero : ∀ t : ℕ, 1 ≤ t → t ≤ b
      → Paqbr87A2.mask87 X 0 t = 0) :
    Paqbr87A1.AbsFreeQ X := by
  intro k hk
  exact exists_absFreeQ_witness_of_mask_eq_zero88A3 hq hk hXne
    (hzero (k + 1) (Nat.succ_pos k) hk)

/-- **Total absorption at level `k` forces the pure mask
nonzero** (Lemma 9.3, first line): if no class of the
nonempty `X` mod `p^k` has two nonempty children mod
`p^(k+1)`, then `X[p^(k+1)] ≠ 0`. -/
theorem mask87_ne_zero_of_no_absFreeP_witness88A3
    {p q a b k : ℕ} (hp : p.Prime) (hk : k < a)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hXne : X.Nonempty)
    (hno : ¬ ∃ u ∈ X, ∃ v ∈ X,
      u.1.val % p ^ k = v.1.val % p ^ k
        ∧ u.1.val % p ^ (k + 1) ≠ v.1.val % p ^ (k + 1)) :
    Paqbr87A2.mask87 X (k + 1) 0 ≠ 0 :=
  fun hmask => hno
    (exists_absFreeP_witness_of_mask_eq_zero88A3 hp hk hXne hmask)

/-! ## Lemma 10.3 reverse direction: class step and counting -/

/-- General form of `dvd_val_sub_iff88A3`: for `m ∣ n`,
`m ∣ (x - y).val` iff `x ≡ y (mod m)` on values in
`ZMod n`. -/
theorem dvd_val_sub_iff_of_dvd88A3 {m n : ℕ} (hmn : m ∣ n)
    [NeZero n] (x y : ZMod n) :
    m ∣ (x - y).val ↔ x.val % m = y.val % m := by
  have hcast : (((x - y).val + y.val : ℕ) : ZMod n)
      = ((x.val : ℕ) : ZMod n) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      sub_add_cancel]
  have hmod : (x - y).val + y.val ≡ x.val [MOD m] :=
    Nat.ModEq.of_dvd hmn
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp hcast)
  constructor
  · intro hdvd
    have h1 : (x - y).val + y.val ≡ 0 + y.val [MOD m] :=
      Nat.ModEq.add_right _ ((Nat.modEq_zero_iff_dvd).mpr hdvd)
    rw [zero_add] at h1
    exact hmod.symm.trans h1
  · intro hres
    have h1 : (x - y).val + y.val ≡ 0 + y.val [MOD m] := by
      rw [zero_add]
      exact hmod.trans hres
    have h1' : y.val + (x - y).val ≡ y.val + 0 [MOD m] := by
      rwa [add_comm ((x - y).val) y.val, add_comm (0 : ℕ) y.val]
        at h1
    have h2 : (x - y).val ≡ 0 [MOD m] :=
      Nat.ModEq.add_left_cancel' y.val h1'
    exact (Nat.modEq_zero_iff_dvd).mp h2

/-- **Difference at exact levels `(a-k, b)` from class
data**: two spectrum points in one `p^k`-class, in
different `p^(k+1)`-children, with different residues
mod `q`, force `A[N/p^k] = 0` (`mask87 A (a-k) b = 0`).
This is the difference computation inside Lemma 10.3's
proof (`b - b' ∈ p^k Z_N^*` ⇒ `A(ζ_{N/p^k}) = 0` by
Theorem 3.3(i) / Song–Wang (1.1)). -/
theorem mask87_eq_zero_of_class_diff88A3 {p q a b k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : k < a)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (h : Paqbr83C3.SpectralPair2 A B)
    {y z : ZMod (p ^ a) × ZMod (q ^ b)}
    (hy : y ∈ B) (hz : z ∈ B)
    (hclass : y.1.val % p ^ k = z.1.val % p ^ k)
    (hchild : y.1.val % p ^ (k + 1) ≠ z.1.val % p ^ (k + 1))
    (hqres : y.2.val % q ≠ z.2.val % q) :
    Paqbr87A2.mask87 A (a - k) b = 0 := by
  have hne : y ≠ z := fun he => hchild (by rw [he])
  -- First component of `z - y` is `p^k * u`, `u` prime to `p`.
  have hdvd : p ^ k ∣ (z.1 - y.1).val :=
    (dvd_val_sub_iff_of_dvd88A3 (pow_dvd_pow p (le_of_lt hk))
      z.1 y.1).mpr hclass.symm
  set u := (z.1 - y.1).val / p ^ k with hudef
  have hu : Nat.Coprime u p := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro hpu
    apply hchild
    have hdvd' : p ^ (k + 1) ∣ (z.1 - y.1).val := by
      obtain ⟨t, ht⟩ := hpu
      refine ⟨t, ?_⟩
      have hval : (z.1 - y.1).val = p ^ k * u :=
        (Nat.mul_div_cancel' hdvd).symm
      rw [hval, ht, pow_succ]
      ring
    exact ((dvd_val_sub_iff_of_dvd88A3 (pow_dvd_pow p hk)
      z.1 y.1).mp hdvd').symm
  have hfst : (z - y).1 = ((p ^ k * u : ℕ) : ZMod (p ^ a)) := by
    show z.1 - y.1 = _
    rw [Nat.mul_div_cancel' hdvd]
    exact (ZMod.natCast_zmod_val _).symm
  -- Second component is a unit, written as its value.
  have hv : Nat.Coprime (z.2 - y.2).val q := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hq]
    intro hqdvd
    exact hqres
      ((dvd_val_sub_iff88A3 hq hb z.2 y.2).mp hqdvd).symm
  have hsnd : (z - y).2
      = (((z.2 - y.2).val : ℕ) : ZMod (q ^ b)) := by
    show z.2 - y.2 = _
    exact (ZMod.natCast_zmod_val _).symm
  apply Paqbr87A2.mask87_eq_zero_of_diff87 hp hq hpq ha hb h
    hy hz hne hu hv
  apply Prod.ext
  · rw [hfst]
    congr 2
    rw [Nat.sub_sub_self (le_of_lt hk)]
  · rw [hsnd]
    simp

/-- **Lemma 10.3 class step (`(10.6)` containment)**: in a
spectral pair `(A, B)` with `A[N/p^k] ≠ 0`, every
`p^k`-class of `B` that is not absorbed mod `p^(k+1)`
(two points in different children) is contained in a
single residue class mod `q`.  This is the elementary
core of the reverse direction of (10.4); the remaining
input for the full reverse implication is the partition
construction feeding `counting_contradiction88A3`. -/
theorem qContained_of_not_absorbed88A3 {p q a b k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : k < a)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (h : Paqbr83C3.SpectralPair2 A B)
    (hAne : Paqbr87A2.mask87 A (a - k) b ≠ 0)
    {i : ℕ}
    (hnotabs : ∃ u ∈ B, ∃ v ∈ B,
      u.1.val % p ^ k = i ∧ v.1.val % p ^ k = i
        ∧ u.1.val % p ^ (k + 1) ≠ v.1.val % p ^ (k + 1)) :
    ∃ j : ℕ, ∀ w ∈ B, w.1.val % p ^ k = i
      → w.2.val % q = j := by
  obtain ⟨u, hu, v, hv, hui, hvi, huv⟩ := hnotabs
  by_cases hmain : ∀ w ∈ B, w.1.val % p ^ k = i
      → w.2.val % q = u.2.val % q
  · exact ⟨u.2.val % q, hmain⟩
  push Not at hmain
  obtain ⟨w, hw, hwi, hwres⟩ := hmain
  exfalso
  by_cases hwchild : w.1.val % p ^ (k + 1)
      ≠ u.1.val % p ^ (k + 1)
  · exact hAne (mask87_eq_zero_of_class_diff88A3 hp hq hpq
      ha hb hk h hu hw (by rw [hui, hwi])
      (fun hch => hwchild hch.symm)
      (fun hres => hwres hres.symm))
  push Not at hwchild
  by_cases hwresv : w.2.val % q ≠ v.2.val % q
  · exact hAne (mask87_eq_zero_of_class_diff88A3 hp hq hpq
      ha hb hk h hv hw (by rw [hvi, hwi])
      (fun hch => huv (by rw [← hwchild, hch]))
      (fun hres => hwresv hres.symm))
  push Not at hwresv
  exact hAne (mask87_eq_zero_of_class_diff88A3 hp hq hpq
    ha hb hk h hu hv (by rw [hui, hvi]) huv
    (fun hres => hwres (by rw [hwresv]; exact hres.symm)))

/-- **Lemma 10.3 counting arithmetic** (the `1/q = s/p^t`
impossibility): pieces with `p^(e i) * c i = n > 0` cannot
have a subfamily summing to `n / q` (`q` prime, `q ≠ p`).
In Lemma 10.3's proof the pieces are the classes
`B_{i mod p^{x(i)}}` with `|piece| = |B| / p^{k(i)}`, and
the subfamily contained in one residue class mod `q` sums
to `|B| / q` by equidistribution mod `q`. -/
theorem counting_contradiction88A3 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hn : 0 < n)
    {ι : Type*} (I J : Finset ι) (hJI : J ⊆ I)
    (c e : ι → ℕ)
    (hpiece : ∀ i ∈ I, p ^ e i * c i = n)
    (hsum : q * ∑ i ∈ J, c i = n) :
    False := by
  classical
  have hJne : J.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty] at hsum
    simp at hsum
    omega
  set K := (I.image e).max' ((hJne.mono hJI).image e) with hKdef
  have heK : ∀ i ∈ I, e i ≤ K := by
    intro i hi
    apply Finset.le_max'
    exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
  have hkey : n * p ^ K = n * (q * ∑ i ∈ J, p ^ (K - e i)) := by
    calc n * p ^ K = p ^ K * (q * ∑ i ∈ J, c i) := by
            rw [hsum]; ring
      _ = q * ∑ i ∈ J, (p ^ K * c i) := by
            rw [← Finset.mul_sum]
            ring
      _ = q * ∑ i ∈ J, (n * p ^ (K - e i)) := by
            apply congrArg
            apply Finset.sum_congr rfl
            intro i hi
            have hiI : i ∈ I := hJI hi
            have hpow : p ^ K = p ^ (K - e i) * p ^ e i := by
              rw [← pow_add, Nat.sub_add_cancel (heK i hiI)]
            rw [hpow, ← hpiece i hiI]
            ring
      _ = n * (q * ∑ i ∈ J, p ^ (K - e i)) := by
            rw [← Finset.mul_sum]
            ring
  have hcancel : p ^ K = q * ∑ i ∈ J, p ^ (K - e i) :=
    Nat.mul_left_cancel hn hkey
  have hqdvd : q ∣ p ^ K := ⟨_, hcancel⟩
  have hqp : q ∣ p := hq.dvd_of_dvd_pow hqdvd
  exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp).symm


/-! ## Strict shrinking of the `Malikiosis103_10487` residual

The 87A2 residual `Malikiosis103_10487 A B m mqB` (Lemma 10.3
(10.4) + Proposition 10.4 applied to `(B, A)`) is derived
below from strictly smaller literal inputs.  No input is a
defined `Prop`; each is identified with its source:

* `hLL` — Lam–Leung (Theorem 5.2, via Proposition 5.5)
  pure-difference existence: if `B[N/p^x] = 0` for `x < m`
  (where `B[N/p^m] ≠ 0`), then `B` contains two points
  differing by a pure element of order `p^(x+1)`.  This is
  exactly the cycle-decomposition step in the forward
  direction of (10.4); the mask conclusion
  `A[p^(x+1)] = 0` is then Song–Wang (1.1), proved here.
* `hPart` — the partition data of Lemma 10.3's reverse
  direction: if `A[p^(x+1)] = 0` but `B[N/p^x] ≠ 0`, the
  absorption/equidistribution analysis (whose class step
  `qContained_of_not_absorbed88A3` is proved above)
  partitions `B` into pieces of cardinality `|B| / p^(e i)`
  with a subfamily summing to `|B| / q`.  The counting
  contradiction from such data is proved above
  (`counting_contradiction88A3`); constructing the
  partition is the remaining input.
* `h56p`, `h56q` — Lemma 5.6 mixed-difference existence
  for Proposition 10.4: differences in `B` at exact levels
  `(m+1, 1)` and `(1, mqB+1)`, giving
  `A[p^(m+1) q] = A[p q^(mqB+1)] = 0` by (1.1).
* `hPureQ`, `hPureP` — pure unit differences in `A`
  (the cycle content of Proposition 8.4 / Corollary 8.3),
  giving `B[q^b] = B[p^a] = 0` by 87A1. -/

/-- **`Malikiosis103_10487` from smaller named inputs**
(Lemma 10.3 (10.4) + Proposition 10.4 for `(B, A)`):
forward direction from Lam–Leung pure differences `hLL`,
reverse direction from the Lemma 10.3 partition data
`hPart` plus the proved counting arithmetic, mixed zeros
from Lemma 5.6 differences `h56p`/`h56q`, and
`B[q^b] = B[p^a] = 0` from pure unit differences in `A`.
The inputs are strictly smaller than the residual: none of
them is the mask comparison or a Proposition 10.4 mask
zero itself. -/
theorem malikiosis103_104_of_inputs88A3 {p q a b m mqB : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (h : Paqbr83C3.SpectralPair2 A B) (hBne : B.Nonempty)
    (hm_lt : m < a)
    (hm_ne : Paqbr87A2.mask87 B (a - m) b ≠ 0)
    (hLL : ∀ x : ℕ, x < m → Paqbr87A2.mask87 B (a - x) b = 0 →
      ∃ y ∈ B, ∃ z ∈ B, y ≠ z ∧ ∃ u : ℕ, Nat.Coprime u p ∧
        z - y = (((p ^ (a - (x + 1)) * u : ℕ) : ZMod (p ^ a)), 0))
    (hPart : ∀ x : ℕ, x ≤ m → Paqbr87A2.mask87 A (x + 1) 0 = 0 →
      Paqbr87A2.mask87 B (a - x) b ≠ 0 →
      ∃ (ι : Type) (I J : Finset ι) (c e : ι → ℕ),
        J ⊆ I ∧ (∀ i ∈ I, p ^ e i * c i = B.card)
          ∧ q * ∑ i ∈ J, c i = B.card)
    (h56p : ∃ y ∈ B, ∃ z ∈ B, y ≠ z ∧ ∃ u v : ℕ,
      Nat.Coprime u p ∧ Nat.Coprime v q ∧
        z - y = (((p ^ (a - (m + 1)) * u : ℕ) : ZMod (p ^ a)),
          ((q ^ (b - 1) * v : ℕ) : ZMod (q ^ b))))
    (h56q : ∃ y ∈ B, ∃ z ∈ B, y ≠ z ∧ ∃ u v : ℕ,
      Nat.Coprime u p ∧ Nat.Coprime v q ∧
        z - y = (((p ^ (a - 1) * u : ℕ) : ZMod (p ^ a)),
          ((q ^ (b - (mqB + 1)) * v : ℕ) : ZMod (q ^ b))))
    (hPureQ : ∃ y ∈ A, ∃ z ∈ A, ∃ w : ZMod (q ^ b),
      IsUnit w ∧ z - y = (0, w))
    (hPureP : ∃ y ∈ A, ∃ z ∈ A, ∃ w : ZMod (p ^ a),
      IsUnit w ∧ z - y = (w, 0)) :
    Paqbr87A2.Malikiosis103_10487 A B m mqB := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (10.4) comparison, both directions.
    intro x hx
    constructor
    · intro hBx
      have hxm : x < m := by
        rcases eq_or_lt_of_le hx with heq | hlt
        · exact absurd (heq ▸ hBx) hm_ne
        · exact hlt
      obtain ⟨y, hy, z, hz, hyz, u, hu, hdiff⟩ := hLL x hxm hBx
      apply Paqbr87A2.mask87_eq_zero_of_diff87 hp hq hpq ha hb h
        hy hz hyz hu (Nat.coprime_one_left q)
      rw [hdiff]
      simp
    · intro hAx
      by_contra hBne'
      obtain ⟨ι, I, J, c, e, hJI, hpiece, hsum⟩ :=
        hPart x hx hAx hBne'
      exact counting_contradiction88A3 hp hq hpq
        (Finset.card_pos.mpr hBne) I J hJI c e hpiece hsum
  · -- `B[q^b] = 0` from a pure `q`-unit difference in `A`.
    obtain ⟨y, hy, z, hz, w, hw, hdiff⟩ := hPureQ
    rw [mask87_zero_b88A3]
    exact Paqbr87A1.fourier2_zero_one_eq_zero_of_diff87A1
      hp hq hpq hb h.symm hy hz hw hdiff
  · -- `B[p^a] = 0` from a pure `p`-unit difference in `A`.
    obtain ⟨y, hy, z, hz, w, hw, hdiff⟩ := hPureP
    rw [mask87_a_zero88A3]
    exact Paqbr87A1.fourier2_one_zero_eq_zero_of_diff87A1
      hp hq hpq ha h.symm hy hz hw hdiff
  · -- `A[p^(m+1) q] = 0` from the Lemma 5.6 difference.
    obtain ⟨y, hy, z, hz, hyz, u, v, hu, hv, hdiff⟩ := h56p
    exact Paqbr87A2.mask87_eq_zero_of_diff87 hp hq hpq ha hb h
      hy hz hyz hu hv hdiff
  · -- `A[p q^(mqB+1)] = 0` from the symmetric difference.
    obtain ⟨y, hy, z, hz, hyz, u, v, hu, hv, hdiff⟩ := h56q
    exact Paqbr87A2.mask87_eq_zero_of_diff87 hp hq hpq ha hb h
      hy hz hyz hu hv hdiff

/-- **Song–Wang (1.3)/(1.4) from the shrunken inputs**:
feeding `malikiosis103_104_of_inputs88A3` into 87A2's
`exists_m_k_K87`.  Remaining inputs, each named by source:
`m_p(B) ≥ 0` (`hmp`, Proposition 8.4/Corollary 10.8 via
Lemma 10.2, here in mask form), a pure order-`p`
difference in `B` for `A[p] = 0` (`hApDiff`, Theorem
10.9(3) cycle content), pure unit differences in `A`
(`hPureQ`/`hPureP`), and per-`m` Lam–Leung / partition /
Lemma 5.6 data (`hinputs`).  The conclusion is exactly
87A2's (1.3)+(1.4) package `m, k, K`. -/
theorem exists_m_k_K_of_inputs88A3 {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (h : Paqbr83C3.SpectralPair2 A B) (hBne : B.Nonempty)
    (hmp : ∃ s : ℕ, s ≤ a ∧ Paqbr87A2.mask87 B s b ≠ 0)
    (hApDiff : ∃ y ∈ B, ∃ z ∈ B, y ≠ z ∧ ∃ u : ℕ,
      Nat.Coprime u p ∧
        z - y = (((p ^ (a - 1) * u : ℕ) : ZMod (p ^ a)), 0))
    (hPureQ : ∃ y ∈ A, ∃ z ∈ A, ∃ w : ZMod (q ^ b),
      IsUnit w ∧ z - y = (0, w))
    (hPureP : ∃ y ∈ A, ∃ z ∈ A, ∃ w : ZMod (p ^ a),
      IsUnit w ∧ z - y = (w, 0))
    (hinputs : ∀ m : ℕ, m < a
      → Paqbr87A2.mask87 B (a - m) b ≠ 0
      → (∀ j : ℕ, m < j → j ≤ a
          → Paqbr87A2.mask87 B (a - j) b = 0)
      → ∃ mqB : ℕ,
        (∀ x : ℕ, x < m → Paqbr87A2.mask87 B (a - x) b = 0 →
          ∃ y ∈ B, ∃ z ∈ B, y ≠ z ∧ ∃ u : ℕ,
            Nat.Coprime u p ∧
              z - y = (((p ^ (a - (x + 1)) * u : ℕ)
                : ZMod (p ^ a)), 0))
        ∧ (∀ x : ℕ, x ≤ m
            → Paqbr87A2.mask87 A (x + 1) 0 = 0
            → Paqbr87A2.mask87 B (a - x) b ≠ 0
            → ∃ (ι : Type) (I J : Finset ι) (c e : ι → ℕ),
                J ⊆ I ∧ (∀ i ∈ I, p ^ e i * c i = B.card)
                  ∧ q * ∑ i ∈ J, c i = B.card)
        ∧ (∃ y ∈ B, ∃ z ∈ B, y ≠ z ∧ ∃ u v : ℕ,
            Nat.Coprime u p ∧ Nat.Coprime v q ∧
              z - y = (((p ^ (a - (m + 1)) * u : ℕ)
                  : ZMod (p ^ a)),
                ((q ^ (b - 1) * v : ℕ) : ZMod (q ^ b))))
        ∧ (∃ y ∈ B, ∃ z ∈ B, y ≠ z ∧ ∃ u v : ℕ,
            Nat.Coprime u p ∧ Nat.Coprime v q ∧
              z - y = (((p ^ (a - 1) * u : ℕ) : ZMod (p ^ a)),
                ((q ^ (b - (mqB + 1)) * v : ℕ)
                  : ZMod (q ^ b))))) :
    ∃ m k K : ℕ, m < a ∧ K = m + 1 ∧ 1 ≤ k ∧ k < K ∧ K ≤ a ∧
      Paqbr87A2.mask87 B (a - m) b ≠ 0 ∧
      (∀ j : ℕ, j ≤ m →
        (Paqbr87A2.mask87 B (a - j) b = 0
          ↔ Paqbr87A2.mask87 A (j + 1) 0 = 0)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → Paqbr87A2.mask87 A j 0 = 0) ∧
      Paqbr87A2.mask87 A (k + 1) 0 ≠ 0 ∧
      (∀ j : ℕ, j < k → Paqbr87A2.mask87 B (a - j) b = 0) ∧
      Paqbr87A2.mask87 A K 0 ≠ 0
      ∧ Paqbr87A2.mask87 A K 1 = 0 := by
  have hBqb : Paqbr87A2.mask87 B 0 b = 0 := by
    obtain ⟨y, hy, z, hz, w, hw, hdiff⟩ := hPureQ
    rw [mask87_zero_b88A3]
    exact Paqbr87A1.fourier2_zero_one_eq_zero_of_diff87A1
      hp hq hpq hb h.symm hy hz hw hdiff
  have hAp : Paqbr87A2.mask87 A 1 0 = 0 := by
    obtain ⟨y, hy, z, hz, hyz, u, hu, hdiff⟩ := hApDiff
    apply Paqbr87A2.mask87_eq_zero_of_diff87 hp hq hpq ha hb h
      hy hz hyz hu (Nat.coprime_one_left q)
    rw [hdiff]
    simp
  apply Paqbr87A2.exists_m_k_K87 hp hq hpq ha hb
    ((not_qCycleUnion87_iff_exists_mask_ne_zero88A3
      hp hq hpq ha hb).mpr hmp) hBqb hAp
  intro m hm_lt hm_ne hm_max
  obtain ⟨mqB, hLL, hPart, h56p, h56q⟩ :=
    hinputs m hm_lt hm_ne hm_max
  exact ⟨mqB, malikiosis103_104_of_inputs88A3 hp hq hpq ha hb
    h hBne hm_lt hm_ne hLL hPart h56p h56q hPureQ hPureP⟩

/-! ## Theorem 10.9 package at the maximal counterexample -/

/-- **Theorem 10.9 package, conditional form**: at a
maximum-cardinality nontiling spectral pair `(A, B)`
(87A1 maximal counterexample data: `hmax`, `hAnotile`),
the following inputs — mate nontiling `hBnotile`
(Corollary 10.7, residual R1), the four pure zeros
(Theorem 10.9(3) pure part, residual R2), and
`m_p(B), m_q(B) ≥ 0` in mask form (`hmpB`, `hmqB`,
Corollary 10.8 via Lemma 10.2, residual R4) — yield:
both shores primitive (10.9(1)), `A[N] = B[N] = 0`
(Corollary 8.3), `p, q` dividing both cardinalities,
`B` maximum-cardinality nontiling (10.9(5), via 87A1
mate maximality), `B` not exclusively `p`- or `q`-cycles
(10.9(2) for the mate), and absorption-free witnesses at
level `0` on both axes for both shores (10.9(4) bottom
level).  Absorption-freeness at higher levels
(Lemma 9.6 + maximality, R3) is not claimed. -/
theorem theorem10_9_of_maximal88A3 {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (h : Paqbr83C3.SpectralPair2 A B)
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hmax : ∀ X : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
      X.Nonempty → (∃ Y, Paqbr83C3.SpectralPair2 X Y)
        → (¬ ∃ D, Paqbr82D2.TilesWith X D) → X.card ≤ A.card)
    (hBnotile : ¬ ∃ D, Paqbr82D2.TilesWith B D)
    (hAp : Paqbr87A2.mask87 A 1 0 = 0)
    (hAq : Paqbr87A2.mask87 A 0 1 = 0)
    (hBp : Paqbr87A2.mask87 B 1 0 = 0)
    (hBq : Paqbr87A2.mask87 B 0 1 = 0)
    (hmpB : ∃ s : ℕ, s ≤ a ∧ Paqbr87A2.mask87 B s b ≠ 0)
    (hmqB : ∃ t : ℕ, t ≤ b ∧ Paqbr87A2.mask87 B a t ≠ 0) :
    Paqbr87A1.Primitive2 A ∧ Paqbr87A1.Primitive2 B
      ∧ Paqbr87A2.mask87 A a b = 0
      ∧ Paqbr87A2.mask87 B a b = 0
      ∧ p ∣ A.card ∧ q ∣ A.card ∧ p ∣ B.card ∧ q ∣ B.card
      ∧ (∀ X : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
          X.Nonempty → (∃ Y, Paqbr83C3.SpectralPair2 X Y)
            → (¬ ∃ D, Paqbr82D2.TilesWith X D)
            → X.card ≤ B.card)
      ∧ ¬ Paqbr87A2.qCycleUnion87 B
      ∧ ¬ Paqbr87A2.pCycleUnion87 B
      ∧ (∃ u ∈ A, ∃ v ∈ A,
          u.1.val % p ^ 0 = v.1.val % p ^ 0
            ∧ u.1.val % p ^ (0 + 1) ≠ v.1.val % p ^ (0 + 1))
      ∧ (∃ u ∈ A, ∃ v ∈ A,
          u.2.val % q ^ 0 = v.2.val % q ^ 0
            ∧ u.2.val % q ^ (0 + 1) ≠ v.2.val % q ^ (0 + 1))
      ∧ (∃ u ∈ B, ∃ v ∈ B,
          u.1.val % p ^ 0 = v.1.val % p ^ 0
            ∧ u.1.val % p ^ (0 + 1) ≠ v.1.val % p ^ (0 + 1))
      ∧ (∃ u ∈ B, ∃ v ∈ B,
          u.2.val % q ^ 0 = v.2.val % q ^ 0
            ∧ u.2.val % q ^ (0 + 1) ≠ v.2.val % q ^ (0 + 1)) := by
  obtain ⟨hAprim, hBprim, hAN, hBN, hpA, hqA, hpB, hqB⟩ :=
    theorem10_9_partial88A3 hp hq hpq ha hb h hAne hBne
      hAp hAq hBp hBq
  exact ⟨hAprim, hBprim, hAN, hBN, hpA, hqA, hpB, hqB,
    (Paqbr87A1.mate_maximal_of_nontiling87A1 h hmax hBne
      hBnotile).1,
    (not_qCycleUnion87_iff_exists_mask_ne_zero88A3
      hp hq hpq ha hb).mpr hmpB,
    (not_pCycleUnion87_iff_exists_mask_ne_zero88A3
      hp hq hpq ha hb).mpr hmqB,
    exists_absFreeP_witness_of_mask_eq_zero88A3 hp ha hAne hAp,
    exists_absFreeQ_witness_of_mask_eq_zero88A3 hq hb hAne hAq,
    exists_absFreeP_witness_of_mask_eq_zero88A3 hp ha hBne hBp,
    exists_absFreeQ_witness_of_mask_eq_zero88A3 hq hb hBne hBq⟩

/-! ## Regression (`p = 2` included, genuine calls) -/

/-- Regression at `p = 2, q = 3`:
(1) the maximal-counterexample theorem is genuinely called
(conditional on the failure hypothesis, as in Song–Wang
§1.2), and the resulting `A` satisfies the Lemma 5.4
trichotomy;
(2) `A₀ = {(0,0), (1,0)} ⊆ ZMod 2 × ZMod 3` lies in a
`q`-coset, so `A₀[q] ≠ 0` and `A₀` is not primitive, while
`A₀` is a union of `p`-cycles, `2 ∣ |A₀|`, `A₀[p] = 0`,
and the absorption witness at level `0` is produced from
that pure zero;
(3) a singleton is not a `q`-cycle union, via the
Lemma 10.2 mask criterion;
(4) the Lemma 10.3 counting arithmetic genuinely derives
`False` from hypothetical partition data at `p = 2, q = 3`;
(5) the Lemma 10.3 class step is genuinely called
(conditional on a spectral pair and the mask nonvanishing,
exactly its hypotheses). -/
theorem regression88A3
    (hex : ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
      ∃ _ : NeZero (2 ^ a), ∃ _ : NeZero (3 ^ b),
      ∃ A B : Finset (ZMod (2 ^ a) × ZMod (3 ^ b)),
        Paqbr83C3.SpectralPair2 A B ∧ A.Nonempty
          ∧ ¬ ∃ D, Paqbr82D2.TilesWith A D) :
    (∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
      ∃ _ : NeZero (2 ^ a), ∃ _ : NeZero (3 ^ b),
      ∃ A B : Finset (ZMod (2 ^ a) × ZMod (3 ^ b)),
        Paqbr83C3.SpectralPair2 A B ∧ A.Nonempty ∧ B.Nonempty
          ∧ (¬ ∃ D, Paqbr82D2.TilesWith A D)
          ∧ (Paqbr87A1.Primitive2 A ∨ InPCoset88A3 A
              ∨ InQCoset88A3 A))
      ∧ InQCoset88A3 ({(0, 0), (1, 0)} :
          Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1)))
      ∧ Paqbr87A2.mask87 ({(0, 0), (1, 0)} :
          Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))) 0 1 ≠ 0
      ∧ ¬ Paqbr87A1.Primitive2 ({(0, 0), (1, 0)} :
          Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1)))
      ∧ Paqbr87A2.pCycleUnion87 ({(0, 0), (1, 0)} :
          Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1)))
      ∧ 2 ∣ ({(0, 0), (1, 0)} :
          Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))).card
      ∧ Paqbr87A2.mask87 ({(0, 0), (1, 0)} :
          Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))) 1 0 = 0
      ∧ (∃ u ∈ ({(0, 0), (1, 0)} :
            Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))),
          ∃ v ∈ ({(0, 0), (1, 0)} :
            Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))),
            u.1.val % 2 ^ 0 = v.1.val % 2 ^ 0
              ∧ u.1.val % 2 ^ (0 + 1) ≠ v.1.val % 2 ^ (0 + 1))
      ∧ ¬ Paqbr87A2.qCycleUnion87 ({(0, 0)} :
          Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1)))
      ∧ (∀ (I J : Finset ℕ) (c e : ℕ → ℕ), J ⊆ I
          → (∀ i ∈ I, 2 ^ e i * c i = 6)
          → 3 * ∑ i ∈ J, c i = 6 → False)
      ∧ (∀ A B : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1)),
          Paqbr83C3.SpectralPair2 A B
          → Paqbr87A2.mask87 A (2 - 0) 1 ≠ 0
          → (∃ u ∈ B, ∃ v ∈ B,
              u.1.val % 2 ^ 0 = 0 ∧ v.1.val % 2 ^ 0 = 0
                ∧ u.1.val % 2 ^ (0 + 1)
                  ≠ v.1.val % 2 ^ (0 + 1))
          → ∃ j : ℕ, ∀ w ∈ B, w.1.val % 2 ^ 0 = 0
              → w.2.val % 3 = j) := by
  have hA0q : InQCoset88A3 ({(0, 0), (1, 0)} :
      Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))) := by
    intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  have hA0cycle : Paqbr87A2.pCycleUnion87 ({(0, 0), (1, 0)} :
      Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))) := by
    intro x
    obtain ⟨x1, x2⟩ := x
    fin_cases x1 <;> fin_cases x2 <;> decide
  have hA0mask : Paqbr87A2.mask87 ({(0, 0), (1, 0)} :
      Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))) 1 0 = 0 := by
    rw [mask87_one_zero88A3]
    have hζ : ZMod.stdAddChar (1 : ZMod (2 ^ 1)) = -1 := by
      have hprim : IsPrimitiveRoot
          (ZMod.stdAddChar (1 : ZMod (2 ^ 1))) (2 ^ 1) :=
        Paqbr84C1.isPrimitiveRoot_stdAddChar_one
      have hsq : (ZMod.stdAddChar (1 : ZMod (2 ^ 1))) ^ 2 = 1 := by
        have h := hprim.pow_eq_one
        simpa using h
      have hne : ZMod.stdAddChar (1 : ZMod (2 ^ 1)) ≠ 1 := by
        intro h1
        have hdvd : 2 ^ 1 ∣ 1 :=
          (hprim.pow_eq_one_iff_dvd 1).mp (by simpa using h1)
        norm_num at hdvd
      have hfact : (ZMod.stdAddChar (1 : ZMod (2 ^ 1)) - 1)
          * (ZMod.stdAddChar (1 : ZMod (2 ^ 1)) + 1) = 0 := by
        have h : (ZMod.stdAddChar (1 : ZMod (2 ^ 1)) - 1)
            * (ZMod.stdAddChar (1 : ZMod (2 ^ 1)) + 1)
            = (ZMod.stdAddChar (1 : ZMod (2 ^ 1))) ^ 2 - 1 := by
          ring
        rw [h, hsq, sub_self]
      rcases mul_eq_zero.mp hfact with h | h
      · exact absurd (sub_eq_zero.mp h) hne
      · have := eq_neg_of_add_eq_zero_left h
        simpa using this
    unfold Paqbr83C3.fourier2 Paqbr83C3.char2
    rw [Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [hζ]
  obtain ⟨a, b, ha, hb, i1, i2, A, B, hAB, hAne, hBne,
    hAnotile, -, -, -, -, -⟩ :=
    Paqbr87A1.exists_maximal_counterexample87A1 (by norm_num)
      (by norm_num) (by norm_num) hex
  refine ⟨⟨a, b, ha, hb, i1, i2, A, B, hAB, hAne, hBne,
      hAnotile,
      primitive_or_inPCoset_or_inQCoset88A3 (by norm_num)
        (by norm_num) ha hb A⟩,
    hA0q,
    mask87_zero_one_ne_zero_of_inQCoset88A3 (by norm_num)
      (by norm_num) ⟨(0, 0), by decide⟩ hA0q,
    not_primitive_of_inQCoset88A3 (by norm_num) (by norm_num) hA0q,
    hA0cycle,
    dvd_card_of_pCycleUnion87_88A3 (by norm_num) (by norm_num)
      hA0cycle,
    hA0mask,
    exists_absFreeP_witness_of_mask_eq_zero88A3 (by norm_num)
      (by norm_num) ⟨(0, 0), by decide⟩ hA0mask,
    (not_qCycleUnion87_iff_exists_mask_ne_zero88A3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).mpr
      ⟨0, by norm_num,
        Paqbr87A2.mask87_singleton_ne_zero87 (0, 0) 0 1⟩,
    fun I J c e hJI hpiece hsum =>
      counting_contradiction88A3 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) I J hJI c e hpiece hsum,
    fun A B hAB hAne hnotabs =>
      qContained_of_not_absorbed88A3 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hAB hAne hnotabs⟩

#check @primitive_or_inPCoset_or_inQCoset88A3
#check @primitive_of_pure_zeros88A3
#check @theorem10_9_partial88A3
#check @pCycleUnion87_of_mask87_eq_zero88A3
#check @not_qCycleUnion87_iff_exists_mask_ne_zero88A3
#check @exists_absFreeP_witness_of_mask_eq_zero88A3
#check @absFreeP_of_pure_zeros88A3
#check @qContained_of_not_absorbed88A3
#check @counting_contradiction88A3
#check @malikiosis103_104_of_inputs88A3
#check @exists_m_k_K_of_inputs88A3
#check @theorem10_9_of_maximal88A3
#check @regression88A3

#print axioms isUnit_iff_not_dvd_val88A3
#print axioms dvd_val_sub_iff88A3
#print axioms isUnit_sub_iff88A3
#print axioms primitive_or_inPCoset_or_inQCoset88A3
#print axioms not_primitive_of_inPCoset88A3
#print axioms not_primitive_of_inQCoset88A3
#print axioms mask87_one_zero_ne_zero_of_inPCoset88A3
#print axioms mask87_zero_one_ne_zero_of_inQCoset88A3
#print axioms primitive_of_pure_zeros88A3
#print axioms pure_mask_ne_zero_of_not_primitive88A3
#print axioms mask87_ab_eq_zero_of_primitive88A3
#print axioms theorem10_9_partial88A3
#print axioms mask87_swapSet88A3
#print axioms pCycleUnion87_of_mask87_eq_zero88A3
#print axioms mask87_eq_zero_of_pCycleUnion87_88A3
#print axioms not_qCycleUnion87_iff_exists_mask_ne_zero88A3
#print axioms not_pCycleUnion87_iff_exists_mask_ne_zero88A3
#print axioms dvd_card_of_qCycleUnion87_88A3
#print axioms dvd_card_of_pCycleUnion87_88A3
#print axioms exists_child_rep88A3
#print axioms exists_absFreeP_witness_of_mask_eq_zero88A3
#print axioms exists_absFreeQ_witness_of_mask_eq_zero88A3
#print axioms absFreeP_of_pure_zeros88A3
#print axioms absFreeQ_of_pure_zeros88A3
#print axioms mask87_ne_zero_of_no_absFreeP_witness88A3
#print axioms dvd_val_sub_iff_of_dvd88A3
#print axioms mask87_eq_zero_of_class_diff88A3
#print axioms qContained_of_not_absorbed88A3
#print axioms counting_contradiction88A3
#print axioms malikiosis103_104_of_inputs88A3
#print axioms exists_m_k_K_of_inputs88A3
#print axioms theorem10_9_of_maximal88A3
#print axioms regression88A3

/-!
## Residuals restated (end of module)

Not proved here, and not assumed anywhere above except as
the literal named inputs of
`malikiosis103_104_of_inputs88A3` /
`exists_m_k_K_of_inputs88A3` /
`theorem10_9_of_maximal88A3`:

* R1 (mate nontiling/maximal): Malikiosis Corollary 10.7
  via Lemma 10.5 ((wT1) fails for spectra of `Fmax(N)`
  sets).  Here mate maximality is derived *from* mate
  nontiling (87A1); nontiling itself is open.
* R2 (four pure zeros at the maximal counterexample):
  `A[p] = A[q] = B[p] = B[q] = 0`.  In Malikiosis these
  come from both shores containing `p`- and `q`-cycles
  (Theorem 10.9(2), Proposition 8.4 + Corollary 10.8) and
  Theorem 3.3(i).  Here they are inputs; what is proved
  is that they imply primitivity, the `N`-zeros,
  equidistribution divisibility, and level-`0` absorption
  witnesses.  Equivalently, by the trichotomy, a
  non-primitive shore would have a pure mask nonzero, so
  R2 is exactly the exclusion of the coset alternatives
  at the maximal counterexample (Proposition 8.2's
  subgroup induction).
* R3 (absorption-free at all levels): Lemma 9.6 extension
  by `Φ`-mask sets (Lemma 9.3/Corollary 9.4) plus
  maximality.  Here: pure zero at level `k+1` ⇒ witness
  at level `k`, and full pure root pattern ⇒
  absorption-free; the extension construction is open.
* R4 (not exclusively `p`- or `q`-cycles for `B`):
  Corollary 10.8.  Here reduced, via Lemma 10.2 both
  axes, to the mask nonvanishings `m_p(B) ≥ 0`,
  `m_q(B) ≥ 0`, which remain inputs.
* R5 (Lam–Leung forward step): pure-difference existence
  in `B` at level `x+1` from `B[N/p^x] = 0`, `x < m`
  (Theorem 5.2 cycle decomposition of the scaled multiset
  plus Proposition 5.5).  The mask conclusion is proved
  here from the difference.
* R6 (Lemma 10.3 reverse partition): construction of the
  absorption/equidistribution partition of `B` into
  pieces of size `|B| / p^(e i)` with a subfamily summing
  to `|B| / q`, under `A[p^(x+1)] = 0 ≠ B[N/p^x]`.  The
  class containment step `(10.6)` and the counting
  arithmetic are proved here; the tree/partition
  assembly (equivalence relation on class indices,
  cardinality ratios along absorbed/equidistributed
  steps, Lemma 9.2 dichotomy) is open.
* R7 (Lemma 5.6 mixed differences): differences in `B`
  at exact levels `(m+1, 1)` and `(1, mqB+1)` for
  Proposition 10.4.  Mask conclusions proved here.
* R8 (pure unit differences in `A`): for
  `B[q^b] = B[p^a] = 0` (Proposition 10.4 / Theorem
  10.9(3) full-level pure zeros).  Mask conclusions
  proved here via 87A1.

With R1–R8 supplied, `exists_m_k_K_of_inputs88A3` gives
Song–Wang's (1.3)/(1.4) and `theorem10_9_of_maximal88A3`
gives the Theorem 10.9 package.  The endpoint
`hTwoPrimary'` remains open; PAQBR is not unconditional.
-/


end Paqbr88A3
