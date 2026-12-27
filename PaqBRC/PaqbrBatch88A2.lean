module

public import Mathlib
public import PaqBRC.PaqbrBatch84B2
public import PaqBRC.PaqbrBatch85D2
public import PaqBRC.PaqbrBatch87A1
public import PaqBRC.PaqbrBatch87A2

@[expose] public section

/-!
# Batch88 A2: Malikiosis Lemma 9.2, Lemma 9.6, Lemma 10.2

Sources: Malikiosis, *On the structure of spectral and tiling
subsets of cyclic groups*, Forum Math. Sigma 10 (2022), e23,
arXiv:2005.05800, §§9–10 (numbering is his); Song–Wang §1.2
notation via the compiled 87A1 definitions
(`Paqbr87A1.Primitive2`, `AbsFreeP/Q`, `AbsorptionFree2`) and the
87A2 mask bridge (`Paqbr87A2.mask87 X s t = X[p^s q^t]` in CRT
coordinates `ZMod (p^a) × ZMod (q^b)`, distinct primes `p, q`,
either may be `2`, `a, b ≥ 1` unless stated otherwise).

## What is proved here (unconditional, no supply Prop)

* **Lemma 10.2 (set form, both axes)**: if `X[p^a q^t] = 0` for
  every `t ≤ b` then `X` is a union of `p`-cycles; if
  `X[p^s q^b] = 0` for every `s ≤ a` then `X` is a union of
  `q`-cycles (the latter is 87A2, restated; the former is proved
  by coordinate swap).  Converses: a union of `p`-cycles
  (resp. `q`-cycles) has vanishing mask at every `p^a q^t`
  (resp. `p^s q^b`).  In Malikiosis's notation these are the
  `m_q(X) = -1` / `m_p(X) = -1` cases of Lemma 10.2.  The
  polynomial factorisation `A(X) ≡ P(X) Φ_p(X^{N/p})` itself is
  not formalised; the set-theoretic consequence he draws from
  it ("in particular … `A` is a union of `p`-cycles") is.
* **Lemma 9.2 (absorption/equidistribution, both axes)**: for a
  spectral pair `(A, B)`, `d = p^j q^k` with `j < a`, `k < b`
  (i.e. `d ∣ N/(pq)`), if `A[N/d] ≠ 0`, `B[pd] ≠ 0` and
  `B[pqd] = 0`, then every class `B_i mod d` is either absorbed
  or equidistributed mod `pd`, and absorption occurs for at
  least one nonempty class.  Symmetric statement with `p, q`
  interchanged (`B[qd] ≠ 0`, classes absorbed/equidistributed
  mod `qd`).  Proof: the mixed mask zero `B[pqd] = 0` makes the
  child-count table of each class additive (85D2 rectangle,
  the compiled Lam–Leung-type table lemma); `A[N/d] ≠ 0` plus
  (1.1) forbids two occupied cells in distinct rows and
  distinct columns (cross condition); an additive table with
  the cross condition is absorbed or equidistributed
  (elementary, proved here); if every class were
  equidistributed then `B[pd] = 0`, contradiction.
* **Lemma 9.3 (single absorption step, both axes)** and
  **Lemma 9.6**: if every class of the spectrum `B` mod `p^k`
  is absorbed mod `p^{k+1}` (`k < a`), there are explicit
  `T, S` (steps `p^{a-k-1}` resp. `p^k` on the first axis) with
  `(A ⊕ T, B ⊕ S)` a spectral pair, `|A ⊕ T| = p|A|`,
  `|B ⊕ S| = p|B|`, tiling of `A ⊕ T` implying tiling of `A`
  (likewise `B`), and `B ⊕ S` not absorbed at level `k`.
  Iterating (strong induction on `p^a q^b - |A|`) gives
  Lemma 9.6: for nonempty `A` there are `S, T` with
  `(A ⊕ S, B ⊕ T)` spectral and both shores absorption-free
  (87A1 `AbsorptionFree2`), with `|A| ≤ |A ⊕ S|`, strict if
  either shore was not already absorption-free.
* **Corollary (Theorem 10.9(4) input, 87A1 residual R3)**:
  a nonempty maximum-cardinality nontiling spectral set `A`
  (maximality stated directly: every nonempty nontiling
  spectral set at this modulus has card `≤ |A|`) and every
  spectrum `B` of it are absorption-free.  This uses one 9.3
  step directly, not the full iteration.

## Residuals (exact, NOT assumed)

* Lemma 10.2's polynomial factorisation with nonnegative
  `P` (only its set consequence is proved).
* Nothing in 9.2/9.6 as stated above: both are proved in the
  coordinate forms given.  `hTwoPrimary'` is not proved here;
  PAQBR is not unconditional.  Malikiosis Lemma 10.3 /
  Proposition 10.4 are a different line and are not used.
-/

namespace Paqbr88A2

open Finset Matrix

variable {p q a b : ℕ} [NeZero (p ^ a)] [NeZero (q ^ b)]

/-! ## Classes, cells, absorption, equidistribution (Def. 9.1) -/

/-- Child-cell count of the class `(g mod p^j, h mod q^k)` at
children `(t, w)`: points with first coordinate
`≡ g + t p^j (mod p^(j+1))` and second
`≡ h + w q^k (mod q^(k+1))`. -/
def cell88 (X : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (j k g h t w : ℕ) : ℕ :=
  (X.filter (fun x => x.1.val % p ^ (j + 1) = g + t * p ^ j
    ∧ x.2.val % q ^ (k + 1) = h + w * q ^ k)).card

/-- The class `(g mod p^j, h mod q^k)` of `X` is **absorbed**
mod `p^(j+1) q^k` (Malikiosis Definition 9.1, `pd` with
`d = p^j q^k`): all its points lie in a single `p`-child.
The empty class is absorbed (any `t`). -/
def AbsorbedP88 (X : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (j k g h : ℕ) : Prop :=
  ∃ t : ℕ, t < p ∧ ∀ x ∈ X, x.1.val % p ^ j = g →
    x.2.val % q ^ k = h → x.1.val % p ^ (j + 1) = g + t * p ^ j

/-- The class `(g mod p^j, h mod q^k)` is **equidistributed**
mod `p^(j+1) q^k` (Definition 9.1): every `p`-child contains
the same number of points of the class (hence `1/p` of it). -/
def EquidistP88 (X : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (j k g h : ℕ) : Prop :=
  ∀ t t' : ℕ, t < p → t' < p →
    (X.filter (fun x => x.1.val % p ^ (j + 1) = g + t * p ^ j
      ∧ x.2.val % q ^ k = h)).card
    = (X.filter (fun x => x.1.val % p ^ (j + 1) = g + t' * p ^ j
      ∧ x.2.val % q ^ k = h)).card

/-- Absorbed mod `p^j q^(k+1)` (the `qd` form of Def. 9.1). -/
def AbsorbedQ88 (X : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (j k g h : ℕ) : Prop :=
  ∃ w : ℕ, w < q ∧ ∀ x ∈ X, x.1.val % p ^ j = g →
    x.2.val % q ^ k = h → x.2.val % q ^ (k + 1) = h + w * q ^ k

/-- Equidistributed mod `p^j q^(k+1)`. -/
def EquidistQ88 (X : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (j k g h : ℕ) : Prop :=
  ∀ w w' : ℕ, w < q → w' < q →
    (X.filter (fun x => x.1.val % p ^ j = g
      ∧ x.2.val % q ^ (k + 1) = h + w * q ^ k)).card
    = (X.filter (fun x => x.1.val % p ^ j = g
      ∧ x.2.val % q ^ (k + 1) = h + w' * q ^ k)).card

/-- Sumset `X ⊕ T` (image of the product under addition);
directness is a separate card/injectivity statement. -/
def sumset88 {G : Type*} [AddCommGroup G] [DecidableEq G]
    (X T : Finset G) : Finset G :=
  (X ×ˢ T).image (fun u => u.1 + u.2)

theorem mem_sumset88 {G : Type*} [AddCommGroup G] [DecidableEq G]
    {X T : Finset G} {z : G} :
    z ∈ sumset88 X T ↔ ∃ x ∈ X, ∃ t ∈ T, x + t = z := by
  simp only [sumset88, Finset.mem_image, Finset.mem_product,
    Prod.exists, and_assoc]
  aesop

/-! ## Digit / residue helpers -/

/-- Child digit decomposition: `n % ℓ^(j+1) = n % ℓ^j +
((n % ℓ^(j+1)) / ℓ^j) * ℓ^j` with digit `< ℓ`. -/
theorem mod_succ_decomp88 {ℓ j n : ℕ} (hℓ : 0 < ℓ) :
    n % ℓ ^ (j + 1)
      = n % ℓ ^ j + (n % ℓ ^ (j + 1) / ℓ ^ j) * ℓ ^ j
    ∧ n % ℓ ^ (j + 1) / ℓ ^ j < ℓ := by
  have hpos : 0 < ℓ ^ j := pow_pos hℓ j
  have hmod : (n % ℓ ^ (j + 1)) % ℓ ^ j = n % ℓ ^ j :=
    Nat.mod_mod_of_dvd n (pow_dvd_pow ℓ (Nat.le_succ j))
  constructor
  · conv_lhs => rw [← Nat.mod_add_div (n % ℓ ^ (j + 1)) (ℓ ^ j)]
    rw [hmod, Nat.mul_comm (ℓ ^ j) (n % ℓ ^ (j + 1) / ℓ ^ j)]
  · rw [Nat.div_lt_iff_lt_mul hpos]
    calc n % ℓ ^ (j + 1) < ℓ ^ (j + 1) :=
          Nat.mod_lt _ (pow_pos hℓ _)
      _ = ℓ * ℓ ^ j := by rw [pow_succ']

/-- A residue `g + t ℓ^j` (`g < ℓ^j`) reduces to `g` mod `ℓ^j`,
and `t` is recovered by division when `t < ℓ`. -/
theorem mod_child88 {ℓ j g t : ℕ} (hg : g < ℓ ^ j) :
    (g + t * ℓ ^ j) % ℓ ^ j = g := by
  rw [Nat.mul_comm t (ℓ ^ j), Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hg]

theorem child_inj88 {ℓ j g t t' : ℕ} (hℓ : 0 < ℓ)
    (hg : g < ℓ ^ j) (ht : t < ℓ) (ht' : t' < ℓ)
    (h : g + t * ℓ ^ j = g + t' * ℓ ^ j) : t = t' := by
  have hpos : 0 < ℓ ^ j := pow_pos hℓ j
  have h1 : t * ℓ ^ j = t' * ℓ ^ j := Nat.add_left_cancel h
  exact Nat.mul_right_cancel hpos h1

/-- `(x + (m : ZMod (ℓ^a))).val % d = (x.val + m) % d` when
`d ∣ ℓ^a`. -/
theorem val_add_natCast_mod88 {ℓ a d m : ℕ} [NeZero (ℓ ^ a)]
    (hd : d ∣ ℓ ^ a)
    (x : ZMod (ℓ ^ a)) :
    (x + (m : ZMod (ℓ ^ a))).val % d = (x.val + m) % d := by
  have h : x + (m : ZMod (ℓ ^ a)) = ((x.val + m : ℕ) : ZMod (ℓ ^ a)) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [h, ZMod.val_natCast]
  exact Nat.mod_mod_of_dvd _ hd

/-- `x.val % ℓ^j = y.val % ℓ^j` iff `x - y` is a multiple of
`ℓ^j` in `ZMod (ℓ^a)` (`j ≤ a`). -/
theorem val_mod_eq_iff88 {ℓ a j : ℕ} (hℓ : 0 < ℓ) (hj : j ≤ a)
    {x y : ZMod (ℓ ^ a)} :
    x.val % ℓ ^ j = y.val % ℓ ^ j
      ↔ ∃ u : ℕ, x - y = ((ℓ ^ j * u : ℕ) : ZMod (ℓ ^ a)) := by
  haveI : NeZero (ℓ ^ a) := ⟨pow_ne_zero a hℓ.ne'⟩
  constructor
  · intro hmod
    obtain ⟨cx, hcx⟩ : ∃ c, x.val = x.val % ℓ ^ j + ℓ ^ j * c :=
      ⟨x.val / ℓ ^ j, (Nat.mod_add_div _ _).symm⟩
    obtain ⟨cy, hcy⟩ : ∃ c, y.val = y.val % ℓ ^ j + ℓ ^ j * c :=
      ⟨y.val / ℓ ^ j, (Nat.mod_add_div _ _).symm⟩
    obtain ⟨L, hL⟩ : ∃ L, ℓ ^ a = ℓ ^ j * L :=
      ⟨ℓ ^ (a - j), by rw [← pow_add, Nat.add_sub_cancel' hj]⟩
    have hylt : y.val < ℓ ^ a := ZMod.val_lt y
    have hcyL : cy < L := by
      by_contra hcon
      push Not at hcon
      have hle : ℓ ^ j * L ≤ ℓ ^ j * cy :=
        Nat.mul_le_mul_left (ℓ ^ j) hcon
      have hle2 : ℓ ^ a ≤ y.val := by
        calc ℓ ^ a = ℓ ^ j * L := hL
          _ ≤ ℓ ^ j * cy := hle
          _ ≤ y.val := by
              rw [hcy]
              exact Nat.le_add_left _ _
      omega
    refine ⟨cx + L - cy, ?_⟩
    have hD : ℓ ^ j * (cx + L - cy) + y.val = x.val + ℓ ^ a := by
      have hexp : ℓ ^ j * (cx + L - cy)
          = ℓ ^ j * cx + ℓ ^ j * L - ℓ ^ j * cy := by
        rw [Nat.mul_sub, Nat.mul_add]
      have hle : ℓ ^ j * cy ≤ ℓ ^ j * cx + ℓ ^ j * L := by
        have h1 : ℓ ^ j * cy ≤ ℓ ^ j * L :=
          Nat.mul_le_mul_left (ℓ ^ j) hcyL.le
        omega
      omega
    have hcast : ((ℓ ^ j * (cx + L - cy) : ℕ) : ZMod (ℓ ^ a)) + y = x := by
      have h := congrArg (fun n : ℕ => (n : ZMod (ℓ ^ a))) hD
      push_cast at h
      have h0 : ((ℓ : ZMod (ℓ ^ a))) ^ a = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_self]
      rw [h0, add_zero, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h
      push_cast
      exact h
    rw [← hcast]
    abel
  · rintro ⟨u, hu⟩
    have h : x = y + ((ℓ ^ j * u : ℕ) : ZMod (ℓ ^ a)) := by
      rw [← hu]; abel
    have h1 : x.val % ℓ ^ j = (y.val + ℓ ^ j * u) % ℓ ^ j := by
      rw [h]
      exact val_add_natCast_mod88 (pow_dvd_pow ℓ hj) y
    rw [h1, Nat.add_mul_mod_self_left]

/-- If `x, y` agree mod `ℓ^j` but not mod `ℓ^(j+1)` (`j < a`),
then `x - y = ℓ^j * u` with `u` prime to `ℓ`: the difference
has exact level `a - j`. -/
theorem exists_coprime_mul_sub88 {ℓ a j : ℕ} (hℓ : ℓ.Prime)
    (hj : j < a) {x y : ZMod (ℓ ^ a)}
    (hmod : x.val % ℓ ^ j = y.val % ℓ ^ j)
    (hchild : x.val % ℓ ^ (j + 1) ≠ y.val % ℓ ^ (j + 1)) :
    ∃ u : ℕ, Nat.Coprime u ℓ
      ∧ x - y = ((ℓ ^ j * u : ℕ) : ZMod (ℓ ^ a)) := by
  haveI : NeZero (ℓ ^ a) := ⟨pow_ne_zero a hℓ.ne_zero⟩
  obtain ⟨u, hu⟩ := (val_mod_eq_iff88 hℓ.pos hj.le).mp hmod
  refine ⟨u, ?_, hu⟩
  rw [Nat.coprime_comm, hℓ.coprime_iff_not_dvd]
  intro hdvd
  apply hchild
  obtain ⟨w, hw⟩ := hdvd
  have hmul : ℓ ^ j * u = ℓ ^ (j + 1) * w := by
    rw [hw, pow_succ]; ring
  have h : x - y = ((ℓ ^ (j + 1) * w : ℕ) : ZMod (ℓ ^ a)) := by
    rw [hu, hmul]
  have hx : x = y + ((ℓ ^ (j + 1) * w : ℕ) : ZMod (ℓ ^ a)) := by
    rw [← h]; abel
  have h1 : x.val % ℓ ^ (j + 1)
      = (y.val + ℓ ^ (j + 1) * w) % ℓ ^ (j + 1) := by
    rw [hx]
    exact val_add_natCast_mod88 (pow_dvd_pow ℓ hj) y
  rw [h1, Nat.add_mul_mod_self_left]

/-! ## The abstract additive-table dichotomy -/

/-- **Absorbed-or-equidistributed for an additive table with
the cross condition** (the combinatorial core of Malikiosis
Lemma 9.2): if `m : ℕ → ℕ → ℕ` satisfies the rectangle
identity on `range p × range q` and no two positive entries
lie in distinct rows and distinct columns, then either all
positive entries lie in one row (absorbed) or all row sums
are equal (equidistributed). -/
theorem absorbed_or_equidist_table88 {p q : ℕ} (hp : 0 < p) (hq : 1 < q)
    (m : ℕ → ℕ → ℕ)
    (hrect : ∀ t t' w w' : ℕ, t < p → t' < p → w < q → w' < q →
      m t w + m t' w' = m t w' + m t' w)
    (hcross : ∀ t t' w w' : ℕ, t < p → t' < p → w < q → w' < q →
      m t w ≠ 0 → m t' w' ≠ 0 → t = t' ∨ w = w') :
    (∃ t₀ : ℕ, t₀ < p ∧ ∀ t : ℕ, t < p → t ≠ t₀ →
        ∀ w : ℕ, w < q → m t w = 0)
    ∨ (∀ t t' : ℕ, t < p → t' < p →
        ∑ w ∈ Finset.range q, m t w
          = ∑ w ∈ Finset.range q, m t' w) := by
  classical
  by_cases hempty : ∀ t w : ℕ, t < p → w < q → m t w = 0
  · left
    exact ⟨0, hp, fun t ht _ w hw => hempty t w ht hw⟩
  · push Not at hempty
    obtain ⟨t₀, w₀, ht₀, hw₀, hpos⟩ := hempty
    by_cases hrow : ∀ t w : ℕ, t < p → w < q → m t w ≠ 0 → t = t₀
    · left
      refine ⟨t₀, ht₀, fun t ht htne w hw => ?_⟩
      by_contra hne
      exact htne (hrow t w ht hw hne)
    · push Not at hrow
      obtain ⟨t₁, w₁, ht₁, hw₁, hpos₁, ht₁ne⟩ := hrow
      have hw₁eq : w₁ = w₀ := by
        rcases hcross t₁ t₀ w₁ w₀ ht₁ ht₀ hw₁ hw₀ hpos₁ hpos with h | h
        · exact absurd h ht₁ne
        · exact h
      -- Support lies in column `w₀`.
      have hcol : ∀ t w : ℕ, t < p → w < q → w ≠ w₀ → m t w = 0 := by
        intro t w ht hw hwne
        by_contra hne
        rcases hcross t t₀ w w₀ ht ht₀ hw hw₀ hne hpos with rfl | h
        · -- t = t₀; cross with (t₁, w₀) then forces t₀ = t₁.
          rcases hcross t t₁ w w₀ ht ht₁ hw hw₀ hne
              (by rwa [hw₁eq] at hpos₁) with h' | h'
          · exact ht₁ne h'.symm
          · exact hwne h'
        · exact hwne h
      right
      intro t t' ht ht'
      have hconst : m t w₀ = m t' w₀ := by
        obtain ⟨w, hw, hwne⟩ : ∃ w, w < q ∧ w ≠ w₀ := by
          by_cases h0 : w₀ = 0
          · exact ⟨1, by omega, by omega⟩
          · exact ⟨0, by omega, by omega⟩
        have h := hrect t t' w w₀ ht ht' hw hw₀
        rw [hcol t w ht hw hwne, hcol t' w ht' hw hwne] at h
        omega
      rw [Finset.sum_eq_single w₀
          (fun w hw hwne => hcol t w ht (Finset.mem_range.mp hw) hwne)
          (fun h => absurd (Finset.mem_range.mpr hw₀) h),
        Finset.sum_eq_single w₀
          (fun w hw hwne => hcol t' w ht' (Finset.mem_range.mp hw) hwne)
          (fun h => absurd (Finset.mem_range.mpr hw₀) h),
        hconst]

/-! ## Coordinate swap -/

/-- Swap the two CRT axes. -/
def swap88 (X : Finset (ZMod (p ^ a) × ZMod (q ^ b))) :
    Finset (ZMod (q ^ b) × ZMod (p ^ a)) :=
  X.image Prod.swap

theorem mem_swap88 {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    {y : ZMod (q ^ b) × ZMod (p ^ a)} :
    y ∈ swap88 X ↔ y.swap ∈ X := by
  simp only [swap88, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro hy
    exact ⟨y.swap, hy, by simp⟩

theorem card_swap88 (X : Finset (ZMod (p ^ a) × ZMod (q ^ b))) :
    (swap88 X).card = X.card := by
  apply Finset.card_image_of_injOn
  intro x _ y _ h
  have := congrArg Prod.swap h
  simpa using this

theorem char2_swap88 (x y : ZMod (p ^ a) × ZMod (q ^ b)) :
    Paqbr83C3.char2 x.swap y.swap = Paqbr83C3.char2 x y := by
  simp only [Paqbr83C3.char2, Prod.swap]
  rw [mul_comm]

theorem mask_swap88 (X : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (s t : ℕ) :
    Paqbr87A2.mask87 (swap88 X) t s = Paqbr87A2.mask87 X s t := by
  unfold Paqbr87A2.mask87 Paqbr83C3.fourier2
  rw [swap88, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro x _
    have hfreq : Paqbr87A2.freq87 (p := q) (q := p) (a := b)
        (b := a) t s
        = (Paqbr87A2.freq87 (p := p) (q := q) (a := a) (b := b)
          s t).swap := rfl
    rw [hfreq, char2_swap88]
  · intro x _ y _ h
    have := congrArg Prod.swap h
    simpa using this

theorem spectral_swap88 {X Y : Finset (ZMod (p ^ a) × ZMod (q ^ b))} :
    Paqbr83C3.SpectralPair2 (swap88 X) (swap88 Y)
      ↔ Paqbr83C3.SpectralPair2 X Y := by
  constructor
  · intro h
    refine ⟨by rw [← card_swap88 X, ← card_swap88 Y]; exact h.1,
      ?_, ?_⟩
    · intro y hy z hz hyz
      have hsum := h.2.1 y.swap (by rw [mem_swap88]; simpa using hy)
        z.swap (by rw [mem_swap88]; simpa using hz)
        (fun he => hyz (by
          have := congrArg Prod.swap he
          simpa using this))
      rw [swap88, Finset.sum_image (fun x _ y _ hxy => by
        have := congrArg Prod.swap hxy
        simpa using this)] at hsum
      rwa [Finset.sum_congr rfl (fun x _ => by
        rw [char2_swap88, char2_swap88])] at hsum
    · intro x hx x' hx' hxx
      have hsum := h.2.2 x.swap (by rw [mem_swap88]; simpa using hx)
        x'.swap (by rw [mem_swap88]; simpa using hx')
        (fun he => hxx (by
          have := congrArg Prod.swap he
          simpa using this))
      rw [swap88, Finset.sum_image (fun x _ y _ hxy => by
        have := congrArg Prod.swap hxy
        simpa using this)] at hsum
      rwa [Finset.sum_congr rfl (fun y _ => by
        rw [char2_swap88, char2_swap88])] at hsum
  · intro h
    refine ⟨by rw [card_swap88, card_swap88]; exact h.1, ?_, ?_⟩
    · intro y hy z hz hyz
      rw [mem_swap88] at hy hz
      have hsum := h.2.1 y.swap hy z.swap hz
        (fun he => hyz (by
          have := congrArg Prod.swap he
          simpa using this))
      rw [swap88, Finset.sum_image (fun x _ y _ hxy => by
        have := congrArg Prod.swap hxy
        simpa using this)]
      have heq : (∑ x ∈ X, star (Paqbr83C3.char2 x y.swap)
            * Paqbr83C3.char2 x z.swap)
          = ∑ x ∈ X, star (Paqbr83C3.char2 x.swap y)
            * Paqbr83C3.char2 x.swap z := by
        apply Finset.sum_congr rfl
        intro x _
        have e1 := char2_swap88 x.swap y
        have e2 := char2_swap88 x.swap z
        simpa using congrArg₂ (fun u v => star u * v) e1 e2
      rw [← heq]
      exact hsum
    · intro x hx x' hx' hxx
      rw [mem_swap88] at hx hx'
      have hsum := h.2.2 x.swap hx x'.swap hx'
        (fun he => hxx (by
          have := congrArg Prod.swap he
          simpa using this))
      rw [swap88, Finset.sum_image (fun x _ y _ hxy => by
        have := congrArg Prod.swap hxy
        simpa using this)]
      have heq : (∑ y ∈ Y, star (Paqbr83C3.char2 x y.swap)
            * Paqbr83C3.char2 x' y.swap)
          = ∑ y ∈ Y, star (Paqbr83C3.char2 x.swap y)
            * Paqbr83C3.char2 x'.swap y := by
        apply Finset.sum_congr rfl
        intro y _
        have e1 := char2_swap88 x.swap y
        have e2 := char2_swap88 x'.swap y
        simpa using congrArg₂ (fun u v => star u * v) e1 e2
      rw [heq]
      exact hsum

theorem swap_sumset88 (X T : Finset (ZMod (p ^ a) × ZMod (q ^ b))) :
    swap88 (sumset88 X T) = sumset88 (swap88 X) (swap88 T) := by
  ext z
  rw [mem_swap88, mem_sumset88, mem_sumset88]
  constructor
  · rintro ⟨x, hx, t, ht, hxt⟩
    refine ⟨x.swap, by rw [mem_swap88]; simpa using hx,
      t.swap, by rw [mem_swap88]; simpa using ht, ?_⟩
    have := congrArg Prod.swap hxt
    simpa [Prod.swap_add] using this
  · rintro ⟨x, hx, t, ht, hxt⟩
    rw [mem_swap88] at hx ht
    refine ⟨x.swap, hx, t.swap, ht, ?_⟩
    have := congrArg Prod.swap hxt
    simpa [Prod.swap_add] using this

/-! ## Malikiosis Lemma 10.2 (set form) -/

theorem pCycleUnion_iff_swap88
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))} :
    Paqbr87A2.pCycleUnion87 X
      ↔ Paqbr87A2.qCycleUnion87 (swap88 X) := by
  constructor
  · intro h y
    rw [mem_swap88, mem_swap88]
    have h1 := h y.swap
    have h2 : (y + (0, ((p ^ (a - 1) : ℕ) : ZMod (p ^ a)))).swap
        = y.swap + (((p ^ (a - 1) : ℕ) : ZMod (p ^ a)), 0) := rfl
    rw [h2]
    exact h1
  · intro h x
    have h1 := h x.swap
    rw [mem_swap88, mem_swap88] at h1
    have h2 : (x.swap + (0, ((p ^ (a - 1) : ℕ) : ZMod (p ^ a)))).swap
        = x + (((p ^ (a - 1) : ℕ) : ZMod (p ^ a)), 0) := rfl
    rw [h2] at h1
    simpa using h1

/-- **Malikiosis Lemma 10.2, `p`-axis set form**: if
`X[p^a q^t] = 0` for every `t ≤ b` (i.e. `m_q(X) = -1`), then
`X` is a union of `p`-cycles. -/
theorem pCycleUnion88_of_mask87 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hzero : ∀ t : ℕ, t ≤ b → Paqbr87A2.mask87 X a t = 0) :
    Paqbr87A2.pCycleUnion87 X := by
  rw [pCycleUnion_iff_swap88]
  apply Paqbr87A2.qCycleUnion87_of_mask87_eq_zero87 hq hp
    (Ne.symm hpq) hb ha
  intro t ht
  rw [mask_swap88]
  exact hzero t ht

/-- Converse: a union of `p`-cycles has `X[p^a q^t] = 0` for
every `t`. -/
theorem mask87_eq_zero_of_pCycleUnion88 (hp : p.Prime)
    (ha : 1 ≤ a)
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hX : Paqbr87A2.pCycleUnion87 X) (t : ℕ) :
    Paqbr87A2.mask87 X a t = 0 := by
  rw [← mask_swap88 X a t]
  exact Paqbr87A2.mask87_eq_zero_of_qCycleUnion87 hp ha
    (pCycleUnion_iff_swap88.mp hX) t

/-- **Malikiosis Lemma 10.2, both axes** (set form): full-level
mask vanishing on one axis is equivalent to being a union of
cycles on that axis.  The `q`-axis half is 87A2's
`qCycleUnion87_of_mask87_eq_zero87` /
`mask87_eq_zero_of_qCycleUnion87`, restated. -/
theorem malikiosis10_2_88 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (X : Finset (ZMod (p ^ a) × ZMod (q ^ b))) :
    ((∀ t : ℕ, t ≤ b → Paqbr87A2.mask87 X a t = 0)
      ↔ Paqbr87A2.pCycleUnion87 X)
    ∧ ((∀ s : ℕ, s ≤ a → Paqbr87A2.mask87 X s b = 0)
      ↔ Paqbr87A2.qCycleUnion87 X) := by
  refine ⟨⟨pCycleUnion88_of_mask87 hp hq hpq ha hb,
    fun h t _ => mask87_eq_zero_of_pCycleUnion88 hp ha h t⟩,
    ⟨Paqbr87A2.qCycleUnion87_of_mask87_eq_zero87 hp hq hpq ha hb,
    fun h s _ =>
      Paqbr87A2.mask87_eq_zero_of_qCycleUnion87 hq hb h s⟩⟩

/-! ## Child counts as cell sums -/

theorem childCardP_eq_sum_cell88 (hq : q.Prime)
    (X : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    {j k g h t : ℕ} (hh : h < q ^ k) :
    (X.filter (fun x => x.1.val % p ^ (j + 1) = g + t * p ^ j
      ∧ x.2.val % q ^ k = h)).card
    = ∑ w ∈ Finset.range q, cell88 X j k g h t w := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun x : ZMod (p ^ a) × ZMod (q ^ b) =>
      x.2.val % q ^ (k + 1) / q ^ k)
    (t := Finset.range q)
    (fun x _ => Finset.mem_range.mpr
      (mod_succ_decomp88 hq.pos).2)]
  apply Finset.sum_congr rfl
  intro w hw
  rw [Finset.mem_range] at hw
  unfold cell88
  congr 1
  ext x
  simp only [Finset.mem_filter, and_assoc]
  constructor
  · rintro ⟨hx, h1, h2, hdigit⟩
    refine ⟨hx, h1, ?_⟩
    have hdecomp := (mod_succ_decomp88 (ℓ := q) (j := k)
      (n := x.2.val) hq.pos).1
    rw [h2, hdigit] at hdecomp
    exact hdecomp
  · rintro ⟨hx, h1, h2⟩
    refine ⟨hx, h1, ?_, ?_⟩
    · have : x.2.val % q ^ k
          = (h + w * q ^ k) % q ^ k := by
        rw [← h2]
        exact (Nat.mod_mod_of_dvd _ (pow_dvd_pow q (Nat.le_succ k))).symm
      rw [this, mod_child88 hh]
    · rw [h2, Nat.mul_comm w (q ^ k),
        Nat.add_mul_div_left _ _ (pow_pos hq.pos k),
        Nat.div_eq_of_lt hh, zero_add]

theorem childCardQ_eq_sum_cell88 (hp : p.Prime)
    (X : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    {j k g h w : ℕ} (hg : g < p ^ j) :
    (X.filter (fun x => x.1.val % p ^ j = g
      ∧ x.2.val % q ^ (k + 1) = h + w * q ^ k)).card
    = ∑ t ∈ Finset.range p, cell88 X j k g h t w := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun x : ZMod (p ^ a) × ZMod (q ^ b) =>
      x.1.val % p ^ (j + 1) / p ^ j)
    (t := Finset.range p)
    (fun x _ => Finset.mem_range.mpr
      (mod_succ_decomp88 hp.pos).2)]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.mem_range] at ht
  unfold cell88
  congr 1
  ext x
  simp only [Finset.mem_filter, and_assoc]
  constructor
  · rintro ⟨hx, h1, h2, hdigit⟩
    refine ⟨hx, ?_, h2⟩
    have hdecomp := (mod_succ_decomp88 (ℓ := p) (j := j)
      (n := x.1.val) hp.pos).1
    rw [h1, hdigit] at hdecomp
    exact hdecomp
  · rintro ⟨hx, h1, h2⟩
    refine ⟨hx, ?_, h2, ?_⟩
    · have : x.1.val % p ^ j
          = (g + t * p ^ j) % p ^ j := by
        rw [← h1]
        exact (Nat.mod_mod_of_dvd _ (pow_dvd_pow p (Nat.le_succ j))).symm
      rw [this, mod_child88 hg]
    · rw [h1, Nat.mul_comm t (p ^ j),
        Nat.add_mul_div_left _ _ (pow_pos hp.pos j),
        Nat.div_eq_of_lt hg, zero_add]

/-! ## Lemma 9.2 ingredients: rectangle and cross -/

/-- **Rectangle**: `B[p^(j+1) q^(k+1)] = 0` makes every class
child-count table additive (85D2 mixed-zero rectangle, the
compiled Lam–Leung-type table lemma). -/
theorem cell_rectangle88 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {B : Finset (ZMod (p ^ a) × ZMod (q ^ b))} {j k : ℕ}
    (hj : j < a) (hk : k < b)
    (hB : Paqbr87A2.mask87 B (j + 1) (k + 1) = 0)
    {g h : ℕ} (hg : g < p ^ j) (hh : h < q ^ k)
    {t t' w w' : ℕ} (ht : t < p) (ht' : t' < p)
    (hw : w < q) (hw' : w' < q) :
    cell88 B j k g h t w + cell88 B j k g h t' w'
      = cell88 B j k g h t w' + cell88 B j k g h t' w := by
  have hzero : Paqbr83C3.fourier2 B
      (((p ^ (a - (j + 1)) * 1 : ℕ) : ZMod (p ^ a)),
        ((q ^ (b - (k + 1)) * 1 : ℕ) : ZMod (q ^ b))) = 0 := by
    simpa [Paqbr87A2.mask87, Paqbr87A2.freq87] using hB
  have h := Paqbr85D2.rectangle_eq_of_fourier2_mixed_zero85D2
    hp hq hpq (s := j + 1) (t := k + 1) (by omega) (by omega)
    (by omega) (by omega) B 1 1 (Nat.coprime_one_left p)
    (Nat.coprime_one_left q) hzero (g := g) (h := h)
    (by simpa using hg) (by simpa using hh) ht ht' hw hw'
  simpa [cell88] using h

/-- **Cross condition**: `A[p^(a-j) q^(b-k)] ≠ 0` (i.e.
`A[N/d] ≠ 0` for `d = p^j q^k`) forbids two occupied cells of
one class in distinct `p`-children and distinct `q`-children,
by (1.1) applied to the difference of the two points, which
has exact levels `(a-j, b-k)`. -/
theorem cell_cross88 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B) {j k : ℕ}
    (hj : j < a) (hk : k < b)
    (hA : Paqbr87A2.mask87 A (a - j) (b - k) ≠ 0)
    {g h : ℕ} (hg : g < p ^ j) (hh : h < q ^ k)
    {t t' w w' : ℕ} (ht : t < p) (ht' : t' < p)
    (hw : w < q) (hw' : w' < q)
    (hpos : cell88 B j k g h t w ≠ 0)
    (hpos' : cell88 B j k g h t' w' ≠ 0) :
    t = t' ∨ w = w' := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨htne, hwne⟩ := hcon
  obtain ⟨x, hx⟩ := Finset.card_pos.mp
    (Nat.pos_of_ne_zero hpos)
  obtain ⟨y, hy⟩ := Finset.card_pos.mp
    (Nat.pos_of_ne_zero hpos')
  rw [Finset.mem_filter] at hx hy
  obtain ⟨hxB, hx1, hx2⟩ := hx
  obtain ⟨hyB, hy1, hy2⟩ := hy
  have hx1mod : x.1.val % p ^ j = g := by
    have : x.1.val % p ^ j = (g + t * p ^ j) % p ^ j := by
      rw [← hx1]
      exact (Nat.mod_mod_of_dvd _ (pow_dvd_pow p (Nat.le_succ j))).symm
    rw [this, mod_child88 hg]
  have hy1mod : y.1.val % p ^ j = g := by
    have : y.1.val % p ^ j = (g + t' * p ^ j) % p ^ j := by
      rw [← hy1]
      exact (Nat.mod_mod_of_dvd _ (pow_dvd_pow p (Nat.le_succ j))).symm
    rw [this, mod_child88 hg]
  have hx2mod : x.2.val % q ^ k = h := by
    have : x.2.val % q ^ k = (h + w * q ^ k) % q ^ k := by
      rw [← hx2]
      exact (Nat.mod_mod_of_dvd _ (pow_dvd_pow q (Nat.le_succ k))).symm
    rw [this, mod_child88 hh]
  have hy2mod : y.2.val % q ^ k = h := by
    have : y.2.val % q ^ k = (h + w' * q ^ k) % q ^ k := by
      rw [← hy2]
      exact (Nat.mod_mod_of_dvd _ (pow_dvd_pow q (Nat.le_succ k))).symm
    rw [this, mod_child88 hh]
  obtain ⟨u, hu, hdiff1⟩ := exists_coprime_mul_sub88 hp hj
    (x := y.1) (y := x.1) (by rw [hy1mod, hx1mod])
    (by rw [hy1, hx1]
        exact fun he => htne (child_inj88 hp.pos hg ht ht' he.symm))
  obtain ⟨v, hv, hdiff2⟩ := exists_coprime_mul_sub88 hq hk
    (x := y.2) (y := x.2) (by rw [hy2mod, hx2mod])
    (by rw [hy2, hx2]
        exact fun he => hwne (child_inj88 hq.pos hh hw hw' he.symm))
  have hxy : x ≠ y := by
    intro he
    apply htne
    apply child_inj88 hp.pos hg ht ht'
    rw [← hx1, ← hy1, he]
  apply hA
  apply Paqbr87A2.mask87_eq_zero_of_diff87 hp hq hpq ha hb hspec
    hxB hyB hxy hu hv
  apply Prod.ext
  · show y.1 - x.1 = ((p ^ (a - (a - j)) * u : ℕ) : ZMod (p ^ a))
    rw [Nat.sub_sub_self hj.le]
    exact hdiff1
  · show y.2 - x.2 = ((q ^ (b - (b - k)) * v : ℕ) : ZMod (q ^ b))
    rw [Nat.sub_sub_self hk.le]
    exact hdiff2


/-! ## Mask vanishing from equidistribution -/

theorem prim_pow88 {ℓ a s : ℕ} [NeZero (ℓ ^ a)] (hℓ : ℓ.Prime)
    (hs : s ≤ a) :
    IsPrimitiveRoot ((ZMod.stdAddChar (1 : ZMod (ℓ ^ a)))
      ^ (ℓ ^ (a - s))) (ℓ ^ s) := by
  apply IsPrimitiveRoot.pow (pow_pos hℓ.pos a)
    Paqbr84C1.isPrimitiveRoot_stdAddChar_one
  rw [← pow_add, Nat.sub_add_cancel hs]

theorem stdAddChar_mul_pow_cast88 {ℓ a s : ℕ} [NeZero (ℓ ^ a)]
    (hs : s ≤ a) (x : ZMod (ℓ ^ a)) :
    ZMod.stdAddChar (x * ((ℓ ^ (a - s) : ℕ) : ZMod (ℓ ^ a)))
      = ((ZMod.stdAddChar (1 : ZMod (ℓ ^ a))) ^ (ℓ ^ (a - s)))
        ^ (x.val % ℓ ^ s) := by
  set ζ : ℂ := ZMod.stdAddChar (1 : ZMod (ℓ ^ a)) with hζdef
  have hprim : IsPrimitiveRoot ζ (ℓ ^ a) :=
    Paqbr84C1.isPrimitiveRoot_stdAddChar_one
  have harg : x * ((ℓ ^ (a - s) : ℕ) : ZMod (ℓ ^ a))
      = ((ℓ ^ (a - s) * x.val : ℕ) : ZMod (ℓ ^ a)) := by
    nth_rewrite 1 [← ZMod.natCast_zmod_val x]
    rw [← Nat.cast_mul, Nat.mul_comm]
  rw [harg, Paqbr84C1.stdAddChar_natCast, ← hζdef]
  have h1 : x.val = x.val % ℓ ^ s + ℓ ^ s * (x.val / ℓ ^ s) :=
    (Nat.mod_add_div _ _).symm
  have h2 : ℓ ^ (a - s) * ℓ ^ s = ℓ ^ a := by
    rw [← pow_add, Nat.sub_add_cancel hs]
  have hexp : ℓ ^ (a - s) * x.val
      = ℓ ^ (a - s) * (x.val % ℓ ^ s) + (x.val / ℓ ^ s) * ℓ ^ a := by
    nth_rewrite 1 [h1]
    rw [mul_add]
    congr 1
    rw [← mul_assoc, h2, Nat.mul_comm]
  rw [hexp, pow_add]
  have hkill : ζ ^ ((x.val / ℓ ^ s) * ℓ ^ a) = 1 := by
    rw [Nat.mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
  rw [hkill, mul_one, pow_mul]

/-- Abstract fiber-sum vanishing: if the phase on each fiber
`(g, h, t)` is `c g h * ω^t`, fiber cardinalities are
independent of `t`, and `∑_{t<R} ω^t = 0`, the total phase
sum vanishes. -/
theorem sum_eq_zero_of_fiber_const88 {α : Type*} [DecidableEq α]
    (X : Finset α) (key : α → ℕ × ℕ × ℕ) (phase : α → ℂ)
    (c : ℕ → ℕ → ℂ) (ω : ℂ) {P Q R : ℕ}
    (hkey : ∀ x ∈ X, (key x).1 < P ∧ (key x).2.1 < Q
      ∧ (key x).2.2 < R)
    (hphase : ∀ x ∈ X,
      phase x = c (key x).1 (key x).2.1 * ω ^ (key x).2.2)
    (hcard : ∀ g h t : ℕ, g < P → h < Q → t < R →
      (X.filter (fun x => key x = (g, h, t))).card
        = (X.filter (fun x => key x = (g, h, 0))).card)
    (hω : ∑ t ∈ Finset.range R, ω ^ t = 0) :
    ∑ x ∈ X, phase x = 0 := by
  classical
  rw [Finset.sum_congr rfl (fun x hx => hphase x hx),
    ← Finset.sum_fiberwise_of_maps_to (g := key)
      (t := Finset.range P ×ˢ Finset.range Q ×ˢ Finset.range R)
      (fun x hx => by
        obtain ⟨h1, h2, h3⟩ := hkey x hx
        simp [Finset.mem_product, h1, h2, h3]),
    Finset.sum_product]
  apply Finset.sum_eq_zero
  intro g hg
  rw [Finset.mem_range] at hg
  rw [Finset.sum_product]
  apply Finset.sum_eq_zero
  intro h hh
  rw [Finset.mem_range] at hh
  have hinner : ∀ t ∈ Finset.range R,
      (∑ x ∈ X.filter (fun x => key x = (g, h, t)),
        c (key x).1 (key x).2.1 * ω ^ (key x).2.2)
      = ((X.filter (fun x => key x = (g, h, 0))).card : ℂ)
        * (c g h * ω ^ t) := by
    intro t ht
    rw [Finset.mem_range] at ht
    calc (∑ x ∈ X.filter (fun x => key x = (g, h, t)),
          c (key x).1 (key x).2.1 * ω ^ (key x).2.2)
        = ∑ _x ∈ X.filter (fun x => key x = (g, h, t)),
          c g h * ω ^ t :=
        Finset.sum_congr rfl (fun x hx => by
          rw [Finset.mem_filter] at hx
          rw [hx.2])
      _ = ((X.filter (fun x => key x = (g, h, 0))).card : ℂ)
          * (c g h * ω ^ t) := by
        rw [Finset.sum_const, hcard g h t hg hh ht, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum,
    ← Finset.mul_sum, hω, mul_zero, mul_zero]

theorem fiberP_card88 (hp : p.Prime)
    (B : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    {j k g h t : ℕ} (hg : g < p ^ j) :
    (B.filter (fun x => (x.1.val % p ^ j, x.2.val % q ^ k,
        x.1.val % p ^ (j + 1) / p ^ j) = (g, h, t))).card
    = (B.filter (fun x => x.1.val % p ^ (j + 1) = g + t * p ^ j
        ∧ x.2.val % q ^ k = h)).card := by
  classical
  congr 1
  ext x
  simp only [Finset.mem_filter, Prod.mk.injEq, and_assoc]
  constructor
  · rintro ⟨hx, h1, h2, h3⟩
    refine ⟨hx, ?_, h2⟩
    have hdecomp := (mod_succ_decomp88 (ℓ := p) (j := j)
      (n := x.1.val) hp.pos).1
    rw [h1, h3] at hdecomp
    exact hdecomp
  · rintro ⟨hx, h1, h2⟩
    refine ⟨hx, ?_, h2, ?_⟩
    · have : x.1.val % p ^ j = (g + t * p ^ j) % p ^ j := by
        rw [← h1]
        exact (Nat.mod_mod_of_dvd _
          (pow_dvd_pow p (Nat.le_succ j))).symm
      rw [this, mod_child88 hg]
    · rw [h1, Nat.mul_comm t (p ^ j),
        Nat.add_mul_div_left _ _ (pow_pos hp.pos j),
        Nat.div_eq_of_lt hg, zero_add]

theorem fiberQ_card88 (hq : q.Prime)
    (B : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    {j k g h w : ℕ} (hh : h < q ^ k) :
    (B.filter (fun x => (x.1.val % p ^ j, x.2.val % q ^ k,
        x.2.val % q ^ (k + 1) / q ^ k) = (g, h, w))).card
    = (B.filter (fun x => x.1.val % p ^ j = g
        ∧ x.2.val % q ^ (k + 1) = h + w * q ^ k)).card := by
  classical
  congr 1
  ext x
  simp only [Finset.mem_filter, Prod.mk.injEq, and_assoc]
  constructor
  · rintro ⟨hx, h1, h2, h3⟩
    refine ⟨hx, h1, ?_⟩
    have hdecomp := (mod_succ_decomp88 (ℓ := q) (j := k)
      (n := x.2.val) hq.pos).1
    rw [h2, h3] at hdecomp
    exact hdecomp
  · rintro ⟨hx, h1, h2⟩
    refine ⟨hx, h1, ?_, ?_⟩
    · have : x.2.val % q ^ k = (h + w * q ^ k) % q ^ k := by
        rw [← h2]
        exact (Nat.mod_mod_of_dvd _
          (pow_dvd_pow q (Nat.le_succ k))).symm
      rw [this, mod_child88 hh]
    · rw [h2, Nat.mul_comm w (q ^ k),
        Nat.add_mul_div_left _ _ (pow_pos hq.pos k),
        Nat.div_eq_of_lt hh, zero_add]

/-- If every class mod `p^j q^k` is equidistributed mod
`p^(j+1) q^k`, then `B[p^(j+1) q^k] = 0`.  (Contrapositive
form of "absorption occurs somewhere" in Lemma 9.2.) -/
theorem mask87_eq_zero_of_equidistP88 (hp : p.Prime)
    (hq : q.Prime) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {B : Finset (ZMod (p ^ a) × ZMod (q ^ b))} {j k : ℕ}
    (hj : j < a) (hk : k ≤ b)
    (heq : ∀ g h : ℕ, g < p ^ j → h < q ^ k →
      EquidistP88 B j k g h) :
    Paqbr87A2.mask87 B (j + 1) k = 0 := by
  classical
  set α : ℂ := (ZMod.stdAddChar (1 : ZMod (p ^ a)))
    ^ (p ^ (a - (j + 1))) with hαdef
  set β : ℂ := (ZMod.stdAddChar (1 : ZMod (q ^ b)))
    ^ (q ^ (b - k)) with hβdef
  unfold Paqbr87A2.mask87 Paqbr83C3.fourier2
  apply sum_eq_zero_of_fiber_const88 B
    (fun x => (x.1.val % p ^ j, x.2.val % q ^ k,
      x.1.val % p ^ (j + 1) / p ^ j))
    (fun x => Paqbr83C3.char2 x
      (Paqbr87A2.freq87 (p := p) (q := q) (a := a) (b := b)
        (j + 1) k))
    (fun g h => α ^ g * β ^ h) (α ^ (p ^ j))
  · intro x _
    exact ⟨Nat.mod_lt _ (pow_pos hp.pos j),
      Nat.mod_lt _ (pow_pos hq.pos k),
      (mod_succ_decomp88 hp.pos).2⟩
  · intro x _
    have hphase : Paqbr83C3.char2 x
          (Paqbr87A2.freq87 (p := p) (q := q) (a := a) (b := b)
            (j + 1) k)
        = α ^ (x.1.val % p ^ (j + 1)) * β ^ (x.2.val % q ^ k) := by
      unfold Paqbr83C3.char2 Paqbr87A2.freq87
      rw [stdAddChar_mul_pow_cast88 (by omega : j + 1 ≤ a),
        stdAddChar_mul_pow_cast88 hk]
    rw [hphase]
    conv_lhs => rw [(mod_succ_decomp88 (ℓ := p) (j := j)
      (n := x.1.val) hp.pos).1]
    rw [pow_add, pow_mul]
    ring
  · intro g h t hg hh ht
    rw [fiberP_card88 hp B hg, fiberP_card88 hp B hg]
    exact heq g h hg hh t 0 ht hp.pos
  · have hω : α ^ (p ^ j)
        = (ZMod.stdAddChar (1 : ZMod (p ^ a))) ^ (p ^ (a - 1)) := by
      rw [hαdef, ← pow_mul, ← pow_add]
      congr 2
      have : a - (j + 1) + j = a - 1 := by omega
      rw [this]
    rw [hω]
    have hprim := prim_pow88 (ℓ := p) (a := a) (s := 1) hp
      (by omega)
    rw [pow_one] at hprim
    exact hprim.geom_sum_eq_zero (by have := hp.two_le; omega)

/-- If every class mod `p^j q^k` is equidistributed mod
`p^j q^(k+1)`, then `B[p^j q^(k+1)] = 0`. -/
theorem mask87_eq_zero_of_equidistQ88 (hp : p.Prime)
    (hq : q.Prime) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {B : Finset (ZMod (p ^ a) × ZMod (q ^ b))} {j k : ℕ}
    (hj : j ≤ a) (hk : k < b)
    (heq : ∀ g h : ℕ, g < p ^ j → h < q ^ k →
      EquidistQ88 B j k g h) :
    Paqbr87A2.mask87 B j (k + 1) = 0 := by
  classical
  set α : ℂ := (ZMod.stdAddChar (1 : ZMod (p ^ a)))
    ^ (p ^ (a - j)) with hαdef
  set β : ℂ := (ZMod.stdAddChar (1 : ZMod (q ^ b)))
    ^ (q ^ (b - (k + 1))) with hβdef
  unfold Paqbr87A2.mask87 Paqbr83C3.fourier2
  apply sum_eq_zero_of_fiber_const88 B
    (fun x => (x.1.val % p ^ j, x.2.val % q ^ k,
      x.2.val % q ^ (k + 1) / q ^ k))
    (fun x => Paqbr83C3.char2 x
      (Paqbr87A2.freq87 (p := p) (q := q) (a := a) (b := b)
        j (k + 1)))
    (fun g h => α ^ g * β ^ h) (β ^ (q ^ k))
  · intro x _
    exact ⟨Nat.mod_lt _ (pow_pos hp.pos j),
      Nat.mod_lt _ (pow_pos hq.pos k),
      (mod_succ_decomp88 hq.pos).2⟩
  · intro x _
    have hphase : Paqbr83C3.char2 x
          (Paqbr87A2.freq87 (p := p) (q := q) (a := a) (b := b)
            j (k + 1))
        = α ^ (x.1.val % p ^ j) * β ^ (x.2.val % q ^ (k + 1)) := by
      unfold Paqbr83C3.char2 Paqbr87A2.freq87
      rw [stdAddChar_mul_pow_cast88 hj,
        stdAddChar_mul_pow_cast88 (by omega : k + 1 ≤ b)]
    rw [hphase]
    conv_lhs => rw [(mod_succ_decomp88 (ℓ := q) (j := k)
      (n := x.2.val) hq.pos).1]
    rw [pow_add, pow_mul]
    ring
  · intro g h w hg hh hw
    rw [fiberQ_card88 hq B hh, fiberQ_card88 hq B hh]
    exact heq g h hg hh w 0 hw hq.pos
  · have hω : β ^ (q ^ k)
        = (ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ (q ^ (b - 1)) := by
      rw [hβdef, ← pow_mul, ← pow_add]
      congr 2
      have : b - (k + 1) + k = b - 1 := by omega
      rw [this]
    rw [hω]
    have hprim := prim_pow88 (ℓ := q) (a := b) (s := 1) hq
      (by omega)
    rw [pow_one] at hprim
    exact hprim.geom_sum_eq_zero (by have := hq.two_le; omega)

/-! ## Malikiosis Lemma 9.2 -/

theorem absorbedP_of_table88 (hp : p.Prime) (hq : q.Prime)
    {B : Finset (ZMod (p ^ a) × ZMod (q ^ b))} {j k g h t₀ : ℕ}
    (ht₀ : t₀ < p)
    (hcell : ∀ t : ℕ, t < p → t ≠ t₀ → ∀ w : ℕ, w < q →
      cell88 B j k g h t w = 0) :
    AbsorbedP88 B j k g h := by
  classical
  refine ⟨t₀, ht₀, fun x hxB hx1 hx2 => ?_⟩
  set t := x.1.val % p ^ (j + 1) / p ^ j with htdef
  set w := x.2.val % q ^ (k + 1) / q ^ k with hwdef
  have ht : t < p := (mod_succ_decomp88 hp.pos).2
  have hw : w < q := (mod_succ_decomp88 hq.pos).2
  have hdecomp1 : x.1.val % p ^ (j + 1) = g + t * p ^ j := by
    have h := (mod_succ_decomp88 (ℓ := p) (j := j)
      (n := x.1.val) hp.pos).1
    rw [hx1] at h
    exact h
  have hdecomp2 : x.2.val % q ^ (k + 1) = h + w * q ^ k := by
    have h := (mod_succ_decomp88 (ℓ := q) (j := k)
      (n := x.2.val) hq.pos).1
    rw [hx2] at h
    exact h
  have hmem : x ∈ B.filter (fun x =>
        x.1.val % p ^ (j + 1) = g + t * p ^ j
        ∧ x.2.val % q ^ (k + 1) = h + w * q ^ k) :=
    Finset.mem_filter.mpr ⟨hxB, hdecomp1, hdecomp2⟩
  have hpos : cell88 B j k g h t w ≠ 0 :=
    Nat.pos_iff_ne_zero.mp (Finset.card_pos.mpr ⟨x, hmem⟩)
  have hteq : t = t₀ := by
    by_contra hne
    exact hpos (hcell t ht hne w hw)
  rw [hdecomp1, hteq]

theorem absorbedQ_of_table88 (hp : p.Prime) (hq : q.Prime)
    {B : Finset (ZMod (p ^ a) × ZMod (q ^ b))} {j k g h w₀ : ℕ}
    (hw₀ : w₀ < q)
    (hcell : ∀ w : ℕ, w < q → w ≠ w₀ → ∀ t : ℕ, t < p →
      cell88 B j k g h t w = 0) :
    AbsorbedQ88 B j k g h := by
  classical
  refine ⟨w₀, hw₀, fun x hxB hx1 hx2 => ?_⟩
  set t := x.1.val % p ^ (j + 1) / p ^ j with htdef
  set w := x.2.val % q ^ (k + 1) / q ^ k with hwdef
  have ht : t < p := (mod_succ_decomp88 hp.pos).2
  have hw : w < q := (mod_succ_decomp88 hq.pos).2
  have hdecomp1 : x.1.val % p ^ (j + 1) = g + t * p ^ j := by
    have h := (mod_succ_decomp88 (ℓ := p) (j := j)
      (n := x.1.val) hp.pos).1
    rw [hx1] at h
    exact h
  have hdecomp2 : x.2.val % q ^ (k + 1) = h + w * q ^ k := by
    have h := (mod_succ_decomp88 (ℓ := q) (j := k)
      (n := x.2.val) hq.pos).1
    rw [hx2] at h
    exact h
  have hmem : x ∈ B.filter (fun x =>
        x.1.val % p ^ (j + 1) = g + t * p ^ j
        ∧ x.2.val % q ^ (k + 1) = h + w * q ^ k) :=
    Finset.mem_filter.mpr ⟨hxB, hdecomp1, hdecomp2⟩
  have hpos : cell88 B j k g h t w ≠ 0 :=
    Nat.pos_iff_ne_zero.mp (Finset.card_pos.mpr ⟨x, hmem⟩)
  have hweq : w = w₀ := by
    by_contra hne
    exact hpos (hcell w hw hne t ht)
  rw [hdecomp2, hweq]

/-- **Malikiosis Lemma 9.2, `p`-axis form**: `(A, B)` spectral,
`d = p^j q^k ∣ N/(pq)` (`j < a`, `k < b`),
`A[N/d] = A[p^(a-j) q^(b-k)] ≠ 0`, `B[pd] = B[p^(j+1) q^k] ≠ 0`,
`B[pqd] = B[p^(j+1) q^(k+1)] = 0`.  Then each class
`B_i mod d` is absorbed or equidistributed mod `pd`, and
absorption occurs for at least one nonempty class. -/
theorem malikiosis9_2_P88 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B) {j k : ℕ}
    (hj : j < a) (hk : k < b)
    (hA : Paqbr87A2.mask87 A (a - j) (b - k) ≠ 0)
    (hBpd : Paqbr87A2.mask87 B (j + 1) k ≠ 0)
    (hBpq : Paqbr87A2.mask87 B (j + 1) (k + 1) = 0) :
    (∀ g h : ℕ, g < p ^ j → h < q ^ k →
      AbsorbedP88 B j k g h ∨ EquidistP88 B j k g h)
    ∧ ∃ g h : ℕ, g < p ^ j ∧ h < q ^ k
      ∧ AbsorbedP88 B j k g h
      ∧ ∃ x ∈ B, x.1.val % p ^ j = g ∧ x.2.val % q ^ k = h := by
  classical
  have hdich : ∀ g h : ℕ, g < p ^ j → h < q ^ k →
      AbsorbedP88 B j k g h ∨ EquidistP88 B j k g h := by
    intro g h hg hh
    rcases absorbed_or_equidist_table88 hp.pos hq.one_lt
        (cell88 B j k g h)
        (fun t t' w w' ht ht' hw hw' =>
          cell_rectangle88 hp hq hpq ha hb hj hk hBpq hg hh
            ht ht' hw hw')
        (fun t t' w w' ht ht' hw hw' hpos hpos' =>
          cell_cross88 hp hq hpq ha hb hspec hj hk hA hg hh
            ht ht' hw hw' hpos hpos') with habs | heq
    · obtain ⟨t₀, ht₀, hcell⟩ := habs
      exact Or.inl (absorbedP_of_table88 hp hq ht₀ hcell)
    · right
      intro t t' ht ht'
      rw [childCardP_eq_sum_cell88 hq B hh,
        childCardP_eq_sum_cell88 hq B hh]
      exact heq t t' ht ht'
  refine ⟨hdich, ?_⟩
  by_contra hex
  push Not at hex
  apply hBpd
  apply mask87_eq_zero_of_equidistP88 hp hq ha hb hj hk.le
  intro g h hg hh
  rcases hdich g h hg hh with habs | heq
  · -- Absorbed class must be empty, hence equidistributed.
    intro t t' ht ht'
    have hempty : ∀ s : ℕ,
        (B.filter (fun x => x.1.val % p ^ (j + 1) = g + s * p ^ j
          ∧ x.2.val % q ^ k = h)).card = 0 := by
      intro s
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [Finset.mem_filter] at hx
      obtain ⟨hxB, hx1, hx2⟩ := hx
      have hx1mod : x.1.val % p ^ j = g := by
        have : x.1.val % p ^ j = (g + s * p ^ j) % p ^ j := by
          rw [← hx1]
          exact (Nat.mod_mod_of_dvd _
            (pow_dvd_pow p (Nat.le_succ j))).symm
        rw [this, mod_child88 hg]
      exact hex g h hg hh habs x hxB hx1mod hx2
    rw [hempty t, hempty t']
  · exact heq

/-- **Malikiosis Lemma 9.2, `q`-axis form**: `A[N/d] ≠ 0`,
`B[qd] = B[p^j q^(k+1)] ≠ 0`, `B[pqd] = 0` imply each class
`B_i mod d` is absorbed or equidistributed mod `qd`, with
absorption at some nonempty class. -/
theorem malikiosis9_2_Q88 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B) {j k : ℕ}
    (hj : j < a) (hk : k < b)
    (hA : Paqbr87A2.mask87 A (a - j) (b - k) ≠ 0)
    (hBqd : Paqbr87A2.mask87 B j (k + 1) ≠ 0)
    (hBpq : Paqbr87A2.mask87 B (j + 1) (k + 1) = 0) :
    (∀ g h : ℕ, g < p ^ j → h < q ^ k →
      AbsorbedQ88 B j k g h ∨ EquidistQ88 B j k g h)
    ∧ ∃ g h : ℕ, g < p ^ j ∧ h < q ^ k
      ∧ AbsorbedQ88 B j k g h
      ∧ ∃ x ∈ B, x.1.val % p ^ j = g ∧ x.2.val % q ^ k = h := by
  classical
  have hdich : ∀ g h : ℕ, g < p ^ j → h < q ^ k →
      AbsorbedQ88 B j k g h ∨ EquidistQ88 B j k g h := by
    intro g h hg hh
    rcases absorbed_or_equidist_table88 hq.pos hp.one_lt
        (fun w t => cell88 B j k g h t w)
        (fun w w' t t' hw hw' ht ht' => by
          have h := cell_rectangle88 hp hq hpq ha hb hj hk hBpq
            hg hh ht ht' hw hw'
          omega)
        (fun w w' t t' hw hw' ht ht' hpos hpos' => by
          rcases cell_cross88 hp hq hpq ha hb hspec hj hk hA
              hg hh ht ht' hw hw' hpos hpos' with h | h
          · exact Or.inr h
          · exact Or.inl h) with habs | heq
    · obtain ⟨w₀, hw₀, hcell⟩ := habs
      exact Or.inl (absorbedQ_of_table88 hp hq hw₀
        (fun w hw hwne t ht => hcell w hw hwne t ht))
    · right
      intro w w' hw hw'
      rw [childCardQ_eq_sum_cell88 hp B hg,
        childCardQ_eq_sum_cell88 hp B hg]
      exact heq w w' hw hw'
  refine ⟨hdich, ?_⟩
  by_contra hex
  push Not at hex
  apply hBqd
  apply mask87_eq_zero_of_equidistQ88 hp hq ha hb hj.le hk
  intro g h hg hh
  rcases hdich g h hg hh with habs | heq
  · intro w w' hw hw'
    have hempty : ∀ s : ℕ,
        (B.filter (fun x => x.1.val % p ^ j = g
          ∧ x.2.val % q ^ (k + 1) = h + s * q ^ k)).card = 0 := by
      intro s
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [Finset.mem_filter] at hx
      obtain ⟨hxB, hx1, hx2⟩ := hx
      have hx2mod : x.2.val % q ^ k = h := by
        have : x.2.val % q ^ k = (h + s * q ^ k) % q ^ k := by
          rw [← hx2]
          exact (Nat.mod_mod_of_dvd _
            (pow_dvd_pow q (Nat.le_succ k))).symm
        rw [this, mod_child88 hh]
      exact hex g h hg hh habs x hxB hx1 hx2mod
    rw [hempty w, hempty w']
  · exact heq


/-! ## Lemma 9.3/9.6 ingredients -/

/-- One-sided orthogonality plus equal cardinalities gives a
spectral pair (Gram matrix argument, via 84B2). -/
theorem spectralPair2_of_one_sided88
    {X Y : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hcard : X.card = Y.card)
    (horth : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z →
      ∑ x ∈ X, star (Paqbr83C3.char2 x y)
        * Paqbr83C3.char2 x z = 0) :
    Paqbr83C3.SpectralPair2 X Y := by
  classical
  by_cases hX0 : X.card = 0
  · have hX : X = ∅ := Finset.card_eq_zero.mp hX0
    have hY : Y = ∅ :=
      Finset.card_eq_zero.mp (by rw [← hcard]; exact hX0)
    refine ⟨hcard, ?_, ?_⟩ <;> simp [hX, hY]
  · set mm := X.card with hmm
    have hmmpos : 0 < mm := Nat.pos_of_ne_zero hX0
    set eX : Fin mm ≃ ↥X := (Finset.equivFin X).symm with heX
    set eY : Fin mm ≃ ↥Y :=
      (Equiv.cast (congrArg Fin hcard)).trans
        (Finset.equivFin Y).symm with heY
    set M : Matrix (Fin mm) (Fin mm) ℂ :=
      Matrix.of fun i j =>
        Paqbr83C3.char2 (eX i : ZMod (p ^ a) × ZMod (q ^ b))
          (eY j : ZMod (p ^ a) × ZMod (q ^ b)) with hM
    have hsumX : ∀ f : ZMod (p ^ a) × ZMod (q ^ b) → ℂ,
        ∑ k : Fin mm, f (eX k : ZMod (p ^ a) × ZMod (q ^ b))
          = ∑ x ∈ X, f x := by
      intro f
      rw [← Finset.sum_coe_sort X f]
      exact Equiv.sum_comp eX (fun x : ↥X => f x)
    have hgramCol : Mᴴ * M = (mm : ℂ) • 1 := by
      ext i j
      rw [Matrix.mul_apply]
      have hterm : ∀ k : Fin mm,
          (Mᴴ) i k * M k j
            = star (Paqbr83C3.char2
                (eX k : ZMod (p ^ a) × ZMod (q ^ b))
                (eY i : ZMod (p ^ a) × ZMod (q ^ b)))
              * Paqbr83C3.char2
                (eX k : ZMod (p ^ a) × ZMod (q ^ b))
                (eY j : ZMod (p ^ a) × ZMod (q ^ b)) := by
        intro k
        simp [hM, Matrix.conjTranspose_apply]
      rw [Finset.sum_congr rfl (fun k _ => hterm k),
        hsumX (fun x => star (Paqbr83C3.char2 x
          (eY i : ZMod (p ^ a) × ZMod (q ^ b)))
          * Paqbr83C3.char2 x
            (eY j : ZMod (p ^ a) × ZMod (q ^ b)))]
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_congr rfl (fun x _ =>
          Paqbr86C1.star_mul_self_char2_86C1 x
            (eY i : ZMod (p ^ a) × ZMod (q ^ b)))]
        simp [Matrix.smul_apply, Matrix.one_apply, hmm]
      · have hne : (eY i : ZMod (p ^ a) × ZMod (q ^ b))
            ≠ (eY j : ZMod (p ^ a) × ZMod (q ^ b)) := by
          intro he
          apply hij
          have := congrArg eY.symm (Subtype.ext he)
          simpa using this
        rw [horth _ (eY i).2 _ (eY j).2 hne]
        simp [Matrix.smul_apply, Matrix.one_apply, hij]
    have hgramRow : M * Mᴴ = (mm : ℂ) • 1 := by
      have hmmC : (mm : ℂ) ≠ 0 := by exact_mod_cast hmmpos.ne'
      have hNM : ((mm : ℂ)⁻¹ • Mᴴ) * M = 1 := by
        rw [Matrix.smul_mul, hgramCol, smul_smul,
          inv_mul_cancel₀ hmmC, one_smul]
      have hMN : M * ((mm : ℂ)⁻¹ • Mᴴ) = 1 :=
        mul_eq_one_comm.mp hNM
      calc M * Mᴴ = (mm : ℂ) • (M * ((mm : ℂ)⁻¹ • Mᴴ)) := by
            rw [Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hmmC,
              one_smul]
        _ = (mm : ℂ) • 1 := by rw [hMN]
    exact (Paqbr84B2.spectralPair2_of_gram84B2 eX eY M
      (fun i j => rfl) hgramRow hgramCol).1

/-- Tiling descent along a direct sumset: if `X ⊕ T` tiles
(with `X, T` direct), then `X` tiles (complement `T ⊕ D`). -/
theorem tilesWith_of_tilesWith_sumset88 {G : Type*}
    [AddCommGroup G] [DecidableEq G] {X T D : Finset G}
    (hinj : Set.InjOn (fun u : G × G => u.1 + u.2) ↑(X ×ˢ T))
    (h : Paqbr82D2.TilesWith (sumset88 X T) D) :
    ∃ D' : Finset G, Paqbr82D2.TilesWith X D' := by
  classical
  refine ⟨sumset88 T D, fun z => ?_⟩
  obtain ⟨⟨⟨a', ha'mem⟩, ⟨d, hdmem⟩⟩, ha, hu⟩ := h z
  obtain ⟨x, hx, t, ht, hxt⟩ := mem_sumset88.mp ha'mem
  refine ⟨⟨⟨x, hx⟩, ⟨t + d, mem_sumset88.mpr ⟨t, ht, d, hdmem,
    rfl⟩⟩⟩, ?_, ?_⟩
  · show x + (t + d) = z
    rw [← add_assoc, hxt]
    exact ha
  · rintro ⟨⟨x₁, hx₁⟩, ⟨e, hemem⟩⟩ hb
    obtain ⟨t₁, ht₁, d₁, hd₁, htd₁⟩ := mem_sumset88.mp hemem
    have hpair := hu ⟨⟨x₁ + t₁, mem_sumset88.mpr
      ⟨x₁, hx₁, t₁, ht₁, rfl⟩⟩, ⟨d₁, hd₁⟩⟩ (by
      show (x₁ + t₁) + d₁ = z
      rw [add_assoc, htd₁]
      exact hb)
    have h1 : x₁ + t₁ = a' := congrArg (fun u => u.1.val) hpair
    have h2 : d₁ = d := congrArg (fun u => u.2.val) hpair
    have hinjEq : (x₁, t₁) = (x, t) :=
      hinj (Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hx₁, ht₁⟩))
        (Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hx, ht⟩))
        (by show x₁ + t₁ = x + t; rw [h1, hxt])
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst hinjEq)
    · apply Subtype.ext
      show e = t + d
      have ht₁eq : t₁ = t := congrArg Prod.snd hinjEq
      rw [← htd₁, ht₁eq, h2]

/-- `(g + (d+t)ℓ^k) % ℓ^(k+1) = g + ((d+t) % ℓ)ℓ^k` for
`g < ℓ^k`. -/
theorem add_child_mod88 {ℓ k g d t : ℕ} (hℓ : 0 < ℓ)
    (hg : g < ℓ ^ k) :
    (g + (d + t) * ℓ ^ k) % ℓ ^ (k + 1)
      = g + ((d + t) % ℓ) * ℓ ^ k := by
  have hexp : g + (d + t) * ℓ ^ k
      = (g + ((d + t) % ℓ) * ℓ ^ k)
        + ℓ ^ (k + 1) * ((d + t) / ℓ) := by
    rw [pow_succ']
    nth_rewrite 1 [← Nat.mod_add_div (d + t) ℓ]
    ring
  rw [hexp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  have h1 : ((d + t) % ℓ) * ℓ ^ k ≤ (ℓ - 1) * ℓ ^ k :=
    Nat.mul_le_mul_right _ (by
      have := Nat.mod_lt (d + t) hℓ; omega)
  have h2 : ℓ ^ (k + 1) = ℓ * ℓ ^ k := pow_succ' ℓ k
  have hpos : 0 < ℓ ^ k := pow_pos hℓ k
  have h3 : (ℓ - 1) * ℓ ^ k + ℓ ^ k = ℓ * ℓ ^ k := by
    rw [Nat.sub_mul, one_mul,
      Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hℓ)]
  rw [h2]
  omega

/-- Extension steps for the spectrum shore at `p`-level `k`:
`{0, p^k, 2p^k, …, (p-1)p^k}` on the first axis
(Malikiosis Lemma 9.3, `Φ_{p^(k+1)}(X^{q^b})` in coordinates). -/
def extStepB88 (k : ℕ) : Finset (ZMod (p ^ a) × ZMod (q ^ b)) :=
  (Finset.range p).image
    (fun t => (((t * p ^ k : ℕ) : ZMod (p ^ a)), 0))

/-- Extension steps for the point shore at `p`-level `k`:
multiples of `p^(a-k-1)` on the first axis
(`Φ_{p^(a-k)}(X^{q^b})` in coordinates). -/
def extStepA88 (k : ℕ) : Finset (ZMod (p ^ a) × ZMod (q ^ b)) :=
  (Finset.range p).image
    (fun t => (((t * p ^ (a - k - 1) : ℕ) : ZMod (p ^ a)), 0))

theorem card_stepSet88 (hp : p.Prime) {e : ℕ} (he : e < a) :
    ((Finset.range p).image
      (fun t => (((t * p ^ e : ℕ) : ZMod (p ^ a)),
        (0 : ZMod (q ^ b))))).card = p := by
  classical
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro t ht t' ht' heq
  rw [Finset.mem_coe, Finset.mem_range] at ht ht'
  have h1 : ((t * p ^ e : ℕ) : ZMod (p ^ a))
      = ((t' * p ^ e : ℕ) : ZMod (p ^ a)) :=
    congrArg Prod.fst heq
  have hval : (t * p ^ e) % p ^ (e + 1)
      = (t' * p ^ e) % p ^ (e + 1) := by
    have h2 := congrArg (fun z : ZMod (p ^ a) => z.val % p ^ (e + 1)) h1
    rwa [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_mod_of_dvd _ (pow_dvd_pow p he),
      Nat.mod_mod_of_dvd _ (pow_dvd_pow p he)] at h2
  have hlt : ∀ s : ℕ, s < p → s * p ^ e < p ^ (e + 1) := by
    intro s hs
    calc s * p ^ e < p * p ^ e :=
          (Nat.mul_lt_mul_right (pow_pos hp.pos e)).mpr hs
      _ = p ^ (e + 1) := (pow_succ' p e).symm
  rw [Nat.mod_eq_of_lt (hlt t ht), Nat.mod_eq_of_lt (hlt t' ht')]
    at hval
  exact Nat.mul_right_cancel (pow_pos hp.pos e) hval

theorem card_sumset88 {G : Type*} [AddCommGroup G]
    [DecidableEq G] {X T : Finset G}
    (hinj : Set.InjOn (fun u : G × G => u.1 + u.2) ↑(X ×ˢ T)) :
    (sumset88 X T).card = X.card * T.card := by
  classical
  unfold sumset88
  rw [Finset.card_image_of_injOn hinj, Finset.card_product]

/-- Directness of `B ⊕ extStepB88 k` when every class of `B`
mod `p^k` is absorbed mod `p^(k+1)`. -/
theorem injOn_extStepB88 (hp : p.Prime) {k : ℕ} (hk : k < a)
    {B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (habs : ∀ u ∈ B, ∀ v ∈ B, u.1.val % p ^ k = v.1.val % p ^ k →
      u.1.val % p ^ (k + 1) = v.1.val % p ^ (k + 1)) :
    Set.InjOn (fun u : (ZMod (p ^ a) × ZMod (q ^ b))
        × (ZMod (p ^ a) × ZMod (q ^ b)) => u.1 + u.2)
      ↑(B ×ˢ extStepB88 (p := p) (q := q) (a := a) (b := b) k) := by
  classical
  rintro ⟨b, s⟩ hbs ⟨b', s'⟩ hb's' heq
  rw [Finset.mem_coe, Finset.mem_product] at hbs hb's'
  obtain ⟨hbB, hs⟩ := hbs
  obtain ⟨hb'B, hs'⟩ := hb's'
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp hs'
  rw [Finset.mem_range] at ht ht'
  have heq2 : b.2 = b'.2 := by
    have h := congrArg Prod.snd heq
    simpa using h
  have heq1 : b.1 + ((t * p ^ k : ℕ) : ZMod (p ^ a))
      = b'.1 + ((t' * p ^ k : ℕ) : ZMod (p ^ a)) :=
    congrArg Prod.fst heq
  have hmodk : b.1.val % p ^ k = b'.1.val % p ^ k := by
    have h := congrArg (fun z : ZMod (p ^ a) => z.val % p ^ k) heq1
    rw [val_add_natCast_mod88 (pow_dvd_pow p hk.le),
      val_add_natCast_mod88 (pow_dvd_pow p hk.le),
      Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at h
    exact h
  have hchild : b.1.val % p ^ (k + 1) = b'.1.val % p ^ (k + 1) :=
    habs b hbB b' hb'B hmodk
  have hmodk1 : (b.1.val + t * p ^ k) % p ^ (k + 1)
      = (b'.1.val + t' * p ^ k) % p ^ (k + 1) := by
    have h := congrArg (fun z : ZMod (p ^ a) => z.val % p ^ (k + 1))
      heq1
    rwa [val_add_natCast_mod88 (pow_dvd_pow p hk),
      val_add_natCast_mod88 (pow_dvd_pow p hk)] at h
  -- Digit decomposition of the common child class.
  set g := b.1.val % p ^ k with hgdef
  set d := b.1.val % p ^ (k + 1) / p ^ k with hddef
  have hg : g < p ^ k := Nat.mod_lt _ (pow_pos hp.pos k)
  have hd : d < p := (mod_succ_decomp88 hp.pos).2
  have hdecomp : b.1.val % p ^ (k + 1) = g + d * p ^ k :=
    (mod_succ_decomp88 (ℓ := p) (j := k) (n := b.1.val) hp.pos).1
  have hdecomp' : b'.1.val % p ^ (k + 1) = g + d * p ^ k := by
    rw [← hchild]; exact hdecomp
  have hleft : (b.1.val + t * p ^ k) % p ^ (k + 1)
      = g + ((d + t) % p) * p ^ k := by
    have h1 : (b.1.val + t * p ^ k) % p ^ (k + 1)
        = (g + (d + t) * p ^ k) % p ^ (k + 1) := by
      have hbound : g + d * p ^ k < p ^ (k + 1) := by
        have h1 : d * p ^ k ≤ (p - 1) * p ^ k :=
          Nat.mul_le_mul_right _ (by omega)
        have h3 : (p - 1) * p ^ k + p ^ k = p * p ^ k := by
          rw [Nat.sub_mul, one_mul,
            Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hp.pos)]
        have h2 : p ^ (k + 1) = p * p ^ k := pow_succ' p k
        omega
      have hmodeq : b.1.val ≡ g + d * p ^ k [MOD p ^ (k + 1)] := by
        unfold Nat.ModEq
        rw [hdecomp, Nat.mod_eq_of_lt hbound]
      have h := hmodeq.add_right (t * p ^ k)
      unfold Nat.ModEq at h
      rw [h]
      congr 1
      ring
    rw [h1, add_child_mod88 hp.pos hg]
  have hright : (b'.1.val + t' * p ^ k) % p ^ (k + 1)
      = g + ((d + t') % p) * p ^ k := by
    have h1 : (b'.1.val + t' * p ^ k) % p ^ (k + 1)
        = (g + (d + t') * p ^ k) % p ^ (k + 1) := by
      have hbound : g + d * p ^ k < p ^ (k + 1) := by
        have h1 : d * p ^ k ≤ (p - 1) * p ^ k :=
          Nat.mul_le_mul_right _ (by omega)
        have h3 : (p - 1) * p ^ k + p ^ k = p * p ^ k := by
          rw [Nat.sub_mul, one_mul,
            Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hp.pos)]
        have h2 : p ^ (k + 1) = p * p ^ k := pow_succ' p k
        omega
      have hmodeq : b'.1.val ≡ g + d * p ^ k [MOD p ^ (k + 1)] := by
        unfold Nat.ModEq
        rw [hdecomp', Nat.mod_eq_of_lt hbound]
      have h := hmodeq.add_right (t' * p ^ k)
      unfold Nat.ModEq at h
      rw [h]
      congr 1
      ring
    rw [h1, add_child_mod88 hp.pos hg]
  rw [hleft, hright] at hmodk1
  have hmodp : (d + t) % p = (d + t') % p :=
    child_inj88 hp.pos hg (Nat.mod_lt _ hp.pos)
      (Nat.mod_lt _ hp.pos) hmodk1
  have hteq : t = t' := by
    have hmodeq : d + t ≡ d + t' [MOD p] := hmodp
    have h := Nat.ModEq.add_left_cancel' d hmodeq
    exact h.eq_of_lt_of_lt ht ht'
  subst hteq
  have hbeq : b = b' := add_right_cancel heq
  exact Prod.ext hbeq rfl

/-- If every class of nonempty `B` mod `p^k` is absorbed mod
`p^(k+1)`, then `B[p^(k+1)] ≠ 0` (Malikiosis Lemma 9.3
proof: equidistribution at a pure zero would give a second
nonempty child). -/
theorem mask87_ne_zero_of_absorbedP88 (hp : p.Prime)
    (hq : q.Prime) (ha : 1 ≤ a) (hb : 1 ≤ b) {k : ℕ} (hk : k < a)
    {B : Finset (ZMod (p ^ a) × ZMod (q ^ b))} (hB : B.Nonempty)
    (habs : ∀ u ∈ B, ∀ v ∈ B, u.1.val % p ^ k = v.1.val % p ^ k →
      u.1.val % p ^ (k + 1) = v.1.val % p ^ (k + 1)) :
    Paqbr87A2.mask87 B (k + 1) 0 ≠ 0 := by
  classical
  intro hzero
  obtain ⟨b, hbB⟩ := hB
  set g := b.1.val % p ^ k with hgdef
  set t := b.1.val % p ^ (k + 1) / p ^ k with htdef
  have hg : g < p ^ k := Nat.mod_lt _ (pow_pos hp.pos k)
  have ht : t < p := (mod_succ_decomp88 hp.pos).2
  obtain ⟨t', ht', htne⟩ : ∃ t' : ℕ, t' < p ∧ t' ≠ t := by
    by_cases h0 : t = 0
    · exact ⟨1, by have := hp.two_le; omega, by omega⟩
    · exact ⟨0, hp.pos, by omega⟩
  have hzero' : Paqbr83C3.fourier2 B
      (((p ^ (a - (k + 1)) * 1 : ℕ) : ZMod (p ^ a)), 0) = 0 := by
    simpa [Paqbr87A2.mask87, Paqbr87A2.freq87] using hzero
  have hcounts := Paqbr84C1.childCountQ_eq_of_pureZero
    (q := p) (r := q) (b := a) (s := k + 1) hp
    (by omega) (by omega) B (u := 1) (Nat.coprime_one_left p)
    hzero' (r₀ := g) (by simpa using hg) ht ht'
  have hdecomp : b.1.val % p ^ (k + 1) = g + t * p ^ k :=
    (mod_succ_decomp88 (ℓ := p) (j := k) (n := b.1.val) hp.pos).1
  have hpos : 0 < (B.filter (fun x =>
      x.1.val % p ^ (k + 1) = g + t * p ^ k)).card :=
    Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hbB, hdecomp⟩⟩
  have hpos' : 0 < (B.filter (fun x =>
      x.1.val % p ^ (k + 1) = g + t' * p ^ k)).card := by
    have h := hcounts
    simp only [Nat.add_sub_cancel] at h
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos'
  rw [Finset.mem_filter] at hx
  obtain ⟨hxB, hx1⟩ := hx
  have hxmod : x.1.val % p ^ k = g := by
    have : x.1.val % p ^ k = (g + t' * p ^ k) % p ^ k := by
      rw [← hx1]
      exact (Nat.mod_mod_of_dvd _
        (pow_dvd_pow p (Nat.le_succ k))).symm
    rw [this, mod_child88 hg]
  have hchild := habs x hxB b hbB (by rw [hxmod, hgdef])
  rw [hx1, hdecomp] at hchild
  exact htne (child_inj88 hp.pos hg ht' ht hchild)

/-- Fourier factorisation over a direct sumset. -/
theorem fourier2_sumset88 {X T : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hinj : Set.InjOn (fun u : (ZMod (p ^ a) × ZMod (q ^ b))
        × (ZMod (p ^ a) × ZMod (q ^ b)) => u.1 + u.2) ↑(X ×ˢ T))
    (ξ : ZMod (p ^ a) × ZMod (q ^ b)) :
    Paqbr83C3.fourier2 (sumset88 X T) ξ
      = Paqbr83C3.fourier2 X ξ
        * ∑ t ∈ T, Paqbr83C3.char2 t ξ := by
  classical
  unfold Paqbr83C3.fourier2 sumset88
  rw [Finset.sum_image hinj, Finset.sum_product]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro t _
  exact Paqbr86C1.char2_add_left86C1 x t ξ


theorem step_inj88 (hp : p.Prime) {e t t' : ℕ} (he : e < a)
    (ht : t < p) (ht' : t' < p)
    (h : ((t * p ^ e : ℕ) : ZMod (p ^ a))
      = ((t' * p ^ e : ℕ) : ZMod (p ^ a))) : t = t' := by
  have hval : (t * p ^ e) % p ^ (e + 1)
      = (t' * p ^ e) % p ^ (e + 1) := by
    have h2 := congrArg (fun z : ZMod (p ^ a) => z.val % p ^ (e + 1)) h
    rwa [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_mod_of_dvd _ (pow_dvd_pow p he),
      Nat.mod_mod_of_dvd _ (pow_dvd_pow p he)] at h2
  have hlt : ∀ s : ℕ, s < p → s * p ^ e < p ^ (e + 1) := by
    intro s hs
    calc s * p ^ e < p * p ^ e :=
          (Nat.mul_lt_mul_right (pow_pos hp.pos e)).mpr hs
      _ = p ^ (e + 1) := (pow_succ' p e).symm
  rw [Nat.mod_eq_of_lt (hlt t ht), Nat.mod_eq_of_lt (hlt t' ht')]
    at hval
  exact Nat.mul_right_cancel (pow_pos hp.pos e) hval

/-- Directness of `A ⊕ extStepA88 k` when `B[p^(k+1)] ≠ 0`
(no difference of `A` points has exact level `(k+1, 0)`). -/
theorem injOn_extStepA88 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b) {k : ℕ} (hk : k < a)
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B)
    (hmask : Paqbr87A2.mask87 B (k + 1) 0 ≠ 0) :
    Set.InjOn (fun u : (ZMod (p ^ a) × ZMod (q ^ b))
        × (ZMod (p ^ a) × ZMod (q ^ b)) => u.1 + u.2)
      ↑(A ×ˢ extStepA88 (p := p) (q := q) (a := a) (b := b) k) := by
  classical
  rintro ⟨x, s⟩ hxs ⟨x', s'⟩ hx's' heq
  rw [Finset.mem_coe, Finset.mem_product] at hxs hx's'
  obtain ⟨hxA, hs⟩ := hxs
  obtain ⟨hx'A, hs'⟩ := hx's'
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp hs'
  rw [Finset.mem_range] at ht ht'
  by_cases hteq : t = t'
  · subst hteq
    exact Prod.ext (add_right_cancel heq) rfl
  · exfalso
    have heq1 : x.1 + ((t * p ^ (a - k - 1) : ℕ) : ZMod (p ^ a))
        = x'.1 + ((t' * p ^ (a - k - 1) : ℕ) : ZMod (p ^ a)) :=
      congrArg Prod.fst heq
    have heq2 : x.2 = x'.2 := by
      have h := congrArg Prod.snd heq
      simpa using h
    have hxx' : x ≠ x' := by
      intro he
      apply hteq
      apply step_inj88 (a := a) hp (e := a - k - 1) (by omega) ht ht'
      rw [he] at heq1
      exact add_left_cancel heq1
    set u := t' + p ^ (k + 1) - t with hudef
    have ht_le : t ≤ p ^ (k + 1) := by
      calc t ≤ p := ht.le
        _ ≤ p ^ (k + 1) := Nat.le_self_pow (by omega) p
    have hu : Nat.Coprime u p := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hdvd
      have hmod : (u + t) % p = t' := by
        have h1 : u + t = t' + p ^ (k + 1) := by
          rw [hudef]; omega
        rw [h1, Nat.add_mod,
          Nat.dvd_iff_mod_eq_zero.mp
            (dvd_pow_self p (by omega : k + 1 ≠ 0)),
          add_zero, Nat.mod_mod, Nat.mod_eq_of_lt ht']
      have hu0 : u % p = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
      rw [Nat.add_mod, hu0, zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt ht] at hmod
      exact hteq hmod
    have hcast : ((p ^ (a - k - 1) * u : ℕ) : ZMod (p ^ a))
        + ((t * p ^ (a - k - 1) : ℕ) : ZMod (p ^ a))
        = ((t' * p ^ (a - k - 1) : ℕ) : ZMod (p ^ a)) := by
      have hNat : p ^ (a - k - 1) * u + t * p ^ (a - k - 1)
          = t' * p ^ (a - k - 1) + p ^ a := by
        have h1 : p ^ (a - k - 1) * p ^ (k + 1) = p ^ a := by
          rw [← pow_add]
          congr 1
          omega
        calc p ^ (a - k - 1) * u + t * p ^ (a - k - 1)
            = p ^ (a - k - 1) * (u + t) := by ring
          _ = p ^ (a - k - 1) * (t' + p ^ (k + 1)) := by
              congr 1
              rw [hudef]; omega
          _ = t' * p ^ (a - k - 1) + p ^ a := by
              rw [mul_add, h1]; ring
      have h := congrArg (fun n : ℕ => (n : ZMod (p ^ a))) hNat
      push_cast at h
      have h0 : ((p : ZMod (p ^ a))) ^ a = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_self]
      rw [h0, add_zero] at h
      push_cast
      convert h using 1 <;> ring
    apply hmask
    apply Paqbr87A2.mask87_eq_zero_of_diff87 hp hq hpq ha hb
      hspec.symm hx'A hxA (fun he => hxx' he.symm) hu
      (Nat.coprime_one_left q)
    apply Prod.ext
    · show x.1 - x'.1
        = ((p ^ (a - (k + 1)) * u : ℕ) : ZMod (p ^ a))
      have hsub : a - (k + 1) = a - k - 1 := by omega
      rw [hsub]
      linear_combination heq1 - hcast
    · show x.2 - x'.2
        = ((q ^ (b - 0) * 1 : ℕ) : ZMod (q ^ b))
      rw [heq2, sub_self]
      simp

/-- **Malikiosis Lemma 9.3, `p`-axis step**: if every class of
the spectrum `B` (nonempty) mod `p^k` is absorbed mod
`p^(k+1)`, `k < a`, then extending `A` by multiples of
`p^(a-k-1)` and `B` by multiples of `p^k` on the first axis
gives a spectral pair of `p` times the cardinality, both
extensions direct, tiling descending to the original shores,
and `B`'s extension not absorbed at level `k`. -/
theorem malikiosis9_3_P88 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B) (hB : B.Nonempty)
    {k : ℕ} (hk : k < a)
    (habs : ∀ u ∈ B, ∀ v ∈ B, u.1.val % p ^ k = v.1.val % p ^ k →
      u.1.val % p ^ (k + 1) = v.1.val % p ^ (k + 1)) :
    ∃ T S : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
      Paqbr83C3.SpectralPair2 (sumset88 A T) (sumset88 B S)
      ∧ (sumset88 A T).card = p * A.card
      ∧ (sumset88 B S).card = p * B.card
      ∧ Set.InjOn (fun u : (ZMod (p ^ a) × ZMod (q ^ b))
          × (ZMod (p ^ a) × ZMod (q ^ b)) => u.1 + u.2) ↑(A ×ˢ T)
      ∧ Set.InjOn (fun u : (ZMod (p ^ a) × ZMod (q ^ b))
          × (ZMod (p ^ a) × ZMod (q ^ b)) => u.1 + u.2) ↑(B ×ˢ S)
      ∧ (∀ D : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
          Paqbr82D2.TilesWith (sumset88 A T) D →
          ∃ D', Paqbr82D2.TilesWith A D')
      ∧ (∀ D : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
          Paqbr82D2.TilesWith (sumset88 B S) D →
          ∃ D', Paqbr82D2.TilesWith B D')
      ∧ ¬ ∀ u ∈ sumset88 B S, ∀ v ∈ sumset88 B S,
          u.1.val % p ^ k = v.1.val % p ^ k →
          u.1.val % p ^ (k + 1) = v.1.val % p ^ (k + 1) := by
  classical
  set T := extStepA88 (p := p) (q := q) (a := a) (b := b) k with hT
  set S := extStepB88 (p := p) (q := q) (a := a) (b := b) k with hS
  have hmask : Paqbr87A2.mask87 B (k + 1) 0 ≠ 0 :=
    mask87_ne_zero_of_absorbedP88 hp hq ha hb hk hB habs
  have hinjA := injOn_extStepA88 hp hq hpq ha hb hk hspec hmask
  have hinjB := injOn_extStepB88 hp hk habs
  have hcardT : T.card = p := card_stepSet88 hp (by omega)
  have hcardS : S.card = p := card_stepSet88 hp hk
  refine ⟨T, S, ?_, ?_, ?_, hinjA, hinjB,
    fun D hD => tilesWith_of_tilesWith_sumset88 hinjA hD,
    fun D hD => tilesWith_of_tilesWith_sumset88 hinjB hD, ?_⟩
  · -- Spectral preservation (one-sided orthogonality).
    apply spectralPair2_of_one_sided88
    · rw [card_sumset88 hinjA, card_sumset88 hinjB, hcardT,
        hcardS, hspec.1]
    · intro y hy z hz hyz
      obtain ⟨b₀, hb₀B, s, hsS, rfl⟩ := mem_sumset88.mp hy
      obtain ⟨b₁, hb₁B, s', hs'S, rfl⟩ := mem_sumset88.mp hz
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hsS
      obtain ⟨σ', hσ', rfl⟩ := Finset.mem_image.mp hs'S
      rw [Finset.mem_range] at hσ hσ'
      -- The orthogonality sum is `fourier2 (A ⊕ T) (z - y)`.
      have hsum_eq : (∑ x ∈ sumset88 A T,
            star (Paqbr83C3.char2 x
              (b₀ + (((σ * p ^ k : ℕ) : ZMod (p ^ a)), 0)))
            * Paqbr83C3.char2 x
              (b₁ + (((σ' * p ^ k : ℕ) : ZMod (p ^ a)), 0)))
          = Paqbr83C3.fourier2 (sumset88 A T)
            ((b₁ + (((σ' * p ^ k : ℕ) : ZMod (p ^ a)), 0))
              - (b₀ + (((σ * p ^ k : ℕ) : ZMod (p ^ a)), 0))) := by
        unfold Paqbr83C3.fourier2
        apply Finset.sum_congr rfl
        intro x _
        rw [Paqbr84C1.char2_sub]
      rw [hsum_eq, fourier2_sumset88 hinjA]
      by_cases hσσ : σ = σ'
      · -- Same step: difference is a difference of `B` points.
        subst hσσ
        have hb₀b₁ : b₀ ≠ b₁ := by
          intro he
          apply hyz
          rw [he]
        have hξ : (b₁ + (((σ * p ^ k : ℕ) : ZMod (p ^ a)), 0))
            - (b₀ + (((σ * p ^ k : ℕ) : ZMod (p ^ a)), 0))
            = b₁ - b₀ := by abel
        rw [hξ,
          Paqbr84C1.fourier2_sub_eq_zero_of_spectralPair2 hspec
            hb₀B hb₁B hb₀b₁, zero_mul]
      · by_cases hδ : (b₁.1 - b₀.1).val % p ^ k = 0
        · -- `T`-factor vanishes: `ξ₁ = p^k * U`, `p ∤ U`.
          have hfactor : (∑ t ∈ T, Paqbr83C3.char2 t
                ((b₁ + (((σ' * p ^ k : ℕ) : ZMod (p ^ a)), 0))
                  - (b₀ + (((σ * p ^ k : ℕ) : ZMod (p ^ a)), 0))))
              = 0 := by
            -- Residue of `b'₁ - b₁` mod `p^(k+1)` is `0`.
            have hmodk : b₁.1.val % p ^ k = b₀.1.val % p ^ k := by
              have h1 : (b₀.1 + ((b₁.1 - b₀.1).val : ZMod (p ^ a)))
                  = b₁.1 := by
                rw [ZMod.natCast_zmod_val]; abel
              have h2 := val_add_natCast_mod88 (ℓ := p) (a := a)
                (d := p ^ k) (m := (b₁.1 - b₀.1).val)
                (pow_dvd_pow p hk.le) b₀.1
              rw [h1] at h2
              rw [h2, Nat.add_mod, hδ, add_zero, Nat.mod_mod]
            have hchild : b₁.1.val % p ^ (k + 1)
                = b₀.1.val % p ^ (k + 1) :=
              habs b₁ hb₁B b₀ hb₀B hmodk
            have hδ1 : (b₁.1 - b₀.1).val % p ^ (k + 1) = 0 := by
              have h1 : (b₀.1 + ((b₁.1 - b₀.1).val : ZMod (p ^ a)))
                  = b₁.1 := by
                rw [ZMod.natCast_zmod_val]; abel
              have h2 := val_add_natCast_mod88 (ℓ := p) (a := a)
                (d := p ^ (k + 1)) (m := (b₁.1 - b₀.1).val)
                (pow_dvd_pow p hk) b₀.1
              rw [h1, hchild] at h2
              have h3 : ((b₁.1 - b₀.1).val % p ^ (k + 1)
                  + b₀.1.val % p ^ (k + 1)) % p ^ (k + 1)
                  = b₀.1.val % p ^ (k + 1) := by
                rw [← Nat.add_mod,
                  Nat.add_comm (b₁.1 - b₀.1).val b₀.1.val, ← h2]
              have h4 := Nat.mod_lt (b₁.1 - b₀.1).val
                (pow_pos hp.pos (k + 1))
              have h5 := Nat.mod_lt b₀.1.val (pow_pos hp.pos (k + 1))
              by_cases hlc : (b₁.1 - b₀.1).val % p ^ (k + 1)
                  + b₀.1.val % p ^ (k + 1) < p ^ (k + 1)
              · rw [Nat.mod_eq_of_lt hlc] at h3
                omega
              · rw [Nat.mod_eq_sub_mod (by omega : p ^ (k + 1)
                    ≤ (b₁.1 - b₀.1).val % p ^ (k + 1)
                      + b₀.1.val % p ^ (k + 1)),
                  Nat.mod_eq_of_lt (by omega)] at h3
                omega
            set w := (b₁.1 - b₀.1).val / p ^ (k + 1) with hwdef
            have hδeq : b₁.1 - b₀.1
                = ((p ^ (k + 1) * w : ℕ) : ZMod (p ^ a)) := by
              have h1 : (b₁.1 - b₀.1).val = p ^ (k + 1) * w := by
                rw [hwdef]
                exact (Nat.mul_div_cancel'
                  (Nat.dvd_of_mod_eq_zero hδ1)).symm
              conv_lhs => rw [← ZMod.natCast_zmod_val (b₁.1 - b₀.1)]
              rw [h1]
            set U := p * w + σ' + p ^ (a - k) - σ with hUdef
            have hσ_le : σ ≤ p * w + σ' + p ^ (a - k) := by
              have : σ < p := hσ
              have h2 : p ≤ p ^ (a - k) :=
                Nat.le_self_pow (by omega) p
              omega
            have hUcop : Nat.Coprime U p := by
              rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
              intro hdvd
              have hmod : (U + σ) % p = σ' := by
                have h1 : U + σ = p * w + σ' + p ^ (a - k) := by
                  rw [hUdef]; omega
                have hmodeq : p * w + σ' + p ^ (a - k)
                    ≡ σ' [MOD p] := by
                  have h2 : p * w + p ^ (a - k) ≡ 0 [MOD p] :=
                    Nat.modEq_zero_iff_dvd.mpr
                      (dvd_add (dvd_mul_right p w)
                        (dvd_pow_self p (by omega : a - k ≠ 0)))
                  have h3 := h2.add_right σ'
                  convert h3 using 1 <;> ring
                unfold Nat.ModEq at hmodeq
                rw [h1, hmodeq, Nat.mod_eq_of_lt hσ']
              have hU0 : U % p = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
              rw [Nat.add_mod, hU0, zero_add, Nat.mod_mod,
                Nat.mod_eq_of_lt hσ] at hmod
              exact hσσ hmod
            have hξ1 : ((b₁ + (((σ' * p ^ k : ℕ) : ZMod (p ^ a)), 0))
                  - (b₀ + (((σ * p ^ k : ℕ) : ZMod (p ^ a)), 0))).1
                = ((p ^ k * U : ℕ) : ZMod (p ^ a)) := by
              have hcast : ((p ^ k * U : ℕ) : ZMod (p ^ a))
                  + ((σ * p ^ k : ℕ) : ZMod (p ^ a))
                  = ((p ^ (k + 1) * w : ℕ) : ZMod (p ^ a))
                    + ((σ' * p ^ k : ℕ) : ZMod (p ^ a)) := by
                have hNat : p ^ k * U + σ * p ^ k
                    = p ^ (k + 1) * w + σ' * p ^ k + p ^ a := by
                  have h1 : p ^ k * p ^ (a - k) = p ^ a := by
                    rw [← pow_add, Nat.add_sub_cancel' hk.le]
                  calc p ^ k * U + σ * p ^ k
                      = p ^ k * (U + σ) := by ring
                    _ = p ^ k * (p * w + σ' + p ^ (a - k)) := by
                        congr 1
                        rw [hUdef]; omega
                    _ = p ^ (k + 1) * w + σ' * p ^ k + p ^ a := by
                        rw [mul_add, mul_add, h1, pow_succ]
                        ring
                have h := congrArg (fun n : ℕ => (n : ZMod (p ^ a)))
                  hNat
                push_cast at h
                have h0 : ((p : ZMod (p ^ a))) ^ a = 0 := by
                  rw [← Nat.cast_pow, ZMod.natCast_self]
                rw [h0, add_zero] at h
                push_cast
                convert h using 1 <;> ring
              show (b₁.1 + ((σ' * p ^ k : ℕ) : ZMod (p ^ a)))
                  - (b₀.1 + ((σ * p ^ k : ℕ) : ZMod (p ^ a)))
                = ((p ^ k * U : ℕ) : ZMod (p ^ a))
              linear_combination hδeq - hcast
            -- Sum over `T` is a geometric sum at a primitive
            -- `p`-th root raised to `U`.
            rw [hT, extStepA88, Finset.sum_image]
            · have hterm : ∀ t ∈ Finset.range p,
                  Paqbr83C3.char2
                      (((t * p ^ (a - k - 1) : ℕ) : ZMod (p ^ a)), 0)
                      ((b₁ + (((σ' * p ^ k : ℕ) : ZMod (p ^ a)), 0))
                        - (b₀ + (((σ * p ^ k : ℕ) : ZMod (p ^ a)), 0)))
                  = (((ZMod.stdAddChar (1 : ZMod (p ^ a)))
                      ^ (p ^ (a - 1))) ^ U) ^ t := by
                intro t _
                unfold Paqbr83C3.char2
                rw [hξ1]
                simp only [Prod.fst, Prod.snd, zero_mul,
                  AddChar.map_zero_eq_one, mul_one]
                have hprod : ((t * p ^ (a - k - 1) : ℕ) : ZMod (p ^ a))
                      * ((p ^ k * U : ℕ) : ZMod (p ^ a))
                    = ((t * U * p ^ (a - 1) : ℕ) : ZMod (p ^ a)) := by
                  rw [← Nat.cast_mul]
                  congr 1
                  have h1 : p ^ (a - k - 1) * p ^ k = p ^ (a - 1) := by
                    rw [← pow_add]
                    congr 1
                    omega
                  calc t * p ^ (a - k - 1) * (p ^ k * U)
                      = (t * U) * (p ^ (a - k - 1) * p ^ k) := by ring
                    _ = t * U * p ^ (a - 1) := by rw [h1]
                rw [hprod, Paqbr84C1.stdAddChar_natCast,
                  show t * U * p ^ (a - 1) = p ^ (a - 1) * (U * t) by
                    ring, pow_mul, pow_mul]
              rw [Finset.sum_congr rfl hterm]
              have hprim : IsPrimitiveRoot
                  (((ZMod.stdAddChar (1 : ZMod (p ^ a)))
                    ^ (p ^ (a - 1))) ^ U) p := by
                have h1 := prim_pow88 (ℓ := p) (a := a) (s := 1) hp
                  (by omega)
                rw [pow_one] at h1
                exact h1.pow_of_coprime U hUcop
              exact hprim.geom_sum_eq_zero
                (by have := hp.two_le; omega)
            · intro t ht t' ht' heq
              rw [Finset.mem_coe, Finset.mem_range] at ht ht'
              exact step_inj88 (a := a) hp (by omega) ht ht'
                (congrArg Prod.fst heq)
          rw [hfactor, mul_zero]
        · -- `fourier2 A ξ = 0`: `ξ` has the same levels as
          -- the difference `b₁ - b₀`.
          have hδ1ne : b₁.1 - b₀.1 ≠ 0 := by
            intro he
            apply hδ
            rw [he]
            simp
          obtain ⟨s₁, u, hs₁pos, hs₁a, hu, hδ1eq⟩ :=
            Paqbr86C1.exists_level_repr86C1 hp hδ1ne
          have hs₁ : a - s₁ < k := by
            by_contra hcon
            push Not at hcon
            apply hδ
            have h1 : (b₁.1 - b₀.1).val % p ^ k
                = (p ^ (a - s₁) * u) % p ^ k := by
              conv_lhs => rw [hδ1eq]
              rw [ZMod.val_natCast,
                Nat.mod_mod_of_dvd _ (pow_dvd_pow p (by omega))]
            rw [h1]
            exact Nat.dvd_iff_mod_eq_zero.mp
              (dvd_mul_of_dvd_left (pow_dvd_pow p hcon) u)
          obtain ⟨s₂, v, hs₂a, hv, hδ2eq⟩ :
              ∃ s₂ v : ℕ, s₂ ≤ b ∧ Nat.Coprime v q
                ∧ b₁.2 - b₀.2
                  = ((q ^ (b - s₂) * v : ℕ) : ZMod (q ^ b)) := by
            by_cases h2 : b₁.2 - b₀.2 = 0
            · refine ⟨0, 1, Nat.zero_le b, Nat.coprime_one_left q, ?_⟩
              rw [h2]
              simp
            · obtain ⟨s₂, v, -, hs₂a, hv, hδ2eq⟩ :=
                Paqbr86C1.exists_level_repr86C1 hq h2
              exact ⟨s₂, v, hs₂a, hv, hδ2eq⟩
          have hb₀b₁ : b₀ ≠ b₁ := by
            intro he
            apply hδ1ne
            rw [he, sub_self]
          have hmaskA : Paqbr87A2.mask87 A s₁ s₂ = 0 := by
            apply Paqbr87A2.mask87_eq_zero_of_diff87 hp hq hpq ha hb
              hspec hb₀B hb₁B hb₀b₁ hu hv
            apply Prod.ext
            · show b₁.1 - b₀.1
                = ((p ^ (a - s₁) * u : ℕ) : ZMod (p ^ a))
              exact hδ1eq
            · show b₁.2 - b₀.2
                = ((q ^ (b - s₂) * v : ℕ) : ZMod (q ^ b))
              exact hδ2eq
          set U := u + (σ' + p ^ (a - k) - σ)
            * p ^ (k - (a - s₁)) with hUdef
          have hUcop : Nat.Coprime U p := by
            have h1 : U % p = u % p := by
              rw [hUdef, Nat.add_mod,
                Nat.dvd_iff_mod_eq_zero.mp
                  (dvd_mul_of_dvd_right
                    (dvd_pow_self p (by omega : k - (a - s₁) ≠ 0)) _),
                add_zero, Nat.mod_mod]
            rw [Nat.coprime_comm, hp.coprime_iff_not_dvd] at hu ⊢
            intro hdvd
            apply hu
            rw [Nat.dvd_iff_mod_eq_zero] at hdvd ⊢
            rw [← h1, hdvd]
          have hξeq : (b₁ + (((σ' * p ^ k : ℕ) : ZMod (p ^ a)), 0))
                - (b₀ + (((σ * p ^ k : ℕ) : ZMod (p ^ a)), 0))
              = (((p ^ (a - s₁) * U : ℕ) : ZMod (p ^ a)),
                  ((q ^ (b - s₂) * v : ℕ) : ZMod (q ^ b))) := by
            apply Prod.ext
            · show (b₁.1 + ((σ' * p ^ k : ℕ) : ZMod (p ^ a)))
                  - (b₀.1 + ((σ * p ^ k : ℕ) : ZMod (p ^ a)))
                = ((p ^ (a - s₁) * U : ℕ) : ZMod (p ^ a))
              have hcast : ((p ^ (a - s₁) * U : ℕ) : ZMod (p ^ a))
                  + ((σ * p ^ k : ℕ) : ZMod (p ^ a))
                  = ((p ^ (a - s₁) * u : ℕ) : ZMod (p ^ a))
                    + ((σ' * p ^ k : ℕ) : ZMod (p ^ a)) := by
                have hNat : p ^ (a - s₁) * U + σ * p ^ k
                    = p ^ (a - s₁) * u + σ' * p ^ k + p ^ a := by
                  have h1 : p ^ (a - s₁) * p ^ (k - (a - s₁))
                      = p ^ k := by
                    rw [← pow_add, Nat.add_sub_cancel' hs₁.le]
                  have h2 : p ^ k * p ^ (a - k) = p ^ a := by
                    rw [← pow_add, Nat.add_sub_cancel' hk.le]
                  have hσ_le : σ ≤ σ' + p ^ (a - k) := by
                    have h3 : p ≤ p ^ (a - k) :=
                      Nat.le_self_pow (by omega) p
                    omega
                  calc p ^ (a - s₁) * U + σ * p ^ k
                      = p ^ (a - s₁) * u
                        + p ^ k * (σ' + p ^ (a - k) - σ)
                        + σ * p ^ k := by
                        have hterm : p ^ (a - s₁)
                              * ((σ' + p ^ (a - k) - σ)
                                * p ^ (k - (a - s₁)))
                            = p ^ k * (σ' + p ^ (a - k) - σ) := by
                          calc p ^ (a - s₁)
                                * ((σ' + p ^ (a - k) - σ)
                                  * p ^ (k - (a - s₁)))
                              = (p ^ (a - s₁) * p ^ (k - (a - s₁)))
                                * (σ' + p ^ (a - k) - σ) := by ring
                            _ = p ^ k * (σ' + p ^ (a - k) - σ) := by
                                rw [h1]
                        rw [hUdef, mul_add, hterm]
                    _ = p ^ (a - s₁) * u + σ' * p ^ k + p ^ a := by
                        have h4 : p ^ k * (σ' + p ^ (a - k) - σ)
                            + σ * p ^ k
                            = σ' * p ^ k + p ^ a := by
                          have h5 : σ * p ^ k
                              ≤ p ^ k * (σ' + p ^ (a - k)) := by
                            rw [Nat.mul_comm σ (p ^ k)]
                            exact Nat.mul_le_mul_left _ hσ_le
                          have h6 : p ^ k * (σ' + p ^ (a - k))
                              = σ' * p ^ k + p ^ a := by
                            rw [mul_add, h2]; ring
                          have h7 : p ^ k * σ = σ * p ^ k :=
                            Nat.mul_comm _ _
                          rw [Nat.mul_sub]
                          omega
                        omega
                have h := congrArg (fun n : ℕ => (n : ZMod (p ^ a)))
                  hNat
                push_cast at h
                have h0 : ((p : ZMod (p ^ a))) ^ a = 0 := by
                  rw [← Nat.cast_pow, ZMod.natCast_self]
                rw [h0, add_zero] at h
                push_cast
                convert h using 1 <;> ring
              linear_combination hδ1eq - hcast
            · show (b₁.2 + 0) - (b₀.2 + 0)
                = ((q ^ (b - s₂) * v : ℕ) : ZMod (q ^ b))
              rw [add_zero, add_zero]
              exact hδ2eq
          have hfourier : Paqbr83C3.fourier2 A
              ((b₁ + (((σ' * p ^ k : ℕ) : ZMod (p ^ a)), 0))
                - (b₀ + (((σ * p ^ k : ℕ) : ZMod (p ^ a)), 0)))
              = 0 := by
            rw [hξeq]
            exact (Paqbr87A2.mask87_eq_zero_iff_unit87 hp hq hpq
              ha hb A s₁ s₂ U v hUcop hv).mp hmaskA
          rw [hfourier, zero_mul]
  · rw [card_sumset88 hinjA, hcardT, Nat.mul_comm]
  · rw [card_sumset88 hinjB, hcardS, Nat.mul_comm]
  · -- `B ⊕ S` is not absorbed at level `k`.
    intro hall
    obtain ⟨b₀, hb₀B⟩ := hB
    have hmem0 : b₀ ∈ sumset88 B S :=
      mem_sumset88.mpr ⟨b₀, hb₀B,
        (((0 * p ^ k : ℕ) : ZMod (p ^ a)), 0),
        by
          rw [hS, extStepB88]
          exact Finset.mem_image.mpr
            ⟨0, Finset.mem_range.mpr hp.pos, rfl⟩,
        by simp⟩
    have hmem1 : b₀ + (((1 * p ^ k : ℕ) : ZMod (p ^ a)), 0)
        ∈ sumset88 B S :=
      mem_sumset88.mpr ⟨b₀, hb₀B,
        (((1 * p ^ k : ℕ) : ZMod (p ^ a)), 0),
        by
          rw [hS, extStepB88]
          exact Finset.mem_image.mpr
            ⟨1, Finset.mem_range.mpr (by have := hp.two_le; omega),
              rfl⟩,
        rfl⟩
    have hmodk : (b₀ + (((1 * p ^ k : ℕ) : ZMod (p ^ a)), 0)).1.val
          % p ^ k = b₀.1.val % p ^ k := by
      show (b₀.1 + ((1 * p ^ k : ℕ) : ZMod (p ^ a))).val % p ^ k
        = b₀.1.val % p ^ k
      rw [val_add_natCast_mod88 (pow_dvd_pow p hk.le),
        Nat.add_mul_mod_self_right]
    have hchild := hall _ hmem1 _ hmem0 hmodk
    -- But the child classes differ.
    set g := b₀.1.val % p ^ k with hgdef
    set d := b₀.1.val % p ^ (k + 1) / p ^ k with hddef
    have hg : g < p ^ k := Nat.mod_lt _ (pow_pos hp.pos k)
    have hd : d < p := (mod_succ_decomp88 hp.pos).2
    have hdecomp : b₀.1.val % p ^ (k + 1) = g + d * p ^ k :=
      (mod_succ_decomp88 (ℓ := p) (j := k) (n := b₀.1.val) hp.pos).1
    have hleft : (b₀ + (((1 * p ^ k : ℕ) : ZMod (p ^ a)), 0)).1.val
          % p ^ (k + 1)
        = g + ((d + 1) % p) * p ^ k := by
      show (b₀.1 + ((1 * p ^ k : ℕ) : ZMod (p ^ a))).val
          % p ^ (k + 1) = g + ((d + 1) % p) * p ^ k
      rw [val_add_natCast_mod88 (pow_dvd_pow p hk)]
      have hbound : g + d * p ^ k < p ^ (k + 1) := by
        have h1 : d * p ^ k ≤ (p - 1) * p ^ k :=
          Nat.mul_le_mul_right _ (by omega)
        have h3 : (p - 1) * p ^ k + p ^ k = p * p ^ k := by
          rw [Nat.sub_mul, one_mul,
            Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hp.pos)]
        have h2 : p ^ (k + 1) = p * p ^ k := pow_succ' p k
        omega
      have hmodeq : b₀.1.val + 1 * p ^ k
          ≡ g + (d + 1) * p ^ k [MOD p ^ (k + 1)] := by
        have h1 : b₀.1.val ≡ g + d * p ^ k [MOD p ^ (k + 1)] := by
          unfold Nat.ModEq
          rw [hdecomp, Nat.mod_eq_of_lt hbound]
        have h := h1.add_right (1 * p ^ k)
        convert h using 1
        ring
      unfold Nat.ModEq at hmodeq
      rw [hmodeq, add_child_mod88 hp.pos hg]
    rw [hleft, hdecomp] at hchild
    have hmodp : (d + 1) % p = d :=
      child_inj88 hp.pos hg (Nat.mod_lt _ hp.pos) hd hchild
    by_cases hd1 : d + 1 < p
    · rw [Nat.mod_eq_of_lt hd1] at hmodp
      omega
    · have hd2 : d + 1 = p := by omega
      rw [← hd2] at hmodp
      simp at hmodp
      have := hp.two_le
      omega


theorem swap_swap88 (X : Finset (ZMod (p ^ a) × ZMod (q ^ b))) :
    swap88 (p := q) (q := p) (a := b) (b := a) (swap88 X) = X := by
  ext z
  rw [mem_swap88, mem_swap88, Prod.swap_swap]

theorem injOn_swap88 {X T : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (h : Set.InjOn (fun u : (ZMod (q ^ b) × ZMod (p ^ a))
        × (ZMod (q ^ b) × ZMod (p ^ a)) => u.1 + u.2)
      ↑(swap88 X ×ˢ swap88 T)) :
    Set.InjOn (fun u : (ZMod (p ^ a) × ZMod (q ^ b))
        × (ZMod (p ^ a) × ZMod (q ^ b)) => u.1 + u.2)
      ↑(X ×ˢ T) := by
  rintro ⟨x, t⟩ hxt ⟨x', t'⟩ hx't' heq
  rw [Finset.mem_coe, Finset.mem_product] at hxt hx't'
  have hmem : (x.swap, t.swap) ∈ swap88 X ×ˢ swap88 T :=
    Finset.mem_product.mpr
      ⟨mem_swap88.mpr (by simpa using hxt.1),
        mem_swap88.mpr (by simpa using hxt.2)⟩
  have hmem' : (x'.swap, t'.swap) ∈ swap88 X ×ˢ swap88 T :=
    Finset.mem_product.mpr
      ⟨mem_swap88.mpr (by simpa using hx't'.1),
        mem_swap88.mpr (by simpa using hx't'.2)⟩
  have hsum : x.swap + t.swap = x'.swap + t'.swap := by
    have h1 : (x + t).swap = (x' + t').swap := congrArg Prod.swap heq
    simpa [Prod.swap_add] using h1
  have hpair := h (Finset.mem_coe.mpr hmem) (Finset.mem_coe.mpr hmem')
    hsum
  rw [Prod.mk.injEq] at hpair
  exact Prod.ext (by simpa using congrArg Prod.swap hpair.1)
    (by simpa using congrArg Prod.swap hpair.2)

/-- **Malikiosis Lemma 9.3, `q`-axis step** (coordinate swap of
the `p`-axis step): if every class of the spectrum `B`
(nonempty) mod `q^k` is absorbed mod `q^(k+1)`, `k < b`, then
extending both shores on the second axis gives a spectral pair
of `q` times the cardinality, both extensions direct, tiling
descending, and `B`'s extension not absorbed at level `k`. -/
theorem malikiosis9_3_Q88 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B) (hB : B.Nonempty)
    {k : ℕ} (hk : k < b)
    (habs : ∀ u ∈ B, ∀ v ∈ B, u.2.val % q ^ k = v.2.val % q ^ k →
      u.2.val % q ^ (k + 1) = v.2.val % q ^ (k + 1)) :
    ∃ T S : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
      Paqbr83C3.SpectralPair2 (sumset88 A T) (sumset88 B S)
      ∧ (sumset88 A T).card = q * A.card
      ∧ (sumset88 B S).card = q * B.card
      ∧ Set.InjOn (fun u : (ZMod (p ^ a) × ZMod (q ^ b))
          × (ZMod (p ^ a) × ZMod (q ^ b)) => u.1 + u.2) ↑(A ×ˢ T)
      ∧ Set.InjOn (fun u : (ZMod (p ^ a) × ZMod (q ^ b))
          × (ZMod (p ^ a) × ZMod (q ^ b)) => u.1 + u.2) ↑(B ×ˢ S)
      ∧ (∀ D : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
          Paqbr82D2.TilesWith (sumset88 A T) D →
          ∃ D', Paqbr82D2.TilesWith A D')
      ∧ (∀ D : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
          Paqbr82D2.TilesWith (sumset88 B S) D →
          ∃ D', Paqbr82D2.TilesWith B D')
      ∧ ¬ ∀ u ∈ sumset88 B S, ∀ v ∈ sumset88 B S,
          u.2.val % q ^ k = v.2.val % q ^ k →
          u.2.val % q ^ (k + 1) = v.2.val % q ^ (k + 1) := by
  classical
  obtain ⟨T', S', hspec', hcardT, hcardS, hinjT, hinjS, -, -,
    hnotabs⟩ :=
    malikiosis9_3_P88 (p := q) (q := p) (a := b) (b := a) hq hp
      (Ne.symm hpq) hb ha (spectral_swap88.mpr hspec)
      (by
        obtain ⟨x, hx⟩ := hB
        exact ⟨x.swap, mem_swap88.mpr hx⟩)
      hk
      (by
        intro u hu v hv hmod
        exact habs u.swap (mem_swap88.mp hu) v.swap
          (mem_swap88.mp hv) hmod)
  set T := swap88 (p := q) (q := p) (a := b) (b := a) T' with hT
  set S := swap88 (p := q) (q := p) (a := b) (b := a) S' with hS
  have hswapT : swap88 T = T' := swap_swap88 T'
  have hswapS : swap88 S = S' := swap_swap88 S'
  have hinjA : Set.InjOn (fun u : (ZMod (p ^ a) × ZMod (q ^ b))
        × (ZMod (p ^ a) × ZMod (q ^ b)) => u.1 + u.2) ↑(A ×ˢ T) := by
    apply injOn_swap88
    rw [hswapT]
    exact hinjT
  have hinjB : Set.InjOn (fun u : (ZMod (p ^ a) × ZMod (q ^ b))
        × (ZMod (p ^ a) × ZMod (q ^ b)) => u.1 + u.2) ↑(B ×ˢ S) := by
    apply injOn_swap88
    rw [hswapS]
    exact hinjS
  refine ⟨T, S, ?_, ?_, ?_, hinjA, hinjB,
    fun D hD => tilesWith_of_tilesWith_sumset88 hinjA hD,
    fun D hD => tilesWith_of_tilesWith_sumset88 hinjB hD, ?_⟩
  · apply spectral_swap88.mp
    rw [swap_sumset88, swap_sumset88, hswapT, hswapS]
    exact hspec'
  · calc (sumset88 A T).card
        = (swap88 (sumset88 A T)).card := (card_swap88 _).symm
      _ = (sumset88 (swap88 A) T').card := by
          rw [swap_sumset88, hswapT]
      _ = q * A.card := by rw [hcardT, card_swap88]
  · calc (sumset88 B S).card
        = (swap88 (sumset88 B S)).card := (card_swap88 _).symm
      _ = (sumset88 (swap88 B) S').card := by
          rw [swap_sumset88, hswapS]
      _ = q * B.card := by rw [hcardS, card_swap88]
  · intro hall
    apply hnotabs
    intro u hu v hv hmod
    have hu' : u.swap ∈ sumset88 B S := by
      have h1 : u ∈ swap88 (sumset88 B S) := by
        rw [swap_sumset88, hswapS]
        exact hu
      exact mem_swap88.mp h1
    have hv' : v.swap ∈ sumset88 B S := by
      have h1 : v ∈ swap88 (sumset88 B S) := by
        rw [swap_sumset88, hswapS]
        exact hv
      exact mem_swap88.mp h1
    exact hall u.swap hu' v.swap hv' hmod


theorem sumset_assoc88 (X S₁ S₂ :
    Finset (ZMod (p ^ a) × ZMod (q ^ b))) :
    sumset88 (sumset88 X S₁) S₂ = sumset88 X (sumset88 S₁ S₂) := by
  ext z
  rw [mem_sumset88, mem_sumset88]
  constructor
  · rintro ⟨y, hy, t, ht, rfl⟩
    obtain ⟨x, hx, s, hs, rfl⟩ := mem_sumset88.mp hy
    exact ⟨x, hx, s + t, mem_sumset88.mpr ⟨s, hs, t, ht, rfl⟩,
      by rw [add_assoc]⟩
  · rintro ⟨x, hx, w, hw, rfl⟩
    obtain ⟨s, hs, t, ht, rfl⟩ := mem_sumset88.mp hw
    exact ⟨x + s, mem_sumset88.mpr ⟨x, hx, s, hs, rfl⟩, t, ht,
      by rw [add_assoc]⟩

theorem sumset_singleton_zero88
    (X : Finset (ZMod (p ^ a) × ZMod (q ^ b))) :
    sumset88 X {0} = X := by
  ext z
  rw [mem_sumset88]
  constructor
  · rintro ⟨x, hx, t, ht, rfl⟩
    rw [Finset.mem_singleton] at ht
    rwa [ht, add_zero]
  · intro hz
    exact ⟨z, hz, 0, Finset.mem_singleton_self 0, add_zero z⟩

theorem exists_absorbed_of_not_absFreeP88
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (h : ¬ Paqbr87A1.AbsFreeP X) :
    ∃ k : ℕ, k < a ∧ ∀ u ∈ X, ∀ v ∈ X,
      u.1.val % p ^ k = v.1.val % p ^ k →
      u.1.val % p ^ (k + 1) = v.1.val % p ^ (k + 1) := by
  by_contra hcon
  apply h
  rw [Paqbr87A1.absFreeP_iff_not_all_absorbed87A1]
  intro j hj hall
  exact hcon ⟨j, hj, hall⟩

theorem exists_absorbed_of_not_absFreeQ88
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (h : ¬ Paqbr87A1.AbsFreeQ X) :
    ∃ k : ℕ, k < b ∧ ∀ u ∈ X, ∀ v ∈ X,
      u.2.val % q ^ k = v.2.val % q ^ k →
      u.2.val % q ^ (k + 1) = v.2.val % q ^ (k + 1) := by
  by_contra hcon
  apply h
  rw [Paqbr87A1.absFreeQ_iff_not_all_absorbed87A1]
  intro j hj hall
  exact hcon ⟨j, hj, hall⟩

theorem card_le88 (X : Finset (ZMod (p ^ a) × ZMod (q ^ b))) :
    X.card ≤ p ^ a * q ^ b := by
  calc X.card ≤ Fintype.card (ZMod (p ^ a) × ZMod (q ^ b)) :=
        Finset.card_le_univ X
    _ = p ^ a * q ^ b := by simp [Fintype.card_prod, ZMod.card]

/-- **Malikiosis Lemma 9.6**: a nonempty spectral pair `(A, B)`
extends (by direct sumsets on both shores) to a spectral pair
both of whose shores are absorption-free in the sense of
87A1; the extension is strict on the `A` shore unless both
shores were already absorption-free.  (Nonemptiness is
essential: the empty set is not absorption-free and its
extensions stay empty; Malikiosis works in the nonempty
`Fmax` context.) -/
theorem malikiosis9_6_88 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B) (hA : A.Nonempty) :
    ∃ S T : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
      Paqbr83C3.SpectralPair2 (sumset88 A S) (sumset88 B T)
      ∧ Paqbr87A1.AbsorptionFree2 (sumset88 A S)
      ∧ Paqbr87A1.AbsorptionFree2 (sumset88 B T)
      ∧ A.card ≤ (sumset88 A S).card
      ∧ (¬ Paqbr87A1.AbsorptionFree2 A
          ∨ ¬ Paqbr87A1.AbsorptionFree2 B →
          A.card < (sumset88 A S).card) := by
  classical
  have key : ∀ n : ℕ, ∀ A B : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
      Paqbr83C3.SpectralPair2 A B → A.Nonempty →
      p ^ a * q ^ b - A.card = n →
      ∃ S T : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
        Paqbr83C3.SpectralPair2 (sumset88 A S) (sumset88 B T)
        ∧ Paqbr87A1.AbsorptionFree2 (sumset88 A S)
        ∧ Paqbr87A1.AbsorptionFree2 (sumset88 B T)
        ∧ A.card ≤ (sumset88 A S).card
        ∧ (¬ Paqbr87A1.AbsorptionFree2 A
            ∨ ¬ Paqbr87A1.AbsorptionFree2 B →
            A.card < (sumset88 A S).card) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      intro A B hspec hA hn
      have hAcard : 0 < A.card := Finset.card_pos.mpr hA
      have hB : B.Nonempty := by
        apply Finset.card_pos.mp
        rw [← hspec.1]
        exact hAcard
      -- One extension step, then the induction hypothesis.
      have step_apply : ∀ {A₁ B₁ S₁ T₁ : Finset
            (ZMod (p ^ a) × ZMod (q ^ b))} {ℓ : ℕ},
          Paqbr83C3.SpectralPair2 A₁ B₁ → A₁ = sumset88 A S₁ →
          B₁ = sumset88 B T₁ → A₁.card = ℓ * A.card → 2 ≤ ℓ →
          ∃ S T : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
            Paqbr83C3.SpectralPair2 (sumset88 A S) (sumset88 B T)
            ∧ Paqbr87A1.AbsorptionFree2 (sumset88 A S)
            ∧ Paqbr87A1.AbsorptionFree2 (sumset88 B T)
            ∧ A.card ≤ (sumset88 A S).card
            ∧ (¬ Paqbr87A1.AbsorptionFree2 A
                ∨ ¬ Paqbr87A1.AbsorptionFree2 B →
                A.card < (sumset88 A S).card) := by
        intro A₁ B₁ S₁ T₁ ℓ hspec₁ hA₁eq hB₁eq hcard₁ hℓ
        have hA₁card : 0 < A₁.card := by
          rw [hcard₁]
          exact Nat.mul_pos (by omega) hAcard
        have hA₁ : A₁.Nonempty := Finset.card_pos.mp hA₁card
        have hlt : p ^ a * q ^ b - A₁.card < n := by
          have h1 : A.card < A₁.card := by
            rw [hcard₁]
            nlinarith [hAcard, Nat.mul_le_mul_right A.card hℓ]
          have h2 := card_le88 A₁
          omega
        obtain ⟨S₂, T₂, hspec₂, hfreeA, hfreeB, hcardle, -⟩ :=
          IH _ hlt A₁ B₁ hspec₁ hA₁ rfl
        refine ⟨sumset88 S₁ S₂, sumset88 T₁ T₂, ?_, ?_, ?_, ?_,
          fun _ => ?_⟩
        · rw [← sumset_assoc88, ← hA₁eq, ← sumset_assoc88, ← hB₁eq]
          exact hspec₂
        · rw [← sumset_assoc88, ← hA₁eq]
          exact hfreeA
        · rw [← sumset_assoc88, ← hB₁eq]
          exact hfreeB
        · rw [← sumset_assoc88, ← hA₁eq]
          refine le_trans ?_ hcardle
          rw [hcard₁]
          exact Nat.le_mul_of_pos_left A.card (by omega)
        · rw [← sumset_assoc88, ← hA₁eq]
          refine lt_of_lt_of_le ?_ hcardle
          rw [hcard₁]
          nlinarith [hAcard, Nat.mul_le_mul_right A.card hℓ]
      by_cases hfreeA : Paqbr87A1.AbsorptionFree2 A
      · by_cases hfreeB : Paqbr87A1.AbsorptionFree2 B
        · refine ⟨{0}, {0}, ?_, ?_, ?_, ?_, fun h => ?_⟩
          · rwa [sumset_singleton_zero88, sumset_singleton_zero88]
          · rwa [sumset_singleton_zero88]
          · rwa [sumset_singleton_zero88]
          · rw [sumset_singleton_zero88]
          · cases h with
            | inl h => exact absurd hfreeA h
            | inr h => exact absurd hfreeB h
        · by_cases hP : Paqbr87A1.AbsFreeP B
          · have hQ : ¬ Paqbr87A1.AbsFreeQ B :=
              fun h => hfreeB ⟨hP, h⟩
            obtain ⟨k, hk, habs⟩ :=
              exists_absorbed_of_not_absFreeQ88 hQ
            obtain ⟨T, S, hspec', hcardA, -, -, -, -, -, -⟩ :=
              malikiosis9_3_Q88 hp hq hpq ha hb hspec hB hk habs
            exact step_apply hspec' rfl rfl hcardA hq.two_le
          · obtain ⟨k, hk, habs⟩ :=
              exists_absorbed_of_not_absFreeP88 hP
            obtain ⟨T, S, hspec', hcardA, -, -, -, -, -, -⟩ :=
              malikiosis9_3_P88 hp hq hpq ha hb hspec hB hk habs
            exact step_apply hspec' rfl rfl hcardA hp.two_le
      · by_cases hP : Paqbr87A1.AbsFreeP A
        · have hQ : ¬ Paqbr87A1.AbsFreeQ A :=
            fun h => hfreeA ⟨hP, h⟩
          obtain ⟨k, hk, habs⟩ :=
            exists_absorbed_of_not_absFreeQ88 hQ
          obtain ⟨T, S, hspec', -, hcardA, -, -, -, -, -⟩ :=
            malikiosis9_3_Q88 hp hq hpq ha hb hspec.symm hA hk habs
          exact step_apply hspec'.symm rfl rfl hcardA hq.two_le
        · obtain ⟨k, hk, habs⟩ :=
            exists_absorbed_of_not_absFreeP88 hP
          obtain ⟨T, S, hspec', -, hcardA, -, -, -, -, -⟩ :=
            malikiosis9_3_P88 hp hq hpq ha hb hspec.symm hA hk habs
          exact step_apply hspec'.symm rfl rfl hcardA hp.two_le
  exact key _ A B hspec hA rfl

/-- **Maximal-cardinality absorption-freeness** (the input
87A1's maximal-counterexample residual R3 needs, Malikiosis
Theorem 10.9(4) route): if `A` is a nonempty nontiling
spectral set of maximum cardinality among nontiling spectral
sets at this modulus, then both shores are absorption-free.
Any absorption on either shore would extend `A` to a strictly
larger nontiling spectral set by Lemma 9.3, tiling descending
along the extension. -/
theorem absorptionFree_of_maximal88 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B) (hA : A.Nonempty)
    (hAnotile : ¬ ∃ D : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
      Paqbr82D2.TilesWith A D)
    (hmax : ∀ A' B' : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
      Paqbr83C3.SpectralPair2 A' B' → A'.Nonempty →
      (¬ ∃ D : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
        Paqbr82D2.TilesWith A' D) → A'.card ≤ A.card) :
    Paqbr87A1.AbsorptionFree2 A
      ∧ Paqbr87A1.AbsorptionFree2 B := by
  classical
  have hAcard : 0 < A.card := Finset.card_pos.mpr hA
  have hB : B.Nonempty := by
    apply Finset.card_pos.mp
    rw [← hspec.1]
    exact hAcard
  have contra_step : ∀ {A₁ B₁ S₁ : Finset
        (ZMod (p ^ a) × ZMod (q ^ b))} {ℓ : ℕ},
      Paqbr83C3.SpectralPair2 A₁ B₁ → A₁ = sumset88 A S₁ →
      A₁.card = ℓ * A.card → 2 ≤ ℓ →
      (∀ D : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
        Paqbr82D2.TilesWith A₁ D →
        ∃ D', Paqbr82D2.TilesWith A D') → False := by
    intro A₁ B₁ S₁ ℓ hspec₁ hA₁eq hcard₁ hℓ htile
    have hA₁ : A₁.Nonempty := by
      apply Finset.card_pos.mp
      rw [hcard₁]
      exact Nat.mul_pos (by omega) hAcard
    have hA₁notile : ¬ ∃ D : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
        Paqbr82D2.TilesWith A₁ D :=
      fun ⟨D, hD⟩ => hAnotile (htile D hD)
    have hle := hmax A₁ B₁ hspec₁ hA₁ hA₁notile
    have hlt : A.card < A₁.card := by
      rw [hcard₁]
      nlinarith [hAcard, Nat.mul_le_mul_right A.card hℓ]
    omega
  by_cases hfreeA : Paqbr87A1.AbsorptionFree2 A
  · by_cases hfreeB : Paqbr87A1.AbsorptionFree2 B
    · exact ⟨hfreeA, hfreeB⟩
    · exfalso
      by_cases hP : Paqbr87A1.AbsFreeP B
      · have hQ : ¬ Paqbr87A1.AbsFreeQ B := fun h => hfreeB ⟨hP, h⟩
        obtain ⟨k, hk, habs⟩ := exists_absorbed_of_not_absFreeQ88 hQ
        obtain ⟨T, S, hspec', hcardA, -, -, -, htile, -, -⟩ :=
          malikiosis9_3_Q88 hp hq hpq ha hb hspec hB hk habs
        exact contra_step hspec' rfl hcardA hq.two_le htile
      · obtain ⟨k, hk, habs⟩ := exists_absorbed_of_not_absFreeP88 hP
        obtain ⟨T, S, hspec', hcardA, -, -, -, htile, -, -⟩ :=
          malikiosis9_3_P88 hp hq hpq ha hb hspec hB hk habs
        exact contra_step hspec' rfl hcardA hp.two_le htile
  · exfalso
    by_cases hP : Paqbr87A1.AbsFreeP A
    · have hQ : ¬ Paqbr87A1.AbsFreeQ A := fun h => hfreeA ⟨hP, h⟩
      obtain ⟨k, hk, habs⟩ := exists_absorbed_of_not_absFreeQ88 hQ
      obtain ⟨T, S, hspec', -, hcardA, -, -, -, htile, -⟩ :=
        malikiosis9_3_Q88 hp hq hpq ha hb hspec.symm hA hk habs
      exact contra_step hspec'.symm rfl hcardA hq.two_le htile
    · obtain ⟨k, hk, habs⟩ := exists_absorbed_of_not_absFreeP88 hP
      obtain ⟨T, S, hspec', -, hcardA, -, -, -, htile, -⟩ :=
        malikiosis9_3_P88 hp hq hpq ha hb hspec.symm hA hk habs
      exact contra_step hspec'.symm rfl hcardA hp.two_le htile


/-! ## Regression example with `p = 2` -/

/-- **Regression, `p = 2`**: in `ZMod (2^2) × ZMod (3^1)`,
`A = {(0,0), (0,1), (1,2)}` and `B = {(0,0), (0,1), (0,2)}`
form a spectral pair with `A[2^2·3] ≠ 0`, `B[2] ≠ 0`,
`B[2·3] = 0`, so Lemma 9.2 applies at `j = k = 0`; the unique
class is absorbed mod `2` and not equidistributed.  Also:
`{(0,0), (2,0)}` is a `p`-cycle union (Lemma 10.2, both
directions genuinely called), and the singleton spectral pair
extends to an absorption-free spectral pair (Lemma 9.6
genuinely called, strict). -/
theorem regression_p_eq_two88 :
    (∀ g h : ℕ, g < 2 ^ 0 → h < 3 ^ 0 →
      AbsorbedP88 (p := 2) (q := 3) (a := 2) (b := 1)
        {(0, 0), (0, 1), (0, 2)} 0 0 g h
      ∨ EquidistP88 (p := 2) (q := 3) (a := 2) (b := 1)
        {(0, 0), (0, 1), (0, 2)} 0 0 g h)
    ∧ ¬ EquidistP88 (p := 2) (q := 3) (a := 2) (b := 1)
        {(0, 0), (0, 1), (0, 2)} 0 0 0 0
    ∧ Paqbr87A2.pCycleUnion87 (p := 2) (q := 3) (a := 2) (b := 1)
        {(0, 0), (2, 0)}
    ∧ (∀ t : ℕ, t ≤ 1 →
        Paqbr87A2.mask87 (p := 2) (q := 3) (a := 2) (b := 1)
          {(0, 0), (2, 0)} 2 t = 0)
    ∧ ∃ S T : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1)),
        Paqbr83C3.SpectralPair2 (sumset88 {(0, 0)} S)
          (sumset88 {(0, 0)} T)
        ∧ Paqbr87A1.AbsorptionFree2 (sumset88 {(0, 0)} S)
        ∧ Paqbr87A1.AbsorptionFree2 (sumset88 {(0, 0)} T)
        ∧ ({(0, 0)} : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))).card
          < (sumset88 {(0, 0)} S).card := by
  classical
  set ζ : ℂ := ZMod.stdAddChar (1 : ZMod (3 ^ 1)) with hζdef
  set i4 : ℂ := ZMod.stdAddChar (1 : ZMod (2 ^ 2)) with hi4def
  have hζprim : IsPrimitiveRoot ζ 3 := by
    have h := prim_pow88 (ℓ := 3) (a := 1) (s := 1) (by norm_num)
      (by norm_num)
    simpa [hζdef] using h
  have hζsum : 1 + ζ + ζ ^ 2 = 0 := by
    have h := hζprim.geom_sum_eq_zero (by norm_num : 1 < 3)
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one] at h
    simpa [pow_zero, pow_one] using h
  have hζne : ζ ≠ 0 := by
    intro h
    rw [h] at hζsum
    norm_num at hζsum
  have hi4ne : i4 ≠ 1 := by
    have hprim : IsPrimitiveRoot i4 4 := by
      have h := prim_pow88 (ℓ := 2) (a := 2) (s := 2) (by norm_num)
        (by norm_num)
      simpa [hi4def] using h
    intro h
    rw [h] at hprim
    exact absurd (hprim.pow_eq_one_iff_dvd 1) (by norm_num)
  have hζ2 : ZMod.stdAddChar (2 : ZMod (3 ^ 1)) = ζ ^ 2 := by
    rw [show (2 : ZMod (3 ^ 1)) = 1 + 1 by decide,
      AddChar.map_add_eq_mul, ← pow_two, ← hζdef]
  have hζ4 : ZMod.stdAddChar (4 : ZMod (3 ^ 1)) = ζ := by
    rw [show (4 : ZMod (3 ^ 1)) = 1 by decide, ← hζdef]
  have hζm1 : ZMod.stdAddChar (-1 : ZMod (3 ^ 1)) = ζ ^ 2 := by
    rw [show (-1 : ZMod (3 ^ 1)) = 2 by decide, hζ2]
  have hζm2 : ZMod.stdAddChar (-2 : ZMod (3 ^ 1)) = ζ := by
    rw [show (-2 : ZMod (3 ^ 1)) = 1 by decide, ← hζdef]
  have hζm4 : ZMod.stdAddChar (-4 : ZMod (3 ^ 1)) = ζ ^ 2 := by
    rw [show (-4 : ZMod (3 ^ 1)) = 2 by decide, hζ2]
  have hζ3 : ZMod.stdAddChar (3 : ZMod (3 ^ 1)) = 1 := by
    rw [show (3 : ZMod (3 ^ 1)) = 0 by decide,
      AddChar.map_zero_eq_one]
  have hζ6 : ZMod.stdAddChar (6 : ZMod (3 ^ 1)) = 1 := by
    rw [show (6 : ZMod (3 ^ 1)) = 0 by decide,
      AddChar.map_zero_eq_one]
  have hi42 : ZMod.stdAddChar (2 : ZMod (2 ^ 2)) = i4 ^ 2 := by
    rw [show (2 : ZMod (2 ^ 2)) = 1 + 1 by decide,
      AddChar.map_add_eq_mul, ← pow_two, ← hi4def]
  -- The spectral pair.
  have hspec : Paqbr83C3.SpectralPair2
      ({(0, 0), (0, 1), (1, 2)} :
        Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1)))
      {(0, 0), (0, 1), (0, 2)} := by
    apply spectralPair2_of_one_sided88
    · decide
    · intro y hy z hz hyz
      have hsum_eq : (∑ x ∈ ({(0, 0), (0, 1), (1, 2)} :
            Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))),
            star (Paqbr83C3.char2 x y) * Paqbr83C3.char2 x z)
          = Paqbr83C3.fourier2 {(0, 0), (0, 1), (1, 2)} (z - y) := by
        unfold Paqbr83C3.fourier2
        apply Finset.sum_congr rfl
        intro x _
        rw [Paqbr84C1.char2_sub]
      rw [hsum_eq]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy hz
      rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl
      · exact absurd rfl hyz
      · rw [Paqbr83C3.fourier2, Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        norm_num [Paqbr83C3.char2, hζ2, hζ4, hζm1, hζm2, hζm4, ← hζdef]
        linear_combination hζsum
      · rw [Paqbr83C3.fourier2, Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        norm_num [Paqbr83C3.char2, hζ2, hζ4, hζm1, hζm2, hζm4, ← hζdef, pow_two]
        linear_combination hζsum
      · rw [Paqbr83C3.fourier2, Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        norm_num [Paqbr83C3.char2, hζ2, hζ4, hζm1, hζm2, hζm4, ← hζdef, pow_two]
        linear_combination hζsum
      · exact absurd rfl hyz
      · rw [Paqbr83C3.fourier2, Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        norm_num [Paqbr83C3.char2, hζ2, hζ4, hζm1, hζm2, hζm4, ← hζdef]
        linear_combination hζsum
      · rw [Paqbr83C3.fourier2, Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        norm_num [Paqbr83C3.char2, hζ2, hζ4, hζm1, hζm2, hζm4, ← hζdef]
        linear_combination hζsum
      · rw [Paqbr83C3.fourier2, Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        norm_num [Paqbr83C3.char2, hζ2, hζ4, hζm1, hζm2, hζm4, ← hζdef, pow_two]
        linear_combination hζsum
      · exact absurd rfl hyz
  -- The three mask values.
  have hmaskA : Paqbr87A2.mask87 (p := 2) (q := 3) (a := 2) (b := 1)
      ({(0, 0), (0, 1), (1, 2)} :
        Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))) (2 - 0) (1 - 0) ≠ 0 := by
    have hval : Paqbr87A2.mask87 (p := 2) (q := 3) (a := 2) (b := 1)
        ({(0, 0), (0, 1), (1, 2)} :
          Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))) (2 - 0) (1 - 0)
        = 1 + ζ + i4 * ζ ^ 2 := by
      rw [Paqbr87A2.mask87, Paqbr83C3.fourier2,
        Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      norm_num [Paqbr87A2.freq87, Paqbr83C3.char2, hζ2, ← hζdef,
        ← hi4def]
      ring
    rw [hval]
    intro h
    have h1 : ζ ^ 2 * (i4 - 1) = 0 := by
      linear_combination h - hζsum
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact hζne (pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp h2)
    · exact hi4ne (by linear_combination h2)
  have hmaskB1 : Paqbr87A2.mask87 (p := 2) (q := 3) (a := 2) (b := 1)
      ({(0, 0), (0, 1), (0, 2)} :
        Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))) (0 + 1) 0 ≠ 0 := by
    have hval : Paqbr87A2.mask87 (p := 2) (q := 3) (a := 2) (b := 1)
        ({(0, 0), (0, 1), (0, 2)} :
          Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))) (0 + 1) 0 = 3 := by
      rw [Paqbr87A2.mask87, Paqbr83C3.fourier2,
        Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      norm_num [Paqbr87A2.freq87, Paqbr83C3.char2, hζ3, hζ6]
    rw [hval]
    norm_num
  have hmaskB2 : Paqbr87A2.mask87 (p := 2) (q := 3) (a := 2) (b := 1)
      ({(0, 0), (0, 1), (0, 2)} :
        Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))) (0 + 1) (0 + 1) = 0 := by
    rw [Paqbr87A2.mask87, Paqbr83C3.fourier2,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    norm_num [Paqbr87A2.freq87, Paqbr83C3.char2, hζ2, ← hζdef]
    linear_combination hζsum
  obtain ⟨hdich, -⟩ := malikiosis9_2_P88 (p := 2) (q := 3) (a := 2)
    (b := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hspec (j := 0) (k := 0) (by norm_num) (by norm_num)
    hmaskA hmaskB1 hmaskB2
  refine ⟨hdich, ?_, ?_, ?_, ?_⟩
  · intro hequid
    have h := hequid 0 1 (by norm_num) (by norm_num)
    exact absurd h (by decide)
  · -- Lemma 10.2, mask-vanishing direction.
    have hmask : ∀ t : ℕ, t ≤ 1 →
        Paqbr87A2.mask87 (p := 2) (q := 3) (a := 2) (b := 1)
          ({(0, 0), (2, 0)} : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1)))
          2 t = 0 := by
      intro t ht
      interval_cases t
      · rw [Paqbr87A2.mask87, Paqbr83C3.fourier2,
          Finset.sum_insert (by decide), Finset.sum_singleton]
        norm_num [Paqbr87A2.freq87, Paqbr83C3.char2, hi42, hζ3,
          ← hi4def]
        have hi4sq : i4 ^ 2 = -1 := by
          have hprim : IsPrimitiveRoot i4 4 := by
            have h := prim_pow88 (ℓ := 2) (a := 2) (s := 2)
              (by norm_num) (by norm_num)
            simpa [hi4def] using h
          have h2 : (i4 ^ 2) ^ 2 = 1 := by
            rw [← pow_mul]
            exact hprim.pow_eq_one
          have hne : i4 ^ 2 ≠ 1 := by
            intro h
            exact absurd ((hprim.pow_eq_one_iff_dvd 2).mp h)
              (by norm_num)
          have : (i4 ^ 2 - 1) * (i4 ^ 2 + 1) = 0 := by
            linear_combination h2
          rcases mul_eq_zero.mp this with h | h
          · exact absurd (by linear_combination h) hne
          · linear_combination h
        linear_combination hi4sq
      · rw [Paqbr87A2.mask87, Paqbr83C3.fourier2,
          Finset.sum_insert (by decide), Finset.sum_singleton]
        norm_num [Paqbr87A2.freq87, Paqbr83C3.char2, hi42, hζ3,
          ← hi4def]
        have hi4sq : i4 ^ 2 = -1 := by
          have hprim : IsPrimitiveRoot i4 4 := by
            have h := prim_pow88 (ℓ := 2) (a := 2) (s := 2)
              (by norm_num) (by norm_num)
            simpa [hi4def] using h
          have h2 : (i4 ^ 2) ^ 2 = 1 := by
            rw [← pow_mul]
            exact hprim.pow_eq_one
          have hne : i4 ^ 2 ≠ 1 := by
            intro h
            exact absurd ((hprim.pow_eq_one_iff_dvd 2).mp h)
              (by norm_num)
          have : (i4 ^ 2 - 1) * (i4 ^ 2 + 1) = 0 := by
            linear_combination h2
          rcases mul_eq_zero.mp this with h | h
          · exact absurd (by linear_combination h) hne
          · linear_combination h
        linear_combination hi4sq
    exact ((malikiosis10_2_88 (p := 2) (q := 3) (a := 2) (b := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) {(0, 0), (2, 0)}).1).mp hmask
  · -- Lemma 10.2, converse direction.
    have hcycle : Paqbr87A2.pCycleUnion87 (p := 2) (q := 3) (a := 2)
        (b := 1)
        ({(0, 0), (2, 0)} : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))) := by
      intro x
      constructor
      · intro hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · right
          decide
        · left
          decide
      · intro hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        by_contra hcon
        push Not at hcon
        obtain ⟨h1, h2⟩ := hcon
        rcases hx with hx | hx
        · apply h2
          have hx2 : x = (2, 0) := by
            have h : x = (0, 0)
                - (((2 ^ (2 - 1) : ℕ) : ZMod (2 ^ 2)), 0) := by
              rw [← hx]
              abel
            rw [h]
            decide
          rw [hx2]
        · apply h1
          have hx2 : x = (0, 0) := by
            have h : x = (2, 0)
                - (((2 ^ (2 - 1) : ℕ) : ZMod (2 ^ 2)), 0) := by
              rw [← hx]
              abel
            rw [h]
            decide
          rw [hx2]
    exact fun t ht => ((malikiosis10_2_88 (p := 2) (q := 3) (a := 2)
      (b := 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) {(0, 0), (2, 0)}).1).mpr
      hcycle t ht
  · -- Lemma 9.6 on the singleton pair (strict: not
    -- absorption-free).
    have hspec1 : Paqbr83C3.SpectralPair2
        ({(0, 0)} : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))) {(0, 0)} := by
      refine ⟨rfl, ?_, ?_⟩ <;> intro y hy z hz hyz <;>
        simp at hy hz <;> subst hy <;> subst hz <;>
        exact absurd rfl hyz
    obtain ⟨S, T, hspec', hfreeA, hfreeB, -, hstrict⟩ :=
      malikiosis9_6_88 (p := 2) (q := 3) (a := 2) (b := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hspec1 (by simp)
    refine ⟨S, T, hspec', hfreeA, hfreeB, hstrict (Or.inl ?_)⟩
    intro hfree
    obtain ⟨u, hu, v, hv, -, hne⟩ := hfree.1 0 (by norm_num)
    simp at hu hv
    subst hu
    subst hv
    exact hne rfl

#check @malikiosis10_2_88
#check @malikiosis9_2_P88
#check @malikiosis9_2_Q88
#check @malikiosis9_3_P88
#check @malikiosis9_3_Q88
#check @malikiosis9_6_88
#check @absorptionFree_of_maximal88
#check @regression_p_eq_two88

#print axioms malikiosis10_2_88
#print axioms malikiosis9_2_P88
#print axioms malikiosis9_2_Q88
#print axioms malikiosis9_3_P88
#print axioms malikiosis9_3_Q88
#print axioms malikiosis9_6_88
#print axioms absorptionFree_of_maximal88
#print axioms regression_p_eq_two88


end Paqbr88A2
