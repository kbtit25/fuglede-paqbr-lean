module

public import Mathlib
public import PaqBRC.PaqbrBatch82B1
public import PaqBRC.PaqbrBatch83C3
public import PaqBRC.PaqbrBatch84D2

@[expose] public section

/-!
# Batch85 A2: P4 §5 steps 3–5 (no both-unmarked actual mixed zero)

Paper: `coordination/papers/paqbr/PAQBR-main.md` §5.  Work in
`G = ZMod (q^b) × ZMod (r^c)`, `q ≠ r` primes (either may be `2`),
`A` a finite set with selected lists `I ⊆ Icc 1 b`, `J ⊆ Icc 1 c`
(conductor orders, simultaneously the physical digit depths of
`A`'s own digit complement; depth `1` = lowest digit).

## A1 interface (steps 1–2 outputs, consumed as explicit hypotheses)

The A1 line formalizes §5 steps 1–2 (actual CM digital complement,
unit-invariance, difference valuation exclusion).  This module does
not wait for it: the two literal outputs of steps 1–2 are taken as
explicitly named hypotheses, stated verbatim in every signature
that uses them (no new supply `Prop`, nothing packaged as
unconditional):

* `hOnePer85A2` — step 2 conclusion: `A` injects into its selected
  digit tuple and cardinalities match, i.e. every selected word
  pair `(α : I → Fin q, β : J → Fin r)` is realized by exactly one
  `a ∈ A` (`word85A2` below is the selected digit tuple).
* `hDiffOR85A2` — step 2 difference valuation exclusion: for
  distinct `a, a' ∈ A`, at least one nontrivial first differing
  physical digit depth lies in `I` (q-axis) or in `J` (r-axis).

## What is proved here (steps 3–5)

Given `1 ≤ i ≤ b`, `1 ≤ j ≤ c`, `i ∉ I`, `j ∉ J` and an actual
mixed zero `ξ` with `addOrderOf ξ.1 = q^i`, `addOrderOf ξ.2 = r^j`,
`fourier2 A ξ = 0`, contradiction:

* Step 3 (`additive85A2`): for every actual lower-prefix pair
  `(g mod q^(i-1), h mod r^(j-1))` the `q × r` child count table
  at levels `i, j` is additive, via the Batch82 B1 native table
  applied to the compressed weight
  `μ x y = #{a ∈ A : a.1.val % q^i = x, a.2.val % r^j = y}` at the
  primitive roots `stdAddChar ξ.1`, `stdAddChar ξ.2`.
* Step 4 (`share85A2`, `row_or_col85A2`): fix selected lower words
  `α, β`; the actual group `E = lowerFiber85A2 …` has
  `|E| = q^U * r^V` (`U` = selected q depths above `i`, `V` =
  selected r depths above `j`) by complete-word uniqueness.
  Projected pairs `(a.1.val % q^i, a.2.val % r^j)` of `E` pairwise
  share a coordinate by `hDiffOR85A2`, hence lie in one row or one
  column.
* Step 5 (`fixed_q_false85A2`): if the q through-`i` prefix is
  fixed on `E`, each actual lower-prefix table in `E` is supported
  in one q row, so additive balance makes its r-column counts
  uniform; each such count is a multiple of `r^V` (grouping by
  complete q selected word: a full word contributes all `r^V`
  r-tail words at one r through-`j` prefix, by `hDiffOR85A2`).
  Hence `r^(V+1) ∣ |E| = q^U * r^V`, so `r ∣ q^U`, contradicting
  `q ≠ r`.  The r-fixed case is the same lemma with axes swapped.

Top: `no_both_unmarked_mixed_zero85A2`.  Residuals are exactly
`hOnePer85A2` and `hDiffOR85A2` (A1 steps 1–2) plus the mixed
zero itself; A3 consumes this with genuine mate difference zeros.
-/

namespace Paqbr85A2

open Finset

/-! ## Digits, selected words, lower fibers, child counts -/

/-- Physical digit of `x : ZMod (p^e)` at depth `d` (depth `1` =
lowest digit, place `p^(d-1)`), as a natural number `< p`. -/
def digit85A2 (p : ℕ) {e : ℕ} (x : ZMod (p ^ e)) (d : ℕ) : ℕ :=
  (x.val / p ^ (d - 1)) % p

theorem digit85A2_lt {p : ℕ} (hp : 0 < p) {e : ℕ}
    (x : ZMod (p ^ e)) (d : ℕ) : digit85A2 p x d < p :=
  Nat.mod_lt _ hp

/-- Selected digit tuple (word) of `x` at the depths in `I`. -/
def word85A2 {p e : ℕ} (hp : 0 < p) (I : Finset ℕ)
    (x : ZMod (p ^ e)) : I → Fin p :=
  fun d => ⟨digit85A2 p x d.1, digit85A2_lt hp x d.1⟩

theorem word85A2_apply {p e : ℕ} (hp : 0 < p) (I : Finset ℕ)
    (x : ZMod (p ^ e)) (d : I) :
    (word85A2 hp I x d : ℕ) = digit85A2 p x d.1 := rfl

/-- Paper §5 step 4 group `E`: points of `A` whose selected lower
q word (depths in `I` below `i`) is `α` and whose selected lower
r word (depths in `J` below `j`) is `β`. -/
def lowerFiber85A2 {q r b c : ℕ} (hq : 0 < q) (hr : 0 < r)
    (A : Finset (ZMod (q ^ b) × ZMod (r ^ c)))
    (I J : Finset ℕ) (i j : ℕ) (α : I → Fin q) (β : J → Fin r) :
    Finset (ZMod (q ^ b) × ZMod (r ^ c)) :=
  A.filter fun a =>
    (∀ d : I, d.1 < i → word85A2 hq I a.1 d = α d) ∧
    (∀ d : J, d.1 < j → word85A2 hr J a.2 d = β d)

theorem mem_lowerFiber85A2 {q r b c : ℕ} {hq : 0 < q} {hr : 0 < r}
    {A : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    {I J : Finset ℕ} {i j : ℕ} {α : I → Fin q} {β : J → Fin r}
    {a : ZMod (q ^ b) × ZMod (r ^ c)} :
    a ∈ lowerFiber85A2 hq hr A I J i j α β ↔
      a ∈ A ∧ (∀ d : I, d.1 < i → word85A2 hq I a.1 d = α d) ∧
        (∀ d : J, d.1 < j → word85A2 hr J a.2 d = β d) := by
  simp [lowerFiber85A2]

/-- Actual child count at levels `i, j` over the literal
lower-prefix pair `(g, h)`: points of `A` with q lower prefix
`g = a.1.val % q^(i-1)`, q child digit `s` at depth `i`, r lower
prefix `h = a.2.val % r^(j-1)`, r child digit `t` at depth `j`
(all higher digits arbitrary). -/
def childCount85A2 {q r b c : ℕ}
    (A : Finset (ZMod (q ^ b) × ZMod (r ^ c)))
    (i j g h s t : ℕ) : ℕ :=
  (A.filter fun a =>
    a.1.val % q ^ (i - 1) = g ∧ digit85A2 q a.1 i = s ∧
    a.2.val % r ^ (j - 1) = h ∧ digit85A2 r a.2 j = t).card

/-! ## Digit / prefix lemmas -/

/-- Through-`i` prefix decomposition: `val % p^i` is the lower
prefix plus the depth-`i` digit at place `p^(i-1)`. -/
theorem through_decomp85A2 {p e : ℕ} (hp : 0 < p) {i : ℕ}
    (hi : 1 ≤ i) (x : ZMod (p ^ e)) :
    x.val % p ^ i
      = x.val % p ^ (i - 1) + digit85A2 p x i * p ^ (i - 1) := by
  set A := p ^ (i - 1) with hA
  have hApos : 0 < A := pow_pos hp _
  have hpi : p ^ i = A * p := by
    conv_lhs => rw [← Nat.sub_add_cancel hi]
    rw [pow_succ, hA]
  have hrep : x.val = (x.val % A + (x.val / A) % p * A)
      + (A * p) * ((x.val / A) / p) := by
    have h1 : A * (x.val / A) + x.val % A = x.val := Nat.div_add_mod _ _
    have h2 : p * ((x.val / A) / p) + (x.val / A) % p = x.val / A :=
      Nat.div_add_mod _ _
    linear_combination -h1 - A * h2
  have hlt : x.val % A + (x.val / A) % p * A < A * p := by
    have hu : x.val % A < A := Nat.mod_lt _ hApos
    have hv : (x.val / A) % p < p := Nat.mod_lt _ hp
    calc x.val % A + (x.val / A) % p * A
        < A + (x.val / A) % p * A := by omega
      _ = ((x.val / A) % p + 1) * A := by ring
      _ ≤ p * A := Nat.mul_le_mul_right A hv
      _ = A * p := by ring
  have hmod : x.val % (A * p)
      = x.val % A + (x.val / A) % p * A := by
    conv_lhs => rw [hrep]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [hpi]
  exact hmod

/-- The lower prefix is the through-`i` prefix reduced mod
`p^(i-1)`. -/
theorem lower_eq_through_mod85A2 {p e i : ℕ} (hi : 1 ≤ i)
    (x : ZMod (p ^ e)) :
    (x.val % p ^ i) % p ^ (i - 1) = x.val % p ^ (i - 1) :=
  Nat.mod_mod_of_dvd _ (pow_dvd_pow p (by omega))

/-- The depth-`i` digit is the through-`i` prefix divided by
`p^(i-1)`. -/
theorem digit_eq_through_div85A2 {p e : ℕ} (hp : 0 < p) {i : ℕ}
    (hi : 1 ≤ i) (x : ZMod (p ^ e)) :
    digit85A2 p x i = (x.val % p ^ i) / p ^ (i - 1) := by
  rw [through_decomp85A2 hp hi x]
  have hApos : 0 < p ^ (i - 1) := pow_pos hp _
  have hlt : x.val % p ^ (i - 1) < p ^ (i - 1) := Nat.mod_lt _ hApos
  have hdiv : (x.val % p ^ (i - 1) + digit85A2 p x i * p ^ (i - 1))
      / p ^ (i - 1) = digit85A2 p x i := by
    rw [Nat.mul_comm (digit85A2 p x i) (p ^ (i - 1)),
      Nat.add_mul_div_left _ _ hApos, Nat.div_eq_of_lt hlt, zero_add]
  exact hdiv.symm

/-- A digit at depth `d < i` is determined by the lower prefix
`val % p^(i-1)`. -/
theorem digit_eq_of_lower_eq85A2 {p e : ℕ} (hp : 0 < p)
    {i d : ℕ} (hd1 : 1 ≤ d) (hdi : d < i)
    {x y : ZMod (p ^ e)}
    (h : x.val % p ^ (i - 1) = y.val % p ^ (i - 1)) :
    digit85A2 p x d = digit85A2 p y d := by
  rw [digit_eq_through_div85A2 hp hd1 x,
    digit_eq_through_div85A2 hp hd1 y]
  have hmod : x.val % p ^ d = y.val % p ^ d := by
    have e1 : (x.val % p ^ (i - 1)) % p ^ d = x.val % p ^ d :=
      Nat.mod_mod_of_dvd _ (pow_dvd_pow p (by omega))
    have e2 : (y.val % p ^ (i - 1)) % p ^ d = y.val % p ^ d :=
      Nat.mod_mod_of_dvd _ (pow_dvd_pow p (by omega))
    rw [← e1, ← e2, h]
  rw [hmod]

/-- Equal digits at depths `1 … i` give equal through-`i`
prefixes. -/
theorem eq_through_of_digit_eq85A2 {p e : ℕ} (hp : 0 < p)
    (x y : ZMod (p ^ e)) :
    ∀ i : ℕ, (∀ d : ℕ, 1 ≤ d → d ≤ i →
        digit85A2 p x d = digit85A2 p y d) →
      x.val % p ^ i = y.val % p ^ i := by
  intro i
  induction i with
  | zero => intro _; simp only [pow_zero, Nat.mod_one]
  | succ i ih =>
    intro hdig
    have hi1 : 1 ≤ i + 1 := by omega
    rw [through_decomp85A2 hp hi1 x, through_decomp85A2 hp hi1 y]
    have hsub : i + 1 - 1 = i := by omega
    rw [hsub, ih (fun d hd1 hdi => hdig d hd1 (by omega)),
      hdig (i + 1) hi1 le_rfl]

/-- Distinct through-`i` prefixes first differ at some depth
`1 ≤ d ≤ i` (digits agree below `d`, differ at `d`). -/
theorem exists_firstDiff_of_through_ne85A2 {p e : ℕ} (hp : 0 < p)
    {i : ℕ} {x y : ZMod (p ^ e)}
    (h : x.val % p ^ i ≠ y.val % p ^ i) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ i ∧
      (∀ e' : ℕ, 1 ≤ e' → e' < d →
        digit85A2 p x e' = digit85A2 p y e') ∧
      digit85A2 p x d ≠ digit85A2 p y d := by
  have hex : ∃ d : ℕ, 1 ≤ d ∧ d ≤ i ∧
      digit85A2 p x d ≠ digit85A2 p y d := by
    by_contra hcon
    push Not at hcon
    exact h (eq_through_of_digit_eq85A2 hp x y i
      (fun d hd1 hdi => hcon d hd1 hdi))
  set d := Nat.find hex with hd
  obtain ⟨hd1, hdi, hdne⟩ := Nat.find_spec hex
  refine ⟨d, hd1, hdi, ?_, hdne⟩
  intro e' he1 hed
  by_contra hne
  exact Nat.find_min hex hed ⟨he1, by omega, hne⟩

/-- First differing depth is unique. -/
theorem firstDiff_unique85A2 {p e : ℕ} {x y : ZMod (p ^ e)}
    {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (h₁ : (∀ e' : ℕ, 1 ≤ e' → e' < d₁ →
        digit85A2 p x e' = digit85A2 p y e') ∧
      digit85A2 p x d₁ ≠ digit85A2 p y d₁)
    (h₂ : (∀ e' : ℕ, 1 ≤ e' → e' < d₂ →
        digit85A2 p x e' = digit85A2 p y e') ∧
      digit85A2 p x d₂ ≠ digit85A2 p y d₂) :
    d₁ = d₂ := by
  rcases lt_trichotomy d₁ d₂ with h | h | h
  · exact absurd (h₂.1 d₁ hd₁ h) h₁.2
  · exact h
  · exact absurd (h₁.1 d₂ hd₂ h) h₂.2


/-! ## Step 3: additive child count table from a primitive mixed zero -/

/-- Through-`i` prefix value `g + s * p^(i-1)` iff lower prefix
`g` and depth-`i` digit `s` (for `g < p^(i-1)`). -/
theorem through_eq_iff85A2 {p e : ℕ} (hp : 0 < p) {i : ℕ}
    (hi : 1 ≤ i) {g s : ℕ} (hg : g < p ^ (i - 1))
    (x : ZMod (p ^ e)) :
    x.val % p ^ i = g + s * p ^ (i - 1) ↔
      x.val % p ^ (i - 1) = g ∧ digit85A2 p x i = s := by
  have hApos : 0 < p ^ (i - 1) := pow_pos hp _
  have hlow : x.val % p ^ (i - 1) < p ^ (i - 1) :=
    Nat.mod_lt _ hApos
  constructor
  · intro h
    rw [through_decomp85A2 hp hi x] at h
    constructor
    · have hmod := congrArg (· % p ^ (i - 1)) h
      rwa [Nat.mul_comm (digit85A2 p x i) (p ^ (i - 1)),
        Nat.mul_comm s (p ^ (i - 1)),
        Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hlow, Nat.mod_eq_of_lt hg] at hmod
    · have hdiv := congrArg (· / p ^ (i - 1)) h
      rwa [Nat.mul_comm (digit85A2 p x i) (p ^ (i - 1)),
        Nat.mul_comm s (p ^ (i - 1)),
        Nat.add_mul_div_left _ _ hApos,
        Nat.add_mul_div_left _ _ hApos,
        Nat.div_eq_of_lt hlow, Nat.div_eq_of_lt hg,
        zero_add, zero_add] at hdiv
  · rintro ⟨h1, h2⟩
    rw [through_decomp85A2 hp hi x, h1, h2]

/-- `n • ξ` depends only on `n % addOrderOf ξ`. -/
theorem nsmul_mod_eq85A2 {N : ℕ} {ξ : ZMod N} {m : ℕ}
    (hξ : addOrderOf ξ = m) (n : ℕ) :
    (n % m) • ξ = n • ξ := by
  conv_rhs => rw [← Nat.mod_add_div n m]
  rw [add_nsmul, mul_nsmul]
  have h0 : m • ξ = 0 := by
    rw [← hξ]
    exact addOrderOf_nsmul_eq_zero ξ
  rw [h0, smul_zero, add_zero]

/-- **Step 3**: a primitive mixed zero of orders `q^i, r^j`
(`1 ≤ i`, `1 ≤ j`) makes every actual lower-prefix `q × r` child
count table at levels `i, j` additive.  No marked/unmarked
assumption is used here; that enters in steps 4–5. -/
theorem additive85A2 {q r b c : ℕ} [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {A : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    {ξ : ZMod (q ^ b) × ZMod (r ^ c)}
    (hξq : addOrderOf ξ.1 = q ^ i)
    (hξr : addOrderOf ξ.2 = r ^ j)
    (hzero : Paqbr83C3.fourier2 A ξ = 0) :
    ∀ g : ℕ, g < q ^ (i - 1) → ∀ h : ℕ, h < r ^ (j - 1) →
      ∃ Aq Br : ℕ → ℕ, ∀ s : ℕ, s < q → ∀ t : ℕ, t < r →
        childCount85A2 A i j g h s t = Aq s + Br t := by
  classical
  -- Compressed weight on through-`i` / through-`j` prefixes.
  set μ : ℕ → ℕ → ℕ := fun x y =>
    (A.filter fun a =>
      a.1.val % q ^ i = x ∧ a.2.val % r ^ j = y).card with hμ
  have hα : IsPrimitiveRoot (ZMod.stdAddChar ξ.1) (q ^ i) := by
    have h := Paqbr84D2.isPrimitiveRoot_stdAddChar_of_addOrderOf ξ.1
    rwa [hξq] at h
  have hβ : IsPrimitiveRoot (ZMod.stdAddChar ξ.2) (r ^ j) := by
    have h := Paqbr84D2.isPrimitiveRoot_stdAddChar_of_addOrderOf ξ.2
    rwa [hξr] at h
  -- Character value at `a` as powers of the primitive roots of the
  -- through-prefixes.
  have hterm : ∀ a : ZMod (q ^ b) × ZMod (r ^ c),
      (ZMod.stdAddChar ξ.1) ^ (a.1.val % q ^ i)
        * (ZMod.stdAddChar ξ.2) ^ (a.2.val % r ^ j)
      = Paqbr83C3.char2 a ξ := by
    intro a
    have e1 : (ZMod.stdAddChar ξ.1) ^ (a.1.val % q ^ i)
        = ZMod.stdAddChar (a.1 * ξ.1) := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_mod_eq85A2 hξq,
        nsmul_eq_mul, ZMod.natCast_val, ZMod.cast_id]
    have e2 : (ZMod.stdAddChar ξ.2) ^ (a.2.val % r ^ j)
        = ZMod.stdAddChar (a.2 * ξ.2) := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_mod_eq85A2 hξr,
        nsmul_eq_mul, ZMod.natCast_val, ZMod.cast_id]
    rw [e1, e2]
    rfl
  -- The compressed moment is the Fourier zero.
  have hmoment : Paqbr82B1.moment2 μ (q ^ i) (r ^ j)
      (ZMod.stdAddChar ξ.1) (ZMod.stdAddChar ξ.2) = 0 := by
    have hsum : Paqbr82B1.moment2 μ (q ^ i) (r ^ j)
        (ZMod.stdAddChar ξ.1) (ZMod.stdAddChar ξ.2)
        = ∑ a ∈ A, Paqbr83C3.char2 a ξ := by
      rw [Paqbr82B1.moment2, ← Finset.sum_product']
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun a : ZMod (q ^ b) × ZMod (r ^ c) =>
          (a.1.val % q ^ i, a.2.val % r ^ j))
        (t := Finset.range (q ^ i) ×ˢ Finset.range (r ^ j))
        (f := fun a => Paqbr83C3.char2 a ξ)]
      · apply Finset.sum_congr rfl
        rintro ⟨x, y⟩ hxy
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
          at hxy
        have hfiber : A.filter (fun a =>
              (a.1.val % q ^ i, a.2.val % r ^ j) = (x, y))
            = A.filter (fun a =>
              a.1.val % q ^ i = x ∧ a.2.val % r ^ j = y) := by
          apply Finset.filter_congr
          intro a _
          simp [Prod.ext_iff]
        rw [hfiber]
        rw [Finset.sum_congr rfl (g := fun _ =>
          (ZMod.stdAddChar ξ.1) ^ x
            * (ZMod.stdAddChar ξ.2) ^ y)
          (fun a ha => by
            rw [Finset.mem_filter] at ha
            rw [← hterm a, ha.2.1, ha.2.2])]
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
      · intro a _
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨Nat.mod_lt _ (pow_pos hq.pos i),
          Nat.mod_lt _ (pow_pos hr.pos j)⟩
    rw [hsum]
    exact hzero
  intro g hg h hh
  obtain ⟨Aq, Br, htab, -⟩ := Paqbr82B1.full_table_additive82B1
    hq hr hqr hi hj hα hβ hmoment hg hh
  refine ⟨Aq, Br, fun s hs t ht => ?_⟩
  have hcount : childCount85A2 A i j g h s t
      = μ (g + s * q ^ (i - 1)) (h + t * r ^ (j - 1)) := by
    rw [childCount85A2, hμ]
    congr 1
    apply Finset.filter_congr
    intro a _
    rw [through_eq_iff85A2 hq.pos hi hg a.1,
      through_eq_iff85A2 hr.pos hj hh a.2]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨h1, h2, h3, h4⟩
  rw [hcount]
  exact htab s hs t ht


/-! ## Step 4 counting: complete-word uniqueness gives `|E| = q^U r^V` -/

/-- Cardinal of the step-4 group `E` from one-per-selected-word:
free complete-word choices are exactly the selected depths above
`i` (resp. `j`).  `U := Fintype.card {d : I // i < d.1}` is
`#(I ∩ (i, b])` and `V := Fintype.card {d : J // j < d.1}` is
`#(J ∩ (j, c])` in the paper's notation. -/
theorem card_lowerFiber85A2 {q r b c : ℕ} (hq : 0 < q) (hr : 0 < r)
    {A : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    {I J : Finset ℕ} {i j : ℕ} (hiI : i ∉ I) (hjJ : j ∉ J)
    (hOnePer85A2 : ∀ α : I → Fin q, ∀ β : J → Fin r,
      ∃! a, a ∈ A ∧ word85A2 hq I a.1 = α
        ∧ word85A2 hr J a.2 = β)
    (α : I → Fin q) (β : J → Fin r) :
    (lowerFiber85A2 hq hr A I J i j α β).card
      = q ^ (Fintype.card {d : I // i < d.1})
        * r ^ (Fintype.card {d : J // j < d.1}) := by
  classical
  -- Chosen realization of each complete word pair, with uniqueness.
  have key : ∀ γ : I → Fin q, ∀ δ : J → Fin r,
      ∃ a, a ∈ A ∧ word85A2 hq I a.1 = γ
        ∧ word85A2 hr J a.2 = δ :=
    fun γ δ => (hOnePer85A2 γ δ).exists
  choose! f hfA hfQ hfR using key
  have huniq : ∀ (γ : I → Fin q) (δ : J → Fin r)
      (a : ZMod (q ^ b) × ZMod (r ^ c)),
      a ∈ A → word85A2 hq I a.1 = γ → word85A2 hr J a.2 = δ →
      a = f γ δ :=
    fun γ δ a ha h1 h2 =>
      (hOnePer85A2 γ δ).unique ⟨ha, h1, h2⟩
        ⟨hfA γ δ, hfQ γ δ, hfR γ δ⟩
  -- Extend an upper word by the fixed lower word.
  set γof : ({d : I // i < d.1} → Fin q) → (I → Fin q) :=
    fun u d => if h : i < d.1 then u ⟨d, h⟩ else α d with hγof
  set δof : ({d : J // j < d.1} → Fin r) → (J → Fin r) :=
    fun v d => if h : j < d.1 then v ⟨d, h⟩ else β d with hδof
  have hγ_lower : ∀ (u : {d : I // i < d.1} → Fin q) (d : I),
      d.1 < i → γof u d = α d := by
    intro u d hd
    simp only [hγof]
    exact dite_eq_right (by omega)
  have hδ_lower : ∀ (v : {d : J // j < d.1} → Fin r) (d : J),
      d.1 < j → δof v d = β d := by
    intro v d hd
    simp only [hδof]
    exact dite_eq_right (by omega)
  have hγ_upper : ∀ (u : {d : I // i < d.1} → Fin q) (d : I)
      (h : i < d.1), γof u d = u ⟨d, h⟩ := by
    intro u d h
    simp only [hγof]
    exact dite_eq_left h
  have hδ_upper : ∀ (v : {d : J // j < d.1} → Fin r) (d : J)
      (h : j < d.1), δof v d = v ⟨d, h⟩ := by
    intro v d h
    simp only [hδof]
    exact dite_eq_left h
  rw [← Fintype.card_coe]
  have hcard : Fintype.card
        {a // a ∈ lowerFiber85A2 hq hr A I J i j α β}
      = Fintype.card (({d : I // i < d.1} → Fin q)
          × ({d : J // j < d.1} → Fin r)) := by
    apply Fintype.card_congr
    refine ⟨fun a => (fun d => word85A2 hq I a.1.1 d.1,
        fun d => word85A2 hr J a.1.2 d.1),
      fun uv => ⟨f (γof uv.1) (δof uv.2), ?_⟩, ?_, ?_⟩
    · rw [mem_lowerFiber85A2]
      refine ⟨hfA _ _, fun d hd => ?_, fun d hd => ?_⟩
      · rw [hfQ]
        exact hγ_lower uv.1 d hd
      · rw [hfR]
        exact hδ_lower uv.2 d hd
    · rintro ⟨a, ha⟩
      rw [mem_lowerFiber85A2] at ha
      obtain ⟨haA, hlowQ, hlowR⟩ := ha
      apply Subtype.ext
      show f (γof (fun d => word85A2 hq I a.1 d.1))
          (δof (fun d => word85A2 hr J a.2 d.1)) = a
      symm
      apply huniq
      · exact haA
      · funext d
        by_cases h : i < d.1
        · exact (hγ_upper (fun d => word85A2 hq I a.1 d.1) d h).symm
        · have hdlt : d.1 < i := by
            have hne : d.1 ≠ i := fun he => hiI (he ▸ d.2)
            omega
          exact (hlowQ d hdlt).trans
            (hγ_lower (fun d => word85A2 hq I a.1 d.1) d hdlt).symm
      · funext d
        by_cases h : j < d.1
        · exact (hδ_upper (fun d => word85A2 hr J a.2 d.1) d h).symm
        · have hdlt : d.1 < j := by
            have hne : d.1 ≠ j := fun he => hjJ (he ▸ d.2)
            omega
          exact (hlowR d hdlt).trans
            (hδ_lower (fun d => word85A2 hr J a.2 d.1) d hdlt).symm
    · rintro ⟨u, v⟩
      apply Prod.ext
      · funext d
        show word85A2 hq I (f (γof u) (δof v)).1 d.1 = u d
        rw [hfQ]
        exact hγ_upper u d.1 d.2
      · funext d
        show word85A2 hr J (f (γof u) (δof v)).2 d.1 = v d
        rw [hfR]
        exact hδ_upper v d.1 d.2
  rw [hcard]
  simp [Fintype.card_prod, Fintype.card_pi]

/-- Fixing a complete q selected word extending `α` inside `E`
leaves exactly the `r^V` r-tail choices (complete selected word
uniqueness, step 5 contribution count). -/
theorem card_lowerFiber_filter_wordQ85A2 {q r b c : ℕ}
    (hq : 0 < q) (hr : 0 < r)
    {A : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    {I J : Finset ℕ} {i j : ℕ}
    (hI : I ⊆ Finset.Icc 1 b) (_hiI : i ∉ I) (hjJ : j ∉ J)
    (hOnePer85A2 : ∀ α : I → Fin q, ∀ β : J → Fin r,
      ∃! a, a ∈ A ∧ word85A2 hq I a.1 = α
        ∧ word85A2 hr J a.2 = β)
    (α : I → Fin q) (β : J → Fin r) {γ : I → Fin q}
    (hγ : ∀ d : I, d.1 < i → γ d = α d) :
    ((lowerFiber85A2 hq hr A I J i j α β).filter
        (fun a => word85A2 hq I a.1 = γ)).card
      = r ^ (Fintype.card {d : J // j < d.1}) := by
  classical
  have hfilter : (lowerFiber85A2 hq hr A I J i j α β).filter
        (fun a => word85A2 hq I a.1 = γ)
      = lowerFiber85A2 hq hr A I J (b + 1) j γ β := by
    ext a
    simp only [Finset.mem_filter, mem_lowerFiber85A2]
    constructor
    · rintro ⟨⟨haA, -, hlowR⟩, hword⟩
      exact ⟨haA, fun d _ => by rw [hword], hlowR⟩
    · rintro ⟨haA, hlowQ, hlowR⟩
      have hword : word85A2 hq I a.1 = γ := by
        funext d
        apply hlowQ
        have hd := Finset.mem_Icc.mp (hI d.2)
        omega
      refine ⟨⟨haA, fun d hd => ?_, hlowR⟩, hword⟩
      rw [hword]
      exact hγ d hd
  have hbI : b + 1 ∉ I := by
    intro h
    have hd := Finset.mem_Icc.mp (hI h)
    omega
  have hcard0 : Fintype.card {d : I // b + 1 < d.1} = 0 := by
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨fun d => ?_⟩
    have hd := Finset.mem_Icc.mp (hI d.1.2)
    omega
  rw [hfilter, card_lowerFiber85A2 hq hr hbI hjJ hOnePer85A2 γ β,
    hcard0]
  simp


/-! ## Step 4: projected pairs share an axis; one row or one column -/

/-- **Step 4, sharing**: any two points of `E` share their q
through-`i` prefix or their r through-`j` prefix.  Otherwise both
first differing depths are `≤ i`, `≤ j`, hence unmarked (selected
lower words agree and `i ∉ I`, `j ∉ J`), contradicting the actual
difference OR from step 2. -/
theorem share85A2 {q r b c : ℕ} (hq : q.Prime) (hr : r.Prime)
    {A : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    {I J : Finset ℕ} {i j : ℕ}
    (hI : I ⊆ Finset.Icc 1 b) (hJ : J ⊆ Finset.Icc 1 c)
    (hiI : i ∉ I) (hjJ : j ∉ J)
    (hDiffOR85A2 : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' →
      (∃ d ∈ I, (∀ e : ℕ, 1 ≤ e → e < d →
          digit85A2 q a.1 e = digit85A2 q a'.1 e)
        ∧ digit85A2 q a.1 d ≠ digit85A2 q a'.1 d)
      ∨ (∃ d ∈ J, (∀ e : ℕ, 1 ≤ e → e < d →
          digit85A2 r a.2 e = digit85A2 r a'.2 e)
        ∧ digit85A2 r a.2 d ≠ digit85A2 r a'.2 d))
    (α : I → Fin q) (β : J → Fin r)
    {a a' : ZMod (q ^ b) × ZMod (r ^ c)}
    (ha : a ∈ lowerFiber85A2 hq.pos hr.pos A I J i j α β)
    (ha' : a' ∈ lowerFiber85A2 hq.pos hr.pos A I J i j α β) :
    a.1.val % q ^ i = a'.1.val % q ^ i
      ∨ a.2.val % r ^ j = a'.2.val % r ^ j := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨hqne, hrne⟩ := hcon
  rw [mem_lowerFiber85A2] at ha ha'
  obtain ⟨haA, hlowQ, hlowR⟩ := ha
  obtain ⟨ha'A, hlowQ', hlowR'⟩ := ha'
  have hne : a ≠ a' := fun he => hqne (by rw [he])
  obtain ⟨dq, hdq1, hdqi, hdqagree, hdqne⟩ :=
    exists_firstDiff_of_through_ne85A2 hq.pos hqne
  obtain ⟨dr, hdr1, hdrj, hdragree, hdrne⟩ :=
    exists_firstDiff_of_through_ne85A2 hr.pos hrne
  have hdqI : dq ∉ I := by
    intro hdq
    have hdqlt : dq < i := by
      have hne' : dq ≠ i := fun he => hiI (he ▸ hdq)
      omega
    have e1 := hlowQ ⟨dq, hdq⟩ hdqlt
    have e2 := hlowQ' ⟨dq, hdq⟩ hdqlt
    have e3 : digit85A2 q a.1 dq = digit85A2 q a'.1 dq := by
      have := congrArg Fin.val (e1.trans e2.symm)
      simpa [word85A2] using this
    exact hdqne e3
  have hdrJ : dr ∉ J := by
    intro hdr
    have hdrlt : dr < j := by
      have hne' : dr ≠ j := fun he => hjJ (he ▸ hdr)
      omega
    have e1 := hlowR ⟨dr, hdr⟩ hdrlt
    have e2 := hlowR' ⟨dr, hdr⟩ hdrlt
    have e3 : digit85A2 r a.2 dr = digit85A2 r a'.2 dr := by
      have := congrArg Fin.val (e1.trans e2.symm)
      simpa [word85A2] using this
    exact hdrne e3
  rcases hDiffOR85A2 a haA a' ha'A hne with
    ⟨d, hdI, hagree, hdne⟩ | ⟨d, hdJ, hagree, hdne⟩
  · have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (hI hdI)).1
    have heq : d = dq :=
      firstDiff_unique85A2 hd1 hdq1 ⟨hagree, hdne⟩
        ⟨hdqagree, hdqne⟩
    exact hdqI (heq ▸ hdI)
  · have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (hJ hdJ)).1
    have heq : d = dr :=
      firstDiff_unique85A2 hd1 hdr1 ⟨hagree, hdne⟩
        ⟨hdragree, hdrne⟩
    exact hdrJ (heq ▸ hdJ)

/-- **Step 4, one row or one column**: all points of `E` have the
same q through-`i` prefix, or all have the same r through-`j`
prefix (pairwise coordinate-intersecting projected pairs). -/
theorem row_or_col85A2 {q r b c : ℕ} (hq : q.Prime) (hr : r.Prime)
    {A : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    {I J : Finset ℕ} {i j : ℕ}
    (hI : I ⊆ Finset.Icc 1 b) (hJ : J ⊆ Finset.Icc 1 c)
    (hiI : i ∉ I) (hjJ : j ∉ J)
    (hDiffOR85A2 : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' →
      (∃ d ∈ I, (∀ e : ℕ, 1 ≤ e → e < d →
          digit85A2 q a.1 e = digit85A2 q a'.1 e)
        ∧ digit85A2 q a.1 d ≠ digit85A2 q a'.1 d)
      ∨ (∃ d ∈ J, (∀ e : ℕ, 1 ≤ e → e < d →
          digit85A2 r a.2 e = digit85A2 r a'.2 e)
        ∧ digit85A2 r a.2 d ≠ digit85A2 r a'.2 d))
    (α : I → Fin q) (β : J → Fin r)
    {a0 : ZMod (q ^ b) × ZMod (r ^ c)}
    (ha0 : a0 ∈ lowerFiber85A2 hq.pos hr.pos A I J i j α β) :
    (∀ a ∈ lowerFiber85A2 hq.pos hr.pos A I J i j α β,
        a.1.val % q ^ i = a0.1.val % q ^ i)
    ∨ (∀ a ∈ lowerFiber85A2 hq.pos hr.pos A I J i j α β,
        a.2.val % r ^ j = a0.2.val % r ^ j) := by
  classical
  by_cases hex : ∃ a1 ∈ lowerFiber85A2 hq.pos hr.pos A I J i j α β,
      a1.2.val % r ^ j ≠ a0.2.val % r ^ j
  · obtain ⟨a1, ha1, ha1r⟩ := hex
    left
    have hq10 : a1.1.val % q ^ i = a0.1.val % q ^ i := by
      rcases share85A2 hq hr hI hJ hiI hjJ hDiffOR85A2 α β
          ha1 ha0 with h | h
      · exact h
      · exact absurd h ha1r
    intro a ha
    by_contra hqne
    have hr0 : a.2.val % r ^ j = a0.2.val % r ^ j := by
      rcases share85A2 hq hr hI hJ hiI hjJ hDiffOR85A2 α β
          ha ha0 with h | h
      · exact absurd h hqne
      · exact h
    have hr1 : a.2.val % r ^ j = a1.2.val % r ^ j := by
      rcases share85A2 hq hr hI hJ hiI hjJ hDiffOR85A2 α β
          ha ha1 with h | h
      · exact absurd (h.trans hq10) hqne
      · exact h
    exact ha1r (hr1.symm.trans hr0)
  · right
    intro a ha
    by_contra hrne
    exact hex ⟨a, ha, hrne⟩


/-! ## Step 5 helpers -/

/-- A point of `A` whose q lower prefix matches an `E` point's and
whose r lower prefix matches an (possibly different) `E` point's
is itself in `E`: selected lower digits are determined by the
lower prefixes. -/
theorem mem_lowerFiber_of_lower_eq85A2 {q r b c : ℕ}
    (hq : 0 < q) (hr : 0 < r)
    {A : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    {I J : Finset ℕ} {i j : ℕ}
    (hI : I ⊆ Finset.Icc 1 b) (hJ : J ⊆ Finset.Icc 1 c)
    (α : I → Fin q) (β : J → Fin r)
    {a a0 ah : ZMod (q ^ b) × ZMod (r ^ c)}
    (ha0 : a0 ∈ lowerFiber85A2 hq hr A I J i j α β)
    (hah : ah ∈ lowerFiber85A2 hq hr A I J i j α β)
    (haA : a ∈ A)
    (hQ : a.1.val % q ^ (i - 1) = a0.1.val % q ^ (i - 1))
    (hR : a.2.val % r ^ (j - 1) = ah.2.val % r ^ (j - 1)) :
    a ∈ lowerFiber85A2 hq hr A I J i j α β := by
  rw [mem_lowerFiber85A2] at ha0 hah ⊢
  refine ⟨haA, fun d hd => ?_, fun d hd => ?_⟩
  · have hd1 : 1 ≤ d.1 := (Finset.mem_Icc.mp (hI d.2)).1
    have hdig : digit85A2 q a.1 d.1 = digit85A2 q a0.1 d.1 :=
      digit_eq_of_lower_eq85A2 hq hd1 hd hQ
    have e := ha0.2.1 d hd
    apply Fin.ext
    show digit85A2 q a.1 d.1 = (α d : ℕ)
    rw [hdig]
    exact congrArg Fin.val e
  · have hd1 : 1 ≤ d.1 := (Finset.mem_Icc.mp (hJ d.2)).1
    have hdig : digit85A2 r a.2 d.1 = digit85A2 r ah.2 d.1 :=
      digit_eq_of_lower_eq85A2 hr hd1 hd hR
    have e := hah.2.2 d hd
    apply Fin.ext
    show digit85A2 r a.2 d.1 = (β d : ℕ)
    rw [hdig]
    exact congrArg Fin.val e

/-- **Step 5, same r prefix**: two `E` points with the same
complete q selected word have the same r through-`j` prefix.
Otherwise the first r differing depth is unmarked (`≤ j`, selected
lower words agree, `j ∉ J`) and any first q differing depth is
unmarked (complete q words agree), contradicting the difference
OR. -/
theorem same_throughR_of_wordQ_eq85A2 {q r b c : ℕ}
    (hq : q.Prime) (hr : r.Prime)
    {A : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    {I J : Finset ℕ} {i j : ℕ}
    (hJ : J ⊆ Finset.Icc 1 c) (hjJ : j ∉ J)
    (hDiffOR85A2 : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' →
      (∃ d ∈ I, (∀ e : ℕ, 1 ≤ e → e < d →
          digit85A2 q a.1 e = digit85A2 q a'.1 e)
        ∧ digit85A2 q a.1 d ≠ digit85A2 q a'.1 d)
      ∨ (∃ d ∈ J, (∀ e : ℕ, 1 ≤ e → e < d →
          digit85A2 r a.2 e = digit85A2 r a'.2 e)
        ∧ digit85A2 r a.2 d ≠ digit85A2 r a'.2 d))
    (α : I → Fin q) (β : J → Fin r)
    {a a' : ZMod (q ^ b) × ZMod (r ^ c)}
    (ha : a ∈ lowerFiber85A2 hq.pos hr.pos A I J i j α β)
    (ha' : a' ∈ lowerFiber85A2 hq.pos hr.pos A I J i j α β)
    (hword : word85A2 hq.pos I a.1 = word85A2 hq.pos I a'.1) :
    a.2.val % r ^ j = a'.2.val % r ^ j := by
  classical
  by_contra hrne
  rw [mem_lowerFiber85A2] at ha ha'
  obtain ⟨haA, -, hlowR⟩ := ha
  obtain ⟨ha'A, -, hlowR'⟩ := ha'
  have hne : a ≠ a' := fun he => hrne (by rw [he])
  obtain ⟨dr, hdr1, hdrj, hdragree, hdrne⟩ :=
    exists_firstDiff_of_through_ne85A2 hr.pos hrne
  have hdrJ : dr ∉ J := by
    intro hdr
    have hdrlt : dr < j := by
      have hne' : dr ≠ j := fun he => hjJ (he ▸ hdr)
      omega
    have e1 := hlowR ⟨dr, hdr⟩ hdrlt
    have e2 := hlowR' ⟨dr, hdr⟩ hdrlt
    have e3 : digit85A2 r a.2 dr = digit85A2 r a'.2 dr := by
      have := congrArg Fin.val (e1.trans e2.symm)
      simpa [word85A2] using this
    exact hdrne e3
  rcases hDiffOR85A2 a haA a' ha'A hne with
    ⟨d, hdI, -, hdne⟩ | ⟨d, hdJ, hagree, hdne⟩
  · have e := congrFun hword ⟨d, hdI⟩
    have e3 : digit85A2 q a.1 d = digit85A2 q a'.1 d := by
      have := congrArg Fin.val e
      simpa [word85A2] using this
    exact hdne e3
  · have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (hJ hdJ)).1
    have heq : d = dr :=
      firstDiff_unique85A2 hd1 hdr1 ⟨hagree, hdne⟩
        ⟨hdragree, hdrne⟩
    exact hdrJ (heq ▸ hdJ)


/-- **Step 5, q-fixed case**: if every point of `E` has the same q
through-`i` prefix, contradiction.  Each actual lower-prefix
table in `E` is supported in one q row, so additive balance makes
its r-column counts uniform; each count is a multiple of `r^V` by
grouping over complete q selected words (a full word contributes
all `r^V` r-tail words at a single r through-`j` prefix).  Hence
`r^(V+1) ∣ |E| = q^U * r^V`, so `r ∣ q^U`, against `q ≠ r`. -/
theorem fixed_q_false85A2 {q r b c : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {A : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    {I J : Finset ℕ} {i j : ℕ}
    (hI : I ⊆ Finset.Icc 1 b) (hJ : J ⊆ Finset.Icc 1 c)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hiI : i ∉ I) (hjJ : j ∉ J)
    (hOnePer85A2 : ∀ α : I → Fin q, ∀ β : J → Fin r,
      ∃! a, a ∈ A ∧ word85A2 hq.pos I a.1 = α
        ∧ word85A2 hr.pos J a.2 = β)
    (hDiffOR85A2 : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' →
      (∃ d ∈ I, (∀ e : ℕ, 1 ≤ e → e < d →
          digit85A2 q a.1 e = digit85A2 q a'.1 e)
        ∧ digit85A2 q a.1 d ≠ digit85A2 q a'.1 d)
      ∨ (∃ d ∈ J, (∀ e : ℕ, 1 ≤ e → e < d →
          digit85A2 r a.2 e = digit85A2 r a'.2 e)
        ∧ digit85A2 r a.2 d ≠ digit85A2 r a'.2 d))
    (hAdd85A2 : ∀ g : ℕ, g < q ^ (i - 1) → ∀ h : ℕ,
      h < r ^ (j - 1) → ∃ Aq Br : ℕ → ℕ,
        ∀ s : ℕ, s < q → ∀ t : ℕ, t < r →
          childCount85A2 A i j g h s t = Aq s + Br t)
    (α : I → Fin q) (β : J → Fin r)
    {a0 : ZMod (q ^ b) × ZMod (r ^ c)}
    (ha0 : a0 ∈ lowerFiber85A2 hq.pos hr.pos A I J i j α β)
    (hfixed : ∀ a ∈ lowerFiber85A2 hq.pos hr.pos A I J i j α β,
      a.1.val % q ^ i = a0.1.val % q ^ i) :
    False := by
  classical
  set E := lowerFiber85A2 hq.pos hr.pos A I J i j α β with hEdef
  set U := Fintype.card {d : I // i < d.1} with hUdef
  set V := Fintype.card {d : J // j < d.1} with hVdef
  set g0 := a0.1.val % q ^ (i - 1) with hg0def
  set s0 := digit85A2 q a0.1 i with hs0def
  -- Fixed through-`i` prefix fixes lower prefix and child digit.
  have hfixedE : ∀ a ∈ E,
      a.1.val % q ^ (i - 1) = g0 ∧ digit85A2 q a.1 i = s0 := by
    intro a haE
    have hthrough := hfixed a haE
    constructor
    · have e1 := lower_eq_through_mod85A2 hi a.1
      have e2 := lower_eq_through_mod85A2 hi a0.1
      rw [hthrough] at e1
      rw [← e1, e2]
    · rw [digit_eq_through_div85A2 hq.pos hi a.1, hthrough,
        ← digit_eq_through_div85A2 hq.pos hi a0.1]
  -- Every occurring r lower-prefix subtotal is divisible by
  -- `r^(V+1)`.
  have hsub : ∀ h ∈ E.image (fun a => a.2.val % r ^ (j - 1)),
      r ^ (V + 1) ∣ (E.filter
        (fun a => a.2.val % r ^ (j - 1) = h)).card := by
    intro h hh
    obtain ⟨ah, hah, hhah⟩ := Finset.mem_image.mp hh
    obtain ⟨Aq, Br, htab⟩ := hAdd85A2 g0
      (Nat.mod_lt _ (pow_pos hq.pos _)) h
      (by rw [← hhah]; exact Nat.mod_lt _ (pow_pos hr.pos _))
    -- An empty q row `s1 ≠ s0` (exists as `q ≥ 2`).
    obtain ⟨s1, hs1q, hs1ne⟩ : ∃ s1 : ℕ, s1 < q ∧ s1 ≠ s0 := by
      by_cases hs0 : s0 = 0
      · exact ⟨1, hq.two_le, by omega⟩
      · exact ⟨0, hq.pos, fun he => hs0 he.symm⟩
    have hempty : ∀ t : ℕ, childCount85A2 A i j g0 h s1 t = 0 := by
      intro t
      rw [childCount85A2, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro a haA hcond
      obtain ⟨h1, h2, h3, -⟩ := hcond
      have haE : a ∈ E :=
        mem_lowerFiber_of_lower_eq85A2 hq.pos hr.pos hI hJ α β
          ha0 hah haA h1 (h3.trans hhah.symm)
      have hdig := (hfixedE a haE).2
      exact hs1ne (h2.symm.trans hdig)
    -- One-row additive balance: r-column counts are uniform.
    have huniform : ∀ t : ℕ, t < r →
        childCount85A2 A i j g0 h s0 t = Aq s0 := by
      intro t ht
      have e1 := htab s0 (digit85A2_lt hq.pos a0.1 i) t ht
      have e2 := htab s1 hs1q t ht
      rw [hempty t] at e2
      have hBr : Br t = 0 := (Nat.add_eq_zero_iff.mp e2.symm).2
      rw [e1, hBr, add_zero]
    -- The table entry is the corresponding `E` count.
    have hcountE : ∀ t : ℕ, childCount85A2 A i j g0 h s0 t
        = (E.filter (fun a => a.2.val % r ^ (j - 1) = h
            ∧ digit85A2 r a.2 j = t)).card := by
      intro t
      rw [childCount85A2]
      congr 1
      ext a
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨haA, h1, h2, h3, h4⟩
        exact ⟨mem_lowerFiber_of_lower_eq85A2 hq.pos hr.pos hI hJ
          α β ha0 hah haA h1 (h3.trans hhah.symm), h3, h4⟩
      · rintro ⟨haE, h3, h4⟩
        have haA := (mem_lowerFiber85A2.mp haE).1
        obtain ⟨h1, h2⟩ := hfixedE a haE
        exact ⟨haA, h1, h2, h3, h4⟩
    -- Each entry is a multiple of `r^V`: group by complete q
    -- selected word; a full word contributes `r^V` or nothing.
    have hdvdcount : ∀ t : ℕ, t < r →
        r ^ V ∣ childCount85A2 A i j g0 h s0 t := by
      intro t _
      rw [hcountE t,
        Finset.card_eq_sum_card_fiberwise
          (f := fun a => word85A2 hq.pos I a.1)
          (t := Finset.univ)
          (fun a _ => Finset.mem_univ _)]
      apply Finset.dvd_sum
      intro γ _
      by_cases hγext : ∀ d : I, d.1 < i → γ d = α d
      · by_cases hex : ∃ a ∈ E, word85A2 hq.pos I a.1 = γ
            ∧ a.2.val % r ^ (j - 1) = h
            ∧ digit85A2 r a.2 j = t
        · obtain ⟨a0', ha0'E, hword0, hlow0, hdig0⟩ := hex
          have hfiltereq : (E.filter (fun a =>
                a.2.val % r ^ (j - 1) = h
                ∧ digit85A2 r a.2 j = t)).filter
                (fun a => word85A2 hq.pos I a.1 = γ)
              = E.filter (fun a => word85A2 hq.pos I a.1 = γ) := by
            ext a
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨⟨haE, -, -⟩, hword⟩
              exact ⟨haE, hword⟩
            · rintro ⟨haE, hword⟩
              have hthrough : a.2.val % r ^ j
                  = a0'.2.val % r ^ j :=
                same_throughR_of_wordQ_eq85A2 hq hr hJ hjJ
                  hDiffOR85A2 α β haE ha0'E
                  (hword.trans hword0.symm)
              have hlow : a.2.val % r ^ (j - 1) = h := by
                have e1 := lower_eq_through_mod85A2 hj a.2
                have e2 := lower_eq_through_mod85A2 hj a0'.2
                rw [hthrough] at e1
                rw [← e1, e2, hlow0]
              have hdig : digit85A2 r a.2 j = t := by
                rw [digit_eq_through_div85A2 hr.pos hj a.2,
                  hthrough,
                  ← digit_eq_through_div85A2 hr.pos hj a0'.2,
                  hdig0]
              exact ⟨⟨haE, hlow, hdig⟩, hword⟩
          rw [hfiltereq,
            card_lowerFiber_filter_wordQ85A2 hq.pos hr.pos hI hiI
              hjJ hOnePer85A2 α β hγext]
        · have hempty2 : ((E.filter (fun a =>
                a.2.val % r ^ (j - 1) = h
                ∧ digit85A2 r a.2 j = t)).filter
                (fun a => word85A2 hq.pos I a.1 = γ)).card
              = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro a ha hword
            rw [Finset.mem_filter] at ha
            exact hex ⟨a, ha.1, hword, ha.2.1, ha.2.2⟩
          rw [hempty2]
          exact dvd_zero _
      · have hempty2 : ((E.filter (fun a =>
              a.2.val % r ^ (j - 1) = h
              ∧ digit85A2 r a.2 j = t)).filter
              (fun a => word85A2 hq.pos I a.1 = γ)).card
            = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro a ha hword
          rw [Finset.mem_filter] at ha
          apply hγext
          intro d hd
          rw [← hword]
          exact (mem_lowerFiber85A2.mp ha.1).2.1 d hd
        rw [hempty2]
        exact dvd_zero _
    -- Subtotal over the `r` columns.
    have hAq_dvd : r ^ V ∣ Aq s0 := by
      have hd := hdvdcount 0 hr.pos
      rwa [huniform 0 hr.pos] at hd
    have hsubcard : (E.filter
          (fun a => a.2.val % r ^ (j - 1) = h)).card
        = r * Aq s0 := by
      rw [Finset.card_eq_sum_card_fiberwise
          (f := fun a => digit85A2 r a.2 j)
          (t := Finset.range r)
          (fun a _ => Finset.mem_range.mpr
            (digit85A2_lt hr.pos a.2 j))]
      rw [Finset.sum_congr rfl (g := fun _ => Aq s0) ?_]
      · simp [Finset.sum_const, Finset.card_range, smul_eq_mul]
      · intro t ht
        rw [Finset.mem_range] at ht
        have hfiber : (E.filter
              (fun a => a.2.val % r ^ (j - 1) = h)).filter
              (fun a => digit85A2 r a.2 j = t)
            = E.filter (fun a => a.2.val % r ^ (j - 1) = h
                ∧ digit85A2 r a.2 j = t) := by
          ext a
          simp only [Finset.mem_filter]
          exact ⟨fun ⟨⟨haE, h1⟩, h2⟩ => ⟨haE, h1, h2⟩,
            fun ⟨haE, h1, h2⟩ => ⟨⟨haE, h1⟩, h2⟩⟩
        rw [hfiber, ← hcountE t, huniform t ht]
    rw [hsubcard]
    obtain ⟨k, hk⟩ := hAq_dvd
    refine ⟨k, ?_⟩
    rw [hk, pow_succ]
    ring
  -- Sum the subtotals: `r^(V+1) ∣ |E| = q^U * r^V`.
  have hdvdE : r ^ (V + 1) ∣ E.card := by
    rw [Finset.card_eq_sum_card_fiberwise
        (f := fun a => a.2.val % r ^ (j - 1))
        (t := E.image (fun a => a.2.val % r ^ (j - 1)))
        (fun a ha => Finset.mem_image.mpr ⟨a, ha, rfl⟩)]
    exact Finset.dvd_sum (fun h hh => hsub h hh)
  have hEcard : E.card = q ^ U * r ^ V :=
    card_lowerFiber85A2 hq.pos hr.pos hiI hjJ hOnePer85A2 α β
  rw [hEcard, pow_succ, mul_comm (q ^ U) (r ^ V)] at hdvdE
  have hrdvd : r ∣ q ^ U :=
    (Nat.mul_dvd_mul_iff_left (pow_pos hr.pos V)).mp hdvdE
  by_cases hU : U = 0
  · rw [hU] at hrdvd
    simp at hrdvd
    have := hr.two_le
    omega
  · have hrq : r ∣ q := hr.prime.dvd_of_dvd_pow hrdvd
    have heq : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp hrq
    exact hqr heq.symm


/-! ## Top: no both-unmarked actual mixed zero (steps 3–5) -/

/-- **P4 §5 steps 3–5**: given the step 1–2 outputs
`hOnePer85A2` (exactly one point per selected word) and
`hDiffOR85A2` (actual difference first-depth OR), there is no
mixed Fourier zero at orders `q^i, r^j` with both `i ∉ I` and
`j ∉ J` unmarked.  The r-fixed row/column case is
`fixed_q_false85A2` with the axes swapped. -/
theorem no_both_unmarked_mixed_zero85A2 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {A : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    {I J : Finset ℕ} (hI : I ⊆ Finset.Icc 1 b)
    (hJ : J ⊆ Finset.Icc 1 c)
    {i j : ℕ} (hi : 1 ≤ i) (_hib : i ≤ b)
    (hj : 1 ≤ j) (_hjc : j ≤ c) (hiI : i ∉ I) (hjJ : j ∉ J)
    (hOnePer85A2 : ∀ α : I → Fin q, ∀ β : J → Fin r,
      ∃! a, a ∈ A ∧ word85A2 hq.pos I a.1 = α
        ∧ word85A2 hr.pos J a.2 = β)
    (hDiffOR85A2 : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' →
      (∃ d ∈ I, (∀ e : ℕ, 1 ≤ e → e < d →
          digit85A2 q a.1 e = digit85A2 q a'.1 e)
        ∧ digit85A2 q a.1 d ≠ digit85A2 q a'.1 d)
      ∨ (∃ d ∈ J, (∀ e : ℕ, 1 ≤ e → e < d →
          digit85A2 r a.2 e = digit85A2 r a'.2 e)
        ∧ digit85A2 r a.2 d ≠ digit85A2 r a'.2 d))
    (hZero85A2 : ∃ ξ : ZMod (q ^ b) × ZMod (r ^ c),
      addOrderOf ξ.1 = q ^ i ∧ addOrderOf ξ.2 = r ^ j
        ∧ Paqbr83C3.fourier2 A ξ = 0) :
    False := by
  classical
  obtain ⟨ξ, hξq, hξr, hzero⟩ := hZero85A2
  have hAdd85A2 := additive85A2 hq hr hqr hi hj hξq hξr hzero
  set α : I → Fin q := fun _ => ⟨0, hq.pos⟩ with hαdef
  set β : J → Fin r := fun _ => ⟨0, hr.pos⟩ with hβdef
  obtain ⟨a0, ha0A, hwordQ, hwordR⟩ := (hOnePer85A2 α β).exists
  have ha0 : a0 ∈ lowerFiber85A2 hq.pos hr.pos A I J i j α β := by
    rw [mem_lowerFiber85A2]
    exact ⟨ha0A, fun d _ => by rw [hwordQ],
      fun d _ => by rw [hwordR]⟩
  rcases row_or_col85A2 hq hr hI hJ hiI hjJ hDiffOR85A2 α β ha0
    with hfixed | hfixed
  · exact fixed_q_false85A2 hq hr hqr hI hJ hi hj hiI hjJ
      hOnePer85A2 hDiffOR85A2 hAdd85A2 α β ha0 hfixed
  · -- Axes swapped: transport the three inputs to `A.image Prod.swap`.
    have hOnePerSwap : ∀ β' : J → Fin r, ∀ α' : I → Fin q,
        ∃! a', a' ∈ A.image Prod.swap
          ∧ word85A2 hr.pos J a'.1 = β'
          ∧ word85A2 hq.pos I a'.2 = α' := by
      intro β' α'
      obtain ⟨a, haA, hwQ, hwR⟩ := (hOnePer85A2 α' β').exists
      refine ⟨Prod.swap a,
        ⟨Finset.mem_image.mpr ⟨a, haA, rfl⟩, hwR, hwQ⟩, ?_⟩
      intro y hy
      obtain ⟨hyA, hy1, hy2⟩ := hy
      obtain ⟨a1, ha1A, rfl⟩ := Finset.mem_image.mp hyA
      have ha1eq : a1 = a :=
        (hOnePer85A2 α' β').unique ⟨ha1A, hy2, hy1⟩
          ⟨haA, hwQ, hwR⟩
      rw [ha1eq]
    have hDiffORSwap : ∀ a' ∈ A.image Prod.swap,
        ∀ a'' ∈ A.image Prod.swap, a' ≠ a'' →
        (∃ d ∈ J, (∀ e : ℕ, 1 ≤ e → e < d →
            digit85A2 r a'.1 e = digit85A2 r a''.1 e)
          ∧ digit85A2 r a'.1 d ≠ digit85A2 r a''.1 d)
        ∨ (∃ d ∈ I, (∀ e : ℕ, 1 ≤ e → e < d →
            digit85A2 q a'.2 e = digit85A2 q a''.2 e)
          ∧ digit85A2 q a'.2 d ≠ digit85A2 q a''.2 d) := by
      intro x hx y hy hne
      obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨a', ha'A, rfl⟩ := Finset.mem_image.mp hy
      have hne' : a ≠ a' := fun he => hne (by rw [he])
      rcases hDiffOR85A2 a haA a' ha'A hne' with h | h
      · exact Or.inr h
      · exact Or.inl h
    have hAddSwap : ∀ g : ℕ, g < r ^ (j - 1) → ∀ h : ℕ,
        h < q ^ (i - 1) → ∃ Ar Aq : ℕ → ℕ,
          ∀ t : ℕ, t < r → ∀ s : ℕ, s < q →
            childCount85A2 (A.image Prod.swap) j i g h t s
              = Ar t + Aq s := by
      intro g hg h hh
      obtain ⟨Aq, Br, htab⟩ := hAdd85A2 h hh g hg
      refine ⟨Br, Aq, fun t ht s hs => ?_⟩
      have hcount : childCount85A2 (A.image Prod.swap) j i g h t s
          = childCount85A2 A i j h g s t := by
        rw [childCount85A2, childCount85A2]
        apply Finset.card_bij (fun a _ => Prod.swap a)
        · intro a ha
          rw [Finset.mem_filter] at ha ⊢
          obtain ⟨haA, h1, h2, h3, h4⟩ := ha
          obtain ⟨a0, ha0A, rfl⟩ := Finset.mem_image.mp haA
          exact ⟨ha0A, h3, h4, h1, h2⟩
        · intro a _ a' _ he
          exact Prod.ext (congrArg Prod.snd he)
            (congrArg Prod.fst he)
        · intro y hy
          rw [Finset.mem_filter] at hy
          obtain ⟨hyA, h1, h2, h3, h4⟩ := hy
          exact ⟨Prod.swap y, by
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_image.mpr ⟨y, hyA, rfl⟩,
              h3, h4, h1, h2⟩, Prod.swap_swap y⟩
      rw [hcount]
      exact (htab s hs t ht).trans (add_comm _ _)
    have ha0Swap : Prod.swap a0 ∈ lowerFiber85A2 hr.pos hq.pos
        (A.image Prod.swap) J I j i β α := by
      rw [mem_lowerFiber85A2]
      refine ⟨Finset.mem_image.mpr ⟨a0, ha0A, rfl⟩,
        fun d hd => ?_, fun d hd => ?_⟩
      · exact (mem_lowerFiber85A2.mp ha0).2.2 d hd
      · exact (mem_lowerFiber85A2.mp ha0).2.1 d hd
    have hfixedSwap : ∀ x ∈ lowerFiber85A2 hr.pos hq.pos
          (A.image Prod.swap) J I j i β α,
        x.1.val % r ^ j = (Prod.swap a0).1.val % r ^ j := by
      intro x hx
      rw [mem_lowerFiber85A2] at hx
      obtain ⟨hxA, hlowR, hlowQ⟩ := hx
      obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hxA
      apply hfixed
      rw [mem_lowerFiber85A2]
      exact ⟨haA, hlowQ, hlowR⟩
    exact fixed_q_false85A2 hr hq (Ne.symm hqr) hJ hI hj hi hjJ hiI
      hOnePerSwap hDiffORSwap hAddSwap β α ha0Swap hfixedSwap

/-- Consumer form for A3: a mixed zero at orders `q^i, r^j`
(`1 ≤ i ≤ b`, `1 ≤ j ≤ c`) has at least one marked component
order. -/
theorem mixed_zero_marked85A2 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {A : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    {I J : Finset ℕ} (hI : I ⊆ Finset.Icc 1 b)
    (hJ : J ⊆ Finset.Icc 1 c)
    {i j : ℕ} (hi : 1 ≤ i) (hib : i ≤ b)
    (hj : 1 ≤ j) (hjc : j ≤ c)
    (hOnePer85A2 : ∀ α : I → Fin q, ∀ β : J → Fin r,
      ∃! a, a ∈ A ∧ word85A2 hq.pos I a.1 = α
        ∧ word85A2 hr.pos J a.2 = β)
    (hDiffOR85A2 : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' →
      (∃ d ∈ I, (∀ e : ℕ, 1 ≤ e → e < d →
          digit85A2 q a.1 e = digit85A2 q a'.1 e)
        ∧ digit85A2 q a.1 d ≠ digit85A2 q a'.1 d)
      ∨ (∃ d ∈ J, (∀ e : ℕ, 1 ≤ e → e < d →
          digit85A2 r a.2 e = digit85A2 r a'.2 e)
        ∧ digit85A2 r a.2 d ≠ digit85A2 r a'.2 d))
    {ξ : ZMod (q ^ b) × ZMod (r ^ c)}
    (hξq : addOrderOf ξ.1 = q ^ i)
    (hξr : addOrderOf ξ.2 = r ^ j)
    (hzero : Paqbr83C3.fourier2 A ξ = 0) :
    i ∈ I ∨ j ∈ J := by
  by_contra hcon
  push Not at hcon
  exact no_both_unmarked_mixed_zero85A2 hq hr hqr hI hJ hi hib
    hj hjc hcon.1 hcon.2 hOnePer85A2 hDiffOR85A2
    ⟨ξ, hξq, hξr, hzero⟩

/-! ## Two-primary literal tests (including `2`, noncontiguous marks)

Both tests truly call `no_both_unmarked_mixed_zero85A2`; the
step 1–2 inputs for the concrete digit boxes are checked by
`decide`. -/

/-- Decidable equality of finite words, for the `decide` tests. -/
instance decidableEqWord85A2 {ι : Type*} [Fintype ι] {n : ℕ} :
    DecidableEq (ι → Fin n) :=
  fun f g => decidable_of_iff (∀ d, f d = g d) funext_iff.symm


set_option maxRecDepth 16384 in
/-- `q = 2, r = 3`, `I = {1, 3}` noncontiguous, `J = {2}`:
`A = {0,1,4,5} × {0,3,6} ⊆ ZMod 8 × ZMod 9` has no mixed zero of
orders `2^2, 3^1` (both unmarked). -/
example : ¬ ∃ ξ : ZMod (2 ^ 3) × ZMod (3 ^ 2),
    addOrderOf ξ.1 = 2 ^ 2 ∧ addOrderOf ξ.2 = 3 ^ 1
      ∧ Paqbr83C3.fourier2
          (({0, 1, 4, 5} : Finset (ZMod (2 ^ 3))) ×ˢ
            ({0, 3, 6} : Finset (ZMod (3 ^ 2)))) ξ = 0 := by
  intro hz
  exact no_both_unmarked_mixed_zero85A2 (I := {1, 3}) (J := {2})
    (by norm_num) (by norm_num)
    (by norm_num) (by decide) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) (by intro α β; unfold ExistsUnique; decide +revert) (by decide) hz

set_option maxRecDepth 16384 in
/-- `q = 3, r = 2`, `I = {2}`, `J = {1, 3}` noncontiguous:
`A = {0,3,6} × {0,1,4,5} ⊆ ZMod 9 × ZMod 8` has no mixed zero
of orders `3^1, 2^2` (both unmarked). -/
example : ¬ ∃ ξ : ZMod (3 ^ 2) × ZMod (2 ^ 3),
    addOrderOf ξ.1 = 3 ^ 1 ∧ addOrderOf ξ.2 = 2 ^ 2
      ∧ Paqbr83C3.fourier2
          (({0, 3, 6} : Finset (ZMod (3 ^ 2))) ×ˢ
            ({0, 1, 4, 5} : Finset (ZMod (2 ^ 3)))) ξ = 0 := by
  intro hz
  exact no_both_unmarked_mixed_zero85A2 (I := {2}) (J := {1, 3})
    (by norm_num) (by norm_num)
    (by norm_num) (by decide) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) (by intro α β; unfold ExistsUnique; decide +revert) (by decide) hz

#check @additive85A2
#check @card_lowerFiber85A2
#check @card_lowerFiber_filter_wordQ85A2
#check @share85A2
#check @row_or_col85A2
#check @fixed_q_false85A2
#check @no_both_unmarked_mixed_zero85A2
#check @mixed_zero_marked85A2

#print axioms additive85A2
#print axioms card_lowerFiber85A2
#print axioms share85A2
#print axioms row_or_col85A2
#print axioms fixed_q_false85A2
#print axioms no_both_unmarked_mixed_zero85A2
#print axioms mixed_zero_marked85A2

end Paqbr85A2
