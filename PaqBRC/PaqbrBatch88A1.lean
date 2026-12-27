module

public import Mathlib
public import PaqBRC.PaqbrBatch87A1
public import PaqBRC.PaqbrBatch87A2
public import PaqBRC.PaqbrBatch87A3

@[expose] public section

/-!
# Batch88 A1: Malikiosis prerequisites for Lemma 10.3 / Prop. 10.4
# (Lam–Leung Thm. 5.2 needed form, Lemma 5.6, Cor. 8.3, Prop. 8.4)
# in `mask87` / `fourier2` CRT coordinates

Dispatch: batch88 §1 (Malikiosis essential actual bridge), line A1.
Sources: Malikiosis, *On the structure of spectral and tiling
subsets of cyclic groups*, Forum Math. Sigma 10:e23 (2022),
arXiv:2005.05800 (numbering below is his); Song–Wang §1.2 mask
notation via batch87 A2 (`Paqbr87A2.mask87 X s t = X[p^s q^t]`).
Coordinates: `X ⊆ ZMod (p^a) × ZMod (q^b)`, distinct primes
`p q` (either may be `2`), `a b ≥ 1` where stated.  Nothing here
assumes `Paqbr87A2.Malikiosis103_10487`; that hypothesis is never
used.  No new supply `Prop` is introduced: every unproved input
is an explicit hypothesis of the theorem consuming it, listed in
the residual list at the end of this header.

## What is proved here (unconditional unless hypotheses say so)

* **Lam–Leung (Malikiosis Theorem 5.2), precise needed form**
  (`lamLeung_mask87_decomp88A1`): a mask zero
  `mask87 X s t = 0` at mixed levels `1 ≤ s ≤ a`, `1 ≤ t ≤ b`
  decomposes every child-count table (lower prefixes
  `g < p^(s-1)`, `h < q^(t-1)`) as `count j k = A j + B k` with
  `A B : ℕ → ℕ` — i.e. the multiset of residues of `X` mod
  `(p^s, q^t)` in each fiber is a nonnegative union of complete
  `q`-cycles (the `B`-part, constant along the `p`-child index
  `j`) and complete `p`-cycles (the `A`-part, constant along the
  `q`-child index `k`), which is exactly the content of
  `F ≡ P·Φ_p(X^{N/p}) + Q·Φ_q(X^{N/q})` at the scale
  `(p^s, q^t)` consumed by Lemma 10.3 / Prop. 8.4 / Lemma 9.2.
  Proof is a genuine bridge: 85D2 rectangle identity
  (`rectangle_eq_of_fourier2_mixed_zero85D2`, via the cyclotomic
  relative additive table) + 86C2 additive-table decomposition.
  Corollary `lamLeung_card_semigroup88A1`: `|X| = p·x + q·y`
  (the Lam–Leung semigroup conclusion), and
  `lamLeung_fiber_dichotomy88A1`: at a full mixed zero
  `mask87 X a b = 0` each top fiber is a disjoint union of
  complete row cycles or of complete column cycles (87A3).
  The converse cycle vanishing at full level, both axes:
  `mask87_eq_zero_of_pCycleUnion88A1` (new; `q`-axis is 87A2's
  `mask87_eq_zero_of_qCycleUnion87`), i.e. an exclusively
  `p`-cycle (resp. `q`-cycle) set has `mask87 X a t = 0` for all
  `t` (resp. `mask87 X s b = 0` for all `s`) — the
  `P ≡ 0` / `Q ≡ 0` exclusivity alternative of Theorem 5.2 in
  mask form, with contrapositive
  `not_exclusive_of_mask_ne_zero88A1`.

* **Corollary 8.3** (`cor83_mask87_full_eq_zero88A1`): if
  `(A, B)` is spectral and both shores are primitive
  (Malikiosis Def. 5.3 in Lemma 5.4 difference form, 87A1
  `Primitive2` — this primitivity of both shores is exactly the
  output of his Proposition 8.2 at a divisibility-minimal
  modulus, taken here as explicit hypotheses, see residual R1),
  then `mask87 A a b = 0 ∧ mask87 B a b = 0`, i.e.
  `A(ζ_N) = B(ζ_N) = 0`.  Via 87A1's primitive-difference zero.

* **Proposition 8.4, mask form**
  (`prop84_not_exclusive_of_pure_ne_zero88A1` and the cycle
  vanishing above): a set exclusively a union of `p`-cycles has
  `mask87 X a 0 = 0` (`X[p^a] = 0`), exclusively `q`-cycles has
  `mask87 X 0 b = 0` (`X[q^b] = 0`); hence
  `mask87 X a 0 ≠ 0 ∧ mask87 X 0 b ≠ 0` implies `X` is not
  exclusively `p`- or `q`-cycles.  The remaining content of
  Prop. 8.4 — at a minimal modulus the pure full zeros
  `A[p^a] = A[q^b] = 0` are themselves impossible for
  `A ∈ F(N)` because the projected set `P ⊆ Z_{N/p}` would be
  spectral and satisfy (T1)+(T2), transferring back to `A` —
  is residual R2 (it needs the lower-group spectral pair and
  (T1)/(T2) transfer, not in the compiled tree in this form).

* **Lemma 5.6, coordinate form** (`lemma56_exists_diff88A1`,
  `lemma56_mask87_eq_zero88A1`): Malikiosis Lemma 5.6 (with the
  primes named so that the conclusion feeds Prop. 10.4's
  `B(ζ_{p^{m_p(A)+1} q}) = 0`): let `0 ≤ s < a`.  Suppose
  (i) `mask87 X (a - s) b ≠ 0` (his `A(ζ_{N/p^s}) ≠ 0`, the
  maximality/nonvanishing at `s = m_p`), and
  (ii) `EquidistQ88A1 X s`: for every lower prefix
  `g mod p^(a-s-1)`, `h mod q^(b-1)`, the counts of points of
  `X` in the fiber over `(g, h)` with each `q`-child index
  `k < q` are all equal.  This count statement is exactly
  "`p^(s+1) · X` is a union of `q`-cycles as a multiset"
  (multiplicity of `p^(s+1)·x` is constant on `q`-cycle cosets
  iff these fiber counts are `k`-independent; the `q`-coordinate
  is scaled by the unit `p^(s+1)`, permuting child indices).
  Then there are `x x' ∈ X` whose difference has exact axis
  levels `(s+1, 1)` (his `(X - X) ∩ (N/(p^{s+1}q))·Z_N^* ≠ ∅`),
  and consequently for any spectrum `Y` of `X`,
  `mask87 Y (s+1) 1 = 0` (his `B(ζ_{p^{s+1}q}) = 0`).
  Proof follows his: if no such difference exists, in each
  `(g, h)` fiber equidistribution forces points of every child
  index `k`, the no-difference condition then forces a single
  `p`-child digit mod `p` throughout the fiber, and the fiber
  character sum at frequency `(p^s, 1)` collapses to a constant
  times `∑_{k<q} ζ_q^k = 0`, contradicting (i).
  The symmetric statement with axes exchanged is
  `lemma56_mask87_eq_zero_swap88A1` (feeds
  `B(ζ_{p q^{m_q(A)+1}}) = 0`), by transport along `Prod.swap`.

## Residuals (exact, NOT assumed away)

* R1 (Prop. 8.2): at a divisibility-minimal modulus, a nontiling
  spectral `A` and every spectrum `B` are primitive.  Consumed
  above only as the explicit `Primitive2` hypotheses of Cor. 8.3.
* R2 (Prop. 8.4 proper): exclusivity at a minimal modulus leads
  to (T1)+(T2) via the projected spectral pair in `Z_{N/p}` /
  `Z_{N/q}`.  Only the mask-vanishing half is proved here.
* R3 (Lemma 10.2): production of hypothesis (ii)
  `EquidistQ88A1 X s` (i.e. `p^(s+1) · X` a `q`-cycle union)
  from the spectral data at `s = m_p(X)` in Prop. 10.4's proof.
  Lemma 5.6 itself is proved from (i)+(ii) above.
* Lemma 10.3 (10.4)/(10.5) and the rest of Prop. 10.4 (the
  `A[p^a] = A[q^b] = 0` half, via Lemma 9.2 absorption and the
  `1/q = s/p^t` counting) remain open; this module supplies the
  Lam–Leung / 5.6 / 8.3 / 8.4 inputs to that proof, and
  `hTwoPrimary'` is NOT claimed.
-/

namespace Paqbr88A1

open Finset

/-! ## Lam–Leung Theorem 5.2 in mask coordinates -/

/-- **Lam–Leung (Malikiosis Theorem 5.2), needed form:** a mask
zero at mixed levels `1 ≤ s ≤ a`, `1 ≤ t ≤ b` makes every
child-count table additive: for lower prefixes `g < p^(s-1)`,
`h < q^(t-1)` there are `A B : ℕ → ℕ` and a normalising row
`j0 < p` with `A j0 = 0` and
`count (g + j·p^(s-1)) (h + k·q^(t-1)) = A j + B k`
for all `j < p`, `k < q`, where `count i₁ i₂` is the number of
points of `X` with residues `(i₁, i₂)` mod `(p^s, q^t)`.
The `B`-part is a union of complete `q`-cycles, the `A`-part a
union of complete `p`-cycles, with nonnegative multiplicities:
the fiberwise form of `F ≡ P Φ_p + Q Φ_q`. -/
theorem lamLeung_mask87_decomp88A1 {p q a b s t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hs : 1 ≤ s) (hsa : s ≤ a) (ht : 1 ≤ t) (htb : t ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    (X : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (hzero : Paqbr87A2.mask87 X s t = 0)
    {g h : ℕ} (hg : g < p ^ (s - 1)) (hh : h < q ^ (t - 1)) :
    ∃ A B : ℕ → ℕ, ∃ j0 : ℕ, j0 < p ∧ A j0 = 0 ∧
      ∀ j k : ℕ, j < p → k < q →
        (X.filter (fun x => x.1.val % p ^ s
              = g + j * p ^ (s - 1)
            ∧ x.2.val % q ^ t
              = h + k * q ^ (t - 1))).card
          = A j + B k := by
  classical
  have hzero' : Paqbr83C3.fourier2 X
      (((p ^ (a - s) * 1 : ℕ) : ZMod (p ^ a)),
        ((q ^ (b - t) * 1 : ℕ) : ZMod (q ^ b))) = 0 := by
    simpa [Paqbr87A2.mask87, Paqbr87A2.freq87] using hzero
  set m : ℕ → ℕ → ℕ := fun j k =>
    (X.filter (fun x => x.1.val % p ^ s = g + j * p ^ (s - 1)
      ∧ x.2.val % q ^ t = h + k * q ^ (t - 1))).card with hm
  obtain ⟨A, B, j0, hj0, hAj0, hmAB⟩ :=
    Paqbr86C2.additive_table_decomp86C2 hp.pos hq.pos m
      (fun j j' k k' hj hj' hk hk' =>
        Paqbr85D2.rectangle_eq_of_fourier2_mixed_zero85D2
          hp hq hpq hs hsa ht htb X 1 1
          (Nat.coprime_one_left p) (Nat.coprime_one_left q)
          hzero' hg hh hj hj' hk hk')
  exact ⟨A, B, j0, hj0, hAj0, fun j k hj hk => hmAB j k hj hk⟩

/-- **Lam–Leung semigroup conclusion:** a mixed mask zero forces
`|X| = p·x + q·y` for some `x y : ℕ`. -/
theorem lamLeung_card_semigroup88A1 {p q a b s t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hs : 1 ≤ s) (hsa : s ≤ a) (ht : 1 ≤ t) (htb : t ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    (X : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (hzero : Paqbr87A2.mask87 X s t = 0) :
    ∃ x y : ℕ, X.card = p * x + q * y := by
  have hzero' : Paqbr83C3.fourier2 X
      (((p ^ (a - s) * 1 : ℕ) : ZMod (p ^ a)),
        ((q ^ (b - t) * 1 : ℕ) : ZMod (q ^ b))) = 0 := by
    simpa [Paqbr87A2.mask87, Paqbr87A2.freq87] using hzero
  exact Paqbr86C2.card_semigroup_of_fourier2_mixed_zero86C2
    hp hq hpq hs hsa ht htb X 1 1
    (Nat.coprime_one_left p) (Nat.coprime_one_left q) hzero'

/-- **Lam–Leung at full level, indicator form:** if
`mask87 X a b = 0` then every top fiber
(`g < p^(a-1)`, `h < q^(b-1)`) is a disjoint union of complete
row cycles or of complete column cycles in its `p × q` child
grid (87A3's fiber dichotomy, restated in mask form). -/
theorem lamLeung_fiber_dichotomy88A1 {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    (X : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (hzero : Paqbr87A2.mask87 X a b = 0)
    {g h : ℕ} (hg : g < p ^ (a - 1)) (hh : h < q ^ (b - 1)) :
    (∃ JR : Finset ℕ, JR ⊆ Finset.range p
        ∧ Paqbr87A3.childFiber87A3 (s := a) (t := b) X g h
            = JR.biUnion (Paqbr87A3.rowCycle87A3 q)
        ∧ (Paqbr87A3.childFiber87A3 (s := a) (t := b) X g h).card
            = q * JR.card)
      ∨ ∃ KC : Finset ℕ, KC ⊆ Finset.range q
        ∧ Paqbr87A3.childFiber87A3 (s := a) (t := b) X g h
            = KC.biUnion (Paqbr87A3.colCycle87A3 p)
        ∧ (Paqbr87A3.childFiber87A3 (s := a) (t := b) X g h).card
            = p * KC.card := by
  have hzero' : Paqbr83C3.fourier2 X
      (((1 : ℕ) : ZMod (p ^ a)), ((1 : ℕ) : ZMod (q ^ b))) = 0 := by
    have h := hzero
    simp only [Paqbr87A2.mask87, Paqbr87A2.freq87,
      Nat.sub_self, pow_zero, Nat.cast_one] at h
    simpa using h
  exact Paqbr87A3.fiber_cycle_decomp_of_full_mixed_zero87A3
    hp hq hpq ha hb X 1 1
    (Nat.coprime_one_left p) (Nat.coprime_one_left q) hzero' hg hh

/-! ## Exclusive cycle unions: the `P ≡ 0` / `Q ≡ 0` alternative
(Theorem 5.2 converse at full level; Prop. 8.4 mask form) -/

/-- The order-`p` shift character factor at full `p`-level is a
primitive `p`-th root, in particular `≠ 1` (for `1 ≤ a`).
Mirror of 87A2's `char2_qShift_freq87_ne_one87`. -/
theorem char2_pShift_freq87_ne_one88A1 {p q a b : ℕ}
    (hp : p.Prime) (ha : 1 ≤ a) [NeZero (p ^ a)] [NeZero (q ^ b)]
    (t : ℕ) :
    Paqbr83C3.char2 (((p ^ (a - 1) : ℕ) : ZMod (p ^ a)), 0)
        (Paqbr87A2.freq87 (p := p) (q := q) (a := a) (b := b)
          a t) ≠ 1 := by
  have hfreq1 : (Paqbr87A2.freq87 (p := p) (q := q) (a := a)
      (b := b) a t).1 = 1 := by
    simp [Paqbr87A2.freq87]
  unfold Paqbr83C3.char2
  rw [hfreq1]
  simp only [zero_mul, AddChar.map_zero_eq_one, mul_one]
  intro h1
  have hpow : ZMod.stdAddChar (((p ^ (a - 1) : ℕ)) : ZMod (p ^ a))
      = (ZMod.stdAddChar (1 : ZMod (p ^ a))) ^ (p ^ (a - 1)) :=
    Paqbr84C1.stdAddChar_natCast _
  rw [hpow] at h1
  have hprim := Paqbr84C1.isPrimitiveRoot_stdAddChar_one
    (N := p ^ a)
  have hdvd : p ^ a ∣ p ^ (a - 1) :=
    (hprim.pow_eq_one_iff_dvd _).mp h1
  have hle : p ^ a ≤ p ^ (a - 1) :=
    Nat.le_of_dvd (pow_pos hp.pos _) hdvd
  have hlt : p ^ (a - 1) < p ^ a :=
    Nat.pow_lt_pow_right hp.one_lt (by omega)
  omega

/-- **Exclusively `p`-cycles ⇒ full `p`-level mask zeros:**
if `X` is a union of `p`-cycles (87A2 `pCycleUnion87`) then
`mask87 X a t = 0` for every `t`; in particular
`mask87 X a 0 = 0`, i.e. `X[p^a] = 0`.  Mirror of 87A2's
`mask87_eq_zero_of_qCycleUnion87`. -/
theorem mask87_eq_zero_of_pCycleUnion88A1 {p q a b : ℕ}
    (hp : p.Prime) (ha : 1 ≤ a) [NeZero (p ^ a)] [NeZero (q ^ b)]
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hX : Paqbr87A2.pCycleUnion87 X) (t : ℕ) :
    Paqbr87A2.mask87 X a t = 0 := by
  set τ : ZMod (p ^ a) × ZMod (q ^ b) :=
    (((p ^ (a - 1) : ℕ) : ZMod (p ^ a)), 0) with hτ
  set ξ := Paqbr87A2.freq87 (p := p) (q := q) (a := a) (b := b)
    a t with hξ
  have himage : X.image (· + τ) = X := by
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hX x).mp hx
    · intro hy
      refine ⟨y - τ, ?_, by abel⟩
      have h := (hX (y - τ)).mpr (by
        have : y - τ + τ = y := by abel
        rwa [this])
      exact h
  have hshift : Paqbr83C3.fourier2 X ξ
      = Paqbr83C3.fourier2 X ξ * Paqbr83C3.char2 τ ξ := by
    conv_lhs => rw [← himage]
    unfold Paqbr83C3.fourier2
    rw [Finset.sum_image (fun x _ y _ hxy => by
      have := congrArg (· - τ) hxy
      simpa using this)]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    exact Paqbr86C1.char2_add_left86C1 x τ ξ
  have hc : Paqbr83C3.char2 τ ξ ≠ 1 :=
    char2_pShift_freq87_ne_one88A1 hp ha t
  have h0 : Paqbr83C3.fourier2 X ξ
      * (1 - Paqbr83C3.char2 τ ξ) = 0 := by
    rw [mul_sub, mul_one, ← hshift, sub_self]
  rcases mul_eq_zero.mp h0 with h | h
  · exact h
  · exfalso
    apply hc
    have := sub_eq_zero.mp h
    exact this.symm

/-- **Proposition 8.4, mask form (contrapositive):** if
`mask87 X a 0 ≠ 0` and `mask87 X 0 b ≠ 0` (i.e.
`X[p^a] ≠ 0`, `X[q^b] ≠ 0`) then `X` is not exclusively a union
of `p`-cycles and not exclusively a union of `q`-cycles.
At a minimal modulus Malikiosis Prop. 8.4 removes the
exclusivity alternative outright (residual R2); this is the
mask-level implication his proof starts from. -/
theorem prop84_not_exclusive_of_pure_ne_zero88A1 {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hpa : Paqbr87A2.mask87 X a 0 ≠ 0)
    (hqb : Paqbr87A2.mask87 X 0 b ≠ 0) :
    ¬ Paqbr87A2.pCycleUnion87 X
      ∧ ¬ Paqbr87A2.qCycleUnion87 X := by
  refine ⟨fun hX => hpa
    (mask87_eq_zero_of_pCycleUnion88A1 hp ha hX 0),
    fun hX => hqb ?_⟩
  exact Paqbr87A2.mask87_eq_zero_of_qCycleUnion87 hq hb hX 0

/-! ## Corollary 8.3 -/

/-- **Corollary 8.3 (Malikiosis):** a spectral pair `(A, B)`
with both shores primitive satisfies
`mask87 A a b = 0 ∧ mask87 B a b = 0`, i.e.
`A(ζ_N) = B(ζ_N) = 0`.  Primitivity of both shores at a
divisibility-minimal modulus is his Proposition 8.2
(residual R1), here explicit hypotheses. -/
theorem cor83_mask87_full_eq_zero88A1 {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (h : Paqbr83C3.SpectralPair2 A B)
    (hA : Paqbr87A1.Primitive2 A)
    (hB : Paqbr87A1.Primitive2 B) :
    Paqbr87A2.mask87 A a b = 0
      ∧ Paqbr87A2.mask87 B a b = 0 := by
  have hfreq : Paqbr87A2.freq87 (p := p) (q := q) (a := a)
      (b := b) a b = (1, 1) := by
    apply Prod.ext <;> simp [Paqbr87A2.freq87]
  constructor
  · rw [Paqbr87A2.mask87, hfreq]
    exact Paqbr87A1.fourier2_one_one_eq_zero_of_primitive87A1
      hp hq hpq ha hb h hB
  · rw [Paqbr87A2.mask87, hfreq]
    exact Paqbr87A1.fourier2_one_one_eq_zero_of_primitive87A1
      hp hq hpq ha hb h.symm hA

/-! ## Lemma 5.6 in coordinates -/

/-- **Equidistribution hypothesis of Lemma 5.6** (count form of
"`p^(s+1) · X` is a union of `q`-cycles as a multiset"): for
every lower prefix `g mod p^(a-s-1)`, `h mod q^(b-1)`, the
number of points of `X` over `(g, h)` with `q`-child index
`k` (i.e. `x.2.val / q^(b-1) = k`) is independent of `k < q`.
In Malikiosis Prop. 10.4 this is produced by his Lemma 10.2
(residual R3); here it is an explicit hypothesis. -/
def EquidistQ88A1 {p q a b : ℕ}
    (X : Finset (ZMod (p ^ a) × ZMod (q ^ b))) (s : ℕ) : Prop :=
  ∀ g h k k' : ℕ, k < q → k' < q →
    (X.filter (fun x => x.1.val % p ^ (a - s - 1) = g
        ∧ x.2.val % q ^ (b - 1) = h
        ∧ x.2.val / q ^ (b - 1) = k)).card
      = (X.filter (fun x => x.1.val % p ^ (a - s - 1) = g
        ∧ x.2.val % q ^ (b - 1) = h
        ∧ x.2.val / q ^ (b - 1) = k')).card

/-- Symmetric equidistribution: "`q^(t+1) · X` is a union of
`p`-cycles as a multiset", count form. -/
def EquidistP88A1 {p q a b : ℕ}
    (X : Finset (ZMod (p ^ a) × ZMod (q ^ b))) (t : ℕ) : Prop :=
  ∀ h g l l' : ℕ, l < p → l' < p →
    (X.filter (fun x => x.2.val % q ^ (b - t - 1) = h
        ∧ x.1.val % p ^ (a - 1) = g
        ∧ x.1.val / p ^ (a - 1) = l)).card
      = (X.filter (fun x => x.2.val % q ^ (b - t - 1) = h
        ∧ x.1.val % p ^ (a - 1) = g
        ∧ x.1.val / p ^ (a - 1) = l')).card

/-- If `u ≡ v` at the level of residues mod `m ∣ ℓ^B`, then
`m ∣ (u - v).val` in `ZMod (ℓ^B)`. -/
theorem dvd_val_sub88A1 {ℓ B m : ℕ} [NeZero (ℓ ^ B)]
    (hm : m ∣ ℓ ^ B)
    {u v : ZMod (ℓ ^ B)} (h : u.val % m = v.val % m) :
    m ∣ (u - v).val := by
  have hcast : (((u.val + ℓ ^ B - v.val : ℕ)) : ZMod (ℓ ^ B))
      = u - v := by
    rw [Nat.cast_sub (by
      have := ZMod.val_lt v
      omega), Nat.cast_add, ZMod.natCast_self, add_zero,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hval : (u - v).val = (u.val + ℓ ^ B - v.val) % ℓ ^ B := by
    rw [← hcast, ZMod.val_natCast]
  have hdvd : m ∣ u.val + ℓ ^ B - v.val := by
    have hmodeq : v.val ≡ u.val + ℓ ^ B [MOD m] := by
      rw [Nat.ModEq, Nat.add_mod, ← h,
        Nat.mod_eq_zero_of_dvd hm, add_zero, Nat.mod_mod]
    exact (Nat.modEq_iff_dvd' (by
      have := ZMod.val_lt v
      omega)).mp hmodeq
  rw [hval, Nat.dvd_iff_mod_eq_zero,
    Nat.mod_mod_of_dvd _ hm]
  exact Nat.mod_eq_zero_of_dvd hdvd

/-- Converse: `m ∣ (u - v).val` with `m ∣ ℓ^B` implies the
residues of `u, v` agree mod `m`. -/
theorem modEq_of_dvd_val_sub88A1 {ℓ B m : ℕ} [NeZero (ℓ ^ B)]
    (hm : m ∣ ℓ ^ B)
    {u v : ZMod (ℓ ^ B)} (h : m ∣ (u - v).val) :
    u.val % m = v.val % m := by
  have hcast : (((u.val + ℓ ^ B - v.val : ℕ)) : ZMod (ℓ ^ B))
      = u - v := by
    rw [Nat.cast_sub (by
      have := ZMod.val_lt v
      omega), Nat.cast_add, ZMod.natCast_self, add_zero,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hval : (u - v).val = (u.val + ℓ ^ B - v.val) % ℓ ^ B := by
    rw [← hcast, ZMod.val_natCast]
  have hdvd : m ∣ u.val + ℓ ^ B - v.val := by
    have hdecomp : ℓ ^ B * ((u.val + ℓ ^ B - v.val) / ℓ ^ B)
        + (u - v).val = u.val + ℓ ^ B - v.val := by
      rw [hval]
      exact Nat.div_add_mod _ _
    rw [← hdecomp]
    exact dvd_add (dvd_mul_of_dvd_left hm _) h
  have hmodeq : v.val ≡ u.val + ℓ ^ B [MOD m] :=
    (Nat.modEq_iff_dvd' (by
      have := ZMod.val_lt v
      omega)).mpr hdvd
  rw [Nat.ModEq, Nat.add_mod,
    Nat.mod_eq_zero_of_dvd hm, add_zero, Nat.mod_mod]
    at hmodeq
  exact hmodeq.symm

/-- Exact-level representative: if `z.val` is divisible by
`ℓ^(B-L)` but not by `ℓ^(B-L+1)` (`1 ≤ L ≤ B`, `ℓ` prime),
then `z = ℓ^(B-L) · u` in `ZMod (ℓ^B)` for some `u` prime
to `ℓ`. -/
theorem exists_coprime_mul_eq_of_val88A1 {ℓ B L : ℕ}
    [NeZero (ℓ ^ B)] (hℓ : ℓ.Prime) {z : ZMod (ℓ ^ B)}
    (h1 : z.val % ℓ ^ (B - L) = 0)
    (h2 : z.val % ℓ ^ (B - L + 1) ≠ 0) :
    ∃ u : ℕ, Nat.Coprime u ℓ
      ∧ z = ((ℓ ^ (B - L) * u : ℕ) : ZMod (ℓ ^ B)) := by
  refine ⟨z.val / ℓ ^ (B - L), ?_, ?_⟩
  · rw [Nat.coprime_comm, hℓ.coprime_iff_not_dvd]
    intro hdvd
    apply h2
    obtain ⟨w, hw⟩ := hdvd
    have hval : z.val = ℓ ^ (B - L) * (ℓ * w) := by
      rw [← hw]
      exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h1)).symm
    rw [hval, show ℓ ^ (B - L) * (ℓ * w)
        = ℓ ^ (B - L + 1) * w by rw [pow_succ']; ring]
    exact Nat.mul_mod_right _ _
  · have hval : z.val
        = ℓ ^ (B - L) * (z.val / ℓ ^ (B - L)) :=
      (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h1)).symm
    calc z = ((z.val : ℕ) : ZMod (ℓ ^ B)) :=
          (ZMod.natCast_zmod_val z).symm
      _ = ((ℓ ^ (B - L) * (z.val / ℓ ^ (B - L)) : ℕ) :
            ZMod (ℓ ^ B)) :=
          congrArg (fun n : ℕ => (n : ZMod (ℓ ^ B))) hval

/-- **Lemma 5.6 (Malikiosis), difference form:** if
`mask87 X (a - s) b ≠ 0` (his `A(ζ_{N/p^s}) ≠ 0`) and
`p^(s+1) · X` is a union of `q`-cycles as a multiset
(`EquidistQ88A1 X s`), with `s < a`, then some difference of
two points of `X` has exact axis levels `(s+1, 1)`: the
`p`-coordinates agree mod `p^(a-s-1)` but not mod `p^(a-s)`,
the `q`-coordinates agree mod `q^(b-1)` but lie in different
`q`-child classes.  This is his
`(X - X) ∩ (N/(p^{s+1}q))·Z_N^* ≠ ∅`. -/
theorem lemma56_exists_diff88A1 {p q a b s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hs : s < a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hne : Paqbr87A2.mask87 X (a - s) b ≠ 0)
    (heq : EquidistQ88A1 X s) :
    ∃ x ∈ X, ∃ x' ∈ X,
      x.1.val % p ^ (a - s - 1) = x'.1.val % p ^ (a - s - 1)
        ∧ x.1.val % p ^ (a - s) ≠ x'.1.val % p ^ (a - s)
        ∧ x.2.val % q ^ (b - 1) = x'.2.val % q ^ (b - 1)
        ∧ x.2.val / q ^ (b - 1) ≠ x'.2.val / q ^ (b - 1) := by
  classical
  by_contra hcon
  push Not at hcon
  apply hne
  have hfreq : Paqbr87A2.freq87 (p := p) (q := q) (a := a)
        (b := b) (a - s) b
      = (((p ^ s : ℕ) : ZMod (p ^ a)), 1) := by
    apply Prod.ext <;> simp [Paqbr87A2.freq87,
      Nat.sub_sub_self hs.le]
  rw [Paqbr87A2.mask87, hfreq, Paqbr83C3.fourier2]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun x : ZMod (p ^ a) × ZMod (q ^ b) =>
      (x.1.val % p ^ (a - s - 1), x.2.val % q ^ (b - 1)))
    (t := Finset.range (p ^ (a - s - 1))
      ×ˢ Finset.range (q ^ (b - 1)))
    (fun x _ => Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr
        (Nat.mod_lt _ (pow_pos hp.pos _)),
       Finset.mem_range.mpr
        (Nat.mod_lt _ (pow_pos hq.pos _))⟩)]
  apply Finset.sum_eq_zero
  rintro ⟨g, h⟩ -
  set F := X.filter (fun x =>
    (x.1.val % p ^ (a - s - 1), x.2.val % q ^ (b - 1))
      = (g, h)) with hFdef
  by_cases hF : F.Nonempty
  · obtain ⟨x0, hx0F⟩ := hF
    rw [hFdef, Finset.mem_filter] at hx0F
    obtain ⟨hx0X, hx0gh⟩ := hx0F
    obtain ⟨hg0, hh0⟩ := Prod.mk.injEq .. |>.mp hx0gh
    have hk0 : x0.2.val / q ^ (b - 1) < q := by
      apply Nat.div_lt_of_lt_mul
      have hlt := ZMod.val_lt x0.2
      have he : q ^ (b - 1) * q = q ^ b := by
        rw [← pow_succ, Nat.sub_add_cancel hb]
      omega
    -- A second child index `k1 ≠ k0` is occupied in the fiber,
    -- by equidistribution.
    obtain ⟨k1, hk1q, hk1ne⟩ : ∃ k1 : ℕ, k1 < q
        ∧ k1 ≠ x0.2.val / q ^ (b - 1) := by
      have hq2 := hq.two_le
      by_cases h0 : x0.2.val / q ^ (b - 1) = 0
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨0, hq.pos, by omega⟩
    have hcount0 : 0 < (X.filter (fun x =>
        x.1.val % p ^ (a - s - 1) = g
          ∧ x.2.val % q ^ (b - 1) = h
          ∧ x.2.val / q ^ (b - 1)
            = x0.2.val / q ^ (b - 1))).card :=
      Finset.card_pos.mpr ⟨x0, Finset.mem_filter.mpr
        ⟨hx0X, hg0, hh0, rfl⟩⟩
    have hcount1 : 0 < (X.filter (fun x =>
        x.1.val % p ^ (a - s - 1) = g
          ∧ x.2.val % q ^ (b - 1) = h
          ∧ x.2.val / q ^ (b - 1) = k1)).card := by
      rw [heq g h k1 _ hk1q hk0]
      exact hcount0
    obtain ⟨x1, hx1mem⟩ := Finset.card_pos.mp hcount1
    rw [Finset.mem_filter] at hx1mem
    obtain ⟨hx1X, hg1, hh1, hk1eq⟩ := hx1mem
    have hx1F : x1 ∈ F := by
      rw [hFdef, Finset.mem_filter]
      exact ⟨hx1X, Prod.ext hg1 hh1⟩
    -- No-difference forces one `p`-digit mod `p^(a-s)` in `F`.
    have hkey : ∀ x ∈ F, ∀ y ∈ F,
        x.2.val / q ^ (b - 1) ≠ y.2.val / q ^ (b - 1) →
        x.1.val % p ^ (a - s) = y.1.val % p ^ (a - s) := by
      intro x hxF y hyF hkne
      rw [hFdef, Finset.mem_filter] at hxF hyF
      obtain ⟨hxX, hxgh⟩ := hxF
      obtain ⟨hyX, hygh⟩ := hyF
      obtain ⟨hxg, hxh⟩ := Prod.mk.injEq .. |>.mp hxgh
      obtain ⟨hyg, hyh⟩ := Prod.mk.injEq .. |>.mp hygh
      by_contra hne'
      exact hkne (hcon x hxX y hyX
        (by rw [hxg, hyg]) hne' (by rw [hxh, hyh]))
    have hdigit : ∀ x ∈ F,
        x.1.val % p ^ (a - s) = x0.1.val % p ^ (a - s) := by
      intro x hxF
      have hx0F' : x0 ∈ F := by
        rw [hFdef, Finset.mem_filter]
        exact ⟨hx0X, Prod.ext hg0 hh0⟩
      by_cases hk : x.2.val / q ^ (b - 1)
          = x0.2.val / q ^ (b - 1)
      · have hkne1 : x.2.val / q ^ (b - 1)
            ≠ x1.2.val / q ^ (b - 1) := by
          rw [hk1eq, hk]
          exact Ne.symm hk1ne
        have hkne2 : x1.2.val / q ^ (b - 1)
            ≠ x0.2.val / q ^ (b - 1) := by
          rw [hk1eq]
          exact hk1ne
        have h1 := hkey x hxF x1 hx1F hkne1
        have h2 := hkey x1 hx1F x0 hx0F' hkne2
        rw [h1, h2]
      · exact hkey x hxF x0 hx0F' hk
    -- Character factorisation on the fiber.
    set ζp : ℂ := ZMod.stdAddChar (1 : ZMod (p ^ a)) with hζp
    set ζq : ℂ := ZMod.stdAddChar (1 : ZMod (q ^ b)) with hζq
    set ω : ℂ := ζq ^ (q ^ (b - 1)) with hω
    set C : ℂ := ζp ^ (x0.1.val * p ^ s) * ζq ^ h with hC
    have hchar : ∀ x ∈ F,
        Paqbr83C3.char2 x (((p ^ s : ℕ) : ZMod (p ^ a)), 1)
          = C * ω ^ (x.2.val / q ^ (b - 1)) := by
      intro x hxF
      rw [hFdef, Finset.mem_filter] at hxF
      obtain ⟨hxX, hxgh⟩ := hxF
      obtain ⟨hxg, hxh⟩ := Prod.mk.injEq .. |>.mp hxgh
      have hfst : ZMod.stdAddChar
            (x.1 * ((p ^ s : ℕ) : ZMod (p ^ a)))
          = ζp ^ (x0.1.val * p ^ s) := by
        have e1 : x.1 * ((p ^ s : ℕ) : ZMod (p ^ a))
            = ((x.1.val * p ^ s : ℕ) : ZMod (p ^ a)) := by
          nth_rewrite 1 [← ZMod.natCast_zmod_val x.1]
          rw [← Nat.cast_mul]
        rw [e1, Paqbr84C1.stdAddChar_natCast]
        apply Paqbr85D2.pow_eq_pow_of_modEq85D2
          Paqbr84C1.isPrimitiveRoot_stdAddChar_one.pow_eq_one
        have hmod : x.1.val ≡ x0.1.val [MOD p ^ (a - s)] :=
          hdigit x (by
            rw [hFdef, Finset.mem_filter]
            exact ⟨hxX, Prod.ext hxg hxh⟩)
        have hmul := hmod.mul_right' (p ^ s)
        rwa [← pow_add, Nat.sub_add_cancel hs.le] at hmul
      have hsnd : ZMod.stdAddChar (x.2 * (1 : ZMod (q ^ b)))
          = ζq ^ h * ω ^ (x.2.val / q ^ (b - 1)) := by
        have e1 : x.2 * (1 : ZMod (q ^ b))
            = ((x.2.val : ℕ) : ZMod (q ^ b)) := by
          rw [mul_one, ZMod.natCast_zmod_val]
        have eval : x.2.val
            = h + (x.2.val / q ^ (b - 1)) * q ^ (b - 1) := by
          rw [← hxh, mul_comm]
          exact (Nat.mod_add_div _ _).symm
        calc ZMod.stdAddChar (x.2 * (1 : ZMod (q ^ b)))
            = ζq ^ (x.2.val) := by
              rw [e1, Paqbr84C1.stdAddChar_natCast]
          _ = ζq ^ (h + (x.2.val / q ^ (b - 1))
                * q ^ (b - 1)) := congrArg _ eval
          _ = ζq ^ h * ω ^ (x.2.val / q ^ (b - 1)) := by
              rw [pow_add]
              congr 1
              rw [hω, ← pow_mul,
                Nat.mul_comm (q ^ (b - 1))
                  (x.2.val / q ^ (b - 1))]
      unfold Paqbr83C3.char2
      rw [hfst, hsnd, hC]
      ring
    -- Sum over the fiber, grouped by child index.
    have hsumF : (∑ x ∈ F,
        Paqbr83C3.char2 x (((p ^ s : ℕ) : ZMod (p ^ a)), 1))
        = C * ∑ k ∈ Finset.range q,
            ((X.filter (fun x =>
              x.1.val % p ^ (a - s - 1) = g
                ∧ x.2.val % q ^ (b - 1) = h
                ∧ x.2.val / q ^ (b - 1) = k)).card : ℂ)
              * ω ^ k := by
      rw [Finset.mul_sum]
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun x : ZMod (p ^ a) × ZMod (q ^ b) =>
          x.2.val / q ^ (b - 1))
        (t := Finset.range q)
        (fun x hxF => Finset.mem_range.mpr (by
          apply Nat.div_lt_of_lt_mul
          have hlt := ZMod.val_lt x.2
          have he : q ^ (b - 1) * q = q ^ b := by
            rw [← pow_succ, Nat.sub_add_cancel hb]
          omega))]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      have hfilter : F.filter
            (fun x => x.2.val / q ^ (b - 1) = k)
          = X.filter (fun x =>
              x.1.val % p ^ (a - s - 1) = g
                ∧ x.2.val % q ^ (b - 1) = h
                ∧ x.2.val / q ^ (b - 1) = k) := by
        ext x
        simp only [hFdef, Finset.mem_filter, Prod.mk.injEq]
        tauto
      rw [hfilter, Finset.sum_congr rfl
        (g := fun _ => C * ω ^ k)
        (fun x hx => by
          rw [Finset.mem_filter] at hx
          obtain ⟨hxX, hxg, hxh, hxk⟩ := hx
          rw [hchar x (by
            rw [hFdef, Finset.mem_filter]
            exact ⟨hxX, Prod.ext hxg hxh⟩), hxk])]
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsumF]
    have hωprim : IsPrimitiveRoot ω q := by
      rw [hω, hζq]
      apply IsPrimitiveRoot.pow (pow_pos hq.pos b)
        Paqbr84C1.isPrimitiveRoot_stdAddChar_one
      conv_lhs => rw [← Nat.sub_add_cancel hb]
      exact pow_succ q (b - 1)
    have hgeom : (∑ k ∈ Finset.range q, ω ^ k) = 0 :=
      hωprim.geom_sum_eq_zero hq.one_lt
    have hfactor : (∑ k ∈ Finset.range q,
        ((X.filter (fun x =>
          x.1.val % p ^ (a - s - 1) = g
            ∧ x.2.val % q ^ (b - 1) = h
            ∧ x.2.val / q ^ (b - 1) = k)).card : ℂ) * ω ^ k)
        = ((X.filter (fun x =>
            x.1.val % p ^ (a - s - 1) = g
              ∧ x.2.val % q ^ (b - 1) = h
              ∧ x.2.val / q ^ (b - 1)
                = x0.2.val / q ^ (b - 1))).card : ℂ)
          * ∑ k ∈ Finset.range q, ω ^ k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      rw [heq g h k _ hk hk0]
    rw [hfactor, hgeom, mul_zero, mul_zero]
  · rw [Finset.not_nonempty_iff_eq_empty] at hF
    rw [hF]
    simp

/-- **Lemma 5.6 (Malikiosis), spectral form:** under the
hypotheses of `lemma56_exists_diff88A1`, every spectrum `Y`
of `X` satisfies `mask87 Y (s+1) 1 = 0`, i.e.
`Y(ζ_{p^{s+1}q}) = 0`.  With `s = m_p(X)` this is exactly
the input Prop. 10.4 consumes. -/
theorem lemma56_mask87_eq_zero88A1 {p q a b s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hs : s < a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {X Y : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (h : Paqbr83C3.SpectralPair2 X Y)
    (hne : Paqbr87A2.mask87 X (a - s) b ≠ 0)
    (heq : EquidistQ88A1 X s) :
    Paqbr87A2.mask87 Y (s + 1) 1 = 0 := by
  obtain ⟨x, hxX, x', hx'X, hg, hdigit, hh, hk⟩ :=
    lemma56_exists_diff88A1 hp hq hs hb hne heq
  have ha : 1 ≤ a := by omega
  -- Exact-level representatives of the two components.
  obtain ⟨u, hu, hu_eq⟩ := exists_coprime_mul_eq_of_val88A1
    (ℓ := p) (B := a) (L := s + 1) hp
    (z := (x - x').1) (by
      have hdvd := dvd_val_sub88A1
        (m := p ^ (a - s - 1)) (pow_dvd_pow p (by omega)) hg
      have he : a - (s + 1) = a - s - 1 := by omega
      rw [he]
      exact Nat.mod_eq_zero_of_dvd hdvd)
    (by
      intro hzero
      apply hdigit
      have he : a - (s + 1) + 1 = a - s := by omega
      rw [he] at hzero
      exact modEq_of_dvd_val_sub88A1
        (m := p ^ (a - s)) (pow_dvd_pow p (by omega))
        (Nat.dvd_of_mod_eq_zero hzero))
  obtain ⟨v, hv, hv_eq⟩ := exists_coprime_mul_eq_of_val88A1
    (ℓ := q) (B := b) (L := 1) hq
    (z := (x - x').2) (by
      have hdvd := dvd_val_sub88A1
        (m := q ^ (b - 1)) (pow_dvd_pow q (by omega)) hh
      exact Nat.mod_eq_zero_of_dvd hdvd)
    (by
      intro hzero
      apply hk
      have he : b - 1 + 1 = b := by omega
      rw [he, Nat.mod_eq_of_lt (ZMod.val_lt _)] at hzero
      have hsub : (x - x').2 = 0 := by
        rw [← ZMod.natCast_zmod_val (x - x').2, hzero]
        simp
      have hx2 : x.2 = x'.2 := sub_eq_zero.mp hsub
      rw [hx2])
  have hne' : x' ≠ x := by
    intro he
    apply hk
    rw [he]
  exact Paqbr87A2.mask87_eq_zero_of_diff87 hp hq hpq ha hb
    h.symm hx'X hxX hne' hu hv (Prod.ext hu_eq hv_eq)

/-- Mask values transport along axis swap. -/
theorem mask87_swapSet88A1 {p q a b : ℕ}
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    (X : Finset (ZMod (p ^ a) × ZMod (q ^ b))) (s t : ℕ) :
    Paqbr87A2.mask87 (Paqbr86B1.swapSet86B1 X) t s
      = Paqbr87A2.mask87 X s t := by
  rw [Paqbr87A2.mask87, Paqbr87A2.mask87,
    Paqbr86B1.fourier2_swap86B1]
  rfl

/-- **Lemma 5.6, symmetric form:** if `mask87 X a (b - t) ≠ 0`
and `q^(t+1) · X` is a union of `p`-cycles as a multiset
(`EquidistP88A1 X t`), with `t < b`, then every spectrum `Y`
of `X` satisfies `mask87 Y 1 (t+1) = 0`, i.e.
`Y(ζ_{p q^{t+1}}) = 0` (Prop. 10.4's second mixed zero).
By transport along `Prod.swap` to
`lemma56_mask87_eq_zero88A1`. -/
theorem lemma56_mask87_eq_zero_swap88A1 {p q a b t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ht : t < b) (ha : 1 ≤ a)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {X Y : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (h : Paqbr83C3.SpectralPair2 X Y)
    (hne : Paqbr87A2.mask87 X a (b - t) ≠ 0)
    (heq : EquidistP88A1 X t) :
    Paqbr87A2.mask87 Y 1 (t + 1) = 0 := by
  have heq' : EquidistQ88A1 (Paqbr86B1.swapSet86B1 X) t := by
    intro g h k k' hk hk'
    have hcard : ∀ l : ℕ,
        ((Paqbr86B1.swapSet86B1 X).filter (fun x =>
          x.1.val % q ^ (b - t - 1) = g
            ∧ x.2.val % p ^ (a - 1) = h
            ∧ x.2.val / p ^ (a - 1) = l)).card
        = (X.filter (fun x =>
            x.2.val % q ^ (b - t - 1) = g
              ∧ x.1.val % p ^ (a - 1) = h
              ∧ x.1.val / p ^ (a - 1) = l)).card := by
      intro l
      rw [Paqbr86B1.swapSet86B1, Finset.filter_image]
      exact Finset.card_image_of_injective _
        Prod.swap_injective
    rw [hcard k, hcard k']
    exact heq g h k k' hk hk'
  have hne' : Paqbr87A2.mask87 (Paqbr86B1.swapSet86B1 X)
      (b - t) a ≠ 0 := by
    rw [mask87_swapSet88A1]
    exact hne
  have hconcl := lemma56_mask87_eq_zero88A1 hq hp
    (Ne.symm hpq) ht ha
    (Paqbr87A3.spectralPair2_swap87A3 h) hne' heq'
  rwa [mask87_swapSet88A1] at hconcl

/-! ## Regression examples (`p = 2` genuinely called) -/

/-- Regression: Lemma 5.6 difference form at `p = 2`, `q = 3`,
`a = 2`, `b = 1`, `s = 0`, on the concrete set
`X = {(0,0), (2,1), (0,2)} ⊆ ZMod 4 × ZMod 3`, which is
`q`-equidistributed over `g mod 2` (one point of each child
index over `g = 0`, none over `g = 1`) and has
`mask87 X 2 1 = 1 - ω + ω^2 = -2ω ≠ 0`
(`ω = stdAddChar (1 : ZMod 3)`).  The conclusion is the
exact-level `(1, 1)` difference `(2,1) - (0,0)`. -/
theorem regression_lemma56_p2_88A1 :
    ∃ x ∈ ({(0, 0), (2, 1), (0, 2)} :
        Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))),
      ∃ x' ∈ ({(0, 0), (2, 1), (0, 2)} :
          Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))),
        x.1.val % 2 ^ (2 - 0 - 1) = x'.1.val % 2 ^ (2 - 0 - 1)
          ∧ x.1.val % 2 ^ (2 - 0) ≠ x'.1.val % 2 ^ (2 - 0)
          ∧ x.2.val % 3 ^ (1 - 1) = x'.2.val % 3 ^ (1 - 1)
          ∧ x.2.val / 3 ^ (1 - 1) ≠ x'.2.val / 3 ^ (1 - 1) := by
  apply lemma56_exists_diff88A1 (p := 2) (q := 3) (a := 2)
    (b := 1) (s := 0) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  · -- `mask87 X 2 1 = 1 - ω + ω^2 ≠ 0`.
    set ω : ℂ := ZMod.stdAddChar (1 : ZMod (3 ^ 1)) with hω
    have hωprim : IsPrimitiveRoot ω 3 := by
      rw [hω]
      simpa using
        Paqbr84C1.isPrimitiveRoot_stdAddChar_one (N := 3 ^ 1)
    have hsum : 1 + ω + ω ^ 2 = 0 := by
      have h := hωprim.geom_sum_eq_zero (by norm_num)
      simp [Finset.sum_range_succ] at h
      linear_combination h
    have h2 : ZMod.stdAddChar (2 : ZMod (2 ^ 2)) = -1 := by
      have hprim : IsPrimitiveRoot
          (ZMod.stdAddChar (1 : ZMod (2 ^ 2))) 4 := by
        simpa using
          Paqbr84C1.isPrimitiveRoot_stdAddChar_one (N := 2 ^ 2)
      have e : ZMod.stdAddChar (2 : ZMod (2 ^ 2))
          = (ZMod.stdAddChar (1 : ZMod (2 ^ 2))) ^ 2 := by
        rw [← Paqbr84C1.stdAddChar_natCast]
        norm_num
      rw [e]
      have hsq : ((ZMod.stdAddChar (1 : ZMod (2 ^ 2))) ^ 2) ^ 2
          = 1 := by
        rw [← pow_mul]
        exact hprim.pow_eq_one
      rcases sq_eq_one_iff.mp hsq with h1 | h1
      · exfalso
        have hdvd := (hprim.pow_eq_one_iff_dvd 2).mp h1
        norm_num at hdvd
      · exact h1
    have hmask : Paqbr87A2.mask87
          ({(0, 0), (2, 1), (0, 2)} :
            Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))) (2 - 0) 1
        = 1 - ω + ω ^ 2 := by
      rw [Paqbr87A2.mask87]
      have hfreq : Paqbr87A2.freq87 (p := 2) (q := 3) (a := 2)
            (b := 1) (2 - 0) 1 = (1, 1) := by
        apply Prod.ext <;> simp [Paqbr87A2.freq87]
      rw [hfreq, Paqbr83C3.fourier2]
      rw [Finset.sum_insert (by decide),
        Finset.sum_insert (by decide),
        Finset.sum_singleton]
      have hc1 : Paqbr83C3.char2
            ((0, 0) : ZMod (2 ^ 2) × ZMod (3 ^ 1)) (1, 1)
          = 1 := by simp [Paqbr83C3.char2]
      have hc2 : Paqbr83C3.char2
            ((2, 1) : ZMod (2 ^ 2) × ZMod (3 ^ 1)) (1, 1)
          = -ω := by
        unfold Paqbr83C3.char2
        simp only [mul_one]
        rw [h2]
        simp [hω]
      have hc3 : Paqbr83C3.char2
            ((0, 2) : ZMod (2 ^ 2) × ZMod (3 ^ 1)) (1, 1)
          = ω ^ 2 := by
        unfold Paqbr83C3.char2
        simp only [AddChar.map_zero_eq_one, one_mul,
          mul_one]
        rw [hω, ← Paqbr84C1.stdAddChar_natCast]
        norm_num
      rw [hc1, hc2, hc3]
      ring
    rw [hmask]
    intro hzero
    have hval : (1 : ℂ) - ω + ω ^ 2 = -2 * ω := by
      linear_combination hsum
    rw [hval] at hzero
    have hω0 : ω = 0 := by
      have := mul_eq_zero.mp hzero
      rcases this with h | h
      · norm_num at h
      · exact h
    exact Paqbr87A2.stdAddChar_ne_zero87 1 hω0
  · -- Equidistribution, by finite check on the prefixes.
    intro g h k k' hk hk'
    by_cases hh : h = 0
    · subst hh
      by_cases hg : g = 0
      · subst hg
        interval_cases k <;> interval_cases k' <;> decide
      · by_cases hg1 : g = 1
        · subst hg1
          interval_cases k <;> interval_cases k' <;> decide
        · have hempty : ∀ l : ℕ,
              (({(0, 0), (2, 1), (0, 2)} :
                  Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))).filter
                (fun x => x.1.val % 2 ^ (2 - 0 - 1) = g
                  ∧ x.2.val % 3 ^ (1 - 1) = 0
                  ∧ x.2.val / 3 ^ (1 - 1) = l)).card = 0 := by
            intro l
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro x _ hcond
            have hlt : x.1.val % 2 ^ (2 - 0 - 1) < 2 := by
              apply Nat.mod_lt
              norm_num
            omega
          rw [hempty k, hempty k']
    · have hempty : ∀ l : ℕ,
          (({(0, 0), (2, 1), (0, 2)} :
              Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))).filter
            (fun x => x.1.val % 2 ^ (2 - 0 - 1) = g
              ∧ x.2.val % 3 ^ (1 - 1) = h
              ∧ x.2.val / 3 ^ (1 - 1) = l)).card = 0 := by
        intro l
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _ hcond
        have : x.2.val % 3 ^ (1 - 1) = 0 := by
          rw [show (3 : ℕ) ^ (1 - 1) = 1 from rfl, Nat.mod_one]
        omega
      rw [hempty k, hempty k']

/-- Regression: Lam–Leung semigroup + Prop. 8.4 mask form at
`p = 2`, `q = 3`, `a = b = 1`.  The `2`-cycle
`X = {(0,0), (1,0)}` has `mask87 X 1 1 = 0`, hence
`|X| = 2 = 2x + 3y` for some `x y`; the singleton `{(0,0)}`
has both pure full masks nonzero, hence is not exclusively
a union of `2`-cycles or of `3`-cycles. -/
theorem regression_lamLeung_prop84_p2_88A1 :
    (∃ x y : ℕ, 2 = 2 * x + 3 * y)
      ∧ ¬ Paqbr87A2.pCycleUnion87
          ({(0, 0)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1)))
      ∧ ¬ Paqbr87A2.qCycleUnion87
          ({(0, 0)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))) := by
  have hzero : Paqbr87A2.mask87
        ({(0, 0), (1, 0)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1)))
        1 1 = 0 := by
    rw [Paqbr87A2.mask87]
    have hfreq : Paqbr87A2.freq87 (p := 2) (q := 3) (a := 1)
          (b := 1) 1 1 = (1, 1) := by
      apply Prod.ext <;> simp [Paqbr87A2.freq87]
    rw [hfreq, Paqbr83C3.fourier2,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have hc1 : Paqbr83C3.char2
          ((0, 0) : ZMod (2 ^ 1) × ZMod (3 ^ 1)) (1, 1) = 1 := by
      simp [Paqbr83C3.char2]
    have hc2 : Paqbr83C3.char2
          ((1, 0) : ZMod (2 ^ 1) × ZMod (3 ^ 1)) (1, 1)
        = -1 := by
      unfold Paqbr83C3.char2
      simp only [mul_one, AddChar.map_zero_eq_one]
      have hprim : IsPrimitiveRoot
          (ZMod.stdAddChar (1 : ZMod (2 ^ 1))) 2 := by
        simpa using
          Paqbr84C1.isPrimitiveRoot_stdAddChar_one (N := 2 ^ 1)
      have hsq : (ZMod.stdAddChar (1 : ZMod (2 ^ 1))) ^ 2
          = 1 := hprim.pow_eq_one
      rcases sq_eq_one_iff.mp hsq with h1 | h1
      · exfalso
        have hdvd := (hprim.pow_eq_one_iff_dvd 1).mp (by simpa using h1)
        norm_num at hdvd
      · exact h1
    rw [hc1, hc2]
    norm_num
  have hcard := lamLeung_card_semigroup88A1 (p := 2) (q := 3)
    (a := 1) (b := 1) (s := 1) (t := 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) _ hzero
  have hcard2 : ({(0, 0), (1, 0)} :
      Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))).card = 2 := by
    decide
  rw [hcard2] at hcard
  refine ⟨hcard, ?_⟩
  exact prop84_not_exclusive_of_pure_ne_zero88A1 (p := 2)
    (q := 3) (a := 1) (b := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (Paqbr87A2.mask87_singleton_ne_zero87 _ 1 0)
    (Paqbr87A2.mask87_singleton_ne_zero87 _ 0 1)

/-- Regression: Corollary 8.3 genuinely called at `p = 2`,
`q = 3`, `a = b = 1` (hypotheses as stated). -/
theorem regression_cor83_p2_88A1
    {A B : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))}
    (h : Paqbr83C3.SpectralPair2 A B)
    (hA : Paqbr87A1.Primitive2 A)
    (hB : Paqbr87A1.Primitive2 B) :
    Paqbr87A2.mask87 A 1 1 = 0
      ∧ Paqbr87A2.mask87 B 1 1 = 0 :=
  cor83_mask87_full_eq_zero88A1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) h hA hB

#check @lamLeung_mask87_decomp88A1
#check @lamLeung_card_semigroup88A1
#check @lamLeung_fiber_dichotomy88A1
#check @mask87_eq_zero_of_pCycleUnion88A1
#check @prop84_not_exclusive_of_pure_ne_zero88A1
#check @cor83_mask87_full_eq_zero88A1
#check @lemma56_exists_diff88A1
#check @lemma56_mask87_eq_zero88A1
#check @lemma56_mask87_eq_zero_swap88A1
#check @regression_lemma56_p2_88A1
#check @regression_lamLeung_prop84_p2_88A1
#check @regression_cor83_p2_88A1

#print axioms lamLeung_mask87_decomp88A1
#print axioms lamLeung_card_semigroup88A1
#print axioms lamLeung_fiber_dichotomy88A1
#print axioms mask87_eq_zero_of_pCycleUnion88A1
#print axioms prop84_not_exclusive_of_pure_ne_zero88A1
#print axioms cor83_mask87_full_eq_zero88A1
#print axioms lemma56_exists_diff88A1
#print axioms lemma56_mask87_eq_zero88A1
#print axioms lemma56_mask87_eq_zero_swap88A1
#print axioms regression_lemma56_p2_88A1
#print axioms regression_lamLeung_prop84_p2_88A1
#print axioms regression_cor83_p2_88A1

end Paqbr88A1
