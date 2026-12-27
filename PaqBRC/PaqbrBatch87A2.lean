module

public import Mathlib
public import PaqBRC.PaqbrBatch86C1

@[expose] public section

/-!
# Batch87 A2: Malikiosis Lemma 10.3 / Proposition 10.4 in actual
# form, Song–Wang §1.2 consumption (mask zeros, `m`, `k`, `K`)

Dispatch: batch87 §A.2.  Sources checked against the originals:

* Malikiosis, *On the structure of spectral and tiling subsets of
  cyclic groups*, Forum Math. Sigma 10:e23 (2022),
  arXiv:2005.05800.  Notation there: `N = p^m q^n`, mask
  polynomial `A(X) = ∑_{a∈A} X^a` (Def. 2.1), `S'_{p,q}` the
  divisibility-minimal moduli with a nontiling spectral set,
  `F(N)` the nontiling spectral sets in `Z_N`.
  - Def. 10.1: `S^N_A(p) = {x ∈ [1,m] : A(ζ_{p^x}) = 0}`,
    `R^N_A(p) = {x ∈ [0,m] : A(ζ_{N/p^x}) = 0}`, and
    `m_p(A)` = maximal `x ≤ m` with `A(ζ_{N/p^x}) ≠ 0`
    (`-1` if none); similarly for `q`.
  - Lemma 10.3 (`N ∈ S'_{p,q}`, `A ∈ F(N)`, `B` a spectrum):
    (10.2)/(10.3) root-pattern symmetry, equivalently
    (10.4) `x ≤ m_p(A) → (A(ζ_{N/p^x}) = 0 ↔ B(ζ_{p^{x+1}}) = 0)`
    and (10.5) the `q`-analogue.
  - Proposition 10.4 (same hypotheses):
    `A(ζ_{q^n}) = A(ζ_{p^m}) = 0` and
    `B(ζ_{p^{m_p(A)+1} q}) = B(ζ_{p q^{m_q(A)+1}}) = 0`.
  - Theorem 10.9 summarises the maximal-counterexample reduction.
  The proofs of Lemma 10.3 / Prop. 10.4 in the paper use
  §8 primitivity / Prop. 8.4 (not exclusively `p`- or `q`-cycles),
  Theorem 5.2 (Lam–Leung cycle decomposition), Lemma 9.2
  (absorption/equidistribution dichotomy) and a counting argument
  (`1/q = s/p^t` impossible); Prop. 10.4 additionally uses
  Lemma 10.2 and Lemma 5.6.  Those inputs are **not** in the
  compiled module tree, so Lemma 10.3 / Prop. 10.4 themselves are
  NOT proved here and are never advertised as theorems: they
  appear only as the explicit residual hypothesis
  `Malikiosis103_10487` below, in literal mask notation, from
  which the exact Song–Wang consumption form (1.3) is derived.

* Song–Wang, arXiv:2611.38476v1, §1.1–§1.2: mask
  `M_D(X) = ∑_{z∈D} X^z`, `D[d] = M_D(ζ_d)` for `d ∣ N`;
  (1.1) difference zeros; §1.2 minimal modulus `N = p^a q^b`,
  `p < q`, maximum-cardinality nontiling `A` with spectrum `B`,
  Theorem 10.9 properties (i) `A[p] = A[q] = B[N] = B[q^b] = 0`,
  (ii) `B` not exclusively `p`-cycles or exclusively `q`-cycles,
  (iii) absorption-freeness at `p`-levels;
  `m = max{j ∈ {0,…,a} : B[N/p^j] ≠ 0}`, `K = m+1`,
  (1.3) `B[N/p^j] = 0 ↔ A[p^{j+1}] = 0 (0 ≤ j ≤ m)`,
  `A[p^{m+1} q] = 0`, obtained by applying Malikiosis
  Lemma 10.3 + Prop. 10.4 to the pair `(B, A)` (so Song–Wang's
  `m` is Malikiosis's `m_p(B)`);
  `k` = number of consecutive zeros in `A[p], A[p^2], …`, and
  (1.4) `1 ≤ k < K ≤ a`, `A[p^j] = 0 (1 ≤ j ≤ k)`,
  `A[p^{k+1}] ≠ 0`, `B[N/p^j] = 0 (0 ≤ j < k)`,
  `A[p^K] ≠ 0`, `A[p^K q] = 0`.

## What is proved here (unconditional, no supply Prop)

* `mask87 X s t`: the Song–Wang mask value `X[p^s q^t]` in CRT
  coordinates `ZMod (p^a) × ZMod (q^b)`, as `fourier2` at the
  canonical frequency of axis orders `(p^s, q^t)`.  Its vanishing
  is equivalent to vanishing at every unit-scaled frequency of
  those orders (Galois invariance, 85D2), which is exactly the
  statement that the mask polynomial vanishes at `ζ_{p^s q^t}`
  (all primitive roots are Galois conjugate; Song–Wang §1.1).
* Song–Wang (1.1) in mask form: a difference of two spectrum
  points at exact levels `(s, t)` forces `mask87 A s t = 0`.
* `q`-cycle unions (invariance under the order-`q` shift) have
  `mask87 X s b = 0` for every `s`, and conversely if
  `mask87 B s b = 0` for all `s ≤ a` then `B` is a union of
  `q`-cycles — proved by the Fourier-inversion argument Song–Wang
  give in §1.2 (frequencies not divisible by `q` have order
  `N/p^j`; the rest are shift-invariant).  Hence, under the
  Theorem 10.9(ii) hypothesis "`B` is not exclusively `q`-cycles"
  (explicit hypothesis; that is line A1's maximal-counterexample
  output, not proved here), Song–Wang's `m` exists, is the
  maximum of `{j ≤ a : B[N/p^j] ≠ 0}`, satisfies maximality, and
  `m < a` from `B[q^b] = 0` (Theorem 10.9(i), explicit hypothesis).
* From the explicit residual `Malikiosis103_10487` (Lemma 10.3
  (10.4) + Prop. 10.4 applied to `(B, A)`, literal form) the
  consumption identity (1.3) is derived, and from (1.3) together
  with `A[p] = 0` the full (1.4) package with `K = m+1` and the
  consecutive-initial-zeros index `k` (`1 ≤ k < K ≤ a`, etc.).

## Residual (exact, NOT assumed away)

Lemma 10.3 (10.4)/(10.5) and Proposition 10.4 of Malikiosis at a
divisibility-minimal modulus with `A ∈ F(N)`, i.e. in the form
consumed here `Malikiosis103_10487`.  Its paper proof needs
Lam–Leung (Thm. 5.2), absorption/equidistribution (Lemma 9.2),
Prop. 8.4 / Cor. 8.3 primitivity consequences, Lemma 10.2 and
Lemma 5.6 — none currently compiled.  Also Theorem 10.9(i)/(ii)
inputs (`B[q^b] = 0`, `A[p] = 0`, `B` not exclusively `q`-cycles)
are explicit hypotheses here.  `hTwoPrimary'` / PAQBR are NOT
claimed closed.
-/

namespace Paqbr87A2

open Finset

/-! ## Mask values in CRT coordinates -/

/-- Canonical frequency of axis orders `(p^s, q^t)` in
`ZMod (p^a) × ZMod (q^b)` (for `s ≤ a`, `t ≤ b`). -/
noncomputable def freq87 {p q a b : ℕ} [NeZero (p ^ a)]
    [NeZero (q ^ b)] (s t : ℕ) :
    ZMod (p ^ a) × ZMod (q ^ b) :=
  (((p ^ (a - s) : ℕ) : ZMod (p ^ a)),
    ((q ^ (b - t) : ℕ) : ZMod (q ^ b)))

/-- Song–Wang mask value `X[p^s q^t]`, CRT form: `fourier2` at the
canonical frequency of orders `(p^s, q^t)`.  Vanishing is
independent of the chosen primitive roots (next theorem), matching
`M_X(ζ_{p^s q^t}) = 0`. -/
noncomputable def mask87 {p q a b : ℕ} [NeZero (p ^ a)]
    [NeZero (q ^ b)] (X : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (s t : ℕ) : ℂ :=
  Paqbr83C3.fourier2 X (freq87 (p := p) (q := q) (a := a) (b := b) s t)

/-- A unit multiple of the canonical frequency component, in cast
form. -/
theorem nsmul_freq87_fst {p a s u : ℕ} [NeZero (p ^ a)] :
    u • ((p ^ (a - s) : ℕ) : ZMod (p ^ a))
      = ((p ^ (a - s) * u : ℕ) : ZMod (p ^ a)) := by
  rw [nsmul_eq_mul]
  push_cast
  ring

theorem nsmul_freq87_snd {q b t v : ℕ} [NeZero (q ^ b)] :
    v • ((q ^ (b - t) : ℕ) : ZMod (q ^ b))
      = ((q ^ (b - t) * v : ℕ) : ZMod (q ^ b)) := by
  rw [nsmul_eq_mul]
  push_cast
  ring

/-- Existence of a unit inverse multiplier modulo `p^a`, itself
prime to `p` (for `1 ≤ a`). -/
theorem exists_unit_inv87 {p a u : ℕ} (_hp : p.Prime) (ha : 1 ≤ a)
    [NeZero (p ^ a)] (hu : Nat.Coprime u p) :
    ∃ u' : ℕ, Nat.Coprime u' p ∧
      ((u' * u : ℕ) : ZMod (p ^ a)) = 1 := by
  have hcop : Nat.Coprime u (p ^ a) :=
    ((Nat.coprime_pow_right_iff ha) u p).mpr hu
  have hunit : IsUnit (u : ZMod (p ^ a)) :=
    (ZMod.isUnit_iff_coprime u (p ^ a)).mpr hcop
  obtain ⟨U, hU⟩ := hunit
  refine ⟨((U⁻¹ : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)).val, ?_, ?_⟩
  · -- coprime to `p`: any common divisor divides `u' * u ≡ 1`.
    have hcast : ((((U⁻¹ : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)).val * u : ℕ) :
        ZMod (p ^ a)) = 1 := by
      push_cast
      rw [ZMod.natCast_zmod_val, ← hU]
      simp
    have hmodeq : ((U⁻¹ : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)).val * u ≡ 1 [MOD p ^ a] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp (by
        simpa using hcast)
    apply Nat.coprime_of_dvd'
    intro k hkprime hk1 hk2
    have hkpa : k ∣ p ^ a := dvd_trans hk2 (dvd_pow_self p
      (by omega : a ≠ 0))
    have hkprod : k ∣ ((U⁻¹ : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)).val * u :=
      dvd_mul_of_dvd_left hk1 u
    have : k ∣ 1 := by
      have h := Nat.ModEq.dvd hmodeq
      -- `k ∣ (u' * u - 1)` in integers; combine with `k ∣ u' * u`.
      have h1 : (k : ℤ) ∣ (1 : ℤ) -
          (((U⁻¹ : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)).val * u : ℕ) := by
        have hkpa' : (k : ℤ) ∣ (p ^ a : ℕ) := by exact_mod_cast hkpa
        have h' : ((p ^ a : ℕ) : ℤ) ∣ (1 : ℤ) -
            (((U⁻¹ : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)).val * u : ℕ) := by
          simpa using h
        exact dvd_trans hkpa' h'
      have h2 : (k : ℤ) ∣ (((U⁻¹ : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)).val * u : ℕ) := by
        exact_mod_cast hkprod
      have h3 : (k : ℤ) ∣ 1 := by
        have := dvd_add h1 h2
        simpa using this
      exact_mod_cast h3
    exact this
  · push_cast
    rw [ZMod.natCast_zmod_val, ← hU]
    simp

/-- **Mask zero = vanishing at every unit-scaled frequency** of the
same axis orders (Galois invariance, both directions).  This is
the bridge between `mask87 X s t = 0` and Song–Wang's
`X[p^s q^t] = M_X(ζ_{p^s q^t}) = 0`, whose value at any other
primitive `p^s q^t`-th root is a unit scaling on each CRT axis. -/
theorem mask87_eq_zero_iff_unit87 {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    (X : Finset (ZMod (p ^ a) × ZMod (q ^ b))) (s t u v : ℕ)
    (hu : Nat.Coprime u p) (hv : Nat.Coprime v q) :
    mask87 X s t = 0 ↔
      Paqbr83C3.fourier2 X
        (((p ^ (a - s) * u : ℕ) : ZMod (p ^ a)),
          ((q ^ (b - t) * v : ℕ) : ZMod (q ^ b))) = 0 := by
  have hscale : (((p ^ (a - s) * u : ℕ) : ZMod (p ^ a)),
        ((q ^ (b - t) * v : ℕ) : ZMod (q ^ b)))
      = (u • (freq87 (p := p) (q := q) (a := a) (b := b) s t).1,
        v • (freq87 (p := p) (q := q) (a := a) (b := b) s t).2) := by
    simp only [freq87]
    rw [nsmul_freq87_fst, nsmul_freq87_snd]
  constructor
  · intro h0
    rw [hscale]
    exact Paqbr85D2.fourier2_unit_mul_eq_zero85D2 hp hq hpq X
      (freq87 (p := p) (q := q) (a := a) (b := b) s t) u v hu hv h0
  · intro h0
    obtain ⟨u', hu', huu⟩ := exists_unit_inv87 hp ha hu
    obtain ⟨v', hv', hvv⟩ := exists_unit_inv87 hq hb hv
    have hback : (u' • (u • (freq87 (p := p) (q := q) (a := a) (b := b) s t).1),
          v' • (v • (freq87 (p := p) (q := q) (a := a) (b := b) s t).2)) = freq87 (p := p) (q := q) (a := a) (b := b) s t := by
      apply Prod.ext
      · show u' • (u • (freq87 (p := p) (q := q) (a := a) (b := b) s t).1) = _
        rw [← mul_nsmul, nsmul_eq_mul, Nat.mul_comm u u', huu, one_mul]
      · show v' • (v • (freq87 (p := p) (q := q) (a := a) (b := b) s t).2) = _
        rw [← mul_nsmul, nsmul_eq_mul, Nat.mul_comm v v', hvv, one_mul]
    have h := Paqbr85D2.fourier2_unit_mul_eq_zero85D2 hp hq hpq X
      (u • (freq87 (p := p) (q := q) (a := a) (b := b) s t).1, v • (freq87 (p := p) (q := q) (a := a) (b := b) s t).2) u' v' hu' hv'
      (by rwa [hscale] at h0)
    rwa [hback] at h

/-- Mask value at level `(0, 0)` is the cardinality
(`X[1] = |X|`). -/
theorem mask87_zero_zero87 {p q a b : ℕ} [NeZero (p ^ a)]
    [NeZero (q ^ b)] (X : Finset (ZMod (p ^ a) × ZMod (q ^ b))) :
    mask87 X 0 0 = (X.card : ℂ) := by
  have hfreq : freq87 (p := p) (q := q) (a := a) (b := b) 0 0 = 0 := by
    apply Prod.ext <;> simp [freq87]
  rw [mask87, hfreq, Paqbr83C3.fourier2_zero]

/-- Mask of a singleton is `1` at every level (never a zero). -/
theorem mask87_singleton87 {p q a b : ℕ} [NeZero (p ^ a)]
    [NeZero (q ^ b)] (x : ZMod (p ^ a) × ZMod (q ^ b))
    (s t : ℕ) :
    mask87 {x} s t = Paqbr83C3.char2 x (freq87 (p := p) (q := q) (a := a) (b := b) s t) := by
  simp [mask87, Paqbr83C3.fourier2]

theorem stdAddChar_ne_zero87 {n : ℕ} [NeZero n] (ξ : ZMod n) :
    ZMod.stdAddChar ξ ≠ 0 := by
  intro h0
  have hpow : (ZMod.stdAddChar ξ) ^ addOrderOf ξ = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, addOrderOf_nsmul_eq_zero,
      AddChar.map_zero_eq_one]
  rw [h0] at hpow
  have hpos : 0 < addOrderOf ξ :=
    Nat.pos_of_dvd_of_pos (addOrderOf_dvd_card (x := ξ))
      (by rw [ZMod.card]; exact Nat.pos_of_ne_zero (NeZero.ne n))
  rw [zero_pow (Nat.pos_iff_ne_zero.mp hpos)] at hpow
  exact one_ne_zero hpow.symm

theorem mask87_singleton_ne_zero87 {p q a b : ℕ} [NeZero (p ^ a)]
    [NeZero (q ^ b)] (x : ZMod (p ^ a) × ZMod (q ^ b))
    (s t : ℕ) :
    mask87 {x} s t ≠ 0 := by
  rw [mask87_singleton87]
  unfold Paqbr83C3.char2
  apply mul_ne_zero <;> exact stdAddChar_ne_zero87 _

/-! ## Song–Wang (1.1) in mask form -/

/-- **(1.1), exact-level form:** if two spectrum points differ by
an element of exact axis levels `(s, t)` (unit multiples of the
canonical frequency), the point shore's mask vanishes at
`p^s q^t`.  Arbitrary exponents, either prime may be `2`. -/
theorem mask87_eq_zero_of_diff87 {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (h : Paqbr83C3.SpectralPair2 A B)
    {y z : ZMod (p ^ a) × ZMod (q ^ b)}
    (hy : y ∈ B) (hz : z ∈ B) (hne : y ≠ z)
    {s t u v : ℕ} (hu : Nat.Coprime u p) (hv : Nat.Coprime v q)
    (hdiff : z - y =
      (((p ^ (a - s) * u : ℕ) : ZMod (p ^ a)),
        ((q ^ (b - t) * v : ℕ) : ZMod (q ^ b)))) :
    mask87 A s t = 0 := by
  rw [mask87_eq_zero_iff_unit87 hp hq hpq ha hb A s t u v hu hv,
    ← hdiff]
  exact Paqbr84C1.fourier2_sub_eq_zero_of_spectralPair2 h hy hz hne

/-- **(1.1), level-existence form:** every nonzero difference of
spectrum points has exact levels `(s, t)` (`s = 0` iff the
`p`-component vanishes, similarly `t`), and the point shore's mask
vanishes at `p^s q^t`.  This is Song–Wang's
`A[ord(y - y')] = 0` with `ord` read in CRT coordinates. -/
theorem exists_mask87_eq_zero_of_diff87 {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (h : Paqbr83C3.SpectralPair2 A B)
    {y z : ZMod (p ^ a) × ZMod (q ^ b)}
    (hy : y ∈ B) (hz : z ∈ B) (hne : y ≠ z) :
    ∃ s t : ℕ, s ≤ a ∧ t ≤ b ∧
      (s = 0 ↔ (z - y).1 = 0) ∧ (t = 0 ↔ (z - y).2 = 0) ∧
      mask87 A s t = 0 := by
  by_cases h1 : (z - y).1 = 0
  · by_cases h2 : (z - y).2 = 0
    · exfalso
      apply hne
      have : z - y = 0 := Prod.ext h1 h2
      exact (eq_of_sub_eq_zero this).symm
    · obtain ⟨t, v, ht1, htb, hv, hveq⟩ :=
        Paqbr86C1.exists_level_repr86C1 hq h2
      refine ⟨0, t, Nat.zero_le a, htb,
        ⟨fun _ => h1, fun _ => rfl⟩,
        ⟨fun ht => absurd ht (by omega), fun hz => absurd hz h2⟩,
        ?_⟩
      apply mask87_eq_zero_of_diff87 hp hq hpq ha hb h hy hz hne
        (u := 1) (v := v) (Nat.coprime_one_left p) hv
      apply Prod.ext
      · simp [h1]
      · simpa using hveq
  · obtain ⟨s, u, hs1, hsa, hu, hueq⟩ :=
      Paqbr86C1.exists_level_repr86C1 hp h1
    by_cases h2 : (z - y).2 = 0
    · refine ⟨s, 0, hsa, Nat.zero_le b,
        ⟨fun hs => absurd hs (by omega), fun hz => absurd hz h1⟩,
        ⟨fun _ => h2, fun _ => rfl⟩, ?_⟩
      apply mask87_eq_zero_of_diff87 hp hq hpq ha hb h hy hz hne
        (u := u) (v := 1) hu (Nat.coprime_one_left q)
      apply Prod.ext
      · simpa using hueq
      · simp [h2]
    · obtain ⟨t, v, ht1, htb, hv, hveq⟩ :=
        Paqbr86C1.exists_level_repr86C1 hq h2
      refine ⟨s, t, hsa, htb,
        ⟨fun hs => absurd hs (by omega), fun hz => absurd hz h1⟩,
        ⟨fun ht => absurd ht (by omega), fun hz => absurd hz h2⟩,
        ?_⟩
      apply mask87_eq_zero_of_diff87 hp hq hpq ha hb h hy hz hne
        hu hv
      exact Prod.ext hueq hveq


/-! ## Prime cycles and the mask zeros at full level -/

/-- `X` is a union of `q`-cycles (Song–Wang §1.2 / Malikiosis
Prop. 8.4 language): invariant under translation by the
order-`q` element `(0, q^(b-1))` of the `q`-axis, i.e. a union of
cosets of the subgroup of order `q`. -/
def qCycleUnion87 {p q a b : ℕ} [NeZero (p ^ a)] [NeZero (q ^ b)]
    (X : Finset (ZMod (p ^ a) × ZMod (q ^ b))) : Prop :=
  ∀ x, x ∈ X ↔
    x + (0, ((q ^ (b - 1) : ℕ) : ZMod (q ^ b))) ∈ X

/-- `X` is a union of `p`-cycles: invariant under `(p^(a-1), 0)`. -/
def pCycleUnion87 {p q a b : ℕ} [NeZero (p ^ a)] [NeZero (q ^ b)]
    (X : Finset (ZMod (p ^ a) × ZMod (q ^ b))) : Prop :=
  ∀ x, x ∈ X ↔
    x + (((p ^ (a - 1) : ℕ) : ZMod (p ^ a)), 0) ∈ X

/-- The order-`q` shift character factor at full `q`-level is a
primitive `q`-th root, in particular `≠ 1` (for `1 ≤ b`). -/
theorem char2_qShift_freq87_ne_one87 {p q a b : ℕ}
    (hq : q.Prime) (hb : 1 ≤ b) [NeZero (p ^ a)] [NeZero (q ^ b)]
    (s : ℕ) :
    Paqbr83C3.char2 (0, ((q ^ (b - 1) : ℕ) : ZMod (q ^ b)))
        (freq87 (p := p) (q := q) (a := a) (b := b) s b) ≠ 1 := by
  have hfreq2 : (freq87 (p := p) (q := q) (a := a) (b := b) s b).2
      = 1 := by
    simp [freq87]
  unfold Paqbr83C3.char2
  rw [hfreq2]
  simp only [zero_mul, AddChar.map_zero_eq_one, one_mul, mul_one]
  -- `stdAddChar (q^(b-1)) ≠ 1`
  intro h1
  have hpow : ZMod.stdAddChar ((q ^ (b - 1) : ℕ) : ZMod (q ^ b))
      = (ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ (q ^ (b - 1)) :=
    Paqbr84C1.stdAddChar_natCast _
  rw [hpow] at h1
  have hprim := Paqbr84C1.isPrimitiveRoot_stdAddChar_one
    (N := q ^ b)
  have hdvd : q ^ b ∣ q ^ (b - 1) :=
    (hprim.pow_eq_one_iff_dvd _).mp h1
  have hle : q ^ b ≤ q ^ (b - 1) :=
    Nat.le_of_dvd (pow_pos hq.pos _) hdvd
  have hlt : q ^ (b - 1) < q ^ b :=
    Nat.pow_lt_pow_right hq.one_lt (by omega)
  omega

/-- A union of `q`-cycles has vanishing mask at every
`p^s q^b` (`s` arbitrary): translation invariance multiplies the
Fourier value by a primitive `q`-th root `≠ 1`.  This is the easy
direction of Malikiosis Lemma 10.2 at full `q`-level. -/
theorem mask87_eq_zero_of_qCycleUnion87 {p q a b : ℕ}
    (hq : q.Prime) (hb : 1 ≤ b) [NeZero (p ^ a)] [NeZero (q ^ b)]
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hX : qCycleUnion87 X) (s : ℕ) :
    mask87 X s b = 0 := by
  set τ : ZMod (p ^ a) × ZMod (q ^ b) :=
    (0, ((q ^ (b - 1) : ℕ) : ZMod (q ^ b))) with hτ
  set ξ := freq87 (p := p) (q := q) (a := a) (b := b) s b with hξ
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
    char2_qShift_freq87_ne_one87 hq hb s
  have h0 : Paqbr83C3.fourier2 X ξ * (1 - Paqbr83C3.char2 τ ξ)
      = 0 := by
    rw [mul_sub, mul_one, ← hshift, sub_self]
  rcases mul_eq_zero.mp h0 with h | h
  · exact h
  · exfalso
    apply hc
    have : Paqbr83C3.char2 τ ξ = 1 := by
      have := sub_eq_zero.mp h
      exact this.symm
    exact this

/-! ## Fourier inversion and the converse (Song–Wang §1.2) -/

/-- One-axis character orthogonality. -/
theorem sum_stdAddChar_mul87 {n : ℕ} [NeZero n] (d : ZMod n) :
    ∑ ξ : ZMod n, ZMod.stdAddChar (d * ξ)
      = if d = 0 then (n : ℂ) else 0 := by
  by_cases hd : d = 0
  · rw [ite_eq_left hd, hd]
    simp [ZMod.card]
  · rw [ite_eq_right hd]
    have hψ : ZMod.stdAddChar.mulShift d ≠ 1 :=
      ZMod.isPrimitive_stdAddChar n hd
    have h := AddChar.sum_eq_zero_of_ne_one hψ
    rw [← h]
    apply Finset.sum_congr rfl
    intro ξ _
    rw [AddChar.mulShift_apply]

/-- Two-axis character orthogonality:
`∑_ξ char2 d ξ = p^a q^b` if `d = 0`, else `0`. -/
theorem sum_char2_87 {m n : ℕ} [NeZero m] [NeZero n]
    (d : ZMod m × ZMod n) :
    ∑ ξ : ZMod m × ZMod n, Paqbr83C3.char2 d ξ
      = if d = 0 then (m * n : ℂ) else 0 := by
  rw [Fintype.sum_prod_type]
  have hterm : ∀ ξ1 : ZMod m, ∀ ξ2 : ZMod n,
      Paqbr83C3.char2 d (ξ1, ξ2)
        = ZMod.stdAddChar (d.1 * ξ1)
          * ZMod.stdAddChar (d.2 * ξ2) := by
    intro ξ1 ξ2
    rfl
  rw [Finset.sum_congr rfl (fun ξ1 _ =>
    Finset.sum_congr rfl (fun ξ2 _ => hterm ξ1 ξ2))]
  rw [← Finset.sum_mul_sum]
  rw [sum_stdAddChar_mul87, sum_stdAddChar_mul87]
  by_cases h1 : d.1 = 0
  · by_cases h2 : d.2 = 0
    · have hd : d = 0 := Prod.ext h1 h2
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hd]
    · have hd : d ≠ 0 := fun h => h2 (by rw [h]; rfl)
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right hd, mul_zero]
  · have hd : d ≠ 0 := fun h => h1 (by rw [h]; rfl)
    rw [ite_eq_right h1, ite_eq_right hd, zero_mul]

/-- Fourier inversion for a finset, indicator form:
`∑_ξ fourier2 B ξ * char2 (-x) ξ = |G| * 1_B(x)`. -/
theorem sum_fourier2_mul_char2_neg87 {p q a b : ℕ}
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    (B : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (x : ZMod (p ^ a) × ZMod (q ^ b)) :
    ∑ ξ : ZMod (p ^ a) × ZMod (q ^ b),
        Paqbr83C3.fourier2 B ξ * Paqbr83C3.char2 (-x) ξ
      = (p ^ a * q ^ b : ℂ) * (if x ∈ B then 1 else 0) := by
  classical
  unfold Paqbr83C3.fourier2
  rw [Finset.sum_congr rfl (fun ξ _ => Finset.sum_mul _ _ _),
    Finset.sum_comm]
  -- inner: `∑ ξ, char2 y ξ * char2 (-x) ξ = ∑ ξ, char2 (y - x) ξ`
  have hinner : ∀ y : ZMod (p ^ a) × ZMod (q ^ b),
      ∑ ξ : ZMod (p ^ a) × ZMod (q ^ b),
          Paqbr83C3.char2 y ξ * Paqbr83C3.char2 (-x) ξ
        = if y = x then (p ^ a * q ^ b : ℂ) else 0 := by
    intro y
    have hterm : ∀ ξ : ZMod (p ^ a) × ZMod (q ^ b),
        Paqbr83C3.char2 y ξ * Paqbr83C3.char2 (-x) ξ
          = Paqbr83C3.char2 (y - x) ξ := by
      intro ξ
      have h := Paqbr86C1.char2_add_left86C1 y (-x) ξ
      rw [show y + (-x) = y - x from by abel] at h
      exact h.symm
    rw [Finset.sum_congr rfl (fun ξ _ => hterm ξ),
      sum_char2_87]
    by_cases hyx : y = x
    · rw [ite_eq_left hyx, ite_eq_left (by rw [hyx, sub_self])]
      push_cast
      ring
    · rw [ite_eq_right hyx,
        ite_eq_right (fun h => hyx (eq_of_sub_eq_zero h))]
  rw [Finset.sum_congr rfl (fun y _ => hinner y)]
  by_cases hx : x ∈ B
  · rw [ite_eq_left hx, mul_one,
      Finset.sum_eq_single x
        (fun y _ hyx => ite_eq_right hyx)
        (fun h => absurd hx h), ite_eq_left rfl]
  · rw [ite_eq_right hx, mul_zero]
    apply Finset.sum_eq_zero
    intro y hy
    rw [ite_eq_right (fun hyx : y = x => hx (by rwa [hyx] at hy))]


/-- **Converse at full `q`-level (Song–Wang §1.2 argument):** if
`B[p^s q^b] = 0` for every `s ≤ a` — i.e. `B[N/p^j] = 0` for every
`0 ≤ j ≤ a` — then `B` is a union of `q`-cycles.  Frequencies
whose `q`-component has level `< b` are invariant under the
order-`q` shift; frequencies of full `q`-level `b` are unit
scalings of `freq87 s b` and vanish by hypothesis; Fourier
inversion then gives shift-invariance of `1_B`. -/
theorem qCycleUnion87_of_mask87_eq_zero87 {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hzero : ∀ s : ℕ, s ≤ a → mask87 B s b = 0) :
    qCycleUnion87 B := by
  classical
  intro x
  set τ : ZMod (p ^ a) × ZMod (q ^ b) :=
    (0, ((q ^ (b - 1) : ℕ) : ZMod (q ^ b))) with hτ
  -- Termwise equality of the two inversion sums.
  have hterm : ∀ ξ : ZMod (p ^ a) × ZMod (q ^ b),
      Paqbr83C3.fourier2 B ξ * Paqbr83C3.char2 (-(x + τ)) ξ
        = Paqbr83C3.fourier2 B ξ * Paqbr83C3.char2 (-x) ξ := by
    intro ξ
    -- Level data for both components.
    obtain ⟨s, u, hs0, hsa, hu, hueq⟩ :
        ∃ s u : ℕ, s ≤ a ∧ s ≤ a ∧ Nat.Coprime u p ∧
          ξ.1 = ((p ^ (a - s) * u : ℕ) : ZMod (p ^ a)) := by
      by_cases h1 : ξ.1 = 0
      · refine ⟨0, 1, Nat.zero_le a, Nat.zero_le a,
          Nat.coprime_one_left p, ?_⟩
        rw [h1]
        simp
      · obtain ⟨s, u, -, hsa, hu, hueq⟩ :=
          Paqbr86C1.exists_level_repr86C1 hp h1
        exact ⟨s, u, hsa, hsa, hu, hueq⟩
    obtain ⟨t, v, htb, hv, hveq⟩ :
        ∃ t v : ℕ, t ≤ b ∧ Nat.Coprime v q ∧
          ξ.2 = ((q ^ (b - t) * v : ℕ) : ZMod (q ^ b)) := by
      by_cases h2 : ξ.2 = 0
      · refine ⟨0, 1, Nat.zero_le b, Nat.coprime_one_left q, ?_⟩
        rw [h2]
        simp
      · obtain ⟨t, v, -, htb, hv, hveq⟩ :=
          Paqbr86C1.exists_level_repr86C1 hq h2
        exact ⟨t, v, htb, hv, hveq⟩
    by_cases htb' : t = b
    · -- Full `q`-level: Fourier value vanishes by hypothesis.
      have hξeq : ξ = (((p ^ (a - s) * u : ℕ) : ZMod (p ^ a)),
          ((q ^ (b - b) * v : ℕ) : ZMod (q ^ b))) := by
        apply Prod.ext
        · exact hueq
        · rw [hveq, htb']
      have hfourier : Paqbr83C3.fourier2 B ξ = 0 := by
        rw [hξeq]
        exact (mask87_eq_zero_iff_unit87 hp hq hpq ha hb B s b
          u v hu hv).mp (hzero s hsa)
      rw [hfourier, zero_mul, zero_mul]
    · -- Level `t < b`: shift character factor is `1`.
      have htlt : t < b := lt_of_le_of_ne htb htb'
      have hfactor : Paqbr83C3.char2 (-τ) ξ = 1 := by
        unfold Paqbr83C3.char2
        have h1 : (-τ).1 * ξ.1 = 0 := by simp [hτ]
        have h2 : (-τ).2 * ξ.2 = 0 := by
          have hτ2 : (-τ).2
              = -(((q ^ (b - 1) : ℕ)) : ZMod (q ^ b)) := rfl
          rw [hτ2, hveq]
          have hprod : -(((q ^ (b - 1) : ℕ)) : ZMod (q ^ b))
                * ((q ^ (b - t) * v : ℕ) : ZMod (q ^ b))
              = -(((q ^ (b - 1) * (q ^ (b - t) * v) : ℕ)) :
                  ZMod (q ^ b)) := by
            push_cast
            ring
          rw [hprod]
          have hdvd : q ^ b ∣ q ^ (b - 1) * (q ^ (b - t) * v) := by
            have heq : q ^ (b - 1) * (q ^ (b - t) * v)
                = q ^ ((b - 1) + (b - t)) * v := by
              rw [← mul_assoc, ← pow_add]
            rw [heq]
            exact dvd_mul_of_dvd_left
              (pow_dvd_pow q (by omega)) v
          have hcast : (((q ^ (b - 1) * (q ^ (b - t) * v) : ℕ)) :
              ZMod (q ^ b)) = 0 :=
            (CharP.cast_eq_zero_iff (ZMod (q ^ b)) (q ^ b) _).mpr hdvd
          rw [hcast, neg_zero]
        rw [h1, h2]
        simp
      have hsplit : Paqbr83C3.char2 (-(x + τ)) ξ
          = Paqbr83C3.char2 (-x) ξ := by
        have h := Paqbr86C1.char2_add_left86C1 (-x) (-τ) ξ
        rw [show (-x) + (-τ) = -(x + τ) from by abel] at h
        rw [h, hfactor, mul_one]
      rw [hsplit]
  have hsum : (∑ ξ : ZMod (p ^ a) × ZMod (q ^ b),
        Paqbr83C3.fourier2 B ξ * Paqbr83C3.char2 (-(x + τ)) ξ)
      = ∑ ξ : ZMod (p ^ a) × ZMod (q ^ b),
        Paqbr83C3.fourier2 B ξ * Paqbr83C3.char2 (-x) ξ :=
    Finset.sum_congr rfl (fun ξ _ => hterm ξ)
  rw [sum_fourier2_mul_char2_neg87 B (x + τ),
    sum_fourier2_mul_char2_neg87 B x] at hsum
  have hN : ((p : ℂ) ^ a * (q : ℂ) ^ b) ≠ 0 :=
    mul_ne_zero (pow_ne_zero a (by exact_mod_cast hp.pos.ne'))
      (pow_ne_zero b (by exact_mod_cast hq.pos.ne'))
  have hind : (if x + τ ∈ B then (1 : ℂ) else 0)
      = (if x ∈ B then (1 : ℂ) else 0) :=
    mul_left_cancel₀ hN hsum
  constructor
  · intro hx
    by_contra hnot
    rw [ite_eq_right hnot, ite_eq_left hx] at hind
    exact one_ne_zero hind.symm
  · intro hxτ
    by_contra hnot
    rw [ite_eq_left hxτ, ite_eq_right hnot] at hind
    exact one_ne_zero hind

/-! ## Song–Wang's `m`: existence, maximality, `m < a` -/

/-- **Existence of Song–Wang's `m` (§1.2):** if `B` is not
exclusively a union of `q`-cycles (Malikiosis Theorem 10.9(ii),
explicit hypothesis here) and `B[q^b] = 0` (Theorem 10.9(i),
explicit hypothesis), then
`m = max{j ∈ {0,…,a} : B[N/p^j] ≠ 0}` exists, satisfies
`B[N/p^m] ≠ 0`, maximality above `m`, and `m < a`.
In mask notation `B[N/p^j] = mask87 B (a-j) b`. -/
theorem exists_m87 {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hBq : ¬ qCycleUnion87 B)
    (hBqb : mask87 B 0 b = 0) :
    ∃ m : ℕ, m < a ∧ mask87 B (a - m) b ≠ 0 ∧
      ∀ j : ℕ, m < j → j ≤ a → mask87 B (a - j) b = 0 := by
  classical
  set S : Finset ℕ := (Finset.range (a + 1)).filter
    (fun j => mask87 B (a - j) b ≠ 0) with hS
  have hSne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hBq
    apply qCycleUnion87_of_mask87_eq_zero87 hp hq hpq ha hb
    intro s hsa
    by_contra hne
    have hmem : a - s ∈ S := by
      rw [hS, Finset.mem_filter]
      refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
      rwa [Nat.sub_sub_self hsa]
    rw [hempty] at hmem
    simp at hmem
  refine ⟨S.max' hSne, ?_, ?_, ?_⟩
  · have hmem : S.max' hSne ∈ Finset.range (a + 1) ∧
        mask87 B (a - S.max' hSne) b ≠ 0 :=
      Finset.mem_filter.mp (Finset.max'_mem S hSne)
    have hle : S.max' hSne ≤ a :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem.1)
    rcases eq_or_lt_of_le hle with heq | hlt
    · exfalso
      apply hmem.2
      have hsub : a - S.max' hSne = 0 := by omega
      rw [hsub]
      exact hBqb
    · exact hlt
  · have hmem : S.max' hSne ∈ Finset.range (a + 1) ∧
        mask87 B (a - S.max' hSne) b ≠ 0 :=
      Finset.mem_filter.mp (Finset.max'_mem S hSne)
    exact hmem.2
  · intro j hmj hja
    by_contra hne
    have hmem : j ∈ S := by
      rw [hS, Finset.mem_filter]
      exact ⟨Finset.mem_range.mpr (by omega), hne⟩
    have hle := Finset.le_max' S j hmem
    omega


/-! ## Malikiosis Lemma 10.3 / Proposition 10.4: exact residual
and Song–Wang (1.3)–(1.4) consumption -/

/-- **Residual (explicit hypothesis, NOT a theorem):** Malikiosis
Lemma 10.3 (10.4) and Proposition 10.4 applied to the pair
`(B, A)` at a divisibility-minimal modulus, in literal mask
notation.  Here `m = m_p(B)` (Malikiosis Def. 10.1: maximal
`x ≤ a` with `B(ζ_{N/p^x}) ≠ 0`; Song–Wang's `m`) and
`mqB = m_q(B)`.  Conclusions transcribed:
Lemma 10.3 (10.4) with `(A,B) ↦ (B,A)`:
`x ≤ m → (B[N/p^x] = 0 ↔ A[p^{x+1}] = 0)`;
Proposition 10.4 with `(A,B) ↦ (B,A)`:
`B[q^b] = B[p^a] = 0`, `A[p^{m+1} q] = 0`,
`A[p q^{mqB+1}] = 0`.
The paper proof (Malikiosis §10, arXiv:2005.05800) uses
Theorem 5.2 (Lam–Leung), Lemma 9.2 (absorption/equidistribution),
Prop. 8.4, Cor. 8.3, Lemma 10.2 and Lemma 5.6 at
`N ∈ S'_{p,q}`, `B ∈ F(N)`; none of that chain is compiled yet,
so this is stated only as the exact remaining input. -/
def Malikiosis103_10487 {p q a b : ℕ} [NeZero (p ^ a)]
    [NeZero (q ^ b)] (A B : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (m mqB : ℕ) : Prop :=
  (∀ x : ℕ, x ≤ m →
    (mask87 B (a - x) b = 0 ↔ mask87 A (x + 1) 0 = 0)) ∧
  mask87 B 0 b = 0 ∧ mask87 B a 0 = 0 ∧
  mask87 A (m + 1) 1 = 0 ∧ mask87 A 1 (mqB + 1) = 0

/-- **Song–Wang (1.3) from the residual:** the mask comparison
`B[N/p^j] = 0 ↔ A[p^{j+1}] = 0` for `0 ≤ j ≤ m`, the mixed zero
`A[p^{m+1} q] = 0`, and `A[p^{m+1}] ≠ 0` (at `j = m`, using
`B[N/p^m] ≠ 0`).  Pure consumption of
`Malikiosis103_10487`; no new structural input. -/
theorem songWang13_of_residual87 {p q a b : ℕ}
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))} {m mqB : ℕ}
    (hres : Malikiosis103_10487 A B m mqB)
    (hm : mask87 B (a - m) b ≠ 0) :
    (∀ j : ℕ, j ≤ m →
      (mask87 B (a - j) b = 0 ↔ mask87 A (j + 1) 0 = 0)) ∧
    mask87 A (m + 1) 1 = 0 ∧ mask87 A (m + 1) 0 ≠ 0 := by
  refine ⟨hres.1, hres.2.2.2.1, ?_⟩
  intro h0
  exact hm ((hres.1 m le_rfl).mpr h0)

/-- **Song–Wang (1.4) package:** given `m < a`,
`B[N/p^m] ≠ 0`, the (1.3) comparison, `A[p^{m+1} q] = 0` and
`A[p] = 0` (Theorem 10.9(i)), with `K = m + 1` and `k` the number
of consecutive initial pure `p`-level zeros of `A`, one has
`1 ≤ k < K ≤ a`, `A[p^j] = 0` for `1 ≤ j ≤ k`,
`A[p^{k+1}] ≠ 0`, `B[N/p^j] = 0` for `0 ≤ j < k`,
`A[p^K] ≠ 0` and `A[p^K q] = 0`.  Exactly the `k`/`K` hypotheses
consumed by Song–Wang §§4–5. -/
theorem songWang14_87 {p q a b : ℕ}
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))} {m : ℕ}
    (hm_lt : m < a) (hm_ne : mask87 B (a - m) b ≠ 0)
    (hcomp : ∀ j : ℕ, j ≤ m →
      (mask87 B (a - j) b = 0 ↔ mask87 A (j + 1) 0 = 0))
    (hAq : mask87 A (m + 1) 1 = 0)
    (hAp : mask87 A 1 0 = 0) :
    ∃ k K : ℕ, K = m + 1 ∧ 1 ≤ k ∧ k < K ∧ K ≤ a ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → mask87 A j 0 = 0) ∧
      mask87 A (k + 1) 0 ≠ 0 ∧
      (∀ j : ℕ, j < k → mask87 B (a - j) b = 0) ∧
      mask87 A K 0 ≠ 0 ∧ mask87 A K 1 = 0 := by
  classical
  have hAm1 : mask87 A (m + 1) 0 ≠ 0 := by
    intro h0
    exact hm_ne ((hcomp m le_rfl).mpr h0)
  have hm1 : 1 ≤ m := by
    by_contra h
    interval_cases m
    exact hAm1 hAp
  -- `k` = max initial run of pure `p`-zeros, capped at `m`.
  set T : Finset ℕ := (Finset.range (m + 1)).filter
    (fun k => ∀ j : ℕ, 1 ≤ j → j ≤ k → mask87 A j 0 = 0) with hT
  have h1T : 1 ∈ T := by
    rw [hT, Finset.mem_filter]
    refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
    intro j hj1 hjk
    interval_cases j
    exact hAp
  have hTne : T.Nonempty := ⟨1, h1T⟩
  refine ⟨T.max' hTne, m + 1, rfl, ?_, ?_, by omega, ?_, ?_, ?_,
    hAm1, hAq⟩
  · exact Finset.le_max' T 1 h1T
  · have hmem : T.max' hTne ∈ Finset.range (m + 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ T.max' hTne → mask87 A j 0 = 0) :=
      Finset.mem_filter.mp (Finset.max'_mem T hTne)
    have := Finset.mem_range.mp hmem.1
    omega
  · have hmem : T.max' hTne ∈ Finset.range (m + 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ T.max' hTne → mask87 A j 0 = 0) :=
      Finset.mem_filter.mp (Finset.max'_mem T hTne)
    exact hmem.2
  · -- `A[p^{k+1}] ≠ 0` by maximality of the run (or `k = m`).
    have hmem : T.max' hTne ∈ Finset.range (m + 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ T.max' hTne → mask87 A j 0 = 0) :=
      Finset.mem_filter.mp (Finset.max'_mem T hTne)
    have hk_le : T.max' hTne ≤ m :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem.1)
    intro h0
    rcases eq_or_lt_of_le hk_le with heq | hlt
    · rw [heq] at h0
      exact hAm1 h0
    · have hmem' : T.max' hTne + 1 ∈ T := by
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), ?_⟩
        intro j hj1 hjk
        rcases eq_or_lt_of_le hjk with rfl | hjlt
        · exact h0
        · exact hmem.2 j hj1 (by omega)
      have hle := Finset.le_max' T _ hmem'
      omega
  · intro j hjk
    have hmem : T.max' hTne ∈ Finset.range (m + 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ T.max' hTne → mask87 A j 0 = 0) :=
      Finset.mem_filter.mp (Finset.max'_mem T hTne)
    have hk_le : T.max' hTne ≤ m :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem.1)
    exact (hcomp j (by omega)).mpr
      (hmem.2 (j + 1) (by omega) (by omega))

/-- **Combined §1.2 consumption:** from Theorem 10.9(i)/(ii)
inputs (`B` not exclusively `q`-cycles, `B[q^b] = 0`, `A[p] = 0`,
all explicit) and the Malikiosis Lemma 10.3 / Prop. 10.4 residual
for the resulting `m`, Song–Wang's full (1.3)+(1.4) data
`m, k, K` exist with all stated properties.  This is the exact
interface §§2–5 consume; it does not prove the residual. -/
theorem exists_m_k_K87 {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hBq : ¬ qCycleUnion87 B)
    (hBqb : mask87 B 0 b = 0)
    (hAp : mask87 A 1 0 = 0)
    (hres : ∀ m : ℕ, m < a → mask87 B (a - m) b ≠ 0 →
      (∀ j : ℕ, m < j → j ≤ a → mask87 B (a - j) b = 0) →
      ∃ mqB : ℕ, Malikiosis103_10487 A B m mqB) :
    ∃ m k K : ℕ, m < a ∧ K = m + 1 ∧ 1 ≤ k ∧ k < K ∧ K ≤ a ∧
      mask87 B (a - m) b ≠ 0 ∧
      (∀ j : ℕ, j ≤ m →
        (mask87 B (a - j) b = 0 ↔ mask87 A (j + 1) 0 = 0)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → mask87 A j 0 = 0) ∧
      mask87 A (k + 1) 0 ≠ 0 ∧
      (∀ j : ℕ, j < k → mask87 B (a - j) b = 0) ∧
      mask87 A K 0 ≠ 0 ∧ mask87 A K 1 = 0 := by
  obtain ⟨m, hm_lt, hm_ne, hm_max⟩ :=
    exists_m87 hp hq hpq ha hb hBq hBqb
  obtain ⟨mqB, hres'⟩ := hres m hm_lt hm_ne hm_max
  obtain ⟨hcomp, hAq, -⟩ := songWang13_of_residual87 hres' hm_ne
  obtain ⟨k, K, hK, hk1, hkK, hKa, hkzero, hk1ne, hBzero,
    hAK, hAKq⟩ := songWang14_87 hm_lt hm_ne hcomp hAq hAp
  exact ⟨m, k, K, hm_lt, hK, hk1, hkK, hKa, hm_ne, hcomp,
    hkzero, hk1ne, hBzero, hAK, hAKq⟩

/-! ## Regression (`p = 2` included, genuine calls) -/

/-- Regression at `p = 2, q = 3, a = 2, b = 1`:
(1) the diagonal `B = {(0,0), (1,1), (2,2)}` is not a union of
`q`-cycles but `B[q] = mask87 B 0 1 = 0`, so `exists_m87`
genuinely produces Song–Wang's `m < 2` with maximality;
(2) the `q`-cycle `C = {(0,0), (0,1), (0,2)}` has
`mask87 C s 1 = 0` for all `s` and the inversion converse
recovers `qCycleUnion87 C` from those zeros;
(3) a singleton is not a `q`-cycle union and its mask never
vanishes. -/
theorem regression87A2 :
    (∃ m : ℕ, m < 2 ∧
      mask87 ({(0, 0), (1, 1), (2, 2)} :
        Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))) (2 - m) 1 ≠ 0 ∧
      ∀ j : ℕ, m < j → j ≤ 2 →
        mask87 ({(0, 0), (1, 1), (2, 2)} :
          Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))) (2 - j) 1 = 0) ∧
    (∀ s : ℕ, mask87 ({(0, 0), (0, 1), (0, 2)} :
        Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))) s 1 = 0) ∧
    qCycleUnion87 ({(0, 0), (0, 1), (0, 2)} :
      Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))) ∧
    ¬ qCycleUnion87 ({(0, 0)} :
      Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))) ∧
    mask87 ({(0, 0)} : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1)))
      0 1 ≠ 0 := by
  have hBdiag_not : ¬ qCycleUnion87
      ({(0, 0), (1, 1), (2, 2)} :
        Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))) := by
    intro h
    have hmem := (h (0, 0)).mp (by decide)
    revert hmem
    decide
  have hBdiag_mask : mask87
      ({(0, 0), (1, 1), (2, 2)} :
        Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))) 0 1 = 0 := by
    set ζ : ℂ := ZMod.stdAddChar (1 : ZMod (3 ^ 1)) with hζdef
    have hζprim : IsPrimitiveRoot ζ (3 ^ 1) :=
      Paqbr84C1.isPrimitiveRoot_stdAddChar_one
    have hζ3 : ζ ^ 3 = 1 := by
      have h := hζprim.pow_eq_one
      simpa using h
    have hζne : ζ ≠ 1 := by
      intro h1
      have hdvd : 3 ^ 1 ∣ 1 :=
        (hζprim.pow_eq_one_iff_dvd 1).mp (by simpa using h1)
      norm_num at hdvd
    have hsum : 1 + ζ + ζ ^ 2 = 0 := by
      have hfact : (ζ - 1) * (1 + ζ + ζ ^ 2) = 0 := by
        have h : (ζ - 1) * (1 + ζ + ζ ^ 2) = ζ ^ 3 - 1 := by
          ring
        rw [h, hζ3, sub_self]
      rcases mul_eq_zero.mp hfact with h | h
      · exfalso
        exact hζne (sub_eq_zero.mp h)
      · exact h
    have hexpand : mask87
        ({(0, 0), (1, 1), (2, 2)} :
          Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))) 0 1
        = 1 + ζ + ζ ^ 2 := by
      unfold mask87 freq87 Paqbr83C3.fourier2 Paqbr83C3.char2
      rw [Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      have e4 : (4 : ZMod (2 ^ 2)) = 0 := by decide
      have e8 : (8 : ZMod (2 ^ 2)) = 0 := by decide
      have e2 : (2 : ZMod (3 ^ 1)) = ((2 : ℕ) : ZMod (3 ^ 1)) := by
        decide
      norm_num [hζdef]
      rw [e4, e8, e2, Paqbr84C1.stdAddChar_natCast]
      simp
      ring
    rw [hexpand, hsum]
  have hC_cycle : qCycleUnion87
      ({(0, 0), (0, 1), (0, 2)} :
        Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))) := by
    intro x
    obtain ⟨x1, x2⟩ := x
    fin_cases x1 <;> fin_cases x2 <;> decide
  refine ⟨exists_m87 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hBdiag_not hBdiag_mask,
    fun s => mask87_eq_zero_of_qCycleUnion87 (by norm_num)
      (by norm_num) hC_cycle s,
    qCycleUnion87_of_mask87_eq_zero87 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (fun s _ => mask87_eq_zero_of_qCycleUnion87 (by norm_num)
        (by norm_num) hC_cycle s),
    ?_, mask87_singleton_ne_zero87 (0, 0) 0 1⟩
  intro h
  have hmem := (h (0, 0)).mp (by decide)
  revert hmem
  decide

#print axioms mask87_eq_zero_iff_unit87
#print axioms exists_mask87_eq_zero_of_diff87
#print axioms mask87_eq_zero_of_qCycleUnion87
#print axioms qCycleUnion87_of_mask87_eq_zero87
#print axioms exists_m87
#print axioms songWang13_of_residual87
#print axioms songWang14_87
#print axioms exists_m_k_K87
#print axioms regression87A2

end Paqbr87A2
