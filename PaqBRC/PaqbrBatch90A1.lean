module

public import Mathlib
public import PaqBRC.PaqbrBatch89A1
public import PaqBRC.PaqbrBatch89A2
public import PaqBRC.PaqbrBatch89A3
public import PaqBRC.PaqbrBatch84C3
public import PaqBRC.PaqbrBatch84C2

@[expose] public section

/-!
# Batch90 A1: mate nontiling (Malikiosis Corollary 10.7 via
# Lemma 10.5 / (wT1))

Dispatch: batch90 line A1, residual `hMate89` of 89E1.
Source: Malikiosis, *On the structure of spectral and tiling
subsets of cyclic groups*, Forum Math. Sigma 10:e23 (2022),
arXiv:2005.05800, §10: Definition 10.1 (`S^N_B(p)`),
Lemma 10.5, Definition 10.6 ((wT1)), Corollary 10.7.
Coordinates as in 87A2: `mask87 X s t = X[p^s q^t]` in
`ZMod (p^a) × ZMod (q^b)`, distinct primes `p q` (either may
be `2`), `a b ≥ 1`.

## What is proved here

* **(10.1) thin pure zeros of the mate**
  (`mask87_B_one_zero90`, `mask87_B_zero_one90`): if
  `mask87 A a b = 0` and `A` is not exclusively a union of
  `p`-cycles nor of `q`-cycles (89A2 Proposition 8.4 at a
  minimal modulus), then `A` contains a pure order-`p`
  difference and a pure order-`q` difference (Lam–Leung
  table 88A1: the `β`-part, resp. `α`-part, cannot vanish
  in every fiber, else `A` would be exclusively
  `q`-cycles, resp. `p`-cycles), hence for a spectrum `B`,
  `mask87 B 1 0 = 0` and `mask87 B 0 1 = 0`
  (Malikiosis (10.1): `B(ζ_p) = B(ζ_q) = 0`).
* **Lemma 10.5, `p`-axis** (`lemma10_5_dvd90`): with
  `S = Paqbr84C3.selQ B` (Malikiosis `S^N_B(p)`) and
  `U = Up90 B = {x ∈ [1,a] : B[p^x] ≠ 0 = B[p^x q]}`
  (his `U^N_B(p)`), under the literal `m_p(A)` data
  (see residual below), absorption-freeness of `B` at
  `p`-levels, and (10.1),
  `p ^ (S.card + U.card) ∣ B.card`, i.e.
  `|S^N_B(p)| + |U^N_B(p)| ≤ v_p(|B|)`.  Proof is his
  class-chain argument: start at the first level
  `x₀ ∉ S` with a non-absorbed `q`-contained class
  mod `p^(x₀-1)` (absorption-free + (10.6) via 89A1
  `qContained89_of_not_absorbed` and the Lemma 10.3
  comparison 89A1), then descend the class tree to
  level `a`, dropping `v_p` of the class cardinality by
  one at every level in `S` (equidistribution, 89A1) and
  at every level in `U` (Lam–Leung table at `(y,1)` plus
  `q`-containment forces equidistribution of the class),
  and not increasing it at other levels (choose a child
  of minimal `v_p`).
* **`U` nonempty** (`exists_mem_Up90`): `m_p(A) + 1 ∈ U`,
  by the Lemma 10.3 comparison (89A1, reverse direction
  fed with (10.1) `mask87 B 0 1 = 0`) and Proposition
  10.4's mixed zero (89A2 exact layer).
* **(wT1) failure / Corollary 10.7, `p`-axis**
  (`not_tilesWith_mate90`): if moreover
  `mask87 A 0 b = 0` (so the `m_p(A)` data exists from
  `¬ qCycleUnion87 A`), then `B` does not tile: a tiling
  `B` satisfies (T1) `B.card = p^|S| q^|S_B(q)|`
  (84C3 `tileCM_T1_exact84C3`), so `v_p(|B|) = |S|`,
  contradicting Lemma 10.5 with `U` nonempty.  This is
  exactly Malikiosis's proof: (T1) ⇒ (wT1) at `p`,
  Lemma 10.5 ⇒ ¬(wT1) for a spectrum of an `Fmax` set.
* **`hMate90_of_maskA_zero_b90`**: the 89E1 `hMate89`
  statement verbatim, with the single extra hypothesis
  `mask87 A 0 b = 0` in the antecedent (see residual).

## Residual (exact, NOT assumed away)

The single missing input for the literal `hMate89` is
`mask87 A 0 b = 0`, i.e. `A[q^b] = 0`, the pure part of
Malikiosis Proposition 10.4 (`A(ζ_{q^n}) = A(ζ_{p^m}) = 0`
at a minimal modulus).  It is used only to produce the
`m_p(A)` data `∃ m < a, mask87 A (a-m) b ≠ 0 ∧
∀ j, m < j → j ≤ a → mask87 A (a-j) b = 0` (the `j = a`
clause is `mask87 A 0 b = 0`): without it `m_p(A) = a`
is possible a priori, the exact-layer mixed zero
`mask87 B (m_p(A)+1) 1 = 0` (Proposition 10.4) has no
meaning at level `a+1`, and `U^N_B(p)` is not shown
nonempty.  Symmetrically the `q`-axis argument would
need `mask87 A a 0 = 0`.  Proposition 10.4's pure part
is batch90 line A2's territory (`hPure89`); once it
supplies `mask87 A 0 b = 0` at the maximal
counterexample, `hMate90_of_maskA_zero_b90` is the
literal `hMate89`.  No non-tiling mate is assumed and
no supply `Prop` packages the goal: the extra input is
a literal mask equation in the theorem statement.
PAQBR is not claimed unconditional here.
-/

namespace Paqbr90A1

open Finset

variable {p q a b : ℕ} [NeZero (p ^ a)] [NeZero (q ^ b)]

/-- Malikiosis `U^N_B(p)` (Lemma 10.5): levels
`x ∈ [1, a]` with `B(ζ_{p^x}) ≠ 0 = B(ζ_{p^x q})`,
in mask coordinates. -/
noncomputable def Up90 (B : Finset (ZMod (p ^ a) × ZMod (q ^ b))) :
    Finset ℕ :=
  letI := Classical.decPred
    (fun x => Paqbr87A2.mask87 B x 0 ≠ 0
      ∧ Paqbr87A2.mask87 B x 1 = 0)
  (Finset.Icc 1 a).filter
    (fun x => Paqbr87A2.mask87 B x 0 ≠ 0
      ∧ Paqbr87A2.mask87 B x 1 = 0)

theorem mem_Up90 {B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    {x : ℕ} :
    x ∈ Up90 B ↔ 1 ≤ x ∧ x ≤ a
      ∧ Paqbr87A2.mask87 B x 0 ≠ 0
      ∧ Paqbr87A2.mask87 B x 1 = 0 := by
  classical
  simp only [Up90, Finset.mem_filter, Finset.mem_Icc]
  tauto

/-! ## (10.1): pure differences in a non-exclusive shore -/

/-- Point equality from coordinate values. -/
theorem eq_of_val_eq90 {x y : ZMod (p ^ a) × ZMod (q ^ b)}
    (h1 : x.1.val = y.1.val) (h2 : x.2.val = y.2.val) :
    x = y := by
  apply Prod.ext
  · exact ZMod.val_injective _ h1
  · exact ZMod.val_injective _ h2

/-- **Pure order-`p` difference** (Malikiosis §10, the
`(8.1)` content behind (10.1)): if `mask87 A a b = 0`
and `A` is not exclusively a union of `q`-cycles, then
`A` contains two points differing by `(p^(a-1), 0)`.
Otherwise the Lam–Leung `β`-part vanishes in every top
fiber, every fiber count is independent of the
`q`-child, and `A` is a union of `q`-cycles. -/
theorem exists_pureP_diff90 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {A : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hAB : Paqbr87A2.mask87 A a b = 0)
    (hqnot : ¬ Paqbr87A2.qCycleUnion87 A) :
    ∃ y ∈ A, ∃ z ∈ A,
      z - y = (((p ^ (a - 1) : ℕ) : ZMod (p ^ a)), 0) := by
  classical
  by_contra hcon
  push Not at hcon
  apply hqnot
  -- Forward invariance under the order-`q` shift.
  have hfwd : ∀ w ∈ A,
      w + (0, ((q ^ (b - 1) : ℕ) : ZMod (q ^ b))) ∈ A := by
    intro w hw
    set g := w.1.val % p ^ (a - 1) with hgdef
    set h := w.2.val % q ^ (b - 1) with hhdef
    set j := w.1.val / p ^ (a - 1) with hjdef
    set k := w.2.val / q ^ (b - 1) with hkdef
    have hg : g < p ^ (a - 1) :=
      Nat.mod_lt _ (pow_pos hp.pos _)
    have hh : h < q ^ (b - 1) :=
      Nat.mod_lt _ (pow_pos hq.pos _)
    have hj : j < p := by
      rw [hjdef, Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)]
      have h1 : w.1.val < p ^ a := ZMod.val_lt _
      have h2 : p ^ a = p * p ^ (a - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel ha]
      omega
    have hk : k < q := by
      rw [hkdef, Nat.div_lt_iff_lt_mul (pow_pos hq.pos _)]
      have h1 : w.2.val < q ^ b := ZMod.val_lt _
      have h2 : q ^ b = q * q ^ (b - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hb]
      omega
    have hw1 : w.1.val = g + j * p ^ (a - 1) := by
      rw [hgdef, hjdef, Nat.mul_comm]
      exact (Nat.mod_add_div _ _).symm
    have hw2 : w.2.val = h + k * q ^ (b - 1) := by
      rw [hhdef, hkdef, Nat.mul_comm]
      exact (Nat.mod_add_div _ _).symm
    obtain ⟨α, β, j0, -, -, htab⟩ :=
      Paqbr88A1.lamLeung_mask87_decomp88A1 hp hq hpq ha
        (le_refl a) hb (le_refl b) A hAB hg hh
    -- The `β`-part vanishes: a positive value gives a
    -- pure order-`p` difference in the fiber.
    have hβ : ∀ k' : ℕ, k' < q → β k' = 0 := by
      intro k' hk'
      by_contra hβk
      have hpos : ∀ j' : ℕ, j' < p →
          0 < (A.filter (fun x => x.1.val % p ^ a
              = g + j' * p ^ (a - 1)
            ∧ x.2.val % q ^ b
              = h + k' * q ^ (b - 1))).card := by
        intro j' hj'
        rw [htab j' k' hj' hk']
        omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp
        (hpos 0 hp.pos)
      obtain ⟨z, hz⟩ := Finset.card_pos.mp
        (hpos 1 hp.one_lt)
      rw [Finset.mem_filter] at hy hz
      obtain ⟨hyA, hy1, hy2⟩ := hy
      obtain ⟨hzA, hz1, hz2⟩ := hz
      have hy1v : y.1.val = g := by
        have hlt : y.1.val < p ^ a := ZMod.val_lt _
        have : y.1.val % p ^ a = y.1.val :=
          Nat.mod_eq_of_lt hlt
        rw [this] at hy1
        simpa using hy1
      have hz1v : z.1.val = g + p ^ (a - 1) := by
        have hlt : z.1.val < p ^ a := ZMod.val_lt _
        have : z.1.val % p ^ a = z.1.val :=
          Nat.mod_eq_of_lt hlt
        rw [this] at hz1
        simpa using hz1
      have hy2v : y.2.val = h + k' * q ^ (b - 1) := by
        have hlt : y.2.val < q ^ b := ZMod.val_lt _
        have : y.2.val % q ^ b = y.2.val :=
          Nat.mod_eq_of_lt hlt
        rw [this] at hy2
        exact hy2
      have hz2v : z.2.val = h + k' * q ^ (b - 1) := by
        have hlt : z.2.val < q ^ b := ZMod.val_lt _
        have : z.2.val % q ^ b = z.2.val :=
          Nat.mod_eq_of_lt hlt
        rw [this] at hz2
        exact hz2
      apply hcon y hyA z hzA
      apply Prod.ext
      · show z.1 - y.1 = _
        have hcast : z.1 = ((g + p ^ (a - 1) : ℕ) :
            ZMod (p ^ a)) := by
          rw [← hz1v, ZMod.natCast_zmod_val]
        have hcasty : y.1 = ((g : ℕ) : ZMod (p ^ a)) := by
          rw [← hy1v, ZMod.natCast_zmod_val]
        rw [hcast, hcasty, ← Nat.cast_sub (by omega :
          g ≤ g + p ^ (a - 1))]
        congr 1
        omega
      · show z.2 - y.2 = 0
        have : z.2 = y.2 :=
          ZMod.val_injective _ (by rw [hz2v, hy2v])
        rw [this, sub_self]
    -- Hence the shifted child in the same fiber is
    -- occupied, by the shifted point itself.
    have hwcount : 0 < (A.filter (fun x => x.1.val % p ^ a
          = g + j * p ^ (a - 1)
        ∧ x.2.val % q ^ b
          = h + k * q ^ (b - 1))).card := by
      apply Finset.card_pos.mpr
      refine ⟨w, Finset.mem_filter.mpr ⟨hw, ?_, ?_⟩⟩
      · rw [Nat.mod_eq_of_lt (ZMod.val_lt _), hw1]
      · rw [Nat.mod_eq_of_lt (ZMod.val_lt _), hw2]
    rw [htab j k hj hk, hβ k hk, add_zero] at hwcount
    set k' := (k + 1) % q with hk'def
    have hk' : k' < q := Nat.mod_lt _ hq.pos
    have hcount' : 0 < (A.filter (fun x => x.1.val % p ^ a
          = g + j * p ^ (a - 1)
        ∧ x.2.val % q ^ b
          = h + k' * q ^ (b - 1))).card := by
      rw [htab j k' hj hk', hβ k' hk', add_zero]
      exact hwcount
    obtain ⟨w', hw'⟩ := Finset.card_pos.mp hcount'
    rw [Finset.mem_filter] at hw'
    obtain ⟨hw'A, hw'1, hw'2⟩ := hw'
    have hw'1v : w'.1.val = g + j * p ^ (a - 1) := by
      have : w'.1.val % p ^ a = w'.1.val :=
        Nat.mod_eq_of_lt (ZMod.val_lt _)
      rw [this] at hw'1
      exact hw'1
    have hw'2v : w'.2.val = h + k' * q ^ (b - 1) := by
      have : w'.2.val % q ^ b = w'.2.val :=
        Nat.mod_eq_of_lt (ZMod.val_lt _)
      rw [this] at hw'2
      exact hw'2
    have heq : w' = w + (0, ((q ^ (b - 1) : ℕ) :
        ZMod (q ^ b))) := by
      apply eq_of_val_eq90
      · show w'.1.val = (w + (0, ((q ^ (b - 1) : ℕ) :
            ZMod (q ^ b)))).1.val
        simp only [Prod.fst_add, add_zero]
        rw [hw'1v, hw1]
      · show w'.2.val = (w + (0, ((q ^ (b - 1) : ℕ) :
            ZMod (q ^ b)))).2.val
        have hval : (w.2 + ((q ^ (b - 1) : ℕ) :
            ZMod (q ^ b))).val
            = (w.2.val + q ^ (b - 1)) % q ^ b := by
          have hcast : w.2 + ((q ^ (b - 1) : ℕ) :
              ZMod (q ^ b))
              = ((w.2.val + q ^ (b - 1) : ℕ) :
                ZMod (q ^ b)) := by
            rw [Nat.cast_add, ZMod.natCast_zmod_val]
          rw [hcast, ZMod.val_natCast]
        simp only [Prod.snd_add, zero_add]
        rw [hval, hw2, hw'2v]
        by_cases hk1 : k + 1 < q
        · have hk'eq : k' = k + 1 :=
            Nat.mod_eq_of_lt hk1
          rw [hk'eq]
          have hlt : h + k * q ^ (b - 1) + q ^ (b - 1)
              < q ^ b := by
            have hqb : q ^ b = q * q ^ (b - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel hb]
            nlinarith [hh, hk1, pow_pos hq.pos (b - 1)]
          rw [Nat.mod_eq_of_lt hlt]
          ring
        · have hkq : k + 1 = q := by omega
          have hk'eq : k' = 0 := by
            rw [hk'def, hkq, Nat.mod_self]
          rw [hk'eq]
          have hsum : h + k * q ^ (b - 1) + q ^ (b - 1)
              = h + q ^ b := by
            have hqb : q ^ b = q * q ^ (b - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel hb]
            have : k * q ^ (b - 1) + q ^ (b - 1)
                = q * q ^ (b - 1) := by
              rw [← hkq]; ring
            omega
          rw [hsum, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by
              have : q ^ (b - 1) ≤ q ^ b :=
                pow_le_pow_right₀ hq.pos (by omega)
              omega)]
          simp
    rw [← heq]
    exact hw'A
  -- Invariance is an `↔` by iterating the shift `q` times.
  intro x
  constructor
  · exact hfwd x
  · intro hx
    have hiter : ∀ n : ℕ, x + (0, ((q ^ (b - 1) : ℕ) :
          ZMod (q ^ b))) ∈ A →
        x + (n + 1) • (0, ((q ^ (b - 1) : ℕ) :
          ZMod (q ^ b))) ∈ A := by
      intro n
      induction n with
      | zero =>
        intro h
        simpa using h
      | succ n ih =>
        intro h
        have h1 := ih h
        have h2 := hfwd _ h1
        have hsucc : x + (n + 1 + 1) • (0, ((q ^ (b - 1) :
              ℕ) : ZMod (q ^ b)))
            = (x + (n + 1) • (0, ((q ^ (b - 1) : ℕ) :
              ZMod (q ^ b))))
              + (0, ((q ^ (b - 1) : ℕ) : ZMod (q ^ b))) := by
          rw [succ_nsmul]
          abel
        rw [hsucc]
        exact h2
    have hq1 := hiter (q - 1) hx
    have hshift : (q - 1 + 1) • (0, ((q ^ (b - 1) : ℕ) :
        ZMod (q ^ b))) = 0 := by
      rw [Nat.sub_add_cancel hq.pos]
      apply Prod.ext
      · simp
      · show q • ((q ^ (b - 1) : ℕ) : ZMod (q ^ b)) = 0
        rw [nsmul_eq_mul, ← Nat.cast_mul]
        have : q * q ^ (b - 1) = q ^ b := by
          rw [← pow_succ', Nat.sub_add_cancel hb]
        rw [this, ZMod.natCast_self]
    have hqpos := hq.pos
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 :=
      ⟨q - 1, by omega⟩
    have hzero : ((q' : ZMod ((q' + 1) ^ b)) + 1) ^ b
        = 0 := by
      have hcast : (q' : ZMod ((q' + 1) ^ b)) + 1
          = (((q' + 1 : ℕ)) : ZMod ((q' + 1) ^ b)) := by
        push_cast
        ring
      rw [hcast, ← Nat.cast_pow, ZMod.natCast_self]
    simpa [← Nat.cast_pow, ← Nat.cast_mul, ← pow_succ',
      Nat.sub_one_add_one (by omega : b ≠ 0), hzero,
      show ((0, 0) : ZMod (p ^ a) × ZMod ((q' + 1) ^ b)) = 0 from rfl]
      using hq1

/-- **Pure order-`q` difference** (mirror): if
`mask87 A a b = 0` and `A` is not exclusively a union of
`p`-cycles, then `A` contains two points differing by
`(0, q^(b-1))`. -/
theorem exists_pureQ_diff90 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {A : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hAB : Paqbr87A2.mask87 A a b = 0)
    (hpnot : ¬ Paqbr87A2.pCycleUnion87 A) :
    ∃ y ∈ A, ∃ z ∈ A,
      z - y = (0, ((q ^ (b - 1) : ℕ) : ZMod (q ^ b))) := by
  classical
  by_contra hcon
  push Not at hcon
  apply hpnot
  have hfwd : ∀ w ∈ A,
      w + (((p ^ (a - 1) : ℕ) : ZMod (p ^ a)), 0) ∈ A := by
    intro w hw
    set g := w.1.val % p ^ (a - 1) with hgdef
    set h := w.2.val % q ^ (b - 1) with hhdef
    set j := w.1.val / p ^ (a - 1) with hjdef
    set k := w.2.val / q ^ (b - 1) with hkdef
    have hg : g < p ^ (a - 1) :=
      Nat.mod_lt _ (pow_pos hp.pos _)
    have hh : h < q ^ (b - 1) :=
      Nat.mod_lt _ (pow_pos hq.pos _)
    have hj : j < p := by
      rw [hjdef, Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)]
      have h1 : w.1.val < p ^ a := ZMod.val_lt _
      have h2 : p ^ a = p * p ^ (a - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel ha]
      omega
    have hk : k < q := by
      rw [hkdef, Nat.div_lt_iff_lt_mul (pow_pos hq.pos _)]
      have h1 : w.2.val < q ^ b := ZMod.val_lt _
      have h2 : q ^ b = q * q ^ (b - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hb]
      omega
    have hw1 : w.1.val = g + j * p ^ (a - 1) := by
      rw [hgdef, hjdef, Nat.mul_comm]
      exact (Nat.mod_add_div _ _).symm
    have hw2 : w.2.val = h + k * q ^ (b - 1) := by
      rw [hhdef, hkdef, Nat.mul_comm]
      exact (Nat.mod_add_div _ _).symm
    obtain ⟨α, β, j0, -, -, htab⟩ :=
      Paqbr88A1.lamLeung_mask87_decomp88A1 hp hq hpq ha
        (le_refl a) hb (le_refl b) A hAB hg hh
    have hα : ∀ j' : ℕ, j' < p → α j' = 0 := by
      intro j' hj'
      by_contra hαj
      have hpos : ∀ k' : ℕ, k' < q →
          0 < (A.filter (fun x => x.1.val % p ^ a
              = g + j' * p ^ (a - 1)
            ∧ x.2.val % q ^ b
              = h + k' * q ^ (b - 1))).card := by
        intro k' hk'
        rw [htab j' k' hj' hk']
        omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp
        (hpos 0 hq.pos)
      obtain ⟨z, hz⟩ := Finset.card_pos.mp
        (hpos 1 hq.one_lt)
      rw [Finset.mem_filter] at hy hz
      obtain ⟨hyA, hy1, hy2⟩ := hy
      obtain ⟨hzA, hz1, hz2⟩ := hz
      have hy1v : y.1.val = g + j' * p ^ (a - 1) := by
        have : y.1.val % p ^ a = y.1.val :=
          Nat.mod_eq_of_lt (ZMod.val_lt _)
        rw [this] at hy1
        exact hy1
      have hz1v : z.1.val = g + j' * p ^ (a - 1) := by
        have : z.1.val % p ^ a = z.1.val :=
          Nat.mod_eq_of_lt (ZMod.val_lt _)
        rw [this] at hz1
        exact hz1
      have hy2v : y.2.val = h := by
        have : y.2.val % q ^ b = y.2.val :=
          Nat.mod_eq_of_lt (ZMod.val_lt _)
        rw [this] at hy2
        simpa using hy2
      have hz2v : z.2.val = h + q ^ (b - 1) := by
        have : z.2.val % q ^ b = z.2.val :=
          Nat.mod_eq_of_lt (ZMod.val_lt _)
        rw [this] at hz2
        simpa using hz2
      apply hcon y hyA z hzA
      apply Prod.ext
      · show z.1 - y.1 = 0
        have : z.1 = y.1 :=
          ZMod.val_injective _ (by rw [hz1v, hy1v])
        rw [this, sub_self]
      · show z.2 - y.2 = _
        have hcast : z.2 = ((h + q ^ (b - 1) : ℕ) :
            ZMod (q ^ b)) := by
          rw [← hz2v, ZMod.natCast_zmod_val]
        have hcasty : y.2 = ((h : ℕ) : ZMod (q ^ b)) := by
          rw [← hy2v, ZMod.natCast_zmod_val]
        rw [hcast, hcasty, ← Nat.cast_sub (by omega :
          h ≤ h + q ^ (b - 1))]
        congr 1
        omega
    have hwcount : 0 < (A.filter (fun x => x.1.val % p ^ a
          = g + j * p ^ (a - 1)
        ∧ x.2.val % q ^ b
          = h + k * q ^ (b - 1))).card := by
      apply Finset.card_pos.mpr
      refine ⟨w, Finset.mem_filter.mpr ⟨hw, ?_, ?_⟩⟩
      · rw [Nat.mod_eq_of_lt (ZMod.val_lt _), hw1]
      · rw [Nat.mod_eq_of_lt (ZMod.val_lt _), hw2]
    rw [htab j k hj hk, hα j hj, zero_add] at hwcount
    set j' := (j + 1) % p with hj'def
    have hj' : j' < p := Nat.mod_lt _ hp.pos
    have hcount' : 0 < (A.filter (fun x => x.1.val % p ^ a
          = g + j' * p ^ (a - 1)
        ∧ x.2.val % q ^ b
          = h + k * q ^ (b - 1))).card := by
      rw [htab j' k hj' hk, hα j' hj', zero_add]
      exact hwcount
    obtain ⟨w', hw'⟩ := Finset.card_pos.mp hcount'
    rw [Finset.mem_filter] at hw'
    obtain ⟨hw'A, hw'1, hw'2⟩ := hw'
    have hw'1v : w'.1.val = g + j' * p ^ (a - 1) := by
      have : w'.1.val % p ^ a = w'.1.val :=
        Nat.mod_eq_of_lt (ZMod.val_lt _)
      rw [this] at hw'1
      exact hw'1
    have hw'2v : w'.2.val = h + k * q ^ (b - 1) := by
      have : w'.2.val % q ^ b = w'.2.val :=
        Nat.mod_eq_of_lt (ZMod.val_lt _)
      rw [this] at hw'2
      exact hw'2
    have heq : w' = w + (((p ^ (a - 1) : ℕ) :
        ZMod (p ^ a)), 0) := by
      apply eq_of_val_eq90
      · show w'.1.val = (w + (((p ^ (a - 1) : ℕ) :
            ZMod (p ^ a)), 0)).1.val
        have hval : (w.1 + ((p ^ (a - 1) : ℕ) :
            ZMod (p ^ a))).val
            = (w.1.val + p ^ (a - 1)) % p ^ a := by
          have hcast : w.1 + ((p ^ (a - 1) : ℕ) :
              ZMod (p ^ a))
              = ((w.1.val + p ^ (a - 1) : ℕ) :
                ZMod (p ^ a)) := by
            rw [Nat.cast_add, ZMod.natCast_zmod_val]
          rw [hcast, ZMod.val_natCast]
        simp only [Prod.fst_add]
        rw [hval, hw1, hw'1v]
        by_cases hj1 : j + 1 < p
        · have hj'eq : j' = j + 1 :=
            Nat.mod_eq_of_lt hj1
          rw [hj'eq]
          have hlt : g + j * p ^ (a - 1) + p ^ (a - 1)
              < p ^ a := by
            have hpa : p ^ a = p * p ^ (a - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel ha]
            nlinarith [hg, hj1, pow_pos hp.pos (a - 1)]
          rw [Nat.mod_eq_of_lt hlt]
          ring
        · have hjp : j + 1 = p := by omega
          have hj'eq : j' = 0 := by
            rw [hj'def, hjp, Nat.mod_self]
          rw [hj'eq]
          have hsum : g + j * p ^ (a - 1) + p ^ (a - 1)
              = g + p ^ a := by
            have hpa : p ^ a = p * p ^ (a - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel ha]
            have : j * p ^ (a - 1) + p ^ (a - 1)
                = p * p ^ (a - 1) := by
              rw [← hjp]; ring
            omega
          rw [hsum, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by
              have : p ^ (a - 1) ≤ p ^ a :=
                pow_le_pow_right₀ hp.pos (by omega)
              omega)]
          simp
      · show w'.2.val = (w + (((p ^ (a - 1) : ℕ) :
            ZMod (p ^ a)), 0)).2.val
        simp only [Prod.snd_add, add_zero]
        rw [hw'2v, hw2]
    rw [← heq]
    exact hw'A
  intro x
  constructor
  · exact hfwd x
  · intro hx
    have hiter : ∀ n : ℕ, x + (((p ^ (a - 1) : ℕ) :
          ZMod (p ^ a)), 0) ∈ A →
        x + (n + 1) • (((p ^ (a - 1) : ℕ) :
          ZMod (p ^ a)), 0) ∈ A := by
      intro n
      induction n with
      | zero =>
        intro h
        simpa using h
      | succ n ih =>
        intro h
        have h1 := ih h
        have h2 := hfwd _ h1
        have hsucc : x + (n + 1 + 1) • (((p ^ (a - 1) :
              ℕ) : ZMod (p ^ a)), 0)
            = (x + (n + 1) • (((p ^ (a - 1) : ℕ) :
              ZMod (p ^ a)), 0))
              + (((p ^ (a - 1) : ℕ) : ZMod (p ^ a)), 0) := by
          rw [succ_nsmul]
          abel
        rw [hsucc]
        exact h2
    have hp1 := hiter (p - 1) hx
    have hshift : (p - 1 + 1) • (((p ^ (a - 1) : ℕ) :
        ZMod (p ^ a)), 0) = 0 := by
      rw [Nat.sub_add_cancel hp.pos]
      apply Prod.ext
      · show p • ((p ^ (a - 1) : ℕ) : ZMod (p ^ a)) = 0
        rw [nsmul_eq_mul, ← Nat.cast_mul]
        have : p * p ^ (a - 1) = p ^ a := by
          rw [← pow_succ', Nat.sub_add_cancel ha]
        rw [this, ZMod.natCast_self]
      · simp
    have hppos := hp.pos
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 :=
      ⟨p - 1, by omega⟩
    have hzero : ((p' : ZMod ((p' + 1) ^ a)) + 1) ^ a
        = 0 := by
      have hcast : (p' : ZMod ((p' + 1) ^ a)) + 1
          = (((p' + 1 : ℕ)) : ZMod ((p' + 1) ^ a)) := by
        push_cast
        ring
      rw [hcast, ← Nat.cast_pow, ZMod.natCast_self]
    simpa [← Nat.cast_pow, ← Nat.cast_mul, ← pow_succ',
      Nat.sub_one_add_one (by omega : a ≠ 0), hzero,
      show ((0, 0) : ZMod ((p' + 1) ^ a) × ZMod (q ^ b)) = 0 from rfl]
      using hp1

/-- **(10.1), `p`-thin zero of the mate**: `B[p] = 0`. -/
theorem mask87_B_one_zero90 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B)
    (hAB : Paqbr87A2.mask87 A a b = 0)
    (hqnot : ¬ Paqbr87A2.qCycleUnion87 A) :
    Paqbr87A2.mask87 B 1 0 = 0 := by
  obtain ⟨y, hy, z, hz, hdiff⟩ :=
    exists_pureP_diff90 hp hq hpq ha hb hAB hqnot
  have hne : y ≠ z := by
    intro he
    rw [he, sub_self] at hdiff
    have h1 : (((p ^ (a - 1) : ℕ) : ZMod (p ^ a))) = 0 :=
      (congrArg Prod.fst hdiff).symm
    have hval := congrArg ZMod.val h1
    rw [ZMod.val_natCast, ZMod.val_zero] at hval
    have hdvd : p ^ a ∣ p ^ (a - 1) :=
      Nat.dvd_of_mod_eq_zero hval
    have hle := Nat.le_of_dvd (pow_pos hp.pos _) hdvd
    have hlt : p ^ (a - 1) < p ^ a :=
      pow_lt_pow_right₀ hp.one_lt (by omega)
    omega
  apply Paqbr87A2.mask87_eq_zero_of_diff87 hp hq hpq ha hb
    hspec.symm hy hz hne (Nat.coprime_one_left p)
    (Nat.coprime_one_left q)
  rw [hdiff]
  simp

/-- **(10.1), `q`-thin zero of the mate**: `B[q] = 0`.
This is the thin-mask input of the Lemma 10.3 reverse
direction (89A1) with shores swapped. -/
theorem mask87_B_zero_one90 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B)
    (hAB : Paqbr87A2.mask87 A a b = 0)
    (hpnot : ¬ Paqbr87A2.pCycleUnion87 A) :
    Paqbr87A2.mask87 B 0 1 = 0 := by
  obtain ⟨y, hy, z, hz, hdiff⟩ :=
    exists_pureQ_diff90 hp hq hpq ha hb hAB hpnot
  have hne : y ≠ z := by
    intro he
    rw [he, sub_self] at hdiff
    have h2 : (((q ^ (b - 1) : ℕ) : ZMod (q ^ b))) = 0 :=
      (congrArg Prod.snd hdiff).symm
    have hval := congrArg ZMod.val h2
    rw [ZMod.val_natCast, ZMod.val_zero] at hval
    have hdvd : q ^ b ∣ q ^ (b - 1) :=
      Nat.dvd_of_mod_eq_zero hval
    have hle := Nat.le_of_dvd (pow_pos hq.pos _) hdvd
    have hlt : q ^ (b - 1) < q ^ b :=
      pow_lt_pow_right₀ hq.one_lt (by omega)
    omega
  apply Paqbr87A2.mask87_eq_zero_of_diff87 hp hq hpq ha hb
    hspec.symm hy hz hne (Nat.coprime_one_left p)
    (Nat.coprime_one_left q)
  rw [hdiff]
  simp


/-! ## `S^N_B(p)` in mask form, `U` nonempty, valuation -/

/-- `y ∈ S^N_B(p)` (84C3 `selQ`) gives the mask zero
`B[p^y] = 0`. -/
theorem mask87_eq_zero_of_mem_selQ90 (hp : p.Prime)
    {B : Finset (ZMod (p ^ a) × ZMod (q ^ b))} {y : ℕ}
    (hy : y ∈ Paqbr84C3.selQ B) :
    Paqbr87A2.mask87 B y 0 = 0 := by
  obtain ⟨hy1, hya, hpure⟩ := Paqbr84C3.mem_selQ.mp hy
  have hord : addOrderOf (((p ^ (a - y) : ℕ) :
      ZMod (p ^ a))) = p ^ y := by
    have hnsmul : ∀ k : ℕ,
        k • (((p ^ (a - y) : ℕ) : ZMod (p ^ a))) = 0
          ↔ p ^ y ∣ k := by
      intro k
      have hcast : k • (((p ^ (a - y) : ℕ) :
          ZMod (p ^ a)))
          = ((k * p ^ (a - y) : ℕ) : ZMod (p ^ a)) := by
        rw [nsmul_eq_mul, ← Nat.cast_mul]
      rw [hcast, show (0 : ZMod (p ^ a))
          = ((0 : ℕ) : ZMod (p ^ a)) by simp,
        ZMod.natCast_eq_natCast_iff']
      constructor
      · intro hdvd
        have hdvd' : p ^ a ∣ k * p ^ (a - y) :=
          Nat.dvd_of_mod_eq_zero (by simpa using hdvd)
        have hsplit : p ^ a = p ^ y * p ^ (a - y) := by
          rw [← pow_add, Nat.add_sub_cancel' hya]
        rw [hsplit] at hdvd'
        exact (Nat.mul_dvd_mul_iff_right
          (pow_pos hp.pos _)).mp hdvd'
      · intro hdvd
        obtain ⟨t, ht⟩ := hdvd
        have hsplit : p ^ a = p ^ y * p ^ (a - y) := by
          rw [← pow_add, Nat.add_sub_cancel' hya]
        have heq : k * p ^ (a - y) = t * p ^ a := by
          rw [ht, hsplit]; ring
        rw [heq]
        simp
    apply Nat.dvd_antisymm
    · rw [addOrderOf_dvd_iff_nsmul_eq_zero]
      exact (hnsmul _).mpr (dvd_refl _)
    · exact (hnsmul _).mp
        (addOrderOf_nsmul_eq_zero _)
  have h := hpure (((p ^ (a - y) : ℕ) : ZMod (p ^ a)), 0)
    rfl hord
  have hmask : Paqbr87A2.mask87 B y 0
      = Paqbr83C3.fourier2 B
        (((p ^ (a - y) : ℕ) : ZMod (p ^ a)), 0) := by
    simp [Paqbr87A2.mask87, Paqbr87A2.freq87]
  rw [hmask]
  exact h

/-- `U^N_B(p)` is disjoint from `S^N_B(p)`. -/
theorem Up90_disjoint_selQ90 (hp : p.Prime)
    {B : Finset (ZMod (p ^ a) × ZMod (q ^ b))} :
    Disjoint (Up90 B) (Paqbr84C3.selQ B) := by
  rw [Finset.disjoint_left]
  intro x hxU hxS
  exact (mem_Up90.mp hxU).2.2.1
    (mask87_eq_zero_of_mem_selQ90 hp hxS)

/-- **`U^N_B(p)` nonempty** (Malikiosis Lemma 10.5,
first line of proof): at `m = m_p(A)` (literal data:
`m < a`, `A[N/p^m] ≠ 0`, maximality above `m`),
`m + 1 ∈ U^N_B(p)`: `B[p^(m+1)] ≠ 0` by the Lemma 10.3
comparison (89A1, shores swapped, thin input (10.1)
`B[q] = 0`), and `B[p^(m+1) q] = 0` by Proposition
10.4's mixed zero (89A2 exact layer). -/
theorem exists_mem_Up90 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B)
    (hAne : A.Nonempty)
    (hBq1 : Paqbr87A2.mask87 B 0 1 = 0)
    {m : ℕ} (hm : m < a)
    (hmne : Paqbr87A2.mask87 A (a - m) b ≠ 0)
    (hmax : ∀ j : ℕ, m < j → j ≤ a →
      Paqbr87A2.mask87 A (a - j) b = 0) :
    m + 1 ∈ Up90 B := by
  rw [mem_Up90]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · have hcomp := Paqbr89A1.malikiosis10_4_89A1 hp hq hpq
      ha hb hspec.symm hAne hm hmne (le_refl m) hBq1
    exact fun h0 => hmne (hcomp.mpr h0)
  · exact Paqbr89A2.mask_eq_zero_exact_layer89 hp hq hpq
      ha hb hm hspec hmne hmax

/-- Existence of the `m_p(A)` data from `A[q^b] = 0`
(Proposition 10.4 pure part, the residual input) and
`A` not exclusively `q`-cycles. -/
theorem exists_mp90 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {A : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hAB : Paqbr87A2.mask87 A a b = 0)
    (hAq0 : Paqbr87A2.mask87 A 0 b = 0)
    (hqnot : ¬ Paqbr87A2.qCycleUnion87 A) :
    ∃ m : ℕ, m < a
      ∧ Paqbr87A2.mask87 A (a - m) b ≠ 0
      ∧ ∀ j : ℕ, m < j → j ≤ a →
        Paqbr87A2.mask87 A (a - j) b = 0 := by
  classical
  obtain ⟨s, hsa, hsne⟩ :=
    (Paqbr88A3.not_qCycleUnion87_iff_exists_mask_ne_zero88A3
      hp hq hpq ha hb).mp hqnot
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hsne hAq0
  have hsa' : s ≠ a := by
    rintro rfl
    exact hsne hAB
  set S : Finset ℕ := (Finset.range a).filter
    (fun j => Paqbr87A2.mask87 A (a - j) b ≠ 0) with hSdef
  have hSne : S.Nonempty := by
    refine ⟨a - s, ?_⟩
    rw [hSdef, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rwa [Nat.sub_sub_self hsa]
  refine ⟨S.max' hSne, ?_, ?_, ?_⟩
  · have := Finset.mem_filter.mp (Finset.max'_mem S hSne)
    exact Finset.mem_range.mp this.1
  · exact (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  · intro j hmj hja
    by_contra hjne
    rcases eq_or_lt_of_le hja with rfl | hjlt
    · exact hjne (by simpa using hAq0)
    · have hjS : j ∈ S := by
        rw [hSdef, Finset.mem_filter, Finset.mem_range]
        exact ⟨hjlt, hjne⟩
      have := Finset.le_max' S j hjS
      omega

/-- `p`-adic valuation via `Nat.factorization`. -/
def vp90 (p n : ℕ) : ℕ := n.factorization p

theorem vp90_pow90 (hp : p.Prime) (d : ℕ) :
    vp90 p (p ^ d) = d := by
  simp [vp90, Nat.factorization_pow, hp.factorization]

theorem le_vp90_of_pow_dvd90 (hp : p.Prime) {d n : ℕ}
    (hn : n ≠ 0) (hdvd : p ^ d ∣ n) :
    d ≤ vp90 p n := by
  have hle : (p ^ d).factorization ≤ n.factorization :=
    (Nat.factorization_le_iff_dvd
      (pow_ne_zero d hp.ne_zero) hn).mpr hdvd
  have h := hle p
  have h1 : (p ^ d).factorization p = d := vp90_pow90 hp d
  rw [h1] at h
  exact h

theorem pow_dvd_of_le_vp90 (hp : p.Prime) {d n : ℕ}
    (hn : n ≠ 0) (hle : d ≤ vp90 p n) :
    p ^ d ∣ n := by
  apply (Nat.factorization_le_iff_dvd
    (pow_ne_zero d hp.ne_zero) hn).mp
  intro ℓ
  by_cases hℓ : ℓ = p
  · rw [hℓ]
    have h1 : (p ^ d).factorization p = d := vp90_pow90 hp d
    rw [h1]
    exact hle
  · have h1 : (p ^ d).factorization ℓ = 0 := by
      simp [Nat.factorization_pow, hp.factorization,
        Finsupp.single_apply, hℓ]
    rw [h1]
    exact Nat.zero_le _

theorem vp90_mul_pow90 (hp : p.Prime) {d n : ℕ}
    (hn : n ≠ 0) :
    vp90 p (p ^ d * n) = d + vp90 p n := by
  rw [vp90, Nat.factorization_mul
    (pow_ne_zero d hp.ne_zero) hn]
  simp [vp90, Finsupp.add_apply, hp.factorization]


/-! ## Lemma 10.5: the class chain -/

/-- Malikiosis `S^N_B(p)` in mask form:
`{x ∈ [1,a] : B[p^x] = 0}`.  Equals 84C3 `selQ B`
(next theorem), which is the form (T1) consumes. -/
noncomputable def Sp90 (B : Finset (ZMod (p ^ a) × ZMod (q ^ b))) :
    Finset ℕ :=
  letI := Classical.decPred
    (fun x => Paqbr87A2.mask87 B x 0 = 0)
  (Finset.Icc 1 a).filter
    (fun x => Paqbr87A2.mask87 B x 0 = 0)

theorem mem_Sp90 {B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    {x : ℕ} :
    x ∈ Sp90 B ↔ 1 ≤ x ∧ x ≤ a
      ∧ Paqbr87A2.mask87 B x 0 = 0 := by
  classical
  simp only [Sp90, Finset.mem_filter, Finset.mem_Icc]
  tauto

/-- Mask zero at a pure level is `PureZeroQ`
(Galois/unit invariance, 87A2; the frequency of order
`p^y` is `p^(a-y)` times a unit, 84C2). -/
theorem pureZeroQ_of_mask87_eq_zero90 (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {B : Finset (ZMod (p ^ a) × ZMod (q ^ b))} {y : ℕ}
    (hy1 : 1 ≤ y) (hya : y ≤ a)
    (hmask : Paqbr87A2.mask87 B y 0 = 0) :
    Paqbr83C3.PureZeroQ B y := by
  intro ξ hξ2 hord
  obtain ⟨hdvd, hndvd⟩ := Paqbr84C2.dvd_val_of_addOrderOf
    hp.two_le hy1 hya hord
  set u := ξ.1.val / p ^ (a - y) with hudef
  have hu : Nat.Coprime u p := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro hpu
    apply hndvd
    obtain ⟨t, ht⟩ := hpu
    refine ⟨t, ?_⟩
    have hval : ξ.1.val = p ^ (a - y) * u :=
      (Nat.mul_div_cancel' hdvd).symm
    rw [hval, ht]
    have : a - y + 1 = (a - y) + 1 := rfl
    rw [this, pow_succ]
    ring
  have hξ1 : ξ.1 = ((p ^ (a - y) * u : ℕ) : ZMod (p ^ a)) := by
    rw [Nat.mul_div_cancel' hdvd]
    exact (ZMod.natCast_zmod_val _).symm
  have h := (Paqbr87A2.mask87_eq_zero_iff_unit87 hp hq hpq
    ha hb B y 0 u 1 hu (Nat.coprime_one_left q)).mp hmask
  have hξeq : ξ = (((p ^ (a - y) * u : ℕ) : ZMod (p ^ a)),
      ((q ^ (b - 0) * 1 : ℕ) : ZMod (q ^ b))) := by
    apply Prod.ext
    · exact hξ1
    · rw [hξ2]
      simp
  rw [hξeq]
  exact h

/-- `S^N_B(p)` in mask form is 84C3 `selQ B`. -/
theorem Sp90_eq_selQ90 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (B : Finset (ZMod (p ^ a) × ZMod (q ^ b))) :
    Sp90 B = Paqbr84C3.selQ B := by
  ext x
  rw [mem_Sp90, Paqbr84C3.mem_selQ]
  constructor
  · rintro ⟨hx1, hxa, hmask⟩
    exact ⟨hx1, hxa, pureZeroQ_of_mask87_eq_zero90 hp hq
      hpq ha hb hx1 hxa hmask⟩
  · rintro ⟨hx1, hxa, hpure⟩
    refine ⟨hx1, hxa, ?_⟩
    apply mask87_eq_zero_of_mem_selQ90 hp
    rw [Paqbr84C3.mem_selQ]
    exact ⟨hx1, hxa, hpure⟩


/-- **The `U`-step equidistribution** (Malikiosis
Lemma 10.5 proof, (10.7) at `y ∈ U^N_B(p)`): if
`mask87 B y 1 = 0` (`1 ≤ y ≤ a`) and the class
`B_{i mod p^(y-1)}` is contained in one residue class
mod `q`, then it is equidistributed mod `p^y`.
Lam–Leung table at levels `(y, 1)`: `count j k =
α j + β k`; `q`-containment kills every `count j k`
with `k ≠ r`, so `α ≡ 0` and every child has
cardinality `β r`. -/
theorem equidist89_of_U90 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    {y i : ℕ} (hy1 : 1 ≤ y) (hya : y ≤ a)
    (hi : i < p ^ (y - 1))
    (hmask : Paqbr87A2.mask87 B y 1 = 0)
    (hqcont : ∃ r : ℕ, ∀ w ∈ B,
      w.1.val % p ^ (y - 1) = i → w.2.val % q = r) :
    Paqbr89A1.Equidist89 B (y - 1) i := by
  classical
  obtain ⟨r, hr⟩ := hqcont
  by_cases hne : (Paqbr89A1.class89 B (y - 1) i).Nonempty
  swap
  · intro k k' _ _
    have hempty : ∀ k'' : ℕ,
        (Paqbr89A1.class89 B (y - 1 + 1)
          (i + k'' * p ^ (y - 1))).card = 0 := by
      intro k''
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_of_forall_notMem
      intro w hw
      apply hne
      refine ⟨w, ?_⟩
      exact Paqbr89A1.class89_child_subset hp B hi
        (k := k'') hw
    rw [hempty k, hempty k']
  obtain ⟨w0, hw0⟩ := hne
  rw [Paqbr89A1.mem_class89] at hw0
  have hrq : r < q := by
    have h := hr w0 hw0.1 hw0.2
    rw [← h]
    exact Nat.mod_lt _ hq.pos
  obtain ⟨α, β, j0, -, -, htab⟩ :=
    Paqbr88A1.lamLeung_mask87_decomp88A1 hp hq hpq hy1 hya
      (le_refl 1) hb B hmask (g := i) (h := 0) hi (by simp)
  -- `α ≡ 0` by `q`-containment.
  have hα : ∀ j : ℕ, j < p → α j = 0 := by
    intro j hj
    obtain ⟨k, hk, hkr⟩ : ∃ k : ℕ, k < q ∧ k ≠ r :=
      ⟨if r = 0 then 1 else 0, by
        split_ifs with h
        · exact hq.one_lt
        · exact hq.pos, by split_ifs with h <;> omega⟩
    have hcount0 : (B.filter (fun x => x.1.val % p ^ y
          = i + j * p ^ (y - 1)
        ∧ x.2.val % q ^ 1 = 0 + k * q ^ (1 - 1))).card
        = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_of_forall_notMem
      intro w hw
      rw [Finset.mem_filter] at hw
      obtain ⟨hwB, hw1, hw2⟩ := hw
      have hwparent : w.1.val % p ^ (y - 1) = i := by
        have h := congrArg (· % p ^ (y - 1)) hw1
        rw [Nat.mod_mod_of_dvd _
          (pow_dvd_pow p (by omega : y - 1 ≤ y)),
          Paqbr88A2.mod_child88 hi] at h
        exact h
      have hwr := hr w hwB hwparent
      simp at hw2
      exact hkr (by rw [← hw2, hwr])
    have h := htab j k hj hk
    rw [hcount0] at h
    omega
  -- Every child has cardinality `β r`.
  have hchild : ∀ j : ℕ, j < p →
      (Paqbr89A1.class89 B (y - 1 + 1)
        (i + j * p ^ (y - 1))).card = β r := by
    intro j hj
    have hfilter : Paqbr89A1.class89 B (y - 1 + 1)
          (i + j * p ^ (y - 1))
        = B.filter (fun x => x.1.val % p ^ y
            = i + j * p ^ (y - 1)
          ∧ x.2.val % q ^ 1 = 0 + r * q ^ (1 - 1)) := by
      ext w
      simp only [Paqbr89A1.mem_class89, Finset.mem_filter]
      constructor
      · rintro ⟨hwB, hw1⟩
        refine ⟨hwB, ?_, ?_⟩
        · have hyy : y - 1 + 1 = y := by omega
          rwa [hyy] at hw1
        · have hwparent : w.1.val % p ^ (y - 1) = i := by
            have h := congrArg (· % p ^ (y - 1)) hw1
            have hyy : y - 1 + 1 = y := by omega
            rw [hyy] at h
            rw [Nat.mod_mod_of_dvd _
              (pow_dvd_pow p (by omega : y - 1 ≤ y)),
              Paqbr88A2.mod_child88 hi] at h
            exact h
          have hwr := hr w hwB hwparent
          simp [hwr]
      · rintro ⟨hwB, hw1, -⟩
        refine ⟨hwB, ?_⟩
        have hyy : y - 1 + 1 = y := by omega
        rwa [hyy]
    rw [hfilter, htab j r hj hrq, hα j hj, zero_add]
  intro k k' hk hk'
  rw [hchild k hk, hchild k' hk']

/-- **Initial classes**: if `mask87 B z 0 = 0` for every
`1 ≤ z ≤ y` (`y ≤ a`), every class mod `p^y` has
`p^y * |class| = |B|` (equidistribution at each level). -/
theorem pow_mul_card_class89_eq90 (hp : p.Prime)
    (hb : 1 ≤ b)
    {B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    {y : ℕ} (hya : y ≤ a)
    (hmask : ∀ z : ℕ, 1 ≤ z → z ≤ y →
      Paqbr87A2.mask87 B z 0 = 0)
    {i : ℕ} (hi : i < p ^ y) :
    p ^ y * (Paqbr89A1.class89 B y i).card = B.card := by
  induction y generalizing i with
  | zero =>
    have hi0 : i = 0 := by
      simpa using hi
    subst hi0
    have hclass : Paqbr89A1.class89 B 0 0 = B := by
      ext w
      simp [Paqbr89A1.mem_class89, Nat.mod_one]
    rw [hclass]
    simp
  | succ y ih =>
    have hy1 : 1 ≤ y + 1 := by omega
    have hmask' : ∀ z : ℕ, 1 ≤ z → z ≤ y →
        Paqbr87A2.mask87 B z 0 = 0 :=
      fun z hz1 hzy => hmask z hz1 (by omega)
    set i0 := i % p ^ y with hi0def
    set j := i / p ^ y with hjdef
    have hi0 : i0 < p ^ y := Nat.mod_lt _ (pow_pos hp.pos _)
    have hj : j < p := by
      rw [hjdef, Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)]
      have h2 : p ^ (y + 1) = p * p ^ y := by
        rw [pow_succ']
      omega
    have hii : i = i0 + j * p ^ y := by
      rw [hi0def, hjdef, Nat.mul_comm]
      exact (Nat.mod_add_div _ _).symm
    have hequid := Paqbr89A1.equidist89_of_mask_eq_zero hp hb
      (by omega : y < a) hi0
      (hmask (y + 1) hy1 (le_refl _))
    have hchild := Paqbr89A1.mul_card_child_eq_of_equidist89
      hp hi0 hequid hj
    have hparent := ih (by omega) hmask' hi0
    rw [hii]
    calc p ^ (y + 1)
          * (Paqbr89A1.class89 B (y + 1)
            (i0 + j * p ^ y)).card
        = p ^ y * (p * (Paqbr89A1.class89 B (y + 1)
            (i0 + j * p ^ y)).card) := by
          rw [pow_succ]; ring
      _ = p ^ y * (Paqbr89A1.class89 B y i0).card := by
          rw [hchild]
      _ = B.card := hparent

/-- **Minimal-valuation child**: a nonempty class has a
nonempty child whose `v_p` does not exceed the parent's
(`p^(min v_p)` divides every child, hence the parent). -/
theorem exists_child_vp_le90 (hp : p.Prime)
    {B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    {y i : ℕ} (hi : i < p ^ y)
    (hne : (Paqbr89A1.class89 B y i).Nonempty) :
    ∃ k : ℕ, k < p
      ∧ (Paqbr89A1.class89 B (y + 1)
          (i + k * p ^ y)).Nonempty
      ∧ vp90 p (Paqbr89A1.class89 B (y + 1)
            (i + k * p ^ y)).card
        ≤ vp90 p (Paqbr89A1.class89 B y i).card := by
  classical
  set c : ℕ → ℕ := fun k =>
    (Paqbr89A1.class89 B (y + 1) (i + k * p ^ y)).card
    with hcdef
  have hsum : (Paqbr89A1.class89 B y i).card
      = ∑ k ∈ Finset.range p, c k := by
    have h := Paqbr89A1.card_class89_filter_eq_sum_children
      hp B hi (fun _ => True)
    simpa using h
  have hparentpos : 0 < (Paqbr89A1.class89 B y i).card :=
    Finset.card_pos.mpr hne
  set K : Finset ℕ := (Finset.range p).filter
    (fun k => 0 < c k) with hKdef
  have hKne : K.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have : ∀ k ∈ Finset.range p, c k = 0 := by
      intro k hk
      by_contra hk0
      have hkK : k ∈ K := by
        rw [hKdef, Finset.mem_filter]
        exact ⟨hk, Nat.pos_of_ne_zero hk0⟩
      rw [hempty] at hkK
      simp at hkK
    rw [hsum, Finset.sum_congr rfl this] at hparentpos
    simp at hparentpos
  obtain ⟨k, hkK, hkmin⟩ := Finset.exists_min_image K
    (fun k => vp90 p (c k)) hKne
  rw [hKdef, Finset.mem_filter, Finset.mem_range] at hkK
  refine ⟨k, hkK.1, Finset.card_pos.mp hkK.2, ?_⟩
  apply le_vp90_of_pow_dvd90 hp
    (Nat.pos_iff_ne_zero.mp hparentpos)
  rw [hsum]
  apply Finset.dvd_sum
  intro k' hk'
  by_cases hk'0 : c k' = 0
  · rw [hk'0]
    exact dvd_zero _
  · have hk'K : k' ∈ K := by
      rw [hKdef, Finset.mem_filter]
      exact ⟨hk', Nat.pos_of_ne_zero hk'0⟩
    exact pow_dvd_of_le_vp90 hp hk'0 (hkmin k' hk'K)


/-- **Malikiosis Lemma 10.5, `p`-axis**:
`p ^ (|S^N_B(p)| + |U^N_B(p)|) ∣ |B|`, i.e.
`|S^N_B(p)| + |U^N_B(p)| ≤ v_p(|B|)`, for a spectrum
`B` of `A` at a minimal modulus, given the literal
`m_p(A)` data, (10.1) `B[q] = 0`, and `B`
absorption-free at `p`-levels.  Class-chain proof as
in the paper: start at the first level `x₀ ∉ S^N_B(p)`
with a non-absorbed `q`-contained class mod
`p^(x₀-1)`, descend to level `a` dropping `v_p` by one
at levels in `S ∪ U` and not increasing it elsewhere. -/
theorem lemma10_5_dvd90 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B)
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hBq1 : Paqbr87A2.mask87 B 0 1 = 0)
    (habs : Paqbr87A1.AbsFreeP B)
    {m : ℕ} (hm : m < a)
    (hmne : Paqbr87A2.mask87 A (a - m) b ≠ 0)
    (hmax : ∀ j : ℕ, m < j → j ≤ a →
      Paqbr87A2.mask87 A (a - j) b = 0) :
    p ^ ((Paqbr84C3.selQ B).card + (Up90 B).card)
      ∣ B.card := by
  classical
  have hBcard : 0 < B.card := Finset.card_pos.mpr hBne
  have hmU : m + 1 ∈ Up90 B :=
    exists_mem_Up90 hp hq hpq ha hb hspec hAne hBq1 hm
      hmne hmax
  -- First level outside `S^N_B(p)`.
  set T : Finset ℕ := (Finset.Icc 1 a).filter
    (fun z => z ∉ Sp90 B) with hTdef
  have hm1T : m + 1 ∈ T := by
    rw [hTdef, Finset.mem_filter, Finset.mem_Icc]
    obtain ⟨h1, h2, h3, -⟩ := mem_Up90.mp hmU
    refine ⟨⟨h1, h2⟩, ?_⟩
    rw [mem_Sp90]
    push Not
    intro _ _
    exact h3
  have hTne : T.Nonempty := ⟨m + 1, hm1T⟩
  set x0 := T.min' hTne with hx0def
  have hx0T : x0 ∈ T := Finset.min'_mem T hTne
  rw [hTdef, Finset.mem_filter, Finset.mem_Icc] at hx0T
  obtain ⟨⟨hx01, hx0a⟩, hx0not⟩ := hx0T
  have hbelow : ∀ z : ℕ, 1 ≤ z → z < x0 → z ∈ Sp90 B := by
    intro z hz1 hzx0
    by_contra hznot
    have hzT : z ∈ T := by
      rw [hTdef, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hz1, by omega⟩, hznot⟩
    have := Finset.min'_le T z hzT
    omega
  set y0 := x0 - 1 with hy0def
  have hy0a : y0 < a := by omega
  have hx0eq : y0 + 1 = x0 := by omega
  -- Initial non-absorbed `q`-contained class.
  obtain ⟨u, huB, v, hvB, huvclass, huvchild⟩ :=
    habs y0 hy0a
  set i0 := u.1.val % p ^ y0 with hi0def
  have hi0 : i0 < p ^ y0 :=
    Nat.mod_lt _ (pow_pos hp.pos _)
  have hclassne : (Paqbr89A1.class89 B y0 i0).Nonempty :=
    ⟨u, by rw [Paqbr89A1.mem_class89]; exact ⟨huB, rfl⟩⟩
  have hnotabs : ¬ Paqbr89A1.Absorbed89 B y0 i0 := by
    rintro ⟨k, -, hkabs⟩
    apply huvchild
    rw [hkabs u huB rfl, hkabs v hvB]
    rw [← huvclass]
  have hy0m : y0 ≤ m := by
    have hle := Finset.min'_le T (m + 1) hm1T
    omega
  have hAmask : Paqbr87A2.mask87 A (a - y0) b ≠ 0 := by
    rcases eq_or_lt_of_le hy0m with heq | hlt
    · rw [heq]
      exact hmne
    · intro h0
      have hcomp := Paqbr89A1.malikiosis10_4_89A1 hp hq hpq
        ha hb hspec.symm hAne hm hmne (le_of_lt hlt) hBq1
      have hBx0 : Paqbr87A2.mask87 B x0 0 = 0 := by
        have h := hcomp.mp h0
        rwa [hx0eq] at h
      exact hx0not (mem_Sp90.mpr ⟨hx01, hx0a, hBx0⟩)
  have hqcont0 : ∃ r : ℕ, ∀ w ∈ B,
      w.1.val % p ^ y0 = i0 → w.2.val % q = r :=
    Paqbr89A1.qContained89_of_not_absorbed hp hq hpq ha hb
      hspec.symm hy0a hi0 hAmask hnotabs
  -- Drop counter.
  set D : ℕ → ℕ := fun t =>
    ((Finset.Icc 1 t).filter
      (fun z => z ∈ Sp90 B ∨ z ∈ Up90 B)).card with hDdef
  have hDstep : ∀ t : ℕ, D (t + 1) = D t
      + (if t + 1 ∈ Sp90 B ∨ t + 1 ∈ Up90 B then 1 else 0) := by
    intro t
    have hIcc : Finset.Icc 1 (t + 1)
        = insert (t + 1) (Finset.Icc 1 t) := by
      ext z
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotin : t + 1 ∉ (Finset.Icc 1 t).filter
        (fun z => z ∈ Sp90 B ∨ z ∈ Up90 B) := by
      intro h
      rw [Finset.mem_filter, Finset.mem_Icc] at h
      omega
    by_cases hmem : t + 1 ∈ Sp90 B ∨ t + 1 ∈ Up90 B
    · rw [if_pos hmem]
      show ((Finset.Icc 1 (t + 1)).filter _).card = _
      rw [hIcc, Finset.filter_insert, if_pos hmem,
        Finset.card_insert_of_notMem hnotin]
    · rw [if_neg hmem]
      show ((Finset.Icc 1 (t + 1)).filter _).card = _
      rw [hIcc, Finset.filter_insert, if_neg hmem,
        add_zero]
  have hDy0 : D y0 = y0 := by
    have hfilter : (Finset.Icc 1 y0).filter
          (fun z => z ∈ Sp90 B ∨ z ∈ Up90 B)
        = Finset.Icc 1 y0 := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨h, -⟩
        exact h
      · rintro ⟨hz1, hzy0⟩
        refine ⟨⟨hz1, hzy0⟩, Or.inl ?_⟩
        apply hbelow z hz1
        omega
    show ((Finset.Icc 1 y0).filter _).card = y0
    rw [hfilter, Nat.card_Icc]
    omega
  have hDa : D a = (Paqbr84C3.selQ B).card
      + (Up90 B).card := by
    have hfilter : (Finset.Icc 1 a).filter
          (fun z => z ∈ Sp90 B ∨ z ∈ Up90 B)
        = Sp90 B ∪ Up90 B := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_Icc,
        Finset.mem_union]
      constructor
      · rintro ⟨-, h⟩
        exact h
      · intro h
        rcases h with h | h
        · exact ⟨⟨(mem_Sp90.mp h).1, (mem_Sp90.mp h).2.1⟩,
            Or.inl h⟩
        · exact ⟨⟨(mem_Up90.mp h).1, (mem_Up90.mp h).2.1⟩,
            Or.inr h⟩
    have hdisj : Disjoint (Sp90 B) (Up90 B) := by
      rw [Sp90_eq_selQ90 hp hq hpq ha hb B]
      exact (Up90_disjoint_selQ90 hp).symm
    show ((Finset.Icc 1 a).filter _).card = _
    rw [hfilter, Finset.card_union_of_disjoint hdisj,
      Sp90_eq_selQ90 hp hq hpq ha hb B]
  -- The chain.
  have hchain : ∀ d : ℕ, y0 + d ≤ a →
      ∃ i : ℕ, i < p ^ (y0 + d)
        ∧ (Paqbr89A1.class89 B (y0 + d) i).Nonempty
        ∧ (∃ r : ℕ, ∀ w ∈ B,
            w.1.val % p ^ (y0 + d) = i → w.2.val % q = r)
        ∧ vp90 p (Paqbr89A1.class89 B (y0 + d) i).card
            + D (y0 + d) ≤ vp90 p B.card := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨i0, by simpa using hi0,
        by simpa using hclassne, by simpa using hqcont0,
        ?_⟩
      have hcard : p ^ y0
          * (Paqbr89A1.class89 B y0 i0).card = B.card :=
        pow_mul_card_class89_eq90 hp hb (le_of_lt hy0a)
          (fun z hz1 hzy0 =>
            (mem_Sp90.mp (hbelow z hz1 (by omega))).2.2)
          hi0
      have hclasspos : 0
          < (Paqbr89A1.class89 B y0 i0).card :=
        Finset.card_pos.mpr hclassne
      have hvp : vp90 p B.card
          = y0 + vp90 p (Paqbr89A1.class89 B y0 i0).card := by
        conv_lhs => rw [← hcard]
        exact vp90_mul_pow90 hp
          (Nat.pos_iff_ne_zero.mp hclasspos)
      simp only [Nat.add_zero]
      rw [hDy0]
      omega
    | succ d ih =>
      intro hd
      obtain ⟨i, hi, hne, hqcont, hvp⟩ := ih (by omega)
      set t := y0 + d with htdef
      have hta : t < a := by omega
      have hlevel : y0 + (d + 1) = t + 1 := by omega
      rw [hlevel]
      have hparentpos : 0
          < (Paqbr89A1.class89 B t i).card :=
        Finset.card_pos.mpr hne
      -- `q`-containment passes to children.
      have hqcont_child : ∀ k : ℕ,
          ∃ r : ℕ, ∀ w ∈ B,
            w.1.val % p ^ (t + 1) = i + k * p ^ t
              → w.2.val % q = r := by
        intro k
        obtain ⟨r, hr⟩ := hqcont
        refine ⟨r, fun w hwB hw1 => hr w hwB ?_⟩
        have h := congrArg (· % p ^ t) hw1
        rw [Nat.mod_mod_of_dvd _
          (pow_dvd_pow p (Nat.le_succ t)),
          Paqbr88A2.mod_child88 hi] at h
        exact h
      by_cases hS : t + 1 ∈ Sp90 B
      · -- `S`-step: equidistribution, drop one.
        have hmask : Paqbr87A2.mask87 B (t + 1) 0 = 0 :=
          (mem_Sp90.mp hS).2.2
        have hequid := Paqbr89A1.equidist89_of_mask_eq_zero
          hp hb hta hi hmask
        have hchild := Paqbr89A1.mul_card_child_eq_of_equidist89
          hp hi hequid hp.pos
        simp only [zero_mul, add_zero] at hchild
        have hchildpos : 0
            < (Paqbr89A1.class89 B (t + 1) i).card := by
          by_contra h0
          push Not at h0
          interval_cases h : (Paqbr89A1.class89 B (t + 1)
            i).card
          · simp at hchild
            omega
        refine ⟨i, by
          calc i < p ^ t := hi
            _ ≤ p ^ (t + 1) :=
              pow_le_pow_right₀ hp.pos (by omega),
          Finset.card_pos.mp hchildpos, ?_, ?_⟩
        · obtain ⟨r, hr⟩ := hqcont_child 0
          refine ⟨r, fun w hwB hw1 => hr w hwB ?_⟩
          simpa using hw1
        · have hvpchild : vp90 p
                (Paqbr89A1.class89 B t i).card
              = 1 + vp90 p
                (Paqbr89A1.class89 B (t + 1) i).card := by
            have hcard : (Paqbr89A1.class89 B t i).card
                = p ^ 1 * (Paqbr89A1.class89 B (t + 1)
                    i).card := by
              rw [pow_one]
              exact hchild.symm
            conv_lhs => rw [hcard]
            exact vp90_mul_pow90 hp
              (Nat.pos_iff_ne_zero.mp hchildpos)
          have hD : D (t + 1) = D t + 1 := by
            rw [hDstep t, if_pos (Or.inl hS)]
          omega
      · by_cases hU : t + 1 ∈ Up90 B
        · -- `U`-step: equidistribution, drop one.
          have hmask : Paqbr87A2.mask87 B (t + 1) 1 = 0 :=
            (mem_Up90.mp hU).2.2.2
          have hequid : Paqbr89A1.Equidist89 B t i := by
            have h := equidist89_of_U90 hp hq hpq ha hb
              (y := t + 1) (i := i) (by omega) (by omega)
              (by simpa using hi) hmask
              (by simpa using hqcont)
            simpa using h
          have hchild :=
            Paqbr89A1.mul_card_child_eq_of_equidist89
              hp hi hequid hp.pos
          simp only [zero_mul, add_zero] at hchild
          have hchildpos : 0
              < (Paqbr89A1.class89 B (t + 1) i).card := by
            by_contra h0
            push Not at h0
            interval_cases h : (Paqbr89A1.class89 B (t + 1)
              i).card
            · simp at hchild
              omega
          refine ⟨i, by
            calc i < p ^ t := hi
              _ ≤ p ^ (t + 1) :=
                pow_le_pow_right₀ hp.pos (by omega),
            Finset.card_pos.mp hchildpos, ?_, ?_⟩
          · obtain ⟨r, hr⟩ := hqcont_child 0
            refine ⟨r, fun w hwB hw1 => hr w hwB ?_⟩
            simpa using hw1
          · have hvpchild : vp90 p
                  (Paqbr89A1.class89 B t i).card
                = 1 + vp90 p
                  (Paqbr89A1.class89 B (t + 1) i).card := by
              have hcard : (Paqbr89A1.class89 B t i).card
                  = p ^ 1 * (Paqbr89A1.class89 B (t + 1)
                      i).card := by
                rw [pow_one]
                exact hchild.symm
              conv_lhs => rw [hcard]
              exact vp90_mul_pow90 hp
                (Nat.pos_iff_ne_zero.mp hchildpos)
            have hD : D (t + 1) = D t + 1 := by
              rw [hDstep t, if_pos (Or.inr hU)]
            omega
        · -- Other levels: minimal-valuation child.
          obtain ⟨k, hk, hchildne, hvple⟩ :=
            exists_child_vp_le90 hp hi hne
          refine ⟨i + k * p ^ t, ?_, hchildne,
            hqcont_child k, ?_⟩
          · calc i + k * p ^ t
                < p ^ t + k * p ^ t := by omega
              _ = (k + 1) * p ^ t := by ring
              _ ≤ p * p ^ t :=
                  Nat.mul_le_mul_right _ hk
              _ = p ^ (t + 1) := by rw [pow_succ']
          · have hD : D (t + 1) = D t := by
              rw [hDstep t, if_neg (by
                push Not
                exact ⟨hS, hU⟩), add_zero]
            omega
  obtain ⟨i, -, -, -, hvp⟩ := hchain (a - y0) (by omega)
  have hlevel : y0 + (a - y0) = a := by omega
  rw [hlevel, hDa] at hvp
  exact pow_dvd_of_le_vp90 hp
    (Nat.pos_iff_ne_zero.mp hBcard) (by omega)


/-! ## Corollary 10.7: the mate does not tile -/

theorem vp90_pow_of_ne90 (hq : q.Prime) (hpq : p ≠ q)
    (d : ℕ) :
    vp90 p (q ^ d) = 0 := by
  simp [vp90, Nat.factorization_pow, hq.factorization,
    Finsupp.single_apply, hpq]

/-- **Malikiosis Corollary 10.7, `p`-axis form**: at a
minimal modulus with `A` maximum-cardinality nontiling
spectral (the 89E1 antecedent), if `mask87 A 0 b = 0`
(Proposition 10.4 pure part; the residual input, see
header), then the mate `B` does not tile.  Proof:
`B` tiling ⇒ (T1) (84C3) ⇒ `v_p(|B|) = |S^N_B(p)|`,
i.e. (wT1) at `p`; Lemma 10.5 with `U^N_B(p)` nonempty
gives `v_p(|B|) ≥ |S^N_B(p)| + 1`, contradiction.
Inputs from the compiled tree: Proposition 8.2/8.4 and
Corollary 8.3 (89A2 `theorem10_9_prereq89`),
absorption-freeness of both shores (88A2 Lemma 9.6 +
maximality), (10.1) (above). -/
theorem not_tilesWith_mate90 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B)
    (hAne : A.Nonempty)
    (hAnotile : ¬ ∃ D, Paqbr82D2.TilesWith A D)
    (hmax : ∀ X : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
      X.Nonempty →
      (∃ Y, Paqbr83C3.SpectralPair2 X Y) →
      (¬ ∃ D, Paqbr82D2.TilesWith X D) →
      X.card ≤ A.card)
    (hmin : Paqbr89A2.MinimalModulus89 p q a b)
    (hAq0 : Paqbr87A2.mask87 A 0 b = 0) :
    ¬ ∃ D, Paqbr82D2.TilesWith B D := by
  classical
  have hBne : B.Nonempty := by
    rw [← Finset.card_pos, ← hspec.1, Finset.card_pos]
    exact hAne
  obtain ⟨-, -, hApnot, hAqnot, hAB, -⟩ :=
    Paqbr89A2.theorem10_9_prereq89 hp hq hpq ha hb hspec
      hAne hAnotile hmin
  have hBq1 : Paqbr87A2.mask87 B 0 1 = 0 :=
    mask87_B_zero_one90 hp hq hpq ha hb hspec hAB hApnot
  have habsB : Paqbr87A1.AbsFreeP B := by
    have h := Paqbr88A2.absorptionFree_of_maximal88 hp hq
      hpq ha hb hspec hAne hAnotile
      (fun A' B' hspec' hne hnotile =>
        hmax A' hne ⟨B', hspec'⟩ hnotile)
    exact h.2.1
  obtain ⟨m, hm, hmne, hmaxm⟩ :=
    exists_mp90 hp hq hpq ha hb hAB hAq0 hAqnot
  have hdvd := lemma10_5_dvd90 hp hq hpq ha hb hspec hAne
    hBne hBq1 habsB hm hmne hmaxm
  have hmU : m + 1 ∈ Up90 B :=
    exists_mem_Up90 hp hq hpq ha hb hspec hAne hBq1 hm
      hmne hmaxm
  have hUppos : 0 < (Up90 B).card :=
    Finset.card_pos.mpr ⟨m + 1, hmU⟩
  rintro ⟨D, hD⟩
  obtain ⟨I, J, hI, -, hcard, hexact⟩ :=
    Paqbr84C3.tileCM_T1_exact84C3 hp hq hpq ⟨D, hD⟩
  have hIsel : I = Paqbr84C3.selQ B := by
    ext x
    rw [Paqbr84C3.mem_selQ]
    constructor
    · intro hxI
      have hxIcc := hI hxI
      rw [Finset.mem_Icc] at hxIcc
      exact ⟨hxIcc.1, hxIcc.2,
        (hexact.1 x hxIcc.1 hxIcc.2).mpr hxI⟩
    · rintro ⟨hx1, hxa, hpure⟩
      exact (hexact.1 x hx1 hxa).mp hpure
  have hvpB : vp90 p B.card = (Paqbr84C3.selQ B).card := by
    rw [hcard, hIsel, vp90_mul_pow90 hp
      (pow_ne_zero _ hq.ne_zero), vp90_pow_of_ne90 hq hpq,
      add_zero]
  have hle : (Paqbr84C3.selQ B).card + (Up90 B).card
      ≤ vp90 p B.card :=
    le_vp90_of_pow_dvd90 hp
      (Nat.pos_iff_ne_zero.mp (Finset.card_pos.mpr hBne))
      hdvd
  omega

/-- **`hMate89` of 89E1, verbatim, modulo the single
extra hypothesis `mask87 A 0 b = 0`** (Proposition 10.4
pure part `A[q^b] = 0`; see module header for why this
is the exact remaining input and where it belongs).
With that input supplied at the maximal
counterexample, this is the literal `hMate89`. -/
theorem hMate90_of_maskA_zero_b90 :
    ∀ p q a b : ℕ, p.Prime → q.Prime → p < q →
      1 ≤ a → 1 ≤ b → ∀ [NeZero (p ^ a)] [NeZero (q ^ b)],
      ∀ A B : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
        Paqbr83C3.SpectralPair2 A B → A.Nonempty →
        (¬ ∃ D, Paqbr82D2.TilesWith A D) →
        (∀ X : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
          X.Nonempty →
          (∃ Y, Paqbr83C3.SpectralPair2 X Y) →
          (¬ ∃ D, Paqbr82D2.TilesWith X D) →
          X.card ≤ A.card) →
        (∀ a' b' : ℕ, 1 ≤ a' → 1 ≤ b' → a' + b' < a + b →
          ∀ _ : NeZero (p ^ a'), ∀ _ : NeZero (q ^ b'),
          ∀ X Y : Finset (ZMod (p ^ a') × ZMod (q ^ b')),
            Paqbr83C3.SpectralPair2 X Y → X.Nonempty →
            (∃ D, Paqbr82D2.TilesWith X D)
              ∧ ∃ D, Paqbr82D2.TilesWith Y D) →
        Paqbr87A2.mask87 A 0 b = 0 →
        ¬ ∃ D, Paqbr82D2.TilesWith B D := by
  intro p q a b hp hq hpq ha hb _ _ A B hspec hAne
    hAnotile hmax hsmaller hAq0
  exact not_tilesWith_mate90 hp hq (ne_of_lt hpq) ha hb
    hspec hAne hAnotile hmax hsmaller hAq0

/-! ## Regression (`p = 2` included, genuine calls) -/

/-- Regression: the Corollary 10.7 assembly, Lemma 10.5,
(10.1) and the `hMate89`-shaped statement genuinely
called at `p = 2, q = 3`. -/
theorem regression90A1 :
    (∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      ∀ [NeZero (2 ^ a)] [NeZero (3 ^ b)],
      ∀ A B : Finset (ZMod (2 ^ a) × ZMod (3 ^ b)),
        Paqbr83C3.SpectralPair2 A B → A.Nonempty →
        (¬ ∃ D, Paqbr82D2.TilesWith A D) →
        (∀ X : Finset (ZMod (2 ^ a) × ZMod (3 ^ b)),
          X.Nonempty →
          (∃ Y, Paqbr83C3.SpectralPair2 X Y) →
          (¬ ∃ D, Paqbr82D2.TilesWith X D) →
          X.card ≤ A.card) →
        Paqbr89A2.MinimalModulus89 2 3 a b →
        Paqbr87A2.mask87 A 0 b = 0 →
        ¬ ∃ D, Paqbr82D2.TilesWith B D)
    ∧ (∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
        ∀ [NeZero (2 ^ a)] [NeZero (3 ^ b)],
        ∀ A B : Finset (ZMod (2 ^ a) × ZMod (3 ^ b)),
          Paqbr83C3.SpectralPair2 A B → A.Nonempty →
          B.Nonempty →
          Paqbr87A2.mask87 B 0 1 = 0 →
          Paqbr87A1.AbsFreeP B →
          ∀ m : ℕ, m < a →
          Paqbr87A2.mask87 A (a - m) b ≠ 0 →
          (∀ j : ℕ, m < j → j ≤ a →
            Paqbr87A2.mask87 A (a - j) b = 0) →
          2 ^ ((Paqbr84C3.selQ B).card + (Up90 B).card)
            ∣ B.card)
    ∧ (∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
        ∀ [NeZero (2 ^ a)] [NeZero (3 ^ b)],
        ∀ A B : Finset (ZMod (2 ^ a) × ZMod (3 ^ b)),
          Paqbr83C3.SpectralPair2 A B →
          Paqbr87A2.mask87 A a b = 0 →
          ¬ Paqbr87A2.pCycleUnion87 A →
          Paqbr87A2.mask87 B 0 1 = 0) := by
  refine ⟨fun a b ha hb _ _ A B hspec hAne hAnotile hmax
      hmin hAq0 =>
    not_tilesWith_mate90 (by norm_num) (by norm_num)
      (by norm_num) ha hb hspec hAne hAnotile hmax hmin
      hAq0, ?_, ?_⟩
  · intro a b ha hb _ _ A B hspec hAne hBne hBq1 habs m
      hm hmne hmaxm
    exact lemma10_5_dvd90 (by norm_num) (by norm_num)
      (by norm_num) ha hb hspec hAne hBne hBq1 habs hm
      hmne hmaxm
  · intro a b ha hb _ _ A B hspec hAB hpnot
    exact mask87_B_zero_one90 (by norm_num) (by norm_num)
      (by norm_num) ha hb hspec hAB hpnot

#check @exists_pureP_diff90
#check @exists_pureQ_diff90
#check @mask87_B_one_zero90
#check @mask87_B_zero_one90
#check @exists_mem_Up90
#check @exists_mp90
#check @Sp90_eq_selQ90
#check @equidist89_of_U90
#check @lemma10_5_dvd90
#check @not_tilesWith_mate90
#check @hMate90_of_maskA_zero_b90
#check @regression90A1

#print axioms exists_pureP_diff90
#print axioms exists_pureQ_diff90
#print axioms mask87_B_one_zero90
#print axioms mask87_B_zero_one90
#print axioms exists_mem_Up90
#print axioms exists_mp90
#print axioms Sp90_eq_selQ90
#print axioms equidist89_of_U90
#print axioms pow_mul_card_class89_eq90
#print axioms exists_child_vp_le90
#print axioms lemma10_5_dvd90
#print axioms not_tilesWith_mate90
#print axioms hMate90_of_maskA_zero_b90
#print axioms regression90A1


end Paqbr90A1
