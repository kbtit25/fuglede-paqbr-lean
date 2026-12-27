module

public import Mathlib
public import PaqBRC.PaqbrBatch88A1
public import PaqBRC.PaqbrBatch88A2
public import PaqBRC.PaqbrBatch88A3
public import PaqBRC.PaqbrBatch88C3

@[expose] public section

/-!
# Batch89 A3: Malikiosis Lemma 10.2 equidistribution production
# and Theorem 10.9 / Proposition 10.4 prerequisite assembly

Dispatch: batch89 line A, slice A3.  Sources: Malikiosis,
*On the structure of spectral and tiling subsets of cyclic
groups*, Forum Math. Sigma 10:e23 (2022), arXiv:2005.05800
(numbering his); Song–Wang §1.2 via 87A2 `mask87 X s t =
X[p^s q^t]` in CRT coordinates `ZMod (p^a) × ZMod (q^b)`.
The two 88C3 residual signatures aligned here are
`hThm109_88` (Theorem 10.9 items at a maximal counterexample)
and `hMalikiosis88` (Lemma 10.3 (10.4) + Proposition 10.4 in
the 87A2 `Malikiosis103_10487` form), read verbatim from
`PaqbrBatch88C3.lean` lines 283–344.  No new supply `Prop`
is introduced and nothing is labelled unconditional beyond
its stated hypotheses.

## What is proved here

* **Lemma 10.2, equidistribution production** (88A1 residual
  R3, the input Proposition 10.4's proof produces from
  Lemma 10.2): if `s < a` and `mask87 X s' b = 0` for every
  `s' < a - s` — i.e. in Malikiosis's notation
  `X(ζ_{N/p^j}) = 0` for every `j > s`, so `s ≥ m_p(X)` —
  then `Paqbr88A1.EquidistQ88A1 X s`: `p^(s+1) · X` is a
  union of `q`-cycles as a multiset (fiber counts over
  `(g mod p^(a-s-1), h mod q^(b-1))` are independent of the
  `q`-child index).  Proof by Fourier inversion on the
  original group (87A2 `sum_fourier2_mul_char2_neg87`)
  summed over one fiber: at a frequency of levels `(s', t)`,
  either `s' ≥ a - s` and the sum over the `p`-fiber is a
  vanishing geometric sum, or `t = b` and the Fourier value
  vanishes by hypothesis, or `t < b` and the fiber character
  is independent of the `q`-child index.  Symmetric form
  `EquidistP88A1` by axis swap.
* **Proposition 10.4 mixed zeros produced, not assumed**:
  with moreover `mask87 X (a - s) b ≠ 0` (so `s = m_p(X)`)
  and `(X, Y)` spectral, `mask87 Y (s + 1) 1 = 0`
  (`Y(ζ_{p^(s+1) q}) = 0`), via the production above and
  88A1 Lemma 5.6; symmetrically `mask87 Y 1 (t + 1) = 0`.
  This discharges the Lemma 5.6 difference inputs
  `h56p`/`h56q` of 88A3's `malikiosis103_104_of_inputs88A3`
  from the maximality data already present in the
  `hMalikiosis88` antecedent.
* **`hMalikiosis88` assembly, strictly shrunk**
  (`malikiosis103_104_of_inputs89`): from the exact
  `hMalikiosis88` tail data (`m < a`,
  `mask87 B (a - m) b ≠ 0`, maximality above `m`) plus
  exactly three remaining named inputs — the Lemma 10.3
  comparison (10.4), and Proposition 10.4's pure full zeros
  `B[q^b] = B[p^a] = 0` — and `¬ pCycleUnion87 B`
  (Corollary 10.8, for `m_q(B)` existence, proved here in
  mask form `exists_mq89`), the conclusion
  `∃ mqB, Malikiosis103_10487 A B m mqB` follows, both
  mixed zeros derived above.  In particular the
  `hMalikiosis88` hypothesis of 88C3 is reduced, at every
  maximal counterexample, to those inputs; it is **not**
  proved outright.
* **`hThm109_88` assembly** (`thm109_of_inputs89`): at a
  maximal counterexample in the exact `hThm109_88`
  antecedent shape, the `AbsFreeP A` component is derived
  outright (88A2 `absorptionFree_of_maximal88`, Lemma 9.6
  + maximality; in fact both shores are absorption-free),
  and the full five-component conclusion follows from
  exactly the four remaining named inputs
  `¬ qCycleUnion87 B` (Corollary 10.8), `B[q^b] = 0`,
  `A[p] = 0`, `A[q] = 0` (Theorem 10.9(i) pure zeros /
  Proposition 8.2–8.4 route).  Mate nontiling
  (Corollary 10.7) is tracked separately:
  `mate_maximal_of_nontiling89` assembles mate maximality
  from it via 87A1; nontiling of the mate itself is not
  proved here.

## Residuals (exact, NOT assumed away)

* Lemma 10.3 comparison (10.4) itself (Lam–Leung forward
  step + reverse partition counting; other A lines).
* Proposition 10.4 pure full zeros `B[q^b] = B[p^a] = 0`
  and Theorem 10.9(i) pure zeros `A[p] = A[q] = 0`,
  `B[q^b] = 0` at the maximal counterexample
  (Proposition 8.2 primitivity / Proposition 8.4
  exclusivity / Corollary 10.8 cycle content).
* `¬ qCycleUnion87 B`, `¬ pCycleUnion87 B` (Corollary
  10.8) and mate nontiling (Corollary 10.7 via Lemma 10.5
  (wT1)).
`hTwoPrimary'` / PAQBR are not claimed unconditional.
-/

namespace Paqbr89A3

open Finset

/-! ## Lemma 10.2: equidistribution production -/

/-- **Lemma 10.2 (Malikiosis), equidistribution production,
`q`-axis**: if `mask87 X s' b = 0` for every `s' < a - s`
(his `X(ζ_{N/p^j}) = 0` for all `j > s`, i.e. `s ≥ m_p(X)`),
then `p^(s+1) · X` is a union of `q`-cycles as a multiset,
in the 88A1 count form `EquidistQ88A1 X s` consumed by
Lemma 5.6.  This is 88A1 residual R3, proved here by
Fourier inversion over one fiber. -/
theorem equidistQ_of_mask_zeros89 {p q a b s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hs : s < a)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hzero : ∀ s' : ℕ, s' < a - s →
      Paqbr87A2.mask87 X s' b = 0) :
    Paqbr88A1.EquidistQ88A1 X s := by
  classical
  intro g h k k' hk hk'
  by_cases hg : g < p ^ (a - s - 1)
  swap
  · have hempty : ∀ l : ℕ,
        (X.filter (fun x => x.1.val % p ^ (a - s - 1) = g
          ∧ x.2.val % q ^ (b - 1) = h
          ∧ x.2.val / q ^ (b - 1) = l)).card = 0 := by
      intro l
      rw [Finset.card_eq_zero]
      apply Finset.filter_false_of_mem
      intro x _ hx
      exact hg (hx.1 ▸ Nat.mod_lt _ (pow_pos hp.pos _))
    rw [hempty k, hempty k']
  by_cases hh : h < q ^ (b - 1)
  swap
  · have hempty : ∀ l : ℕ,
        (X.filter (fun x => x.1.val % p ^ (a - s - 1) = g
          ∧ x.2.val % q ^ (b - 1) = h
          ∧ x.2.val / q ^ (b - 1) = l)).card = 0 := by
      intro l
      rw [Finset.card_eq_zero]
      apply Finset.filter_false_of_mem
      intro x _ hx
      exact hh (hx.2.1 ▸ Nat.mod_lt _ (pow_pos hq.pos _))
    rw [hempty k, hempty k']
  -- Fiber sets in the group and their character sums.
  set F : ℕ → Finset (ZMod (p ^ a) × ZMod (q ^ b)) := fun l =>
    Finset.univ.filter (fun z => z.1.val % p ^ (a - s - 1) = g
      ∧ z.2.val % q ^ (b - 1) = h
      ∧ z.2.val / q ^ (b - 1) = l) with hFdef
  set S : ℕ → (ZMod (p ^ a) × ZMod (q ^ b)) → ℂ := fun l ξ =>
    ∑ z ∈ F l, Paqbr83C3.char2 (-z) ξ with hSdef
  -- Inversion summed over the fiber: `N * count = Σ_ξ fourier * S`.
  have hcount : ∀ l : ℕ,
      ((p : ℂ) ^ a * (q : ℂ) ^ b)
          * ((X.filter (fun x => x.1.val % p ^ (a - s - 1) = g
              ∧ x.2.val % q ^ (b - 1) = h
              ∧ x.2.val / q ^ (b - 1) = l)).card : ℂ)
        = ∑ ξ : ZMod (p ^ a) × ZMod (q ^ b),
            Paqbr83C3.fourier2 X ξ * S l ξ := by
    intro l
    have hsum : ∑ z ∈ F l,
          (∑ ξ : ZMod (p ^ a) × ZMod (q ^ b),
            Paqbr83C3.fourier2 X ξ * Paqbr83C3.char2 (-z) ξ)
        = ∑ z ∈ F l,
            ((p : ℂ) ^ a * (q : ℂ) ^ b)
              * (if z ∈ X then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro z _
      have h := Paqbr87A2.sum_fourier2_mul_char2_neg87 X z
      convert h using 2
    rw [Finset.sum_comm] at hsum
    have hcard : ((X.filter (fun x =>
          x.1.val % p ^ (a - s - 1) = g
          ∧ x.2.val % q ^ (b - 1) = h
          ∧ x.2.val / q ^ (b - 1) = l)).card : ℂ)
        = ∑ z ∈ F l, (if z ∈ X then (1 : ℂ) else 0) := by
      have hset : X.filter (fun x =>
            x.1.val % p ^ (a - s - 1) = g
            ∧ x.2.val % q ^ (b - 1) = h
            ∧ x.2.val / q ^ (b - 1) = l)
          = (F l).filter (· ∈ X) := by
        ext z
        simp only [hFdef, Finset.mem_filter, Finset.mem_univ,
          true_and]
        tauto
      rw [hset, Finset.sum_boole]
    rw [hcard, Finset.mul_sum, ← hsum]
    apply Finset.sum_congr rfl
    intro ξ _
    rw [hSdef]
    simp only []
    rw [Finset.mul_sum]
  -- It suffices to compare the two inversion sums termwise;
  -- first factor `S`.
  have hFfact : ∀ l : ℕ, l < q →
      F l = (Finset.univ.filter
          (fun z1 : ZMod (p ^ a) =>
            z1.val % p ^ (a - s - 1) = g))
        ×ˢ {(((h + l * q ^ (b - 1) : ℕ)) : ZMod (q ^ b))} := by
    intro l hl
    ext z
    simp only [hFdef, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_product, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, ?_⟩
      have hval : z.2.val = h + l * q ^ (b - 1) := by
        have hdecomp := Nat.div_add_mod z.2.val (q ^ (b - 1))
        rw [h3, h2, Nat.mul_comm (q ^ (b - 1)) l] at hdecomp
        omega
      rw [← ZMod.natCast_zmod_val z.2, hval]
    · rintro ⟨h1, h2eq⟩
      have hlt : h + l * q ^ (b - 1) < q ^ b := by
        have hqb : q ^ b = q * q ^ (b - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hb]
        nlinarith [hh, hl, pow_pos hq.pos (b - 1)]
      have hval : (((h + l * q ^ (b - 1) : ℕ)) :
          ZMod (q ^ b)).val = h + l * q ^ (b - 1) :=
        ZMod.val_natCast_of_lt hlt
      refine ⟨h1, ?_, ?_⟩
      · rw [h2eq, hval, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hh]
      · rw [h2eq, hval,
          Nat.add_mul_div_right _ _ (pow_pos hq.pos _),
          Nat.div_eq_of_lt hh, zero_add]
  have hSfact : ∀ l : ℕ, l < q →
      ∀ ξ : ZMod (p ^ a) × ZMod (q ^ b),
        S l ξ = (∑ z1 ∈ Finset.univ.filter
            (fun z1 : ZMod (p ^ a) =>
              z1.val % p ^ (a - s - 1) = g),
            ZMod.stdAddChar ((-z1) * ξ.1))
          * ZMod.stdAddChar
            ((-(((h + l * q ^ (b - 1) : ℕ)) : ZMod (q ^ b)))
              * ξ.2) := by
    intro l hl ξ
    rw [hSdef]
    simp only []
    rw [hFfact l hl, Finset.sum_product]
    simp only [Finset.sum_singleton]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro z1 _
    rfl
  -- Termwise comparison.
  have hterm : ∀ ξ : ZMod (p ^ a) × ZMod (q ^ b),
      Paqbr83C3.fourier2 X ξ * S k ξ
        = Paqbr83C3.fourier2 X ξ * S k' ξ := by
    intro ξ
    obtain ⟨s', u, hs'le, hu, hξ1⟩ :
        ∃ s' u : ℕ, s' ≤ a ∧ Nat.Coprime u p ∧
          ξ.1 = (((p ^ (a - s') * u : ℕ)) : ZMod (p ^ a)) := by
      by_cases h1 : ξ.1 = 0
      · refine ⟨0, 1, Nat.zero_le a, Nat.coprime_one_left p, ?_⟩
        rw [h1]
        simp
      · obtain ⟨s', u, -, hs'le, hu, hξ1⟩ :=
          Paqbr86C1.exists_level_repr86C1 hp h1
        exact ⟨s', u, hs'le, hu, hξ1⟩
    obtain ⟨t, v, htle, hv, hξ2⟩ :
        ∃ t v : ℕ, t ≤ b ∧ Nat.Coprime v q ∧
          ξ.2 = (((q ^ (b - t) * v : ℕ)) : ZMod (q ^ b)) := by
      by_cases h2 : ξ.2 = 0
      · refine ⟨0, 1, Nat.zero_le b, Nat.coprime_one_left q, ?_⟩
        rw [h2]
        simp
      · obtain ⟨t, v, -, htle, hv, hξ2⟩ :=
          Paqbr86C1.exists_level_repr86C1 hq h2
        exact ⟨t, v, htle, hv, hξ2⟩
    by_cases hs' : a - s ≤ s'
    · -- The `p`-fiber character sum vanishes (geometric sum).
      have hT : (∑ z1 ∈ Finset.univ.filter
            (fun z1 : ZMod (p ^ a) =>
              z1.val % p ^ (a - s - 1) = g),
            ZMod.stdAddChar ((-z1) * ξ.1)) = 0 := by
        have hfiber : (Finset.univ.filter
              (fun z1 : ZMod (p ^ a) =>
                z1.val % p ^ (a - s - 1) = g))
            = (Finset.range (p ^ (s + 1))).image
              (fun j => (((g + j * p ^ (a - s - 1) : ℕ)) :
                ZMod (p ^ a))) := by
          ext z1
          simp only [Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_image, Finset.mem_range]
          constructor
          · intro hz1
            refine ⟨z1.val / p ^ (a - s - 1), ?_, ?_⟩
            · apply Nat.div_lt_of_lt_mul
              have hpa : p ^ (a - s - 1) * p ^ (s + 1)
                  = p ^ a := by
                rw [← pow_add]
                congr 1
                omega
              rw [hpa]
              exact ZMod.val_lt z1
            · have hval : z1.val
                  = g + (z1.val / p ^ (a - s - 1))
                    * p ^ (a - s - 1) := by
                have hdecomp := Nat.div_add_mod z1.val
                  (p ^ (a - s - 1))
                rw [hz1, Nat.mul_comm (p ^ (a - s - 1))]
                  at hdecomp
                omega
              rw [← hval, ZMod.natCast_zmod_val]
          · rintro ⟨j, hj, rfl⟩
            have hlt : g + j * p ^ (a - s - 1) < p ^ a := by
              have hpa : p ^ (a - s - 1) * p ^ (s + 1)
                  = p ^ a := by
                rw [← pow_add]
                congr 1
                omega
              nlinarith [hg, hj, pow_pos hp.pos (a - s - 1),
                hpa]
            rw [ZMod.val_natCast_of_lt hlt,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hg]
        have hinj : Set.InjOn
            (fun j => (((g + j * p ^ (a - s - 1) : ℕ)) :
              ZMod (p ^ a)))
            (Finset.range (p ^ (s + 1))) := by
          intro j hj j' hj' heq
          simp only [Finset.coe_range, Set.mem_Iio] at hj hj'
          have hlt : ∀ l : ℕ, l < p ^ (s + 1) →
              g + l * p ^ (a - s - 1) < p ^ a := by
            intro l hl
            have hpa : p ^ (a - s - 1) * p ^ (s + 1)
                = p ^ a := by
              rw [← pow_add]
              congr 1
              omega
            nlinarith [hg, hl, pow_pos hp.pos (a - s - 1), hpa]
          have hval := congrArg ZMod.val heq
          rw [ZMod.val_natCast_of_lt (hlt j hj),
            ZMod.val_natCast_of_lt (hlt j' hj')] at hval
          have hpos := pow_pos hp.pos (a - s - 1)
          have hmul : j * p ^ (a - s - 1)
              = j' * p ^ (a - s - 1) := by omega
          exact Nat.mul_right_cancel hpos hmul
        rw [hfiber, Finset.sum_image hinj]
        -- Each term is `C * ω^j`.
        set ω : ℂ := ZMod.stdAddChar
          (-(((p ^ (a - s - 1) : ℕ)) : ZMod (p ^ a)) * ξ.1)
          with hωdef
        have htermj : ∀ j : ℕ,
            ZMod.stdAddChar
                ((-(((g + j * p ^ (a - s - 1) : ℕ)) :
                  ZMod (p ^ a))) * ξ.1)
              = ZMod.stdAddChar
                  ((-(((g : ℕ)) : ZMod (p ^ a))) * ξ.1)
                * ω ^ j := by
          intro j
          have harg : (-(((g + j * p ^ (a - s - 1) : ℕ)) :
                ZMod (p ^ a))) * ξ.1
              = (-(((g : ℕ)) : ZMod (p ^ a))) * ξ.1
                + j • (-(((p ^ (a - s - 1) : ℕ)) :
                    ZMod (p ^ a)) * ξ.1) := by
            rw [nsmul_eq_mul]
            push_cast
            ring
          rw [harg, AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow]
        rw [Finset.sum_congr rfl (fun j _ => htermj j),
          ← Finset.mul_sum]
        -- `ω ≠ 1` and `ω^(p^(s+1)) = 1`, so the geometric
        -- sum vanishes.
        have hyne : (-(((p ^ (a - s - 1) : ℕ)) :
            ZMod (p ^ a)) * ξ.1) ≠ 0 := by
          intro hy
          have hprod : (((p ^ ((a - s - 1) + (a - s')) * u :
              ℕ)) : ZMod (p ^ a)) = 0 := by
            have h1 : (((p ^ (a - s - 1) : ℕ)) : ZMod (p ^ a))
                * ξ.1
                = (((p ^ ((a - s - 1) + (a - s')) * u : ℕ)) :
                  ZMod (p ^ a)) := by
              rw [hξ1, ← Nat.cast_mul]
              congr 1
              rw [pow_add]
              ring
            have h2 : (((p ^ (a - s - 1) : ℕ)) : ZMod (p ^ a))
                * ξ.1 = 0 := by
              have := congrArg Neg.neg hy
              simpa using this
            rw [h1] at h2
            exact h2
          have hdvd : p ^ a ∣ p ^ ((a - s - 1) + (a - s')) * u :=
            (CharP.cast_eq_zero_iff (ZMod (p ^ a)) (p ^ a) _).mp
              hprod
          set e := (a - s - 1) + (a - s') with hedef
          have he : e < a := by omega
          have hsplit : p ^ a = p ^ e * p ^ (a - e) := by
            rw [← pow_add, Nat.add_sub_cancel' he.le]
          rw [hsplit] at hdvd
          have hdvd' : p ^ (a - e) ∣ u :=
            (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos e)).mp hdvd
          have hppow : p ∣ p ^ (a - e) := by
            have h1 := pow_dvd_pow p (show 1 ≤ a - e by omega)
            rwa [pow_one] at h1
          have hpu : p ∣ u := dvd_trans hppow hdvd'
          have : p ∣ Nat.gcd u p := Nat.dvd_gcd hpu dvd_rfl
          rw [hu] at this
          exact hp.not_dvd_one this
        have hωne : ω ≠ 1 := by
          intro hω
          apply hyne
          have hpow : (ZMod.stdAddChar (1 : ZMod (p ^ a)))
              ^ (-(((p ^ (a - s - 1) : ℕ)) : ZMod (p ^ a))
                * ξ.1).val = 1 := by
            rw [← Paqbr84C1.stdAddChar_eq_pow_val]
            exact hω
          have hdvd : p ^ a ∣
              (-(((p ^ (a - s - 1) : ℕ)) : ZMod (p ^ a))
                * ξ.1).val :=
            (Paqbr84C1.isPrimitiveRoot_stdAddChar_one
              (N := p ^ a)).pow_eq_one_iff_dvd _ |>.mp hpow
          have hval0 : (-(((p ^ (a - s - 1) : ℕ)) :
              ZMod (p ^ a)) * ξ.1).val = 0 :=
            Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt _)
          rw [← ZMod.natCast_zmod_val
            (-(((p ^ (a - s - 1) : ℕ)) : ZMod (p ^ a))
              * ξ.1), hval0]
          simp
        have hωpow : ω ^ (p ^ (s + 1)) = 1 := by
          rw [hωdef, ← AddChar.map_nsmul_eq_pow]
          have harg : p ^ (s + 1) •
                (-(((p ^ (a - s - 1) : ℕ)) : ZMod (p ^ a))
                  * ξ.1) = 0 := by
            have hcast : (((p ^ (s + 1) *
                (p ^ (a - s - 1) * (p ^ (a - s') * u)) : ℕ)) :
                ZMod (p ^ a)) = 0 := by
              apply (CharP.cast_eq_zero_iff (ZMod (p ^ a))
                (p ^ a) _).mpr
              have hre : p ^ (s + 1) *
                    (p ^ (a - s - 1) * (p ^ (a - s') * u))
                  = p ^ ((s + 1) + (a - s - 1) + (a - s')) * u := by
                rw [pow_add, pow_add]
                ring
              rw [hre]
              exact dvd_mul_of_dvd_left
                (pow_dvd_pow p (by omega)) u
            rw [nsmul_eq_mul, hξ1]
            have h1 : (((p ^ (s + 1) : ℕ)) : ZMod (p ^ a)) *
                  (-(((p ^ (a - s - 1) : ℕ)) : ZMod (p ^ a)) *
                    (((p ^ (a - s') * u : ℕ)) : ZMod (p ^ a)))
                = -(((p ^ (s + 1) *
                    (p ^ (a - s - 1) * (p ^ (a - s') * u)) :
                    ℕ)) : ZMod (p ^ a)) := by
              push_cast
              ring
            rw [h1, hcast, neg_zero]
          rw [harg, AddChar.map_zero_eq_one]
        have hgeom := geom_sum_mul ω (p ^ (s + 1))
        rw [hωpow] at hgeom
        have hsum0 : (∑ j ∈ Finset.range (p ^ (s + 1)),
            ω ^ j) = 0 := by
          rcases mul_eq_zero.mp (by
            rw [hgeom, sub_self]) with h | h
          · exact h
          · exfalso
            exact hωne (eq_of_sub_eq_zero h)
        rw [hsum0, mul_zero]
      rw [hSfact k hk ξ, hSfact k' hk' ξ, hT, zero_mul,
        zero_mul]
    · -- Now `s' < a - s`.
      by_cases ht : t = b
      · -- Fourier value vanishes by hypothesis.
        have hfourier : Paqbr83C3.fourier2 X ξ = 0 := by
          have hξeq : ξ = ((((p ^ (a - s') * u : ℕ)) :
                ZMod (p ^ a)),
              (((q ^ (b - b) * v : ℕ)) : ZMod (q ^ b))) :=
            Prod.ext hξ1 (by rw [hξ2, ht])
          rw [hξeq]
          exact (Paqbr87A2.mask87_eq_zero_iff_unit87 hp hq hpq
            ha hb X s' b u v hu hv).mp
            (hzero s' (by omega))
        rw [hfourier, zero_mul, zero_mul]
      · -- `t < b`: fiber character independent of child index.
        have hchar : ∀ l : ℕ,
            ZMod.stdAddChar
                ((-(((h + l * q ^ (b - 1) : ℕ)) :
                  ZMod (q ^ b))) * ξ.2)
              = ZMod.stdAddChar
                  ((-(((h : ℕ)) : ZMod (q ^ b))) * ξ.2) := by
          intro l
          congr 1
          have hzero1 : (((l * q ^ (b - 1) : ℕ)) :
              ZMod (q ^ b)) * ξ.2 = 0 := by
            have hcast : (((l * q ^ (b - 1) *
                (q ^ (b - t) * v) : ℕ)) : ZMod (q ^ b)) = 0 := by
              apply (CharP.cast_eq_zero_iff (ZMod (q ^ b))
                (q ^ b) _).mpr
              have hre : l * q ^ (b - 1) * (q ^ (b - t) * v)
                  = q ^ ((b - 1) + (b - t)) * (l * v) := by
                rw [pow_add]
                ring
              rw [hre]
              exact dvd_mul_of_dvd_left
                (pow_dvd_pow q (by omega)) (l * v)
            rw [hξ2]
            have h1 : (((l * q ^ (b - 1) : ℕ)) : ZMod (q ^ b)) *
                  (((q ^ (b - t) * v : ℕ)) : ZMod (q ^ b))
                = (((l * q ^ (b - 1) * (q ^ (b - t) * v) :
                    ℕ)) : ZMod (q ^ b)) := by
              push_cast
              ring
            rw [h1, hcast]
          have harg : (-(((h + l * q ^ (b - 1) : ℕ)) :
                ZMod (q ^ b))) * ξ.2
              = (-(((h : ℕ)) : ZMod (q ^ b))) * ξ.2
                - (((l * q ^ (b - 1) : ℕ)) : ZMod (q ^ b))
                  * ξ.2 := by
            push_cast
            ring
          rw [harg, hzero1, sub_zero]
        rw [hSfact k hk ξ, hSfact k' hk' ξ, hchar k, hchar k']
  -- Cancel `N` and the cast.
  have hN : ((p : ℂ) ^ a * (q : ℂ) ^ b) ≠ 0 :=
    mul_ne_zero (pow_ne_zero a (by exact_mod_cast hp.pos.ne'))
      (pow_ne_zero b (by exact_mod_cast hq.pos.ne'))
  have heq := hcount k
  have heq' := hcount k'
  rw [Finset.sum_congr rfl (fun ξ _ => hterm ξ)] at heq
  rw [← heq'] at heq
  have hcast := mul_left_cancel₀ hN heq
  exact_mod_cast hcast


/-- **Lemma 10.2, equidistribution production, `p`-axis**
(axis swap of `equidistQ_of_mask_zeros89`): if
`mask87 X a t' = 0` for every `t' < b - t` (his
`X(ζ_{N/q^j}) = 0` for all `j > t`, i.e. `t ≥ m_q(X)`),
then `q^(t+1) · X` is a union of `p`-cycles as a multiset,
in the 88A1 count form `EquidistP88A1 X t`. -/
theorem equidistP_of_mask_zeros89 {p q a b t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (ht : t < b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hzero : ∀ t' : ℕ, t' < b - t →
      Paqbr87A2.mask87 X a t' = 0) :
    Paqbr88A1.EquidistP88A1 X t := by
  have hswap := equidistQ_of_mask_zeros89 hq hp (Ne.symm hpq)
    hb ha ht (X := Paqbr86B1.swapSet86B1 X)
    (fun t' ht' => by
      rw [Paqbr88A1.mask87_swapSet88A1]
      exact hzero t' ht')
  intro h g l l' hl hl'
  have hcard : ∀ l : ℕ,
      ((Paqbr86B1.swapSet86B1 X).filter (fun x =>
          x.1.val % q ^ (b - t - 1) = h
          ∧ x.2.val % p ^ (a - 1) = g
          ∧ x.2.val / p ^ (a - 1) = l)).card
        = (X.filter (fun x =>
            x.2.val % q ^ (b - t - 1) = h
            ∧ x.1.val % p ^ (a - 1) = g
            ∧ x.1.val / p ^ (a - 1) = l)).card := by
    intro l
    rw [Paqbr86B1.swapSet86B1, Finset.filter_image]
    exact Finset.card_image_of_injective _ Prod.swap_injective
  rw [← hcard l, ← hcard l']
  exact hswap h g l l' hl hl'

/-! ## Proposition 10.4 mixed zeros, produced -/

/-- **Proposition 10.4, first mixed zero, produced**: if
`(X, Y)` is spectral, `s < a`, `mask87 X (a - s) b ≠ 0`
and `mask87 X s' b = 0` for all `s' < a - s` (so
`s = m_p(X)` in Malikiosis's notation), then
`mask87 Y (s + 1) 1 = 0`, i.e. `Y(ζ_{p^(s+1) q}) = 0`.
Via Lemma 10.2 equidistribution production above and
88A1 Lemma 5.6; no difference-existence input is assumed. -/
theorem prop104_mixed_zero_p89 {p q a b s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {X Y : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (h : Paqbr83C3.SpectralPair2 X Y) (hs : s < a)
    (hne : Paqbr87A2.mask87 X (a - s) b ≠ 0)
    (hzero : ∀ s' : ℕ, s' < a - s →
      Paqbr87A2.mask87 X s' b = 0) :
    Paqbr87A2.mask87 Y (s + 1) 1 = 0 :=
  Paqbr88A1.lemma56_mask87_eq_zero88A1 hp hq hpq hs hb h hne
    (equidistQ_of_mask_zeros89 hp hq hpq ha hb hs hzero)

/-- **Proposition 10.4, second mixed zero, produced**:
symmetrically, `t = m_q(X)` gives
`mask87 Y 1 (t + 1) = 0`, i.e. `Y(ζ_{p q^(t+1)}) = 0`. -/
theorem prop104_mixed_zero_q89 {p q a b t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {X Y : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (h : Paqbr83C3.SpectralPair2 X Y) (ht : t < b)
    (hne : Paqbr87A2.mask87 X a (b - t) ≠ 0)
    (hzero : ∀ t' : ℕ, t' < b - t →
      Paqbr87A2.mask87 X a t' = 0) :
    Paqbr87A2.mask87 Y 1 (t + 1) = 0 :=
  Paqbr88A1.lemma56_mask87_eq_zero_swap88A1 hp hq hpq ht ha
    h hne
    (equidistP_of_mask_zeros89 hp hq hpq ha hb ht hzero)

/-! ## `m_q(B)` existence and `hMalikiosis88` assembly -/

/-- **`m_q(B)` existence in mask form**: if `B` is not
exclusively a union of `p`-cycles (Corollary 10.8 input)
and `B[p^a] = 0`, then `mqB = m_q(B)` exists with
`mqB < b`, `mask87 B a (b - mqB) ≠ 0` and maximality
above `mqB`.  Symmetric to 87A2 `exists_m87`, via 88A3's
Lemma 10.2 mask criterion. -/
theorem exists_mq89 {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hBp : ¬ Paqbr87A2.pCycleUnion87 B)
    (hBpa : Paqbr87A2.mask87 B a 0 = 0) :
    ∃ mqB : ℕ, mqB < b
      ∧ Paqbr87A2.mask87 B a (b - mqB) ≠ 0
      ∧ ∀ j : ℕ, mqB < j → j ≤ b →
          Paqbr87A2.mask87 B a (b - j) = 0 := by
  classical
  obtain ⟨t, htb, htne⟩ :=
    (Paqbr88A3.not_pCycleUnion87_iff_exists_mask_ne_zero88A3
      hp hq hpq ha hb).mp hBp
  set S : Finset ℕ := (Finset.range (b + 1)).filter
    (fun j => Paqbr87A2.mask87 B a (b - j) ≠ 0) with hSdef
  have hSne : S.Nonempty := by
    refine ⟨b - t, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    rwa [Nat.sub_sub_self htb]
  have hmem : S.max' hSne ≤ b
      ∧ Paqbr87A2.mask87 B a (b - S.max' hSne) ≠ 0 := by
    have h1 := Finset.mem_filter.mp (Finset.max'_mem S hSne)
    exact ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp h1.1), h1.2⟩
  refine ⟨S.max' hSne, ?_, hmem.2, ?_⟩
  · rcases eq_or_lt_of_le hmem.1 with heq | hlt
    · exfalso
      apply hmem.2
      have hsub : b - S.max' hSne = 0 := by omega
      rw [hsub]
      exact hBpa
    · exact hlt
  · intro j hmj hjb
    by_contra hne
    have hjS : j ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hne⟩
    have hle := Finset.le_max' S j hjS
    omega

/-- **`Malikiosis103_10487` from strictly smaller inputs**
(the `hMalikiosis88` conclusion at one instance): from
the exact `hMalikiosis88` tail data for `m = m_p(B)`,
the Lemma 10.3 comparison (10.4) `hcomp`, Proposition
10.4's pure full zeros `hBqb`/`hBpa`, and
`¬ pCycleUnion87 B` (Corollary 10.8), some `mqB` makes
`Malikiosis103_10487 A B m mqB` hold.  Both Proposition
10.4 mixed zeros are derived here (Lemma 10.2 production
+ Lemma 5.6), not assumed: this eliminates the
`h56p`/`h56q` difference inputs of 88A3's assembly. -/
theorem malikiosis103_104_of_inputs89 {p q a b m : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (h : Paqbr83C3.SpectralPair2 A B)
    (hm : m < a)
    (hmne : Paqbr87A2.mask87 B (a - m) b ≠ 0)
    (hmmax : ∀ j : ℕ, m < j → j ≤ a →
      Paqbr87A2.mask87 B (a - j) b = 0)
    (hcomp : ∀ x : ℕ, x ≤ m →
      (Paqbr87A2.mask87 B (a - x) b = 0
        ↔ Paqbr87A2.mask87 A (x + 1) 0 = 0))
    (hBqb : Paqbr87A2.mask87 B 0 b = 0)
    (hBpa : Paqbr87A2.mask87 B a 0 = 0)
    (hBp : ¬ Paqbr87A2.pCycleUnion87 B) :
    ∃ mqB : ℕ, Paqbr87A2.Malikiosis103_10487 A B m mqB := by
  obtain ⟨mqB, hmq_lt, hmq_ne, hmq_max⟩ :=
    exists_mq89 hp hq hpq ha hb hBp hBpa
  refine ⟨mqB, hcomp, hBqb, hBpa, ?_, ?_⟩
  · exact prop104_mixed_zero_p89 hp hq hpq ha hb h.symm hm
      hmne (fun s' hs' => by
        have h1 := hmmax (a - s') (by omega) (by omega)
        rwa [Nat.sub_sub_self (show s' ≤ a by omega)] at h1)
  · exact prop104_mixed_zero_q89 hp hq hpq ha hb h.symm
      hmq_lt hmq_ne (fun t' ht' => by
        have h1 := hmq_max (b - t') (by omega) (by omega)
        rwa [Nat.sub_sub_self (show t' ≤ b by omega)] at h1)


/-! ## Theorem 10.9 assembly at the maximal counterexample -/

/-- **Absorption-freeness at the maximal counterexample,
derived outright** (Theorem 10.9(4), the `AbsFreeP A`
component of 88C3's `hThm109_88`): under the exact
`hThm109_88` antecedent data (spectral, nonempty,
nontiling, maximum cardinality among nontiling spectral
sets), both shores are absorption-free.  Via 88A2
`absorptionFree_of_maximal88` (Lemma 9.6 extension +
maximality); the smaller-modulus tiling hypothesis of
`hThm109_88` is not needed for this component. -/
theorem absorptionFree_of_maximal_counterexample89
    {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B) (hA : A.Nonempty)
    (hnotile : ¬ ∃ D, Paqbr82D2.TilesWith A D)
    (hmax : ∀ X : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
      X.Nonempty → (∃ Y, Paqbr83C3.SpectralPair2 X Y)
        → (¬ ∃ D, Paqbr82D2.TilesWith X D) → X.card ≤ A.card) :
    Paqbr87A1.AbsorptionFree2 A
      ∧ Paqbr87A1.AbsorptionFree2 B :=
  Paqbr88A2.absorptionFree_of_maximal88 hp hq (ne_of_lt hpq)
    ha hb hspec hA hnotile
    (fun A' B' hspec' hA' hnotile' =>
      hmax A' hA' ⟨B', hspec'⟩ hnotile')

/-- **Theorem 10.9 conclusion assembled** (exact
`hThm109_88` consequent at one maximal counterexample):
the `AbsFreeP A` component is derived above; the other
four components are exactly the remaining named inputs
— `¬ qCycleUnion87 B` (Corollary 10.8), `B[q^b] = 0`,
`A[p] = 0`, `A[q] = 0` (Theorem 10.9(i) pure zeros,
Proposition 8.2/8.4 route) — taken as literal
hypotheses, not proved here. -/
theorem thm109_of_inputs89 {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B) (hA : A.Nonempty)
    (hnotile : ¬ ∃ D, Paqbr82D2.TilesWith A D)
    (hmax : ∀ X : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
      X.Nonempty → (∃ Y, Paqbr83C3.SpectralPair2 X Y)
        → (¬ ∃ D, Paqbr82D2.TilesWith X D) → X.card ≤ A.card)
    (hBq : ¬ Paqbr87A2.qCycleUnion87 B)
    (hBqb : Paqbr87A2.mask87 B 0 b = 0)
    (hAp : Paqbr87A2.mask87 A 1 0 = 0)
    (hAq : Paqbr87A2.mask87 A 0 1 = 0) :
    ¬ Paqbr87A2.qCycleUnion87 B
      ∧ Paqbr87A2.mask87 B 0 b = 0
      ∧ Paqbr87A2.mask87 A 1 0 = 0
      ∧ Paqbr87A2.mask87 A 0 1 = 0
      ∧ Paqbr87A1.AbsFreeP A :=
  ⟨hBq, hBqb, hAp, hAq,
    (absorptionFree_of_maximal_counterexample89 hp hq hpq
      ha hb hspec hA hnotile hmax).1.1⟩

/-- **Mate maximality assembled** (Theorem 10.9(5) for
the mate): at the maximal counterexample, *if* the mate
`B` is nontiling (Corollary 10.7, literal hypothesis —
not proved here) then `B` is itself maximum-cardinality
nontiling spectral, with `B` nonempty derived from the
spectral pair.  Via 87A1 `mate_maximal_of_nontiling87A1`. -/
theorem mate_maximal_of_nontiling89 {p q a b : ℕ}
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B) (hA : A.Nonempty)
    (hmax : ∀ X : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
      X.Nonempty → (∃ Y, Paqbr83C3.SpectralPair2 X Y)
        → (¬ ∃ D, Paqbr82D2.TilesWith X D) → X.card ≤ A.card)
    (hBnotile : ¬ ∃ D, Paqbr82D2.TilesWith B D) :
    (∀ X : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
      X.Nonempty → (∃ Y, Paqbr83C3.SpectralPair2 X Y)
        → (¬ ∃ D, Paqbr82D2.TilesWith X D) → X.card ≤ B.card)
      ∧ B.Nonempty ∧ (∃ Y, Paqbr83C3.SpectralPair2 B Y)
      ∧ ¬ ∃ D, Paqbr82D2.TilesWith B D := by
  have hB : B.Nonempty := by
    rw [← Finset.card_pos, ← hspec.1, Finset.card_pos]
    exact hA
  exact Paqbr87A1.mate_maximal_of_nontiling87A1 hspec hmax
    hB hBnotile

/-! ## Quantified reductions of the two 88C3 residuals

The conclusions below are verbatim the `hThm109_88` /
`hMalikiosis88` hypothesis types of `PaqbrBatch88C3`
(lines 283–344); the hypotheses are the remaining named
inputs quantified over the same maximal-counterexample
antecedent.  These are reductions, not proofs of the
residuals. -/

/-- **`hThm109_88` reduced** to its four non-absorption
components at maximal counterexamples: given those
(Corollary 10.8 + Theorem 10.9(i) pure zeros) quantified
over the exact antecedent, the full `hThm109_88`
statement follows, `AbsFreeP A` being derived. -/
theorem hThm10988_of_inputs89
    (hinputs : ∀ p q a b : ℕ, p.Prime → q.Prime → p < q →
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
        ¬ Paqbr87A2.qCycleUnion87 B
          ∧ Paqbr87A2.mask87 B 0 b = 0
          ∧ Paqbr87A2.mask87 A 1 0 = 0
          ∧ Paqbr87A2.mask87 A 0 1 = 0) :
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
        ¬ Paqbr87A2.qCycleUnion87 B
          ∧ Paqbr87A2.mask87 B 0 b = 0
          ∧ Paqbr87A2.mask87 A 1 0 = 0
          ∧ Paqbr87A2.mask87 A 0 1 = 0
          ∧ Paqbr87A1.AbsFreeP A := by
  intro p q a b hp hq hpq ha hb _ _ A B hspec hA hnotile
    hmax hmin
  obtain ⟨hBq, hBqb, hAp, hAq⟩ :=
    hinputs p q a b hp hq hpq ha hb A B hspec hA hnotile
      hmax hmin
  exact thm109_of_inputs89 hp hq hpq ha hb hspec hA hnotile
    hmax hBq hBqb hAp hAq

/-- **`hMalikiosis88` reduced** to the Lemma 10.3
comparison (10.4) and Proposition 10.4's pure full zeros
plus `¬ pCycleUnion87 B`, quantified over the exact
maximal-counterexample antecedent: given those, the full
`hMalikiosis88` statement follows, both Proposition
10.4 mixed zeros and `m_q(B)` being derived here. -/
theorem hMalikiosis88_of_inputs89
    (hcomp88 : ∀ p q a b : ℕ, p.Prime → q.Prime → p < q →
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
        ∀ m : ℕ, m < a →
          Paqbr87A2.mask87 B (a - m) b ≠ 0 →
          (∀ j : ℕ, m < j → j ≤ a →
            Paqbr87A2.mask87 B (a - j) b = 0) →
          ∀ x : ℕ, x ≤ m →
            (Paqbr87A2.mask87 B (a - x) b = 0
              ↔ Paqbr87A2.mask87 A (x + 1) 0 = 0))
    (hpure88 : ∀ p q a b : ℕ, p.Prime → q.Prime → p < q →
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
        Paqbr87A2.mask87 B 0 b = 0
          ∧ Paqbr87A2.mask87 B a 0 = 0
          ∧ ¬ Paqbr87A2.pCycleUnion87 B) :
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
        ∀ m : ℕ, m < a →
          Paqbr87A2.mask87 B (a - m) b ≠ 0 →
          (∀ j : ℕ, m < j → j ≤ a →
            Paqbr87A2.mask87 B (a - j) b = 0) →
          ∃ mqB : ℕ, Paqbr87A2.Malikiosis103_10487 A B m mqB := by
  intro p q a b hp hq hpq ha hb _ _ A B hspec hA hnotile
    hmax hmin m hm hmne hmmax
  obtain ⟨hBqb, hBpa, hBp⟩ :=
    hpure88 p q a b hp hq hpq ha hb A B hspec hA hnotile
      hmax hmin
  exact malikiosis103_104_of_inputs89 hp hq (ne_of_lt hpq)
    ha hb hspec hm hmne hmmax
    (hcomp88 p q a b hp hq hpq ha hb A B hspec hA hnotile
      hmax hmin m hm hmne hmmax)
    hBqb hBpa hBp

/-! ## Regression (`p = 2` genuinely called) -/

/-- Regression at `p = 2, q = 3`:
(1) Lemma 10.2 production on the `q`-cycle
`X = {(0,0), (0,1), (0,2)} ⊆ ZMod (2^2) × ZMod (3^1)` at
`s = 0` (mask zeros from the cycle union), giving
`EquidistQ88A1 X 0` and the fiber-count equality at
`(g, h, k, k') = (0, 0, 0, 2)`;
(2) symmetric production on the `p`-cycle
`{(0,0), (2,0)}` at `t = 0`, giving `EquidistP88A1`;
(3) Proposition 10.4 mixed zero genuinely called at
`(2, 3, a = 2, b = 1, s = 0)` conditional on a spectral
pair and the `m_p` mask data;
(4) `m_q` existence genuinely called at `p = 2`;
(5) Theorem 10.9 assembly genuinely called at `p = 2`,
arbitrary exponents, conditional on the maximal
counterexample data and the four remaining inputs. -/
theorem regression89 :
    Paqbr88A1.EquidistQ88A1
        ({(0, 0), (0, 1), (0, 2)} :
          Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))) 0
      ∧ (({(0, 0), (0, 1), (0, 2)} :
            Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))).filter
            (fun x => x.1.val % 2 ^ (2 - 0 - 1) = 0
              ∧ x.2.val % 3 ^ (1 - 1) = 0
              ∧ x.2.val / 3 ^ (1 - 1) = 0)).card
          = (({(0, 0), (0, 1), (0, 2)} :
              Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))).filter
              (fun x => x.1.val % 2 ^ (2 - 0 - 1) = 0
                ∧ x.2.val % 3 ^ (1 - 1) = 0
                ∧ x.2.val / 3 ^ (1 - 1) = 2)).card
      ∧ Paqbr88A1.EquidistP88A1
          ({(0, 0), (2, 0)} :
            Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))) 0
      ∧ (∀ X Y : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1)),
          Paqbr83C3.SpectralPair2 X Y
          → Paqbr87A2.mask87 X (2 - 0) 1 ≠ 0
          → (∀ s' : ℕ, s' < 2 - 0 →
              Paqbr87A2.mask87 X s' 1 = 0)
          → Paqbr87A2.mask87 Y (0 + 1) 1 = 0)
      ∧ (∀ B : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1)),
          ¬ Paqbr87A2.pCycleUnion87 B
          → Paqbr87A2.mask87 B 2 0 = 0
          → ∃ mqB : ℕ, mqB < 1
              ∧ Paqbr87A2.mask87 B 2 (1 - mqB) ≠ 0
              ∧ ∀ j : ℕ, mqB < j → j ≤ 1 →
                  Paqbr87A2.mask87 B 2 (1 - j) = 0)
      ∧ (∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
          ∀ [NeZero (2 ^ a)] [NeZero (3 ^ b)],
          ∀ A B : Finset (ZMod (2 ^ a) × ZMod (3 ^ b)),
            Paqbr83C3.SpectralPair2 A B → A.Nonempty →
            (¬ ∃ D, Paqbr82D2.TilesWith A D) →
            (∀ X : Finset (ZMod (2 ^ a) × ZMod (3 ^ b)),
              X.Nonempty →
              (∃ Y, Paqbr83C3.SpectralPair2 X Y) →
              (¬ ∃ D, Paqbr82D2.TilesWith X D) →
              X.card ≤ A.card) →
            ¬ Paqbr87A2.qCycleUnion87 B →
            Paqbr87A2.mask87 B 0 b = 0 →
            Paqbr87A2.mask87 A 1 0 = 0 →
            Paqbr87A2.mask87 A 0 1 = 0 →
            ¬ Paqbr87A2.qCycleUnion87 B
              ∧ Paqbr87A2.mask87 B 0 b = 0
              ∧ Paqbr87A2.mask87 A 1 0 = 0
              ∧ Paqbr87A2.mask87 A 0 1 = 0
              ∧ Paqbr87A1.AbsFreeP A) := by
  have hXq : Paqbr87A2.qCycleUnion87
      ({(0, 0), (0, 1), (0, 2)} :
        Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))) := by
    intro x
    obtain ⟨x1, x2⟩ := x
    fin_cases x1 <;> fin_cases x2 <;> decide
  have hXp : Paqbr87A2.pCycleUnion87
      ({(0, 0), (2, 0)} :
        Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))) := by
    intro x
    obtain ⟨x1, x2⟩ := x
    fin_cases x1 <;> fin_cases x2 <;> decide
  have heqQ := equidistQ_of_mask_zeros89 (s := 0) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
    (X := ({(0, 0), (0, 1), (0, 2)} :
      Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))))
    (fun s' _ =>
      Paqbr87A2.mask87_eq_zero_of_qCycleUnion87 (by norm_num)
        (by norm_num) hXq s')
  refine ⟨heqQ, heqQ 0 0 0 2 (by norm_num) (by norm_num),
    equidistP_of_mask_zeros89 (t := 0) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun t' _ =>
        Paqbr88A1.mask87_eq_zero_of_pCycleUnion88A1
          (by norm_num) (by norm_num) hXp t'),
    fun X Y hXY hne hzero =>
      prop104_mixed_zero_p89 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hXY
        (by norm_num) hne hzero,
    fun B hBp hBpa =>
      exists_mq89 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hBp hBpa,
    fun a b ha hb _ _ A B hspec hA hnotile hmax hBq hBqb
      hAp hAq =>
      thm109_of_inputs89 (by norm_num) (by norm_num)
        (by norm_num) ha hb hspec hA hnotile hmax hBq hBqb
        hAp hAq⟩

#check @equidistQ_of_mask_zeros89
#check @equidistP_of_mask_zeros89
#check @prop104_mixed_zero_p89
#check @prop104_mixed_zero_q89
#check @exists_mq89
#check @malikiosis103_104_of_inputs89
#check @absorptionFree_of_maximal_counterexample89
#check @thm109_of_inputs89
#check @mate_maximal_of_nontiling89
#check @hThm10988_of_inputs89
#check @hMalikiosis88_of_inputs89
#check @regression89

#print axioms equidistQ_of_mask_zeros89
#print axioms equidistP_of_mask_zeros89
#print axioms prop104_mixed_zero_p89
#print axioms prop104_mixed_zero_q89
#print axioms exists_mq89
#print axioms malikiosis103_104_of_inputs89
#print axioms absorptionFree_of_maximal_counterexample89
#print axioms thm109_of_inputs89
#print axioms mate_maximal_of_nontiling89
#print axioms hThm10988_of_inputs89
#print axioms hMalikiosis88_of_inputs89
#print axioms regression89

/-!
## Residuals restated (end of module)

Not proved here, and not assumed anywhere above except as
the literal named inputs of
`malikiosis103_104_of_inputs89` / `thm109_of_inputs89` /
`mate_maximal_of_nontiling89` and their quantified forms:

* Lemma 10.3 comparison (10.4) at the maximal
  counterexample (Lam–Leung forward step, reverse
  partition counting).
* Proposition 10.4 pure full zeros `B[q^b] = B[p^a] = 0`
  and Theorem 10.9(i) pure zeros `A[p] = A[q] = 0`,
  `B[q^b] = 0` (Proposition 8.2 primitivity /
  Proposition 8.4 exclusivity / Corollary 10.8 cycle
  content; equivalently the coset alternatives of 88A3's
  trichotomy at the maximal counterexample).
* `¬ qCycleUnion87 B` / `¬ pCycleUnion87 B`
  (Corollary 10.8) and mate nontiling (Corollary 10.7
  via Lemma 10.5 (wT1)); mate maximality is derived
  from mate nontiling here.
* Song–Wang Lemma 4.4 weight (`hWeight88`, other lines).

Derived outright here: Lemma 10.2 equidistribution
production (both axes), both Proposition 10.4 mixed
zeros from `m_p`/`m_q` mask data, `m_q(B)` existence
from `¬ pCycleUnion87 B` + `B[p^a] = 0`, and
absorption-freeness of both shores at the maximal
counterexample.  `hTwoPrimary'` / PAQBR remain
conditional on the residuals above.
-/

end Paqbr89A3
