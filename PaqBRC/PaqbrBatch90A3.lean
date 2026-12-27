module

public import Mathlib
public import PaqBRC.PaqbrBatch89A1
public import PaqBRC.PaqbrBatch89A2
public import PaqBRC.PaqbrBatch87A3

@[expose] public section

/-!
# Batch90 A3: B-shore pure full zeros `B[q^b] = B[p^a] = 0`

Dispatch: batch90 line A3 (only the B-shore part of 89E1's
`hPure89`).  Source: Malikiosis, arXiv:2005.05800,
Proposition 10.4 (pure part) and Theorem 10.9(3)/(10.8);
coordinates as in 87A2 (`mask87 X s t = X[p^s q^t]`).

## Route

Proposition 10.4's pure part for a shore `X` with spectrum
`Y` is proved in the source by rerunning the Lemma 10.3
reverse partition argument at the endpoint `y = m`
(`m_p(X) = m`, i.e. `mask87 X 0 b ≠ 0` in our coordinates
with the shores as in 89A1: `X = B`, `Y = A`).  That is
exactly what is formalised here, as an endpoint extension
of 89A1's machinery:

* `lamLeung_pure_diff90`: 89A1's R5 with `m < a` relaxed
  to `m ≤ a` (the proof only uses `x < m ≤ a`); at
  `m = a` the nonvanishing input is `mask87 B 0 b ≠ 0`.
* `qContained_terminal90`: terminal classes of the
  partition tree are contained in one residue class mod
  `q` (Malikiosis (10.6)), including the new endpoint
  level `t = a`: two points of `A` in one class mod `p^a`
  with different residues mod `q` differ by `(0, unit)`,
  forcing `mask87 B 0 b = 0` (Song--Wang (1.1)), contrary
  to the endpoint nonvanishing.
* `partition_aux_endpoint90` / `partition_endpoint90`:
  89A1's stopping-time partition run to level `y = a`
  instead of `y ≤ m < a`; no `mask87 A (a+1) 0 = 0` input
  is needed, the endpoint terminal case above replaces
  the equidistribution-at-`y` step.
* Counting (88A3 `counting_contradiction88A3`) then gives
  `mask87 B 0 b = 0`, and axis swap gives
  `mask87 B a 0 = 0`.

## Exact remaining input (NOT proved here)

The partition counting needs the thin pure zero of the
partitioned shore, `mask87 A 0 1 = 0` (resp.
`mask87 A 1 0 = 0` after swap) -- Malikiosis (10.1) for
the spectrum shore, i.e. the A-shore thin pure zeros of
`hPure89` (batch90 line A2).  Without it the `hPart`
shape is false (89A1 header counterexample).  It is
taken as an explicit literal hypothesis
(`hAp`/`hAq`, labelled A2 feed-in) in `pureB90`; it is
not assumed proved and no supply `Prop` is introduced.
Mate nontiling (line A1) is **not** needed for this
route: primitivity of both shores and `B.Nonempty` are
derived from the maximal-counterexample antecedent via
89A2 Proposition 8.2 (`primitive_of_minimal89`), and the
endpoint partition replaces the appeal to
`B ∈ F(N)`.  PAQBR is not claimed unconditional.
-/

namespace Paqbr90A3

open Finset

variable {p q a b : ℕ} [NeZero (p ^ a)] [NeZero (q ^ b)]

/-! ## R5 at the endpoint `m = a` -/

/-- **Lam--Leung pure difference, endpoint form**: 89A1
`lamLeung_pure_diff89A1` with `m < a` relaxed to `m ≤ a`.
At `m = a` this is the forward step of Proposition 10.4's
pure part: `mask87 B 0 b ≠ 0` and `mask87 B (a - x) b = 0`
(`x < a`) give a pure `p`-difference in `B` of exact
order `p^(x+1)`.  Proof is 89A1's, verbatim apart from
the relaxed bound (every use is `x < m ≤ a`). -/
theorem lamLeung_pure_diff90 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {B : Finset (ZMod (p ^ a) × ZMod (q ^ b))} {m x : ℕ}
    (hxm : x < m) (hma : m ≤ a)
    (hm_ne : Paqbr87A2.mask87 B (a - m) b ≠ 0)
    (hx0 : Paqbr87A2.mask87 B (a - x) b = 0) :
    ∃ y ∈ B, ∃ z ∈ B, y ≠ z ∧ ∃ u : ℕ, Nat.Coprime u p ∧
      z - y = (((p ^ (a - (x + 1)) * u : ℕ) : ZMod (p ^ a)), 0) := by
  classical
  set s := a - x with hsdef
  have hs1 : 1 ≤ s := by omega
  have hsa : s ≤ a := by omega
  -- First the residue form of the difference.
  obtain ⟨y, hy, z, hz, hz2, hagree, hdiff⟩ :
      ∃ y ∈ B, ∃ z ∈ B, z.2 = y.2
        ∧ z.1.val % p ^ (s - 1) = y.1.val % p ^ (s - 1)
        ∧ z.1.val % p ^ s ≠ y.1.val % p ^ s := by
    by_contra hpair
    push Not at hpair
    -- Lam–Leung table at levels `(s, b)`: the `q`-cycle
    -- part `β` vanishes in every fiber, else two children
    -- in one exact second coordinate give the pair.
    have hcell : ∀ G h j k k' : ℕ, G < p ^ (s - 1)
        → h < q ^ (b - 1) → j < p → k < q → k' < q →
        (B.filter (fun w => w.1.val % p ^ s
              = G + j * p ^ (s - 1)
            ∧ w.2.val % q ^ b = h + k * q ^ (b - 1))).card
          = (B.filter (fun w => w.1.val % p ^ s
              = G + j * p ^ (s - 1)
            ∧ w.2.val % q ^ b
              = h + k' * q ^ (b - 1))).card := by
      intro G h j k k' hG hh hj hk hk'
      obtain ⟨α, β, j0, -, -, htab⟩ :=
        Paqbr88A1.lamLeung_mask87_decomp88A1 hp hq hpq hs1 hsa
          hb (le_refl b) B hx0 hG hh
      have hβ : ∀ k'' : ℕ, k'' < q → β k'' = 0 := by
        intro k'' hk''
        by_contra hβk
        have hpos : 0 < β k'' := Nat.pos_of_ne_zero hβk
        have hcell0 := htab 0 k'' hp.pos hk''
        have hcell1 := htab 1 k'' hp.two_le hk''
        obtain ⟨y, hyf⟩ := Finset.card_pos.mp
          (by rw [hcell0]; omega :
            0 < (B.filter (fun w => w.1.val % p ^ s
                = G + 0 * p ^ (s - 1)
              ∧ w.2.val % q ^ b
                = h + k'' * q ^ (b - 1))).card)
        obtain ⟨z, hzf⟩ := Finset.card_pos.mp
          (by rw [hcell1]; omega :
            0 < (B.filter (fun w => w.1.val % p ^ s
                = G + 1 * p ^ (s - 1)
              ∧ w.2.val % q ^ b
                = h + k'' * q ^ (b - 1))).card)
        rw [Finset.mem_filter] at hyf hzf
        obtain ⟨hyB, hy1, hy2⟩ := hyf
        obtain ⟨hzB, hz1, hz2'⟩ := hzf
        have hsecond : z.2 = y.2 := by
          have hval : z.2.val = y.2.val := by
            have e1 : z.2.val % q ^ b = y.2.val % q ^ b := by
              rw [hz2', hy2]
            rwa [Nat.mod_eq_of_lt (ZMod.val_lt z.2),
              Nat.mod_eq_of_lt (ZMod.val_lt y.2)] at e1
          calc z.2 = ((z.2.val : ℕ) : ZMod (q ^ b)) :=
                (ZMod.natCast_zmod_val z.2).symm
            _ = ((y.2.val : ℕ) : ZMod (q ^ b)) := by rw [hval]
            _ = y.2 := ZMod.natCast_zmod_val y.2
        have hagree' : z.1.val % p ^ (s - 1)
            = y.1.val % p ^ (s - 1) := by
          have e1 : z.1.val % p ^ (s - 1) = G := by
            have h := congrArg (· % p ^ (s - 1)) hz1
            rw [Nat.mod_mod_of_dvd _
              (pow_dvd_pow p (by omega : s - 1 ≤ s)),
              Paqbr88A2.mod_child88 hG] at h
            exact h
          have e2 : y.1.val % p ^ (s - 1) = G := by
            have h := congrArg (· % p ^ (s - 1)) hy1
            rw [Nat.mod_mod_of_dvd _
              (pow_dvd_pow p (by omega : s - 1 ≤ s))] at h
            simpa [Nat.mod_eq_of_lt hG] using h
          rw [e1, e2]
        have hne : z.1.val % p ^ s ≠ y.1.val % p ^ s := by
          rw [hz1, hy1]
          simp only [zero_mul, add_zero, one_mul]
          have : 0 < p ^ (s - 1) := pow_pos hp.pos _
          omega
        exact hne (hpair y hyB z hzB hsecond hagree')
      rw [htab j k hj hk, htab j k' hj hk', hβ k hk,
        hβ k' hk']
    -- Hence `B` is equidistributed mod `q^b` over every
    -- class mod `p^(a-m)`, so `mask87 B (a-m) b = 0`.
    apply hm_ne
    have heq : ∀ g' h : ℕ, g' < p ^ (a - m) → h < q ^ (b - 1) →
        Paqbr88A2.EquidistQ88 B (a - m) (b - 1) g' h := by
      intro g' h hg' hh w w' hw hw'
      have hb1 : b - 1 + 1 = b := by omega
      -- Count of the `w`-child, partitioned by `(G, j)`.
      have hcount : ∀ w'' : ℕ, w'' < q →
          (B.filter (fun u => u.1.val % p ^ (a - m) = g'
              ∧ u.2.val % q ^ (b - 1 + 1)
                = h + w'' * q ^ (b - 1))).card
            = ∑ Gj ∈ Finset.range (p ^ (s - 1))
                ×ˢ Finset.range p,
                if Gj.1 % p ^ (a - m) = g' then
                  (B.filter (fun u => u.1.val % p ^ s
                      = Gj.1 + Gj.2 * p ^ (s - 1)
                    ∧ u.2.val % q ^ b
                      = h + w'' * q ^ (b - 1))).card
                else 0 := by
        intro w'' hw''
        rw [Finset.card_eq_sum_card_fiberwise
          (f := fun u : ZMod (p ^ a) × ZMod (q ^ b) =>
            (u.1.val % p ^ (s - 1), u.1.val % p ^ s / p ^ (s - 1)))
          (t := Finset.range (p ^ (s - 1)) ×ˢ Finset.range p)
          (fun u _ => Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr
              (Nat.mod_lt _ (pow_pos hp.pos _)),
             Finset.mem_range.mpr (by
              have hd := (Paqbr88A2.mod_succ_decomp88
                (ℓ := p) (j := s - 1) (n := u.1.val) hp.pos).2
              rwa [show s - 1 + 1 = s by omega] at hd)⟩)]
        apply Finset.sum_congr rfl
        rintro ⟨G, j⟩ hGj
        rw [Finset.mem_product, Finset.mem_range,
          Finset.mem_range] at hGj
        obtain ⟨hG, hj⟩ := hGj
        by_cases hGg : G % p ^ (a - m) = g'
        · simp only [hGg, ite_true]
          congr 1
          ext u
          simp only [Finset.mem_filter, Prod.mk.injEq, and_assoc]
          constructor
          · rintro ⟨huB, -, hu2, huG, huj⟩
            refine ⟨huB, ?_, ?_⟩
            · have hdec := (Paqbr88A2.mod_succ_decomp88
                (ℓ := p) (j := s - 1) (n := u.1.val) hp.pos).1
              rw [show s - 1 + 1 = s by omega, huG, huj] at hdec
              exact hdec
            · rwa [hb1] at hu2
          · rintro ⟨huB, hu1, hu2⟩
            have huG : u.1.val % p ^ (s - 1) = G := by
              have h := congrArg (· % p ^ (s - 1)) hu1
              rw [Nat.mod_mod_of_dvd _
                (pow_dvd_pow p (by omega : s - 1 ≤ s)),
                Paqbr88A2.mod_child88 hG] at h
              exact h
            refine ⟨huB, ?_, ?_, huG, ?_⟩
            · have h := congrArg (· % p ^ (a - m)) huG
              rw [Nat.mod_mod_of_dvd _
                (pow_dvd_pow p (by omega : a - m ≤ s - 1))] at h
              rw [h, hGg]
            · rwa [hb1]
            · rw [hu1, Nat.mul_comm j (p ^ (s - 1)),
                Nat.add_mul_div_left _ _ (pow_pos hp.pos _),
                Nat.div_eq_of_lt hG, zero_add]
        · simp only [hGg, ite_false]
          apply Finset.card_eq_zero.mpr
          apply Finset.eq_empty_of_forall_notMem
          intro u hu
          simp only [Finset.mem_filter, Prod.mk.injEq,
            and_assoc] at hu
          obtain ⟨-, hug', -, huG, -⟩ := hu
          apply hGg
          have h := congrArg (· % p ^ (a - m)) huG
          rw [Nat.mod_mod_of_dvd _
            (pow_dvd_pow p (by omega : a - m ≤ s - 1))] at h
          rw [← h, hug']
      rw [hcount w hw, hcount w' hw']
      apply Finset.sum_congr rfl
      rintro ⟨G, j⟩ hGj
      rw [Finset.mem_product, Finset.mem_range,
        Finset.mem_range] at hGj
      obtain ⟨hG, hj⟩ := hGj
      by_cases hGg : G % p ^ (a - m) = g'
      · simp only [hGg, ite_true]
        exact hcell G h j w w' hG hh hj hw hw'
      · simp only [hGg, ite_false]
    have hzero := Paqbr88A2.mask87_eq_zero_of_equidistQ88
      hp hq ha hb (by omega : a - m ≤ a) (by omega : b - 1 < b)
      heq
    rwa [show b - 1 + 1 = b by omega] at hzero
  -- Convert the residue pair to the exact difference.
  have hyz : y ≠ z := by
    intro h
    apply hdiff
    rw [← h]
  have hdvd : p ^ (s - 1) ∣ (z.1 - y.1).val :=
    Paqbr88A1.dvd_val_sub88A1
      (pow_dvd_pow p (by omega : s - 1 ≤ a)) hagree
  have hndvd : ¬ p ^ s ∣ (z.1 - y.1).val := by
    intro hd
    exact hdiff (Paqbr88A1.modEq_of_dvd_val_sub88A1
      (pow_dvd_pow p hsa) hd)
  obtain ⟨u, hu, hu_eq⟩ :=
    Paqbr88A1.exists_coprime_mul_eq_of_val88A1 (ℓ := p)
      (B := a) (L := x + 1) hp
      (by
        have e : a - (x + 1) = s - 1 := by omega
        rw [e]
        exact Nat.mod_eq_zero_of_dvd hdvd)
      (by
        have e : a - (x + 1) + 1 = s := by omega
        rw [e]
        exact fun hmod => hndvd (Nat.dvd_of_mod_eq_zero hmod))
  refine ⟨y, hy, z, hz, hyz, u, hu, ?_⟩
  apply Prod.ext
  · show z.1 - y.1 = _
    exact hu_eq
  · show z.2 - y.2 = 0
    rw [hz2, sub_self]

/-- **Forward step at the endpoint**: if
`mask87 B 0 b ≠ 0` (i.e. `m_p(B) = a`) and
`mask87 B (a - x) b = 0` for `x < a`, then
`mask87 A (x + 1) 0 = 0`, by the endpoint pure difference
plus Song--Wang (1.1). -/
theorem mask87_A_succ_eq_zero_of_endpoint90 (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))} {x : ℕ}
    (h : Paqbr83C3.SpectralPair2 A B) (hxa : x < a)
    (hB0 : Paqbr87A2.mask87 B 0 b ≠ 0)
    (hx0 : Paqbr87A2.mask87 B (a - x) b = 0) :
    Paqbr87A2.mask87 A (x + 1) 0 = 0 := by
  obtain ⟨y, hy, z, hz, hyz, u, hu, hdiff⟩ :=
    lamLeung_pure_diff90 hp hq hpq ha hb hxa (le_refl a)
      (by rwa [Nat.sub_self]) hx0
  apply Paqbr87A2.mask87_eq_zero_of_diff87 hp hq hpq ha hb h
    hy hz hyz hu (Nat.coprime_one_left q)
  rw [hdiff]
  simp

/-! ## Endpoint partition (Malikiosis Prop. 10.4 pure part) -/

/-- **`(10.6)` containment for terminal classes, endpoint
form**: if `mask87 B 0 b ≠ 0` (`m_p(B) = a`), every
terminal class `A_{i mod p^t}`, `t ≤ a` -- either `t = a`
or neither absorbed nor equidistributed -- is contained
in one residue class mod `q`.  For `t < a` this is 89A1's
class step, with `mask87 B (a - t) b ≠ 0` forced by the
endpoint forward step (else equidistribution).  For
`t = a`: two points in one class mod `p^a` have equal
first coordinates, so different residues mod `q` would
give a difference `(0, unit)` in `A`, forcing
`mask87 B 0 b = 0` by Song--Wang (1.1), contradiction.
This endpoint case is Malikiosis's "also true if
`x(i) = m`, as `A(ζ_N) ≠ 0`" in Proposition 10.4. -/
theorem qContained_terminal90 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (h : Paqbr83C3.SpectralPair2 A B)
    (hB0 : Paqbr87A2.mask87 B 0 b ≠ 0)
    {t i : ℕ} (ht : t ≤ a) (hi : i < p ^ t)
    (hterm : t = a ∨ (¬ Paqbr89A1.Absorbed89 A t i
      ∧ ¬ Paqbr89A1.Equidist89 A t i)) :
    ∃ r : ℕ, ∀ w ∈ A, w.1.val % p ^ t = i
      → w.2.val % q = r := by
  classical
  rcases hterm with ht_eq | ⟨hnotabs, hnoteq⟩
  · -- Endpoint level `t = a`.
    by_cases hempty :
        (Paqbr89A1.class89 A t i).Nonempty
    · obtain ⟨w0, hw0⟩ := hempty
      rw [Paqbr89A1.mem_class89] at hw0
      refine ⟨w0.2.val % q, fun w hwA hwI => ?_⟩
      by_contra hne
      -- `w - w0 = (0, unit)`, forcing `mask87 B 0 b = 0`.
      have hfirst : w.1 = w0.1 := by
        have hlt : w.1.val < p ^ t := by
          rw [ht_eq]; exact ZMod.val_lt w.1
        have hlt0 : w0.1.val < p ^ t := by
          rw [ht_eq]; exact ZMod.val_lt w0.1
        have hval : w.1.val = w0.1.val := by
          rw [Nat.mod_eq_of_lt hlt] at hwI
          rw [Nat.mod_eq_of_lt hlt0] at hw0
          rw [hwI, hw0.2]
        calc w.1 = ((w.1.val : ℕ) : ZMod (p ^ a)) :=
              (ZMod.natCast_zmod_val w.1).symm
          _ = ((w0.1.val : ℕ) : ZMod (p ^ a)) := by rw [hval]
          _ = w0.1 := ZMod.natCast_zmod_val w0.1
      have hunit : IsUnit (w.2 - w0.2) :=
        (Paqbr88A3.isUnit_sub_iff88A3 hq hb w.2 w0.2).mpr hne
      apply hB0
      rw [Paqbr88A3.mask87_zero_b88A3]
      exact Paqbr87A1.fourier2_zero_one_eq_zero_of_diff87A1
        hp hq hpq hb h.symm hw0.1 hwA hunit
        (Prod.ext (by simp [hfirst]) (by simp))
    · refine ⟨0, fun w hwA hwI => ?_⟩
      exfalso
      apply hempty
      exact ⟨w, by
        rw [Paqbr89A1.mem_class89]; exact ⟨hwA, hwI⟩⟩
  · have hta : t < a := by
      rcases eq_or_lt_of_le ht with heq | hlt
      · -- A class mod `p^a` is absorbed, contra `hnotabs`.
        exfalso
        apply hnotabs
        by_cases hempty :
            (Paqbr89A1.class89 A t i).Nonempty
        · obtain ⟨w0, hw0⟩ := hempty
          rw [Paqbr89A1.mem_class89] at hw0
          refine ⟨0, hp.pos, fun w _ hwI => ?_⟩
          have hlt : w.1.val < p ^ t := by
            rw [heq]; exact ZMod.val_lt w.1
          have hval : w.1.val = i := by
            rwa [Nat.mod_eq_of_lt hlt] at hwI
          rw [hval]
          simp only [zero_mul, add_zero]
          exact Nat.mod_eq_of_lt (lt_trans hi
            (Nat.pow_lt_pow_right hp.one_lt
              (Nat.lt_succ_self t)))
        · refine ⟨0, hp.pos, fun w hwA hwI => ?_⟩
          exfalso
          apply hempty
          exact ⟨w, by
            rw [Paqbr89A1.mem_class89]; exact ⟨hwA, hwI⟩⟩
      · exact hlt
    have hBne : Paqbr87A2.mask87 B (a - t) b ≠ 0 := by
      intro hBz
      exact hnoteq (Paqbr89A1.equidist89_of_mask_eq_zero
        hp hb hta hi
        (mask87_A_succ_eq_zero_of_endpoint90 hp hq hpq ha hb
          h hta hB0 hBz))
    exact Paqbr89A1.qContained89_of_not_absorbed hp hq hpq
      ha hb h hta hi hBne hnotabs

/-- **Stopping-time partition at the endpoint `y = a`**
(Malikiosis Proposition 10.4 pure part, tree form):
89A1 `partition_aux89` run to level `a` under
`mask87 B 0 b ≠ 0`, terminal containment supplied by
`qContained_terminal90`.  No `mask87 A (a + 1) 0 = 0`
input is used. -/
theorem partition_aux_endpoint90 (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (h : Paqbr83C3.SpectralPair2 A B)
    (hB0 : Paqbr87A2.mask87 B 0 b ≠ 0) :
    ∀ d t i : ℕ, t + d = a → i < p ^ t →
      ∃ P : Finset (ℕ × ℕ),
        (∀ s j : ℕ, (s, j) ∈ P → t ≤ s ∧ s ≤ a ∧ j < p ^ s
          ∧ j % p ^ t = i
          ∧ (∃ r : ℕ, ∀ w ∈ A, w.1.val % p ^ s = j
              → w.2.val % q = r)
          ∧ (0 < (Paqbr89A1.class89 A s j).card
              → ∃ e : ℕ, p ^ e * (Paqbr89A1.class89 A s j).card
                  = (Paqbr89A1.class89 A t i).card))
        ∧ (∑ sj ∈ P, (Paqbr89A1.class89 A sj.1 sj.2).card)
            = (Paqbr89A1.class89 A t i).card
        ∧ (∑ sj ∈ P, ((Paqbr89A1.class89 A sj.1 sj.2).filter
              (fun w => w.2.val % q = 0)).card)
            = ((Paqbr89A1.class89 A t i).filter
                (fun w => w.2.val % q = 0)).card := by
  classical
  have hterm_q : ∀ t i : ℕ, t ≤ a → i < p ^ t →
      (t = a ∨ (¬ Paqbr89A1.Absorbed89 A t i
        ∧ ¬ Paqbr89A1.Equidist89 A t i)) →
      ∃ r : ℕ, ∀ w ∈ A, w.1.val % p ^ t = i
        → w.2.val % q = r :=
    fun t i ht hi hterm =>
      qContained_terminal90 hp hq hpq ha hb h hB0 ht hi hterm
  intro d
  induction d with
  | zero =>
    intro t i htd hi
    have ht : t = a := by omega
    refine ⟨{(t, i)}, ?_, by simp, by simp⟩
    intro s j hsj
    rw [Finset.mem_singleton, Prod.mk.injEq] at hsj
    obtain ⟨hs, hj⟩ := hsj
    rw [hs, hj]
    refine ⟨le_refl t, by omega, hi, Nat.mod_eq_of_lt hi,
      hterm_q t i (by omega) hi (Or.inl ht),
      fun _ => ⟨0, by simp⟩⟩
  | succ d ih =>
    intro t i htd hi
    have ht_y : t < a := by omega
    by_cases hterm : ¬ Paqbr89A1.Absorbed89 A t i
        ∧ ¬ Paqbr89A1.Equidist89 A t i
    · -- Terminal class: stop here.
      refine ⟨{(t, i)}, ?_, by simp, by simp⟩
      intro s j hsj
      rw [Finset.mem_singleton, Prod.mk.injEq] at hsj
      obtain ⟨hs, hj⟩ := hsj
      rw [hs, hj]
      refine ⟨le_refl t, by omega, hi, Nat.mod_eq_of_lt hi,
        hterm_q t i (by omega) hi (Or.inr hterm),
        fun _ => ⟨0, by simp⟩⟩
    · -- Absorbed or equidistributed: recurse into children.
      have hcases : Paqbr89A1.Absorbed89 A t i ∨ Paqbr89A1.Equidist89 A t i := by
        by_cases habs : Paqbr89A1.Absorbed89 A t i
        · exact Or.inl habs
        · exact Or.inr (by
            by_contra hnoteq
            exact hterm ⟨habs, hnoteq⟩)
      have hchild_lt : ∀ k : ℕ, k < p →
          i + k * p ^ t < p ^ (t + 1) := by
        intro k hk
        have hM : 0 < p ^ t := pow_pos hp.pos t
        calc i + k * p ^ t < p ^ t + k * p ^ t := by omega
          _ = (k + 1) * p ^ t := by ring
          _ ≤ p * p ^ t :=
              Nat.mul_le_mul_right _ (by omega)
          _ = p ^ (t + 1) := by rw [pow_succ']
      have hchild : ∀ k : ℕ, ∃ P : Finset (ℕ × ℕ), k < p →
          (∀ s j : ℕ, (s, j) ∈ P → t + 1 ≤ s ∧ s ≤ a
            ∧ j < p ^ s ∧ j % p ^ (t + 1) = i + k * p ^ t
            ∧ (∃ r : ℕ, ∀ w ∈ A, w.1.val % p ^ s = j
                → w.2.val % q = r)
            ∧ (0 < (Paqbr89A1.class89 A s j).card
                → ∃ e : ℕ, p ^ e * (Paqbr89A1.class89 A s j).card
                    = (Paqbr89A1.class89 A (t + 1)
                        (i + k * p ^ t)).card))
          ∧ (∑ sj ∈ P, (Paqbr89A1.class89 A sj.1 sj.2).card)
              = (Paqbr89A1.class89 A (t + 1) (i + k * p ^ t)).card
          ∧ (∑ sj ∈ P, ((Paqbr89A1.class89 A sj.1 sj.2).filter
                (fun w => w.2.val % q = 0)).card)
              = ((Paqbr89A1.class89 A (t + 1) (i + k * p ^ t)).filter
                  (fun w => w.2.val % q = 0)).card := by
        intro k
        by_cases hk : k < p
        · obtain ⟨P, hP⟩ := ih (t + 1) (i + k * p ^ t)
            (by omega) (hchild_lt k hk)
          exact ⟨P, fun _ => hP⟩
        · exact ⟨∅, fun hk' => absurd hk' hk⟩
      choose Pk hPk using hchild
      refine ⟨(Finset.range p).biUnion Pk, ?_, ?_, ?_⟩
      · intro s j hsj
        rw [Finset.mem_biUnion] at hsj
        obtain ⟨k, hk, hsjk⟩ := hsj
        rw [Finset.mem_range] at hk
        obtain ⟨hs1, hs2, hj, hjmod, hqcont, hratio⟩ :=
          (hPk k hk).1 s j hsjk
        refine ⟨by omega, hs2, hj, ?_, hqcont, ?_⟩
        · have hmod := congrArg (· % p ^ t) hjmod
          rw [Nat.mod_mod_of_dvd _
            (pow_dvd_pow p (Nat.le_succ t)),
            Paqbr88A2.mod_child88 hi] at hmod
          exact hmod
        · intro hcard
          obtain ⟨e, he⟩ := hratio hcard
          rcases hcases with habs | heq
          · refine ⟨e, ?_⟩
            have hchildpos : 0 < (Paqbr89A1.class89 A (t + 1)
                (i + k * p ^ t)).card := by
              rw [← he]
              exact Nat.mul_pos (pow_pos hp.pos e) hcard
            rw [he, Paqbr89A1.card_child_eq_of_absorbed89 hp hi habs
              hk hchildpos]
          · refine ⟨e + 1, ?_⟩
            have hmul := Paqbr89A1.mul_card_child_eq_of_equidist89 hp hi
              heq hk
            calc p ^ (e + 1) * (Paqbr89A1.class89 A s j).card
                = p * (p ^ e * (Paqbr89A1.class89 A s j).card) := by
                  rw [pow_succ']; ring
              _ = p * (Paqbr89A1.class89 A (t + 1)
                    (i + k * p ^ t)).card := by rw [he]
              _ = (Paqbr89A1.class89 A t i).card := hmul
      · -- Sum of piece cards.
        have hdisj : (↑(Finset.range p) : Set ℕ).PairwiseDisjoint
            Pk := by
          intro k1 hk1 k2 hk2 hne
          rw [Finset.mem_coe, Finset.mem_range] at hk1 hk2
          rw [Function.onFun, Finset.disjoint_left]
          rintro ⟨s, j⟩ hsj1 hsj2
          have h1 := ((hPk k1 hk1).1 s j hsj1).2.2.2.1
          have h2 := ((hPk k2 hk2).1 s j hsj2).2.2.2.1
          rw [h1] at h2
          have hpos : 0 < p ^ t := pow_pos hp.pos t
          exact hne (Nat.mul_right_cancel hpos
            (Nat.add_left_cancel h2))
        rw [Finset.sum_biUnion hdisj,
          Finset.sum_congr rfl
            (fun k hk => (hPk k (Finset.mem_range.mp hk)).2.1)]
        have hsum := Paqbr89A1.card_class89_filter_eq_sum_children hp A
          hi (fun _ => True)
        simpa using hsum.symm
      · -- Sum of residue-`0` parts.
        have hdisj : (↑(Finset.range p) : Set ℕ).PairwiseDisjoint
            Pk := by
          intro k1 hk1 k2 hk2 hne
          rw [Finset.mem_coe, Finset.mem_range] at hk1 hk2
          rw [Function.onFun, Finset.disjoint_left]
          rintro ⟨s, j⟩ hsj1 hsj2
          have h1 := ((hPk k1 hk1).1 s j hsj1).2.2.2.1
          have h2 := ((hPk k2 hk2).1 s j hsj2).2.2.2.1
          rw [h1] at h2
          have hpos : 0 < p ^ t := pow_pos hp.pos t
          exact hne (Nat.mul_right_cancel hpos
            (Nat.add_left_cancel h2))
        rw [Finset.sum_biUnion hdisj,
          Finset.sum_congr rfl
            (fun k hk => (hPk k (Finset.mem_range.mp hk)).2.2)]
        exact (Paqbr89A1.card_class89_filter_eq_sum_children hp A hi
          (fun w => w.2.val % q = 0)).symm


/-- **Endpoint partition data** (exact `hPart` conclusion
at `x = a`): if `mask87 B 0 b ≠ 0` and the corrected
thin-mask input `mask87 A 0 1 = 0` holds, there are
partition data `ι, I, J, c, e` with `J ⊆ I`,
`p ^ e i * c i = B.card` on `I`, and
`q * ∑ i ∈ J, c i = B.card`.  89A1 `partition89A1` with
the endpoint partition above in place of the `y ≤ m < a`
one; the thin input is essential (89A1 header). -/
theorem partition_endpoint90 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (h : Paqbr83C3.SpectralPair2 A B)
    (hB0 : Paqbr87A2.mask87 B 0 b ≠ 0)
    (hAq : Paqbr87A2.mask87 A 0 1 = 0) :
    ∃ (ι : Type) (I J : Finset ι) (c e : ι → ℕ),
      J ⊆ I ∧ (∀ i ∈ I, p ^ e i * c i = B.card)
        ∧ q * ∑ i ∈ J, c i = B.card := by
  classical
  obtain ⟨P, hP, -, hPsum⟩ :=
    partition_aux_endpoint90 hp hq hpq ha hb h hB0 a 0 0
      (by simp) (by simp)
  have hclass00 : Paqbr89A1.class89 A 0 0 = A := by
    ext w
    simp only [Paqbr89A1.class89, Finset.mem_filter, pow_zero,
      Nat.mod_one, and_true]
  -- Piece cardinality and exponent functions.
  set c : ℕ × ℕ → ℕ :=
    fun sj => (Paqbr89A1.class89 A sj.1 sj.2).card with hcdef
  set e : ℕ × ℕ → ℕ := fun sj =>
    if h : sj ∈ P ∧ 0 < c sj then
      Classical.choose ((hP sj.1 sj.2
        (by simpa using h.1)).2.2.2.2.2 h.2)
    else 0 with hedef
  refine ⟨ℕ × ℕ, P.filter (fun sj => 0 < c sj),
    (P.filter (fun sj => 0 < c sj)).filter
      (fun sj => ((Paqbr89A1.class89 A sj.1 sj.2).filter
        (fun w => w.2.val % q = 0)).card = c sj),
    c, e, Finset.filter_subset _ _, ?_, ?_⟩
  · intro sj hsj
    rw [Finset.mem_filter] at hsj
    obtain ⟨hsjP, hsjcard⟩ := hsj
    have hspec := Classical.choose_spec
      ((hP sj.1 sj.2 (by simpa using hsjP)).2.2.2.2.2
        hsjcard)
    have he_eq : e sj = Classical.choose
        ((hP sj.1 sj.2 (by simpa using hsjP)).2.2.2.2.2
          hsjcard) := by
      rw [hedef]
      simp only [hsjP, hsjcard, and_self, dite_true]
    rw [he_eq, hspec, hclass00, h.1]
  · -- The residue-`0` pieces sum to `|A_{0 mod q}|`.
    have hJsum : (∑ sj ∈ (P.filter (fun sj => 0 < c sj)).filter
          (fun sj => ((Paqbr89A1.class89 A sj.1 sj.2).filter
            (fun w => w.2.val % q = 0)).card = c sj), c sj)
        = (A.filter (fun w => w.2.val % q = 0)).card := by
      have hfilter : (P.filter (fun sj => 0 < c sj)).filter
            (fun sj => ((Paqbr89A1.class89 A sj.1 sj.2).filter
              (fun w => w.2.val % q = 0)).card = c sj)
          = P.filter (fun sj => 0 < c sj
              ∧ ((Paqbr89A1.class89 A sj.1 sj.2).filter
                (fun w => w.2.val % q = 0)).card = c sj) := by
        rw [Finset.filter_filter]
      have hPsum' : (∑ sj ∈ P, ((Paqbr89A1.class89 A sj.1 sj.2).filter
              (fun w => w.2.val % q = 0)).card)
            = (A.filter (fun w => w.2.val % q = 0)).card := by
        rw [hPsum, hclass00]
      rw [hfilter, Finset.sum_filter, ← hPsum']
      apply Finset.sum_congr rfl
      intro sj hsjP
      obtain ⟨r, hr⟩ := (hP sj.1 sj.2
        (by simpa using hsjP)).2.2.2.2.1
      split_ifs with hQ
      · exact hQ.2.symm
      ·
        -- The residue-`0` part is empty or the piece is.
        by_cases hr0 : r = 0
        · have hfilter_eq : ((Paqbr89A1.class89 A sj.1 sj.2).filter
                (fun w => w.2.val % q = 0)).card = c sj := by
            congr 1
            ext w
            simp only [Finset.mem_filter, and_iff_left_iff_imp]
            intro hw
            rw [Paqbr89A1.mem_class89] at hw
            rw [hr w hw.1 hw.2, hr0]
          have hc0 : c sj = 0 := by
            by_contra hcpos
            exact hQ ⟨Nat.pos_of_ne_zero hcpos, hfilter_eq⟩
          rw [hfilter_eq, hc0]
        · apply Eq.symm
          apply Finset.card_eq_zero.mpr
          apply Finset.eq_empty_of_forall_notMem
          intro w hw
          rw [Finset.mem_filter] at hw
          obtain ⟨hwclass, hw0⟩ := hw
          rw [Paqbr89A1.mem_class89] at hwclass
          exact hr0 (by rw [← hr w hwclass.1 hwclass.2, hw0])
    rw [hJsum,
      Paqbr89A1.mul_card_filter_q_eq_of_mask_eq_zero hq hb hAq, h.1]

/-- **Proposition 10.4 pure part, `q`-axis**
(`B[q^b] = 0`): for a spectral pair `(A, B)` with `B`
nonempty, the thin pure zero `mask87 A 0 1 = 0` of the
spectrum shore (Malikiosis (10.1); batch90 A2 feed-in,
explicit hypothesis) forces `mask87 B 0 b = 0`, by the
endpoint partition plus 88A3 counting.  No mate
nontiling / maximality is used. -/
theorem mask87_B_zero_b_of_thin90 (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (h : Paqbr83C3.SpectralPair2 A B) (hBne : B.Nonempty)
    (hAq : Paqbr87A2.mask87 A 0 1 = 0) :
    Paqbr87A2.mask87 B 0 b = 0 := by
  by_contra hB0
  obtain ⟨ι, I, J, c, e, hJI, hpiece, hsum⟩ :=
    partition_endpoint90 hp hq hpq ha hb h hB0 hAq
  exact Paqbr88A3.counting_contradiction88A3 hp hq hpq
    (Finset.card_pos.mpr hBne) I J hJI c e hpiece hsum

/-- **Proposition 10.4 pure part, `p`-axis**
(`B[p^a] = 0`): symmetric, by axis swap
(`mask87 (swap X) t s = mask87 X s t`, 88A3; spectral
pair transport, 87A3), under the thin pure zero
`mask87 A 1 0 = 0` (A2 feed-in, explicit hypothesis). -/
theorem mask87_B_a_zero_of_thin90 (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (h : Paqbr83C3.SpectralPair2 A B) (hBne : B.Nonempty)
    (hAp : Paqbr87A2.mask87 A 1 0 = 0) :
    Paqbr87A2.mask87 B a 0 = 0 := by
  have hswap := mask87_B_zero_b_of_thin90 hq hp
    (fun hh => hpq hh.symm) hb ha
    (Paqbr87A3.spectralPair2_swap87A3 h)
    (by
      obtain ⟨y, hy⟩ := hBne
      exact ⟨y.swap, by
        rw [Paqbr88A3.mem_swapSet_iff88A3]
        simpa using hy⟩)
    (by
      rw [Paqbr88A3.mask87_swapSet88A3]
      exact hAp)
  rwa [Paqbr88A3.mask87_swapSet88A3] at hswap

/-- **B-shore pure full zeros from A-shore thin zeros**:
`mask87 B 0 b = 0 ∧ mask87 B a 0 = 0` (Proposition 10.4
pure part for the mate shore), given exactly the two
A-shore thin pure zeros as explicit hypotheses. -/
theorem pureB_of_thin90 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (h : Paqbr83C3.SpectralPair2 A B) (hBne : B.Nonempty)
    (hAp : Paqbr87A2.mask87 A 1 0 = 0)
    (hAq : Paqbr87A2.mask87 A 0 1 = 0) :
    Paqbr87A2.mask87 B 0 b = 0
      ∧ Paqbr87A2.mask87 B a 0 = 0 :=
  ⟨mask87_B_zero_b_of_thin90 hp hq hpq ha hb h hBne hAq,
    mask87_B_a_zero_of_thin90 hp hq hpq ha hb h hBne hAp⟩

/-! ## Main theorem at the maximal counterexample -/

/-- **B-shore pure full zeros at the maximal
counterexample** (89E1 `hPure89`, B-shore half;
Theorem 10.9(3)/(10.8) `B[q^b] = B[p^a] = 0` via
Proposition 10.4's pure part): under the exact
`hPure89` antecedent (ordered primes `p < q`, `1 ≤ a`,
`1 ≤ b`, spectral pair `A B`, `A.Nonempty`, `A`
nontiling, maximum cardinality, smaller-exponent-sum
both-shores tiling) **plus** the two A-shore thin pure
zeros `mask87 A 1 0 = 0`, `mask87 A 0 1 = 0` as explicit
labelled hypotheses (batch90 line A2 feed-in; the
corrected `hPart` thin input -- without
`mask87 A 0 1 = 0` the partition shape is false, 89A1
header), both B-shore pure full zeros hold.

Derived explicitly from the antecedent, not assumed:
`B.Nonempty` (cardinality equality), the minimal-modulus
hypothesis `Paqbr89A2.MinimalModulus89 p q a b` (the
smaller-exponent-sum tiling clause verbatim), and
primitivity of both shores (89A2 Proposition 8.2,
`primitive_of_minimal89` -- this needs only `A`
nontiling at a minimal modulus, **not** mate nontiling,
so line A1 is not a dependency of this route).  The
conclusion itself is the endpoint partition argument
above; primitivity is recorded because it is the
Theorem 10.9(1) membership/primitive content of the
antecedent, and it does not by itself imply the thin
zeros (88A3: primitivity is implied by, not equivalent
to, thin pure zeros). -/
theorem pureB90 {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B) (hA : A.Nonempty)
    (hnotile : ¬ ∃ D, Paqbr82D2.TilesWith A D)
    (_hmax : ∀ X : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
      X.Nonempty → (∃ Y, Paqbr83C3.SpectralPair2 X Y)
        → (¬ ∃ D, Paqbr82D2.TilesWith X D) → X.card ≤ A.card)
    (hsmall : ∀ a' b' : ℕ, 1 ≤ a' → 1 ≤ b' → a' + b' < a + b →
      ∀ _ : NeZero (p ^ a'), ∀ _ : NeZero (q ^ b'),
      ∀ X Y : Finset (ZMod (p ^ a') × ZMod (q ^ b')),
        Paqbr83C3.SpectralPair2 X Y → X.Nonempty →
        (∃ D, Paqbr82D2.TilesWith X D)
          ∧ ∃ D, Paqbr82D2.TilesWith Y D)
    -- A2 feed-in (explicit, not proved here): A-shore
    -- thin pure zeros, the corrected `hPart` input.
    (hAp : Paqbr87A2.mask87 A 1 0 = 0)
    (hAq : Paqbr87A2.mask87 A 0 1 = 0) :
    Paqbr87A2.mask87 B 0 b = 0
      ∧ Paqbr87A2.mask87 B a 0 = 0 := by
  have hB : B.Nonempty := by
    rw [← Finset.card_pos, ← hspec.1, Finset.card_pos]
    exact hA
  have hmin : Paqbr89A2.MinimalModulus89 p q a b := hsmall
  obtain ⟨hAprim, hBprim⟩ :=
    Paqbr89A2.primitive_of_minimal89 hp hq (ne_of_lt hpq)
      ha hb hspec hA hnotile hmin
  -- Primitive membership content, explicitly: each shore
  -- has two points at unit difference in both coordinates
  -- (87A1 `Primitive2`); recorded, not used for the zeros.
  obtain ⟨x, hxA, x', hx'A, hxu, hxu'⟩ := hAprim
  obtain ⟨y, hyB, y', hy'B, hyu, hyu'⟩ := hBprim
  exact pureB_of_thin90 hp hq (ne_of_lt hpq) ha hb hspec hB
    hAp hAq

/-! ## Regression (`p = 2` included, genuine calls) -/

/-- Regression at `p = 2, q = 3`: `pureB90` genuinely
called at every maximal-counterexample instance (with
the A2 thin inputs), and `pureB_of_thin90` genuinely
called for every spectral pair with nonempty mate. -/
theorem regression90 :
    (∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      ∀ _ : NeZero (2 ^ a), ∀ _ : NeZero (3 ^ b),
      ∀ A B : Finset (ZMod (2 ^ a) × ZMod (3 ^ b)),
        Paqbr83C3.SpectralPair2 A B → A.Nonempty
        → (¬ ∃ D, Paqbr82D2.TilesWith A D)
        → (∀ X : Finset (ZMod (2 ^ a) × ZMod (3 ^ b)),
            X.Nonempty → (∃ Y, Paqbr83C3.SpectralPair2 X Y)
            → (¬ ∃ D, Paqbr82D2.TilesWith X D)
            → X.card ≤ A.card)
        → (∀ a' b' : ℕ, 1 ≤ a' → 1 ≤ b' → a' + b' < a + b →
            ∀ _ : NeZero (2 ^ a'), ∀ _ : NeZero (3 ^ b'),
            ∀ X Y : Finset (ZMod (2 ^ a') × ZMod (3 ^ b')),
              Paqbr83C3.SpectralPair2 X Y → X.Nonempty →
              (∃ D, Paqbr82D2.TilesWith X D)
                ∧ ∃ D, Paqbr82D2.TilesWith Y D)
        → Paqbr87A2.mask87 A 1 0 = 0
        → Paqbr87A2.mask87 A 0 1 = 0
        → Paqbr87A2.mask87 B 0 b = 0
          ∧ Paqbr87A2.mask87 B a 0 = 0)
    ∧ (∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
        ∀ _ : NeZero (2 ^ a), ∀ _ : NeZero (3 ^ b),
        ∀ A B : Finset (ZMod (2 ^ a) × ZMod (3 ^ b)),
          Paqbr83C3.SpectralPair2 A B → B.Nonempty
          → Paqbr87A2.mask87 A 1 0 = 0
          → Paqbr87A2.mask87 A 0 1 = 0
          → Paqbr87A2.mask87 B 0 b = 0
            ∧ Paqbr87A2.mask87 B a 0 = 0) := by
  constructor
  · intro a b ha hb i1 i2 A B hspec hA hnotile hmax hsmall
      hAp hAq
    exact pureB90 (by norm_num) (by norm_num) (by norm_num)
      ha hb hspec hA hnotile hmax hsmall hAp hAq
  · intro a b ha hb i1 i2 A B hspec hB hAp hAq
    exact pureB_of_thin90 (by norm_num) (by norm_num)
      (by norm_num) ha hb hspec hB hAp hAq

#check @lamLeung_pure_diff90
#check @mask87_A_succ_eq_zero_of_endpoint90
#check @qContained_terminal90
#check @partition_aux_endpoint90
#check @partition_endpoint90
#check @mask87_B_zero_b_of_thin90
#check @mask87_B_a_zero_of_thin90
#check @pureB_of_thin90
#check @pureB90
#check @regression90

#print axioms lamLeung_pure_diff90
#print axioms mask87_A_succ_eq_zero_of_endpoint90
#print axioms qContained_terminal90
#print axioms partition_aux_endpoint90
#print axioms partition_endpoint90
#print axioms mask87_B_zero_b_of_thin90
#print axioms mask87_B_a_zero_of_thin90
#print axioms pureB_of_thin90
#print axioms pureB90
#print axioms regression90

/-!
## Residual restated (end of module)

The only unproved input is the pair of A-shore thin pure
zeros `mask87 A 1 0 = 0 ∧ mask87 A 0 1 = 0` at the
maximal counterexample (89E1 `hPure89` A-shore half,
batch90 line A2), taken above as explicit literal
hypotheses `hAp`/`hAq`.  Source step: Malikiosis (10.1)
for the spectrum shore of Proposition 10.4 -- in his
proof the thin zero is `B(ζ_q) = 0` from primitivity /
non-exclusivity of the nontiling shore (Section 10
intro, Proposition 8.4 / Corollary 10.8); in the present
shore naming that is exactly A2's statement, and the
corrected `hPart` of 89A1 shows it cannot be dropped.
Mate nontiling (A1) is not needed once A2 is supplied.
With A2 fed in, the B-shore half of `hPure89` is closed
by `pureB90`.  PAQBR is not claimed unconditional.
-/


end Paqbr90A3
