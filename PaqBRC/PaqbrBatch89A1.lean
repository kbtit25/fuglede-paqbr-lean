module

public import Mathlib
public import PaqBRC.PaqbrBatch88A1
public import PaqBRC.PaqbrBatch88A2
public import PaqBRC.PaqbrBatch88A3

@[expose] public section

/-!
# Batch89 A1: Malikiosis Lemma 10.3 forward (R5 Lam–Leung
# pure-difference existence) and reverse partition assembly (R6)

Dispatch: batch89 line A, sub-line A1 (R5+R6 only; R7 is
another line).  Sources: Malikiosis, arXiv:2005.05800,
Lemma 10.3 (10.4) proof, pp. 21–22; 88A3 residuals R5/R6
shapes (`hLL`/`hPart` inputs of
`Paqbr88A3.malikiosis103_104_of_inputs88A3`).

Coordinates as in 87A2/88A3: spectral pair `(A, B)` in
`ZMod (p^a) × ZMod (q^b)`, `mask87 X s t = X[p^s q^t]`,
`m < a` with `mask87 B (a-m) b ≠ 0` (i.e. `m ≤ m_p(B)` in
Malikiosis's notation with the shores swapped, as in 88A3).

## What is proved here

* **R5 exactly in the `hLL` shape**
  (`lamLeung_pure_diff89A1`): for `x < m`,
  `mask87 B (a-x) b = 0` implies a pure difference in `B`
  of exact `p`-order `p^(x+1)`:
  `z - y = ((p^(a-(x+1)) * u : ℕ), 0)`, `u` prime to `p`.
  This is the forward direction of (10.4): `p^x · B` is a
  union of `p`- and `q`-cycles (Lam–Leung, Theorem 5.2,
  via 88A1's child-count decomposition at levels
  `(a-x, b)`), not exclusively `q`-cycles because
  `mask87 B (a-m) b ≠ 0` for `m > x`; a `p`-cycle in the
  decomposition is exactly the claimed difference.
  Formally: if no such pair existed, every Lam–Leung
  table `count j k = α j + β k` would have `β ≡ 0`
  (a positive `β k` occupies two `p`-children in one
  exact second coordinate), so `B` is equidistributed
  mod `q^b` over every class mod `p^(a-m)`, forcing
  `mask87 B (a-m) b = 0` (88A2), contradiction.
  Corollary `mask87_A_succ_eq_zero_of_mask87_B_eq_zero89A1`:
  the forward implication of (10.4) itself,
  `mask87 B (a-x) b = 0 → mask87 A (x+1) 0 = 0` for
  `x < m`, by Song–Wang (1.1) (87A2 difference zero).

* **R6 partition assembly, with one necessary correction
  to the 88A3 `hPart` shape** (`partition89A1`): the
  partition data of Lemma 10.3's reverse direction.
  The 88A3 `hPart` hypothesis as stated there is
  **false without the thin-mask input `mask87 A 0 1 = 0`**
  (`A[q] = 0`): its conclusion implies `q ∣ B.card`,
  which the stated hypotheses do not give.  Concrete
  obstruction (hand-checked): `p = 2, q = 3, a = b = 1`,
  `A = {(0,0), (1,0)}`, `B = {(0,0), (1,1)}` is a
  spectral pair, `mask87 A 1 0 = 0`,
  `mask87 B 1 1 ≠ 0`, `x = m = 0`, but `|B| = 2` is not
  divisible by `3`, so no data
  `q * ∑ i ∈ J, c i = B.card` exists; here
  `mask87 A 0 1 = 2 ≠ 0`.  In Malikiosis this input is
  (10.1)/(10.8) (`B(ζ_q) = 0` in his shore naming),
  i.e. residual R2's pure zero on the partitioned
  shore.  With `mask87 A 0 1 = 0` added (and `m`, `hm_ne`
  made explicit, which the minimal-counterexample step
  needs through R5), the exact `hPart` conclusion is
  proved: for `x ≤ m`, `mask87 A (x+1) 0 = 0`,
  `mask87 B (a-x) b ≠ 0`, there are `ι, I, J, c, e` with
  `J ⊆ I`, `p ^ e i * c i = B.card` for `i ∈ I`, and
  `q * ∑ i ∈ J, c i = B.card`.  The partitioned shore is
  `A` (Malikiosis's `B`); `A.card = B.card` converts the
  numerics to the `hPart` shape.  Proof follows his:
  run the class tree at `y = x`; below `y`
  the forward direction (R5) gives the dichotomy
  (both masks zero ⇒ equidistributed classes; both
  nonzero ⇒ absorbed or `(10.6)` `q`-contained, the
  latter by 88A3's class step); stop the class tree at
  the first neither-absorbed-nor-equidistributed class
  (or at level `y`, where equidistribution plus
  `mask87 B (a-y) b ≠ 0` again gives `(10.6)`); each
  terminal piece has `p^e · |piece| = |A|` along its
  absorbed/equidistributed path, and the pieces in
  residue `0 mod q` sum to `|A| / q` by `A[q] = 0`
  equidistribution.  Feeding `counting_contradiction88A3`
  gives the reverse implication of (10.4) for `x ≤ m`
  (`mask87_B_ne_zero_of_mask87_A_eq_zero89A1`), and
  together with R5 the full comparison (10.4) for
  `x ≤ m` under the single extra thin-mask hypothesis
  `mask87 A 0 1 = 0` (`malikiosis10_4_89A1`).

## Residuals (exact, NOT assumed)

* R5 is closed in the `hLL` shape.  R6 is closed modulo
  the explicitly named thin-mask hypothesis
  `mask87 A 0 1 = 0` (part of R2, Theorem 10.9(3)/(10.8)
  pure zeros), which 88A3's `hPart` omitted; without it
  `hPart` is false as shown above, so the 88A3 consumer
  must be fed this hypothesis (or R2) before R6 applies.
  No other input is used: no wrapper/supply `Prop`
  packages an unproved goal.
* R1, R3, R4, R7, R8 and the rest of R2 are other lines;
  `hTwoPrimary'` is not proved here and PAQBR is not
  unconditional.
-/

namespace Paqbr89A1

open Finset

variable {p q a b : ℕ} [NeZero (p ^ a)] [NeZero (q ^ b)]

/-! ## Classes mod `p^t` (Malikiosis `B_{i mod p^t}`, shore `A`) -/

/-- The class of `X` mod `p^t` with residue `i`
(aggregated over the second coordinate). -/
def class89 (X : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (t i : ℕ) : Finset (ZMod (p ^ a) × ZMod (q ^ b)) :=
  X.filter (fun x => x.1.val % p ^ t = i)

/-- The class `X_{i mod p^t}` is absorbed mod `p^(t+1)`
(Definition 9.1, aggregated form): all its points lie in
one `p`-child.  The empty class is absorbed. -/
def Absorbed89 (X : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (t i : ℕ) : Prop :=
  ∃ k : ℕ, k < p ∧ ∀ x ∈ X, x.1.val % p ^ t = i →
    x.1.val % p ^ (t + 1) = i + k * p ^ t

/-- The class `X_{i mod p^t}` is equidistributed mod
`p^(t+1)` (Definition 9.1, aggregated form): every
`p`-child contains the same number of its points. -/
def Equidist89 (X : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (t i : ℕ) : Prop :=
  ∀ k k' : ℕ, k < p → k' < p →
    (class89 X (t + 1) (i + k * p ^ t)).card
      = (class89 X (t + 1) (i + k' * p ^ t)).card

omit [NeZero (p ^ a)] [NeZero (q ^ b)] in
theorem mem_class89 {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    {t i : ℕ} {x : ZMod (p ^ a) × ZMod (q ^ b)} :
    x ∈ class89 X t i ↔ x ∈ X ∧ x.1.val % p ^ t = i := by
  simp [class89]

omit [NeZero (p ^ a)] [NeZero (q ^ b)] in
/-- Child classes are subclasses of the parent class. -/
theorem class89_child_subset (_hp : p.Prime)
    (X : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    {t i k : ℕ} (hi : i < p ^ t) :
    class89 X (t + 1) (i + k * p ^ t) ⊆ class89 X t i := by
  intro x hx
  rw [mem_class89] at hx ⊢
  refine ⟨hx.1, ?_⟩
  have h := congrArg (· % p ^ t) hx.2
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p (Nat.le_succ t)),
    Paqbr88A2.mod_child88 hi] at h
  exact h

omit [NeZero (p ^ a)] [NeZero (q ^ b)] in
/-- Cardinality of a class mod `p^j` (`j ≤ J`) as the sum
over the refining classes mod `p^J`. -/
theorem card_class89_eq_sum (hp : p.Prime)
    (X : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    {j J : ℕ} (hjJ : j ≤ J) (g : ℕ)
    (P : ZMod (p ^ a) × ZMod (q ^ b) → Prop) [DecidablePred P] :
    (X.filter (fun x => x.1.val % p ^ j = g ∧ P x)).card
      = ∑ G ∈ Finset.range (p ^ J),
          if G % p ^ j = g then
            (X.filter (fun x => x.1.val % p ^ J = G ∧ P x)).card
          else 0 := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun x : ZMod (p ^ a) × ZMod (q ^ b) =>
      x.1.val % p ^ J)
    (t := Finset.range (p ^ J))
    (fun x _ => Finset.mem_range.mpr
      (Nat.mod_lt _ (pow_pos hp.pos J)))]
  apply Finset.sum_congr rfl
  intro G hG
  rw [Finset.mem_range] at hG
  by_cases hGg : G % p ^ j = g
  · simp only [hGg, ite_true]
    congr 1
    ext x
    simp only [Finset.mem_filter, and_assoc]
    constructor
    · rintro ⟨hx, -, hP, hGJ⟩
      exact ⟨hx, hGJ, hP⟩
    · rintro ⟨hx, hGJ, hP⟩
      refine ⟨hx, ?_, hP, hGJ⟩
      have h := congrArg (· % p ^ j) hGJ
      rw [Nat.mod_mod_of_dvd _
        (pow_dvd_pow p hjJ)] at h
      rw [h, hGg]
  · simp only [hGg, ite_false]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    simp only [Finset.mem_filter, and_assoc] at hx
    obtain ⟨-, hgj, -, hGJ⟩ := hx
    apply hGg
    have h := congrArg (· % p ^ j) hGJ
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p hjJ)] at h
    rw [← h, hgj]

/-! ## R5: Lam–Leung pure-difference existence (forward (10.4)) -/

/-- **R5 (Lam–Leung forward step, exact `hLL` shape of
88A3):** if `x < m < a`, `mask87 B (a-m) b ≠ 0` and
`mask87 B (a-x) b = 0`, then `B` contains two points
differing by a pure element of exact `p`-order `p^(x+1)`.
Malikiosis Lemma 10.3, first direction of (10.4), shores
swapped as in 88A3: `p^x · B` is a union of `p`- and
`q`-cycles by Lam–Leung (Theorem 5.2, 88A1 table form),
not exclusively `q`-cycles since `mask87 B (a-m) b ≠ 0`
with `m > x`; the `p`-cycle gives the difference. -/
theorem lamLeung_pure_diff89A1 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {B : Finset (ZMod (p ^ a) × ZMod (q ^ b))} {m x : ℕ}
    (hxm : x < m) (hma : m < a)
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

/-- **Forward direction of Malikiosis (10.4)** (shores as in
88A3): for `x < m < a` with `mask87 B (a-m) b ≠ 0`,
`mask87 B (a-x) b = 0` implies `mask87 A (x+1) 0 = 0`,
via R5 and Song–Wang (1.1). -/
theorem mask87_A_succ_eq_zero_of_mask87_B_eq_zero89A1
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))} {m x : ℕ}
    (h : Paqbr83C3.SpectralPair2 A B)
    (hxm : x < m) (hma : m < a)
    (hm_ne : Paqbr87A2.mask87 B (a - m) b ≠ 0)
    (hx0 : Paqbr87A2.mask87 B (a - x) b = 0) :
    Paqbr87A2.mask87 A (x + 1) 0 = 0 := by
  obtain ⟨y, hy, z, hz, hyz, u, hu, hdiff⟩ :=
    lamLeung_pure_diff89A1 hp hq hpq ha hb hxm hma hm_ne hx0
  apply Paqbr87A2.mask87_eq_zero_of_diff87 hp hq hpq ha hb h
    hy hz hyz hu (Nat.coprime_one_left q)
  rw [hdiff]
  simp

/-! ## R6 helpers: equidistribution, absorption, `(10.6)` -/

/-- Pure zero `mask87 X (t+1) 0 = 0` (`t < a`) makes every
class mod `p^t` equidistributed mod `p^(t+1)`
(Song–Wang §1.1 via 84C1). -/
theorem equidist89_of_mask_eq_zero (hp : p.Prime) (_hb : 1 ≤ b)
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))} {t i : ℕ}
    (ht : t < a) (hi : i < p ^ t)
    (hmask : Paqbr87A2.mask87 X (t + 1) 0 = 0) :
    Equidist89 X t i := by
  intro k k' hk hk'
  have hfourier : Paqbr83C3.fourier2 X
      (((p ^ (a - (t + 1)) * 1 : ℕ) : ZMod (p ^ a)), 0) = 0 := by
    have h := hmask
    simp only [Paqbr87A2.mask87, Paqbr87A2.freq87,
      Nat.sub_zero, ZMod.natCast_self] at h
    simpa using h
  have h := Paqbr84C1.childCountQ_eq_of_pureZero hp
    (by omega : 1 ≤ t + 1) (by omega : t + 1 ≤ a) X
    (u := 1) (Nat.coprime_one_left p) hfourier hi hk hk'
  simpa [class89, Nat.add_sub_cancel] using h

omit [NeZero (p ^ a)] [NeZero (q ^ b)] in
/-- A nonempty equidistributed class is not absorbed
(`p ≥ 2` children all occupied). -/
theorem not_absorbed89_of_equidist_nonempty (hp : p.Prime)
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))} {t i : ℕ}
    (hi : i < p ^ t) (heq : Equidist89 X t i)
    (hne : (class89 X t i).Nonempty) :
    ¬ Absorbed89 X t i := by
  rintro ⟨k0, hk0, habs⟩
  obtain ⟨u, hu⟩ := hne
  rw [mem_class89] at hu
  obtain ⟨k1, hk1, hk10⟩ : ∃ k1 : ℕ, k1 < p ∧ k1 ≠ k0 :=
    ⟨if k0 = 0 then 1 else 0, by
      split_ifs with h
      · exact hp.two_le
      · exact hp.pos, by split_ifs with h <;> omega⟩
  have hchild1 : (class89 X (t + 1) (i + k1 * p ^ t)).card
      = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro v hv
    rw [mem_class89] at hv
    have hvparent : v.1.val % p ^ t = i := by
      have h := congrArg (· % p ^ t) hv.2
      rw [Nat.mod_mod_of_dvd _
        (pow_dvd_pow p (Nat.le_succ t)),
        Paqbr88A2.mod_child88 hi] at h
      exact h
    have h1 := habs v hv.1 hvparent
    rw [hv.2] at h1
    have hpos : 0 < p ^ t := pow_pos hp.pos t
    have : k1 * p ^ t = k0 * p ^ t := Nat.add_left_cancel h1
    exact hk10 (Nat.mul_right_cancel hpos this)
  have hchild0 : 0 < (class89 X (t + 1) (i + k0 * p ^ t)).card := by
    apply Finset.card_pos.mpr
    exact ⟨u, by
      rw [mem_class89]
      exact ⟨hu.1, habs u hu.1 hu.2⟩⟩
  have heq10 := heq k1 k0 hk1 hk0
  omega

/-- **`(10.6)` containment for a class of `A`** (88A3 class
step, shores swapped): if `mask87 B (a-t) b ≠ 0` and the
class `A_{i mod p^t}` is not absorbed mod `p^(t+1)`, it
is contained in one residue class mod `q`. -/
theorem qContained89_of_not_absorbed (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))} {t i : ℕ}
    (h : Paqbr83C3.SpectralPair2 A B) (ht : t < a)
    (_hi : i < p ^ t)
    (hBne : Paqbr87A2.mask87 B (a - t) b ≠ 0)
    (hnotabs : ¬ Absorbed89 A t i) :
    ∃ r : ℕ, ∀ w ∈ A, w.1.val % p ^ t = i → w.2.val % q = r := by
  classical
  -- Extract two points in different children.
  obtain ⟨u, huA, huI, v, hvA, hvI, hchild⟩ :
      ∃ u ∈ A, u.1.val % p ^ t = i ∧ ∃ v ∈ A,
        v.1.val % p ^ t = i
          ∧ u.1.val % p ^ (t + 1) ≠ v.1.val % p ^ (t + 1) := by
    by_contra hcon
    push Not at hcon
    apply hnotabs
    by_cases hempty : (class89 A t i).Nonempty
    · obtain ⟨u, hu⟩ := hempty
      rw [mem_class89] at hu
      obtain ⟨j, hj, hjrep⟩ :=
        Paqbr88A3.exists_child_rep88A3 hp u.1.val (k := t)
      refine ⟨j, hj, fun w hwA hwI => ?_⟩
      have hsame := hcon u hu.1 hu.2 w hwA hwI
      rw [← hsame, hjrep, hu.2]
    · refine ⟨0, hp.pos, fun w hwA hwI => ?_⟩
      exfalso
      apply hempty
      exact ⟨w, by rw [mem_class89]; exact ⟨hwA, hwI⟩⟩
  exact Paqbr88A3.qContained_of_not_absorbed88A3 hp hq hpq
    ha hb ht h.symm hBne ⟨u, huA, v, hvA, huI, hvI, hchild⟩

omit [NeZero (p ^ a)] [NeZero (q ^ b)] in
/-- Child-card sum: a class (with an extra predicate `P`)
partitions into its `p` children. -/
theorem card_class89_filter_eq_sum_children (hp : p.Prime)
    (X : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    {t i : ℕ} (hi : i < p ^ t)
    (P : ZMod (p ^ a) × ZMod (q ^ b) → Prop) [DecidablePred P] :
    ((class89 X t i).filter P).card
      = ∑ k ∈ Finset.range p,
          ((class89 X (t + 1) (i + k * p ^ t)).filter P).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun u : ZMod (p ^ a) × ZMod (q ^ b) =>
      u.1.val % p ^ (t + 1) / p ^ t)
    (t := Finset.range p)
    (fun u _ => Finset.mem_range.mpr
      (Paqbr88A2.mod_succ_decomp88 (ℓ := p) (j := t) hp.pos).2)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  congr 1
  ext u
  simp only [Finset.mem_filter, class89, and_assoc]
  constructor
  · rintro ⟨huX, huI, huP, hdigit⟩
    refine ⟨huX, ?_, huP⟩
    have hdec := (Paqbr88A2.mod_succ_decomp88
      (ℓ := p) (j := t) (n := u.1.val) hp.pos).1
    rw [huI, hdigit] at hdec
    exact hdec
  · rintro ⟨huX, huChild, huP⟩
    have huI : u.1.val % p ^ t = i := by
      have h := congrArg (· % p ^ t) huChild
      rw [Nat.mod_mod_of_dvd _
        (pow_dvd_pow p (Nat.le_succ t)),
        Paqbr88A2.mod_child88 hi] at h
      exact h
    refine ⟨huX, huI, huP, ?_⟩
    rw [huChild, Nat.mul_comm k (p ^ t),
      Nat.add_mul_div_left _ _ (pow_pos hp.pos t),
      Nat.div_eq_of_lt hi, zero_add]

omit [NeZero (p ^ a)] [NeZero (q ^ b)] in
/-- Absorbed class: every nonempty child has the parent's
cardinality. -/
theorem card_child_eq_of_absorbed89 (hp : p.Prime)
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))} {t i k : ℕ}
    (hi : i < p ^ t) (habs : Absorbed89 X t i)
    (_hk : k < p)
    (hne : 0 < (class89 X (t + 1) (i + k * p ^ t)).card) :
    (class89 X (t + 1) (i + k * p ^ t)).card
      = (class89 X t i).card := by
  obtain ⟨c, -, hc⟩ := habs
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hne
  rw [mem_class89] at hv
  have hvparent : v.1.val % p ^ t = i := by
    have h := congrArg (· % p ^ t) hv.2
    rw [Nat.mod_mod_of_dvd _
      (pow_dvd_pow p (Nat.le_succ t)),
      Paqbr88A2.mod_child88 hi] at h
    exact h
  have hkc : k = c := by
    have h1 := hc v hv.1 hvparent
    rw [hv.2] at h1
    have hpos : 0 < p ^ t := pow_pos hp.pos t
    exact Nat.mul_right_cancel hpos (Nat.add_left_cancel h1)
  congr 1
  apply Finset.Subset.antisymm
    (class89_child_subset hp X hi)
  intro u hu
  rw [mem_class89] at hu ⊢
  refine ⟨hu.1, ?_⟩
  rw [hc u hu.1 hu.2, ← hkc]

omit [NeZero (p ^ a)] [NeZero (q ^ b)] in
/-- Equidistributed class: `p` times any child cardinality
is the parent cardinality. -/
theorem mul_card_child_eq_of_equidist89 (hp : p.Prime)
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))} {t i k : ℕ}
    (hi : i < p ^ t) (heq : Equidist89 X t i) (hk : k < p) :
    p * (class89 X (t + 1) (i + k * p ^ t)).card
      = (class89 X t i).card := by
  have hsum := card_class89_filter_eq_sum_children hp X hi
    (fun _ => True)
  simp only [Finset.filter_true] at hsum
  rw [hsum, Finset.sum_congr rfl
    (fun k' hk' => heq k' k (Finset.mem_range.mp hk') hk),
    Finset.sum_const, Finset.card_range, smul_eq_mul]

/-! ## R6: Lemma 10.3 reverse partition assembly -/

/-- **Stopping-time partition of a class** (Malikiosis
Lemma 10.3 reverse direction, tree form): fix a failure
level `y ≤ m` (`mask87 A (y+1) 0 = 0`,
`mask87 B (a-y) b ≠ 0`).  Every class `A_{i mod p^t}`,
`t ≤ y`, partitions into terminal pieces `(s, j)`,
`t ≤ s ≤ y`, each contained in one residue class mod `q`
(`(10.6)`), each nonempty piece satisfying
`p^e · |piece| = |A_{i mod p^t}|` for some `e`, and the
pieces' residue-`0 mod q` parts partition that of the
class.  A class stops when it is neither absorbed nor
equidistributed, or at level `y`; below `y` a
neither-class has `mask87 B (a-t) b ≠ 0` by the forward
direction R5 (else equidistribution), so `(10.6)` applies
by 88A3's class step — no minimality of `y` is needed
given R5. -/
theorem partition_aux89 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))} {m y : ℕ}
    (h : Paqbr83C3.SpectralPair2 A B)
    (hma : m < a) (hm_ne : Paqbr87A2.mask87 B (a - m) b ≠ 0)
    (hy_m : y ≤ m) (hy_a : y < a)
    (hAy : Paqbr87A2.mask87 A (y + 1) 0 = 0)
    (hBy : Paqbr87A2.mask87 B (a - y) b ≠ 0) :
    ∀ d t i : ℕ, t + d = y → i < p ^ t →
      ∃ P : Finset (ℕ × ℕ),
        (∀ s j : ℕ, (s, j) ∈ P → t ≤ s ∧ s ≤ y ∧ j < p ^ s
          ∧ j % p ^ t = i
          ∧ (∃ r : ℕ, ∀ w ∈ A, w.1.val % p ^ s = j
              → w.2.val % q = r)
          ∧ (0 < (class89 A s j).card
              → ∃ e : ℕ, p ^ e * (class89 A s j).card
                  = (class89 A t i).card))
        ∧ (∑ sj ∈ P, (class89 A sj.1 sj.2).card)
            = (class89 A t i).card
        ∧ (∑ sj ∈ P, ((class89 A sj.1 sj.2).filter
              (fun w => w.2.val % q = 0)).card)
            = ((class89 A t i).filter
                (fun w => w.2.val % q = 0)).card := by
  classical
  -- `(10.6)` for terminal classes.
  have hterm_q : ∀ t i : ℕ, t ≤ y → i < p ^ t →
      (t = y ∨ (¬ Absorbed89 A t i ∧ ¬ Equidist89 A t i)) →
      ∃ r : ℕ, ∀ w ∈ A, w.1.val % p ^ t = i
        → w.2.val % q = r := by
    intro t i ht hi hterm
    rcases hterm with ht_eq | ⟨hnotabs, hnoteq⟩
    · rw [ht_eq] at hi
      rw [ht_eq]
      by_cases hne : (class89 A y i).Nonempty
      · exact qContained89_of_not_absorbed hp hq hpq ha hb h
          hy_a hi hBy
          (not_absorbed89_of_equidist_nonempty hp hi
            (equidist89_of_mask_eq_zero hp hb hy_a hi hAy) hne)
      · refine ⟨0, fun w hwA hwI => ?_⟩
        exfalso
        apply hne
        exact ⟨w, by rw [mem_class89]; exact ⟨hwA, hwI⟩⟩
    · have ht_y : t < y := by
        rcases eq_or_lt_of_le ht with heq | hlt
        · subst heq
          exact absurd (equidist89_of_mask_eq_zero hp hb
            hy_a hi hAy) hnoteq
        · exact hlt
      have hBne : Paqbr87A2.mask87 B (a - t) b ≠ 0 := by
        intro hB0
        exact hnoteq (equidist89_of_mask_eq_zero hp hb
          (by omega : t < a) hi
          (mask87_A_succ_eq_zero_of_mask87_B_eq_zero89A1
            hp hq hpq ha hb h (by omega : t < m) hma hm_ne
            hB0))
      exact qContained89_of_not_absorbed hp hq hpq ha hb h
        (by omega : t < a) hi hBne hnotabs
  intro d
  induction d with
  | zero =>
    intro t i htd hi
    have ht : t = y := by omega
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
    have ht_y : t < y := by omega
    by_cases hterm : ¬ Absorbed89 A t i
        ∧ ¬ Equidist89 A t i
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
      have hcases : Absorbed89 A t i ∨ Equidist89 A t i := by
        by_cases habs : Absorbed89 A t i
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
          (∀ s j : ℕ, (s, j) ∈ P → t + 1 ≤ s ∧ s ≤ y
            ∧ j < p ^ s ∧ j % p ^ (t + 1) = i + k * p ^ t
            ∧ (∃ r : ℕ, ∀ w ∈ A, w.1.val % p ^ s = j
                → w.2.val % q = r)
            ∧ (0 < (class89 A s j).card
                → ∃ e : ℕ, p ^ e * (class89 A s j).card
                    = (class89 A (t + 1)
                        (i + k * p ^ t)).card))
          ∧ (∑ sj ∈ P, (class89 A sj.1 sj.2).card)
              = (class89 A (t + 1) (i + k * p ^ t)).card
          ∧ (∑ sj ∈ P, ((class89 A sj.1 sj.2).filter
                (fun w => w.2.val % q = 0)).card)
              = ((class89 A (t + 1) (i + k * p ^ t)).filter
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
            have hchildpos : 0 < (class89 A (t + 1)
                (i + k * p ^ t)).card := by
              rw [← he]
              exact Nat.mul_pos (pow_pos hp.pos e) hcard
            rw [he, card_child_eq_of_absorbed89 hp hi habs
              hk hchildpos]
          · refine ⟨e + 1, ?_⟩
            have hmul := mul_card_child_eq_of_equidist89 hp hi
              heq hk
            calc p ^ (e + 1) * (class89 A s j).card
                = p * (p ^ e * (class89 A s j).card) := by
                  rw [pow_succ']; ring
              _ = p * (class89 A (t + 1)
                    (i + k * p ^ t)).card := by rw [he]
              _ = (class89 A t i).card := hmul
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
        have hsum := card_class89_filter_eq_sum_children hp A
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
        exact (card_class89_filter_eq_sum_children hp A hi
          (fun w => w.2.val % q = 0)).symm

/-- `mask87 X 0 1 = 0` (`X[q] = 0`) equidistributes `X`
mod `q`: `q · |X_{0 mod q}| = |X|` (84C1). -/
theorem mul_card_filter_q_eq_of_mask_eq_zero (hq : q.Prime)
    (hb : 1 ≤ b) {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hmask : Paqbr87A2.mask87 X 0 1 = 0) :
    q * (X.filter (fun w => w.2.val % q = 0)).card = X.card := by
  classical
  have hfourier : Paqbr83C3.fourier2 X
      (0, ((q ^ (b - 1) * 1 : ℕ) : ZMod (q ^ b))) = 0 := by
    have h := hmask
    simp only [Paqbr87A2.mask87, Paqbr87A2.freq87,
      Nat.sub_zero, ZMod.natCast_self] at h
    simpa using h
  have hcount : ∀ j : ℕ, j < q →
      (X.filter (fun w => w.2.val % q = j)).card
        = (X.filter (fun w => w.2.val % q = 0)).card := by
    intro j hj
    have h := Paqbr84C1.childCountR_eq_of_pureZero hq
      (le_refl 1) hb X (u := 1) (Nat.coprime_one_left q)
      hfourier (r₀ := 0) (by simp) hj hq.pos
    simpa using h
  have hsum : X.card
      = ∑ j ∈ Finset.range q,
          (X.filter (fun w => w.2.val % q = j)).card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun w : ZMod (p ^ a) × ZMod (q ^ b) => w.2.val % q)
      (t := Finset.range q)
      (fun w _ => Finset.mem_range.mpr
        (Nat.mod_lt _ hq.pos))]
  rw [hsum, Finset.sum_congr rfl
    (fun j hj => hcount j (Finset.mem_range.mp hj)),
    Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- **R6 partition data, exact `hPart` conclusion of 88A3**
with the necessary thin-mask hypothesis `mask87 A 0 1 = 0`
added (see module header: without it the statement is
false) and `m`, `hm_ne` explicit: for `x ≤ m`,
`mask87 A (x+1) 0 = 0`, `mask87 B (a-x) b ≠ 0`, there are
partition data `ι, I, J, c, e` with `J ⊆ I`,
`p ^ e i * c i = B.card` on `I`, and
`q * ∑ i ∈ J, c i = B.card`.  The partitioned shore is
`A`; `A.card = B.card` gives the `hPart` numerics. -/
theorem partition89A1 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))} {m x : ℕ}
    (h : Paqbr83C3.SpectralPair2 A B)
    (hma : m < a) (hm_ne : Paqbr87A2.mask87 B (a - m) b ≠ 0)
    (hxm : x ≤ m)
    (hAx : Paqbr87A2.mask87 A (x + 1) 0 = 0)
    (hBx : Paqbr87A2.mask87 B (a - x) b ≠ 0)
    (hAq : Paqbr87A2.mask87 A 0 1 = 0) :
    ∃ (ι : Type) (I J : Finset ι) (c e : ι → ℕ),
      J ⊆ I ∧ (∀ i ∈ I, p ^ e i * c i = B.card)
        ∧ q * ∑ i ∈ J, c i = B.card := by
  classical
  obtain ⟨P, hP, -, hPsum⟩ := partition_aux89 hp hq hpq ha hb
    h hma hm_ne hxm (by omega : x < a) hAx hBx x 0 0
    (by simp) (by simp)
  have hclass00 : class89 A 0 0 = A := by
    ext w
    simp only [class89, Finset.mem_filter, pow_zero,
      Nat.mod_one, and_true]
  -- Piece cardinality and exponent functions.
  set c : ℕ × ℕ → ℕ :=
    fun sj => (class89 A sj.1 sj.2).card with hcdef
  set e : ℕ × ℕ → ℕ := fun sj =>
    if h : sj ∈ P ∧ 0 < c sj then
      Classical.choose ((hP sj.1 sj.2
        (by simpa using h.1)).2.2.2.2.2 h.2)
    else 0 with hedef
  refine ⟨ℕ × ℕ, P.filter (fun sj => 0 < c sj),
    (P.filter (fun sj => 0 < c sj)).filter
      (fun sj => ((class89 A sj.1 sj.2).filter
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
          (fun sj => ((class89 A sj.1 sj.2).filter
            (fun w => w.2.val % q = 0)).card = c sj), c sj)
        = (A.filter (fun w => w.2.val % q = 0)).card := by
      have hfilter : (P.filter (fun sj => 0 < c sj)).filter
            (fun sj => ((class89 A sj.1 sj.2).filter
              (fun w => w.2.val % q = 0)).card = c sj)
          = P.filter (fun sj => 0 < c sj
              ∧ ((class89 A sj.1 sj.2).filter
                (fun w => w.2.val % q = 0)).card = c sj) := by
        rw [Finset.filter_filter]
      have hPsum' : (∑ sj ∈ P, ((class89 A sj.1 sj.2).filter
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
        · have hfilter_eq : ((class89 A sj.1 sj.2).filter
                (fun w => w.2.val % q = 0)).card = c sj := by
            congr 1
            ext w
            simp only [Finset.mem_filter, and_iff_left_iff_imp]
            intro hw
            rw [mem_class89] at hw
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
          rw [mem_class89] at hwclass
          exact hr0 (by rw [← hr w hwclass.1 hwclass.2, hw0])
    rw [hJsum,
      mul_card_filter_q_eq_of_mask_eq_zero hq hb hAq, h.1]

/-- **Reverse direction of Malikiosis (10.4)** for `x ≤ m`,
under the thin-mask hypothesis `mask87 A 0 1 = 0`:
`mask87 A (x+1) 0 = 0` implies `mask87 B (a-x) b = 0`,
by R6 partition data plus 88A3's counting arithmetic. -/
theorem mask87_B_eq_zero_of_mask87_A_eq_zero89A1
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))} {m x : ℕ}
    (h : Paqbr83C3.SpectralPair2 A B) (hBne : B.Nonempty)
    (hma : m < a) (hm_ne : Paqbr87A2.mask87 B (a - m) b ≠ 0)
    (hxm : x ≤ m)
    (hAx : Paqbr87A2.mask87 A (x + 1) 0 = 0)
    (hAq : Paqbr87A2.mask87 A 0 1 = 0) :
    Paqbr87A2.mask87 B (a - x) b = 0 := by
  by_contra hBx
  obtain ⟨ι, I, J, c, e, hJI, hpiece, hsum⟩ :=
    partition89A1 hp hq hpq ha hb h hma hm_ne hxm hAx hBx hAq
  exact Paqbr88A3.counting_contradiction88A3 hp hq hpq
    (Finset.card_pos.mpr hBne) I J hJI c e hpiece hsum

/-- **Malikiosis Lemma 10.3 comparison (10.4) for `x ≤ m`**,
under the single extra thin-mask hypothesis
`mask87 A 0 1 = 0` (part of R2): 
`mask87 B (a-x) b = 0 ↔ mask87 A (x+1) 0 = 0`.
Forward is R5, reverse is R6. -/
theorem malikiosis10_4_89A1 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))} {m x : ℕ}
    (h : Paqbr83C3.SpectralPair2 A B) (hBne : B.Nonempty)
    (hma : m < a) (hm_ne : Paqbr87A2.mask87 B (a - m) b ≠ 0)
    (hxm : x ≤ m)
    (hAq : Paqbr87A2.mask87 A 0 1 = 0) :
    Paqbr87A2.mask87 B (a - x) b = 0
      ↔ Paqbr87A2.mask87 A (x + 1) 0 = 0 := by
  constructor
  · intro hBx
    rcases eq_or_lt_of_le hxm with heq | hlt
    · exact absurd (heq ▸ hBx) hm_ne
    · exact mask87_A_succ_eq_zero_of_mask87_B_eq_zero89A1
        hp hq hpq ha hb h hlt hma hm_ne hBx
  · intro hAx
    exact mask87_B_eq_zero_of_mask87_A_eq_zero89A1
      hp hq hpq ha hb h hBne hma hm_ne hxm hAx hAq

/-- **R5+R6 in the exact `hLL`/`hPart` input shapes** of
88A3's `malikiosis103_104_of_inputs88A3`, ready to feed
that consumer once `mask87 A 0 1 = 0` is supplied from
R2: the `hLL` input unconditionally, and the `hPart`
input under that thin-mask hypothesis. -/
theorem hLL_hPart89A1 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))} {m : ℕ}
    (h : Paqbr83C3.SpectralPair2 A B)
    (hma : m < a) (hm_ne : Paqbr87A2.mask87 B (a - m) b ≠ 0)
    (hAq : Paqbr87A2.mask87 A 0 1 = 0) :
    (∀ x : ℕ, x < m → Paqbr87A2.mask87 B (a - x) b = 0 →
      ∃ y ∈ B, ∃ z ∈ B, y ≠ z ∧ ∃ u : ℕ, Nat.Coprime u p ∧
        z - y = (((p ^ (a - (x + 1)) * u : ℕ)
          : ZMod (p ^ a)), 0))
    ∧ (∀ x : ℕ, x ≤ m
        → Paqbr87A2.mask87 A (x + 1) 0 = 0
        → Paqbr87A2.mask87 B (a - x) b ≠ 0
        → ∃ (ι : Type) (I J : Finset ι) (c e : ι → ℕ),
            J ⊆ I ∧ (∀ i ∈ I, p ^ e i * c i = B.card)
              ∧ q * ∑ i ∈ J, c i = B.card) :=
  ⟨fun _x hxm hx0 =>
      lamLeung_pure_diff89A1 hp hq hpq ha hb hxm hma hm_ne hx0,
    fun _x hxm hAx hBx =>
      partition89A1 hp hq hpq ha hb h hma hm_ne hxm hAx hBx
        hAq⟩

/-! ## Regression (`p = 2` included, genuine calls) -/

/-- Regression at `p = 2, q = 3`: the (10.4) comparison
and the R6 partition data are genuinely called for every
spectral pair satisfying the stated hypotheses, and the
concrete set `{(0,0), (1,0)} ⊆ ZMod 2 × ZMod 3` has its
level-`0` class equidistributed but not absorbed. -/
theorem regression89A1 :
    (∀ a b m x : ℕ, 1 ≤ a → 1 ≤ b → m < a → x ≤ m →
      ∀ _ : NeZero (2 ^ a), ∀ _ : NeZero (3 ^ b),
      ∀ A B : Finset (ZMod (2 ^ a) × ZMod (3 ^ b)),
        Paqbr83C3.SpectralPair2 A B → B.Nonempty
        → Paqbr87A2.mask87 B (a - m) b ≠ 0
        → Paqbr87A2.mask87 A 0 1 = 0
        → (Paqbr87A2.mask87 B (a - x) b = 0
            ↔ Paqbr87A2.mask87 A (x + 1) 0 = 0)
          ∧ (Paqbr87A2.mask87 A (x + 1) 0 = 0
            → Paqbr87A2.mask87 B (a - x) b ≠ 0
            → ∃ (ι : Type) (I J : Finset ι) (c e : ι → ℕ),
                J ⊆ I ∧ (∀ i ∈ I, 2 ^ e i * c i = B.card)
                  ∧ 3 * ∑ i ∈ J, c i = B.card))
    ∧ Equidist89 ({(0, 0), (1, 0)} :
        Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))) 0 0
    ∧ ¬ Absorbed89 ({(0, 0), (1, 0)} :
        Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))) 0 0 := by
  refine ⟨fun a b m x ha hb hma hxm _ _ A B h hBne hm_ne
      hAq => ⟨malikiosis10_4_89A1 (by norm_num) (by norm_num)
        (by norm_num) ha hb h hBne hma hm_ne hxm hAq,
      fun hAx hBx => partition89A1 (by norm_num) (by norm_num)
        (by norm_num) ha hb h hma hm_ne hxm hAx hBx hAq⟩,
    ?_, ?_⟩
  · intro k k' hk hk'
    interval_cases k <;> interval_cases k' <;> decide
  · rintro ⟨k, hk, habs⟩
    interval_cases k
    · have h1 := habs (1, 0) (by decide) (by decide)
      exact absurd h1 (by decide)
    · have h1 := habs (0, 0) (by decide) (by decide)
      exact absurd h1 (by decide)

#check @lamLeung_pure_diff89A1
#check @mask87_A_succ_eq_zero_of_mask87_B_eq_zero89A1
#check @partition_aux89
#check @partition89A1
#check @mask87_B_eq_zero_of_mask87_A_eq_zero89A1
#check @malikiosis10_4_89A1
#check @hLL_hPart89A1
#check @regression89A1

#print axioms mem_class89
#print axioms class89_child_subset
#print axioms card_class89_eq_sum
#print axioms lamLeung_pure_diff89A1
#print axioms mask87_A_succ_eq_zero_of_mask87_B_eq_zero89A1
#print axioms equidist89_of_mask_eq_zero
#print axioms not_absorbed89_of_equidist_nonempty
#print axioms qContained89_of_not_absorbed
#print axioms card_class89_filter_eq_sum_children
#print axioms card_child_eq_of_absorbed89
#print axioms mul_card_child_eq_of_equidist89
#print axioms partition_aux89
#print axioms mul_card_filter_q_eq_of_mask_eq_zero
#print axioms partition89A1
#print axioms mask87_B_eq_zero_of_mask87_A_eq_zero89A1
#print axioms malikiosis10_4_89A1
#print axioms hLL_hPart89A1
#print axioms regression89A1

/-!
## Residuals restated (end of module)

* R5 closed exactly in 88A3's `hLL` shape.
* R6 closed in 88A3's `hPart` conclusion shape under the
  added thin-mask hypothesis `mask87 A 0 1 = 0` (and
  explicit `m`, `hm_ne`); without `mask87 A 0 1 = 0` the
  `hPart` statement is false (module header gives a
  hand-checked `p = 2, q = 3` obstruction: conclusion
  forces `q ∣ B.card`).  This hypothesis is part of R2
  (Theorem 10.9(3)/(10.8) pure zeros, Malikiosis (10.1)),
  another line; the 88A3 consumer must be fed it.
* R1, R3, R4, R7, R8 and the rest of R2 remain open
  elsewhere.  `hTwoPrimary'` is not proved here; PAQBR
  is not unconditional.
-/

end Paqbr89A1
