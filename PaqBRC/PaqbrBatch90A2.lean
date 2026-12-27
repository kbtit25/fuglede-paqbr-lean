module

public import Mathlib
public import PaqBRC.PaqbrBatch89A2

@[expose] public section

/-!
# Batch90 A2: A-shore thin pure zeros `A[p] = A[q] = 0`
# (Theorem 10.9(3)/(10.8), A half of 89E1 `hPure89`)

Dispatch: batch90 line A2 (A shore only).  Sources checked
against the original: Malikiosis, *On the structure of
spectral and tiling subsets of cyclic groups*, Forum Math.
Sigma 10:e23 (2022), arXiv:2005.05800; Song–Wang §1.2 mask
notation via 87A2 (`mask87 X s t = X[p^s q^t]`, CRT
coordinates `ZMod (p^a) × ZMod (q^b)`).

## Source mapping, and where the mate enters

The A-shore conclusion is the *thin* pair
`mask87 A 1 0 = 0 ∧ mask87 A 0 1 = 0`, i.e. `A(ζ_p) =
A(ζ_q) = 0` in Theorem 10.9(3), equation (10.8).
Proposition 10.4's pure part is a different pair: it states
the *full-level* zeros `A(ζ_{p^m}) = A(ζ_{q^n}) = 0`
(`mask87 A a 0 = mask87 A 0 b = 0`), and by itself does not
give the thin zeros.  In the source the thin zeros come
from the cycle-difference observation preceding (10.1):
a nontiling spectral shore at a divisibility-minimal
modulus is a disjoint union of `p`- and `q`-cycles, not
exclusively of either kind (Theorem 5.2 Lam–Leung +
Corollary 8.3 + Proposition 8.4), hence its difference set
meets both pure prime-order classes
`(N/p)·Z_N^* ∪ (N/q)·Z_N^*`, and Theorem 3.3(i) then gives
the *mate's* thin zeros.  Applied to the shore `A` this
yields `B(ζ_p) = B(ζ_q) = 0` unconditionally at the maximal
counterexample (proved here as `pureB_thin90`).  Applied
with shores swapped it yields `A(ζ_p) = A(ζ_q) = 0`, but
that application needs the mate shore `B` itself to be a
nontiling spectral shore at the minimal modulus, i.e.
Malikiosis Corollary 10.7 (`B ∈ Fmax(N)`, via Lemma 10.5
(wT1); 89E1 residual `hMate89`, batch90 line A1).  That
dependence is therefore **not** assumed away: the target
theorem `pureA90` carries it as the explicit literal
hypothesis `hBnotile : ¬ ∃ D, TilesWith B D`, to be fed by
the integration line from A1's result.  No new supply
`Prop` is introduced.  The corrected Lemma 10.3 comparison
(89A1, requiring `mask87 A 0 1 = 0`) is not used, so there
is no circularity through the false unrestricted `hPart`
shape.

Primitivity direction (89E1 header warning): primitivity
of both shores is *derived* here from Proposition 8.2
(89A2 `primitive_of_minimal89`, inside
`theorem10_9_prereq89`) and used only through Corollary 8.3
to get the full mixed zero `mask87 B a b = 0`
(`B(ζ_N) = 0`).  Primitivity alone does not imply the thin
zeros (88A3 `primitive_of_pure_zeros88A3` is the converse
direction); the thin zeros come from non-exclusivity
(Proposition 8.4 for the nontiling shore; Corollary 10.8
for the mate, here obtained by applying Proposition 8.4
to the swapped pair under `hBnotile`) plus the Lam–Leung
decomposition.  Membership is explicit throughout: the
pure differences are exhibited as pairs `y z ∈ B` with
`z - y = ((p^(a-1)·u : ℕ), 0)`, `u` prime to `p`
(resp. `(0, (q^(b-1)·v : ℕ))`), and Song–Wang (1.1)
(87A2 `mask87_eq_zero_of_diff87`) converts them to the
mask zeros.

## What is proved here

* `exists_pureP_diff90`: if `mask87 X a b = 0`
  (`X(ζ_N) = 0`) and `X` is not a union of `q`-cycles
  (`¬ qCycleUnion87 X`, i.e. not exclusively `q`-cycles in
  the Theorem 5.2 decomposition), then `X` contains a pure
  order-`p` difference.  Proof: Lam–Leung top-fiber table
  (88A1 `lamLeung_mask87_decomp88A1` at levels `(a, b)`);
  if no such difference existed, the `p`-cycle part `β` of
  every table would vanish (a positive `β k` occupies two
  `p`-children in one exact second coordinate), so every
  top cell count is independent of the `q`-child index;
  top cells are singletons, hence membership is invariant
  under the order-`q` shift, i.e. `X` is a union of
  `q`-cycles, contradiction.  Note this route needs
  neither `mask87 X 0 b = 0` (the Proposition 10.4 pure
  full zero of the same shore, another line's output) nor
  an index `m_p(X) ≥ 1`: the `s = 0`-only nonvanishing
  edge case that blocks the `exists_m87` + 89A1
  `lamLeung_pure_diff89A1` route is excluded by the
  top-fiber argument itself.
* `exists_pureQ_diff90`: symmetric form by coordinate swap
  (88A2 `swap88`): `mask87 X a b = 0` and
  `¬ pCycleUnion87 X` give a pure order-`q` difference.
* `pureA_of_not_exclusive90`: spectral pair `(A, B)` with
  `B` not exclusively `p`- or `q`-cycles and
  `mask87 B a b = 0` gives `A[p] = A[q] = 0`.
* `pureB_thin90`: at the exact 89E1 maximal-counterexample
  antecedent (no mate hypothesis), the mate thin zeros
  `mask87 B 1 0 = 0 ∧ mask87 B 0 1 = 0` — the (10.1)
  conclusion for the shore `A` itself.
* `pureA90`: the target.  Exact 89E1 `hPure89` antecedent
  (ordered primes `p < q`, `1 ≤ a`, `1 ≤ b`, spectral pair,
  `A.Nonempty`, `A` nontiling, maximum cardinality,
  smaller-exponent-sum both-shores tiling) **plus** the
  explicit literal mate-nontiling hypothesis
  `hBnotile : ¬ ∃ D, TilesWith B D` (Corollary 10.7 /
  `hMate89` at this instance), concluding
  `mask87 A 1 0 = 0 ∧ mask87 A 0 1 = 0`.  Maximum
  cardinality is part of the literal antecedent but is not
  needed for this implication (only minimality +
  nontiling of each shore, via Proposition 8.2/8.4).

## Residual (exact, NOT proved here)

Mate nontiling `¬ ∃ D, TilesWith B D` at the maximal
counterexample (Corollary 10.7 via Lemma 10.5 (wT1);
89E1 `hMate89`; batch90 line A1).  Without it, the source
argument gives only the mate thin zeros `pureB_thin90`;
the A-shore thin zeros are exactly the swapped
application.  The B-shore full zeros
`mask87 B 0 b = 0 ∧ mask87 B a 0 = 0` (Proposition 10.4
pure part for the mate shore) are another line's output
and are neither proved nor needed here.  PAQBR is not
claimed unconditional.
-/

namespace Paqbr90A2

open Finset

/-- **Pure order-`p` difference from non-exclusivity**
(Malikiosis Theorem 5.2 + (10.1) difference step): if
`X(ζ_N) = 0` and `X` is not a union of `q`-cycles, then
`X` contains two points differing by a pure element of
exact order `p`. -/
theorem exists_pureP_diff90 {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hzero : Paqbr87A2.mask87 X a b = 0)
    (hnot : ¬ Paqbr87A2.qCycleUnion87 X) :
    ∃ y ∈ X, ∃ z ∈ X, y ≠ z ∧ ∃ u : ℕ, Nat.Coprime u p ∧
      z - y = (((p ^ (a - 1) * u : ℕ) : ZMod (p ^ a)), 0) := by
  classical
  -- First the residue form of the difference.
  obtain ⟨y, hy, z, hz, hz2, hagree, hdiff⟩ :
      ∃ y ∈ X, ∃ z ∈ X, z.2 = y.2
        ∧ z.1.val % p ^ (a - 1) = y.1.val % p ^ (a - 1)
        ∧ z.1.val % p ^ a ≠ y.1.val % p ^ a := by
    by_contra hpair
    push Not at hpair
    apply hnot
    intro x
    -- Top-fiber digits of `x`.
    set g := x.1.val % p ^ (a - 1) with hgdef
    set j := x.1.val / p ^ (a - 1) with hjdef
    set h := x.2.val % q ^ (b - 1) with hhdef
    set k := x.2.val / q ^ (b - 1) with hkdef
    have hg : g < p ^ (a - 1) :=
      Nat.mod_lt _ (pow_pos hp.pos _)
    have hh : h < q ^ (b - 1) :=
      Nat.mod_lt _ (pow_pos hq.pos _)
    have hj : j < p := by
      rw [hjdef, Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)]
      calc x.1.val < p ^ a := ZMod.val_lt _
        _ = p * p ^ (a - 1) := by
            rw [← pow_succ']
            congr 1
            omega
    have hk : k < q := by
      rw [hkdef, Nat.div_lt_iff_lt_mul (pow_pos hq.pos _)]
      calc x.2.val < q ^ b := ZMod.val_lt _
        _ = q * q ^ (b - 1) := by
            rw [← pow_succ']
            congr 1
            omega
    have hx1 : x.1.val = g + j * p ^ (a - 1) := by
      have h1 := Nat.mod_add_div x.1.val (p ^ (a - 1))
      rw [← hgdef, ← hjdef, Nat.mul_comm] at h1
      exact h1.symm
    have hx2 : x.2.val = h + k * q ^ (b - 1) := by
      have h1 := Nat.mod_add_div x.2.val (q ^ (b - 1))
      rw [← hhdef, ← hkdef, Nat.mul_comm] at h1
      exact h1.symm
    -- Lam–Leung table of the top fiber `(g, h)`.
    obtain ⟨α, β, j0, -, -, htab⟩ :=
      Paqbr88A1.lamLeung_mask87_decomp88A1 hp hq hpq ha
        (le_refl a) hb (le_refl b) X hzero hg hh
    -- No pure difference forces the `p`-cycle part `β ≡ 0`:
    -- a positive `β k''` occupies the two `p`-children
    -- `0, 1` in the exact second coordinate `h + k''·q^(b-1)`.
    have hβ : ∀ k'' : ℕ, k'' < q → β k'' = 0 := by
      intro k'' hk''
      by_contra hβk
      have hpos : 0 < β k'' := Nat.pos_of_ne_zero hβk
      have hcell0 := htab 0 k'' hp.pos hk''
      have hcell1 := htab 1 k'' hp.two_le hk''
      obtain ⟨y, hyf⟩ := Finset.card_pos.mp
        (by rw [hcell0]; omega :
          0 < (X.filter (fun w => w.1.val % p ^ a
              = g + 0 * p ^ (a - 1)
            ∧ w.2.val % q ^ b
              = h + k'' * q ^ (b - 1))).card)
      obtain ⟨z, hzf⟩ := Finset.card_pos.mp
        (by rw [hcell1]; omega :
          0 < (X.filter (fun w => w.1.val % p ^ a
              = g + 1 * p ^ (a - 1)
            ∧ w.2.val % q ^ b
              = h + k'' * q ^ (b - 1))).card)
      rw [Finset.mem_filter] at hyf hzf
      obtain ⟨hyX, hy1, hy2⟩ := hyf
      obtain ⟨hzX, hz1, hz2'⟩ := hzf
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
      have hagree' : z.1.val % p ^ (a - 1)
          = y.1.val % p ^ (a - 1) := by
        have e1 : z.1.val % p ^ (a - 1) = g := by
          have h1 := congrArg (· % p ^ (a - 1)) hz1
          rw [Nat.mod_mod_of_dvd _
            (pow_dvd_pow p (by omega : a - 1 ≤ a)),
            Paqbr88A2.mod_child88 hg] at h1
          exact h1
        have e2 : y.1.val % p ^ (a - 1) = g := by
          have h1 := congrArg (· % p ^ (a - 1)) hy1
          rw [Nat.mod_mod_of_dvd _
            (pow_dvd_pow p (by omega : a - 1 ≤ a))] at h1
          simpa [Nat.mod_eq_of_lt hg] using h1
        rw [e1, e2]
      have hne : z.1.val % p ^ a ≠ y.1.val % p ^ a := by
        rw [hz1, hy1]
        simp only [zero_mul, add_zero, one_mul]
        have hpos' : 0 < p ^ (a - 1) := pow_pos hp.pos _
        omega
      exact hne (hpair y hyX z hzX hsecond hagree')
    -- Hence every top cell in this fiber has count `α j`,
    -- independent of the `q`-child index.
    have hcell : ∀ k' : ℕ, k' < q →
        (X.filter (fun w => w.1.val % p ^ a
              = g + j * p ^ (a - 1)
            ∧ w.2.val % q ^ b
              = h + k' * q ^ (b - 1))).card = α j := by
      intro k' hk'
      rw [htab j k' hj hk', hβ k' hk', add_zero]
    -- A top cell is the singleton of its canonical point,
    -- or empty.
    set c : ℕ → ZMod (p ^ a) × ZMod (q ^ b) := fun k' =>
      (((g + j * p ^ (a - 1) : ℕ) : ZMod (p ^ a)),
        ((h + k' * q ^ (b - 1) : ℕ) : ZMod (q ^ b))) with hcdef
    have hfilter : ∀ k' : ℕ, k' < q →
        X.filter (fun w => w.1.val % p ^ a
              = g + j * p ^ (a - 1)
            ∧ w.2.val % q ^ b
              = h + k' * q ^ (b - 1))
          = if c k' ∈ X then {c k'} else ∅ := by
      intro k' hk'
      ext w
      by_cases hcX : c k' ∈ X
      · rw [ite_eq_left hcX]
        constructor
        · intro hw
          rw [Finset.mem_filter] at hw
          obtain ⟨hwX, hw1, hw2⟩ := hw
          have hwval1 : w.1.val = g + j * p ^ (a - 1) := by
            rw [← hw1, Nat.mod_eq_of_lt (ZMod.val_lt w.1)]
          have hwval2 : w.2.val = h + k' * q ^ (b - 1) := by
            rw [← hw2, Nat.mod_eq_of_lt (ZMod.val_lt w.2)]
          rw [Finset.mem_singleton]
          apply Prod.ext
          · show w.1 = ((g + j * p ^ (a - 1) : ℕ) :
                ZMod (p ^ a))
            rw [← hwval1, ZMod.natCast_zmod_val]
          · show w.2 = ((h + k' * q ^ (b - 1) : ℕ) :
                ZMod (q ^ b))
            rw [← hwval2, ZMod.natCast_zmod_val]
        · intro hw
          rw [Finset.mem_singleton] at hw
          subst hw
          rw [Finset.mem_filter]
          refine ⟨hcX, ?_, ?_⟩
          · show ((g + j * p ^ (a - 1) : ℕ) :
                ZMod (p ^ a)).val % p ^ a
              = g + j * p ^ (a - 1)
            rw [ZMod.val_natCast, Nat.mod_mod,
              Nat.mod_eq_of_lt (by
                have h1 : g + j * p ^ (a - 1) = x.1.val :=
                  hx1.symm
                rw [h1]
                exact ZMod.val_lt x.1)]
          · show ((h + k' * q ^ (b - 1) : ℕ) :
                ZMod (q ^ b)).val % q ^ b
              = h + k' * q ^ (b - 1)
            rw [ZMod.val_natCast, Nat.mod_mod,
              Nat.mod_eq_of_lt (by
                have hlt : k' * q ^ (b - 1) + q ^ (b - 1)
                    ≤ q * q ^ (b - 1) := by
                  calc k' * q ^ (b - 1) + q ^ (b - 1)
                      = (k' + 1) * q ^ (b - 1) := by ring
                    _ ≤ q * q ^ (b - 1) :=
                        Nat.mul_le_mul_right _ (by omega)
                have hqb : q ^ b = q * q ^ (b - 1) := by
                  rw [← pow_succ']
                  congr 1
                  omega
                omega)]
      · rw [ite_eq_right hcX]
        constructor
        · intro hw
          rw [Finset.mem_filter] at hw
          obtain ⟨hwX, hw1, hw2⟩ := hw
          exfalso
          apply hcX
          have hwval1 : w.1.val = g + j * p ^ (a - 1) := by
            rw [← hw1, Nat.mod_eq_of_lt (ZMod.val_lt w.1)]
          have hwval2 : w.2.val = h + k' * q ^ (b - 1) := by
            rw [← hw2, Nat.mod_eq_of_lt (ZMod.val_lt w.2)]
          have hwc : w = c k' := by
            apply Prod.ext
            · show w.1 = ((g + j * p ^ (a - 1) : ℕ) :
                  ZMod (p ^ a))
              rw [← hwval1, ZMod.natCast_zmod_val]
            · show w.2 = ((h + k' * q ^ (b - 1) : ℕ) :
                  ZMod (q ^ b))
              rw [← hwval2, ZMod.natCast_zmod_val]
          rw [← hwc]
          exact hwX
        · intro hw
          exact absurd hw (Finset.notMem_empty w)
    -- `x` and its order-`q` shift are the canonical points
    -- of the cells `k` and `(k+1) % q`.
    have hxc : x = c k := by
      apply Prod.ext
      · show x.1 = ((g + j * p ^ (a - 1) : ℕ) :
            ZMod (p ^ a))
        rw [← hx1, ZMod.natCast_zmod_val]
      · show x.2 = ((h + k * q ^ (b - 1) : ℕ) :
            ZMod (q ^ b))
        rw [← hx2, ZMod.natCast_zmod_val]
    have hshiftc : x + (0, ((q ^ (b - 1) : ℕ) :
          ZMod (q ^ b))) = c ((k + 1) % q) := by
      apply Prod.ext
      · show x.1 + 0 = ((g + j * p ^ (a - 1) : ℕ) :
            ZMod (p ^ a))
        rw [add_zero, ← hx1, ZMod.natCast_zmod_val]
      · show x.2 + ((q ^ (b - 1) : ℕ) : ZMod (q ^ b))
          = ((h + ((k + 1) % q) * q ^ (b - 1) : ℕ) :
              ZMod (q ^ b))
        have hx2cast : x.2
            = ((h + k * q ^ (b - 1) : ℕ) : ZMod (q ^ b)) := by
          rw [← hx2, ZMod.natCast_zmod_val]
        rw [hx2cast, ← Nat.cast_add]
        by_cases hk1 : k + 1 < q
        · rw [Nat.mod_eq_of_lt hk1]
          congr 1
          ring
        · have hkq : k + 1 = q := by omega
          rw [hkq, Nat.mod_self]
          simp only [zero_mul, add_zero]
          apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
          have heq : h + k * q ^ (b - 1) + q ^ (b - 1)
              = h + q ^ b := by
            have h1 : k * q ^ (b - 1) + q ^ (b - 1)
                = q * q ^ (b - 1) := by
              rw [← hkq]
              ring
            have h2 : q * q ^ (b - 1) = q ^ b := by
              rw [← pow_succ']
              congr 1
              omega
            omega
          rw [heq, Nat.ModEq, Nat.add_mod_right]
    -- Equal cell counts give equal membership.
    have hk' : (k + 1) % q < q := Nat.mod_lt _ hq.pos
    have hcount : (X.filter (fun w => w.1.val % p ^ a
              = g + j * p ^ (a - 1)
            ∧ w.2.val % q ^ b
              = h + k * q ^ (b - 1))).card
        = (X.filter (fun w => w.1.val % p ^ a
              = g + j * p ^ (a - 1)
            ∧ w.2.val % q ^ b
              = h + ((k + 1) % q) * q ^ (b - 1))).card := by
      rw [hcell k hk, hcell ((k + 1) % q) hk']
    rw [hfilter k hk, hfilter ((k + 1) % q) hk'] at hcount
    rw [hxc]
    have hshiftc' : c k + (0, ((q ^ (b - 1) : ℕ) :
          ZMod (q ^ b))) = c ((k + 1) % q) := by
      rw [← hxc]
      exact hshiftc
    rw [hshiftc']
    by_cases hc1 : c k ∈ X <;>
      by_cases hc2 : c ((k + 1) % q) ∈ X <;>
      simp [hc1, hc2] at hcount ⊢
  -- Convert the residue pair to the exact difference.
  have hyz : y ≠ z := by
    intro h1
    apply hdiff
    rw [← h1]
  have hdvd : p ^ (a - 1) ∣ (z.1 - y.1).val :=
    Paqbr88A1.dvd_val_sub88A1
      (pow_dvd_pow p (by omega : a - 1 ≤ a)) hagree
  have hndvd : ¬ p ^ a ∣ (z.1 - y.1).val := by
    intro hd
    exact hdiff (Paqbr88A1.modEq_of_dvd_val_sub88A1
      (pow_dvd_pow p (le_refl a)) hd)
  obtain ⟨u, hu, hu_eq⟩ :=
    Paqbr88A1.exists_coprime_mul_eq_of_val88A1 (ℓ := p)
      (B := a) (L := 1) hp
      (Nat.mod_eq_zero_of_dvd hdvd)
      (by
        have e : a - 1 + 1 = a := by omega
        rw [e]
        exact fun hmod => hndvd (Nat.dvd_of_mod_eq_zero hmod))
  refine ⟨y, hy, z, hz, hyz, u, hu, ?_⟩
  apply Prod.ext
  · show z.1 - y.1 = _
    exact hu_eq
  · show z.2 - y.2 = 0
    rw [hz2, sub_self]

/-- **Pure order-`q` difference from non-exclusivity**
(symmetric form, by coordinate swap). -/
theorem exists_pureQ_diff90 {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {X : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hzero : Paqbr87A2.mask87 X a b = 0)
    (hnot : ¬ Paqbr87A2.pCycleUnion87 X) :
    ∃ y ∈ X, ∃ z ∈ X, y ≠ z ∧ ∃ v : ℕ, Nat.Coprime v q ∧
      z - y = (0, ((q ^ (b - 1) * v : ℕ) : ZMod (q ^ b))) := by
  obtain ⟨y', hy', z', hz', hy'z', v, hv, hdiff⟩ :=
    exists_pureP_diff90 hq hp (Ne.symm hpq) hb ha
      (X := Paqbr88A2.swap88 X)
      (by
        rw [Paqbr88A2.mask_swap88]
        exact hzero)
      (fun h => hnot (Paqbr88A2.pCycleUnion_iff_swap88.mpr h))
  refine ⟨y'.swap, Paqbr88A2.mem_swap88.mp hy',
    z'.swap, Paqbr88A2.mem_swap88.mp hz', ?_, v, hv, ?_⟩
  · intro h1
    apply hy'z'
    have h2 := congrArg Prod.swap h1
    simpa using h2
  · apply Prod.ext
    · show z'.2 - y'.2 = 0
      have h2 := congrArg Prod.snd hdiff
      simpa using h2
    · show z'.1 - y'.1
        = ((q ^ (b - 1) * v : ℕ) : ZMod (q ^ b))
      have h1 := congrArg Prod.fst hdiff
      simpa using h1

/-- **A-shore thin zeros from mate non-exclusivity**
(Malikiosis (10.1) with shores swapped + Theorem 3.3(i)
via Song–Wang (1.1)): if the mate `B` of a spectral pair
`(A, B)` satisfies `B(ζ_N) = 0` and is not exclusively a
union of `p`- or `q`-cycles, then `A[p] = A[q] = 0`.  The
pure differences in `B` are exhibited explicitly
(`exists_pureP_diff90` / `exists_pureQ_diff90`). -/
theorem pureA_of_not_exclusive90 {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B)
    (hBp : ¬ Paqbr87A2.pCycleUnion87 B)
    (hBq : ¬ Paqbr87A2.qCycleUnion87 B)
    (hBN : Paqbr87A2.mask87 B a b = 0) :
    Paqbr87A2.mask87 A 1 0 = 0
      ∧ Paqbr87A2.mask87 A 0 1 = 0 := by
  constructor
  · obtain ⟨y, hy, z, hz, hyz, u, hu, hdiff⟩ :=
      exists_pureP_diff90 hp hq hpq ha hb hBN hBq
    apply Paqbr87A2.mask87_eq_zero_of_diff87 hp hq hpq ha hb
      hspec hy hz hyz hu (Nat.coprime_one_left q)
    rw [hdiff]
    simp
  · obtain ⟨y, hy, z, hz, hyz, v, hv, hdiff⟩ :=
      exists_pureQ_diff90 hp hq hpq ha hb hBN hBp
    apply Paqbr87A2.mask87_eq_zero_of_diff87 hp hq hpq ha hb
      hspec hy hz hyz (Nat.coprime_one_left p) hv
    rw [hdiff]
    simp

/-- **Mate thin zeros at the maximal counterexample,
unconditional** (Malikiosis (10.1) for the shore `A`
itself): at the exact 89E1 maximal-counterexample
antecedent, `B[p] = B[q] = 0`.  Proposition 8.2/8.4 for
the nontiling shore `A` (89A2 `theorem10_9_prereq89`:
both shores primitive, `A` not exclusively cycles,
`A(ζ_N) = 0` by Corollary 8.3) plus the Lam–Leung
pure-difference step.  No mate hypothesis is needed for
this direction; contrast `pureA90`. -/
theorem pureB_thin90 {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B) (hA : A.Nonempty)
    (hnotile : ¬ ∃ D, Paqbr82D2.TilesWith A D)
    (_hmax : ∀ X : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
      X.Nonempty → (∃ Y, Paqbr83C3.SpectralPair2 X Y) →
      (¬ ∃ D, Paqbr82D2.TilesWith X D) → X.card ≤ A.card)
    (hmin : ∀ a' b' : ℕ, 1 ≤ a' → 1 ≤ b' → a' + b' < a + b →
      ∀ _ : NeZero (p ^ a'), ∀ _ : NeZero (q ^ b'),
      ∀ X Y : Finset (ZMod (p ^ a') × ZMod (q ^ b')),
        Paqbr83C3.SpectralPair2 X Y → X.Nonempty →
        (∃ D, Paqbr82D2.TilesWith X D)
          ∧ ∃ D, Paqbr82D2.TilesWith Y D) :
    Paqbr87A2.mask87 B 1 0 = 0
      ∧ Paqbr87A2.mask87 B 0 1 = 0 := by
  have hmin' : Paqbr89A2.MinimalModulus89 p q a b := hmin
  obtain ⟨-, -, hAp, hAq, hAN, -⟩ :=
    Paqbr89A2.theorem10_9_prereq89 hp hq (ne_of_lt hpq) ha hb
      hspec hA hnotile hmin'
  exact pureA_of_not_exclusive90 hp hq (ne_of_lt hpq) ha hb
    hspec.symm hAp hAq hAN

/-- **Target: A-shore thin pure zeros** (Theorem 10.9(3) /
(10.8), the A half of 89E1 `hPure89`), at the exact
`hPure89` maximal-counterexample antecedent **plus** the
explicit literal mate-nontiling hypothesis
`hBnotile : ¬ ∃ D, TilesWith B D` (Malikiosis
Corollary 10.7 via Lemma 10.5 (wT1); 89E1 `hMate89` at
this instance, batch90 line A1 — to be fed by the
integration line; not proved here).  With `B` nontiling,
Proposition 8.4 applied to the swapped pair `(B, A)`
(89A2 `theorem10_9_prereq89`) gives mate non-exclusivity
(Corollary 10.8) and, via Corollary 8.3 from primitivity
(Proposition 8.2), `B(ζ_N) = 0`; the Lam–Leung
pure-difference step then gives `A[p] = A[q] = 0`.
Maximum cardinality `_hmax` is part of the literal
antecedent but is not needed for this implication. -/
theorem pureA90 {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B) (hA : A.Nonempty)
    (_hnotile : ¬ ∃ D, Paqbr82D2.TilesWith A D)
    (_hmax : ∀ X : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
      X.Nonempty → (∃ Y, Paqbr83C3.SpectralPair2 X Y) →
      (¬ ∃ D, Paqbr82D2.TilesWith X D) → X.card ≤ A.card)
    (hmin : ∀ a' b' : ℕ, 1 ≤ a' → 1 ≤ b' → a' + b' < a + b →
      ∀ _ : NeZero (p ^ a'), ∀ _ : NeZero (q ^ b'),
      ∀ X Y : Finset (ZMod (p ^ a') × ZMod (q ^ b')),
        Paqbr83C3.SpectralPair2 X Y → X.Nonempty →
        (∃ D, Paqbr82D2.TilesWith X D)
          ∧ ∃ D, Paqbr82D2.TilesWith Y D)
    (hBnotile : ¬ ∃ D, Paqbr82D2.TilesWith B D) :
    Paqbr87A2.mask87 A 1 0 = 0
      ∧ Paqbr87A2.mask87 A 0 1 = 0 := by
  have hmin' : Paqbr89A2.MinimalModulus89 p q a b := hmin
  have hB : B.Nonempty := by
    rw [← Finset.card_pos, ← hspec.1, Finset.card_pos]
    exact hA
  obtain ⟨-, -, hBp, hBq, hBN, -⟩ :=
    Paqbr89A2.theorem10_9_prereq89 hp hq (ne_of_lt hpq) ha hb
      hspec.symm hB hBnotile hmin'
  exact pureA_of_not_exclusive90 hp hq (ne_of_lt hpq) ha hb
    hspec hBp hBq hBN

/-! ## Regression (`p = 2` genuinely called) -/

/-- Regression at `p = 2, q = 3`, arbitrary exponents
`a, b ≥ 1`: both thin-zero packages genuinely called
under the maximal-counterexample antecedent, the A-shore
one under the explicit mate-nontiling hypothesis. -/
theorem regression90A2 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∀ A B : Finset (ZMod (2 ^ a) × ZMod (3 ^ b)),
      Paqbr83C3.SpectralPair2 A B → A.Nonempty →
      (¬ ∃ D, Paqbr82D2.TilesWith A D) →
      (∀ X : Finset (ZMod (2 ^ a) × ZMod (3 ^ b)),
        X.Nonempty → (∃ Y, Paqbr83C3.SpectralPair2 X Y) →
        (¬ ∃ D, Paqbr82D2.TilesWith X D) → X.card ≤ A.card) →
      (∀ a' b' : ℕ, 1 ≤ a' → 1 ≤ b' → a' + b' < a + b →
        ∀ _ : NeZero (2 ^ a'), ∀ _ : NeZero (3 ^ b'),
        ∀ X Y : Finset (ZMod (2 ^ a') × ZMod (3 ^ b')),
          Paqbr83C3.SpectralPair2 X Y → X.Nonempty →
          (∃ D, Paqbr82D2.TilesWith X D)
            ∧ ∃ D, Paqbr82D2.TilesWith Y D) →
      (¬ ∃ D, Paqbr82D2.TilesWith B D) →
      (Paqbr87A2.mask87 A 1 0 = 0
        ∧ Paqbr87A2.mask87 A 0 1 = 0)
      ∧ (Paqbr87A2.mask87 B 1 0 = 0
        ∧ Paqbr87A2.mask87 B 0 1 = 0) := by
  haveI : NeZero (2 ^ a) := ⟨pow_ne_zero a (by norm_num)⟩
  haveI : NeZero (3 ^ b) := ⟨pow_ne_zero b (by norm_num)⟩
  intro A B hspec hA hnotile hmax hmin hBnotile
  exact ⟨pureA90 (by norm_num) (by norm_num) (by norm_num)
      ha hb hspec hA hnotile hmax hmin hBnotile,
    pureB_thin90 (by norm_num) (by norm_num) (by norm_num)
      ha hb hspec hA hnotile hmax hmin⟩

#check @exists_pureP_diff90
#check @exists_pureQ_diff90
#check @pureA_of_not_exclusive90
#check @pureB_thin90
#check @pureA90
#check @regression90A2

#print axioms exists_pureP_diff90
#print axioms exists_pureQ_diff90
#print axioms pureA_of_not_exclusive90
#print axioms pureB_thin90
#print axioms pureA90
#print axioms regression90A2

end Paqbr90A2
