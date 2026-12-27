module

public import Mathlib
public import PaqBRC.PaqbrBatch88B2
public import PaqBRC.PaqbrBatch88C2
public import PaqBRC.PaqbrBatch89B2
public import PaqBRC.PaqbrBatch90B2

@[expose] public section

/-!
# Batch91 C1: Lemma 4.4 component `R_v` — base `v = 0` and one
# faithful Theorem 2 step on the actual data

Source: Song–Wang, arXiv:2611.38476v1, §4.4 (Lemma 4.4),
consuming §3.3 Theorem 2 as a literal hypothesis `hThm2`
(batch91 B-lines), 88C1/90B2 actual Lemma 4.3 projections and
orthogonality, 89B2 Lemma 2.4 (`lemma24_RdSupp89`), and 88B2
`RdSupp88` (component form of `R_d`).

## What is proved

* `base_RdSupp91C1` — **base `v = 0`, component form**: for
  `α < q`, `u < p^a`, and `F_{0,u}` **nonempty**
  (`repSet88C1 q b (cycleCol88C1 0 u B)` nonempty), the actual
  weight `w_{X_{0,0,α}}` satisfies `RdSupp88 p 0 ζ' F_{0,u}
  (q^(b-1)) w`.  Route: total weight `σ = 1` (`A[q] = 0` count),
  `P(F_{0,u}, w)` an orthogonal projection by Lemma 4.2
  `α`-commutation via 90B2 `weightProj_orth_of_comm90` (the
  `v = 0` case of Lemma 4.3), every occurring frequency has
  multiplicity `1` at level `0` (`cnt_freq_zero_level_eq_one91C1`:
  representatives share the fixed `p`-coordinate `u`, so the
  frequency `y_q` determines the representative), hence the
  saturated frequency `cnt·σ = 1` for 89B2 Lemma 2.4.  This is
  the usable form of "`P = I` at `v = 0`": diagonal `σ = 1`
  plus saturation, fed into Lemma 2.4.
* `RdSupp_empty_index_iff91C1` / `not_saturated_of_empty91C1` —
  **the empty-list obstruction, exact**: if the frequency list
  is empty, `RdSupp88 p d ζ z n w` is *equivalent* to every
  singleton weight `w x ∈ p^{-d}Z_(p)` (`x < n`), and no
  saturated frequency exists (`cnt ≡ 0`).  So for `u` with
  `F_{0,u}` empty, component `R_0` does **not** follow from
  Lemma 4.3/2.4 (`P = I` holds vacuously on the empty list and
  says nothing about `w`); the base must be taken at a `u`
  with `F_{0,u}` nonempty (a complete `q`-cycle column), as
  in the paper.  The same applies at every level: a step at
  `u` with `F_{v+1,u}` empty and parent class nonempty would
  need singleton child weights in `R_{v+1}`, which neither
  Theorem 2 (nonempty part `β₀` required) nor parent `R_v`
  on the (then empty) sublists supplies.
* `partEquiv91C1` — **sublist identification**: for
  `u < p^(a-v-1)`, `v+1 ≤ a`, the `β`-part sublist of
  `F_{v+1,u}` is literally `F_{v,u_β}`, `u_β = u + β·p^(a-v-1)`
  (same points, same frequencies), the identification 90B2
  `block_proj_interior90` used entrywise for `H_β`, here as an
  equiv transporting `RdSupp88` (`RdSupp_equiv91C1`,
  `sublist_RdSupp_of_parent91C1`: parent `R_v` at
  `(v, ε, α)` on `F_{v,u_β}` with weight `∑ i, w_i`
  (87C2 weight refinement) is exactly the `β`-sublist
  hypothesis of Theorem 2).
* `step91C1` — **one Lemma 4.4 step**: parent component
  `R_v` for every `β` (on `F_{v,u_β}`) implies child
  component `R_{v+1}` for every child class
  `(v+1, ε+i·p^v, α)` on `F_{v+1,u}`, consuming Theorem 2
  as the literal family hypothesis `hThm2` (distinct primes
  `p ≠ q`, `ω` primitive `p`-th root, `e = b-1`, `ζ'`
  primitive `q^(b-1)`-th root, `part = part90`, `z = freq88C1`,
  `w i =` child `rowWeight87C2`, `hP`/`horth`/`hH`, a nonempty
  part `β₀`, parent `RdSupp88` on the `β₀`-sublist with weight
  `∑ i, w i` ⟹ every child `RdSupp88 p (v+1)`).  The actual
  `hP` (88C1 Lemma 4.3), `horth` (90B2
  `conjPhase_orth_interior90`), `hH` (90B2
  `block_proj_interior90`), primitivity and nonnegativity are
  all proved here from the interior data, none assumed.
  `β₀` is chosen from a point of `F_{v+1,u}`; hence the step
  is stated under `parent class empty ∨ F_{v+1,u} nonempty`.
* **Vacuity**: empty parent class ⟹ every child class empty
  (`rowClass_child_eq_empty91C1`) ⟹ child weights are `0`
  ⟹ `RdSupp88` trivially (`RdSupp_empty_rowClass91C1`,
  `step91C1` first case, no `hThm2` consumed); a single empty
  child class likewise.  An empty `α`-class at `v = 0` is
  incompatible with `A[q] = 0` and `A` nonempty
  (`q·|A_α| = |A| > 0`), and without the mask hypothesis its
  weight is `0`, so `RdSupp_empty_rowClass91C1` covers it.

## Residual (exact)

`hThm2` itself (Theorem 2, B-lines) and, at integration, the
choice of `u` at each level with `F_{v+1,u}` nonempty (or
parent class empty) plus parent `R_v` at the corresponding
`u_β` for all `β`.  No supply `Prop` is introduced: `hThm2`
is an inline literal hypothesis of `step91C1`.
-/

namespace Paqbr91C1

open Finset Matrix

attribute [local instance] Classical.propDecidable

/-! ## Transport of `RdSupp88` along a frequency-preserving equiv -/

/-- Component weights depend only on the frequency multiset:
reindexing the frequency list by an equiv preserving
frequencies preserves `RdSupp88` (adjacency sums reindex). -/
theorem RdSupp_equiv91C1 {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) {p d : ℕ} (ζ : ℂ) {zI : I → ℤ} {zJ : J → ℤ}
    (hz : ∀ ξ : I, zJ (e ξ) = zI ξ) (n : ℕ) (w : ℕ → ℚ) :
    Paqbr88B2.RdSupp88 p d ζ zI n w
      ↔ Paqbr88B2.RdSupp88 p d ζ zJ n w := by
  have hadj : ∀ x y : ℕ,
      Paqbr87B2.adjSupp87B2 ζ zI n w x y
        ↔ Paqbr87B2.adjSupp87B2 ζ zJ n w x y := by
    intro x y
    unfold Paqbr87B2.adjSupp87B2 Paqbr83C1.RowAdj83C1
    have hsum : (∑ ξ : J, ζ ^ (((x : ℤ) - (y : ℤ)) * zJ ξ))
        = ∑ ξ : I, ζ ^ (((x : ℤ) - (y : ℤ)) * zI ξ) := by
      rw [← Fintype.sum_equiv e
        (fun ξ : I => ζ ^ (((x : ℤ) - (y : ℤ)) * zI ξ))
        (fun ξ : J => ζ ^ (((x : ℤ) - (y : ℤ)) * zJ ξ))
        (fun ξ => by rw [hz ξ])]
    rw [hsum]
  have hcomp : ∀ x y : ℕ,
      Paqbr87B2.compSupp87B2 ζ zI n w x y
        ↔ Paqbr87B2.compSupp87B2 ζ zJ n w x y := by
    intro x y
    constructor
    · intro h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hadj' ih =>
        exact Relation.ReflTransGen.trans ih
          (Relation.ReflTransGen.single ((hadj _ _).mp hadj'))
    · intro h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hadj' ih =>
        exact Relation.ReflTransGen.trans ih
          (Relation.ReflTransGen.single ((hadj _ _).mpr hadj'))
  have hweight : ∀ x : ℕ,
      Paqbr88B2.compWeight88 ζ zI n w x
        = Paqbr88B2.compWeight88 ζ zJ n w x := by
    intro x
    unfold Paqbr88B2.compWeight88 Paqbr88B2.compClass88
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_range]
    exact and_congr_right fun _ => hcomp x y
  constructor
  · intro h x hx
    rw [← hweight x]
    exact h x hx
  · intro h x hx
    rw [hweight x]
    exact h x hx

/-! ## Vacuity: zero weights and empty classes -/

/-- Zero weight satisfies `RdSupp88` at every level, on every
frequency list (component weights are `0`). -/
theorem RdSupp_of_weight_eq_zero91C1 {I : Type*} [Fintype I]
    {p d : ℕ} (hp : p.Prime) (ζ : ℂ) (z : I → ℤ) (n : ℕ)
    {w : ℕ → ℚ} (hw : ∀ t, w t = 0) :
    Paqbr88B2.RdSupp88 p d ζ z n w := by
  intro x _
  rw [Paqbr89B2.compWeight_eq_zero89 ζ z n w (hw x)]
  exact ⟨0, 1, hp.not_dvd_one, by simp⟩

/-- Empty row class: its actual weight is identically `0`,
hence `RdSupp88` at every level on every frequency list.
Covers empty parent, empty child, and (without the mask
hypothesis) empty `α`-class at `v = 0`. -/
theorem RdSupp_empty_rowClass91C1 {p q a b v ε α d : ℕ}
    (hp : p.Prime) [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))} {u : ℕ}
    (hempty : Paqbr87C2.rowClass87C2 A v ε α = ∅) :
    Paqbr88B2.RdSupp88 p d
      ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
      (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q) (b := b)
        (D := Paqbr88C1.cycleCol88C1 v u B))
      (q ^ (b - 1))
      (fun t : ℕ => Paqbr87C2.rowWeight87C2 A
        (Paqbr87C2.rowClass87C2 A v ε α) t) := by
  apply RdSupp_of_weight_eq_zero91C1 hp
  intro t
  unfold Paqbr87C2.rowWeight87C2
  rw [hempty]
  simp

/-- Empty parent class ⟹ every child class empty
(child `⊆` parent by the `p`-digit refinement). -/
theorem rowClass_child_eq_empty91C1 {p q a b v ε α i : ℕ}
    (hε : ε < p ^ v)
    {A : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hempty : Paqbr87C2.rowClass87C2 A v ε α = ∅) :
    Paqbr87C2.rowClass87C2 A (v + 1) (ε + i * p ^ v) α = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  rw [Paqbr87C2.mem_rowClass87C2] at hx
  have hparent : x ∈ Paqbr87C2.rowClass87C2 A v ε α := by
    rw [Paqbr87C2.mem_rowClass87C2]
    refine ⟨hx.1, ?_, hx.2.2⟩
    have hdvd : p ^ v ∣ p ^ (v + 1) := pow_dvd_pow p (Nat.le_succ v)
    have hmod : x.1.val % p ^ v
        = (x.1.val % p ^ (v + 1)) % p ^ v :=
      (Nat.mod_mod_of_dvd x.1.val hdvd).symm
    rw [hmod, hx.2.1, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hε]
  rw [hempty] at hparent
  exact absurd hparent (Finset.notMem_empty x)

/-! ## The empty frequency list: exact obstruction -/

/-- On an empty frequency list every component is a singleton:
component weight of `x < n` is `w x` itself (no adjacency,
since every row inner product is an empty sum). -/
theorem compWeight_empty_index91C1 {I : Type*} [Fintype I]
    [IsEmpty I] (ζ : ℂ) (z : I → ℤ) {n : ℕ} (w : ℕ → ℚ)
    {x : ℕ} (hx : x < n) :
    Paqbr88B2.compWeight88 ζ z n w x = w x := by
  have hclass : Paqbr88B2.compClass88 ζ z n w x = {x} := by
    ext y
    rw [Paqbr88B2.mem_compClass88, Finset.mem_singleton]
    constructor
    · rintro ⟨hy, hpath⟩
      rcases Relation.ReflTransGen.cases_head hpath with rfl
        | ⟨c, hadj, _⟩
      · rfl
      · exfalso
        exact hadj.2.2.2.2.2 (by simp)
    · rintro rfl
      exact ⟨hx, Relation.ReflTransGen.refl⟩
  rw [Paqbr88B2.compWeight88, hclass]
  simp

/-- **Empty-list `RdSupp88` is singleton-weight membership**:
exactly what Lemma 4.3/2.4 cannot supply when `F_{v,u}` is
empty.  Hence base/step at a given `u` need `F` nonempty
(or an empty row class, whose weights vanish). -/
theorem RdSupp_empty_index_iff91C1 {I : Type*} [Fintype I]
    [IsEmpty I] {p d : ℕ} (ζ : ℂ) (z : I → ℤ) (n : ℕ)
    (w : ℕ → ℚ) :
    Paqbr88B2.RdSupp88 p d ζ z n w
      ↔ ∀ x : ℕ, x < n → Paqbr83C1.InLocal83C1 p d (w x) := by
  constructor
  · intro h x hx
    rw [← compWeight_empty_index91C1 ζ z w hx]
    exact h x hx
  · intro h x hx
    rw [compWeight_empty_index91C1 ζ z w hx]
    exact h x hx

/-- No saturated frequency on an empty list: every
multiplicity is `0`, so Lemma 2.4's hypothesis
`cnt(a)·σ = 1` is unsatisfiable there. -/
theorem not_saturated_of_empty91C1 {I : Type*} [Fintype I]
    [DecidableEq I] [IsEmpty I] (z : I → ℤ) (n : ℕ)
    (w : ℕ → ℚ) :
    ¬ ∃ a : ℕ, a < n
      ∧ (Paqbr87B2.cnt87B2 z n a : ℚ)
          * Paqbr87B2.total87B2 n w = 1 := by
  rintro ⟨a, -, hsat⟩
  have hcnt : Paqbr87B2.cnt87B2 z n a = 0 := by
    unfold Paqbr87B2.cnt87B2
    simp
  rw [hcnt] at hsat
  simp at hsat

/-! ## Base `v = 0` -/

/-- Total weight at level `0` is exactly `1` (`A[q] = 0`
count `q·|A_α| = |A|`), the `σ = 1` behind "`P = I`". -/
theorem total_zero_level_eq_one91C1 {p q a b α : ℕ}
    (hq : q.Prime) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hA : A.Nonempty)
    (hmaskQ : Paqbr83C3.fourier2 A
      (0, ((q ^ (b - 1) : ℕ) : ZMod (q ^ b))) = 0)
    (hα : α < q) :
    Paqbr87B2.total87B2 (q ^ (b - 1))
        (fun t : ℕ => Paqbr87C2.rowWeight87C2 A
          (Paqbr87C2.rowClass87C2 A 0 0 α) t) = 1 := by
  have hcard : q * (Paqbr87C2.rowClass87C2 A 0 0 α).card
      = A.card := by
    rw [Paqbr88C2.rowClass87C2_zero_zero]
    exact Paqbr87C1.card_rowClassQ87C1 hq hb hmaskQ hα
  have htotal : Paqbr87C2.totalWeight87C2 A
        (Paqbr87C2.rowClass87C2 A 0 0 α) = 1 := by
    rw [Paqbr87C2.totalWeight_eq87C2 hq.pos hb A
      hA.card_pos.ne' 0 0 α hα]
    have h := congrArg (fun n : ℕ => (n : ℚ)) hcard
    push_cast at h
    rw [← h]
    refine div_self (mul_ne_zero (by exact_mod_cast hq.pos.ne') ?_)
    exact_mod_cast (fun hc => hA.card_pos.ne'
      (by rw [← hcard, hc, mul_zero]))
  exact htotal

/-- At level `0` every occurring frequency has multiplicity
exactly `1`: representatives of `F_{0,u}` all have
`p`-coordinate `u`, so the frequency `y_q` determines the
representative.  With `σ = 1` this is the saturated
frequency for Lemma 2.4. -/
theorem cnt_freq_zero_level_eq_one91C1 {p q a b u : ℕ}
    (hq : q.Prime) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (ξ : Paqbr88C1.repSet88C1 q b
      (Paqbr88C1.cycleCol88C1 0 u B)) :
    Paqbr87B2.cnt87B2
        (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q) (b := b)
          (D := Paqbr88C1.cycleCol88C1 0 u B))
        (q ^ (b - 1)) ξ.val.2.val = 1 := by
  classical
  have hL : 0 < q ^ (b - 1) := pow_pos hq.pos _
  have hfst : ∀ η : Paqbr88C1.repSet88C1 q b
        (Paqbr88C1.cycleCol88C1 0 u B), η.val.1.val = u := by
    intro η
    have hmem := (Paqbr88C1.mem_repSet88C1.mp η.property).1
    have hcol := (Paqbr88C1.cycleCol_properties88C1
      (p := p) (a := a) (v := 0) (u := u) (B := B) hq hb).2.2.2
      η.val hmem
    simp only [Nat.sub_zero] at hcol
    have hlt : η.val.1.val < p ^ a := ZMod.val_lt η.val.1
    rw [Nat.mod_eq_of_lt hlt] at hcol
    exact hcol
  have hsnd : ∀ η : Paqbr88C1.repSet88C1 q b
        (Paqbr88C1.cycleCol88C1 0 u B),
      η.val.2.val < q ^ (b - 1) :=
    fun η => (Paqbr88C1.mem_repSet88C1.mp η.property).2
  have hfilter : Finset.univ.filter
        (fun η : Paqbr88C1.repSet88C1 q b
            (Paqbr88C1.cycleCol88C1 0 u B) =>
          (Paqbr88C1.freq88C1 η % ((q ^ (b - 1) : ℕ) : ℤ)).toNat
            = ξ.val.2.val)
      = {ξ} := by
    ext η
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    have hfreq : ∀ θ : Paqbr88C1.repSet88C1 q b
          (Paqbr88C1.cycleCol88C1 0 u B),
        (Paqbr88C1.freq88C1 θ % ((q ^ (b - 1) : ℕ) : ℤ)).toNat
          = θ.val.2.val := by
      intro θ
      unfold Paqbr88C1.freq88C1
      rw [Int.emod_eq_of_lt (by positivity)
        (by exact_mod_cast hsnd θ)]
      exact Int.toNat_natCast _
    rw [hfreq η]
    constructor
    · intro h2
      apply Subtype.ext
      apply Prod.ext
      · apply ZMod.val_injective
        rw [hfst η, hfst ξ]
      · apply ZMod.val_injective
        exact h2
    · rintro rfl
      rfl
  unfold Paqbr87B2.cnt87B2
  rw [hfilter]
  simp

/-- **Lemma 4.4 base `v = 0`, component form**: at any
`u < p^a` with `F_{0,u}` nonempty, the actual weight of
`X_{0,0,α}` (`α < q`) has component `R_0` on `F_{0,u}`.
For `F_{0,u}` empty see `RdSupp_empty_index_iff91C1`:
component `R_0` there is singleton-weight membership, not
supplied by Lemma 4.3/2.4. -/
theorem base_RdSupp91C1 {p q a b u α : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B) (hA : A.Nonempty)
    (hmaskQ : Paqbr83C3.fourier2 A
      (0, ((q ^ (b - 1) : ℕ) : ZMod (q ^ b))) = 0)
    (_hu : u < p ^ a) (hα : α < q)
    (hF : (Paqbr88C1.repSet88C1 q b
      (Paqbr88C1.cycleCol88C1 0 u B)).Nonempty) :
    Paqbr88B2.RdSupp88 p 0
      ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
      (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q) (b := b)
        (D := Paqbr88C1.cycleCol88C1 0 u B))
      (q ^ (b - 1))
      (fun t : ℕ => Paqbr87C2.rowWeight87C2 A
        (Paqbr87C2.rowClass87C2 A 0 0 α) t) := by
  classical
  obtain ⟨y, hy⟩ := hF
  set ξ : Paqbr88C1.repSet88C1 q b
      (Paqbr88C1.cycleCol88C1 0 u B) := ⟨y, hy⟩ with hξdef
  have htotal := total_zero_level_eq_one91C1 hq hb hA hmaskQ hα
  have hprim : IsPrimitiveRoot
      ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
      (q ^ (b - 1)) := by
    have h := Paqbr88B1.isPrimitiveRoot_pow_q88 hq
      (Paqbr84C1.isPrimitiveRoot_stdAddChar_one (N := q ^ b)) hb
    simpa using h
  have hpdvdq : ¬ p ∣ q := by
    intro h
    rcases (Nat.dvd_prime hq).mp h with h1 | h1
    · exact hp.ne_one h1
    · exact hpq h1
  have hproj : Paqbr87B1.IsOrthProj
      (Paqbr88C1.weightProj88C1 A
        (Paqbr87C2.rowClass87C2 A 0 0 α)
        (Paqbr88C1.cycleCol88C1 0 u B)) := by
    apply Paqbr90B2.weightProj_orth_of_comm90 hp hq hb
      (Nat.zero_le a) hα hspec hA
    have hrow : Paqbr87C1.rowClass87C1 p q 0 0 α A
        = Paqbr87C1.rowClassQ87C1 q α A := by
      ext x
      simp [Paqbr87C1.mem_rowClass87C1,
        Paqbr87C1.mem_rowClassQ87C1, Nat.mod_one]
    rw [hrow]
    exact Paqbr87C1.diagProj_rowClassQ_commutes_colProj_inter87C1
      hq hb
  rw [Paqbr89E1.weightProj88C1_eq_proj89] at hproj
  have hsat : ∃ c : ℕ, c < q ^ (b - 1)
      ∧ (Paqbr87B2.cnt87B2
            (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q)
              (b := b)
              (D := Paqbr88C1.cycleCol88C1 0 u B))
            (q ^ (b - 1)) c : ℚ)
          * Paqbr87B2.total87B2 (q ^ (b - 1))
              (fun t : ℕ => Paqbr87C2.rowWeight87C2 A
                (Paqbr87C2.rowClass87C2 A 0 0 α) t) = 1 := by
    refine ⟨ξ.val.2.val,
      (Paqbr88C1.mem_repSet88C1.mp ξ.property).2, ?_⟩
    rw [cnt_freq_zero_level_eq_one91C1 hq hb ξ, htotal]
    norm_num
  have hσ : Paqbr83C1.InLocal83C1 p 0
      (Paqbr87B2.total87B2 (q ^ (b - 1))
        (fun t : ℕ => Paqbr87C2.rowWeight87C2 A
          (Paqbr87C2.rowClass87C2 A 0 0 α) t)) := by
    rw [htotal]
    exact ⟨1, 1, hp.not_dvd_one, by simp⟩
  exact Paqbr89B2.lemma24_RdSupp89 hp hq hpdvdq
    ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
    (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q) (b := b)
      (D := Paqbr88C1.cycleCol88C1 0 u B))
    (fun t : ℕ => Paqbr87C2.rowWeight87C2 A
      (Paqbr87C2.rowClass87C2 A 0 0 α) t)
    hprim Paqbr88C1.zeta'_ne_zero88C1
    Paqbr88C1.star_zeta'88C1
    (fun t => Paqbr87C2.rowWeight_nonneg87C2 A _ t)
    hproj.2 hsat hσ

/-! ## The `β`-part sublist is `F_{v,u_β}` -/

/-- Digit identification of the `β`-part of `F_{v+1,u}` with
`F_{v,u_β}`, `u_β = u + β·p^(a-v-1)` (same points; the
identification inside 90B2 `block_proj_interior90`, extracted
so `RdSupp88` can be transported along it). -/
noncomputable def partEquiv91C1 {p q a b v u : ℕ} (hp : 0 < p)
    (hva : v + 1 ≤ a) (hu : u < p ^ (a - (v + 1)))
    {B : Finset (ZMod (p ^ a) × ZMod (q ^ b))} (β : Fin p) :
    Paqbr88C1.repSet88C1 q b
        (Paqbr88C1.cycleCol88C1 v
          (u + (β : ℕ) * p ^ (a - (v + 1))) B)
      ≃ {y : Paqbr88C1.repSet88C1 q b
            (Paqbr88C1.cycleCol88C1 (v + 1) u B) //
          Paqbr90B2.part90 hp y = β} := by
  classical
  set P : ℕ := p ^ (a - (v + 1)) with hPdef
  have hPpos : 0 < P := pow_pos hp _
  have hpav : p ^ (a - v) = p * P := by
    rw [hPdef, ← pow_succ']
    congr 1
    omega
  set uβ : ℕ := u + (β : ℕ) * P with huβdef
  have hmem : ∀ (v' u' : ℕ) (y : ZMod (p ^ a) × ZMod (q ^ b)),
      y ∈ Paqbr88C1.cycleCol88C1 v' u' B
        ↔ y ∈ Paqbr87C1.completeQ87C1 (p := p) (a := a) q b B
          ∧ y ∈ B ∧ y.1.val % p ^ (a - v') = u' := by
    intro v' u' y
    simp [Paqbr88C1.cycleCol88C1, Paqbr87C1.mem_colClass87C1]
  have hdigit : ∀ y : ZMod (p ^ a) × ZMod (q ^ b),
      y.1.val % p ^ (a - v) = uβ
        → y.1.val % P = u ∧ (y.1.val / P) % p = (β : ℕ) := by
    intro y hy
    rw [hpav] at hy
    have hmod : y.1.val % (p * P)
        = y.1.val % P + P * ((y.1.val / P) % p) :=
      Paqbr87C1.mod_mul_eq87C1 hPpos hp
    have h1 : y.1.val % P = u := by
      have h2 : (y.1.val % (p * P)) % P = u := by
        rw [hy, huβdef, Nat.mul_comm (β : ℕ) P,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
      rw [Nat.mod_mod_of_dvd _
        (show P ∣ p * P from ⟨p, Nat.mul_comm p P⟩)] at h2
      exact h2
    refine ⟨h1, ?_⟩
    rw [hmod, h1] at hy
    rw [huβdef] at hy
    have h3 : P * ((y.1.val / P) % p) = P * (β : ℕ) := by
      have h4 := Nat.add_left_cancel hy
      rwa [Nat.mul_comm (β : ℕ) P] at h4
    exact Nat.mul_left_cancel hPpos h3
  have hcol : ∀ y : ZMod (p ^ a) × ZMod (q ^ b),
      y.1.val % P = u → (y.1.val / P) % p = (β : ℕ)
        → y.1.val % p ^ (a - v) = uβ := by
    intro y h1 h2
    rw [hpav, Paqbr87C1.mod_mul_eq87C1 hPpos hp, h1, h2,
      huβdef, Nat.mul_comm]
  exact
    { toFun := fun z =>
      ⟨⟨z.val, Paqbr88C1.mem_repSet88C1.mpr
          ⟨(hmem (v + 1) u z.val).mpr
            ⟨((hmem v uβ z.val).mp
                (Paqbr88C1.mem_repSet88C1.mp z.property).1).1,
              ((hmem v uβ z.val).mp
                (Paqbr88C1.mem_repSet88C1.mp z.property).1).2.1,
              (hdigit z.val
                ((hmem v uβ z.val).mp
                  (Paqbr88C1.mem_repSet88C1.mp
                    z.property).1).2.2).1⟩,
            (Paqbr88C1.mem_repSet88C1.mp z.property).2⟩⟩,
        Fin.ext (hdigit z.val
          ((hmem v uβ z.val).mp
            (Paqbr88C1.mem_repSet88C1.mp z.property).1).2.2).2⟩,
      invFun := fun y =>
      ⟨y.val.val, Paqbr88C1.mem_repSet88C1.mpr
        ⟨(hmem v uβ y.val.val).mpr
          ⟨((hmem (v + 1) u y.val.val).mp
              (Paqbr88C1.mem_repSet88C1.mp y.val.property).1).1,
            ((hmem (v + 1) u y.val.val).mp
              (Paqbr88C1.mem_repSet88C1.mp y.val.property).1).2.1,
            hcol y.val.val
              ((hmem (v + 1) u y.val.val).mp
                (Paqbr88C1.mem_repSet88C1.mp
                  y.val.property).1).2.2
              (by
                have h := congrArg Fin.val y.property
                simpa [Paqbr90B2.part90] using h)⟩,
          (Paqbr88C1.mem_repSet88C1.mp y.val.property).2⟩⟩,
      left_inv := fun z => Subtype.ext rfl,
      right_inv := fun y => Subtype.ext (Subtype.ext rfl) }

/-- Parent component `R_v` on `F_{v,u_β}` is exactly the
`β`-sublist hypothesis of Theorem 2: same points and
frequencies (`partEquiv91C1`), parent weight `= ∑ i, w_i`
pointwise (87C2 weight refinement). -/
theorem sublist_RdSupp_of_parent91C1 {p q a b v u ε α : ℕ}
    (hp : p.Prime) [NeZero (q ^ b)] (hva : v + 1 ≤ a)
    (hu : u < p ^ (a - (v + 1))) (hε : ε < p ^ v)
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))} (β : Fin p)
    (hparent : Paqbr88B2.RdSupp88 p v
      ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
      (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q) (b := b)
        (D := Paqbr88C1.cycleCol88C1 v
          (u + (β : ℕ) * p ^ (a - (v + 1))) B))
      (q ^ (b - 1))
      (fun t : ℕ => Paqbr87C2.rowWeight87C2 A
        (Paqbr87C2.rowClass87C2 A v ε α) t)) :
    Paqbr88B2.RdSupp88 p v
      ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
      (fun ξ : {ξ : Paqbr88C1.repSet88C1 q b
            (Paqbr88C1.cycleCol88C1 (v + 1) u B) //
          Paqbr90B2.part90 hp.pos ξ = β} =>
        Paqbr88C1.freq88C1 ξ.1)
      (q ^ (b - 1))
      (fun t : ℕ => ∑ i : Fin p,
        Paqbr87C2.rowWeight87C2 A
          (Paqbr87C2.rowClass87C2 A (v + 1)
            (ε + (i : ℕ) * p ^ v) α) t) := by
  have hweight : (fun t : ℕ => Paqbr87C2.rowWeight87C2 A
        (Paqbr87C2.rowClass87C2 A v ε α) t)
      = fun t : ℕ => ∑ i : Fin p,
          Paqbr87C2.rowWeight87C2 A
            (Paqbr87C2.rowClass87C2 A (v + 1)
              (ε + (i : ℕ) * p ^ v) α) t := by
    funext t
    rw [Paqbr87C2.rowWeight_parent_eq_sum_child87C2 hp.pos A v
      ε α hε t]
    exact (Fin.sum_univ_eq_sum_range
      (fun i => Paqbr87C2.rowWeight87C2 A
        (Paqbr87C2.rowClass87C2 A (v + 1) (ε + i * p ^ v) α) t)
      p).symm
  rw [hweight] at hparent
  exact (RdSupp_equiv91C1 (partEquiv91C1 hp.pos hva hu β)
    ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
    (fun ξ => rfl) (q ^ (b - 1)) _).mp hparent

/-! ## One Lemma 4.4 step, consuming Theorem 2 literally -/

/-- **Lemma 4.4 step `R_v → R_{v+1}` on the actual data**:
parent component `R_v` on `F_{v,u_β}` for every `β` implies
child component `R_{v+1}` on `F_{v+1,u}` for every child
class `(v+1, ε+i·p^v, α)`, provided the parent class is
empty (vacuity, no Theorem 2 consumed) or `F_{v+1,u}` is
nonempty (so a nonempty part `β₀` exists).  Theorem 2 is the
literal family hypothesis `hThm2`; the actual `hP`/`horth`/
`hH`, primitivity of `ω`/`ζ'`, and weight nonnegativity are
proved here from 88C1/90B2 and fed to it, not assumed.
The excluded case `F_{v+1,u}` empty with parent nonempty is
the exact obstruction of `RdSupp_empty_index_iff91C1`. -/
theorem step91C1 {p q a b k v u ε α : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hb : 1 ≤ b)
    (hk : 1 ≤ k) (hka : k ≤ a)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B) (hA : A.Nonempty)
    (hBzero : ∀ h < k, Paqbr83C3.fourier2 B
      (((p ^ h : ℕ) : ZMod (p ^ a)), 1) = 0)
    (hvk : v + 1 ≤ k) (hu : u < p ^ (a - (v + 1)))
    (hε : ε < p ^ v) (hα : α < q)
    (hThm2 : ∀ {I : Type} [Fintype I] [DecidableEq I]
        (part : I → Fin p) (z : I → ℤ) (w : Fin p → ℕ → ℚ),
        IsPrimitiveRoot
            ((ZMod.stdAddChar (1 : ZMod (p ^ a))) ^ p ^ (a - 1)) p
          → starRingEnd ℂ
              ((ZMod.stdAddChar (1 : ZMod (p ^ a))) ^ p ^ (a - 1))
            = ((ZMod.stdAddChar (1 : ZMod (p ^ a)))
                ^ p ^ (a - 1))⁻¹
          → IsPrimitiveRoot
              ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
              (q ^ (b - 1))
          → (∀ i t, 0 ≤ w i t)
          → (∀ i : Fin p, Paqbr87B3.IsProj87
              (Paqbr87B2.proj87B2
                ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q) z
                (q ^ (b - 1)) (w i)))
          → (∀ i j : Fin p, i ≠ j →
              Paqbr87B3.conjPhase87
                  (Paqbr87B3.omegaPhase87
                    ((ZMod.stdAddChar (1 : ZMod (p ^ a)))
                      ^ p ^ (a - 1)) i part)
                  (Paqbr87B2.proj87B2
                    ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q) z
                    (q ^ (b - 1)) (w i))
                * Paqbr87B3.conjPhase87
                    (Paqbr87B3.omegaPhase87
                      ((ZMod.stdAddChar (1 : ZMod (p ^ a)))
                        ^ p ^ (a - 1)) j part)
                    (Paqbr87B2.proj87B2
                      ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q) z
                      (q ^ (b - 1)) (w j)) = 0)
          → (∀ β : Fin p, Paqbr87B3.IsProj87
              (Paqbr87B3.block87 part β
                (∑ i : Fin p, Paqbr87B2.proj87B2
                  ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q) z
                  (q ^ (b - 1)) (w i))))
          → ∀ β₀ : Fin p, (∃ ξ : I, part ξ = β₀)
            → Paqbr88B2.RdSupp88 p v
                ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
                (fun ξ : {ξ : I // part ξ = β₀} => z ξ.1)
                (q ^ (b - 1)) (fun t : ℕ => ∑ i : Fin p, w i t)
            → ∀ i : Fin p, Paqbr88B2.RdSupp88 p (v + 1)
                ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q) z
                (q ^ (b - 1)) (w i))
    (hparent : ∀ β : Fin p, Paqbr88B2.RdSupp88 p v
      ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
      (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q) (b := b)
        (D := Paqbr88C1.cycleCol88C1 v
          (u + (β : ℕ) * p ^ (a - (v + 1))) B))
      (q ^ (b - 1))
      (fun t : ℕ => Paqbr87C2.rowWeight87C2 A
        (Paqbr87C2.rowClass87C2 A v ε α) t))
    (hcase : Paqbr87C2.rowClass87C2 A v ε α = ∅
      ∨ (Paqbr88C1.repSet88C1 q b
          (Paqbr88C1.cycleCol88C1 (v + 1) u B)).Nonempty)
    (i : Fin p) :
    Paqbr88B2.RdSupp88 p (v + 1)
      ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
      (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q) (b := b)
        (D := Paqbr88C1.cycleCol88C1 (v + 1) u B))
      (q ^ (b - 1))
      (fun t : ℕ => Paqbr87C2.rowWeight87C2 A
        (Paqbr87C2.rowClass87C2 A (v + 1)
          (ε + (i : ℕ) * p ^ v) α) t) := by
  classical
  rcases hcase with hempty | hF
  · -- Empty parent: every child empty, weights vanish.
    exact RdSupp_empty_rowClass91C1 hp
      (rowClass_child_eq_empty91C1 hε hempty)
  · obtain ⟨y, hy⟩ := hF
    set ξ₀ : Paqbr88C1.repSet88C1 q b
        (Paqbr88C1.cycleCol88C1 (v + 1) u B) := ⟨y, hy⟩
      with hξ₀def
    set β₀ : Fin p := Paqbr90B2.part90 hp.pos ξ₀ with hβ₀def
    have hωprim : IsPrimitiveRoot
        ((ZMod.stdAddChar (1 : ZMod (p ^ a))) ^ p ^ (a - 1)) p := by
      have h := Paqbr87C1.isPrimitiveRoot_stdAddChar_pow_sub87C1
        (a := a) hp (k := 1) (by omega)
      simpa using h
    have hωstar : starRingEnd ℂ
        ((ZMod.stdAddChar (1 : ZMod (p ^ a))) ^ p ^ (a - 1))
        = ((ZMod.stdAddChar (1 : ZMod (p ^ a)))
            ^ p ^ (a - 1))⁻¹ := by
      rw [starRingEnd_apply,
        Paqbr88C1.star_pow_stdAddChar_one88C1]
    have hζprim : IsPrimitiveRoot
        ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
        (q ^ (b - 1)) := by
      have h := Paqbr88B1.isPrimitiveRoot_pow_q88 hq
        (Paqbr84C1.isPrimitiveRoot_stdAddChar_one (N := q ^ b)) hb
      simpa using h
    have hP : ∀ j : Fin p, Paqbr87B3.IsProj87
        (Paqbr87B2.proj87B2
          ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
          (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q)
            (b := b)
            (D := Paqbr88C1.cycleCol88C1 (v + 1) u B))
          (q ^ (b - 1))
          (fun t : ℕ => Paqbr87C2.rowWeight87C2 A
            (Paqbr87C2.rowClass87C2 A (v + 1)
              (ε + (j : ℕ) * p ^ v) α) t)) := by
      intro j
      have h := (Paqbr88C1.lemma43_weighted_projection88C1
        (v := v + 1) (ε := ε + (j : ℕ) * p ^ v) (u := u)
        (α := α) (k := k)
        hp hq hpq hb hk hka hspec hA hBzero (Nat.succ_pos v)
        hvk hu hα).1
      rw [Paqbr89E1.weightProj88C1_eq_proj89] at h
      exact ⟨h.1, h.2⟩
    exact hThm2 (Paqbr90B2.part90 hp.pos)
      (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q) (b := b)
        (D := Paqbr88C1.cycleCol88C1 (v + 1) u B))
      (fun j : Fin p => fun t : ℕ =>
        Paqbr87C2.rowWeight87C2 A
          (Paqbr87C2.rowClass87C2 A (v + 1)
            (ε + (j : ℕ) * p ^ v) α) t)
      hωprim hωstar hζprim
      (fun j t => Paqbr87C2.rowWeight_nonneg87C2 A _ t)
      hP
      (fun j₁ j₂ hj => Paqbr90B2.conjPhase_orth_interior90 hp hq
        hpq hb hk hka hspec hA hBzero hvk hu hε hα j₁ j₂ hj)
      (fun β => Paqbr90B2.block_proj_interior90 hp hq hpq hb hk
        hka hspec hA hBzero hvk hu hε hα β)
      β₀ ⟨ξ₀, rfl⟩
      (sublist_RdSupp_of_parent91C1 hp (by omega) hu hε β₀
        (hparent β₀))
      i

/-! ## Regression (`p = 2`, `q = 3`, truly called) -/

/-- Regression: base `R_0` at `v = 0` and one step to child
`R_1` at `p = 2, q = 3, a = b = 2, k = 1, u = ε = α = 0`,
from the literal residual inputs (`hThm2`, nonempty
frequency lists at the needed columns).  Parent `R_0` for
both `β` is the proved base, not an assumption. -/
theorem regression91C1
    {A B : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2))}
    (hspec : Paqbr83C3.SpectralPair2 A B) (hA : A.Nonempty)
    (hBzero : ∀ h < 1, Paqbr83C3.fourier2 B
      (((2 ^ h : ℕ) : ZMod (2 ^ 2)), 1) = 0)
    (hmaskQ : Paqbr83C3.fourier2 A
      (0, ((3 ^ (2 - 1) : ℕ) : ZMod (3 ^ 2))) = 0)
    (hThm2 : ∀ {I : Type} [Fintype I] [DecidableEq I]
        (part : I → Fin 2) (z : I → ℤ) (w : Fin 2 → ℕ → ℚ),
        IsPrimitiveRoot
            ((ZMod.stdAddChar (1 : ZMod (2 ^ 2))) ^ 2 ^ (2 - 1)) 2
          → starRingEnd ℂ
              ((ZMod.stdAddChar (1 : ZMod (2 ^ 2))) ^ 2 ^ (2 - 1))
            = ((ZMod.stdAddChar (1 : ZMod (2 ^ 2)))
                ^ 2 ^ (2 - 1))⁻¹
          → IsPrimitiveRoot
              ((ZMod.stdAddChar (1 : ZMod (3 ^ 2))) ^ 3)
              (3 ^ (2 - 1))
          → (∀ i t, 0 ≤ w i t)
          → (∀ i : Fin 2, Paqbr87B3.IsProj87
              (Paqbr87B2.proj87B2
                ((ZMod.stdAddChar (1 : ZMod (3 ^ 2))) ^ 3) z
                (3 ^ (2 - 1)) (w i)))
          → (∀ i j : Fin 2, i ≠ j →
              Paqbr87B3.conjPhase87
                  (Paqbr87B3.omegaPhase87
                    ((ZMod.stdAddChar (1 : ZMod (2 ^ 2)))
                      ^ 2 ^ (2 - 1)) i part)
                  (Paqbr87B2.proj87B2
                    ((ZMod.stdAddChar (1 : ZMod (3 ^ 2))) ^ 3) z
                    (3 ^ (2 - 1)) (w i))
                * Paqbr87B3.conjPhase87
                    (Paqbr87B3.omegaPhase87
                      ((ZMod.stdAddChar (1 : ZMod (2 ^ 2)))
                        ^ 2 ^ (2 - 1)) j part)
                    (Paqbr87B2.proj87B2
                      ((ZMod.stdAddChar (1 : ZMod (3 ^ 2))) ^ 3) z
                      (3 ^ (2 - 1)) (w j)) = 0)
          → (∀ β : Fin 2, Paqbr87B3.IsProj87
              (Paqbr87B3.block87 part β
                (∑ i : Fin 2, Paqbr87B2.proj87B2
                  ((ZMod.stdAddChar (1 : ZMod (3 ^ 2))) ^ 3) z
                  (3 ^ (2 - 1)) (w i))))
          → ∀ β₀ : Fin 2, (∃ ξ : I, part ξ = β₀)
            → Paqbr88B2.RdSupp88 2 0
                ((ZMod.stdAddChar (1 : ZMod (3 ^ 2))) ^ 3)
                (fun ξ : {ξ : I // part ξ = β₀} => z ξ.1)
                (3 ^ (2 - 1)) (fun t : ℕ => ∑ i : Fin 2, w i t)
            → ∀ i : Fin 2, Paqbr88B2.RdSupp88 2 (0 + 1)
                ((ZMod.stdAddChar (1 : ZMod (3 ^ 2))) ^ 3) z
                (3 ^ (2 - 1)) (w i))
    (hFβ : ∀ β : Fin 2,
      (Paqbr88C1.repSet88C1 3 2
        (Paqbr88C1.cycleCol88C1 0
          (0 + (β : ℕ) * 2 ^ (2 - (0 + 1))) B)).Nonempty)
    (hF : (Paqbr88C1.repSet88C1 3 2
      (Paqbr88C1.cycleCol88C1 (0 + 1) 0 B)).Nonempty)
    (i : Fin 2) :
    Paqbr88B2.RdSupp88 2 0
        ((ZMod.stdAddChar (1 : ZMod (3 ^ 2))) ^ 3)
        (Paqbr88C1.freq88C1 (p := 2) (a := 2) (q := 3) (b := 2)
          (D := Paqbr88C1.cycleCol88C1 0 0 B))
        (3 ^ (2 - 1))
        (fun t : ℕ => Paqbr87C2.rowWeight87C2 A
          (Paqbr87C2.rowClass87C2 A 0 0 0) t)
      ∧ Paqbr88B2.RdSupp88 2 (0 + 1)
        ((ZMod.stdAddChar (1 : ZMod (3 ^ 2))) ^ 3)
        (Paqbr88C1.freq88C1 (p := 2) (a := 2) (q := 3) (b := 2)
          (D := Paqbr88C1.cycleCol88C1 (0 + 1) 0 B))
        (3 ^ (2 - 1))
        (fun t : ℕ => Paqbr87C2.rowWeight87C2 A
          (Paqbr87C2.rowClass87C2 A (0 + 1)
            (0 + (i : ℕ) * 2 ^ 0) 0) t) := by
  have hbase : ∀ β : Fin 2, Paqbr88B2.RdSupp88 2 0
      ((ZMod.stdAddChar (1 : ZMod (3 ^ 2))) ^ 3)
      (Paqbr88C1.freq88C1 (p := 2) (a := 2) (q := 3) (b := 2)
        (D := Paqbr88C1.cycleCol88C1 0
          (0 + (β : ℕ) * 2 ^ (2 - (0 + 1))) B))
      (3 ^ (2 - 1))
      (fun t : ℕ => Paqbr87C2.rowWeight87C2 A
        (Paqbr87C2.rowClass87C2 A 0 0 0) t) := by
    intro β
    apply base_RdSupp91C1 (p := 2) (q := 3) (a := 2) (b := 2)
      (α := 0) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hspec hA hmaskQ _ (by norm_num) (hFβ β)
    have hβ : (β : ℕ) < 2 := β.isLt
    norm_num
    omega
  refine ⟨?_, ?_⟩
  · have h := hbase 0
    simpa using h
  · exact step91C1 (p := 2) (q := 3) (a := 2) (b := 2) (k := 1)
      (v := 0) (u := 0) (ε := 0) (α := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl (by norm_num) hspec hA hBzero le_rfl (by norm_num)
      (by norm_num) (by norm_num) hThm2 hbase (Or.inr hF) i

#check @RdSupp_equiv91C1
#check @RdSupp_of_weight_eq_zero91C1
#check @RdSupp_empty_rowClass91C1
#check @rowClass_child_eq_empty91C1
#check @compWeight_empty_index91C1
#check @RdSupp_empty_index_iff91C1
#check @not_saturated_of_empty91C1
#check @total_zero_level_eq_one91C1
#check @cnt_freq_zero_level_eq_one91C1
#check @base_RdSupp91C1
#check @partEquiv91C1
#check @sublist_RdSupp_of_parent91C1
#check @step91C1
#check @regression91C1

#print axioms RdSupp_equiv91C1
#print axioms RdSupp_of_weight_eq_zero91C1
#print axioms RdSupp_empty_rowClass91C1
#print axioms rowClass_child_eq_empty91C1
#print axioms compWeight_empty_index91C1
#print axioms RdSupp_empty_index_iff91C1
#print axioms not_saturated_of_empty91C1
#print axioms total_zero_level_eq_one91C1
#print axioms cnt_freq_zero_level_eq_one91C1
#print axioms base_RdSupp91C1
#print axioms partEquiv91C1
#print axioms sublist_RdSupp_of_parent91C1
#print axioms step91C1
#print axioms regression91C1

end Paqbr91C1
