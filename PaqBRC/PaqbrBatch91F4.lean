module

public import Mathlib
public import PaqBRC.PaqbrBatch91C1
public import PaqBRC.PaqbrBatch91C3

@[expose] public section

/-!
# Batch91 F4: Lemma 4.4 `R_v` induction at a maximal instance,
# feeding `hRv91` and the conditional tops, modulo `hThm2`

Source: Song–Wang, arXiv:2611.38476v1, Lemma 4.4 (§4.4)
consuming Theorem 2 (§3.3) as the literal family hypothesis
`hThm2` — verbatim the `hThm2` of 91C1 `step91C1`, universally
quantified over the instance `(p, q, a, b, v)` so it can be
consumed at every level and every axis order.  **PAQBR is not
claimed unconditional**: `hThm2` (Theorem 2, B-lines) is not
proved here; everything below is relative to it.  (H1
primality correction: the `hThm2` variable now inserts
`p.Prime → q.Prime → p ≠ q` after `∀ p q`, matching the
proved Theorem 2 shape of 91G2 `hThm2_91G2`; the sole call
site in `step_single91F4` already had `hp hq hpq`.)

## Route chosen (the `u`-selection problem)

91C1 `step91C1` packages the parent hypothesis as
`∀ β, R_v` on `F_{v,u_β}`, but its proof — like Theorem 2
itself — consumes only **one** nonempty part `β₀`.  For
`β` with empty `β`-sublist, `F_{v,u_β}` is empty and
`R_v` there is singleton-weight membership
(91C1 `RdSupp_empty_index_iff91C1`), which neither the base
nor Theorem 2 supplies; so the `∀ β` package cannot be fed
by induction.  Instead:

* `step_single91F4` is the 91C1 step with the parent
  hypothesis weakened to the single part `β₀` actually used
  (proof copied from `step91C1`, same actual
  `hP`/`horth`/`hH` discharge);
* the induction runs along **one nested column chain**:
  fix a representative `r` of a complete `q`-cycle
  (`completeQ87C1` nonempty by 87C1 Lemma 4.1, fed
  `hBzero` from the pinned-`k` Malikiosis comparison and
  non-exclusivity of the mate from 89E1), and put
  `u_v = r.1.val % p^(a-v)`.  Then `F_{v,u_v}` is nonempty
  at every level (it contains `r`), and
  `u_v = u_{v+1} + β₀·p^(a-(v+1))` for
  `β₀ = (r.1.val / p^(a-(v+1))) % p = part90 r`, i.e. the
  parent column is exactly the `β₀`-sublist column of the
  child list.  Empty frequency lists never occur, and no
  parent `R_v` at an empty sublist is ever needed.
* Base `v = 0` is 91C1 `base_RdSupp91C1` at `u_0`
  (`hmaskQ` from 90E1 `hPure90`, `mask87 A 0 1 = 0` via
  88C3 `maskQ_iff_mask87_88`); the step is
  `step_single91F4` (`hBzero` as above).  Total extraction
  is 91C3 `inLocal_total_of_RdSupp91`.  The strict-count
  hypotheses of `hRv91` are not needed: the component
  statement holds for every row class along the chain.

`hRv91_of_hThm2` proves the 91C3 `hRv91` statement
verbatim, relative to `hThm2`; feeding it to the 91C3
conditional tops gives the two-primary endpoint and both
literal PAQBR iffs relative to `hThm2` only.
-/

namespace Paqbr91F4

open Finset

attribute [local instance] Classical.propDecidable

/-! ## Theorem 2, literal family hypothesis (91C1 verbatim,
universally quantified over the instance) -/

variable
  (hThm2 : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
    ∀ a b v : ℕ, ∀ [NeZero (p ^ a)] [NeZero (q ^ b)],
    ∀ {I : Type} [Fintype I] [DecidableEq I]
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

/-! ## One Lemma 4.4 step from a single nonempty part -/

include hThm2 in
/-- **Lemma 4.4 step `R_v → R_{v+1}`, single-part form**:
91C1 `step91C1` with the over-strong `∀ β` parent package
replaced by the one nonempty part `β₀` Theorem 2 actually
consumes: parent component `R_v` on `F_{v,u_{β₀}}` only,
plus a point of `F_{v+1,u}` in part `β₀`.  Empty parent
class is vacuity (no `hThm2` consumed), as in 91C1. -/
theorem step_single91F4 {p q a b k v u ε α : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hb : 1 ≤ b)
    (hk : 1 ≤ k) (hka : k ≤ a)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B) (hA : A.Nonempty)
    (hBzero : ∀ h < k, Paqbr83C3.fourier2 B
      (((p ^ h : ℕ) : ZMod (p ^ a)), 1) = 0)
    (hvk : v + 1 ≤ k) (hu : u < p ^ (a - (v + 1)))
    (hε : ε < p ^ v) (hα : α < q)
    (β₀ : Fin p)
    (hβ₀ : ∃ ξ : Paqbr88C1.repSet88C1 q b
        (Paqbr88C1.cycleCol88C1 (v + 1) u B),
      Paqbr90B2.part90 hp.pos ξ = β₀)
    (hparent : Paqbr88B2.RdSupp88 p v
      ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
      (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q) (b := b)
        (D := Paqbr88C1.cycleCol88C1 v
          (u + (β₀ : ℕ) * p ^ (a - (v + 1))) B))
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
  · exact Paqbr91C1.RdSupp_empty_rowClass91C1 hp
      (Paqbr91C1.rowClass_child_eq_empty91C1 hε hempty)
  · have hωprim : IsPrimitiveRoot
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
    exact hThm2 p q hp hq hpq a b v (Paqbr90B2.part90 hp.pos)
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
      β₀ hβ₀
      (Paqbr91C1.sublist_RdSupp_of_parent91C1 hp (by omega) hu hε β₀
        hparent)
      i

/-! ## `hRv91`本体, relative to `hThm2` -/

include hThm2 in
/-- **`hRv91` (91C3 statement verbatim) modulo `hThm2`**:
at a maximal counterexample with pinned `k`, total `R_v`
(strict-count form) for `1 ≤ v ≤ k`.  Route: nested column
chain `u_v = r.1.val % p^(a-v)` from a complete-`q`-cycle
representative `r` (see module header); base 91C1
`base_RdSupp91C1` (`hmaskQ` from 90E1 `hPure90`), step
`step_single91F4` (`hBzero` from the pinned-`k` comparison
87A2 `exists_m_k_K87` — the given `k` is forced equal to
the comparison `k` by the mask pinning — translated by
88C3 `maskB87_iff_mask87_88`), total extraction 91C3
`inLocal_total_of_RdSupp91`.  Strict-count hypotheses are
unused.  **Not unconditional**: `hThm2` is assumed. -/
theorem hRv91_of_hThm2 :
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
      ∀ k : ℕ, 1 ≤ k → k < a →
        (∀ j : ℕ, 1 ≤ j → j ≤ k →
          Paqbr87A2.mask87 A j 0 = 0) →
        Paqbr87A2.mask87 A (k + 1) 0 ≠ 0 →
        ∀ v : ℕ, 1 ≤ v → v ≤ k → ∀ ε : ℕ, ε < p ^ v →
          ∀ α : ℕ, α < q →
          0 < Paqbr87C3.qCnt87
              (Paqbr87C3.pClass87 A v ε) α →
          Paqbr87C3.qCnt87 (Paqbr87C3.pClass87 A v ε) α
            < (Paqbr87C3.pClass87 A v ε).card →
          Paqbr83C1.InLocal83C1 p v
            (Paqbr87C2.totalWeight87C2 A
              (Paqbr87C2.rowClass87C2 A v ε α)) := by
  intro p q a b hp hq hpq ha hb _ _ A B hspec hA hnotile
    hmax hsmaller k hk1 hka hkzero hk1ne v _ hvk ε hε α hα
    _ _
  classical
  -- `hmaskQ` from `hPure90`.
  obtain ⟨-, hAq, -, -⟩ := Paqbr90E1.hPure90 p q a b hp hq
    hpq ha hb A B hspec hA hnotile hmax hsmaller
  have hmaskQ : Paqbr83C3.fourier2 A
      (0, ((q ^ (b - 1) : ℕ) : ZMod (q ^ b))) = 0 :=
    Paqbr88C3.maskQ_iff_mask87_88.mpr hAq
  -- Pinned-`k` comparison: `hBzero` at the given `k`.
  obtain ⟨hBq, hBqb, hAp, -, -⟩ :=
    Paqbr90E1.hThm109_88_90 p q a b hp hq hpq ha hb A B
      hspec hA hnotile hmax hsmaller
  have hres := Paqbr90E1.hMalikiosis88_90 p q a b hp hq
    hpq ha hb A B hspec hA hnotile hmax hsmaller
  obtain ⟨m, k', K, -, -, hk1', -, -, -, -, hkzero', hk1ne',
    hBmask, -, -⟩ :=
    Paqbr87A2.exists_m_k_K87 hp hq (ne_of_lt hpq) ha hb
      hBq hBqb hAp hres
  have hkk' : k = k' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hk1ne (hkzero' (k + 1) (by omega) (by omega))
    · exact hk1ne' (hkzero (k' + 1) (by omega) (by omega))
  subst hkk'
  have hBzero : ∀ h < k, Paqbr83C3.fourier2 B
      (((p ^ h : ℕ) : ZMod (p ^ a)), 1) = 0 := by
    intro h hh
    exact (Paqbr88C3.maskB87_iff_mask87_88
      (le_trans hh.le hka.le)).mpr (hBmask h hh)
  -- Complete `q`-cycles exist: mate non-exclusivity gives
  -- `hNotP` for 87C1 Lemma 4.1.
  have hmate : ¬ ∃ D, Paqbr82D2.TilesWith B D :=
    Paqbr90E1.hMate90 p q a b hp hq hpq ha hb A B hspec hA
      hnotile hmax hsmaller
  obtain ⟨hnotp, -⟩ :=
    Paqbr89E1.not_exclusive_mate89 hp hq (ne_of_lt hpq) ha hb
      hspec hA hmate hsmaller
  have hNotP : ¬ ∀ y ∈ B,
      Paqbr87C1.pCycle87C1 (q := q) (b := b) p a y ⊆ B := by
    intro hAll
    apply hnotp
    intro x
    constructor
    · intro hx
      have h := hAll x hx
      apply h
      rw [Paqbr87C1.mem_pCycle87C1]
      refine ⟨1, hp.one_lt, ?_⟩
      simp [Paqbr87C1.shiftP87C1]
    · intro hx
      have h := hAll _ hx
      apply h
      have hτ : p • Paqbr87C1.shiftP87C1 (q := q) (b := b)
          p a 1 = 0 := by
        have h1 := Paqbr87C1.pow_nsmul_shiftP87C1 (q := q)
          (b := b) (a := a) hp (k := 1) (by omega)
        simpa using h1
      have hdecomp : (p - 1) • Paqbr87C1.shiftP87C1
            (q := q) (b := b) p a 1
          + Paqbr87C1.shiftP87C1 (q := q) (b := b) p a 1
          = 0 := by
        have h2 : (p - 1) + 1 = p := by
          have := hp.two_le; omega
        calc (p - 1) • Paqbr87C1.shiftP87C1 (q := q) (b := b)
                p a 1
              + Paqbr87C1.shiftP87C1 (q := q) (b := b) p a 1
            = ((p - 1) + 1) • Paqbr87C1.shiftP87C1 (q := q)
                (b := b) p a 1 := by
              rw [add_nsmul, one_nsmul]
          _ = 0 := by rw [h2]; exact hτ
      show x ∈ Paqbr87C1.pCycle87C1 (q := q) (b := b) p a
        (x + (((p ^ (a - 1) : ℕ) : ZMod (p ^ a)), 0))
      rw [Paqbr87C1.mem_pCycle87C1]
      refine ⟨p - 1, by have := hp.two_le; omega, ?_⟩
      have hshift : (((p ^ (a - 1) : ℕ) : ZMod (p ^ a)), 0)
          = Paqbr87C1.shiftP87C1 (q := q) (b := b) p a 1 := rfl
      rw [hshift]
      calc x = x + ((p - 1) • Paqbr87C1.shiftP87C1 (q := q)
              (b := b) p a 1
            + Paqbr87C1.shiftP87C1 (q := q) (b := b) p a 1) := by
            rw [hdecomp, add_zero]
        _ = (x + Paqbr87C1.shiftP87C1 (q := q) (b := b) p a 1)
            + (p - 1) • Paqbr87C1.shiftP87C1 (q := q) (b := b)
              p a 1 := by abel
  have hS := Paqbr87C1.completeQ_nonempty87C1 hp hq
    (ne_of_lt hpq) hb hk1 hka.le hBzero hNotP
  obtain ⟨y0, hy0⟩ := hS
  -- The nested column chain representative.
  set r := Paqbr87C1.repQ87C1 q b y0 with hrdef
  have hrS : r ∈ Paqbr87C1.completeQ87C1 (p := p) (a := a)
      q b B :=
    Paqbr87C1.repQ_mem_completeQ87C1 hq hb hy0
  have hrB : r ∈ B := Paqbr87C1.completeQ_subset87C1 hrS
  have hr2 : r.2.val < q ^ (b - 1) := by
    rw [hrdef, Paqbr87C1.repQ_snd_val87C1 hq hb]
    exact Nat.mod_lt _ (pow_pos hq.pos _)
  have hmem : ∀ v' : ℕ, r ∈ Paqbr88C1.repSet88C1 q b
        (Paqbr88C1.cycleCol88C1 v' (r.1.val % p ^ (a - v'))
          B) := by
    intro v'
    refine Paqbr88C1.mem_repSet88C1.mpr ⟨?_, hr2⟩
    simp only [Paqbr88C1.cycleCol88C1,
      Paqbr87C1.mem_colClass87C1, Finset.mem_inter]
    exact ⟨hrS, hrB, trivial⟩
  have hF : ∀ v' : ℕ,
      (Paqbr88C1.repSet88C1 q b
        (Paqbr88C1.cycleCol88C1 v' (r.1.val % p ^ (a - v'))
          B)).Nonempty :=
    fun v' => ⟨r, hmem v'⟩
  -- Component `R_v` along the chain, all `v ≤ k`, all `ε`.
  have key : ∀ v' : ℕ, v' ≤ k → ∀ ε' : ℕ, ε' < p ^ v' →
      Paqbr88B2.RdSupp88 p v'
        ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
        (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q)
          (b := b)
          (D := Paqbr88C1.cycleCol88C1 v'
            (r.1.val % p ^ (a - v')) B))
        (q ^ (b - 1))
        (fun t : ℕ => Paqbr87C2.rowWeight87C2 A
          (Paqbr87C2.rowClass87C2 A v' ε' α) t) := by
    intro v'
    induction v' with
    | zero =>
      intro _ ε' hε'
      have hε'0 : ε' = 0 := by simpa using hε'
      subst hε'0
      have hu0 : r.1.val % p ^ (a - 0) < p ^ a := by
        simpa using Nat.mod_lt r.1.val (pow_pos hp.pos a)
      exact Paqbr91C1.base_RdSupp91C1 hp hq (ne_of_lt hpq) hb
        hspec hA hmaskQ hu0 hα (hF 0)
    | succ v' ih =>
      intro hv'k ε' hε'
      have hε0 : ε' % p ^ v' < p ^ v' :=
        Nat.mod_lt _ (pow_pos hp.pos v')
      have hdigit : ε' / p ^ v' < p := by
        rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos v')]
        calc ε' < p ^ (v' + 1) := hε'
          _ = p * p ^ v' := by rw [pow_succ']
      have hdecomp : ε' % p ^ v' + (ε' / p ^ v') * p ^ v'
          = ε' := by
        rw [Nat.mul_comm]
        exact Nat.mod_add_div ε' (p ^ v')
      -- Parent column = `β₀`-sublist column of child list.
      set β₀ : Fin p :=
        ⟨(r.1.val / p ^ (a - (v' + 1))) % p,
          Nat.mod_lt _ hp.pos⟩ with hβ₀def
      have hcol : r.1.val % p ^ (a - (v' + 1))
            + (β₀ : ℕ) * p ^ (a - (v' + 1))
          = r.1.val % p ^ (a - v') := by
        have hpav : p ^ (a - v') = p * p ^ (a - (v' + 1)) := by
          rw [← pow_succ']
          congr 1
          omega
        rw [hpav, Paqbr87C1.mod_mul_eq87C1 (pow_pos hp.pos _)
          hp.pos, Nat.mul_comm]
      have hparent := ih (by omega) (ε' % p ^ v') hε0
      rw [← hcol] at hparent
      have hξ : ∃ ξ : Paqbr88C1.repSet88C1 q b
            (Paqbr88C1.cycleCol88C1 (v' + 1)
              (r.1.val % p ^ (a - (v' + 1))) B),
          Paqbr90B2.part90 hp.pos ξ = β₀ := by
        exact ⟨⟨r, hmem (v' + 1)⟩, Fin.ext rfl⟩
      have h := step_single91F4 hThm2 hp hq (ne_of_lt hpq) hb
        hk1 hka.le hspec hA hBzero hv'k
        (Nat.mod_lt _ (pow_pos hp.pos _)) hε0 hα β₀ hξ
        hparent (Or.inr (hF (v' + 1)))
        ⟨ε' / p ^ v', hdigit⟩
      rwa [hdecomp] at h
  exact Paqbr91C3.inLocal_total_of_RdSupp91 hp
    (key v hvk ε hε)

/-! ## Conditional tops modulo `hThm2` only (91C3 fed
`hRv91_of_hThm2`) -/

include hThm2 in
/-- **Ordered two-primary endpoint modulo `hThm2`** (`p < q`).
**Not** unconditional: sole remaining input `hThm2`. -/
theorem tiles_both_ordered_of_hThm2
    (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (ha : 0 < a) (hb : 0 < b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    (A B : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (hA : A.Nonempty) (hspec : Paqbr83C3.SpectralPair2 A B) :
    (∃ D, Paqbr82D2.TilesWith A D)
      ∧ ∃ D, Paqbr82D2.TilesWith B D :=
  Paqbr91C3.tiles_both_ordered91 (hRv91_of_hThm2 hThm2)
    p q a b hp hq hpq ha hb A B hA hspec

include hThm2 in
/-- **Two-primary endpoint modulo `hThm2` only** (distinct
primes, either may be `2`, either axis order).
**Not** unconditional: sole remaining input `hThm2`. -/
theorem hTwoPrimary_of_hThm2
    (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 0 < a) (hb : 0 < b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    (A B : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (hA : A.Nonempty) (hspec : Paqbr83C3.SpectralPair2 A B) :
    (∃ D, Paqbr82D2.TilesWith A D)
      ∧ ∃ D, Paqbr82D2.TilesWith B D :=
  Paqbr91C3.hTwoPrimary'_conditional91 (hRv91_of_hThm2 hThm2)
    p q a b hp hq hpq ha hb A B hA hspec

include hThm2 in
/-- **Literal cyclic PAQBR iff, ordered `p < q < r`**
(`p = 2` allowed), modulo `hThm2` only.
**Not** unconditional. -/
theorem paqbr_cyclic_iff_of_hThm2 {p q r a b : ℕ}
    [NeZero (p ^ a)] [NeZero (q ^ b)] [NeZero r]
    [NeZero (p ^ a * q ^ b * r)]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq_lt : p < q) (hqr_lt : q < r) (ha : 1 ≤ a)
    (hb : 1 ≤ b) :
    ∀ X : Finset (ZMod (p ^ a * q ^ b * r)), X.Nonempty →
      ((∃ Y, Y.Nonempty ∧ Paqbr83C3.CyclicSpectralPair X Y)
        ↔ ∃ D, Paqbr82D2.TilesWith X D) :=
  Paqbr91C3.paqbr_cyclic_iff_conditional91
    (hRv91_of_hThm2 hThm2) hp hq hr hpq_lt hqr_lt ha hb

include hThm2 in
/-- **Literal cyclic PAQBR iff, arbitrary odd terminal**,
modulo `hThm2` only.  **Not** unconditional. -/
theorem paqbr_cyclic_iff_of_hThm2_terminal
    {s q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)] [NeZero s]
    [NeZero (q ^ b * r ^ c * s)]
    (hs : s.Prime) (hq : q.Prime) (hr : r.Prime)
    (hsq : s ≠ q) (hsr : s ≠ r) (hqr : q ≠ r)
    (hsodd : Odd s) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    ∀ X : Finset (ZMod (q ^ b * r ^ c * s)), X.Nonempty →
      ((∃ Y, Y.Nonempty ∧ Paqbr83C3.CyclicSpectralPair X Y)
        ↔ ∃ D, Paqbr82D2.TilesWith X D) :=
  Paqbr91C3.paqbr_cyclic_iff_conditional91_terminal
    (hRv91_of_hThm2 hThm2) hs hq hr hsq hsr hqr hsodd hb hc

/-! ## Regression (`p = 2, q = 3, r = 5`, truly called) -/

include hThm2 in
/-- Regression, arbitrary exponents `a, b ≥ 1`, modulo
`hThm2`: (1) two-primary endpoint at `p = 2, q = 3`;
(2) ordered literal PAQBR iff at `(2, 3, 5)`;
(3) terminal iff at `s = 3, q = 5, r = 2`. -/
theorem regression91F4 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (∀ A B : Finset (ZMod (2 ^ a) × ZMod (3 ^ b)),
      A.Nonempty → Paqbr83C3.SpectralPair2 A B →
      (∃ D, Paqbr82D2.TilesWith A D)
        ∧ ∃ D, Paqbr82D2.TilesWith B D)
    ∧ (∀ X : Finset (ZMod (2 ^ a * 3 ^ b * 5)), X.Nonempty →
        ((∃ Y, Y.Nonempty
            ∧ Paqbr83C3.CyclicSpectralPair X Y)
          ↔ ∃ D, Paqbr82D2.TilesWith X D))
    ∧ (∀ X : Finset (ZMod (5 ^ a * 2 ^ b * 3)), X.Nonempty →
        ((∃ Y, Y.Nonempty
            ∧ Paqbr83C3.CyclicSpectralPair X Y)
          ↔ ∃ D, Paqbr82D2.TilesWith X D)) := by
  have : NeZero (2 ^ a) := ⟨pow_ne_zero a (by norm_num)⟩
  have : NeZero (3 ^ b) := ⟨pow_ne_zero b (by norm_num)⟩
  have : NeZero (5 ^ a) := ⟨pow_ne_zero a (by norm_num)⟩
  have : NeZero (2 ^ b) := ⟨pow_ne_zero b (by norm_num)⟩
  have : NeZero (5 : ℕ) := ⟨by norm_num⟩
  have : NeZero (3 : ℕ) := ⟨by norm_num⟩
  have : NeZero (2 ^ a * 3 ^ b * 5) := ⟨by positivity⟩
  have : NeZero (5 ^ a * 2 ^ b * 3) := ⟨by positivity⟩
  refine ⟨?_, ?_, ?_⟩
  · intro A B hA hspec
    exact hTwoPrimary_of_hThm2 hThm2 2 3 a b (by norm_num)
      (by norm_num) (by norm_num) ha hb A B hA hspec
  · exact paqbr_cyclic_iff_of_hThm2 hThm2
      (p := 2) (q := 3) (r := 5) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ha hb
  · exact paqbr_cyclic_iff_of_hThm2_terminal hThm2
      (s := 3) (q := 5) (r := 2) (b := a) (c := b)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ⟨1, rfl⟩
      ha hb

#check @step_single91F4
#check @hRv91_of_hThm2
#check @tiles_both_ordered_of_hThm2
#check @hTwoPrimary_of_hThm2
#check @paqbr_cyclic_iff_of_hThm2
#check @paqbr_cyclic_iff_of_hThm2_terminal
#check @regression91F4

#print axioms step_single91F4
#print axioms hRv91_of_hThm2
#print axioms tiles_both_ordered_of_hThm2
#print axioms hTwoPrimary_of_hThm2
#print axioms paqbr_cyclic_iff_of_hThm2
#print axioms paqbr_cyclic_iff_of_hThm2_terminal
#print axioms regression91F4

/-!
## Residual restated (end of module)

Proved here, relative to the literal Theorem 2 family
hypothesis `hThm2` (91C1 verbatim, universally quantified):
the single-part Lemma 4.4 step, `hRv91`本体 at a maximal
instance via the nested complete-`q`-cycle column chain
(no empty frequency list, no `∀ β` parent package), and
the ordered/two-primary/terminal tops modulo `hThm2` only.
Not proved here: `hThm2` itself.  PAQBR is not claimed
unconditional.
-/

end Paqbr91F4
