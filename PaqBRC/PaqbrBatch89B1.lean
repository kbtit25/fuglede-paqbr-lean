module

public import Mathlib
public import PaqBRC.PaqbrBatch88B1
public import PaqBRC.PaqbrBatch88B2
public import PaqBRC.PaqbrBatch88B3

@[expose] public section

/-!
# Batch89 B1: Song–Wang Lemma 2.4 matched presentation on the
actual weighted list/projector (arXiv:2611.38476v1, §§2.3–2.4)

Batch88 residual (88B1 footer item 1, 88B2 footer item 2, 88B3
footer item 2): constructing the matched presentation
`I ≃ G × Fin q` from the equal matched-group multiplicities, so
that the Lemma 2.3 channel splitting (87B2, proved for the
presentation `matchedFreq87B2`) and the Lemma 2.4 saturation /
component formula (88B2, proved for a connected saturated
channel) apply to the *actual* frequency list `z : I → ℤ` and
weighted projection `P(F,w)`, including the connected case.
No full-row-rank or integer-locality supplier is assumed; no
supply `Prop` packages any input.

Proved here:
* `matchedEquiv89`: from equal multiplicities
  `cnt z (qT) (s+jT) = cnt z (qT) s` (88B1 `lemma22_88` output),
  an actual index equivalence `G89 z q T × Fin q ≃ I` with
  `res89 z (qT) (e (g,j)) = zb89 g + jT`, where the base list
  `zb89 : G89 z q T → ℤ` takes values in `range T` and each
  fiber has cardinality `cnt z (qT) s`.
* Transfer to the actual list: mask, projection entries,
  orthogonal-projection property, support adjacency/components,
  component classes and weights of `z` equal those of the
  matched list `matchedFreq87B2 zb89 q T`.
* Channel conclusions on the actual list: component classes are
  channel images, `w_s(C') = q·w(C)`, cross-channel
  non-adjacency, and each channel projection
  `Q_s = P(F', w_s)` is an orthogonal projection when `P(F,w)`
  is (unitary DFT conjugation, no rank hypothesis).
* Lemma 2.4 saturation step on the actual list: a saturated
  matched multiplicity `c·σ = 1` forces every channel saturated
  `c·σ_s = 1`, `σ_s = σ`; a connected channel component then has
  weight `σ/q`, and a connected support graph (connected case)
  has component weight `σ = σ/q^0`.
* Disconnected assembly接 88B1 `lemma22_88`: least-coset level
  `L = qT`, matched presentation of the actual list at level
  `L`, ambient-reduced projection orthogonal, total preserved,
  component weights preserved under reduction and scaled by `q`
  across channels.

Residual (exact, at end of file): the exponent induction
iterating the one-step reduction to `w(C) = σ/q^{r_C}` for every
component (needs the saturation multiplicity tracked through
ambient reduction), Lemma 2.5, Theorem 2 Case 1.
-/

namespace Paqbr89B1

open Finset Matrix

attribute [local instance] Classical.propDecidable

/-! ## 1. Matched presentation from equal multiplicities -/

/-- Residue of a frequency modulo `L`, in `range L` (the
quantity counted by `Paqbr87B2.cnt87B2`). -/
noncomputable def res89 {I : Type*} (z : I → ℤ) (L : ℕ) (ξ : I) :
    ℕ :=
  (z ξ % (L : ℤ)).toNat

theorem res89_lt {I : Type*} (z : I → ℤ) {L : ℕ} (hL : 0 < L)
    (ξ : I) : res89 z L ξ < L := by
  have h1 : z ξ % (L : ℤ) < (L : ℤ) :=
    Int.emod_lt_of_pos _ (by exact_mod_cast hL)
  have h2 : 0 ≤ z ξ % (L : ℤ) :=
    Int.emod_nonneg _ (by exact_mod_cast hL.ne')
  unfold res89
  omega

/-- `cnt87B2` is the cardinality of the residue fiber. -/
theorem cnt_eq_card_res89 {I : Type*} [Fintype I] [DecidableEq I]
    (z : I → ℤ) (L t : ℕ) :
    Paqbr87B2.cnt87B2 z L t
      = Fintype.card {ξ : I // res89 z L ξ = t} := by
  rw [Paqbr87B2.cnt87B2, Fintype.card_subtype]
  rfl

/-- Base index type of the matched presentation: pairs
`(s, ξ)` with `s < T` and `z ξ ≡ s (mod qT)`.  The base list
`zb89` sends `(s, ξ)` to `s`; the fiber over `s` has
`cnt z (qT) s` elements, matching every matched-group
multiplicity at base residue `s`. -/
abbrev G89 {I : Type*} [Fintype I] [DecidableEq I] (z : I → ℤ)
    (q T : ℕ) :=
  Σ s : Fin T, {ξ : I // res89 z (q * T) ξ = s.val}

/-- Base frequency list `F' = (z_g)` of the matched
presentation, values in `range T`. -/
noncomputable def zb89 {I : Type*} [Fintype I] [DecidableEq I]
    (z : I → ℤ) (q T : ℕ) : G89 z q T → ℤ :=
  fun g => (g.1.val : ℤ)

theorem zb89_lt {I : Type*} [Fintype I] [DecidableEq I]
    (z : I → ℤ) (q T : ℕ) (g : G89 z q T) :
    zb89 z q T g < T ∧ 0 ≤ zb89 z q T g := by
  constructor <;> simp [zb89, g.1.isLt]

/-- Fiber cardinality of the base list: `#{g : z_g = s}` is the
matched multiplicity `cnt z (qT) s`. -/
theorem fiber_card_zb89 {I : Type*} [Fintype I] [DecidableEq I]
    (z : I → ℤ) (q T : ℕ) {s : ℕ} (hs : s < T) :
    (Paqbr87B2.fiber87B2 (zb89 z q T) (s : ℤ)).card
      = Paqbr87B2.cnt87B2 z (q * T) s := by
  rw [cnt_eq_card_res89, ← Fintype.card_coe]
  apply Fintype.card_congr
  refine ((Equiv.subtypeEquiv (Equiv.refl _)
    (fun g => Paqbr87B2.mem_fiber87B2 (z := zb89 z q T)
      (a := (s : ℤ)))) :
    {g // g ∈ Paqbr87B2.fiber87B2 (zb89 z q T) (s : ℤ)}
      ≃ {g // zb89 z q T g = (s : ℤ)}).trans
    { toFun := fun g => ⟨g.1.2.1, by
        have h3 : g.1.1.val = s := by
          have h2 : zb89 z q T g.1 = (s : ℤ) := g.2
          have := congrArg Int.toNat h2
          simpa [zb89] using this
        rw [g.1.2.2, h3]⟩
      invFun := fun ξ => ⟨⟨⟨s, hs⟩, ξ⟩, rfl⟩
      left_inv := fun g => by
        obtain ⟨⟨s', ⟨ξ₁, hξ₁⟩⟩, h⟩ := g
        have hs' : s' = ⟨s, hs⟩ := by
          apply Fin.ext
          have h2 : (s'.val : ℤ) = (s : ℤ) := h
          exact_mod_cast h2
        subst hs'
        rfl
      right_inv := fun ξ => by
        obtain ⟨ξ₁, hξ₁⟩ := ξ
        rfl }

/-- Equal multiplicities give fiber equivalences between the
base residue class and each matched residue class. -/
theorem exists_fiberEquiv89 {I : Type*} [Fintype I]
    [DecidableEq I] {z : I → ℤ} {q T : ℕ}
    (hcnt : ∀ s : ℕ, s < T → ∀ j : ℕ, j < q →
      Paqbr87B2.cnt87B2 z (q * T) (s + j * T)
        = Paqbr87B2.cnt87B2 z (q * T) s)
    (s : ℕ) (hs : s < T) (j : ℕ) (hj : j < q) :
    Nonempty ({ξ : I // res89 z (q * T) ξ = s}
      ≃ {ξ : I // res89 z (q * T) ξ = s + j * T}) := by
  refine ⟨Fintype.equivOfCardEq ?_⟩
  rw [← cnt_eq_card_res89, ← cnt_eq_card_res89, hcnt s hs j hj]

/-- Chosen fiber equivalence (choice; only its type matters). -/
noncomputable def fiberEquiv89 {I : Type*} [Fintype I]
    [DecidableEq I] {z : I → ℤ} {q T : ℕ}
    (hcnt : ∀ s : ℕ, s < T → ∀ j : ℕ, j < q →
      Paqbr87B2.cnt87B2 z (q * T) (s + j * T)
        = Paqbr87B2.cnt87B2 z (q * T) s)
    (s : ℕ) (hs : s < T) (j : ℕ) (hj : j < q) :
    {ξ : I // res89 z (q * T) ξ = s}
      ≃ {ξ : I // res89 z (q * T) ξ = s + j * T} :=
  Classical.choice (exists_fiberEquiv89 hcnt s hs j hj)

/-- The matched-presentation map `G × Fin q → I`. -/
noncomputable def matchedMap89 {I : Type*} [Fintype I]
    [DecidableEq I] {z : I → ℤ} {q T : ℕ}
    (hcnt : ∀ s : ℕ, s < T → ∀ j : ℕ, j < q →
      Paqbr87B2.cnt87B2 z (q * T) (s + j * T)
        = Paqbr87B2.cnt87B2 z (q * T) s) :
    G89 z q T × Fin q → I :=
  fun p => (fiberEquiv89 hcnt p.1.1.val p.1.1.isLt p.2.val
    p.2.isLt p.1.2).1

theorem res_matchedMap89 {I : Type*} [Fintype I] [DecidableEq I]
    {z : I → ℤ} {q T : ℕ}
    (hcnt : ∀ s : ℕ, s < T → ∀ j : ℕ, j < q →
      Paqbr87B2.cnt87B2 z (q * T) (s + j * T)
        = Paqbr87B2.cnt87B2 z (q * T) s)
    (p : G89 z q T × Fin q) :
    res89 z (q * T) (matchedMap89 hcnt p)
      = p.1.1.val + p.2.val * T :=
  (fiberEquiv89 hcnt p.1.1.val p.1.1.isLt p.2.val p.2.isLt
    p.1.2).2

theorem matchedMap89_bijective {I : Type*} [Fintype I]
    [DecidableEq I] {z : I → ℤ} {q T : ℕ} (hq : 0 < q)
    (hT : 0 < T)
    (hcnt : ∀ s : ℕ, s < T → ∀ j : ℕ, j < q →
      Paqbr87B2.cnt87B2 z (q * T) (s + j * T)
        = Paqbr87B2.cnt87B2 z (q * T) s) :
    Function.Bijective (matchedMap89 hcnt) := by
  constructor
  · rintro ⟨⟨s, ξ₀⟩, j⟩ ⟨⟨s', ξ₀'⟩, j'⟩ h
    have hres : s.val + j.val * T = s'.val + j'.val * T := by
      have h1 := res_matchedMap89 hcnt (⟨⟨s, ξ₀⟩, j⟩ :
        G89 z q T × Fin q)
      have h2 := res_matchedMap89 hcnt (⟨⟨s', ξ₀'⟩, j'⟩ :
        G89 z q T × Fin q)
      rw [h] at h1
      rw [← h1, h2]
    have hs_eq : s = s' := by
      apply Fin.ext
      have hmod := congrArg (· % T) hres
      rw [mul_comm j.val T, mul_comm j'.val T,
        Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt s.isLt, Nat.mod_eq_of_lt s'.isLt] at hmod
      exact hmod
    have hj_eq : j = j' := by
      apply Fin.ext
      have hdiv := congrArg (· / T) hres
      rw [mul_comm j.val T, mul_comm j'.val T,
        Nat.add_mul_div_left _ _ hT, Nat.add_mul_div_left _ _ hT,
        Nat.div_eq_of_lt s.isLt, Nat.div_eq_of_lt s'.isLt] at hdiv
      omega
    subst hs_eq
    subst hj_eq
    have hξ : ξ₀ = ξ₀' := by
      apply (fiberEquiv89 hcnt s.val s.isLt j.val j.isLt).injective
      apply Subtype.ext
      exact h
    subst hξ
    rfl
  · intro ξ
    set t := res89 z (q * T) ξ with htdef
    have ht : t < q * T := res89_lt z (Nat.mul_pos hq hT) ξ
    set s := t % T with hsdef
    set j := t / T with hjdef
    have hs : s < T := Nat.mod_lt t hT
    have hj : j < q := by
      rw [hjdef, Nat.div_lt_iff_lt_mul hT]
      exact ht
    have ht_eq : t = s + j * T := by
      rw [hsdef, hjdef, mul_comm]
      exact (Nat.mod_add_div t T).symm
    refine ⟨⟨⟨⟨s, hs⟩, (fiberEquiv89 hcnt s hs j hj).symm
      ⟨ξ, ht_eq⟩⟩, ⟨j, hj⟩⟩, ?_⟩
    show matchedMap89 hcnt _ = ξ
    unfold matchedMap89
    simp

/-- **Matched presentation** (Lemma 2.3 matching existence,
consumed by Lemma 2.4): equal matched-group multiplicities give
an index equivalence `e : G × Fin q ≃ I` with
`z (e (g,j)) ≡ z_g + jT (mod qT)`, on the actual list. -/
noncomputable def matchedEquiv89 {I : Type*} [Fintype I]
    [DecidableEq I] {z : I → ℤ} {q T : ℕ} (hq : 0 < q)
    (hT : 0 < T)
    (hcnt : ∀ s : ℕ, s < T → ∀ j : ℕ, j < q →
      Paqbr87B2.cnt87B2 z (q * T) (s + j * T)
        = Paqbr87B2.cnt87B2 z (q * T) s) :
    G89 z q T × Fin q ≃ I :=
  Equiv.ofBijective (matchedMap89 hcnt)
    (matchedMap89_bijective hq hT hcnt)

theorem res_matchedEquiv89 {I : Type*} [Fintype I]
    [DecidableEq I] {z : I → ℤ} {q T : ℕ} (hq : 0 < q)
    (hT : 0 < T)
    (hcnt : ∀ s : ℕ, s < T → ∀ j : ℕ, j < q →
      Paqbr87B2.cnt87B2 z (q * T) (s + j * T)
        = Paqbr87B2.cnt87B2 z (q * T) s)
    (g : G89 z q T) (j : Fin q) :
    res89 z (q * T) (matchedEquiv89 hq hT hcnt (g, j))
      = g.1.val + j.val * T :=
  res_matchedMap89 hcnt (g, j)

/-! ## 2. Transfer from the matched list to the actual list -/

/-- Character values only see the residue: `ζ^{d·z_ξ} =
ζ^{d·(z_ξ mod L)}` when `ζ^L = 1`. -/
theorem zpow_res89 {I : Type*} {ζ : ℂ} (hζ0 : ζ ≠ 0) {L : ℕ}
    (hL : 0 < L) (hζL : ζ ^ (L : ℤ) = 1) (z : I → ℤ) (ξ : I)
    (d : ℤ) :
    ζ ^ (d * z ξ) = ζ ^ (d * (res89 z L ξ : ℤ)) := by
  have hdecomp : z ξ = (L : ℤ) * (z ξ / (L : ℤ))
      + (res89 z L ξ : ℤ) := by
    unfold res89
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _
      (by exact_mod_cast hL.ne'))]
    have h := Int.ediv_mul_add_emod (z ξ) (L : ℤ)
    linear_combination -h
  have hexp : d * z ξ
      = d * (res89 z L ξ : ℤ) + (L : ℤ) * (d * (z ξ / (L : ℤ))) := by
    linear_combination d * hdecomp
  have hone : ζ ^ ((L : ℤ) * (d * (z ξ / (L : ℤ)))) = 1 := by
    rw [_root_.zpow_mul, hζL, _root_.one_zpow]
  rw [hexp, zpow_add₀ hζ0, hone, mul_one]

section Transfer

variable {I : Type*} [Fintype I] [DecidableEq I] {z : I → ℤ}
  {q T : ℕ} (hq : 0 < q) (hT : 0 < T)
  (hcnt : ∀ s : ℕ, s < T → ∀ j : ℕ, j < q →
    Paqbr87B2.cnt87B2 z (q * T) (s + j * T)
      = Paqbr87B2.cnt87B2 z (q * T) s)

/-- Character value at a matched index equals the matched-list
value. -/
theorem zpow_matchedEquiv89 {ζ : ℂ} (hζ0 : ζ ≠ 0)
    (hζL : ζ ^ ((q * T : ℕ) : ℤ) = 1) (d : ℤ)
    (g : G89 z q T) (j : Fin q) :
    ζ ^ (d * z (matchedEquiv89 hq hT hcnt (g, j)))
      = ζ ^ (d * Paqbr87B2.matchedFreq87B2 (zb89 z q T) q T
          (g, j)) := by
  rw [zpow_res89 hζ0 (Nat.mul_pos hq hT) hζL z _ d,
    res_matchedEquiv89 hq hT hcnt g j]
  congr 1

include hq hT hcnt in
/-- Mask of the actual list equals mask of the matched list. -/
theorem mask_eq89 {ζ : ℂ} (hζ0 : ζ ≠ 0)
    (hζL : ζ ^ ((q * T : ℕ) : ℤ) = 1) (d : ℤ) :
    Paqbr87B2.mask87B2 ζ z d
      = Paqbr87B2.mask87B2 ζ
          (Paqbr87B2.matchedFreq87B2 (zb89 z q T) q T) d := by
  rw [Paqbr87B2.mask87B2, Paqbr87B2.mask87B2,
    ← Equiv.sum_comp (matchedEquiv89 hq hT hcnt)
      (fun ξ => ζ ^ (d * z ξ))]
  apply Finset.sum_congr rfl
  rintro ⟨g, j⟩ -
  exact zpow_matchedEquiv89 hq hT hcnt hζ0 hζL d g j

/-- Projection entries of the matched list are the actual
projection entries at matched indices. -/
theorem proj_entry89 {ζ : ℂ} (hζ0 : ζ ≠ 0)
    (hζL : ζ ^ ((q * T : ℕ) : ℤ) = 1) (w : ℕ → ℚ)
    (a b : G89 z q T × Fin q) :
    Paqbr87B2.proj87B2 ζ
        (Paqbr87B2.matchedFreq87B2 (zb89 z q T) q T) (q * T) w a b
      = Paqbr87B2.proj87B2 ζ z (q * T) w
          (matchedEquiv89 hq hT hcnt a)
          (matchedEquiv89 hq hT hcnt b) := by
  rw [Paqbr87B2.proj87B2_apply, Paqbr87B2.proj87B2_apply]
  apply Finset.sum_congr rfl
  intro x _
  obtain ⟨g, j⟩ := a
  obtain ⟨g', j'⟩ := b
  have ha := zpow_matchedEquiv89 hq hT hcnt hζ0 hζL (x : ℤ) g j
  have hb := zpow_matchedEquiv89 hq hT hcnt hζ0 hζL (x : ℤ) g' j'
  have hexp : ∀ u v : ℤ, ζ ^ ((x : ℤ) * (u - v))
      = ζ ^ ((x : ℤ) * u) / ζ ^ ((x : ℤ) * v) := by
    intro u v
    rw [mul_sub, zpow_sub₀ hζ0]
  rw [hexp, hexp, ← ha, ← hb]

include hq hT hcnt in
/-- The matched projection is an orthogonal projection iff the
actual weighted projection is (reindexing by `matchedEquiv89`;
no rank hypothesis). -/
theorem proj_isProj_iff89 {ζ : ℂ} (hζ0 : ζ ≠ 0)
    (hζL : ζ ^ ((q * T : ℕ) : ℤ) = 1) (w : ℕ → ℚ) :
    ((Paqbr87B2.proj87B2 ζ
        (Paqbr87B2.matchedFreq87B2 (zb89 z q T) q T) (q * T)
        w)ᴴ
      = Paqbr87B2.proj87B2 ζ
          (Paqbr87B2.matchedFreq87B2 (zb89 z q T) q T) (q * T) w
    ∧ Paqbr87B2.proj87B2 ζ
          (Paqbr87B2.matchedFreq87B2 (zb89 z q T) q T) (q * T) w
        * Paqbr87B2.proj87B2 ζ
            (Paqbr87B2.matchedFreq87B2 (zb89 z q T) q T) (q * T) w
      = Paqbr87B2.proj87B2 ζ
          (Paqbr87B2.matchedFreq87B2 (zb89 z q T) q T) (q * T) w)
    ↔ ((Paqbr87B2.proj87B2 ζ z (q * T) w)ᴴ
        = Paqbr87B2.proj87B2 ζ z (q * T) w
      ∧ Paqbr87B2.proj87B2 ζ z (q * T) w
          * Paqbr87B2.proj87B2 ζ z (q * T) w
        = Paqbr87B2.proj87B2 ζ z (q * T) w) := by
  set e := matchedEquiv89 hq hT hcnt with hedef
  set Pm := Paqbr87B2.proj87B2 ζ
    (Paqbr87B2.matchedFreq87B2 (zb89 z q T) q T) (q * T) w with hPm
  set Pz := Paqbr87B2.proj87B2 ζ z (q * T) w with hPz
  have hentry : ∀ a b, Pm a b = Pz (e a) (e b) :=
    fun a b => proj_entry89 hq hT hcnt hζ0 hζL w a b
  have hmul : ∀ a c, (Pm * Pm) a c = (Pz * Pz) (e a) (e c) := by
    intro a c
    rw [Matrix.mul_apply, Matrix.mul_apply,
      ← Equiv.sum_comp e (fun ξ => Pz (e a) ξ * Pz ξ (e c))]
    apply Finset.sum_congr rfl
    intro b _
    rw [hentry a b, hentry b c]
  constructor
  · rintro ⟨hh, hm⟩
    constructor
    · ext ξ η
      obtain ⟨a, rfl⟩ := e.surjective ξ
      obtain ⟨b, rfl⟩ := e.surjective η
      have h := congrFun (congrFun hh a) b
      simp only [Matrix.conjTranspose_apply] at h ⊢
      rw [hentry b a, hentry a b] at h
      exact h
    · ext ξ η
      obtain ⟨a, rfl⟩ := e.surjective ξ
      obtain ⟨c, rfl⟩ := e.surjective η
      have h := congrFun (congrFun hm a) c
      rw [hmul a c, hentry a c] at h
      exact h
  · rintro ⟨hh, hm⟩
    constructor
    · ext a b
      have h := congrFun (congrFun hh (e a)) (e b)
      simp only [Matrix.conjTranspose_apply] at h ⊢
      rw [← hentry b a, ← hentry a b] at h
      exact h
    · ext a c
      have h := congrFun (congrFun hm (e a)) (e c)
      rw [← hmul a c, ← hentry a c] at h
      exact h

include hq hT hcnt in
/-- Support adjacency of the actual list equals that of the
matched list. -/
theorem adjSupp_iff89 {ζ : ℂ} (hζ0 : ζ ≠ 0)
    (hζL : ζ ^ ((q * T : ℕ) : ℤ) = 1) (w : ℕ → ℚ) (x y : ℕ) :
    Paqbr87B2.adjSupp87B2 ζ z (q * T) w x y
      ↔ Paqbr87B2.adjSupp87B2 ζ
          (Paqbr87B2.matchedFreq87B2 (zb89 z q T) q T) (q * T)
          w x y := by
  rw [Paqbr88B1.adjSupp_iff_mask88, Paqbr88B1.adjSupp_iff_mask88]
  have hmask : Paqbr88B1.mask88 ζ z ((x : ℤ) - (y : ℤ))
      = Paqbr88B1.mask88 ζ
          (Paqbr87B2.matchedFreq87B2 (zb89 z q T) q T)
          ((x : ℤ) - (y : ℤ)) :=
    mask_eq89 hq hT hcnt hζ0 hζL _
  rw [hmask]

include hq hT hcnt in
/-- Support components of the actual list equal those of the
matched list. -/
theorem compSupp_iff89 {ζ : ℂ} (hζ0 : ζ ≠ 0)
    (hζL : ζ ^ ((q * T : ℕ) : ℤ) = 1) (w : ℕ → ℚ) (x y : ℕ) :
    Paqbr87B2.compSupp87B2 ζ z (q * T) w x y
      ↔ Paqbr87B2.compSupp87B2 ζ
          (Paqbr87B2.matchedFreq87B2 (zb89 z q T) q T) (q * T)
          w x y := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hadj ih =>
      exact Relation.ReflTransGen.tail ih
        ((adjSupp_iff89 hq hT hcnt hζ0 hζL w _ _).mp hadj)
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hadj ih =>
      exact Relation.ReflTransGen.tail ih
        ((adjSupp_iff89 hq hT hcnt hζ0 hζL w _ _).mpr hadj)

include hq hT hcnt in
/-- Component classes of the actual list equal those of the
matched list. -/
theorem compClass_eq89 {ζ : ℂ} (hζ0 : ζ ≠ 0)
    (hζL : ζ ^ ((q * T : ℕ) : ℤ) = 1) (w : ℕ → ℚ) (x : ℕ) :
    Paqbr88B2.compClass88 ζ z (q * T) w x
      = Paqbr88B2.compClass88 ζ
          (Paqbr87B2.matchedFreq87B2 (zb89 z q T) q T) (q * T)
          w x := by
  ext y
  rw [Paqbr88B2.mem_compClass88, Paqbr88B2.mem_compClass88,
    compSupp_iff89 hq hT hcnt hζ0 hζL w x y]

include hq hT hcnt in
/-- Component weights of the actual list equal those of the
matched list. -/
theorem compWeight_eq89 {ζ : ℂ} (hζ0 : ζ ≠ 0)
    (hζL : ζ ^ ((q * T : ℕ) : ℤ) = 1) (w : ℕ → ℚ) (x : ℕ) :
    Paqbr88B2.compWeight88 ζ z (q * T) w x
      = Paqbr88B2.compWeight88 ζ
          (Paqbr87B2.matchedFreq87B2 (zb89 z q T) q T) (q * T)
          w x := by
  rw [Paqbr88B2.compWeight88, Paqbr88B2.compWeight88,
    compClass_eq89 hq hT hcnt hζ0 hζL w x]

/-! ## 3. Channel conclusions on the actual list -/

include hq hT hcnt in
/-- **Channel component classes, actual list** (Lemma 2.3
components): the class of `s+qt` in the actual support graph is
the image of the channel class of `t`. -/
theorem compClass_channel_actual89 {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (q * T)) (hζ0 : ζ ≠ 0) (w : ℕ → ℚ)
    {s t : ℕ} (hs : s < q) (ht : t < T) :
    (Paqbr88B2.compClass88 (ζ ^ q) (zb89 z q T) T
        (Paqbr87B2.channelWeight87B2 q w s) t).image
        (fun u => s + q * u)
      = Paqbr88B2.compClass88 ζ z (q * T) w (s + q * t) := by
  have hζL : ζ ^ ((q * T : ℕ) : ℤ) = 1 := by
    rw [zpow_natCast]; exact hζ.pow_eq_one
  rw [compClass_eq89 hq hT hcnt hζ0 hζL w (s + q * t)]
  exact Paqbr88B2.compClass_channel_image88 hq hT hζ hζ0
    (zb89 z q T) w hs ht

include hq hT hcnt in
/-- **Channel component weight, actual list**:
`w_s(C') = q·w(C)` for the actual component `C`. -/
theorem compWeight_channel_actual89 {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (q * T)) (hζ0 : ζ ≠ 0) (w : ℕ → ℚ)
    {s t : ℕ} (hs : s < q) (ht : t < T) :
    Paqbr88B2.compWeight88 (ζ ^ q) (zb89 z q T) T
        (Paqbr87B2.channelWeight87B2 q w s) t
      = (q : ℚ) * Paqbr88B2.compWeight88 ζ z (q * T) w
          (s + q * t) := by
  have hζL : ζ ^ ((q * T : ℕ) : ℤ) = 1 := by
    rw [zpow_natCast]; exact hζ.pow_eq_one
  rw [compWeight_eq89 hq hT hcnt hζ0 hζL w (s + q * t)]
  exact Paqbr88B2.compWeight_channel88 hq hT hζ hζ0
    (zb89 z q T) w hs ht

include hq hT hcnt in
/-- Cross-channel points of the actual support graph are not
adjacent (Lemma 2.3: zero inner products between channels). -/
theorem not_adjSupp_cross_channel_actual89 {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (q * T)) (hζ0 : ζ ≠ 0) (w : ℕ → ℚ)
    {s r t h : ℕ} (hs : s < q) (hr : r < q) (hsr : s ≠ r) :
    ¬ Paqbr87B2.adjSupp87B2 ζ z (q * T) w (s + q * t)
      (r + q * h) := by
  have hζL : ζ ^ ((q * T : ℕ) : ℤ) = 1 := by
    rw [zpow_natCast]; exact hζ.pow_eq_one
  rw [adjSupp_iff89 hq hT hcnt hζ0 hζL w]
  exact Paqbr87B2.not_adjSupp_cross_channel87B2 hq hT hζ hζ0
    (zb89 z q T) w hs hr hsr

include hq hT hcnt in
/-- Channel adjacency iff actual adjacency of the lifted points. -/
theorem adjSupp_channel_actual89 {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (q * T)) (hζ0 : ζ ≠ 0) (w : ℕ → ℚ)
    {s t h : ℕ} (hs : s < q) (ht : t < T) (hh : h < T) :
    Paqbr87B2.adjSupp87B2 (ζ ^ q) (zb89 z q T) T
        (Paqbr87B2.channelWeight87B2 q w s) t h
      ↔ Paqbr87B2.adjSupp87B2 ζ z (q * T) w (s + q * t)
          (s + q * h) := by
  have hζL : ζ ^ ((q * T : ℕ) : ℤ) = 1 := by
    rw [zpow_natCast]; exact hζ.pow_eq_one
  rw [adjSupp_iff89 hq hT hcnt hζ0 hζL w]
  exact Paqbr87B2.adjSupp_channel87B2 hq hT hζ hζ0 (zb89 z q T)
    w hs ht hh

end Transfer

/-! ## 4. Connected case -/

/-- **Connected case of Lemma 2.4**: if every support point is
in the component of `x` (support graph connected at `x`), the
component weight is the total weight `σ = σ/q^0`. -/
theorem compWeight_eq_total_of_connected89 {I : Type*}
    [Fintype I] (ζ : ℂ) (z : I → ℤ) (n : ℕ) (w : ℕ → ℚ)
    (hw : ∀ x : ℕ, x < n → 0 ≤ w x) {x : ℕ} (hx : x < n)
    (hconn : ∀ y : ℕ, y < n → 0 < w y →
      Paqbr87B2.compSupp87B2 ζ z n w x y) :
    Paqbr88B2.compWeight88 ζ z n w x
      = Paqbr87B2.total87B2 n w := by
  rw [Paqbr88B2.compWeight88, Paqbr87B2.total87B2]
  apply Finset.sum_subset
  · intro y hy
    exact Finset.mem_range.mpr
      (Paqbr88B2.mem_compClass88.mp hy).1
  · intro y hy hynot
    rw [Finset.mem_range] at hy
    by_contra hne
    have hpos : 0 < w y := lt_of_le_of_ne (hw y hy) (Ne.symm hne)
    exact hynot (Paqbr88B2.mem_compClass88.mpr
      ⟨hy, hconn y hy hpos⟩)


/-! ## 5. Channel projections are orthogonal projections

Lemma 2.3's Fourier splitting is unitary: with the
unnormalised DFT matrix `dftU89` over matched indices,
`dftU89 * (dftU89)ᴴ = q • 1` and
`(q:ℂ)⁻¹ • ((dftU89)ᴴ * P(F,w) * dftU89)` is the block-diagonal
channel matrix of `transGram87B2_eq`.  Hence each channel
projection `Q_s = P(F', w_s)` is an orthogonal projection when
`P(F,w)` is — no full-row-rank hypothesis. -/

/-- Conjugate of a power of a unit root. -/
theorem star_zpow_unit89 {ζ : ℂ} (hζ0 : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (a : ℤ) :
    star (ζ ^ a) = ζ ^ (-a) := by
  rw [← starRingEnd_apply, map_zpow₀, starRingEnd_apply, hstar,
    _root_.inv_zpow, ← _root_.zpow_neg]

/-- Unnormalised DFT matrix over matched indices `(g, j)`:
column `(g', k)` is supported on the matched group of `g'`
with entries `ζ^{-k z_{g'}} (ζ^T)^{-jk}` (the transform in
`transRow87B2`). -/
noncomputable def dftU89 {G : Type*} [DecidableEq G] (ζ : ℂ)
    (zb : G → ℤ) (q T : ℕ) :
    Matrix (G × Fin q) (G × Fin q) ℂ :=
  Matrix.of fun a b =>
    if b.1 = a.1 then
      ζ ^ (-(b.2.val : ℤ) * zb a.1)
        * (ζ ^ T) ^ (-(a.2.val : ℤ) * (b.2.val : ℤ))
    else 0

theorem dftU89_apply {G : Type*} [DecidableEq G] (ζ : ℂ)
    (zb : G → ℤ) (q T : ℕ) (a b : G × Fin q) :
    dftU89 ζ zb q T a b
      = if b.1 = a.1 then
          ζ ^ (-(b.2.val : ℤ) * zb a.1)
            * (ζ ^ T) ^ (-(a.2.val : ℤ) * (b.2.val : ℤ))
        else 0 :=
  rfl

/-- DFT orthogonality: `Ũ Ũᴴ = q • 1`. -/
theorem dftU89_mul_conjTranspose {G : Type*} [Fintype G]
    [DecidableEq G] {ζ : ℂ} {q T : ℕ} (hq : 0 < q) (hT : 0 < T)
    (hζ : IsPrimitiveRoot ζ (q * T)) (hζ0 : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (zb : G → ℤ) :
    dftU89 ζ zb q T * (dftU89 ζ zb q T)ᴴ
      = (q : ℂ) • (1 : Matrix (G × Fin q) (G × Fin q) ℂ) := by
  have hprim : IsPrimitiveRoot (ζ ^ T) q := by
    have h := hζ.pow_of_dvd (p := T) hT.ne' ⟨q, mul_comm q T⟩
    rwa [show q * T / T = q from by
      rw [mul_comm]; exact Nat.mul_div_cancel_left q hT] at h
  have hstarT : star (ζ ^ T) = (ζ ^ T)⁻¹ := by
    rw [star_pow, hstar, inv_pow]
  ext ⟨g, j⟩ ⟨g', j'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hgg : g' = g
  · rw [hgg]
    rw [Finset.sum_eq_single g]
    · -- sum over k : Fin q
      have hterm : ∀ k : Fin q,
          dftU89 ζ zb q T (g, j) (g, k)
            * (dftU89 ζ zb q T)ᴴ (g, k) (g, j')
          = (ζ ^ T) ^ ((k.val : ℤ) * ((j'.val : ℤ) - j.val)) := by
        intro k
        rw [Matrix.conjTranspose_apply, dftU89_apply, dftU89_apply,
          if_pos rfl, if_pos rfl, star_mul,
          star_zpow_unit89 hζ0 hstar,
          star_zpow_unit89 (pow_ne_zero T hζ0) hstarT]
        show (ζ ^ (-(k.val : ℤ) * zb g)
              * (ζ ^ T) ^ (-(j.val : ℤ) * (k.val : ℤ)))
            * ((ζ ^ T) ^ (-(-(j'.val : ℤ) * (k.val : ℤ)))
              * ζ ^ (-(-(k.val : ℤ) * zb g)))
          = (ζ ^ T) ^ ((k.val : ℤ) * ((j'.val : ℤ) - j.val))
        have hζcancel : ζ ^ (-(k.val : ℤ) * zb g)
            * ζ ^ (-(-(k.val : ℤ) * zb g)) = 1 := by
          rw [← zpow_add₀ hζ0]
          simp
        calc (ζ ^ (-(k.val : ℤ) * zb g)
              * (ζ ^ T) ^ (-(j.val : ℤ) * (k.val : ℤ)))
            * ((ζ ^ T) ^ (-(-(j'.val : ℤ) * (k.val : ℤ)))
              * ζ ^ (-(-(k.val : ℤ) * zb g)))
            = (ζ ^ (-(k.val : ℤ) * zb g)
                * ζ ^ (-(-(k.val : ℤ) * zb g)))
              * ((ζ ^ T) ^ (-(j.val : ℤ) * (k.val : ℤ))
                * (ζ ^ T) ^ (-(-(j'.val : ℤ) * (k.val : ℤ)))) := by
              ring
          _ = (ζ ^ T) ^ ((k.val : ℤ) * ((j'.val : ℤ) - j.val)) := by
              rw [hζcancel, one_mul, ← zpow_add₀ (pow_ne_zero T hζ0)]
              congr 1
              ring
      rw [Finset.sum_congr rfl (fun k _ => hterm k),
        Fin.sum_univ_eq_sum_range
          (fun k => (ζ ^ T) ^ ((k : ℤ) * ((j'.val : ℤ) - j.val))) q,
        Paqbr82B1.orth_sum hprim j'.isLt j.isLt]
      by_cases hjj : j' = j
      · subst hjj
        simp [Matrix.smul_apply, Matrix.one_apply]
      · have hne : j'.val ≠ j.val :=
          fun h => hjj (Fin.ext h)
        have hne2 : (g, j) ≠ (g, j') := by
          intro h
          exact hjj (Prod.ext_iff.mp h).2.symm
        simp [Matrix.smul_apply, Matrix.one_apply, hne, hne2]
    · intro g₁ _ hg₁
      apply Finset.sum_eq_zero
      intro k _
      rw [dftU89_apply, if_neg (fun h => hg₁ h), zero_mul]
    · intro hcon
      exact absurd (Finset.mem_univ g) hcon
  · have hzero : ∀ g₁ : G, ∀ k : Fin q,
        dftU89 ζ zb q T (g, j) (g₁, k)
          * (dftU89 ζ zb q T)ᴴ (g₁, k) (g', j') = 0 := by
      intro g₁ k
      by_cases h1 : g₁ = g
      · subst h1
        rw [Matrix.conjTranspose_apply,
          dftU89_apply ζ zb q T (g', j') (g₁, k)]
        split_ifs with h
        · exact absurd h.symm hgg
        · simp
      · rw [dftU89_apply]
        split_ifs with h
        · exact absurd h h1
        · simp
    rw [Finset.sum_eq_zero (fun g₁ _ =>
      Finset.sum_eq_zero (fun k _ => hzero g₁ k))]
    have hne : (g, j) ≠ (g', j') := by
      intro h
      exact hgg (Prod.ext_iff.mp h).1.symm
    simp [Matrix.smul_apply, Matrix.one_apply, hne]


/-- Channel matrix: DFT conjugate of the matched projection,
normalised by `q⁻¹`. -/
noncomputable def qtilde89 {G : Type*} [Fintype G] [DecidableEq G] (ζ : ℂ)
    (zb : G → ℤ) (q T : ℕ) (w : ℕ → ℚ) :
    Matrix (G × Fin q) (G × Fin q) ℂ :=
  (q : ℂ)⁻¹ • ((dftU89 ζ zb q T)ᴴ
    * Paqbr87B2.proj87B2 ζ (Paqbr87B2.matchedFreq87B2 zb q T)
        (q * T) w
    * dftU89 ζ zb q T)

/-- Extraction form of the channel matrix entry: DFT phases
against matched projection entries. -/
theorem qtilde89_entry_extract {G : Type*} [Fintype G]
    [DecidableEq G] (ζ : ℂ) (zb : G → ℤ) (q T : ℕ) (w : ℕ → ℚ)
    (g g' : G) (k k' : Fin q) :
    qtilde89 ζ zb q T w (g, k) (g', k')
      = (q : ℂ)⁻¹ * ∑ j : Fin q, ∑ j' : Fin q,
          star (ζ ^ (-(k.val : ℤ) * zb g)
              * (ζ ^ T) ^ (-(j.val : ℤ) * (k.val : ℤ)))
            * Paqbr87B2.proj87B2 ζ
                (Paqbr87B2.matchedFreq87B2 zb q T) (q * T) w
                (g, j) (g', j')
            * (ζ ^ (-(k'.val : ℤ) * zb g')
              * (ζ ^ T) ^ (-(j'.val : ℤ) * (k'.val : ℤ))) := by
  set Pm := Paqbr87B2.proj87B2 ζ
    (Paqbr87B2.matchedFreq87B2 zb q T) (q * T) w with hPm
  have hinner : ∀ b : G × Fin q,
      ((dftU89 ζ zb q T)ᴴ * Pm) (g, k) b
        = ∑ j : Fin q,
            star (ζ ^ (-(k.val : ℤ) * zb g)
                * (ζ ^ T) ^ (-(j.val : ℤ) * (k.val : ℤ)))
              * Pm (g, j) b := by
    intro b
    rw [Matrix.mul_apply, Fintype.sum_prod_type,
      Finset.sum_eq_single g]
    · apply Finset.sum_congr rfl
      intro j _
      rw [Matrix.conjTranspose_apply, dftU89_apply, if_pos rfl]
    · intro g₁ _ hg₁
      apply Finset.sum_eq_zero
      intro j _
      rw [Matrix.conjTranspose_apply, dftU89_apply,
        if_neg (fun h => hg₁ h.symm), star_zero, zero_mul]
    · intro hcon
      exact absurd (Finset.mem_univ g) hcon
  rw [qtilde89, Matrix.smul_apply, smul_eq_mul, ← hPm,
    Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single g']
  · congr 1
    calc ∑ j' : Fin q, ((dftU89 ζ zb q T)ᴴ * Pm) (g, k) (g', j')
            * dftU89 ζ zb q T (g', j') (g', k')
        = ∑ j' : Fin q, ∑ j : Fin q,
            star (ζ ^ (-(k.val : ℤ) * zb g)
                * (ζ ^ T) ^ (-(j.val : ℤ) * (k.val : ℤ)))
              * Pm (g, j) (g', j')
              * (ζ ^ (-(k'.val : ℤ) * zb g')
                * (ζ ^ T) ^ (-(j'.val : ℤ) * (k'.val : ℤ))) := by
          apply Finset.sum_congr rfl
          intro j' _
          rw [hinner (g', j'), dftU89_apply, if_pos rfl,
            Finset.sum_mul]
      _ = ∑ j : Fin q, ∑ j' : Fin q,
            star (ζ ^ (-(k.val : ℤ) * zb g)
                * (ζ ^ T) ^ (-(j.val : ℤ) * (k.val : ℤ)))
              * Pm (g, j) (g', j')
              * (ζ ^ (-(k'.val : ℤ) * zb g')
                * (ζ ^ T) ^ (-(j'.val : ℤ) * (k'.val : ℤ))) :=
          Finset.sum_comm
  · intro g₂ _ hg₂
    apply Finset.sum_eq_zero
    intro j' _
    rw [dftU89_apply, if_neg (fun h => hg₂ h.symm), mul_zero]
  · intro hcon
    exact absurd (Finset.mem_univ g') hcon

/-- Four-fold sum swap (range sums past `Fin` sums). -/
theorem sum_swap89 {α β γ δ : Type*} [Fintype γ] [Fintype δ]
    (s : Finset α) (t : Finset β) (F : α → β → γ → δ → ℂ) :
    ∑ a ∈ s, ∑ b ∈ t, ∑ c, ∑ d, F a b c d
      = ∑ c, ∑ d, ∑ a ∈ s, ∑ b ∈ t, F a b c d := by
  calc ∑ a ∈ s, ∑ b ∈ t, ∑ c, ∑ d, F a b c d
      = ∑ a ∈ s, ∑ c, ∑ b ∈ t, ∑ d, F a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a ∈ s, ∑ b ∈ t, ∑ d, F a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a ∈ s, ∑ d, ∑ b ∈ t, F a b c d :=
        Finset.sum_congr rfl fun c _ =>
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a ∈ s, ∑ b ∈ t, F a b c d :=
        Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- `transGram87B2` in extraction form (same phases and matched
projection entries as `qtilde89_entry_extract`). -/
theorem transGram_eq_extract89 {G : Type*} [Fintype G]
    [DecidableEq G] {ζ : ℂ} (hζ0 : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (zb : G → ℤ) (q T : ℕ) (w : ℕ → ℚ)
    (g g' : G) (k k' : Fin q) :
    Paqbr87B2.transGram87B2 ζ zb q T w k.val g k'.val g'
      = (q : ℂ)⁻¹ * ∑ j : Fin q, ∑ j' : Fin q,
          star (ζ ^ (-(k.val : ℤ) * zb g)
              * (ζ ^ T) ^ (-(j.val : ℤ) * (k.val : ℤ)))
            * Paqbr87B2.proj87B2 ζ
                (Paqbr87B2.matchedFreq87B2 zb q T) (q * T) w
                (g, j) (g', j')
            * (ζ ^ (-(k'.val : ℤ) * zb g')
              * (ζ ^ T) ^ (-(j'.val : ℤ) * (k'.val : ℤ))) := by
  have hstarT : star (ζ ^ T) = (ζ ^ T)⁻¹ := by
    rw [star_pow, hstar, inv_pow]
  have htrans : ∀ (kk s t : ℕ) (gg : G),
      Paqbr87B2.transRow87B2 ζ zb q T kk s t gg
        = ζ ^ (-((kk : ℤ) * zb gg))
          * ∑ j : Fin q, (ζ ^ T) ^ (-((j.val : ℤ) * (kk : ℤ)))
              * ζ ^ (((s + q * t : ℕ) : ℤ)
                  * Paqbr87B2.matchedFreq87B2 zb q T (gg, j)) := by
    intro kk s t gg
    unfold Paqbr87B2.transRow87B2
    congr 1
    rw [← Fin.sum_univ_eq_sum_range
      (fun j => (ζ ^ T) ^ (-((j : ℤ) * (kk : ℤ)))
        * ζ ^ (((s + q * t : ℕ) : ℤ)
            * (zb gg + (j : ℤ) * (T : ℤ)))) q]
    apply Finset.sum_congr rfl
    intro j _
    rfl
  have hterm : ∀ s t : ℕ,
      (w (s + q * t) : ℂ)
          * star (Paqbr87B2.transRow87B2 ζ zb q T k.val s t g)
          * Paqbr87B2.transRow87B2 ζ zb q T k'.val s t g'
        = ∑ j : Fin q, ∑ j' : Fin q,
            star (ζ ^ (-(k.val : ℤ) * zb g)
                * (ζ ^ T) ^ (-(j.val : ℤ) * (k.val : ℤ)))
              * ((w (s + q * t) : ℂ)
                * ζ ^ (((s + q * t : ℕ) : ℤ)
                    * (Paqbr87B2.matchedFreq87B2 zb q T (g', j')
                      - Paqbr87B2.matchedFreq87B2 zb q T (g, j))))
              * (ζ ^ (-(k'.val : ℤ) * zb g')
                * (ζ ^ T) ^ (-(j'.val : ℤ) * (k'.val : ℤ))) := by
    intro s t
    rw [htrans, htrans, star_mul, star_sum]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro j' _
    have hpow : ζ ^ (-(((s + q * t : ℕ) : ℤ)
          * Paqbr87B2.matchedFreq87B2 zb q T (g, j)))
        * ζ ^ (((s + q * t : ℕ) : ℤ)
          * Paqbr87B2.matchedFreq87B2 zb q T (g', j'))
        = ζ ^ (((s + q * t : ℕ) : ℤ)
          * (Paqbr87B2.matchedFreq87B2 zb q T (g', j')
            - Paqbr87B2.matchedFreq87B2 zb q T (g, j))) := by
      rw [← zpow_add₀ hζ0]
      congr 1
      ring
    rw [star_mul, star_mul,
      star_zpow_unit89 hζ0 hstar,
      star_zpow_unit89 (pow_ne_zero T hζ0) hstarT,
      star_zpow_unit89 hζ0 hstar]
    have hexp1 : (-(k.val : ℤ) * zb g) = -((k.val : ℤ) * zb g) := by
      ring
    have hexp2 : (-(j.val : ℤ) * (k.val : ℤ))
        = -((j.val : ℤ) * (k.val : ℤ)) := by ring
    have hexp3 : (-(k'.val : ℤ) * zb g')
        = -((k'.val : ℤ) * zb g') := by ring
    have hexp4 : (-(j'.val : ℤ) * (k'.val : ℤ))
        = -((j'.val : ℤ) * (k'.val : ℤ)) := by ring
    rw [hexp1, hexp2, hexp3, hexp4,
      star_zpow_unit89 hζ0 hstar,
      star_zpow_unit89 (pow_ne_zero T hζ0) hstarT]
    simp only [neg_neg]
    linear_combination
      (norm := ring_nf)
      ((w (s + q * t) : ℂ)
        * (ζ ^ ((k.val : ℤ) * zb g)
          * (ζ ^ T) ^ ((j.val : ℤ) * (k.val : ℤ)))
        * (ζ ^ (-((k'.val : ℤ) * zb g'))
          * (ζ ^ T) ^ (-((j'.val : ℤ) * (k'.val : ℤ))))) * hpow
  rw [Paqbr87B2.transGram87B2]
  congr 1
  calc ∑ s ∈ range q, ∑ t ∈ range T,
          (w (s + q * t) : ℂ)
            * star (Paqbr87B2.transRow87B2 ζ zb q T k.val s t g)
            * Paqbr87B2.transRow87B2 ζ zb q T k'.val s t g'
      = ∑ s ∈ range q, ∑ t ∈ range T, ∑ j : Fin q, ∑ j' : Fin q,
            star (ζ ^ (-(k.val : ℤ) * zb g)
                * (ζ ^ T) ^ (-(j.val : ℤ) * (k.val : ℤ)))
              * ((w (s + q * t) : ℂ)
                * ζ ^ (((s + q * t : ℕ) : ℤ)
                    * (Paqbr87B2.matchedFreq87B2 zb q T (g', j')
                      - Paqbr87B2.matchedFreq87B2 zb q T (g, j))))
              * (ζ ^ (-(k'.val : ℤ) * zb g')
                * (ζ ^ T) ^ (-(j'.val : ℤ) * (k'.val : ℤ))) := by
          apply Finset.sum_congr rfl
          intro s _
          apply Finset.sum_congr rfl
          intro t _
          exact hterm s t
    _ = ∑ j : Fin q, ∑ j' : Fin q, ∑ s ∈ range q, ∑ t ∈ range T,
            star (ζ ^ (-(k.val : ℤ) * zb g)
                * (ζ ^ T) ^ (-(j.val : ℤ) * (k.val : ℤ)))
              * ((w (s + q * t) : ℂ)
                * ζ ^ (((s + q * t : ℕ) : ℤ)
                    * (Paqbr87B2.matchedFreq87B2 zb q T (g', j')
                      - Paqbr87B2.matchedFreq87B2 zb q T (g, j))))
              * (ζ ^ (-(k'.val : ℤ) * zb g')
                * (ζ ^ T) ^ (-(j'.val : ℤ) * (k'.val : ℤ))) :=
          sum_swap89 _ _ _
    _ = ∑ j : Fin q, ∑ j' : Fin q,
            star (ζ ^ (-(k.val : ℤ) * zb g)
                * (ζ ^ T) ^ (-(j.val : ℤ) * (k.val : ℤ)))
              * Paqbr87B2.proj87B2 ζ
                  (Paqbr87B2.matchedFreq87B2 zb q T) (q * T) w
                  (g, j) (g', j')
              * (ζ ^ (-(k'.val : ℤ) * zb g')
                * (ζ ^ T) ^ (-(j'.val : ℤ) * (k'.val : ℤ))) := by
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro j' _
          have hsum : ∑ s ∈ range q, ∑ t ∈ range T,
                (w (s + q * t) : ℂ)
                  * ζ ^ (((s + q * t : ℕ) : ℤ)
                      * (Paqbr87B2.matchedFreq87B2 zb q T (g', j')
                        - Paqbr87B2.matchedFreq87B2 zb q T (g, j)))
              = Paqbr87B2.proj87B2 ζ
                  (Paqbr87B2.matchedFreq87B2 zb q T) (q * T) w
                  (g, j) (g', j') := by
            rw [Paqbr87B2.proj87B2_apply,
              Paqbr82B1.sum_range_mul_top q T
                (fun x => (w x : ℂ)
                  * ζ ^ ((x : ℤ)
                      * (Paqbr87B2.matchedFreq87B2 zb q T (g', j')
                        - Paqbr87B2.matchedFreq87B2 zb q T (g, j))))]
            apply Finset.sum_congr rfl
            intro s _
            apply Finset.sum_congr rfl
            intro t _
            rw [mul_comm t q]
          rw [← hsum, Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro s _
          rw [Finset.mul_sum, Finset.sum_mul]

/-- Channel matrix entry is `transGram87B2` (Lemma 2.3 block). -/
theorem qtilde89_entry {G : Type*} [Fintype G] [DecidableEq G]
    {ζ : ℂ} (hζ0 : ζ ≠ 0) (hstar : star ζ = ζ⁻¹) (zb : G → ℤ)
    (q T : ℕ) (w : ℕ → ℚ) (g g' : G) (k k' : Fin q) :
    qtilde89 ζ zb q T w (g, k) (g', k')
      = Paqbr87B2.transGram87B2 ζ zb q T w k.val g k'.val g' := by
  rw [qtilde89_entry_extract, transGram_eq_extract89 hζ0 hstar]


/-- The channel matrix is an orthogonal projection when the
matched projection is (DFT unitary conjugation, scaled). -/
theorem qtilde89_isProj {G : Type*} [Fintype G] [DecidableEq G]
    {ζ : ℂ} {q T : ℕ} (hq : 0 < q) (hT : 0 < T)
    (hζ : IsPrimitiveRoot ζ (q * T)) (hζ0 : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (zb : G → ℤ) (w : ℕ → ℚ)
    (hPh : (Paqbr87B2.proj87B2 ζ
        (Paqbr87B2.matchedFreq87B2 zb q T) (q * T) w)ᴴ
      = Paqbr87B2.proj87B2 ζ
          (Paqbr87B2.matchedFreq87B2 zb q T) (q * T) w)
    (hP : Paqbr87B2.proj87B2 ζ
          (Paqbr87B2.matchedFreq87B2 zb q T) (q * T) w
        * Paqbr87B2.proj87B2 ζ
            (Paqbr87B2.matchedFreq87B2 zb q T) (q * T) w
      = Paqbr87B2.proj87B2 ζ
          (Paqbr87B2.matchedFreq87B2 zb q T) (q * T) w) :
    (qtilde89 ζ zb q T w)ᴴ = qtilde89 ζ zb q T w
      ∧ qtilde89 ζ zb q T w * qtilde89 ζ zb q T w
        = qtilde89 ζ zb q T w := by
  set Pm := Paqbr87B2.proj87B2 ζ
    (Paqbr87B2.matchedFreq87B2 zb q T) (q * T) w with hPm
  set U := dftU89 ζ zb q T with hU
  have hUU : U * Uᴴ
      = (q : ℂ) • (1 : Matrix (G × Fin q) (G × Fin q) ℂ) :=
    dftU89_mul_conjTranspose hq hT hζ hζ0 hstar zb
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  constructor
  · rw [qtilde89, ← hPm, ← hU]
    simp [Matrix.conjTranspose_mul, hPh, Matrix.mul_assoc]
  · calc qtilde89 ζ zb q T w * qtilde89 ζ zb q T w
        = ((q : ℂ)⁻¹ * (q : ℂ)⁻¹)
            • ((Uᴴ * Pm * U) * (Uᴴ * Pm * U)) := by
          rw [qtilde89, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = ((q : ℂ)⁻¹ * (q : ℂ)⁻¹)
            • (Uᴴ * (Pm * ((U * Uᴴ) * (Pm * U)))) := by
          congr 1
          simp only [Matrix.mul_assoc]
      _ = ((q : ℂ)⁻¹ * (q : ℂ)⁻¹ * (q : ℂ))
            • (Uᴴ * (Pm * (Pm * U))) := by
          rw [hUU, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
            Matrix.mul_smul, smul_smul]
      _ = (q : ℂ)⁻¹ • (Uᴴ * Pm * U) := by
          rw [← Matrix.mul_assoc Pm Pm U, hP,
            show (q : ℂ)⁻¹ * (q : ℂ)⁻¹ * (q : ℂ) = (q : ℂ)⁻¹ by
              field_simp, Matrix.mul_assoc]
      _ = qtilde89 ζ zb q T w := rfl

/-- **Channel projection is an orthogonal projection**
(Lemma 2.3/2.4): `Q_s = P(F', w_s)` inherits
`Q_s = Q_sᴴ = Q_s²` from the matched projection. -/
theorem channel_proj_isProj89 {G : Type*} [Fintype G]
    [DecidableEq G] {ζ : ℂ} {q T : ℕ} (hq : 0 < q) (hT : 0 < T)
    (hζ : IsPrimitiveRoot ζ (q * T)) (hζ0 : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (zb : G → ℤ) (w : ℕ → ℚ)
    (hPh : (Paqbr87B2.proj87B2 ζ
        (Paqbr87B2.matchedFreq87B2 zb q T) (q * T) w)ᴴ
      = Paqbr87B2.proj87B2 ζ
          (Paqbr87B2.matchedFreq87B2 zb q T) (q * T) w)
    (hP : Paqbr87B2.proj87B2 ζ
          (Paqbr87B2.matchedFreq87B2 zb q T) (q * T) w
        * Paqbr87B2.proj87B2 ζ
            (Paqbr87B2.matchedFreq87B2 zb q T) (q * T) w
      = Paqbr87B2.proj87B2 ζ
          (Paqbr87B2.matchedFreq87B2 zb q T) (q * T) w)
    {s : ℕ} (hs : s < q) :
    (Paqbr87B2.proj87B2 (ζ ^ q) zb T
        (Paqbr87B2.channelWeight87B2 q w s))ᴴ
      = Paqbr87B2.proj87B2 (ζ ^ q) zb T
          (Paqbr87B2.channelWeight87B2 q w s)
    ∧ Paqbr87B2.proj87B2 (ζ ^ q) zb T
          (Paqbr87B2.channelWeight87B2 q w s)
        * Paqbr87B2.proj87B2 (ζ ^ q) zb T
            (Paqbr87B2.channelWeight87B2 q w s)
      = Paqbr87B2.proj87B2 (ζ ^ q) zb T
          (Paqbr87B2.channelWeight87B2 q w s) := by
  obtain ⟨hQh, hQ⟩ := qtilde89_isProj hq hT hζ hζ0 hstar zb w hPh hP
  have hentry : ∀ (g g' : G) (k k' : Fin q),
      qtilde89 ζ zb q T w (g, k) (g', k')
        = if k.val = k'.val then
            Paqbr87B2.proj87B2 (ζ ^ q) zb T
              (Paqbr87B2.channelWeight87B2 q w k.val) g g'
          else 0 := by
    intro g g' k k'
    rw [qtilde89_entry hζ0 hstar,
      Paqbr87B2.transGram87B2_eq hq hT hζ hζ0 hstar zb w k.isLt
        k'.isLt]
  set ks : Fin q := ⟨s, hs⟩ with hks
  have hQs : ∀ g g' : G,
      Paqbr87B2.proj87B2 (ζ ^ q) zb T
          (Paqbr87B2.channelWeight87B2 q w s) g g'
        = qtilde89 ζ zb q T w (g, ks) (g', ks) := by
    intro g g'
    rw [hentry g g' ks ks, if_pos rfl]
  constructor
  · ext g g'
    have h := congrFun (congrFun hQh (g, ks)) (g', ks)
    simp only [Matrix.conjTranspose_apply] at h ⊢
    rw [hQs g' g, hQs g g']
    exact h
  · ext g g''
    have h := congrFun (congrFun hQ (g, ks)) (g'', ks)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
    rw [Matrix.mul_apply, hQs g g'', ← h]
    apply Finset.sum_congr rfl
    intro g₁ _
    rw [Finset.sum_eq_single ks]
    · rw [hQs g g₁, hQs g₁ g'']
    · intro k₁ _ hk₁
      have hne : ks.val ≠ k₁.val :=
        fun heq => hk₁ (Fin.ext heq.symm)
      rw [hentry g g₁ ks k₁, if_neg hne, zero_mul]
    · intro hcon
      exact absurd (Finset.mem_univ ks) hcon

/-! ## 6. Lemma 2.4 saturation step on the actual list -/

/-- **Lemma 2.4 saturation, actual list**: if a matched
multiplicity `c = cnt z (qT) s₀` saturates the total weight
(`c·σ = 1`, eq. (2.7) at the top level), then every channel is
saturated `c·σ_s = 1` and every channel total equals `σ`.
The channel bound `c·σ_s ≤ 1` is (2.7) in the channel
projection `Q_s`, whose base-list fiber over `s₀` has exactly
`c` elements. -/
theorem channel_saturated89 {I : Type*} [Fintype I]
    [DecidableEq I] {z : I → ℤ} {q T : ℕ} (hq : 0 < q)
    (hT : 0 < T)
    (hcnt : ∀ s : ℕ, s < T → ∀ j : ℕ, j < q →
      Paqbr87B2.cnt87B2 z (q * T) (s + j * T)
        = Paqbr87B2.cnt87B2 z (q * T) s)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (q * T)) (hζ0 : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (w : ℕ → ℚ)
    (hPh : (Paqbr87B2.proj87B2 ζ z (q * T) w)ᴴ
      = Paqbr87B2.proj87B2 ζ z (q * T) w)
    (hP : Paqbr87B2.proj87B2 ζ z (q * T) w
        * Paqbr87B2.proj87B2 ζ z (q * T) w
      = Paqbr87B2.proj87B2 ζ z (q * T) w)
    {s₀ : ℕ} (hs₀ : s₀ < T)
    (hc : (Paqbr87B2.cnt87B2 z (q * T) s₀ : ℚ)
        * Paqbr87B2.total87B2 (q * T) w = 1) :
    ∀ s : ℕ, s < q →
      (Paqbr87B2.cnt87B2 z (q * T) s₀ : ℚ)
          * Paqbr87B2.total87B2 T
              (Paqbr87B2.channelWeight87B2 q w s) = 1
        ∧ Paqbr87B2.total87B2 T
              (Paqbr87B2.channelWeight87B2 q w s)
            = Paqbr87B2.total87B2 (q * T) w := by
  have hζL : ζ ^ ((q * T : ℕ) : ℤ) = 1 := by
    rw [zpow_natCast]; exact hζ.pow_eq_one
  obtain ⟨hPmh, hPm⟩ :=
    (proj_isProj_iff89 hq hT hcnt hζ0 hζL w).mpr ⟨hPh, hP⟩
  have hcne : (Paqbr87B2.cnt87B2 z (q * T) s₀ : ℚ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hc
    exact one_ne_zero hc.symm
  have hle : ∀ s ∈ range (q ^ 1),
      (Paqbr87B2.cnt87B2 z (q * T) s₀ : ℚ)
        * Paqbr87B2.total87B2 T (Paqbr88B2.chan88 q 1 s w) ≤ 1 := by
    intro s hs
    rw [Finset.mem_range, pow_one] at hs
    rw [Paqbr88B2.chan88_one]
    obtain ⟨hQh, hQ⟩ := channel_proj_isProj89 hq hT hζ hζ0 hstar
      (zb89 z q T) w hPmh hPm hs
    have hbound := (Paqbr87B2.saturated_proj87B2 (ζ ^ q)
      (zb89 z q T) T (Paqbr87B2.channelWeight87B2 q w s)
      (s₀ : ℤ) hQh hQ).1
    rw [fiber_card_zb89 z q T hs₀] at hbound
    have hbound' : ((Paqbr87B2.cnt87B2 z (q * T) s₀ : ℚ)
        * Paqbr87B2.total87B2 T
            (Paqbr87B2.channelWeight87B2 q w s) : ℝ) ≤ 1 := by
      push_cast
      push_cast at hbound
      exact hbound
    exact_mod_cast hbound'
  have hc' : (Paqbr87B2.cnt87B2 z (q * T) s₀ : ℚ)
      * Paqbr87B2.total87B2 (q ^ 1 * T) w = 1 := by
    rwa [pow_one]
  have hsat := Paqbr88B2.lemma24_saturated_channels88 q 1 T w
    hc' hle
  intro s hs
  have hs' : s ∈ range (q ^ 1) := by
    rw [Finset.mem_range, pow_one]; exact hs
  have h1 := hsat s hs'
  rw [Paqbr88B2.chan88_one] at h1
  refine ⟨h1, ?_⟩
  exact mul_left_cancel₀ hcne (h1.trans hc.symm)

/-- **Lemma 2.4 component formula, connected channel**: under
the saturation hypothesis, a component whose channel support
graph is connected at `t` has actual component weight `σ/q`
(the `r_C = 1` case; the connected case `r_C = 0` is
`compWeight_eq_total_of_connected89`). -/
theorem compWeight_eq_div_of_connected_channel89 {I : Type*}
    [Fintype I] [DecidableEq I] {z : I → ℤ} {q T : ℕ}
    (hq : 0 < q) (hT : 0 < T)
    (hcnt : ∀ s : ℕ, s < T → ∀ j : ℕ, j < q →
      Paqbr87B2.cnt87B2 z (q * T) (s + j * T)
        = Paqbr87B2.cnt87B2 z (q * T) s)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (q * T)) (hζ0 : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (w : ℕ → ℚ)
    (hw : ∀ x : ℕ, x < q * T → 0 ≤ w x)
    (hPh : (Paqbr87B2.proj87B2 ζ z (q * T) w)ᴴ
      = Paqbr87B2.proj87B2 ζ z (q * T) w)
    (hP : Paqbr87B2.proj87B2 ζ z (q * T) w
        * Paqbr87B2.proj87B2 ζ z (q * T) w
      = Paqbr87B2.proj87B2 ζ z (q * T) w)
    {s₀ : ℕ} (hs₀ : s₀ < T)
    (hc : (Paqbr87B2.cnt87B2 z (q * T) s₀ : ℚ)
        * Paqbr87B2.total87B2 (q * T) w = 1)
    {s t : ℕ} (hs : s < q) (ht : t < T)
    (hconn : ∀ u : ℕ, u < T →
      0 < Paqbr87B2.channelWeight87B2 q w s u →
      Paqbr87B2.compSupp87B2 (ζ ^ q) (zb89 z q T) T
        (Paqbr87B2.channelWeight87B2 q w s) t u) :
    Paqbr88B2.compWeight88 ζ z (q * T) w (s + q * t)
      = Paqbr87B2.total87B2 (q * T) w / (q : ℚ) := by
  have hchan_nonneg : ∀ u : ℕ, u < T →
      0 ≤ Paqbr87B2.channelWeight87B2 q w s u := by
    intro u hu
    have hlt : s + q * u < q * T := by
      have h1 : s + q * u < q * (u + 1) := by
        rw [Nat.mul_succ]; omega
      have h2 : q * (u + 1) ≤ q * T :=
        Nat.mul_le_mul_left q hu
      omega
    simp only [Paqbr87B2.channelWeight87B2]
    exact mul_nonneg (by exact_mod_cast hq.le) (hw _ hlt)
  have hcomp_chan : Paqbr88B2.compWeight88 (ζ ^ q) (zb89 z q T) T
        (Paqbr87B2.channelWeight87B2 q w s) t
      = Paqbr87B2.total87B2 (q * T) w := by
    rw [compWeight_eq_total_of_connected89 (ζ ^ q) (zb89 z q T) T
      (Paqbr87B2.channelWeight87B2 q w s) hchan_nonneg ht hconn]
    exact (channel_saturated89 hq hT hcnt hζ hζ0 hstar w hPh hP
      hs₀ hc s hs).2
  have hscale := compWeight_channel_actual89 hq hT hcnt hζ hζ0 w
    hs ht
  rw [hcomp_chan] at hscale
  rw [eq_div_iff (by exact_mod_cast hq.ne' : (q : ℚ) ≠ 0),
    mul_comm]
  exact hscale.symm


/-! ## 7. Disconnected assembly: Lemma 2.2 → matched
presentation → channels (one Lemma 2.4 step) -/

/-- **One Lemma 2.4 step, disconnected case**: from a
disconnected support graph in `Z_{q^b}`, 88B1's least coset
gives level `L = qT`, `T = q^{b-r-1}`, `F[L] = 0` and equal
matched multiplicities; the actual list then has a matched
presentation at level `L`, the ambient-reduced projection is
orthogonal with the same total weight, every channel
projection `Q_s` is orthogonal, component weights are
preserved under reduction and scaled by `q` across channels,
and a saturated matched multiplicity at level `L` forces all
channel totals to equal `σ`. -/
theorem lemma24_step89 {I : Type*} [Fintype I] [DecidableEq I]
    {q b x₀ : ℕ} (hq : q.Prime) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (q ^ b)) (hζ0 : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (w : ℕ → ℚ)
    (hw : ∀ x : ℕ, x < q ^ b → 0 ≤ w x)
    (hx₀ : x₀ < q ^ b) (hwx₀ : 0 < w x₀)
    (hPh : (Paqbr87B2.proj87B2 ζ z (q ^ b) w)ᴴ
      = Paqbr87B2.proj87B2 ζ z (q ^ b) w)
    (hP : Paqbr87B2.proj87B2 ζ z (q ^ b) w
        * Paqbr87B2.proj87B2 ζ z (q ^ b) w
      = Paqbr87B2.proj87B2 ζ z (q ^ b) w)
    (hdis : ∃ x y : ℕ, x < q ^ b ∧ 0 < w x ∧ y < q ^ b ∧ 0 < w y
      ∧ ¬ Paqbr87B2.compSupp87B2 ζ z (q ^ b) w x y) :
    ∃ r : ℕ, r < b
      ∧ Paqbr88B1.InCoset88 (q ^ r) x₀ (q ^ b) w
      ∧ ¬ Paqbr88B1.InCoset88 (q ^ (r + 1)) x₀ (q ^ b) w
      ∧ Paqbr88B1.mask88 ζ z ((q ^ r : ℕ) : ℤ) = 0
      ∧ q ^ (b - r) = q * q ^ (b - r - 1)
      ∧ (∀ s : ℕ, s < q ^ (b - r - 1) → ∀ j : ℕ, j < q →
          Paqbr87B2.cnt87B2 z (q * q ^ (b - r - 1))
              (s + j * q ^ (b - r - 1))
            = Paqbr87B2.cnt87B2 z (q * q ^ (b - r - 1)) s)
      ∧ Paqbr87B2.total87B2 (q * q ^ (b - r - 1))
            (Paqbr87B2.restrictWeight87B2 (x₀ % q ^ r) (q ^ r) w)
          = Paqbr87B2.total87B2 (q ^ b) w
      ∧ (Paqbr87B2.proj87B2 (ζ ^ (q ^ r)) z (q * q ^ (b - r - 1))
            (Paqbr87B2.restrictWeight87B2 (x₀ % q ^ r) (q ^ r)
              w))ᴴ
          = Paqbr87B2.proj87B2 (ζ ^ (q ^ r)) z
              (q * q ^ (b - r - 1))
              (Paqbr87B2.restrictWeight87B2 (x₀ % q ^ r) (q ^ r) w)
      ∧ Paqbr87B2.proj87B2 (ζ ^ (q ^ r)) z (q * q ^ (b - r - 1))
            (Paqbr87B2.restrictWeight87B2 (x₀ % q ^ r) (q ^ r) w)
          * Paqbr87B2.proj87B2 (ζ ^ (q ^ r)) z
              (q * q ^ (b - r - 1))
              (Paqbr87B2.restrictWeight87B2 (x₀ % q ^ r) (q ^ r) w)
          = Paqbr87B2.proj87B2 (ζ ^ (q ^ r)) z
              (q * q ^ (b - r - 1))
              (Paqbr87B2.restrictWeight87B2 (x₀ % q ^ r) (q ^ r) w)
      ∧ (∀ s : ℕ, s < q →
          (Paqbr87B2.proj87B2 ((ζ ^ (q ^ r)) ^ q)
              (zb89 z q (q ^ (b - r - 1))) (q ^ (b - r - 1))
              (Paqbr87B2.channelWeight87B2 q
                (Paqbr87B2.restrictWeight87B2 (x₀ % q ^ r)
                  (q ^ r) w) s))ᴴ
            = Paqbr87B2.proj87B2 ((ζ ^ (q ^ r)) ^ q)
                (zb89 z q (q ^ (b - r - 1))) (q ^ (b - r - 1))
                (Paqbr87B2.channelWeight87B2 q
                  (Paqbr87B2.restrictWeight87B2 (x₀ % q ^ r)
                    (q ^ r) w) s)
          ∧ Paqbr87B2.proj87B2 ((ζ ^ (q ^ r)) ^ q)
                (zb89 z q (q ^ (b - r - 1))) (q ^ (b - r - 1))
                (Paqbr87B2.channelWeight87B2 q
                  (Paqbr87B2.restrictWeight87B2 (x₀ % q ^ r)
                    (q ^ r) w) s)
              * Paqbr87B2.proj87B2 ((ζ ^ (q ^ r)) ^ q)
                  (zb89 z q (q ^ (b - r - 1))) (q ^ (b - r - 1))
                  (Paqbr87B2.channelWeight87B2 q
                    (Paqbr87B2.restrictWeight87B2 (x₀ % q ^ r)
                      (q ^ r) w) s)
              = Paqbr87B2.proj87B2 ((ζ ^ (q ^ r)) ^ q)
                  (zb89 z q (q ^ (b - r - 1))) (q ^ (b - r - 1))
                  (Paqbr87B2.channelWeight87B2 q
                    (Paqbr87B2.restrictWeight87B2 (x₀ % q ^ r)
                      (q ^ r) w) s))
      ∧ (∀ t : ℕ, t < q * q ^ (b - r - 1) →
          Paqbr88B2.compWeight88 (ζ ^ (q ^ r)) z
              (q * q ^ (b - r - 1))
              (Paqbr87B2.restrictWeight87B2 (x₀ % q ^ r)
                (q ^ r) w) t
            = Paqbr88B2.compWeight88 ζ z (q ^ b) w
                (x₀ % q ^ r + q ^ r * t))
      ∧ (∀ s : ℕ, s < q → ∀ t : ℕ, t < q ^ (b - r - 1) →
          Paqbr88B2.compWeight88 ((ζ ^ (q ^ r)) ^ q)
              (zb89 z q (q ^ (b - r - 1))) (q ^ (b - r - 1))
              (Paqbr87B2.channelWeight87B2 q
                (Paqbr87B2.restrictWeight87B2 (x₀ % q ^ r)
                  (q ^ r) w) s) t
            = (q : ℚ) * Paqbr88B2.compWeight88 (ζ ^ (q ^ r)) z
                (q * q ^ (b - r - 1))
                (Paqbr87B2.restrictWeight87B2 (x₀ % q ^ r)
                  (q ^ r) w) (s + q * t))
      ∧ (∀ s₀ : ℕ, s₀ < q ^ (b - r - 1) →
          (Paqbr87B2.cnt87B2 z (q * q ^ (b - r - 1)) s₀ : ℚ)
              * Paqbr87B2.total87B2 (q * q ^ (b - r - 1))
                  (Paqbr87B2.restrictWeight87B2 (x₀ % q ^ r)
                    (q ^ r) w) = 1 →
          ∀ s : ℕ, s < q →
            Paqbr87B2.total87B2 (q ^ (b - r - 1))
                (Paqbr87B2.channelWeight87B2 q
                  (Paqbr87B2.restrictWeight87B2 (x₀ % q ^ r)
                    (q ^ r) w) s)
              = Paqbr87B2.total87B2 (q ^ b) w) := by
  obtain ⟨r, hr, hcoset, hmax, hmask, -, hcnt⟩ :=
    Paqbr88B1.lemma22_88 hq hζ hζ0 hstar z w hx₀ hwx₀ hdis
  set T := q ^ (b - r - 1) with hTdef
  have hT : 0 < T := pow_pos hq.pos _
  have hL : q ^ (b - r) = q * T := by
    have hk : b - r = (b - r - 1) + 1 := by omega
    rw [hk, pow_succ']
  have hcnt' : ∀ s : ℕ, s < T → ∀ j : ℕ, j < q →
      Paqbr87B2.cnt87B2 z (q * T) (s + j * T)
        = Paqbr87B2.cnt87B2 z (q * T) s := by
    intro s hs j hj
    rw [← hL]
    exact hcnt s hs j hj
  have hLm : q ^ (b - r) * q ^ r = q ^ b := by
    rw [← pow_add]
    congr 1
    omega
  have ha : x₀ % q ^ r < q ^ r :=
    Nat.mod_lt _ (pow_pos hq.pos r)
  have hsupp : ∀ x ∈ range (q ^ (b - r) * q ^ r),
      (∀ t ∈ range (q ^ (b - r)), x ≠ x₀ % q ^ r + q ^ r * t) →
      w x = 0 := by
    intro x hx hnot
    rw [Finset.mem_range, hLm] at hx
    by_contra hwx
    have hwpos : 0 < w x := lt_of_le_of_ne (hw x hx) (Ne.symm hwx)
    have hmod : x % q ^ r = x₀ % q ^ r := hcoset x hx hwpos
    apply hnot (x / q ^ r)
    · rw [Finset.mem_range]
      apply Nat.div_lt_of_lt_mul
      rw [mul_comm, hLm]
      exact hx
    · have hdecomp := Nat.div_add_mod x (q ^ r)
      rw [hmod] at hdecomp
      omega
  set wr := Paqbr87B2.restrictWeight87B2 (x₀ % q ^ r) (q ^ r) w
    with hwrdef
  have htotal : Paqbr87B2.total87B2 (q * T) wr
      = Paqbr87B2.total87B2 (q ^ b) w := by
    have h := Paqbr87B2.total_ambient87B2 ha (pow_pos hq.pos r) w
      hsupp
    rw [hLm] at h
    rwa [hL] at h
  have hproj : (Paqbr87B2.proj87B2 (ζ ^ (q ^ r)) z (q * T) wr)ᴴ
        = Paqbr87B2.proj87B2 (ζ ^ (q ^ r)) z (q * T) wr
      ∧ Paqbr87B2.proj87B2 (ζ ^ (q ^ r)) z (q * T) wr
          * Paqbr87B2.proj87B2 (ζ ^ (q ^ r)) z (q * T) wr
        = Paqbr87B2.proj87B2 (ζ ^ (q ^ r)) z (q * T) wr := by
    have h := Paqbr87B2.proj_ambient87B2_isProj hζ0 hstar z ha
      (pow_pos hq.pos r) w hsupp (by rwa [hLm]) (by rwa [hLm])
    rw [hL] at h
    have hpow : ζ ^ ((q ^ r : ℕ) : ℤ) = ζ ^ (q ^ r) := by
      rw [zpow_natCast]
    rwa [hpow] at h
  have hζr : IsPrimitiveRoot (ζ ^ (q ^ r)) (q * T) := by
    have h := Paqbr88B1.isPrimitiveRoot_pow_q88 hq hζ hr.le
    rwa [hL] at h
  have hζr0 : ζ ^ (q ^ r) ≠ 0 := pow_ne_zero _ hζ0
  have hstarr : star (ζ ^ (q ^ r)) = (ζ ^ (q ^ r))⁻¹ := by
    rw [star_pow, hstar, inv_pow]
  have hζrL : (ζ ^ (q ^ r)) ^ ((q * T : ℕ) : ℤ) = 1 := by
    rw [zpow_natCast]; exact hζr.pow_eq_one
  obtain ⟨hPmh, hPm⟩ :=
    (proj_isProj_iff89 hq.pos hT hcnt' hζr0 hζrL wr).mpr hproj
  refine ⟨r, hr, hcoset, hmax, hmask, hL, hcnt', htotal,
    hproj.1, hproj.2, ?_, ?_, ?_, ?_⟩
  · intro s hs
    exact channel_proj_isProj89 hq.pos hT hζr hζr0 hstarr
      (zb89 z q T) wr hPmh hPm hs
  · intro t ht
    have ht' : t < q ^ (b - r) := by rwa [hL]
    have h := Paqbr88B2.compWeight_ambient88 ζ z ha
      (pow_pos hq.pos r) w hsupp ht'
    rw [hLm, hL] at h
    have hpow : ζ ^ ((q ^ r : ℕ) : ℤ) = ζ ^ (q ^ r) := by
      rw [zpow_natCast]
    rwa [hpow] at h
  · intro s hs t ht
    exact compWeight_channel_actual89 hq.pos hT hcnt' hζr hζr0 wr
      hs ht
  · intro s₀ hs₀ hc s hs
    have h := (channel_saturated89 hq.pos hT hcnt' hζr hζr0
      hstarr wr hproj.1 hproj.2 hs₀ hc s hs).2
    rwa [htotal] at h

/-! ## Regression (true calls) and residual -/

/-- Regression: `q = 2`, `T = 1`, `ζ = -1`, frequencies
`![0,1]`, weights `1/2`.  Matched presentation residue,
channel saturation (`c = 1`, `σ = 1`), connected-channel
component weight `σ/q = 1/2`, and the connected case
`w(C) = σ = 1` for frequencies `![0,0]`. -/
theorem regression89B1 :
    res89 ![0, 1] (2 * 1)
        (matchedEquiv89 (I := Fin 2) (z := ![0, 1]) (q := 2)
          (T := 1) (by norm_num) (by norm_num)
          (by
            intro s hs j hj
            interval_cases s
            interval_cases j <;> decide)
          (⟨⟨0, by norm_num⟩, ⟨0, by norm_num [res89]⟩⟩, ⟨1, by norm_num⟩))
      = 1
    ∧ Paqbr88B2.compWeight88 (-1 : ℂ) ![0, 1] (2 * 1)
          (fun _ => (1 : ℚ) / 2) 0
        = Paqbr87B2.total87B2 (2 * 1) (fun _ => (1 : ℚ) / 2)
            / (2 : ℚ)
    ∧ Paqbr88B2.compWeight88 (-1 : ℂ) ![0, 0] 2
          (fun _ => (1 : ℚ) / 2) 0
        = Paqbr87B2.total87B2 2 (fun _ => (1 : ℚ) / 2) := by
  have hζ : IsPrimitiveRoot (-1 : ℂ) (2 * 1) := by
    show IsPrimitiveRoot (-1 : ℂ) 2
    refine ⟨by norm_num, ?_⟩
    intro l hl
    rcases Nat.even_or_odd l with hev | hodd
    · exact hev.two_dvd
    · rw [hodd.neg_one_pow] at hl
      norm_num at hl
  have hstar : star (-1 : ℂ) = (-1 : ℂ)⁻¹ := by simp
  have hcnt : ∀ s : ℕ, s < 1 → ∀ j : ℕ, j < 2 →
      Paqbr87B2.cnt87B2 ![0, 1] (2 * 1) (s + j * 1)
        = Paqbr87B2.cnt87B2 ![0, 1] (2 * 1) s := by
    intro s hs j hj
    interval_cases s
    interval_cases j <;> decide
  have hPentry : ∀ ξ η : Fin 2,
      Paqbr87B2.proj87B2 (-1 : ℂ) ![0, 1] (2 * 1)
          (fun _ => (1 : ℚ) / 2) ξ η
        = if ξ = η then 1 else 0 := by
    intro ξ η
    fin_cases ξ <;> fin_cases η <;>
      norm_num [Paqbr87B2.proj87B2_apply, Finset.sum_range_succ]
  have hPh : (Paqbr87B2.proj87B2 (-1 : ℂ) ![0, 1] (2 * 1)
        (fun _ => (1 : ℚ) / 2))ᴴ
      = Paqbr87B2.proj87B2 (-1 : ℂ) ![0, 1] (2 * 1)
          (fun _ => (1 : ℚ) / 2) := by
    ext ξ η
    rw [Matrix.conjTranspose_apply, hPentry, hPentry]
    by_cases h : ξ = η
    · simp [h]
    · simp [h, Ne.symm h]
  have hP : Paqbr87B2.proj87B2 (-1 : ℂ) ![0, 1] (2 * 1)
        (fun _ => (1 : ℚ) / 2)
      * Paqbr87B2.proj87B2 (-1 : ℂ) ![0, 1] (2 * 1)
          (fun _ => (1 : ℚ) / 2)
      = Paqbr87B2.proj87B2 (-1 : ℂ) ![0, 1] (2 * 1)
          (fun _ => (1 : ℚ) / 2) := by
    ext ξ η
    rw [Matrix.mul_apply]
    simp only [hPentry]
    rw [Finset.sum_eq_single ξ]
    · simp
    · intro ξ₁ _ hξ₁
      simp [Ne.symm hξ₁]
    · intro hcon
      exact absurd (Finset.mem_univ ξ) hcon
  refine ⟨?_, ?_, ?_⟩
  · have h := res_matchedEquiv89 (I := Fin 2) (z := ![0, 1])
      (q := 2) (T := 1) (by norm_num) (by norm_num) hcnt
      (⟨⟨0, by norm_num⟩, ⟨0, by norm_num [res89]⟩⟩ :
        G89 ![0, 1] 2 1) ⟨1, by norm_num⟩
    exact h
  · have hc : (Paqbr87B2.cnt87B2 ![0, 1] (2 * 1) 0 : ℚ)
        * Paqbr87B2.total87B2 (2 * 1) (fun _ => (1 : ℚ) / 2)
        = 1 := by
      have hcnt0 : Paqbr87B2.cnt87B2 ![0, 1] (2 * 1) 0 = 1 := by
        decide
      rw [hcnt0]
      norm_num [Paqbr87B2.total87B2, Finset.sum_range_succ]
    have h := compWeight_eq_div_of_connected_channel89
      (z := ![0, 1]) (q := 2) (T := 1) (by norm_num) (by norm_num)
      hcnt hζ (by norm_num) hstar (fun _ => (1 : ℚ) / 2)
      (fun x _ => by norm_num) hPh hP (s₀ := 0) (by norm_num) hc
      (s := 0) (t := 0) (by norm_num) (by norm_num)
      (by
        intro u hu _
        interval_cases u
        exact Relation.ReflTransGen.refl)
    simpa using h
  · apply compWeight_eq_total_of_connected89
    · intro x _
      norm_num
    · norm_num
    · intro y hy _
      interval_cases y
      · exact Relation.ReflTransGen.refl
      · apply Relation.ReflTransGen.single
        refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
          ⟨by norm_num, ?_⟩⟩
        norm_num [Fin.sum_univ_two]

/-! ## Residual (exact, not assumed)

Proved here: the matched presentation `I ≃ G × Fin q` from
equal matched-group multiplicities, with mask / projection /
adjacency / component / component-weight transfer to the
actual list; channel component classes and weights on the
actual list; channel projections `Q_s` orthogonal (DFT
unitary conjugation); Lemma 2.4 saturation step and the
connected-channel component formula `w(C) = σ/q`; the
connected case `w(C) = σ`; and the disconnected one-step
assembly from 88B1 Lemma 2.2 through ambient reduction to
channels, including channel totals under a saturated matched
multiplicity at the reduced level.  No full-row-rank or
integer-locality supplier was used; no supply `Prop` packages
any input.

Not proved here (precise remaining inputs):
1. Lemma 2.4 in full: `w(C) = σ/q^{r_C}` for *every*
   component by induction on the `q`-exponent.  The one-step
   reduction above is proved, but iterating it requires
   tracking the saturation multiplicity through ambient
   reduction (the hypothesis consumed here is saturation of
   the matched multiplicity `cnt z (qT) s₀` at the current
   level, not of an original exact-frequency fiber), locating
   each component in a channel at each level, and accumulating
   `r_C`.  That induction assembly is the remaining step.
2. Lemma 2.5 cyclotomic coefficient comparison (other line).
3. Theorem 2 Case 1 matched-group/channel-total identification
   in the `p`-refinement (consumes item 1).
`hTwoPrimary'` / PAQBR are not claimed.
-/

#print axioms matchedEquiv89
#print axioms fiber_card_zb89
#print axioms mask_eq89
#print axioms proj_isProj_iff89
#print axioms compClass_channel_actual89
#print axioms compWeight_channel_actual89
#print axioms compWeight_eq_total_of_connected89
#print axioms dftU89_mul_conjTranspose
#print axioms qtilde89_entry
#print axioms channel_proj_isProj89
#print axioms channel_saturated89
#print axioms compWeight_eq_div_of_connected_channel89
#print axioms lemma24_step89
#print axioms regression89B1


end Paqbr89B1
