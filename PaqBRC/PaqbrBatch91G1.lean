module

public import Mathlib
public import PaqBRC.PaqbrBatch88B1
public import PaqBRC.PaqbrBatch89B1
public import PaqBRC.PaqbrBatch89B2
public import PaqBRC.PaqbrBatch89B3
public import PaqBRC.PaqbrBatch91B1
public import PaqBRC.PaqbrBatch91F1
public import PaqBRC.PaqbrBatch91F2
public import PaqBRC.PaqbrBatch91F3

@[expose] public section

/-!
# Batch91 G1: Lemma 3.1 extension (`h31`) and the
# unconditional `hZero` branch

Song–Wang Lemma 3.1 (arXiv:2611.38476v1, §3.1): a
block-diagonal orthogonal projection `P(F, w)` in
`Z_{q^e}` with `R_d(w, F_{β0})` on one part sublist has
`R_d(w, F)` on the full list.  This discharges B1's
literal residual `h31` (the saturated-frequency supply
proposed for it is false in general, see 91F1), and
assembles C2's `hZero` branch unconditionally via B1
`rdSupp_full_of_zero91`.

Proof by strong induction on `e` (the partition is into
`Fin m` for arbitrary `m`; the family case is `m = p`):

* `e = 0`, empty part, zero total, and connected support
  graph are direct (component weight `0`, a singleton
  weight, or the total `σ`, which `R_d` on the sublist
  supplies).
* Least coset level `r ≥ 1` (88B1 `exists_least_coset88`):
  ambient reduction to `Z_{q^{e-r}}` (87B2 gauge,
  91F2 `rdSupp_ambient_iff91`), same partition, block
  diagonality preserved by the diagonal gauge; induction.
* `r = 0`, disconnected: Lemma 2.2 (88B1 `lemma22_88`)
  gives equal matched-group multiplicities, hence the
  matched presentation `I ≃ G × Fin q` (89B1) at
  `T = q^{e-1}`.
  - Case A: `β0` is a union of matched groups.  Each
    channel projection `Q_s` (89B3 `channel_isProj89`) is
    block diagonal for the binary partition
    "`β0`-group or not" (DFT inversion of the entry
    formula), the channel sublist inherits `R_d` from
    the original sublist (component correspondence
    across one channel level), induction at `e - 1`
    gives `R_d` on every channel, and
    89B3 `rdSupp_of_channels89` lifts it back.
  - Case B: some matched group meets `β0` partially.
    The cross-part entry inside the group forces all
    channel totals equal (`σ_s = σ`, cyclotomic
    coefficient comparison 89B2
    `coeff_compare_basis_one89`).  A support point `y`
    prime to `q` exists (least coset `r = 0`); the
    `β0`-restriction of the fixed row `u_y`, read in
    channel `0` coordinates, is a fixed row of `Q_0` of
    Lemma 2.5 shape `ζ^{y z_g} b_{z_g}` with
    `b_g = ∑_{j ∈ β0(g)} ω^{yj} ∈ ℚ(ω)`, `ω = ζ^T`
    (well-defined on frequency fibres: equal base
    frequency and equal channel totals force equal
    part patterns).  Lemma 2.5 (91F1
    `lemma25_fixed_row91F1`) at the partially met group
    (where `b_g ≠ 0`, a proper nonempty subset sum at a
    primitive `q`-th root) gives a saturated base
    frequency `c_a σ = 1`; Lemma 2.4 (89B2
    `lemma24_RdSupp89`) then gives `R_d` on every
    channel (same `c_a`, same total `σ ∈ R_d`), and
    `rdSupp_of_channels89` lifts it back.

No `sorry`, no new supply `Prop`, no saturated-frequency
assumption.
-/

namespace Paqbr91G1

open Finset Matrix Polynomial
open Paqbr87B2 Paqbr87B3 Paqbr88B2

attribute [local instance] Classical.propDecidable

/-! ## Generic transport: component weights see only the mask -/

/-- Component weights depend only on the mask function:
equal masks give equal component weights. -/
theorem compWeight_eq_of_mask_eq91 {I J : Type*} [Fintype I]
    [Fintype J] (ζ : ℂ) {z₁ : I → ℤ} {z₂ : J → ℤ} (n : ℕ)
    (w : ℕ → ℚ)
    (hmask : ∀ d : ℤ, mask87B2 ζ z₁ d = mask87B2 ζ z₂ d)
    (x : ℕ) :
    compWeight88 ζ z₁ n w x = compWeight88 ζ z₂ n w x := by
  have hadj : ∀ a b : ℕ,
      adjSupp87B2 ζ z₁ n w a b ↔ adjSupp87B2 ζ z₂ n w a b := by
    intro a b
    rw [Paqbr88B1.adjSupp_iff_mask88,
      Paqbr88B1.adjSupp_iff_mask88]
    simp only [Paqbr88B1.mask88, hmask]
  have hclass : compClass88 ζ z₁ n w x
      = compClass88 ζ z₂ n w x := by
    ext y
    simp only [mem_compClass88]
    constructor
    · rintro ⟨hy, hcomp⟩
      exact ⟨hy, Relation.ReflTransGen.mono
        (fun a b hab => (hadj a b).mp hab) _ _ hcomp⟩
    · rintro ⟨hy, hcomp⟩
      exact ⟨hy, Relation.ReflTransGen.mono
        (fun a b hab => (hadj a b).mpr hab) _ _ hcomp⟩
  rw [compWeight88, compWeight88, hclass]

/-- `R_d` transport across equal masks. -/
theorem rdSupp_of_mask_eq91 {I J : Type*} [Fintype I]
    [Fintype J] {p d : ℕ} (ζ : ℂ) {z₁ : I → ℤ} {z₂ : J → ℤ}
    (n : ℕ) (w : ℕ → ℚ)
    (hmask : ∀ δ : ℤ, mask87B2 ζ z₁ δ = mask87B2 ζ z₂ δ)
    (h : RdSupp88 p d ζ z₁ n w) :
    RdSupp88 p d ζ z₂ n w := by
  intro x hx
  rw [← compWeight_eq_of_mask_eq91 ζ n w hmask x]
  exact h x hx

/-- `0 ∈ R_d`. -/
theorem inLocal_zero91 {p d : ℕ} (hp : p.Prime) :
    Paqbr83C1.InLocal83C1 p d 0 :=
  ⟨0, 1, hp.not_dvd_one, by simp⟩

/-! ## Fixed support rows in the `proj87B2` model -/

/-- **Fixed support row**: `w y ≠ 0` (with `y < n`) implies
the character row `u_y` is fixed by `P(F, w)`
(87B1 `charRow_fixed_of_mem_supp` transported across
88B1 `weightProj_eq_proj88`). -/
theorem fixed_row91 {I : Type*} [Fintype I] [DecidableEq I]
    {ζ : ℂ} (hζ0 : ζ ≠ 0) (hstar : star ζ = ζ⁻¹)
    (z : I → ℤ) (n : ℕ) (w : ℕ → ℚ) (hw : ∀ x, 0 ≤ w x)
    (hP : IsProj87 (proj87B2 ζ z n w))
    {y : ℕ} (hy : y < n) (hwy : w y ≠ 0) :
    Matrix.vecMul (row87B2 ζ z (y : ℤ)) (proj87B2 ζ z n w)
      = row87B2 ζ z (y : ℤ) := by
  have hstar' : starRingEnd ℂ ζ = ζ⁻¹ := by
    rw [starRingEnd_apply]; exact hstar
  have hproj_eq : proj87B2 ζ z n
        (fun x => if x < n then w x else 0)
      = proj87B2 ζ z n w := by
    ext ξ η
    rw [proj87B2_apply, proj87B2_apply]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_range] at hx
    simp [hx]
  have hweight : Paqbr87B1.weightProj ζ z
        (fun x : Fin n => (x : ℤ)) (fun x : Fin n => w x.val)
      = proj87B2 ζ z n w := by
    rw [Paqbr88B1.weightProj_eq_proj88 hζ0 hstar z n
      (fun x : Fin n => w x.val)]
    exact hproj_eq
  have hfix := Paqbr87B1.charRow_fixed_of_mem_supp ζ z
    (fun x : Fin n => (x : ℤ))
    (w := fun x : Fin n => w x.val)
    (fun x => hw x.val)
    (by rw [hweight]; exact hP)
    (x := ⟨y, hy⟩) hwy
  rw [hweight] at hfix
  funext η
  have h := congrFun hfix η
  simp only [Paqbr87B1.rowMul, Paqbr87B1.charRow] at h
  simp only [Matrix.vecMul, dotProduct, row87B2]
  exact h

/-- Restriction of a fixed row to a part is fixed by a
block-diagonal projection (zero extension). -/
theorem fixed_restrict_part91 {I : Type*} [Fintype I]
    {m : ℕ} (part : I → Fin m) (β0 : Fin m)
    {P : Matrix I I ℂ} (hbd : BlockDiag87 part P)
    {u : I → ℂ} (hfix : Matrix.vecMul u P = u) :
    Matrix.vecMul (fun ξ => if part ξ = β0 then u ξ else 0) P
      = fun ξ => if part ξ = β0 then u ξ else 0 := by
  funext η
  simp only [Matrix.vecMul, dotProduct]
  by_cases hη : part η = β0
  · simp only [hη, ↓reduceIte]
    have hrow : u η = ∑ ξ, u ξ * P ξ η := by
      have h := congrFun hfix η
      simpa [Matrix.vecMul, dotProduct] using h.symm
    rw [hrow]
    apply Finset.sum_congr rfl
    intro ξ _
    by_cases hξ : part ξ = β0
    · simp only [hξ, ↓reduceIte]
    · simp [hξ, hbd ξ η (fun h => hξ (h.trans hη))]
  · simp only [hη, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro ξ _
    by_cases hξ : part ξ = β0
    · simp [hξ, hbd ξ η (fun h => hη (h.symm.trans hξ))]
    · simp [hξ]

/-! ## Matched entry formula (DFT over channels) -/

/-- **Matched entry formula**: in the matched presentation
at `q * T`, the `(g, j), (g', j')` entry is the inverse
DFT over channels of `ζ^{s(z_{g'} - z_g)} Q_s(g, g')`,
where `Q_s` is the `s`-th channel projection. -/
theorem proj_entry_channel_sum91 {G : Type*} [Fintype G]
    {ζ : ℂ} {q T : ℕ} (hq : 0 < q)
    (hζ : IsPrimitiveRoot ζ (q * T))
    (hζ0 : ζ ≠ 0) (z : G → ℤ) (w : ℕ → ℚ)
    (g g' : G) (j j' : Fin q) :
    proj87B2 ζ (matchedFreq87B2 z q T) (q * T) w (g, j) (g', j')
      = (q : ℂ)⁻¹ * ∑ s ∈ range q,
          ζ ^ ((s : ℤ) * (z g' - z g))
            * (ζ ^ T) ^ ((s : ℤ) * ((j' : ℤ) - (j : ℤ)))
            * proj87B2 (ζ ^ q) z T (channelWeight87B2 q w s)
                g g' := by
  classical
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [proj87B2_apply, Paqbr82B1.sum_range_mul_top q T,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mem_range] at hs
  rw [proj87B2_apply, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.mem_range] at ht
  have hdiff : matchedFreq87B2 z q T (g', j')
        - matchedFreq87B2 z q T (g, j)
      = (z g' - z g) + ((j' : ℤ) - (j : ℤ)) * (T : ℤ) := by
    simp only [matchedFreq87B2]
    ring
  have hx : s + t * q = s + q * t := by ring
  rw [hx, hdiff,
    Paqbr89B3.chan_term89 hζ hζ0 s t (z g' - z g) (j : ℤ)
      (j' : ℤ)]
  simp only [channelWeight87B2]
  push_cast
  rw [eq_inv_mul_iff_mul_eq₀ hq0]
  ring

/-! ## DFT inversion and channel consequences -/

/-- DFT inversion at a primitive `q`-th root. -/
theorem dft_eq_zero91 {q : ℕ} (hq : 0 < q) {ω : ℂ}
    (hω : IsPrimitiveRoot ω q) (hω0 : ω ≠ 0) (A : ℕ → ℂ)
    (h : ∀ k : ℕ, k < q →
      ∑ s ∈ range q, ω ^ ((s : ℤ) * (k : ℤ)) * A s = 0)
    {s : ℕ} (hs : s < q) : A s = 0 := by
  have hsum : ∑ k ∈ range q, ω ^ (-((s : ℤ) * (k : ℤ)))
        * ∑ t ∈ range q, ω ^ ((t : ℤ) * (k : ℤ)) * A t = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [h k (Finset.mem_range.mp hk), mul_zero]
  simp_rw [Finset.mul_sum] at hsum
  rw [Finset.sum_comm] at hsum
  rw [Finset.sum_eq_single s] at hsum
  · have hterm : ∀ k ∈ range q,
        ω ^ (-((s : ℤ) * (k : ℤ)))
            * (ω ^ ((s : ℤ) * (k : ℤ)) * A s) = A s := by
      intro k _
      rw [← mul_assoc, ← zpow_add₀ hω0]
      simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul] at hsum
    have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    exact (mul_eq_zero.mp hsum).resolve_left hq0
  · intro t ht hts
    rw [Finset.mem_range] at ht
    have hterm : ∀ k ∈ range q,
        ω ^ (-((s : ℤ) * (k : ℤ)))
            * (ω ^ ((t : ℤ) * (k : ℤ)) * A t)
          = A t * ω ^ ((k : ℤ) * ((t : ℤ) - (s : ℤ))) := by
      intro k _
      rw [← mul_assoc, ← zpow_add₀ hω0, mul_comm]
      congr 1
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      Paqbr82B1.orth_sum hω ht hs]
    simp [hts]
  · intro hcon
    exact absurd (Finset.mem_range.mpr hs) hcon

/-- `ζ^T` is a primitive `q`-th root when `ζ` is a
primitive `q * T`-th root. -/
theorem prim_pow_T91 {ζ : ℂ} {q T : ℕ} (hT : 0 < T)
    (hζ : IsPrimitiveRoot ζ (q * T)) :
    IsPrimitiveRoot (ζ ^ T) q := by
  have h := hζ.pow_of_dvd (p := T) hT.ne' ⟨q, mul_comm q T⟩
  rwa [show q * T / T = q from by
    rw [mul_comm]; exact Nat.mul_div_cancel_left q hT] at h

/-- If every entry `(g, 0), (g', k)` of the matched
projection vanishes, every channel entry `Q_s(g, g')`
vanishes (DFT inversion of the entry formula). -/
theorem channel_entry_eq_zero91 {G : Type*} [Fintype G]
    {ζ : ℂ} {q T : ℕ} (hq : 0 < q) (hT : 0 < T)
    (hζ : IsPrimitiveRoot ζ (q * T)) (hζ0 : ζ ≠ 0)
    (z : G → ℤ) (w : ℕ → ℚ) (g g' : G)
    (h0 : ∀ k : Fin q,
      proj87B2 ζ (matchedFreq87B2 z q T) (q * T) w
          (g, ⟨0, hq⟩) (g', k) = 0)
    {s : ℕ} (hs : s < q) :
    proj87B2 (ζ ^ q) z T (channelWeight87B2 q w s) g g' = 0 := by
  have hω : IsPrimitiveRoot (ζ ^ T) q := prim_pow_T91 hT hζ
  have hω0 : ζ ^ T ≠ 0 := pow_ne_zero T hζ0
  have hDFT : ∀ k : ℕ, k < q →
      ∑ s' ∈ range q, (ζ ^ T) ^ ((s' : ℤ) * (k : ℤ))
        * (ζ ^ ((s' : ℤ) * (z g' - z g))
          * proj87B2 (ζ ^ q) z T (channelWeight87B2 q w s')
              g g') = 0 := by
    intro k hk
    have hentry := proj_entry_channel_sum91 hq hζ hζ0 z w g g'
      ⟨0, hq⟩ ⟨k, hk⟩
    rw [h0 ⟨k, hk⟩] at hentry
    have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    have hsum : ∑ s' ∈ range q,
          ζ ^ ((s' : ℤ) * (z g' - z g))
            * (ζ ^ T) ^ ((s' : ℤ) * ((k : ℤ) - 0))
            * proj87B2 (ζ ^ q) z T (channelWeight87B2 q w s')
                g g' = 0 := by
      have h := hentry.symm
      rw [mul_eq_zero] at h
      exact h.resolve_left (inv_ne_zero hq0)
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro s' _
    simp only [sub_zero]
    ring
  have hA := dft_eq_zero91 hq hω hω0 _ hDFT hs
  exact (mul_eq_zero.mp hA).resolve_left
    (zpow_ne_zero _ hζ0)

/-- A proper nonempty subset sum at a primitive `q`-th
root (`q` prime) with unit exponent does not vanish:
coefficient comparison (89B2
`coeff_compare_basis_one89`). -/
theorem subset_sum_ne_zero91 {q : ℕ} (hq : q.Prime)
    {ω : ℂ} (hω : IsPrimitiveRoot ω q)
    (P : Fin q → Prop) [DecidablePred P]
    (hP1 : ∃ j, P j) (hP0 : ∃ j, ¬ P j)
    {y : ℤ} (hy : ¬ (q : ℤ) ∣ y) :
    ∑ j : Fin q, (if P j then ω ^ (y * (j : ℤ)) else 0) ≠ 0 := by
  intro hsum
  set η : ℂ := ω ^ y with hηdef
  have hη : IsPrimitiveRoot η q := by
    have h := Paqbr91F3.prim_zpow_of_not_dvd91 hq (e := 1)
      (le_refl 1) (by simpa using hω) hy
    simpa [hηdef] using h
  set f : ℕ → ℚ[X] := fun e =>
    Polynomial.C (if h : e < q then
      (if P ⟨e, h⟩ then 1 else 0) else 0)
    with hf
  have hA : ∀ e (he : e < q),
      aeval (η ^ q) (f e)
        = (if P ⟨e, he⟩ then (1 : ℂ) else 0) := by
    intro e he
    rw [hf]
    simp only [hη.pow_eq_one, aeval_C, he, ↓reduceDIte]
    split_ifs <;> simp
  have hsum' : ∑ e ∈ range q, aeval (η ^ q) (f e) * η ^ e
      = 0 := by
    have hrange : (∑ e ∈ range q,
          (if h : e < q then
            (if P ⟨e, h⟩ then ω ^ (y * (e : ℤ)) else 0)
            else 0))
        = ∑ j : Fin q, (if P j then ω ^ (y * (j : ℤ)) else 0) := by
      rw [← Fin.sum_univ_eq_sum_range
        (fun e => if h : e < q then
          (if P ⟨e, h⟩ then ω ^ (y * (e : ℤ)) else 0)
          else 0) q]
      apply Finset.sum_congr rfl
      intro j _
      simp [j.isLt]
    rw [← hsum, ← hrange]
    apply Finset.sum_congr rfl
    intro e he
    rw [Finset.mem_range] at he
    rw [hA e he]
    simp only [he, ↓reduceDIte]
    by_cases hPe : P ⟨e, he⟩
    · simp only [hPe, ↓reduceIte, one_mul]
      rw [hηdef, ← zpow_natCast, ← _root_.zpow_mul]
    · simp [hPe]
  obtain ⟨j1, hj1⟩ := hP1
  obtain ⟨j0, hj0⟩ := hP0
  have heq := Paqbr89B2.coeff_compare_basis_one89 hq hη f
    hsum' j1.isLt j0.isLt
  rw [hA j1.val j1.isLt, hA j0.val j0.isLt] at heq
  simp only [Fin.eta, hj1, hj0, ↓reduceIte] at heq
  exact one_ne_zero heq

/-- **Channel totals equal from a cross-part entry inside
one matched group**: if `(g, j₀), (g, j₁)` with `j₀ ≠ j₁`
has vanishing matched entry, all channel totals
`σ_s = total (w_s)` are equal. -/
theorem channel_totals_eq_of_cross91 {G : Type*} [Fintype G]
    {ζ : ℂ} {q T : ℕ} (hq : q.Prime) (hT : 0 < T)
    (hζ : IsPrimitiveRoot ζ (q * T)) (hζ0 : ζ ≠ 0)
    (z : G → ℤ) (w : ℕ → ℚ) (g : G) {j₀ j₁ : Fin q}
    (hj : j₀ ≠ j₁)
    (h0 : proj87B2 ζ (matchedFreq87B2 z q T) (q * T) w
        (g, j₀) (g, j₁) = 0)
    {s s' : ℕ} (hs : s < q) (hs' : s' < q) :
    total87B2 T (channelWeight87B2 q w s)
      = total87B2 T (channelWeight87B2 q w s') := by
  have hω : IsPrimitiveRoot (ζ ^ T) q := prim_pow_T91 hT hζ
  have hdvd : ¬ (q : ℤ) ∣ ((j₁ : ℤ) - (j₀ : ℤ)) := by
    intro hd
    apply hj
    have hmod := Paqbr88B1.mod_eq_of_dvd_sub88 (m := q) hd
    rw [Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₀.isLt]
      at hmod
    exact (Fin.ext hmod).symm
  set η : ℂ := (ζ ^ T) ^ ((j₁ : ℤ) - (j₀ : ℤ)) with hηdef
  have hη : IsPrimitiveRoot η q := by
    have h := Paqbr91F3.prim_zpow_of_not_dvd91 hq (e := 1)
      (le_refl 1) (by simpa using hω) hdvd
    simpa [hηdef] using h
  have hentry := proj_entry_channel_sum91 hq.pos hζ hζ0 z w
    g g j₀ j₁
  rw [h0] at hentry
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hsum0 : ∑ s'' ∈ range q,
        (ζ ^ T) ^ ((s'' : ℤ) * ((j₁ : ℤ) - (j₀ : ℤ)))
          * (total87B2 T (channelWeight87B2 q w s'') : ℂ)
      = 0 := by
    have h := hentry.symm
    rw [mul_eq_zero] at h
    have hsum := h.resolve_left (inv_ne_zero hq0)
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro s'' _
    rw [proj87B2_diag]
    simp
  set f : ℕ → ℚ[X] := fun e =>
    Polynomial.C (total87B2 T (channelWeight87B2 q w e))
    with hf
  have hsum' : ∑ e ∈ range q, aeval (η ^ q) (f e) * η ^ e
      = 0 := by
    rw [← hsum0]
    apply Finset.sum_congr rfl
    intro e _
    have hηe : η ^ e
        = (ζ ^ T) ^ ((e : ℤ) * ((j₁ : ℤ) - (j₀ : ℤ))) := by
      rw [hηdef, ← zpow_natCast, ← _root_.zpow_mul]
      congr 1
      ring
    rw [hf]
    simp only [hη.pow_eq_one, aeval_C, hηe]
    have hcast : algebraMap ℚ ℂ
          (total87B2 T (channelWeight87B2 q w e))
        = (total87B2 T (channelWeight87B2 q w e) : ℂ) := by
      simp
    rw [hcast]
    ring
  have heq := Paqbr89B2.coeff_compare_basis_one89 hq hη f
    hsum' hs hs'
  rw [hf] at heq
  simp only [hη.pow_eq_one, aeval_C] at heq
  exact_mod_cast heq

/-! ## Base cases: connected, empty part, no support -/

/-- Connected support graph: every component weight is
`0` or the total `σ`, and `σ ∈ R_d` from the sublist. -/
theorem rdSupp_of_connected91 {I : Type*} [Fintype I]
    {J : Type*} [Fintype J]
    {p d n : ℕ} (hp : p.Prime) {ζ : ℂ} (hζ0 : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) {z : I → ℤ} {zsub : J → ℤ}
    (w : ℕ → ℚ) (hw : ∀ x, 0 ≤ w x)
    (hsub : RdSupp88 p d ζ zsub n w)
    (hconn : ∀ x y : ℕ, x < n → 0 < w x → y < n → 0 < w y →
      compSupp87B2 ζ z n w x y) :
    RdSupp88 p d ζ z n w := by
  have hσ : Paqbr83C1.InLocal83C1 p d (total87B2 n w) :=
    Paqbr91B1.inLocal_total_of_rdSupp91 hp hζ0 hstar zsub n w
      hsub
  intro x hx
  by_cases hwx : w x = 0
  · rw [Paqbr89B2.compWeight_eq_zero89 ζ z n w hwx]
    exact inLocal_zero91 hp
  · have hwxpos : 0 < w x := lt_of_le_of_ne (hw x) (Ne.symm hwx)
    have hcomp : compWeight88 ζ z n w x = total87B2 n w := by
      rw [compWeight88, total87B2]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro y hy hyclass
      rw [Finset.mem_range] at hy
      by_contra hwy
      have hwypos : 0 < w y := lt_of_le_of_ne (hw y)
        (Ne.symm hwy)
      exact hyclass (mem_compClass88.mpr
        ⟨hy, hconn x y hx hwxpos hy hwypos⟩)
    rw [hcomp]
    exact hσ

/-- Empty part: the sublist mask vanishes, so `R_d` on
the sublist says every singleton weight `w x ∈ R_d`;
full component weights are sums of those. -/
theorem rdSupp_of_empty_part91 {I : Type*} [Fintype I]
    {m p d n : ℕ} (hp : p.Prime) {part : I → Fin m}
    {β0 : Fin m} (hempty : ∀ ξ : I, part ξ ≠ β0)
    {ζ : ℂ} {z : I → ℤ} (w : ℕ → ℚ)
    (hsub : RdSupp88 p d ζ
      (fun ξ : {ξ : I // part ξ = β0} => z ξ.1) n w) :
    RdSupp88 p d ζ z n w := by
  have hmask0 : ∀ δ : ℤ,
      mask87B2 ζ (fun ξ : {ξ : I // part ξ = β0} => z ξ.1) δ
        = 0 := by
    intro δ
    rw [mask87B2]
    apply Finset.sum_eq_zero
    intro ξ _
    exact absurd ξ.2 (hempty ξ.1)
  have hsingle : ∀ x : ℕ, x < n →
      Paqbr83C1.InLocal83C1 p d (w x) := by
    intro x hx
    have hclass : compClass88 ζ
          (fun ξ : {ξ : I // part ξ = β0} => z ξ.1) n w x
        = {x} := by
      ext y
      simp only [mem_compClass88, Finset.mem_singleton]
      constructor
      · rintro ⟨hy, hcomp⟩
        by_contra hyx
        rcases Relation.ReflTransGen.cases_head hcomp with
          h | ⟨c, hadj, -⟩
        · exact hyx h.symm
        · exact hadj.2.2.2.2.2 (hmask0 ((x : ℤ) - (c : ℤ)))
      · intro hyx
        subst hyx
        exact ⟨hx, Relation.ReflTransGen.refl⟩
    have h := hsub x hx
    rw [compWeight88, hclass] at h
    simpa using h
  intro x hx
  rw [compWeight88]
  apply Paqbr83C1.inLocal_sum83C1 hp
  intro y hy
  exact hsingle y (mem_compClass88.mp hy).1

/-- No support point in range: all component weights
vanish. -/
theorem rdSupp_of_no_supp91 {I : Type*} [Fintype I]
    {p d n : ℕ} (hp : p.Prime) {ζ : ℂ} {z : I → ℤ}
    (w : ℕ → ℚ) (hw : ∀ x, x < n → w x = 0) :
    RdSupp88 p d ζ z n w := by
  intro x hx
  rw [compWeight88]
  have hsum : (∑ y ∈ compClass88 ζ z n w x, w y) = 0 := by
    apply Finset.sum_eq_zero
    intro y hy
    exact hw y (mem_compClass88.mp hy).1
  rw [hsum]
  exact inLocal_zero91 hp

/-! ## Channel-zero fixed row from a part-restricted row -/

/-- The channel-`0` DFT component of a part-restricted
fixed row `u_β` is fixed by the channel-`0` projection
`Q_0`: `v_g = ∑_{j ∈ β0(g)} ζ^{y(z_g + jT)}`. -/
theorem fixed_channel_zero91 {G : Type*} [Fintype G]
    [DecidableEq G] {m q T : ℕ} (part : G × Fin q → Fin m)
    {β0 : Fin m} {ζ : ℂ} (hq : 0 < q) (hT : 0 < T)
    (hζ : IsPrimitiveRoot ζ (q * T)) (hζ0 : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : G → ℤ) (w : ℕ → ℚ)
    (hw : ∀ x, 0 ≤ w x)
    (hP : IsProj87
      (proj87B2 ζ (matchedFreq87B2 z q T) (q * T) w))
    (hbd : BlockDiag87 part
      (proj87B2 ζ (matchedFreq87B2 z q T) (q * T) w))
    {y : ℕ} (hy : y < q * T) (hwy : w y ≠ 0) :
    Matrix.vecMul
        (fun g => ∑ j : Fin q,
          if part (g, j) = β0
            then ζ ^ ((y : ℤ) * (z g + (j : ℤ) * (T : ℤ)))
            else 0)
        (proj87B2 (ζ ^ q) z T (channelWeight87B2 q w 0))
      = fun g => ∑ j : Fin q,
          if part (g, j) = β0
            then ζ ^ ((y : ℤ) * (z g + (j : ℤ) * (T : ℤ)))
            else 0 := by
  classical
  set P : Matrix (G × Fin q) (G × Fin q) ℂ :=
    proj87B2 ζ (matchedFreq87B2 z q T) (q * T) w with hPdef
  set u : G × Fin q → ℂ := fun ξ =>
    if part ξ = β0
      then row87B2 ζ (matchedFreq87B2 z q T) (y : ℤ) ξ
      else 0 with hudef
  have huP : Matrix.vecMul u P = u :=
    fixed_restrict_part91 part β0 hbd
      (fixed_row91 hζ0 hstar _ (q * T) w hw hP hy hwy)
  set U : Matrix (G × Fin q) (Fin q × G) ℂ :=
    Paqbr89B3.dftU89 ζ q T with hUdef
  set B : Matrix (Fin q × G) (Fin q × G) ℂ :=
    Paqbr89B3.chanBlock89 ζ z q T w with hBdef
  have hUU : U * Uᴴ
      = (q : ℂ) • (1 : Matrix (G × Fin q) (G × Fin q) ℂ) :=
    Paqbr89B3.dftU89_mul_conjTranspose hq hT hζ hζ0 hstar
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hUB : U * B = P * U := by
    rw [hBdef, Paqbr89B3.chanBlock89, ← hUdef, ← hPdef,
      Matrix.mul_smul,
      show U * (Uᴴ * P * U) = (U * Uᴴ) * (P * U) by
        simp [Matrix.mul_assoc],
      hUU, Matrix.smul_mul, Matrix.one_mul, smul_smul,
      inv_mul_cancel₀ hq0, one_smul]
  have hfixB : Matrix.vecMul (Matrix.vecMul u U) B
      = Matrix.vecMul u U := by
    rw [Matrix.vecMul_vecMul, hUB, ← Matrix.vecMul_vecMul,
      huP]
  -- channel-zero component of `uU` is `v`
  have hv : ∀ g : G, Matrix.vecMul u U (⟨0, hq⟩, g)
      = ∑ j : Fin q,
          if part (g, j) = β0
            then ζ ^ ((y : ℤ) * (z g + (j : ℤ) * (T : ℤ)))
            else 0 := by
    intro g
    show (∑ ξ : G × Fin q, u ξ * U ξ (⟨0, hq⟩, g)) = _
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single g]
    · apply Finset.sum_congr rfl
      intro j _
      rw [hUdef, Paqbr89B3.dftU89_apply]
      simp only [↓reduceIte]
      rw [hudef]
      simp only []
      by_cases hpart : part (g, j) = β0
      · simp only [hpart, ↓reduceIte, row87B2,
          matchedFreq87B2]
        simp
      · simp [hpart]
    · intro g' _ hg'
      apply Finset.sum_eq_zero
      intro j _
      rw [hUdef, Paqbr89B3.dftU89_apply]
      simp [hg']
    · simp
  funext g'
  have hcomp := congrFun hfixB (⟨0, hq⟩, g')
  rw [hv g'] at hcomp
  rw [← hcomp]
  show (∑ g : G, (∑ j : Fin q,
          if part (g, j) = β0
            then ζ ^ ((y : ℤ) * (z g + (j : ℤ) * (T : ℤ)))
            else 0)
        * proj87B2 (ζ ^ q) z T (channelWeight87B2 q w 0)
            g g')
      = ∑ x : Fin q × G,
          Matrix.vecMul u U x * B x (⟨0, hq⟩, g')
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (⟨0, hq⟩ : Fin q)]
  · apply Finset.sum_congr rfl
    intro g _
    rw [hv g, hBdef,
      Paqbr89B3.chanBlock89_entry hq hT hζ hζ0 hstar z w
        ⟨0, hq⟩ ⟨0, hq⟩ g g']
    simp
  · intro k _ hk
    apply Finset.sum_eq_zero
    intro g _
    rw [hBdef,
      Paqbr89B3.chanBlock89_entry hq hT hζ hζ0 hstar z w
        k ⟨0, hq⟩ g g']
    simp [hk]
  · simp

/-! ## Case B: saturation from a partially met group -/

/-- **Saturation in Case B**: in the matched presentation
at `T = q^(e-1)`, if a matched group meets `β0`
partially, all channel totals equal the total `σ > 0`,
and some support point `y` is prime to `q`, then some
base frequency is saturated: `c_a σ = 1`.  Lemma 2.5
(91F1) applied to the channel-zero fixed row. -/
theorem saturation_of_partial91 {G : Type*} [Fintype G]
    [DecidableEq G] {m q e : ℕ} (hq : q.Prime) (he : 1 ≤ e)
    (part : G × Fin q → Fin m) {β0 : Fin m} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (q ^ e)) (z : G → ℤ)
    (hz : ∀ g, 0 ≤ z g ∧ z g < (q ^ (e - 1) : ℕ))
    (w : ℕ → ℚ) (hw : ∀ x, 0 ≤ w x)
    (hP : IsProj87 (proj87B2 ζ
      (matchedFreq87B2 z q (q ^ (e - 1)))
      (q * q ^ (e - 1)) w))
    (hbd : BlockDiag87 part (proj87B2 ζ
      (matchedFreq87B2 z q (q ^ (e - 1)))
      (q * q ^ (e - 1)) w))
    {g0 : G} {j0 j1 : Fin q}
    (hj0 : part (g0, j0) = β0) (hj1 : part (g0, j1) ≠ β0)
    {y : ℕ} (hy : y < q * q ^ (e - 1)) (hwy : 0 < w y)
    (hyunit : ¬ (q : ℤ) ∣ (y : ℤ))
    (htot : ∀ s : ℕ, s < q →
      total87B2 (q ^ (e - 1)) (channelWeight87B2 q w s)
        = total87B2 (q * q ^ (e - 1)) w)
    (hσpos : 0 < total87B2 (q * q ^ (e - 1)) w) :
    ∃ a : ℕ, a < q ^ (e - 1)
      ∧ (cnt87B2 z (q ^ (e - 1)) a : ℚ)
          * total87B2 (q * q ^ (e - 1)) w = 1 := by
  classical
  set T : ℕ := q ^ (e - 1) with hTdef
  have hTpos : 0 < T := pow_pos hq.pos _
  have hqT : q * T = q ^ e := by
    rw [hTdef, ← pow_succ']
    congr 1
    omega
  have hζqT : IsPrimitiveRoot ζ (q * T) := by
    rwa [hqT]
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (pow_pos hq.pos e).ne'
  have hstar : star ζ = ζ⁻¹ :=
    Paqbr91B1.star_eq_inv_of_prim91 (pow_pos hq.pos e) hζ
  set ω : ℂ := ζ ^ T with hωdef
  have hω : IsPrimitiveRoot ω q := prim_pow_T91 hTpos hζqT
  have hω0 : ω ≠ 0 := pow_ne_zero T hζ0
  -- Lemma 2.5 coefficient polynomials
  set f : G → ℚ[X] := fun g => ∑ j : Fin q,
    if part (g, j) = β0
      then X ^ (((y : ℤ) % q).toNat * j.val) else 0 with hfdef
  have haeval : ∀ g : G, aeval ω (f g)
      = ∑ j : Fin q,
          if part (g, j) = β0 then ω ^ ((y : ℤ) * (j : ℤ))
          else 0 := by
    intro g
    rw [hfdef]
    simp only []
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hpart : part (g, j) = β0
    · simp only [hpart, ↓reduceIte, map_pow, aeval_X]
      have hωq : ω ^ (q : ℤ) = 1 := by
        rw [zpow_natCast]
        exact hω.pow_eq_one
      have hexp : (y : ℤ) * (j : ℤ)
          = (((y : ℤ) % q).toNat : ℤ) * (j : ℤ)
            + (q : ℤ) * (((y : ℤ) / q) * (j : ℤ)) := by
        rw [Int.toNat_of_nonneg
          (Int.emod_nonneg _ (by exact_mod_cast hq.ne_zero))]
        have h := Int.ediv_mul_add_emod (y : ℤ) (q : ℤ)
        linear_combination -(j : ℤ) * h
      have hone : ω ^ ((q : ℤ) * (((y : ℤ) / q) * (j : ℤ)))
          = 1 := by
        rw [_root_.zpow_mul, hωq, _root_.one_zpow]
      rw [hexp, zpow_add₀ hω0, hone, mul_one,
        ← zpow_natCast]
      congr 1
    · simp [hpart]
  -- `b_g` depends only on the base frequency
  have hres : ∀ g : G,
      (z g % ((q ^ (e - 1) : ℕ) : ℤ)).toNat = (z g).toNat := by
    intro g
    rw [← hTdef, Int.emod_eq_of_lt (hz g).1 (hz g).2]
  have hbdep : ∀ g g' : G,
      (z g % ((q ^ (e - 1) : ℕ) : ℤ)).toNat
        = (z g' % ((q ^ (e - 1) : ℕ) : ℤ)).toNat →
      aeval ω (f g) = aeval ω (f g') := by
    intro g g' hres_eq
    rw [hres g, hres g'] at hres_eq
    have hz_eq : z g = z g' := by
      have h1 := congrArg (fun n : ℕ => (n : ℤ)) hres_eq
      rwa [Int.toNat_of_nonneg (hz g).1,
        Int.toNat_of_nonneg (hz g').1] at h1
    have hpattern : ∀ j : Fin q, part (g, j) = part (g', j) := by
      intro j
      by_contra hne
      have hentry0 : proj87B2 ζ (matchedFreq87B2 z q T)
            (q * T) w (g, j) (g', j) = 0 :=
        hbd (g, j) (g', j) hne
      have hentry := proj_entry_channel_sum91 hq.pos hζqT
        hζ0 z w g g' j j
      rw [hentry0] at hentry
      have hsum : ∑ s ∈ range q,
            ζ ^ ((s : ℤ) * (z g' - z g))
              * (ζ ^ T) ^ ((s : ℤ) * ((j : ℤ) - (j : ℤ)))
              * proj87B2 (ζ ^ q) z T
                  (channelWeight87B2 q w s) g g'
          = (q : ℂ) * (total87B2 (q * T) w : ℂ) := by
        rw [Finset.sum_congr rfl (g := fun _ =>
          (total87B2 (q * T) w : ℂ))]
        · rw [Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
        · intro s hs
          rw [Finset.mem_range] at hs
          rw [hz_eq, sub_self, sub_self]
          simp [proj87B2_apply_of_freq_eq (ζ ^ q) z T
            (channelWeight87B2 q w s) hz_eq, htot s hs]
      rw [hsum] at hentry
      have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne_zero
      have hσ0 : (total87B2 (q * T) w : ℂ) ≠ 0 := by
        exact_mod_cast hσpos.ne'
      have h := hentry.symm
      rw [mul_eq_zero] at h
      have h2 := h.resolve_left (inv_ne_zero hq0)
      rw [mul_eq_zero] at h2
      exact h2.elim hq0 hσ0
    rw [hfdef]
    simp only []
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [hpattern j]
  -- fixed row in Lemma 2.5 shape
  have hfix : Matrix.vecMul
        (fun g => (1 : ℂ)
          * ζ ^ ((y : ℤ)
              * ((z g % ((q ^ (e - 1) : ℕ) : ℤ)).toNat : ℤ))
          * aeval ω (f g))
        (proj87B2 (ζ ^ q) z (q ^ (e - 1))
          (channelWeight87B2 q w 0))
      = fun g => (1 : ℂ)
          * ζ ^ ((y : ℤ)
              * ((z g % ((q ^ (e - 1) : ℕ) : ℤ)).toNat : ℤ))
          * aeval ω (f g) := by
    have hrow_eq : (fun g => (1 : ℂ)
          * ζ ^ ((y : ℤ)
              * ((z g % ((q ^ (e - 1) : ℕ) : ℤ)).toNat : ℤ))
          * aeval ω (f g))
        = fun g => ∑ j : Fin q,
            if part (g, j) = β0
              then ζ ^ ((y : ℤ)
                * (z g + (j : ℤ) * (T : ℤ)))
              else 0 := by
      funext g
      rw [haeval g, hres g,
        Int.toNat_of_nonneg (hz g).1, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hpart : part (g, j) = β0
      · simp only [hpart, ↓reduceIte, one_mul]
        rw [hωdef, ← zpow_natCast, ← _root_.zpow_mul,
          ← zpow_add₀ hζ0]
        congr 1
        ring
      · simp [hpart]
    rw [hrow_eq]
    exact fixed_channel_zero91 part hq.pos hTpos hζqT hζ0
      hstar z w hw hP hbd hy hwy.ne'
  have hprim_q : IsPrimitiveRoot (ζ ^ q) (q ^ (e - 1)) := by
    have h := Paqbr88B1.isPrimitiveRoot_pow_q88 hq hζ
      (r := 1) he
    simpa using h
  have hprim_η0 : IsPrimitiveRoot ζ (q ^ (1 + (e - 1))) := by
    have h1 : 1 + (e - 1) = e := by omega
    rwa [h1]
  have hQ0 : proj87B2 (ζ ^ q) z (q ^ (e - 1))
        (channelWeight87B2 q w 0)
      * proj87B2 (ζ ^ q) z (q ^ (e - 1))
          (channelWeight87B2 q w 0)
      = proj87B2 (ζ ^ q) z (q ^ (e - 1))
          (channelWeight87B2 q w 0) :=
    (Paqbr89B3.channel_isProj89 hq.pos hTpos hζqT hζ0 hstar
      z w hP.1 hP.2 ⟨0, hq.pos⟩).2
  have hsat := Paqbr91F1.lemma25_fixed_row91F1 hq
    (e := 1) (k := e - 1) (le_refl 1) hyunit z
    (channelWeight87B2 q w 0)
    (fun t => mul_nonneg (by exact_mod_cast hq.pos.le)
      (hw _))
    hprim_q hprim_η0 (by simpa using hω)
    (by rw [hωdef, hTdef]) hQ0 f 1 one_ne_zero hbdep hfix
    g0
  have hne : aeval ω (f g0) ≠ 0 := by
    rw [haeval g0]
    exact subset_sum_ne_zero91 hq hω
      (fun j => part (g0, j) = β0) ⟨j0, hj0⟩ ⟨j1, hj1⟩
      hyunit
  refine ⟨(z g0 % ((q ^ (e - 1) : ℕ) : ℤ)).toNat, ?_,
    ?_⟩
  · rw [hres g0]
    have hlt : (z g0).toNat < T := by
      rw [Int.toNat_lt (hz g0).1]
      exact (hz g0).2
    exact hlt
  · have h := hsat hne
    rwa [htot 0 hq.pos] at h

/-! ## Matched case (least coset `r = 0`, disconnected) -/


/-- **Case A of the matched case**: `β0` is a union of
matched groups.  Channels inherit the binary partition
"`β0`-group or not", the channel sublist inherits `R_d`,
and the induction hypothesis at `e - 1` applies. -/
theorem matched_caseA91.{u} {p q d m e : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (he : 1 ≤ e)
    (ih : ∀ {G' : Type u} [Fintype G'] [DecidableEq G']
      (part' : G' → Fin m) (z' : G' → ℤ) (w' : ℕ → ℚ)
      (β0' : Fin m) (ζ' : ℂ),
      IsPrimitiveRoot ζ' (q ^ (e - 1)) →
      (∀ x, 0 ≤ w' x) →
      IsProj87 (proj87B2 ζ' z' (q ^ (e - 1)) w') →
      BlockDiag87 part' (proj87B2 ζ' z' (q ^ (e - 1)) w') →
      RdSupp88 p d ζ'
        (fun ξ : {ξ : G' // part' ξ = β0'} => z' ξ.1)
        (q ^ (e - 1)) w' →
      RdSupp88 p d ζ' z' (q ^ (e - 1)) w')
    {G : Type u} [Fintype G] [DecidableEq G]
    (part : G × Fin q → Fin m) (z : G → ℤ)
    (_hz : ∀ g, 0 ≤ z g ∧ z g < (q ^ (e - 1) : ℕ))
    (w : ℕ → ℚ) (β0 : Fin m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (q ^ e))
    (hw : ∀ x, 0 ≤ w x)
    (hP : IsProj87 (proj87B2 ζ
      (matchedFreq87B2 z q (q ^ (e - 1)))
      (q * q ^ (e - 1)) w))
    (hbd : BlockDiag87 part (proj87B2 ζ
      (matchedFreq87B2 z q (q ^ (e - 1)))
      (q * q ^ (e - 1)) w))
    (hsub : RdSupp88 p d ζ
      (fun ξ : {ξ : G × Fin q // part ξ = β0} =>
        matchedFreq87B2 z q (q ^ (e - 1)) ξ.1)
      (q * q ^ (e - 1)) w)
    (hA : ∀ g : G, (∃ j : Fin q, part (g, j) = β0) →
      ∀ j : Fin q, part (g, j) = β0)
    (γ : Fin m)
    (hγ : (∀ g : G, ∀ j : Fin q, part (g, j) = β0)
      ∨ γ ≠ β0) :
    RdSupp88 p d ζ (matchedFreq87B2 z q (q ^ (e - 1)))
      (q * q ^ (e - 1)) w := by
  classical
  set T : ℕ := q ^ (e - 1) with hTdef
  have hTpos : 0 < T := pow_pos hq.pos _
  have hqT : q * T = q ^ e := by
    rw [hTdef, ← pow_succ']
    congr 1
    omega
  have hζqT : IsPrimitiveRoot ζ (q * T) := by rwa [hqT]
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (pow_pos hq.pos e).ne'
  have hstar : star ζ = ζ⁻¹ :=
    Paqbr91B1.star_eq_inv_of_prim91 (pow_pos hq.pos e) hζ
  have hpdvd : ¬ p ∣ q := by
    intro h
    rcases hq.eq_one_or_self_of_dvd p h with h1 | h1
    · exact hp.ne_one h1
    · exact hpq h1
  have hprim_q : IsPrimitiveRoot (ζ ^ q) (q ^ (e - 1)) := by
    have h := Paqbr88B1.isPrimitiveRoot_pow_q88 hq hζ
      (r := 1) he
    simpa using h
  -- binary partition of the base list
  set part' : G → Fin m := fun g =>
    if ∀ j : Fin q, part (g, j) = β0 then β0 else γ with hpart'def
  have hpart'β : ∀ g : G, part' g = β0
      ↔ ∀ j : Fin q, part (g, j) = β0 := by
    intro g
    constructor
    · intro h
      by_contra hnot
      rw [hpart'def] at h
      simp only [hnot, ↓reduceIte] at h
      rcases hγ with hall | hγne
      · exact hnot (hall g)
      · exact hγne h
    · intro hall
      rw [hpart'def]
      simp only []
      split_ifs
      rfl
  have hpart_eq : ∀ (g : G) (j : Fin q),
      part (g, j) = β0 ↔ part' g = β0 := by
    intro g j
    constructor
    · intro h
      exact (hpart'β g).mpr (hA g ⟨j, h⟩)
    · intro h
      exact (hpart'β g).mp h j
  have hQproj : ∀ s : ℕ, s < q →
      IsProj87 (proj87B2 (ζ ^ q) z T
        (channelWeight87B2 q w s)) :=
    fun s hs => Paqbr89B3.channel_isProj89 hq.pos hTpos
      hζqT hζ0 hstar z w hP.1 hP.2 ⟨s, hs⟩
  -- channel block diagonality
  have hQzero : ∀ (g g' : G), part' g = β0 → part' g' ≠ β0 →
      ∀ s : ℕ, s < q →
      proj87B2 (ζ ^ q) z T (channelWeight87B2 q w s) g g'
        = 0 := by
    intro g g' hg hg' s hs
    apply channel_entry_eq_zero91 hq.pos hTpos hζqT hζ0 z w
      g g' _ hs
    intro k
    apply hbd
    rw [(hpart_eq g ⟨0, hq.pos⟩).mpr hg]
    exact fun h => hg' ((hpart_eq g' k).mp h.symm)
  have hQbd : ∀ s : ℕ, s < q →
      BlockDiag87 part' (proj87B2 (ζ ^ q) z T
        (channelWeight87B2 q w s)) := by
    intro s hs g g' hne
    by_cases hg : part' g = β0
    · exact hQzero g g' hg (fun h => hne (hg.trans h.symm))
        s hs
    · have hg' : part' g' = β0 := by
        by_contra hg'
        apply hne
        have hval : ∀ g'' : G, part' g'' ≠ β0 →
            part' g'' = γ := by
          intro g'' hg''
          rw [hpart'def]
          simp only []
          split_ifs with hall
          · exact absurd ((hpart'β g'').mpr hall) hg''
          · rfl
        exact (hval g hg).trans (hval g' hg').symm
      have hzero := hQzero g' g hg' hg s hs
      have hherm := congrFun (congrFun (hQproj s hs).1 g') g
      simp only [Matrix.conjTranspose_apply] at hherm
      rw [hzero] at hherm
      have h2 := congrArg star hherm
      simpa using h2
  -- channel sublist `R_d`
  have hmask_sub : ∀ δ : ℤ,
      mask87B2 ζ
          (matchedFreq87B2
            (fun g : {g : G // part' g = β0} => z g.1) q T) δ
        = mask87B2 ζ
            (fun ξ : {ξ : G × Fin q // part ξ = β0} =>
              matchedFreq87B2 z q T ξ.1) δ := by
    intro δ
    set e' : ({g : G // part' g = β0} × Fin q)
        ≃ {ξ : G × Fin q // part ξ = β0} :=
      { toFun := fun p => ⟨(p.1.1, p.2),
          (hpart_eq p.1.1 p.2).mpr p.1.2⟩
        invFun := fun ξ => (⟨ξ.1.1,
          (hpart_eq ξ.1.1 ξ.1.2).mp ξ.2⟩, ξ.1.2)
        left_inv := fun p => by
          obtain ⟨⟨g, hg⟩, j⟩ := p
          rfl
        right_inv := fun ξ => by
          obtain ⟨⟨g, j⟩, hξ⟩ := ξ
          rfl } with he'def
    rw [mask87B2, mask87B2,
      ← Equiv.sum_comp e'
        (fun ξ => ζ ^ (δ *
          matchedFreq87B2 z q T ξ.1))]
    apply Finset.sum_congr rfl
    rintro ⟨⟨g, hg⟩, j⟩ _
    rfl
  have hsub_chan : ∀ s : ℕ, s < q →
      RdSupp88 p d (ζ ^ q)
        (fun g : {g : G // part' g = β0} => z g.1) T
        (channelWeight87B2 q w s) := by
    intro s hs t ht
    have hcomp := Paqbr88B2.compWeight_channel88 hq.pos
      hTpos hζqT hζ0
      (fun g : {g : G // part' g = β0} => z g.1) w hs ht
    rw [hcomp,
      compWeight_eq_of_mask_eq91 ζ (q * T) w hmask_sub
        (s + q * t)]
    have hlt : s + q * t < q * T := by
      have h1 : s + q * t < q * (t + 1) := by
        rw [Nat.mul_succ]
        omega
      have h2 : q * (t + 1) ≤ q * T :=
        Nat.mul_le_mul_left q ht
      omega
    have h := hsub (s + q * t) hlt
    have hmul := Paqbr83C1.inLocal_mul_int83C1
      (q := (q : ℤ)) h
    have hcast : ((q : ℤ) : ℚ) = (q : ℚ) := by push_cast; ring
    rwa [hcast] at hmul
  apply Paqbr89B3.rdSupp_of_channels89 hp hpdvd hq.pos
    hTpos hζqT hζ0 z w
  intro s hs
  exact ih part' z (channelWeight87B2 q w s) β0 (ζ ^ q)
    hprim_q
    (fun t => mul_nonneg (by exact_mod_cast hq.pos.le)
      (hw _))
    (hQproj s hs) (hQbd s hs) (hsub_chan s hs)

/-- **Matched case of Lemma 3.1**: in the matched
presentation at `T = q^(e-1)`, given the induction
hypothesis at exponent `e - 1` (for partitions into
`Fin m`), a unit support point, and `R_d` on the
`β0`-sublist, `R_d` holds on the full matched list.
Case A (`β0` a union of matched groups) by channel
induction; Case B (partial group) by saturation
(`saturation_of_partial91`) and Lemma 2.4. -/
theorem matched_case91.{u} {p q d m e : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (he : 1 ≤ e)
    (ih : ∀ {G' : Type u} [Fintype G'] [DecidableEq G']
      (part' : G' → Fin m) (z' : G' → ℤ) (w' : ℕ → ℚ)
      (β0' : Fin m) (ζ' : ℂ),
      IsPrimitiveRoot ζ' (q ^ (e - 1)) →
      (∀ x, 0 ≤ w' x) →
      IsProj87 (proj87B2 ζ' z' (q ^ (e - 1)) w') →
      BlockDiag87 part' (proj87B2 ζ' z' (q ^ (e - 1)) w') →
      RdSupp88 p d ζ'
        (fun ξ : {ξ : G' // part' ξ = β0'} => z' ξ.1)
        (q ^ (e - 1)) w' →
      RdSupp88 p d ζ' z' (q ^ (e - 1)) w')
    {G : Type u} [Fintype G] [DecidableEq G]
    (part : G × Fin q → Fin m) (z : G → ℤ)
    (hz : ∀ g, 0 ≤ z g ∧ z g < (q ^ (e - 1) : ℕ))
    (w : ℕ → ℚ) (β0 : Fin m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (q ^ e))
    (hw : ∀ x, 0 ≤ w x)
    (hP : IsProj87 (proj87B2 ζ
      (matchedFreq87B2 z q (q ^ (e - 1)))
      (q * q ^ (e - 1)) w))
    (hbd : BlockDiag87 part (proj87B2 ζ
      (matchedFreq87B2 z q (q ^ (e - 1)))
      (q * q ^ (e - 1)) w))
    (hsub : RdSupp88 p d ζ
      (fun ξ : {ξ : G × Fin q // part ξ = β0} =>
        matchedFreq87B2 z q (q ^ (e - 1)) ξ.1)
      (q * q ^ (e - 1)) w)
    (hunit : ∃ y : ℕ, y < q * q ^ (e - 1) ∧ 0 < w y
      ∧ ¬ (q : ℤ) ∣ (y : ℤ)) :
    RdSupp88 p d ζ (matchedFreq87B2 z q (q ^ (e - 1)))
      (q * q ^ (e - 1)) w := by
  classical
  set T : ℕ := q ^ (e - 1) with hTdef
  have hTpos : 0 < T := pow_pos hq.pos _
  have hqT : q * T = q ^ e := by
    rw [hTdef, ← pow_succ']
    congr 1
    omega
  have hζqT : IsPrimitiveRoot ζ (q * T) := by rwa [hqT]
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (pow_pos hq.pos e).ne'
  have hstar : star ζ = ζ⁻¹ :=
    Paqbr91B1.star_eq_inv_of_prim91 (pow_pos hq.pos e) hζ
  have hpdvd : ¬ p ∣ q := by
    intro h
    rcases hq.eq_one_or_self_of_dvd p h with h1 | h1
    · exact hp.ne_one h1
    · exact hpq h1
  have hσ : Paqbr83C1.InLocal83C1 p d
      (total87B2 (q * T) w) :=
    Paqbr91B1.inLocal_total_of_rdSupp91 hp hζ0 hstar _ _ w
      hsub
  have hprim_q : IsPrimitiveRoot (ζ ^ q) (q ^ (e - 1)) := by
    have h := Paqbr88B1.isPrimitiveRoot_pow_q88 hq hζ
      (r := 1) he
    simpa using h
  have hstar_q : star (ζ ^ q) = (ζ ^ q)⁻¹ := by
    rw [star_pow, hstar, inv_pow]
  have hw_chan : ∀ s : ℕ, ∀ t : ℕ,
      0 ≤ channelWeight87B2 q w s t :=
    fun s t => mul_nonneg (by exact_mod_cast hq.pos.le)
      (hw _)
  have hQproj : ∀ s : ℕ, s < q →
      IsProj87 (proj87B2 (ζ ^ q) z T
        (channelWeight87B2 q w s)) :=
    fun s hs => Paqbr89B3.channel_isProj89 hq.pos hTpos
      hζqT hζ0 hstar z w hP.1 hP.2 ⟨s, hs⟩
  by_cases hA : ∀ g : G, (∃ j : Fin q, part (g, j) = β0) →
      ∀ j : Fin q, part (g, j) = β0
  · -- Case A: `β0` is a union of matched groups
    obtain ⟨γ, hγ⟩ : ∃ γ : Fin m, γ = β0 ∨ γ ≠ β0 :=
      ⟨β0, Or.inl rfl⟩
    -- choose `γ ≠ β0` if one exists
    by_cases hexγ : ∃ γ : Fin m, γ ≠ β0
    · obtain ⟨γ, hγ⟩ := hexγ
      exact matched_caseA91 hp hq hpq he ih part z hz w β0
        hζ hw hP hbd hsub hA γ (Or.inr hγ)
    · push Not at hexγ
      exact matched_caseA91 hp hq hpq he ih part z hz w β0
        hζ hw hP hbd hsub hA β0 (Or.inl (fun g j =>
          hexγ (part (g, j))))
  · -- Case B: some group meets `β0` partially
    push Not at hA
    obtain ⟨g0, ⟨j0, hj0⟩, hnotall⟩ := hA
    obtain ⟨j1, hj1⟩ := hnotall
    obtain ⟨y, hy, hwy, hyunit⟩ := hunit
    have hσpos : 0 < total87B2 (q * T) w := by
      rw [total87B2]
      exact lt_of_lt_of_le hwy
        (Finset.single_le_sum (fun x _ => hw x)
          (Finset.mem_range.mpr hy))
    have htot_eq : ∀ s : ℕ, s < q →
        total87B2 T (channelWeight87B2 q w s)
          = total87B2 T (channelWeight87B2 q w 0) :=
      fun s hs => channel_totals_eq_of_cross91 hq hTpos
        hζqT hζ0 z w g0 (j₀ := j0) (j₁ := j1)
        (fun h => hj1 (h ▸ hj0))
        (hbd (g0, j0) (g0, j1)
          (fun h => hj1 (h.symm.trans hj0))) hs hq.pos
    have htot0 : total87B2 T (channelWeight87B2 q w 0)
        = total87B2 (q * T) w := by
      have hsum := channel_total_sum87B2 q T w
      rw [Finset.sum_congr rfl (g := fun _ =>
        total87B2 T (channelWeight87B2 q w 0))
        (fun s hs => htot_eq s (Finset.mem_range.mp hs)),
        Finset.sum_const, Finset.card_range,
        nsmul_eq_mul] at hsum
      have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
      exact mul_left_cancel₀ hq0 hsum
    have htot : ∀ s : ℕ, s < q →
        total87B2 T (channelWeight87B2 q w s)
          = total87B2 (q * T) w :=
      fun s hs => (htot_eq s hs).trans htot0
    obtain ⟨a, ha, hsat⟩ := saturation_of_partial91 hq he
      part hζ z hz w hw hP hbd hj0 hj1 hy hwy hyunit
      htot hσpos
    apply Paqbr89B3.rdSupp_of_channels89 hp hpdvd hq.pos
      hTpos hζqT hζ0 z w
    intro s hs
    exact Paqbr89B2.lemma24_RdSupp89 hp hq hpdvd (ζ ^ q) z
      (channelWeight87B2 q w s) hprim_q (pow_ne_zero q hζ0)
      hstar_q (hw_chan s) (hQproj s hs).2
      ⟨a, ha, by rwa [htot s hs]⟩
      (by rwa [htot s hs])

/-! ## Lemma 3.1 expansion (`h31`) by strong induction -/

/-- **Lemma 3.1 expansion, general partition**: if the
weight projection is block diagonal for `part` and `R_d`
holds on one part's sublist, it holds on the full list.
Strong induction on `e`; least coset `r ≥ 1` by ambient
reduction, `r = 0` disconnected by the matched case,
connected / empty / no-support directly. -/
theorem h31_aux91.{u} {p q d : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) :
    ∀ e : ℕ, ∀ {I : Type u} [Fintype I] [DecidableEq I]
      {m : ℕ} (part : I → Fin m) (z : I → ℤ) (w : ℕ → ℚ)
      (β0 : Fin m) (ζ : ℂ),
      IsPrimitiveRoot ζ (q ^ e) →
      (∀ x, 0 ≤ w x) →
      IsProj87 (proj87B2 ζ z (q ^ e) w) →
      BlockDiag87 part (proj87B2 ζ z (q ^ e) w) →
      RdSupp88 p d ζ
        (fun ξ : {ξ : I // part ξ = β0} => z ξ.1)
        (q ^ e) w →
      RdSupp88 p d ζ z (q ^ e) w := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    intro I _ _ m part z w β0 ζ hζ hw hP hbd hsub
    classical
    have hζ0 : ζ ≠ 0 := hζ.ne_zero (pow_pos hq.pos e).ne'
    have hstar : star ζ = ζ⁻¹ :=
      Paqbr91B1.star_eq_inv_of_prim91 (pow_pos hq.pos e) hζ
    by_cases hempty : ∀ ξ : I, part ξ ≠ β0
    · exact rdSupp_of_empty_part91 hp hempty w hsub
    by_cases hnosupp : ∀ x : ℕ, x < q ^ e → w x = 0
    · exact rdSupp_of_no_supp91 hp w hnosupp
    push Not at hnosupp
    obtain ⟨x0, hx0, hwx0ne⟩ := hnosupp
    have hwx0 : 0 < w x0 :=
      lt_of_le_of_ne (hw x0) (Ne.symm hwx0ne)
    by_cases hconn : ∀ x y : ℕ, x < q ^ e → 0 < w x →
        y < q ^ e → 0 < w y → compSupp87B2 ζ z (q ^ e) w x y
    · exact rdSupp_of_connected91 hp hζ0 hstar w hw hsub
        hconn
    push Not at hconn
    obtain ⟨x, y, hx, hwx, hy, hwy, hxy⟩ := hconn
    obtain ⟨r, hr, hcoset, hncoset, _hmask, _hmask1, hcnt⟩ :=
      Paqbr88B1.lemma22_88 hq hζ hζ0 hstar z w hx0 hwx0
        ⟨x, y, hx, hwx, hy, hwy, hxy⟩
    by_cases hr0 : r = 0
    · -- least coset `r = 0`: matched presentation
      subst hr0
      have he : 1 ≤ e := hr
      set T : ℕ := q ^ (e - 1) with hTdef
      have hTpos : 0 < T := pow_pos hq.pos _
      have hqT : q * T = q ^ e := by
        rw [hTdef, ← pow_succ']
        congr 1
        omega
      have hcnt' : ∀ s : ℕ, s < T → ∀ j : ℕ, j < q →
          cnt87B2 z (q * T) (s + j * T)
            = cnt87B2 z (q * T) s := by
        intro s hs j hj
        have h := hcnt s hs j hj
        simp only [Nat.sub_zero] at h
        rwa [← hqT, ← hTdef] at h
      set e' := Paqbr89B1.matchedEquiv89 hq.pos hTpos hcnt'
        with he'def
      set partm : Paqbr89B1.G89 z q T × Fin q → Fin m :=
        part ∘ e' with hpartmdef
      have hζL : ζ ^ ((q * T : ℕ) : ℤ) = 1 := by
        rw [hqT, zpow_natCast]
        exact hζ.pow_eq_one
      have hentry : ∀ a b : Paqbr89B1.G89 z q T × Fin q,
          proj87B2 ζ
              (matchedFreq87B2 (Paqbr89B1.zb89 z q T) q T)
              (q * T) w a b
            = proj87B2 ζ z (q * T) w (e' a) (e' b) :=
        fun a b => Paqbr89B1.proj_entry89 hq.pos hTpos hcnt'
          hζ0 hζL w a b
      have hPm : IsProj87 (proj87B2 ζ
          (matchedFreq87B2 (Paqbr89B1.zb89 z q T) q T)
          (q * T) w) := by
        constructor
        · ext a b
          rw [Matrix.conjTranspose_apply, hentry b a,
            hentry a b]
          have hh := congrFun (congrFun hP.1 (e' a)) (e' b)
          rw [Matrix.conjTranspose_apply] at hh
          rw [← hqT] at hh
          exact hh
        · ext a b
          rw [Matrix.mul_apply, hentry a b]
          have hsum : ∑ c : Paqbr89B1.G89 z q T × Fin q,
                proj87B2 ζ
                    (matchedFreq87B2 (Paqbr89B1.zb89 z q T)
                      q T) (q * T) w a c
                  * proj87B2 ζ
                      (matchedFreq87B2 (Paqbr89B1.zb89 z q T)
                        q T) (q * T) w c b
              = ∑ ξ : I, proj87B2 ζ z (q * T) w (e' a) ξ
                  * proj87B2 ζ z (q * T) w ξ (e' b) := by
            rw [← Equiv.sum_comp e'
              (fun ξ => proj87B2 ζ z (q * T) w (e' a) ξ
                * proj87B2 ζ z (q * T) w ξ (e' b))]
            apply Finset.sum_congr rfl
            intro c _
            rw [hentry a c, hentry c b]
          rw [hsum, ← Matrix.mul_apply]
          have hh := congrFun (congrFun hP.2 (e' a)) (e' b)
          rwa [← hqT] at hh
      have hbde : BlockDiag87 partm (proj87B2 ζ
          (matchedFreq87B2 (Paqbr89B1.zb89 z q T) q T)
          (q * T) w) := by
        intro a b hne
        rw [hentry a b, hqT]
        exact hbd _ _ hne
      have hsubm : RdSupp88 p d ζ
          (fun ξ : {ξ : Paqbr89B1.G89 z q T × Fin q //
              partm ξ = β0} =>
            matchedFreq87B2 (Paqbr89B1.zb89 z q T) q T ξ.1)
          (q * T) w := by
        apply rdSupp_of_mask_eq91 ζ (q * T) w _ (by
          rwa [hqT])
        intro δ
        set e'' : {ξ : Paqbr89B1.G89 z q T × Fin q //
              partm ξ = β0}
            ≃ {ξ : I // part ξ = β0} :=
          { toFun := fun a => ⟨e' a.1, a.2⟩
            invFun := fun ξ => ⟨e'.symm ξ.1, by
              show part (e' (e'.symm ξ.1)) = β0
              rw [Equiv.apply_symm_apply]
              exact ξ.2⟩
            left_inv := fun a => by
              obtain ⟨a, ha⟩ := a
              simp
            right_inv := fun ξ => by
              obtain ⟨ξ, hξ⟩ := ξ
              simp } with he''def
        rw [mask87B2, mask87B2,
          ← Equiv.sum_comp e''
            (fun ξ => ζ ^ (δ * z ξ.1))]
        apply Finset.sum_congr rfl
        rintro ⟨⟨g, j⟩, hgj⟩ _
        show ζ ^ (δ * z (e' (g, j)))
          = ζ ^ (δ * matchedFreq87B2 (Paqbr89B1.zb89 z q T)
              q T (g, j))
        exact Paqbr89B1.zpow_matchedEquiv89 hq.pos hTpos
          hcnt' hζ0 hζL δ g j
      have hunit : ∃ y : ℕ, y < q * T ∧ 0 < w y
          ∧ ¬ (q : ℤ) ∣ (y : ℤ) := by
        by_contra hcon
        push Not at hcon
        apply hncoset
        intro x hx hwx
        have hqx : q ∣ x := by
          have h := hcon x (by rwa [hqT]) hwx
          exact Int.ofNat_dvd.mp h
        have hqx0 : q ∣ x0 := by
          have h := hcon x0 (by rwa [hqT]) hwx0
          exact Int.ofNat_dvd.mp h
        rw [pow_one, Nat.mod_eq_zero_of_dvd hqx,
          Nat.mod_eq_zero_of_dvd hqx0]
      have hmatched := matched_case91 hp hq hpq he
        (fun {G'} _ _ part' z' w' β0' ζ' =>
          ih (e - 1) (by omega) part' z' w' β0' ζ')
        partm (Paqbr89B1.zb89 z q T)
        (fun g => ⟨(Paqbr89B1.zb89_lt z q T g).2,
          (Paqbr89B1.zb89_lt z q T g).1⟩)
        w β0 hζ hw hPm hbde hsubm hunit
      rw [← hqT]
      exact rdSupp_of_mask_eq91 ζ (q * T) w
        (fun δ => (Paqbr89B1.mask_eq89 hq.pos hTpos hcnt'
          hζ0 hζL δ).symm) hmatched
    · -- least coset `r ≥ 1`: ambient reduction
      have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
      set L : ℕ := q ^ (e - r) with hLdef
      set mm : ℕ := q ^ r with hmmdef
      have hmmpos : 0 < mm := pow_pos hq.pos r
      have hLM : L * mm = q ^ e := by
        rw [hLdef, hmmdef, ← pow_add]
        congr 1
        omega
      set a : ℕ := x0 % mm with hadef
      have ha : a < mm := Nat.mod_lt x0 hmmpos
      have hsupp : ∀ x ∈ Finset.range (L * mm),
          (∀ t ∈ Finset.range L, x ≠ a + mm * t) →
          w x = 0 := by
        intro x hx hnot
        by_contra hwxne
        have hwx : 0 < w x :=
          lt_of_le_of_ne (hw x) (Ne.symm hwxne)
        have hxlt : x < q ^ e := by
          have h := Finset.mem_range.mp hx
          rwa [hLM] at h
        have hmod : x % mm = a := hcoset x hxlt hwx
        have htlt : x / mm < L := by
          rw [Nat.div_lt_iff_lt_mul hmmpos]
          exact Finset.mem_range.mp hx
        apply hnot (x / mm) (Finset.mem_range.mpr htlt)
        have h := Nat.div_add_mod x mm
        omega
      have hprim : IsPrimitiveRoot (ζ ^ (mm : ℤ))
          (q ^ (e - r)) := by
        have h := Paqbr88B1.isPrimitiveRoot_pow_q88 hq hζ
          (r := r) hr.le
        rwa [hmmdef, zpow_natCast]
      rw [← hLM] at hP hbd hsub ⊢
      have hP' : IsProj87 (proj87B2 (ζ ^ (mm : ℤ)) z L
          (restrictWeight87B2 a mm w)) :=
        proj_ambient87B2_isProj hζ0 hstar z ha hmmpos w
          hsupp hP.1 hP.2
      have hbd' : BlockDiag87 part
          (proj87B2 (ζ ^ (mm : ℤ)) z L
            (restrictWeight87B2 a mm w)) := by
        intro ξ η hne
        have hentry := congrFun (congrFun
          (proj_ambient87B2 hζ0 hstar z ha hmmpos w hsupp)
          ξ) η
        rw [hbd ξ η hne] at hentry
        simp only [phaseDiag87B2,
          Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
          Matrix.mul_diagonal, Pi.star_apply] at hentry
        have hδ : ζ ^ ((a : ℤ) * z ξ) ≠ 0 :=
          zpow_ne_zero _ hζ0
        have hδ' : ζ ^ ((a : ℤ) * z η) ≠ 0 :=
          zpow_ne_zero _ hζ0
        have h0 := hentry.symm
        rw [mul_eq_zero] at h0
        rcases h0 with h | h
        · rw [mul_eq_zero] at h
          rcases h with h | h
          · exact absurd h (star_ne_zero.mpr hδ)
          · exact h
        · exact absurd h hδ'
      have hsub' : RdSupp88 p d (ζ ^ (mm : ℤ))
          (fun ξ : {ξ : I // part ξ = β0} => z ξ.1) L
          (restrictWeight87B2 a mm w) :=
        (Paqbr91F2.rdSupp_ambient_iff91 hp ζ _ ha hmmpos w
          hsupp).mpr hsub
      have hred := ih (e - r) (by omega) part z
        (restrictWeight87B2 a mm w) β0 (ζ ^ (mm : ℤ))
        hprim (fun t => hw _) hP' hbd' hsub'
      exact (Paqbr91F2.rdSupp_ambient_iff91 hp ζ z ha
        hmmpos w hsupp).mp hred

/-! ## Public deliverables -/

/-- **Lemma 3.1 expansion (`h31`), single-weight form**
(B1 residual): `q` prime, `ζ` primitive `q^e`, the
weight projection block diagonal for `part : I → Fin p`,
`R_d` on the `β0`-sublist, then `R_d` on the full list.
No saturation hypothesis (false in general, 91F1). -/
theorem h31_91.{u} {p q d e : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) {I : Type u} [Fintype I]
    [DecidableEq I] (part : I → Fin p) (z : I → ℤ)
    (w : ℕ → ℚ) (β0 : Fin p) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (q ^ e))
    (hw : ∀ x, 0 ≤ w x)
    (hP : IsProj87 (proj87B2 ζ z (q ^ e) w))
    (hbd : BlockDiag87 part (proj87B2 ζ z (q ^ e) w))
    (hsub : RdSupp88 p d ζ
      (fun ξ : {ξ : I // part ξ = β0} => z ξ.1)
      (q ^ e) w) :
    RdSupp88 p d ζ z (q ^ e) w :=
  h31_aux91 hp hq hpq e part z w β0 ζ hζ hw hP hbd hsub

/-- **C2 `hZero` branch, unconditional** (`hZero91G1`):
the C2 `hZero` shape verbatim (91F1
`hZero91F1_of_h31` with the `h31` hypothesis removed,
discharged by `h31_91` plus B1 `blockDiag_of_zero91`). -/
theorem hZero91G1.{u} {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) {ω : ℂ}
    (hω : IsPrimitiveRoot ω p)
    (hωstar : starRingEnd ℂ ω = ω⁻¹) :
    ∀ (e : ℕ) (ζ : ℂ), IsPrimitiveRoot ζ (q ^ e) →
      ∀ {I : Type u} [Fintype I] [DecidableEq I]
      (part : I → Fin p) (z : I → ℤ)
      (w : Fin p → ℕ → ℚ) (β0 : Fin p) (d : ℕ),
      (∀ i x, 0 ≤ w i x) →
      (∀ i, Paqbr87B3.IsProj87
        (Paqbr87B2.proj87B2 ζ z (q ^ e) (w i))) →
      (∀ i j : Fin p, i ≠ j →
        Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω i part)
            (Paqbr87B2.proj87B2 ζ z (q ^ e) (w i))
          * Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω j part)
              (Paqbr87B2.proj87B2 ζ z (q ^ e) (w j)) = 0) →
      (∀ β : Fin p, Paqbr87B3.IsProj87
        (Paqbr87B3.block87 part β
          (∑ i, Paqbr87B2.proj87B2 ζ z (q ^ e) (w i)))) →
      (∃ ξ, part ξ = β0) →
      Paqbr88B2.RdSupp88 p d ζ
        (fun ξ : {ξ : I // part ξ = β0} => z ξ.1)
        (q ^ e) (∑ i, w i) →
      (∃ i, Paqbr87B2.proj87B2 ζ z (q ^ e) (w i) = 0) →
      ∀ i, Paqbr88B2.RdSupp88 p (d + 1) ζ z (q ^ e) (w i) := by
  intro e ζ hζ I _ _ part z w β0 d hw hP horth hH hβ0
    hparent hzero
  exact Paqbr91F1.hZero91F1_of_h31 hp hq hpq hω hωstar e ζ
    hζ part z w β0 d hw hP horth hH hβ0 hparent hzero
    (fun i hsub => h31_91 hp hq hpq part z (w i) β0 hζ
      (hw i) (hP i)
      (Paqbr91B1.blockDiag_of_zero91 hp hq hpq hω hωstar hζ
        part hP horth hH hzero i)
      hsub)

/-! ## Regression -/

/-- F1 counterexample model weight: `w = (1/4,0,1/4,0)`. -/
noncomputable def regW91 : ℕ → ℚ :=
  fun x => if x = 0 ∨ x = 2 then 1 / 4 else 0

/-- F1 counterexample model partition: even/odd frequencies
into `Fin 3`. -/
def regPart91 : Fin 4 → Fin 3 :=
  fun ξ => ⟨ξ.val % 2, by have h := ξ.isLt; omega⟩

/-- F1 counterexample model frequencies `{0,1,2,3}`. -/
def regZ91 : Fin 4 → ℤ := fun ξ => ξ.val

/-- **Regression**: `h31_91` truly applied on the 91F1
counterexample model (`q = 2, e = 2, p = 3, d = 0`,
parts `{0,2}`/`{1,3}`, `w = (1/4,0,1/4,0)`, no saturated
frequency modulo `4`): block-diagonal projection and
parent `R_0` on `{0,2}` are verified directly, and the
full-list `R_0` conclusion is obtained. -/
theorem regression_h31_91 :
    RdSupp88 3 0 Complex.I regZ91 (2 ^ 2) regW91 := by
  have hprim : IsPrimitiveRoot Complex.I (2 ^ 2) :=
    Complex.isPrimitiveRoot_I
  have hw : ∀ x, 0 ≤ regW91 x := by
    intro x
    rw [regW91]
    split_ifs <;> norm_num
  have hP : IsProj87 (proj87B2 Complex.I regZ91 (2 ^ 2)
      regW91) := by
    constructor <;> ext ξ η <;> fin_cases ξ <;> fin_cases η <;>
      simp [proj87B2, Matrix.mul_apply, Fin.sum_univ_four,
        Finset.sum_range_succ, regW91, regZ91] <;>
      norm_num [Complex.ext_iff]
  have hbd : BlockDiag87 regPart91
      (proj87B2 Complex.I regZ91 (2 ^ 2) regW91) := by
    intro ξ η hne
    fin_cases ξ <;> fin_cases η <;>
      simp_all [proj87B2, Finset.sum_range_succ, regW91,
        regZ91, regPart91]
  have hsub : RdSupp88 3 0 Complex.I
      (fun ξ : {ξ : Fin 4 // regPart91 ξ = 0} => regZ91 ξ.1)
      (2 ^ 2) regW91 := by
    intro x _hx
    have hsum : compWeight88 Complex.I
          (fun ξ : {ξ : Fin 4 // regPart91 ξ = 0} =>
            regZ91 ξ.1) (2 ^ 2) regW91 x
        = ((compClass88 Complex.I
            (fun ξ : {ξ : Fin 4 // regPart91 ξ = 0} =>
              regZ91 ξ.1) (2 ^ 2) regW91 x).filter
            (fun y => y = 0 ∨ y = 2)).card / 4 := by
      have hterm : (∑ y ∈ compClass88 Complex.I
              (fun ξ : {ξ : Fin 4 // regPart91 ξ = 0} =>
                regZ91 ξ.1) (2 ^ 2) regW91 x, regW91 y)
          = ∑ y ∈ compClass88 Complex.I
              (fun ξ : {ξ : Fin 4 // regPart91 ξ = 0} =>
                regZ91 ξ.1) (2 ^ 2) regW91 x,
              (if y = 0 ∨ y = 2 then (1 / 4 : ℚ) else 0) :=
        Finset.sum_congr rfl (fun y _ => rfl)
      rw [compWeight88, hterm, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul]
      ring
    refine ⟨(((compClass88 Complex.I
          (fun ξ : {ξ : Fin 4 // regPart91 ξ = 0} =>
            regZ91 ξ.1) (2 ^ 2) regW91 x).filter
          (fun y => y = 0 ∨ y = 2)).card : ℤ), 4, by decide,
        ?_⟩
    rw [hsum]
    push_cast
    norm_num
  exact h31_91 (by norm_num) (by norm_num) (by norm_num)
    regPart91 regZ91 regW91 0 hprim hw hP hbd hsub

/-- **Regression**: `hZero91G1` truly applied on the zero
family (`p = 2, q = 3, e = 0, ω = -1`). -/
theorem regression_hZero91G1 :
    ∀ _i : Fin 2, RdSupp88 2 (0 + 1) 1 (fun _ : Fin 1 => 0)
      (3 ^ 0) (fun _ => 0) := by
  have h0 : ∀ k : Fin 2, proj87B2 (1 : ℂ)
      (fun _ : Fin 1 => 0) (3 ^ 0)
      ((fun _ : Fin 2 => fun _ : ℕ => (0 : ℚ)) k) = 0 := by
    intro k
    ext ξ η
    simp [proj87B2]
  exact hZero91G1 (by norm_num) (by norm_num) (by norm_num)
    (ω := -1)
    (by
      refine ⟨by norm_num, ?_⟩
      intro l hl
      rcases Nat.even_or_odd l with hev | hodd
      · exact hev.two_dvd
      · rw [hodd.neg_one_pow] at hl
        norm_num at hl)
    (by simp)
    0 1 (by simp) (fun _ => 0) (fun _ => 0)
    (fun _ _ => 0) 0 0 (fun _ _ => le_refl 0)
    (fun _i => by rw [h0 _i]; exact ⟨by simp, by simp⟩)
    (fun _i _j _ => by
      rw [h0 _i]
      ext ξ η
      simp [Paqbr87B3.conjPhase87, Matrix.mul_apply])
    (fun β => by
      have hsum : (∑ i, proj87B2 (1 : ℂ) (fun _ : Fin 1 => 0)
          (3 ^ 0)
          ((fun _ : Fin 2 => fun _ : ℕ => (0 : ℚ)) i))
          = 0 :=
        Finset.sum_eq_zero (fun k _ => h0 k)
      rw [hsum]
      have hb : Paqbr87B3.block87 (fun _ : Fin 1 => 0) β
          (0 : Matrix (Fin 1) (Fin 1) ℂ) = 0 := by
        ext ξ η
        simp [Paqbr87B3.block87]
      rw [hb]
      exact ⟨by simp, by simp⟩)
    ⟨0, rfl⟩
    (by
      have hsum : (∑ i, (fun _ : Fin 2 => fun _ : ℕ =>
          (0 : ℚ)) i) = fun _ => 0 := by
        funext x
        simp
      rw [hsum]
      exact rdSupp_of_no_supp91 (by norm_num) _ (fun x _ => rfl))
    ⟨0, h0 0⟩

#check @h31_91
#check @hZero91G1
#print axioms h31_91
#print axioms hZero91G1
#print axioms regression_h31_91

end Paqbr91G1
