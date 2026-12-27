module

public import Mathlib
public import PaqBRC.PaqbrBatch89B2
public import PaqBRC.PaqbrBatch90B2

@[expose] public section

/-!
# Batch91 B1: Theorem 2 steps 1–2 (zero child, `R = 1`) and
# common-mask preparation

Source: Song–Wang, arXiv:2611.38476v1, §3.3 Theorem 2 steps
1–2 and Lemma 3.2 mask equality (3.3), as reconstructed in
the batch91 dispatch (`PAQBR-song-wang-theorem2-batch91.md`
§B).  Unified family convention (shared with B2/B3): distinct
primes `p q`, `ω` primitive `p`-th root, exponent `e`, `ζ`
primitive `q^e`-th root, finite list `I`, parts
`part : I → Fin p`, frequencies `z`, nonnegative rational
weights `w i`, each `P_i = proj87B2 ζ z (q^e) (w i)` an
orthogonal projection, dephased `S_i` pairwise orthogonal
(the `horth` of 90B2 `offPart_entry_eq90` with `q^(b-1)`
replaced by `q^e`), each diagonal block `H_β` of `∑ P_i` an
orthogonal projection, a part `β0` carrying the parent
`R_d` for the summed weight on the sublist `F_{β0}`.

**Nonemptiness of `β0` is necessary** and is therefore an
explicit hypothesis `hβ0`: with `I` empty (hence `β0`
empty) every projection/orthogonality/block hypothesis is
vacuous and parent `R_d` only says `∑ i, w i x ∈ R_d`, which
does not imply `w i x ∈ R_{d+1}` (e.g. `p = 2`,
`w 0 0 = 1/4`, `w 1 0 = 3/4`, `d = 0`).  The paper's
Theorem 2 likewise fixes a nonempty part.

## What is proved

* `offPart91` — Lemma 3.2 entry equality at exponent `e`
  (90B2 with `b = e + 1`); `h32_of_horth91` — the
  `P_i Ω_i* Ω_j P_j = 0` form of `horth`.
* **Step 1, zero child.**  If some `P_{i0} = 0` (or
  `σ_{i0} = 0`, `proj_eq_zero_of_total_eq_zero91`), every
  `P_i` is block diagonal, compressions to `F_{β0}` are
  pairwise orthogonal projections, supports of distinct
  children are disjoint, and the parent component classes
  on `F_{β0}` coincide with each child's classes there:
  `rdSupp_sublist_of_zero91 : ∀ i, R_d(w_i, F_{β0})`
  unconditionally.  Extension to the full list is Lemma 3.1;
  it is proved here under a saturated frequency
  (`rdSupp_full_of_zero_of_saturated91`, via 89B2
  Lemma 2.4) and when all other parts are empty
  (`rdSupp_full_of_zero_of_parts_eq91`), and assembled as
  `rdSupp_full_of_zero91` with the Lemma 3.1 extension as
  the single explicit literal hypothesis `h31` (see
  Residual).
* **Step 2, `R = 1` (`e = 0`).**  `zero_exp91`:
  `∀ i, R_{d+1}(w_i, F)` unconditionally.  Each
  `σ_i = w_i(0)` satisfies `σ_i = 0` or `|I| σ_i = 1`;
  parent `R_d` gives `∑ σ_i ∈ R_d`, i.e. `k σ_i ∈ R_d`
  for `1 ≤ k ≤ p`, losing at most one `p`.
* **Common mask (preparation for B2/B3).**
  `maskPart_eq91`: for `x ∈ supp w_i`, `y ∈ supp w_j`,
  `i ≠ j`, the part masks `M_{F_β}(ζ^{x-y})` are
  independent of `β` (87B3 `maskPart_eq87` with fixed rows
  and coefficient separation discharged).
  `multDiff_const91`: at a primitive difference
  `η = ζ^{x-y}` of order `q^e` (`e ≥ 1`), the
  multiplicity vectors of two parts over the `q` lifts of
  a base residue mod `q^{e-1}` differ by a constant
  (all-ones multiple), via 89B2 `weighted_mask_class_eq89`.
  `cntPart_eq_of_maskPart_zero91`: common mask zero gives
  equal lift multiplicities inside each part.

## Residual (exact)

Lemma 3.1 extension `R_d(w_i, F_{β0}) → R_d(w_i, F)` for a
block-diagonal `P_i` in the disconnected case is **not**
proved in this module: it is the explicit hypothesis `h31`
of `rdSupp_full_of_zero91`.  The two cases proved here
(saturated frequency; no other nonempty part) show the
missing content is exactly: `e ≥ 1`, some other part
nonempty, no saturated frequency assumed.  There the
fixed row `1_{F_{β0}} · u_x` (`x ∈ supp w_i` a unit after
coset reduction) is of Lemma 2.5 form
`ζ^{x z_ξ} b_{z_ξ}`, `b ∈ {0,1}`, so the A-line
Lemma 2.5 fixed-row theorem yields a saturated frequency
in `F_{β0}` and `rdSupp_full_of_zero_of_saturated91`
closes the step at integration.  No `sorry`, no new supply
`Prop`; `h31` is a literal implication between the two
`RdSupp88` statements.
-/

namespace Paqbr91B1

open Finset Matrix
open Paqbr87B2 Paqbr87B3 Paqbr88B2

attribute [local instance] Classical.propDecidable

/-! ## Generic helpers -/

theorem star_eq_inv_of_prim91 {ζ : ℂ} {n : ℕ} (hn : 0 < n)
    (hζ : IsPrimitiveRoot ζ n) : star ζ = ζ⁻¹ := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hn.ne'
  have hnorm : ‖ζ‖ = 1 := by
    have hpow : ‖ζ‖ ^ n = 1 := by
      rw [← norm_pow, hζ.pow_eq_one, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ)
      hn.ne').mp hpow
  have h : ζ * star ζ = 1 := by
    rw [RCLike.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  exact eq_inv_of_mul_eq_one_right h

/- Inner product of rows fixed by orthogonal hermitian
matrices vanishes. -/
theorem inner_eq_zero_of_fixed_orth91 {J : Type*} [Fintype J]
    {Q R : Matrix J J ℂ} (hRh : Rᴴ = R) (horth : Q * R = 0)
    {u v : J → ℂ} (hu : Matrix.vecMul u Q = u)
    (hv : Matrix.vecMul v R = v) :
    ∑ ξ, u ξ * star (v ξ) = 0 := by
  have hstarv : star v = Matrix.mulVec R (star v) := by
    conv_lhs => rw [← hv]
    rw [Paqbr87B2.star_vecMul87B2, hRh]
  calc ∑ ξ, u ξ * star (v ξ)
      = dotProduct (Matrix.vecMul u Q) (star v) := by
        rw [hu]
        simp [dotProduct, Pi.star_apply]
    _ = dotProduct (Matrix.vecMul u Q)
          (Matrix.mulVec R (star v)) := by
        nth_rewrite 1 [hstarv]
        rfl
    _ = dotProduct (Matrix.vecMul (Matrix.vecMul u Q) R)
          (star v) := Matrix.dotProduct_mulVec _ _ _
    _ = 0 := by
        rw [Matrix.vecMul_vecMul, horth]
        simp [Matrix.vecMul_zero, dotProduct]

/- `R_d` is monotone in `d` (support form). -/
theorem rdSupp_mono91 {I : Type*} [Fintype I] {p d d' : ℕ}
    (hp : p ≠ 0) (hd : d ≤ d') {ζ : ℂ} {z : I → ℤ} {n : ℕ}
    {w : ℕ → ℚ} (h : RdSupp88 p d ζ z n w) :
    RdSupp88 p d' ζ z n w :=
  fun x hx => Paqbr87B3.inLocal_mono87 hp hd (h x hx)

/- Total weight from `R_d`: component classes partition
`range n`, so `σ` is a sum of component weights. -/
theorem inLocal_total_of_rdSupp91 {I : Type*} [Fintype I]
    {p d : ℕ} (hp : p.Prime) {ζ : ℂ} (hζ0 : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (n : ℕ) (w : ℕ → ℚ)
    (h : RdSupp88 p d ζ z n w) :
    Paqbr83C1.InLocal83C1 p d (total87B2 n w) := by
  classical
  set C : Finset (Finset ℕ) :=
    (range n).image (compClass88 ζ z n w) with hC
  have hdisj : (C : Set (Finset ℕ)).Pairwise
      (Function.onFun Disjoint id) := by
    intro A hA B hB hAB
    simp only [hC, Finset.coe_image, Finset.coe_range,
      Set.mem_image, Set.mem_Iio] at hA hB
    obtain ⟨x, hx, rfl⟩ := hA
    obtain ⟨y, hy, rfl⟩ := hB
    show Disjoint (compClass88 ζ z n w x)
      (compClass88 ζ z n w y)
    rw [Finset.disjoint_left]
    intro u hu hu'
    apply hAB
    rw [← compClass_eq_of_mem88 hζ0 hstar z n w hu,
      ← compClass_eq_of_mem88 hζ0 hstar z n w hu']
  have hbiUnion : C.biUnion id = range n := by
    ext y
    simp only [Finset.mem_biUnion, id, hC, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨A, ⟨x, hx, rfl⟩, hy⟩
      exact (mem_compClass88.mp hy).1
    · intro hy
      exact ⟨compClass88 ζ z n w y, ⟨y, hy, rfl⟩,
        self_mem_compClass88 ζ z w hy⟩
  have hsum : total87B2 n w
      = ∑ A ∈ C, ∑ y ∈ A, w y := by
    rw [total87B2, ← hbiUnion, Finset.sum_biUnion hdisj]
    simp only [id_eq]
  rw [hsum]
  apply Paqbr83C1.inLocal_sum83C1 hp
  intro A hA
  simp only [hC, Finset.mem_image, Finset.mem_range] at hA
  obtain ⟨x, hx, rfl⟩ := hA
  exact h x hx

/- Losing at most one `p`: `k σ ∈ R_d`, `1 ≤ k ≤ p`,
implies `σ ∈ R_{d+1}`. -/
theorem inLocal_of_mul_nat_le91 {p d k : ℕ} (hp : p.Prime)
    (hk1 : 1 ≤ k) (hkp : k ≤ p) {σ : ℚ}
    (h : Paqbr83C1.InLocal83C1 p d ((k : ℚ) * σ)) :
    Paqbr83C1.InLocal83C1 p (d + 1) σ := by
  by_cases hpk : p ∣ k
  · have hk : k = p := by
      obtain ⟨t, ht⟩ := hpk
      have ht1 : 1 ≤ t := by
        by_contra hc
        push Not at hc
        interval_cases t
        simp at ht
        omega
      have : p * t ≤ p * 1 := by
        rw [← ht]; simpa using hkp
      have ht' : t ≤ 1 :=
        Nat.le_of_mul_le_mul_left this hp.pos
      interval_cases t
      simp [ht]
    obtain ⟨m, b, hb, hm⟩ := h
    refine ⟨m, b, hb, ?_⟩
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hbne : b ≠ 0 :=
      fun hb' => hb (by rw [hb']; exact dvd_zero p)
    have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast hbne
    rw [hk] at hm
    rw [pow_succ]
    field_simp at hm ⊢
    linear_combination hm
  · have h' : Paqbr83C1.InLocal83C1 p d σ := by
      obtain ⟨m, b, hb, hm⟩ := h
      refine ⟨m, b * k,
        fun hdvd => (hp.dvd_mul.mp hdvd).elim hb hpk, ?_⟩
      have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have hbne : b ≠ 0 :=
        fun hb' => hb (by rw [hb']; exact dvd_zero p)
      have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast hbne
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      field_simp at hm ⊢
      push_cast
      linear_combination hm
    exact Paqbr87B3.inLocal_mono87 hp.ne_zero (Nat.le_succ d) h'

/-! ## Unified family convention (B/C lines, verbatim) -/

/-- Multiplicity of frequency residue `t` mod `n` inside
part `β`: `#{ξ ∈ F_β : z_ξ ≡ t (mod n)}`. -/
noncomputable def cntPart91 {I : Type*} [Fintype I] {p : ℕ}
    (part : I → Fin p) (z : I → ℤ) (β : Fin p) (n t : ℕ) :
    ℕ :=
  (Finset.univ.filter
    (fun ξ => part ξ = β ∧ (z ξ % (n : ℤ)).toNat = t)).card

section Family

variable {I : Type*} [Fintype I] [DecidableEq I] {p q e d : ℕ}
  (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {ω ζ : ℂ}
  (hω : IsPrimitiveRoot ω p)
  (hωstar : starRingEnd ℂ ω = ω⁻¹)
  (hζ : IsPrimitiveRoot ζ (q ^ e)) (part : I → Fin p)
  {z : I → ℤ} {w : Fin p → ℕ → ℚ}
  (hw : ∀ i x, 0 ≤ w i x)
  (hP : ∀ i, IsProj87 (proj87B2 ζ z (q ^ e) (w i)))
  (horth : ∀ i j : Fin p, i ≠ j →
    conjPhase87 (omegaPhase87 ω i part)
        (proj87B2 ζ z (q ^ e) (w i))
      * conjPhase87 (omegaPhase87 ω j part)
          (proj87B2 ζ z (q ^ e) (w j)) = 0)
  (hH : ∀ β : Fin p, IsProj87
    (block87 part β (∑ i, proj87B2 ζ z (q ^ e) (w i))))
  {β0 : Fin p} (hβ0 : ∃ ξ, part ξ = β0)
  (hparent : RdSupp88 p d ζ
    (fun ξ : {ξ // part ξ = β0} => z ξ.1) (q ^ e)
    (fun x => ∑ i, w i x))

/- `ζ ≠ 0` in the family. -/
include hq hζ in
theorem zeta_ne_zero91 : ζ ≠ 0 :=
  hζ.ne_zero (pow_pos hq.pos e).ne'

/- `star ζ = ζ⁻¹` in the family. -/
include hq hζ in
theorem star_zeta91 : star ζ = ζ⁻¹ :=
  star_eq_inv_of_prim91 (pow_pos hq.pos e) hζ

/- **Lemma 3.2 at exponent `e`**: off-part entries of all
`P_i` agree (90B2 `offPart_entry_eq90` with `b = e + 1`). -/
include hp hq hpq hω hωstar hζ hP horth hH in
theorem offPart91 {ξ η : I} (hξη : part ξ ≠ part η)
    (i j : Fin p) :
    proj87B2 ζ z (q ^ e) (w i) ξ η
      = proj87B2 ζ z (q ^ e) (w j) ξ η :=
  Paqbr90B2.offPart_entry_eq90 (b := e + 1) hp hq hpq hω
    hωstar hζ part hP horth hH hξη i j

/- The `P_i Ω_i* Ω_j P_j = 0` form of `horth` (paper
(3.2) before dephasing). -/
include hp hω hωstar horth in
theorem h32_of_horth91 (i j : Fin p) (hij : i ≠ j) :
    proj87B2 ζ z (q ^ e) (w i)
        * (Matrix.diagonal (omegaPhase87 ω i part))ᴴ
        * Matrix.diagonal (omegaPhase87 ω j part)
        * proj87B2 ζ z (q ^ e) (w j) = 0 := by
  have hω0 : ω ≠ 0 := hω.ne_zero hp.pos.ne'
  have hui := (diagonal_unit87
    (omegaPhase_unit87 hω0 hωstar i part)).2
  have huj := (diagonal_unit87
    (omegaPhase_unit87 hω0 hωstar j part)).2
  have key : (Matrix.diagonal (omegaPhase87 ω i part))ᴴ
        * (conjPhase87 (omegaPhase87 ω i part)
              (proj87B2 ζ z (q ^ e) (w i))
            * conjPhase87 (omegaPhase87 ω j part)
              (proj87B2 ζ z (q ^ e) (w j)))
        * Matrix.diagonal (omegaPhase87 ω j part)
      = proj87B2 ζ z (q ^ e) (w i)
        * (Matrix.diagonal (omegaPhase87 ω i part))ᴴ
        * Matrix.diagonal (omegaPhase87 ω j part)
        * proj87B2 ζ z (q ^ e) (w j) := by
    unfold conjPhase87
    have e1 : (Matrix.diagonal (omegaPhase87 ω i part))ᴴ
          * (Matrix.diagonal (omegaPhase87 ω i part)
              * proj87B2 ζ z (q ^ e) (w i)
              * (Matrix.diagonal (omegaPhase87 ω i part))ᴴ
              * (Matrix.diagonal (omegaPhase87 ω j part)
                  * proj87B2 ζ z (q ^ e) (w j)
                  * (Matrix.diagonal
                      (omegaPhase87 ω j part))ᴴ))
          * Matrix.diagonal (omegaPhase87 ω j part)
        = ((Matrix.diagonal (omegaPhase87 ω i part))ᴴ
            * Matrix.diagonal (omegaPhase87 ω i part))
          * proj87B2 ζ z (q ^ e) (w i)
          * (Matrix.diagonal (omegaPhase87 ω i part))ᴴ
          * Matrix.diagonal (omegaPhase87 ω j part)
          * proj87B2 ζ z (q ^ e) (w j)
          * ((Matrix.diagonal (omegaPhase87 ω j part))ᴴ
            * Matrix.diagonal (omegaPhase87 ω j part)) := by
      noncomm_ring
    rw [e1, hui, huj]
    simp [mul_assoc]
  rw [horth i j hij] at key
  simpa using key.symm

/- Zero child ⟹ every `P_i` block diagonal (Theorem 2
step 1, first sentence). -/
include hp hq hpq hω hωstar hζ hP horth hH in
theorem blockDiag_of_zero91
    (hzero : ∃ i0, proj87B2 ζ z (q ^ e) (w i0) = 0)
    (i : Fin p) :
    BlockDiag87 part (proj87B2 ζ z (q ^ e) (w i)) := by
  obtain ⟨i0, hi0⟩ := hzero
  exact blockDiag_of_zero87 (P := fun i =>
      proj87B2 ζ z (q ^ e) (w i)) part hi0
    (fun ξ η hξη a b =>
      offPart91 hp hq hpq hω hωstar hζ part hP horth hH
        hξη a b) i

/- `σ_{i0} = 0` with nonnegative weights gives
`P_{i0} = 0`. -/
include hw in
omit [Fintype I] [DecidableEq I] in
theorem proj_eq_zero_of_total_eq_zero91 {i0 : Fin p}
    (hσ : total87B2 (q ^ e) (w i0) = 0) :
    proj87B2 ζ z (q ^ e) (w i0) = 0 := by
  ext ξ η
  rw [proj87B2_apply]
  apply Finset.sum_eq_zero
  intro x hx
  have hwx : w i0 x = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg
      (s := range (q ^ e)) (f := w i0)
      (fun y _ => hw i0 y)).mp hσ x hx
    exact h
  simp [hwx]

/- **Theorem 2 step 1 on the sublist**: zero child ⟹ each
child has `R_d` on `F_{β0}`.  Compressions to `F_{β0}`
are pairwise orthogonal projections; supports are
disjoint; parent component classes on `F_{β0}` equal each
child's classes there, with equal weights. -/
include hp hq hpq hω hωstar hζ hw hP horth hH hβ0 hparent in
theorem rdSupp_sublist_of_zero91
    (hzero : ∃ i0, proj87B2 ζ z (q ^ e) (w i0) = 0)
    (i : Fin p) :
    RdSupp88 p d ζ (fun ξ : {ξ // part ξ = β0} => z ξ.1)
      (q ^ e) (w i) := by
  classical
  set zJ : {ξ // part ξ = β0} → ℤ := fun ξ => z ξ.1 with hzJ
  set W : ℕ → ℚ := fun x => ∑ i, w i x with hW
  have hζ0 : ζ ≠ 0 := zeta_ne_zero91 hq hζ
  have hstarζ : star ζ = ζ⁻¹ := star_zeta91 hq hζ
  have hω0 : ω ≠ 0 := hω.ne_zero hp.pos.ne'
  have hbd : ∀ i, BlockDiag87 part
      (proj87B2 ζ z (q ^ e) (w i)) :=
    fun i => blockDiag_of_zero91 hp hq hpq hω hωstar hζ
      part hP horth hH hzero i
  have hQeq : ∀ i, block87 part β0
        (proj87B2 ζ z (q ^ e) (w i))
      = proj87B2 ζ zJ (q ^ e) (w i) := fun i => rfl
  have hQproj : ∀ i, IsProj87
      (proj87B2 ζ zJ (q ^ e) (w i)) := by
    intro i
    have h := block_isProj87 part β0 (hP i) (hbd i)
    rwa [hQeq i] at h
  have hQorth : ∀ i j : Fin p, i ≠ j →
      proj87B2 ζ zJ (q ^ e) (w i)
        * proj87B2 ζ zJ (q ^ e) (w j) = 0 := by
    intro i j hij
    have h := block_mul_eq_zero87 hω0 hωstar part hbd
      (h32_of_horth91 hp hω hωstar part horth i j hij) β0
    rwa [hQeq i, hQeq j] at h
  have hfixed : ∀ (i : Fin p) (x : ℕ), x < q ^ e →
      0 < w i x →
      Matrix.vecMul (row87B2 ζ zJ (x : ℤ))
          (proj87B2 ζ zJ (q ^ e) (w i))
        = row87B2 ζ zJ (x : ℤ) :=
    fun i x hx hwx => Paqbr89B2.row_fixed_proj89 hζ0
      hstarζ zJ (w i) (hw i) (hQproj i).2 hx hwx.ne'
  have huniq : ∀ {i j : Fin p} {x : ℕ}, i ≠ j → x < q ^ e →
      0 < w i x → 0 < w j x → False := by
    intro i j x hij hx hwi hwj
    have hinner := inner_eq_zero_of_fixed_orth91
      (hQproj j).1 (hQorth i j hij)
      (hfixed i x hx hwi) (hfixed j x hx hwj)
    rw [row_inner87B2 hζ0 hstarζ zJ (x : ℤ) (x : ℤ),
      sub_self] at hinner
    have hmask : mask87B2 ζ zJ 0
        = (Fintype.card {ξ // part ξ = β0} : ℂ) := by
      simp [mask87B2]
    rw [hmask] at hinner
    have hcard : 0 < Fintype.card {ξ // part ξ = β0} := by
      rw [Fintype.card_pos_iff]
      obtain ⟨ξ, hξ⟩ := hβ0
      exact ⟨⟨ξ, hξ⟩⟩
    have : (Fintype.card {ξ // part ξ = β0} : ℂ) ≠ 0 := by
      exact_mod_cast hcard.ne'
    exact this hinner
  have hstep : ∀ {i : Fin p} {a b : ℕ}, 0 < w i a →
      adjSupp87B2 ζ zJ (q ^ e) W a b → 0 < w i b := by
    intro i a b hwa hadj
    by_contra hb
    have hwib : w i b = 0 :=
      le_antisymm (le_of_not_gt hb) (hw i b)
    have hWb : 0 < W b := hadj.2.2.2.1
    have hex : ∃ j, 0 < w j b := by
      by_contra hcon
      push Not at hcon
      have hle : W b ≤ 0 := by
        apply Finset.sum_nonpos
        intro j _
        exact hcon j
      linarith
    obtain ⟨j, hwj⟩ := hex
    have hji : j ≠ i := by
      rintro rfl
      rw [hwib] at hwj
      exact lt_irrefl 0 hwj
    have hinner := inner_eq_zero_of_fixed_orth91
      (hQproj j).1 (hQorth i j hji.symm)
      (hfixed i a hadj.1 hwa) (hfixed j b hadj.2.1 hwj)
    rw [row_inner87B2 hζ0 hstarζ zJ (a : ℤ) (b : ℤ)]
      at hinner
    exact hadj.2.2.2.2.2 hinner
  have hchild_adj_parent : ∀ {i : Fin p} {a b : ℕ},
      adjSupp87B2 ζ zJ (q ^ e) (w i) a b →
      adjSupp87B2 ζ zJ (q ^ e) W a b := by
    intro i a b hadj
    refine ⟨hadj.1, hadj.2.1, ?_, ?_, hadj.2.2.2.2⟩
    · exact lt_of_lt_of_le hadj.2.2.1
        (Finset.single_le_sum (fun j _ => hw j a)
          (Finset.mem_univ i))
    · exact lt_of_lt_of_le hadj.2.2.2.1
        (Finset.single_le_sum (fun j _ => hw j b)
          (Finset.mem_univ i))
  have hclass : ∀ (i : Fin p) (x : ℕ), x < q ^ e →
      0 < w i x →
      compClass88 ζ zJ (q ^ e) (w i) x
        = compClass88 ζ zJ (q ^ e) W x
      ∧ ∀ y ∈ compClass88 ζ zJ (q ^ e) W x, 0 < w i y := by
    intro i x hx hwx
    have hkey : ∀ y : ℕ,
        compSupp87B2 ζ zJ (q ^ e) W x y →
        0 < w i y ∧ compSupp87B2 ζ zJ (q ^ e) (w i) x y := by
      intro y hy
      induction hy with
      | refl => exact ⟨hwx, Relation.ReflTransGen.refl⟩
      | tail _ hadj ih =>
        obtain ⟨hwb, hcomp⟩ := ih
        have hwc : 0 < w i _ := hstep hwb hadj
        exact ⟨hwc, hcomp.tail
          ⟨hadj.1, hadj.2.1, hwb, hwc, hadj.2.2.2.2⟩⟩
    constructor
    · ext y
      simp only [mem_compClass88]
      constructor
      · rintro ⟨hy, hcomp⟩
        exact ⟨hy, Relation.ReflTransGen.mono
          (fun a b hab => hchild_adj_parent hab) _ _ hcomp⟩
      · rintro ⟨hy, hcomp⟩
        exact ⟨hy, (hkey y hcomp).2⟩
    · intro y hy
      exact (hkey y (mem_compClass88.mp hy).2).1
  refine fun x hx => ?_
  by_cases hwx : 0 < w i x
  · have hcompEq : compWeight88 ζ zJ (q ^ e) (w i) x
        = compWeight88 ζ zJ (q ^ e) W x := by
      rw [compWeight88, compWeight88,
        (hclass i x hx hwx).1]
      apply Finset.sum_congr rfl
      intro y hy
      have hwy : 0 < w i y := (hclass i x hx hwx).2 y hy
      have hsum : W y = w i y := by
        apply Finset.sum_eq_single i
        · intro j _ hji
          by_contra hj
          have hwj : 0 < w j y :=
            lt_of_le_of_ne (hw j y) (Ne.symm hj)
          exact huniq (Ne.symm hji)
            (mem_compClass88.mp hy).1 hwy hwj
        · simp
      rw [hsum]
    rw [hcompEq]
    exact hparent x hx
  · have hwx0 : w i x = 0 :=
      le_antisymm (le_of_not_gt hwx) (hw i x)
    rw [Paqbr89B2.compWeight_eq_zero89 ζ zJ (q ^ e) (w i)
      hwx0]
    exact ⟨0, 1, hp.not_dvd_one, by simp⟩

include hp hq hpq hω hωstar hζ hw hP horth hH hβ0 hparent in
theorem rdSupp_full_of_zero_of_saturated91
    (hzero : ∃ i0, proj87B2 ζ z (q ^ e) (w i0) = 0)
    (hsat : ∀ i, total87B2 (q ^ e) (w i) = 0
      ∨ ∃ a, a < q ^ e
        ∧ (cnt87B2 z (q ^ e) a : ℚ)
            * total87B2 (q ^ e) (w i) = 1)
    (i : Fin p) :
    RdSupp88 p (d + 1) ζ z (q ^ e) (w i) := by
  have hζ0 : ζ ≠ 0 := zeta_ne_zero91 hq hζ
  have hstarζ : star ζ = ζ⁻¹ := star_zeta91 hq hζ
  rcases hsat i with hσ0 | ⟨a, ha, hsat⟩
  · refine fun x hx => ?_
    have hwx : w i x = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg
        (s := range (q ^ e)) (f := w i)
        (fun y _ => hw i y)).mp hσ0 x (Finset.mem_range.mpr hx)
      exact h
    rw [Paqbr89B2.compWeight_eq_zero89 ζ z (q ^ e) (w i)
      hwx]
    exact ⟨0, 1, hp.not_dvd_one, by simp⟩
  · have hσ : Paqbr83C1.InLocal83C1 p d
        (total87B2 (q ^ e) (w i)) :=
      inLocal_total_of_rdSupp91 hp hζ0 hstarζ
        (fun ξ : {ξ // part ξ = β0} => z ξ.1) (q ^ e) (w i)
        (rdSupp_sublist_of_zero91 hp hq hpq hω hωstar hζ
          part hw hP horth hH hβ0 hparent hzero i)
    have hpdvd : ¬ p ∣ q := by
      intro h
      rcases hq.eq_one_or_self_of_dvd p h with h1 | h1
      · exact hp.ne_one h1
      · exact hpq h1
    exact rdSupp_mono91 hp.ne_zero (Nat.le_succ d)
      (Paqbr89B2.lemma24_RdSupp89 hp hq hpdvd ζ z (w i)
        hζ hζ0 hstarζ (hw i) (hP i).2 ⟨a, ha, hsat⟩ hσ)

include hp hq hpq hω hωstar hζ hw hP horth hH hβ0 hparent in
theorem rdSupp_full_of_zero_of_parts_eq91
    (hzero : ∃ i0, proj87B2 ζ z (q ^ e) (w i0) = 0)
    (hall : ∀ ξ, part ξ = β0) (i : Fin p) :
    RdSupp88 p (d + 1) ζ z (q ^ e) (w i) := by
  have hmask : ∀ δ : ℤ, mask87B2 ζ z δ
      = mask87B2 ζ (fun ξ : {ξ // part ξ = β0} => z ξ.1) δ := by
    intro δ
    rw [mask87B2, mask87B2,
      (Finset.sum_subtype
        (Finset.univ.filter (fun ξ => part ξ = β0))
        (by simp) (fun ξ => ζ ^ (δ * z ξ))).symm]
    rw [Finset.filter_true_of_mem
      (fun ξ _ => hall ξ)]
  have hadj : ∀ a b : ℕ,
      adjSupp87B2 ζ z (q ^ e) (w i) a b
        ↔ adjSupp87B2 ζ (fun ξ : {ξ // part ξ = β0} => z ξ.1)
            (q ^ e) (w i) a b := by
    intro a b
    have hsum : (∑ ξ : I, ζ ^ (((a : ℤ) - (b : ℤ)) * z ξ))
        = ∑ ξ : {ξ // part ξ = β0},
            ζ ^ (((a : ℤ) - (b : ℤ)) * z ξ.1) :=
      hmask ((a : ℤ) - (b : ℤ))
    constructor
    · rintro ⟨h1, h2, h3, h4, hne, hrow⟩
      refine ⟨h1, h2, h3, h4, hne, ?_⟩
      show (∑ ξ : {ξ // part ξ = β0},
          ζ ^ (((a : ℤ) - (b : ℤ)) * z ξ.1)) ≠ 0
      rw [← hsum]
      exact hrow
    · rintro ⟨h1, h2, h3, h4, hne, hrow⟩
      refine ⟨h1, h2, h3, h4, hne, ?_⟩
      show (∑ ξ : I, ζ ^ (((a : ℤ) - (b : ℤ)) * z ξ)) ≠ 0
      rw [hsum]
      exact hrow
  have hclass : ∀ x : ℕ,
      compClass88 ζ z (q ^ e) (w i) x
        = compClass88 ζ (fun ξ : {ξ // part ξ = β0} => z ξ.1)
            (q ^ e) (w i) x := by
    intro x
    ext y
    simp only [mem_compClass88]
    constructor
    · rintro ⟨hy, hcomp⟩
      exact ⟨hy, Relation.ReflTransGen.mono
        (fun a b hab => (hadj a b).mp hab) _ _ hcomp⟩
    · rintro ⟨hy, hcomp⟩
      exact ⟨hy, Relation.ReflTransGen.mono
        (fun a b hab => (hadj a b).mpr hab) _ _ hcomp⟩
  refine rdSupp_mono91 hp.ne_zero (Nat.le_succ d) ?_
  refine fun x hx => ?_
  have h := rdSupp_sublist_of_zero91 hp hq hpq hω hωstar
    hζ part hw hP horth hH hβ0 hparent hzero i x hx
  have hcompEq : compWeight88 ζ z (q ^ e) (w i) x
      = compWeight88 ζ (fun ξ : {ξ // part ξ = β0} => z ξ.1)
          (q ^ e) (w i) x := by
    rw [compWeight88, compWeight88, hclass x]
  rw [hcompEq]
  exact h

include hp hq hpq hω hωstar hζ hw hP horth hH hβ0 hparent in
theorem rdSupp_full_of_zero91
    (hzero : ∃ i0, proj87B2 ζ z (q ^ e) (w i0) = 0)
    (h31 : ∀ i, RdSupp88 p d ζ
        (fun ξ : {ξ // part ξ = β0} => z ξ.1) (q ^ e) (w i)
      → RdSupp88 p d ζ z (q ^ e) (w i))
    (i : Fin p) :
    RdSupp88 p (d + 1) ζ z (q ^ e) (w i) :=
  rdSupp_mono91 hp.ne_zero (Nat.le_succ d)
    (h31 i (rdSupp_sublist_of_zero91 hp hq hpq hω hωstar
      hζ part hw hP horth hH hβ0 hparent hzero i))


/- **Theorem 2 step 2 (`R = 1`, `e = 0`)**: each child has
`R_{d+1}(w_i, F)`.  Every `σ_i = w_i(0)` is `0` or
`|I| σ_i = 1` (diagonal of `P_i² = P_i` at a point of the
nonempty part `β0`); parent `R_d` gives `∑ σ_i ∈ R_d`,
i.e. `k σ_i ∈ R_d` with `1 ≤ k ≤ p` the number of nonzero
children, losing at most one `p`. -/
include hp hζ part hP hβ0 hparent in
omit [DecidableEq I] in
theorem zero_exp91 (he : e = 0) (i : Fin p) :
    RdSupp88 p (d + 1) ζ z (q ^ e) (w i) := by
  classical
  subst he
  simp only [pow_zero] at hP hparent ⊢
  obtain ⟨ξ0, hξ0⟩ := hβ0
  have hcardpos : 0 < Fintype.card I :=
    Fintype.card_pos_iff.mpr ⟨ξ0⟩
  have hσcases : ∀ j : Fin p, w j 0 = 0
      ∨ (Fintype.card I : ℚ) * w j 0 = 1 := by
    intro j
    have hentry : ∀ ξ η : I,
        proj87B2 ζ z 1 (w j) ξ η = (w j 0 : ℂ) := by
      intro ξ η
      simp [proj87B2_apply]
    have hsq := congrFun (congrFun (hP j).2 ξ0) ξ0
    simp only [Matrix.mul_apply, hentry, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at hsq
    have hsqQ : (Fintype.card I : ℚ) * (w j 0) ^ 2
        = w j 0 := by
      have h := hsq
      norm_cast at h
      linarith [h]
    have hfact : w j 0
        * ((Fintype.card I : ℚ) * w j 0 - 1) = 0 := by
      linear_combination hsqQ
    rcases mul_eq_zero.mp hfact with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith [sub_eq_zero.mp h])
  have hparentSum : Paqbr83C1.InLocal83C1 p d
      (∑ j, w j 0) := by
    have h := hparent 0 (by norm_num)
    have hclass : compClass88 ζ
          (fun ξ : {ξ // part ξ = β0} => z ξ.1) 1
          (fun x => ∑ i, w i x) 0 = {0} := by
      ext y
      simp only [mem_compClass88, Finset.mem_singleton]
      constructor
      · rintro ⟨hy, -⟩
        omega
      · rintro rfl
        exact ⟨by norm_num,
          Relation.ReflTransGen.refl⟩
    rwa [compWeight88, hclass, Finset.sum_singleton] at h
  refine fun x hx => ?_
  have hx0 : x = 0 := by omega
  subst hx0
  have hclass : compClass88 ζ z 1 (w i) 0 = {0} := by
    ext y
    simp only [mem_compClass88, Finset.mem_singleton]
    constructor
    · rintro ⟨hy, -⟩
      omega
    · rintro rfl
      exact ⟨by norm_num, Relation.ReflTransGen.refl⟩
  rw [compWeight88, hclass, Finset.sum_singleton]
  rcases hσcases i with hσ0 | hσ1
  · rw [hσ0]
    exact ⟨0, 1, hp.not_dvd_one, by simp⟩
  · have hwi : w i 0 ≠ 0 := by
      intro h
      rw [h, mul_zero] at hσ1
      exact one_ne_zero hσ1.symm
    set k : ℕ := (Finset.univ.filter
      (fun j => w j 0 ≠ 0)).card with hk
    have hsum : (∑ j, w j 0) = (k : ℚ) * w i 0 := by
      rw [← Finset.sum_filter_of_ne
        (s := Finset.univ) (p := fun j => w j 0 ≠ 0)
        (f := fun j => w j 0)
        (fun j _ hj => hj)]
      rw [Finset.sum_congr rfl (g := fun _ => w i 0)
        (by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ,
            true_and] at hj
          rcases hσcases j with h | h
          · exact absurd h hj
          · have hcard0 : (Fintype.card I : ℚ) ≠ 0 := by
              exact_mod_cast hcardpos.ne'
            exact mul_left_cancel₀ hcard0 (h.trans hσ1.symm))]
      simp [hk, Finset.sum_const, nsmul_eq_mul]
    have hk1 : 1 ≤ k := by
      rw [hk, Finset.one_le_card]
      exact ⟨i, by simp [hwi]⟩
    have hkp : k ≤ p := by
      calc k ≤ Fintype.card (Fin p) := by
            rw [hk, ← Finset.card_univ]
            exact Finset.card_le_card
              (Finset.filter_subset _ _)
        _ = p := Fintype.card_fin p
    exact inLocal_of_mul_nat_le91 hp hk1 hkp
      (hsum ▸ hparentSum)

/- **Common part mask (3.3)**: for `x ∈ supp w_i`,
`y ∈ supp w_j`, `i ≠ j`, part masks at `ζ^{x-y}` are
independent of the part.  87B3 `maskPart_eq87` with fixed
rows (89B2) and coefficient separation over `ℚ⟮ζ⟯`
(83A1 relative basis) discharged. -/
include hp hq hpq hω hωstar hζ part hw hP horth in
theorem maskPart_eq91 {i j : Fin p} (hij : i ≠ j)
    {x y : ℕ} (hx : x < q ^ e) (hy : y < q ^ e)
    (hwx : 0 < w i x) (hwy : 0 < w j y) (β γ : Fin p) :
    maskPart87 part β z ζ ((x : ℤ) - (y : ℤ))
      = maskPart87 part γ z ζ ((x : ℤ) - (y : ℤ)) := by
  classical
  have hζ0 : ζ ≠ 0 := zeta_ne_zero91 hq hζ
  have hstarζ : star ζ = ζ⁻¹ := star_zeta91 hq hζ
  have hfixL : ∀ η : I,
      ∑ ξ : I, ζ ^ ((x : ℤ) * z ξ)
          * proj87B2 ζ z (q ^ e) (w i) ξ η
        = ζ ^ ((x : ℤ) * z η) := by
    intro η
    have h := congrFun (Paqbr89B2.row_fixed_proj89 hζ0
      hstarζ z (w i) (hw i) (hP i).2 hx hwx.ne') η
    simpa [Matrix.vecMul, dotProduct, row87B2] using h
  have hfixR : ∀ ξ : I,
      ∑ η : I, proj87B2 ζ z (q ^ e) (w j) ξ η
          * ζ ^ (-((y : ℤ) * z η))
        = ζ ^ (-((y : ℤ) * z ξ)) := by
    intro ξ
    have hstarP : ∀ a b : I,
        star (proj87B2 ζ z (q ^ e) (w j) a b)
          = proj87B2 ζ z (q ^ e) (w j) b a := by
      intro a b
      have h := congrFun (congrFun (hP j).1 b) a
      simpa [Matrix.conjTranspose_apply] using h
    have h := congrFun (Paqbr89B2.row_fixed_proj89 hζ0
      hstarζ z (w j) (hw j) (hP j).2 hy hwy.ne') ξ
    have h' := congrArg star h
    simp only [Matrix.vecMul, dotProduct, row87B2,
      star_sum, star_mul, hstarP,
      Paqbr87B1.star_zpow_unit hstarζ] at h'
    rw [← h']
  have hθ : IsPrimitiveRoot (ω ^ ((i : ℤ) - (j : ℤ))) p := by
    apply isPrimitiveRoot_zpow_of_not_dvd87 hp hω
    intro hdvd
    obtain ⟨k, hk⟩ := hdvd
    have hilt : (i : ℤ) < p := by exact_mod_cast i.2
    have hjlt : (j : ℤ) < p := by exact_mod_cast j.2
    have hi0 : (0 : ℤ) ≤ i := by positivity
    have hj0 : (0 : ℤ) ≤ j := by positivity
    have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
    apply hij
    apply Fin.ext
    have heq : (i : ℤ) = j := by
      by_cases hk0 : k = 0
      · simp [hk0] at hk
        omega
      · have hge : (p : ℤ) ≤ |(p : ℤ) * k| := by
          rw [abs_mul]
          have h1 : (1 : ℤ) ≤ |k| := by
            have hne : |k| ≠ 0 := abs_ne_zero.mpr hk0
            have hnn := abs_nonneg k
            omega
          have hpp : |(p : ℤ)| = p := abs_of_pos hp0
          nlinarith [abs_nonneg (p : ℤ)]
        have habs : |(p : ℤ) * k| < p := by
          rw [← hk, abs_lt]
          constructor <;> omega
        omega
    exact_mod_cast heq
  have hcop : Nat.Coprime p (q ^ e) :=
    Nat.Coprime.pow_right e
      ((Nat.coprime_primes hp hq).mpr hpq)
  have hindep : LinearIndependent
      (↥(IntermediateField.adjoin ℚ {ζ}))
      (fun t : Fin (p - 1) =>
        (ω ^ ((i : ℤ) - (j : ℤ))) ^ (t : ℕ)) :=
    Paqbr83A1.relative_basis83A1 hp (pow_pos hq.pos e)
      hcop hθ hζ
  set K : IntermediateField ℚ ℂ :=
    IntermediateField.adjoin ℚ {ζ} with hK
  have hmem : ∀ β : Fin p,
      maskPart87 part β z ζ ((x : ℤ) - (y : ℤ)) ∈ K := by
    intro β
    rw [maskPart87]
    apply sum_mem
    intro ξ _
    apply zpow_mem
    exact IntermediateField.subset_adjoin ℚ {ζ} (by simp)
  exact maskPart_eq87 (P := fun i =>
      proj87B2 ζ z (q ^ e) (w i)) (i := i) (j := j)
    (K := K) hp hω hζ0 hωstar part z
    (fun t : ℕ => (t : ℤ)) hij
    (h32_of_horth91 hp hω hωstar part horth i j hij)
    x y hfixL hfixR
    (fun β => ⟨maskPart87 part β z ζ
      ((x : ℤ) - (y : ℤ)), hmem β⟩)
    (fun β => rfl) hindep β γ

/- Part masks sum to the full mask. -/
theorem maskPart_sum91 (δ : ℤ) :
    ∑ β : Fin p, maskPart87 part β z ζ δ
      = mask87B2 ζ z δ := by
  have h := sum_phase_mask87 part z ζ 1 δ 0
  simpa [mask87B2] using h.symm

/- **Multiplicity difference is all-ones**: at a primitive
difference `η = ζ^δ` of order `q^e` (`e ≥ 1`) with equal
part masks, the lift multiplicity vectors of two parts
over each base residue `r < q^{e-1}` differ by a constant
independent of the lift `j < q` (89B2 weighted-mask class
equality applied to the signed part indicator). -/
include hq hζ part in
theorem multDiff_const91 {β γ : Fin p} {δ : ℤ}
    (he : 1 ≤ e)
    (hη : IsPrimitiveRoot (ζ ^ δ) (q ^ e))
    (hmask : maskPart87 part β z ζ δ
      = maskPart87 part γ z ζ δ)
    {r : ℕ} (hr : r < q ^ (e - 1)) :
    ∃ c : ℤ, ∀ j : ℕ, j < q →
      (cntPart91 part z β (q ^ e) (r + j * q ^ (e - 1)) : ℤ)
        - (cntPart91 part z γ (q ^ e)
            (r + j * q ^ (e - 1)) : ℤ) = c := by
  classical
  have hζ0 : ζ ≠ 0 := zeta_ne_zero91 hq hζ
  set a : I → ℚ := fun ξ =>
    (if part ξ = β then 1 else 0)
      - (if part ξ = γ then 1 else 0) with ha
  have hmask0 : ∑ ξ, (a ξ : ℂ) * (ζ ^ δ) ^ (z ξ) = 0 := by
    have hpart : ∀ β' : Fin p,
        ∑ ξ, ((if part ξ = β' then 1 else 0 : ℚ) : ℂ)
            * ζ ^ (δ * z ξ)
          = maskPart87 part β' z ζ δ := by
      intro β'
      rw [maskPart87, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro ξ _
      by_cases h : part ξ = β' <;> simp [h]
    have hsum : ∑ ξ, (a ξ : ℂ) * (ζ ^ δ) ^ (z ξ)
        = maskPart87 part β z ζ δ
          - maskPart87 part γ z ζ δ := by
      rw [← hpart β, ← hpart γ, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro ξ _
      rw [← _root_.zpow_mul]
      simp [ha]
      ring
    rw [hsum, hmask, sub_self]
  have hclass : ∀ j : ℕ,
      ∑ ξ ∈ Finset.univ.filter
          (fun ξ => (z ξ % ((q ^ e : ℕ) : ℤ)).toNat
            = r + j * q ^ (e - 1)), a ξ
        = (cntPart91 part z β (q ^ e)
            (r + j * q ^ (e - 1)) : ℚ)
          - (cntPart91 part z γ (q ^ e)
              (r + j * q ^ (e - 1)) : ℚ) := by
    intro j
    have hone : ∀ β' : Fin p,
        ∑ ξ ∈ Finset.univ.filter
            (fun ξ => (z ξ % ((q ^ e : ℕ) : ℤ)).toNat
              = r + j * q ^ (e - 1)),
            (if part ξ = β' then 1 else 0 : ℚ)
          = (cntPart91 part z β' (q ^ e)
              (r + j * q ^ (e - 1)) : ℚ) := by
      intro β'
      have hfilter : (Finset.univ.filter
            (fun ξ => (z ξ % ((q ^ e : ℕ) : ℤ)).toNat
              = r + j * q ^ (e - 1))).filter
            (fun ξ => part ξ = β')
          = Finset.univ.filter
            (fun ξ => part ξ = β'
              ∧ (z ξ % ((q ^ e : ℕ) : ℤ)).toNat
                = r + j * q ^ (e - 1)) := by
        ext ξ
        simp [and_comm]
      rw [Finset.sum_boole, cntPart91, hfilter]
    rw [Finset.sum_congr rfl (g := fun ξ =>
        (if part ξ = β then 1 else 0 : ℚ)
          - (if part ξ = γ then 1 else 0 : ℚ))
        (fun ξ _ => rfl),
      Finset.sum_sub_distrib, hone β, hone γ]
  refine ⟨(cntPart91 part z β (q ^ e) r : ℤ)
    - (cntPart91 part z γ (q ^ e) r : ℤ), fun j hj => ?_⟩
  have h := Paqbr89B2.weighted_mask_class_eq89 hq he hη
    (zpow_ne_zero δ hζ0) z a hmask0 hr hj hq.pos
  rw [hclass j, hclass 0] at h
  simp only [zero_mul, add_zero] at h
  have h' : ((cntPart91 part z β (q ^ e)
        (r + j * q ^ (e - 1)) : ℤ)
      - (cntPart91 part z γ (q ^ e)
          (r + j * q ^ (e - 1)) : ℤ) : ℚ)
      = ((cntPart91 part z β (q ^ e) r : ℤ)
        - (cntPart91 part z γ (q ^ e) r : ℤ) : ℚ) := by
    push_cast
    linarith [h]
  exact_mod_cast h'

/- Multiplicity difference from an actual cross-child
support pair at primitive difference (Theorem 2 step 2
output for B2/B3). -/
include hp hq hpq hω hωstar hζ part hw hP horth in
theorem multDiff_const_of_support91 {i j : Fin p}
    (hij : i ≠ j) {x y : ℕ} (hx : x < q ^ e)
    (hy : y < q ^ e) (hwx : 0 < w i x) (hwy : 0 < w j y)
    (he : 1 ≤ e)
    (hη : IsPrimitiveRoot (ζ ^ ((x : ℤ) - (y : ℤ)))
      (q ^ e))
    (β γ : Fin p) {r : ℕ} (hr : r < q ^ (e - 1)) :
    ∃ c : ℤ, ∀ t : ℕ, t < q →
      (cntPart91 part z β (q ^ e) (r + t * q ^ (e - 1)) : ℤ)
        - (cntPart91 part z γ (q ^ e)
            (r + t * q ^ (e - 1)) : ℤ) = c :=
  multDiff_const91 hq hζ part he hη
    (maskPart_eq91 hp hq hpq hω hωstar hζ part hw hP horth
      hij hx hy hwx hwy β γ) hr

/- **Common mask zero**: equal lift multiplicities inside
a part whose mask at a primitive difference vanishes
(Theorem 2 Case 1 input: matched groups inside parts). -/
include hq hζ part in
theorem cntPart_eq_of_maskPart_zero91 {β : Fin p} {δ : ℤ}
    (he : 1 ≤ e)
    (hη : IsPrimitiveRoot (ζ ^ δ) (q ^ e))
    (hmask : maskPart87 part β z ζ δ = 0)
    {r : ℕ} (hr : r < q ^ (e - 1))
    {j : ℕ} (hj : j < q) :
    cntPart91 part z β (q ^ e) (r + j * q ^ (e - 1))
      = cntPart91 part z β (q ^ e) r := by
  classical
  have hζ0 : ζ ≠ 0 := zeta_ne_zero91 hq hζ
  set a : I → ℚ := fun ξ =>
    if part ξ = β then 1 else 0 with ha
  have hmask0 : ∑ ξ, (a ξ : ℂ) * (ζ ^ δ) ^ (z ξ) = 0 := by
    have hsum : ∑ ξ, (a ξ : ℂ) * (ζ ^ δ) ^ (z ξ)
        = maskPart87 part β z ζ δ := by
      rw [maskPart87, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro ξ _
      rw [← _root_.zpow_mul]
      by_cases h : part ξ = β <;> simp [ha, h]
    rw [hsum, hmask]
  have hclass : ∀ j : ℕ,
      ∑ ξ ∈ Finset.univ.filter
          (fun ξ => (z ξ % ((q ^ e : ℕ) : ℤ)).toNat
            = r + j * q ^ (e - 1)), a ξ
        = (cntPart91 part z β (q ^ e)
            (r + j * q ^ (e - 1)) : ℚ) := by
    intro j
    have hfilter : (Finset.univ.filter
          (fun ξ => (z ξ % ((q ^ e : ℕ) : ℤ)).toNat
            = r + j * q ^ (e - 1))).filter
          (fun ξ => part ξ = β)
        = Finset.univ.filter
          (fun ξ => part ξ = β
            ∧ (z ξ % ((q ^ e : ℕ) : ℤ)).toNat
              = r + j * q ^ (e - 1)) := by
      ext ξ
      simp [and_comm]
    show (∑ ξ ∈ Finset.univ.filter
          (fun ξ => (z ξ % ((q ^ e : ℕ) : ℤ)).toNat
            = r + j * q ^ (e - 1)),
          (if part ξ = β then 1 else 0 : ℚ)) = _
    rw [Finset.sum_boole, cntPart91, hfilter]
  have h := Paqbr89B2.weighted_mask_class_eq89 hq he hη
    (zpow_ne_zero δ hζ0) z a hmask0 hr hj hq.pos
  rw [hclass j, hclass 0] at h
  simp only [zero_mul, add_zero] at h
  exact_mod_cast h


/- Regression (abstract true calls): step 1 assembled and
sublist forms. -/
include hp hq hpq hω hωstar hζ part hw hP horth hH hβ0
  hparent in
theorem regression91_abstract
    (hzero : ∃ i0, proj87B2 ζ z (q ^ e) (w i0) = 0)
    (h31 : ∀ i, RdSupp88 p d ζ
        (fun ξ : {ξ // part ξ = β0} => z ξ.1) (q ^ e) (w i)
      → RdSupp88 p d ζ z (q ^ e) (w i))
    (i : Fin p) :
    RdSupp88 p (d + 1) ζ z (q ^ e) (w i)
      ∧ RdSupp88 p d ζ
          (fun ξ : {ξ // part ξ = β0} => z ξ.1) (q ^ e)
          (w i) :=
  ⟨rdSupp_full_of_zero91 hp hq hpq hω hωstar hζ part hw
      hP horth hH hβ0 hparent hzero h31 i,
    rdSupp_sublist_of_zero91 hp hq hpq hω hωstar hζ part
      hw hP horth hH hβ0 hparent hzero i⟩

end Family




/-- Regression (concrete `p = 2`, `q = 3`, `e = 0` model):
`I = Fin 2`, `part = id`, `z = 0`, `ω = -1`, `ζ = 1`,
`w_i(0) = 1/2` for both children, so `P_i = (1/2) J`,
dephased children orthogonal, parent `R_0` on `F_0`.
True calls of `zero_exp91` and `maskPart_eq91`. -/
theorem regression91 :
    RdSupp88 2 1 (1 : ℂ) (fun _ : Fin 2 => 0) (3 ^ 0)
        (fun x => if x = 0 then (1 : ℚ) / 2 else 0)
      ∧ maskPart87 (fun ξ : Fin 2 => ξ) 0
          (fun _ : Fin 2 => 0) (1 : ℂ) 0
        = maskPart87 (fun ξ : Fin 2 => ξ) 1
            (fun _ : Fin 2 => 0) (1 : ℂ) 0 := by
  classical
  set w91 : Fin 2 → ℕ → ℚ :=
    fun _ x => if x = 0 then (1 : ℚ) / 2 else 0 with hw91
  have hentry : ∀ (i : Fin 2) (ξ η : Fin 2),
      proj87B2 (1 : ℂ) (fun _ : Fin 2 => 0) 1 (w91 i) ξ η
        = 1 / 2 := by
    intro i ξ η
    simp [proj87B2_apply, hw91]
  have hP91 : ∀ i : Fin 2, IsProj87
      (proj87B2 (1 : ℂ) (fun _ : Fin 2 => 0) 1 (w91 i)) := by
    intro i
    constructor
    · ext ξ η
      simp [Matrix.conjTranspose_apply, hentry]
    · ext ξ η
      simp [Matrix.mul_apply, hentry]
  have hparent91 : RdSupp88 2 0 (1 : ℂ)
      (fun ξ : {ξ : Fin 2 // (fun ξ : Fin 2 => ξ) ξ = 0} =>
        (fun _ => 0) ξ.1) (3 ^ 0)
      (fun x => ∑ i, w91 i x) := by
    refine fun x hx => ?_
    have hx0 : x = 0 := by
      simp at hx
      omega
    subst hx0
    have hclass : compClass88 (1 : ℂ)
          (fun ξ : {ξ : Fin 2 //
            (fun ξ : Fin 2 => ξ) ξ = 0} => (fun _ => 0) ξ.1)
          (3 ^ 0) (fun x => ∑ i, w91 i x) 0 = {0} := by
      ext y
      simp only [mem_compClass88, Finset.mem_singleton]
      constructor
      · rintro ⟨hy, -⟩
        simp at hy
        omega
      · rintro rfl
        exact ⟨by norm_num, Relation.ReflTransGen.refl⟩
    rw [compWeight88, hclass, Finset.sum_singleton]
    refine ⟨1, 1, by norm_num, ?_⟩
    simp [hw91]
  have horth91 : ∀ i j : Fin 2, i ≠ j →
      conjPhase87 (omegaPhase87 (-1 : ℂ) i
          (fun ξ : Fin 2 => ξ))
          (proj87B2 (1 : ℂ) (fun _ : Fin 2 => 0) 1 (w91 i))
        * conjPhase87 (omegaPhase87 (-1 : ℂ) j
            (fun ξ : Fin 2 => ξ))
            (proj87B2 (1 : ℂ) (fun _ : Fin 2 => 0) 1
              (w91 j)) = 0 := by
    intro i j hij
    ext ξ η
    fin_cases i <;> fin_cases j <;> fin_cases ξ <;>
      fin_cases η <;>
      simp_all [Matrix.mul_apply, conjPhase_entry87,
        omegaPhase87,
        Finset.sum_fin_eq_sum_range,
        Finset.sum_range_succ]
  constructor
  · exact zero_exp91 (p := 2) (q := 3) (e := 0) (d := 0)
      (ζ := 1) (part := fun ξ : Fin 2 => ξ)
      (z := fun _ : Fin 2 => 0) (w := w91) (β0 := 0)
      (by norm_num) (by norm_num) hP91 ⟨0, rfl⟩ hparent91
      rfl 0
  · have h := maskPart_eq91 (p := 2) (q := 3) (e := 0)
      (ω := -1) (ζ := 1) (part := fun ξ : Fin 2 => ξ)
      (z := fun _ : Fin 2 => 0) (w := w91)
      (by norm_num) (by norm_num) (by norm_num)
      (by
        refine ⟨by norm_num, ?_⟩
        intro l hl
        by_contra hcon
        have hodd : Odd l := Nat.not_even_iff_odd.mp
          (fun hev => hcon (even_iff_two_dvd.mp hev))
        rw [hodd.neg_one_pow] at hl
        norm_num at hl)
      (by simp only [map_neg, map_one]; norm_num)
      (by norm_num)
      (fun i x => by
        by_cases hx : x = 0 <;> simp [hw91, hx])
      hP91 horth91 (i := 0) (j := 1) (by norm_num)
      (x := 0) (y := 0) (by norm_num) (by norm_num)
      (by simp only [hw91]; norm_num)
      (by simp only [hw91]; norm_num) 0 1
    simpa using h

#check @rdSupp_sublist_of_zero91
#check @rdSupp_full_of_zero_of_saturated91
#check @rdSupp_full_of_zero_of_parts_eq91
#check @rdSupp_full_of_zero91
#check @zero_exp91
#check @maskPart_eq91
#check @multDiff_const91
#check @multDiff_const_of_support91
#check @cntPart_eq_of_maskPart_zero91
#check @regression91

#print axioms rdSupp_sublist_of_zero91
#print axioms rdSupp_full_of_zero_of_saturated91
#print axioms rdSupp_full_of_zero_of_parts_eq91
#print axioms rdSupp_full_of_zero91
#print axioms zero_exp91
#print axioms maskPart_eq91
#print axioms multDiff_const91
#print axioms multDiff_const_of_support91
#print axioms cntPart_eq_of_maskPart_zero91
#print axioms regression91

end Paqbr91B1
