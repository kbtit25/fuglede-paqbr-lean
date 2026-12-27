module

public import Mathlib
public import PaqBRC.PaqbrBatch89B1
public import PaqBRC.PaqbrBatch89B2
public import PaqBRC.PaqbrBatch89B3

@[expose] public section

namespace Paqbr90B1

open Finset Matrix
open Paqbr87B2 Paqbr88B2 Paqbr89B2

attribute [local instance] Classical.propDecidable

/-!
# Batch90 B1: Song–Wang Lemma 2.5 `J_{j,c}` fixed-row assembly
(arXiv:2611.38476v1, §2.5, eq. (2.8) shape as recorded in
87B2/88B2/89B2)

Actual weighted data throughout: indexed frequency list
`z : I → ℤ` (repetitions allowed), nonnegative rational weights
`w` on representatives of `Z_{q^b}`, `ζ` a primitive `q^b`-th
root, and the actual weighted projection
`Paqbr87B2.proj87B2 ζ z (q^b) w` assumed orthogonal
(`Pᴴ = P`, `P * P = P`) where stated.  No `σ ∈ R_v` /
`InLocal` hypothesis is assumed for the assembly, class-sum or
saturation conclusions; the single `InLocal` corollary at the
end is labelled conditional and is not used upstream.

Source check note: the arXiv abstract page for 2611.38476v1 was
re-read 2026-12-27; the HTML/PDF full-text links returned only
the abstract page in this session, so the Lemma 2.5 statement
below follows the (2.8) shape recorded verbatim in the
87B2/88B2/89B2 module headers (classes `J_{j,c}`, splitting
into the `J_e` lifts, coefficient comparison in
`1, η, …, η^{q-1}` over `ℚ(ζ_{q^{ℓ-1}})`, final fiber
saturation by (2.7)), not a fresh full-text transcription.
No paper correction is asserted.

Contents (each an actual theorem below):
1. `J90 z m c`: the class `{ξ : z_ξ ≡ c (mod m)}`, its
   partition into the `q` lifts at level `q·m`, and class sums.
2. **Assembly of fixed rows over a progression**: if every
   support row `u_{a₀ + t·q^{b-j}}` (`t < q^j`) is present
   (`w ≠ 0`), their character-weighted sum is exactly
   `q^j` times the restriction of `u_{a₀}` to `J_{j,c}`, hence
   fixed by `P`.  This is the `J_{j,c}` row assembly: fixed
   rows in, class row out, no block hypothesis.
3. **Block-diagonal restriction**: if `P` is block diagonal
   across the classes modulo `q^j` (the Case-2 `B_st`-diagonal
   shape, stated literally), the restriction of any fixed
   support row `u_x` to `J_{j,c}` is fixed.
4. **Coefficient-comparison class sums** (89B2
   `weighted_mask_class_eq89` in `J90` notation): a vanishing
   weighted mask at a primitive `q^ℓ`-th root forces equal
   class sums over the lifts `J_{ℓ, r+j·q^{ℓ-1}}`, the parent
   class sum is `q` times each lift, and for unit weights the
   lift multiplicities are equal with parent count `q` times
   each lift count.
5. **Fiber saturation**: a fixed restriction row at level
   `q^b` on a nonempty class `J_{b,c}` forces the literal
   saturation `(cnt87B2 z (q^b) c : ℚ) · total87B2 (q^b) w = 1`,
   exactly the saturated-base input of 89B2
   `lemma24_component_formula89`.  Corollary: component
   weights `σ / q^r` (and, conditionally, their `InLocal`
   membership) for B2/integration consumption.

Residual (exact, see footer): deriving, in Theorem 2 Case 2,
either the progression-support hypothesis of (2) or the
block-diagonal hypothesis of (3) at the fiber level from the
`B_st`-diagonal data, and the `ℓ = 1` coefficient-comparison
finish (where 89B2 gives equality of coefficients, not
vanishing), are NOT proved here.  What is proved is the
assembly/class-sum/saturation body those inputs feed.
-/

/-! ## 1. The classes `J_{j,c}` and their lifts -/

/-- The class `J_{j,c} = {ξ : z_ξ ≡ c (mod m)}` at level
`m = q^j` (paper §2.5), as a finset of indices.  The residue
is taken in `range m`, matching `cnt87B2`. -/
noncomputable def J90 {I : Type*} [Fintype I] [DecidableEq I]
    (z : I → ℤ) (m c : ℕ) : Finset I :=
  univ.filter (fun ξ => (z ξ % (m : ℤ)).toNat = c)

theorem mem_J90 {I : Type*} [Fintype I] [DecidableEq I]
    {z : I → ℤ} {m c : ℕ} {ξ : I} :
    ξ ∈ J90 z m c ↔ (z ξ % (m : ℤ)).toNat = c := by
  simp [J90]

/-- Cardinality of `J90` is the multiplicity `cnt87B2`. -/
theorem card_J90 {I : Type*} [Fintype I] [DecidableEq I]
    (z : I → ℤ) (m c : ℕ) :
    (J90 z m c).card = cnt87B2 z m c := rfl

/-- Class sum of rational weights `a` over `J90 z m c`. -/
noncomputable def classSum90 {I : Type*} [Fintype I]
    [DecidableEq I] (z : I → ℤ) (m c : ℕ) (a : I → ℚ) : ℚ :=
  ∑ ξ ∈ J90 z m c, a ξ

/-- Residue reduction: for `0 < q`, `0 < m`, the residue of
`z_ξ` modulo `q·m` reduces modulo `m` to the residue modulo
`m`. -/
theorem res_mod_mul90 {z : ℤ} {q m : ℕ} (hq : 0 < q)
    (hm : 0 < m) :
    ((z % ((q * m : ℕ) : ℤ)).toNat) % m
      = (z % (m : ℤ)).toNat := by
  have hqm : ((q * m : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos hq hm).ne'
  have hm' : ((m : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have hr : (((z % ((q * m : ℕ) : ℤ)).toNat : ℕ) : ℤ)
      = z % ((q * m : ℕ) : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hqm)
  have hcast : ((((z % ((q * m : ℕ) : ℤ)).toNat % m : ℕ)) : ℤ)
      = (((z % (m : ℤ)).toNat : ℕ) : ℤ) := by
    rw [Int.natCast_mod, hr, Int.toNat_of_nonneg
      (Int.emod_nonneg _ hm'),
      Int.emod_emod_of_dvd z (by
        use (q : ℤ); push_cast; ring)]
  exact_mod_cast hcast

/-- **Lift partition**: for `c < m`, the class `J90 z m c` is
the disjoint union of its `q` lifts
`J90 z (q·m) (c + j·m)`, `j < q`.  Stated as a finset
equality with the lifts indexed by `range q`. -/
theorem J90_eq_biUnion_lifts {I : Type*} [Fintype I]
    [DecidableEq I] (z : I → ℤ) {q m c : ℕ} (hq : 0 < q) (hm : 0 < m)
    (hc : c < m) :
    J90 z m c
      = (range q).biUnion (fun j => J90 z (q * m) (c + j * m)) := by
  ext ξ
  simp only [mem_J90, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · intro hξ
    set r : ℕ := (z ξ % ((q * m : ℕ) : ℤ)).toNat with hr
    have hrlt : r < q * m := by
      have h1 : z ξ % ((q * m : ℕ) : ℤ) < ((q * m : ℕ) : ℤ) :=
        Int.emod_lt_of_pos _ (by
          exact_mod_cast Nat.mul_pos (by omega : 0 < q) hm)
      have h2 := Int.emod_nonneg (z ξ)
        (by exact_mod_cast (Nat.mul_pos hq hm).ne' :
          ((q * m : ℕ) : ℤ) ≠ 0)
      have hr_eq : ((r : ℕ) : ℤ) = z ξ % ((q * m : ℕ) : ℤ) :=
        Int.toNat_of_nonneg h2
      omega
    have hrmod : r % m = c := by
      rw [hr, res_mod_mul90 hq hm, hξ]
    refine ⟨r / m, ?_, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul hm]
      omega
    · have hdecomp : r = c + (r / m) * m := by
        have h := Nat.mod_add_div r m
        rw [hrmod] at h
        have hcomm : (r / m) * m = m * (r / m) := Nat.mul_comm _ _
        omega
      rw [← hdecomp]
  · rintro ⟨j, hj, hξ⟩
    have h := res_mod_mul90 (z := z ξ) (q := q) (m := m) hq hm
    rw [hξ] at h
    have hmod : (c + j * m) % m = c := by
      rw [Nat.mul_comm j m, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hc]
    rw [hmod] at h
    exact h.symm

/-- Class sum over the parent class is the sum of the lift
class sums. -/
theorem classSum90_parent_eq_sum_lifts {I : Type*} [Fintype I]
    [DecidableEq I] (z : I → ℤ) {q m c : ℕ} (hq : 0 < q) (hm : 0 < m)
    (hc : c < m) (a : I → ℚ) :
    classSum90 z m c a
      = ∑ j ∈ range q, classSum90 z (q * m) (c + j * m) a := by
  rw [classSum90, J90_eq_biUnion_lifts z hq hm hc,
    Finset.sum_biUnion]
  · rfl
  · intro j _ j' _ hjj
    apply Finset.disjoint_left.mpr
    intro ξ hξ hξ'
    rw [mem_J90] at hξ hξ'
    apply hjj
    have h : c + j * m = c + j' * m := hξ ▸ hξ'
    have : j * m = j' * m := by omega
    exact Nat.eq_of_mul_eq_mul_right hm this

/-! ## 2. Assembly of fixed rows over a progression into `J_{j,c}` -/

/-- `vecMul` of a finite linear combination of rows. -/
theorem vecMul_sum_smul90 {I : Type*} [Fintype I] {κ : Type*}
    (s : Finset κ) (coeff : κ → ℂ) (v : κ → I → ℂ)
    (P : Matrix I I ℂ) :
    Matrix.vecMul (∑ t ∈ s, coeff t • v t) P
      = ∑ t ∈ s, coeff t • Matrix.vecMul (v t) P := by
  funext η
  simp only [Matrix.vecMul, dotProduct, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro ξ _
  ring

/-- **Progression assembly, entry form** (Lemma 2.5 `J_{j,c}`
assembly): for `j ≤ b`, `c < q^j`, `ω = ζ^{q^{b-j}}` a
primitive `q^j`-th root, the character-weighted sum of the
support rows `u_{a₀ + t·q^{b-j}}`, `t < q^j`, is exactly
`q^j` times the restriction of `u_{a₀}` to the class
`J_{j,c}`.  Pure character orthogonality; no projection
hypothesis. -/
theorem assembly_row_eq90 {I : Type*} [Fintype I] [DecidableEq I]
    {q b j : ℕ} (hq : q.Prime) (hj : j ≤ b)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (q ^ b)) (hζ0 : ζ ≠ 0)
    (z : I → ℤ) (a₀ c : ℕ) (hc : c < q ^ j) :
    (∑ t ∈ range (q ^ j),
        ((ζ ^ (q ^ (b - j))) ^ (-((t : ℤ) * c)) : ℂ)
          • row87B2 ζ z ((a₀ + t * q ^ (b - j) : ℕ) : ℤ))
      = (q ^ j : ℂ)
          • restrictRow88 (J90 z (q ^ j) c)
              (row87B2 ζ z (a₀ : ℤ)) := by
  set ω : ℂ := ζ ^ (q ^ (b - j)) with hωdef
  have hω : IsPrimitiveRoot ω (q ^ j) := by
    have h := hζ.pow_of_dvd (p := q ^ (b - j))
      (pow_pos hq.pos _).ne' (pow_dvd_pow q (by omega))
    have hdiv : q ^ b / q ^ (b - j) = q ^ j := by
      have : q ^ (b - j) * q ^ j = q ^ b := by
        rw [← pow_add]
        congr 1
        omega
      rw [← this, Nat.mul_div_cancel_left _ (pow_pos hq.pos _)]
    rwa [hdiv] at h
  have hω0 : ω ≠ 0 := pow_ne_zero _ hζ0
  funext ξ
  set r : ℕ := (z ξ % ((q ^ j : ℕ) : ℤ)).toNat with hrdef
  have hrlt : r < q ^ j := by
    have hpos : 0 < q ^ j := pow_pos hq.pos _
    have h1 : z ξ % ((q ^ j : ℕ) : ℤ) < ((q ^ j : ℕ) : ℤ) :=
      Int.emod_lt_of_pos _ (by exact_mod_cast hpos)
    have h2 := Int.emod_nonneg (z ξ)
      (by exact_mod_cast hpos.ne' : ((q ^ j : ℕ) : ℤ) ≠ 0)
    have hr_eq : ((r : ℕ) : ℤ) = z ξ % ((q ^ j : ℕ) : ℤ) :=
      Int.toNat_of_nonneg h2
    omega
  have hterm : ∀ t : ℕ,
      ((ζ ^ (q ^ (b - j))) ^ (-((t : ℤ) * c)) : ℂ)
          * row87B2 ζ z ((a₀ + t * q ^ (b - j) : ℕ) : ℤ) ξ
        = ζ ^ ((a₀ : ℤ) * z ξ)
            * ω ^ ((t : ℤ) * ((r : ℤ) - c)) := by
    intro t
    have hdecomp : z ξ = ((q ^ j : ℕ) : ℤ) * (z ξ / ((q ^ j : ℕ) : ℤ))
        + (r : ℤ) := by
      rw [hrdef, Int.toNat_of_nonneg (Int.emod_nonneg _
        (by exact_mod_cast (pow_pos hq.pos j).ne' :
          ((q ^ j : ℕ) : ℤ) ≠ 0))]
      have h := Int.ediv_mul_add_emod (z ξ) ((q ^ j : ℕ) : ℤ)
      linear_combination -h
    have hωpow : ω ^ ((t : ℤ) * (z ξ - c))
        = ω ^ ((t : ℤ) * ((r : ℤ) - c)) := by
      have hexp : (t : ℤ) * (z ξ - c)
          = (t : ℤ) * ((r : ℤ) - c)
            + ((q ^ j : ℕ) : ℤ)
              * ((t : ℤ) * (z ξ / ((q ^ j : ℕ) : ℤ))) := by
        linear_combination (t : ℤ) * hdecomp
      have hone : ω ^ (((q ^ j : ℕ) : ℤ)
            * ((t : ℤ) * (z ξ / ((q ^ j : ℕ) : ℤ)))) = 1 := by
        rw [_root_.zpow_mul,
          show ω ^ ((q ^ j : ℕ) : ℤ) = 1 by
            rw [zpow_natCast]; exact hω.pow_eq_one,
          _root_.one_zpow]
      rw [hexp, zpow_add₀ hω0, hone, mul_one]
    have hrow : row87B2 ζ z ((a₀ + t * q ^ (b - j) : ℕ) : ℤ) ξ
        = ζ ^ ((a₀ : ℤ) * z ξ) * ω ^ ((t : ℤ) * z ξ) := by
      simp only [row87B2]
      have hexp : ((a₀ + t * q ^ (b - j) : ℕ) : ℤ) * z ξ
          = (a₀ : ℤ) * z ξ
            + (q ^ (b - j) : ℕ) * ((t : ℤ) * z ξ) := by
        push_cast
        ring
      rw [hexp, zpow_add₀ hζ0]
      congr 1
      rw [hωdef, ← zpow_natCast, ← _root_.zpow_mul]
    rw [hrow]
    have hcoeff : ((ζ ^ (q ^ (b - j))) ^ (-((t : ℤ) * c)) : ℂ)
        = ω ^ (-((t : ℤ) * c)) := rfl
    rw [hcoeff, ← hωpow]
    have hprod : ω ^ (-((t : ℤ) * c)) * ω ^ ((t : ℤ) * z ξ)
        = ω ^ ((t : ℤ) * (z ξ - c)) := by
      rw [← zpow_add₀ hω0]
      congr 1
      ring
    calc ω ^ (-((t : ℤ) * c))
          * (ζ ^ ((a₀ : ℤ) * z ξ) * ω ^ ((t : ℤ) * z ξ))
        = ζ ^ ((a₀ : ℤ) * z ξ)
            * (ω ^ (-((t : ℤ) * c)) * ω ^ ((t : ℤ) * z ξ)) := by
          ring
      _ = ζ ^ ((a₀ : ℤ) * z ξ) * ω ^ ((t : ℤ) * (z ξ - c)) := by
          rw [hprod]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl (fun t _ => hterm t), ← Finset.mul_sum,
    Paqbr82B1.orth_sum hω hrlt hc]
  by_cases hrc : r = c
  · rw [ite_eq_left hrc]
    have hmem : ξ ∈ J90 z (q ^ j) c := mem_J90.mpr hrc
    simp [restrictRow88, hmem, row87B2, mul_comm]
  · rw [ite_eq_right hrc, mul_zero]
    have hmem : ξ ∉ J90 z (q ^ j) c := by
      rw [mem_J90]
      exact hrc
    simp [restrictRow88, hmem]

/-- **Progression assembly, fixed-row form**: if moreover
every progression point `a₀ + t·q^{b-j}` (`t < q^j`) lies in
the support of `w` and `P(F,w)` is an orthogonal projection,
then the restriction of `u_{a₀}` to `J_{j,c}` is fixed by
`P`.  The assembled row is a linear combination of fixed
support rows (89B2 `row_fixed_proj89`), and the scalar
`q^j ≠ 0` cancels. -/
theorem restrict_row_fixed_of_progression90 {I : Type*}
    [Fintype I] [DecidableEq I] {q b j : ℕ} (hq : q.Prime)
    (hj : j ≤ b) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (q ^ b))
    (hζ0 : ζ ≠ 0) (hstar : star ζ = ζ⁻¹) (z : I → ℤ)
    (w : ℕ → ℚ) (hw : ∀ x, 0 ≤ w x)
    (hP : proj87B2 ζ z (q ^ b) w * proj87B2 ζ z (q ^ b) w
      = proj87B2 ζ z (q ^ b) w)
    (a₀ c : ℕ) (hc : c < q ^ j)
    (hsupp : ∀ t : ℕ, t < q ^ j →
      a₀ + t * q ^ (b - j) < q ^ b
        ∧ w (a₀ + t * q ^ (b - j)) ≠ 0) :
    Matrix.vecMul
        (restrictRow88 (J90 z (q ^ j) c) (row87B2 ζ z (a₀ : ℤ)))
        (proj87B2 ζ z (q ^ b) w)
      = restrictRow88 (J90 z (q ^ j) c)
          (row87B2 ζ z (a₀ : ℤ)) := by
  have hassembled :
      Matrix.vecMul
          (∑ t ∈ range (q ^ j),
            ((ζ ^ (q ^ (b - j))) ^ (-((t : ℤ) * c)) : ℂ)
              • row87B2 ζ z ((a₀ + t * q ^ (b - j) : ℕ) : ℤ))
          (proj87B2 ζ z (q ^ b) w)
        = ∑ t ∈ range (q ^ j),
            ((ζ ^ (q ^ (b - j))) ^ (-((t : ℤ) * c)) : ℂ)
              • row87B2 ζ z ((a₀ + t * q ^ (b - j) : ℕ) : ℤ) := by
    rw [vecMul_sum_smul90]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    obtain ⟨hlt, hwne⟩ := hsupp t ht
    rw [row_fixed_proj89 hζ0 hstar z w hw hP hlt hwne]
  rw [assembly_row_eq90 hq hj hζ hζ0 z a₀ c hc] at hassembled
  have hqj : (q : ℂ) ^ j ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast hq.ne_zero)
  have hvec : Matrix.vecMul
        ((q ^ j : ℂ) • restrictRow88 (J90 z (q ^ j) c)
          (row87B2 ζ z (a₀ : ℤ)))
        (proj87B2 ζ z (q ^ b) w)
      = (q ^ j : ℂ) • Matrix.vecMul
          (restrictRow88 (J90 z (q ^ j) c)
            (row87B2 ζ z (a₀ : ℤ)))
          (proj87B2 ζ z (q ^ b) w) := by
    have h := vecMul_sum_smul90 (s := {0}) (κ := ℕ)
      (coeff := fun _ => (q ^ j : ℂ))
      (v := fun _ => restrictRow88 (J90 z (q ^ j) c)
        (row87B2 ζ z (a₀ : ℤ)))
      (P := proj87B2 ζ z (q ^ b) w)
    simpa using h
  rw [hvec] at hassembled
  funext η
  have hη := congrFun hassembled η
  simp only [Pi.smul_apply, smul_eq_mul] at hη
  exact mul_left_cancel₀ hqj hη


/-! ## 3. Block-diagonal restriction to `J_{j,c}` -/

/-- **Block-diagonal restriction** (Lemma 2.5 split, Case-2
shape): if `P(F,w)` is an orthogonal projection, block
diagonal across the classes modulo `q^j` (literal entry
vanishing `P_{ξη} = 0` whenever `z_ξ ≢ z_η (mod q^j)`), and
`x ∈ supp w`, then the restriction of the fixed support row
`u_x` to `J_{j,c}` is fixed by `P`.  Via 88B2
`fixed_restrict_of_blockDiag88` with part = residue mod
`q^j`. -/
theorem restrict_row_fixed_of_blockDiag90 {I : Type*}
    [Fintype I] [DecidableEq I] {q b j : ℕ} (hq : q.Prime)
    {ζ : ℂ} (hζ0 : ζ ≠ 0) (hstar : star ζ = ζ⁻¹) (z : I → ℤ)
    (w : ℕ → ℚ) (hw : ∀ x, 0 ≤ w x)
    (hP : proj87B2 ζ z (q ^ b) w * proj87B2 ζ z (q ^ b) w
      = proj87B2 ζ z (q ^ b) w)
    (hblock : ∀ ξ η : I,
      (z ξ % ((q ^ j : ℕ) : ℤ)).toNat
          ≠ (z η % ((q ^ j : ℕ) : ℤ)).toNat →
        proj87B2 ζ z (q ^ b) w ξ η = 0)
    {x c : ℕ} (hx : x < q ^ b) (hwx : w x ≠ 0) (hc : c < q ^ j) :
    Matrix.vecMul
        (restrictRow88 (J90 z (q ^ j) c) (row87B2 ζ z (x : ℤ)))
        (proj87B2 ζ z (q ^ b) w)
      = restrictRow88 (J90 z (q ^ j) c)
          (row87B2 ζ z (x : ℤ)) := by
  have hpos : 0 < q ^ j := pow_pos hq.pos _
  set part : I → Fin (q ^ j) := fun ξ =>
    ⟨(z ξ % ((q ^ j : ℕ) : ℤ)).toNat, by
      have h1 : z ξ % ((q ^ j : ℕ) : ℤ) < ((q ^ j : ℕ) : ℤ) :=
        Int.emod_lt_of_pos _ (by exact_mod_cast hpos)
      have h2 := Int.emod_nonneg (z ξ)
        (by exact_mod_cast hpos.ne' : ((q ^ j : ℕ) : ℤ) ≠ 0)
      have hr_eq : (((z ξ % ((q ^ j : ℕ) : ℤ)).toNat : ℕ) : ℤ)
          = z ξ % ((q ^ j : ℕ) : ℤ) := Int.toNat_of_nonneg h2
      omega⟩ with hpart
  have hbd : Paqbr87B3.BlockDiag87 part
      (proj87B2 ζ z (q ^ b) w) := by
    intro ξ η hξη
    apply hblock
    intro hres
    apply hξη
    exact Fin.ext hres
  have hfix := fixed_restrict_of_blockDiag88 part
    (proj_conjTranspose89 hζ0 hstar z (q ^ b) w) hP hbd
    (row_fixed_proj89 hζ0 hstar z w hw hP hx hwx) ⟨c, hc⟩
  have hfilter : univ.filter (fun ξ => part ξ = ⟨c, hc⟩)
      = J90 z (q ^ j) c := by
    ext ξ
    simp [hpart, mem_J90, Fin.ext_iff]
  rwa [hfilter] at hfix

/-! ## 4. Coefficient-comparison class sums over the lifts -/

/-- **Lift class sums are equal** (Lemma 2.5 coefficient
comparison, 89B2 `weighted_mask_class_eq89`, in `J90`
notation): rational weights `a` on the frequency list with
vanishing weighted mask `∑_ξ a_ξ ζ^{z_ξ} = 0` at a primitive
`q^ℓ`-th root (`ℓ ≥ 1`) have equal class sums over the lifts
`J_{ℓ, r+j·q^{ℓ-1}}` of the parent class `J_{ℓ-1, r}`, for
all `j, j' < q`. -/
theorem classSum90_lifts_eq {I : Type*} [Fintype I]
    [DecidableEq I] {q ℓ : ℕ} (hq : q.Prime) (hℓ : 1 ≤ ℓ)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (q ^ ℓ)) (hζ0 : ζ ≠ 0)
    (z : I → ℤ) (a : I → ℚ)
    (hmask : ∑ ξ, (a ξ : ℂ) * ζ ^ (z ξ) = 0)
    {r j j' : ℕ} (hr : r < q ^ (ℓ - 1)) (hj : j < q)
    (hj' : j' < q) :
    classSum90 z (q ^ ℓ) (r + j * q ^ (ℓ - 1)) a
      = classSum90 z (q ^ ℓ) (r + j' * q ^ (ℓ - 1)) a :=
  weighted_mask_class_eq89 hq hℓ hζ hζ0 z a hmask hr hj hj'

/-- **Parent class sum is `q` times each lift** under the
same vanishing-mask hypothesis: the coefficient comparison
splits `J_{ℓ-1, r}` into `q` lifts of equal class sum. -/
theorem classSum90_parent_eq_q_mul_lift {I : Type*} [Fintype I]
    [DecidableEq I] {q ℓ : ℕ} (hq : q.Prime) (hℓ : 1 ≤ ℓ)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (q ^ ℓ)) (hζ0 : ζ ≠ 0)
    (z : I → ℤ) (a : I → ℚ)
    (hmask : ∑ ξ, (a ξ : ℂ) * ζ ^ (z ξ) = 0)
    {r j : ℕ} (hr : r < q ^ (ℓ - 1)) (hj : j < q) :
    classSum90 z (q ^ (ℓ - 1)) r a
      = q * classSum90 z (q ^ ℓ) (r + j * q ^ (ℓ - 1)) a := by
  have hqm : q * q ^ (ℓ - 1) = q ^ ℓ := by
    rw [← pow_succ']
    congr 1
    omega
  have hparent := classSum90_parent_eq_sum_lifts z hq.pos
    (pow_pos hq.pos _) hr a
  rw [hqm] at hparent
  rw [hparent, Finset.sum_congr rfl (g := fun _ =>
      classSum90 z (q ^ ℓ) (r + j * q ^ (ℓ - 1)) a) (by
    intro j' hj'
    rw [Finset.mem_range] at hj'
    exact classSum90_lifts_eq hq hℓ hζ hζ0 z a hmask hr hj' hj),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Lift multiplicities are equal** (unit weights): a
vanishing mask `M_F(ζ) = 0` at a primitive `q^ℓ`-th root
forces equal multiplicities over the lifts, and the parent
multiplicity is `q` times each lift multiplicity.  This is
the matched-group count input for B2. -/
theorem cnt90_lifts_eq_of_mask {I : Type*} [Fintype I]
    [DecidableEq I] {q ℓ : ℕ} (hq : q.Prime) (hℓ : 1 ≤ ℓ)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (q ^ ℓ)) (hζ0 : ζ ≠ 0)
    (z : I → ℤ) (hmask : mask87B2 ζ z 1 = 0)
    {r j j' : ℕ} (hr : r < q ^ (ℓ - 1)) (hj : j < q)
    (hj' : j' < q) :
    cnt87B2 z (q ^ ℓ) (r + j * q ^ (ℓ - 1))
        = cnt87B2 z (q ^ ℓ) (r + j' * q ^ (ℓ - 1))
      ∧ cnt87B2 z (q ^ (ℓ - 1)) r
        = q * cnt87B2 z (q ^ ℓ) (r + j * q ^ (ℓ - 1)) := by
  have hmask' : ∑ ξ, ((fun _ => (1 : ℚ)) ξ : ℂ) * ζ ^ (z ξ)
      = 0 := by
    simpa [mask87B2] using hmask
  have hsum : ∀ m c : ℕ,
      classSum90 z m c (fun _ => (1 : ℚ))
        = (cnt87B2 z m c : ℚ) := by
    intro m c
    simp [classSum90, card_J90]
  constructor
  · have h := classSum90_lifts_eq hq hℓ hζ hζ0 z
      (fun _ => (1 : ℚ)) hmask' hr hj hj'
    rw [hsum, hsum] at h
    exact_mod_cast h
  · have h := classSum90_parent_eq_q_mul_lift hq hℓ hζ hζ0 z
      (fun _ => (1 : ℚ)) hmask' hr hj
    rw [hsum, hsum] at h
    have h' : (cnt87B2 z (q ^ (ℓ - 1)) r : ℚ)
        = ((q * cnt87B2 z (q ^ ℓ)
            (r + j * q ^ (ℓ - 1)) : ℕ) : ℚ) := by
      push_cast
      exact h
    exact_mod_cast h'

/-! ## 5. Fiber saturation from a fixed class row -/

/-- **Fiber saturation** (Lemma 2.5 final step, (2.7)): if
the restriction of `u_{a₀}` to a nonempty fiber class
`J_{b,c}` is fixed by the actual weighted projection
`P(F,w)` (`ζ` primitive `q^b`-th root), then the literal
saturation `(cnt87B2 z (q^b) c : ℚ) · σ = 1` holds, where
`σ = total87B2 (q^b) w`.  No orthogonality or `InLocal`
hypothesis is needed for this step; fixedness is the input
supplied by §2/§3 above. -/
theorem saturated_of_fixed_J90 {I : Type*} [Fintype I]
    [DecidableEq I] {q b : ℕ} (hq : q.Prime)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (q ^ b)) (hζ0 : ζ ≠ 0)
    (z : I → ℤ) (w : ℕ → ℚ) {a₀ c : ℕ} (hc : c < q ^ b)
    (hfix : Matrix.vecMul
        (restrictRow88 (J90 z (q ^ b) c)
          (row87B2 ζ z (a₀ : ℤ)))
        (proj87B2 ζ z (q ^ b) w)
      = restrictRow88 (J90 z (q ^ b) c)
          (row87B2 ζ z (a₀ : ℤ)))
    {η : I} (hη : η ∈ J90 z (q ^ b) c) :
    (cnt87B2 z (q ^ b) c : ℚ) * total87B2 (q ^ b) w = 1 := by
  have hpos : 0 < q ^ b := pow_pos hq.pos _
  have hζb : ζ ^ ((q ^ b : ℕ) : ℤ) = 1 := by
    rw [zpow_natCast]; exact hζ.pow_eq_one
  have hone : ∀ k : ℤ, ζ ^ (((q ^ b : ℕ) : ℤ) * k) = 1 :=
    fun k => by rw [_root_.zpow_mul, hζb, _root_.one_zpow]
  -- Every index in the class has `z_ξ ≡ c (mod q^b)`.
  have hcong : ∀ ξ : I, ξ ∈ J90 z (q ^ b) c →
      ∃ k : ℤ, z ξ = c + ((q ^ b : ℕ) : ℤ) * k := by
    intro ξ hξ
    rw [mem_J90] at hξ
    refine ⟨z ξ / ((q ^ b : ℕ) : ℤ), ?_⟩
    have hdecomp : z ξ
        = ((q ^ b : ℕ) : ℤ) * (z ξ / ((q ^ b : ℕ) : ℤ))
          + ((z ξ % ((q ^ b : ℕ) : ℤ)).toNat : ℤ) := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _
        (by exact_mod_cast hpos.ne' : ((q ^ b : ℕ) : ℤ) ≠ 0))]
      have h := Int.ediv_mul_add_emod (z ξ) ((q ^ b : ℕ) : ℤ)
      linear_combination -h
    rw [hξ] at hdecomp
    linear_combination hdecomp
  obtain ⟨kη, hkη⟩ := hcong η hη
  have hentry := restrict_fixed87B2
    (J := J90 z (q ^ b) c)
    (v := restrictRow88 (J90 z (q ^ b) c)
      (row87B2 ζ z (a₀ : ℤ)))
    (P := proj87B2 ζ z (q ^ b) w)
    (fun ξ hξ => by simp [restrictRow88, hξ]) hfix hη
  have hterm : ∀ ξ ∈ J90 z (q ^ b) c,
      restrictRow88 (J90 z (q ^ b) c)
          (row87B2 ζ z (a₀ : ℤ)) ξ
        * proj87B2 ζ z (q ^ b) w ξ η
      = ζ ^ ((a₀ : ℤ) * c) * (total87B2 (q ^ b) w : ℂ) := by
    intro ξ hξ
    obtain ⟨kξ, hkξ⟩ := hcong ξ hξ
    have hrow : restrictRow88 (J90 z (q ^ b) c)
          (row87B2 ζ z (a₀ : ℤ)) ξ
        = ζ ^ ((a₀ : ℤ) * c) := by
      simp only [restrictRow88, hξ, ite_true, row87B2]
      have hexp : (a₀ : ℤ) * z ξ
          = (a₀ : ℤ) * c
            + ((q ^ b : ℕ) : ℤ) * ((a₀ : ℤ) * kξ) := by
        rw [hkξ]; ring
      rw [hexp, zpow_add₀ hζ0, hone, mul_one]
    have hproj : proj87B2 ζ z (q ^ b) w ξ η
        = (total87B2 (q ^ b) w : ℂ) := by
      rw [proj87B2_apply, total87B2, Rat.cast_sum]
      apply Finset.sum_congr rfl
      intro x _
      have hexp : (x : ℤ) * (z η - z ξ)
          = ((q ^ b : ℕ) : ℤ) * ((x : ℤ) * (kη - kξ)) := by
        rw [hkη, hkξ]; ring
      rw [hexp, _root_.zpow_mul, hζb, _root_.one_zpow, mul_one]
    rw [hrow, hproj]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const,
    nsmul_eq_mul] at hentry
  have hrhs : restrictRow88 (J90 z (q ^ b) c)
        (row87B2 ζ z (a₀ : ℤ)) η
      = ζ ^ ((a₀ : ℤ) * c) := by
    have h := hterm η hη
    rw [show proj87B2 ζ z (q ^ b) w η η
        = (total87B2 (q ^ b) w : ℂ) from by
      rw [proj87B2_diag]] at h
    by_cases hσ : (total87B2 (q ^ b) w : ℂ) = 0
    · simp only [restrictRow88, hη, ite_true, row87B2]
      have hexp : (a₀ : ℤ) * z η
          = (a₀ : ℤ) * c
            + ((q ^ b : ℕ) : ℤ) * ((a₀ : ℤ) * kη) := by
        rw [hkη]; ring
      rw [hexp, zpow_add₀ hζ0, hone, mul_one]
    · exact mul_right_cancel₀ hσ h
  rw [hrhs] at hentry
  have hα : ζ ^ ((a₀ : ℤ) * c) ≠ 0 := zpow_ne_zero _ hζ0
  have hcomplex : ((J90 z (q ^ b) c).card : ℂ)
      * (total87B2 (q ^ b) w : ℂ) = 1 := by
    have h : ζ ^ ((a₀ : ℤ) * c)
        * (((J90 z (q ^ b) c).card : ℂ)
          * (total87B2 (q ^ b) w : ℂ))
        = ζ ^ ((a₀ : ℤ) * c) * 1 := by
      linear_combination hentry
    exact mul_left_cancel₀ hα h
  have hcast : (((cnt87B2 z (q ^ b) c : ℚ)
        * total87B2 (q ^ b) w : ℚ) : ℂ) = ((1 : ℚ) : ℂ) := by
    push_cast
    rw [← card_J90]
    exact hcomplex
  exact_mod_cast hcast

/-- **Saturation from a full progression of support rows**:
if every `a₀ + t` (`t < q^b`) is in `supp w` and `P(F,w)` is
an orthogonal projection, then every nonempty fiber class
is saturated.  (Assembly §2 at `j = b`, then §5.) -/
theorem saturated_of_progression90 {I : Type*} [Fintype I]
    [DecidableEq I] {q b : ℕ} (hq : q.Prime)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (q ^ b)) (hζ0 : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (w : ℕ → ℚ)
    (hw : ∀ x, 0 ≤ w x)
    (hP : proj87B2 ζ z (q ^ b) w * proj87B2 ζ z (q ^ b) w
      = proj87B2 ζ z (q ^ b) w)
    (a₀ : ℕ)
    (hsupp : ∀ t : ℕ, t < q ^ b →
      a₀ + t < q ^ b ∧ w (a₀ + t) ≠ 0)
    {c : ℕ} (hc : c < q ^ b) {η : I}
    (hη : η ∈ J90 z (q ^ b) c) :
    (cnt87B2 z (q ^ b) c : ℚ) * total87B2 (q ^ b) w = 1 := by
  refine saturated_of_fixed_J90 (a₀ := a₀) hq hζ hζ0 z w hc ?_ hη
  have h := restrict_row_fixed_of_progression90 hq (le_refl b)
    hζ hζ0 hstar z w hw hP a₀ c hc (fun t ht => by
      simpa using hsupp t ht)
  simpa using h

/-- **Saturation from fiber block diagonality**: if `P(F,w)`
is an orthogonal projection, block diagonal across fiber
classes modulo `q^b`, and some support row exists, then
every nonempty fiber class is saturated.  (Restriction §3
at `j = b`, then §5.) -/
theorem saturated_of_blockDiag90 {I : Type*} [Fintype I]
    [DecidableEq I] {q b : ℕ} (hq : q.Prime)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (q ^ b)) (hζ0 : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (w : ℕ → ℚ)
    (hw : ∀ x, 0 ≤ w x)
    (hP : proj87B2 ζ z (q ^ b) w * proj87B2 ζ z (q ^ b) w
      = proj87B2 ζ z (q ^ b) w)
    (hblock : ∀ ξ η : I,
      (z ξ % ((q ^ b : ℕ) : ℤ)).toNat
          ≠ (z η % ((q ^ b : ℕ) : ℤ)).toNat →
        proj87B2 ζ z (q ^ b) w ξ η = 0)
    {x c : ℕ} (hx : x < q ^ b) (hwx : w x ≠ 0) (hc : c < q ^ b)
    {η : I} (hη : η ∈ J90 z (q ^ b) c) :
    (cnt87B2 z (q ^ b) c : ℚ) * total87B2 (q ^ b) w = 1 :=
  saturated_of_fixed_J90 hq hζ hζ0 z w hc
    (restrict_row_fixed_of_blockDiag90 hq hζ0 hstar z w hw hP
      hblock hx hwx hc) hη

/-- **Component formula from the assembled saturation**
(B2/integration consumption point): under the hypotheses of
`saturated_of_blockDiag90`, every support component weight
is `σ / q^r` for some `r ≤ b` (89B2 Lemma 2.4 fed the
saturated base produced here; no `InLocal` input). -/
theorem compWeight_eq_of_blockDiag90 {I : Type*} [Fintype I]
    [DecidableEq I] {q b : ℕ} (hq : q.Prime)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (q ^ b)) (hζ0 : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (w : ℕ → ℚ)
    (hw : ∀ x, 0 ≤ w x)
    (hP : proj87B2 ζ z (q ^ b) w * proj87B2 ζ z (q ^ b) w
      = proj87B2 ζ z (q ^ b) w)
    (hblock : ∀ ξ η : I,
      (z ξ % ((q ^ b : ℕ) : ℤ)).toNat
          ≠ (z η % ((q ^ b : ℕ) : ℤ)).toNat →
        proj87B2 ζ z (q ^ b) w ξ η = 0)
    {x c : ℕ} (hx : x < q ^ b) (hwx : w x ≠ 0) (hc : c < q ^ b)
    {η : I} (hη : η ∈ J90 z (q ^ b) c)
    {y : ℕ} (hy : y < q ^ b) (hwy : 0 < w y) :
    ∃ r : ℕ, r ≤ b ∧ compWeight88 ζ z (q ^ b) w y
      = total87B2 (q ^ b) w / (q : ℚ) ^ r :=
  lemma24_component_formula89 hq b ζ z w hζ hζ0 hstar hw hP
    ⟨c, hc, saturated_of_blockDiag90 hq hζ hζ0 hstar z w hw hP
      hblock hx hwx hc hη⟩ y hy hwy

/-- Conditional `InLocal` corollary (labelled; NOT used to
prove any assembly/saturation statement above): if in
addition `σ ∈ p^{-d}Z_{(p)}` is supplied by B2's Theorem 2
induction and `p ∤ q`, then every support component weight
lies in `p^{-d}Z_{(p)}`. -/
theorem inLocal_compWeight_of_blockDiag90 {I : Type*}
    [Fintype I] [DecidableEq I] {p d q b : ℕ} (hp : p.Prime)
    (hpq : ¬ p ∣ q) (hq : q.Prime)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (q ^ b)) (hζ0 : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (w : ℕ → ℚ)
    (hw : ∀ x, 0 ≤ w x)
    (hP : proj87B2 ζ z (q ^ b) w * proj87B2 ζ z (q ^ b) w
      = proj87B2 ζ z (q ^ b) w)
    (hblock : ∀ ξ η : I,
      (z ξ % ((q ^ b : ℕ) : ℤ)).toNat
          ≠ (z η % ((q ^ b : ℕ) : ℤ)).toNat →
        proj87B2 ζ z (q ^ b) w ξ η = 0)
    {x c : ℕ} (hx : x < q ^ b) (hwx : w x ≠ 0) (hc : c < q ^ b)
    {η : I} (hη : η ∈ J90 z (q ^ b) c)
    (hσ : Paqbr83C1.InLocal83C1 p d (total87B2 (q ^ b) w))
    {y : ℕ} (hy : y < q ^ b) (hwy : 0 < w y) :
    Paqbr83C1.InLocal83C1 p d (compWeight88 ζ z (q ^ b) w y) := by
  obtain ⟨r, -, hr⟩ := compWeight_eq_of_blockDiag90 hq hζ hζ0
    hstar z w hw hP hblock hx hwx hc hη hy hwy
  exact Paqbr83C1.inLocal_of_eq_div_pow83C1 hp hpq hσ hr


/-! ## Regression (true calls) -/

/-- Regression: concrete lift multiplicities at `q = 2`,
`ℓ = 1`, `ζ = -1`, frequencies `0, 1` (mask vanishes), plus
the concrete class partition at level `2` in `Fin 4`. -/
theorem regression90B1_counts :
    cnt87B2 (fun i : Fin 2 => (i.val : ℤ)) (2 ^ 1)
        (0 + 0 * 2 ^ (1 - 1))
      = cnt87B2 (fun i : Fin 2 => (i.val : ℤ)) (2 ^ 1)
        (0 + 1 * 2 ^ (1 - 1))
    ∧ (J90 (fun i : Fin 4 => (i.val : ℤ)) 2 0).card = 2 := by
  constructor
  · exact (cnt90_lifts_eq_of_mask (by norm_num) (le_refl 1)
      (IsPrimitiveRoot.neg_one 0 (by norm_num)) (by norm_num)
      (fun i : Fin 2 => (i.val : ℤ)) (by
        simp [mask87B2, Fin.sum_univ_two]) (by norm_num)
      (by norm_num) (by norm_num)).1
  · decide

/-- Regression: concrete fiber saturation at `q = 2`,
`b = 1`, single frequency `0`, weight `1` at `x = 0`
(`P = [1]`, `σ = 1`, `c₀ = 1`), via the block-diagonal
route. -/
theorem regression90B1_saturation :
    (cnt87B2 (fun _ : Fin 1 => (0 : ℤ)) (2 ^ 1) 0 : ℚ)
      * total87B2 (2 ^ 1) (fun x => if x = 0 then 1 else 0)
      = 1 := by
  refine saturated_of_blockDiag90 (x := 0) (c := 0) (η := 0)
    (by norm_num) (IsPrimitiveRoot.neg_one 0 (by norm_num))
    (by norm_num) (by simp) (fun _ : Fin 1 => (0 : ℤ))
    (fun x => if x = 0 then 1 else 0)
    (fun x => by by_cases hx : x = 0 <;> simp [hx]) ?_ ?_
    (by norm_num) (by simp) (by norm_num) (by simp [mem_J90])
  · ext ξ η
    simp [Matrix.mul_apply, proj87B2, Finset.sum_range_succ]
  · intro ξ η hξη
    exfalso
    apply hξη
    rfl

/-- Regression (abstract, true calls): progression assembly
at level `j`, block-diagonal restriction, lift class sums,
and fiber saturation composed on the actual data. -/
theorem regression90B1_abstract {I : Type*} [Fintype I]
    [DecidableEq I] {q b j : ℕ} (hq : q.Prime) (hj : j ≤ b)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (q ^ b)) (hζ0 : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (w : ℕ → ℚ)
    (hw : ∀ x, 0 ≤ w x)
    (hP : proj87B2 ζ z (q ^ b) w * proj87B2 ζ z (q ^ b) w
      = proj87B2 ζ z (q ^ b) w)
    (a₀ c : ℕ) (hc : c < q ^ j)
    (hsupp : ∀ t : ℕ, t < q ^ j →
      a₀ + t * q ^ (b - j) < q ^ b
        ∧ w (a₀ + t * q ^ (b - j)) ≠ 0) :
    Matrix.vecMul
        (restrictRow88 (J90 z (q ^ j) c) (row87B2 ζ z (a₀ : ℤ)))
        (proj87B2 ζ z (q ^ b) w)
      = restrictRow88 (J90 z (q ^ j) c)
          (row87B2 ζ z (a₀ : ℤ)) :=
  restrict_row_fixed_of_progression90 hq hj hζ hζ0 hstar z w
    hw hP a₀ c hc hsupp

/-! ## Footer: proved / residual / source mapping

Proved in this module, on actual weighted data, with no
wrapper/supply `Prop` and no `σ ∈ R_v` assumption:

* `J90` classes, lift partition `J90_eq_biUnion_lifts`,
  parent class sum = sum of lift class sums.
* Lemma 2.5 `J_{j,c}` assembly body: progression assembly
  of fixed support rows into the class row
  (`assembly_row_eq90`, `restrict_row_fixed_of_progression90`)
  and block-diagonal restriction of a fixed support row to
  `J_{j,c}` (`restrict_row_fixed_of_blockDiag90`, 88B2 split).
* Coefficient-comparison class sums over the lifts
  (`classSum90_lifts_eq`, `classSum90_parent_eq_q_mul_lift`,
  `cnt90_lifts_eq_of_mask`), consuming 89B2
  `weighted_mask_class_eq89` (itself 83C1 Lemma 1.1 /
  basis comparison `coeff_compare_basis89`).
* Fiber saturation `(cnt : ℚ) · σ = 1` from a fixed fiber
  class row (`saturated_of_fixed_J90`), hence from a full
  progression of support rows or from fiber block
  diagonality; component formula `w(C) = σ / q^r` via 89B2
  Lemma 2.4 (`compWeight_eq_of_blockDiag90`), and the
  labelled conditional `InLocal` corollary.

Not proved here (residual, exact): in Theorem 2 Case 2,
deriving at the fiber level either (i) the progression
support hypothesis `∀ t < q^b, a₀ + t ∈ supp w`, or (ii) the
fiber block-diagonal entry vanishing, from the paper's
`B_st`-diagonal data (§3.3); and the `ℓ = 1`
coefficient-comparison finish, where 89B2
`coeff_compare_basis_one89` gives equality of the `J_e`
coefficients rather than vanishing, so the one-step
indicator-row splitting at `ℓ = 1` needs the extra
normalisation argument from the paper's (2.8) discussion.
The arXiv full text was not retrievable in this session
(abstract page only), so that step is stated from the
87B2/88B2/89B2 recorded shape, not transcribed; B2 should
verify it against §2.5 before consuming a stronger claim.
No `hRv89` / `InLocal` total is claimed here.
-/

#print axioms J90_eq_biUnion_lifts
#print axioms classSum90_parent_eq_sum_lifts
#print axioms vecMul_sum_smul90
#print axioms assembly_row_eq90
#print axioms restrict_row_fixed_of_progression90
#print axioms restrict_row_fixed_of_blockDiag90
#print axioms classSum90_lifts_eq
#print axioms classSum90_parent_eq_q_mul_lift
#print axioms cnt90_lifts_eq_of_mask
#print axioms saturated_of_fixed_J90
#print axioms saturated_of_progression90
#print axioms saturated_of_blockDiag90
#print axioms compWeight_eq_of_blockDiag90
#print axioms inLocal_compWeight_of_blockDiag90
#print axioms regression90B1_counts
#print axioms regression90B1_saturation
#print axioms regression90B1_abstract


end Paqbr90B1
