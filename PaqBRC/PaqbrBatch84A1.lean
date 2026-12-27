module

public import Mathlib
public import PaqBRC.PaqbrBatch83A1
public import PaqBRC.PaqbrBatch83A2
public import PaqBRC.PaqbrBatch83C3

@[expose] public section

namespace Paqbr84A1

open Matrix Finset Polynomial

/-!
# Batch 84, line A1: P3 actual coprime-`s` spectral branch

Paper: PAQBR-main §3 (odd exponent-one prime `s`, `s ∤ n`), dispatch
Batch84 §A1.  Source of truth is the paper text; this module composes
the already compiled Batch83 kernels into the literal P3 conclusion:

* Batch83A1 `literal_chart83A1`: exact literal `P_i` (source-tag row
  projections), `E_t` (target-tag masks), dephased `A_i = D^{-i} P_i D^i`
  with entries in `K = ℚ(ζ_H)`, exact cross-tag law
  `A_i E_t A_j = s⁻¹ A_i A_j` (`i ≠ j`), exact `(A_i - A_j)`-commutes-`E_t`
  law, and Halmos commutation `A_i A_j = A_j A_i` for odd `s`, all from
  actual complex orthogonality (relative basis discharged there).
* Batch83A2 `coprime_s_reduction83A2`: entries lifted to
  `CycInt s N = ℤ[ζ_{sN}]` (`N = q^b r^c`), adjoint = inverse-character
  entries, Gram identity transported from `ℂ` by the injective cyclotomic
  embedding, reduction at a prime over `s` (`ζ_s ↦ 1`) giving residue
  Gram `B0 B0* ≡ nI`, `n` a unit since `s ∤ n`, hence `det B0` a residue
  unit, `det B0 ≠ 0` in `CycInt`, and the complex horizontal matrix `B0`
  invertible.  The square reindexing is by the actual cardinality
  equality `|X| = |Y|`; physical row/column labels are retained.
* Direct ranges of the dephased `A_i` from invertibility of `B0`
  (83A2 `disjoint_range_of_span_subset83A2`), commute ⇒ orthogonal
  (83A2 `proj_orthogonal_of_commute_disjoint83A2`), within-tag Gram `n`
  (dephasing phases cancel), hence horizontal unitary
  (83A2 `gram_unitary_of_tag_blocks83A2`), both horizontal projections
  injective (83A2 `horizontal_injective83A2`), and a genuine horizontal
  Fourier `SpectralPair2` (83C3 definition) on the actual horizontal
  projections `X.image Prod.snd`, `Y.image Prod.snd` with actual `H`
  labels.  No prior CM or divisibility is assumed; only `s ∤ n`, `s`
  odd prime distinct from `q, r`.

**Correction to the dispatch target shape.**  P3 does *not* give
`∀ l j, SpectralPair2 (chartOf X l) (chartOf Y j)` in the `s ∤ n`
branch: that is the P5 (`s ∣ n`) chart conclusion.  In P3 the genuine
smaller pair is the pair of horizontal *projections* (paper §3:
"the two horizontal projections are genuine ordinary smaller spectral
pairs"; original sets are graphs over them).  The chart form is false
already for the singleton pair `X = Y = {0}`, `s = 3` (chart at tag `1`
is empty, chart at tag `0` is a singleton); see
`not_forall_chart_spectralPair2_84A1` below.  Accordingly the main
theorem `p3_coprime_s_horizontal84A1` delivers the paper's literal P3
conclusion.  Consuming the two-primary spectral⇒tile endpoint to tile
`C_s × H` is *not* done here (that endpoint is another line's work);
no residual hypothesis is hidden in the main theorem.

Residuals: none for the stated P3 horizontal conclusion.
-/

/-! ## Character bridge: `stdAddChar` versus literal primitive roots -/

/-- The literal primitive root `exp(2πi/m)` used for the `s`, `q^b`,
`r^c` axes, matching `litFourier83A1`'s root parameters. -/
noncomputable def root84A1 (m : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))

theorem root84A1_primitive {m : ℕ} (hm : m ≠ 0) :
    IsPrimitiveRoot (root84A1 m) m :=
  Complex.isPrimitiveRoot_exp m hm

/-- `stdAddChar (a * b) = ζ_m^{a.val * b.val}`: the 83C3 character is
the literal root-power kernel of 83A1. -/
theorem stdAddChar_mul_eq_root_pow84A1 {m : ℕ} [NeZero m]
    (a b : ZMod m) :
    ZMod.stdAddChar (a * b) = root84A1 m ^ (a.val * b.val) := by
  have hab : a * b = (((a.val * b.val : ℕ) : ℤ) : ZMod m) := by
    push_cast
    simp [ZMod.natCast_val, ZMod.cast_id]
  rw [hab, ZMod.stdAddChar_coe, root84A1, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Horizontal kernel of 83A1 is exactly the 83C3 two-axis character
of the horizontal labels. -/
theorem litKernel_eq_char2_84A1 {s q r b c : ℕ} [NeZero (q ^ b)]
    [NeZero (r ^ c)]
    (x y : ZMod s × ZMod (q ^ b) × ZMod (r ^ c)) :
    Paqbr83A1.litKernel83A1 (root84A1 (q ^ b)) (root84A1 (r ^ c)) x y
      = Paqbr83C3.char2 x.2 y.2 := by
  rw [Paqbr83A1.litKernel83A1, Paqbr83C3.char2,
    stdAddChar_mul_eq_root_pow84A1, stdAddChar_mul_eq_root_pow84A1]

/-- Raw literal Fourier matrix entry is exactly the 83C3 three-axis
character. -/
theorem litFourier_apply_eq_char3_84A1 {s q r b c : ℕ} [NeZero s]
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (X Y : Finset (ZMod s × ZMod (q ^ b) × ZMod (r ^ c)))
    (x : ↥X) (y : ↥Y) :
    Paqbr83A1.litFourier83A1 (root84A1 s) (root84A1 (q ^ b))
        (root84A1 (r ^ c)) X Y x y
      = Paqbr83C3.char3 x.1 y.1 := by
  show Paqbr83A1.rawFourier83A1 _ _ _ _ x y = _
  rw [Paqbr83A1.rawFourier83A1_apply,
    litKernel_eq_char2_84A1 x.1 y.1, Paqbr83C3.char3,
    stdAddChar_mul_eq_root_pow84A1]
  rfl

/-- Star of a root power is the inverse-character power. -/
theorem star_root_pow84A1 {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    star (root84A1 m ^ k) = (root84A1 m)⁻¹ ^ k := by
  rw [star_pow, Paqbr83A1.star_primitive83A1 (root84A1_primitive hm) hm]

/-- `star z * z = 1` for a product of literal root powers (character
values are unit modulus, in inverse-character form). -/
theorem star_mul_self_root_pow84A1 {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    star (root84A1 m ^ k) * root84A1 m ^ k = 1 := by
  rw [star_root_pow84A1 hm, ← mul_pow,
    inv_mul_cancel₀ ((root84A1_primitive hm).ne_zero hm), one_pow]

theorem mul_star_self_root_pow84A1 {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    root84A1 m ^ k * star (root84A1 m ^ k) = 1 := by
  rw [mul_comm]; exact star_mul_self_root_pow84A1 hm k

/-- Character values have `star z * z = 1` (three-axis form). -/
theorem star_mul_self_char3_84A1 {s q r b c : ℕ} [NeZero s]
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (x y : ZMod s × ZMod (q ^ b) × ZMod (r ^ c)) :
    star (Paqbr83C3.char3 x y) * Paqbr83C3.char3 x y = 1 := by
  have hmul : ∀ {a b : ℂ}, star a * a = 1 → star b * b = 1 →
      star (a * b) * (a * b) = 1 := by
    intro a b ha hb
    have h : star (a * b) * (a * b) = (star a * a) * (star b * b) := by
      rw [star_mul]; ring
    rw [h, ha, hb, mul_one]
  rw [Paqbr83C3.char3, Paqbr83C3.char2,
    stdAddChar_mul_eq_root_pow84A1, stdAddChar_mul_eq_root_pow84A1,
    stdAddChar_mul_eq_root_pow84A1]
  exact hmul (star_mul_self_root_pow84A1 (NeZero.ne s) _)
    (hmul (star_mul_self_root_pow84A1 (NeZero.ne (q ^ b)) _)
      (star_mul_self_root_pow84A1 (NeZero.ne (r ^ c)) _))

/-! ## Actual matrices `B`, `B0`, dephased `A_i` and Gram identities -/

section Actual

variable {s q r b c : ℕ} [NeZero s] [NeZero (q ^ b)] [NeZero (r ^ c)]
  {X Y : Finset (ZMod s × ZMod (q ^ b) × ZMod (r ^ c))}

/-- Horizontal matrix `B0`: literal Fourier matrix with the `s`-phases
erased, physical row/column labels retained.  Entries are the actual
horizontal Fourier kernel `ζ_{q^b}^{x_q y_q} ζ_{r^c}^{x_r y_r}`, i.e.
`char2 x.2 y.2`. -/
noncomputable def horiz84A1 (X Y : Finset (ZMod s × ZMod (q ^ b) × ZMod (r ^ c))) :
    Matrix ↥X ↥Y ℂ :=
  Matrix.of fun x y =>
    Paqbr83A1.litKernel83A1 (root84A1 (q ^ b)) (root84A1 (r ^ c)) x.1 y.1

theorem horiz84A1_apply (x : ↥X) (y : ↥Y) :
    horiz84A1 X Y x y = Paqbr83C3.char2 x.1.2 y.1.2 :=
  litKernel_eq_char2_84A1 x.1 y.1

/-- Actual Fourier matrix `B` (with `s`-phases), 83A1 literal form. -/
noncomputable def fourier84A1 (X Y : Finset (ZMod s × ZMod (q ^ b) × ZMod (r ^ c))) :
    Matrix ↥X ↥Y ℂ :=
  Paqbr83A1.litFourier83A1 (root84A1 s) (root84A1 (q ^ b))
    (root84A1 (r ^ c)) X Y

/-- Dephased source-tag projection `A_i` on column space `↥Y`. -/
noncomputable def dephased84A1
    (X Y : Finset (ZMod s × ZMod (q ^ b) × ZMod (r ^ c))) (i : Fin s) :
    Matrix ↥Y ↥Y ℂ :=
  Paqbr83A1.dephasedChart83A1 (root84A1 s)
    (fun x : ↥X => Paqbr83A1.litTag83A1 x.1)
    (fun y : ↥Y => Paqbr83A1.litTag83A1 y.1)
    (fourier84A1 X Y) X.card i

/-- Exact dephased entry formula (83A1): `s`-phases cancel,
`A_i[y,y'] = n⁻¹ Σ_{x : tag x = i} conj(h x y) h x y'`. -/
theorem dephased84A1_apply (hs : s ≠ 0) (i : Fin s) (y y' : ↥Y) :
    dephased84A1 X Y i y y'
      = (X.card : ℂ)⁻¹ * ∑ x : {x : ↥X // Paqbr83A1.litTag83A1 x.1 = i},
          star (horiz84A1 X Y x.1 y) * horiz84A1 X Y x.1 y' := by
  have h := Paqbr83A1.dephasedChart83A1_apply (root84A1_primitive hs) hs
    (fun x : ↥X => Paqbr83A1.litTag83A1 x.1)
    (fun y : ↥Y => Paqbr83A1.litTag83A1 y.1)
    (fun x y => Paqbr83A1.litKernel83A1 (root84A1 (q ^ b))
      (root84A1 (r ^ c)) x.1 y.1) X.card i y y'
  exact h

/-- Both Gram identities of the actual Fourier matrix from the 83C3
genuine spectral pair predicate (diagonal from unit modulus,
off-diagonal from the predicate, conjugated where needed). -/
theorem gram_fourier_of_spectralPair3_84A1
    (hspec : Paqbr83C3.SpectralPair3 X Y) :
    fourier84A1 X Y * (fourier84A1 X Y)ᴴ = (X.card : ℂ) • 1
      ∧ (fourier84A1 X Y)ᴴ * fourier84A1 X Y = (X.card : ℂ) • 1 := by
  obtain ⟨hcard, hcol, hrow⟩ := hspec
  constructor
  · ext x x'
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, fourier84A1, litFourier_apply_eq_char3_84A1]
    rw [Finset.sum_coe_sort Y
      (fun y => Paqbr83C3.char3 x.1 y * star (Paqbr83C3.char3 x'.1 y))]
    by_cases hxx : x = x'
    · subst hxx
      have hdiag : ∀ y ∈ Y,
          Paqbr83C3.char3 x.1 y * star (Paqbr83C3.char3 x.1 y) = 1 := by
        intro y _
        rw [mul_comm]; exact star_mul_self_char3_84A1 x.1 y
      rw [Finset.sum_congr rfl hdiag, Finset.sum_const, nsmul_eq_mul,
        mul_one, ← hcard]
      simp
    · have hxne : x.1 ≠ x'.1 := fun h => hxx (Subtype.ext h)
      have h0 := hrow x.1 x.2 x'.1 x'.2 hxne
      have hsum : (∑ y ∈ Y, Paqbr83C3.char3 x.1 y
            * star (Paqbr83C3.char3 x'.1 y))
          = star (∑ y ∈ Y, star (Paqbr83C3.char3 x.1 y)
            * Paqbr83C3.char3 x'.1 y) := by
        rw [star_sum]
        apply Finset.sum_congr rfl
        intro y _
        rw [star_mul, star_star, mul_comm]
      rw [hsum, h0, star_zero]
      simp [Matrix.one_apply_ne hxx]
  · ext y y'
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, fourier84A1, litFourier_apply_eq_char3_84A1]
    rw [Finset.sum_coe_sort X
      (fun x => star (Paqbr83C3.char3 x y.1) * Paqbr83C3.char3 x y'.1)]
    by_cases hyy : y = y'
    · subst hyy
      have hdiag : ∀ x ∈ X,
          star (Paqbr83C3.char3 x y.1) * Paqbr83C3.char3 x y.1 = 1 :=
        fun x _ => star_mul_self_char3_84A1 x y.1
      rw [Finset.sum_congr rfl hdiag, Finset.sum_const, nsmul_eq_mul,
        mul_one]
      simp
    · have hyne : y.1 ≠ y'.1 := fun h => hyy (Subtype.ext h)
      rw [hcol y.1 y.2 y'.1 y'.2 hyne]
      simp [Matrix.one_apply_ne hyy]

/-- Within-tag horizontal Gram: for rows of the same literal `s`-tag,
dephasing phases cancel and `Σ_y h x y conj(h x' y)` is `n` on the
diagonal, `0` off it — read off the actual row Gram of `B`. -/
theorem horiz_within_tag_gram84A1
    (hrow : fourier84A1 X Y * (fourier84A1 X Y)ᴴ = (X.card : ℂ) • 1)
    {x x' : ↥X}
    (htag : Paqbr83A1.litTag83A1 x.1 = Paqbr83A1.litTag83A1 x'.1) :
    (∑ y : ↥Y, horiz84A1 X Y x y * star (horiz84A1 X Y x' y))
      = if x = x' then (X.card : ℂ) else 0 := by
  have hF := Paqbr83A1.rowGram_entry83A1 hrow x x'
  rw [← hF]
  apply Finset.sum_congr rfl
  intro y _
  show horiz84A1 X Y x y * star (horiz84A1 X Y x' y)
    = fourier84A1 X Y x y * star (fourier84A1 X Y x' y)
  rw [show fourier84A1 X Y x y = Paqbr83C3.char3 x.1 y.1 from
      litFourier_apply_eq_char3_84A1 X Y x y,
    show fourier84A1 X Y x' y = Paqbr83C3.char3 x'.1 y.1 from
      litFourier_apply_eq_char3_84A1 X Y x' y,
    Paqbr83C3.char3, Paqbr83C3.char3, horiz84A1_apply, horiz84A1_apply,
    stdAddChar_mul_eq_root_pow84A1, stdAddChar_mul_eq_root_pow84A1]
  have htagv : x.1.1.val = x'.1.1.val := congrArg Fin.val htag
  rw [htagv, star_mul]
  have hphase : root84A1 s ^ (x'.1.1.val * y.1.1.val)
      * star (root84A1 s ^ (x'.1.1.val * y.1.1.val)) = 1 :=
    mul_star_self_root_pow84A1 (NeZero.ne s) _
  calc Paqbr83C3.char2 x.1.2 y.1.2 * star (Paqbr83C3.char2 x'.1.2 y.1.2)
      = (root84A1 s ^ (x'.1.1.val * y.1.1.val)
          * star (root84A1 s ^ (x'.1.1.val * y.1.1.val)))
        * (Paqbr83C3.char2 x.1.2 y.1.2
          * star (Paqbr83C3.char2 x'.1.2 y.1.2)) := by rw [hphase, one_mul]
    _ = (root84A1 s ^ (x'.1.1.val * y.1.1.val)
          * Paqbr83C3.char2 x.1.2 y.1.2)
        * (star (Paqbr83C3.char2 x'.1.2 y.1.2)
          * star (root84A1 s ^ (x'.1.1.val * y.1.1.val))) := by ring

/-- Range of dephased `A_i` lies in the span of the conjugated
horizontal rows of tag `i` (exact entry formula).  This is the input
to 83A2 directness once `B0` is known invertible. -/
theorem dephased_range_le_span84A1 (hs : s ≠ 0) (i : Fin s) :
    LinearMap.range (Matrix.toLin' (dephased84A1 X Y i))
      ≤ Submodule.span ℂ
        ((fun a : ↥X => star (horiz84A1 X Y a)) ''
          {a | Paqbr83A1.litTag83A1 a.1 = i}) := by
  rintro w ⟨v, hv⟩
  rw [Matrix.toLin'_apply] at hv
  rw [← hv]
  have hexp : (dephased84A1 X Y i).mulVec v
      = ∑ x : {x : ↥X // Paqbr83A1.litTag83A1 x.1 = i},
          ((X.card : ℂ)⁻¹ * ∑ y', horiz84A1 X Y x.1 y' * v y')
            • star (horiz84A1 X Y x.1) := by
    funext y
    show (∑ y', dephased84A1 X Y i y y' * v y') = _
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, Pi.star_apply, smul_eq_mul]
    calc (∑ y', dephased84A1 X Y i y y' * v y')
        = ∑ y', (X.card : ℂ)⁻¹ * ∑ x : {x : ↥X //
              Paqbr83A1.litTag83A1 x.1 = i},
            star (horiz84A1 X Y x.1 y) * horiz84A1 X Y x.1 y' * v y' := by
          apply Finset.sum_congr rfl
          intro y' _
          rw [dephased84A1_apply hs i y y', Finset.mul_sum,
            Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          ring
      _ = (X.card : ℂ)⁻¹ * ∑ x : {x : ↥X //
              Paqbr83A1.litTag83A1 x.1 = i},
            star (horiz84A1 X Y x.1 y)
              * ∑ y', horiz84A1 X Y x.1 y' * v y' := by
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y' _
          ring
      _ = ∑ x : {x : ↥X // Paqbr83A1.litTag83A1 x.1 = i},
            ((X.card : ℂ)⁻¹ * ∑ y', horiz84A1 X Y x.1 y' * v y')
              * star (horiz84A1 X Y x.1 y) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          ring
  rw [hexp]
  apply Submodule.sum_mem
  intro x _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨x.1, x.2, rfl⟩

/-- Dephased `A_i` fixes the conjugated horizontal row of any row of
tag `i` (within-tag Gram `n`).  Hence that row lies in `ran A_i`. -/
theorem dephased_mulVec_star_row84A1 (hs : s ≠ 0) (hn : X.card ≠ 0)
    (hrow : fourier84A1 X Y * (fourier84A1 X Y)ᴴ = (X.card : ℂ) • 1)
    (a : ↥X) :
    (dephased84A1 X Y (Paqbr83A1.litTag83A1 a.1)).mulVec
        (star (horiz84A1 X Y a))
      = star (horiz84A1 X Y a) := by
  funext y
  show (∑ y', dephased84A1 X Y (Paqbr83A1.litTag83A1 a.1) y y'
      * star (horiz84A1 X Y a) y') = star (horiz84A1 X Y a) y
  simp only [Pi.star_apply]
  rw [Finset.sum_congr rfl (g := fun y' =>
    (X.card : ℂ)⁻¹ * ∑ x : {x : ↥X //
        Paqbr83A1.litTag83A1 x.1 = Paqbr83A1.litTag83A1 a.1},
      star (horiz84A1 X Y x.1 y) * horiz84A1 X Y x.1 y'
        * star (horiz84A1 X Y a y')) (fun y' _ => by
    rw [dephased84A1_apply hs _ y y', Finset.mul_sum, Finset.sum_mul,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring)]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hterm : ∀ x : {x : ↥X //
        Paqbr83A1.litTag83A1 x.1 = Paqbr83A1.litTag83A1 a.1},
      (∑ y', star (horiz84A1 X Y x.1 y) * horiz84A1 X Y x.1 y'
          * star (horiz84A1 X Y a y'))
        = star (horiz84A1 X Y x.1 y)
          * (if x.1 = a then (X.card : ℂ) else 0) := by
    intro x
    have hfac : (∑ y', star (horiz84A1 X Y x.1 y) * horiz84A1 X Y x.1 y'
          * star (horiz84A1 X Y a y'))
        = star (horiz84A1 X Y x.1 y)
          * ∑ y', horiz84A1 X Y x.1 y' * star (horiz84A1 X Y a y') := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y' _
      ring
    rw [hfac]
    congr 1
    have hg := horiz_within_tag_gram84A1 hrow x.2
    rw [← hg]
  rw [Finset.sum_congr rfl (fun x _ => hterm x)]
  rw [Finset.sum_eq_single ⟨a, rfl⟩]
  · have hnC : (X.card : ℂ) ≠ 0 := by exact_mod_cast hn
    simp only [ite_true]
    rw [mul_comm (star (horiz84A1 X Y a y)) ((X.card : ℂ)),
      ← mul_assoc, inv_mul_cancel₀ hnC, one_mul]
  · intro x _ hxa
    have hne : x.1 ≠ a := fun h => hxa (Subtype.ext h)
    simp [hne]
  · simp

end Actual

/-! ## Cyclotomic-integer lift and coprime-`s` reduction (83A2) -/

section Lift

variable {s q r b c : ℕ} [NeZero s] [NeZero (q ^ b)] [NeZero (r ^ c)]
  {X Y : Finset (ZMod s × ZMod (q ^ b) × ZMod (r ^ c))}

/-- Horizontal exponent: `ζ_{sN}^{s r^c v + s q^b w}
= ζ_{q^b}^v ζ_{r^c}^w` for `N = q^b r^c`. -/
def expHoriz84A1 (s q r b c : ℕ)
    (x y : ZMod s × ZMod (q ^ b) × ZMod (r ^ c)) : ℕ :=
  (s * r ^ c) * (x.2.1.val * y.2.1.val)
    + (s * q ^ b) * (x.2.2.val * y.2.2.val)

/-- Full Fourier exponent: `ζ_{sN}^{N·(tag x·tag y) + horiz}
= ζ_s^{tag x·tag y} · (horizontal kernel)`. -/
def expFourier84A1 (s q r b c : ℕ)
    (x y : ZMod s × ZMod (q ^ b) × ZMod (r ^ c)) : ℕ :=
  (q ^ b * r ^ c) * (x.1.val * y.1.val) + expHoriz84A1 s q r b c x y

/-- The cyclotomic root `ζ = ζ_{sN}` in `CycInt s N = ℤ[ζ_{sN}]`. -/
noncomputable def cycRoot84A1 (s q r b c : ℕ) :
    Paqbr83A2.CycInt s (q ^ b * r ^ c) :=
  AdjoinRoot.root (cyclotomic (s * (q ^ b * r ^ c)) ℤ)

/-- Lift of `B` to `CycInt`, square-reindexed by the actual cardinality
equivalence `e : ↥X ≃ ↥Y` (physical labels retained). -/
noncomputable def liftB84A1 (e : ↥X ≃ ↥Y) :
    Matrix ↥X ↥X (Paqbr83A2.CycInt s (q ^ b * r ^ c)) :=
  Matrix.of fun a k =>
    cycRoot84A1 s q r b c ^ expFourier84A1 s q r b c a.1 (e k).1

/-- Lift of horizontal `B0` (s-phases erased) to `CycInt`. -/
noncomputable def liftB0_84A1 (e : ↥X ≃ ↥Y) :
    Matrix ↥X ↥X (Paqbr83A2.CycInt s (q ^ b * r ^ c)) :=
  Matrix.of fun a k =>
    cycRoot84A1 s q r b c ^ expHoriz84A1 s q r b c a.1 (e k).1

/-- Lift of the adjoint of `B`: inverse-character entries
`ζ^{(sN-1)E} = (ζ^E)⁻¹` in `CycInt` (no finite-field conjugation). -/
noncomputable def liftC84A1 (e : ↥X ≃ ↥Y) :
    Matrix ↥X ↥X (Paqbr83A2.CycInt s (q ^ b * r ^ c)) :=
  Matrix.of fun k a =>
    cycRoot84A1 s q r b c
      ^ ((s * (q ^ b * r ^ c) - 1) * expFourier84A1 s q r b c a.1 (e k).1)

/-- Lift of the adjoint of `B0`: inverse horizontal character. -/
noncomputable def liftC0_84A1 (e : ↥X ≃ ↥Y) :
    Matrix ↥X ↥X (Paqbr83A2.CycInt s (q ^ b * r ^ c)) :=
  Matrix.of fun k a =>
    cycRoot84A1 s q r b c
      ^ ((s * (q ^ b * r ^ c) - 1) * expHoriz84A1 s q r b c a.1 (e k).1)

/-- `ζ_{sN}^{sN} = 1` in the cyclotomic integer ring. -/
theorem cycRoot_pow_eq_one84A1 (_hsN : 0 < s * (q ^ b * r ^ c)) :
    cycRoot84A1 s q r b c ^ (s * (q ^ b * r ^ c)) = 1 := by
  have hdvd : cyclotomic (s * (q ^ b * r ^ c)) ℤ
      ∣ Polynomial.X ^ (s * (q ^ b * r ^ c)) - 1 :=
    cyclotomic.dvd_X_pow_sub_one _ _
  have h0 : AdjoinRoot.mk (cyclotomic (s * (q ^ b * r ^ c)) ℤ)
      (Polynomial.X ^ (s * (q ^ b * r ^ c)) - 1) = 0 := by
    rw [AdjoinRoot.mk_eq_zero]; exact hdvd
  have h1 : cycRoot84A1 s q r b c ^ (s * (q ^ b * r ^ c)) - 1 = 0 := by
    have hmk : AdjoinRoot.mk (cyclotomic (s * (q ^ b * r ^ c)) ℤ)
        (Polynomial.X ^ (s * (q ^ b * r ^ c)) - 1)
        = cycRoot84A1 s q r b c ^ (s * (q ^ b * r ^ c)) - 1 := by
      rw [map_sub, map_pow, AdjoinRoot.mk_X, map_one]
      rfl
    rw [hmk] at h0; exact h0
  exact sub_eq_zero.mp h1

/-- Powers of a root of unity depend only on the exponent mod order. -/
theorem pow_eq_of_modEq84A1 {R : Type*} [Monoid R] {ζ : R} {m : ℕ}
    (hζ : ζ ^ m = 1) {a b : ℕ} (hab : a ≡ b [MOD m]) :
    ζ ^ a = ζ ^ b := by
  have hmod : ∀ k : ℕ, ζ ^ k = ζ ^ (k % m) := by
    intro k
    conv_lhs => rw [← Nat.div_add_mod k m]
    rw [pow_add, pow_mul, hζ, one_pow, one_mul]
  rw [hmod a, hmod b, hab]

/-- `(exp(2πi/(a b)))^a = exp(2πi/b)`. -/
theorem root_pow_mul84A1 {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    root84A1 (a * b) ^ a = root84A1 b := by
  rw [root84A1, root84A1, ← Complex.exp_nat_mul]
  congr 1
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  push_cast
  field_simp

/-- Complex embedding sends the horizontal lift entry to the actual
horizontal kernel entry. -/
theorem cycEmbed_expHoriz84A1 (hs : s ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (x y : ZMod s × ZMod (q ^ b) × ZMod (r ^ c)) :
    root84A1 (s * (q ^ b * r ^ c)) ^ expHoriz84A1 s q r b c x y
      = Paqbr83A1.litKernel83A1 (root84A1 (q ^ b)) (root84A1 (r ^ c)) x y := by
  have hqb : q ^ b ≠ 0 := pow_ne_zero b hq
  have hrc : r ^ c ≠ 0 := pow_ne_zero c hr
  have h1 : root84A1 (s * (q ^ b * r ^ c)) ^ (s * r ^ c)
      = root84A1 (q ^ b) := by
    have heq : s * (q ^ b * r ^ c) = (s * r ^ c) * q ^ b := by ring
    rw [heq]
    exact root_pow_mul84A1 (Nat.mul_ne_zero hs hrc) hqb
  have h2 : root84A1 (s * (q ^ b * r ^ c)) ^ (s * q ^ b)
      = root84A1 (r ^ c) := by
    have heq : s * (q ^ b * r ^ c) = (s * q ^ b) * r ^ c := by ring
    rw [heq]
    exact root_pow_mul84A1 (Nat.mul_ne_zero hs hqb) hrc
  have e1 : root84A1 (s * (q ^ b * r ^ c))
        ^ ((s * r ^ c) * (x.2.1.val * y.2.1.val))
      = root84A1 (q ^ b) ^ (x.2.1.val * y.2.1.val) := by
    rw [pow_mul, h1]
  have e2 : root84A1 (s * (q ^ b * r ^ c))
        ^ ((s * q ^ b) * (x.2.2.val * y.2.2.val))
      = root84A1 (r ^ c) ^ (x.2.2.val * y.2.2.val) := by
    rw [pow_mul, h2]
  rw [expHoriz84A1, pow_add, e1, e2, Paqbr83A1.litKernel83A1]

/-- Complex embedding sends the full lift entry to the actual Fourier
entry `char3 x y`. -/
theorem cycEmbed_expFourier84A1 (hs : s ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (x y : ZMod s × ZMod (q ^ b) × ZMod (r ^ c)) :
    root84A1 (s * (q ^ b * r ^ c)) ^ expFourier84A1 s q r b c x y
      = Paqbr83C3.char3 x y := by
  have hN : q ^ b * r ^ c ≠ 0 :=
    Nat.mul_ne_zero (pow_ne_zero b hq) (pow_ne_zero c hr)
  have h1 : root84A1 (s * (q ^ b * r ^ c)) ^ (q ^ b * r ^ c)
      = root84A1 s := by
    have heq : s * (q ^ b * r ^ c) = (q ^ b * r ^ c) * s := by ring
    rw [heq]
    exact root_pow_mul84A1 hN hs
  rw [expFourier84A1, pow_add, pow_mul, h1,
    cycEmbed_expHoriz84A1 hs hq hr x y, Paqbr83C3.char3,
    stdAddChar_mul_eq_root_pow84A1, litKernel_eq_char2_84A1]

/-- Inverse-character power in `ℂ`: `ω^{(m-1)E} = star (ω^E)`. -/
theorem root_pow_sub_one_mul84A1 {m : ℕ} (hm : m ≠ 0) (E : ℕ) :
    root84A1 m ^ ((m - 1) * E) = star (root84A1 m ^ E) := by
  have hprim := root84A1_primitive hm
  have hne : root84A1 m ≠ 0 := hprim.ne_zero hm
  have hinv : root84A1 m ^ (m - 1) = (root84A1 m)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ]
    have : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)
    rw [this]; exact hprim.pow_eq_one
  rw [pow_mul, hinv, star_root_pow84A1 hm]

/-- **83A2 residue determinant invoked on the actual lift.**  From the
actual row Gram of `B` and `s ∤ n`: residue Gram `B0 B0* ≡ nI`,
`det B0` a residue unit, `det (lift B0) ≠ 0` in `CycInt`, and the
complex square-reindexed horizontal matrix is a unit.  Square
reindexing is by `e : ↥X ≃ ↥Y` from the actual cardinality equality;
entries are the literal `s,q,r` roots with physical labels. -/
theorem b0_reduction84A1 (hs : s.Prime) (hq : q.Prime) (hr : r.Prime)
    (hsq : s ≠ q) (hsr : s ≠ r)
    (hsn : ¬ s ∣ X.card) (e : ↥X ≃ ↥Y)
    (hrow : fourier84A1 X Y * (fourier84A1 X Y)ᴴ = (X.card : ℂ) • 1) :
    IsUnit (Matrix.of fun a k => horiz84A1 X Y a (e k))
      ∧ IsUnit ((liftB0_84A1 e).map
          (Paqbr83A2.redMap s (q ^ b * r ^ c) hs
            (Nat.mul_pos (pow_pos hq.pos b) (pow_pos hr.pos c))
            (by
              exact (((Nat.coprime_primes hs hq).mpr hsq).pow_right b).mul_right
                (((Nat.coprime_primes hs hr).mpr hsr).pow_right c)))).det
      ∧ (liftB0_84A1 e).det ≠ 0 := by
  have hs0 : s ≠ 0 := hs.pos.ne'
  have hq0 : q ≠ 0 := hq.pos.ne'
  have hr0 : r ≠ 0 := hr.pos.ne'
  have hN : 0 < q ^ b * r ^ c :=
    Nat.mul_pos (pow_pos hq.pos b) (pow_pos hr.pos c)
  have hcop : Nat.Coprime s (q ^ b * r ^ c) :=
    (((Nat.coprime_primes hs hq).mpr hsq).pow_right b).mul_right
      (((Nat.coprime_primes hs hr).mpr hsr).pow_right c)
  have hsN : s * (q ^ b * r ^ c) ≠ 0 := Nat.mul_ne_zero hs0 hN.ne'
  -- Complex images of the lifts.
  have hBmap : (liftB84A1 e).map
        (Paqbr83A2.cycEmbed s (q ^ b * r ^ c) hsN)
      = Matrix.of fun a k => fourier84A1 X Y a (e k) := by
    ext a k
    show Paqbr83A2.cycEmbed s (q ^ b * r ^ c) hsN
        (cycRoot84A1 s q r b c ^ expFourier84A1 s q r b c a.1 (e k).1) = _
    rw [map_pow]
    have hroot : Paqbr83A2.cycEmbed s (q ^ b * r ^ c) hsN
        (cycRoot84A1 s q r b c) = root84A1 (s * (q ^ b * r ^ c)) :=
      Paqbr83A2.cycEmbed_root s (q ^ b * r ^ c) hsN
    rw [hroot, cycEmbed_expFourier84A1 hs0 hq0 hr0]
    exact (litFourier_apply_eq_char3_84A1 X Y a (e k)).symm
  have hCmap : (liftC84A1 e).map
        (Paqbr83A2.cycEmbed s (q ^ b * r ^ c) hsN)
      = Matrix.of fun k a => star (fourier84A1 X Y a (e k)) := by
    ext k a
    show Paqbr83A2.cycEmbed s (q ^ b * r ^ c) hsN
        (cycRoot84A1 s q r b c
          ^ ((s * (q ^ b * r ^ c) - 1)
            * expFourier84A1 s q r b c a.1 (e k).1)) = _
    rw [map_pow]
    have hroot : Paqbr83A2.cycEmbed s (q ^ b * r ^ c) hsN
        (cycRoot84A1 s q r b c) = root84A1 (s * (q ^ b * r ^ c)) :=
      Paqbr83A2.cycEmbed_root s (q ^ b * r ^ c) hsN
    rw [hroot, root_pow_sub_one_mul84A1 hsN,
      cycEmbed_expFourier84A1 hs0 hq0 hr0]
    show star (Paqbr83C3.char3 a.1 (e k).1)
      = star (fourier84A1 X Y a (e k))
    congr 1
    exact (litFourier_apply_eq_char3_84A1 X Y a (e k)).symm
  have hB0map : (liftB0_84A1 e).map
        (Paqbr83A2.cycEmbed s (q ^ b * r ^ c) hsN)
      = Matrix.of fun a k => horiz84A1 X Y a (e k) := by
    ext a k
    show Paqbr83A2.cycEmbed s (q ^ b * r ^ c) hsN
        (cycRoot84A1 s q r b c ^ expHoriz84A1 s q r b c a.1 (e k).1) = _
    rw [map_pow]
    have hroot : Paqbr83A2.cycEmbed s (q ^ b * r ^ c) hsN
        (cycRoot84A1 s q r b c) = root84A1 (s * (q ^ b * r ^ c)) :=
      Paqbr83A2.cycEmbed_root s (q ^ b * r ^ c) hsN
    rw [hroot, cycEmbed_expHoriz84A1 hs0 hq0 hr0]
    rfl
  -- Square Gram in ℂ, then transport to CycInt.
  have hgramC : (Matrix.of fun a k => fourier84A1 X Y a (e k))
        * (Matrix.of fun k a => star (fourier84A1 X Y a (e k)))
      = (X.card : ℂ) • (1 : Matrix ↥X ↥X ℂ) := by
    ext a a'
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply]
    have hreindex : (∑ k : ↥X, fourier84A1 X Y a (e k)
          * star (fourier84A1 X Y a' (e k)))
        = ∑ y : ↥Y, fourier84A1 X Y a y * star (fourier84A1 X Y a' y) :=
      Equiv.sum_comp e (fun y => fourier84A1 X Y a y
        * star (fourier84A1 X Y a' y))
    rw [hreindex, Paqbr83A1.rowGram_entry83A1 hrow a a']
    by_cases haa : a = a' <;> simp [haa]
  have hgram : liftB84A1 e * liftC84A1 e
      = (X.card : Paqbr83A2.CycInt s (q ^ b * r ^ c))
        • (1 : Matrix ↥X ↥X (Paqbr83A2.CycInt s (q ^ b * r ^ c))) :=
    Paqbr83A2.gram_cycInt_of_complex83A2 hsN (by rw [hBmap, hCmap]; exact hgramC)
  -- Phase factorisations.
  have hζ : cycRoot84A1 s q r b c ^ (s * (q ^ b * r ^ c)) = 1 :=
    cycRoot_pow_eq_one84A1 (Nat.mul_pos hs.pos hN)
  have hB : ∀ a k, ∃ u : ℕ, liftB84A1 e a k
      = (cycRoot84A1 s q r b c ^ (q ^ b * r ^ c)) ^ u * liftB0_84A1 e a k := by
    intro a k
    refine ⟨a.1.1.val * (e k).1.1.val, ?_⟩
    show cycRoot84A1 s q r b c ^ expFourier84A1 s q r b c a.1 (e k).1 = _
    rw [expFourier84A1, pow_add, pow_mul]
    rfl
  have hC : ∀ k a, ∃ u : ℕ, liftC84A1 e k a
      = (cycRoot84A1 s q r b c ^ (q ^ b * r ^ c)) ^ u * liftC0_84A1 e k a := by
    intro k a
    refine ⟨(s - 1) * (a.1.1.val * (e k).1.1.val), ?_⟩
    show cycRoot84A1 s q r b c
          ^ ((s * (q ^ b * r ^ c) - 1)
            * expFourier84A1 s q r b c a.1 (e k).1)
        = (cycRoot84A1 s q r b c ^ (q ^ b * r ^ c))
            ^ ((s - 1) * (a.1.1.val * (e k).1.1.val))
          * cycRoot84A1 s q r b c
            ^ ((s * (q ^ b * r ^ c) - 1)
              * expHoriz84A1 s q r b c a.1 (e k).1)
    rw [← pow_mul, ← pow_add]
    apply pow_eq_of_modEq84A1 hζ
    -- exponent congruence mod sN, checked in ZMod (sN)
    rw [← ZMod.natCast_eq_natCast_iff _ _ _]
    have hsN1 : 1 ≤ s * (q ^ b * r ^ c) := Nat.mul_pos hs.pos hN
    have hs1 : 1 ≤ s := hs.pos
    push_cast [Nat.cast_sub hsN1, Nat.cast_sub hs1]
    have hzero : (s : ZMod (s * (q ^ b * r ^ c)))
        * (q : ZMod (s * (q ^ b * r ^ c))) ^ b
        * (r : ZMod (s * (q ^ b * r ^ c))) ^ c = 0 := by
      have h := ZMod.natCast_self (s * (q ^ b * r ^ c))
      push_cast at h
      linear_combination h
    rw [expFourier84A1]
    push_cast [Nat.cast_sub hsN1, Nat.cast_sub hs1]
    linear_combination
      ((q : ZMod (s * (q ^ b * r ^ c))) ^ b
        * (r : ZMod (s * (q ^ b * r ^ c))) ^ c
        * (a.1.1.val : ZMod (s * (q ^ b * r ^ c)))
        * ((e k).1.1.val : ZMod (s * (q ^ b * r ^ c)))
        - (a.1.1.val : ZMod (s * (q ^ b * r ^ c)))
          * ((e k).1.1.val : ZMod (s * (q ^ b * r ^ c)))) * hzero
  obtain ⟨-, -, -, hdetUnit, -, hdetNe, hcomplex⟩ :=
    Paqbr83A2.coprime_s_reduction83A2 hs hN hcop hsn hB hC hgram
  rw [hB0map] at hcomplex
  exact ⟨hcomplex, hdetUnit, hdetNe⟩

/-- Conjugated horizontal rows are linearly independent, from
invertibility of the square-reindexed `B0`. -/
theorem linearIndependent_star_horiz84A1 (e : ↥X ≃ ↥Y)
    (hunit : IsUnit (Matrix.of fun a k => horiz84A1 X Y a (e k))) :
    LinearIndependent ℂ (fun a : ↥X => star (horiz84A1 X Y a)) := by
  obtain ⟨u, hu⟩ := hunit
  obtain ⟨Binv, hBinv1, hBinv2⟩ :
      ∃ Binv : Matrix ↥X ↥X ℂ,
        (Matrix.of fun a k => horiz84A1 X Y a (e k)) * Binv = 1
          ∧ Binv * (Matrix.of fun a k => horiz84A1 X Y a (e k)) = 1 := by
    refine ⟨u.inv, ?_, ?_⟩
    · rw [← hu]; exact Units.mul_inv u
    · rw [← hu]; exact Units.inv_mul u
  rw [linearIndependent_iff']
  intro t g hg a ha
  -- w = star g extended by zero; w ᵥ* B0sq = 0, hence w = 0.
  set w : ↥X → ℂ := fun a' => if a' ∈ t then star (g a') else 0 with hw
  have hvec : w ᵥ* (Matrix.of fun a k => horiz84A1 X Y a (e k)) = 0 := by
    funext k
    show (∑ a', w a' * horiz84A1 X Y a' (e k)) = 0
    have hsum : (∑ a', w a' * horiz84A1 X Y a' (e k))
        = ∑ a' ∈ t, star (g a') * horiz84A1 X Y a' (e k) := by
      rw [← Finset.sum_subset (Finset.subset_univ t)
        (fun a' _ ha' => by
          show (if a' ∈ t then star (g a') else 0)
              * horiz84A1 X Y a' (e k) = 0
          simp [ha'])]
      apply Finset.sum_congr rfl
      intro a' ha'
      show (if a' ∈ t then star (g a') else 0)
          * horiz84A1 X Y a' (e k) = _
      simp [ha']
    rw [hsum]
    have happly : (∑ a' ∈ t, g a' • star (horiz84A1 X Y a')) (e k) = 0 := by
      rw [hg]; rfl
    rw [Finset.sum_apply] at happly
    simp only [Pi.smul_apply, Pi.star_apply, smul_eq_mul] at happly
    have hstar := congrArg star happly
    rw [star_sum, star_zero] at hstar
    rw [← hstar]
    apply Finset.sum_congr rfl
    intro a' _
    rw [star_mul, star_star, mul_comm]
  have hw0 : w = 0 := by
    calc w = w ᵥ* (1 : Matrix ↥X ↥X ℂ) := (Matrix.vecMul_one w).symm
      _ = w ᵥ* ((Matrix.of fun a k => horiz84A1 X Y a (e k)) * Binv) := by
          rw [hBinv1]
      _ = (w ᵥ* (Matrix.of fun a k => horiz84A1 X Y a (e k))) ᵥ* Binv :=
          (Matrix.vecMul_vecMul w _ Binv).symm
      _ = 0 := by rw [hvec, Matrix.zero_vecMul]
  have hwa : w a = 0 := by rw [hw0]; rfl
  rw [hw] at hwa
  simp only [ha, ite_true] at hwa
  exact star_eq_zero.mp hwa

end Lift

/-! ## Horizontal Gram, column Gram, and the P3 main theorem -/

section Main

variable {s q r b c : ℕ} [NeZero s] [NeZero (q ^ b)] [NeZero (r ^ c)]
  {X Y : Finset (ZMod s × ZMod (q ^ b) × ZMod (r ^ c))}

/-- Horizontal row Gram `B0 B0ᴴ = nI`: within-tag blocks by phase
cancellation, cross-tag blocks by orthogonality of dephased ranges
(`A_i A_j = 0`, `A_i` fixes its conjugated rows). -/
theorem horiz_gram84A1 (hs : s ≠ 0) (hn : X.card ≠ 0)
    (hrow : fourier84A1 X Y * (fourier84A1 X Y)ᴴ = (X.card : ℂ) • 1)
    (hAherm : ∀ i, (dephased84A1 X Y i)ᴴ = dephased84A1 X Y i)
    (hAorth : ∀ i j, i ≠ j → dephased84A1 X Y i * dephased84A1 X Y j = 0) :
    horiz84A1 X Y * (horiz84A1 X Y)ᴴ = (X.card : ℂ) • 1 := by
  ext a a'
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply]
  by_cases htag : Paqbr83A1.litTag83A1 a.1 = Paqbr83A1.litTag83A1 a'.1
  · rw [horiz_within_tag_gram84A1 hrow htag]
    by_cases haa : a = a' <;> simp [haa]
  · have hcross : (∑ y : ↥Y, horiz84A1 X Y a y
        * star (horiz84A1 X Y a' y)) = 0 := by
      have hentry : (∑ y : ↥Y, horiz84A1 X Y a y
            * star (horiz84A1 X Y a' y))
          = ∑ y : ↥Y, star (star (horiz84A1 X Y a) y)
            * star (horiz84A1 X Y a') y := by
        apply Finset.sum_congr rfl
        intro y _
        simp [Pi.star_apply]
      rw [hentry, ← dephased_mulVec_star_row84A1 hs hn hrow a,
        Paqbr83A2.inner_mulVec83A2, hAherm]
      have hzero : (dephased84A1 X Y (Paqbr83A1.litTag83A1 a.1)).mulVec
          (star (horiz84A1 X Y a')) = 0 := by
        rw [← dephased_mulVec_star_row84A1 hs hn hrow a',
          Matrix.mulVec_mulVec, hAorth _ _ htag, Matrix.zero_mulVec]
      rw [hzero]
      simp
    rw [hcross]
    have haa : a ≠ a' := fun h => htag (by rw [h])
    simp [Matrix.one_apply_ne haa]

/-- Column Gram from row Gram via square reindexing by actual
cardinality equality (inverse argument on the square matrix). -/
theorem horiz_colGram84A1 (e : ↥X ≃ ↥Y) (hn : X.card ≠ 0)
    (hgram : horiz84A1 X Y * (horiz84A1 X Y)ᴴ = (X.card : ℂ) • 1) :
    (horiz84A1 X Y)ᴴ * horiz84A1 X Y = (X.card : ℂ) • 1
      ∧ (Matrix.of fun a k => horiz84A1 X Y a (e k))
          * (Matrix.of fun a k => horiz84A1 X Y a (e k))ᴴ
        = (X.card : ℂ) • 1 := by
  have hn' : (X.card : ℂ) ≠ 0 := by exact_mod_cast hn
  set B : Matrix ↥X ↥X ℂ := Matrix.of fun a k => horiz84A1 X Y a (e k)
    with hB
  have hgramB : B * Bᴴ = (X.card : ℂ) • 1 := by
    ext a a'
    rw [Matrix.mul_apply]
    simp only [hB, Matrix.of_apply, Matrix.conjTranspose_apply]
    have hreindex : (∑ k : ↥X, horiz84A1 X Y a (e k)
          * star (horiz84A1 X Y a' (e k)))
        = ∑ y : ↥Y, horiz84A1 X Y a y * star (horiz84A1 X Y a' y) :=
      Equiv.sum_comp e (fun y => horiz84A1 X Y a y
        * star (horiz84A1 X Y a' y))
    rw [hreindex]
    have h := congrFun (congrFun hgram a) a'
    simpa [Matrix.mul_apply] using h
  obtain ⟨-, Binv, hBinv1, hBinv2⟩ :=
    Paqbr82C2.gram_unit_invertible82C2 hgramB (isUnit_iff_ne_zero.mpr hn')
  have hgramB' : Bᴴ * B = (X.card : ℂ) • 1 := by
    have hBH : Bᴴ = (X.card : ℂ) • Binv := by
      calc Bᴴ = Binv * (B * Bᴴ) := by
            rw [← Matrix.mul_assoc, hBinv2, Matrix.one_mul]
        _ = (X.card : ℂ) • Binv := by
            rw [hgramB, Matrix.mul_smul, Matrix.mul_one]
    rw [hBH, Matrix.smul_mul, hBinv2]
  refine ⟨?_, hgramB⟩
  ext y y'
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply]
  have h := congrFun (congrFun hgramB' (e.symm y)) (e.symm y')
  rw [Matrix.mul_apply] at h
  simp only [hB, Matrix.of_apply, Matrix.conjTranspose_apply,
    Equiv.apply_symm_apply] at h
  rw [h]
  by_cases hyy : y = y'
  · subst hyy; simp
  · have hne : e.symm y ≠ e.symm y' :=
      fun hh => hyy (e.symm.injective hh)
    simp [Matrix.one_apply_ne hyy, Matrix.one_apply_ne hne]

/-- **P3 main theorem (Batch84 A1).**  Actual genuine spectral pair in
`C_s × C_{q^b} × C_{r^c}` (83C3 `SpectralPair3`), `s` odd prime distinct
from `q, r`, `s ∤ n`, no prior CM/divisibility.  Conclusion: exact
literal chart law (`P_i`/`E_t`/dephased `A_i`, 83A1), dephased ranges
pairwise orthogonal, horizontal `B0` row/column Gram `nI`, square
reindexed `B0/√n` unitary and `B0` a unit (83A2 residue determinant),
both horizontal projections injective (original sets are graphs over
their projections), and the genuine horizontal Fourier pair
`SpectralPair2 (X.image Prod.snd) (Y.image Prod.snd)` with actual `H`
labels.  This is the paper §3 conclusion; the `∀ l j` chart form is
the P5 branch and is false here (see counterexample below). -/
theorem p3_coprime_s_horizontal84A1
    (hs : s.Prime) (hq : q.Prime) (hr : r.Prime)
    (hsq : s ≠ q) (hsr : s ≠ r) (hqr : q ≠ r)
    (hs3 : 3 ≤ s) (hb : 0 < b) (hc : 0 < c)
    (hX : X.Nonempty) (hspec : Paqbr83C3.SpectralPair3 X Y)
    (hsn : ¬ s ∣ X.card) :
    Paqbr83C3.SpectralPair2 (X.image Prod.snd) (Y.image Prod.snd)
      ∧ (∀ x ∈ X, ∀ x' ∈ X, x.2 = x'.2 → x = x')
      ∧ (∀ y ∈ Y, ∀ y' ∈ Y, y.2 = y'.2 → y = y')
      ∧ (X.image Prod.snd).card = X.card
      ∧ (Y.image Prod.snd).card = Y.card
      ∧ horiz84A1 X Y * (horiz84A1 X Y)ᴴ = (X.card : ℂ) • 1
      ∧ (horiz84A1 X Y)ᴴ * horiz84A1 X Y = (X.card : ℂ) • 1
      ∧ (∀ i j, i ≠ j →
          dephased84A1 X Y i * dephased84A1 X Y j = 0)
      ∧ Paqbr83A1.chartLawProp83A1 (root84A1 s)
          (fun x : ↥X => Paqbr83A1.litTag83A1 x.1)
          (fun y : ↥Y => Paqbr83A1.litTag83A1 y.1)
          (fun x y => Paqbr83A1.litKernel83A1 (root84A1 (q ^ b))
            (root84A1 (r ^ c)) x.1 y.1) X.card
          (IntermediateField.adjoin ℚ
            {root84A1 (q ^ b) * root84A1 (r ^ c)})
      ∧ ∃ e : ↥X ≃ ↥Y,
          IsUnit (Matrix.of fun a k => horiz84A1 X Y a (e k))
            ∧ ((Real.sqrt X.card)⁻¹ : ℂ)
                • (Matrix.of fun a k => horiz84A1 X Y a (e k))
              ∈ Matrix.unitaryGroup ↥X ℂ := by
  haveI : NeZero s := ⟨hs.pos.ne'⟩
  haveI : NeZero (q ^ b) := ⟨pow_ne_zero b hq.pos.ne'⟩
  haveI : NeZero (r ^ c) := ⟨pow_ne_zero c hr.pos.ne'⟩
  have hs0 : s ≠ 0 := hs.pos.ne'
  have hn : X.card ≠ 0 := hX.card_pos.ne'
  have hcard : X.card = Y.card := hspec.1
  obtain ⟨hrow, hcol⟩ := gram_fourier_of_spectralPair3_84A1 hspec
  -- Exact literal P_i / E_t / dephased A_i chart law (83A1).
  obtain ⟨hlaw, -⟩ := Paqbr83A1.literal_chart83A1 hs hq hr hsq hsr hqr
    hs3 hb hc hX hcard (root84A1_primitive hs0)
    (root84A1_primitive (pow_ne_zero b hq.pos.ne'))
    (root84A1_primitive (pow_ne_zero c hr.pos.ne')) hrow hcol
  have hlaw' := hlaw
  obtain ⟨hAproj, -, -, hcommute, -⟩ := hlaw
  have hAherm : ∀ i, (dephased84A1 X Y i)ᴴ = dephased84A1 X Y i :=
    fun i => (hAproj i).1
  have hcomm : ∀ i j, dephased84A1 X Y i * dephased84A1 X Y j
      = dephased84A1 X Y j * dephased84A1 X Y i :=
    fun i j => hcommute i j hs3
  -- Square reindex by actual cardinality equality; 83A2 reduction.
  obtain ⟨e⟩ : Nonempty (↥X ≃ ↥Y) :=
    ⟨Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcard])⟩
  obtain ⟨hunit, -, -⟩ := b0_reduction84A1 hs hq hr hsq hsr hsn e hrow
  have hlin := linearIndependent_star_horiz84A1 e hunit
  -- Direct ranges via invertible B0; commute ⇒ orthogonal.
  have hdisj := Paqbr83A2.disjoint_range_of_span_subset83A2 hlin
    (tag := fun a : ↥X => Paqbr83A1.litTag83A1 a.1)
    (A := dephased84A1 X Y)
    (fun i => dephased_range_le_span84A1 hs0 i)
  have hAorth : ∀ i j, i ≠ j →
      dephased84A1 X Y i * dephased84A1 X Y j = 0 :=
    Paqbr83A2.proj_orthogonal_of_commute_disjoint83A2 hcomm hdisj
  -- Horizontal Gram, column Gram, unitary.
  have hgram := horiz_gram84A1 hs0 hn hrow hAherm hAorth
  obtain ⟨hcolGram, hgramB⟩ := horiz_colGram84A1 e hn hgram
  have hunitary : ((Real.sqrt X.card)⁻¹ : ℂ)
        • (Matrix.of fun a k => horiz84A1 X Y a (e k))
      ∈ Matrix.unitaryGroup ↥X ℂ :=
    Paqbr82C2.gram_unitary82C2 hn hgramB
  -- Both horizontal projections injective.
  obtain ⟨hinjX, hinjYe⟩ := Paqbr83A2.horizontal_injective83A2 hn hgramB
    (hrow := fun a : ↥X => a.1.2) (hcol := fun k : ↥X => (e k).1.2)
    (F := Paqbr83C3.char2) (fun a k => horiz84A1_apply a (e k))
  have hinjY : Function.Injective (fun y : ↥Y => y.1.2) := by
    intro y y' hyy
    have h1 : e.symm y = e.symm y' := by
      apply hinjYe
      show (e (e.symm y)).1.2 = (e (e.symm y')).1.2
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hyy
    exact e.symm.injective h1
  have hinjX' : ∀ x ∈ X, ∀ x' ∈ X, x.2 = x'.2 → x = x' := by
    intro x hx x' hx' hxx
    have h := hinjX (a₁ := ⟨x, hx⟩) (a₂ := ⟨x', hx'⟩) hxx
    exact congrArg Subtype.val h
  have hinjY' : ∀ y ∈ Y, ∀ y' ∈ Y, y.2 = y'.2 → y = y' := by
    intro y hy y' hy' hyy
    have h := hinjY (a₁ := ⟨y, hy⟩) (a₂ := ⟨y', hy'⟩) hyy
    exact congrArg Subtype.val h
  have hcardX : (X.image Prod.snd).card = X.card :=
    Finset.card_image_of_injOn (fun x hx x' hx' hxx => hinjX' x hx x' hx' hxx)
  have hcardY : (Y.image Prod.snd).card = Y.card :=
    Finset.card_image_of_injOn (fun y hy y' hy' hyy => hinjY' y hy y' hy' hyy)
  -- Genuine horizontal SpectralPair2 on actual H labels.
  have hspec2 : Paqbr83C3.SpectralPair2 (X.image Prod.snd)
      (Y.image Prod.snd) := by
    refine ⟨by rw [hcardX, hcardY, hcard], ?_, ?_⟩
    · intro y hy z hz hyz
      obtain ⟨yh, hyh, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨zh, hzh, rfl⟩ := Finset.mem_image.mp hz
      have hne : (⟨yh, hyh⟩ : ↥Y) ≠ ⟨zh, hzh⟩ := by
        intro h
        apply hyz
        have : yh = zh := congrArg Subtype.val h
        rw [this]
      rw [Finset.sum_image (fun x hx x' hx' hxx => hinjX' x hx x' hx' hxx)]
      have hsum : (∑ x ∈ X, star (Paqbr83C3.char2 x.2 yh.2)
            * Paqbr83C3.char2 x.2 zh.2)
          = ((horiz84A1 X Y)ᴴ * horiz84A1 X Y) ⟨yh, hyh⟩ ⟨zh, hzh⟩ := by
        rw [Matrix.mul_apply, ← Finset.sum_coe_sort X
          (fun x => star (Paqbr83C3.char2 x.2 yh.2)
            * Paqbr83C3.char2 x.2 zh.2)]
        apply Finset.sum_congr rfl
        intro x _
        rw [Matrix.conjTranspose_apply, horiz84A1_apply, horiz84A1_apply]
      rw [hsum, hcolGram]
      simp [Matrix.one_apply_ne hne]
    · intro x hx x' hx' hxx
      obtain ⟨xh, hxh, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨xh', hxh', rfl⟩ := Finset.mem_image.mp hx'
      have hne : (⟨xh, hxh⟩ : ↥X) ≠ ⟨xh', hxh'⟩ := by
        intro h
        apply hxx
        have : xh = xh' := congrArg Subtype.val h
        rw [this]
      rw [Finset.sum_image (fun y hy y' hy' hyy => hinjY' y hy y' hy' hyy)]
      have hsum : (∑ y ∈ Y, star (Paqbr83C3.char2 xh.2 y.2)
            * Paqbr83C3.char2 xh'.2 y.2)
          = star ((horiz84A1 X Y * (horiz84A1 X Y)ᴴ)
              ⟨xh, hxh⟩ ⟨xh', hxh'⟩) := by
        rw [Matrix.mul_apply, star_sum, ← Finset.sum_coe_sort Y
          (fun y => star (Paqbr83C3.char2 xh.2 y.2)
            * Paqbr83C3.char2 xh'.2 y.2)]
        apply Finset.sum_congr rfl
        intro y _
        rw [Matrix.conjTranspose_apply, horiz84A1_apply, horiz84A1_apply,
          star_mul, star_star, mul_comm]
      rw [hsum, hgram]
      simp [Matrix.one_apply_ne hne]
  exact ⟨hspec2, hinjX', hinjY', hcardX, hcardY, hgram, hcolGram,
    hAorth, hlaw', e, hunit, hunitary⟩

/-- The `∀ l j` chart form is **false** in the `s ∤ n` branch already
for the singleton spectral pair at `s = 3`: chart at tag `1` is empty,
chart at tag `0` is a singleton.  P3's conclusion is the horizontal
projection pair above, not per-chart pairs (that is P5, `s ∣ n`). -/
theorem not_forall_chart_spectralPair2_84A1 :
    ¬ ∀ l j : ZMod 3,
      Paqbr83C3.SpectralPair2
        (Paqbr83C3.chartOf ({0} :
          Finset (ZMod 3 × (ZMod (2 ^ 1) × ZMod (5 ^ 1)))) l)
        (Paqbr83C3.chartOf ({0} :
          Finset (ZMod 3 × (ZMod (2 ^ 1) × ZMod (5 ^ 1)))) j) := by
  intro h
  have hcard := (h 1 0).1
  have hempty : Paqbr83C3.chartOf ({0} :
        Finset (ZMod 3 × (ZMod (2 ^ 1) × ZMod (5 ^ 1)))) 1 = ∅ := by
    ext h'
    rw [Paqbr83C3.mem_chartOf]
    simp only [Finset.mem_singleton, Finset.notMem_empty, iff_false]
    intro hh
    have h1 : (1 : ZMod 3) = 0 := congrArg Prod.fst hh
    exact (by decide : (1 : ZMod 3) ≠ 0) h1
  have hsingle : Paqbr83C3.chartOf ({0} :
        Finset (ZMod 3 × (ZMod (2 ^ 1) × ZMod (5 ^ 1)))) 0
      = {(0, 0)} := by
    ext h'
    rw [Paqbr83C3.mem_chartOf]
    simp [Prod.ext_iff]
  rw [hempty, hsingle] at hcard
  simp at hcard

/-- Regression: main theorem truly applied at `s = 3, q = 2, r = 5`,
singleton spectral pair (`s ∤ 1`), giving the horizontal projection
pair. -/
example :
    Paqbr83C3.SpectralPair2
      (({0} : Finset (ZMod 3 × ZMod (2 ^ 1) × ZMod (5 ^ 1))).image Prod.snd)
      (({0} : Finset (ZMod 3 × ZMod (2 ^ 1) × ZMod (5 ^ 1))).image Prod.snd) := by
  have hspec : Paqbr83C3.SpectralPair3
      ({0} : Finset (ZMod 3 × ZMod (2 ^ 1) × ZMod (5 ^ 1)))
      ({0} : Finset (ZMod 3 × ZMod (2 ^ 1) × ZMod (5 ^ 1))) := by
    refine ⟨rfl, ?_, ?_⟩ <;> intro y hy z hz hyz <;>
      simp only [Finset.mem_singleton] at hy hz <;>
      exact absurd (hy.trans hz.symm) hyz
  exact (p3_coprime_s_horizontal84A1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨0, by simp⟩ hspec (by norm_num)).1

end Main

#check @p3_coprime_s_horizontal84A1
#check @b0_reduction84A1
#check @not_forall_chart_spectralPair2_84A1
#print axioms p3_coprime_s_horizontal84A1
#print axioms b0_reduction84A1
#print axioms not_forall_chart_spectralPair2_84A1
#print axioms horiz_gram84A1

end Paqbr84A1
