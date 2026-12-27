module

public import Mathlib
public import PaqBRC.PaqbrBatch89B1
public import PaqBRC.PaqbrBatch89B3

@[expose] public section

/-!
# Batch91 B2: Song–Wang Theorem 2, common-mask-zero branch
# (q-channel strong-induction step)

Source: Song–Wang, arXiv:2611.38476v1, §3.3 Theorem 2, Case 1
(common part mask zero), as reconstructed in the batch91
paper supplement §B.3: each part has equal counts across the
`q` lifts of every base residue, matched groups are formed
entirely *within* each part, the same unitary `q`-Fourier
channel splitting is applied to all `P_i` and `H_β`, the
family conditions and the parent `R_d` transfer to every
channel (the factor `q` is a unit mod `p`), strong induction
on the `q`-exponent gives child `R_{d+1}` on every channel,
and the component correspondence lifts back.  This branch does
**not** force the child totals `σ_i` to be equal; `totals_eq`
is not used.

## Exact form of the mask-zero hypothesis

`hmask` below is the usable form of "common part mask zero
at the primitive root" (supplement §B.2–B.3): for every part
`β`, every base residue `s < q^(e-1)` and every lift
`j < q`, the number of indices in part `β` whose frequency
residue mod `q^e` is `s + j·q^(e-1)` equals the number with
residue `s`.  (In the supplement this equality is derived
from the vanishing mask via relative cyclotomic coefficient
comparison; that derivation is the B1/other-line input, here
the count equality itself is the literal hypothesis, stated
as subtype cardinalities so the part-internal matching can
be built directly.  89B1's `matchedEquiv89` only matches the
whole table and does not control `part` on a matched group,
so the part-internal matching is proved here.)

## Strong-induction hypothesis

`hIH` is the literal Theorem 2 statement at exponent `e - 1`
for arbitrary index type, partition, frequency list, weights,
primitive root, chosen part and depth — written out in full,
no supply `Prop`.  Note it carries no mask/nonzero side
condition (those are the internal branches of Theorem 2);
consequently the branch hypothesis `hnz` (all children
nonzero, in total-weight form) is not needed for this step
once `hIH` is available in full form, and is kept only as
the branch marker.  The chosen part is required nonempty
(`hβ0`), as in the supplement ("nonempty fixed part
sublist"); the same `β0` is used on every channel.
-/

namespace Paqbr91B2

open Finset Matrix

attribute [local instance] Classical.propDecidable

universe u

/-! ## 1. Component weights depend only on mask values -/

/-- If two frequency lists (possibly on different index
types) have the same mask values at every exponent, their
support-component classes and weights coincide. -/
theorem compWeight_eq_of_mask_eq91 {I J : Type*} [Fintype I]
    [Fintype J] {ζ : ℂ} {z : I → ℤ} {z' : J → ℤ}
    (hmask : ∀ d : ℤ, (∑ ξ : I, ζ ^ (d * z ξ))
      = ∑ ξ : J, ζ ^ (d * z' ξ))
    (n : ℕ) (w : ℕ → ℚ) (x : ℕ) :
    Paqbr88B2.compWeight88 ζ z n w x
      = Paqbr88B2.compWeight88 ζ z' n w x := by
  have hadj : ∀ a b : ℕ,
      Paqbr87B2.adjSupp87B2 ζ z n w a b
        ↔ Paqbr87B2.adjSupp87B2 ζ z' n w a b := by
    intro a b
    unfold Paqbr87B2.adjSupp87B2 Paqbr83C1.RowAdj83C1
    have h := hmask ((a : ℤ) - b)
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨h1, h2, h3, h4, h5, fun hh => h6 (h.trans hh)⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨h1, h2, h3, h4, h5, fun hh => h6 (h.symm.trans hh)⟩
  have hcomp : ∀ a b : ℕ,
      Paqbr87B2.compSupp87B2 ζ z n w a b
        ↔ Paqbr87B2.compSupp87B2 ζ z' n w a b := by
    intro a b
    constructor
    · intro h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hadj' ih =>
        exact Relation.ReflTransGen.tail ih
          ((hadj _ _).mp hadj')
    · intro h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hadj' ih =>
        exact Relation.ReflTransGen.tail ih
          ((hadj _ _).mpr hadj')
  unfold Paqbr88B2.compWeight88 Paqbr88B2.compClass88
  congr 1
  ext y
  simp only [Finset.mem_filter, Finset.mem_range]
  exact and_congr_right fun _ => hcomp x y

/-! ## 2. Reindexing projections and orthogonality -/

/-- Reindexing a matrix along a bijection preserves being an
orthogonal projection. -/
theorem isProj_reindex91 {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] (e : J ≃ I) {P : Matrix I I ℂ}
    (hP : Paqbr87B3.IsProj87 P) :
    Paqbr87B3.IsProj87
      (Matrix.of fun a b : J => P (e a) (e b)) := by
  constructor
  · ext a b
    have h := congrFun (congrFun hP.1 (e a)) (e b)
    simpa [Matrix.conjTranspose_apply] using h
  · ext a b
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply]
    have h := congrFun (congrFun hP.2 (e a)) (e b)
    rw [Matrix.mul_apply] at h
    rw [Equiv.sum_comp e (fun κ => P (e a) κ * P κ (e b))]
    exact h

/-- Reindexing preserves a vanishing product. -/
theorem mul_eq_zero_reindex91 {I J : Type*} [Fintype I]
    [Fintype J] [DecidableEq J] (e : J ≃ I)
    {P Q : Matrix I I ℂ} (h : P * Q = 0) :
    (Matrix.of fun a b : J => P (e a) (e b))
        * (Matrix.of fun a b : J => Q (e a) (e b)) = 0 := by
  ext a b
  rw [Matrix.mul_apply]
  have h' := congrFun (congrFun h (e a)) (e b)
  rw [Matrix.mul_apply] at h'
  simp only [Matrix.of_apply, Matrix.zero_apply] at h' ⊢
  rw [Equiv.sum_comp e (fun κ => P (e a) κ * Q κ (e b))]
  exact h'

/-! ## 3. Diagonal phases commuting with the DFT matrix -/

/-- `diag φ * U = U * diag ψ` when `φ a = ψ b` at every
nonzero entry of `U`. -/
theorem diagonal_mul_eq_mul_diagonal91 {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {φ : I → ℂ} {ψ : J → ℂ} {U : Matrix I J ℂ}
    (h : ∀ a b, U a b ≠ 0 → φ a = ψ b) :
    Matrix.diagonal φ * U = U * Matrix.diagonal ψ := by
  ext a b
  rw [Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_eq_single a (fun κ _ hκ => by
      rw [Matrix.diagonal_apply_ne _ (Ne.symm hκ), zero_mul])
      (by simp),
    Finset.sum_eq_single b (fun κ _ hκ => by
      rw [Matrix.diagonal_apply_ne _ hκ, mul_zero])
      (by simp)]
  by_cases hU : U a b = 0
  · simp [hU]
  · simp [Matrix.diagonal_apply_eq, h a b hU, mul_comm]

/-- `Uᴴ * diag φ = diag ψ * Uᴴ` when `φ a = ψ b` at every
nonzero entry of `U`. -/
theorem conjTranspose_mul_diagonal91 {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {φ : I → ℂ} {ψ : J → ℂ} {U : Matrix I J ℂ}
    (h : ∀ a b, U a b ≠ 0 → φ a = ψ b) :
    Uᴴ * Matrix.diagonal φ
      = Matrix.diagonal ψ * Uᴴ := by
  have h1 := diagonal_mul_eq_mul_diagonal91
    (φ := fun a => starRingEnd ℂ (φ a))
    (ψ := fun b => starRingEnd ℂ (ψ b)) (U := U)
    (fun a b hab => by rw [h a b hab])
  have h2 := congrArg Matrix.conjTranspose h1
  have hdiag : ∀ θ : I → ℂ,
      (Matrix.diagonal (fun a => starRingEnd ℂ (θ a)))ᴴ
        = Matrix.diagonal θ := by
    intro θ
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
    · simp [Matrix.conjTranspose_apply,
        Matrix.diagonal_apply_ne _ hab,
        Matrix.diagonal_apply_ne _ (Ne.symm hab)]
  have hdiag' : ∀ θ : J → ℂ,
      (Matrix.diagonal (fun b => starRingEnd ℂ (θ b)))ᴴ
        = Matrix.diagonal θ := by
    intro θ
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
    · simp [Matrix.conjTranspose_apply,
        Matrix.diagonal_apply_ne _ hab,
        Matrix.diagonal_apply_ne _ (Ne.symm hab)]
  simp only [Matrix.conjTranspose_mul, hdiag, hdiag'] at h2
  exact h2

/-! ## 4. Part-internal matched presentation

Matched groups are formed inside each part: the base type
`G91` records the part `β`, the base residue `s < T`, and a
chosen index of part `β` and residue `s` mod `qT`.  Equal
lift counts inside the part give `G91 × Fin q ≃ I` with
`part` constant on each matched group — the point where
89B1's whole-table matching does not suffice. -/

abbrev G91 {I : Type*} [Fintype I] [DecidableEq I] {p : ℕ}
    (part : I → Fin p) (z : I → ℤ) (q T : ℕ) :=
  Σ β : Fin p, Σ s : Fin T,
    {ξ : I // part ξ = β
      ∧ Paqbr89B1.res89 z (q * T) ξ = s.val}

/-- Part of a base index. -/
def part91 {I : Type*} [Fintype I] [DecidableEq I] {p : ℕ}
    (part : I → Fin p) (z : I → ℤ) (q T : ℕ) :
    G91 part z q T → Fin p :=
  fun g => g.1

/-- Base frequency of a base index (its residue `s < T`). -/
def z91 {I : Type*} [Fintype I] [DecidableEq I] {p : ℕ}
    (part : I → Fin p) (z : I → ℤ) (q T : ℕ) :
    G91 part z q T → ℤ :=
  fun g => (g.2.1.val : ℤ)

section Matched

variable {I : Type*} [Fintype I] [DecidableEq I] {p q T : ℕ}
  {part : I → Fin p} {z : I → ℤ}
  (hmask : ∀ β : Fin p, ∀ s : ℕ, s < T → ∀ j : ℕ, j < q →
    Fintype.card {ξ : I // part ξ = β
        ∧ Paqbr89B1.res89 z (q * T) ξ = s + j * T}
      = Fintype.card {ξ : I // part ξ = β
          ∧ Paqbr89B1.res89 z (q * T) ξ = s})

/-- Fiber equivalence inside one part, from equal lift
counts. -/
noncomputable def fiberEquiv91 (β : Fin p) (s : ℕ) (hs : s < T)
    (j : ℕ) (hj : j < q) :
    {ξ : I // part ξ = β
        ∧ Paqbr89B1.res89 z (q * T) ξ = s}
      ≃ {ξ : I // part ξ = β
          ∧ Paqbr89B1.res89 z (q * T) ξ = s + j * T} :=
  Fintype.equivOfCardEq (hmask β s hs j hj).symm

/-- The part-internal matched-presentation map. -/
noncomputable def matchedMap91 :
    G91 part z q T × Fin q → I :=
  fun a => (fiberEquiv91 hmask a.1.1 a.1.2.1.val a.1.2.1.isLt
    a.2.val a.2.isLt a.1.2.2).1

theorem part_matchedMap91 (a : G91 part z q T × Fin q) :
    part (matchedMap91 hmask a) = part91 part z q T a.1 :=
  (fiberEquiv91 hmask a.1.1 a.1.2.1.val a.1.2.1.isLt
    a.2.val a.2.isLt a.1.2.2).2.1

theorem res_matchedMap91 (a : G91 part z q T × Fin q) :
    Paqbr89B1.res89 z (q * T) (matchedMap91 hmask a)
      = a.1.2.1.val + a.2.val * T :=
  (fiberEquiv91 hmask a.1.1 a.1.2.1.val a.1.2.1.isLt
    a.2.val a.2.isLt a.1.2.2).2.2

theorem matchedMap91_bijective (hq : 0 < q) (hT : 0 < T) :
    Function.Bijective (matchedMap91 hmask) := by
  constructor
  · rintro ⟨⟨β, s, ξ₀⟩, j⟩ ⟨⟨β', s', ξ₀'⟩, j'⟩ h
    have hβ : β = β' := by
      have h1 := part_matchedMap91 hmask
        (⟨⟨β, s, ξ₀⟩, j⟩ : G91 part z q T × Fin q)
      have h2 := part_matchedMap91 hmask
        (⟨⟨β', s', ξ₀'⟩, j'⟩ : G91 part z q T × Fin q)
      rw [h] at h1
      exact h1.symm.trans h2
    have hres : s.val + j.val * T = s'.val + j'.val * T := by
      have h1 := res_matchedMap91 hmask
        (⟨⟨β, s, ξ₀⟩, j⟩ : G91 part z q T × Fin q)
      have h2 := res_matchedMap91 hmask
        (⟨⟨β', s', ξ₀'⟩, j'⟩ : G91 part z q T × Fin q)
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
    subst hβ; subst hs_eq; subst hj_eq
    have hξ : ξ₀ = ξ₀' := by
      apply (fiberEquiv91 hmask β s.val s.isLt j.val
        j.isLt).injective
      apply Subtype.ext
      exact h
    subst hξ
    rfl
  · intro ξ
    set t := Paqbr89B1.res89 z (q * T) ξ with htdef
    have ht : t < q * T :=
      Paqbr89B1.res89_lt z (Nat.mul_pos hq hT) ξ
    set s := t % T with hsdef
    set j := t / T with hjdef
    have hs : s < T := Nat.mod_lt t hT
    have hj : j < q := by
      rw [hjdef, Nat.div_lt_iff_lt_mul hT]
      exact ht
    have ht_eq : t = s + j * T := by
      rw [hsdef, hjdef, mul_comm]
      exact (Nat.mod_add_div t T).symm
    refine ⟨⟨⟨part ξ, ⟨s, hs⟩,
      (fiberEquiv91 hmask (part ξ) s hs j hj).symm
        ⟨ξ, rfl, ht_eq⟩⟩, ⟨j, hj⟩⟩, ?_⟩
    show matchedMap91 hmask _ = ξ
    unfold matchedMap91
    simp

/-- **Part-internal matched presentation**: equal lift counts
inside every part give `e : G91 × Fin q ≃ I` with `part`
constant on matched groups and residues `s + jT`. -/
noncomputable def matchedEquiv91 (hq : 0 < q) (hT : 0 < T) :
    G91 part z q T × Fin q ≃ I :=
  Equiv.ofBijective (matchedMap91 hmask)
    (matchedMap91_bijective hmask hq hT)

theorem part_matchedEquiv91 (hq : 0 < q) (hT : 0 < T)
    (a : G91 part z q T × Fin q) :
    part (matchedEquiv91 hmask hq hT a)
      = part91 part z q T a.1 :=
  part_matchedMap91 hmask a

theorem res_matchedEquiv91 (hq : 0 < q) (hT : 0 < T)
    (a : G91 part z q T × Fin q) :
    Paqbr89B1.res89 z (q * T) (matchedEquiv91 hmask hq hT a)
      = a.1.2.1.val + a.2.val * T :=
  res_matchedMap91 hmask a

/-- Character value at a matched index equals the matched-list
value. -/
theorem zpow_matchedEquiv91 (hq : 0 < q) (hT : 0 < T)
    {ζ : ℂ} (hζ0 : ζ ≠ 0) (hζL : ζ ^ ((q * T : ℕ) : ℤ) = 1)
    (d : ℤ) (a : G91 part z q T × Fin q) :
    ζ ^ (d * z (matchedEquiv91 hmask hq hT a))
      = ζ ^ (d * Paqbr87B2.matchedFreq87B2
          (z91 part z q T) q T a) := by
  rw [Paqbr89B1.zpow_res89 hζ0 (Nat.mul_pos hq hT) hζL z _ d,
    res_matchedEquiv91 hmask hq hT a]
  congr 1

include hmask in
/-- Mask of the actual list equals mask of the matched
list. -/
theorem mask_matched91 (hq : 0 < q) (hT : 0 < T)
    {ζ : ℂ} (hζ0 : ζ ≠ 0) (hζL : ζ ^ ((q * T : ℕ) : ℤ) = 1)
    (d : ℤ) :
    (∑ ξ : I, ζ ^ (d * z ξ))
      = ∑ a : G91 part z q T × Fin q,
          ζ ^ (d * Paqbr87B2.matchedFreq87B2
            (z91 part z q T) q T a) := by
  rw [← Equiv.sum_comp (matchedEquiv91 hmask hq hT)
    (fun ξ => ζ ^ (d * z ξ))]
  apply Finset.sum_congr rfl
  intro a _
  exact zpow_matchedEquiv91 hmask hq hT hζ0 hζL d a

include hmask in
/-- Restriction of the matched equivalence to one part. -/
noncomputable def matchedEquivPart91 (hq : 0 < q) (hT : 0 < T)
    (β : Fin p) :
    ({g : G91 part z q T // part91 part z q T g = β} × Fin q)
      ≃ {ξ : I // part ξ = β} :=
  (show ({g : G91 part z q T // part91 part z q T g = β}
        × Fin q)
      ≃ {a : G91 part z q T × Fin q //
          part91 part z q T a.1 = β} from
    { toFun := fun a => ⟨(a.1.1, a.2), a.1.2⟩
      invFun := fun a => (⟨a.1.1, a.2⟩, a.1.2)
      left_inv := fun a => rfl
      right_inv := fun a => rfl }).trans
    (Equiv.subtypeEquiv (matchedEquiv91 hmask hq hT)
      (fun a => by
        rw [part_matchedEquiv91 hmask hq hT a]))

include hmask in
/-- Mask of one part's sublist equals mask of the matched
sublist over that part. -/
theorem mask_part_matched91 (hq : 0 < q) (hT : 0 < T)
    {ζ : ℂ} (hζ0 : ζ ≠ 0) (hζL : ζ ^ ((q * T : ℕ) : ℤ) = 1)
    (β : Fin p) (d : ℤ) :
    (∑ ξ : {ξ : I // part ξ = β}, ζ ^ (d * z ξ.1))
      = ∑ a : {g : G91 part z q T // part91 part z q T g = β}
            × Fin q,
          ζ ^ (d * Paqbr87B2.matchedFreq87B2
            (fun g => z91 part z q T g.1) q T a) := by
  rw [← Equiv.sum_comp (matchedEquivPart91 hmask hq hT β)
    (fun ξ : {ξ : I // part ξ = β} => ζ ^ (d * z ξ.1))]
  apply Finset.sum_congr rfl
  rintro ⟨⟨g, hg⟩, j⟩ _
  show ζ ^ (d * z (matchedEquiv91 hmask hq hT (g, j))) = _
  rw [zpow_matchedEquiv91 hmask hq hT hζ0 hζL d (g, j)]
  rfl

end Matched

/-! ## 5. Channel splitting of the family conditions

The same DFT matrix `U` (89B3 `dftU89`) splits every `P_i`
and every dephased `S_i = Ω_i P_i Ω_i*`: since `part` is
constant on matched groups, the diagonal phase `Ω_i`
commutes with `U` up to the channel phase, so
`q⁻¹ Uᴴ S_i U` is block diagonal with blocks the dephased
channel projections.  Orthogonality `S_i S_j = 0` therefore
descends to every channel. -/

theorem diagonal_conjTranspose91 {I : Type*} [DecidableEq I]
    (φ : I → ℂ) :
    (Matrix.diagonal φ)ᴴ
      = Matrix.diagonal (fun a => starRingEnd ℂ (φ a)) := by
  ext a b
  by_cases hab : a = b
  · subst hab
    simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
  · simp [Matrix.conjTranspose_apply,
      Matrix.diagonal_apply_ne _ hab,
      Matrix.diagonal_apply_ne _ (Ne.symm hab)]

/-- **Dephased orthogonality descends to channels**
(supplement §B.3): if the dephased matched projections are
pairwise orthogonal, so are the dephased channel
projections, for every channel `s`. -/
theorem horth_channel91 {G : Type*} [Fintype G] [DecidableEq G]
    {p q T : ℕ} (hq : 0 < q) (hT : 0 < T)
    {ω ζ : ℂ} (hζ : IsPrimitiveRoot ζ (q * T))
    (part' : G → Fin p) (z' : G → ℤ) (w : Fin p → ℕ → ℚ)
    (horth : ∀ i j : Fin p, i ≠ j →
      Paqbr87B3.conjPhase87
          (Paqbr87B3.omegaPhase87 ω i
            (fun a : G × Fin q => part' a.1))
          (Paqbr87B2.proj87B2 ζ
            (Paqbr87B2.matchedFreq87B2 z' q T) (q * T) (w i))
        * Paqbr87B3.conjPhase87
            (Paqbr87B3.omegaPhase87 ω j
              (fun a : G × Fin q => part' a.1))
            (Paqbr87B2.proj87B2 ζ
              (Paqbr87B2.matchedFreq87B2 z' q T) (q * T) (w j))
        = 0)
    (s : Fin q) (i j : Fin p) (hij : i ≠ j) :
    Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω i part')
        (Paqbr87B2.proj87B2 (ζ ^ q) z' T
          (Paqbr87B2.channelWeight87B2 q (w i) s.val))
      * Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω j part')
          (Paqbr87B2.proj87B2 (ζ ^ q) z' T
            (Paqbr87B2.channelWeight87B2 q (w j) s.val))
      = 0 := by
  classical
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (Nat.mul_pos hq hT).ne'
  have hstar : star ζ = ζ⁻¹ := by
    rw [Complex.star_def,
      ← Complex.inv_eq_conj
        (hζ.norm'_eq_one (Nat.mul_pos hq hT).ne')]
  set U : Matrix (G × Fin q) (Fin q × G) ℂ :=
    Paqbr89B3.dftU89 ζ q T with hUdef
  set φm : Fin p → (G × Fin q) → ℂ := fun i =>
    Paqbr87B3.omegaPhase87 ω i (fun a => part' a.1) with hφm
  set φc : Fin p → (Fin q × G) → ℂ := fun i a =>
    Paqbr87B3.omegaPhase87 ω i part' a.2 with hφc
  set P : Fin p → Matrix (G × Fin q) (G × Fin q) ℂ := fun i =>
    Paqbr87B2.proj87B2 ζ (Paqbr87B2.matchedFreq87B2 z' q T)
      (q * T) (w i) with hPdef
  set S : Fin p → Matrix (G × Fin q) (G × Fin q) ℂ := fun i =>
    Paqbr87B3.conjPhase87 (φm i) (P i) with hSdef
  set B : Fin p → Matrix (Fin q × G) (Fin q × G) ℂ := fun i =>
    Paqbr89B3.chanBlock89 ζ z' q T (w i) with hBdef
  set C : Fin p → Matrix (Fin q × G) (Fin q × G) ℂ := fun i =>
    Paqbr87B3.conjPhase87 (φc i) (B i) with hCdef
  have hphase : ∀ (i : Fin p) (a : G × Fin q) (b : Fin q × G),
      U a b ≠ 0 → φm i a = φc i b := by
    intro i a b hab
    by_cases hgg : a.1 = b.2
    · show Paqbr87B3.omegaPhase87 ω i (fun a => part' a.1) a
        = Paqbr87B3.omegaPhase87 ω i part' b.2
      simp only [Paqbr87B3.omegaPhase87, hgg]
    · exfalso
      apply hab
      rw [hUdef, Paqbr89B3.dftU89_apply]
      simp only [hgg, ↓reduceIte]
  have hdiag1 : ∀ i : Fin p,
      Matrix.diagonal (φc i) * Uᴴ
        = Uᴴ * Matrix.diagonal (φm i) := fun i =>
    (conjTranspose_mul_diagonal91 (hphase i)).symm
  have hdiag2 : ∀ i : Fin p,
      U * (Matrix.diagonal (φc i))ᴴ
        = (Matrix.diagonal (φm i))ᴴ * U := by
    intro i
    rw [diagonal_conjTranspose91, diagonal_conjTranspose91]
    exact (diagonal_mul_eq_mul_diagonal91
      (φ := fun a => starRingEnd ℂ (φm i a))
      (ψ := fun b => starRingEnd ℂ (φc i b))
      (fun a b hab => by rw [hphase i a b hab])).symm
  have hC : ∀ i : Fin p,
      C i = (q : ℂ)⁻¹ • (Uᴴ * S i * U) := by
    intro i
    have h1 : Matrix.diagonal (φc i)
          * (Uᴴ * P i * U) * (Matrix.diagonal (φc i))ᴴ
        = Uᴴ * (Matrix.diagonal (φm i) * P i
            * (Matrix.diagonal (φm i))ᴴ) * U := by
      calc Matrix.diagonal (φc i) * (Uᴴ * P i * U)
            * (Matrix.diagonal (φc i))ᴴ
          = (Matrix.diagonal (φc i) * Uᴴ) * P i
              * (U * (Matrix.diagonal (φc i))ᴴ) := by
            simp only [Matrix.mul_assoc]
        _ = (Uᴴ * Matrix.diagonal (φm i)) * P i
              * ((Matrix.diagonal (φm i))ᴴ * U) := by
            rw [hdiag1 i, hdiag2 i]
        _ = Uᴴ * (Matrix.diagonal (φm i) * P i
              * (Matrix.diagonal (φm i))ᴴ) * U := by
            simp only [Matrix.mul_assoc]
    show Paqbr87B3.conjPhase87 (φc i) (B i) = _
    rw [hBdef]
    simp only [Paqbr89B3.chanBlock89, Paqbr87B3.conjPhase87,
      Matrix.mul_smul, Matrix.smul_mul]
    rw [← hUdef, h1]
    rfl
  have hUU : U * Uᴴ
      = (q : ℂ) • (1 : Matrix (G × Fin q) (G × Fin q) ℂ) :=
    Paqbr89B3.dftU89_mul_conjTranspose hq hT hζ hζ0 hstar
  have hCprod : C i * C j = 0 := by
    have hXY : (Uᴴ * S i * U) * (Uᴴ * S j * U) = 0 := by
      calc (Uᴴ * S i * U) * (Uᴴ * S j * U)
          = Uᴴ * S i * (U * Uᴴ) * S j * U := by
            simp only [Matrix.mul_assoc]
        _ = (q : ℂ) • (Uᴴ * (S i * S j) * U) := by
            rw [hUU]
            simp only [Matrix.mul_assoc, Matrix.mul_smul,
              Matrix.smul_mul, Matrix.mul_one]
        _ = 0 := by
            have h0 : S i * S j = 0 := horth i j hij
            rw [h0]
            simp
    rw [hC i, hC j, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hXY, smul_zero]
  -- Extract the `(s, ·)` diagonal block.
  ext g g'
  have hentry : (C i * C j) (s, g) (s, g')
      = ζ ^ ((s : ℤ) * (z' g' - z' g))
        * (Paqbr87B3.conjPhase87
              (Paqbr87B3.omegaPhase87 ω i part')
              (Paqbr87B2.proj87B2 (ζ ^ q) z' T
                (Paqbr87B2.channelWeight87B2 q (w i) s.val))
            * Paqbr87B3.conjPhase87
              (Paqbr87B3.omegaPhase87 ω j part')
              (Paqbr87B2.proj87B2 (ζ ^ q) z' T
                (Paqbr87B2.channelWeight87B2 q (w j) s.val)))
          g g' := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm,
      Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g'' _
    rw [Finset.sum_eq_single s]
    · show C i (s, g) (s, g'') * C j (s, g'') (s, g') = _
      rw [hCdef]
      simp only [Paqbr87B3.conjPhase_entry87]
      simp only [hBdef]
      rw [Paqbr89B3.chanBlock89_entry hq hT hζ hζ0
          hstar z' (w i) s s g g'',
        Paqbr89B3.chanBlock89_entry hq hT hζ hζ0
          hstar z' (w j) s s g'' g']
      simp only [ite_true]
      have hfac : ζ ^ ((s : ℤ) * (z' g'' - z' g))
            * ζ ^ ((s : ℤ) * (z' g' - z' g''))
          = ζ ^ ((s : ℤ) * (z' g' - z' g)) := by
        rw [← zpow_add₀ hζ0]
        congr 1
        ring
      simp only [hφc]
      rw [← hfac]
      ring
    · intro k _ hk
      show C i (s, g) (k, g'') * C j (k, g'') (s, g') = 0
      rw [hCdef]
      simp only [Paqbr87B3.conjPhase_entry87]
      simp only [hBdef]
      rw [Paqbr89B3.chanBlock89_entry hq hT hζ hζ0
        hstar z' (w i) s k g g'']
      simp only [show ¬ (s = k) from fun h => hk h.symm,
        ↓reduceIte]
      simp
    · simp
  have h0 : (C i * C j) (s, g) (s, g') = 0 := by
    rw [hCprod]
    rfl
  rw [hentry] at h0
  have hζne : ζ ^ ((s : ℤ) * (z' g' - z' g)) ≠ 0 :=
    zpow_ne_zero _ hζ0
  have := (mul_eq_zero.mp h0).resolve_left hζne
  simpa using this

/-! ## 6. Diagonal blocks `H_β` descend to channels -/

/-- Sum over a subtype equals sum over the whole type when
the summand vanishes outside the subtype. -/
theorem sum_subtype_vanish91 {α : Type*} [Fintype α]
    (P : α → Prop) [DecidablePred P] (f : α → ℂ)
    (hf : ∀ x, ¬ P x → f x = 0) :
    (∑ x : {x : α // P x}, f x.1) = ∑ x : α, f x := by
  rw [← Finset.sum_subtype (Finset.univ.filter P)
    (by simp) f]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  exact hf x (by simpa using hx)

/-- A diagonal channel block of a block-diagonal orthogonal
projection (on the part-`P` subtype) is an orthogonal
projection. -/
theorem isProj_diag_block91 {G : Type*} [Fintype G]
    [DecidableEq G] {q : ℕ} (P : G → Prop) [DecidablePred P]
    {C : Matrix {a : Fin q × G // P a.2}
      {a : Fin q × G // P a.2} ℂ}
    (hC : Paqbr87B3.IsProj87 C)
    (hoff : ∀ (k k' : Fin q) (g g' : G)
      (hg : P g) (hg' : P g'), k ≠ k' →
      C ⟨(k, g), hg⟩ ⟨(k', g'), hg'⟩ = 0)
    (s : Fin q) :
    Paqbr87B3.IsProj87
      (Matrix.of fun g g' : {g : G // P g} =>
        C ⟨(s, g.1), g.2⟩ ⟨(s, g'.1), g'.2⟩) := by
  classical
  constructor
  · ext g g'
    have h := congrFun (congrFun hC.1 ⟨(s, g.1), g.2⟩)
      ⟨(s, g'.1), g'.2⟩
    simpa [Matrix.conjTranspose_apply] using h
  · ext g g'
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply]
    have hidem := congrFun (congrFun hC.2 ⟨(s, g.1), g.2⟩)
      ⟨(s, g'.1), g'.2⟩
    rw [Matrix.mul_apply] at hidem
    rw [← hidem]
    -- Both sides equal the sum over all `(k, g'')`, which
    -- collapses to `k = s` and `P g''`.
    set F : Fin q × G → ℂ := fun c =>
      if h : P c.2 then
        C ⟨(s, g.1), g.2⟩ ⟨c, h⟩
          * C ⟨c, h⟩ ⟨(s, g'.1), g'.2⟩
      else 0 with hFdef
    have hFsub : ∀ c : {a : Fin q × G // P a.2},
        F c.1 = C ⟨(s, g.1), g.2⟩ c
          * C c ⟨(s, g'.1), g'.2⟩ := by
      intro c
      rw [hFdef]
      simp only [c.2, ↓reduceDIte]
    have h1 : (∑ c : {a : Fin q × G // P a.2},
          C ⟨(s, g.1), g.2⟩ c * C c ⟨(s, g'.1), g'.2⟩)
        = ∑ c : Fin q × G, F c := by
      exact (Finset.sum_congr rfl
        (fun c _ => (hFsub c).symm)).trans
        (sum_subtype_vanish91 (fun a : Fin q × G => P a.2) F
          (fun c hc => by rw [hFdef]; simp [hc]))
    have h2 : (∑ c : Fin q × G, F c)
        = ∑ g'' : {g : G // P g},
            C ⟨(s, g.1), g.2⟩ ⟨(s, g''.1), g''.2⟩
              * C ⟨(s, g''.1), g''.2⟩ ⟨(s, g'.1), g'.2⟩ := by
      calc (∑ c : Fin q × G, F c)
          = ∑ g'' : G, F (s, g'') := by
            rw [Fintype.sum_prod_type, Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro g'' _
            rw [Finset.sum_eq_single s]
            · intro k _ hk
              rw [hFdef]
              by_cases hP : P g''
              · simp only [hP, ↓reduceDIte]
                rw [hoff s k g.1 g'' g.2 hP
                  (fun h => hk h.symm)]
                simp
              · simp [hP]
            · simp
        _ = ∑ g'' : {g : G // P g}, F (s, g''.1) :=
            (sum_subtype_vanish91 P (fun g'' => F (s, g''))
              (fun g'' hg'' => by
                rw [hFdef]; simp [hg''])).symm
        _ = ∑ g'' : {g : G // P g},
              C ⟨(s, g.1), g.2⟩ ⟨(s, g''.1), g''.2⟩
                * C ⟨(s, g''.1), g''.2⟩ ⟨(s, g'.1), g'.2⟩ := by
            apply Finset.sum_congr rfl
            intro g'' _
            rw [hFdef]
            simp only [g''.2, ↓reduceDIte]
    rw [h1, h2]

/-- Sum of weighted projections is the projection of the
summed weight. -/
theorem proj_sum_weight91 {I : Type*} {p : ℕ} (ζ : ℂ)
    (z : I → ℤ) (n : ℕ) (w : Fin p → ℕ → ℚ) :
    (∑ i, Paqbr87B2.proj87B2 ζ z n (w i))
      = Paqbr87B2.proj87B2 ζ z n (∑ i, w i) := by
  ext ξ η
  simp only [Matrix.sum_apply, Paqbr87B2.proj87B2_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_mul]
  congr 1
  rw [Finset.sum_apply]
  push_cast
  rfl

theorem triple_entry91 {I J : Type*} [Fintype I] [Fintype J]
    (V : Matrix I J ℂ) (M : Matrix I I ℂ) (a b : J) :
    (Vᴴ * M * V) a b
      = ∑ x : I, ∑ y : I, star (V x a) * M x y * V y b := by
  rw [Matrix.mul_apply]
  have step : ∀ y : I, (Vᴴ * M) a y * V y b
      = ∑ x : I, star (V x a) * M x y * V y b := by
    intro y
    rw [Matrix.mul_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Matrix.conjTranspose_apply]
  exact (Finset.sum_congr rfl (fun y _ => step y)).trans
    Finset.sum_comm

/-- **`H_β` descends to channels** (supplement §B.3): if
every diagonal block of `∑ i, P_i` in the matched
presentation is an orthogonal projection, so is every
diagonal block of `∑ i, Q_{i,s}` on every channel. -/
theorem hH_channel91 {G : Type*} [Fintype G] [DecidableEq G]
    {p q T : ℕ} (hq : 0 < q) (hT : 0 < T)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (q * T))
    (part' : G → Fin p) (z' : G → ℤ) (w : Fin p → ℕ → ℚ)
    (hH : ∀ β : Fin p, Paqbr87B3.IsProj87
      (Paqbr87B3.block87 (fun a : G × Fin q => part' a.1) β
        (∑ i, Paqbr87B2.proj87B2 ζ
          (Paqbr87B2.matchedFreq87B2 z' q T) (q * T) (w i))))
    (s : Fin q) (β : Fin p) :
    Paqbr87B3.IsProj87
      (Paqbr87B3.block87 part' β
        (∑ i, Paqbr87B2.proj87B2 (ζ ^ q) z' T
          (Paqbr87B2.channelWeight87B2 q (w i) s.val))) := by
  classical
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (Nat.mul_pos hq hT).ne'
  have hstar : star ζ = ζ⁻¹ := by
    rw [Complex.star_def,
      ← Complex.inv_eq_conj
        (hζ.norm'_eq_one (Nat.mul_pos hq hT).ne')]
  set W : ℕ → ℚ := ∑ i, w i with hWdef
  set Psum : Matrix (G × Fin q) (G × Fin q) ℂ :=
    Paqbr87B2.proj87B2 ζ (Paqbr87B2.matchedFreq87B2 z' q T)
      (q * T) W with hPsumdef
  have hPsum : (∑ i, Paqbr87B2.proj87B2 ζ
        (Paqbr87B2.matchedFreq87B2 z' q T) (q * T) (w i))
      = Psum := proj_sum_weight91 ζ _ _ w
  set U : Matrix (G × Fin q) (Fin q × G) ℂ :=
    Paqbr89B3.dftU89 ζ q T with hUdef
  set Bsum : Matrix (Fin q × G) (Fin q × G) ℂ :=
    Paqbr89B3.chanBlock89 ζ z' q T W with hBsumdef
  -- Restrict everything to part `β`.
  set Uβ : Matrix {a : G × Fin q // part' a.1 = β}
      {a : Fin q × G // part' a.2 = β} ℂ :=
    Matrix.of fun a b => U a.1 b.1 with hUβdef
  set Hβ : Matrix {a : G × Fin q // part' a.1 = β}
      {a : G × Fin q // part' a.1 = β} ℂ :=
    Paqbr87B3.block87 (fun a : G × Fin q => part' a.1) β Psum
    with hHβdef
  have hHβ : Paqbr87B3.IsProj87 Hβ := by
    have h := hH β
    rwa [hPsum] at h
  set Cβ : Matrix {a : Fin q × G // part' a.2 = β}
      {a : Fin q × G // part' a.2 = β} ℂ :=
    Matrix.of fun a b => Bsum a.1 b.1 with hCβdef
  have hUvanish : ∀ (x : G × Fin q) (c : Fin q × G),
      part' x.1 ≠ part' c.2 → U x c = 0 := by
    intro x c hx
    rw [hUdef, Paqbr89B3.dftU89_apply,
      ]
    simp only [show ¬ (x.1 = c.2) from
        fun h => hx (by rw [h]), ↓reduceIte]
  have hCβeq : Cβ = (q : ℂ)⁻¹ • (Uβᴴ * Hβ * Uβ) := by
    ext a b
    show Bsum a.1 b.1 = ((q : ℂ)⁻¹ • (Uβᴴ * Hβ * Uβ)) a b
    rw [Matrix.smul_apply, smul_eq_mul, hBsumdef]
    simp only [Paqbr89B3.chanBlock89, Matrix.smul_apply,
      smul_eq_mul, ← hUdef]
    congr 1
    show (Uᴴ * Psum * U) a.1 b.1 = (Uβᴴ * Hβ * Uβ) a b
    rw [triple_entry91 U Psum a.1 b.1, triple_entry91 Uβ Hβ a b]
    symm
    calc (∑ x : {a : G × Fin q // part' a.1 = β},
            ∑ y : {a : G × Fin q // part' a.1 = β},
              star (Uβ x a) * Hβ x y * Uβ y b)
        = ∑ x : {a : G × Fin q // part' a.1 = β},
            ∑ y : G × Fin q,
              star (U x.1 a.1) * Psum x.1 y
                * U y b.1 := by
          apply Finset.sum_congr rfl
          intro x _
          exact sum_subtype_vanish91 (fun y : G × Fin q =>
            part' y.1 = β)
            (fun y => star (U x.1 a.1) * Psum x.1 y
              * U y b.1)
            (fun y hy => by
              rw [hUvanish y b.1 (by rw [b.2]; exact hy)]
              simp)
      _ = ∑ x : G × Fin q, ∑ y : G × Fin q,
            star (U x a.1) * Psum x y * U y b.1 :=
          sum_subtype_vanish91 (fun x : G × Fin q =>
            part' x.1 = β)
            (fun x => ∑ y : G × Fin q,
              star (U x a.1) * Psum x y * U y b.1)
            (fun x hx => by
              rw [hUvanish x a.1 (by rw [a.2]; exact hx)]
              simp)
  have hUU : U * Uᴴ
      = (q : ℂ) • (1 : Matrix (G × Fin q) (G × Fin q) ℂ) :=
    Paqbr89B3.dftU89_mul_conjTranspose hq hT hζ hζ0 hstar
  have hUUβ : Uβ * Uβᴴ
      = (q : ℂ) • (1 : Matrix {a : G × Fin q // part' a.1 = β}
          {a : G × Fin q // part' a.1 = β} ℂ) := by
    ext a b
    have h1 : (Uβ * Uβᴴ) a b
        = ∑ c : Fin q × G,
            U a.1 c * star (U b.1 c) := by
      rw [Matrix.mul_apply]
      exact sum_subtype_vanish91 (fun c : Fin q × G =>
        part' c.2 = β)
        (fun c => U a.1 c * star (U b.1 c))
        (fun c hc => by
          rw [hUvanish a.1 c (by rw [a.2]; exact fun h => hc h.symm)]
          simp)
    have h2 : (U * Uᴴ) a.1 b.1
        = ∑ c : Fin q × G,
            U a.1 c * star (U b.1 c) := by
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro c _
      rw [Matrix.conjTranspose_apply]
    rw [h1, ← h2, hUU]
    by_cases hab : a = b
    · subst hab
      simp
    · have hab1 : a.1 ≠ b.1 :=
        fun h => hab (Subtype.ext h)
      simp [Matrix.smul_apply, Matrix.one_apply_ne hab,
        Matrix.one_apply_ne hab1]
  have hCβ : Paqbr87B3.IsProj87 Cβ := by
    constructor
    · rw [hCβeq]
      simp only [Matrix.conjTranspose_smul,
        Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hHβ.1,
        Matrix.mul_assoc, RCLike.star_def]
      simp
    · rw [hCβeq, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hprod : (Uβᴴ * Hβ * Uβ) * (Uβᴴ * Hβ * Uβ)
          = (q : ℂ) • (Uβᴴ * Hβ * Uβ) := by
        calc (Uβᴴ * Hβ * Uβ) * (Uβᴴ * Hβ * Uβ)
            = Uβᴴ * Hβ * (Uβ * Uβᴴ) * Hβ * Uβ := by
              simp only [Matrix.mul_assoc]
          _ = (q : ℂ) • (Uβᴴ * (Hβ * Hβ) * Uβ) := by
              rw [hUUβ]
              simp only [Matrix.mul_assoc, Matrix.mul_smul,
                Matrix.smul_mul, Matrix.mul_one]
          _ = (q : ℂ) • (Uβᴴ * Hβ * Uβ) := by rw [hHβ.2]
      rw [hprod, smul_smul]
      congr 1
      have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
      field_simp
  -- Extract the `s`-channel block and remove the phase.
  set D : Matrix {g : G // part' g = β} {g : G // part' g = β}
      ℂ := Matrix.of fun g g' =>
        Cβ ⟨(s, g.1), g.2⟩ ⟨(s, g'.1), g'.2⟩ with hDdef
  have hD : Paqbr87B3.IsProj87 D :=
    isProj_diag_block91 (fun g => part' g = β) hCβ
      (fun k k' g g' hg hg' hkk => by
        show Bsum (k, g) (k', g') = 0
        rw [hBsumdef, Paqbr89B3.chanBlock89_entry hq hT hζ
          hζ0 hstar z' W k k' g g']
        simp only [hkk, ↓reduceIte]) s
  have hchanW : Paqbr87B2.channelWeight87B2 q W s.val
      = ∑ i, Paqbr87B2.channelWeight87B2 q (w i) s.val := by
    funext t
    simp [Paqbr87B2.channelWeight87B2, hWdef,
      Finset.sum_apply, Finset.mul_sum]
  have hsumQ : (∑ i, Paqbr87B2.proj87B2 (ζ ^ q) z' T
        (Paqbr87B2.channelWeight87B2 q (w i) s.val))
      = Paqbr87B2.proj87B2 (ζ ^ q) z' T
          (Paqbr87B2.channelWeight87B2 q W s.val) := by
    rw [proj_sum_weight91, ← hchanW]
  rw [hsumQ]
  have hblock : Paqbr87B3.block87 part' β
        (Paqbr87B2.proj87B2 (ζ ^ q) z' T
          (Paqbr87B2.channelWeight87B2 q W s.val))
      = Paqbr87B3.conjPhase87
          (fun g : {g : G // part' g = β} =>
            ζ ^ ((s : ℤ) * z' g.1)) D := by
    ext g g'
    rw [Paqbr87B3.block87_apply,
      Paqbr87B3.conjPhase_entry87]
    show Paqbr87B2.proj87B2 (ζ ^ q) z' T
          (Paqbr87B2.channelWeight87B2 q W s.val) g.1 g'.1
        = ζ ^ ((s : ℤ) * z' g.1)
          * Bsum (s, g.1) (s, g'.1)
          * starRingEnd ℂ (ζ ^ ((s : ℤ) * z' g'.1))
    have hstar' : starRingEnd ℂ (ζ ^ ((s : ℤ) * z' g'.1))
        = ζ ^ (-((s : ℤ) * z' g'.1)) :=
      Paqbr87B1.star_zpow_unit hstar _
    rw [hBsumdef, Paqbr89B3.chanBlock89_entry hq hT hζ hζ0
      hstar z' W s s g.1 g'.1, hstar']
    simp only [ite_true]
    have hfac : ζ ^ ((s : ℤ) * z' g.1)
          * ζ ^ ((s : ℤ) * (z' g'.1 - z' g.1))
          * ζ ^ (-((s : ℤ) * z' g'.1)) = 1 := by
      rw [← zpow_add₀ hζ0, ← zpow_add₀ hζ0]
      have hexp : (s : ℤ) * z' g.1
          + (s : ℤ) * (z' g'.1 - z' g.1)
          + -((s : ℤ) * z' g'.1) = 0 := by ring
      rw [hexp, zpow_zero]
    calc Paqbr87B2.proj87B2 (ζ ^ q) z' T
            (Paqbr87B2.channelWeight87B2 q W s.val) g.1 g'.1
        = (ζ ^ ((s : ℤ) * z' g.1)
            * ζ ^ ((s : ℤ) * (z' g'.1 - z' g.1))
            * ζ ^ (-((s : ℤ) * z' g'.1)))
          * Paqbr87B2.proj87B2 (ζ ^ q) z' T
              (Paqbr87B2.channelWeight87B2 q W s.val)
              g.1 g'.1 := by rw [hfac, one_mul]
      _ = ζ ^ ((s : ℤ) * z' g.1)
            * (ζ ^ ((s : ℤ) * (z' g'.1 - z' g.1))
              * Paqbr87B2.proj87B2 (ζ ^ q) z' T
                  (Paqbr87B2.channelWeight87B2 q W s.val)
                  g.1 g'.1)
            * ζ ^ (-((s : ℤ) * z' g'.1)) := by ring
  rw [hblock]
  apply Paqbr87B3.conjPhase_isProj87 _ hD
  intro g
  have hstar' : starRingEnd ℂ (ζ ^ ((s : ℤ) * z' g.1))
      = ζ ^ (-((s : ℤ) * z' g.1)) :=
    Paqbr87B1.star_zpow_unit hstar _
  rw [hstar', ← zpow_add₀ hζ0]
  simp

/-! ## 7. Theorem 2, common-mask-zero branch: the induction step -/

/-- **Theorem 2 (Song–Wang §3.3), common part mask zero
branch** (supplement §B.3): in the unified family
(`p ≠ q` primes, `ω` primitive `p`-th root, `e ≥ 1`, `ζ`
primitive `q^e`-th root, finite index list with parts in
`Fin p`, rational nonnegative weights, each `P_i` and each
diagonal block `H_β` an orthogonal projection, dephased
`P_i` pairwise orthogonal), if every child is nonzero
(total-weight form `hnz`), the common part mask vanishes in
the equal-lift-count form `hmask`, the chosen part `β0` is
nonempty with parent `R_d`, and Theorem 2 holds at exponent
`e - 1` (`hIH`, literal full statement), then every child
has `R_{d+1}` on the full list.  No equality of child totals
is forced or used. -/
theorem theorem2_mask_zero91 {I : Type u} [Fintype I]
    [DecidableEq I] {p q e d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (he : 1 ≤ e) {ω ζ : ℂ}
    (_hω : IsPrimitiveRoot ω p)
    (_hωstar : starRingEnd ℂ ω = ω⁻¹)
    (hζ : IsPrimitiveRoot ζ (q ^ e))
    (part : I → Fin p) {z : I → ℤ} {w : Fin p → ℕ → ℚ}
    (hw : ∀ i x, 0 ≤ w i x)
    (hP : ∀ i, Paqbr87B3.IsProj87
      (Paqbr87B2.proj87B2 ζ z (q ^ e) (w i)))
    (horth : ∀ i j : Fin p, i ≠ j →
      Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω i part)
          (Paqbr87B2.proj87B2 ζ z (q ^ e) (w i))
        * Paqbr87B3.conjPhase87
            (Paqbr87B3.omegaPhase87 ω j part)
            (Paqbr87B2.proj87B2 ζ z (q ^ e) (w j)) = 0)
    (hH : ∀ β : Fin p, Paqbr87B3.IsProj87
      (Paqbr87B3.block87 part β
        (∑ i, Paqbr87B2.proj87B2 ζ z (q ^ e) (w i))))
    (β0 : Fin p) (hβ0 : ∃ ξ : I, part ξ = β0)
    (hparent : Paqbr88B2.RdSupp88 p d ζ
      (fun ξ : {ξ : I // part ξ = β0} => z ξ.1) (q ^ e)
      (∑ i, w i))
    (_hnz : ∀ i, Paqbr87B2.total87B2 (q ^ e) (w i) ≠ 0)
    (hmask : ∀ β : Fin p, ∀ s : ℕ, s < q ^ (e - 1) →
      ∀ j : ℕ, j < q →
      Fintype.card {ξ : I // part ξ = β
          ∧ Paqbr89B1.res89 z (q ^ e) ξ = s + j * q ^ (e - 1)}
        = Fintype.card {ξ : I // part ξ = β
            ∧ Paqbr89B1.res89 z (q ^ e) ξ = s})
    (hIH : ∀ (I' : Type u) [Fintype I'] [DecidableEq I']
      (part' : I' → Fin p) (z' : I' → ℤ)
      (w' : Fin p → ℕ → ℚ) (ζ' : ℂ),
      IsPrimitiveRoot ζ' (q ^ (e - 1)) →
      (∀ i x, 0 ≤ w' i x) →
      (∀ i, Paqbr87B3.IsProj87
        (Paqbr87B2.proj87B2 ζ' z' (q ^ (e - 1)) (w' i))) →
      (∀ i j : Fin p, i ≠ j →
        Paqbr87B3.conjPhase87
            (Paqbr87B3.omegaPhase87 ω i part')
            (Paqbr87B2.proj87B2 ζ' z' (q ^ (e - 1)) (w' i))
          * Paqbr87B3.conjPhase87
              (Paqbr87B3.omegaPhase87 ω j part')
              (Paqbr87B2.proj87B2 ζ' z' (q ^ (e - 1)) (w' j))
          = 0) →
      (∀ β : Fin p, Paqbr87B3.IsProj87
        (Paqbr87B3.block87 part' β
          (∑ i, Paqbr87B2.proj87B2 ζ' z' (q ^ (e - 1))
            (w' i)))) →
      ∀ (β0' : Fin p) (d' : ℕ), (∃ ξ : I', part' ξ = β0') →
      Paqbr88B2.RdSupp88 p d' ζ'
        (fun ξ : {ξ : I' // part' ξ = β0'} => z' ξ.1)
        (q ^ (e - 1)) (∑ i, w' i) →
      ∀ i, Paqbr88B2.RdSupp88 p (d' + 1) ζ' z'
        (q ^ (e - 1)) (w' i)) :
    ∀ i, Paqbr88B2.RdSupp88 p (d + 1) ζ z (q ^ e) (w i) := by
  classical
  set T : ℕ := q ^ (e - 1) with hTdef
  have hq0 : 0 < q := hq.pos
  have hT : 0 < T := pow_pos hq0 _
  have hqe : q ^ e = q * T := by
    rw [hTdef, ← pow_succ']
    congr 1
    omega
  have hζqT : IsPrimitiveRoot ζ (q * T) := by
    rwa [hqe] at hζ
  have hζ0 : ζ ≠ 0 := hζqT.ne_zero (Nat.mul_pos hq0 hT).ne'
  have hζL : ζ ^ ((q * T : ℕ) : ℤ) = 1 := by
    rw [zpow_natCast]
    exact hζqT.pow_eq_one
  have hmaskT : ∀ β : Fin p, ∀ s : ℕ, s < T →
      ∀ j : ℕ, j < q →
      Fintype.card {ξ : I // part ξ = β
          ∧ Paqbr89B1.res89 z (q * T) ξ = s + j * T}
        = Fintype.card {ξ : I // part ξ = β
            ∧ Paqbr89B1.res89 z (q * T) ξ = s} := by
    intro β s hs j hj
    have h := hmask β s hs j hj
    rwa [hqe] at h
  set G : Type u := G91 part z q T with hGdef
  set part' : G → Fin p := part91 part z q T with hpart'def
  set z' : G → ℤ := z91 part z q T with hz'def
  set em : G × Fin q ≃ I := matchedEquiv91 hmaskT hq0 hT
    with hemdef
  -- Matched projection entries are the actual entries.
  have hentry : ∀ (i : Fin p) (a b : G × Fin q),
      Paqbr87B2.proj87B2 ζ
          (Paqbr87B2.matchedFreq87B2 z' q T) (q * T) (w i) a b
        = Paqbr87B2.proj87B2 ζ z (q ^ e) (w i) (em a) (em b) := by
    intro i a b
    rw [hqe, Paqbr87B2.proj87B2_apply,
      Paqbr87B2.proj87B2_apply]
    apply Finset.sum_congr rfl
    intro x _
    have ha := zpow_matchedEquiv91 hmaskT hq0 hT hζ0 hζL
      (x : ℤ) a
    have hb := zpow_matchedEquiv91 hmaskT hq0 hT hζ0 hζL
      (x : ℤ) b
    have hexp : ∀ u v : ℤ, ζ ^ ((x : ℤ) * (u - v))
        = ζ ^ ((x : ℤ) * u) / ζ ^ ((x : ℤ) * v) := by
      intro u v
      rw [mul_sub, zpow_sub₀ hζ0]
    rw [hexp, hexp, ← ha, ← hb]
  have hPm : ∀ i, Paqbr87B3.IsProj87
      (Paqbr87B2.proj87B2 ζ
        (Paqbr87B2.matchedFreq87B2 z' q T) (q * T) (w i)) := by
    intro i
    have hmat : Paqbr87B2.proj87B2 ζ
          (Paqbr87B2.matchedFreq87B2 z' q T) (q * T) (w i)
        = Matrix.of fun a b =>
            Paqbr87B2.proj87B2 ζ z (q ^ e) (w i) (em a)
              (em b) := by
      ext a b
      exact hentry i a b
    rw [hmat]
    exact isProj_reindex91 em (hP i)
  have horthm : ∀ i j : Fin p, i ≠ j →
      Paqbr87B3.conjPhase87
          (Paqbr87B3.omegaPhase87 ω i
            (fun a : G × Fin q => part' a.1))
          (Paqbr87B2.proj87B2 ζ
            (Paqbr87B2.matchedFreq87B2 z' q T) (q * T) (w i))
        * Paqbr87B3.conjPhase87
            (Paqbr87B3.omegaPhase87 ω j
              (fun a : G × Fin q => part' a.1))
            (Paqbr87B2.proj87B2 ζ
              (Paqbr87B2.matchedFreq87B2 z' q T) (q * T) (w j))
        = 0 := by
    intro i j hij
    have hconj : ∀ k : Fin p,
        Paqbr87B3.conjPhase87
            (Paqbr87B3.omegaPhase87 ω k
              (fun a : G × Fin q => part' a.1))
            (Paqbr87B2.proj87B2 ζ
              (Paqbr87B2.matchedFreq87B2 z' q T) (q * T) (w k))
          = Matrix.of fun a b =>
              Paqbr87B3.conjPhase87
                (Paqbr87B3.omegaPhase87 ω k part)
                (Paqbr87B2.proj87B2 ζ z (q ^ e) (w k))
                (em a) (em b) := by
      intro k
      ext a b
      simp only [Matrix.of_apply]
      rw [Paqbr87B3.conjPhase_entry87,
        Paqbr87B3.conjPhase_entry87, hentry k a b]
      have hpa : part (em a) = part' a.1 :=
        part_matchedEquiv91 hmaskT hq0 hT a
      have hpb : part (em b) = part' b.1 :=
        part_matchedEquiv91 hmaskT hq0 hT b
      simp only [Paqbr87B3.omegaPhase87, hpa, hpb]
    rw [hconj i, hconj j]
    exact mul_eq_zero_reindex91 em (horth i j hij)
  have hHm : ∀ β : Fin p, Paqbr87B3.IsProj87
      (Paqbr87B3.block87 (fun a : G × Fin q => part' a.1) β
        (∑ i, Paqbr87B2.proj87B2 ζ
          (Paqbr87B2.matchedFreq87B2 z' q T) (q * T) (w i))) := by
    intro β
    set fβ : {a : G × Fin q // part' a.1 = β}
        ≃ {ξ : I // part ξ = β} :=
      Equiv.subtypeEquiv em (fun a => by
        rw [part_matchedEquiv91 hmaskT hq0 hT a]) with hfβdef
    have hmat : Paqbr87B3.block87
          (fun a : G × Fin q => part' a.1) β
          (∑ i, Paqbr87B2.proj87B2 ζ
            (Paqbr87B2.matchedFreq87B2 z' q T) (q * T) (w i))
        = Matrix.of fun a b =>
            Paqbr87B3.block87 part β
              (∑ i, Paqbr87B2.proj87B2 ζ z (q ^ e) (w i))
              (fβ a) (fβ b) := by
      ext a b
      simp only [Matrix.of_apply]
      rw [Paqbr87B3.block87_apply, Paqbr87B3.block87_apply,
        Matrix.sum_apply, Matrix.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      exact hentry i a.1 b.1
    rw [hmat]
    exact isProj_reindex91 fβ (hH β)
  -- The chosen part is nonempty in the base list.
  have hβ0G : ∃ g : G, part' g = β0 := by
    obtain ⟨ξ, hξ⟩ := hβ0
    set t := Paqbr89B1.res89 z (q * T) ξ with htdef
    have ht : t < q * T :=
      Paqbr89B1.res89_lt z (Nat.mul_pos hq0 hT) ξ
    set s0 := t % T with hs0def
    set j0 := t / T with hj0def
    have hs0 : s0 < T := Nat.mod_lt t hT
    have hj0 : j0 < q := by
      rw [hj0def, Nat.div_lt_iff_lt_mul hT]
      exact ht
    have ht_eq : t = s0 + j0 * T := by
      rw [hs0def, hj0def, mul_comm]
      exact (Nat.mod_add_div t T).symm
    have hpos : 0 < Fintype.card {ξ : I // part ξ = β0
        ∧ Paqbr89B1.res89 z (q * T) ξ = s0} := by
      rw [← hmaskT β0 s0 hs0 j0 hj0]
      exact Fintype.card_pos_iff.mpr
        ⟨⟨ξ, hξ, ht_eq⟩⟩
    obtain ⟨ξ', hξ'part, hξ'res⟩ :=
      Fintype.card_pos_iff.mp hpos
    exact ⟨⟨β0, ⟨s0, hs0⟩, ⟨ξ', hξ'part, hξ'res⟩⟩, rfl⟩
  -- Parent `R_d` on every channel.
  have hζq : IsPrimitiveRoot (ζ ^ q) T := by
    have h := hζqT.pow_of_dvd (p := q) hq0.ne' ⟨T, rfl⟩
    rwa [Nat.mul_div_cancel_left T hq0] at h
  have hstarζ : star ζ = ζ⁻¹ := by
    rw [Complex.star_def,
      ← Complex.inv_eq_conj
        (hζqT.norm'_eq_one (Nat.mul_pos hq0 hT).ne')]
  have hparentchan : ∀ s : Fin q,
      Paqbr88B2.RdSupp88 p d (ζ ^ q)
        (fun g : {g : G // part' g = β0} => z' g.1) T
        (∑ i, Paqbr87B2.channelWeight87B2 q (w i) s.val) := by
    intro s t ht
    set W : ℕ → ℚ := ∑ i, w i with hWdef
    have hchanW : (∑ i, Paqbr87B2.channelWeight87B2 q
          (w i) s.val)
        = Paqbr87B2.channelWeight87B2 q W s.val := by
      funext u
      simp [Paqbr87B2.channelWeight87B2, hWdef,
        Finset.sum_apply, Finset.mul_sum]
    rw [hchanW,
      Paqbr88B2.compWeight_channel88 hq0 hT hζqT hζ0
        (fun g : {g : G // part' g = β0} => z' g.1) W
        s.isLt ht]
    have hcomp : Paqbr88B2.compWeight88 ζ
          (Paqbr87B2.matchedFreq87B2
            (fun g : {g : G // part' g = β0} => z' g.1) q T)
          (q * T) W (s.val + q * t)
        = Paqbr88B2.compWeight88 ζ
            (fun ξ : {ξ : I // part ξ = β0} => z ξ.1)
            (q ^ e) W (s.val + q * t) := by
      rw [hqe]
      exact (compWeight_eq_of_mask_eq91
        (fun dd => mask_part_matched91 hmaskT hq0 hT hζ0 hζL
          β0 dd) (q * T) W (s.val + q * t)).symm
    rw [hcomp]
    have hbound : s.val + q * t < q ^ e := by
      rw [hqe]
      calc s.val + q * t < q + q * t := by
            have := s.isLt
            omega
        _ = q * (t + 1) := by ring
        _ ≤ q * T := Nat.mul_le_mul_left q ht
    have hpar := hparent (s.val + q * t) hbound
    have hmul := Paqbr83C1.inLocal_mul_int83C1
      (q := (q : ℤ)) hpar
    have hcast : (((q : ℤ) : ℚ))
          * Paqbr88B2.compWeight88 ζ
              (fun ξ : {ξ : I // part ξ = β0} => z ξ.1)
              (q ^ e) W (s.val + q * t)
        = (q : ℚ) * Paqbr88B2.compWeight88 ζ
            (fun ξ : {ξ : I // part ξ = β0} => z ξ.1)
            (q ^ e) W (s.val + q * t) := by
      push_cast
      ring
    rwa [hcast] at hmul
  -- Apply `hIH` on every channel, then lift back.
  intro i
  have hchanRd : ∀ s : ℕ, s < q →
      Paqbr88B2.RdSupp88 p (d + 1) (ζ ^ q) z' T
        (Paqbr87B2.channelWeight87B2 q (w i) s) := by
    intro s hs
    exact hIH G part' z'
      (fun k => Paqbr87B2.channelWeight87B2 q (w k) s)
      (ζ ^ q) hζq
      (fun k x => by
        simp only [Paqbr87B2.channelWeight87B2]
        exact mul_nonneg (by positivity) (hw k _))
      (fun k => Paqbr89B3.channel_isProj89 hq0 hT hζqT hζ0
        hstarζ z' (w k) (hPm k).1 (hPm k).2 ⟨s, hs⟩)
      (fun k l hkl => horth_channel91 hq0 hT hζqT part' z'
        w horthm ⟨s, hs⟩ k l hkl)
      (fun β => hH_channel91 hq0 hT hζqT part' z' w hHm
        ⟨s, hs⟩ β)
      β0 d hβ0G (hparentchan ⟨s, hs⟩) i
  have hpq' : ¬ p ∣ q := by
    intro hdiv
    have hcop : Nat.Coprime p q :=
      (Nat.coprime_primes hp hq).mpr hpq
    have h1 : p ∣ 1 := by
      have h := Nat.dvd_gcd (dvd_refl p) hdiv
      rwa [hcop] at h
    exact hp.not_dvd_one h1
  have hmatchedRd : Paqbr88B2.RdSupp88 p (d + 1) ζ
      (Paqbr87B2.matchedFreq87B2 z' q T) (q * T) (w i) :=
    Paqbr89B3.rdSupp_of_channels89 hp hpq' hq0 hT hζqT hζ0
      z' (w i) hchanRd
  intro x hx
  have hcomp : Paqbr88B2.compWeight88 ζ z (q ^ e) (w i) x
      = Paqbr88B2.compWeight88 ζ
          (Paqbr87B2.matchedFreq87B2 z' q T) (q * T)
          (w i) x := by
    rw [hqe]
    exact compWeight_eq_of_mask_eq91
      (fun dd => mask_matched91 hmaskT hq0 hT hζ0 hζL dd)
      (q * T) (w i) x
  rw [hcomp]
  exact hmatchedRd x (by rwa [hqe] at hx)

/-- Regression: the mask-zero step truly called at
`p = 2, q = 3, e = 2` (family data and `hIH` as explicit
hypotheses). -/
theorem regression91 {I : Type} [Fintype I] [DecidableEq I]
    {ω ζ : ℂ} (hω : IsPrimitiveRoot ω 2)
    (hωstar : starRingEnd ℂ ω = ω⁻¹)
    (hζ : IsPrimitiveRoot ζ (3 ^ 2))
    (part : I → Fin 2) {z : I → ℤ} {w : Fin 2 → ℕ → ℚ}
    (hw : ∀ i x, 0 ≤ w i x)
    (hP : ∀ i, Paqbr87B3.IsProj87
      (Paqbr87B2.proj87B2 ζ z (3 ^ 2) (w i)))
    (horth : ∀ i j : Fin 2, i ≠ j →
      Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω i part)
          (Paqbr87B2.proj87B2 ζ z (3 ^ 2) (w i))
        * Paqbr87B3.conjPhase87
            (Paqbr87B3.omegaPhase87 ω j part)
            (Paqbr87B2.proj87B2 ζ z (3 ^ 2) (w j)) = 0)
    (hH : ∀ β : Fin 2, Paqbr87B3.IsProj87
      (Paqbr87B3.block87 part β
        (∑ i, Paqbr87B2.proj87B2 ζ z (3 ^ 2) (w i))))
    (hβ0 : ∃ ξ : I, part ξ = 0)
    (hparent : Paqbr88B2.RdSupp88 2 0 ζ
      (fun ξ : {ξ : I // part ξ = 0} => z ξ.1) (3 ^ 2)
      (∑ i, w i))
    (hnz : ∀ i, Paqbr87B2.total87B2 (3 ^ 2) (w i) ≠ 0)
    (hmask : ∀ β : Fin 2, ∀ s : ℕ, s < 3 ^ (2 - 1) →
      ∀ j : ℕ, j < 3 →
      Fintype.card {ξ : I // part ξ = β
          ∧ Paqbr89B1.res89 z (3 ^ 2) ξ
            = s + j * 3 ^ (2 - 1)}
        = Fintype.card {ξ : I // part ξ = β
            ∧ Paqbr89B1.res89 z (3 ^ 2) ξ = s})
    (hIH : ∀ (I' : Type) [Fintype I'] [DecidableEq I']
      (part' : I' → Fin 2) (z' : I' → ℤ)
      (w' : Fin 2 → ℕ → ℚ) (ζ' : ℂ),
      IsPrimitiveRoot ζ' (3 ^ (2 - 1)) →
      (∀ i x, 0 ≤ w' i x) →
      (∀ i, Paqbr87B3.IsProj87
        (Paqbr87B2.proj87B2 ζ' z' (3 ^ (2 - 1)) (w' i))) →
      (∀ i j : Fin 2, i ≠ j →
        Paqbr87B3.conjPhase87
            (Paqbr87B3.omegaPhase87 ω i part')
            (Paqbr87B2.proj87B2 ζ' z' (3 ^ (2 - 1)) (w' i))
          * Paqbr87B3.conjPhase87
              (Paqbr87B3.omegaPhase87 ω j part')
              (Paqbr87B2.proj87B2 ζ' z' (3 ^ (2 - 1)) (w' j))
          = 0) →
      (∀ β : Fin 2, Paqbr87B3.IsProj87
        (Paqbr87B3.block87 part' β
          (∑ i, Paqbr87B2.proj87B2 ζ' z' (3 ^ (2 - 1))
            (w' i)))) →
      ∀ (β0' : Fin 2) (d' : ℕ), (∃ ξ : I', part' ξ = β0') →
      Paqbr88B2.RdSupp88 2 d' ζ'
        (fun ξ : {ξ : I' // part' ξ = β0'} => z' ξ.1)
        (3 ^ (2 - 1)) (∑ i, w' i) →
      ∀ i, Paqbr88B2.RdSupp88 2 (d' + 1) ζ' z'
        (3 ^ (2 - 1)) (w' i)) :
    ∀ i, Paqbr88B2.RdSupp88 2 (0 + 1) ζ z (3 ^ 2) (w i) :=
  theorem2_mask_zero91 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hω hωstar hζ part hw hP horth
    hH 0 hβ0 hparent hnz hmask hIH

#check @theorem2_mask_zero91
#check @regression91
#print axioms theorem2_mask_zero91
#print axioms regression91
#print axioms horth_channel91
#print axioms hH_channel91

end Paqbr91B2
