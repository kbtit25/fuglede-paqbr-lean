module

public import Mathlib
public import PaqBRC.PaqbrBatch90B2

@[expose] public section

/-!
# Batch91 E1: `hJ90` countercontrol + integration interface

Source correction (batch91 dispatch, Song–Wang
arXiv:2611.38476v1 §2.4 Lemma 2.5, §3.3 Theorem 2, §4.4
Lemma 4.4): the batch90 hypothesis `hJ90` — a common
saturated frequency `c` with `cnt c · σ_i = 1` for **every**
child `i`, used by 90B2 `totals_eq90` to force all child
totals equal — is stronger than the published Theorem 2 and
false as a generic supplier.  Theorem 2 explicitly permits
zero children and its Case 1 (common mask zero) runs a
q-channel induction; neither forces equal child totals.

This module is the integration-prep / correction piece.  It
imports only `≤ batch90` modules and does not depend on the
eight batch91 lines (A1/A2/B1/B2/B3/C1/C2/C3).

## (1) Generic countercontrol, concrete minimal model

Generic pattern (dispatch paper supplement): a nonempty
list with distinct frequencies assigned to parts, `P_0 = I`
and all other `P_i = 0`, realised by constant weights on
the full q-group.  Phase-orthogonality and diagonal-block
projection hypotheses hold, no frequency repeats across
parts, but there is no common saturated frequency.

Concrete model (`countercontrol91`): `p = 3`, `q = 2`,
`b = 2` (so `q^(b-1) = 2`), `ζ = -1`, index list
`I = Fin 2`, `part ξ = ξ.val ∈ Fin 3` (part `2` empty),
`z ξ = ξ.val` (frequencies `0, 1`, distinct), weights
`w_0 ≡ 1/2` (constant on the full 2-group, so `P_0 = I`,
`σ_0 = 1`) and `w_1 = w_2 ≡ 0` (`P_1 = P_2 = 0`,
`σ_1 = σ_2 = 0`).  Verified literally (`ext`/`fin_cases`/
`decide`/`norm_num`):

* `hP`: every `P_i` is an orthogonal projection;
* `horth`: dephased `S_i S_j = 0` for `i ≠ j`, for **every**
  phase root `ω` (a zero factor is always present);
* `hH`: every diagonal block `H_β = (∑ i, P_i)[β,β]` is an
  orthogonal projection (the sum is `I`, blocks are `I`);
* fiber condition: `z ξ = z η → part ξ = part η` (indeed
  `z` is injective: no cross-part frequency repetition);
* `¬ ∃ c < 2, 0 < cnt c ∧ ∀ i, cnt c · σ_i = 1`: the `hJ`
  conclusion is false (child `1` has `σ_1 = 0`);
* `σ_0 ≠ σ_1`: child totals are not all equal.

Hence `hJ90` cannot be proved from the other Theorem 2
hypotheses; batch91 must (and does, per dispatch) replace
it by the faithful component-weight induction `R_d → R_{d+1}`.

## (2) Historical position of 90B2 `totals_eq90`

`totals_eq90` is a valid conditional lemma, but its premise
`hJ` is essential and not removable:
`totals_eq90_hJ_essential91` shows that in the model above,
for every primitive cube root `ω` with `star ω = ω⁻¹`, the
`hJ`-shaped implication (fiber condition → common saturated
frequency) is false — otherwise `totals_eq90` would force
`σ_0 = σ_1`, i.e. `1 = 0`.  So the batch90 route
"all child totals equal" cannot be completed by deriving
`hJ` generically; it is superseded by the `R_d` component
induction.  90E1's conditional tops modulo `hJ90` are
preserved as historical conditional statements only.

## (3) Batch91 integration interface checklist (for coordinator)

Target signatures of the eight parallel lines, summarised
from the dispatch (Lemma 2.5 fixed row §A, Theorem 2 §B,
Lemma 4.4 §C) for signature checking at integration.
These are **targets to verify against the delivered
modules**, not claims proved here:

| line | target |
|---|---|
| A1 | Lemma 2.5 one-step descent: fixed row on parent fiber `J` (residue `c mod q^j`) ⟹ fixed row on each child fiber `mod q^(j+1)`, via relative cyclotomic coefficient separation (`[Q(η):Q(η^q)] = q`), compression fact `r_J P[J,J] = r_J → rP = r` |
| A2 | Lemma 2.5 full form: fractional-phase fixed row `v_ξ = ζ_{hT}^{a0 z_ξ} b_{z_ξ}`, `h = q^e > 1`, `q ∤ a0`, `vP = v` ⟹ `c_z · σ = 1` for every occurring `z` with `b_z ≠ 0` (incl. `k = 0` base) |
| B1 | Theorem 2 branch zero-child (`∃ i, P_i = 0` ⟹ all block-diagonal, `R_d` on sublist ⟹ `R_{d+1}` on `F`) and `R = 1` branch (`σ_i = 1/f`, loss one `p`) |
| B2 | Theorem 2 branch common mask zero: equal counts across q-lifts, within-part matching, q-Fourier channel splitting, strong induction on `T` (does **not** force equal `σ_i`) |
| B3 | Theorem 2 branch mask nonzero: shared full frequency ⟹ all `σ_i = σ ∈ p^{-(d+1)}Z_(p)`; disconnected child ⟹ mixed/unmixed fiber classes mod `L`, fixed `J`-row, Lemma 2.5 + Lemma 2.4 |
| C1 | Theorem 2 assembly: full `R_d(w, F_{β0})` ⟹ `∀ i, R_{d+1}(w_i, F)` on actual projection family / parent sublists (all four branches, strong induction on q exponent) |
| C2 | Lemma 4.4 base + one step: `v = 0` actual `P = I` ⟹ component `R_0`; nonempty parent at depth `v-1`, digit partition `β ∈ Fin p`, sublist identity `F_β = F_{v-1, u+βp^{a-v}}`, `H_β ≠ 0`, Theorem 2 ⟹ `R_v` per child on full `F` |
| C3 | Lemma 4.4 full `∀ v ≤ k, ∀ u` (incl. empty lists/classes), total extraction `InLocal` for 88C2 `hweight88` consumer; unconditional tops replacing 90E1 conditional ones (`hTwoPrimary'`, ordered + terminal literal PAQBR iff, no residual supply) |

Root file draft (coordinator creates `PaqbrBatch91.lean`;
not created here):

```
module

public import PaqBRC.PaqbrBatch91A1
public import PaqBRC.PaqbrBatch91A2
public import PaqBRC.PaqbrBatch91B1
public import PaqBRC.PaqbrBatch91B2
public import PaqBRC.PaqbrBatch91B3
public import PaqBRC.PaqbrBatch91C1
public import PaqBRC.PaqbrBatch91C2
public import PaqBRC.PaqbrBatch91C3
public import PaqBRC.PaqbrBatch91E1
```

(Module names A1–C3 as dispatched; adjust if a line lands
under a different name.  Integration must re-check: no
`hJ90`-shaped premise survives in the unconditional tops,
`#print axioms` standard three only, regression truly calls
both literal tops and the two-primary endpoint.)
-/

namespace Paqbr91E1

open Finset Matrix

/-! ## The concrete countercontrol model -/

/-- Parts: `ξ ∈ Fin 2` sits in part `ξ.val ∈ Fin 3`
(part `2` is empty — a zero/empty child is allowed). -/
def part91 : Fin 2 → Fin 3 := fun ξ => ⟨ξ.val, by
  have := ξ.isLt; omega⟩

/-- Frequencies `z ξ = ξ.val ∈ {0, 1}`, distinct. -/
def z91 : Fin 2 → ℤ := fun ξ => ξ.val

/-- Weights: `w_0 ≡ 1/2` constant on the full `2`-group,
`w_1 = w_2 ≡ 0` (zero children). -/
def w91 : Fin 3 → ℕ → ℚ := fun i =>
  if i = 0 then fun _ => 1 / 2 else fun _ => 0

/-- `P_0 = I`: constant weight `1/2` on the full q-group
with distinct frequencies. -/
theorem proj_zero91 :
    Paqbr87B2.proj87B2 (-1) z91 2 (w91 0) = 1 := by
  ext ξ η
  fin_cases ξ <;> fin_cases η <;>
    simp [Paqbr87B2.proj87B2, z91, w91, Finset.sum_range_succ] <;>
    norm_num

/-- `P_i = 0` for `i ≠ 0` (zero children). -/
theorem proj_ne_zero91 {i : Fin 3} (hi : i ≠ 0) :
    Paqbr87B2.proj87B2 (-1) z91 2 (w91 i) = 0 := by
  ext ξ η
  simp [Paqbr87B2.proj87B2, w91, hi]

/-- `σ_0 = 1`. -/
theorem total_zero91 : Paqbr87B2.total87B2 2 (w91 0) = 1 := by
  simp [Paqbr87B2.total87B2, w91]

/-- `σ_i = 0` for `i ≠ 0`. -/
theorem total_ne_zero91 {i : Fin 3} (hi : i ≠ 0) :
    Paqbr87B2.total87B2 2 (w91 i) = 0 := by
  simp [Paqbr87B2.total87B2, w91, hi]

/-- Each frequency residue `c < 2` occurs exactly once. -/
theorem cnt91 {c : ℕ} (hc : c < 2) :
    Paqbr87B2.cnt87B2 z91 2 c = 1 := by
  interval_cases c <;> decide

/-- `z` is injective: no frequency repetition at all,
in particular none across parts. -/
theorem z91_injective : Function.Injective z91 := by
  intro ξ η h
  simp only [z91] at h
  exact Fin.ext (by exact_mod_cast h)

/-- Fiber condition of `hJ`: equal frequencies lie in a
single part. -/
theorem fiber91 : ∀ ξ η : Fin 2, z91 ξ = z91 η →
    part91 ξ = part91 η := by
  intro ξ η h
  have : ξ = η := z91_injective h
  rw [this]

/-- Generic obstruction: one zero total kills any common
saturated frequency. -/
theorem no_common_saturation_of_zero_total91
    {ι : Type*} {σ : ι → ℚ} {j : ι}
    (hj : σ j = 0) :
    ¬ ∃ c : ℕ, 0 < c ∧ ∀ i : ι, (c : ℚ) * σ i = 1 := by
  rintro ⟨c, -, hsat⟩
  have h := hsat j
  rw [hj, mul_zero] at h
  exact zero_ne_one h

/-! ## (1) Countercontrol: all hypotheses, `hJ` conclusion false -/

/-- **Generic countercontrol, concrete model** (`p = 3`,
`q = 2`, `b = 2`, `ζ = -1`, `I = Fin 2`): the full
hypothesis package of 90B2 `totals_eq90` except `hJ`
(`hP`, `horth` for every phase root `ω`, `hH`, fiber
condition) holds, while the `hJ` conclusion (common
saturated frequency) and equality of child totals both
fail.  Hence `hJ90` is not derivable from the other
Theorem 2 hypotheses. -/
theorem countercontrol91 (ω : ℂ) :
    (∀ i : Fin 3, Paqbr87B3.IsProj87
      (Paqbr87B2.proj87B2 (-1) z91 (2 ^ (2 - 1)) (w91 i)))
    ∧ (∀ i j : Fin 3, i ≠ j →
      Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω i part91)
          (Paqbr87B2.proj87B2 (-1) z91 (2 ^ (2 - 1)) (w91 i))
        * Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω j part91)
            (Paqbr87B2.proj87B2 (-1) z91 (2 ^ (2 - 1)) (w91 j)) = 0)
    ∧ (∀ β : Fin 3, Paqbr87B3.IsProj87
      (Paqbr87B3.block87 part91 β
        (∑ i, Paqbr87B2.proj87B2 (-1) z91 (2 ^ (2 - 1)) (w91 i))))
    ∧ (∀ ξ η : Fin 2, z91 ξ = z91 η → part91 ξ = part91 η)
    ∧ (¬ ∃ c : ℕ, c < 2 ^ (2 - 1)
        ∧ 0 < Paqbr87B2.cnt87B2 z91 (2 ^ (2 - 1)) c
        ∧ ∀ i : Fin 3,
          (Paqbr87B2.cnt87B2 z91 (2 ^ (2 - 1)) c : ℚ)
            * Paqbr87B2.total87B2 (2 ^ (2 - 1)) (w91 i) = 1)
    ∧ Paqbr87B2.total87B2 (2 ^ (2 - 1)) (w91 0)
        ≠ Paqbr87B2.total87B2 (2 ^ (2 - 1)) (w91 1) := by
  rw [show (2 : ℕ) ^ (2 - 1) = 2 from rfl]
  refine ⟨?_, ?_, ?_, fiber91, ?_, ?_⟩
  · intro i
    by_cases hi : i = 0
    · subst hi
      rw [proj_zero91]
      exact ⟨by simp, by simp⟩
    · rw [proj_ne_zero91 hi]
      exact ⟨by simp, by simp⟩
  · intro i j hij
    by_cases hi : i = 0
    · subst hi
      have hj : j ≠ 0 := fun h => hij h.symm
      rw [proj_ne_zero91 hj]
      simp [Paqbr87B3.conjPhase87]
    · rw [proj_ne_zero91 hi]
      simp [Paqbr87B3.conjPhase87]
  · intro β
    have hsum : (∑ i, Paqbr87B2.proj87B2 (-1) z91 2
        (w91 i)) = 1 := by
      rw [Fin.sum_univ_three, proj_zero91,
        proj_ne_zero91 (by norm_num : (1 : Fin 3) ≠ 0),
        proj_ne_zero91 (by norm_num : (2 : Fin 3) ≠ 0),
        add_zero, add_zero]
    rw [hsum]
    have hblock : Paqbr87B3.block87 part91 β (1 : Matrix (Fin 2) (Fin 2) ℂ)
        = 1 := by
      ext ξ η
      simp [Paqbr87B3.block87, Matrix.one_apply, Subtype.ext_iff,
        Fin.ext_iff]
    rw [hblock]
    exact ⟨by simp, by simp⟩
  · rintro ⟨c, -, -, hsat⟩
    have h := hsat 1
    rw [total_ne_zero91 (by norm_num : (1 : Fin 3) ≠ 0),
      mul_zero] at h
    exact zero_ne_one h
  · rw [total_zero91,
      total_ne_zero91 (by norm_num : (1 : Fin 3) ≠ 0)]
    norm_num

/-! ## (2) `hJ` is essential in `totals_eq90`, not removable -/

/-- **Historical position / essentiality**: in the countercontrol
model, for every primitive cube root `ω` with
`star ω = ω⁻¹`, the `hJ`-shaped premise of 90B2
`totals_eq90` is false.  If it held, `totals_eq90` (all of
whose other hypotheses hold by `countercontrol91`) would
force `σ_0 = σ_1`, i.e. `1 = 0`.  So `totals_eq90`'s `hJ`
cannot be dropped or derived generically; the batch90
equal-totals route is superseded by the faithful `R_d`
component induction (dispatch §B–§C). -/
theorem totals_eq90_hJ_essential91 (ω : ℂ)
    (hω : IsPrimitiveRoot ω 3)
    (hωstar : starRingEnd ℂ ω = ω⁻¹) :
    ¬ ((∀ ξ η : Fin 2, z91 ξ = z91 η → part91 ξ = part91 η) →
      ∃ c : ℕ, c < 2 ^ (2 - 1)
        ∧ 0 < Paqbr87B2.cnt87B2 z91 (2 ^ (2 - 1)) c
        ∧ ∀ i : Fin 3,
          (Paqbr87B2.cnt87B2 z91 (2 ^ (2 - 1)) c : ℚ)
            * Paqbr87B2.total87B2 (2 ^ (2 - 1)) (w91 i) = 1) := by
  intro hJ
  obtain ⟨hP, horth, hH, -, -, hne⟩ := countercontrol91 ω
  have heq := Paqbr90B2.totals_eq90 (p := 3) (q := 2) (b := 2)
    (by norm_num) (by norm_num) (by norm_num)
    hω hωstar (IsPrimitiveRoot.neg_one 0 (by norm_num))
    part91 hP horth hH hJ 0 1
  exact hne heq

/-- A primitive cube root with `star ω = ω⁻¹` exists, so
`totals_eq90_hJ_essential91` is not vacuous. -/
theorem exists_omega91 :
    ∃ ω : ℂ, IsPrimitiveRoot ω 3
      ∧ starRingEnd ℂ ω = ω⁻¹ := by
  refine ⟨Complex.exp (2 * Real.pi * Complex.I / 3),
    Complex.isPrimitiveRoot_exp 3 (by norm_num), ?_⟩
  have hnorm : ‖Complex.exp (2 * Real.pi * Complex.I / 3)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  apply eq_inv_of_mul_eq_one_left
  rw [starRingEnd_apply, Complex.star_def, mul_comm,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
  norm_num

/-! ## Regression (countercontrol truly called) -/

/-- Regression: `countercontrol91` and
`totals_eq90_hJ_essential91` truly called at the explicit
primitive cube root; the `hJ` conclusion fails while
`hP`/`horth`/`hH`/fiber hold, and totals differ. -/
theorem regression91E1 :
    (∀ i : Fin 3, Paqbr87B3.IsProj87
      (Paqbr87B2.proj87B2 (-1) z91 (2 ^ (2 - 1)) (w91 i)))
    ∧ (¬ ∃ c : ℕ, c < 2 ^ (2 - 1)
        ∧ 0 < Paqbr87B2.cnt87B2 z91 (2 ^ (2 - 1)) c
        ∧ ∀ i : Fin 3,
          (Paqbr87B2.cnt87B2 z91 (2 ^ (2 - 1)) c : ℚ)
            * Paqbr87B2.total87B2 (2 ^ (2 - 1)) (w91 i) = 1)
    ∧ Paqbr87B2.total87B2 (2 ^ (2 - 1)) (w91 0)
        ≠ Paqbr87B2.total87B2 (2 ^ (2 - 1)) (w91 1)
    ∧ Paqbr87B2.cnt87B2 z91 2 0 = 1
    ∧ Paqbr87B2.cnt87B2 z91 2 1 = 1 := by
  obtain ⟨ω, hω, hωstar⟩ := exists_omega91
  obtain ⟨hP, -, -, -, hnoJ, hne⟩ := countercontrol91 ω
  have hess := totals_eq90_hJ_essential91 ω hω hωstar
  have hnoJ' : ¬ ∃ c : ℕ, c < 2 ^ (2 - 1)
      ∧ 0 < Paqbr87B2.cnt87B2 z91 (2 ^ (2 - 1)) c
      ∧ ∀ i : Fin 3,
        (Paqbr87B2.cnt87B2 z91 (2 ^ (2 - 1)) c : ℚ)
          * Paqbr87B2.total87B2 (2 ^ (2 - 1)) (w91 i) = 1 :=
    fun h => hess (fun _ => h)
  exact ⟨hP, hnoJ', hne, cnt91 (by norm_num), cnt91 (by norm_num)⟩

#check @countercontrol91
#check @totals_eq90_hJ_essential91
#check @exists_omega91
#check @regression91E1
#check @no_common_saturation_of_zero_total91

#print axioms countercontrol91
#print axioms totals_eq90_hJ_essential91
#print axioms exists_omega91
#print axioms regression91E1
#print axioms no_common_saturation_of_zero_total91
#print axioms proj_zero91
#print axioms cnt91

end Paqbr91E1
