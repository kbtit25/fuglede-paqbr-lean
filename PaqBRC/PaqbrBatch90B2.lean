module

public import Mathlib
public import PaqBRC.PaqbrBatch83A1
public import PaqBRC.PaqbrBatch89E1

@[expose] public section

/-!
# Batch90 B2: Song–Wang Theorem 2 interior `R_v` — Lemma 3.1/3.2
# loss step and induction producing `σ ∈ R_v`

Source: Song–Wang, arXiv:2611.38476v1, §§2–3 (Lemma 2.5,
Lemma 3.1, Lemma 3.2, Theorem 2) and §4.4 (Lemma 4.4).
(The arXiv HTML/full text of §§2–3 was not retrievable in
this session — abstract page only; source statements are as
reconstructed in the 87B2/87B3/88C1/89B1–B3/89E1 headers,
which quote the paper's numbering.  No statement below
relies on a guessed source step: every orthogonality input
is proved from the actual interior data, and the single
remaining source input is the explicit hypothesis `hJ`.)

## What is proved

* `offPart_entry_eq90` — **Lemma 3.2** in orthogonal form
  (3.2): `S_i S_j = 0` for `S_i = Ω_i P_i Ω_i*`, each `P_i`
  and each diagonal block `H_β` an orthogonal projection
  ⟹ all `P_i` agree at off-part positions.  Coefficient
  separation over `K = ℚ⟮ζ⟯` is discharged here (entries in
  `K` by (2.2), `proj_entry_mem_adjoin90`; relative basis
  `1, θ, …, θ^{p-2}` by 83A1 `relative_basis83A1`), closing
  the two literal inputs 87B3 `offPart_entry_eq87` assumed.
* `totals_eq90` / `inLocal_total_loss90` — child totals are
  all equal (same-frequency off-part pair, or the saturated
  fiber from `hJ`), hence `∑ σ_i ∈ R_d ⟹ σ_i ∈ R_{d+1}`
  (loss of one `p`, (3.4)+(3.7) via 87B3).
* Actual interior orthogonality on `F_{v+1,u}` / `w_X`
  (88C1 Lemma 4.3 data), all proved, none assumed:
  - `conjPhase_orth_interior90`: (3.2) for the children,
    from disjoint child row classes, compression
    orthogonality `K_{X_i} K_{X_j} = K_∅ = 0`, cycle
    grouping, and the child phase ratio
    `Φ_{ε+i·p^v} = Φ_ε · ω^{i·n_y}`.
  - `block_proj_interior90`: `H_β` is an orthogonal
    projection — entrywise the parent-weight projection
    `P(F_{v,u_β}, w_parent)`, `u_β = u + β·p^{a-v-1}`,
    transported along the digit identification; parent
    orthogonality is Lemma 4.3 for `v ≥ 1` and Lemma 4.2
    `α`-commutation for `v = 0`
    (`weightProj_orth_of_comm90`, Lemma 4.3 from commutation
    alone, any `v ≤ a`).
* `inLocal_child_of_parent90` — **Theorem 2 interior step**:
  `σ_parent ∈ R_v ⟹ σ_i ∈ R_{v+1}` for `v + 1 ≤ k`.
* `hRv90` — **Theorem 2 interior `σ ∈ R_v` by induction**:
  for `1 ≤ v ≤ k`, all `ε < p^v`, `α < q`,
  `InLocal83C1 p v (totalWeight87C2 A (rowClass87C2 A v ε α))`
  (no strict-count side condition needed).  Base `v = 0`:
  `σ = 1 ∈ R_0` from the saturated pure zero `A[q] = 0`.

## Residual inputs (explicit, literal; not proved here)

1. `hJ` — Lemma 2.5 `J_{j,c}` fixed-row assembly conclusion
   in saturated form (batch90 B1 line, to be fed at
   integration): at each interior step, *if* every
   `ζ'`-frequency fiber of `F_{v+1,0}` lies in a single
   part, *then* some fiber `c < q^{b-1}` is nonempty and
   saturated for every child, `cnt(c)·σ_i = 1`.  This is
   the Lemma 2.5 source conclusion shape (89B2:
   saturated fiber ⟹ `c·σ = 1`); `σ ∈ R_v` itself is
   nowhere assumed, and no supply `Prop` is introduced.
2. `hmaskQ : fourier2 A (0, q^{b-1}) = 0` — the pure zero
   `A[q] = 0` (batch90 A-line `hPure89` input; equivalently
   `mask87 A 0 1 = 0` by 88C3 `maskQ_iff_mask87_88`).
3. `hBzero : ∀ h < k, fourier2 B (p^h, 1) = 0` with
   `1 ≤ k ≤ a` — the pinned-`k` Lemma 4.3/4.4 hypothesis
   (89C1/89E1 form), not the maximal-counterexample
   packaging.

## Paper correction (scope)

89E1's residual `hRv89` quantifies `1 ≤ v < a`.  The paper
proves `σ ∈ R_v` only for `v ≤ k` (Lemma 4.4): the Lemma
4.3 compression orthogonality needs `B[N/p^h] = 0` for
`h < k` and `v ≤ k` (89C2 audit: the `v < a` quantification
was only because `k` is not known in advance; the actual
consumer 89C1 uses `v ≤ k`).  For `v > k` there is no
source step, so `hRv90` is stated at the paper scope
`1 ≤ v ≤ k` and does **not** claim the literal `v < a`
form.  At integration, `hRv90` feeds 89C1's `hRd89`-route
consumer at `v ≤ k`; closing the literal `hRv89` shape
additionally needs the maximal-antecedent derivation of
pinned `k` + `hBzero` + `hmaskQ` (89E1/A-line), after
which only the `v ≤ k` instances are ever consumed.

Actual orthogonality vs assumed carrier: every projection/
orthogonality fact above is proved for the actual matrices
`P(F_{v,u}, w_X)`, `S_i`, `H_β`; the only assumed objects
are the three literal inputs listed.  No placeholder
proofs or new axioms; `#print axioms` below are the
standard three only.  Regression `regression90`
truly calls `hRv90` at `p = 2, q = 3`.
-/

namespace Paqbr90B2

open Finset Matrix

attribute [local instance] Classical.propDecidable

/-! ## Lemma 3.2 entry equality on actual weighted data -/

/-- Entries of `P(F,w)` lie in `K = ℚ⟮ζ⟯` (paper (2.2):
`P_{ξη} = ∑_t w(t) ζ^{t(z_η-z_ξ)}` with `w(t) ∈ ℚ`). -/
theorem proj_entry_mem_adjoin90 {I : Type*} (ζ : ℂ) (z : I → ℤ)
    (n : ℕ) (w : ℕ → ℚ) (ξ η : I) :
    ∃ c : ↥(IntermediateField.adjoin ℚ {ζ}),
      Paqbr87B2.proj87B2 ζ z n w ξ η
        = algebraMap (↥(IntermediateField.adjoin ℚ {ζ})) ℂ c := by
  classical
  set K : IntermediateField ℚ ℂ :=
    IntermediateField.adjoin ℚ {ζ} with hK
  set ζK : ↥K := ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩
    with hζK
  refine ⟨∑ x ∈ range n,
    algebraMap ℚ ↥K (w x) * ζK ^ ((x : ℤ) * (z η - z ξ)), ?_⟩
  rw [Paqbr87B2.proj87B2_apply, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_mul, map_zpow₀]
  congr 1

/-- **Lemma 3.2 (off-part entries agree), orthogonal form**:
under the paper's (3.2) in the form `S_i S_j = 0` for
`S_i = Ω_i P_i Ω_i*` (`Ω_i = diag(ω^{-iβ})` on part `β`),
each `P_i` an orthogonal projection, and each diagonal block
`H_β = (∑ i, P_i)[I_β,I_β]` an orthogonal projection, all
`P_i` agree at any off-part position.  Coefficient
separation over `K = ℚ⟮ζ⟯`, `ζ` a primitive `q^{b-1}`-th
root, `ω` a primitive `p`-th root, `p ≠ q`: the relative
basis `1, θ, …, θ^{p-2}` over `K` is 83A1
`relative_basis83A1` (cyclotomic degrees, `gcd(p,q^{b-1})=1`),
and the entries lie in `K` by (2.2)
(`proj_entry_mem_adjoin90`).  This discharges the two literal
inputs 87B3 `offPart_entry_eq87` had to assume. -/
theorem offPart_entry_eq90 {I : Type*} [Fintype I] [DecidableEq I]
    {p q b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {ω ζ : ℂ} (hω : IsPrimitiveRoot ω p)
    (hωstar : starRingEnd ℂ ω = ω⁻¹)
    (hζ : IsPrimitiveRoot ζ (q ^ (b - 1)))
    (part : I → Fin p) {z : I → ℤ} {w : Fin p → ℕ → ℚ}
    (hP : ∀ i, Paqbr87B3.IsProj87
      (Paqbr87B2.proj87B2 ζ z (q ^ (b - 1)) (w i)))
    (horth : ∀ i j : Fin p, i ≠ j →
      Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω i part)
          (Paqbr87B2.proj87B2 ζ z (q ^ (b - 1)) (w i))
        * Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω j part)
            (Paqbr87B2.proj87B2 ζ z (q ^ (b - 1)) (w j)) = 0)
    (hH : ∀ β : Fin p, Paqbr87B3.IsProj87
      (Paqbr87B3.block87 part β
        (∑ i, Paqbr87B2.proj87B2 ζ z (q ^ (b - 1)) (w i))))
    {ξ η : I} (hξη : part ξ ≠ part η) (i j : Fin p) :
    Paqbr87B2.proj87B2 ζ z (q ^ (b - 1)) (w i) ξ η
      = Paqbr87B2.proj87B2 ζ z (q ^ (b - 1)) (w j) ξ η := by
  classical
  set P : Fin p → Matrix I I ℂ :=
    fun i => Paqbr87B2.proj87B2 ζ z (q ^ (b - 1)) (w i) with hPdef
  have hω0 : ω ≠ 0 := hω.ne_zero hp.pos.ne'
  set S := ∑ i, Paqbr87B3.conjPhase87
    (Paqbr87B3.omegaPhase87 ω i part) (P i) with hSdef
  have hSproj : Paqbr87B3.IsProj87 S := by
    apply Paqbr87B3.sum_isProj87
    · intro i
      exact Paqbr87B3.conjPhase_isProj87
        (Paqbr87B3.omegaPhase_unit87 hω0 hωstar i part) (hP i)
    · intro i j hij
      exact horth i j hij
  have hSblock : ∀ β, Paqbr87B3.IsProj87
      (Paqbr87B3.block87 part β S) := by
    intro β
    rw [hSdef, Paqbr87B3.block_sum_omegaConj87 hω0 hωstar part P β]
    exact hH β
  have hSξη : S ξ η = 0 :=
    Paqbr87B3.offPart_eq_zero87 part hSproj hSblock hξη
  -- Coefficient field `K = ℚ⟮ζ⟯` and entries in `K`.
  choose c hc using fun i =>
    proj_entry_mem_adjoin90 ζ z (q ^ (b - 1)) (w i) ξ η
  have hθ : IsPrimitiveRoot
      (ω ^ ((part η : ℤ) - (part ξ : ℤ))) p :=
    Paqbr87B3.isPrimitiveRoot_zpow_of_not_dvd87 hp hω (by
      intro hdvd
      obtain ⟨k, hk⟩ := hdvd
      have hξlt : (part ξ : ℤ) < p := by exact_mod_cast (part ξ).2
      have hηlt : (part η : ℤ) < p := by exact_mod_cast (part η).2
      have hξ0 : (0 : ℤ) ≤ part ξ := by positivity
      have hη0 : (0 : ℤ) ≤ part η := by positivity
      have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
      apply hξη
      apply Fin.ext
      have heq : (part ξ : ℤ) = part η := by
        by_cases hk0 : k = 0
        · simp [hk0] at hk; omega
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
      exact_mod_cast heq)
  have hcop : Nat.Coprime p (q ^ (b - 1)) := by
    apply Nat.Coprime.pow_right
    exact (Nat.coprime_primes hp hq).mpr hpq
  have hindep : LinearIndependent
      (↥(IntermediateField.adjoin ℚ {ζ}))
      (fun t : Fin (p - 1) =>
        (ω ^ ((part η : ℤ) - (part ξ : ℤ))) ^ (t : ℕ)) :=
    Paqbr83A1.relative_basis83A1 hp (pow_pos hq.pos _) hcop hθ hζ
  have hsum : ∑ i : Fin p,
      algebraMap (↥(IntermediateField.adjoin ℚ {ζ})) ℂ (c i)
        * (ω ^ ((part η : ℤ) - (part ξ : ℤ))) ^ (i : ℕ) = 0 := by
    have hentry : S ξ η = ∑ i : Fin p,
        algebraMap (↥(IntermediateField.adjoin ℚ {ζ})) ℂ (c i)
          * (ω ^ ((part η : ℤ) - (part ξ : ℤ))) ^ (i : ℕ) := by
      rw [hSdef]
      simp only [Matrix.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      have hPi : P i ξ η
          = algebraMap (↥(IntermediateField.adjoin ℚ {ζ})) ℂ
              (c i) := hc i
      rw [Paqbr87B3.omegaConj_entry87 hω0 hωstar i part (P i) ξ η,
        hPi]
      rw [← zpow_natCast, ← _root_.zpow_mul,
        show (-((i : ℤ) * ((part ξ : ℤ) - (part η : ℤ))))
          = ((part η : ℤ) - (part ξ : ℤ)) * (i : ℤ) by ring]
      ring
    rw [← hentry, hSξη]
  have hceq := Paqbr82C1.galois_coeff_eq hp.two_le hθ hindep c hsum
  rw [hc i, hc j, hceq i, hceq j]

/-! ## Theorem 2 loss step: totals equal, then lose one `p` -/

/-- **Lemma 3.2 ⇒ totals equal** (Theorem 2 Case 2): a
same-frequency pair in different parts has entry `σ_i` in
every `P_i` (§2.4), and Lemma 3.2 entry equality forces all
total weights `σ_i` equal. -/
theorem totals_eq_of_sameFreq90 {I : Type*} [Fintype I]
    [DecidableEq I] {p q b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {ω ζ : ℂ} (hω : IsPrimitiveRoot ω p)
    (hωstar : starRingEnd ℂ ω = ω⁻¹)
    (hζ : IsPrimitiveRoot ζ (q ^ (b - 1)))
    (part : I → Fin p) {z : I → ℤ} {w : Fin p → ℕ → ℚ}
    (hP : ∀ i, Paqbr87B3.IsProj87
      (Paqbr87B2.proj87B2 ζ z (q ^ (b - 1)) (w i)))
    (horth : ∀ i j : Fin p, i ≠ j →
      Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω i part)
          (Paqbr87B2.proj87B2 ζ z (q ^ (b - 1)) (w i))
        * Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω j part)
            (Paqbr87B2.proj87B2 ζ z (q ^ (b - 1)) (w j)) = 0)
    (hH : ∀ β : Fin p, Paqbr87B3.IsProj87
      (Paqbr87B3.block87 part β
        (∑ i, Paqbr87B2.proj87B2 ζ z (q ^ (b - 1)) (w i))))
    {ξ η : I} (hξη : part ξ ≠ part η) (hz : z ξ = z η)
    (i j : Fin p) :
    Paqbr87B2.total87B2 (q ^ (b - 1)) (w i)
      = Paqbr87B2.total87B2 (q ^ (b - 1)) (w j) := by
  have h := offPart_entry_eq90 hp hq hpq hω hωstar hζ part hP
    horth hH hξη i j
  rw [Paqbr87B2.proj87B2_apply_of_freq_eq ζ z _ (w i) hz,
    Paqbr87B2.proj87B2_apply_of_freq_eq ζ z _ (w j) hz] at h
  exact_mod_cast h

/-- **Theorem 2 totals, both cases**: either a same-frequency
pair lies in different parts (Lemma 3.2, above), or every
frequency fiber lies in a single part — the block hypothesis
of Lemma 2.5, whose `J_{j,c}` fixed-row assembly conclusion
is the explicit hypothesis `hJ` (common saturated fiber:
some residue `c < q^{b-1}` with `cnt c · σ_i = 1` for every
`i`; B1 line, to be fed at integration — not assumed anywhere
else, and `σ_i ∈ R_{d+1}` itself is not assumed).  In both
cases all totals `σ_i` are equal. -/
theorem totals_eq90 {I : Type*} [Fintype I] [DecidableEq I]
    {p q b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {ω ζ : ℂ} (hω : IsPrimitiveRoot ω p)
    (hωstar : starRingEnd ℂ ω = ω⁻¹)
    (hζ : IsPrimitiveRoot ζ (q ^ (b - 1)))
    (part : I → Fin p) {z : I → ℤ} {w : Fin p → ℕ → ℚ}
    (hP : ∀ i, Paqbr87B3.IsProj87
      (Paqbr87B2.proj87B2 ζ z (q ^ (b - 1)) (w i)))
    (horth : ∀ i j : Fin p, i ≠ j →
      Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω i part)
          (Paqbr87B2.proj87B2 ζ z (q ^ (b - 1)) (w i))
        * Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω j part)
            (Paqbr87B2.proj87B2 ζ z (q ^ (b - 1)) (w j)) = 0)
    (hH : ∀ β : Fin p, Paqbr87B3.IsProj87
      (Paqbr87B3.block87 part β
        (∑ i, Paqbr87B2.proj87B2 ζ z (q ^ (b - 1)) (w i))))
    (hJ : (∀ ξ η : I, z ξ = z η → part ξ = part η) →
      ∃ c : ℕ, c < q ^ (b - 1)
        ∧ 0 < Paqbr87B2.cnt87B2 z (q ^ (b - 1)) c
        ∧ ∀ i : Fin p,
          (Paqbr87B2.cnt87B2 z (q ^ (b - 1)) c : ℚ)
            * Paqbr87B2.total87B2 (q ^ (b - 1)) (w i) = 1)
    (i j : Fin p) :
    Paqbr87B2.total87B2 (q ^ (b - 1)) (w i)
      = Paqbr87B2.total87B2 (q ^ (b - 1)) (w j) := by
  classical
  by_cases hex : ∃ ξ η : I, part ξ ≠ part η ∧ z ξ = z η
  · obtain ⟨ξ, η, hξη, hz⟩ := hex
    exact totals_eq_of_sameFreq90 hp hq hpq hω hωstar hζ part
      hP horth hH hξη hz i j
  · have hfiber : ∀ ξ η : I, z ξ = z η → part ξ = part η := by
      intro ξ η hz
      by_contra hne
      exact hex ⟨ξ, η, hne, hz⟩
    obtain ⟨c, -, hcpos, hsat⟩ := hJ hfiber
    have hc0 : (Paqbr87B2.cnt87B2 z (q ^ (b - 1)) c : ℚ) ≠ 0 := by
      exact_mod_cast hcpos.ne'
    have hi := hsat i
    have hj := hsat j
    rw [← hj] at hi
    exact mul_left_cancel₀ hc0 hi

/-- **Theorem 2 loss of one `p`, total form** (paper
(3.4)+(3.7)): if `∑ i, σ_i ∈ p^{-d}Z_{(p)}` and all totals
are equal (`totals_eq90`), then each
`σ_i ∈ p^{-(d+1)}Z_{(p)}`. -/
theorem inLocal_total_loss90 {p d : ℕ} (hp : p.Prime)
    {σ : Fin p → ℚ} (heq : ∀ i j, σ i = σ j)
    (hsum : Paqbr83C1.InLocal83C1 p d (∑ i, σ i)) (i : Fin p) :
    Paqbr83C1.InLocal83C1 p (d + 1) (σ i) :=
  Paqbr87B3.inLocal_loss_of_equal_totals87 hp.ne_zero
    (fun j => heq j i) hsum


/-! ## Diagonal-phase conjugation algebra -/

/-- Conjugation by a unit diagonal phase is multiplicative. -/
theorem conjPhase_mul90 {I : Type*} [Fintype I] [DecidableEq I]
    {φ : I → ℂ} (hφ : ∀ ξ, φ ξ * starRingEnd ℂ (φ ξ) = 1)
    (P Q : Matrix I I ℂ) :
    Paqbr87B3.conjPhase87 φ (P * Q)
      = Paqbr87B3.conjPhase87 φ P * Paqbr87B3.conjPhase87 φ Q := by
  have h2 := (Paqbr87B3.diagonal_unit87 hφ).2
  unfold Paqbr87B3.conjPhase87
  calc Matrix.diagonal φ * (P * Q) * (Matrix.diagonal φ)ᴴ
      = Matrix.diagonal φ * P
          * (((Matrix.diagonal φ)ᴴ * Matrix.diagonal φ) * Q)
          * (Matrix.diagonal φ)ᴴ := by
        rw [h2]; noncomm_ring
    _ = (Matrix.diagonal φ * P * (Matrix.diagonal φ)ᴴ)
          * (Matrix.diagonal φ * Q * (Matrix.diagonal φ)ᴴ) := by
        noncomm_ring

/-- Conjugation by `φ` inverts conjugation by `star φ`. -/
theorem conjPhase_star_conjPhase90 {I : Type*} [Fintype I]
    [DecidableEq I] {φ : I → ℂ}
    (hφ : ∀ ξ, φ ξ * starRingEnd ℂ (φ ξ) = 1) (P : Matrix I I ℂ) :
    Paqbr87B3.conjPhase87 φ
        (Paqbr87B3.conjPhase87 (fun ξ => starRingEnd ℂ (φ ξ)) P)
      = P := by
  have hdiag : Matrix.diagonal (fun ξ => starRingEnd ℂ (φ ξ))
      = (Matrix.diagonal φ)ᴴ := by
    ext ξ η
    by_cases h : ξ = η
    · subst h
      simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
    · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ h,
        Matrix.diagonal_apply_ne _ (Ne.symm h)]
  have hdiag' : (Matrix.diagonal
        (fun ξ => starRingEnd ℂ (φ ξ)))ᴴ = Matrix.diagonal φ := by
    rw [hdiag, Matrix.conjTranspose_conjTranspose]
  have h1 := (Paqbr87B3.diagonal_unit87 hφ).1
  unfold Paqbr87B3.conjPhase87
  rw [hdiag', hdiag]
  calc Matrix.diagonal φ
        * ((Matrix.diagonal φ)ᴴ * P * Matrix.diagonal φ)
        * (Matrix.diagonal φ)ᴴ
      = (Matrix.diagonal φ * (Matrix.diagonal φ)ᴴ) * P
          * (Matrix.diagonal φ * (Matrix.diagonal φ)ᴴ) := by
        noncomm_ring
    _ = P := by rw [h1]; simp

theorem conjPhase_zero90 {I : Type*} [Fintype I] [DecidableEq I]
    (φ : I → ℂ) : Paqbr87B3.conjPhase87 φ 0 = 0 := by
  simp [Paqbr87B3.conjPhase87]

/-! ## Interior data: child compressions are orthogonal

At level `v+1 ≤ k`, children `X_i = X_{v+1, ε+i·p^v, α}`
(`i < p`) of a parent `X_{v,ε,α}`: their representative
compressions `M_i = q·K_{X_i}` on `F_{v+1,u}` are pairwise
orthogonal, since `K_{X_i} K_{X_j} = K_{X_i ∩ X_j} = 0`
(Lemma 4.2 (4.4), children disjoint) and the representative
grouping of Lemma 4.3.  This is the actual orthogonality
behind (3.2); no local carrier is assumed. -/

/-- Shift invariance of the intermediate summand for two
row classes with the same `α` (generalises 88C1
`compress_entry_mul_shift_invariant88C1` to `ε₁ ≠ ε₂`). -/
theorem compress_entry_mul_shift_invariant90 {p q a b v α ε₁ ε₂ : ℕ}
    (hq : q.Prime) (hb : 1 ≤ b) [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (y y' w : ZMod (p ^ a) × ZMod (q ^ b)) :
    ((A.card : ℂ)⁻¹ * ∑ x ∈ Paqbr87C1.rowClass87C1 p q v ε₁ α A,
        star (Paqbr83C3.char2 x y)
          * Paqbr83C3.char2 x
            (w + Paqbr87C1.shiftQ87C1 (p := p) (a := a) q b))
      * ((A.card : ℂ)⁻¹
        * ∑ x ∈ Paqbr87C1.rowClass87C1 p q v ε₂ α A,
          star (Paqbr83C3.char2 x
              (w + Paqbr87C1.shiftQ87C1 (p := p) (a := a) q b))
            * Paqbr83C3.char2 x y')
    = ((A.card : ℂ)⁻¹ * ∑ x ∈ Paqbr87C1.rowClass87C1 p q v ε₁ α A,
        star (Paqbr83C3.char2 x y) * Paqbr83C3.char2 x w)
      * ((A.card : ℂ)⁻¹
        * ∑ x ∈ Paqbr87C1.rowClass87C1 p q v ε₂ α A,
          star (Paqbr83C3.char2 x w)
            * Paqbr83C3.char2 x y') := by
  set η : ℂ := ((ZMod.stdAddChar (1 : ZMod (q ^ b)))
    ^ q ^ (b - 1)) ^ α with hηdef
  have hηunit : η * star η = 1 := by
    rw [hηdef, star_pow, star_pow, Paqbr84C1.star_stdAddChar,
      inv_pow, inv_pow]
    exact mul_inv_cancel₀
      (pow_ne_zero _ (pow_ne_zero _ Paqbr88C1.stdAddChar_one_ne_zero88C1))
  have h1 : ∀ x ∈ Paqbr87C1.rowClass87C1 p q v ε₁ α A,
      star (Paqbr83C3.char2 x y)
          * Paqbr83C3.char2 x
            (w + Paqbr87C1.shiftQ87C1 (p := p) (a := a) q b)
        = η * (star (Paqbr83C3.char2 x y)
            * Paqbr83C3.char2 x w) := by
    intro x hx
    rw [Paqbr87C1.mem_rowClass87C1] at hx
    rw [Paqbr86C1.char2_add_right86C1,
      Paqbr88C1.char2_shiftQ_of_mem88C1 hq hb hx.2.2]
    ring
  have h2 : ∀ x ∈ Paqbr87C1.rowClass87C1 p q v ε₂ α A,
      star (Paqbr83C3.char2 x
            (w + Paqbr87C1.shiftQ87C1 (p := p) (a := a) q b))
          * Paqbr83C3.char2 x y'
        = star η * (star (Paqbr83C3.char2 x w)
            * Paqbr83C3.char2 x y') := by
    intro x hx
    rw [Paqbr87C1.mem_rowClass87C1] at hx
    rw [Paqbr86C1.char2_add_right86C1,
      Paqbr88C1.char2_shiftQ_of_mem88C1 hq hb hx.2.2, star_mul]
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2,
    ← Finset.mul_sum, ← Finset.mul_sum]
  calc ((A.card : ℂ)⁻¹ * (η * ∑ x ∈ Paqbr87C1.rowClass87C1 p q v ε₁ α A,
          star (Paqbr83C3.char2 x y) * Paqbr83C3.char2 x w))
        * ((A.card : ℂ)⁻¹ * (star η
          * ∑ x ∈ Paqbr87C1.rowClass87C1 p q v ε₂ α A,
            star (Paqbr83C3.char2 x w)
              * Paqbr83C3.char2 x y'))
      = (η * star η)
        * (((A.card : ℂ)⁻¹
            * ∑ x ∈ Paqbr87C1.rowClass87C1 p q v ε₁ α A,
              star (Paqbr83C3.char2 x y) * Paqbr83C3.char2 x w)
          * ((A.card : ℂ)⁻¹
            * ∑ x ∈ Paqbr87C1.rowClass87C1 p q v ε₂ α A,
              star (Paqbr83C3.char2 x w)
                * Paqbr83C3.char2 x y')) := by ring
    _ = _ := by rw [hηunit, one_mul]

/-- **Child compressions orthogonal**: for disjoint row
classes `X, Y` at the same level and `α`, with Lemma 4.2
commutation for `Y`, the representative compressions satisfy
`M_X * M_Y = 0` on `D = cycleCol88C1 v u B`. -/
theorem compressRep_mul_eq_zero90 {p q a b v u α ε₁ ε₂ : ℕ}
    (hq : q.Prime) (hb : 1 ≤ b) [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B) (hA : A.Nonempty)
    (hcomm : Paqbr87C1.diagProj87C1 A
          (Paqbr87C1.rowClass87C1 p q v ε₂ α A)
        * Paqbr87C1.colProj87C1 A (Paqbr88C1.cycleCol88C1 v u B)
      = Paqbr87C1.colProj87C1 A (Paqbr88C1.cycleCol88C1 v u B)
        * Paqbr87C1.diagProj87C1 A
          (Paqbr87C1.rowClass87C1 p q v ε₂ α A))
    (hdisj : Paqbr87C1.rowClass87C1 p q v ε₁ α A
        ∩ Paqbr87C1.rowClass87C1 p q v ε₂ α A = ∅) :
    Paqbr88C1.compressRep88C1 A B (Paqbr88C1.cycleCol88C1 v u B)
        (Paqbr87C1.rowClass87C1 p q v ε₁ α A)
      * Paqbr88C1.compressRep88C1 A B (Paqbr88C1.cycleCol88C1 v u B)
          (Paqbr87C1.rowClass87C1 p q v ε₂ α A) = 0 := by
  classical
  set D := Paqbr88C1.cycleCol88C1 v u B with hDdef
  set X := Paqbr87C1.rowClass87C1 p q v ε₁ α A with hXdef
  set Y := Paqbr87C1.rowClass87C1 p q v ε₂ α A with hYdef
  obtain ⟨hDrep, hDshift, hDsub, -⟩ :=
    Paqbr88C1.cycleCol_properties88C1 (p := p) (a := a) (v := v)
      (u := u) (B := B) hq hb
  have hXsub : X ⊆ A := Finset.filter_subset _ _
  have hYsub : Y ⊆ A := Finset.filter_subset _ _
  have hKmul : Paqbr87C1.compress87C1 A B D X
        * Paqbr87C1.compress87C1 A B D Y = 0 := by
    have h := Paqbr87C1.compress_mul87C1 (X := X) (X' := Y)
      hspec hDsub hA hcomm
    rw [hdisj, Paqbr87C1.compress_empty87C1] at h
    exact h
  ext y y'
  have hkey : (0 : ℂ)
      = (q : ℂ) * ∑ r : Paqbr88C1.repSet88C1 q b D,
          Paqbr87C1.compress87C1 A B D X
            ⟨y.val, (Paqbr88C1.mem_repSet88C1.mp y.property).1⟩
            ⟨r.val, (Paqbr88C1.mem_repSet88C1.mp r.property).1⟩
          * Paqbr87C1.compress87C1 A B D Y
            ⟨r.val, (Paqbr88C1.mem_repSet88C1.mp r.property).1⟩
            ⟨y'.val, (Paqbr88C1.mem_repSet88C1.mp y'.property).1⟩ := by
    have hf : ∀ w : ZMod (p ^ a) × ZMod (q ^ b),
        ((A.card : ℂ)⁻¹ * ∑ x ∈ X,
            star (Paqbr83C3.char2 x y.val)
              * Paqbr83C3.char2 x
                (w + Paqbr87C1.shiftQ87C1 (p := p) (a := a) q b))
          * ((A.card : ℂ)⁻¹ * ∑ x ∈ Y,
            star (Paqbr83C3.char2 x
                (w + Paqbr87C1.shiftQ87C1 (p := p) (a := a) q b))
              * Paqbr83C3.char2 x y'.val)
        = ((A.card : ℂ)⁻¹ * ∑ x ∈ X,
            star (Paqbr83C3.char2 x y.val)
              * Paqbr83C3.char2 x w)
          * ((A.card : ℂ)⁻¹ * ∑ x ∈ Y,
            star (Paqbr83C3.char2 x w)
              * Paqbr83C3.char2 x y'.val) :=
      fun w => compress_entry_mul_shift_invariant90 hq hb
        y.val y'.val w
    calc (0 : ℂ)
        = ∑ w : D,
            Paqbr87C1.compress87C1 A B D X
              ⟨y.val, (Paqbr88C1.mem_repSet88C1.mp y.property).1⟩ w
            * Paqbr87C1.compress87C1 A B D Y w
              ⟨y'.val, (Paqbr88C1.mem_repSet88C1.mp y'.property).1⟩ := by
          have h := congrFun (congrFun hKmul
            ⟨y.val, (Paqbr88C1.mem_repSet88C1.mp y.property).1⟩)
            ⟨y'.val, (Paqbr88C1.mem_repSet88C1.mp y'.property).1⟩
          rw [Matrix.mul_apply] at h
          simpa using h.symm
      _ = ∑ w ∈ D,
            ((A.card : ℂ)⁻¹ * ∑ x ∈ X,
              star (Paqbr83C3.char2 x y.val)
                * Paqbr83C3.char2 x w)
            * ((A.card : ℂ)⁻¹ * ∑ x ∈ Y,
              star (Paqbr83C3.char2 x w)
                * Paqbr83C3.char2 x y'.val) := by
          have hattach : ∑ w : D,
                Paqbr87C1.compress87C1 A B D X
                  ⟨y.val, (Paqbr88C1.mem_repSet88C1.mp y.property).1⟩ w
                * Paqbr87C1.compress87C1 A B D Y w
                  ⟨y'.val, (Paqbr88C1.mem_repSet88C1.mp y'.property).1⟩
              = ∑ w ∈ D.attach,
                ((A.card : ℂ)⁻¹ * ∑ x ∈ X,
                  star (Paqbr83C3.char2 x y.val)
                    * Paqbr83C3.char2 x w.val)
                * ((A.card : ℂ)⁻¹ * ∑ x ∈ Y,
                  star (Paqbr83C3.char2 x w.val)
                    * Paqbr83C3.char2 x y'.val) :=
            Finset.sum_congr (Finset.univ_eq_attach D)
              (fun w _ => by
                rw [Paqbr88C1.compress_entry88C1 hXsub,
                  Paqbr88C1.compress_entry88C1 hYsub])
          rw [hattach]
          exact Finset.sum_attach D (fun w => ((A.card : ℂ)⁻¹
              * ∑ x ∈ X, star (Paqbr83C3.char2 x y.val)
                * Paqbr83C3.char2 x w)
            * ((A.card : ℂ)⁻¹ * ∑ x ∈ Y,
              star (Paqbr83C3.char2 x w)
                * Paqbr83C3.char2 x y'.val))
      _ = (q : ℂ) * ∑ r ∈ Paqbr88C1.repSet88C1 q b D,
            ((A.card : ℂ)⁻¹ * ∑ x ∈ X,
              star (Paqbr83C3.char2 x y.val)
                * Paqbr83C3.char2 x r)
            * ((A.card : ℂ)⁻¹ * ∑ x ∈ Y,
              star (Paqbr83C3.char2 x r)
                * Paqbr83C3.char2 x y'.val) :=
          Paqbr88C1.sum_eq_q_mul_sum_rep88C1 hq hb hDrep hDshift hf
      _ = (q : ℂ) * ∑ r : Paqbr88C1.repSet88C1 q b D,
            Paqbr87C1.compress87C1 A B D X
              ⟨y.val, (Paqbr88C1.mem_repSet88C1.mp y.property).1⟩
              ⟨r.val, (Paqbr88C1.mem_repSet88C1.mp r.property).1⟩
            * Paqbr87C1.compress87C1 A B D Y
              ⟨r.val, (Paqbr88C1.mem_repSet88C1.mp r.property).1⟩
              ⟨y'.val, (Paqbr88C1.mem_repSet88C1.mp y'.property).1⟩ := by
          congr 1
          symm
          have hattach : ∑ r : Paqbr88C1.repSet88C1 q b D,
                Paqbr87C1.compress87C1 A B D X
                  ⟨y.val, (Paqbr88C1.mem_repSet88C1.mp y.property).1⟩
                  ⟨r.val, (Paqbr88C1.mem_repSet88C1.mp r.property).1⟩
                * Paqbr87C1.compress87C1 A B D Y
                  ⟨r.val, (Paqbr88C1.mem_repSet88C1.mp r.property).1⟩
                  ⟨y'.val, (Paqbr88C1.mem_repSet88C1.mp y'.property).1⟩
              = ∑ r ∈ (Paqbr88C1.repSet88C1 q b D).attach,
                ((A.card : ℂ)⁻¹ * ∑ x ∈ X,
                  star (Paqbr83C3.char2 x y.val)
                    * Paqbr83C3.char2 x r.val)
                * ((A.card : ℂ)⁻¹ * ∑ x ∈ Y,
                  star (Paqbr83C3.char2 x r.val)
                    * Paqbr83C3.char2 x y'.val) :=
            Finset.sum_congr (Finset.univ_eq_attach
              (Paqbr88C1.repSet88C1 q b D))
              (fun r _ => by
                rw [Paqbr88C1.compress_entry88C1 hXsub,
                  Paqbr88C1.compress_entry88C1 hYsub])
          rw [hattach]
          exact Finset.sum_attach (Paqbr88C1.repSet88C1 q b D)
            (fun w => ((A.card : ℂ)⁻¹ * ∑ x ∈ X,
                star (Paqbr83C3.char2 x y.val)
                  * Paqbr83C3.char2 x w)
              * ((A.card : ℂ)⁻¹ * ∑ x ∈ Y,
                star (Paqbr83C3.char2 x w)
                  * Paqbr83C3.char2 x y'.val))
  rw [Matrix.mul_apply, Matrix.zero_apply]
  rw [Finset.sum_congr rfl (g := fun r : Paqbr88C1.repSet88C1 q b D =>
    (q : ℂ) * ((q : ℂ)
      * (Paqbr87C1.compress87C1 A B D X
          ⟨y.val, (Paqbr88C1.mem_repSet88C1.mp y.property).1⟩
          ⟨r.val, (Paqbr88C1.mem_repSet88C1.mp r.property).1⟩
        * Paqbr87C1.compress87C1 A B D Y
          ⟨r.val, (Paqbr88C1.mem_repSet88C1.mp r.property).1⟩
          ⟨y'.val, (Paqbr88C1.mem_repSet88C1.mp y'.property).1⟩)))
    (fun r _ => by
      rw [Paqbr88C1.compressRep88C1_apply,
        Paqbr88C1.compressRep88C1_apply]
      ring)]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← hkey, mul_zero]

/-- Children of a parent row class are disjoint. -/
theorem rowClass_child_disjoint90 {p q a b v ε α i j : ℕ}
    (hp : 0 < p) (hε : ε < p ^ v) (hij : i ≠ j)
    {A : Finset (ZMod (p ^ a) × ZMod (q ^ b))} :
    Paqbr87C1.rowClass87C1 p q (v + 1) (ε + i * p ^ v) α A
      ∩ Paqbr87C1.rowClass87C1 p q (v + 1) (ε + j * p ^ v) α A
      = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  rw [Finset.mem_inter, Paqbr87C1.mem_rowClass87C1,
    Paqbr87C1.mem_rowClass87C1] at hx
  have heq : ε + i * p ^ v = ε + j * p ^ v := by
    rw [← hx.1.2.1, ← hx.2.2.1]
  apply hij
  have hP : 0 < p ^ v := pow_pos hp v
  have hi : (ε + i * p ^ v) / p ^ v = i := by
    rw [mul_comm i (p ^ v), Nat.add_mul_div_left ε i hP,
      Nat.div_eq_of_lt hε, zero_add]
  have hj : (ε + j * p ^ v) / p ^ v = j := by
    rw [mul_comm j (p ^ v), Nat.add_mul_div_left ε j hP,
      Nat.div_eq_of_lt hε, zero_add]
  rw [← hi, ← hj, heq]

/-! ## Phase ratio and (3.2) orthogonality `S_i S_j = 0` -/

/-- Part of a representative `y ∈ F_{v+1,u}`: the digit
`n_y mod p`, `n_y = y_p / p^{a-v-1}` (§3.2 parts `I_β`;
the part-`β` sublist is `F_{v, u+β·p^{a-v-1}}`). -/
def part90 {p q a b v u : ℕ} (hp : 0 < p)
    {B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (y : Paqbr88C1.repSet88C1 q b
      (Paqbr88C1.cycleCol88C1 (v + 1) u B)) : Fin p :=
  ⟨(y.val.1.val / p ^ (a - (v + 1))) % p, Nat.mod_lt _ hp⟩

/-- Child phase ratio: `Φ_{ε+i·p^v}(y) = Φ_ε(y) · ω^{i·n_y}`
with `ω = ζ_{p^a}^{p^{a-1}}` primitive `p`-th root and
`n_y = y_p / p^{a-v-1}` (paper (4.6) at children). -/
theorem phase_child90 {p q a b v ε α i : ℕ} (hva : v + 1 ≤ a)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    (y : ZMod (p ^ a) × ZMod (q ^ b)) :
    Paqbr88C1.phase88C1 (v + 1) (ε + i * p ^ v) α y
      = Paqbr88C1.phase88C1 (v + 1) ε α y
        * ((ZMod.stdAddChar (1 : ZMod (p ^ a))) ^ p ^ (a - 1))
            ^ (i * (y.1.val / p ^ (a - (v + 1)))) := by
  classical
  set std : ℂ := ZMod.stdAddChar (1 : ZMod (p ^ a)) with hstd
  set n : ℕ := y.1.val / p ^ (a - (v + 1)) with hn
  have hexp : p ^ (a - (v + 1)) * p ^ v = p ^ (a - 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hfactor : (std ^ p ^ (a - (v + 1))) ^ (i * p ^ v * n)
      = (std ^ p ^ (a - 1)) ^ (i * n) := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    calc p ^ (a - (v + 1)) * (i * p ^ v * n)
        = (p ^ (a - (v + 1)) * p ^ v) * (i * n) := by ring
      _ = p ^ (a - 1) * (i * n) := by rw [hexp]
  unfold Paqbr88C1.phase88C1
  rw [show (ε + i * p ^ v) * n = ε * n + i * p ^ v * n by ring,
    pow_add]
  calc (std ^ p ^ (a - (v + 1))) ^ (ε * n)
        * (std ^ p ^ (a - (v + 1))) ^ (i * p ^ v * n)
        * (ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ (α * y.2.val)
      = ((std ^ p ^ (a - (v + 1))) ^ (ε * n)
          * (ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ (α * y.2.val))
        * (std ^ p ^ (a - 1)) ^ (i * n) := by
        rw [hfactor]; ring

/-- `ω^{i·n} = ω^{i·(n mod p)}` for `ω^p = 1`. -/
theorem pow_mul_mod90 {ω : ℂ} {p : ℕ} (hω : ω ^ p = 1)
    (i n : ℕ) : ω ^ (i * n) = ω ^ (i * (n % p)) := by
  rw [Paqbr87C1.pow_eq_pow_mod87C1 hω (i * n),
    Paqbr87C1.pow_eq_pow_mod87C1 hω (i * (n % p))]
  congr 1
  calc (i * n) % p = (i % p * (n % p)) % p := Nat.mul_mod i n p
    _ = (i * (n % p)) % p := by
        rw [Nat.mul_mod i (n % p) p, Nat.mod_mod]

/-- **(3.2) orthogonality on the actual interior data**:
for children `i ≠ j` at level `v+1 ≤ k`, with
`P_i = P(F_{v+1,u}, w_{X_i})`, `S_i = Ω_i P_i Ω_i*`
(`Ω_i = diag(ω^{-iβ})` on part `β = n_y mod p`),
`S_i * S_j = 0`.  Proof: `M_i = D* S_i D` for the common
diagonal phase `D = diag(Φ_ε)` (child phase ratio), and
`M_i M_j = 0` (`compressRep_mul_eq_zero90`). -/
theorem conjPhase_orth_interior90 {p q a b k v u ε α : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hb : 1 ≤ b)
    (hk : 1 ≤ k) (hka : k ≤ a)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B) (hA : A.Nonempty)
    (hBzero : ∀ h < k, Paqbr83C3.fourier2 B
      (((p ^ h : ℕ) : ZMod (p ^ a)), 1) = 0)
    (hvk : v + 1 ≤ k) (hu : u < p ^ (a - (v + 1)))
    (hε : ε < p ^ v) (hα : α < q)
    (i j : Fin p) (hij : i ≠ j) :
    Paqbr87B3.conjPhase87
        (Paqbr87B3.omegaPhase87
          ((ZMod.stdAddChar (1 : ZMod (p ^ a))) ^ p ^ (a - 1)) i
          (part90 hp.pos))
        (Paqbr87B2.proj87B2
          ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
          (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q) (b := b)
            (D := Paqbr88C1.cycleCol88C1 (v + 1) u B))
          (q ^ (b - 1))
          (fun t : ℕ => Paqbr87C2.rowWeight87C2 A
            (Paqbr87C2.rowClass87C2 A (v + 1)
              (ε + (i : ℕ) * p ^ v) α) t))
      * Paqbr87B3.conjPhase87
          (Paqbr87B3.omegaPhase87
            ((ZMod.stdAddChar (1 : ZMod (p ^ a))) ^ p ^ (a - 1)) j
            (part90 hp.pos))
          (Paqbr87B2.proj87B2
            ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
            (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q) (b := b)
              (D := Paqbr88C1.cycleCol88C1 (v + 1) u B))
            (q ^ (b - 1))
            (fun t : ℕ => Paqbr87C2.rowWeight87C2 A
              (Paqbr87C2.rowClass87C2 A (v + 1)
                (ε + (j : ℕ) * p ^ v) α) t)) = 0 := by
  classical
  set D : Finset (ZMod (p ^ a) × ZMod (q ^ b)) :=
    Paqbr88C1.cycleCol88C1 (v + 1) u B with hDdef
  set ω : ℂ := (ZMod.stdAddChar (1 : ZMod (p ^ a))) ^ p ^ (a - 1)
    with hωdef
  have hωprim : IsPrimitiveRoot ω p := by
    have h := Paqbr87C1.isPrimitiveRoot_stdAddChar_pow_sub87C1
      (a := a) hp (k := 1) (by omega)
    simpa using h
  have hω0 : ω ≠ 0 := hωprim.ne_zero hp.pos.ne'
  have hωstar : starRingEnd ℂ ω = ω⁻¹ := by
    rw [starRingEnd_apply, hωdef,
      Paqbr88C1.star_pow_stdAddChar_one88C1]
  -- Child compressions orthogonal.
  have hcomm : Paqbr87C1.diagProj87C1 A
        (Paqbr87C1.rowClass87C1 p q (v + 1) (ε + (j : ℕ) * p ^ v) α A)
      * Paqbr87C1.colProj87C1 A D
    = Paqbr87C1.colProj87C1 A D
      * Paqbr87C1.diagProj87C1 A
        (Paqbr87C1.rowClass87C1 p q (v + 1) (ε + (j : ℕ) * p ^ v)
          α A) :=
    Paqbr87C1.diagProj_rowClass_commutes_colProj_inter87C1
      hp hq hpq hb hk hka (by omega) hvk hspec hA hBzero hu
  have hMM : Paqbr88C1.compressRep88C1 A B D
        (Paqbr87C1.rowClass87C1 p q (v + 1) (ε + (i : ℕ) * p ^ v)
          α A)
      * Paqbr88C1.compressRep88C1 A B D
          (Paqbr87C1.rowClass87C1 p q (v + 1) (ε + (j : ℕ) * p ^ v)
            α A) = 0 :=
    compressRep_mul_eq_zero90 hq hb hspec hA hcomm
      (rowClass_child_disjoint90 hp.pos hε
        (fun h => hij (Fin.ext h)))
  -- `M_i = Dᴴ S_i D` entrywise, `D = diag Φ_ε`.
  set Φ : Paqbr88C1.repSet88C1 q b D → ℂ :=
    fun y => Paqbr88C1.phase88C1 (v + 1) ε α y.val with hΦdef
  have hM : ∀ t : Fin p,
      Paqbr88C1.compressRep88C1 A B D
          (Paqbr87C1.rowClass87C1 p q (v + 1) (ε + (t : ℕ) * p ^ v)
            α A)
        = (Matrix.diagonal Φ)ᴴ
          * Paqbr87B3.conjPhase87
              (Paqbr87B3.omegaPhase87 ω t (part90 hp.pos))
              (Paqbr87B2.proj87B2
                ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
                (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q)
                  (b := b) (D := D))
                (q ^ (b - 1))
                (fun s : ℕ => Paqbr87C2.rowWeight87C2 A
                  (Paqbr87C2.rowClass87C2 A (v + 1)
                    (ε + (t : ℕ) * p ^ v) α) s))
          * Matrix.diagonal Φ := by
    intro t
    have hentry := (Paqbr88C1.lemma43_weighted_projection88C1
      (ε := ε + (t : ℕ) * p ^ v) hp hq hpq hb hk hka hspec hA
      hBzero (by omega) hvk hu hα).2.2.1
    ext y y'
    rw [hentry y y']
    have hproj : Paqbr88C1.weightProj88C1 A
          (Paqbr87C2.rowClass87C2 A (v + 1) (ε + (t : ℕ) * p ^ v) α)
          D
        = Paqbr87B2.proj87B2
            ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
            (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q) (b := b)
              (D := D))
            (q ^ (b - 1))
            (fun s : ℕ => Paqbr87C2.rowWeight87C2 A
              (Paqbr87C2.rowClass87C2 A (v + 1)
                (ε + (t : ℕ) * p ^ v) α) s) :=
      Paqbr89E1.weightProj88C1_eq_proj89 A _ D
    rw [hproj, phase_child90 (by omega : v + 1 ≤ a) y.val,
      phase_child90 (by omega : v + 1 ≤ a) y'.val]
    -- RHS entry.
    have hRHS : ((Matrix.diagonal Φ)ᴴ
          * Paqbr87B3.conjPhase87
              (Paqbr87B3.omegaPhase87 ω t (part90 hp.pos))
              (Paqbr87B2.proj87B2
                ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
                (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q)
                  (b := b) (D := D))
                (q ^ (b - 1))
                (fun s : ℕ => Paqbr87C2.rowWeight87C2 A
                  (Paqbr87C2.rowClass87C2 A (v + 1)
                    (ε + (t : ℕ) * p ^ v) α) s))
          * Matrix.diagonal Φ) y y'
        = star (Φ y)
          * (ω ^ (-((t : ℤ)
                * ((part90 hp.pos y : ℤ)
                  - (part90 hp.pos y' : ℤ))))
              * Paqbr87B2.proj87B2
                  ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
                  (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q)
                    (b := b) (D := D))
                  (q ^ (b - 1))
                  (fun s : ℕ => Paqbr87C2.rowWeight87C2 A
                    (Paqbr87C2.rowClass87C2 A (v + 1)
                      (ε + (t : ℕ) * p ^ v) α) s) y y')
          * Φ y' := by
      have hdiagΦ : (Matrix.diagonal Φ)ᴴ
          = Matrix.diagonal (fun y => star (Φ y)) := by
        ext ξ η
        by_cases h : ξ = η
        · subst h
          simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
        · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ h,
            Matrix.diagonal_apply_ne _ (Ne.symm h)]
      rw [Matrix.mul_diagonal, hdiagΦ, Matrix.diagonal_mul]
      simp only [RCLike.star_def]
      rw [Paqbr87B3.omegaConj_entry87 hω0 hωstar t (part90 hp.pos)
        _ y y']
    rw [hRHS]
    -- Phase factors: `star (ω^{t·n_y}) = ω^{-t·part y}` etc.
    have hstarω : star ω = ω⁻¹ := by
      rw [hωdef, Paqbr88C1.star_pow_stdAddChar_one88C1]
    have hpow_y : ω ^ ((t : ℕ)
          * (y.val.1.val / p ^ (a - (v + 1))))
        = ω ^ ((t : ℕ) * (part90 hp.pos y : ℕ)) :=
      pow_mul_mod90 hωprim.pow_eq_one _ _
    have hpow_y' : ω ^ ((t : ℕ)
          * (y'.val.1.val / p ^ (a - (v + 1))))
        = ω ^ ((t : ℕ) * (part90 hp.pos y' : ℕ)) :=
      pow_mul_mod90 hωprim.pow_eq_one _ _
    have hphase : ω ^ (-((t : ℤ)
          * ((part90 hp.pos y : ℤ) - (part90 hp.pos y' : ℤ))))
        = (ω ^ ((t : ℕ) * (part90 hp.pos y : ℕ)))⁻¹
          * ω ^ ((t : ℕ) * (part90 hp.pos y' : ℕ)) := by
      rw [show (-((t : ℤ)
            * ((part90 hp.pos y : ℤ) - (part90 hp.pos y' : ℤ))))
          = -((((t : ℕ) * (part90 hp.pos y : ℕ) : ℕ)) : ℤ)
            + ((((t : ℕ) * (part90 hp.pos y' : ℕ) : ℕ)) : ℤ) by
          push_cast; ring,
        zpow_add₀ hω0, _root_.zpow_neg, zpow_natCast, zpow_natCast]
    rw [hphase, star_mul, hpow_y, hpow_y']
    have hstar_pow : star (ω ^ ((t : ℕ) * (part90 hp.pos y : ℕ)))
        = (ω ^ ((t : ℕ) * (part90 hp.pos y : ℕ)))⁻¹ := by
      rw [star_pow, hstarω, inv_pow]
    rw [hstar_pow]
    ring
  -- Conjugate back: `S_i = conjPhase Φ M_i`, so
  -- `S_i S_j = conjPhase Φ (M_i M_j) = 0`.
  have hΦunit : ∀ y, Φ y * starRingEnd ℂ (Φ y) = 1 := by
    intro y
    rw [starRingEnd_apply]
    exact Paqbr88C1.phase_mul_star_phase88C1 y.val
  have hM' : ∀ t : Fin p,
      Paqbr88C1.compressRep88C1 A B D
          (Paqbr87C1.rowClass87C1 p q (v + 1) (ε + (t : ℕ) * p ^ v)
            α A)
        = Paqbr87B3.conjPhase87 (fun y => starRingEnd ℂ (Φ y))
            (Paqbr87B3.conjPhase87
              (Paqbr87B3.omegaPhase87 ω t (part90 hp.pos))
              (Paqbr87B2.proj87B2
                ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
                (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q)
                  (b := b) (D := D))
                (q ^ (b - 1))
                (fun s : ℕ => Paqbr87C2.rowWeight87C2 A
                  (Paqbr87C2.rowClass87C2 A (v + 1)
                    (ε + (t : ℕ) * p ^ v) α) s))) := by
    intro t
    rw [hM t]
    unfold Paqbr87B3.conjPhase87
    have hdiag : Matrix.diagonal (fun y => starRingEnd ℂ (Φ y))
        = (Matrix.diagonal Φ)ᴴ := by
      ext ξ η
      by_cases h : ξ = η
      · subst h
        simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
      · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ h,
          Matrix.diagonal_apply_ne _ (Ne.symm h)]
    rw [hdiag, Matrix.conjTranspose_conjTranspose]
  have hS : ∀ t : Fin p,
      Paqbr87B3.conjPhase87
          (Paqbr87B3.omegaPhase87 ω t (part90 hp.pos))
          (Paqbr87B2.proj87B2
            ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
            (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q)
              (b := b) (D := D))
            (q ^ (b - 1))
            (fun s : ℕ => Paqbr87C2.rowWeight87C2 A
              (Paqbr87C2.rowClass87C2 A (v + 1)
                (ε + (t : ℕ) * p ^ v) α) s))
        = Paqbr87B3.conjPhase87 Φ
            (Paqbr88C1.compressRep88C1 A B D
              (Paqbr87C1.rowClass87C1 p q (v + 1)
                (ε + (t : ℕ) * p ^ v) α A)) := by
    intro t
    rw [hM' t, conjPhase_star_conjPhase90 hΦunit]
  rw [hS i, hS j, ← conjPhase_mul90 hΦunit, hMM, conjPhase_zero90]

/-! ## Diagonal blocks `H_β` are projections (Lemma 3.1/3.2) -/

/-- Orthogonal projection transport along an index equivalence. -/
theorem isProj_reindex90 {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] (e : I ≃ J) {M : Matrix I I ℂ}
    (hM : Paqbr87B3.IsProj87 M) :
    Paqbr87B3.IsProj87 (Matrix.reindex e e M) := by
  classical
  constructor
  · ext ξ η
    have h := congrFun (congrFun hM.1 (e.symm ξ)) (e.symm η)
    simp only [Matrix.conjTranspose_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply] at h ⊢
    exact h
  · ext ξ η
    have h := congrFun (congrFun hM.2 (e.symm ξ)) (e.symm η)
    rw [Matrix.mul_apply] at h ⊢
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← h]
    exact Fintype.sum_equiv e.symm
      (fun κ => M (e.symm ξ) (e.symm κ) * M (e.symm κ) (e.symm η))
      (fun κ => M (e.symm ξ) κ * M κ (e.symm η)) (fun κ => rfl)

/-- Lemma 4.3 from Lemma 4.2 commutation alone (any level
`v ≤ a`, including `v = 0` where 88C1's stated Lemma 4.3
needs `1 ≤ v`): if `E_X` commutes with `Π_D`,
`D = cycleCol88C1 v u B`, then `P(F_{v,u}, w_X)` is an
orthogonal projection.  Proof as in 88C1 Lemma 4.3. -/
theorem weightProj_orth_of_comm90 {p q a b v u ε α : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hb : 1 ≤ b) (hva : v ≤ a)
    (hα : α < q) [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B) (hA : A.Nonempty)
    (hcomm : Paqbr87C1.diagProj87C1 A
          (Paqbr87C1.rowClass87C1 p q v ε α A)
        * Paqbr87C1.colProj87C1 A (Paqbr88C1.cycleCol88C1 v u B)
      = Paqbr87C1.colProj87C1 A (Paqbr88C1.cycleCol88C1 v u B)
        * Paqbr87C1.diagProj87C1 A
          (Paqbr87C1.rowClass87C1 p q v ε α A)) :
    Paqbr87B1.IsOrthProj
      (Paqbr88C1.weightProj88C1 A
        (Paqbr87C2.rowClass87C2 A v ε α)
        (Paqbr88C1.cycleCol88C1 v u B)) := by
  classical
  obtain ⟨hDrep, hDshift, hDsub, hDcol⟩ :=
    Paqbr88C1.cycleCol_properties88C1 (p := p) (a := a) (v := v)
      (u := u) (B := B) hq hb
  have hMorth : Paqbr87B1.IsOrthProj
      (Paqbr88C1.compressRep88C1 A B (Paqbr88C1.cycleCol88C1 v u B)
        (Paqbr87C1.rowClass87C1 p q v ε α A)) :=
    Paqbr88C1.compressRep_isOrthProj88C1 hq hb hspec hA hDsub
      hDrep hDshift hcomm
  have hentry : ∀ y y' : Paqbr88C1.repSet88C1 q b
        (Paqbr88C1.cycleCol88C1 v u B),
      Paqbr88C1.compressRep88C1 A B (Paqbr88C1.cycleCol88C1 v u B)
          (Paqbr87C1.rowClass87C1 p q v ε α A) y y'
        = star (Paqbr88C1.phase88C1 v ε α y.val)
          * Paqbr88C1.weightProj88C1 A
              (Paqbr87C2.rowClass87C2 A v ε α)
              (Paqbr88C1.cycleCol88C1 v u B) y y'
          * Paqbr88C1.phase88C1 v ε α y'.val :=
    fun y y' => Paqbr88C1.compressRep_eq_phase_weightProj88C1
      hp hq hb hva hα hA.card_pos.ne' hDcol y y'
  have hconj := Paqbr87B1.isOrthProj_diagonal_conj hMorth
    (d := fun y : Paqbr88C1.repSet88C1 q b
      (Paqbr88C1.cycleCol88C1 v u B) =>
      star (Paqbr88C1.phase88C1 v ε α y.val))
    (fun y => by
      rw [star_star]
      exact Paqbr88C1.star_phase_mul_phase88C1 y.val)
  have hmat : Matrix.diagonal
        (fun y : Paqbr88C1.repSet88C1 q b
          (Paqbr88C1.cycleCol88C1 v u B) =>
          star (star (Paqbr88C1.phase88C1 v ε α y.val)))
        * Paqbr88C1.compressRep88C1 A B
            (Paqbr88C1.cycleCol88C1 v u B)
            (Paqbr87C1.rowClass87C1 p q v ε α A)
        * Matrix.diagonal
            (fun y : Paqbr88C1.repSet88C1 q b
              (Paqbr88C1.cycleCol88C1 v u B) =>
              star (Paqbr88C1.phase88C1 v ε α y.val))
      = Paqbr88C1.weightProj88C1 A
          (Paqbr87C2.rowClass87C2 A v ε α)
          (Paqbr88C1.cycleCol88C1 v u B) := by
    ext y y'
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, star_star]
    rw [hentry y y']
    calc Paqbr88C1.phase88C1 v ε α y.val
          * (star (Paqbr88C1.phase88C1 v ε α y.val)
            * Paqbr88C1.weightProj88C1 A
                (Paqbr87C2.rowClass87C2 A v ε α)
                (Paqbr88C1.cycleCol88C1 v u B) y y'
            * Paqbr88C1.phase88C1 v ε α y'.val)
          * star (Paqbr88C1.phase88C1 v ε α y'.val)
        = (Paqbr88C1.phase88C1 v ε α y.val
            * star (Paqbr88C1.phase88C1 v ε α y.val))
          * Paqbr88C1.weightProj88C1 A
              (Paqbr87C2.rowClass87C2 A v ε α)
              (Paqbr88C1.cycleCol88C1 v u B) y y'
          * (Paqbr88C1.phase88C1 v ε α y'.val
            * star (Paqbr88C1.phase88C1 v ε α y'.val)) := by ring
      _ = Paqbr88C1.weightProj88C1 A
            (Paqbr87C2.rowClass87C2 A v ε α)
            (Paqbr88C1.cycleCol88C1 v u B) y y' := by
          rw [Paqbr88C1.phase_mul_star_phase88C1,
            Paqbr88C1.phase_mul_star_phase88C1, one_mul, mul_one]
  rwa [hmat] at hconj

/-- Sum of child projections is the parent-weight projection
on the same frequency list `F_{v+1,u}` (§4.4 weight
refinement `w_parent = ∑ i, w_i` pointwise). -/
theorem sum_child_proj90 {p q a b v u ε α : ℕ} (hp : 0 < p)
    (hε : ε < p ^ v) [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))} :
    (∑ i : Fin p, Paqbr87B2.proj87B2
        ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
        (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q) (b := b)
          (D := Paqbr88C1.cycleCol88C1 (v + 1) u B))
        (q ^ (b - 1))
        (fun t : ℕ => Paqbr87C2.rowWeight87C2 A
          (Paqbr87C2.rowClass87C2 A (v + 1) (ε + (i : ℕ) * p ^ v)
            α) t))
      = Paqbr87B2.proj87B2
          ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
          (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q) (b := b)
            (D := Paqbr88C1.cycleCol88C1 (v + 1) u B))
          (q ^ (b - 1))
          (fun t : ℕ => Paqbr87C2.rowWeight87C2 A
            (Paqbr87C2.rowClass87C2 A v ε α) t) := by
  classical
  ext y y'
  rw [Matrix.sum_apply, Paqbr87B2.proj87B2_apply]
  rw [Finset.sum_congr rfl (g := fun i : Fin p =>
      ∑ t ∈ range (q ^ (b - 1)),
        (Paqbr87C2.rowWeight87C2 A
          (Paqbr87C2.rowClass87C2 A (v + 1) (ε + (i : ℕ) * p ^ v)
            α) t : ℂ)
        * ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
            ^ ((t : ℤ) * (Paqbr88C1.freq88C1 y'
              - Paqbr88C1.freq88C1 y)))
    (fun i _ => Paqbr87B2.proj87B2_apply _ _ _ _ y y')]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.sum_mul]
  congr 1
  have h := Paqbr87C2.rowWeight_parent_eq_sum_child87C2 hp A v ε α
    hε t
  rw [h]
  push_cast
  exact Fin.sum_univ_eq_sum_range
    (fun i => (Paqbr87C2.rowWeight87C2 A
      (Paqbr87C2.rowClass87C2 A (v + 1) (ε + i * p ^ v) α) t : ℂ)) p

/-- **Diagonal block `H_β` is an orthogonal projection**
(Lemmas 3.1/3.2 block input, actual interior data): the
`β`-block of `∑ i, P_i` on `F_{v+1,u}` is, entrywise, the
parent-weight projection `P(F_{v,u_β}, w_parent)` with
`u_β = u + β·p^{a-v-1}`, transported along the digit
identification `{y ∈ F_{v+1,u} : n_y ≡ β} ≃ F_{v,u_β}`.
Parent orthogonality is Lemma 4.3 for `v ≥ 1` and, for
`v = 0`, Lemma 4.2 `α`-commutation via
`weightProj_orth_of_comm90`.  No hypothesis on `H_β`. -/
theorem block_proj_interior90 {p q a b k v u ε α : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hb : 1 ≤ b)
    (hk : 1 ≤ k) (hka : k ≤ a)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B) (hA : A.Nonempty)
    (hBzero : ∀ h < k, Paqbr83C3.fourier2 B
      (((p ^ h : ℕ) : ZMod (p ^ a)), 1) = 0)
    (hvk : v + 1 ≤ k) (hu : u < p ^ (a - (v + 1)))
    (hε : ε < p ^ v) (hα : α < q) (β : Fin p) :
    Paqbr87B3.IsProj87
      (Paqbr87B3.block87 (part90 hp.pos) β
        (∑ i : Fin p, Paqbr87B2.proj87B2
          ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
          (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q) (b := b)
            (D := Paqbr88C1.cycleCol88C1 (v + 1) u B))
          (q ^ (b - 1))
          (fun t : ℕ => Paqbr87C2.rowWeight87C2 A
            (Paqbr87C2.rowClass87C2 A (v + 1)
              (ε + (i : ℕ) * p ^ v) α) t))) := by
  classical
  set P : ℕ := p ^ (a - (v + 1)) with hPdef
  have hPpos : 0 < P := pow_pos hp.pos _
  have hpav : p ^ (a - v) = p * P := by
    rw [hPdef, ← pow_succ']
    congr 1
    omega
  set uβ : ℕ := u + (β : ℕ) * P with huβdef
  have huβ : uβ < p ^ (a - v) := by
    rw [hpav, huβdef]
    calc u + (β : ℕ) * P < P + (β : ℕ) * P :=
          Nat.add_lt_add_right hu _
      _ = ((β : ℕ) + 1) * P := by ring
      _ ≤ p * P :=
          Nat.mul_le_mul_right P (Nat.succ_le_of_lt β.isLt)
  -- Parent projection orthogonality.
  have hparent : Paqbr87B1.IsOrthProj
      (Paqbr88C1.weightProj88C1 A
        (Paqbr87C2.rowClass87C2 A v ε α)
        (Paqbr88C1.cycleCol88C1 v uβ B)) := by
    by_cases hv0 : v = 0
    · subst hv0
      have hε0 : ε = 0 := by
        simpa using hε
      subst hε0
      have hrow : Paqbr87C1.rowClass87C1 p q 0 0 α A
          = Paqbr87C1.rowClassQ87C1 q α A := by
        ext x
        simp [Paqbr87C1.mem_rowClass87C1,
          Paqbr87C1.mem_rowClassQ87C1, Nat.mod_one]
      apply weightProj_orth_of_comm90 hp hq hb (Nat.zero_le a) hα
        hspec hA
      rw [hrow]
      exact Paqbr87C1.diagProj_rowClassQ_commutes_colProj_inter87C1
        hq hb
    · exact (Paqbr88C1.lemma43_weighted_projection88C1 hp hq hpq
        hb hk hka hspec hA hBzero
        (Nat.one_le_iff_ne_zero.mpr hv0) (by omega) huβ hα).1
  -- Digit identification of the `β`-block index set.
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
      Paqbr87C1.mod_mul_eq87C1 hPpos hp.pos
    have hlt : y.1.val % P < P := Nat.mod_lt _ hPpos
    have h1 : y.1.val % P = u := by
      have h2 : (y.1.val % (p * P)) % P = u := by
        rw [hy, huβdef, Nat.mul_comm (β : ℕ) P,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
      rw [Nat.mod_mod_of_dvd _ (show P ∣ p * P from ⟨p, Nat.mul_comm p P⟩)] at h2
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
    rw [hpav, Paqbr87C1.mod_mul_eq87C1 hPpos hp.pos, h1, h2,
      huβdef, Nat.mul_comm]
  let e : Paqbr88C1.repSet88C1 q b
        (Paqbr88C1.cycleCol88C1 v uβ B)
      ≃ {y : Paqbr88C1.repSet88C1 q b
          (Paqbr88C1.cycleCol88C1 (v + 1) u B) //
          part90 hp.pos y = β} :=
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
                simpa [part90] using h)⟩,
          (Paqbr88C1.mem_repSet88C1.mp y.val.property).2⟩⟩,
      left_inv := fun z => Subtype.ext rfl,
      right_inv := fun y => Subtype.ext (Subtype.ext rfl) }
  -- Block entries are parent-projection entries.
  have hblock : Paqbr87B3.block87 (part90 hp.pos) β
        (∑ i : Fin p, Paqbr87B2.proj87B2
          ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
          (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q) (b := b)
            (D := Paqbr88C1.cycleCol88C1 (v + 1) u B))
          (q ^ (b - 1))
          (fun t : ℕ => Paqbr87C2.rowWeight87C2 A
            (Paqbr87C2.rowClass87C2 A (v + 1)
              (ε + (i : ℕ) * p ^ v) α) t))
      = Matrix.reindex e e
          (Paqbr88C1.weightProj88C1 A
            (Paqbr87C2.rowClass87C2 A v ε α)
            (Paqbr88C1.cycleCol88C1 v uβ B)) := by
    ext ⟨y, hy⟩ ⟨y', hy'⟩
    rw [Paqbr87B3.block87_apply, sum_child_proj90 hp.pos hε,
      Paqbr89E1.weightProj88C1_eq_proj89]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [Paqbr87B2.proj87B2_apply, Paqbr87B2.proj87B2_apply]
    rfl
  rw [hblock]
  exact isProj_reindex90 e ⟨hparent.1, hparent.2⟩

/-! ## Theorem 2 interior step and induction `σ ∈ R_v` -/

/-- **Theorem 2 interior loss step** (Lemmas 3.1/3.2 on actual
data): if the parent total `σ_parent ∈ R_v` then every child
total `σ_i ∈ R_{v+1}`, for `v + 1 ≤ k`.  All orthogonality
inputs are proved here from Lemma 4.3 actual projections
(`hP`), child-compression orthogonality (`horth`), and the
diagonal-block projection (`hH`).  The **only** assumed input
is `hJ`, the Lemma 2.5 `J_{j,c}` assembly conclusion in its
saturated form (batch90 B1 line, to be fed at integration):
*if* every `ζ'`-frequency fiber of `F_{v+1,0}` lies in a
single part, *then* some fiber `c` is nonempty and saturated
for every child, `cnt(c)·σ_i = 1`.  `σ ∈ R_{v+1}` itself is
not assumed. -/
theorem inLocal_child_of_parent90 {p q a b k v ε α : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hb : 1 ≤ b)
    (hk : 1 ≤ k) (hka : k ≤ a)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B) (hA : A.Nonempty)
    (hBzero : ∀ h < k, Paqbr83C3.fourier2 B
      (((p ^ h : ℕ) : ZMod (p ^ a)), 1) = 0)
    (hvk : v + 1 ≤ k) (hε : ε < p ^ v) (hα : α < q)
    (hJ : (∀ ξ η : Paqbr88C1.repSet88C1 q b
          (Paqbr88C1.cycleCol88C1 (v + 1) 0 B),
        Paqbr88C1.freq88C1 ξ = Paqbr88C1.freq88C1 η
          → part90 hp.pos ξ = part90 hp.pos η)
      → ∃ c : ℕ, c < q ^ (b - 1)
        ∧ 0 < Paqbr87B2.cnt87B2
            (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q)
              (b := b)
              (D := Paqbr88C1.cycleCol88C1 (v + 1) 0 B))
            (q ^ (b - 1)) c
        ∧ ∀ i : Fin p,
          (Paqbr87B2.cnt87B2
              (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q)
                (b := b)
                (D := Paqbr88C1.cycleCol88C1 (v + 1) 0 B))
              (q ^ (b - 1)) c : ℚ)
            * Paqbr87B2.total87B2 (q ^ (b - 1))
                (fun t : ℕ => Paqbr87C2.rowWeight87C2 A
                  (Paqbr87C2.rowClass87C2 A (v + 1)
                    (ε + (i : ℕ) * p ^ v) α) t) = 1)
    (hparent : Paqbr83C1.InLocal83C1 p v
      (Paqbr87C2.totalWeight87C2 A
        (Paqbr87C2.rowClass87C2 A v ε α)))
    (i : Fin p) :
    Paqbr83C1.InLocal83C1 p (v + 1)
      (Paqbr87C2.totalWeight87C2 A
        (Paqbr87C2.rowClass87C2 A (v + 1)
          (ε + (i : ℕ) * p ^ v) α)) := by
  classical
  have hu : 0 < p ^ (a - (v + 1)) := pow_pos hp.pos _
  have hωprim : IsPrimitiveRoot
      ((ZMod.stdAddChar (1 : ZMod (p ^ a))) ^ p ^ (a - 1)) p := by
    have h := Paqbr87C1.isPrimitiveRoot_stdAddChar_pow_sub87C1
      (a := a) hp (k := 1) (by omega)
    simpa using h
  have hωstar : starRingEnd ℂ
      ((ZMod.stdAddChar (1 : ZMod (p ^ a))) ^ p ^ (a - 1))
      = ((ZMod.stdAddChar (1 : ZMod (p ^ a))) ^ p ^ (a - 1))⁻¹ := by
    rw [starRingEnd_apply,
      Paqbr88C1.star_pow_stdAddChar_one88C1]
  have hζprim : IsPrimitiveRoot
      ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q) (q ^ (b - 1)) := by
    have h := Paqbr88B1.isPrimitiveRoot_pow_q88 hq
      (Paqbr84C1.isPrimitiveRoot_stdAddChar_one (N := q ^ b)) hb
    simpa using h
  have hP : ∀ i : Fin p, Paqbr87B3.IsProj87
      (Paqbr87B2.proj87B2
        ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
        (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q) (b := b)
          (D := Paqbr88C1.cycleCol88C1 (v + 1) 0 B))
        (q ^ (b - 1))
        (fun t : ℕ => Paqbr87C2.rowWeight87C2 A
          (Paqbr87C2.rowClass87C2 A (v + 1)
            (ε + (i : ℕ) * p ^ v) α) t)) := by
    intro i
    have h := (Paqbr88C1.lemma43_weighted_projection88C1
      (v := v + 1) (ε := ε + (i : ℕ) * p ^ v) (u := 0) (α := α)
      hp hq hpq hb hk hka hspec hA hBzero (Nat.succ_pos v) hvk hu
      hα).1
    rw [Paqbr89E1.weightProj88C1_eq_proj89] at h
    exact ⟨h.1, h.2⟩
  have heq : ∀ i j : Fin p,
      Paqbr87B2.total87B2 (q ^ (b - 1))
          (fun t : ℕ => Paqbr87C2.rowWeight87C2 A
            (Paqbr87C2.rowClass87C2 A (v + 1)
              (ε + (i : ℕ) * p ^ v) α) t)
        = Paqbr87B2.total87B2 (q ^ (b - 1))
            (fun t : ℕ => Paqbr87C2.rowWeight87C2 A
              (Paqbr87C2.rowClass87C2 A (v + 1)
                (ε + (j : ℕ) * p ^ v) α) t) :=
    fun i j => totals_eq90 hp hq hpq hωprim hωstar hζprim
      (part90 hp.pos) hP
      (fun i j hij => conjPhase_orth_interior90 hp hq hpq hb hk
        hka hspec hA hBzero hvk hu hε hα i j hij)
      (fun β => block_proj_interior90 hp hq hpq hb hk hka hspec
        hA hBzero hvk hu hε hα β)
      hJ i j
  have hsum : Paqbr83C1.InLocal83C1 p v
      (∑ i : Fin p, Paqbr87B2.total87B2 (q ^ (b - 1))
        (fun t : ℕ => Paqbr87C2.rowWeight87C2 A
          (Paqbr87C2.rowClass87C2 A (v + 1)
            (ε + (i : ℕ) * p ^ v) α) t)) := by
    have h := Paqbr87C2.totalWeight_parent_eq_sum_child87C2
      hp.pos A v ε α hε
    rw [h] at hparent
    rw [Fin.sum_univ_eq_sum_range
      (fun i => Paqbr87B2.total87B2 (q ^ (b - 1))
        (fun t : ℕ => Paqbr87C2.rowWeight87C2 A
          (Paqbr87C2.rowClass87C2 A (v + 1) (ε + i * p ^ v) α)
          t)) p]
    exact hparent
  exact inLocal_total_loss90 hp heq hsum i

/-- **Theorem 2 interior `σ ∈ R_v` by induction**
(paper scope `1 ≤ v ≤ k`): under the Lemma 4.3/4.4
hypotheses (`B[N/p^h] = 0` for `h < k`, i.e. `k` pinned
below the first nonzero `p`-mask), the saturated base
`A[q] = 0` (pure zero, batch90 A-line input; gives
`σ = 1 ∈ R_0`), and the Lemma 2.5 `J_{j,c}` assembly
conclusion `hJ` at every interior step (batch90 B1 line,
explicit literal hypothesis, to be fed at integration),
every interior total at level `1 ≤ v ≤ k` lies in `R_v`:
`InLocal83C1 p v (totalWeight87C2 A (rowClass87C2 A v ε α))`
for all `ε < p^v`, `α < q` (no strict-count side condition
needed).  This is the `hRv89` conclusion of 89E1 restricted
to the paper's range `v ≤ k`; see the header for the
`v < a` scope correction. -/
theorem hRv90 {p q a b k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hb : 1 ≤ b)
    (hk : 1 ≤ k) (hka : k ≤ a)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B) (hA : A.Nonempty)
    (hBzero : ∀ h < k, Paqbr83C3.fourier2 B
      (((p ^ h : ℕ) : ZMod (p ^ a)), 1) = 0)
    (hmaskQ : Paqbr83C3.fourier2 A
      (0, ((q ^ (b - 1) : ℕ) : ZMod (q ^ b))) = 0)
    (hJ : ∀ v ε α : ℕ, v + 1 ≤ k → ε < p ^ v → α < q →
      (∀ ξ η : Paqbr88C1.repSet88C1 q b
            (Paqbr88C1.cycleCol88C1 (v + 1) 0 B),
          Paqbr88C1.freq88C1 ξ = Paqbr88C1.freq88C1 η
            → part90 hp.pos ξ = part90 hp.pos η)
        → ∃ c : ℕ, c < q ^ (b - 1)
          ∧ 0 < Paqbr87B2.cnt87B2
              (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q)
                (b := b)
                (D := Paqbr88C1.cycleCol88C1 (v + 1) 0 B))
              (q ^ (b - 1)) c
          ∧ ∀ i : Fin p,
            (Paqbr87B2.cnt87B2
                (Paqbr88C1.freq88C1 (p := p) (a := a) (q := q)
                  (b := b)
                  (D := Paqbr88C1.cycleCol88C1 (v + 1) 0 B))
                (q ^ (b - 1)) c : ℚ)
              * Paqbr87B2.total87B2 (q ^ (b - 1))
                  (fun t : ℕ => Paqbr87C2.rowWeight87C2 A
                    (Paqbr87C2.rowClass87C2 A (v + 1)
                      (ε + (i : ℕ) * p ^ v) α) t) = 1) :
    ∀ v : ℕ, 1 ≤ v → v ≤ k → ∀ ε : ℕ, ε < p ^ v →
      ∀ α : ℕ, α < q →
      Paqbr83C1.InLocal83C1 p v
        (Paqbr87C2.totalWeight87C2 A
          (Paqbr87C2.rowClass87C2 A v ε α)) := by
  classical
  have key : ∀ v : ℕ, v ≤ k → ∀ ε : ℕ, ε < p ^ v →
      ∀ α : ℕ, α < q →
      Paqbr83C1.InLocal83C1 p v
        (Paqbr87C2.totalWeight87C2 A
          (Paqbr87C2.rowClass87C2 A v ε α)) := by
    intro v
    induction v with
    | zero =>
      intro _ ε hε α hα
      have hε0 : ε = 0 := by simpa using hε
      subst hε0
      apply Paqbr88C2.inLocal_total_zero_level88 hp hq.pos hb
        hA.card_pos.ne' hα
      rw [Paqbr88C2.rowClass87C2_zero_zero]
      exact Paqbr87C1.card_rowClassQ87C1 hq hb hmaskQ hα
    | succ v ih =>
      intro hvk ε hε α hα
      have hε0 : ε % p ^ v < p ^ v :=
        Nat.mod_lt _ (pow_pos hp.pos v)
      have hdigit : ε / p ^ v < p := by
        rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos v)]
        calc ε < p ^ (v + 1) := hε
          _ = p * p ^ v := by rw [pow_succ']
      have hdecomp : ε % p ^ v + (ε / p ^ v) * p ^ v = ε := by
        rw [Nat.mul_comm]
        exact Nat.mod_add_div ε (p ^ v)
      have h := inLocal_child_of_parent90 hp hq hpq hb hk hka
        hspec hA hBzero hvk hε0 hα
        (hJ v (ε % p ^ v) α hvk hε0 hα)
        (ih (by omega) (ε % p ^ v) hε0 α hα)
        ⟨ε / p ^ v, hdigit⟩
      rwa [hdecomp] at h
  intro v _ hvk ε hε α hα
  exact key v hvk ε hε α hα


/-- Regression: `hRv90` truly called at `p = 2, q = 3`,
`a = b = 2`, `k = 1`, producing the level-1 total in `R_1`
from the literal residual inputs. -/
theorem regression90
    {A B : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2))}
    (hspec : Paqbr83C3.SpectralPair2 A B) (hA : A.Nonempty)
    (hBzero : ∀ h < 1, Paqbr83C3.fourier2 B
      (((2 ^ h : ℕ) : ZMod (2 ^ 2)), 1) = 0)
    (hmaskQ : Paqbr83C3.fourier2 A
      (0, ((3 ^ (2 - 1) : ℕ) : ZMod (3 ^ 2))) = 0)
    (hJ : ∀ v ε α : ℕ, v + 1 ≤ 1 → ε < 2 ^ v → α < 3 →
      (∀ ξ η : Paqbr88C1.repSet88C1 3 2
            (Paqbr88C1.cycleCol88C1 (v + 1) 0 B),
          Paqbr88C1.freq88C1 ξ = Paqbr88C1.freq88C1 η
            → part90 (by norm_num) ξ = part90 (by norm_num) η)
        → ∃ c : ℕ, c < 3 ^ (2 - 1)
          ∧ 0 < Paqbr87B2.cnt87B2
              (Paqbr88C1.freq88C1 (p := 2) (a := 2) (q := 3)
                (b := 2)
                (D := Paqbr88C1.cycleCol88C1 (v + 1) 0 B))
              (3 ^ (2 - 1)) c
          ∧ ∀ i : Fin 2,
            (Paqbr87B2.cnt87B2
                (Paqbr88C1.freq88C1 (p := 2) (a := 2) (q := 3)
                  (b := 2)
                  (D := Paqbr88C1.cycleCol88C1 (v + 1) 0 B))
                (3 ^ (2 - 1)) c : ℚ)
              * Paqbr87B2.total87B2 (3 ^ (2 - 1))
                  (fun t : ℕ => Paqbr87C2.rowWeight87C2 A
                    (Paqbr87C2.rowClass87C2 A (v + 1)
                      (ε + (i : ℕ) * 2 ^ v) α) t) = 1) :
    Paqbr83C1.InLocal83C1 2 1
      (Paqbr87C2.totalWeight87C2 A
        (Paqbr87C2.rowClass87C2 A 1 0 0)) :=
  by
  have h := hRv90 (p := 2) (q := 3) (a := 2) (b := 2) (k := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by norm_num) hspec hA hBzero hmaskQ hJ
  exact h 1 le_rfl le_rfl 0 (by norm_num) 0 (by norm_num)

#check @proj_entry_mem_adjoin90
#check @offPart_entry_eq90
#check @totals_eq_of_sameFreq90
#check @totals_eq90
#check @inLocal_total_loss90
#check @compress_entry_mul_shift_invariant90
#check @compressRep_mul_eq_zero90
#check @rowClass_child_disjoint90
#check @conjPhase_orth_interior90
#check @pow_mul_mod90
#check @phase_child90
#check @part90
#check @conjPhase_zero90
#check @sum_child_proj90
#check @block_proj_interior90
#check @hRv90
#check @regression90
#check @inLocal_child_of_parent90
#check @weightProj_orth_of_comm90
#check @isProj_reindex90
#check @conjPhase_star_conjPhase90
#check @conjPhase_mul90

#print axioms proj_entry_mem_adjoin90
#print axioms offPart_entry_eq90
#print axioms totals_eq_of_sameFreq90
#print axioms totals_eq90
#print axioms inLocal_total_loss90
#print axioms compress_entry_mul_shift_invariant90
#print axioms compressRep_mul_eq_zero90
#print axioms rowClass_child_disjoint90
#print axioms conjPhase_orth_interior90
#print axioms pow_mul_mod90
#print axioms phase_child90
#print axioms part90
#print axioms conjPhase_zero90
#print axioms sum_child_proj90
#print axioms block_proj_interior90
#print axioms hRv90
#print axioms regression90
#print axioms inLocal_child_of_parent90
#print axioms weightProj_orth_of_comm90
#print axioms isProj_reindex90
#print axioms conjPhase_star_conjPhase90
#print axioms conjPhase_mul90

end Paqbr90B2
