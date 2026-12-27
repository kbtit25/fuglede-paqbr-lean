module

public import Mathlib
public import PaqBRC.PaqbrBatch88B1
public import PaqBRC.PaqbrBatch88B2
public import PaqBRC.PaqbrBatch88B3

@[expose] public section

/-!
# Batch 89, line B3: Song–Wang Theorem 2 Case 1 — matched groups,
channel-total identifications, no-loss channel step

Source: Song–Wang, *Fuglede's conjecture holds on `Z_{p^a q^b}`*,
arXiv:2611.38476v1, §2.3 (Lemma 2.3 channel splitting), §3.1
(Lemma 3.1 Case 1: matched groups inside parts), §3.3 (Theorem 2
Case 1: channel induction).  Consumes Batch88 B1 (least coset /
`F[L] = 0` / equal matched-group multiplicities), B2 (component
classes across channels, iterated channels, component formula),
B3 (disconnected split, repeated-frequency saturation, iterated
loss).  No wrapper/supply `Prop`: every hypothesis is a literal
equation, inequality, membership, or the paper's own matching data
(index presentation `G × Fin q` with frequencies `z_g + jT`, as in
87B2 Lemma 2.3 "for any such matching"; constructing the matching
from the equal multiplicities is line B1's Lemma 2.4 task and is
named as residual, not assumed as a `Prop` package).

New here:
1. Matched-group cardinalities from the equal multiplicities:
   each matched group over `s < T` has `q * cnt s` indices and
   `|I| = q * ∑_{s<T} cnt s`.
2. **Channel projections are orthogonal projections** (Lemma 2.3
   completion): for the matched presentation, if `P(F,w)` is an
   orthogonal projection then every channel block
   `Q_k = P(F', w_k)`, `w_k(t) = q·w(k+qt)`, is an orthogonal
   projection.  Proof: unnormalised DFT matrix `U` with
   `U Uᴴ = q·I`; `B = q⁻¹ Uᴴ P U` is an orthogonal projection,
   block-diagonal over channels with `k`-th block the diagonal
   phase conjugate `ζ^{k(z_{g'}-z_g)} Q_k(g,g')` of `Q_k`
   (entry computation via character orthogonality); block
   restriction (87B3) and phase conjugation (87B3) give `Q_k`.
3. **Channel-total identifications** (Theorem 2 Case 1): the
   saturation bound (2.7) in each channel is now derived, not
   assumed; if a base frequency of multiplicity `c` saturates
   (`c·σ = 1`) then every channel total equals `σ` exactly
   (`σ_k = σ`, `c·σ_k = 1`), component weights identify as
   `w(C) = σ/q^{r+1}` across one channel level, and the
   denominator condition passes with **no loss** (`R_d`, not
   `R_{d+1}`), in contrast to Case 2.
4. Assembly with 88B1 least-coset/`F[L]=0`, 88B3 disconnected
   split inside each channel, repeated-frequency saturated block
   split inside each channel, and 88B3 iterated loss for the
   subsequent `p`-part levels.
-/

namespace Paqbr89B3

open Finset Matrix

attribute [local instance] Classical.propDecidable

/-! ## 1. Matched-group cardinalities from equal multiplicities -/

/-- Residue counts sum to the list length. -/
theorem sum_cnt89 {I : Type*} [Fintype I] [DecidableEq I]
    (z : I → ℤ) {L : ℕ} (hL : 0 < L) :
    ∑ t ∈ range L, Paqbr87B2.cnt87B2 z L t = Fintype.card I := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset I)) (t := range L)
    (f := fun ξ => (z ξ % (L : ℤ)).toNat)
    (by
      intro ξ _
      simp only [Finset.mem_coe, Finset.mem_range]
      have h1 : z ξ % (L : ℤ) < (L : ℤ) :=
        Int.emod_lt_of_pos _ (by exact_mod_cast hL)
      have h2 : 0 ≤ z ξ % (L : ℤ) :=
        Int.emod_nonneg _ (by exact_mod_cast hL.ne')
      omega)
  rw [Finset.card_univ] at h
  simp only [Paqbr87B2.cnt87B2]
  exact h.symm

/-- **Matched groups**: if the multiplicities in each matched
group modulo `L = qT` are all equal (88B1 `lemma22_88` output),
then `|I| = q * ∑_{s<T} cnt s`; in particular `q ∣ |I|`. -/
theorem card_eq_q_mul_sum_cnt89 {I : Type*} [Fintype I]
    [DecidableEq I] (z : I → ℤ) {q T : ℕ} (hq : 0 < q) (hT : 0 < T)
    (hcnt : ∀ s : ℕ, s < T → ∀ j : ℕ, j < q →
      Paqbr87B2.cnt87B2 z (q * T) (s + j * T)
        = Paqbr87B2.cnt87B2 z (q * T) s) :
    Fintype.card I
      = q * ∑ s ∈ range T, Paqbr87B2.cnt87B2 z (q * T) s := by
  rw [← sum_cnt89 z (Nat.mul_pos hq hT)]
  have hsum := Paqbr82B1.sum_range_mul_top T q
    (Paqbr87B2.cnt87B2 z (q * T))
  rw [mul_comm T q] at hsum
  rw [hsum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mem_range] at hs
  rw [Finset.sum_congr rfl (g := fun _ =>
      Paqbr87B2.cnt87B2 z (q * T) s)
    (fun j hj => hcnt s hs j (Finset.mem_range.mp hj))]
  simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Each matched group `{ξ : z_ξ ≡ s (mod T), s < T}` (residues
`s + jT`, `j < q`, modulo `qT`) has exactly `q * cnt s` indices
under the equal-multiplicity hypothesis. -/
theorem card_matched_group89 {I : Type*} [Fintype I]
    [DecidableEq I] (z : I → ℤ) {q T s : ℕ} (hq : 0 < q)
    (hT : 0 < T) (hs : s < T)
    (hcnt : ∀ j : ℕ, j < q →
      Paqbr87B2.cnt87B2 z (q * T) (s + j * T)
        = Paqbr87B2.cnt87B2 z (q * T) s) :
    (Finset.univ.filter
        (fun ξ => (z ξ % ((q * T : ℕ) : ℤ)).toNat % T = s)).card
      = q * Paqbr87B2.cnt87B2 z (q * T) s := by
  classical
  have hL : 0 < q * T := Nat.mul_pos hq hT
  have h := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter
      (fun ξ => (z ξ % ((q * T : ℕ) : ℤ)).toNat % T = s))
    (t := (range q).image (fun j => s + j * T))
    (f := fun ξ => (z ξ % ((q * T : ℕ) : ℤ)).toNat)
    (by
      intro ξ hξ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and] at hξ
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range]
      set ρ := (z ξ % ((q * T : ℕ) : ℤ)).toNat with hρ
      have hρlt : ρ < q * T := by
        have h1 : z ξ % ((q * T : ℕ) : ℤ) < ((q * T : ℕ) : ℤ) :=
          Int.emod_lt_of_pos _ (by exact_mod_cast hL)
        have h2 : 0 ≤ z ξ % ((q * T : ℕ) : ℤ) :=
          Int.emod_nonneg _ (by exact_mod_cast hL.ne')
        omega
      have hj : ρ / T < q :=
        (Nat.div_lt_iff_lt_mul hT).mpr hρlt
      refine ⟨ρ / T, hj, ?_⟩
      have hdecomp := Nat.div_add_mod ρ T
      rw [hξ] at hdecomp
      have hcomm : ρ / T * T = T * (ρ / T) := mul_comm _ _
      omega)
  rw [h, Finset.sum_image (by
    intro a _ b _ hab
    simp only at hab
    have : a * T = b * T := by omega
    exact Nat.eq_of_mul_eq_mul_right hT this)]
  have hterm : ∀ j ∈ range q,
      ((Finset.univ.filter
          (fun ξ => (z ξ % ((q * T : ℕ) : ℤ)).toNat % T = s)).filter
          (fun ξ => (z ξ % ((q * T : ℕ) : ℤ)).toNat
            = s + j * T)).card
        = Paqbr87B2.cnt87B2 z (q * T) s := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hfilter : (Finset.univ.filter
          (fun ξ => (z ξ % ((q * T : ℕ) : ℤ)).toNat % T = s)).filter
          (fun ξ => (z ξ % ((q * T : ℕ) : ℤ)).toNat = s + j * T)
        = Finset.univ.filter
          (fun ξ => (z ξ % ((q * T : ℕ) : ℤ)).toNat
            = s + j * T) := by
      ext ξ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hξ
        exact hξ.2
      · intro hξ
        refine ⟨?_, hξ⟩
        rw [hξ, mul_comm j T, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
    rw [hfilter]
    change Paqbr87B2.cnt87B2 z (q * T) (s + j * T) = _
    exact hcnt j hj
  rw [Finset.sum_congr rfl hterm]
  simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ## 2. The DFT matrix and channel projections (Lemma 2.3) -/

/-- Unnormalised DFT matrix for the matched presentation:
`U_{(g,j),(k,g')} = δ_{g,g'} (ζ^T)^{-kj}`. -/
noncomputable def dftU89 {G : Type*} [DecidableEq G] (ζ : ℂ)
    (q T : ℕ) : Matrix (G × Fin q) (Fin q × G) ℂ :=
  Matrix.of fun a b =>
    if a.1 = b.2 then (ζ ^ T) ^ (-((b.1 : ℤ) * (a.2 : ℤ))) else 0

theorem dftU89_apply {G : Type*} [DecidableEq G] (ζ : ℂ)
    (q T : ℕ) (a : G × Fin q) (b : Fin q × G) :
    dftU89 ζ q T a b
      = if a.1 = b.2 then (ζ ^ T) ^ (-((b.1 : ℤ) * (a.2 : ℤ)))
        else 0 := rfl

/-- `U Uᴴ = q·I` (character orthogonality in the channel
index). -/
theorem dftU89_mul_conjTranspose {G : Type*} [Fintype G]
    [DecidableEq G] {ζ : ℂ} {q T : ℕ} (hq : 0 < q) (hT : 0 < T)
    (hζ : IsPrimitiveRoot ζ (q * T)) (hζ0 : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) :
    dftU89 (G := G) ζ q T * (dftU89 (G := G) ζ q T)ᴴ
      = (q : ℂ) • (1 : Matrix (G × Fin q) (G × Fin q) ℂ) := by
  classical
  have hprim : IsPrimitiveRoot (ζ ^ T) q := by
    have h := hζ.pow_of_dvd (p := T) hT.ne' ⟨q, mul_comm q T⟩
    rwa [show q * T / T = q from by
      rw [mul_comm]; exact Nat.mul_div_cancel_left q hT] at h
  have hstarT : star (ζ ^ T) = (ζ ^ T)⁻¹ := by
    rw [star_pow, hstar, inv_pow]
  ext ⟨g, j⟩ ⟨g', j'⟩
  rw [Matrix.mul_apply]
  have hterm : ∀ b : Fin q × G,
      dftU89 ζ q T (g, j) b * (dftU89 ζ q T)ᴴ b (g', j')
        = if g = g' then
            (ζ ^ T) ^ ((b.1 : ℤ) * ((j' : ℤ) - (j : ℤ)))
              * (if b.2 = g then 1 else 0)
          else 0 := by
    intro ⟨k, h⟩
    rw [Matrix.conjTranspose_apply, dftU89_apply, dftU89_apply]
    by_cases hgg : g = g'
    · subst hgg
      rw [if_pos rfl]
      by_cases hh : h = g
      · subst hh
        rw [if_pos rfl, if_pos rfl, if_pos rfl, mul_one]
        rw [Paqbr87B1.star_zpow_unit hstarT]
        rw [← zpow_add₀ (pow_ne_zero T hζ0)]
        congr 1
        ring
      · rw [if_neg (fun h1 => hh h1.symm),
          if_neg (fun h1 => hh h1.symm), if_neg hh]
        simp
    · rw [if_neg hgg]
      by_cases h1 : g = h
      · subst h1
        rw [if_pos rfl, if_neg (fun h2 => hgg h2.symm)]
        simp
      · rw [if_neg h1]
        simp
  rw [Finset.sum_congr rfl (fun b _ => hterm b)]
  by_cases hgg : g = g'
  · subst hgg
    simp only [eq_self_iff_true, if_true]
    have hsum : (∑ b : Fin q × G,
          (ζ ^ T) ^ ((b.1 : ℤ) * ((j' : ℤ) - (j : ℤ)))
            * (if b.2 = g then (1 : ℂ) else 0))
        = ∑ k : Fin q,
            (ζ ^ T) ^ ((k : ℤ) * ((j' : ℤ) - (j : ℤ))) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_eq_single g]
      · rw [if_pos rfl, mul_one]
      · intro h _ hh
        rw [if_neg hh, mul_zero]
      · intro hcon
        exact absurd (Finset.mem_univ g) hcon
    rw [hsum]
    have horth : (∑ k : Fin q,
          (ζ ^ T) ^ ((k : ℤ) * ((j' : ℤ) - (j : ℤ))))
        = if j' = j then (q : ℂ) else 0 := by
      have h := Paqbr82B1.orth_sum hprim j'.2 j.2
      rw [Fin.sum_univ_eq_sum_range
        (fun k => (ζ ^ T) ^ ((k : ℤ) * ((j' : ℤ) - (j : ℤ)))) q, h]
      by_cases hjj : j' = j
      · rw [if_pos hjj, if_pos (congrArg Fin.val hjj)]
      · rw [if_neg hjj, if_neg (fun h => hjj (Fin.ext h))]
    rw [horth]
    by_cases hjj : j = j'
    · subst hjj
      rw [if_pos rfl]
      simp
    · rw [if_neg (fun h => hjj h.symm)]
      simp [Prod.ext_iff, hjj]
  · simp only [hgg, if_false, Finset.sum_const_zero]
    simp [Prod.ext_iff, hgg]

/-- Channel character orthogonality over `Fin q`. -/
theorem orth_fin89 {ζ : ℂ} {q T : ℕ} (hT : 0 < T)
    (hζ : IsPrimitiveRoot ζ (q * T)) {a b : ℕ} (ha : a < q)
    (hb : b < q) :
    ∑ j : Fin q, (ζ ^ T) ^ ((j : ℤ) * ((a : ℤ) - b))
      = if a = b then (q : ℂ) else 0 := by
  have hprim : IsPrimitiveRoot (ζ ^ T) q := by
    have h := hζ.pow_of_dvd (p := T) hT.ne' ⟨q, mul_comm q T⟩
    rwa [show q * T / T = q from by
      rw [mul_comm]; exact Nat.mul_div_cancel_left q hT] at h
  rw [Fin.sum_univ_eq_sum_range
    (fun j => (ζ ^ T) ^ ((j : ℤ) * ((a : ℤ) - b))) q]
  exact Paqbr82B1.orth_sum hprim ha hb

/-- Entry term factorisation in a channel: for `x = s + qt`,
`ζ^{x(Δz + (j'-j)T)} = ζ^{sΔz} (ζ^q)^{tΔz} (ζ^T)^{s(j'-j)}`. -/
theorem chan_term89 {ζ : ℂ} {q T : ℕ} (hζ : IsPrimitiveRoot ζ (q * T))
    (hζ0 : ζ ≠ 0) (s t : ℕ) (Δz j j' : ℤ) :
    ζ ^ (((s + q * t : ℕ) : ℤ) * (Δz + (j' - j) * (T : ℤ)))
      = ζ ^ ((s : ℤ) * Δz) * (ζ ^ q) ^ ((t : ℤ) * Δz)
        * (ζ ^ T) ^ ((s : ℤ) * (j' - j)) := by
  have hζL : ζ ^ (((q * T : ℕ)) : ℤ) = 1 := by
    rw [zpow_natCast]
    exact hζ.pow_eq_one
  have hexp : ((s + q * t : ℕ) : ℤ) * (Δz + (j' - j) * (T : ℤ))
      = (s : ℤ) * Δz + (q : ℤ) * ((t : ℤ) * Δz)
        + (T : ℤ) * ((s : ℤ) * (j' - j))
        + ((q * T : ℕ) : ℤ) * ((t : ℤ) * (j' - j)) := by
    push_cast
    ring
  have e_q : ζ ^ ((q : ℤ) * ((t : ℤ) * Δz))
      = (ζ ^ q) ^ ((t : ℤ) * Δz) := by
    rw [← zpow_natCast ζ q, ← _root_.zpow_mul]
  have e_T : ζ ^ ((T : ℤ) * ((s : ℤ) * (j' - j)))
      = (ζ ^ T) ^ ((s : ℤ) * (j' - j)) := by
    rw [← zpow_natCast ζ T, ← _root_.zpow_mul]
  have e_L : ζ ^ (((q * T : ℕ) : ℤ) * ((t : ℤ) * (j' - j))) = 1 := by
    rw [_root_.zpow_mul, hζL, _root_.one_zpow]
  rw [hexp, zpow_add₀ hζ0, zpow_add₀ hζ0, zpow_add₀ hζ0,
    e_q, e_T, e_L, mul_one]

/-- The DFT-conjugated matched projection
`B = q⁻¹ Uᴴ P(F,w) U` on `Fin q × G` (paper Lemma 2.3:
`P` unitarily equivalent to `⊕_k Q_k`). -/
noncomputable def chanBlock89 {G : Type*} [Fintype G]
    [DecidableEq G] (ζ : ℂ) (z : G → ℤ) (q T : ℕ) (w : ℕ → ℚ) :
    Matrix (Fin q × G) (Fin q × G) ℂ :=
  (q : ℂ)⁻¹ • ((dftU89 (G := G) ζ q T)ᴴ
    * Paqbr87B2.proj87B2 ζ (Paqbr87B2.matchedFreq87B2 z q T)
        (q * T) w
    * dftU89 (G := G) ζ q T)

/-- Entry of `B` as a double channel sum over the matched
group indices. -/
theorem chanBlock89_entry_aux {G : Type*} [Fintype G]
    [DecidableEq G] {ζ : ℂ} {q T : ℕ} (hζ0 : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : G → ℤ) (w : ℕ → ℚ)
    (k k' : Fin q) (g g' : G) :
    chanBlock89 ζ z q T w (k, g) (k', g')
      = (q : ℂ)⁻¹ * ∑ j : Fin q, ∑ j' : Fin q,
          (ζ ^ T) ^ ((k : ℤ) * (j : ℤ))
            * Paqbr87B2.proj87B2 ζ
                (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w
                (g, j) (g', j')
            * (ζ ^ T) ^ (-((k' : ℤ) * (j' : ℤ))) := by
  classical
  have hstarT : star (ζ ^ T) = (ζ ^ T)⁻¹ := by
    rw [star_pow, hstar, inv_pow]
  rw [chanBlock89, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Fintype.sum_prod_type, Finset.sum_eq_single g']
  · congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j' _
    rw [dftU89_apply, if_pos rfl, Matrix.mul_apply,
      Fintype.sum_prod_type, Finset.sum_eq_single g,
      Finset.sum_mul]
    · apply Finset.sum_congr rfl
      intro j _
      rw [Matrix.conjTranspose_apply, dftU89_apply, if_pos rfl]
      have hconj : star ((ζ ^ T) ^ (-((k : ℤ) * (j : ℤ))))
          = (ζ ^ T) ^ ((k : ℤ) * (j : ℤ)) := by
        rw [Paqbr87B1.star_zpow_unit hstarT]
        congr 1
        ring
      rw [hconj]
    · intro h _ hh
      apply Finset.sum_eq_zero
      intro j _
      rw [Matrix.conjTranspose_apply, dftU89_apply, if_neg hh]
      simp
    · simp
  · intro h' _ hh'
    apply Finset.sum_eq_zero
    intro j' _
    rw [dftU89_apply, if_neg hh']
    simp
  · simp

/-- **Channel block entry formula** (Lemma 2.3): `B` is block
diagonal over channels; the `k`-th block is the diagonal phase
conjugate of `Q_k = P(F', w_k)`. -/
theorem chanBlock89_entry {G : Type*} [Fintype G] [DecidableEq G]
    {ζ : ℂ} {q T : ℕ} (hq : 0 < q) (hT : 0 < T)
    (hζ : IsPrimitiveRoot ζ (q * T)) (hζ0 : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : G → ℤ) (w : ℕ → ℚ)
    (k k' : Fin q) (g g' : G) :
    chanBlock89 ζ z q T w (k, g) (k', g')
      = if k = k' then
          ζ ^ ((k : ℤ) * (z g' - z g))
            * Paqbr87B2.proj87B2 (ζ ^ q) z T
                (Paqbr87B2.channelWeight87B2 q w k.val) g g'
        else 0 := by
  classical
  rw [chanBlock89_entry_aux hζ0 hstar z w k k' g g']
  -- expand the matched projection entry and decompose `x = s + qt`
  have hexpand : ∀ j j' : Fin q,
      (ζ ^ T) ^ ((k : ℤ) * (j : ℤ))
          * Paqbr87B2.proj87B2 ζ
              (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w
              (g, j) (g', j')
          * (ζ ^ T) ^ (-((k' : ℤ) * (j' : ℤ)))
        = ∑ s ∈ range q, ∑ t ∈ range T,
            ((w (s + q * t) : ℂ) * ζ ^ ((s : ℤ) * (z g' - z g))
              * (ζ ^ q) ^ ((t : ℤ) * (z g' - z g)))
            * (ζ ^ T) ^ ((j : ℤ) * ((k : ℤ) - s))
            * (ζ ^ T) ^ ((j' : ℤ) * ((s : ℤ) - k')) := by
    intro j j'
    rw [Paqbr87B2.proj87B2_apply,
      Paqbr82B1.sum_range_mul_top q T, Finset.mul_sum,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t _
    have hdiff : Paqbr87B2.matchedFreq87B2 z q T (g', j')
          - Paqbr87B2.matchedFreq87B2 z q T (g, j)
        = (z g' - z g) + ((j' : ℤ) - (j : ℤ)) * (T : ℤ) := by
      simp only [Paqbr87B2.matchedFreq87B2]
      push_cast
      ring
    have hx : s + t * q = s + q * t := by ring
    rw [hx, hdiff, chan_term89 hζ hζ0 s t (z g' - z g) (j : ℤ)
      (j' : ℤ)]
    have hω : (ζ ^ T) ^ ((k : ℤ) * (j : ℤ))
          * ((ζ ^ T) ^ ((s : ℤ) * ((j' : ℤ) - (j : ℤ)))
            * (ζ ^ T) ^ (-((k' : ℤ) * (j' : ℤ))))
        = (ζ ^ T) ^ ((j : ℤ) * ((k : ℤ) - s))
          * (ζ ^ T) ^ ((j' : ℤ) * ((s : ℤ) - k')) := by
      rw [← zpow_add₀ (pow_ne_zero T hζ0),
        ← zpow_add₀ (pow_ne_zero T hζ0),
        ← zpow_add₀ (pow_ne_zero T hζ0)]
      congr 1
      push_cast
      ring
    calc (ζ ^ T) ^ ((k : ℤ) * (j : ℤ))
          * ((w (s + q * t) : ℂ)
            * (ζ ^ ((s : ℤ) * (z g' - z g))
              * (ζ ^ q) ^ ((t : ℤ) * (z g' - z g))
              * (ζ ^ T) ^ ((s : ℤ) * ((j' : ℤ) - (j : ℤ)))))
          * (ζ ^ T) ^ (-((k' : ℤ) * (j' : ℤ)))
        = ((w (s + q * t) : ℂ) * ζ ^ ((s : ℤ) * (z g' - z g))
            * (ζ ^ q) ^ ((t : ℤ) * (z g' - z g)))
          * ((ζ ^ T) ^ ((k : ℤ) * (j : ℤ))
            * ((ζ ^ T) ^ ((s : ℤ) * ((j' : ℤ) - (j : ℤ)))
              * (ζ ^ T) ^ (-((k' : ℤ) * (j' : ℤ))))) := by ring
      _ = _ := by rw [hω]; ring
  rw [Finset.sum_congr rfl (fun j _ =>
    Finset.sum_congr rfl (fun j' _ => hexpand j j'))]
  -- swap sums to `∑ s ∑ t ∑ j ∑ j'`
  have hswap : (∑ j : Fin q, ∑ j' : Fin q, ∑ s ∈ range q,
        ∑ t ∈ range T,
          ((w (s + q * t) : ℂ) * ζ ^ ((s : ℤ) * (z g' - z g))
            * (ζ ^ q) ^ ((t : ℤ) * (z g' - z g)))
          * (ζ ^ T) ^ ((j : ℤ) * ((k : ℤ) - s))
          * (ζ ^ T) ^ ((j' : ℤ) * ((s : ℤ) - k')))
      = ∑ s ∈ range q, ∑ t ∈ range T, ∑ j : Fin q, ∑ j' : Fin q,
          ((w (s + q * t) : ℂ) * ζ ^ ((s : ℤ) * (z g' - z g))
            * (ζ ^ q) ^ ((t : ℤ) * (z g' - z g)))
          * (ζ ^ T) ^ ((j : ℤ) * ((k : ℤ) - s))
          * (ζ ^ T) ^ ((j' : ℤ) * ((s : ℤ) - k')) := by
    calc (∑ j : Fin q, ∑ j' : Fin q, ∑ s ∈ range q,
          ∑ t ∈ range T,
            ((w (s + q * t) : ℂ) * ζ ^ ((s : ℤ) * (z g' - z g))
              * (ζ ^ q) ^ ((t : ℤ) * (z g' - z g)))
            * (ζ ^ T) ^ ((j : ℤ) * ((k : ℤ) - s))
            * (ζ ^ T) ^ ((j' : ℤ) * ((s : ℤ) - k')))
        = ∑ j : Fin q, ∑ s ∈ range q, ∑ j' : Fin q,
            ∑ t ∈ range T,
              ((w (s + q * t) : ℂ) * ζ ^ ((s : ℤ) * (z g' - z g))
                * (ζ ^ q) ^ ((t : ℤ) * (z g' - z g)))
              * (ζ ^ T) ^ ((j : ℤ) * ((k : ℤ) - s))
              * (ζ ^ T) ^ ((j' : ℤ) * ((s : ℤ) - k')) :=
          Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
      _ = ∑ s ∈ range q, ∑ j : Fin q, ∑ j' : Fin q,
            ∑ t ∈ range T,
              ((w (s + q * t) : ℂ) * ζ ^ ((s : ℤ) * (z g' - z g))
                * (ζ ^ q) ^ ((t : ℤ) * (z g' - z g)))
              * (ζ ^ T) ^ ((j : ℤ) * ((k : ℤ) - s))
              * (ζ ^ T) ^ ((j' : ℤ) * ((s : ℤ) - k')) :=
          Finset.sum_comm
      _ = ∑ s ∈ range q, ∑ j : Fin q, ∑ t ∈ range T,
            ∑ j' : Fin q,
              ((w (s + q * t) : ℂ) * ζ ^ ((s : ℤ) * (z g' - z g))
                * (ζ ^ q) ^ ((t : ℤ) * (z g' - z g)))
              * (ζ ^ T) ^ ((j : ℤ) * ((k : ℤ) - s))
              * (ζ ^ T) ^ ((j' : ℤ) * ((s : ℤ) - k')) :=
          Finset.sum_congr rfl (fun s _ =>
            Finset.sum_congr rfl (fun j _ => Finset.sum_comm))
      _ = ∑ s ∈ range q, ∑ t ∈ range T, ∑ j : Fin q,
            ∑ j' : Fin q,
              ((w (s + q * t) : ℂ) * ζ ^ ((s : ℤ) * (z g' - z g))
                * (ζ ^ q) ^ ((t : ℤ) * (z g' - z g)))
              * (ζ ^ T) ^ ((j : ℤ) * ((k : ℤ) - s))
              * (ζ ^ T) ^ ((j' : ℤ) * ((s : ℤ) - k')) :=
          Finset.sum_congr rfl (fun s _ => Finset.sum_comm)
  rw [hswap]
  -- factor the `j, j'` sums and apply orthogonality
  have hfactor : ∀ s ∈ range q, ∀ t ∈ range T,
      (∑ j : Fin q, ∑ j' : Fin q,
          ((w (s + q * t) : ℂ) * ζ ^ ((s : ℤ) * (z g' - z g))
            * (ζ ^ q) ^ ((t : ℤ) * (z g' - z g)))
          * (ζ ^ T) ^ ((j : ℤ) * ((k : ℤ) - s))
          * (ζ ^ T) ^ ((j' : ℤ) * ((s : ℤ) - k')))
        = ((w (s + q * t) : ℂ) * ζ ^ ((s : ℤ) * (z g' - z g))
            * (ζ ^ q) ^ ((t : ℤ) * (z g' - z g)))
          * (if k.val = s then (q : ℂ) else 0)
          * (if s = k'.val then (q : ℂ) else 0) := by
    intro s hs t _
    rw [Finset.mem_range] at hs
    have h1 : (∑ j : Fin q, ∑ j' : Fin q,
          ((w (s + q * t) : ℂ) * ζ ^ ((s : ℤ) * (z g' - z g))
            * (ζ ^ q) ^ ((t : ℤ) * (z g' - z g)))
          * (ζ ^ T) ^ ((j : ℤ) * ((k : ℤ) - s))
          * (ζ ^ T) ^ ((j' : ℤ) * ((s : ℤ) - k')))
        = (∑ j : Fin q,
            ((w (s + q * t) : ℂ) * ζ ^ ((s : ℤ) * (z g' - z g))
              * (ζ ^ q) ^ ((t : ℤ) * (z g' - z g)))
            * (ζ ^ T) ^ ((j : ℤ) * ((k : ℤ) - s)))
          * ∑ j' : Fin q,
            (ζ ^ T) ^ ((j' : ℤ) * ((s : ℤ) - k')) :=
      (Finset.sum_mul_sum _ _ _ _).symm
    rw [h1, ← Finset.mul_sum,
      orth_fin89 hT hζ k.2 hs, orth_fin89 hT hζ hs k'.2]
  rw [Finset.sum_congr rfl (fun s hs =>
    Finset.sum_congr rfl (fun t ht => hfactor s hs t ht))]
  by_cases hkk : k = k'
  · subst hkk
    rw [if_pos rfl, Finset.sum_eq_single k.val]
    · simp only [eq_self_iff_true, ite_true]
      have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
      have hscale : (q : ℂ)⁻¹ * ∑ t ∈ range T,
            ((w (k.val + q * t) : ℂ)
              * ζ ^ ((k.val : ℤ) * (z g' - z g))
              * (ζ ^ q) ^ ((t : ℤ) * (z g' - z g))) * (q : ℂ)
              * (q : ℂ)
          = ∑ t ∈ range T, (q : ℂ)
              * ((w (k.val + q * t) : ℂ)
                * ζ ^ ((k.val : ℤ) * (z g' - z g))
                * (ζ ^ q) ^ ((t : ℤ) * (z g' - z g))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        field_simp
      rw [hscale, Paqbr87B2.proj87B2_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      simp only [Paqbr87B2.channelWeight87B2]
      push_cast
      ring
    · intro s hs hsk
      apply Finset.sum_eq_zero
      intro t _
      rw [if_neg (fun h => hsk h.symm)]
      simp
    · intro hcon
      exact absurd (Finset.mem_range.mpr k.2) hcon
  · rw [if_neg hkk]
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro s hs
    apply Finset.sum_eq_zero
    intro t _
    by_cases h1 : k.val = s
    · rw [if_pos h1, if_neg (fun h2 => hkk (Fin.ext (h1.trans h2)))]
      simp
    · rw [if_neg h1]
      simp

/-- `B = q⁻¹ Uᴴ P U` is an orthogonal projection when `P` is
(`U Uᴴ = qI`). -/
theorem chanBlock89_isProj {G : Type*} [Fintype G] [DecidableEq G]
    {ζ : ℂ} {q T : ℕ} (hq : 0 < q) (hT : 0 < T)
    (hζ : IsPrimitiveRoot ζ (q * T)) (hζ0 : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : G → ℤ) (w : ℕ → ℚ)
    (hPh : (Paqbr87B2.proj87B2 ζ
        (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w)ᴴ
      = Paqbr87B2.proj87B2 ζ
          (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w)
    (hP : Paqbr87B2.proj87B2 ζ
          (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w
        * Paqbr87B2.proj87B2 ζ
            (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w
      = Paqbr87B2.proj87B2 ζ
          (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w) :
    Paqbr87B3.IsProj87 (chanBlock89 ζ z q T w) := by
  classical
  set P := Paqbr87B2.proj87B2 ζ
    (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w with hPdef
  set U := dftU89 (G := G) ζ q T with hUdef
  have hUU : U * Uᴴ
      = (q : ℂ) • (1 : Matrix (G × Fin q) (G × Fin q) ℂ) :=
    dftU89_mul_conjTranspose hq hT hζ hζ0 hstar
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  constructor
  · simp only [chanBlock89, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [← hPdef, ← hUdef, hPh, Matrix.mul_assoc]
    congr 1
    simp [star_inv₀]
  · have hMM : (Uᴴ * P * U) * (Uᴴ * P * U)
        = (q : ℂ) • (Uᴴ * P * U) := by
      have h1 : (Uᴴ * P * U) * (Uᴴ * P * U)
          = Uᴴ * (P * (U * Uᴴ) * P) * U := by
        simp only [Matrix.mul_assoc]
      rw [h1, hUU]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hP]
    calc chanBlock89 ζ z q T w * chanBlock89 ζ z q T w
        = ((q : ℂ)⁻¹ * (q : ℂ)⁻¹) • ((Uᴴ * P * U) * (Uᴴ * P * U)) := by
          simp only [chanBlock89, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul]
          rw [← hPdef, ← hUdef]
      _ = (q : ℂ)⁻¹ • (Uᴴ * P * U) := by
          rw [hMM, smul_smul]
          congr 1
          field_simp
      _ = chanBlock89 ζ z q T w := rfl

/-- **Channel projections are orthogonal projections**
(Lemma 2.3 completion): `Q_k = P(F', w_k)` for every channel
`k`, derived from `P(F,w)` being an orthogonal projection in
the matched presentation.  No rank hypothesis. -/
theorem channel_isProj89 {G : Type*} [Fintype G] [DecidableEq G]
    {ζ : ℂ} {q T : ℕ} (hq : 0 < q) (hT : 0 < T)
    (hζ : IsPrimitiveRoot ζ (q * T)) (hζ0 : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : G → ℤ) (w : ℕ → ℚ)
    (hPh : (Paqbr87B2.proj87B2 ζ
        (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w)ᴴ
      = Paqbr87B2.proj87B2 ζ
          (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w)
    (hP : Paqbr87B2.proj87B2 ζ
          (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w
        * Paqbr87B2.proj87B2 ζ
            (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w
      = Paqbr87B2.proj87B2 ζ
          (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w)
    (k : Fin q) :
    Paqbr87B3.IsProj87 (Paqbr87B2.proj87B2 (ζ ^ q) z T
      (Paqbr87B2.channelWeight87B2 q w k.val)) := by
  classical
  have hB := chanBlock89_isProj hq hT hζ hζ0 hstar z w hPh hP
  -- the `k`-th diagonal block of `B`, as a matrix on `G`
  set Bk : Matrix G G ℂ :=
    Matrix.of fun g g' => chanBlock89 ζ z q T w (k, g) (k, g')
    with hBkdef
  have hBk_entry : ∀ g g' : G, Bk g g'
      = ζ ^ ((k : ℤ) * (z g' - z g))
        * Paqbr87B2.proj87B2 (ζ ^ q) z T
            (Paqbr87B2.channelWeight87B2 q w k.val) g g' := by
    intro g g'
    rw [hBkdef]
    simp only [Matrix.of_apply]
    rw [chanBlock89_entry hq hT hζ hζ0 hstar z w k k g g',
      if_pos rfl]
  have hBk_proj : Paqbr87B3.IsProj87 Bk := by
    constructor
    · ext g g'
      have h := congrFun (congrFun hB.1 (k, g')) (k, g)
      simp only [Matrix.conjTranspose_apply] at h ⊢
      rw [hBkdef]
      simp only [Matrix.of_apply]
      rw [← h, star_star]
    · ext g g'
      rw [Matrix.mul_apply]
      have hsq := congrFun (congrFun hB.2 (k, g)) (k, g')
      rw [Matrix.mul_apply, Fintype.sum_prod_type] at hsq
      rw [Finset.sum_eq_single k] at hsq
      · rw [hBkdef]
        simp only [Matrix.of_apply]
        rw [← hsq]
      · intro k'' _ hk''
        apply Finset.sum_eq_zero
        intro g'' _
        rw [chanBlock89_entry hq hT hζ hζ0 hstar z w k k'' g g'',
          if_neg (fun h => hk'' h.symm)]
        simp
      · simp
  -- remove the diagonal phase
  have hQ : Paqbr87B2.proj87B2 (ζ ^ q) z T
        (Paqbr87B2.channelWeight87B2 q w k.val)
      = Paqbr87B3.conjPhase87 (fun g => ζ ^ ((k : ℤ) * z g)) Bk := by
    ext g g'
    rw [Paqbr87B3.conjPhase_entry87, hBk_entry g g']
    have hconj : starRingEnd ℂ (ζ ^ ((k : ℤ) * z g'))
        = ζ ^ (-((k : ℤ) * z g')) :=
      Paqbr87B1.star_zpow_unit hstar _
    rw [hconj]
    have hfactor : ζ ^ ((k : ℤ) * z g)
          * (ζ ^ ((k : ℤ) * (z g' - z g))
            * Paqbr87B2.proj87B2 (ζ ^ q) z T
                (Paqbr87B2.channelWeight87B2 q w k.val) g g')
          * ζ ^ (-((k : ℤ) * z g'))
        = (ζ ^ ((k : ℤ) * z g) * ζ ^ ((k : ℤ) * (z g' - z g))
            * ζ ^ (-((k : ℤ) * z g')))
          * Paqbr87B2.proj87B2 (ζ ^ q) z T
              (Paqbr87B2.channelWeight87B2 q w k.val) g g' := by
      ring
    rw [hfactor, ← zpow_add₀ hζ0, ← zpow_add₀ hζ0]
    have hexp : (k : ℤ) * z g + (k : ℤ) * (z g' - z g)
        + -((k : ℤ) * z g') = 0 := by ring
    rw [hexp, zpow_zero, one_mul]
  rw [hQ]
  apply Paqbr87B3.conjPhase_isProj87 _ hBk_proj
  intro g
  rw [starRingEnd_apply, Paqbr87B1.star_zpow_unit hstar,
    ← zpow_add₀ hζ0]
  simp

/-- **Channel-total identification under saturation**
(Theorem 2 Case 1): if a base frequency `a` of multiplicity
`c > 0` saturates the total weight (`c·σ = 1`), then every
channel is saturated with the *same* total: `σ_s = σ` and
`c·σ_s = 1` for all `s < q`.  The per-channel bound (2.7) is
derived from `channel_isProj89`, not assumed. -/
theorem channel_total_eq89 {G : Type*} [Fintype G] [DecidableEq G]
    {ζ : ℂ} {q T : ℕ} (hq : 0 < q) (hT : 0 < T)
    (hζ : IsPrimitiveRoot ζ (q * T)) (hζ0 : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : G → ℤ) (w : ℕ → ℚ)
    (hPh : (Paqbr87B2.proj87B2 ζ
        (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w)ᴴ
      = Paqbr87B2.proj87B2 ζ
          (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w)
    (hP : Paqbr87B2.proj87B2 ζ
          (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w
        * Paqbr87B2.proj87B2 ζ
            (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w
      = Paqbr87B2.proj87B2 ζ
          (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w)
    (a : ℤ) (hc : 0 < (Paqbr87B2.fiber87B2 z a).card)
    (hsat : ((Paqbr87B2.fiber87B2 z a).card : ℚ)
        * Paqbr87B2.total87B2 (q * T) w = 1) :
    ∀ s : ℕ, s < q →
      Paqbr87B2.total87B2 T (Paqbr87B2.channelWeight87B2 q w s)
          = Paqbr87B2.total87B2 (q * T) w
        ∧ ((Paqbr87B2.fiber87B2 z a).card : ℚ)
            * Paqbr87B2.total87B2 T
                (Paqbr87B2.channelWeight87B2 q w s) = 1 := by
  classical
  set c : ℚ := ((Paqbr87B2.fiber87B2 z a).card : ℚ) with hcdef
  have hc0 : c ≠ 0 := by
    rw [hcdef]
    exact_mod_cast hc.ne'
  have hbound : ∀ s ∈ range q,
      c * Paqbr87B2.total87B2 T
          (Paqbr87B2.channelWeight87B2 q w s) ≤ 1 := by
    intro s hs
    rw [Finset.mem_range] at hs
    have hQ := channel_isProj89 hq hT hζ hζ0 hstar z w hPh hP
      ⟨s, hs⟩
    have hle := (Paqbr87B2.saturated_proj87B2 (ζ ^ q) z T
      (Paqbr87B2.channelWeight87B2 q w s) a hQ.1 hQ.2).1
    have hcast : ((c * Paqbr87B2.total87B2 T
          (Paqbr87B2.channelWeight87B2 q w s) : ℚ) : ℝ) ≤ 1 := by
      push_cast
      push_cast at hle
      exact hle
    exact_mod_cast hcast
  have hsum : ∑ s ∈ range q,
        c * Paqbr87B2.total87B2 T
          (Paqbr87B2.channelWeight87B2 q w s) = q := by
    rw [← Finset.mul_sum, Paqbr87B2.channel_total_sum87B2]
    calc c * ((q : ℚ) * Paqbr87B2.total87B2 (q * T) w)
        = (q : ℚ) * (c * Paqbr87B2.total87B2 (q * T) w) := by ring
      _ = q := by rw [hsat, mul_one]
  have hsat_s := Paqbr88B2.saturated_of_channel_sum_rat88
    hbound hsum
  intro s hs
  have h1 := hsat_s s (Finset.mem_range.mpr hs)
  refine ⟨?_, h1⟩
  exact mul_left_cancel₀ hc0 (h1.trans hsat.symm)

/-! ## 3. Component weights and `R_d` across one channel level:
no loss (Case 1 vs Case 2) -/

/-- Component weight identification across a saturated
channel: a channel component of Lemma 2.4 shape `σ_s/q^r`
(`σ_s = σ` by saturation) is an original component of shape
`σ/q^{r+1}` (88B2 `compWeight_channel88`). -/
theorem compWeight_orig_eq_div_pow_succ89 {G : Type*}
    [Fintype G] [DecidableEq G] {ζ : ℂ} {q T : ℕ} (hq : 0 < q)
    (hT : 0 < T) (hζ : IsPrimitiveRoot ζ (q * T)) (hζ0 : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : G → ℤ) (w : ℕ → ℚ)
    (hPh : (Paqbr87B2.proj87B2 ζ
        (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w)ᴴ
      = Paqbr87B2.proj87B2 ζ
          (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w)
    (hP : Paqbr87B2.proj87B2 ζ
          (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w
        * Paqbr87B2.proj87B2 ζ
            (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w
      = Paqbr87B2.proj87B2 ζ
          (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w)
    (a : ℤ) (hc : 0 < (Paqbr87B2.fiber87B2 z a).card)
    (hsat : ((Paqbr87B2.fiber87B2 z a).card : ℚ)
        * Paqbr87B2.total87B2 (q * T) w = 1)
    {s t r : ℕ} (hs : s < q) (ht : t < T)
    (hcomp : Paqbr88B2.compWeight88 (ζ ^ q) z T
        (Paqbr87B2.channelWeight87B2 q w s) t
      = Paqbr87B2.total87B2 T
          (Paqbr87B2.channelWeight87B2 q w s) / (q : ℚ) ^ r) :
    Paqbr88B2.compWeight88 ζ
        (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w (s + q * t)
      = Paqbr87B2.total87B2 (q * T) w / (q : ℚ) ^ (r + 1) := by
  have hσs := (channel_total_eq89 hq hT hζ hζ0 hstar z w hPh hP
    a hc hsat s hs).1
  have hchan := Paqbr88B2.compWeight_channel88 hq hT hζ hζ0 z w
    hs ht
  rw [hcomp, hσs] at hchan
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [eq_div_iff (pow_ne_zero _ hq0)]
  have hfactor : Paqbr88B2.compWeight88 ζ
          (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w (s + q * t)
        * (q : ℚ) ^ (r + 1)
      = ((q : ℚ) * Paqbr88B2.compWeight88 ζ
          (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w
          (s + q * t)) * (q : ℚ) ^ r := by ring
  rw [hfactor, ← hchan]
  exact div_mul_cancel₀ _ (pow_ne_zero r hq0)

/-- `R_d` component condition across a channel, iff form:
the channel factor `q` is a unit in `Z_(p)` (`p ∤ q`), so
there is **no loss** of a `p`-factor in Case 1. -/
theorem inLocal_compWeight_channel_iff89 {G : Type*}
    [Fintype G] [DecidableEq G] {ζ : ℂ} {p d q T : ℕ}
    (hp : p.Prime) (hpq : ¬ p ∣ q) (hq : 0 < q) (hT : 0 < T)
    (hζ : IsPrimitiveRoot ζ (q * T)) (hζ0 : ζ ≠ 0)
    (z : G → ℤ) (w : ℕ → ℚ) {s t : ℕ} (hs : s < q) (ht : t < T) :
    Paqbr83C1.InLocal83C1 p d
        (Paqbr88B2.compWeight88 (ζ ^ q) z T
          (Paqbr87B2.channelWeight87B2 q w s) t)
      ↔ Paqbr83C1.InLocal83C1 p d
          (Paqbr88B2.compWeight88 ζ
            (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w
            (s + q * t)) := by
  rw [Paqbr88B2.compWeight_channel88 hq hT hζ hζ0 z w hs ht]
  constructor
  · intro h
    have hdiv := Paqbr83C1.inLocal_div_nat83C1 hp hpq h
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
    rwa [mul_div_cancel_left₀ _ hq0] at hdiv
  · intro h
    have hmul := Paqbr83C1.inLocal_mul_int83C1 (q := (q : ℤ)) h
    have heq : ((q : ℤ) : ℚ)
          * Paqbr88B2.compWeight88 ζ
              (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w
              (s + q * t)
        = (q : ℚ) * Paqbr88B2.compWeight88 ζ
            (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w
            (s + q * t) := by
      push_cast
      ring
    rwa [heq] at hmul

/-- `R_d` on every channel lifts to `R_d` on the matched
list at the **same** `d` (Theorem 2 Case 1 no-loss step;
every `x < qT` lies in a unique channel `x = s + qt`). -/
theorem rdSupp_of_channels89 {G : Type*} [Fintype G]
    [DecidableEq G] {ζ : ℂ} {p d q T : ℕ} (hp : p.Prime)
    (hpq : ¬ p ∣ q) (hq : 0 < q) (hT : 0 < T)
    (hζ : IsPrimitiveRoot ζ (q * T)) (hζ0 : ζ ≠ 0)
    (z : G → ℤ) (w : ℕ → ℚ)
    (hchan : ∀ s : ℕ, s < q →
      Paqbr88B2.RdSupp88 p d (ζ ^ q) z T
        (Paqbr87B2.channelWeight87B2 q w s)) :
    Paqbr88B2.RdSupp88 p d ζ
      (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w := by
  intro x hx
  set s := x % q with hsdef
  set t := x / q with htdef
  have hs : s < q := Nat.mod_lt x hq
  have ht : t < T := by
    rw [htdef, Nat.div_lt_iff_lt_mul hq]
    calc x < q * T := hx
      _ = T * q := by ring
  have hx_eq : x = s + q * t := by
    rw [hsdef, htdef]
    have h := Nat.div_add_mod x q
    omega
  rw [hx_eq]
  exact (inLocal_compWeight_channel_iff89 hp hpq hq hT hζ hζ0
    z w hs ht).mp (hchan s hs t ht)

/-! ## 4. Inside a channel: disconnected split and saturated
repeated-frequency split (88B3 consumption) -/

/-- Bridge: the channel projection in 87B1 `weightProj` form
(points `Fin T`) is 87B2's `proj87B2` channel block. -/
theorem channel_weightProj_eq_proj89 {G : Type*} [Fintype G]
    {ζ : ℂ} (hζ0 : ζ ≠ 0) (hstar : star ζ = ζ⁻¹) (z : G → ℤ)
    (q T : ℕ) (w : ℕ → ℚ) (s : ℕ) :
    Paqbr87B1.weightProj (ζ ^ q) z (fun t : Fin T => (t : ℤ))
        (fun t : Fin T =>
          Paqbr87B2.channelWeight87B2 q w s t.val)
      = Paqbr87B2.proj87B2 (ζ ^ q) z T
          (Paqbr87B2.channelWeight87B2 q w s) := by
  ext g g'
  have hstarq : star (ζ ^ q) = (ζ ^ q)⁻¹ := by
    rw [star_pow, hstar, inv_pow]
  rw [Paqbr87B1.weightProj_entry (pow_ne_zero q hζ0) hstarq,
    Paqbr87B2.proj87B2_apply]
  exact Fin.sum_univ_eq_sum_range
    (fun t => ((Paqbr87B2.channelWeight87B2 q w s t : ℚ) : ℂ)
      * (ζ ^ q) ^ ((t : ℤ) * (z g' - z g))) T

/-- Channel projection as an 87B1 orthogonal projection. -/
theorem channel_isOrthProj89 {G : Type*} [Fintype G]
    [DecidableEq G] {ζ : ℂ} {q T : ℕ} (hq : 0 < q) (hT : 0 < T)
    (hζ : IsPrimitiveRoot ζ (q * T)) (hζ0 : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : G → ℤ) (w : ℕ → ℚ)
    (hPh : (Paqbr87B2.proj87B2 ζ
        (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w)ᴴ
      = Paqbr87B2.proj87B2 ζ
          (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w)
    (hP : Paqbr87B2.proj87B2 ζ
          (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w
        * Paqbr87B2.proj87B2 ζ
            (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w
      = Paqbr87B2.proj87B2 ζ
          (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w)
    {s : ℕ} (hs : s < q) :
    Paqbr87B1.IsOrthProj (Paqbr87B1.weightProj (ζ ^ q) z
      (fun t : Fin T => (t : ℤ))
      (fun t : Fin T =>
        Paqbr87B2.channelWeight87B2 q w s t.val)) := by
  rw [channel_weightProj_eq_proj89 hζ0 hstar z q T w s]
  exact (Paqbr88B3.isOrthProj_iff_isProj87 _).mpr
    (channel_isProj89 hq hT hζ hζ0 hstar z w hPh hP ⟨s, hs⟩)

/-- **Disconnected split inside a channel** (Lemma 3.1
dichotomy at the channel level, 88B3): the channel row graph
is connected or splits into strictly smaller orthogonal
pieces with `R_d` iff on both pieces. -/
theorem channel_disconnected_split89 {G : Type*} [Fintype G]
    [DecidableEq G] {ζ : ℂ} {p d q T : ℕ} (hp : p.Prime)
    (hq : 0 < q) (hT : 0 < T)
    (hζ : IsPrimitiveRoot ζ (q * T)) (hζ0 : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : G → ℤ) (w : ℕ → ℚ)
    (hw : ∀ x : ℕ, x < q * T → 0 ≤ w x)
    (hPh : (Paqbr87B2.proj87B2 ζ
        (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w)ᴴ
      = Paqbr87B2.proj87B2 ζ
          (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w)
    (hP : Paqbr87B2.proj87B2 ζ
          (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w
        * Paqbr87B2.proj87B2 ζ
            (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w
      = Paqbr87B2.proj87B2 ζ
          (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w)
    {s : ℕ} (hs : s < q) :
    (∀ x y : Fin T,
        Paqbr87B2.channelWeight87B2 q w s x.val ≠ 0
        → Paqbr87B2.channelWeight87B2 q w s y.val ≠ 0
        → Paqbr83C1.RowComp83C1 z (fun t : Fin T => (t : ℤ))
            (ζ ^ q) y x)
      ∨ ∃ u : Finset (Fin T),
          Paqbr88B3.CompClosed88 z (fun t : Fin T => (t : ℤ))
            (ζ ^ q) u
          ∧ (∃ x ∈ u,
              Paqbr87B2.channelWeight87B2 q w s x.val ≠ 0)
          ∧ (∃ y ∉ u,
              Paqbr87B2.channelWeight87B2 q w s y.val ≠ 0)
          ∧ Paqbr87B1.IsOrthProj (Paqbr87B1.weightProj (ζ ^ q) z
              (fun t : Fin T => (t : ℤ))
              (Paqbr88B3.restrictW u
                (fun t : Fin T =>
                  Paqbr87B2.channelWeight87B2 q w s t.val)))
          ∧ Paqbr87B1.IsOrthProj (Paqbr87B1.weightProj (ζ ^ q) z
              (fun t : Fin T => (t : ℤ))
              (Paqbr88B3.restrictW uᶜ
                (fun t : Fin T =>
                  Paqbr87B2.channelWeight87B2 q w s t.val)))
          ∧ (Paqbr88B3.suppW (Paqbr88B3.restrictW u
                (fun t : Fin T =>
                  Paqbr87B2.channelWeight87B2 q w s t.val))).card
              < (Paqbr88B3.suppW
                  (fun t : Fin T =>
                    Paqbr87B2.channelWeight87B2 q w s t.val)).card
          ∧ (Paqbr88B3.suppW (Paqbr88B3.restrictW uᶜ
                (fun t : Fin T =>
                  Paqbr87B2.channelWeight87B2 q w s t.val))).card
              < (Paqbr88B3.suppW
                  (fun t : Fin T =>
                    Paqbr87B2.channelWeight87B2 q w s t.val)).card := by
  have hstarq : star (ζ ^ q) = (ζ ^ q)⁻¹ := by
    rw [star_pow, hstar, inv_pow]
  have hw' : ∀ t : Fin T,
      0 ≤ Paqbr87B2.channelWeight87B2 q w s t.val := by
    intro t
    simp only [Paqbr87B2.channelWeight87B2]
    apply mul_nonneg (by exact_mod_cast hq.le)
    apply hw
    calc s + q * t.val < q + q * (T - 1) := by
          have ht : t.val ≤ T - 1 := by omega
          nlinarith [hs, ht, hq]
      _ ≤ q * T := by
          cases T with
          | zero => omega
          | succ T' =>
              simp only [Nat.add_sub_cancel]
              nlinarith [hs]
  have h := Paqbr88B3.connected_or_disconnected_split
    (p := p) (d := d) hp (pow_ne_zero q hζ0) hstarq z
    (fun t : Fin T => (t : ℤ)) hw'
    (channel_isOrthProj89 hq hT hζ hζ0 hstar z w hPh hP hs)
  rcases h with hconn | ⟨u, hu, hx, hy, h1, h2, -, -, -, hcard1,
    hcard2⟩
  · exact Or.inl hconn
  · exact Or.inr ⟨u, hu, hx, hy, h1, h2, hcard1, hcard2⟩

/-- **Saturated repeated-frequency split inside a channel**
(88B3): under saturation `c·σ = 1` every channel has total
`σ` and the fiber sublists `F_{I_a}`, `F_{I_aᶜ}` both carry
orthogonal projections with the channel weights. -/
theorem channel_saturated_split89 {G : Type*} [Fintype G]
    [DecidableEq G] {ζ : ℂ} {q T : ℕ} (hq : 0 < q) (hT : 0 < T)
    (hζ : IsPrimitiveRoot ζ (q * T)) (hζ0 : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : G → ℤ) (w : ℕ → ℚ)
    (hPh : (Paqbr87B2.proj87B2 ζ
        (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w)ᴴ
      = Paqbr87B2.proj87B2 ζ
          (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w)
    (hP : Paqbr87B2.proj87B2 ζ
          (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w
        * Paqbr87B2.proj87B2 ζ
            (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w
      = Paqbr87B2.proj87B2 ζ
          (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w)
    (a : ℤ) (hc : 0 < (Paqbr87B2.fiber87B2 z a).card)
    (hsat : ((Paqbr87B2.fiber87B2 z a).card : ℚ)
        * Paqbr87B2.total87B2 (q * T) w = 1)
    {s : ℕ} (hs : s < q) :
    Paqbr87B1.totalWeight
        (fun t : Fin T =>
          Paqbr87B2.channelWeight87B2 q w s t.val)
        = Paqbr87B2.total87B2 (q * T) w
      ∧ Paqbr87B1.IsOrthProj (Paqbr87B1.weightProj (ζ ^ q)
          (fun ξ : {ξ // decide (z ξ = a) = true} => z ξ.1)
          (fun t : Fin T => (t : ℤ))
          (fun t : Fin T =>
            Paqbr87B2.channelWeight87B2 q w s t.val))
      ∧ Paqbr87B1.IsOrthProj (Paqbr87B1.weightProj (ζ ^ q)
          (fun ξ : {ξ // decide (z ξ = a) = false} => z ξ.1)
          (fun t : Fin T => (t : ℤ))
          (fun t : Fin T =>
            Paqbr87B2.channelWeight87B2 q w s t.val)) := by
  have hstarq : star (ζ ^ q) = (ζ ^ q)⁻¹ := by
    rw [star_pow, hstar, inv_pow]
  have hσs := channel_total_eq89 hq hT hζ hζ0 hstar z w hPh hP
    a hc hsat s hs
  have htotal : Paqbr87B1.totalWeight
        (fun t : Fin T =>
          Paqbr87B2.channelWeight87B2 q w s t.val)
      = Paqbr87B2.total87B2 T
          (Paqbr87B2.channelWeight87B2 q w s) := by
    rw [Paqbr87B1.totalWeight, Paqbr87B2.total87B2]
    exact Fin.sum_univ_eq_sum_range
      (fun t => Paqbr87B2.channelWeight87B2 q w s t) T
  have hsat' : (Paqbr87B1.freqMult z a : ℚ)
        * Paqbr87B1.totalWeight
            (fun t : Fin T =>
              Paqbr87B2.channelWeight87B2 q w s t.val) = 1 := by
    rw [htotal]
    exact hσs.2
  have hsplit := Paqbr88B3.saturated_sublist_isOrthProj
    (pow_ne_zero q hζ0) hstarq z (fun t : Fin T => (t : ℤ))
    (channel_isOrthProj89 hq hT hζ hζ0 hstar z w hPh hP hs)
    hsat'
  exact ⟨by rw [htotal, hσs.1], hsplit.1, hsplit.2⟩

/-! ## 5. Least-coset Case 1 assembly (88B1 consumption) -/

/-- **Theorem 2 Case 1 entry point**: disconnected support
graph in `Z_{q^b}` gives, via 88B1 Lemma 2.2, the least
coset level `L = q^{b-r} = qT`, `F[L] = 0`, equal matched
multiplicities, matched-group cardinalities `q·cnt s` and
`|I| = q·∑_{s<T} cnt s`, ambient reduction preserving `σ`
and orthogonality, channel totals `∑_s σ_s = qσ`, `R_d`
channel transfer, and a common denominator.  The remaining
step to the channel theorems above is exactly the matched
presentation `I ≃ G × Fin q` realising these multiplicities
(line B1, Lemma 2.4), named in the residual. -/
theorem case1_least_coset89 {I : Type*} [Fintype I]
    [DecidableEq I] {q b x₀ p d : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hpq : ¬ p ∣ q) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (q ^ b))
    (hζ0 : ζ ≠ 0) (hstar : star ζ = ζ⁻¹) (z : I → ℤ)
    (w : ℕ → ℚ) (hw : ∀ x : ℕ, x < q ^ b → 0 ≤ w x)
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
      ∧ (∀ s : ℕ, s < q ^ (b - r - 1) → ∀ j : ℕ, j < q →
          Paqbr87B2.cnt87B2 z (q ^ (b - r))
              (s + j * q ^ (b - r - 1))
            = Paqbr87B2.cnt87B2 z (q ^ (b - r)) s)
      ∧ Fintype.card I
          = q * ∑ s ∈ range (q ^ (b - r - 1)),
              Paqbr87B2.cnt87B2 z (q ^ (b - r)) s
      ∧ (∀ s : ℕ, s < q ^ (b - r - 1) →
          (Finset.univ.filter
              (fun ξ => (z ξ % ((q ^ (b - r) : ℕ) : ℤ)).toNat
                % q ^ (b - r - 1) = s)).card
            = q * Paqbr87B2.cnt87B2 z (q ^ (b - r)) s)
      ∧ Paqbr87B2.total87B2 (q ^ (b - r))
            (Paqbr87B2.restrictWeight87B2 (x₀ % q ^ r) (q ^ r) w)
          = Paqbr87B2.total87B2 (q ^ b) w
      ∧ (∑ s ∈ range q, Paqbr87B2.total87B2 (q ^ (b - r - 1))
            (Paqbr87B2.channelWeight87B2 q
              (Paqbr87B2.restrictWeight87B2 (x₀ % q ^ r)
                (q ^ r) w) s))
          = q * Paqbr87B2.total87B2 (q ^ (b - r))
              (Paqbr87B2.restrictWeight87B2 (x₀ % q ^ r)
                (q ^ r) w) := by
  obtain ⟨r, hr, hcoset, hmax, hmask, hcnt, hL, htotal, -, -,
    hchannel, -, -⟩ := Paqbr88B1.lemma22_assembly88 (d := d) hq hp hpq
    hζ hζ0 hstar z w hw hx₀ hwx₀ hPh hP hdis
  have hT : 0 < q ^ (b - r - 1) := pow_pos hq.pos _
  have hcnt' : ∀ s : ℕ, s < q ^ (b - r - 1) → ∀ j : ℕ, j < q →
      Paqbr87B2.cnt87B2 z (q * q ^ (b - r - 1))
          (s + j * q ^ (b - r - 1))
        = Paqbr87B2.cnt87B2 z (q * q ^ (b - r - 1)) s := by
    intro s hs j hj
    rw [← hL]
    exact hcnt s hs j hj
  have hcard := card_eq_q_mul_sum_cnt89 z hq.pos hT hcnt'
  rw [← hL] at hcard
  refine ⟨r, hr, hcoset, hmax, hmask, hcnt, hcard, ?_, htotal,
    hchannel⟩
  intro s hs
  have hgroup := card_matched_group89 z hq.pos hT hs
    (fun j hj => hcnt' s hs j hj)
  rwa [← hL] at hgroup

/-! ## 6. Case 1 assembly and iterated loss -/

/-- **Theorem 2 Case 1 assembly** (matched presentation,
saturated): every channel projection is an orthogonal
projection, every channel total is identified with `σ`,
channel totals sum to `qσ`, and `R_d` on all channels lifts
to `R_d` on the matched list with no loss. -/
theorem case1_assembly89 {G : Type*} [Fintype G] [DecidableEq G]
    {ζ : ℂ} {p d q T : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ q)
    (hq : 0 < q) (hT : 0 < T)
    (hζ : IsPrimitiveRoot ζ (q * T)) (hζ0 : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : G → ℤ) (w : ℕ → ℚ)
    (hPh : (Paqbr87B2.proj87B2 ζ
        (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w)ᴴ
      = Paqbr87B2.proj87B2 ζ
          (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w)
    (hP : Paqbr87B2.proj87B2 ζ
          (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w
        * Paqbr87B2.proj87B2 ζ
            (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w
      = Paqbr87B2.proj87B2 ζ
          (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w)
    (a : ℤ) (hc : 0 < (Paqbr87B2.fiber87B2 z a).card)
    (hsat : ((Paqbr87B2.fiber87B2 z a).card : ℚ)
        * Paqbr87B2.total87B2 (q * T) w = 1)
    (hchan : ∀ s : ℕ, s < q →
      Paqbr88B2.RdSupp88 p d (ζ ^ q) z T
        (Paqbr87B2.channelWeight87B2 q w s)) :
    (∀ s : ℕ, s < q →
      Paqbr87B3.IsProj87 (Paqbr87B2.proj87B2 (ζ ^ q) z T
          (Paqbr87B2.channelWeight87B2 q w s))
        ∧ Paqbr87B2.total87B2 T
            (Paqbr87B2.channelWeight87B2 q w s)
          = Paqbr87B2.total87B2 (q * T) w
        ∧ ((Paqbr87B2.fiber87B2 z a).card : ℚ)
            * Paqbr87B2.total87B2 T
                (Paqbr87B2.channelWeight87B2 q w s) = 1)
      ∧ (∑ s ∈ range q, Paqbr87B2.total87B2 T
            (Paqbr87B2.channelWeight87B2 q w s))
          = q * Paqbr87B2.total87B2 (q * T) w
      ∧ Paqbr88B2.RdSupp88 p d ζ
          (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w := by
  refine ⟨fun s hs => ⟨channel_isProj89 hq hT hζ hζ0 hstar z w
      hPh hP ⟨s, hs⟩,
    (channel_total_eq89 hq hT hζ hζ0 hstar z w hPh hP a hc hsat
      s hs).1,
    (channel_total_eq89 hq hT hζ hζ0 hstar z w hPh hP a hc hsat
      s hs).2⟩,
    Paqbr87B2.channel_total_sum87B2 q T w,
    rdSupp_of_channels89 hp hpq hq hT hζ hζ0 z w hchan⟩

/-- Case 1 (no loss) followed by Case 2 levels (88B3
iterated loss): channel totals inherit `σ ∈ p^{-d}Z_(p)`
exactly; subsequent `p`-part levels with equal totals `τ`
and conservation lose at most one `p`-factor per level,
giving `R_{d+T}` from Lemma 2.4-shaped components.  The
`τ`/`σseq` equations are the literal Case 2 totals
equations of §3.3, not derived here. -/
theorem case1_then_iterated_loss89 {G : Type*} [Fintype G]
    [DecidableEq G] {ζ : ℂ} {p d q T : ℕ} (hp : p.Prime)
    (hpq : ¬ p ∣ q) (hq : 0 < q) (hT : 0 < T)
    (hζ : IsPrimitiveRoot ζ (q * T)) (hζ0 : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : G → ℤ) (w : ℕ → ℚ)
    (hPh : (Paqbr87B2.proj87B2 ζ
        (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w)ᴴ
      = Paqbr87B2.proj87B2 ζ
          (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w)
    (hP : Paqbr87B2.proj87B2 ζ
          (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w
        * Paqbr87B2.proj87B2 ζ
            (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w
      = Paqbr87B2.proj87B2 ζ
          (Paqbr87B2.matchedFreq87B2 z q T) (q * T) w)
    (a : ℤ) (hc : 0 < (Paqbr87B2.fiber87B2 z a).card)
    (hsat : ((Paqbr87B2.fiber87B2 z a).card : ℚ)
        * Paqbr87B2.total87B2 (q * T) w = 1)
    (hσ : Paqbr83C1.InLocal83C1 p d
      (Paqbr87B2.total87B2 (q * T) w))
    (σseq : ℕ → ℚ) (τ : ℕ → Fin p → ℚ)
    (hσ0 : σseq 0 = Paqbr87B2.total87B2 (q * T) w)
    (heq : ∀ t i, τ t i = σseq (t + 1))
    (hcons : ∀ t, (∑ i, τ t i) = σseq t) (Tlev : ℕ)
    (hcomp : ∀ x : Fin (q * T), ∃ r : ℕ,
      (∑ y ∈ Paqbr83C1.rowClass83C1
          (Paqbr87B2.matchedFreq87B2 z q T)
          (fun x : Fin (q * T) => (x : ℤ)) ζ x,
        w y.val) = σseq Tlev / (q : ℚ) ^ r) :
    (∀ s : ℕ, s < q → Paqbr83C1.InLocal83C1 p d
        (Paqbr87B2.total87B2 T
          (Paqbr87B2.channelWeight87B2 q w s)))
      ∧ Paqbr83C1.InLocal83C1 p (d + Tlev) (σseq Tlev)
      ∧ Paqbr87B3.Rd87 p (d + Tlev)
          (Paqbr87B2.matchedFreq87B2 z q T)
          (fun x : Fin (q * T) => (x : ℤ)) ζ
          (fun x : Fin (q * T) => w x.val) := by
  have h0 : Paqbr83C1.InLocal83C1 p d (σseq 0) := by
    rw [hσ0]
    exact hσ
  refine ⟨fun s hs => ?_,
    Paqbr88B3.inLocal_iterated_loss hp.ne_zero σseq τ h0 heq
      hcons Tlev,
    Paqbr88B3.Rd87_iterated_loss hp hpq
      (Paqbr87B2.matchedFreq87B2 z q T)
      (fun x : Fin (q * T) => (x : ℤ)) ζ
      (fun x : Fin (q * T) => w x.val) σseq τ h0 heq hcons
      Tlev hcomp⟩
  rw [(channel_total_eq89 hq hT hζ hζ0 hstar z w hPh hP a hc
    hsat s hs).1]
  exact hσ

/-! ## Regression (true calls) -/

/-- Regression: `q = 2`, `T = 1`, `G = Fin 1`, base frequency
`0`, `ζ = -1`, constant weights `1/2` on `Z_2`.  Matched
frequencies are `0, 1`, `P = I`, `σ = 1`, `c = 1` saturated;
channel totals must both identify with `σ = 1` and channel
projections must be orthogonal projections. -/
theorem regression89B3_channel :
    Paqbr87B2.total87B2 1
        (Paqbr87B2.channelWeight87B2 2 (fun _ => (1 : ℚ) / 2) 0)
        = 1
      ∧ Paqbr87B2.total87B2 1
          (Paqbr87B2.channelWeight87B2 2 (fun _ => (1 : ℚ) / 2) 1)
          = Paqbr87B2.total87B2 2 (fun _ => (1 : ℚ) / 2)
      ∧ Paqbr87B3.IsProj87 (Paqbr87B2.proj87B2 ((-1 : ℂ) ^ 2)
          (fun _ : Fin 1 => (0 : ℤ)) 1
          (Paqbr87B2.channelWeight87B2 2 (fun _ => (1 : ℚ) / 2)
            0)) := by
  have hζ : IsPrimitiveRoot (-1 : ℂ) (2 * 1) := by
    show IsPrimitiveRoot (-1 : ℂ) 2
    refine ⟨by norm_num, ?_⟩
    intro l hl
    rcases Nat.even_or_odd l with hev | hodd
    · exact hev.two_dvd
    · rw [hodd.neg_one_pow] at hl
      norm_num at hl
  have hstar : star (-1 : ℂ) = (-1 : ℂ)⁻¹ := by simp
  have hPh : (Paqbr87B2.proj87B2 (-1 : ℂ)
        (Paqbr87B2.matchedFreq87B2 (fun _ : Fin 1 => (0 : ℤ))
          2 1) (2 * 1) (fun _ => (1 : ℚ) / 2))ᴴ
      = Paqbr87B2.proj87B2 (-1 : ℂ)
          (Paqbr87B2.matchedFreq87B2 (fun _ : Fin 1 => (0 : ℤ))
            2 1) (2 * 1) (fun _ => (1 : ℚ) / 2) := by
    ext ⟨g, j⟩ ⟨g', j'⟩
    fin_cases g <;> fin_cases g' <;> fin_cases j <;> fin_cases j' <;>
      norm_num [Matrix.conjTranspose_apply,
        Paqbr87B2.proj87B2_apply, Paqbr87B2.matchedFreq87B2,
        Finset.sum_range_succ]
  have hP : Paqbr87B2.proj87B2 (-1 : ℂ)
          (Paqbr87B2.matchedFreq87B2 (fun _ : Fin 1 => (0 : ℤ))
            2 1) (2 * 1) (fun _ => (1 : ℚ) / 2)
        * Paqbr87B2.proj87B2 (-1 : ℂ)
            (Paqbr87B2.matchedFreq87B2 (fun _ : Fin 1 => (0 : ℤ))
              2 1) (2 * 1) (fun _ => (1 : ℚ) / 2)
      = Paqbr87B2.proj87B2 (-1 : ℂ)
          (Paqbr87B2.matchedFreq87B2 (fun _ : Fin 1 => (0 : ℤ))
            2 1) (2 * 1) (fun _ => (1 : ℚ) / 2) := by
    ext ⟨g, j⟩ ⟨g', j'⟩
    fin_cases g <;> fin_cases g' <;> fin_cases j <;> fin_cases j' <;>
      norm_num [Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Paqbr87B2.proj87B2_apply,
        Paqbr87B2.matchedFreq87B2, Finset.sum_range_succ]
  have hc : 0 < (Paqbr87B2.fiber87B2
      (fun _ : Fin 1 => (0 : ℤ)) 0).card := by
    norm_num [Paqbr87B2.fiber87B2]
  have hsat : ((Paqbr87B2.fiber87B2
        (fun _ : Fin 1 => (0 : ℤ)) 0).card : ℚ)
        * Paqbr87B2.total87B2 (2 * 1) (fun _ => (1 : ℚ) / 2)
      = 1 := by
    norm_num [Paqbr87B2.fiber87B2, Paqbr87B2.total87B2,
      Finset.sum_range_succ]
  have htot := channel_total_eq89 (q := 2) (T := 1)
    (by norm_num) (by norm_num) hζ (by norm_num) hstar
    (fun _ : Fin 1 => (0 : ℤ)) (fun _ => (1 : ℚ) / 2) hPh hP
    0 hc hsat
  refine ⟨?_, (htot 1 (by norm_num)).1, ?_⟩
  · rw [(htot 0 (by norm_num)).1]
    norm_num [Paqbr87B2.total87B2, Finset.sum_range_succ]
  · exact channel_isProj89 (by norm_num) (by norm_num) hζ
      (by norm_num) hstar (fun _ : Fin 1 => (0 : ℤ))
      (fun _ => (1 : ℚ) / 2) hPh hP ⟨0, by norm_num⟩

/-- Regression: matched-group cardinality for frequencies
`![0,1]` modulo `2 = 2·1` (equal multiplicities `1, 1`). -/
theorem regression89B3_matched_card :
    Fintype.card (Fin 2)
      = 2 * ∑ s ∈ range 1, Paqbr87B2.cnt87B2 ![0, 1] (2 * 1) s := by
  apply card_eq_q_mul_sum_cnt89 ![0, 1] (by norm_num)
    (by norm_num)
  intro s hs j hj
  interval_cases s <;> interval_cases j <;> decide

/-! ## Residual (exact, with source; not assumed anywhere above)

Proved here: matched-group cardinalities from the equal
multiplicities; channel projections `Q_k = P(F', w_k)` are
orthogonal projections in the matched presentation (DFT
conjugation, Lemma 2.3 completion); per-channel saturation
bound (2.7) derived from that; channel-total identification
`σ_s = σ`, `c·σ_s = 1` under saturation; component shape
`σ/q^{r+1}` across a saturated channel; `R_d` across channels
with no loss and lift from all channels; disconnected split
and saturated repeated-frequency split inside each channel
(88B3); least-coset/`F[L] = 0` Case 1 entry assembly (88B1);
Case 1 assembly and Case-1-then-iterated-loss wiring (88B3).
No wrapper/supply `Prop`, no full-row-rank hypothesis.

Not proved here; precise remaining inputs:
1. Matched presentation existence: constructing
   `I ≃ G × Fin q` with frequencies `z_g + jT` from the equal
   multiplicities of `case1_least_coset89`, transporting
   `P(F,w)` to the matched presentation.  This is line B1's
   Lemma 2.4 matched-presentation task; the channel theorems
   above take the presentation as the paper's matching data.
2. Lemma 2.4 full component formula (every component
   `w(C) = q^{-r_C}σ`, producing the level `r_C` by induction
   on the `q`-exponent) and Lemma 2.5 coefficient comparison:
   lines B1/B2.  Here the component shape is proved across
   one saturated channel level from a channel component of
   that shape.
3. Case 2 totals equations (`τ` equal totals + conservation
   in `case1_then_iterated_loss89`) are literal §3.3 inputs;
   deriving them from the `p`-part block data is the
   Lemma 3.2 / saturated-finish line, not Case 1.
4. Hence `hTwoPrimary'` / the literal PAQBR top are not
   claimed here.
-/

#print axioms card_eq_q_mul_sum_cnt89
#print axioms card_matched_group89
#print axioms dftU89_mul_conjTranspose
#print axioms chanBlock89_entry
#print axioms chanBlock89_isProj
#print axioms channel_isProj89
#print axioms channel_total_eq89
#print axioms compWeight_orig_eq_div_pow_succ89
#print axioms inLocal_compWeight_channel_iff89
#print axioms rdSupp_of_channels89
#print axioms channel_disconnected_split89
#print axioms channel_saturated_split89
#print axioms case1_least_coset89
#print axioms case1_assembly89
#print axioms case1_then_iterated_loss89
#print axioms regression89B3_channel
#print axioms regression89B3_matched_card

end Paqbr89B3
