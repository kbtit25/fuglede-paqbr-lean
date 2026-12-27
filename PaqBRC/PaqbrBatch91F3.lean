module

public import Mathlib
public import PaqBRC.PaqbrBatch91A1
public import PaqBRC.PaqbrBatch91A2
public import PaqBRC.PaqbrBatch91B1
public import PaqBRC.PaqbrBatch91B3
public import PaqBRC.PaqbrBatch91C2

@[expose] public section

/-!
# Batch91 F3: Theorem 2 mask-nonzero branch, B6 construction
# and the refined mask dichotomy (steps B4–B7 integration)

Source: Song–Wang, arXiv:2611.38476v1, §3.3 Theorem 2,
steps 4–7 of the batch91 paper supplement, in the B3
family frame (no translation of the union coset has been
performed: `ζ` primitive `q^e`-th root, parts
`part : I → Fin p`, frequencies `z`, weights `w i`,
`hP`/`horth`/`hH` as in 90B2 at size `q^e`).

## (1) Where `hmaskNZ` and `hfull` come from

C2 `mask_dichotomy91` concludes "equal lift counts ∨ full
frequency in every part".  The second alternative alone
does **not** give B3's `hmaskNZ : mask88 ζ z 1 ≠ 0`:
equal multiplicities in every part satisfy the full
frequency alternative with vanishing mask.  The correct
integration split is by the multiplicity-difference
constant `c` of step 2: `c = 0` is the mask-zero branch,
`c ≠ 0` gives **both** B3 inputs at once.
`mask_dichotomy_refined91` proves exactly that refinement
(equal counts ∨ (`hfull` ∧ `mask88 ζ z 1 ≠ 0`)), and
`maskNZ_full_of_count_ne91` is the joint supply form:
a single part whose lift counts differ (`c ≠ 0`) forces
`hfull ∧ hmaskNZ`.  The mask-nonvanishing is by
contraposition: `mask88 ζ z 1 = 0` forces equal *total*
lift counts (89B2 `weighted_mask_class_eq89` at `a ≡ 1`),
and step 2's lift-independent part differences
(B1 `multDiff_const91`) then force equal counts in every
part, contradicting `c ≠ 0`.

## (2) The B6 construction (`lemma25_input91`, `h25_of_sat91`)

Given B3's least-coset data for a disconnected child `i0`
(`1 ≤ r < e`, support in the coset `x0 mod q^r`, not modulo
`q^{r+1}`, `mask88 ζ z (q^r) = 0`), `hfull`, and a
*relative unit* `y ∈ supp w j` with `q ∤ y - x0`
(supplement step 6, "choose `y` with `q ∤ y`" after the
step-2 translation; in this untranslated frame it is a
literal hypothesis, supplied at integration from the
minimal union coset — it is not derivable from B3's frame
alone), we construct the Lemma 2.5 input for the reduced
projection on `Z_L`, `L = q^{e-r}`:

* mixed/unmixed classes mod `L` (B3 `MixedResidue91`),
  `J` = mixed indices, `E` = complement;
* columns of every `P_i` (with `σ_i = σ_{i0}`) at two
  indices of one mixed class are proportional by the
  coset phase `ζ^{a(z_ξ - z_η)}`, `a = x0 % q^r`
  (`column_prop_mixed91`: cross-part pair by the
  projection norm argument from the off-part entry
  `ζ^{a(z_η-z_ξ)}σ` and diagonal `σ`, same-part pair by
  an outside-part bridge inside the class; for `i = i0`
  this is B3 `column_prop91`).  Hence all `P_i` agree on
  columns indexed by `J`, and the full frequency is
  constant on each mixed class (`q^e ∣ z_ξ - z_η`, from
  the fixed row `u_y` of `P_j` and `q ∤ y - a`);
* the `E`-mask vanishes at every unit difference
  (`emask_eq_zero91`): unmixed classes have equal total
  counts across the `q` lifts (step-2 differences plus a
  part absent from the class), mixed classes contribute
  nothing to `E`;
* `ũ = u_y` on `J`, `0` on `E` is fixed by `P_{i0}`
  (compression fact A1 `fixed_of_compression91`, using
  `u_y|_E P_{i0}[E,J] = 0` from the `E`-mask at the unit
  differences `y - x`, `x ∈ supp w_{i0}`, and column
  agreement on `J`);
* the reduced row `v_ξ = ũ_ξ ζ^{-a z_ξ}` is fixed by the
  reduced projection `proj87B2 (ζ^{q^r}) z L
  (restrictWeight87B2 a (q^r) (w i0))` and has the A2
  Lemma 2.5 shape `v_ξ = ζ^{(y-a)·res_L(ξ)} · b_ξ` with
  `b_ξ = aeval θ (f ξ)`, `θ = ζ^{q^{e-r}}` primitive
  `q^r`-th root, `b` depending only on `res_L(ξ)` and
  nonzero on `J` (nonempty by `hfull`).

The remaining input is the literal saturation hypothesis
`h25sat` in `h25_of_sat91`: Lemma 2.5's conclusion for
*this* reduced model and row shape only (strictly more
specific than B3's `h25`, which quantified over all
least-coset data).  It is supplied by F1's unconditional
Lemma 2.5 (A2 `lemma25_fixed_row91` with `hstep`
discharged) specialised at `η₀ = ζ`, `e := r`,
`k := e - r`, `a₀ := y - a`, `θ = ζ^{q^{e-r}} = η₀^{q^k}`,
reduced root `ζ^{q^r}`.  Conclusion is B3's `h25`
conclusion verbatim: a saturated frequency of the reduced
model.  No `sorry`/`admit`/custom axioms/new supply `Prop`.
-/

namespace Paqbr91F3

open Finset Matrix Polynomial

attribute [local instance] Classical.propDecidable

/-- `star ζ = ζ⁻¹` for a primitive root of positive order. -/
theorem star_eq_inv91 {ζ : ℂ} {n : ℕ}
    (hζ : IsPrimitiveRoot ζ n) (hn : n ≠ 0) :
    star ζ = ζ⁻¹ :=
  Paqbr91B3.star_eq_inv_of_prim91 hζ hn

/-- A unit power of a primitive `q^e`-th root is primitive:
`q ∤ δ` (and `e ≥ 1`) gives `IsPrimitiveRoot (ζ^δ) (q^e)`. -/
theorem prim_zpow_of_not_dvd91 {q e : ℕ} (hq : q.Prime)
    (he : 1 ≤ e) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (q ^ e))
    {δ : ℤ} (hδ : ¬ (q : ℤ) ∣ δ) :
    IsPrimitiveRoot (ζ ^ δ) (q ^ e) := by
  have hcop : Nat.Coprime δ.natAbs (q ^ e) := by
    rw [Nat.coprime_pow_right_iff he, Nat.coprime_comm,
      hq.coprime_iff_not_dvd]
    intro hdvd
    apply hδ
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨if 0 ≤ δ then (k : ℤ) else -(k : ℤ), ?_⟩
    by_cases h0 : 0 ≤ δ <;> simp [h0] at hk ⊢ <;> omega
  by_cases h0 : 0 ≤ δ
  · have h : ζ ^ δ = ζ ^ δ.natAbs := by
      rw [← zpow_natCast, Int.natAbs_of_nonneg h0]
    rw [h]
    exact hζ.pow_of_coprime δ.natAbs hcop
  · have h : ζ ^ δ = (ζ ^ δ.natAbs)⁻¹ := by
      rw [← zpow_natCast, ← _root_.zpow_neg]
      congr 1
      omega
    rw [h]
    exact (hζ.pow_of_coprime δ.natAbs hcop).inv

/-- Total multiplicity is the sum of part multiplicities. -/
theorem cnt_eq_sum_cntPart91 {I : Type*} [Fintype I]
    [DecidableEq I] {p : ℕ} (part : I → Fin p) (z : I → ℤ)
    (n t : ℕ) :
    Paqbr87B2.cnt87B2 z n t
      = ∑ β : Fin p, Paqbr91B1.cntPart91 part z β n t := by
  classical
  rw [Paqbr87B2.cnt87B2,
    Finset.card_eq_sum_card_fiberwise
      (f := part) (t := Finset.univ)
      (fun ξ _ => Finset.mem_univ (part ξ))]
  apply Finset.sum_congr rfl
  intro β _
  rw [Paqbr91B1.cntPart91, Finset.filter_filter]
  congr 1
  apply Finset.filter_congr
  intro ξ _
  exact and_comm

/-- **Step 2 difference constancy** (hkey form): at a
cross-child support pair with unit difference, lift-count
differences between two parts are independent of the lift.
From B1 `multDiff_const_of_support91`. -/
theorem liftDiff_const91 {I : Type*} [Fintype I]
    [DecidableEq I] {p q e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (he : 1 ≤ e) {ω ζ : ℂ}
    (hω : IsPrimitiveRoot ω p)
    (hωstar : starRingEnd ℂ ω = ω⁻¹)
    (hζ : IsPrimitiveRoot ζ (q ^ e))
    (part : I → Fin p) {z : I → ℤ} {w : Fin p → ℕ → ℚ}
    (hw : ∀ i x, 0 ≤ w i x)
    (hP : ∀ i, Paqbr87B3.IsProj87
      (Paqbr87B2.proj87B2 ζ z (q ^ e) (w i)))
    (horth : ∀ i j : Fin p, i ≠ j →
      Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω i part)
          (Paqbr87B2.proj87B2 ζ z (q ^ e) (w i))
        * Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω j part)
            (Paqbr87B2.proj87B2 ζ z (q ^ e) (w j)) = 0)
    {i j : Fin p} (hij : i ≠ j) {x y : ℕ}
    (hx : x < q ^ e) (hy : y < q ^ e)
    (hwx : 0 < w i x) (hwy : 0 < w j y)
    (hunit : ¬ (q : ℤ) ∣ ((x : ℤ) - (y : ℤ)))
    (β γ : Fin p) {s t : ℕ} (hs : s < q ^ (e - 1))
    (ht : t < q) :
    (Paqbr91B1.cntPart91 part z β (q ^ e)
        (s + t * q ^ (e - 1)) : ℤ)
      - (Paqbr91B1.cntPart91 part z γ (q ^ e)
          (s + t * q ^ (e - 1)) : ℤ)
      = (Paqbr91B1.cntPart91 part z β (q ^ e) s : ℤ)
        - (Paqbr91B1.cntPart91 part z γ (q ^ e) s : ℤ) := by
  obtain ⟨c, hc⟩ := Paqbr91B1.multDiff_const_of_support91
    hp hq hpq hω hωstar hζ part hw hP horth hij hx hy hwx hwy
    he (prim_zpow_of_not_dvd91 hq he hζ hunit) β γ hs
  have h1 := hc t ht
  have h0 := hc 0 hq.pos
  simp only [Nat.zero_mul, add_zero] at h0
  rw [h1, h0]

/-! ## (1) Refined dichotomy: `c ≠ 0` gives `hfull ∧ hmaskNZ` -/

/-- **Refined mask dichotomy** (supplement B2/B4, the split
B3 actually needs): at a cross-child support difference
prime to `q`, either every part has equal counts across
the `q` lifts of each residue mod `q^{e-1}` (mask-zero
branch, `c = 0`), or some full frequency occurs in every
part **and** the common mask is nonzero
(`mask88 ζ z 1 ≠ 0`, B3's `hfull ∧ hmaskNZ`, `c ≠ 0`).
C2 `mask_dichotomy91` has only the full-frequency half of
the second alternative, which does not imply `hmaskNZ`. -/
theorem mask_dichotomy_refined91 {I : Type*} [Fintype I]
    [DecidableEq I] {p q e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (he : 1 ≤ e) {ω ζ : ℂ}
    (hω : IsPrimitiveRoot ω p)
    (hωstar : starRingEnd ℂ ω = ω⁻¹)
    (hζ : IsPrimitiveRoot ζ (q ^ e))
    (part : I → Fin p) {z : I → ℤ} {w : Fin p → ℕ → ℚ}
    (hw : ∀ i x, 0 ≤ w i x)
    (hP : ∀ i, Paqbr87B3.IsProj87
      (Paqbr87B2.proj87B2 ζ z (q ^ e) (w i)))
    (horth : ∀ i j : Fin p, i ≠ j →
      Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω i part)
          (Paqbr87B2.proj87B2 ζ z (q ^ e) (w i))
        * Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω j part)
            (Paqbr87B2.proj87B2 ζ z (q ^ e) (w j)) = 0)
    {i j : Fin p} (hij : i ≠ j) {x y : ℕ}
    (hx : x < q ^ e) (hy : y < q ^ e)
    (hwx : 0 < w i x) (hwy : 0 < w j y)
    (hunit : ¬ (q : ℤ) ∣ ((x : ℤ) - (y : ℤ))) :
    (∀ β : Fin p, ∀ s t : ℕ, s < q ^ (e - 1) → t < q →
      Paqbr91B1.cntPart91 part z β (q ^ e)
          (s + t * q ^ (e - 1))
        = Paqbr91B1.cntPart91 part z β (q ^ e) s)
    ∨ ((∃ c : ℕ, c < q ^ e ∧ ∀ β : Fin p, ∃ ξ : I,
          part ξ = β
            ∧ z ξ ≡ (c : ℤ) [ZMOD ((q ^ e : ℕ) : ℤ)])
        ∧ Paqbr88B1.mask88 ζ z 1 ≠ 0) := by
  classical
  set M : ℕ := q ^ (e - 1) with hM
  have hMpos : 0 < M := pow_pos hq.pos _
  have hqe : q ^ e = q * M := by
    rw [hM, ← pow_succ', Nat.sub_add_cancel he]
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (pow_pos hq.pos e).ne'
  have hkey : ∀ (β γ : Fin p) (s t : ℕ), s < q ^ (e - 1) →
      t < q →
      (Paqbr91B1.cntPart91 part z β (q ^ e)
          (s + t * q ^ (e - 1)) : ℤ)
        - (Paqbr91B1.cntPart91 part z γ (q ^ e)
            (s + t * q ^ (e - 1)) : ℤ)
        = (Paqbr91B1.cntPart91 part z β (q ^ e) s : ℤ)
          - (Paqbr91B1.cntPart91 part z γ (q ^ e) s : ℤ) :=
    fun β γ s t hs ht =>
      liftDiff_const91 hp hq hpq he hω hωstar hζ part hw hP
        horth hij hx hy hwx hwy hunit β γ hs ht
  rw [← hM] at hkey
  by_cases hzero : ∀ β : Fin p, ∀ s t : ℕ,
      s < q ^ (e - 1) → t < q →
      Paqbr91B1.cntPart91 part z β (q ^ e)
          (s + t * q ^ (e - 1))
        = Paqbr91B1.cntPart91 part z β (q ^ e) s
  · exact Or.inl hzero
  · right
    push Not at hzero
    obtain ⟨β, s, t, hs, ht, hne⟩ := hzero
    -- The heavier lift occurs in every part.
    have hexists : ∀ γ : Fin p, ∀ u : ℕ,
        0 < Paqbr91B1.cntPart91 part z γ (q ^ e) u →
        ∃ ξ : I, part ξ = γ
          ∧ (z ξ % ((q ^ e : ℕ) : ℤ)).toNat = u := by
      intro γ u hu
      rw [Paqbr91B1.cntPart91] at hu
      obtain ⟨ξ, hξ⟩ := Finset.card_pos.mp hu
      exact ⟨ξ, (Finset.mem_filter.mp hξ).2⟩
    have hfull : ∃ c : ℕ, c < q ^ e ∧ ∀ γ : Fin p,
        ∃ ξ : I, part ξ = γ
          ∧ z ξ ≡ (c : ℤ) [ZMOD ((q ^ e : ℕ) : ℤ)] := by
      have hcong : ∀ (γ : Fin p) (u : ℕ), u < q ^ e →
          0 < Paqbr91B1.cntPart91 part z γ (q ^ e) u →
          ∃ ξ : I, part ξ = γ
            ∧ z ξ ≡ (u : ℤ) [ZMOD ((q ^ e : ℕ) : ℤ)] := by
        intro γ u hu hpos
        obtain ⟨ξ, hξpart, hξres⟩ := hexists γ u hpos
        refine ⟨ξ, hξpart, ?_⟩
        have h1 : z ξ % ((q ^ e : ℕ) : ℤ) = (u : ℤ) := by
          have h2 : ((z ξ % ((q ^ e : ℕ) : ℤ)).toNat : ℤ)
              = z ξ % ((q ^ e : ℕ) : ℤ) :=
            Int.toNat_of_nonneg (Int.emod_nonneg _
              (by exact_mod_cast (pow_pos hq.pos e).ne'))
          rw [hξres] at h2
          exact h2.symm
        show z ξ % ((q ^ e : ℕ) : ℤ)
          = (u : ℤ) % ((q ^ e : ℕ) : ℤ)
        rw [h1, Int.emod_eq_of_lt (by positivity)
          (by exact_mod_cast hu)]
      have hcne : (Paqbr91B1.cntPart91 part z β (q ^ e)
            (s + t * M) : ℤ)
          - (Paqbr91B1.cntPart91 part z β (q ^ e) s : ℤ)
          ≠ 0 := by
        rw [sub_ne_zero]
        exact_mod_cast hne
      rcases lt_or_gt_of_ne hcne with hcneg | hcpos
      · refine ⟨s, by rw [hqe]; nlinarith [hs, hMpos, hq.two_le],
          fun γ => hcong γ s
            (by rw [hqe]; nlinarith [hs, hMpos, hq.two_le]) ?_⟩
        have hγ := hkey β γ s t hs ht
        have hpos : (0 : ℤ)
            < (Paqbr91B1.cntPart91 part z γ (q ^ e) s : ℤ) := by
          omega
        exact_mod_cast hpos
      · have hlt : s + t * M < q ^ e := by
          rw [hqe]
          have ht' : t + 1 ≤ q := ht
          nlinarith [hs, hMpos, Nat.mul_le_mul_right M ht']
        refine ⟨s + t * M, hlt, fun γ => hcong γ (s + t * M)
          hlt ?_⟩
        have hγ := hkey β γ s t hs ht
        have hpos : (0 : ℤ)
            < (Paqbr91B1.cntPart91 part z γ (q ^ e)
              (s + t * M) : ℤ) := by
          omega
        exact_mod_cast hpos
    refine ⟨hfull, ?_⟩
    -- Mask nonzero: vanishing mask would equalise all counts.
    intro hmask0
    have hmask0' : ∑ ξ, ((1 : ℚ) : ℂ) * ζ ^ (z ξ) = 0 := by
      have h : Paqbr88B1.mask88 ζ z 1
          = ∑ ξ, ζ ^ (z ξ) := by
        simp [Paqbr88B1.mask88, Paqbr87B2.mask87B2]
      rw [h] at hmask0
      simpa using hmask0
    have hclass := Paqbr89B2.weighted_mask_class_eq89 hq he
      hζ hζ0 z (fun _ => 1) hmask0' hs ht hq.pos
      (r := s) (j := t) (j' := 0)
    simp only [Nat.zero_mul, add_zero] at hclass
    have hsum1 : ∀ u : ℕ,
        (∑ ξ ∈ Finset.univ.filter
            (fun ξ => (z ξ % ((q ^ e : ℕ) : ℤ)).toNat = u),
          (1 : ℚ))
          = (Paqbr87B2.cnt87B2 z (q ^ e) u : ℚ) := by
      intro u
      rw [Finset.sum_const, nsmul_eq_mul, mul_one,
        Paqbr87B2.cnt87B2]
    rw [hsum1, hsum1] at hclass
    have htotal : Paqbr87B2.cnt87B2 z (q ^ e) (s + t * M)
        = Paqbr87B2.cnt87B2 z (q ^ e) s := by
      exact_mod_cast hclass
    -- Average the lift-independent differences over all parts.
    have hsumγ : ∑ γ : Fin p,
          ((Paqbr91B1.cntPart91 part z β (q ^ e)
              (s + t * M) : ℤ)
            - (Paqbr91B1.cntPart91 part z γ (q ^ e)
              (s + t * M) : ℤ))
        = ∑ γ : Fin p,
          ((Paqbr91B1.cntPart91 part z β (q ^ e) s : ℤ)
            - (Paqbr91B1.cntPart91 part z γ (q ^ e) s : ℤ)) :=
      Finset.sum_congr rfl fun γ _ => hkey β γ s t hs ht
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at hsumγ
    have htotZ : (∑ γ : Fin p,
          (Paqbr91B1.cntPart91 part z γ (q ^ e)
            (s + t * M) : ℤ))
        = ∑ γ : Fin p,
          (Paqbr91B1.cntPart91 part z γ (q ^ e) s : ℤ) := by
      have h1 := cnt_eq_sum_cntPart91 part z (q ^ e) (s + t * M)
      have h2 := cnt_eq_sum_cntPart91 part z (q ^ e) s
      have h3 : ((Paqbr87B2.cnt87B2 z (q ^ e) (s + t * M) : ℕ)
          : ℤ)
          = (Paqbr87B2.cnt87B2 z (q ^ e) s : ℤ) := by
        exact_mod_cast htotal
      rw [h1, h2] at h3
      push_cast at h3
      exact h3
    rw [htotZ] at hsumγ
    have hppos : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have heq : (Paqbr91B1.cntPart91 part z β (q ^ e)
          (s + t * M) : ℤ)
        = (Paqbr91B1.cntPart91 part z β (q ^ e) s : ℤ) := by
      have h := hsumγ
      apply mul_left_cancel₀ hppos.ne'
      linarith [h]
    exact hne (by exact_mod_cast heq)

/-- **Joint supply of B3's `hfull ∧ hmaskNZ`** (`c ≠ 0`
form): if one part's lift counts differ at some residue,
then a full frequency occurs in every part and
`mask88 ζ z 1 ≠ 0`.  This is the form integration should
feed into B3 `theorem2_mask_nonzero91`; the full-frequency
alternative of C2 `mask_dichotomy91` alone does not give
`hmaskNZ`. -/
theorem maskNZ_full_of_count_ne91 {I : Type*} [Fintype I]
    [DecidableEq I] {p q e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (he : 1 ≤ e) {ω ζ : ℂ}
    (hω : IsPrimitiveRoot ω p)
    (hωstar : starRingEnd ℂ ω = ω⁻¹)
    (hζ : IsPrimitiveRoot ζ (q ^ e))
    (part : I → Fin p) {z : I → ℤ} {w : Fin p → ℕ → ℚ}
    (hw : ∀ i x, 0 ≤ w i x)
    (hP : ∀ i, Paqbr87B3.IsProj87
      (Paqbr87B2.proj87B2 ζ z (q ^ e) (w i)))
    (horth : ∀ i j : Fin p, i ≠ j →
      Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω i part)
          (Paqbr87B2.proj87B2 ζ z (q ^ e) (w i))
        * Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω j part)
            (Paqbr87B2.proj87B2 ζ z (q ^ e) (w j)) = 0)
    {i j : Fin p} (hij : i ≠ j) {x y : ℕ}
    (hx : x < q ^ e) (hy : y < q ^ e)
    (hwx : 0 < w i x) (hwy : 0 < w j y)
    (hunit : ¬ (q : ℤ) ∣ ((x : ℤ) - (y : ℤ)))
    {β : Fin p} {s t : ℕ} (hs : s < q ^ (e - 1)) (ht : t < q)
    (hne : Paqbr91B1.cntPart91 part z β (q ^ e)
        (s + t * q ^ (e - 1))
      ≠ Paqbr91B1.cntPart91 part z β (q ^ e) s) :
    (∃ c : ℕ, c < q ^ e ∧ ∀ γ : Fin p, ∃ ξ : I,
        part ξ = γ ∧ z ξ ≡ (c : ℤ) [ZMOD ((q ^ e : ℕ) : ℤ)])
      ∧ Paqbr88B1.mask88 ζ z 1 ≠ 0 := by
  rcases mask_dichotomy_refined91 hp hq hpq he hω hωstar hζ
      part hw hP horth hij hx hy hwx hwy hunit with h | h
  · exact absurd (h β s t hs ht) hne
  · exact h

/-! ## (2) B6 construction: mixed classes, columns, `E`-mask -/

/-- Equal residues mod `L` give divisibility of the difference. -/
theorem res_eq_dvd91 {L : ℕ} (hL : 0 < L) {a b : ℤ}
    (h : (a % (L : ℤ)).toNat = (b % (L : ℤ)).toNat) :
    (L : ℤ) ∣ a - b := by
  have hLne : ((L : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hL.ne'
  have ha : ((a % (L : ℤ)).toNat : ℤ) = a % (L : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hLne)
  have hb : ((b % (L : ℤ)).toNat : ℤ) = b % (L : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hLne)
  have hmod : a % (L : ℤ) = b % (L : ℤ) := by
    rw [← ha, ← hb, h]
  have h' : (L : ℤ) ∣ b - a := Int.modEq_iff_dvd.mp hmod
  obtain ⟨k, hk⟩ := h'
  exact ⟨-k, by linear_combination -hk⟩

/-- Divisibility of the difference gives equal residues. -/
theorem dvd_res_eq91 {L : ℕ} {a b : ℤ}
    (h : (L : ℤ) ∣ a - b) :
    (a % (L : ℤ)).toNat = (b % (L : ℤ)).toNat := by
  have h' : (L : ℤ) ∣ b - a := by
    obtain ⟨k, hk⟩ := h
    exact ⟨-k, by linear_combination -hk⟩
  have hmod : a % (L : ℤ) = b % (L : ℤ) :=
    Int.modEq_iff_dvd.mpr h'
  rw [hmod]

section B6

variable {I : Type*} [Fintype I] [DecidableEq I] {p q e : ℕ}
  (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {ω ζ : ℂ}
  (hω : IsPrimitiveRoot ω p)
  (hωstar : starRingEnd ℂ ω = ω⁻¹)
  (hζ : IsPrimitiveRoot ζ (q ^ e)) (part : I → Fin p)
  {z : I → ℤ} {w : Fin p → ℕ → ℚ}
  (hw : ∀ i x, 0 ≤ w i x)
  (hP : ∀ i, Paqbr87B3.IsProj87
    (Paqbr87B2.proj87B2 ζ z (q ^ e) (w i)))
  (horth : ∀ i j : Fin p, i ≠ j →
    Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω i part)
        (Paqbr87B2.proj87B2 ζ z (q ^ e) (w i))
      * Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω j part)
          (Paqbr87B2.proj87B2 ζ z (q ^ e) (w j)) = 0)
  (hH : ∀ β : Fin p, Paqbr87B3.IsProj87
    (Paqbr87B3.block87 part β
      (∑ i, Paqbr87B2.proj87B2 ζ z (q ^ e) (w i))))
  {i0 : Fin p} {x0 r : ℕ} (hr1 : 1 ≤ r) (hre : r < e)
  (hx0 : x0 < q ^ e) (hwx0 : 0 < w i0 x0)
  (hcoset : Paqbr88B1.InCoset88 (q ^ r) x0 (q ^ e) (w i0))

include hq hre hw hcoset in
/- Support of `w i0` in coset-sum form (B3's internal
`hsupp`, reproved): off the coset `a + q^r·t`, `a = x0 % q^r`,
the weight vanishes. -/
theorem supp_coset91 :
    ∀ x ∈ range (q ^ (e - r) * q ^ r),
      (∀ t ∈ range (q ^ (e - r)),
        x ≠ x0 % q ^ r + q ^ r * t) → w i0 x = 0 := by
  intro x hx hnot
  by_contra hwne
  have hpos : 0 < w i0 x :=
    lt_of_le_of_ne (hw i0 x) (Ne.symm hwne)
  have hLm : q ^ (e - r) * q ^ r = q ^ e := by
    rw [← pow_add, Nat.sub_add_cancel hre.le]
  have hxlt : x < q ^ e := hLm ▸ Finset.mem_range.mp hx
  have hmod : x % q ^ r = x0 % q ^ r := hcoset x hxlt hpos
  have hxeq : x = x0 % q ^ r + q ^ r * (x / q ^ r) := by
    have h := Nat.mod_add_div x (q ^ r)
    omega
  have hmpos : 0 < q ^ r := pow_pos hq.pos r
  have ht : x / q ^ r < q ^ (e - r) := by
    have h1 : q ^ r * (x / q ^ r) ≤ x := Nat.mul_div_le x _
    have h2 : x < q ^ r * q ^ (e - r) := by
      rw [mul_comm]; exact Finset.mem_range.mp hx
    exact (Nat.mul_lt_mul_left hmpos).mp (lt_of_le_of_lt h1 h2)
  exact hnot (x / q ^ r) (Finset.mem_range.mpr ht) hxeq

include hq hζ hre hw hcoset in
omit [DecidableEq I] in
/- Columns of `P_{i0}` at frequencies congruent mod
`L = q^{e-r}` are proportional by the coset phase
(B3 `column_prop91` at `a = x0 % q^r`). -/
theorem column_prop_i0_91 {ξ η : I}
    (hξη : ((q ^ (e - r) : ℕ) : ℤ) ∣ z ξ - z η) (κ : I) :
    Paqbr87B2.proj87B2 ζ z (q ^ e) (w i0) κ ξ
      = ζ ^ (((x0 % q ^ r : ℕ) : ℤ) * (z ξ - z η))
        * Paqbr87B2.proj87B2 ζ z (q ^ e) (w i0) κ η := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (pow_pos hq.pos e).ne'
  have hLm : q ^ (e - r) * q ^ r = q ^ e := by
    rw [← pow_add, Nat.sub_add_cancel hre.le]
  exact Paqbr91B3.column_prop91 hζ hζ0 z (w i0)
    (Nat.mod_lt _ (pow_pos hq.pos r)) (pow_pos hq.pos r)
    (supp_coset91 hq hw hre hcoset) hLm hξη κ

include hq hζ hre hw hcoset in
omit [DecidableEq I] in
/- Off-diagonal entry of `P_{i0}` inside one class mod `L`:
`P_{i0} ξ η = ζ^{a(z_η-z_ξ)} σ_{i0}`. -/
theorem proj_entry_i0_91 {ξ η : I}
    (hξη : ((q ^ (e - r) : ℕ) : ℤ) ∣ z ξ - z η) :
    Paqbr87B2.proj87B2 ζ z (q ^ e) (w i0) ξ η
      = ζ ^ (((x0 % q ^ r : ℕ) : ℤ) * (z η - z ξ))
        * (Paqbr87B2.total87B2 (q ^ e) (w i0) : ℂ) := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (pow_pos hq.pos e).ne'
  have h := column_prop_i0_91 hq hζ hw hre hcoset hξη ξ
  rw [Paqbr87B2.proj87B2_diag] at h
  have hphase : ζ ^ (((x0 % q ^ r : ℕ) : ℤ) * (z η - z ξ))
      * ζ ^ (((x0 % q ^ r : ℕ) : ℤ) * (z ξ - z η)) = 1 := by
    rw [← zpow_add₀ hζ0,
      show ((x0 % q ^ r : ℕ) : ℤ) * (z η - z ξ)
          + ((x0 % q ^ r : ℕ) : ℤ) * (z ξ - z η) = 0 by ring,
      zpow_zero]
  calc Paqbr87B2.proj87B2 ζ z (q ^ e) (w i0) ξ η
      = ζ ^ (((x0 % q ^ r : ℕ) : ℤ) * (z η - z ξ))
          * (ζ ^ (((x0 % q ^ r : ℕ) : ℤ) * (z ξ - z η))
            * Paqbr87B2.proj87B2 ζ z (q ^ e) (w i0) ξ η) := by
        rw [← mul_assoc, hphase, one_mul]
    _ = ζ ^ (((x0 % q ^ r : ℕ) : ℤ) * (z η - z ξ))
          * (Paqbr87B2.total87B2 (q ^ e) (w i0) : ℂ) := by
        rw [← h]

/-- **Projection norm argument**: if `P` is an orthogonal
projection, `P ξξ = P ηη = σ`, `P ξη = star c · σ`,
`P ηξ = c · σ` with `star c · c = 1`, then column `ξ` is
`c` times column `η` (supplement B5: `P(e_ξ - c e_η) = 0`
by squared norm, in row form). -/
theorem column_prop_of_entry91 {J : Type*} [Fintype J]
    [DecidableEq J] {P : Matrix J J ℂ} (hPh : Pᴴ = P)
    (hP : P * P = P) {ξ η : J} (hξη : ξ ≠ η) {c σ : ℂ}
    (hc : star c * c = 1) (hξξ : P ξ ξ = σ) (hηη : P η η = σ)
    (hξη' : P ξ η = star c * σ) (hηξ : P η ξ = c * σ)
    (κ : J) : P κ ξ = c * P κ η := by
  classical
  set v : J → ℂ := fun τ =>
    (if τ = ξ then 1 else 0) - star c * (if τ = η then 1 else 0)
    with hv
  have hvξ : v ξ = 1 := by simp [hv, hξη]
  have hvη : v η = -star c := by simp [hv, Ne.symm hξη]
  have hv0 : ∀ τ : J, τ ≠ ξ → τ ≠ η → v τ = 0 := by
    intro τ h1 h2; simp [hv, h1, h2]
  -- Quadratic form vanishes.
  have hqf : Paqbr87B2.qf87B2 v P = 0 := by
    have hsum : Paqbr87B2.qf87B2 v P
        = v ξ * P ξ ξ * star (v ξ)
          + v ξ * P ξ η * star (v η)
          + (v η * P η ξ * star (v ξ)
            + v η * P η η * star (v η)) := by
      rw [Paqbr87B2.qf87B2,
        ← Finset.sum_subset (Finset.subset_univ {ξ, η})
          (fun τ _ hτ => by
            rw [Finset.mem_insert, Finset.mem_singleton] at hτ
            push Not at hτ
            rw [hv0 τ hτ.1 hτ.2]
            simp),
        Finset.sum_pair hξη]
      congr 1 <;>
        rw [← Finset.sum_subset (Finset.subset_univ {ξ, η})
          (fun τ _ hτ => by
            rw [Finset.mem_insert, Finset.mem_singleton] at hτ
            push Not at hτ
            rw [hv0 τ hτ.1 hτ.2]
            simp),
          Finset.sum_pair hξη]
    rw [hsum, hvξ, hvη, hξξ, hηη, hξη', hηξ]
    simp only [star_one, star_neg, star_star, mul_one, one_mul]
    linear_combination (-σ) * hc
  -- Hence `v P = 0`.
  have hvec : Matrix.vecMul v P = 0 := by
    have hnorm : (Paqbr87B2.normSq87B2 (Matrix.vecMul v P) : ℂ)
        = 0 := by
      rw [Paqbr87B2.normSq87B2_cast, ← Paqbr87B2.qf87B2_one,
        Paqbr87B2.qf87B2_vecMul_one, hPh, hP, hqf]
    have hnorm' : Paqbr87B2.normSq87B2 (Matrix.vecMul v P)
        = 0 := by exact_mod_cast hnorm
    exact (Paqbr87B2.normSq87B2_eq_zero_iff _).mp hnorm'
  have hrow : P ξ κ = star c * P η κ := by
    have h := congrFun hvec κ
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at h
    rw [← Finset.sum_subset (Finset.subset_univ {ξ, η})
        (fun τ _ hτ => by
          rw [Finset.mem_insert, Finset.mem_singleton] at hτ
          push Not at hτ
          rw [hv0 τ hτ.1 hτ.2, zero_mul]),
      Finset.sum_pair hξη, hvξ, hvη] at h
    have : P ξ κ - star c * P η κ = 0 := by
      linear_combination h
    exact sub_eq_zero.mp this
  have hstarP : ∀ a b : J, star (P a b) = P b a := by
    intro a b
    have h := congrFun (congrFun hPh b) a
    simpa [Matrix.conjTranspose_apply] using h
  calc P κ ξ = star (P ξ κ) := (hstarP ξ κ).symm
    _ = star (star c * P η κ) := by rw [hrow]
    _ = c * P κ η := by
        rw [star_mul, star_star, hstarP η κ, mul_comm]

include hp hq hpq hω hωstar hζ part hw hP horth hH hre hcoset in
/- **B5, cross-part column proportionality for every
child**: if `σ_i = σ_{i0}`, `part ξ ≠ part η` and
`z_ξ ≡ z_η (mod L)`, then column `ξ` of `P_i` is the coset
phase times column `η` (off-part entry from Lemma 3.2
equals `P_{i0}`'s entry, diagonal `σ`, norm argument). -/
theorem column_prop_cross91 {i : Fin p}
    (hσ : Paqbr87B2.total87B2 (q ^ e) (w i)
      = Paqbr87B2.total87B2 (q ^ e) (w i0))
    {ξ η : I} (hpart : part ξ ≠ part η)
    (hξη : ((q ^ (e - r) : ℕ) : ℤ) ∣ z ξ - z η) (κ : I) :
    Paqbr87B2.proj87B2 ζ z (q ^ e) (w i) κ ξ
      = ζ ^ (((x0 % q ^ r : ℕ) : ℤ) * (z ξ - z η))
        * Paqbr87B2.proj87B2 ζ z (q ^ e) (w i) κ η := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (pow_pos hq.pos e).ne'
  have hstar : star ζ = ζ⁻¹ :=
    star_eq_inv91 hζ (pow_pos hq.pos e).ne'
  set c : ℂ := ζ ^ (((x0 % q ^ r : ℕ) : ℤ) * (z ξ - z η))
    with hcdef
  have hstarc : star c
      = ζ ^ (((x0 % q ^ r : ℕ) : ℤ) * (z η - z ξ)) := by
    rw [hcdef, Paqbr87B1.star_zpow_unit hstar]
    congr 1
    ring
  have hc1 : star c * c = 1 := by
    rw [hstarc, hcdef, ← zpow_add₀ hζ0,
      show ((x0 % q ^ r : ℕ) : ℤ) * (z η - z ξ)
          + ((x0 % q ^ r : ℕ) : ℤ) * (z ξ - z η) = 0 by ring,
      zpow_zero]
  have hξne : ξ ≠ η := fun h => hpart (by rw [h])
  have hoff : ∀ a b : I, part a ≠ part b →
      Paqbr87B2.proj87B2 ζ z (q ^ e) (w i) a b
        = Paqbr87B2.proj87B2 ζ z (q ^ e) (w i0) a b :=
    fun a b hab => Paqbr91B1.offPart91 hp hq hpq hω hωstar hζ
      part hP horth hH hab i i0
  refine column_prop_of_entry91 (σ := (Paqbr87B2.total87B2 (q ^ e) (w i0) : ℂ)) (hP i).1 (hP i).2 hξne hc1
    ?_ ?_ ?_ ?_ κ
  · rw [Paqbr87B2.proj87B2_diag, hσ]
  · rw [Paqbr87B2.proj87B2_diag, hσ]
  · rw [hoff ξ η hpart,
      proj_entry_i0_91 hq hζ hw hre hcoset hξη, hstarc]
  · have hηξ : ((q ^ (e - r) : ℕ) : ℤ) ∣ z η - z ξ := by
      obtain ⟨k, hk⟩ := hξη
      exact ⟨-k, by linear_combination -hk⟩
    rw [hoff η ξ (Ne.symm hpart),
      proj_entry_i0_91 hq hζ hw hre hcoset hηξ, hcdef]

include hp hq hpq hω hωstar hζ part hw hP horth hH hre hcoset in
/- **B5, column proportionality inside a mixed class**
for every child with `σ_i = σ_{i0}`: same-part pairs use
an outside-part bridge index in the class. -/
theorem column_prop_mixed91 {i : Fin p}
    (hσ : Paqbr87B2.total87B2 (q ^ e) (w i)
      = Paqbr87B2.total87B2 (q ^ e) (w i0))
    {ξ η : I}
    (hres : (z ξ % ((q ^ (e - r) : ℕ) : ℤ)).toNat
      = (z η % ((q ^ (e - r) : ℕ) : ℤ)).toNat)
    (hmix : Paqbr91B3.MixedResidue91 part z (q ^ (e - r))
      ((z ξ % ((q ^ (e - r) : ℕ) : ℤ)).toNat))
    (κ : I) :
    Paqbr87B2.proj87B2 ζ z (q ^ e) (w i) κ ξ
      = ζ ^ (((x0 % q ^ r : ℕ) : ℤ) * (z ξ - z η))
        * Paqbr87B2.proj87B2 ζ z (q ^ e) (w i) κ η := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (pow_pos hq.pos e).ne'
  have hLpos : 0 < q ^ (e - r) := pow_pos hq.pos _
  have hdvd : ((q ^ (e - r) : ℕ) : ℤ) ∣ z ξ - z η :=
    res_eq_dvd91 hLpos hres
  by_cases hpart : part ξ ≠ part η
  · exact column_prop_cross91 hp hq hpq hω hωstar hζ part hw
      hP horth hH hre hcoset hσ hpart hdvd κ
  · push Not at hpart
    obtain ⟨ξ1, ξ2, hξ1res, hξ2res, hξ12⟩ := hmix
    -- One of `ξ1, ξ2` lies outside `part ξ = part η`.
    have hbridge : ∃ η' : I,
        (z η' % ((q ^ (e - r) : ℕ) : ℤ)).toNat
          = (z ξ % ((q ^ (e - r) : ℕ) : ℤ)).toNat
        ∧ part η' ≠ part ξ := by
      by_cases h1 : part ξ1 ≠ part ξ
      · exact ⟨ξ1, hξ1res, h1⟩
      · push Not at h1
        exact ⟨ξ2, hξ2res, fun h => hξ12 (h1.trans h.symm)⟩
    obtain ⟨η', hη'res, hη'part⟩ := hbridge
    have hdvd1 : ((q ^ (e - r) : ℕ) : ℤ) ∣ z ξ - z η' :=
      res_eq_dvd91 hLpos hη'res.symm
    have hdvd2 : ((q ^ (e - r) : ℕ) : ℤ) ∣ z η - z η' :=
      res_eq_dvd91 hLpos (hres.symm.trans hη'res.symm)
    have h1 := column_prop_cross91 hp hq hpq hω hωstar hζ part
      hw hP horth hH hre hcoset hσ (Ne.symm hη'part) hdvd1 κ
    have h2 := column_prop_cross91 hp hq hpq hω hωstar hζ part
      hw hP horth hH hre hcoset hσ
      (fun h => hη'part (h.symm.trans hpart.symm)) hdvd2 κ
    rw [h1, h2, ← mul_assoc, ← zpow_add₀ hζ0]
    congr 2
    ring

include hp hq hpq hω hωstar hζ part hw hP horth hH hre hcoset in
/- **B5, all children agree on `J` columns**: for `η` in a
mixed class and `σ_i = σ_{i0}`, column `η` of `P_i` equals
column `η` of `P_{i0}` (choose a class index outside the
row's part; off-part equality plus proportionality). -/
theorem columns_agree_mixed91 {i : Fin p}
    (hσ : Paqbr87B2.total87B2 (q ^ e) (w i)
      = Paqbr87B2.total87B2 (q ^ e) (w i0))
    {η : I}
    (hmix : Paqbr91B3.MixedResidue91 part z (q ^ (e - r))
      ((z η % ((q ^ (e - r) : ℕ) : ℤ)).toNat))
    (κ : I) :
    Paqbr87B2.proj87B2 ζ z (q ^ e) (w i) κ η
      = Paqbr87B2.proj87B2 ζ z (q ^ e) (w i0) κ η := by
  obtain ⟨ξ1, ξ2, hξ1res, hξ2res, hξ12⟩ := hmix
  have hbridge : ∃ η' : I,
      (z η' % ((q ^ (e - r) : ℕ) : ℤ)).toNat
        = (z η % ((q ^ (e - r) : ℕ) : ℤ)).toNat
      ∧ part η' ≠ part κ := by
    by_cases h1 : part ξ1 ≠ part κ
    · exact ⟨ξ1, hξ1res, h1⟩
    · push Not at h1
      exact ⟨ξ2, hξ2res, fun h => hξ12 (h1.trans h.symm)⟩
  obtain ⟨η', hη'res, hη'part⟩ := hbridge
  have hLpos : 0 < q ^ (e - r) := pow_pos hq.pos _
  have hdvd : ((q ^ (e - r) : ℕ) : ℤ) ∣ z η - z η' :=
    res_eq_dvd91 hLpos hη'res.symm
  have h1 := column_prop_mixed91 hp hq hpq hω hωstar hζ part
    hw hP horth hH hre hcoset hσ hη'res.symm ⟨ξ1, ξ2, hξ1res, hξ2res, hξ12⟩ κ
  have h2 := column_prop_i0_91 hq hζ hw hre hcoset hdvd κ
  have hoff : Paqbr87B2.proj87B2 ζ z (q ^ e) (w i) κ η'
      = Paqbr87B2.proj87B2 ζ z (q ^ e) (w i0) κ η' :=
    Paqbr91B1.offPart91 hp hq hpq hω hωstar hζ part hP horth
      hH (Ne.symm hη'part) i i0
  rw [h1, h2, hoff]

/-- Residue mod a divisor: `(a % m).toNat = ((a % n).toNat) % m`
when `m ∣ n`. -/
theorem res_mod_dvd91 {m n : ℕ} (hn : 0 < n) (h : m ∣ n)
    (a : ℤ) :
    (a % (m : ℤ)).toNat = ((a % (n : ℤ)).toNat) % m := by
  have h1 : a % (m : ℤ) = (a % (n : ℤ)) % (m : ℤ) :=
    (Int.emod_emod_of_dvd a (by exact_mod_cast h)).symm
  rw [h1]
  have hnn : 0 ≤ a % (n : ℤ) :=
    Int.emod_nonneg _ (by exact_mod_cast hn.ne')
  have hcast : ((a % (n : ℤ)).toNat : ℤ) = a % (n : ℤ) :=
    Int.toNat_of_nonneg hnn
  rw [← hcast, ← Int.natCast_mod, Int.toNat_natCast,
    Int.toNat_natCast]

/- **B6, full frequency constant on a mixed class**: for
`ξ, η` in one mixed class mod `L`, `q^e ∣ z_ξ - z_η`.
From the fixed row `u_y` of `P_j` (`y` a relative unit,
`σ_j = σ_{i0}`) and column proportionality:
`ζ^{y z_ξ} = ζ^{a(z_ξ-z_η)} ζ^{y z_η}`, so
`ζ^{(y-a)(z_ξ-z_η)} = 1` with `q ∤ y - a`. -/
include hp hq hpq hω hωstar hζ part hw hP horth hH hr1 hre
  hcoset in
theorem fullFreq_const_mixed91 {j : Fin p} {y : ℕ}
    (hy : y < q ^ e) (hwy : 0 < w j y)
    (hunit : ¬ (q : ℤ) ∣ ((y : ℤ) - (x0 : ℤ)))
    (hσ : Paqbr87B2.total87B2 (q ^ e) (w j)
      = Paqbr87B2.total87B2 (q ^ e) (w i0))
    {ξ η : I}
    (hres : (z ξ % ((q ^ (e - r) : ℕ) : ℤ)).toNat
      = (z η % ((q ^ (e - r) : ℕ) : ℤ)).toNat)
    (hmix : Paqbr91B3.MixedResidue91 part z (q ^ (e - r))
      ((z ξ % ((q ^ (e - r) : ℕ) : ℤ)).toNat)) :
    ((q ^ e : ℕ) : ℤ) ∣ z ξ - z η := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (pow_pos hq.pos e).ne'
  have hstar : star ζ = ζ⁻¹ :=
    star_eq_inv91 hζ (pow_pos hq.pos e).ne'
  -- `q ∤ y - a` where `a = x0 % q^r ≡ x0 (mod q)`.
  have haq : (q : ℤ) ∣ ((x0 % q ^ r : ℕ) : ℤ) - (x0 : ℤ) := by
    have hmod : (x0 % q ^ r) % q = x0 % q :=
      Nat.mod_mod_of_dvd x0 (dvd_pow_self q (by omega))
    have h := Paqbr88B1.dvd_sub_of_mod_eq88 hmod
    push_cast at h ⊢
    convert h using 2
  have hya : ¬ (q : ℤ)
      ∣ (y : ℤ) - ((x0 % q ^ r : ℕ) : ℤ) := by
    intro h
    apply hunit
    have hsum : ((y : ℤ) - (x0 : ℤ))
        = ((y : ℤ) - ((x0 % q ^ r : ℕ) : ℤ))
          + (((x0 % q ^ r : ℕ) : ℤ) - (x0 : ℤ)) := by ring
    rw [hsum]
    exact Int.dvd_add h haq
  -- Fixed row `u_y` of `P_j` at columns `ξ, η`.
  have hfix : ∀ κ : I, ∑ τ : I, ζ ^ ((y : ℤ) * z τ)
        * Paqbr87B2.proj87B2 ζ z (q ^ e) (w j) τ κ
      = ζ ^ ((y : ℤ) * z κ) := by
    intro κ
    have h := congrFun (Paqbr89B2.row_fixed_proj89 hζ0 hstar
      z (w j) (hw j) (hP j).2 hy hwy.ne') κ
    simpa [Matrix.vecMul, dotProduct, Paqbr87B2.row87B2] using h
  have hcol : ∀ τ : I,
      Paqbr87B2.proj87B2 ζ z (q ^ e) (w j) τ ξ
        = ζ ^ (((x0 % q ^ r : ℕ) : ℤ) * (z ξ - z η))
          * Paqbr87B2.proj87B2 ζ z (q ^ e) (w j) τ η :=
    fun τ => column_prop_mixed91 hp hq hpq hω hωstar hζ part
      hw hP horth hH hre hcoset hσ hres hmix τ
  have heq : ζ ^ ((y : ℤ) * z ξ)
      = ζ ^ (((x0 % q ^ r : ℕ) : ℤ) * (z ξ - z η))
        * ζ ^ ((y : ℤ) * z η) := by
    rw [← hfix ξ, ← hfix η, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro τ _
    rw [hcol τ]
    ring
  have hpow1 : ζ ^ (((y : ℤ) - ((x0 % q ^ r : ℕ) : ℤ))
      * (z ξ - z η)) = 1 := by
    have h2 : ζ ^ ((y : ℤ) * (z ξ - z η))
        = ζ ^ (((x0 % q ^ r : ℕ) : ℤ) * (z ξ - z η)) := by
      have h3 := congrArg (· * ζ ^ (-((y : ℤ) * z η))) heq
      simp only [← zpow_add₀ hζ0] at h3
      have e1 : (y : ℤ) * z ξ + -((y : ℤ) * z η)
          = (y : ℤ) * (z ξ - z η) := by ring
      have e2 : ((x0 % q ^ r : ℕ) : ℤ) * (z ξ - z η)
            + (y : ℤ) * z η + -((y : ℤ) * z η)
          = ((x0 % q ^ r : ℕ) : ℤ) * (z ξ - z η) := by ring
      rwa [e1, e2] at h3
    rw [sub_mul, zpow_sub₀ hζ0, h2,
      div_self (zpow_ne_zero _ hζ0)]
  have hdvd : ((q ^ e : ℕ) : ℤ)
      ∣ ((y : ℤ) - ((x0 % q ^ r : ℕ) : ℤ)) * (z ξ - z η) :=
    (hζ.zpow_eq_one_iff_dvd _).mp hpow1
  have hcop : IsCoprime ((q ^ e : ℕ) : ℤ)
      ((y : ℤ) - ((x0 % q ^ r : ℕ) : ℤ)) := by
    rw [Int.isCoprime_iff_nat_coprime]
    have he1 : 1 ≤ e := by omega
    rw [Int.natAbs_natCast, Nat.coprime_pow_left_iff he1,
      hq.coprime_iff_not_dvd]
    intro hdvd'
    apply hya
    obtain ⟨k, hk⟩ := hdvd'
    have h1 : (((y : ℤ)
        - ((x0 % q ^ r : ℕ) : ℤ)).natAbs : ℤ)
        = |(y : ℤ) - ((x0 % q ^ r : ℕ) : ℤ)| := by
      rcases le_or_gt 0 ((y : ℤ) - ((x0 % q ^ r : ℕ) : ℤ))
        with h | h
      · rw [abs_of_nonneg h, Int.natAbs_of_nonneg h]
      · rw [abs_of_neg h, ← Int.natAbs_neg,
          Int.natAbs_of_nonneg (neg_nonneg.mpr h.le)]
    rw [hk] at h1
    by_cases h0 : 0 ≤ (y : ℤ) - ((x0 % q ^ r : ℕ) : ℤ)
    · refine ⟨(k : ℤ), ?_⟩
      rw [abs_of_nonneg h0, Nat.cast_mul] at h1
      linear_combination -h1
    · push Not at h0
      refine ⟨-(k : ℤ), ?_⟩
      rw [abs_of_neg h0, Nat.cast_mul] at h1
      linear_combination h1
  exact hcop.dvd_of_dvd_mul_left hdvd

/- **B6, `E`-mask vanishes at unit differences**: for
`q ∤ δ`, `∑_{ξ ∈ E} ζ^{δ z_ξ} = 0`, where `E` is the
unmixed-class indices mod `L = q^{e-r}`.  Unmixed classes
have equal total counts across the `q` lifts (step-2
differences, B1, at the relative-unit pair `(y, x0)`, plus
a part absent from the class); mixed classes contribute
nothing to `E`; the lift geometric sum at the primitive
`q`-th root `ζ^{δ q^{e-1}}` vanishes. -/
include hp hq hpq hω hωstar hζ part hw hP horth hr1 hre hx0
  hwx0 hcoset in
theorem emask_eq_zero91 {j : Fin p} {y : ℕ}
    (hy : y < q ^ e) (hwy : 0 < w j y)
    (hunit : ¬ (q : ℤ) ∣ ((y : ℤ) - (x0 : ℤ)))
    {δ : ℤ} (hδ : ¬ (q : ℤ) ∣ δ) :
    ∑ ξ ∈ Finset.univ.filter (fun ξ =>
        ¬ Paqbr91B3.MixedResidue91 part z (q ^ (e - r))
          ((z ξ % ((q ^ (e - r) : ℕ) : ℤ)).toNat)),
      ζ ^ (δ * z ξ) = 0 := by
  classical
  have he1 : 1 ≤ e := by omega
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (pow_pos hq.pos e).ne'
  set M : ℕ := q ^ (e - 1) with hM
  set L : ℕ := q ^ (e - r) with hL
  have hMpos : 0 < M := pow_pos hq.pos _
  have hLpos : 0 < L := pow_pos hq.pos _
  have hqepos : 0 < q ^ e := pow_pos hq.pos e
  have hLM : L ∣ M := pow_dvd_pow q (by omega)
  have hLqe : L ∣ q ^ e := pow_dvd_pow q (by omega)
  -- `j ≠ i0`: otherwise `y ≡ x0 (mod q^r)`, so `q ∣ y - x0`.
  have hji0 : j ≠ i0 := by
    intro h
    apply hunit
    subst h
    have hmod : y % q ^ r = x0 % q ^ r := hcoset y hy hwy
    have hdvd : ((q ^ r : ℕ) : ℤ) ∣ (y : ℤ) - (x0 : ℤ) :=
      Paqbr88B1.dvd_sub_of_mod_eq88 hmod
    exact dvd_trans (by exact_mod_cast dvd_pow_self q (by omega : r ≠ 0)) hdvd
  have hkey : ∀ (β γ : Fin p) (s t : ℕ), s < M → t < q →
      (Paqbr91B1.cntPart91 part z β (q ^ e) (s + t * M) : ℤ)
        - (Paqbr91B1.cntPart91 part z γ (q ^ e)
            (s + t * M) : ℤ)
        = (Paqbr91B1.cntPart91 part z β (q ^ e) s : ℤ)
          - (Paqbr91B1.cntPart91 part z γ (q ^ e) s : ℤ) := by
    intro β γ s t hs ht
    have h := liftDiff_const91 hp hq hpq he1 hω hωstar hζ part
      hw hP horth hji0 hy hx0 hwy hwx0 hunit β γ
      (s := s) (t := t) hs ht
    rwa [← hM] at h
  -- `E`-count at residue `t` mod `q^e`.
  set cntE : ℕ → ℕ := fun t =>
    (Finset.univ.filter (fun ξ =>
      ¬ Paqbr91B3.MixedResidue91 part z L
          ((z ξ % ((L : ℕ) : ℤ)).toNat)
        ∧ (z ξ % ((q ^ e : ℕ) : ℤ)).toNat = t)).card with hcntE
  have hresL : ∀ ξ : I, ∀ u : ℕ,
      (z ξ % ((q ^ e : ℕ) : ℤ)).toNat = u →
      (z ξ % ((L : ℕ) : ℤ)).toNat = u % L := by
    intro ξ u hu
    rw [res_mod_dvd91 hqepos hLqe (z ξ), hu]
  have hcntE_zero : ∀ u : ℕ,
      Paqbr91B3.MixedResidue91 part z L (u % L) → cntE u = 0 := by
    intro u hmix
    rw [hcntE]
    simp only []
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ξ _ hξ
    exact hξ.1 (by rw [hresL ξ u hξ.2]; exact hmix)
  have hcntE_eq : ∀ u : ℕ,
      ¬ Paqbr91B3.MixedResidue91 part z L (u % L) →
      cntE u = Paqbr87B2.cnt87B2 z (q ^ e) u := by
    intro u hmix
    rw [hcntE, Paqbr87B2.cnt87B2]
    simp only []
    congr 1
    ext ξ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨fun hm => hmix (by rwa [hresL ξ u h] at hm), h⟩
  -- Equal `E`-counts across lifts.
  have hcntE_lift : ∀ s t : ℕ, s < M → t < q →
      cntE (s + t * M) = cntE s := by
    intro s t hs ht
    have hmodL : (s + t * M) % L = s % L := by
      have h0 : (t * M) % L = 0 :=
        Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hLM t)
      rw [Nat.add_mod, h0, add_zero, Nat.mod_mod]
    by_cases hmix : Paqbr91B3.MixedResidue91 part z L (s % L)
    · rw [hcntE_zero _ (by rwa [hmodL]), hcntE_zero _ hmix]
    · -- A part absent from the unmixed class.
      have habsent : ∃ γ : Fin p, ∀ ξ : I,
          (z ξ % ((L : ℕ) : ℤ)).toNat = s % L → part ξ ≠ γ := by
        by_contra hcon
        push Not at hcon
        obtain ⟨ξ1, hξ1res, hξ1part⟩ := hcon ⟨0, hp.pos⟩
        obtain ⟨ξ2, hξ2res, hξ2part⟩ := hcon ⟨1, hp.two_le⟩
        apply hmix
        refine ⟨ξ1, ξ2, hξ1res, hξ2res, ?_⟩
        intro h
        have h01 : (⟨0, hp.pos⟩ : Fin p) = ⟨1, hp.two_le⟩ :=
          hξ1part.symm.trans (h.trans hξ2part)
        have := congrArg Fin.val h01
        simp at this
      obtain ⟨γ, hγ⟩ := habsent
      have hγ0 : ∀ u : ℕ, u % L = s % L →
          Paqbr91B1.cntPart91 part z γ (q ^ e) u = 0 := by
        intro u hu
        rw [Paqbr91B1.cntPart91, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro ξ _ hξ
        exact hγ ξ (by rw [hresL ξ u hξ.2, hu]) hξ.1
      have hpart_eq : ∀ β : Fin p,
          Paqbr91B1.cntPart91 part z β (q ^ e) (s + t * M)
            = Paqbr91B1.cntPart91 part z β (q ^ e) s := by
        intro β
        have h := hkey β γ s t hs ht
        rw [hγ0 _ hmodL, hγ0 _ rfl] at h
        simp only [Nat.cast_zero, sub_zero] at h
        exact_mod_cast h
      rw [hcntE_eq _ (by rwa [hmodL]), hcntE_eq _ hmix,
        cnt_eq_sum_cntPart91, cnt_eq_sum_cntPart91]
      exact Finset.sum_congr rfl fun β _ => hpart_eq β
  -- Group the `E`-mask by residue mod `q^e`.
  have hgroup : ∑ ξ ∈ Finset.univ.filter (fun ξ =>
        ¬ Paqbr91B3.MixedResidue91 part z L
          ((z ξ % ((L : ℕ) : ℤ)).toNat)),
        ζ ^ (δ * z ξ)
      = ∑ t ∈ range (q ^ e), (cntE t : ℂ) * ζ ^ (δ * (t : ℤ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun ξ => (z ξ % ((q ^ e : ℕ) : ℤ)).toNat)
      (t := range (q ^ e))
      (fun ξ _ => Finset.mem_range.mpr (by
        have h1 : z ξ % ((q ^ e : ℕ) : ℤ)
            < ((q ^ e : ℕ) : ℤ) :=
          Int.emod_lt_of_pos _ (by exact_mod_cast hqepos)
        have h2 : (((z ξ % ((q ^ e : ℕ) : ℤ)).toNat : ℕ) : ℤ)
            = z ξ % ((q ^ e : ℕ) : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg _
            (by exact_mod_cast hqepos.ne'))
        omega))]
    apply Finset.sum_congr rfl
    intro t _
    have hterm : ∀ ξ ∈ (Finset.univ.filter (fun ξ =>
          ¬ Paqbr91B3.MixedResidue91 part z L
            ((z ξ % ((L : ℕ) : ℤ)).toNat))).filter
          (fun ξ => (z ξ % ((q ^ e : ℕ) : ℤ)).toNat = t),
        ζ ^ (δ * z ξ) = ζ ^ (δ * (t : ℤ)) := by
      intro ξ hξ
      have hres : (z ξ % ((q ^ e : ℕ) : ℤ)).toNat = t :=
        (Finset.mem_filter.mp hξ).2
      have hdecomp : z ξ = (t : ℤ)
          + ((q ^ e : ℕ) : ℤ) * (z ξ / ((q ^ e : ℕ) : ℤ)) := by
        have h1 : ((t : ℕ) : ℤ) = z ξ % ((q ^ e : ℕ) : ℤ) := by
          rw [← hres]
          exact Int.toNat_of_nonneg (Int.emod_nonneg _
            (by exact_mod_cast hqepos.ne'))
        have h2 := Int.ediv_mul_add_emod (z ξ) ((q ^ e : ℕ) : ℤ)
        rw [← h1] at h2
        linear_combination -h2
      have hexp : δ * z ξ = δ * (t : ℤ)
          + ((q ^ e : ℕ) : ℤ)
            * (δ * (z ξ / ((q ^ e : ℕ) : ℤ))) := by
        linear_combination δ * hdecomp
      have heq1 : ζ ^ (((q ^ e : ℕ) : ℤ)
            * (δ * (z ξ / ((q ^ e : ℕ) : ℤ)))) = 1 := by
        rw [_root_.zpow_mul, zpow_natCast, hζ.pow_eq_one,
          _root_.one_zpow]
      rw [hexp, zpow_add₀ hζ0, heq1, mul_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const,
      nsmul_eq_mul]
    congr 1
    rw [hcntE]
    simp only []
    congr 1
    rw [Finset.filter_filter]
  rw [hgroup]
  -- Lift geometric sum.
  have hqeM : q ^ e = M * q := by
    rw [hM, ← pow_succ, Nat.sub_add_cancel he1]
  have hωprim : IsPrimitiveRoot (ζ ^ (δ * (M : ℤ))) q := by
    have h1 : IsPrimitiveRoot (ζ ^ ((M : ℕ) : ℤ)) q := by
      have h2 := Paqbr88B1.isPrimitiveRoot_pow_q88 hq hζ
        (r := e - 1) (by omega)
      rw [show e - (e - 1) = 1 by omega, pow_one] at h2
      rw [zpow_natCast, hM]
      exact h2
    have h3 := Paqbr87B3.isPrimitiveRoot_zpow_of_not_dvd87
      hq h1 hδ
    rwa [← _root_.zpow_mul, mul_comm (M : ℤ) δ] at h3
  rw [hqeM, Paqbr82B1.sum_range_mul_top]
  apply Finset.sum_eq_zero
  intro s hs
  rw [Finset.mem_range] at hs
  have hinner : ∀ t ∈ range q,
      (cntE (s + t * M) : ℂ) * ζ ^ (δ * ((s + t * M : ℕ) : ℤ))
        = ((cntE s : ℂ) * ζ ^ (δ * (s : ℤ)))
          * (ζ ^ (δ * (M : ℤ))) ^ t := by
    intro t ht
    rw [Finset.mem_range] at ht
    rw [hcntE_lift s t hs ht]
    have hexp : δ * ((s + t * M : ℕ) : ℤ)
        = δ * (s : ℤ) + (δ * (M : ℤ)) * (t : ℤ) := by
      push_cast; ring
    have heq2 : ζ ^ ((δ * (M : ℤ)) * (t : ℤ))
        = (ζ ^ (δ * (M : ℤ))) ^ t := by
      rw [_root_.zpow_mul, zpow_natCast]
    rw [hexp, zpow_add₀ hζ0, heq2]
    ring
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum,
    hωprim.geom_sum_eq_zero hq.one_lt, mul_zero]

/- **B6 construction: Lemma 2.5 input data** (supplement
steps 5–7).  Under the family frame, least-coset data for
`i0`, `hfull`, and a relative unit `y ∈ supp w_j`,
`q ∤ y - x0`, the reduced projection on `Z_L`,
`L = q^{e-r}`, has a fixed row of A2 Lemma 2.5 shape
`ξ ↦ ζ^{(y-a)·res_L(ξ)} · aeval θ (f ξ)`, `a = x0 % q^r`,
`θ = ζ^{q^{e-r}}`, with `aeval θ (f ·)` depending only on
`res_L` and nonzero at some `ξ0` with `res_L ξ0 < L`.
This is `ũ = u_y` on the mixed classes `J`, `0` on `E`,
transported to the reduced model; see file header. -/
include hp hq hpq hω hωstar hζ part hw hP horth hH hr1 hre
  hx0 hwx0 hcoset in
theorem lemma25_input91 {j : Fin p} {y : ℕ}
    (hy : y < q ^ e) (hwy : 0 < w j y)
    (hunit : ¬ (q : ℤ) ∣ ((y : ℤ) - (x0 : ℤ)))
    (hfull : ∃ c : ℕ, c < q ^ e ∧ ∀ β : Fin p, ∃ ξ : I,
      part ξ = β ∧ z ξ ≡ (c : ℤ) [ZMOD ((q ^ e : ℕ) : ℤ)]) :
    ∃ (f : I → ℚ[X]) (ξ0 : I),
      (∀ ξ η : I,
        (z ξ % ((q ^ (e - r) : ℕ) : ℤ)).toNat
          = (z η % ((q ^ (e - r) : ℕ) : ℤ)).toNat →
        aeval (ζ ^ (q ^ (e - r))) (f ξ)
          = aeval (ζ ^ (q ^ (e - r))) (f η))
      ∧ Matrix.vecMul
          (fun ξ => 1
            * ζ ^ (((y : ℤ) - ((x0 % q ^ r : ℕ) : ℤ))
              * (((z ξ % ((q ^ (e - r) : ℕ) : ℤ)).toNat : ℕ)
                : ℤ))
            * aeval (ζ ^ (q ^ (e - r))) (f ξ))
          (Paqbr87B2.proj87B2 (ζ ^ (q ^ r)) z (q ^ (e - r))
            (Paqbr87B2.restrictWeight87B2 (x0 % q ^ r) (q ^ r)
              (w i0)))
        = (fun ξ => 1
            * ζ ^ (((y : ℤ) - ((x0 % q ^ r : ℕ) : ℤ))
              * (((z ξ % ((q ^ (e - r) : ℕ) : ℤ)).toNat : ℕ)
                : ℤ))
            * aeval (ζ ^ (q ^ (e - r))) (f ξ))
      ∧ aeval (ζ ^ (q ^ (e - r))) (f ξ0) ≠ 0
      ∧ (z ξ0 % ((q ^ (e - r) : ℕ) : ℤ)).toNat
          < q ^ (e - r) := by
  classical
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (pow_pos hq.pos e).ne'
  have hstar : star ζ = ζ⁻¹ :=
    star_eq_inv91 hζ (pow_pos hq.pos e).ne'
  have hσj : Paqbr87B2.total87B2 (q ^ e) (w j)
      = Paqbr87B2.total87B2 (q ^ e) (w i0) :=
    Paqbr91B3.totals_eq91 hp hq hpq hω hωstar hζ part hP
      horth hH hfull j i0
  set L : ℕ := q ^ (e - r) with hL
  set a : ℕ := x0 % q ^ r with ha
  set θ : ℂ := ζ ^ L with hθ
  have hLpos : 0 < L := pow_pos hq.pos _
  have hθ0 : θ ≠ 0 := pow_ne_zero _ hζ0
  have hLm : L * q ^ r = q ^ e := by
    rw [hL, ← pow_add, Nat.sub_add_cancel hre.le]
  have hθpow : θ ^ (q ^ r) = 1 := by
    rw [hθ, ← pow_mul, hLm]
    exact hζ.pow_eq_one
  set Jfin : Finset I := Finset.univ.filter (fun ξ =>
    Paqbr91B3.MixedResidue91 part z L
      ((z ξ % ((L : ℕ) : ℤ)).toNat)) with hJfin
  set ũ : I → ℂ := fun ξ =>
    if ξ ∈ Jfin then ζ ^ ((y : ℤ) * z ξ) else 0 with hũ
  set f : I → ℚ[X] := fun ξ =>
    if Paqbr91B3.MixedResidue91 part z L
        ((z ξ % ((L : ℕ) : ℤ)).toNat)
    then X ^ ((((y : ℤ) - (a : ℤ))
        * (z ξ / ((L : ℕ) : ℤ))) % ((q ^ r : ℕ) : ℤ)).toNat
    else 0 with hf
  -- The coefficient `b_ξ = aeval θ (f ξ)` in closed form.
  have hb : ∀ ξ : I, aeval θ (f ξ)
      = if Paqbr91B3.MixedResidue91 part z L
            ((z ξ % ((L : ℕ) : ℤ)).toNat)
        then θ ^ (((y : ℤ) - (a : ℤ))
          * (z ξ / ((L : ℕ) : ℤ)))
        else 0 := by
    intro ξ
    by_cases hmix : Paqbr91B3.MixedResidue91 part z L
        ((z ξ % ((L : ℕ) : ℤ)).toNat)
    · rw [ite_eq_left hmix]
      simp only [hf, ite_eq_left hmix]
      show aeval θ (X ^ ((((y : ℤ) - (a : ℤ))
          * (z ξ / ((L : ℕ) : ℤ))) % ((q ^ r : ℕ) : ℤ)).toNat)
        = θ ^ (((y : ℤ) - (a : ℤ)) * (z ξ / ((L : ℕ) : ℤ)))
      rw [map_pow, aeval_X, ← zpow_natCast]
      set m : ℤ := ((y : ℤ) - (a : ℤ))
        * (z ξ / ((L : ℕ) : ℤ)) with hm
      have hcast : (((m % ((q ^ r : ℕ) : ℤ)).toNat : ℕ) : ℤ)
          = m % ((q ^ r : ℕ) : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _
          (by exact_mod_cast (pow_pos hq.pos r).ne'))
      rw [hcast]
      have hdecomp : m = m % ((q ^ r : ℕ) : ℤ)
          + ((q ^ r : ℕ) : ℤ) * (m / ((q ^ r : ℕ) : ℤ)) := by
        have h := Int.ediv_mul_add_emod m ((q ^ r : ℕ) : ℤ)
        linear_combination -h
      conv_rhs => rw [hdecomp]
      rw [zpow_add₀ hθ0, _root_.zpow_mul, zpow_natCast,
        hθpow, _root_.one_zpow, mul_one]
    · rw [ite_eq_right hmix]
      simp [hf, hmix]
  -- `b` depends only on the residue mod `L`.
  have hbdep : ∀ ξ η : I,
      (z ξ % ((L : ℕ) : ℤ)).toNat
        = (z η % ((L : ℕ) : ℤ)).toNat →
      aeval θ (f ξ) = aeval θ (f η) := by
    intro ξ η hres
    rw [hb ξ, hb η]
    by_cases hmix : Paqbr91B3.MixedResidue91 part z L
        ((z ξ % ((L : ℕ) : ℤ)).toNat)
    · have hmixη : Paqbr91B3.MixedResidue91 part z L
          ((z η % ((L : ℕ) : ℤ)).toNat) := hres ▸ hmix
      rw [ite_eq_left hmix, ite_eq_left hmixη]
      have hfull' : ((q ^ e : ℕ) : ℤ) ∣ z ξ - z η :=
        fullFreq_const_mixed91 hp hq hpq hω hωstar hζ part hw
          hP horth hH hr1 hre hcoset hy hwy hunit hσj hres hmix
      -- `q^r ∣ (y-a)(k_ξ - k_η)`, so the `θ`-powers agree.
      have hdecomp : ∀ τ : I, z τ
          = ((z τ % ((L : ℕ) : ℤ)).toNat : ℤ)
            + ((L : ℕ) : ℤ) * (z τ / ((L : ℕ) : ℤ)) := by
        intro τ
        have h1 : (((z τ % ((L : ℕ) : ℤ)).toNat : ℕ) : ℤ)
            = z τ % ((L : ℕ) : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg _
            (by exact_mod_cast hLpos.ne'))
        have h2 := Int.ediv_mul_add_emod (z τ) ((L : ℕ) : ℤ)
        rw [← h1] at h2
        linear_combination -h2
      have hLk : ((L : ℕ) : ℤ)
            * (z ξ / ((L : ℕ) : ℤ) - z η / ((L : ℕ) : ℤ))
          = z ξ - z η := by
        have hξ := hdecomp ξ
        have hη := hdecomp η
        rw [hres] at hξ
        linear_combination hη - hξ
      have hqr : ((q ^ r : ℕ) : ℤ)
          ∣ z ξ / ((L : ℕ) : ℤ) - z η / ((L : ℕ) : ℤ) := by
        have h1 : ((L : ℕ) : ℤ) * ((q ^ r : ℕ) : ℤ)
            ∣ ((L : ℕ) : ℤ)
              * (z ξ / ((L : ℕ) : ℤ)
                - z η / ((L : ℕ) : ℤ)) := by
          rw [hLk]
          have h2 : ((L * q ^ r : ℕ) : ℤ) ∣ z ξ - z η := by
            rwa [hLm] 
          push_cast at h2
          exact h2
        exact (mul_dvd_mul_iff_left
          (by exact_mod_cast hLpos.ne' :
            ((L : ℕ) : ℤ) ≠ 0)).mp h1
      obtain ⟨t, ht⟩ := hqr
      have hexp : ((y : ℤ) - (a : ℤ))
            * (z ξ / ((L : ℕ) : ℤ))
          = ((y : ℤ) - (a : ℤ)) * (z η / ((L : ℕ) : ℤ))
            + ((q ^ r : ℕ) : ℤ)
              * (((y : ℤ) - (a : ℤ)) * t) := by
        linear_combination ((y : ℤ) - (a : ℤ)) * ht
      have heq1 : θ ^ (((q ^ r : ℕ) : ℤ)
            * (((y : ℤ) - (a : ℤ)) * t)) = 1 := by
        rw [_root_.zpow_mul, zpow_natCast, hθpow,
          _root_.one_zpow]
      rw [hexp, zpow_add₀ hθ0, heq1, mul_one]
    · have hmixη : ¬ Paqbr91B3.MixedResidue91 part z L
          ((z η % ((L : ℕ) : ℤ)).toNat) :=
        fun h => hmix (hres.symm ▸ h)
      rw [ite_eq_right hmix, ite_eq_right hmixη]
  -- `ũ` is fixed by `P_{i0}` (compression on `J`).
  have hũfix : Matrix.vecMul ũ
        (Paqbr87B2.proj87B2 ζ z (q ^ e) (w i0)) = ũ := by
    refine Paqbr91A1.fixed_of_compression91 (hP i0).1
      (hP i0).2 (J := Jfin) ?_ ?_
    · intro ξ hξ
      simp [hũ, hξ]
    · intro κ hκ
      have hκmix : Paqbr91B3.MixedResidue91 part z L
          ((z κ % ((L : ℕ) : ℤ)).toNat) :=
        (Finset.mem_filter.mp hκ).2
      have htotal : ∑ ξ : I, ζ ^ ((y : ℤ) * z ξ)
            * Paqbr87B2.proj87B2 ζ z (q ^ e) (w i0) ξ κ
          = ζ ^ ((y : ℤ) * z κ) := by
        have h1 : ∀ ξ : I, ζ ^ ((y : ℤ) * z ξ)
              * Paqbr87B2.proj87B2 ζ z (q ^ e) (w i0) ξ κ
            = ζ ^ ((y : ℤ) * z ξ)
              * Paqbr87B2.proj87B2 ζ z (q ^ e) (w j) ξ κ := by
          intro ξ
          rw [columns_agree_mixed91 hp hq hpq hω hωstar hζ
            part hw hP horth hH hre hcoset hσj hκmix ξ]
        rw [Finset.sum_congr rfl (fun ξ _ => h1 ξ)]
        have h := congrFun (Paqbr89B2.row_fixed_proj89 hζ0
          hstar z (w j) (hw j) (hP j).2 hy hwy.ne') κ
        simpa [Matrix.vecMul, dotProduct,
          Paqbr87B2.row87B2] using h
      have hE : ∑ ξ ∈ Finset.univ.filter (fun ξ =>
            ¬ Paqbr91B3.MixedResidue91 part z L
              ((z ξ % ((L : ℕ) : ℤ)).toNat)),
            ζ ^ ((y : ℤ) * z ξ)
              * Paqbr87B2.proj87B2 ζ z (q ^ e) (w i0) ξ κ
          = 0 := by
        have hexpand : ∀ ξ : I, ζ ^ ((y : ℤ) * z ξ)
              * Paqbr87B2.proj87B2 ζ z (q ^ e) (w i0) ξ κ
            = ∑ x ∈ range (q ^ e),
                ((w i0 x : ℂ) * ζ ^ ((x : ℤ) * z κ))
                  * ζ ^ (((y : ℤ) - (x : ℤ)) * z ξ) := by
          intro ξ
          rw [Paqbr87B2.proj87B2_apply, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          have hexp : (y : ℤ) * z ξ + (x : ℤ) * (z κ - z ξ)
              = (x : ℤ) * z κ + ((y : ℤ) - (x : ℤ)) * z ξ := by
            ring
          calc ζ ^ ((y : ℤ) * z ξ)
                * ((w i0 x : ℂ) * ζ ^ ((x : ℤ) * (z κ - z ξ)))
              = (w i0 x : ℂ)
                * (ζ ^ ((y : ℤ) * z ξ)
                  * ζ ^ ((x : ℤ) * (z κ - z ξ))) := by ring
            _ = (w i0 x : ℂ)
                * ζ ^ ((x : ℤ) * z κ
                  + ((y : ℤ) - (x : ℤ)) * z ξ) := by
                rw [← zpow_add₀ hζ0, hexp]
            _ = ((w i0 x : ℂ) * ζ ^ ((x : ℤ) * z κ))
                * ζ ^ (((y : ℤ) - (x : ℤ)) * z ξ) := by
                rw [zpow_add₀ hζ0]; ring
        rw [Finset.sum_congr rfl (fun ξ _ => hexpand ξ),
          Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro x hx
        rw [Finset.mem_range] at hx
        by_cases hw0 : w i0 x = 0
        · simp [hw0]
        · have hwx : 0 < w i0 x :=
            lt_of_le_of_ne (hw i0 x) (Ne.symm hw0)
          have hunitx : ¬ (q : ℤ) ∣ (y : ℤ) - (x : ℤ) := by
            intro h
            apply hunit
            have hmod : x % q ^ r = x0 % q ^ r :=
              hcoset x hx hwx
            have hdvd : (q : ℤ) ∣ (x : ℤ) - (x0 : ℤ) :=
              dvd_trans
                (by exact_mod_cast
                  dvd_pow_self q (by omega : r ≠ 0))
                (Paqbr88B1.dvd_sub_of_mod_eq88 hmod)
            have hsum : (y : ℤ) - (x0 : ℤ)
                = ((y : ℤ) - (x : ℤ)) + ((x : ℤ) - (x0 : ℤ)) := by
              ring
            rw [hsum]
            exact Int.dvd_add h hdvd
          rw [← Finset.mul_sum,
            emask_eq_zero91 hp hq hpq hω hωstar hζ part hw hP
              horth hr1 hre hx0 hwx0 hcoset hy hwy hunit
              hunitx, mul_zero]
      have hsplit := Finset.sum_filter_add_sum_filter_not
        Finset.univ
        (fun ξ => Paqbr91B3.MixedResidue91 part z L
          ((z ξ % ((L : ℕ) : ℤ)).toNat))
        (fun ξ => ζ ^ ((y : ℤ) * z ξ)
          * Paqbr87B2.proj87B2 ζ z (q ^ e) (w i0) ξ κ)
      have hJ : ∑ ξ ∈ Jfin, ũ ξ
            * Paqbr87B2.proj87B2 ζ z (q ^ e) (w i0) ξ κ
          = ζ ^ ((y : ℤ) * z κ) := by
        have h1 : ∑ ξ ∈ Jfin, ũ ξ
              * Paqbr87B2.proj87B2 ζ z (q ^ e) (w i0) ξ κ
            = ∑ ξ ∈ Jfin, ζ ^ ((y : ℤ) * z ξ)
              * Paqbr87B2.proj87B2 ζ z (q ^ e) (w i0) ξ κ := by
          apply Finset.sum_congr rfl
          intro ξ hξ
          simp [hũ, hξ]
        rw [h1]
        have h2 : (∑ ξ ∈ Jfin, ζ ^ ((y : ℤ) * z ξ)
              * Paqbr87B2.proj87B2 ζ z (q ^ e) (w i0) ξ κ)
            + ∑ ξ ∈ Finset.univ.filter (fun ξ =>
                ¬ Paqbr91B3.MixedResidue91 part z L
                  ((z ξ % ((L : ℕ) : ℤ)).toNat)),
                ζ ^ ((y : ℤ) * z ξ)
                  * Paqbr87B2.proj87B2 ζ z (q ^ e) (w i0) ξ κ
            = ζ ^ ((y : ℤ) * z κ) := by
          rw [← htotal]
          exact hsplit
        rw [hE, add_zero] at h2
        exact h2
      rw [hJ]
      simp [hũ, hκ]
  -- Row form equals `ũ_ξ ζ^{-a z_ξ}`.
  have hrow_eq : ∀ ξ : I, 1
        * ζ ^ (((y : ℤ) - (a : ℤ))
          * (((z ξ % ((L : ℕ) : ℤ)).toNat : ℕ) : ℤ))
        * aeval θ (f ξ)
      = ũ ξ * ζ ^ (-((a : ℤ) * z ξ)) := by
    intro ξ
    by_cases hmix : Paqbr91B3.MixedResidue91 part z L
        ((z ξ % ((L : ℕ) : ℤ)).toNat)
    · have hξJ : ξ ∈ Jfin :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ ξ, hmix⟩
      rw [hb ξ, ite_eq_left hmix]
      have hθeq : θ ^ (((y : ℤ) - (a : ℤ))
            * (z ξ / ((L : ℕ) : ℤ)))
          = ζ ^ (((L : ℕ) : ℤ)
            * (((y : ℤ) - (a : ℤ))
              * (z ξ / ((L : ℕ) : ℤ)))) := by
        rw [hθ, ← zpow_natCast, ← _root_.zpow_mul]
      have hdecomp : z ξ
          = ((z ξ % ((L : ℕ) : ℤ)).toNat : ℤ)
            + ((L : ℕ) : ℤ) * (z ξ / ((L : ℕ) : ℤ)) := by
        have h1 : (((z ξ % ((L : ℕ) : ℤ)).toNat : ℕ) : ℤ)
            = z ξ % ((L : ℕ) : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg _
            (by exact_mod_cast hLpos.ne'))
        have h2 := Int.ediv_mul_add_emod (z ξ) ((L : ℕ) : ℤ)
        rw [← h1] at h2
        linear_combination -h2
      have hLHS : 1 * ζ ^ (((y : ℤ) - (a : ℤ))
            * (((z ξ % ((L : ℕ) : ℤ)).toNat : ℕ) : ℤ))
          * θ ^ (((y : ℤ) - (a : ℤ))
            * (z ξ / ((L : ℕ) : ℤ)))
          = ζ ^ (((y : ℤ) - (a : ℤ)) * z ξ) := by
        rw [hθeq, one_mul, ← zpow_add₀ hζ0]
        congr 1
        linear_combination (-((y : ℤ) - (a : ℤ))) * hdecomp
      have hRHS : ũ ξ * ζ ^ (-((a : ℤ) * z ξ))
          = ζ ^ (((y : ℤ) - (a : ℤ)) * z ξ) := by
        simp only [hũ, ite_eq_left hξJ]
        rw [← zpow_add₀ hζ0]
        congr 1
        ring
      rw [hLHS, hRHS]
    · have hξJ : ξ ∉ Jfin := by
        intro h
        exact hmix (Finset.mem_filter.mp h).2
      rw [hb ξ, ite_eq_right hmix]
      simp [hũ, hξJ]
  -- Gauge transport to the reduced projection.
  have hentry_red : ∀ ξ κ : I,
      Paqbr87B2.proj87B2 ζ z (q ^ e) (w i0) ξ κ
        = ζ ^ ((a : ℤ) * (z κ - z ξ))
          * Paqbr87B2.proj87B2 (ζ ^ (q ^ r)) z L
            (Paqbr87B2.restrictWeight87B2 a (q ^ r) (w i0))
            ξ κ := by
    intro ξ κ
    rw [Paqbr87B2.proj87B2_apply, Paqbr87B2.proj87B2_apply,
      ← hLm,
      Paqbr87B2.sum_coset87B2 (Nat.mod_lt _ (pow_pos hq.pos r))
        (pow_pos hq.pos r)
        (fun x => (w i0 x : ℂ)
          * ζ ^ ((x : ℤ) * (z κ - z ξ)))
        (fun x hx hnot => by
          rw [supp_coset91 hq hw hre hcoset x hx hnot]
          simp),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    have hexp : (((a + q ^ r * t : ℕ)) : ℤ) * (z κ - z ξ)
        = (a : ℤ) * (z κ - z ξ)
          + ((q ^ r : ℕ) : ℤ) * ((t : ℤ) * (z κ - z ξ)) := by
      push_cast
      ring
    have hpow : (ζ ^ (q ^ r)) ^ ((t : ℤ) * (z κ - z ξ))
        = ζ ^ (((q ^ r : ℕ) : ℤ) * ((t : ℤ) * (z κ - z ξ))) := by
      rw [← zpow_natCast, ← _root_.zpow_mul]
    rw [hexp, zpow_add₀ hζ0, ← hpow]
    simp only [Paqbr87B2.restrictWeight87B2]
    ring
  have hfix : Matrix.vecMul
        (fun ξ => 1 * ζ ^ (((y : ℤ) - (a : ℤ))
            * (((z ξ % ((L : ℕ) : ℤ)).toNat : ℕ) : ℤ))
          * aeval θ (f ξ))
        (Paqbr87B2.proj87B2 (ζ ^ (q ^ r)) z L
          (Paqbr87B2.restrictWeight87B2 a (q ^ r) (w i0)))
      = fun ξ => 1 * ζ ^ (((y : ℤ) - (a : ℤ))
            * (((z ξ % ((L : ℕ) : ℤ)).toNat : ℕ) : ℤ))
          * aeval θ (f ξ) := by
    funext κ
    have hclaim : ζ ^ ((a : ℤ) * z κ)
          * Matrix.vecMul
            (fun ξ => 1 * ζ ^ (((y : ℤ) - (a : ℤ))
                * (((z ξ % ((L : ℕ) : ℤ)).toNat : ℕ) : ℤ))
              * aeval θ (f ξ))
            (Paqbr87B2.proj87B2 (ζ ^ (q ^ r)) z L
              (Paqbr87B2.restrictWeight87B2 a (q ^ r) (w i0))) κ
        = ũ κ := by
      have h1 : Matrix.vecMul
            (fun ξ => 1 * ζ ^ (((y : ℤ) - (a : ℤ))
                * (((z ξ % ((L : ℕ) : ℤ)).toNat : ℕ) : ℤ))
              * aeval θ (f ξ))
            (Paqbr87B2.proj87B2 (ζ ^ (q ^ r)) z L
              (Paqbr87B2.restrictWeight87B2 a (q ^ r) (w i0))) κ
          = ∑ ξ : I, (ũ ξ * ζ ^ (-((a : ℤ) * z ξ)))
            * Paqbr87B2.proj87B2 (ζ ^ (q ^ r)) z L
              (Paqbr87B2.restrictWeight87B2 a (q ^ r) (w i0))
              ξ κ := by
        simp only [Matrix.vecMul, dotProduct]
        exact Finset.sum_congr rfl fun ξ _ => by rw [hrow_eq ξ]
      rw [h1, Finset.mul_sum]
      have h2 : ∀ ξ : I, ζ ^ ((a : ℤ) * z κ)
            * ((ũ ξ * ζ ^ (-((a : ℤ) * z ξ)))
              * Paqbr87B2.proj87B2 (ζ ^ (q ^ r)) z L
                (Paqbr87B2.restrictWeight87B2 a (q ^ r) (w i0))
                ξ κ)
          = ũ ξ * Paqbr87B2.proj87B2 ζ z (q ^ e) (w i0) ξ κ := by
        intro ξ
        rw [hentry_red ξ κ]
        have hexp : ζ ^ ((a : ℤ) * z κ)
              * ζ ^ (-((a : ℤ) * z ξ))
            = ζ ^ ((a : ℤ) * (z κ - z ξ)) := by
          rw [← zpow_add₀ hζ0]
          congr 1
          ring
        calc ζ ^ ((a : ℤ) * z κ)
              * ((ũ ξ * ζ ^ (-((a : ℤ) * z ξ)))
                * Paqbr87B2.proj87B2 (ζ ^ (q ^ r)) z L
                  (Paqbr87B2.restrictWeight87B2 a (q ^ r)
                    (w i0)) ξ κ)
            = ũ ξ * ((ζ ^ ((a : ℤ) * z κ)
                * ζ ^ (-((a : ℤ) * z ξ)))
              * Paqbr87B2.proj87B2 (ζ ^ (q ^ r)) z L
                (Paqbr87B2.restrictWeight87B2 a (q ^ r)
                  (w i0)) ξ κ) := by ring
          _ = ũ ξ * (ζ ^ ((a : ℤ) * (z κ - z ξ))
              * Paqbr87B2.proj87B2 (ζ ^ (q ^ r)) z L
                (Paqbr87B2.restrictWeight87B2 a (q ^ r)
                  (w i0)) ξ κ) := by rw [hexp]
      rw [Finset.sum_congr rfl (fun ξ _ => h2 ξ)]
      have h3 := congrFun hũfix κ
      simpa [Matrix.vecMul, dotProduct] using h3
    have h4 : Matrix.vecMul
          (fun ξ => 1 * ζ ^ (((y : ℤ) - (a : ℤ))
              * (((z ξ % ((L : ℕ) : ℤ)).toNat : ℕ) : ℤ))
            * aeval θ (f ξ))
          (Paqbr87B2.proj87B2 (ζ ^ (q ^ r)) z L
            (Paqbr87B2.restrictWeight87B2 a (q ^ r) (w i0))) κ
        = ζ ^ (-((a : ℤ) * z κ)) * ũ κ := by
      have h5 := congrArg (ζ ^ (-((a : ℤ) * z κ)) * ·) hclaim
      rw [← mul_assoc, ← zpow_add₀ hζ0] at h5
      simp only [neg_add_cancel, zpow_zero, one_mul] at h5
      simpa using h5
    rw [h4, hrow_eq κ, mul_comm]
  -- A mixed index with nonzero coefficient.
  obtain ⟨s, hsL, ξ1, ξ2, hξ1res, hξ2res, hξ12⟩ :=
    Paqbr91B3.mixed_nonempty91 hp hq hre.le part hfull
  refine ⟨f, ξ1, hbdep, hfix, ?_, ?_⟩
  · rw [hb ξ1, ite_eq_left ⟨ξ1, ξ2, rfl, hξ2res.trans hξ1res.symm, hξ12⟩]
    exact zpow_ne_zero _ hθ0
  · rw [hξ1res]
    exact hsL

/- **B6+B7: B3's `h25` conclusion from Lemma 2.5 saturation
for the constructed row.**  The literal hypothesis `h25sat`
is Lemma 2.5's conclusion specialised to this reduced
model and row shape (supplied by F1's unconditional Lemma
2.5, A2 `lemma25_fixed_row91` with `hstep` discharged, at
`η₀ = ζ`, `e := r`, `k := e - r`, `a₀ := y - a`,
`θ = ζ^{q^{e-r}}`); it is strictly more specific than B3's
`h25`, which quantified over all least-coset data.  The
least-coset side conditions `_hnotnext`, `_hmask`, `_hdis`
are B3's `h25` antecedents, kept for interface fidelity;
the construction needs only `1 ≤ r < e`, the coset, `hfull`
and the relative unit `y`. -/
include hp hq hpq hω hωstar hζ part hw hP horth hH hr1 hre
  hx0 hwx0 hcoset in
theorem h25_of_sat91 {j : Fin p} {y : ℕ}
    (hy : y < q ^ e) (hwy : 0 < w j y)
    (hunit : ¬ (q : ℤ) ∣ ((y : ℤ) - (x0 : ℤ)))
    (hfull : ∃ c : ℕ, c < q ^ e ∧ ∀ β : Fin p, ∃ ξ : I,
      part ξ = β ∧ z ξ ≡ (c : ℤ) [ZMOD ((q ^ e : ℕ) : ℤ)])
    (_hnotnext : ¬ Paqbr88B1.InCoset88 (q ^ (r + 1)) x0
      (q ^ e) (w i0))
    (_hmask : Paqbr88B1.mask88 ζ z ((q ^ r : ℕ) : ℤ) = 0)
    (_hdis : ∃ x y' : ℕ, x < q ^ e ∧ 0 < w i0 x
      ∧ y' < q ^ e ∧ 0 < w i0 y'
      ∧ ¬ Paqbr87B2.compSupp87B2 ζ z (q ^ e) (w i0) x y')
    (h25sat : ∀ f : I → ℚ[X],
      (∀ ξ η : I,
        (z ξ % ((q ^ (e - r) : ℕ) : ℤ)).toNat
          = (z η % ((q ^ (e - r) : ℕ) : ℤ)).toNat →
        aeval (ζ ^ (q ^ (e - r))) (f ξ)
          = aeval (ζ ^ (q ^ (e - r))) (f η)) →
      Matrix.vecMul
          (fun ξ => 1
            * ζ ^ (((y : ℤ) - ((x0 % q ^ r : ℕ) : ℤ))
              * (((z ξ % ((q ^ (e - r) : ℕ) : ℤ)).toNat : ℕ)
                : ℤ))
            * aeval (ζ ^ (q ^ (e - r))) (f ξ))
          (Paqbr87B2.proj87B2 (ζ ^ (q ^ r)) z (q ^ (e - r))
            (Paqbr87B2.restrictWeight87B2 (x0 % q ^ r) (q ^ r)
              (w i0)))
        = (fun ξ => 1
            * ζ ^ (((y : ℤ) - ((x0 % q ^ r : ℕ) : ℤ))
              * (((z ξ % ((q ^ (e - r) : ℕ) : ℤ)).toNat : ℕ)
                : ℤ))
            * aeval (ζ ^ (q ^ (e - r))) (f ξ)) →
      ∀ ξ : I, aeval (ζ ^ (q ^ (e - r))) (f ξ) ≠ 0 →
        (Paqbr87B2.cnt87B2 z (q ^ (e - r))
            ((z ξ % ((q ^ (e - r) : ℕ) : ℤ)).toNat) : ℚ)
          * Paqbr87B2.total87B2 (q ^ (e - r))
              (Paqbr87B2.restrictWeight87B2 (x0 % q ^ r)
                (q ^ r) (w i0)) = 1) :
    ∃ a' : ℕ, a' < q ^ (e - r)
      ∧ (Paqbr87B2.cnt87B2 z (q ^ (e - r)) a' : ℚ)
        * Paqbr87B2.total87B2 (q ^ (e - r))
            (Paqbr87B2.restrictWeight87B2 (x0 % q ^ r)
              (q ^ r) (w i0)) = 1 := by
  obtain ⟨f, ξ0, hbdep, hfix, hb0, hreslt⟩ :=
    lemma25_input91 hp hq hpq hω hωstar hζ part hw hP horth
      hH hr1 hre hx0 hwx0 hcoset hy hwy hunit hfull
  exact ⟨(z ξ0 % ((q ^ (e - r) : ℕ) : ℤ)).toNat, hreslt,
    h25sat f hbdep hfix ξ0 hb0⟩

end B6

/-! ## Regression: concrete family at `p = 2, q = 3, e = 2` -/

/-- Regression (true calls): `I = Fin 2`, `part = id`,
`z ≡ 0`, `w_0 = (1/4)δ_0 + (1/4)δ_3`, `w_1 = (1/2)δ_1`, so
`P_i = (1/2)J`, `H_β = [1]`, `hfull` at `c = 0`.  For
`i0 = 0`, `x0 = 0`, `r = 1` (support in `0 mod 3`, not in
one class mod `9`), relative unit `y = 1 ∈ supp w_1`:
`lemma25_input91` produces Lemma 2.5 data with a nonzero
coefficient at residue `< 3`; and lift counts of part `0`
differ (`cntPart` at `3` is `0`, at `0` is `1`), so
`maskNZ_full_of_count_ne91` gives `mask88 ζ z 1 ≠ 0`. -/
theorem regression91 :
    ∃ ζ : ℂ, IsPrimitiveRoot ζ (3 ^ 2)
      ∧ (∃ (f : Fin 2 → ℚ[X]) (ξ0 : Fin 2),
          aeval (ζ ^ (3 ^ (2 - 1))) (f ξ0) ≠ 0
          ∧ ((fun _ : Fin 2 => (0 : ℤ)) ξ0
              % ((3 ^ (2 - 1) : ℕ) : ℤ)).toNat < 3 ^ (2 - 1))
      ∧ Paqbr88B1.mask88 ζ (fun _ : Fin 2 => (0 : ℤ)) 1 ≠ 0 := by
  classical
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ (3 ^ 2) :=
    ⟨_, Complex.isPrimitiveRoot_exp _ (by norm_num)⟩
  refine ⟨ζ, hζ, ?_, ?_⟩
  · have hω : IsPrimitiveRoot (-1 : ℂ) 2 := by
      refine ⟨by norm_num, ?_⟩
      intro l hl
      by_contra hcon
      have hodd : Odd l := Nat.not_even_iff_odd.mp
        (fun hev => hcon (even_iff_two_dvd.mp hev))
      rw [hodd.neg_one_pow] at hl
      norm_num at hl
    have hωstar : starRingEnd ℂ (-1 : ℂ) = (-1 : ℂ)⁻¹ := by
      simp
    set w : Fin 2 → ℕ → ℚ := fun i x =>
      if i = 0 then (if x = 0 ∨ x = 3 then (1 : ℚ) / 4 else 0)
      else (if x = 1 then (1 : ℚ) / 2 else 0) with hw_def
    have hw : ∀ i x, 0 ≤ w i x := by
      intro i x
      simp only [hw_def]
      split_ifs <;> norm_num
    have hentry : ∀ (i : Fin 2) (ξ η : Fin 2),
        Paqbr87B2.proj87B2 ζ (fun _ : Fin 2 => (0 : ℤ)) (3 ^ 2)
            (w i) ξ η = 1 / 2 := by
      intro i ξ η
      fin_cases i <;>
        simp [Paqbr87B2.proj87B2_apply, hw_def,
          Finset.sum_range_succ] ; norm_num
    have hentry9 : ∀ (i : Fin 2) (ξ η : Fin 2),
        Paqbr87B2.proj87B2 ζ (fun _ : Fin 2 => (0 : ℤ)) 9
            (w i) ξ η = 1 / 2 :=
      fun i ξ η => hentry i ξ η
    have hP : ∀ i, Paqbr87B3.IsProj87
        (Paqbr87B2.proj87B2 ζ (fun _ : Fin 2 => (0 : ℤ))
          (3 ^ 2) (w i)) := by
      intro i
      constructor
      · ext ξ η
        simp only [Matrix.conjTranspose_apply]
        rw [hentry i η ξ, hentry i ξ η]
        norm_num
      · ext ξ η
        rw [Matrix.mul_apply]
        simp only [Fin.sum_univ_two]
        rw [hentry i ξ 0, hentry i 0 η, hentry i ξ 1,
          hentry i 1 η, hentry i ξ η]
        norm_num
    have horth : ∀ i j : Fin 2, i ≠ j →
        Paqbr87B3.conjPhase87
            (Paqbr87B3.omegaPhase87 (-1 : ℂ) i id)
            (Paqbr87B2.proj87B2 ζ (fun _ : Fin 2 => (0 : ℤ))
              (3 ^ 2) (w i))
          * Paqbr87B3.conjPhase87
              (Paqbr87B3.omegaPhase87 (-1 : ℂ) j id)
              (Paqbr87B2.proj87B2 ζ (fun _ : Fin 2 => (0 : ℤ))
                (3 ^ 2) (w j)) = 0 := by
      intro i j hij
      ext ξ η
      fin_cases i <;> fin_cases j <;> simp at hij
      · fin_cases ξ <;> fin_cases η <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two,
            Paqbr87B3.omegaConj_entry87 (by norm_num : (-1 : ℂ) ≠ 0)
              hωstar, hentry9]
      · fin_cases ξ <;> fin_cases η <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two,
            Paqbr87B3.omegaConj_entry87 (by norm_num : (-1 : ℂ) ≠ 0)
              hωstar, hentry9]
    have hH : ∀ β : Fin 2, Paqbr87B3.IsProj87
        (Paqbr87B3.block87 id β
          (∑ i, Paqbr87B2.proj87B2 ζ (fun _ : Fin 2 => (0 : ℤ))
            (3 ^ 2) (w i))) := by
      intro β
      have hblock : ∀ ξ η : {ξ : Fin 2 // id ξ = β},
          Paqbr87B3.block87 id β
            (∑ i, Paqbr87B2.proj87B2 ζ
              (fun _ : Fin 2 => (0 : ℤ)) (3 ^ 2) (w i)) ξ η
            = 1 := by
        intro ξ η
        simp only [Paqbr87B3.block87_apply, Fin.sum_univ_two,
          Matrix.add_apply]
        rw [hentry 0 ξ.1 η.1, hentry 1 ξ.1 η.1]
        norm_num
      constructor
      · ext ξ η
        simp only [Matrix.conjTranspose_apply, hblock]
        norm_num
      · ext ξ η
        rw [Matrix.mul_apply, Finset.sum_eq_single ξ]
        · simp only [hblock]
          norm_num
        · intro κ _ hκ
          exact absurd (Subtype.ext (by
            have h1 : κ.1 = β := κ.2
            have h2 : ξ.1 = β := ξ.2
            rw [h1, h2])) hκ
        · intro h
          exact absurd (Finset.mem_univ ξ) h
    have hfull : ∃ c : ℕ, c < 3 ^ 2 ∧ ∀ β : Fin 2,
        ∃ ξ : Fin 2, id ξ = β
          ∧ (fun _ : Fin 2 => (0 : ℤ)) ξ
            ≡ (c : ℤ) [ZMOD ((3 ^ 2 : ℕ) : ℤ)] :=
      ⟨0, by norm_num, fun β => ⟨β, rfl, by simp⟩⟩
    have hcoset : Paqbr88B1.InCoset88 (3 ^ 1) 0 (3 ^ 2)
        (w 0) := by
      intro x hx hwx
      have hx9 : x < 9 := hx
      interval_cases x <;> simp [hw_def] at hwx ⊢
    obtain ⟨f, ξ0, _hbdep, _hfix, hb0, hreslt⟩ :=
      lemma25_input91 (i0 := 0) (x0 := 0) (r := 1) (j := 1) (y := 1) (by norm_num) (by norm_num) (by norm_num)
        hω hωstar hζ id hw hP horth hH (by norm_num)
        (by norm_num) (by norm_num) (by norm_num [hw_def])
        hcoset (by norm_num) (by norm_num [hw_def])
        (by decide) hfull
    exact ⟨f, ξ0, hb0, hreslt⟩
  · -- Joint supply: lift counts of part `0` differ.
    have hω : IsPrimitiveRoot (-1 : ℂ) 2 := by
      refine ⟨by norm_num, ?_⟩
      intro l hl
      by_contra hcon
      have hodd : Odd l := Nat.not_even_iff_odd.mp
        (fun hev => hcon (even_iff_two_dvd.mp hev))
      rw [hodd.neg_one_pow] at hl
      norm_num at hl
    have hωstar : starRingEnd ℂ (-1 : ℂ) = (-1 : ℂ)⁻¹ := by
      simp
    set w : Fin 2 → ℕ → ℚ := fun i x =>
      if i = 0 then (if x = 0 ∨ x = 3 then (1 : ℚ) / 4 else 0)
      else (if x = 1 then (1 : ℚ) / 2 else 0) with hw_def
    have hw : ∀ i x, 0 ≤ w i x := by
      intro i x
      simp only [hw_def]
      split_ifs <;> norm_num
    have hentry : ∀ (i : Fin 2) (ξ η : Fin 2),
        Paqbr87B2.proj87B2 ζ (fun _ : Fin 2 => (0 : ℤ)) (3 ^ 2)
            (w i) ξ η = 1 / 2 := by
      intro i ξ η
      fin_cases i <;>
        simp [Paqbr87B2.proj87B2_apply, hw_def,
          Finset.sum_range_succ] ; norm_num
    have hentry9 : ∀ (i : Fin 2) (ξ η : Fin 2),
        Paqbr87B2.proj87B2 ζ (fun _ : Fin 2 => (0 : ℤ)) 9
            (w i) ξ η = 1 / 2 :=
      fun i ξ η => hentry i ξ η
    have hP : ∀ i, Paqbr87B3.IsProj87
        (Paqbr87B2.proj87B2 ζ (fun _ : Fin 2 => (0 : ℤ))
          (3 ^ 2) (w i)) := by
      intro i
      constructor
      · ext ξ η
        simp only [Matrix.conjTranspose_apply]
        rw [hentry i η ξ, hentry i ξ η]
        norm_num
      · ext ξ η
        rw [Matrix.mul_apply]
        simp only [Fin.sum_univ_two]
        rw [hentry i ξ 0, hentry i 0 η, hentry i ξ 1,
          hentry i 1 η, hentry i ξ η]
        norm_num
    have horth : ∀ i j : Fin 2, i ≠ j →
        Paqbr87B3.conjPhase87
            (Paqbr87B3.omegaPhase87 (-1 : ℂ) i id)
            (Paqbr87B2.proj87B2 ζ (fun _ : Fin 2 => (0 : ℤ))
              (3 ^ 2) (w i))
          * Paqbr87B3.conjPhase87
              (Paqbr87B3.omegaPhase87 (-1 : ℂ) j id)
              (Paqbr87B2.proj87B2 ζ (fun _ : Fin 2 => (0 : ℤ))
                (3 ^ 2) (w j)) = 0 := by
      intro i j hij
      ext ξ η
      fin_cases i <;> fin_cases j <;> simp at hij
      · fin_cases ξ <;> fin_cases η <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two,
            Paqbr87B3.omegaConj_entry87 (by norm_num : (-1 : ℂ) ≠ 0)
              hωstar, hentry9]
      · fin_cases ξ <;> fin_cases η <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two,
            Paqbr87B3.omegaConj_entry87 (by norm_num : (-1 : ℂ) ≠ 0)
              hωstar, hentry9]
    have hne : Paqbr91B1.cntPart91 id
          (fun _ : Fin 2 => (0 : ℤ)) 0 (3 ^ 2)
          (0 + 1 * 3 ^ (2 - 1))
        ≠ Paqbr91B1.cntPart91 id
          (fun _ : Fin 2 => (0 : ℤ)) 0 (3 ^ 2) 0 := by
      decide
    exact (maskNZ_full_of_count_ne91 (i := 0) (j := 1) (x := 0) (y := 1) (β := 0) (s := 0) (t := 1) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hω hωstar hζ
      id hw hP horth (by decide) (by norm_num) (by norm_num)
      (by norm_num [hw_def]) (by norm_num [hw_def])
      (by decide) (by norm_num) (by norm_num) hne).2

#check @prim_zpow_of_not_dvd91
#check @cnt_eq_sum_cntPart91
#check @liftDiff_const91
#check @mask_dichotomy_refined91
#check @maskNZ_full_of_count_ne91
#check @column_prop_of_entry91
#check @column_prop_cross91
#check @column_prop_mixed91
#check @columns_agree_mixed91
#check @fullFreq_const_mixed91
#check @emask_eq_zero91
#check @lemma25_input91
#check @h25_of_sat91
#check @regression91

#print axioms prim_zpow_of_not_dvd91
#print axioms cnt_eq_sum_cntPart91
#print axioms liftDiff_const91
#print axioms mask_dichotomy_refined91
#print axioms maskNZ_full_of_count_ne91
#print axioms column_prop_of_entry91
#print axioms column_prop_cross91
#print axioms column_prop_mixed91
#print axioms columns_agree_mixed91
#print axioms fullFreq_const_mixed91
#print axioms emask_eq_zero91
#print axioms lemma25_input91
#print axioms h25_of_sat91
#print axioms regression91

end Paqbr91F3
