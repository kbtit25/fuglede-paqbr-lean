module

public import Mathlib
public import PaqBRC.PaqbrBatch91A1
public import PaqBRC.PaqbrBatch91A2
public import PaqBRC.PaqbrBatch91B1
public import PaqBRC.PaqbrBatch91C2

@[expose] public section

namespace Paqbr91F1

open Finset Matrix Polynomial
open Paqbr87B2 Paqbr88B2

attribute [local instance] Classical.propDecidable

/-!
# Batch91 F1: integration of Lemma 2.5 (A1+A2) and Theorem 2
# zero / `R = 1` branches (B1 into C2 shapes)

* `hstep91F1`: A1's one-step descent
  (`Paqbr91A1.lemma25_descent_step91`) implies A2's literal
  `hstep` hypothesis.  Conversions: class membership
  `(z % q^j).toNat = c ↔ z % q^j = (c : ℤ)` (and the child
  analogue), `Paqbr91A1.t91` is definitionally A2's quotient
  digit, and `b' = aeval θ (f' ·)` is re-expressed at
  `θ' = η^(q^(k-j))` (both primitive `q^e`-th roots, so
  `θ = θ'^i` for some `i`, and `f'' = f'.comp (X^i)`).
  Hermiticity of `P` is derived from `ζ` primitive
  (89B2 `proj_conjTranspose89`); idempotence `hP` is an
  explicit input, as A1's inflation step needs it.
* `lemma25_RdSupp91F1`: A2's `lemma25_RdSupp91` with `hstep`
  discharged — signature verbatim minus `hstep` (that
  statement already carries `hP`).
* `lemma25_fixed_row91F1`: A2's `lemma25_fixed_row91` with
  `hstep` discharged and `hP` added.  **Deviation, flagged:**
  A2's fixed-row statement omits idempotence of `P`, but A1's
  descent requires it for the compression-to-global inflation,
  and `hP` is not derivable from A2's hypotheses (e.g. all
  `b_ξ = 0` makes `hfix` vacuous for arbitrary `w`).  Removing
  `hP` would need a compression-only descent variant of A1
  (the saturation conclusion only needs the fibre compression
  equation), which A1 as delivered does not provide.
* `hR1_91F1`: C2's `hR1` branch shape, from B1 `zero_exp91`.
* `hZero91F1_of_h31` / `hZero91F1_of_saturated`: C2's `hZero`
  branch shape plus B1's literal residual (`h31`, resp. the
  saturated-frequency supply `hsat`), via B1
  `rdSupp_full_of_zero91` / `rdSupp_full_of_zero_of_saturated91`.
  **The unconditional `hZero` is not delivered:** the proposed
  supply `hsat` (every child has a saturated frequency modulo
  `q^e` under a zero child) is false in general — see the
  report; e.g. `q = 2, e = 2`, parts `{0,2}`/`{1,3}` (frequencies
  mod 4), `w = (1/4,0,1/4,0)`, other children zero: `P` is block
  diagonal projection, parent `R_0` on `{0,2}` holds at `p = 3`,
  but `total = 1/2` and every `cnt = 1`, so no saturated
  frequency modulo `4`.  The missing content is exactly B1's
  Lemma 3.1 extension `h31`.
-/

/-- Class membership, `toNat` form versus `ℤ` form, for
`c < m`, `m > 0`. -/
theorem class_iff91F1 {m c : ℕ} (hm : 0 < m) (_hc : c < m)
    (z : ℤ) :
    (z % ((m : ℕ) : ℤ)).toNat = c ↔ z % ((m : ℕ) : ℤ) = (c : ℤ) := by
  have hmne : ((m : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  constructor
  · intro h
    have h1 : (((z % ((m : ℕ) : ℤ)).toNat : ℕ) : ℤ)
        = z % ((m : ℕ) : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hmne)
    rw [h] at h1
    exact h1.symm
  · intro h
    rw [h, Int.toNat_natCast]

set_option linter.style.haveILetI false in
/-- **A1 descent ⟹ A2 `hstep`** (literal shape of
`Paqbr91A2.lemma25_fixed_row91`'s `hstep`), given idempotence
`hP` of the actual projection. -/
theorem hstep91F1 {I : Type*} [Fintype I] [DecidableEq I]
    {q e k : ℕ} (hq : q.Prime) (he : 1 ≤ e)
    {a0 : ℤ} (ha0 : ¬ (q : ℤ) ∣ a0)
    (z : I → ℤ) (w : ℕ → ℚ) (hw : ∀ x, 0 ≤ w x)
    {ζ θ : ℂ} (hζ : IsPrimitiveRoot ζ (q ^ k))
    (hθ : IsPrimitiveRoot θ (q ^ e))
    (hP : proj87B2 ζ z (q ^ k) w * proj87B2 ζ z (q ^ k) w
      = proj87B2 ζ z (q ^ k) w) :
    ∀ j : ℕ, j < k → ∀ c : ℕ, c < q ^ j →
      ∀ (A' : ℂ) (η : ℂ),
        IsPrimitiveRoot η (q ^ (e + k - j)) →
      ∀ (f' : I → ℚ[X]) (b' : I → ℂ),
        (∀ ξ : I, b' ξ = aeval θ (f' ξ)) →
        (∀ ξ η' : I,
          (((z ξ - (c : ℤ)) / ((q ^ j : ℕ) : ℤ))
              % ((q ^ (k - j) : ℕ) : ℤ)).toNat
            = (((z η' - (c : ℤ)) / ((q ^ j : ℕ) : ℤ))
                % ((q ^ (k - j) : ℕ) : ℤ)).toNat →
          b' ξ = b' η') →
      ∀ u : I → ℂ,
        (∀ ξ : I, u ξ
          = if (z ξ % ((q ^ j : ℕ) : ℤ)).toNat = c
            then A'
              * η ^ (a0
                * ((((z ξ - (c : ℤ)) / ((q ^ j : ℕ) : ℤ))
                    % ((q ^ (k - j) : ℕ) : ℤ)).toNat : ℤ))
              * b' ξ
            else 0) →
        Matrix.vecMul u (proj87B2 ζ z (q ^ k) w) = u →
        ∀ d : ℕ, d < q →
          Matrix.vecMul
              (fun ξ => if (z ξ % ((q ^ (j + 1) : ℕ) : ℤ)).toNat
                  = c + d * q ^ j
                then u ξ else 0)
              (proj87B2 ζ z (q ^ k) w)
            = fun ξ => if (z ξ % ((q ^ (j + 1) : ℕ) : ℤ)).toNat
                  = c + d * q ^ j
                then u ξ else 0 := by
  intro j hj c hc A' η hη f' b' hb' hbdep u hu hufix d hd
  -- `θ' = η^(q^(k-j))` is a primitive `q^e`-th root.
  set θ' : ℂ := η ^ (q ^ (k - j)) with hθ'def
  have hθ' : IsPrimitiveRoot θ' (q ^ e) := by
    have h := hη.pow_of_dvd (p := q ^ (k - j))
      (pow_ne_zero _ hq.ne_zero)
      ⟨q ^ e, by rw [← pow_add]; congr 1; omega⟩
    have hdiv : q ^ (e + k - j) / q ^ (k - j) = q ^ e := by
      rw [show e + k - j = (k - j) + e by omega, pow_add,
        Nat.mul_div_cancel_left _ (pow_pos hq.pos _)]
    rwa [hdiv] at h
  -- `θ = θ'^i` for some `i`; re-express `b'` at `θ'`.
  haveI : NeZero (q ^ e) := ⟨pow_ne_zero _ hq.ne_zero⟩
  obtain ⟨i, _hi, hθi⟩ := hθ'.eq_pow_of_pow_eq_one hθ.pow_eq_one
  set f'' : I → ℚ[X] := fun ξ => (f' ξ).comp (X ^ i) with hf''def
  have hb'' : ∀ ξ : I, aeval θ' (f'' ξ) = b' ξ := by
    intro ξ
    rw [hb' ξ, hf''def]
    simp only [aeval_comp, aeval_X, map_pow]
    rw [hθi]
  -- Hermiticity of `P`.
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (pow_pos hq.pos k).ne'
  have hstar : star ζ = ζ⁻¹ :=
    Paqbr91B1.star_eq_inv_of_prim91 (pow_pos hq.pos k) hζ
  have hPh : (proj87B2 ζ z (q ^ k) w)ᴴ = proj87B2 ζ z (q ^ k) w :=
    Paqbr89B2.proj_conjTranspose89 hζ0 hstar z (q ^ k) w
  -- Row form for A1.
  have hv : ∀ ξ, u ξ
      = if z ξ % ((q ^ j : ℕ) : ℤ) = (c : ℤ)
        then A' * η ^ (a0 * (Paqbr91A1.t91 q k j c (z ξ) : ℤ))
          * aeval θ' (f'' ξ)
        else 0 := by
    intro ξ
    rw [hu ξ, hb'' ξ]
    by_cases hcond : (z ξ % ((q ^ j : ℕ) : ℤ)).toNat = c
    · rw [ite_eq_left hcond,
        ite_eq_left ((class_iff91F1 (pow_pos hq.pos j) hc
          (z ξ)).mp hcond)]
      simp only [Paqbr91A1.t91]
    · rw [ite_eq_right hcond,
        ite_eq_right (fun h => hcond
          ((class_iff91F1 (pow_pos hq.pos j) hc (z ξ)).mpr h))]
  have hbdep' : ∀ ξ κ, Paqbr91A1.t91 q k j c (z ξ)
        = Paqbr91A1.t91 q k j c (z κ)
      → aeval θ' (f'' ξ) = aeval θ' (f'' κ) := by
    intro ξ κ h
    rw [hb'' ξ, hb'' κ]
    exact hbdep ξ κ h
  have hstepped := Paqbr91A1.lemma25_descent_step91 hq
    (by omega : 1 ≤ k) he hj hc ha0 hw hζ hη hθ' rfl hv hbdep'
    hPh hP hufix hd
  -- Convert the child class back to `toNat` form.
  have hbound : c + d * q ^ j < q ^ (j + 1) := by
    have h1 : c + d * q ^ j < q ^ j + d * q ^ j :=
      Nat.add_lt_add_right hc _
    have h2 : q ^ j + d * q ^ j ≤ q ^ (j + 1) := by
      rw [pow_succ]
      have hd1 : d + 1 ≤ q := hd
      calc q ^ j + d * q ^ j = (d + 1) * q ^ j := by ring
        _ ≤ q * q ^ j := Nat.mul_le_mul_right _ hd1
        _ = q ^ j * q := by ring
    omega
  have hrow : (fun ξ => if (z ξ % ((q ^ (j + 1) : ℕ) : ℤ)).toNat
        = c + d * q ^ j then u ξ else 0)
      = fun ξ => if z ξ % ((q ^ (j + 1) : ℕ) : ℤ)
          = (c : ℤ) + (d : ℤ) * ((q ^ j : ℕ) : ℤ)
        then u ξ else 0 := by
    funext ξ
    by_cases hcond : (z ξ % ((q ^ (j + 1) : ℕ) : ℤ)).toNat
        = c + d * q ^ j
    · rw [ite_eq_left hcond, ite_eq_left]
      have h := (class_iff91F1 (pow_pos hq.pos (j + 1)) hbound
        (z ξ)).mp hcond
      rw [h]
      push_cast
      ring
    · rw [ite_eq_right hcond, ite_eq_right]
      intro h
      apply hcond
      apply (class_iff91F1 (pow_pos hq.pos (j + 1)) hbound
        (z ξ)).mpr
      rw [h]
      push_cast
      ring
  rw [hrow]
  exact hstepped


/-- **Lemma 2.5 FIXED ROW, `hstep` discharged** (Song–Wang
§2.4): A2 `lemma25_fixed_row91` verbatim except `hstep` is
removed and idempotence `hP` is added (see module docstring:
A1's descent needs `hP`; A2's statement omitted it). -/
theorem lemma25_fixed_row91F1 {I : Type*} [Fintype I]
    [DecidableEq I] {q e k : ℕ} (hq : q.Prime) (he : 1 ≤ e)
    {a0 : ℤ} (ha0 : ¬ (q : ℤ) ∣ a0)
    (z : I → ℤ) (w : ℕ → ℚ) (hw : ∀ x, 0 ≤ w x)
    {ζ η0 θ : ℂ} (hζ : IsPrimitiveRoot ζ (q ^ k))
    (hη0 : IsPrimitiveRoot η0 (q ^ (e + k)))
    (hθ : IsPrimitiveRoot θ (q ^ e))
    (hθeq : θ = η0 ^ (q ^ k))
    (hP : proj87B2 ζ z (q ^ k) w * proj87B2 ζ z (q ^ k) w
      = proj87B2 ζ z (q ^ k) w)
    (f : I → ℚ[X]) (A : ℂ) (hA : A ≠ 0)
    (hbdep : ∀ ξ η : I,
      (z ξ % ((q ^ k : ℕ) : ℤ)).toNat
        = (z η % ((q ^ k : ℕ) : ℤ)).toNat →
      aeval θ (f ξ) = aeval θ (f η))
    (hfix : Matrix.vecMul
        (fun ξ => A
          * η0 ^ (a0 * ((z ξ % ((q ^ k : ℕ) : ℤ)).toNat : ℤ))
          * aeval θ (f ξ))
        (proj87B2 ζ z (q ^ k) w)
      = fun ξ => A
          * η0 ^ (a0 * ((z ξ % ((q ^ k : ℕ) : ℤ)).toNat : ℤ))
          * aeval θ (f ξ)) :
    ∀ ξ : I, aeval θ (f ξ) ≠ 0 →
      (cnt87B2 z (q ^ k)
          ((z ξ % ((q ^ k : ℕ) : ℤ)).toNat) : ℚ)
        * total87B2 (q ^ k) w = 1 :=
  Paqbr91A2.lemma25_fixed_row91 hq he ha0 z w hw hζ hη0 hθ
    hθeq f A hA hbdep hfix
    (hstep91F1 hq he ha0 z w hw hζ hθ hP)

/-- **Lemma 2.5, `RdSupp88` form, unconditional**: A2
`lemma25_RdSupp91` verbatim with `hstep` removed (discharged
by A1 via `hstep91F1`; `hP` was already in A2's signature). -/
theorem lemma25_RdSupp91F1 {I : Type*} [Fintype I]
    [DecidableEq I] {p d q e k : ℕ} (hp : p.Prime)
    (hpq : ¬ p ∣ q) (hq : q.Prime) (he : 1 ≤ e)
    {a0 : ℤ} (ha0 : ¬ (q : ℤ) ∣ a0)
    (z : I → ℤ) (w : ℕ → ℚ) (hw : ∀ x, 0 ≤ w x)
    {ζ η0 θ : ℂ} (hζ : IsPrimitiveRoot ζ (q ^ k))
    (hη0 : IsPrimitiveRoot η0 (q ^ (e + k)))
    (hθ : IsPrimitiveRoot θ (q ^ e))
    (hθeq : θ = η0 ^ (q ^ k))
    (hstar : star ζ = ζ⁻¹)
    (hP : proj87B2 ζ z (q ^ k) w * proj87B2 ζ z (q ^ k) w
      = proj87B2 ζ z (q ^ k) w)
    (hσ : Paqbr83C1.InLocal83C1 p d (total87B2 (q ^ k) w))
    (f : I → ℚ[X]) (A : ℂ) (hA : A ≠ 0)
    (hbdep : ∀ ξ η : I,
      (z ξ % ((q ^ k : ℕ) : ℤ)).toNat
        = (z η % ((q ^ k : ℕ) : ℤ)).toNat →
      aeval θ (f ξ) = aeval θ (f η))
    (hfix : Matrix.vecMul
        (fun ξ => A
          * η0 ^ (a0 * ((z ξ % ((q ^ k : ℕ) : ℤ)).toNat : ℤ))
          * aeval θ (f ξ))
        (proj87B2 ζ z (q ^ k) w)
      = fun ξ => A
          * η0 ^ (a0 * ((z ξ % ((q ^ k : ℕ) : ℤ)).toNat : ℤ))
          * aeval θ (f ξ))
    (hex : ∃ ξ : I, aeval θ (f ξ) ≠ 0) :
    RdSupp88 p d ζ z (q ^ k) w :=
  Paqbr91A2.lemma25_RdSupp91 hp hpq hq he ha0 z w hw hζ hη0
    hθ hθeq hstar hP hσ f A hA hbdep hfix
    (hstep91F1 hq he ha0 z w hw hζ hθ hP) hex

/-! ## Theorem 2 branches in C2 shapes -/

/-- **C2 `hR1` branch, unconditional** (Theorem 2 step 2,
`R = 1`): verbatim the `hR1` hypothesis shape of
`Paqbr91C2.theorem2_91`, from B1 `zero_exp91`. -/
theorem hR1_91F1.{u} {p q : ℕ} (hp : p.Prime) (_hq : q.Prime)
    (_hpq : p ≠ q) {ω : ℂ} (_hω : IsPrimitiveRoot ω p)
    (_hωstar : starRingEnd ℂ ω = ω⁻¹) :
    ∀ (ζ : ℂ), IsPrimitiveRoot ζ (q ^ 0) →
      ∀ {I : Type u} [Fintype I] [DecidableEq I]
      (part : I → Fin p) (z : I → ℤ)
      (w : Fin p → ℕ → ℚ) (β0 : Fin p) (d : ℕ),
      (∀ i x, 0 ≤ w i x) →
      (∀ i, Paqbr87B3.IsProj87
        (Paqbr87B2.proj87B2 ζ z (q ^ 0) (w i))) →
      (∀ i j : Fin p, i ≠ j →
        Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω i part)
            (Paqbr87B2.proj87B2 ζ z (q ^ 0) (w i))
          * Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω j part)
              (Paqbr87B2.proj87B2 ζ z (q ^ 0) (w j)) = 0) →
      (∀ β : Fin p, Paqbr87B3.IsProj87
        (Paqbr87B3.block87 part β
          (∑ i, Paqbr87B2.proj87B2 ζ z (q ^ 0) (w i)))) →
      (∃ ξ, part ξ = β0) →
      Paqbr88B2.RdSupp88 p d ζ
        (fun ξ : {ξ : I // part ξ = β0} => z ξ.1)
        (q ^ 0) (∑ i, w i) →
      ∀ i, Paqbr88B2.RdSupp88 p (d + 1) ζ z (q ^ 0) (w i) := by
  intro ζ hζ I _ _ part z w β0 d _hw hP _horth _hH hβ0 hparent i
  have hsum : (∑ i, w i) = fun x => ∑ i, w i x :=
    funext fun x => Finset.sum_apply x Finset.univ w
  rw [hsum] at hparent
  exact Paqbr91B1.zero_exp91 hp hζ part hP hβ0 hparent rfl i

/-- **C2 `hZero` branch plus B1's Lemma 3.1 residual `h31`**:
verbatim the `hZero` hypothesis shape of
`Paqbr91C2.theorem2_91` with the single extra literal
hypothesis `h31` (extension `R_d(w_i, F_{β0}) → R_d(w_i, F)`)
inserted before the conclusion, from B1
`rdSupp_full_of_zero91`.  The unconditional branch is not
claimed: the saturated-frequency supply proposed for it is
false in general (module docstring). -/
theorem hZero91F1_of_h31.{u} {p q : ℕ} (hp : p.Prime)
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
      (∀ i, Paqbr88B2.RdSupp88 p d ζ
          (fun ξ : {ξ : I // part ξ = β0} => z ξ.1) (q ^ e) (w i)
        → Paqbr88B2.RdSupp88 p d ζ z (q ^ e) (w i)) →
      ∀ i, Paqbr88B2.RdSupp88 p (d + 1) ζ z (q ^ e) (w i) := by
  intro e ζ hζ I _ _ part z w β0 d hw hP horth hH hβ0 hparent
    hzero h31 i
  have hsum : (∑ i, w i) = fun x => ∑ i, w i x :=
    funext fun x => Finset.sum_apply x Finset.univ w
  rw [hsum] at hparent
  exact Paqbr91B1.rdSupp_full_of_zero91 hp hq hpq hω hωstar hζ
    part hw hP horth hH hβ0 hparent hzero h31 i

/-- **C2 `hZero` branch plus the saturated-frequency supply
`hsat`**: same shape as `hZero91F1_of_h31` with `h31` replaced
by B1's `hsat` (each child total zero or a saturated frequency
modulo `q^e`), from B1 `rdSupp_full_of_zero_of_saturated91`.
`hsat` is not provable in general (module docstring); this
isolates exactly what a saturation route would have to supply. -/
theorem hZero91F1_of_saturated.{u} {p q : ℕ} (hp : p.Prime)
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
      (∀ i, Paqbr87B2.total87B2 (q ^ e) (w i) = 0
        ∨ ∃ a, a < q ^ e
          ∧ (Paqbr87B2.cnt87B2 z (q ^ e) a : ℚ)
              * Paqbr87B2.total87B2 (q ^ e) (w i) = 1) →
      ∀ i, Paqbr88B2.RdSupp88 p (d + 1) ζ z (q ^ e) (w i) := by
  intro e ζ hζ I _ _ part z w β0 d hw hP horth hH hβ0 hparent
    hzero hsat i
  have hsum : (∑ i, w i) = fun x => ∑ i, w i x :=
    funext fun x => Finset.sum_apply x Finset.univ w
  rw [hsum] at hparent
  exact Paqbr91B1.rdSupp_full_of_zero_of_saturated91 hp hq hpq
    hω hωstar hζ part hw hP horth hH hβ0 hparent hzero hsat i

/-! ## Regressions (true calls) -/

/-- Regression: `lemma25_fixed_row91F1` and
`lemma25_RdSupp91F1` at `q = 2`, `e = 1`, `k = 0`, `p = 3`,
`I = Fin 1`, `z = 0`, `w = 1`, `ζ = 1`, `η₀ = θ = -1`,
`a₀ = 1`, `f = 1`, `A = 1`, truly called. -/
theorem regression91F1_lemma25 : True := by
  have hprim : IsPrimitiveRoot (-1 : ℂ) (2 ^ 1) := by
    refine ⟨by norm_num, ?_⟩
    intro l hl
    by_contra hcon
    have hodd : Odd l := Nat.not_even_iff_odd.mp
      (fun hev => hcon (even_iff_two_dvd.mp hev))
    rw [hodd.neg_one_pow] at hl
    norm_num at hl
  have hfix : Matrix.vecMul
        (fun ξ : Fin 1 => (1 : ℂ)
          * (-1 : ℂ) ^ ((1 : ℤ)
            * ((((fun _ : Fin 1 => (0 : ℤ)) ξ
              % ((2 ^ 0 : ℕ) : ℤ)).toNat : ℤ)))
          * aeval (-1 : ℂ) ((fun _ : Fin 1 => (1 : ℚ[X])) ξ))
        (proj87B2 (1 : ℂ) (fun _ : Fin 1 => (0 : ℤ)) (2 ^ 0)
          (fun _ => (1 : ℚ)))
      = fun ξ : Fin 1 => (1 : ℂ)
          * (-1 : ℂ) ^ ((1 : ℤ)
            * ((((fun _ : Fin 1 => (0 : ℤ)) ξ
              % ((2 ^ 0 : ℕ) : ℤ)).toNat : ℤ)))
          * aeval (-1 : ℂ) ((fun _ : Fin 1 => (1 : ℚ[X])) ξ) := by
    ext ξ
    fin_cases ξ
    simp [Matrix.vecMul, dotProduct, proj87B2]
  have hP : proj87B2 (1 : ℂ) (fun _ : Fin 1 => (0 : ℤ)) (2 ^ 0)
        (fun _ => (1 : ℚ))
      * proj87B2 (1 : ℂ) (fun _ : Fin 1 => (0 : ℤ)) (2 ^ 0)
        (fun _ => (1 : ℚ))
      = proj87B2 (1 : ℂ) (fun _ : Fin 1 => (0 : ℤ)) (2 ^ 0)
        (fun _ => (1 : ℚ)) := by
    ext a b
    fin_cases a
    fin_cases b
    simp [Matrix.mul_apply, proj87B2]
  have hsat := lemma25_fixed_row91F1 (q := 2) (e := 1) (k := 0)
    (a0 := 1) (ζ := 1) (η0 := -1) (θ := -1)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ : Fin 1 => (0 : ℤ)) (fun _ => (1 : ℚ))
    (fun _ => by norm_num)
    (by simp)
    (by simpa using hprim) hprim (by norm_num) hP
    (fun _ : Fin 1 => (1 : ℚ[X])) 1 (by norm_num)
    (by intro ξ η _; rfl) hfix 0 (by simp)
  have hrd := lemma25_RdSupp91F1 (p := 3) (d := 0) (q := 2)
    (e := 1) (k := 0) (a0 := 1) (ζ := 1) (η0 := -1) (θ := -1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
    (fun _ : Fin 1 => (0 : ℤ)) (fun _ => (1 : ℚ))
    (fun _ => by norm_num)
    (by simp)
    (by simpa using hprim) hprim (by norm_num) (by simp) hP
    ⟨1, 1, by norm_num, by simp [total87B2]⟩
    (fun _ : Fin 1 => (1 : ℚ[X])) 1 (by norm_num)
    (by intro ξ η _; rfl) hfix ⟨0, by simp⟩
  trivial

/-- Regression: `hR1_91F1` and `hZero91F1_of_h31` truly called
on the trivial zero family (`p = 2`, `q = 3`, `e = 0`,
`I = Fin 2`, `part = id`, `z = 0`, `w = 0`). -/
theorem regression91F1_branches : True := by
  have hfamP : ∀ i : Fin 2, Paqbr87B3.IsProj87
      (Paqbr87B2.proj87B2 (1 : ℂ) (fun _ : Fin 2 => (0 : ℤ))
        (3 ^ 0) ((fun _ _ => (0 : ℚ)) i)) := by
    intro i
    refine ⟨?_, ?_⟩ <;> ext a b <;>
      simp [Paqbr87B2.proj87B2_apply, Matrix.mul_apply]
  have hfamOrth : ∀ i j : Fin 2, i ≠ j →
      Paqbr87B3.conjPhase87
          (Paqbr87B3.omegaPhase87 (-1) i id)
          (Paqbr87B2.proj87B2 (1 : ℂ) (fun _ : Fin 2 => (0 : ℤ))
            (3 ^ 0) ((fun _ _ => (0 : ℚ)) i))
        * Paqbr87B3.conjPhase87
            (Paqbr87B3.omegaPhase87 (-1) j id)
            (Paqbr87B2.proj87B2 (1 : ℂ)
              (fun _ : Fin 2 => (0 : ℤ)) (3 ^ 0)
              ((fun _ _ => (0 : ℚ)) j)) = 0 := by
    intro i j _
    ext a b
    simp [Paqbr87B3.conjPhase87, Paqbr87B2.proj87B2_apply,
      Matrix.mul_apply]
  have hfamH : ∀ β : Fin 2, Paqbr87B3.IsProj87
      (Paqbr87B3.block87 (id : Fin 2 → Fin 2) β
        (∑ i : Fin 2, Paqbr87B2.proj87B2 (1 : ℂ)
          (fun _ : Fin 2 => (0 : ℤ)) (3 ^ 0)
          ((fun _ _ => (0 : ℚ)) i))) := by
    intro β
    refine ⟨?_, ?_⟩ <;> ext a b <;>
      simp [Paqbr87B3.block87, Paqbr87B2.proj87B2_apply,
        Matrix.mul_apply]
  have hparent : Paqbr88B2.RdSupp88 2 0 (1 : ℂ)
      (fun ξ : {ξ : Fin 2 // id ξ = 0} =>
        (fun _ : Fin 2 => (0 : ℤ)) ξ.1)
      (3 ^ 0) (∑ i : Fin 2, (fun _ _ => (0 : ℚ)) i) := by
    intro x _
    rw [Paqbr89B2.compWeight_eq_zero89 _ _ _ _ (by simp)]
    exact ⟨0, 1, by norm_num, by simp⟩
  have hr1 := hR1_91F1 (p := 2) (q := 3) (ω := -1)
    (by norm_num) (by norm_num) (by norm_num)
    (IsPrimitiveRoot.neg_one 0 (by norm_num)) (by simp)
    1 IsPrimitiveRoot.one (I := Fin 2) id (fun _ => 0)
    (fun _ _ => 0) 0 0 (by simp) hfamP hfamOrth hfamH
    ⟨0, rfl⟩ hparent
  have hzero := hZero91F1_of_h31 (p := 2) (q := 3) (ω := -1)
    (by norm_num) (by norm_num) (by norm_num)
    (IsPrimitiveRoot.neg_one 0 (by norm_num)) (by simp)
    0 1 IsPrimitiveRoot.one (I := Fin 2) id (fun _ => 0)
    (fun _ _ => 0) 0 0 (by simp) hfamP hfamOrth hfamH
    ⟨0, rfl⟩ hparent
    ⟨0, by
      ext a b
      simp [Paqbr87B2.proj87B2_apply]⟩
    (fun i _ x _ => by
      rw [Paqbr89B2.compWeight_eq_zero89 _ _ _ _ rfl]
      exact ⟨0, 1, by norm_num, by simp⟩)
  trivial

#check @class_iff91F1
#check @hstep91F1
#check @lemma25_fixed_row91F1
#check @lemma25_RdSupp91F1
#check @hR1_91F1
#check @hZero91F1_of_h31
#check @hZero91F1_of_saturated
#check @regression91F1_lemma25
#check @regression91F1_branches

#print axioms class_iff91F1
#print axioms hstep91F1
#print axioms lemma25_fixed_row91F1
#print axioms lemma25_RdSupp91F1
#print axioms hR1_91F1
#print axioms hZero91F1_of_h31
#print axioms hZero91F1_of_saturated
#print axioms regression91F1_lemma25
#print axioms regression91F1_branches

end Paqbr91F1
