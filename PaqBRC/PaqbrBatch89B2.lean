module

public import Mathlib
public import PaqBRC.PaqbrBatch88B1
public import PaqBRC.PaqbrBatch88B2
public import PaqBRC.PaqbrBatch88B3

@[expose] public section

namespace Paqbr89B2

open Finset Matrix Polynomial
open Paqbr87B2 Paqbr88B2

attribute [local instance] Classical.propDecidable

/-!
# Batch89 B2: Song–Wang Lemma 2.4 full component formula and
Lemma 2.5 coefficient comparison (arXiv:2611.38476v1, §§2.4–2.5)

Actual weighted data throughout: indexed frequency list
`z : I → ℤ` (repetitions allowed), nonnegative rational weights
`w` on representatives of `Z_{q^b}`, `ζ` a primitive `q^b`-th
root, and the actual weighted projection
`Paqbr87B2.proj87B2 ζ z (q^b) w` assumed orthogonal
(`Pᴴ = P`, `P * P = P`), as in the paper.  No full-row-rank or
integer-locality supplier is assumed.

Consumes 88B1 (`lemma22_88` least coset / `F[L] = 0` / equal
matched multiplicities), 88B2 (component classes, channel class
images and weight scaling, saturation arithmetic, `R_d`
assembly) and 88B3/87B2 (repeated-frequency saturation (2.7),
channel splitting identities, fixed-row steps).

Contents (each item an actual theorem below):
1. Lemma 2.5 coefficient comparison in the basis
   `1, η, …, η^{q-1}` of `ℚ(η)`, `η = ζ_{q^ℓ}`, over
   `K = ℚ(ζ_{q^{ℓ-1}})`: coefficients represented as
   `A_e = f_e(η^q)`, `f_e ∈ ℚ[X]` (so `A_e ∈ K` literally);
   for `ℓ ≥ 2`, `∑ A_e η^e = 0` forces every `A_e = 0`
   (Galois conjugates `η^{1+tq^{ℓ-1}}` + DFT inversion);
   for `ℓ = 1`, `A_e ∈ ℚ` and vanishing forces all `A_e`
   equal (83C1 Lemma 1.1).  Weighted-mask form: rational
   weights on the frequency list with vanishing mask have
   equal class sums over the `J_e` lifts
   `r + j·q^{ℓ-1}`.
2. Channel projections are orthogonal projections on the
   matched presentation (channel rows fixed, derived from the
   original fixed support rows via the mask identity), and
   the matched presentation `I ≃ G × Fin q` constructed from
   88B1's equal multiplicities, with projection / mask /
   component / multiplicity transport.
3. **Lemma 2.4, full component formula**: if some frequency
   residue is saturated (`c_a · σ = 1`, `c_a` the multiplicity
   modulo `q^b`), then every support component `C` satisfies
   `w(C) = σ / q^{r_C}` for some `r_C ≤ b`.  Strong induction
   on `b`: connected case, §2.2 ambient reduction to the least
   coset (88B1), Lemma 2.3 channel splitting with every
   channel saturated (`σ_s = σ`), component correspondence
   (88B2).  `R_d` corollary via 88B2.
-/

/-! ## 1. Lemma 2.5 coefficient comparison -/

/-- **Lemma 2.5 coefficient comparison, `ℓ ≥ 2`**: with
`η` a primitive `q^ℓ`-th root (`q` prime) and coefficients
`A_e = f_e(η^q) ∈ ℚ(ζ_{q^{ℓ-1}})`, `f_e ∈ ℚ[X]`, the
relation `∑_{e<q} A_e η^e = 0` in the basis
`1, η, …, η^{q-1}` of `ℚ(η)` over `ℚ(ζ_{q^{ℓ-1}})` forces
every coefficient `A_e = 0`.  Proof: the polynomial
`F(X) = ∑_e X^e f_e(X^q)` also vanishes at every Galois
conjugate `η^{1+tq^{ℓ-1}}` (primitive `q^ℓ`-th roots with
the same `q`-th power `η^q`), giving
`∑_e A_e η^e (ζ_q^t)^e = 0` for all `t < q`; DFT inversion
isolates each `A_e η^e`. -/
theorem coeff_compare_basis89 {q ℓ : ℕ} (hq : q.Prime)
    (hℓ : 2 ≤ ℓ) {η : ℂ} (hη : IsPrimitiveRoot η (q ^ ℓ))
    (hη0 : η ≠ 0) (f : ℕ → ℚ[X])
    (hsum : ∑ e ∈ range q, aeval (η ^ q) (f e) * η ^ e = 0)
    {e : ℕ} (he : e < q) : aeval (η ^ q) (f e) = 0 := by
  set F : ℚ[X] := ∑ e ∈ range q, X ^ e * (f e).comp (X ^ q) with hF
  have heval : ∀ x : ℂ, aeval x F
      = ∑ e ∈ range q, aeval (x ^ q) (f e) * x ^ e := by
    intro x
    rw [hF, map_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [map_mul, map_pow, aeval_X, aeval_comp]
    simp [mul_comm]
  have hFη : aeval η F = 0 := by rw [heval]; exact hsum
  -- `F` vanishes at every primitive `q^ℓ`-th root (minpoly).
  have hNpos : 0 < q ^ ℓ := pow_pos hq.pos _
  haveI : NeZero (q ^ ℓ) := ⟨pow_ne_zero ℓ hq.ne_zero⟩
  have hmin : cyclotomic (q ^ ℓ) ℚ = minpoly ℚ η :=
    hη.minpoly_eq_cyclotomic_of_irreducible
      (cyclotomic.irreducible_rat hNpos)
  obtain ⟨Q, hQ⟩ : cyclotomic (q ^ ℓ) ℚ ∣ F := by
    rw [hmin]
    exact minpoly.dvd ℚ η hFη
  have hvanish : ∀ t : ℕ,
      ∑ e' ∈ range q, aeval (η ^ q) (f e') * η ^ e'
        * (η ^ (q ^ (ℓ - 1))) ^ (t * e') = 0 := by
    intro t
    set u : ℕ := 1 + t * q ^ (ℓ - 1) with hu
    have hcop : Nat.Coprime u (q ^ ℓ) := by
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hq]
      intro hdvd
      rw [hu] at hdvd
      have h1 : q ∣ t * q ^ (ℓ - 1) :=
        dvd_mul_of_dvd_right (dvd_pow_self q (by omega : ℓ - 1 ≠ 0)) t
      obtain ⟨a, ha⟩ := hdvd
      obtain ⟨b, hb⟩ := h1
      have h2 : q ∣ 1 := ⟨a - b, by
        rw [Nat.mul_sub, ← ha, ← hb]
        omega⟩
      exact hq.not_dvd_one h2
    have hprim : IsPrimitiveRoot (η ^ u) (q ^ ℓ) :=
      hη.pow_of_coprime u hcop
    have hroot : aeval (η ^ u) F = 0 := by
      have hmin' : cyclotomic (q ^ ℓ) ℚ = minpoly ℚ (η ^ u) :=
        hprim.minpoly_eq_cyclotomic_of_irreducible
          (cyclotomic.irreducible_rat hNpos)
      have hdvd : minpoly ℚ (η ^ u) ∣ F := by
        rw [← hmin']; exact ⟨Q, hQ⟩
      exact (minpoly.dvd_iff.mp hdvd)
    rw [heval] at hroot
    have hqpow : (η ^ u) ^ q = η ^ q := by
      rw [← pow_mul, hu]
      have hexp : (1 + t * q ^ (ℓ - 1)) * q
          = q + t * q ^ ℓ := by
        have h : q ^ (ℓ - 1) * q = q ^ ℓ := by
          conv_rhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ]
        calc (1 + t * q ^ (ℓ - 1)) * q
            = q + t * (q ^ (ℓ - 1) * q) := by ring
          _ = q + t * q ^ ℓ := by rw [h]
      rw [hexp, pow_add, pow_mul, ← pow_mul, mul_comm t (q ^ ℓ), pow_mul,
        hη.pow_eq_one, one_pow, mul_one]
    rw [hqpow] at hroot
    rw [← hroot]
    apply Finset.sum_congr rfl
    intro e' _
    rw [hu, pow_add, pow_mul, ← pow_mul]
    ring_nf
  -- DFT inversion with `ζ_q = η^{q^{ℓ-1}}`.
  have hζq : IsPrimitiveRoot (η ^ (q ^ (ℓ - 1))) q := by
    have h := hη.pow_of_dvd (p := q ^ (ℓ - 1))
      (pow_pos hq.pos _).ne' (pow_dvd_pow q (by omega))
    have hdiv : q ^ ℓ / q ^ (ℓ - 1) = q := by
      have hb : q ^ ℓ = q ^ (ℓ - 1) * q := by
        conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ]
      rw [hb, Nat.mul_div_cancel_left _ (pow_pos hq.pos _)]
    rwa [hdiv] at h
  have hζq0 : η ^ (q ^ (ℓ - 1)) ≠ 0 := pow_ne_zero _ hη0
  have hDFT : (q : ℂ) * (aeval (η ^ q) (f e) * η ^ e) = 0 := by
    have hsum' : ∑ t ∈ range q,
        (η ^ (q ^ (ℓ - 1))) ^ (-((t : ℤ) * e))
          * ∑ e' ∈ range q, aeval (η ^ q) (f e') * η ^ e'
            * (η ^ (q ^ (ℓ - 1))) ^ (t * e') = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      rw [hvanish t, mul_zero]
    simp_rw [Finset.mul_sum] at hsum'
    rw [Finset.sum_comm] at hsum'
    · rw [Finset.sum_eq_single e] at hsum'
      · have hterm : ∀ t ∈ range q,
            (η ^ (q ^ (ℓ - 1))) ^ (-((t : ℤ) * e))
              * (aeval (η ^ q) (f e) * η ^ e
                * (η ^ (q ^ (ℓ - 1))) ^ (t * e))
            = aeval (η ^ q) (f e) * η ^ e := by
          intro t _
          have hpow : (η ^ (q ^ (ℓ - 1))) ^ (-((t : ℤ) * e))
              * (η ^ (q ^ (ℓ - 1))) ^ (t * e) = 1 := by
            rw [← zpow_natCast (η ^ (q ^ (ℓ - 1))) (t * e),
              ← zpow_add₀ hζq0]
            have : -((t : ℤ) * e) + ((t * e : ℕ) : ℤ) = 0 := by
              push_cast; ring
            rw [this, zpow_zero]
          linear_combination
            (aeval (η ^ q) (f e) * η ^ e) * hpow
        rw [Finset.sum_congr rfl hterm, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul] at hsum'
        exact hsum'
      · intro e' he' hee
        rw [Finset.mem_range] at he'
        have hterm : ∀ t ∈ range q,
            (η ^ (q ^ (ℓ - 1))) ^ (-((t : ℤ) * e))
              * (aeval (η ^ q) (f e') * η ^ e'
                * (η ^ (q ^ (ℓ - 1))) ^ (t * e'))
            = (aeval (η ^ q) (f e') * η ^ e')
              * (η ^ (q ^ (ℓ - 1))) ^ ((t : ℤ) * ((e' : ℤ) - e)) := by
          intro t _
          have hpow : (η ^ (q ^ (ℓ - 1))) ^ ((t : ℤ) * ((e' : ℤ) - e))
              = (η ^ (q ^ (ℓ - 1))) ^ (-((t : ℤ) * e))
                * (η ^ (q ^ (ℓ - 1))) ^ (t * e') := by
            rw [← zpow_natCast (η ^ (q ^ (ℓ - 1))) (t * e'),
              ← zpow_add₀ hζq0]
            congr 1
            push_cast
            ring
          rw [hpow]
          ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
          Paqbr82B1.orth_sum hζq he' he, ite_eq_right hee,
          mul_zero]
      · intro hcon
        exact absurd (Finset.mem_range.mpr he) hcon
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have := (mul_eq_zero.mp hDFT).resolve_left hq0
  exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero e hη0)

/-- **Lemma 2.5 coefficient comparison, `ℓ = 1`**: coefficients
`A_e = f_e(η^q) = f_e(1) ∈ ℚ`, and
`∑_{e<q} A_e η^e = 0` for `η` primitive `q`-th root forces
all `A_e` equal (the `J_e` classes carry equal coefficient).
This is 83C1's Lemma 1.1 at `s = 1`. -/
theorem coeff_compare_basis_one89 {q : ℕ} (hq : q.Prime)
    {η : ℂ} (hη : IsPrimitiveRoot η q) (f : ℕ → ℚ[X])
    (hsum : ∑ e ∈ range q, aeval (η ^ q) (f e) * η ^ e = 0)
    {e e' : ℕ} (he : e < q) (he' : e' < q) :
    aeval (η ^ q) (f e) = aeval (η ^ q) (f e') := by
  have hηq : η ^ q = 1 := hη.pow_eq_one
  set c : ℕ → ℕ → ℚ := fun _ j => (f j).eval 1 with hc
  have hA : ∀ j : ℕ, aeval (η ^ q) (f j) = (c 0 j : ℂ) := by
    intro j
    rw [hηq]
    simp [hc, aeval_def, eval₂_at_one]
  have hsum' : ∑ r ∈ range (q ^ (1 - 1)),
      ∑ j ∈ range q, (c r j : ℂ) * η ^ (r + j * q ^ (1 - 1)) = 0 := by
    simp only [Nat.sub_self, pow_zero, range_one, Finset.sum_singleton,
      zero_add, mul_one]
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hA j]
  have hη' : IsPrimitiveRoot η (q ^ 1) := by simpa using hη
  have h := Paqbr83C1.coeff_eq_of_sum_eq_zero83C1 hq (le_refl 1)
    hη' c hsum' (r := 0) (by simp) he he'
  rw [hA e, hA e', h]

/-- **Weighted-mask `J_e` class equality** (Lemma 2.5
coefficient comparison on actual weighted frequency data):
rational weights `a_ξ` on the indexed list `z`, vanishing
mask `∑_ξ a_ξ ζ^{z_ξ} = 0` at a primitive `q^ℓ`-th root,
force equal class sums over the lifts
`{ξ : z_ξ ≡ r + j·q^{ℓ-1} (mod q^ℓ)}` for all `j < q`.
For `a_ξ = 1` this is the equal-multiplicity statement;
in general it is the coefficient comparison splitting a
class modulo `q^{ℓ-1}` into its `q` lifts `J_j`. -/
theorem weighted_mask_class_eq89 {I : Type*} [Fintype I]
    [DecidableEq I] {q ℓ : ℕ} (hq : q.Prime) (hℓ : 1 ≤ ℓ)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (q ^ ℓ)) (hζ0 : ζ ≠ 0)
    (z : I → ℤ) (a : I → ℚ)
    (hmask : ∑ ξ, (a ξ : ℂ) * ζ ^ (z ξ) = 0)
    {r j j' : ℕ} (hr : r < q ^ (ℓ - 1)) (hj : j < q)
    (hj' : j' < q) :
    (∑ ξ ∈ univ.filter
        (fun ξ => (z ξ % ((q ^ ℓ : ℕ) : ℤ)).toNat
          = r + j * q ^ (ℓ - 1)), a ξ)
      = ∑ ξ ∈ univ.filter
          (fun ξ => (z ξ % ((q ^ ℓ : ℕ) : ℤ)).toNat
            = r + j' * q ^ (ℓ - 1)), a ξ := by
  set L : ℕ := q ^ ℓ with hL
  set M : ℕ := q ^ (ℓ - 1) with hM
  have hLpos : 0 < L := pow_pos hq.pos _
  have hζL : ζ ^ ((L : ℕ) : ℤ) = 1 := by
    rw [zpow_natCast]; exact hζ.pow_eq_one
  set res : I → ℕ := fun ξ => (z ξ % ((L : ℕ) : ℤ)).toNat with hres
  set C : ℕ → ℚ := fun t =>
    ∑ ξ ∈ univ.filter (fun ξ => res ξ = t), a ξ with hC
  have hreslt : ∀ ξ : I, res ξ < L := by
    intro ξ
    have h1 : z ξ % ((L : ℕ) : ℤ) < (L : ℤ) :=
      Int.emod_lt_of_pos _ (by exact_mod_cast hLpos)
    have h2 := Int.emod_nonneg (z ξ)
      (by exact_mod_cast hLpos.ne' : ((L : ℕ) : ℤ) ≠ 0)
    simp only [hres]
    omega
  have hterm : ∀ ξ : I, (a ξ : ℂ) * ζ ^ (z ξ)
      = (a ξ : ℂ) * ζ ^ ((res ξ : ℕ) : ℤ) := by
    intro ξ
    have hdecomp : z ξ = (L : ℤ) * (z ξ / (L : ℤ))
        + ((res ξ : ℕ) : ℤ) := by
      simp only [hres]
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _
        (by exact_mod_cast hLpos.ne'))]
      have h := Int.ediv_mul_add_emod (z ξ) (L : ℤ)
      linear_combination -h
    conv_lhs => rw [hdecomp, zpow_add₀ hζ0, _root_.zpow_mul,
      hζL, _root_.one_zpow, one_mul]
  have hsumL : ∑ t ∈ range L, (C t : ℂ) * ζ ^ t = 0 := by
    have h1 : ∑ t ∈ range L, (C t : ℂ) * ζ ^ t
        = ∑ ξ, (a ξ : ℂ) * ζ ^ ((res ξ : ℕ) : ℤ) := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := res) (t := range L)
        (fun ξ _ => Finset.mem_range.mpr (hreslt ξ))
        (f := fun ξ => (a ξ : ℂ) * ζ ^ ((res ξ : ℕ) : ℤ))]
      apply Finset.sum_congr rfl
      intro t _
      rw [hC]
      simp only []
      rw [Rat.cast_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ξ hξ
      have hξ' : res ξ = t :=
        (Finset.mem_filter.mp hξ).2
      rw [hξ']
      simp
    rw [h1, ← Finset.sum_congr rfl (fun ξ _ => hterm ξ)]
    exact hmask
  have hLM : L = M * q := by
    rw [hL, hM]
    conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ]
  have hsum : ∑ r' ∈ range M, ∑ j' ∈ range q,
      ((C (r' + j' * M) : ℚ) : ℂ) * ζ ^ (r' + j' * M) = 0 := by
    rw [← hsumL, hLM, Paqbr82B1.sum_range_mul_top]
  have h := Paqbr83C1.coeff_eq_of_sum_eq_zero83C1 hq hℓ hζ
    (fun r' j' => C (r' + j' * M)) hsum hr hj hj'
  exact h


/-! ## 2. Channel projections on the matched presentation -/

/-- The actual weighted projection is hermitian for a unit root
(paper §2.1). -/
theorem proj_conjTranspose89 {I : Type*} {ζ : ℂ} (_hζ0 : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (n : ℕ) (w : ℕ → ℚ) :
    (proj87B2 ζ z n w)ᴴ = proj87B2 ζ z n w := by
  ext ξ η
  simp only [Matrix.conjTranspose_apply, proj87B2_apply, star_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [star_mul]
  have hw : star ((w x : ℂ)) = (w x : ℂ) := by simp
  have hpow : star (ζ ^ ((x : ℤ) * (z ξ - z η)))
      = ζ ^ ((x : ℤ) * (z η - z ξ)) := by
    rw [Paqbr87B1.star_zpow_unit hstar]
    congr 1
    ring
  rw [hw, hpow, mul_comm]

/-- Row-times-projection expansion in mask form:
`(u_x P)_η = ∑_{y<n} w(y) M_F(ζ^{x-y}) ζ^{y z_η}`
(paper §2.1 row-span equation). -/
theorem vecMul_row_proj89 {I : Type*} [Fintype I] {ζ : ℂ}
    (hζ0 : ζ ≠ 0) (z : I → ℤ) (n : ℕ) (w : ℕ → ℚ) (x : ℤ)
    (η : I) :
    Matrix.vecMul (row87B2 ζ z x) (proj87B2 ζ z n w) η
      = ∑ y ∈ range n, (w y : ℂ) * mask87B2 ζ z (x - (y : ℤ))
          * ζ ^ ((y : ℤ) * z η) := by
  simp only [Matrix.vecMul, dotProduct, row87B2, proj87B2_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [mask87B2, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ξ _
  have hpow : ζ ^ (x * z ξ) * ζ ^ ((y : ℤ) * (z η - z ξ))
      = ζ ^ ((x - (y : ℤ)) * z ξ) * ζ ^ ((y : ℤ) * z η) := by
    rw [← zpow_add₀ hζ0, ← zpow_add₀ hζ0]
    congr 1
    ring
  linear_combination (w y : ℂ) * hpow

/-- **Fixed support rows** for `proj87B2` (paper §2.1):
`u_x P = u_x` for `x ∈ supp w`, from `P² = P` and `w ≥ 0`
alone (87B1 `charRow_fixed_of_mem_supp`, transported). -/
theorem row_fixed_proj89 {I : Type*} [Fintype I] [DecidableEq I]
    {ζ : ℂ} (hζ0 : ζ ≠ 0) (hstar : star ζ = ζ⁻¹) (z : I → ℤ)
    {n : ℕ} (w : ℕ → ℚ) (hw : ∀ x, 0 ≤ w x)
    (hP : proj87B2 ζ z n w * proj87B2 ζ z n w
      = proj87B2 ζ z n w)
    {x : ℕ} (hx : x < n) (hwx : w x ≠ 0) :
    Matrix.vecMul (row87B2 ζ z (x : ℤ)) (proj87B2 ζ z n w)
      = row87B2 ζ z (x : ℤ) := by
  have hproj : Paqbr87B1.weightProj ζ z
        (fun y : Fin n => (y : ℤ)) (fun y : Fin n => w y.val)
      = proj87B2 ζ z n w := by
    rw [Paqbr88B1.weightProj_eq_proj88 hζ0 hstar z n
      (fun y : Fin n => w y.val)]
    ext ξ η
    rw [proj87B2_apply, proj87B2_apply]
    apply Finset.sum_congr rfl
    intro y hy
    rw [Finset.mem_range] at hy
    simp [hy]
  have horth : Paqbr87B1.IsOrthProj
      (Paqbr87B1.weightProj ζ z (fun y : Fin n => (y : ℤ))
        (fun y : Fin n => w y.val)) := by
    constructor
    · exact Paqbr87B1.weightProj_conjTranspose hζ0 hstar z _ _
    · rw [hproj]; exact hP
  have hfix := Paqbr87B1.charRow_fixed_of_mem_supp ζ z
    (fun y : Fin n => (y : ℤ))
    (fun y => hw y.val) horth (x := ⟨x, hx⟩) hwx
  funext η
  have h := congrFun hfix η
  rw [hproj] at h
  simp only [Paqbr87B1.rowMul, Paqbr87B1.charRow] at h
  simp only [Matrix.vecMul, dotProduct, row87B2]
  exact h

/-- **Channel rows are fixed** (Lemma 2.3): on the matched
presentation, if `P(F,w)` is an orthogonal projection and
`w(s+qt) ≠ 0`, then the channel row `u'_t` is fixed by the
channel projection `Q_s = P(F', w_s)`.  Derived from the
original fixed row `u_{s+qt}` evaluated at `(g, 0)`, using
the mask identity `mask_matched87B2` (cross-channel masks
vanish, same-channel masks are `q` times the channel mask). -/
theorem channel_row_fixed89 {G : Type*} [Fintype G]
    [DecidableEq G] {ζ : ℂ} {q T : ℕ} (hq : 0 < q) (hT : 0 < T)
    (hζ : IsPrimitiveRoot ζ (q * T)) (hζ0 : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : G → ℤ) (w : ℕ → ℚ)
    (hw : ∀ x, 0 ≤ w x)
    (hP : proj87B2 ζ (matchedFreq87B2 z q T) (q * T) w
        * proj87B2 ζ (matchedFreq87B2 z q T) (q * T) w
      = proj87B2 ζ (matchedFreq87B2 z q T) (q * T) w)
    {s t : ℕ} (hs : s < q) (ht : t < T)
    (hwt : w (s + q * t) ≠ 0) :
    Matrix.vecMul (row87B2 (ζ ^ q) z (t : ℤ))
        (proj87B2 (ζ ^ q) z T (channelWeight87B2 q w s))
      = row87B2 (ζ ^ q) z (t : ℤ) := by
  have hxlt : s + q * t < q * T := by
    have h1 : s + q * t < q * (t + 1) := by
      rw [Nat.mul_succ]; omega
    have h2 : q * (t + 1) ≤ q * T := Nat.mul_le_mul_left q ht
    omega
  have hfix := row_fixed_proj89 hζ0 hstar (matchedFreq87B2 z q T) w hw
    hP hxlt hwt
  funext g
  -- Original fixed-row equation at `(g, 0)`, in mask form.
  have heq : ∑ y ∈ range (q * T), (w y : ℂ)
        * mask87B2 ζ (matchedFreq87B2 z q T)
            (((s + q * t : ℕ) : ℤ) - (y : ℤ))
        * ζ ^ ((y : ℤ) * matchedFreq87B2 z q T (g, (⟨0, hq⟩ : Fin q)))
      = ζ ^ (((s + q * t : ℕ) : ℤ)
          * matchedFreq87B2 z q T (g, (⟨0, hq⟩ : Fin q))) := by
    have h := congrFun hfix (g, (⟨0, hq⟩ : Fin q))
    rw [vecMul_row_proj89 hζ0] at h
    simpa [row87B2] using h
  -- Reindex `y = r + q*h`; only `r = s` survives.
  have hsum : ∑ y ∈ range (q * T), (w y : ℂ)
        * mask87B2 ζ (matchedFreq87B2 z q T)
            (((s + q * t : ℕ) : ℤ) - (y : ℤ))
        * ζ ^ ((y : ℤ) * matchedFreq87B2 z q T (g, (⟨0, hq⟩ : Fin q)))
      = ∑ h ∈ range T, (w (s + q * h) : ℂ)
          * ((q : ℂ) * mask87B2 (ζ ^ q) z ((t : ℤ) - (h : ℤ)))
          * ζ ^ (((s + q * h : ℕ) : ℤ) * z g) := by
    rw [Paqbr82B1.sum_range_mul_top q T]
    rw [Finset.sum_eq_single s]
    · apply Finset.sum_congr rfl
      intro h hh
      rw [Finset.mem_range] at hh
      rw [show s + h * q = s + q * h by ring]
      have hmask := mask_matched87B2 hq hT hζ hζ0 z hs hs t h
      rw [ite_eq_left rfl] at hmask
      have hfreq : matchedFreq87B2 z q T (g, (⟨0, hq⟩ : Fin q)) = z g := by
        simp [matchedFreq87B2]
      rw [hfreq, hmask]
    · intro r hr hrs
      rw [Finset.mem_range] at hr
      apply Finset.sum_eq_zero
      intro h hh
      rw [Finset.mem_range] at hh
      rw [show r + h * q = r + q * h by ring]
      have hmask := mask_matched87B2 hq hT hζ hζ0 z hs hr t h
      rw [ite_eq_right (fun h => hrs h.symm)] at hmask
      rw [hmask]
      simp
    · intro hcon
      exact absurd (Finset.mem_range.mpr hs) hcon
  rw [hsum] at heq
  -- Divide out the phase `ζ^{s z_g}`.
  have hphase : ζ ^ (((s + q * t : ℕ) : ℤ)
        * matchedFreq87B2 z q T (g, (⟨0, hq⟩ : Fin q)))
      = ζ ^ ((s : ℤ) * z g) * (ζ ^ q) ^ ((t : ℤ) * z g) := by
    have hfreq : matchedFreq87B2 z q T (g, (⟨0, hq⟩ : Fin q)) = z g := by
      simp [matchedFreq87B2]
    rw [hfreq, ← zpow_natCast ζ q, ← _root_.zpow_mul, ← zpow_add₀ hζ0]
    congr 1
    push_cast
    ring
  rw [hphase] at heq
  have hterm : ∀ h : ℕ, (w (s + q * h) : ℂ)
        * ((q : ℂ) * mask87B2 (ζ ^ q) z ((t : ℤ) - (h : ℤ)))
        * ζ ^ (((s + q * h : ℕ) : ℤ) * z g)
      = ζ ^ ((s : ℤ) * z g)
        * ((channelWeight87B2 q w s h : ℂ)
          * mask87B2 (ζ ^ q) z ((t : ℤ) - (h : ℤ))
          * (ζ ^ q) ^ ((h : ℤ) * z g)) := by
    intro h
    have hpow : ζ ^ (((s + q * h : ℕ) : ℤ) * z g)
        = ζ ^ ((s : ℤ) * z g) * (ζ ^ q) ^ ((h : ℤ) * z g) := by
      rw [← zpow_natCast ζ q, ← _root_.zpow_mul, ← zpow_add₀ hζ0]
      congr 1
      push_cast
      ring
    rw [hpow]
    simp only [channelWeight87B2]
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun h _ => hterm h),
    ← Finset.mul_sum] at heq
  have hphase0 : ζ ^ ((s : ℤ) * z g) ≠ 0 := zpow_ne_zero _ hζ0
  have heq' : ∑ h ∈ range T, (channelWeight87B2 q w s h : ℂ)
        * mask87B2 (ζ ^ q) z ((t : ℤ) - (h : ℤ))
        * (ζ ^ q) ^ ((h : ℤ) * z g)
      = (ζ ^ q) ^ ((t : ℤ) * z g) :=
    mul_left_cancel₀ hphase0 heq
  -- Channel row expansion is exactly the left side.
  rw [vecMul_row_proj89 (pow_ne_zero q hζ0)]
  simpa [row87B2] using heq'

/-- **Channel projections are orthogonal projections**
(Lemma 2.3): each `Q_s = P(F', w_s)` satisfies
`Q_sᴴ = Q_s`, `Q_s² = Q_s`, derived from `P(F,w)` being an
orthogonal projection on the matched presentation.  The
square uses that channel support rows are fixed
(`channel_row_fixed89`); no rank hypothesis. -/
theorem channel_proj_isProj89 {G : Type*} [Fintype G]
    [DecidableEq G] {ζ : ℂ} {q T : ℕ} (hq : 0 < q) (hT : 0 < T)
    (hζ : IsPrimitiveRoot ζ (q * T)) (hζ0 : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : G → ℤ) (w : ℕ → ℚ)
    (hw : ∀ x, 0 ≤ w x)
    (hP : proj87B2 ζ (matchedFreq87B2 z q T) (q * T) w
        * proj87B2 ζ (matchedFreq87B2 z q T) (q * T) w
      = proj87B2 ζ (matchedFreq87B2 z q T) (q * T) w)
    {s : ℕ} (hs : s < q) :
    (proj87B2 (ζ ^ q) z T (channelWeight87B2 q w s))ᴴ
        = proj87B2 (ζ ^ q) z T (channelWeight87B2 q w s)
      ∧ proj87B2 (ζ ^ q) z T (channelWeight87B2 q w s)
          * proj87B2 (ζ ^ q) z T (channelWeight87B2 q w s)
        = proj87B2 (ζ ^ q) z T (channelWeight87B2 q w s) := by
  have hstarq : star (ζ ^ q) = (ζ ^ q)⁻¹ := by
    rw [star_pow, hstar, inv_pow]
  refine ⟨proj_conjTranspose89 (pow_ne_zero q hζ0) hstarq z T _, ?_⟩
  ext g g'
  rw [Matrix.mul_apply, proj87B2_apply]
  -- Expand the first factor and swap sums.
  have hexp : ∑ g'' : G, proj87B2 (ζ ^ q) z T
        (channelWeight87B2 q w s) g g''
      * proj87B2 (ζ ^ q) z T (channelWeight87B2 q w s) g'' g'
    = ∑ t ∈ range T, (channelWeight87B2 q w s t : ℂ)
        * (ζ ^ q) ^ (-((t : ℤ) * z g))
        * Matrix.vecMul (row87B2 (ζ ^ q) z (t : ℤ))
            (proj87B2 (ζ ^ q) z T (channelWeight87B2 q w s)) g' := by
    simp only [proj87B2_apply, Finset.sum_mul, Matrix.vecMul,
      dotProduct, row87B2]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g'' _
    have hpow : (ζ ^ q) ^ ((t : ℤ) * (z g'' - z g))
        = (ζ ^ q) ^ (-((t : ℤ) * z g)) * (ζ ^ q) ^ ((t : ℤ) * z g'') := by
      rw [← zpow_add₀ (pow_ne_zero q hζ0)]
      congr 1
      ring
    rw [hpow]
    ring
  rw [hexp]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.mem_range] at ht
  by_cases hwt : channelWeight87B2 q w s t = 0
  · simp [hwt]
  · have hwt' : w (s + q * t) ≠ 0 := by
      intro h0
      apply hwt
      simp [channelWeight87B2, h0]
    have hfix := channel_row_fixed89 hq hT hζ hζ0 hstar z w hw hP
      hs ht hwt'
    rw [hfix]
    simp only [row87B2]
    have hpow : (ζ ^ q) ^ (-((t : ℤ) * z g))
          * (ζ ^ q) ^ ((t : ℤ) * z g')
        = (ζ ^ q) ^ ((t : ℤ) * (z g' - z g)) := by
      rw [← zpow_add₀ (pow_ne_zero q hζ0)]
      congr 1
      ring
    linear_combination (channelWeight87B2 q w s t : ℂ) * hpow


/-! ## 3. Matched presentation from equal multiplicities -/

/-- **Matched presentation construction** (Lemma 2.3 matching
existence): equal multiplicities
`cnt z (qT) (s+jT) = cnt z (qT) s` for all `s < T`, `j < q`
(88B1's output when `F[qT] = 0`) give an index equivalence
`e : G × Fin q ≃ I` where `G` is the disjoint union of the
base fibers `{ξ : z_ξ ≡ s (mod qT)}`, `s < T`, the base list
`z' g = s ∈ [0,T)`, and `z (e (g,j)) ≡ z' g + jT (mod qT)`.
The fiber cardinality of `z'` at `s` is `cnt z (qT) s`. -/
theorem exists_matched89.{u} {I : Type u} [Fintype I] [DecidableEq I]
    {q T : ℕ} (hq : 0 < q) (hT : 0 < T) (z : I → ℤ)
    (hcnt : ∀ s : ℕ, s < T → ∀ j : ℕ, j < q →
      cnt87B2 z (q * T) (s + j * T) = cnt87B2 z (q * T) s) :
    ∃ (G : Type u) (_ : Fintype G) (_ : DecidableEq G)
      (z' : G → ℤ) (e : G × Fin q ≃ I),
      (∀ g : G, 0 ≤ z' g ∧ z' g < T)
      ∧ (∀ (g : G) (j : Fin q),
          (z (e (g, j)) % ((q * T : ℕ) : ℤ)).toNat
            = (z' g).toNat + j.val * T)
      ∧ (∀ s : ℕ, s < T →
          (univ.filter (fun g : G => z' g = (s : ℤ))).card
            = cnt87B2 z (q * T) s) := by
  classical
  set res : I → ℕ := fun ξ => (z ξ % ((q * T : ℕ) : ℤ)).toNat
    with hres
  set Fib : ℕ → Type _ := fun a => {ξ : I // res ξ = a} with hFib
  have hcard : ∀ (s : ℕ) (hs : s < T) (j : ℕ) (hj : j < q),
      Fintype.card (Fib s) = Fintype.card (Fib (s + j * T)) := by
    intro s hs j hj
    show Fintype.card {ξ : I // res ξ = s}
      = Fintype.card {ξ : I // res ξ = s + j * T}
    rw [Fintype.card_subtype, Fintype.card_subtype]
    show (univ.filter (fun ξ => res ξ = s)).card
      = (univ.filter (fun ξ => res ξ = s + j * T)).card
    have h1 : cnt87B2 z (q * T) s
        = (univ.filter (fun ξ => res ξ = s)).card := rfl
    have h2 : cnt87B2 z (q * T) (s + j * T)
        = (univ.filter (fun ξ => res ξ = s + j * T)).card := rfl
    rw [← h1, ← h2, hcnt s hs j hj]
  -- Fiber equivalences from equal cardinalities.
  set φ : ∀ (s : Fin T) (j : Fin q),
      Fib s.val ≃ Fib (s.val + j.val * T) := fun s j =>
    (Fintype.equivFinOfCardEq (hcard s.val s.isLt j.val j.isLt)).trans
      (Fintype.equivFinOfCardEq rfl).symm with hφ
  refine ⟨Σ s : Fin T, Fib s.val, inferInstance, inferInstance,
    fun g => (g.1.val : ℤ), ?_, ?_, ?_, ?_⟩
  · -- The equivalence `G × Fin q ≃ I`, via bijectivity.
    apply Equiv.ofBijective (fun p => (φ p.1.1 p.2 p.1.2).1)
    constructor
    · rintro ⟨⟨s, ξ₀⟩, j⟩ ⟨⟨s', ξ₀'⟩, j'⟩ h
      have hres1 : res (φ s j ξ₀).1 = s.val + j.val * T :=
        (φ s j ξ₀).2
      have hres2 : res (φ s' j' ξ₀').1 = s'.val + j'.val * T :=
        (φ s' j' ξ₀').2
      have heq : s.val + j.val * T = s'.val + j'.val * T := by
        have h' : (φ s j ξ₀).1 = (φ s' j' ξ₀').1 := h
        rw [← hres1, ← hres2, h']
      have hs : s = s' := by
        apply Fin.ext
        have hmod : (s.val + j.val * T) % T
            = (s'.val + j'.val * T) % T := by rw [heq]
        rwa [Nat.mul_comm j.val T, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt s.isLt, Nat.mul_comm j'.val T,
          Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt s'.isLt] at hmod
      have hj : j = j' := by
        apply Fin.ext
        have hdiv : (s.val + j.val * T) / T
            = (s'.val + j'.val * T) / T := by rw [heq]
        rwa [Nat.mul_comm j.val T, Nat.add_mul_div_left _ _ hT,
          Nat.div_eq_of_lt s.isLt, zero_add,
          Nat.mul_comm j'.val T, Nat.add_mul_div_left _ _ hT,
          Nat.div_eq_of_lt s'.isLt, zero_add] at hdiv
      subst hs
      subst hj
      congr 1
      congr 1
      exact (φ s j).injective (Subtype.ext h)
    · intro ξ
      set a := res ξ with ha
      have ha_lt : a < q * T := by
        have h1 : z ξ % ((q * T : ℕ) : ℤ) < ((q * T : ℕ) : ℤ) :=
          Int.emod_lt_of_pos _ (by exact_mod_cast Nat.mul_pos hq hT)
        have h2 := Int.emod_nonneg (z ξ)
          (by exact_mod_cast (Nat.mul_pos hq hT).ne' :
            ((q * T : ℕ) : ℤ) ≠ 0)
        show (z ξ % ((q * T : ℕ) : ℤ)).toNat < q * T
        omega
      exact ⟨(⟨⟨a % T, Nat.mod_lt a hT⟩,
        (φ ⟨a % T, Nat.mod_lt a hT⟩
          ⟨a / T, by
            rw [Nat.div_lt_iff_lt_mul hT]
            omega⟩).symm ⟨ξ, by
          show res ξ = a % T + (a / T) * T
          rw [Nat.mul_comm (a / T) T]
          exact (Nat.mod_add_div a T).symm⟩⟩,
        ⟨a / T, by
          rw [Nat.div_lt_iff_lt_mul hT]
          omega⟩),
        congrArg Subtype.val (Equiv.apply_symm_apply _ _)⟩
  · intro g
    constructor
    · exact Int.natCast_nonneg _
    · show (g.1.val : ℤ) < (T : ℤ)
      exact_mod_cast g.1.isLt
  · intro g j
    show res (φ g.1 j g.2).1 = (g.1.val : ℤ).toNat + j.val * T
    rw [(φ g.1 j g.2).2, Int.toNat_natCast]
  · intro s hs
    have hfilter : univ.filter
          (fun g : Σ s : Fin T, Fib s.val => (g.1.val : ℤ) = (s : ℤ))
        = univ.filter (fun g : Σ s : Fin T, Fib s.val =>
            g.1 = ⟨s, hs⟩) := by
      apply Finset.filter_congr
      intro g _
      constructor
      · intro h
        apply Fin.ext
        exact_mod_cast h
      · intro h
        rw [h]
    rw [hfilter]
    have hcard' : (univ.filter
          (fun g : Σ s : Fin T, Fib s.val => g.1 = ⟨s, hs⟩)).card
        = Fintype.card (Fib s) := by
      rw [← Fintype.card_subtype]
      apply Fintype.card_congr
      exact ⟨fun g => ⟨g.1.2.1,
          g.1.2.2.trans (congrArg Fin.val g.2)⟩,
        fun ξ => ⟨⟨⟨s, hs⟩, ξ⟩, rfl⟩,
        fun g => by
          obtain ⟨⟨s', ξ⟩, hs'⟩ := g
          have hs'' : s' = ⟨s, hs⟩ := hs'
          subst hs''
          rfl,
        fun ξ => rfl⟩
    rw [hcard']
    show Fintype.card (Fib s) = cnt87B2 z (q * T) s
    show Fintype.card {ξ : I // res ξ = s} = cnt87B2 z (q * T) s
    rw [Fintype.card_subtype]
    rfl

/-- Equal residues give divisibility of the difference. -/
theorem dvd_sub_of_emod_eq89 {L : ℤ} {a b : ℤ}
    (h : a % L = b % L) : L ∣ a - b := by
  refine ⟨a / L - b / L, ?_⟩
  have ha := Int.ediv_mul_add_emod a L
  have hb := Int.ediv_mul_add_emod b L
  calc a - b = (a / L * L + a % L) - (b / L * L + b % L) := by
        rw [ha, hb]
    _ = L * (a / L - b / L) := by rw [h]; ring

/-- Frequencies congruent modulo `L` give the same character
values at a primitive `L`-th root: if `ζ^L = 1` and
`L ∣ b - a` then `ζ^{d·b} = ζ^{d·a}`. -/
theorem zpow_eq_of_dvd_sub89 {ζ : ℂ} (hζ0 : ζ ≠ 0) {L : ℕ}
    (hζL : ζ ^ ((L : ℕ) : ℤ) = 1) {a b d : ℤ}
    (h : (L : ℤ) ∣ b - a) : ζ ^ (d * b) = ζ ^ (d * a) := by
  obtain ⟨k, hk⟩ := h
  have hexp : d * b = d * a + ((L : ℕ) : ℤ) * (d * k) := by
    linear_combination d * hk
  rw [hexp, zpow_add₀ hζ0,
    _root_.zpow_mul ζ ((L : ℕ) : ℤ) (d * k), hζL, _root_.one_zpow,
    mul_one]

/-- Mask transport across the matched presentation:
`M_{F'}(ζ^d) = M_F(ζ^d)` where `F'` is the matched list. -/
theorem mask_matched_transport89 {I G : Type*} [Fintype I]
    [Fintype G] {ζ : ℂ} {q T : ℕ} (hq : 0 < q) (hT : 0 < T)
    (hζ : IsPrimitiveRoot ζ (q * T)) (hζ0 : ζ ≠ 0)
    (z : I → ℤ) (z' : G → ℤ) (e : G × Fin q ≃ I)
    (hz' : ∀ g : G, 0 ≤ z' g ∧ z' g < T)
    (hres : ∀ (g : G) (j : Fin q),
      (z (e (g, j)) % ((q * T : ℕ) : ℤ)).toNat
        = (z' g).toNat + j.val * T)
    (d : ℤ) :
    mask87B2 ζ (matchedFreq87B2 z' q T) d = mask87B2 ζ z d := by
  have hζL : ζ ^ (((q * T : ℕ)) : ℤ) = 1 := by
    rw [zpow_natCast]; exact hζ.pow_eq_one
  rw [mask87B2, mask87B2, ← Equiv.sum_comp e
    (fun ξ => ζ ^ (d * z ξ))]
  apply Finset.sum_congr rfl
  rintro ⟨g, j⟩ _
  apply zpow_eq_of_dvd_sub89 hζ0 hζL
  -- `z (e (g,j)) ≡ z' g + jT (mod qT)`.
  have hlt : (z' g).toNat + j.val * T < q * T := by
    have h1 : (z' g).toNat < T := by
      have := (hz' g).2
      omega
    calc (z' g).toNat + j.val * T < T + (q - 1) * T := by
          have h2 : j.val * T ≤ (q - 1) * T :=
            Nat.mul_le_mul_right T (by omega)
          omega
      _ = q * T := by
          have : T + (q - 1) * T = (1 + (q - 1)) * T := by ring
          rw [this, Nat.add_sub_cancel' hq]
  have hmod : z (e (g, j)) % ((q * T : ℕ) : ℤ)
      = ((z' g).toNat + j.val * T : ℕ) := by
    have hnonneg := Int.emod_nonneg (z (e (g, j)))
      (by exact_mod_cast (Nat.mul_pos hq hT).ne' :
        ((q * T : ℕ) : ℤ) ≠ 0)
    have h := hres g j
    omega
  have hfreq : matchedFreq87B2 z' q T (g, j)
      = ((z' g).toNat + j.val * T : ℕ) := by
    simp only [matchedFreq87B2]
    push_cast
    rw [Int.toNat_of_nonneg (hz' g).1]
  rw [hfreq]
  apply dvd_sub_of_emod_eq89
  rw [hmod, Int.emod_eq_of_lt (by positivity)
    (by exact_mod_cast hlt)]

/-- Projection transport across the matched presentation:
entries of `P(F_matched, w)` are entries of `P(F, w)` at the
corresponding indices. -/
theorem proj_matched_transport89 {I G : Type*} [Fintype I]
    [Fintype G] {ζ : ℂ} {q T : ℕ} (hq : 0 < q) (hT : 0 < T)
    (hζ : IsPrimitiveRoot ζ (q * T)) (hζ0 : ζ ≠ 0)
    (z : I → ℤ) (z' : G → ℤ) (e : G × Fin q ≃ I)
    (hz' : ∀ g : G, 0 ≤ z' g ∧ z' g < T)
    (hres : ∀ (g : G) (j : Fin q),
      (z (e (g, j)) % ((q * T : ℕ) : ℤ)).toNat
        = (z' g).toNat + j.val * T)
    (w : ℕ → ℚ) (α β : G × Fin q) :
    proj87B2 ζ (matchedFreq87B2 z' q T) (q * T) w α β
      = proj87B2 ζ z (q * T) w (e α) (e β) := by
  have hζL : ζ ^ (((q * T : ℕ)) : ℤ) = 1 := by
    rw [zpow_natCast]; exact hζ.pow_eq_one
  rw [proj87B2_apply, proj87B2_apply]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  obtain ⟨g, j⟩ := α
  obtain ⟨g', j'⟩ := β
  have hdvd : ((q * T : ℕ) : ℤ)
      ∣ (z (e (g', j')) - z (e (g, j)))
        - (matchedFreq87B2 z' q T (g', j')
          - matchedFreq87B2 z' q T (g, j)) := by
    have h1 : ((q * T : ℕ) : ℤ)
        ∣ z (e (g', j')) - matchedFreq87B2 z' q T (g', j') := by
      have hlt : (z' g').toNat + j'.val * T < q * T := by
        have h1 : (z' g').toNat < T := by
          have := (hz' g').2
          omega
        calc (z' g').toNat + j'.val * T < T + (q - 1) * T := by
              have h2 : j'.val * T ≤ (q - 1) * T :=
                Nat.mul_le_mul_right T (by omega)
              omega
          _ = q * T := by
              have : T + (q - 1) * T = (1 + (q - 1)) * T := by ring
              rw [this, Nat.add_sub_cancel' hq]
      have hmod : z (e (g', j')) % ((q * T : ℕ) : ℤ)
          = ((z' g').toNat + j'.val * T : ℕ) := by
        have hnonneg := Int.emod_nonneg (z (e (g', j')))
          (by exact_mod_cast (Nat.mul_pos hq hT).ne' :
            ((q * T : ℕ) : ℤ) ≠ 0)
        have h := hres g' j'
        omega
      have hfreq : matchedFreq87B2 z' q T (g', j')
          = ((z' g').toNat + j'.val * T : ℕ) := by
        simp only [matchedFreq87B2]
        push_cast
        rw [Int.toNat_of_nonneg (hz' g').1]
      rw [hfreq]
      apply dvd_sub_of_emod_eq89
      rw [hmod, Int.emod_eq_of_lt (by positivity)
        (by exact_mod_cast hlt)]
    have h2 : ((q * T : ℕ) : ℤ)
        ∣ z (e (g, j)) - matchedFreq87B2 z' q T (g, j) := by
      have hlt : (z' g).toNat + j.val * T < q * T := by
        have h1 : (z' g).toNat < T := by
          have := (hz' g).2
          omega
        calc (z' g).toNat + j.val * T < T + (q - 1) * T := by
              have h2 : j.val * T ≤ (q - 1) * T :=
                Nat.mul_le_mul_right T (by omega)
              omega
          _ = q * T := by
              have : T + (q - 1) * T = (1 + (q - 1)) * T := by ring
              rw [this, Nat.add_sub_cancel' hq]
      have hmod : z (e (g, j)) % ((q * T : ℕ) : ℤ)
          = ((z' g).toNat + j.val * T : ℕ) := by
        have hnonneg := Int.emod_nonneg (z (e (g, j)))
          (by exact_mod_cast (Nat.mul_pos hq hT).ne' :
            ((q * T : ℕ) : ℤ) ≠ 0)
        have h := hres g j
        omega
      have hfreq : matchedFreq87B2 z' q T (g, j)
          = ((z' g).toNat + j.val * T : ℕ) := by
        simp only [matchedFreq87B2]
        push_cast
        rw [Int.toNat_of_nonneg (hz' g).1]
      rw [hfreq]
      apply dvd_sub_of_emod_eq89
      rw [hmod, Int.emod_eq_of_lt (by positivity)
        (by exact_mod_cast hlt)]
    have hsub := dvd_sub h1 h2
    convert hsub using 1
    ring
  have h := zpow_eq_of_dvd_sub89 hζ0 hζL (d := (x : ℤ)) hdvd
  exact h.symm

/-- The matched projection is an orthogonal projection iff
the original is (square transported entrywise). -/
theorem proj_matched_sq89 {I G : Type*} [Fintype I] [Fintype G]
    {ζ : ℂ} {q T : ℕ} (hq : 0 < q) (hT : 0 < T)
    (hζ : IsPrimitiveRoot ζ (q * T)) (hζ0 : ζ ≠ 0)
    (z : I → ℤ) (z' : G → ℤ) (e : G × Fin q ≃ I)
    (hz' : ∀ g : G, 0 ≤ z' g ∧ z' g < T)
    (hres : ∀ (g : G) (j : Fin q),
      (z (e (g, j)) % ((q * T : ℕ) : ℤ)).toNat
        = (z' g).toNat + j.val * T)
    (w : ℕ → ℚ)
    (hP : proj87B2 ζ z (q * T) w * proj87B2 ζ z (q * T) w
      = proj87B2 ζ z (q * T) w) :
    proj87B2 ζ (matchedFreq87B2 z' q T) (q * T) w
        * proj87B2 ζ (matchedFreq87B2 z' q T) (q * T) w
      = proj87B2 ζ (matchedFreq87B2 z' q T) (q * T) w := by
  ext α β
  rw [Matrix.mul_apply, proj_matched_transport89 hq hT hζ hζ0 z z' e
    hz' hres w α β]
  have hsum : ∑ γ : G × Fin q,
        proj87B2 ζ (matchedFreq87B2 z' q T) (q * T) w α γ
        * proj87B2 ζ (matchedFreq87B2 z' q T) (q * T) w γ β
      = ∑ ξ : I, proj87B2 ζ z (q * T) w (e α) ξ
          * proj87B2 ζ z (q * T) w ξ (e β) := by
    rw [← Equiv.sum_comp e
      (fun ξ => proj87B2 ζ z (q * T) w (e α) ξ
        * proj87B2 ζ z (q * T) w ξ (e β))]
    apply Finset.sum_congr rfl
    intro γ _
    rw [proj_matched_transport89 hq hT hζ hζ0 z z' e hz' hres w α γ,
      proj_matched_transport89 hq hT hζ hζ0 z z' e hz' hres w γ β]
  rw [hsum, ← Matrix.mul_apply, hP]

/-- Component weights agree across the matched presentation
(adjacency depends only on the mask, which transports). -/
theorem compWeight_matched_transport89 {I G : Type*}
    [Fintype I] [Fintype G] {ζ : ℂ} {q T : ℕ} (hq : 0 < q)
    (hT : 0 < T) (hζ : IsPrimitiveRoot ζ (q * T)) (hζ0 : ζ ≠ 0)
    (z : I → ℤ) (z' : G → ℤ) (e : G × Fin q ≃ I)
    (hz' : ∀ g : G, 0 ≤ z' g ∧ z' g < T)
    (hres : ∀ (g : G) (j : Fin q),
      (z (e (g, j)) % ((q * T : ℕ) : ℤ)).toNat
        = (z' g).toNat + j.val * T)
    (w : ℕ → ℚ) (x : ℕ) :
    compWeight88 ζ (matchedFreq87B2 z' q T) (q * T) w x
      = compWeight88 ζ z (q * T) w x := by
  have hadj : ∀ a b : ℕ,
      adjSupp87B2 ζ (matchedFreq87B2 z' q T) (q * T) w a b
        ↔ adjSupp87B2 ζ z (q * T) w a b := by
    intro a b
    rw [Paqbr88B1.adjSupp_iff_mask88, Paqbr88B1.adjSupp_iff_mask88]
    have hmask : Paqbr88B1.mask88 ζ (matchedFreq87B2 z' q T)
          ((a : ℤ) - (b : ℤ))
        = Paqbr88B1.mask88 ζ z ((a : ℤ) - (b : ℤ)) :=
      mask_matched_transport89 hq hT hζ hζ0 z z' e hz' hres _
    rw [hmask]
  have hcomp : ∀ a b : ℕ,
      compSupp87B2 ζ (matchedFreq87B2 z' q T) (q * T) w a b
        ↔ compSupp87B2 ζ z (q * T) w a b := by
    intro a b
    constructor
    · intro h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hadj' ih =>
        exact Relation.ReflTransGen.tail ih ((hadj _ _).mp hadj')
    · intro h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hadj' ih =>
        exact Relation.ReflTransGen.tail ih ((hadj _ _).mpr hadj')
  rw [compWeight88, compWeight88]
  congr 1
  ext y
  simp only [mem_compClass88]
  rw [hcomp x y]

/-- **(2.7) modulo `L`**: multiplicity of a residue class
modulo `L` times total weight is at most `1`, for the actual
weighted projection (entries on a residue fiber are all
`σ`).  Rational form. -/
theorem cnt_mul_total_le_one89 {I : Type*} [Fintype I]
    [DecidableEq I] {ζ : ℂ} {L : ℕ} (hL : 0 < L)
    (hζ0 : ζ ≠ 0) (hstar : star ζ = ζ⁻¹)
    (hζL : ζ ^ ((L : ℕ) : ℤ) = 1) (z : I → ℤ) (w : ℕ → ℚ)
    (hP : proj87B2 ζ z L w * proj87B2 ζ z L w
      = proj87B2 ζ z L w)
    (a : ℕ) :
    (cnt87B2 z L a : ℚ) * total87B2 L w ≤ 1 := by
  set z' : I → ℤ := fun ξ => ((z ξ % ((L : ℕ) : ℤ)).toNat : ℤ)
    with hz'
  have hPσ : ∀ ξ η : I, z' ξ = (a : ℤ) → z' η = (a : ℤ) →
      proj87B2 ζ z L w ξ η = ((total87B2 L w : ℝ) : ℂ) := by
    intro ξ η hξ hη
    rw [proj87B2_apply]
    have hdvd : (L : ℤ) ∣ z η - z ξ := by
      have hmodξ : z ξ % (L : ℤ) = (a : ℤ) := by
        have hnonneg := Int.emod_nonneg (z ξ)
          (by exact_mod_cast hL.ne' : (L : ℤ) ≠ 0)
        simp only [hz'] at hξ
        omega
      have hmodη : z η % (L : ℤ) = (a : ℤ) := by
        have hnonneg := Int.emod_nonneg (z η)
          (by exact_mod_cast hL.ne' : (L : ℤ) ≠ 0)
        simp only [hz'] at hη
        omega
      exact dvd_sub_of_emod_eq89 (by rw [hmodη, hmodξ])
    have hterm : ∀ x ∈ range L,
        (w x : ℂ) * ζ ^ ((x : ℤ) * (z η - z ξ)) = (w x : ℂ) := by
      intro x _
      obtain ⟨k, hk⟩ := hdvd
      have hexp : (x : ℤ) * (z η - z ξ)
          = ((L : ℕ) : ℤ) * ((x : ℤ) * k) := by
        rw [hk]
        ring
      rw [hexp, _root_.zpow_mul, hζL, _root_.one_zpow, mul_one]
    rw [Finset.sum_congr rfl hterm]
    simp [total87B2]
  have hbound := card_mul_le_one87B2
    (proj_conjTranspose89 hζ0 hstar z L w) hP z' (a : ℤ) hPσ
  have hcard : (fiber87B2 z' (a : ℤ)).card = cnt87B2 z L a := by
    rw [fiber87B2, cnt87B2]
    congr 1
    apply Finset.filter_congr
    intro ξ _
    simp only [hz']
    constructor
    · intro h
      exact_mod_cast h
    · intro h
      rw [h]
  rw [hcard] at hbound
  have hreal : ((cnt87B2 z L a : ℚ) * total87B2 L w : ℝ) ≤ 1 := by
    push_cast
    exact hbound
  exact_mod_cast hreal


/-! ## 4. Lemma 2.4: full component formula -/

/-- Multiplicity of a base residue for a list with values in
`[0,T)` is the fiber cardinality. -/
theorem cnt_eq_fiber_of_lt89 {G : Type*} [Fintype G]
    [DecidableEq G] {T : ℕ} (_hT : 0 < T) (z' : G → ℤ)
    (hz' : ∀ g : G, 0 ≤ z' g ∧ z' g < T)
    {s : ℕ} (_hs : s < T) :
    cnt87B2 z' T s
      = (univ.filter (fun g : G => z' g = (s : ℤ))).card := by
  rw [cnt87B2]
  congr 1
  apply Finset.filter_congr
  intro g _
  have hmod : z' g % ((T : ℕ) : ℤ) = z' g :=
    Int.emod_eq_of_lt (hz' g).1 (by exact_mod_cast (hz' g).2)
  constructor
  · intro h
    rw [hmod] at h
    have h1 : (z' g).toNat = s := h
    have h2 := Int.toNat_of_nonneg (hz' g).1
    omega
  · intro h
    rw [hmod, h, Int.toNat_natCast]

/-- **Song–Wang Lemma 2.4, full component formula**: in
`Z_{q^b}` (`q` prime), for the actual weighted projection
`P(F,w)` (orthogonal, `w ≥ 0`), if some frequency residue
`a` is saturated, `c_a · σ = 1` with `c_a` its multiplicity
modulo `q^b` and `σ` the total weight, then every support
component `C` satisfies `w(C) = σ / q^{r_C}` for some
`r_C ≤ b`.

Strong induction on `b`.  Connected case: `r_C = 0`.
Disconnected: 88B1 Lemma 2.2 gives the least coset
modulo `q^{r₀}`; if `r₀ > 0`, §2.2 ambient reduction to
`Z_{q^{b-r₀}}` (total weight and component weights
preserved, saturation inherited via the (2.7) bound
`cnt_mul_total_le_one89`) and induction.  If `r₀ = 0`,
equal matched multiplicities give the matched presentation
`I ≃ G × Fin q`; every Lemma 2.3 channel `Q_s = P(F',w_s)`
is an orthogonal projection, every channel is saturated
(`c·σ_s = 1`, hence `σ_s = σ`, by the channel arithmetic),
the component lies in one channel with
`w_s(C') = q·w(C)`, and induction on `b-1` finishes. -/
theorem lemma24_component_formula89.{u} {q : ℕ} (hq : q.Prime)
    (b : ℕ) :
    ∀ {I : Type u} [Fintype I] [DecidableEq I] (ζ : ℂ)
      (z : I → ℤ) (w : ℕ → ℚ),
      IsPrimitiveRoot ζ (q ^ b) → ζ ≠ 0 → star ζ = ζ⁻¹ →
      (∀ x, 0 ≤ w x) →
      proj87B2 ζ z (q ^ b) w * proj87B2 ζ z (q ^ b) w
        = proj87B2 ζ z (q ^ b) w →
      (∃ a, a < q ^ b
        ∧ (cnt87B2 z (q ^ b) a : ℚ) * total87B2 (q ^ b) w = 1) →
      ∀ x, x < q ^ b → 0 < w x →
        ∃ r, r ≤ b ∧ compWeight88 ζ z (q ^ b) w x
          = total87B2 (q ^ b) w / (q : ℚ) ^ r := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro I _ _ ζ z w hζ hζ0 hstar hw hP hsat x hx hwx
    obtain ⟨a, ha, hsat⟩ := hsat
    have hσnn : 0 ≤ total87B2 (q ^ b) w := by
      rw [total87B2]
      exact Finset.sum_nonneg fun y _ => hw y
    have hcpos : 0 < cnt87B2 z (q ^ b) a := by
      by_contra hcon
      push Not at hcon
      interval_cases h : cnt87B2 z (q ^ b) a
      simp at hsat
    have hcne : (cnt87B2 z (q ^ b) a : ℚ) ≠ 0 := by
      exact_mod_cast hcpos.ne'
    by_cases hconn : ∀ y, y < q ^ b → 0 < w y →
        compSupp87B2 ζ z (q ^ b) w x y
    · -- Connected: the component carries the full weight.
      refine ⟨0, Nat.zero_le b, ?_⟩
      have hrest : ∑ y ∈ range (q ^ b)
            \ compClass88 ζ z (q ^ b) w x, w y = 0 := by
        apply Finset.sum_eq_zero
        intro y hy
        rw [Finset.mem_sdiff, Finset.mem_range] at hy
        by_contra hwy
        have hwpos : 0 < w y :=
          lt_of_le_of_ne (hw y) (Ne.symm hwy)
        exact hy.2 (mem_compClass88.mpr ⟨hy.1, hconn y hy.1 hwpos⟩)
      have htotal := total_eq_compWeight_add_rest88 ζ z (q ^ b) w x
      rw [hrest, add_zero] at htotal
      rw [← htotal]
      simp
    · push Not at hconn
      obtain ⟨y, hy, hwy, hnot⟩ := hconn
      obtain ⟨r0, hr0, hcoset, _hmax, _hmask, _hmask1, hcnt⟩ :=
        Paqbr88B1.lemma22_88 hq hζ hζ0 hstar z w hx hwx
          ⟨x, y, hx, hwx, hy, hwy, hnot⟩
      by_cases hr0pos : 0 < r0
      · -- §2.2 ambient reduction to the least coset.
        set L : ℕ := q ^ (b - r0) with hL
        set m : ℕ := q ^ r0 with hm
        have hLm : L * m = q ^ b := by
          rw [hL, hm, ← pow_add]
          congr 1
          omega
        have hmpos : 0 < m := pow_pos hq.pos _
        have hLpos : 0 < L := pow_pos hq.pos _
        set x0 : ℕ := x % m with hx0def
        have hx0 : x0 < m := Nat.mod_lt x hmpos
        set w' : ℕ → ℚ := restrictWeight87B2 x0 m w with hw'
        set ζ' : ℂ := ζ ^ ((m : ℕ) : ℤ) with hζ'def
        have hsupp : ∀ u ∈ range (L * m),
            (∀ t ∈ range L, u ≠ x0 + m * t) → w u = 0 := by
          intro u hu hnot
          by_contra hwu
          have hwpos : 0 < w u :=
            lt_of_le_of_ne (hw u) (Ne.symm hwu)
          have hu' : u < q ^ b := by
            rw [← hLm]
            exact Finset.mem_range.mp hu
          have hmod : u % m = x % m := hcoset u hu' hwpos
          apply hnot (u / m)
          · rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hmpos]
            exact Finset.mem_range.mp hu
          · show u = x0 + m * (u / m)
            rw [hx0def, ← hmod]
            exact (Nat.mod_add_div u m).symm
        have htotal' : total87B2 L w' = total87B2 (q ^ b) w := by
          have h := total_ambient87B2 hx0 hmpos w hsupp
          rwa [hLm] at h
        have hP' : proj87B2 ζ' z L w' * proj87B2 ζ' z L w'
            = proj87B2 ζ' z L w' :=
          (proj_ambient87B2_isProj hζ0 hstar z hx0 hmpos w hsupp
            (proj_conjTranspose89 hζ0 hstar z (L * m) w)
            (by rw [hLm]; exact hP)).2
        have hζ' : IsPrimitiveRoot ζ' (q ^ (b - r0)) := by
          have h := Paqbr88B1.isPrimitiveRoot_pow_q88 hq hζ hr0.le
          rw [hζ'def, hm, zpow_natCast]
          exact h
        have hstar' : star ζ' = ζ'⁻¹ := by
          rw [hζ'def, Paqbr87B1.star_zpow_unit hstar, _root_.zpow_neg]
        have ht : x / m < L := by
          rw [Nat.div_lt_iff_lt_mul hmpos, hLm]
          exact hx
        have hx_eq : x = x0 + m * (x / m) := by
          rw [hx0def]
          exact (Nat.mod_add_div x m).symm
        have hw't : 0 < w' (x / m) := by
          show 0 < w (x0 + m * (x / m))
          rw [← hx_eq]
          exact hwx
        -- Saturation inherited by the reduced model.
        have hcnt_ge : cnt87B2 z (q ^ b) a
            ≤ cnt87B2 z L (a % L) := by
          rw [cnt87B2, cnt87B2]
          apply Finset.card_le_card
          intro ξ hξ
          rw [Finset.mem_filter] at hξ ⊢
          refine ⟨hξ.1, ?_⟩
          have hmodξ : z ξ % ((q ^ b : ℕ) : ℤ) = (a : ℤ) := by
            have hnonneg := Int.emod_nonneg (z ξ)
              (by exact_mod_cast (pow_pos hq.pos b).ne' :
                ((q ^ b : ℕ) : ℤ) ≠ 0)
            have h := hξ.2
            omega
          have hdvd : ((L : ℕ) : ℤ) ∣ z ξ - (a : ℤ) := by
            apply dvd_trans _ (dvd_sub_of_emod_eq89 (L := ((q ^ b : ℕ) : ℤ))
              (by rw [hmodξ, Int.emod_eq_of_lt (by positivity)
                (by exact_mod_cast ha)]))
            exact_mod_cast pow_dvd_pow q (by omega : b - r0 ≤ b)
          have hmodeq : z ξ % ((L : ℕ) : ℤ) = (a : ℤ) % ((L : ℕ) : ℤ) :=
            (Int.modEq_iff_dvd.mpr hdvd).symm
          rw [hmodeq, ← Int.natCast_mod, Int.toNat_natCast]
        have hbound := cnt_mul_total_le_one89 hLpos
          (zpow_ne_zero _ hζ0) hstar'
          (by rw [zpow_natCast]; exact hζ'.pow_eq_one) z w' hP'
          (a % L)
        have hsat' : (cnt87B2 z L (a % L) : ℚ)
            * total87B2 L w' = 1 := by
          apply le_antisymm hbound
          calc (1 : ℚ) = (cnt87B2 z (q ^ b) a : ℚ)
                * total87B2 (q ^ b) w := hsat.symm
            _ ≤ (cnt87B2 z L (a % L) : ℚ)
                * total87B2 (q ^ b) w :=
              mul_le_mul_of_nonneg_right
                (by exact_mod_cast hcnt_ge) hσnn
            _ = (cnt87B2 z L (a % L) : ℚ) * total87B2 L w' := by
              rw [htotal']
        obtain ⟨r, hr, hcomp⟩ := ih (b - r0) (by omega) ζ' z w'
          hζ' (zpow_ne_zero _ hζ0) hstar' (fun t => hw _)
          hP' ⟨a % L, Nat.mod_lt a hLpos, hsat'⟩ (x / m) ht hw't
        refine ⟨r, by omega, ?_⟩
        have hcompW := compWeight_ambient88 ζ z hx0 hmpos w hsupp ht
        rw [hLm, ← hx_eq] at hcompW
        rw [← hcompW, hcomp, htotal']
      · -- Least coset is everything: channel splitting.
        have hr00 : r0 = 0 := Nat.eq_zero_of_not_pos hr0pos
        subst hr00
        have hb : 1 ≤ b := by omega
        set T : ℕ := q ^ (b - 1) with hTdef
        have hqT : q * T = q ^ b := by
          rw [hTdef]
          conv_rhs => rw [show b = (b - 1) + 1 by omega, pow_succ']
        have hTpos : 0 < T := pow_pos hq.pos _
        have hcnt' : ∀ s : ℕ, s < T → ∀ j : ℕ, j < q →
            cnt87B2 z (q * T) (s + j * T) = cnt87B2 z (q * T) s := by
          intro s hs j hj
          rw [hqT]
          simpa using hcnt s hs j hj
        obtain ⟨G, instF, instD, z', e, hz', hres, hfiber⟩ :=
          exists_matched89 hq.pos hTpos z hcnt'
        letI := instF
        letI := instD
        have hζT : IsPrimitiveRoot ζ (q * T) := by rwa [hqT]
        have hPqT : proj87B2 ζ z (q * T) w
            * proj87B2 ζ z (q * T) w = proj87B2 ζ z (q * T) w := by
          rw [hqT]; exact hP
        have hPmat := proj_matched_sq89 hq.pos hTpos hζT hζ0 z z' e
          hz' hres w hPqT
        set a0 : ℕ := a % T with ha0def
        have ha0 : a0 < T := Nat.mod_lt a hTpos
        have haj : a / T < q := by
          rw [Nat.div_lt_iff_lt_mul hTpos, hqT]
          exact ha
        have hc_eq : cnt87B2 z (q ^ b) a
            = (univ.filter (fun g : G => z' g = (a0 : ℤ))).card := by
          rw [hfiber a0 ha0, ← hcnt' a0 ha0 (a / T) haj, hqT]
          congr 2
          rw [ha0def, Nat.mul_comm (a / T) T]
          exact (Nat.mod_add_div a T).symm
        -- Every channel satisfies the (2.7) bound with `c`.
        have hbound : ∀ s : ℕ, s < q →
            (cnt87B2 z (q ^ b) a : ℚ)
              * total87B2 T (channelWeight87B2 q w s) ≤ 1 := by
          intro s hs
          have hQ := channel_proj_isProj89 hq.pos hTpos hζT hζ0
            hstar z' w hw hPmat hs
          have h := (saturated_proj87B2 (ζ ^ q) z' T
            (channelWeight87B2 q w s) (a0 : ℤ) hQ.1 hQ.2).1
          have hcard : (fiber87B2 z' (a0 : ℤ)).card
              = cnt87B2 z (q ^ b) a := hc_eq.symm
          rw [hcard] at h
          have hreal : ((cnt87B2 z (q ^ b) a : ℚ)
              * total87B2 T (channelWeight87B2 q w s) : ℝ) ≤ 1 := by
            push_cast
            exact h
          exact_mod_cast hreal
        have hsat_chan : ∀ s ∈ range q,
            (cnt87B2 z (q ^ b) a : ℚ)
              * total87B2 T (channelWeight87B2 q w s) = 1 := by
          apply saturated_of_channel_sum_rat88
            (fun s hs => hbound s (Finset.mem_range.mp hs))
          rw [← Finset.mul_sum, channel_total_sum87B2 q T w, hqT]
          calc (cnt87B2 z (q ^ b) a : ℚ)
                * ((q : ℚ) * total87B2 (q ^ b) w)
              = (q : ℚ) * ((cnt87B2 z (q ^ b) a : ℚ)
                  * total87B2 (q ^ b) w) := by ring
            _ = q := by rw [hsat, mul_one]
        set s0 : ℕ := x % q with hs0def
        set t0 : ℕ := x / q with ht0def
        have hs0 : s0 < q := Nat.mod_lt x hq.pos
        have ht0 : t0 < T := by
          rw [ht0def, Nat.div_lt_iff_lt_mul hq.pos,
            Nat.mul_comm T q, hqT]
          exact hx
        have hx_eq : x = s0 + q * t0 := by
          rw [hs0def, ht0def]
          exact (Nat.mod_add_div x q).symm
        have hσs0 : total87B2 T (channelWeight87B2 q w s0)
            = total87B2 (q ^ b) w :=
          mul_left_cancel₀ hcne
            ((hsat_chan s0 (Finset.mem_range.mpr hs0)).trans
              hsat.symm)
        have hζq : IsPrimitiveRoot (ζ ^ q) (q ^ (b - 1)) := by
          have h := Paqbr88B1.isPrimitiveRoot_pow_q88 hq hζ hb
          simpa using h
        have hstarq : star (ζ ^ q) = (ζ ^ q)⁻¹ := by
          rw [star_pow, hstar, inv_pow]
        have hQ0 := channel_proj_isProj89 hq.pos hTpos hζT hζ0
          hstar z' w hw hPmat hs0
        have hsat_chan' : ∃ a' : ℕ, a' < q ^ (b - 1)
            ∧ (cnt87B2 z' (q ^ (b - 1)) a' : ℚ)
              * total87B2 (q ^ (b - 1))
                  (channelWeight87B2 q w s0) = 1 := by
          refine ⟨a0, ha0, ?_⟩
          have hcntz' : cnt87B2 z' T a0 = cnt87B2 z (q ^ b) a := by
            rw [cnt_eq_fiber_of_lt89 hTpos z' hz' ha0]
            exact hc_eq.symm
          rw [hcntz', hσs0]
          exact hsat
        have hwt0 : 0 < channelWeight87B2 q w s0 t0 := by
          show 0 < (q : ℚ) * w (s0 + q * t0)
          rw [← hx_eq]
          exact mul_pos (by exact_mod_cast hq.pos) hwx
        obtain ⟨r', hr', hcomp⟩ := ih (b - 1) (by omega) (ζ ^ q) z'
          (channelWeight87B2 q w s0) hζq (pow_ne_zero q hζ0)
          hstarq (fun t => mul_nonneg (by exact_mod_cast hq.pos.le)
            (hw _)) hQ0.2 hsat_chan' t0 ht0 hwt0
        refine ⟨r' + 1, by omega, ?_⟩
        have hcompW := compWeight_channel88 hq.pos hTpos hζT hζ0 z' w
          hs0 ht0
        have htrans := compWeight_matched_transport89 hq.pos hTpos
          hζT hζ0 z z' e hz' hres w (s0 + q * t0)
        rw [hcomp, hσs0] at hcompW
        rw [htrans, hqT, ← hx_eq] at hcompW
        have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
        rw [pow_succ, eq_div_iff
          (mul_ne_zero (pow_ne_zero r' hq0) hq0)]
        rw [div_eq_iff (pow_ne_zero r' hq0)] at hcompW
        linear_combination hcompW.symm


/-! ## 5. `R_d` corollary and regressions -/

/-- A zero-weight representative has zero component weight:
its class is itself alone (adjacency needs `0 < w x`). -/
theorem compWeight_eq_zero89 {I : Type*} [Fintype I] (ζ : ℂ)
    (z : I → ℤ) (n : ℕ) (w : ℕ → ℚ) {x : ℕ} (hx : w x = 0) :
    compWeight88 ζ z n w x = 0 := by
  rw [compWeight88]
  apply Finset.sum_eq_zero
  intro y hy
  have hpath : compSupp87B2 ζ z n w x y :=
    (mem_compClass88.mp hy).2
  rcases Relation.ReflTransGen.cases_head hpath with rfl | ⟨c, hadj, _⟩
  · exact hx
  · exact absurd hadj.2.2.1 (by rw [hx]; exact lt_irrefl 0)

/-- **`R_d` from Lemma 2.4**: if the total weight `σ` lies in
`R_d` (for a prime `p ∤ q`), then every component weight does
too, in the saturated situation of Lemma 2.4.  Support
components use `w(C) = σ/q^{r_C}`; zero-weight
representatives have component weight `0 ∈ R_d`. -/
theorem lemma24_RdSupp89.{u} {p d q b : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : ¬ p ∣ q)
    {I : Type u} [Fintype I] [DecidableEq I] (ζ : ℂ) (z : I → ℤ)
    (w : ℕ → ℚ)
    (hζ : IsPrimitiveRoot ζ (q ^ b)) (hζ0 : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (hw : ∀ x, 0 ≤ w x)
    (hP : proj87B2 ζ z (q ^ b) w * proj87B2 ζ z (q ^ b) w
      = proj87B2 ζ z (q ^ b) w)
    (hsat : ∃ a, a < q ^ b
      ∧ (cnt87B2 z (q ^ b) a : ℚ) * total87B2 (q ^ b) w = 1)
    (hσ : Paqbr83C1.InLocal83C1 p d (total87B2 (q ^ b) w)) :
    RdSupp88 p d ζ z (q ^ b) w := by
  intro x hx
  by_cases hwx : 0 < w x
  · obtain ⟨r, _hr, hcomp⟩ := lemma24_component_formula89 hq b ζ z w
      hζ hζ0 hstar hw hP hsat x hx hwx
    exact Paqbr83C1.inLocal_of_eq_div_pow83C1 hp hpq hσ hcomp
  · have hx0 : w x = 0 := le_antisymm (le_of_not_gt hwx) (hw x)
    rw [compWeight_eq_zero89 ζ z (q ^ b) w hx0]
    exact ⟨0, 1, hp.not_dvd_one, by simp⟩

/-- Regression: Lemma 2.4 on the concrete saturated model
`q = 2`, `b = 1`, `ζ = -1`, frequencies `{0,1}`, weights
`1/2, 1/2` (so `P = I`, `σ = 1`, `c₀σ = 1`). -/
example : ∃ r, r ≤ 1 ∧
    compWeight88 (-1 : ℂ) (![0, 1] : Fin 2 → ℤ) (2 ^ 1)
        (fun _ => 1 / 2) 0
      = total87B2 (2 ^ 1) (fun _ => (1 / 2 : ℚ)) / (2 : ℚ) ^ r := by
  have hprim : IsPrimitiveRoot (-1 : ℂ) (2 ^ 1) := by
    refine ⟨by norm_num, ?_⟩
    intro l hl
    by_contra hcon
    have hodd : Odd l := Nat.not_even_iff_odd.mp
      (fun hev => hcon (even_iff_two_dvd.mp hev))
    rw [hodd.neg_one_pow] at hl
    norm_num at hl
  have hP : proj87B2 (-1 : ℂ) (![0, 1] : Fin 2 → ℤ) (2 ^ 1)
        (fun _ => 1 / 2)
      * proj87B2 (-1 : ℂ) (![0, 1] : Fin 2 → ℤ) (2 ^ 1)
        (fun _ => 1 / 2)
      = proj87B2 (-1 : ℂ) (![0, 1] : Fin 2 → ℤ) (2 ^ 1)
        (fun _ => 1 / 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, proj87B2_apply, Finset.sum_range_succ] <;>
      norm_num
  refine lemma24_component_formula89 (by norm_num) 1 (-1 : ℂ)
    (![0, 1] : Fin 2 → ℤ) (fun _ => 1 / 2) hprim (by norm_num)
    (by simp) (fun _ => by norm_num) hP ⟨0, by norm_num, ?_⟩ 0
    (by norm_num) (by norm_num)
  have hcnt : cnt87B2 (![0, 1] : Fin 2 → ℤ) (2 ^ 1) 0 = 1 := by
    decide
  rw [hcnt]
  norm_num [total87B2, Finset.sum_range_succ]

/-- Regression: coefficient comparison at `q = 2`, `ℓ = 2`,
`η = i`, coefficients `A_e = f_e(η²)`, `f_e = X + 1`. -/
example : ∀ e < 2,
    Polynomial.aeval (Complex.I ^ 2)
      ((fun _ => Polynomial.X + 1 : ℕ → ℚ[X]) e) = 0 := by
  intro e he
  refine coeff_compare_basis89 (q := 2) (ℓ := 2) (by norm_num)
    (by norm_num) Complex.isPrimitiveRoot_I Complex.I_ne_zero
    (fun _ => Polynomial.X + 1) ?_ he
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_one,
    Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [pow_two, Complex.I_mul_I]

/-!
## Residual (exact)

Proved in this module, on actual weighted data, with no
wrapper/supply `Prop`:

* Lemma 2.5 coefficient comparison itself: basis form for
  `ℓ ≥ 2` (`coeff_compare_basis89`, all coefficients vanish),
  `ℓ = 1` form (`coeff_compare_basis_one89`, all coefficients
  equal), and the weighted-mask class equality
  (`weighted_mask_class_eq89`, the `J_e` classes of a
  vanishing weighted mask have equal weight sums), on top of
  the fiber saturation already in 87B2/88B2.
* Lemma 2.4 full component formula
  (`lemma24_component_formula89`): saturated frequency
  `c_a·σ = 1` in `Z_{q^b}` implies every support component
  `w(C) = σ/q^{r_C}`, `r_C ≤ b`, by strong induction using
  88B1 Lemma 2.2, the matched presentation constructed here
  (`exists_matched89`) with mask/projection/component-weight
  transport, Lemma 2.3 channel projections proved here
  (`channel_proj_isProj89`) from fixed support rows, channel
  saturation, and the ambient reduction.  The `R_d`
  corollary is `lemma24_RdSupp89`.

Not proved here (residual, unchanged ownership):

* Lemma 2.5 `J_{j,c}` fixed-row induction assembly: deriving
  the paper's equation (2.8) from the block hypotheses and
  splitting level by level down to fibers.  The coefficient
  comparison step it consumes is proved above; the assembly
  is not.
* Theorem 2 Case 1 matched-group/channel-total
  identifications (consuming Lemma 2.4/2.5), Lemma 3.1
  disconnected assembly, and `hTwoPrimary'` / the PAQBR top
  theorem.
-/

#print axioms coeff_compare_basis89
#print axioms coeff_compare_basis_one89
#print axioms weighted_mask_class_eq89
#print axioms proj_conjTranspose89
#print axioms vecMul_row_proj89
#print axioms row_fixed_proj89
#print axioms channel_row_fixed89
#print axioms channel_proj_isProj89
#print axioms exists_matched89
#print axioms mask_matched_transport89
#print axioms proj_matched_transport89
#print axioms proj_matched_sq89
#print axioms compWeight_matched_transport89
#print axioms cnt_mul_total_le_one89
#print axioms cnt_eq_fiber_of_lt89
#print axioms lemma24_component_formula89
#print axioms compWeight_eq_zero89
#print axioms lemma24_RdSupp89

end Paqbr89B2
