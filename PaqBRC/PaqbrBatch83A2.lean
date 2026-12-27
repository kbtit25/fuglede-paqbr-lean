module

public import Mathlib
public import PaqBRC.PaqbrBatch82C2

@[expose] public section

namespace Paqbr83A2

open Polynomial Matrix

/-!
# Batch83 A2 (P3): actual coprime-`s` reduction

Paper §3, `s` odd prime, `s ∤ n`, horizontal conductor `N` coprime to `s`
(in the application `N = q^b r^c`).  This module constructs the reduction
at a prime over `s` concretely, in the cyclotomic integer ring itself —
not merely a polynomial identity in `ℤ[X]` (Batch82C2's kernel alone does
not prove cyclotomic Gram equality):

* `CycInt s N := AdjoinRoot (Φ_{sN} : ℤ[X])`, the ring `ℤ[ζ_{sN}]`,
  with `ζs = ζ^N`, `ζH = ζ^s`.
* `Residue s N := (ZMod s)[X] ⧸ (Φ_N)`, a residue ring of characteristic
  `s`, and `redMap : CycInt s N →+* Residue s N`, `ζ ↦ X̄`, well defined
  because `Φ_{sN} ≡ Φ_N^{s-1} (mod s)` (`cyclotomic_mul_prime_mod83A2`,
  from the integral identity `Φ_{sN}·Φ_N = Φ_N(X^s)`,
  `cyclotomic_mul_prime83A2`).  Then `ζs ↦ 1` and `ζH ↦ X̄^s` is a
  primitive `N`-th root in the residue ring: horizontal primitive roots
  remain primitive.
* `cycEmbed : CycInt s N →+* ℂ`, `ζ ↦ exp(2πi/(sN))`, is **injective**
  (minimal polynomial `Φ_{sN}` over `ℚ` + monic division), so a Gram
  identity for root-of-unity entries checked in `ℂ` holds in `CycInt`
  and can be reduced.  This is the step the `ℤ[X]`-identity of 82C2
  could not supply.
* Erasing the `s`-phases while retaining physical row/column labels:
  `B = ζs^{tag·tag'} ⊙ B0` entrywise implies `redMap B = redMap B0`
  entrywise; the Gram identity reduces to `B0 B0* ≡ nI` in `Residue`
  with `n` a unit (`s ∤ n`), so `det B0` is a unit in the residue ring,
  nonzero in `CycInt`, and the complex horizontal matrix is invertible.
  No assumption `|X| ∣ |G|` at the entrance: only `s ∤ n`, `n > 0`.
* Dephased projections: pairwise commuting + pairwise disjoint ranges
  (direct row spaces, from invertibility) ⇒ pairwise orthogonal
  `A_i A_j = 0`; hence cross-tag Gram blocks vanish, `B0/√n` is a true
  unitary (82C2 kernel), duplicate projected horizontal rows/columns are
  impossible, the horizontal projections form a genuine ordinary
  spectral pair, and the graph tiling lift (82C2) applies.  Consumption
  of the two-primary spectral⇒tile endpoint is explicitly conditional
  (named hypothesis, not yet proved in Lean at general scope).
-/

/-- The cyclotomic integer ring `ℤ[ζ_{sN}]` as `ℤ[X]/(Φ_{sN})`. -/
abbrev CycInt (s N : ℕ) : Type := AdjoinRoot (cyclotomic (s * N) ℤ)

/-- Residue ring at a prime over `s`: `(ZMod s)[X]/(Φ_N)`.  Characteristic
`s`; the class of `X` is a primitive `N`-th root when `s ∤ N`. -/
abbrev Residue (s N : ℕ) : Type :=
  (ZMod s)[X] ⧸ Ideal.span {cyclotomic N (ZMod s)}

/-- `Φ_{sN} · Φ_N = Φ_N(X^s)` in `ℤ[X]` for prime `s ∤ N`.  Proof over
`ℚ[X]`: both factors are monic irreducible, distinct, and divide
`Φ_N(X^s)` (a primitive `sN`-th root, resp. `N`-th root, maps under
`x ↦ x^s` to a primitive `N`-th root); degrees match. -/
theorem cyclotomic_mul_prime83A2 {s N : ℕ} (hs : s.Prime) (hN : 0 < N)
    (hcop : Nat.Coprime s N) :
    cyclotomic (s * N) ℤ * cyclotomic N ℤ = (cyclotomic N ℤ).comp (X ^ s) := by
  have hsN : 0 < s * N := Nat.mul_pos hs.pos hN
  -- identity over ℚ
  have hQ : cyclotomic (s * N) ℚ * cyclotomic N ℚ
      = (cyclotomic N ℚ).comp (X ^ s) := by
    obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ (s * N) :=
      ⟨_, Complex.isPrimitiveRoot_exp _ (by positivity)⟩
    obtain ⟨η, hη⟩ : ∃ η : ℂ, IsPrimitiveRoot η N :=
      ⟨_, Complex.isPrimitiveRoot_exp _ (by omega)⟩
    have hζs : IsPrimitiveRoot (ζ ^ s) N := hζ.pow hsN (by ring)
    haveI : NeZero ((s * N : ℕ) : ℚ) := ⟨by exact_mod_cast hsN.ne'⟩
    haveI : NeZero (N : ℚ) := ⟨by exact_mod_cast hN.ne'⟩
    have hdvd1 : cyclotomic (s * N) ℚ ∣ (cyclotomic N ℚ).comp (X ^ s) := by
      have hmin : minpoly ℚ ζ = cyclotomic (s * N) ℚ := by
        rw [← hζ.minpoly_eq_cyclotomic_of_irreducible
          (cyclotomic.irreducible_rat hsN)]
      have hd := minpoly.dvd ℚ ζ (p := (cyclotomic N ℚ).comp (X ^ s)) (by
        have h2 : (aeval (ζ ^ s)) (cyclotomic N ℚ)
            = eval (ζ ^ s) (cyclotomic N ℂ) := by
          rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
        rw [aeval_comp]
        have h1 : (aeval ζ) (X ^ s : ℚ[X]) = ζ ^ s := by simp
        rw [h1, h2]
        exact hζs.isRoot_cyclotomic hN)
      rwa [hmin] at hd
    have hdvd2 : cyclotomic N ℚ ∣ (cyclotomic N ℚ).comp (X ^ s) := by
      have hmin : minpoly ℚ η = cyclotomic N ℚ := by
        rw [← hη.minpoly_eq_cyclotomic_of_irreducible
          (cyclotomic.irreducible_rat hN)]
      have hd := minpoly.dvd ℚ η (p := (cyclotomic N ℚ).comp (X ^ s)) (by
        have hηs : IsPrimitiveRoot (η ^ s) N := hη.pow_of_coprime s hcop
        have h2 : (aeval (η ^ s)) (cyclotomic N ℚ)
            = eval (η ^ s) (cyclotomic N ℂ) := by
          rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
        rw [aeval_comp]
        have h1 : (aeval η) (X ^ s : ℚ[X]) = η ^ s := by simp
        rw [h1, h2]
        exact hηs.isRoot_cyclotomic hN)
      rwa [hmin] at hd
    have hne : ¬ cyclotomic (s * N) ℚ ∣ cyclotomic N ℚ := by
      intro hdvd
      obtain ⟨q, hq0⟩ := hdvd
      have hq := congrArg (Polynomial.map (algebraMap ℚ ℂ)) hq0
      simp only [Polynomial.map_mul, map_cyclotomic] at hq
      have hroot : (cyclotomic N ℂ).IsRoot ζ := by
        have h0 : eval ζ (cyclotomic (s * N) ℂ) = 0 :=
          hζ.isRoot_cyclotomic hsN
        show eval ζ (cyclotomic N ℂ) = 0
        rw [hq, eval_mul, h0, zero_mul]
      have hprim : IsPrimitiveRoot ζ N := by
        haveI : NeZero (N : ℂ) := ⟨by exact_mod_cast hN.ne'⟩
        exact isRoot_cyclotomic_iff.mp hroot
      have hdvdN : N ∣ s * N := hprim.dvd_of_pow_eq_one _ hζ.pow_eq_one
      have hle : N ≤ s * N := Nat.le_of_dvd hsN hdvdN
      have horder : s * N ∣ N := hζ.dvd_of_pow_eq_one _ hprim.pow_eq_one
      have hle2 : s * N ≤ N := Nat.le_of_dvd hN horder
      have : s * N = N := le_antisymm hle2 hle
      have hs1 : s = 1 := by
        have h2 : s * N = 1 * N := by rw [this, one_mul]
        exact Nat.mul_right_cancel hN h2
      have hs2 := hs.two_le
      omega
    have hcoprime : IsCoprime (cyclotomic (s * N) ℚ) (cyclotomic N ℚ) :=
      (cyclotomic.irreducible_rat hsN).coprime_iff_not_dvd.mpr hne
    have hdvd : cyclotomic (s * N) ℚ * cyclotomic N ℚ
        ∣ (cyclotomic N ℚ).comp (X ^ s) := hcoprime.mul_dvd hdvd1 hdvd2
    have hmonic1 : (cyclotomic (s * N) ℚ * cyclotomic N ℚ).Monic :=
      (cyclotomic.monic (s * N) ℚ).mul (cyclotomic.monic N ℚ)
    have hmonic2 : ((cyclotomic N ℚ).comp (X ^ s)).Monic :=
      (cyclotomic.monic N ℚ).comp (monic_X_pow s) (by simp [hs.pos.ne'])
    have hdeg : ((cyclotomic N ℚ).comp (X ^ s)).natDegree
        ≤ (cyclotomic (s * N) ℚ * cyclotomic N ℚ).natDegree := by
      rw [natDegree_comp, natDegree_mul (cyclotomic_ne_zero _ _)
        (cyclotomic_ne_zero _ _), natDegree_X_pow, natDegree_cyclotomic,
        natDegree_cyclotomic, Nat.totient_mul hcop,
        Nat.totient_prime hs]
      have hle : N.totient ≤ s * N.totient :=
        Nat.le_mul_of_pos_left _ hs.pos
      have heq : (s - 1) * N.totient + N.totient = N.totient * s := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel hle, mul_comm]
      rw [heq]
    exact (eq_of_monic_of_dvd_of_natDegree_le hmonic1 hmonic2 hdvd hdeg).symm
  -- descend ℚ → ℤ
  apply map_injective (Int.castRingHom ℚ) (by exact_mod_cast Int.cast_injective)
  simp only [Polynomial.map_mul, Polynomial.map_comp, Polynomial.map_pow,
    Polynomial.map_X, map_cyclotomic]
  exact hQ

/-- Frobenius on polynomials over `ZMod s`: `p(X^s) = p^s`. -/
theorem comp_X_pow_eq_pow83A2 {s : ℕ} (hs : s.Prime) (p : (ZMod s)[X]) :
    p.comp (X ^ s) = p ^ s := by
  haveI : Fact s.Prime := ⟨hs⟩
  induction p using Polynomial.induction_on with
  | C a =>
      rw [C_comp, ← map_pow, ZMod.pow_card]
  | add p q hp hq =>
      rw [add_comp, hp, hq, add_pow_char]
  | monomial n a ih =>
      have hfact : C a * X ^ (n + 1) = (C a * X ^ n) * X := by
        rw [pow_succ]; ring
      rw [hfact, mul_comp, ih, X_comp, mul_pow, mul_pow, mul_pow]

/-- `Φ_{sN} ≡ Φ_N^{s-1} (mod s)` in `(ZMod s)[X]`: reducing at a prime
over `s` kills `ζ_s` (it maps to `1`) while `Φ_N` survives. -/
theorem cyclotomic_mul_prime_mod83A2 {s N : ℕ} (hs : s.Prime) (hN : 0 < N)
    (hcop : Nat.Coprime s N) :
    cyclotomic (s * N) (ZMod s) = (cyclotomic N (ZMod s)) ^ (s - 1) := by
  haveI : Fact s.Prime := ⟨hs⟩
  have hid := congrArg (Polynomial.map (Int.castRingHom (ZMod s)))
    (cyclotomic_mul_prime83A2 hs hN hcop)
  simp only [Polynomial.map_mul, Polynomial.map_comp, Polynomial.map_pow,
    Polynomial.map_X, map_cyclotomic, comp_X_pow_eq_pow83A2 hs] at hid
  have hne : cyclotomic N (ZMod s) ≠ 0 := cyclotomic_ne_zero N _
  apply mul_right_cancel₀ hne
  rw [hid, ← pow_succ, Nat.sub_add_cancel hs.pos]

/-- The residue ring is nontrivial: `Φ_N` has degree `φ(N) ≥ 1`, so it
is not a unit in `(ZMod s)[X]`. -/
theorem residue_nontrivial83A2 {s N : ℕ} (hs : s.Prime) (hN : 0 < N) :
    Nontrivial (Residue s N) := by
  haveI : Fact s.Prime := ⟨hs⟩
  rw [Ideal.Quotient.nontrivial_iff]
  intro htop
  rw [Ideal.span_singleton_eq_top] at htop
  have hunit := htop
  have hdeg : (cyclotomic N (ZMod s)).natDegree = 0 := by
    obtain ⟨u, hu⟩ := hunit
    have h := congrArg Polynomial.natDegree hu
    simp at h
    exact h.symm
  rw [natDegree_cyclotomic] at hdeg
  have := Nat.totient_pos.mpr hN
  omega

/-- Reduction map at a prime over `s`: `ℤ[ζ_{sN}] → (ZMod s)[X]/(Φ_N)`,
`ζ ↦ X̄`.  Well defined by `Φ_{sN} ≡ Φ_N^{s-1} (mod s)`. -/
noncomputable def redMap (s N : ℕ) (hs : s.Prime) (hN : 0 < N)
    (hcop : Nat.Coprime s N) : CycInt s N →+* Residue s N :=
  AdjoinRoot.lift ((algebraMap (ZMod s) (Residue s N)).comp
      (Int.castRingHom (ZMod s)))
    (Ideal.Quotient.mk _ X) (by
      have hs2 : 2 ≤ s := hs.two_le
      rw [← eval₂_map, map_cyclotomic, cyclotomic_mul_prime_mod83A2 hs hN hcop]
      have hkey : ∀ q : (ZMod s)[X],
          eval₂ (algebraMap (ZMod s) (Residue s N))
              (Ideal.Quotient.mk _ X) q
            = Ideal.Quotient.mk _ q := by
        intro q
        have h : (aeval (Ideal.Quotient.mk
              (Ideal.span {cyclotomic N (ZMod s)}) X : Residue s N))
            = Ideal.Quotient.mkₐ (ZMod s)
              (Ideal.span {cyclotomic N (ZMod s)}) := by
          apply Polynomial.algHom_ext
          simp
        have h2 := congrFun (congrArg DFunLike.coe h) q
        simpa [aeval_def] using h2
      rw [hkey, map_pow]
      have hΦ : Ideal.Quotient.mk (Ideal.span {cyclotomic N (ZMod s)})
          (cyclotomic N (ZMod s)) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span rfl
      rw [hΦ, zero_pow (by omega : s - 1 ≠ 0)])

theorem redMap_root (s N : ℕ) (hs : s.Prime) (hN : 0 < N)
    (hcop : Nat.Coprime s N) :
    redMap s N hs hN hcop (AdjoinRoot.root (cyclotomic (s * N) ℤ))
      = Ideal.Quotient.mk _ X :=
  AdjoinRoot.lift_root _

/-- `ζ_s = ζ^N ↦ 1` under reduction at a prime over `s`. -/
theorem redMap_zeta_s (s N : ℕ) (hs : s.Prime) (hN : 0 < N)
    (hcop : Nat.Coprime s N) :
    redMap s N hs hN hcop
        ((AdjoinRoot.root (cyclotomic (s * N) ℤ)) ^ N) = 1 := by
  rw [map_pow, redMap_root, ← map_pow]
  have hdvd : cyclotomic N (ZMod s) ∣ X ^ N - 1 :=
    cyclotomic.dvd_X_pow_sub_one N _
  have hmem : X ^ N - 1 ∈ Ideal.span {cyclotomic N (ZMod s)} :=
    Ideal.mem_span_singleton.mpr hdvd
  have h0 : Ideal.Quotient.mk (Ideal.span {cyclotomic N (ZMod s)})
      (X ^ N - 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [map_sub, map_one] at h0
  exact sub_eq_zero.mp h0

/-- The class of `X` in the residue ring is a primitive `N`-th root:
any root of `Φ_N` in the algebraic closure of `ZMod s` is primitive
(`s ∤ N`), and `X̄^k = 1` forces `Φ_N ∣ X^k - 1`. -/
theorem residue_X_primitive83A2 {s N : ℕ} (hs : s.Prime) (hN : 0 < N)
    (hcop : Nat.Coprime s N) :
    IsPrimitiveRoot
      (Ideal.Quotient.mk (Ideal.span {cyclotomic N (ZMod s)}) X : Residue s N)
      N := by
  haveI : Fact s.Prime := ⟨hs⟩
  constructor
  · have hdvd : cyclotomic N (ZMod s) ∣ X ^ N - 1 :=
      cyclotomic.dvd_X_pow_sub_one N _
    have h0 : Ideal.Quotient.mk (Ideal.span {cyclotomic N (ZMod s)})
        (X ^ N - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd)
    rw [map_sub, map_pow, map_one] at h0
    exact sub_eq_zero.mp h0
  · intro k hk
    -- Φ_N ∣ X^k - 1 in (ZMod s)[X]
    have hmem : X ^ k - 1 ∈ Ideal.span {cyclotomic N (ZMod s)} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_one, hk,
        sub_self]
    have hdvd : cyclotomic N (ZMod s) ∣ X ^ k - 1 :=
      Ideal.mem_span_singleton.mp hmem
    -- evaluate at a root α of Φ_N in the algebraic closure
    have hdeg : (cyclotomic N (AlgebraicClosure (ZMod s))).degree ≠ 0 := by
      rw [degree_eq_natDegree (cyclotomic_ne_zero N _), natDegree_cyclotomic]
      have hφ := Nat.totient_pos.mpr hN
      simp [hφ.ne']
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root _ hdeg
    have hαprim : IsPrimitiveRoot α N := by
      haveI : NeZero (N : AlgebraicClosure (ZMod s)) := by
        refine ⟨?_⟩
        rw [Ne, CharP.cast_eq_zero_iff]
        intro hdvd
        have h1 : s = 1 := Nat.Coprime.eq_one_of_dvd hcop hdvd
        have hs2 := hs.two_le
        omega
      exact isRoot_cyclotomic_iff.mp hα
    apply hαprim.dvd_of_pow_eq_one
    obtain ⟨q, hq⟩ := hdvd
    have hmap := congrArg
      (Polynomial.map (algebraMap (ZMod s) (AlgebraicClosure (ZMod s)))) hq
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one, Polynomial.map_mul, map_cyclotomic] at hmap
    have hev := congrArg (eval α) hmap
    simp only [eval_sub, eval_pow, eval_X, eval_one, eval_mul] at hev
    have hα0 : eval α (cyclotomic N (AlgebraicClosure (ZMod s))) = 0 := hα
    rw [hα0, zero_mul] at hev
    exact sub_eq_zero.mp hev


/-- `ζ_H = ζ^s ↦ X̄^s` is a primitive `N`-th root in the residue ring:
horizontal primitive roots remain primitive at a prime over `s`. -/
theorem redMap_zeta_H_primitive83A2 (s N : ℕ) (hs : s.Prime) (hN : 0 < N)
    (hcop : Nat.Coprime s N) :
    IsPrimitiveRoot
      (redMap s N hs hN hcop
        ((AdjoinRoot.root (cyclotomic (s * N) ℤ)) ^ s)) N := by
  rw [map_pow, redMap_root]
  exact (residue_X_primitive83A2 hs hN hcop).pow_of_coprime s hcop

/-- Characteristic of the residue ring: `(s : Residue s N) = 0`. -/
theorem residue_natCast_s83A2 (s N : ℕ) : (s : Residue s N) = 0 := by
  have h : (s : (ZMod s)[X]) = 0 := CharP.cast_eq_zero _ s
  have h2 := congrArg (Ideal.Quotient.mk (Ideal.span {cyclotomic N (ZMod s)})) h
  rwa [map_natCast, map_zero] at h2

/-- `n` is a unit in the residue ring when `s ∤ n` (paper: "`n` a unit"). -/
theorem residue_isUnit_natCast83A2 {s N n : ℕ} (hs : s.Prime)
    (hsn : ¬ s ∣ n) : IsUnit (n : Residue s N) := by
  have hunit : IsUnit (n : ZMod s) := by
    rw [ZMod.isUnit_iff_coprime]
    exact (hs.coprime_iff_not_dvd.mpr hsn).symm
  have h := hunit.map (algebraMap (ZMod s) (Residue s N))
  rwa [map_natCast] at h

/-- Complex embedding `ℤ[ζ_{sN}] → ℂ`, `ζ ↦ exp(2πi/(sN))`. -/
noncomputable def cycEmbed (s N : ℕ) (hsN : s * N ≠ 0) :
    CycInt s N →+* ℂ :=
  AdjoinRoot.lift (Int.castRingHom ℂ)
    (Complex.exp (2 * Real.pi * Complex.I / ((s * N : ℕ) : ℂ))) (by
      rw [eval₂_eq_eval_map, map_cyclotomic]
      exact (Complex.isPrimitiveRoot_exp _ hsN).isRoot_cyclotomic
        (Nat.pos_of_ne_zero hsN))

theorem cycEmbed_root (s N : ℕ) (hsN : s * N ≠ 0) :
    cycEmbed s N hsN (AdjoinRoot.root (cyclotomic (s * N) ℤ))
      = Complex.exp (2 * Real.pi * Complex.I / ((s * N : ℕ) : ℂ)) :=
  AdjoinRoot.lift_root _

/-- The complex embedding is injective: `Φ_{sN}` is the minimal
polynomial of `exp(2πi/(sN))` over `ℚ`, and monic division descends
divisibility to `ℤ[X]`.  Hence Gram identities for root-of-unity
entries, checked in `ℂ`, hold in the cyclotomic integer ring and can
be reduced at a prime over `s` — the step a bare `ℤ[X]` identity
(Batch82C2) does not supply. -/
theorem cycEmbed_injective83A2 (s N : ℕ) (hsN : s * N ≠ 0) :
    Function.Injective (cycEmbed s N hsN) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
  rw [cycEmbed, AdjoinRoot.lift_mk] at ha
  rw [AdjoinRoot.mk_eq_zero]
  have hsNpos : 0 < s * N := Nat.pos_of_ne_zero hsN
  have hprim : IsPrimitiveRoot
      (Complex.exp (2 * Real.pi * Complex.I / ((s * N : ℕ) : ℂ))) (s * N) :=
    Complex.isPrimitiveRoot_exp _ hsN
  haveI : NeZero ((s * N : ℕ) : ℚ) := ⟨by exact_mod_cast hsN⟩
  have hmin : minpoly ℚ (Complex.exp (2 * Real.pi * Complex.I / ((s * N : ℕ) : ℂ)))
      = cyclotomic (s * N) ℚ := by
    rw [← hprim.minpoly_eq_cyclotomic_of_irreducible
      (cyclotomic.irreducible_rat hsNpos)]
  have haeval : (aeval (Complex.exp (2 * Real.pi * Complex.I / ((s * N : ℕ) : ℂ))))
      (p.map (Int.castRingHom ℚ)) = 0 := by
    have h1 : (aeval (Complex.exp (2 * Real.pi * Complex.I / ((s * N : ℕ) : ℂ))))
        (p.map (algebraMap ℤ ℚ))
        = (aeval (Complex.exp (2 * Real.pi * Complex.I / ((s * N : ℕ) : ℂ)))) p :=
      aeval_map_algebraMap ℚ _ p
    have h2 : algebraMap ℤ ℚ = Int.castRingHom ℚ := rfl
    have h3 : (aeval (Complex.exp (2 * Real.pi * Complex.I / ((s * N : ℕ) : ℂ)))) p
        = eval₂ (Int.castRingHom ℂ)
          (Complex.exp (2 * Real.pi * Complex.I / ((s * N : ℕ) : ℂ))) p := rfl
    rw [← h2, h1, h3]
    exact ha
  have hdvdQ : cyclotomic (s * N) ℚ ∣ p.map (Int.castRingHom ℚ) := by
    have hd := minpoly.dvd ℚ _ haeval
    rwa [hmin] at hd
  -- monic division: remainder must vanish
  set Φ := cyclotomic (s * N) ℤ with hΦdef
  have hΦmonic : Φ.Monic := cyclotomic.monic _ _
  have hΦne1 : Φ ≠ 1 := by
    intro h
    have hφ := Nat.totient_pos.mpr hsNpos
    have h1 : Φ.natDegree = (s * N).totient := natDegree_cyclotomic _ _
    rw [h] at h1
    simp at h1
    omega
  have hdiv := modByMonic_add_div p Φ
  have hdivQ := congrArg (Polynomial.map (Int.castRingHom ℚ)) hdiv
  simp only [Polynomial.map_add, Polynomial.map_mul] at hdivQ
  have hΦmap : Φ.map (Int.castRingHom ℚ) = cyclotomic (s * N) ℚ :=
    map_cyclotomic _ _
  rw [hΦmap] at hdivQ
  have hdvdR : cyclotomic (s * N) ℚ
      ∣ (p %ₘ Φ).map (Int.castRingHom ℚ) := by
    have h1 : cyclotomic (s * N) ℚ
        ∣ (p %ₘ Φ).map (Int.castRingHom ℚ)
          + cyclotomic (s * N) ℚ * (p /ₘ Φ).map (Int.castRingHom ℚ) := by
      rw [hdivQ]; exact hdvdQ
    obtain ⟨c, hc⟩ := h1
    exact ⟨c - (p /ₘ Φ).map (Int.castRingHom ℚ), by
      linear_combination hc⟩
  have hdegR : ((p %ₘ Φ).map (Int.castRingHom ℚ)).natDegree
      < (cyclotomic (s * N) ℚ).natDegree := by
    calc ((p %ₘ Φ).map (Int.castRingHom ℚ)).natDegree
        ≤ (p %ₘ Φ).natDegree := natDegree_map_le
      _ < Φ.natDegree := natDegree_modByMonic_lt p hΦmonic hΦne1
      _ = (cyclotomic (s * N) ℚ).natDegree := by
          rw [natDegree_cyclotomic, natDegree_cyclotomic]
  have hR0 : (p %ₘ Φ).map (Int.castRingHom ℚ) = 0 :=
    eq_zero_of_dvd_of_natDegree_lt hdvdR hdegR
  have hR : p %ₘ Φ = 0 := by
    have hinj := map_injective (Int.castRingHom ℚ)
      (by exact_mod_cast Int.cast_injective)
    apply hinj
    rw [hR0, Polynomial.map_zero]
  refine ⟨p /ₘ Φ, ?_⟩
  rw [hR, zero_add] at hdiv
  exact hdiv.symm

/-- Gram identity transport `ℂ → ℤ[ζ_{sN}]`: if the complex images of
`B C` (root-of-unity entry matrices) satisfy `B C = n • I` in `ℂ`,
the identity already holds in the cyclotomic integer ring. -/
theorem gram_cycInt_of_complex83A2 {s N n : ℕ} (hsN : s * N ≠ 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B C : Matrix ι ι (CycInt s N)}
    (hgram : B.map (cycEmbed s N hsN) * C.map (cycEmbed s N hsN)
      = (n : ℂ) • (1 : Matrix ι ι ℂ)) :
    B * C = (n : CycInt s N) • (1 : Matrix ι ι (CycInt s N)) := by
  have hinj := cycEmbed_injective83A2 s N hsN
  ext a k
  apply hinj
  have h1 : cycEmbed s N hsN ((B * C) a k)
      = (B.map (cycEmbed s N hsN) * C.map (cycEmbed s N hsN)) a k := by
    rw [← Matrix.map_mul]
    rfl
  have h2 : cycEmbed s N hsN (((n : CycInt s N) • (1 : Matrix ι ι (CycInt s N))) a k)
      = ((n : ℂ) • (1 : Matrix ι ι ℂ)) a k := by
    by_cases hak : a = k <;> simp [hak]
  rw [h1, h2, hgram]

/-- **Coprime-`s` reduction (P3 core).**  `B, C` are the actual Fourier
matrix and its adjoint over `ℤ[ζ_{sN}]`, factored entrywise as an
`s`-phase `ζ_s^{u}` times the dephased horizontal entries `B0, C0`
(physical row/column labels retained).  If `B * C = n • I` in
`ℤ[ζ_{sN}]` (from the complex spectral identity via
`gram_cycInt_of_complex83A2`) and `s ∤ n`, then erasing the phases is
exactly reduction at a prime over `s`: the reduced Gram identity
`B0 B0* ≡ nI` holds in the residue ring, `n` is a unit there,
`det B0` is a unit in the residue ring and nonzero in `ℤ[ζ_{sN}]`,
and the complex horizontal matrix `B0` is invertible.
No hypothesis `n ∣ s * N` (i.e. `|X| ∣ |G|`) at the entrance. -/
theorem coprime_s_reduction83A2 {s N n : ℕ} (hs : s.Prime) (hN : 0 < N)
    (hcop : Nat.Coprime s N) (hsn : ¬ s ∣ n)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B B0 C C0 : Matrix ι ι (CycInt s N)}
    (hB : ∀ a k, ∃ u : ℕ, B a k
      = ((AdjoinRoot.root (cyclotomic (s * N) ℤ)) ^ N) ^ u * B0 a k)
    (hC : ∀ a k, ∃ u : ℕ, C a k
      = ((AdjoinRoot.root (cyclotomic (s * N) ℤ)) ^ N) ^ u * C0 a k)
    (hgram : B * C = (n : CycInt s N) • (1 : Matrix ι ι (CycInt s N))) :
    B.map (redMap s N hs hN hcop) = B0.map (redMap s N hs hN hcop)
      ∧ C.map (redMap s N hs hN hcop) = C0.map (redMap s N hs hN hcop)
      ∧ B0.map (redMap s N hs hN hcop) * C0.map (redMap s N hs hN hcop)
          = (n : Residue s N) • (1 : Matrix ι ι (Residue s N))
      ∧ IsUnit (B0.map (redMap s N hs hN hcop)).det
      ∧ (∃ Binv : Matrix ι ι (Residue s N),
          B0.map (redMap s N hs hN hcop) * Binv = 1
            ∧ Binv * B0.map (redMap s N hs hN hcop) = 1)
      ∧ B0.det ≠ 0
      ∧ IsUnit (B0.map (cycEmbed s N (by
          exact Nat.mul_ne_zero hs.pos.ne' hN.ne'))) := by
  haveI := residue_nontrivial83A2 hs hN
  have hphase : ∀ {M M0 : Matrix ι ι (CycInt s N)},
      (∀ a k, ∃ u : ℕ, M a k
        = ((AdjoinRoot.root (cyclotomic (s * N) ℤ)) ^ N) ^ u * M0 a k) →
      M.map (redMap s N hs hN hcop) = M0.map (redMap s N hs hN hcop) := by
    intro M M0 hM
    ext a k
    obtain ⟨u, hu⟩ := hM a k
    show redMap s N hs hN hcop (M a k) = redMap s N hs hN hcop (M0 a k)
    rw [hu, map_mul, map_pow, redMap_zeta_s, one_pow, one_mul]
  have hB' := hphase hB
  have hC' := hphase hC
  have hgramRed : B0.map (redMap s N hs hN hcop)
        * C0.map (redMap s N hs hN hcop)
      = (n : Residue s N) • (1 : Matrix ι ι (Residue s N)) := by
    rw [← hB', ← hC', ← Matrix.map_mul, hgram]
    ext a k
    by_cases hak : a = k <;> simp [hak]
  obtain ⟨hdetUnit, Binv, hBinv1, hBinv2⟩ :=
    Paqbr82C2.gram_unit_invertible82C2 hgramRed
      (residue_isUnit_natCast83A2 hs hsn)
  have hdetNe : B0.det ≠ 0 := by
    intro h0
    have h1 : redMap s N hs hN hcop B0.det = 0 := by rw [h0, map_zero]
    rw [RingHom.map_det] at h1
    have h2 : (redMap s N hs hN hcop).mapMatrix B0
        = B0.map (redMap s N hs hN hcop) := rfl
    rw [h2] at h1
    exact hdetUnit.ne_zero h1
  have hcomplex : IsUnit (B0.map (cycEmbed s N (by
      exact Nat.mul_ne_zero hs.pos.ne' hN.ne'))) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have h1 : (B0.map (cycEmbed s N (Nat.mul_ne_zero hs.pos.ne' hN.ne'))).det
        = cycEmbed s N (Nat.mul_ne_zero hs.pos.ne' hN.ne') B0.det := by
      exact (RingHom.map_det _ B0).symm
    rw [h1, isUnit_iff_ne_zero]
    intro h0
    apply hdetNe
    have hinj := cycEmbed_injective83A2 s N (Nat.mul_ne_zero hs.pos.ne' hN.ne')
    apply hinj
    rw [h0, map_zero]
  exact ⟨hB', hC', hgramRed, hdetUnit, ⟨Binv, hBinv1, hBinv2⟩, hdetNe,
    hcomplex⟩


/-- Conjugated rows of a matrix with Gram `n • I`, `n ≠ 0`, are linearly
independent (the dephased row vectors of paper §3, once `B0 B0* = nI`
is known; also applied before that via invertibility from reduction). -/
theorem linearIndependent_star_rows_of_gram83A2 {ι : Type*} [Fintype ι]
    [DecidableEq ι] {B : Matrix ι ι ℂ} {n : ℕ} (hn : n ≠ 0)
    (hgram : B * Bᴴ = (n : ℂ) • (1 : Matrix ι ι ℂ)) :
    LinearIndependent ℂ (fun a => star (B a)) := by
  rw [linearIndependent_iff']
  intro t g hg b hb
  have h0 : ∑ k, B b k * (∑ a ∈ t, g a • star (B a)) k = 0 := by
    rw [hg]; simp
  have hexp : ∑ k, B b k * (∑ a ∈ t, g a • star (B a)) k
      = ∑ a ∈ t, g a * (B * Bᴴ) b a := by
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Matrix.conjTranspose_apply]
    ring
  rw [hexp, hgram] at h0
  have hsum : ∑ a ∈ t, g a * ((n : ℂ) • (1 : Matrix ι ι ℂ)) b a
      = g b * n := by
    rw [Finset.sum_eq_single b]
    · simp
    · intro a _ hab
      simp [Matrix.one_apply_ne (Ne.symm hab)]
    · intro hbt; exact absurd hb hbt
  rw [hsum] at h0
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  exact (mul_eq_zero.mp h0).resolve_right hn'

/-- Directness of dephased row spaces: if each `ran A_i` lies in the
span of the conjugated rows of tag `i` and all conjugated rows are
linearly independent (from `B0` invertible, via the reduction), the
ranges are pairwise disjoint. -/
theorem disjoint_range_of_span_subset83A2 {ι m : Type*} [Fintype m]
    [DecidableEq m] {s : ℕ}
    {v : ι → (m → ℂ)} (hv : LinearIndependent ℂ v)
    {tag : ι → Fin s} {A : Fin s → Matrix m m ℂ}
    (hspan : ∀ i, LinearMap.range (Matrix.toLin' (A i))
      ≤ Submodule.span ℂ (v '' {a | tag a = i})) :
    ∀ i j, i ≠ j → Disjoint (LinearMap.range (Matrix.toLin' (A i)))
      (LinearMap.range (Matrix.toLin' (A j))) := by
  intro i j hij
  apply Disjoint.mono (hspan i) (hspan j)
  apply hv.disjoint_span_image
  rw [Set.disjoint_left]
  rintro a ha hb
  exact hij (ha.symm.trans hb)

/-- Commuting projections with pairwise disjoint ranges are pairwise
orthogonal: `A_i A_j = 0` for `i ≠ j` (paper §3: "Since the `A_i`
commute, pairwise zero intersection implies `A_i A_j = 0`").  Commutation
is the Halmos output (Batch82C1, odd `s`); directness is from the
reduction invertibility above. -/
theorem proj_orthogonal_of_commute_disjoint83A2 {m : Type*} [Fintype m]
    [DecidableEq m] {s : ℕ} {A : Fin s → Matrix m m ℂ}
    (hcomm : ∀ i j, A i * A j = A j * A i)
    (hdisj : ∀ i j, i ≠ j → Disjoint (LinearMap.range (Matrix.toLin' (A i)))
      (LinearMap.range (Matrix.toLin' (A j)))) :
    ∀ i j, i ≠ j → A i * A j = 0 := by
  intro i j hij
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul]
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, Matrix.toLin'_apply, map_zero,
    LinearMap.zero_apply]
  set y := (A j).mulVec x with hy
  have hyj : (A i).mulVec y ∈ LinearMap.range (Matrix.toLin' (A j)) := by
    refine ⟨(A i).mulVec x, ?_⟩
    rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← hcomm i j,
      ← Matrix.mulVec_mulVec]
  have hyi : (A i).mulVec y ∈ LinearMap.range (Matrix.toLin' (A i)) :=
    ⟨y, rfl⟩
  exact Submodule.disjoint_def.mp (hdisj i j hij) _ hyi hyj

/-- Inner-product adjoint identity for matrices, in coordinates. -/
theorem inner_mulVec83A2 {m : Type*} [Fintype m] (A : Matrix m m ℂ)
    (u v : m → ℂ) :
    (∑ k, star ((A.mulVec u) k) * v k)
      = ∑ k, star (u k) * ((Aᴴ).mulVec v) k := by
  have h1 : ∀ k, (A.mulVec u) k = ∑ j, A k j * u j := fun k => rfl
  have h2 : ∀ k, ((Aᴴ).mulVec v) k = ∑ j, star (A j k) * v j := fun k => rfl
  simp only [h1, h2, star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- **Gram assembly / true unitary (P3).**  Within-tag Gram blocks are
`n • I` (dephasing preserves orthonormality within a tag: the `s`-phases
cancel), cross-tag blocks vanish because conjugated rows lie in the
pairwise orthogonal ranges `ran A_i`.  Hence `B0 B0* = nI` over `ℂ`
and `B0/√n` is a true unitary (Batch82C2 kernel). -/
theorem gram_unitary_of_tag_blocks83A2 {ι : Type*} [Fintype ι]
    [DecidableEq ι] {s n : ℕ} (hn : n ≠ 0)
    {B : Matrix ι ι ℂ} {tag : ι → Fin s} {A : Fin s → Matrix ι ι ℂ}
    (hAidem : ∀ i, A i * A i = A i)
    (hAherm : ∀ i, (A i)ᴴ = A i)
    (hAorth : ∀ i j, i ≠ j → A i * A j = 0)
    (hrow : ∀ a, star (B a)
      ∈ LinearMap.range (Matrix.toLin' (A (tag a))))
    (hwithin : ∀ a b, tag a = tag b →
      (B * Bᴴ) a b = if a = b then (n : ℂ) else 0) :
    B * Bᴴ = (n : ℂ) • (1 : Matrix ι ι ℂ)
      ∧ ((Real.sqrt n)⁻¹ : ℂ) • B ∈ Matrix.unitaryGroup ι ℂ := by
  have hfix : ∀ a, (A (tag a)).mulVec (star (B a)) = star (B a) := by
    intro a
    obtain ⟨x, hx⟩ := hrow a
    have hx' : (A (tag a)).mulVec x = star (B a) := hx
    rw [← hx', Matrix.mulVec_mulVec, hAidem]
  have hgram : B * Bᴴ = (n : ℂ) • (1 : Matrix ι ι ℂ) := by
    ext a b
    by_cases htag : tag a = tag b
    · rw [hwithin a b htag]
      by_cases hab : a = b <;> simp [hab]
    · have hcross : (B * Bᴴ) a b = 0 := by
        have hentry : (B * Bᴴ) a b
            = ∑ k, star (star (B a) k) * star (B b) k := by
          rw [Matrix.mul_apply]
          apply Finset.sum_congr rfl
          intro k _
          simp [Matrix.conjTranspose_apply]
        rw [hentry, ← hfix a, inner_mulVec83A2, hAherm]
        have hzero : (A (tag a)).mulVec (star (B b)) = 0 := by
          obtain ⟨x, hx⟩ := hrow b
          have hx' : (A (tag b)).mulVec x = star (B b) := hx
          rw [← hx', Matrix.mulVec_mulVec, hAorth _ _ htag,
            Matrix.zero_mulVec]
        rw [hzero]
        simp
      rw [hcross]
      have hab : a ≠ b := fun h => htag (by rw [h])
      simp [Matrix.one_apply_ne hab]
  exact ⟨hgram, Paqbr82C2.gram_unitary82C2 hn hgram⟩

/-- Duplicate projected horizontal rows or columns are impossible:
if `B a k = F (hrow a) (hcol k)` (entries depend only on horizontal
labels) and `B B* = nI`, `n ≠ 0`, then `hrow` and `hcol` are injective.
The two horizontal projections are genuine sets of size `n`. -/
theorem horizontal_injective83A2 {ι α β : Type*} [Fintype ι]
    [DecidableEq ι] {B : Matrix ι ι ℂ} {n : ℕ} (hn : n ≠ 0)
    (hgram : B * Bᴴ = (n : ℂ) • (1 : Matrix ι ι ℂ))
    {hrow : ι → α} {hcol : ι → β} {F : α → β → ℂ}
    (hB : ∀ a k, B a k = F (hrow a) (hcol k)) :
    Function.Injective hrow ∧ Function.Injective hcol := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hentry : ∀ a b, (∑ k, B a k * star (B b k))
      = if a = b then (n : ℂ) else 0 := by
    intro a b
    have h := congrFun (congrFun hgram a) b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at h
    exact h.trans (by by_cases hab : a = b <;> simp [hab])
  constructor
  · intro a b hab
    by_contra hne
    have hrow_eq : ∀ k, B a k = B b k := by
      intro k; rw [hB a k, hB b k, hab]
    have h1 := hentry a b
    have h2 := hentry a a
    rw [if_neg hne] at h1
    rw [if_pos rfl] at h2
    have hsum : (∑ k, B a k * star (B b k))
        = ∑ k, B a k * star (B a k) := by
      apply Finset.sum_congr rfl
      intro k _; rw [hrow_eq k]
    rw [hsum, h2] at h1
    exact hn' h1
  · -- columns: use Bᴴ B = n • I from invertibility
    obtain ⟨-, Binv, hBinv1, hBinv2⟩ :=
      Paqbr82C2.gram_unit_invertible82C2 hgram (isUnit_iff_ne_zero.mpr hn')
    have hgram' : Bᴴ * B = (n : ℂ) • (1 : Matrix ι ι ℂ) := by
      have hBH : Bᴴ = (n : ℂ) • Binv := by
        calc Bᴴ = Binv * (B * Bᴴ) := by
              rw [← Matrix.mul_assoc, hBinv2, Matrix.one_mul]
          _ = (n : ℂ) • Binv := by
              rw [hgram, Matrix.mul_smul, Matrix.mul_one]
      rw [hBH, Matrix.smul_mul, hBinv2]
    have hentry' : ∀ k l, (∑ a, star (B a k) * B a l)
        = if k = l then (n : ℂ) else 0 := by
      intro k l
      have h := congrFun (congrFun hgram' k) l
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at h
      exact h.trans (by by_cases hkl : k = l <;> simp [hkl])
    intro k l hkl
    by_contra hne
    have hcol_eq : ∀ a, B a k = B a l := by
      intro a; rw [hB a k, hB a l, hkl]
    have h1 := hentry' k l
    have h2 := hentry' k k
    rw [if_neg hne] at h1
    rw [if_pos rfl] at h2
    have hsum : (∑ a, star (B a k) * B a l)
        = ∑ a, star (B a k) * B a k := by
      apply Finset.sum_congr rfl
      intro a _; rw [hcol_eq a]
    rw [hsum, h2] at h1
    exact hn' h1

/-- **True horizontal spectrum.**  With `hrow, hcol` injective, the
horizontal Fourier matrix over the projected label sets
`range hrow × range hcol` has Gram `n • I`; normalized it is unitary.
The horizontal projections form a genuine ordinary spectral pair. -/
theorem horizontal_spectrum83A2 {ι α β : Type*} [Fintype ι]
    [DecidableEq ι] [DecidableEq α] [DecidableEq β]
    {B : Matrix ι ι ℂ} {n : ℕ} (hn : n ≠ 0)
    (hgram : B * Bᴴ = (n : ℂ) • (1 : Matrix ι ι ℂ))
    {hrow : ι → α} {hcol : ι → β} {F : α → β → ℂ}
    (hB : ∀ a k, B a k = F (hrow a) (hcol k))
    (hinjrow : Function.Injective hrow)
    (hinjcol : Function.Injective hcol) :
    ∃ BH : Matrix (Set.range hrow) (Set.range hcol) ℂ,
      BH * BHᴴ = (n : ℂ) • (1 : Matrix (Set.range hrow) (Set.range hrow) ℂ)
        ∧ ∀ a k, BH ⟨hrow a, ⟨a, rfl⟩⟩ ⟨hcol k, ⟨k, rfl⟩⟩ = B a k := by
  refine ⟨fun x y => F x.1 y.1, ?_, fun a k => (hB a k).symm⟩
  ext ⟨x, a, rfl⟩ ⟨y, b, rfl⟩
  have hsum : (∑ z : Set.range hcol, F (hrow a) z.1 * star (F (hrow b) z.1))
      = ∑ k, B a k * star (B b k) := by
    symm
    apply Fintype.sum_equiv (Equiv.ofInjective hcol hinjcol)
    intro k
    simp [hB a k, hB b k]
  have hentry : (∑ k, B a k * star (B b k))
      = if a = b then (n : ℂ) else 0 := by
    have h := congrFun (congrFun hgram a) b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at h
    exact h.trans (by by_cases hab : a = b <;> simp [hab])
  show (∑ z : Set.range hcol, F (hrow a) z.1 * star (F (hrow b) z.1)) = _
  rw [hsum, hentry]
  by_cases hab : a = b
  · subst hab; simp
  · have hne : (⟨hrow a, ⟨a, rfl⟩⟩ : Set.range hrow)
        ≠ ⟨hrow b, ⟨b, rfl⟩⟩ := by
      intro h
      exact hab (hinjrow (Subtype.mk.injEq .. |>.mp h))
    simp [hab, Matrix.one_apply_ne hne]

/-- **Graph tiling lift, conditional on the two-primary endpoint.**
`X ⊆ C_s × H` is a graph over its horizontal projection (injectivity
from `horizontal_injective83A2`), and the horizontal projection is a
genuine spectral set in `H` (from `horizontal_spectrum83A2`, transported
to finset labels by the consumer).  The named hypothesis
`hTwoPrimarySpectralTileEndpoint` is the ordinary two-primary
spectral⇒tile theorem (Song–Wang), **not yet proved in Lean at general
scope** (Batch83 C1 line); this theorem is conditional consumption
only and does not claim it.  Given it, `X` tiles `C_s × H` by the
horizontal complement times the full `s`-fibre (Batch82C2 kernel). -/
theorem graph_tiling_conditional83A2 {s : ℕ} {H : Type*} [AddCommGroup H]
    [DecidableEq H] {X : Finset (ZMod s × H)}
    (hinj : ∀ x ∈ X, ∀ y ∈ X, x.2 = y.2 → x = y)
    {YH : Finset H}
    (hspec : ∃ M : Matrix (X.image Prod.snd) YH ℂ,
      M * Mᴴ = ((X.image Prod.snd).card : ℂ)
        • (1 : Matrix (X.image Prod.snd) (X.image Prod.snd) ℂ))
    (hTwoPrimarySpectralTileEndpoint :
      ∀ (A Y : Finset H), A.Nonempty →
        (∃ M : Matrix A Y ℂ,
          M * Mᴴ = (A.card : ℂ) • (1 : Matrix A A ℂ)) →
        ∃ D : Set H, ∀ h : H, ∃! pair : (↑A : Set H) × D,
          pair.1.val + pair.2.val = h)
    (hXne : X.Nonempty) :
    ∃ D : Set H, ∀ z : ZMod s × H,
      ∃! pair : X × (Set.univ ×ˢ D), pair.1.val + pair.2.val = z := by
  have hAne : (X.image Prod.snd).Nonempty := hXne.image _
  obtain ⟨D, hD⟩ := hTwoPrimarySpectralTileEndpoint _ _ hAne hspec
  refine ⟨D, fun z => Paqbr82C2.graph_tiling_prod82C2 hinj ?_ z⟩
  intro h
  have hD' := hD h
  rwa [Finset.coe_image] at hD'

/-! ## Regression examples (true calls of the main theorems) -/

/-- Integral identity at `s = 3, N = 2`: `Φ₆ · Φ₂ = Φ₂(X³)`. -/
example : cyclotomic (3 * 2) ℤ * cyclotomic 2 ℤ
    = (cyclotomic 2 ℤ).comp (X ^ 3) :=
  cyclotomic_mul_prime83A2 (by norm_num) (by norm_num) (by decide)

/-- Reduction at `s = 3, N = 2`: `ζ₃ ↦ 1`, `ζ₂ ↦` primitive square root
of unity in the residue ring. -/
example : redMap 3 2 (by norm_num) (by norm_num) (by decide)
    ((AdjoinRoot.root (cyclotomic (3 * 2) ℤ)) ^ 2) = 1 :=
  redMap_zeta_s 3 2 (by norm_num) (by norm_num) (by decide)

example : IsPrimitiveRoot
    (redMap 3 2 (by norm_num) (by norm_num) (by decide)
      ((AdjoinRoot.root (cyclotomic (3 * 2) ℤ)) ^ 3)) 2 :=
  redMap_zeta_H_primitive83A2 3 2 (by norm_num) (by norm_num) (by decide)

/-- Main reduction at `s = 3, N = 2, n = 1`, `B = B0 = C = C0 = I`:
reduced determinant is a unit, `det B0 ≠ 0`, complex `B0` invertible. -/
example : IsUnit ((1 : Matrix (Fin 2) (Fin 2) (CycInt 3 2)).map
      (redMap 3 2 (by norm_num) (by norm_num) (by decide))).det
    ∧ (1 : Matrix (Fin 2) (Fin 2) (CycInt 3 2)).det ≠ 0 := by
  obtain ⟨-, -, -, hdet, -, hdetNe, -⟩ :=
    coprime_s_reduction83A2 (s := 3) (N := 2) (n := 1)
      (by norm_num) (by norm_num) (by decide) (by norm_num)
      (ι := Fin 2) (B := 1) (B0 := 1) (C := 1) (C0 := 1)
      (fun a k => ⟨0, by simp⟩) (fun a k => ⟨0, by simp⟩) (by simp)
  exact ⟨hdet, hdetNe⟩

/-- Gram assembly at `B = I`, one tag, `n = 1`: `B/√1` unitary. -/
example : ((Real.sqrt (1 : ℕ))⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  obtain ⟨-, hunit⟩ := gram_unitary_of_tag_blocks83A2 (n := 1) (by norm_num)
    (s := 1) (B := 1) (tag := fun _ => 0) (A := fun _ => 1)
    (fun i => Matrix.mul_one 1) (fun i => Matrix.conjTranspose_one)
    (fun i j hij => by
      have : i = j := Subsingleton.elim i j
      exact absurd this hij)
    (fun a => by
      refine ⟨star ((1 : Matrix (Fin 2) (Fin 2) ℂ) a), ?_⟩
      simp [Matrix.toLin'_apply])
    (fun a b _ => by
      by_cases hab : a = b <;> simp [hab])
  exact hunit

/-- Horizontal injectivity at `B = I`, `F a k = δ_{ak}`. -/
example : Function.Injective (id : Fin 2 → Fin 2)
    ∧ Function.Injective (id : Fin 2 → Fin 2) :=
  horizontal_injective83A2 (n := 1) (by norm_num)
    (B := 1) (hrow := id) (hcol := id)
    (F := fun a k => (1 : Matrix (Fin 2) (Fin 2) ℂ) a k)
    (by simp) (fun a k => rfl)

#print axioms cyclotomic_mul_prime83A2
#print axioms cyclotomic_mul_prime_mod83A2
#print axioms residue_X_primitive83A2
#print axioms redMap_zeta_s
#print axioms redMap_zeta_H_primitive83A2
#print axioms cycEmbed_injective83A2
#print axioms gram_cycInt_of_complex83A2
#print axioms coprime_s_reduction83A2
#print axioms linearIndependent_star_rows_of_gram83A2
#print axioms disjoint_range_of_span_subset83A2
#print axioms proj_orthogonal_of_commute_disjoint83A2
#print axioms gram_unitary_of_tag_blocks83A2
#print axioms horizontal_injective83A2
#print axioms horizontal_spectrum83A2
#print axioms graph_tiling_conditional83A2

end Paqbr83A2
