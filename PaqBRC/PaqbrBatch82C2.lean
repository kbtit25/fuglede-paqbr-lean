module

public import Mathlib

@[expose] public section

namespace Paqbr82C2

open Polynomial Matrix

/-!
# Batch82 C2 (P3 capacity): cyclotomic reduction `ζ_s ↦ 1`, Gram unit,
horizontal Fourier unitary, graph tiling lift

Paper §3 (s odd prime, `s ∤ n`): the dephased horizontal Fourier matrix `B0`
has entries in the ring of integers of the horizontal cyclotomic field;
reducing at a place over `s` sends `ζ_s ↦ 1` and the original Gram identity
becomes `B0 B0* ≡ nI` with `n` a unit in the residue ring, hence `B0` is
invertible over the residue ring (and over `ℂ`, `B0/√n` is unitary).
The horizontal projections are then genuine smaller spectral pairs, tile `H`,
and since the original set is a graph over its `H`-projection, the product of
a horizontal complement with the full `s`-fibre tiles `G`.

This module proves the three actual kernels, self-contained over Mathlib:
1. `gram_unit_invertible82C2` / `gram_unitary82C2`: Gram identity with unit
   scalar ⇒ determinant unit, two-sided inverse; over `ℂ`, `B/√n` unitary.
2. `cyclotomic_reduction82C2`: literal `ζ ↦ 1` reduction (matrices over
   `ℤ[X]`, `X` playing `ζ_s`, evaluated at `1` then cast to `ZMod s`),
   `s ∤ n` ⇒ reduced matrix invertible; plus
   `cyclotomic_eval_one82C2` (`Φ_s(1) = s`) and
   `cyclotomic_map_zmod82C2` (`Φ_s ≡ (X-1)^(s-1)` in `(ZMod s)[X]`, i.e.
   `ζ_s ↦ 1` is the unique root mod `s`, with multiplicity `s-1`).
3. `graph_tiling_lift82C2` / `graph_tiling_prod82C2`: `X` injective on the
   fibres of an additive projection `π : G →+ H` and `π(X)` tiling `H` by
   `D` ⇒ `X` tiles `G` by the full-fibre complement `π ⁻¹' D`
   (product form: complement `Set.univ ×ˢ D`).

No oddness is used in these kernels and nothing here extends the odd
projection-commutation argument (C1) to the prime `2`; the odd hypothesis
lives in C1, these are the capacity kernels around it.
-/

/-- Gram identity with unit scalar ⇒ determinant is a unit and the matrix
has a two-sided inverse.  Paper P3: `B0 B0* ≡ nI`, `n` a unit in the
residue ring, hence `B0` invertible over the residue ring. -/
theorem gram_unit_invertible82C2 {R : Type*} [CommRing R] {m : Type*}
    [Fintype m] [DecidableEq m] {B C : Matrix m m R} {n : ℕ}
    (hgram : B * C = (n : R) • (1 : Matrix m m R)) (hn : IsUnit (n : R)) :
    IsUnit B.det ∧ ∃ Binv : Matrix m m R, B * Binv = 1 ∧ Binv * B = 1 := by
  have hdet : IsUnit (B.det * C.det) := by
    have h := congrArg Matrix.det hgram
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at h
    rw [h]
    exact hn.pow _
  obtain ⟨u, hu⟩ := hdet
  have hBdet : IsUnit B.det :=
    ⟨⟨B.det, C.det * ↑u⁻¹, by
        rw [← mul_assoc, ← hu]; exact Units.mul_inv u, by
        rw [mul_comm (C.det * ↑u⁻¹) B.det, ← mul_assoc, ← hu]; exact Units.mul_inv u⟩, rfl⟩
  obtain ⟨u, hu⟩ := hBdet
  refine ⟨⟨u, hu⟩, (↑u⁻¹ : R) • B.adjugate, ?_, ?_⟩
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, ← hu]
    simp
  · rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, ← hu]
    simp

/-- Complex form: `B * Bᴴ = n • I` with `n ≠ 0` ⇒ `B / √n` is unitary
(the horizontal Fourier matrix of paper §3, once injectivity of the
horizontal labels is known). -/
theorem gram_unitary82C2 {m : Type*} [Fintype m] [DecidableEq m]
    {B : Matrix m m ℂ} {n : ℕ} (hn : n ≠ 0)
    (hgram : B * Bᴴ = (n : ℂ) • (1 : Matrix m m ℂ)) :
    ((Real.sqrt n)⁻¹ : ℂ) • B ∈ Matrix.unitaryGroup m ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  set c : ℂ := ((Real.sqrt n)⁻¹ : ℂ) with hc
  have hstar : star c = c := by simp [hc]
  have hcc : c * star c = (n : ℂ)⁻¹ := by
    rw [hstar, hc]
    have h1 : (((Real.sqrt n)⁻¹ : ℂ)) * (((Real.sqrt n)⁻¹ : ℂ))
        = (((Real.sqrt n)⁻¹ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    push_cast
    rfl
  calc (c • B) * star (c • B)
      = (c * star c) • (B * Bᴴ) := by
        rw [star_smul, Matrix.star_eq_conjTranspose, Matrix.smul_mul,
          Matrix.mul_smul, smul_smul]
    _ = (n : ℂ)⁻¹ • ((n : ℂ) • (1 : Matrix m m ℂ)) := by rw [hcc, hgram]
    _ = 1 := by
        rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), one_smul]

/-- `Φ_s(1) = s` for prime `s` (the `ζ_s ↦ 1` specialization of the
cyclotomic relation has value `s`, so it is a unit away from `s`). -/
theorem cyclotomic_eval_one82C2 {s : ℕ} (hs : s.Prime) :
    Polynomial.eval 1 (Polynomial.cyclotomic s ℤ) = (s : ℤ) := by
  haveI : Fact s.Prime := ⟨hs⟩
  rw [Polynomial.cyclotomic_prime]
  simp

/-- Mod `s`, `Φ_s = (X - 1)^(s-1)` in `(ZMod s)[X]`: the only root of the
`s`-th cyclotomic polynomial in characteristic `s` is `ζ_s = 1`
(with multiplicity `s - 1`).  This is the algebraic content of reducing
at a place over `s` in paper §3. -/
theorem cyclotomic_map_zmod82C2 {s : ℕ} (hs : s.Prime) :
    (Polynomial.cyclotomic s ℤ).map (Int.castRingHom (ZMod s))
      = (Polynomial.X - 1) ^ (s - 1) := by
  haveI : Fact s.Prime := ⟨hs⟩
  rw [Polynomial.map_cyclotomic, Polynomial.cyclotomic_prime]
  apply mul_right_cancel₀ (b := (Polynomial.X - 1 : (ZMod s)[X]))
  · have h : (1 : (ZMod s)[X]) = Polynomial.C 1 := Polynomial.C_1.symm
    rw [h]
    exact Polynomial.X_sub_C_ne_zero (1 : ZMod s)
  · rw [geom_sum_mul, ← pow_succ, Nat.sub_add_cancel hs.pos, sub_pow_char]
    simp

/-- Ring-homomorphism image of a Gram identity: if `B * C = n • I` over
`R` and `n` is a unit in `S`, the reduced matrix `B.map φ` is invertible
over `S`.  Abstract form of the residue reduction in paper §3. -/
theorem gram_map_invertible82C2 {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {m : Type*} [Fintype m] [DecidableEq m]
    {B C : Matrix m m R} {n : ℕ}
    (hgram : B * C = (n : R) • (1 : Matrix m m R)) (hn : IsUnit (n : S)) :
    IsUnit (B.map φ).det
      ∧ ∃ Binv : Matrix m m S, B.map φ * Binv = 1 ∧ Binv * B.map φ = 1 := by
  apply gram_unit_invertible82C2 (C := C.map φ) _ hn
  rw [← Matrix.map_mul, hgram]
  ext i j
  by_cases hij : i = j <;> simp [Matrix.map_apply, hij]

/-- Literal cyclotomic reduction `ζ_s ↦ 1`: `B, C` matrices over `ℤ[X]`
(`X` playing `ζ_s`) with Gram identity `B * C = n • I`; reducing by
`X ↦ 1` and casting to `ZMod s`, if `s ∤ n` then `n` is a unit in the
residue ring and the reduced (dephased) matrix is invertible there.
This is exactly the step "`B0 B0* ≡ nI` with `n` a unit, hence `B0`
invertible over residue" in paper §3. -/
theorem cyclotomic_reduction82C2 {s n : ℕ} (hs : s.Prime) (hsn : ¬ s ∣ n)
    {m : Type*} [Fintype m] [DecidableEq m]
    {B C : Matrix m m ℤ[X]}
    (hgram : B * C = (n : ℤ[X]) • (1 : Matrix m m ℤ[X])) :
    (Int.castRingHom (ZMod s)).comp (Polynomial.evalRingHom 1) Polynomial.X = 1
      ∧ IsUnit (B.map ((Int.castRingHom (ZMod s)).comp
          (Polynomial.evalRingHom 1))).det
      ∧ ∃ Binv : Matrix m m (ZMod s),
          B.map ((Int.castRingHom (ZMod s)).comp (Polynomial.evalRingHom 1))
              * Binv = 1
            ∧ Binv * B.map ((Int.castRingHom (ZMod s)).comp
                (Polynomial.evalRingHom 1)) = 1 := by
  refine ⟨by simp, ?_⟩
  apply gram_map_invertible82C2 _ hgram
  rw [ZMod.isUnit_iff_coprime]
  exact (hs.coprime_iff_not_dvd.mpr hsn).symm

/-- Graph tiling lift: `X ⊆ G` meets every fibre of the additive
projection `π : G →+ H` at most once (so `X` is a graph over `π(X)`),
and `π(X)` tiles `H` with complement `D`; then `X` tiles `G` with the
full-fibre complement `π ⁻¹' D`.  Paper §3: "since the original sets are
graphs over their `H` projections, the product of any horizontal
complement with `C_s` tiles `G`."  No surjectivity of `π` is needed. -/
theorem graph_tiling_lift82C2 {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (π : G →+ H) {X : Finset G} {D : Set H}
    (hinj : ∀ x ∈ X, ∀ y ∈ X, π x = π y → x = y)
    (htile : ∀ h : H, ∃! pair : (π '' ↑X) × D, pair.1.val + pair.2.val = h)
    (g : G) :
    ∃! pair : X × (π ⁻¹' D), pair.1.val + pair.2.val = g := by
  obtain ⟨⟨⟨a, ha⟩, ⟨d, hd⟩⟩, hsum, huniq⟩ := htile (π g)
  obtain ⟨x, hxX, hax⟩ := ha
  -- a = π x, and a + d = π g, so π (g - x) = d
  have hsum' : a + d = π g := hsum
  have hπgx : π (g - x) = d := by
    rw [map_sub, ← hsum', ← hax]
    abel
  refine ⟨(⟨x, hxX⟩, ⟨g - x, by
    show π (g - x) ∈ D
    rw [hπgx]; exact hd⟩), by simp, ?_⟩
  rintro ⟨⟨y, hyX⟩, ⟨t, htD⟩⟩ ht
  -- π y + π t = π g, so uniqueness in H gives π y = a = π x and π t = d
  have hπ : π y + π t = π g := by rw [← map_add, ht]
  have hpair := huniq (⟨π y, ⟨y, hyX, rfl⟩⟩, ⟨π t, htD⟩) hπ
  have hπy : π y = π x := by
    have h1 := congrArg (fun p : (π '' ↑X) × D => p.1.val) hpair
    simpa [hax] using h1
  have hyx : y = x := hinj y hyX x hxX hπy
  have hteq : t = g - x := by
    have : t = g - y := by rw [← ht]; abel
    rw [this, hyx]
  exact Prod.ext (Subtype.ext hyx) (Subtype.ext hteq)

/-- Product form (paper §3 verbatim shape): `X ⊆ A × H` is a graph over
its `H`-projection and `Prod.snd '' X` tiles `H` with complement `D`;
then `X` tiles `A × H` with complement `Set.univ ×ˢ D` — the horizontal
complement times the full first factor (in the paper, `C_s`). -/
theorem graph_tiling_prod82C2 {A H : Type*} [AddCommGroup A] [AddCommGroup H]
    {X : Finset (A × H)} {D : Set H}
    (hinj : ∀ x ∈ X, ∀ y ∈ X, x.2 = y.2 → x = y)
    (htile : ∀ h : H, ∃! pair : ((Prod.snd : A × H → H) '' ↑X) × D,
      pair.1.val + pair.2.val = h)
    (z : A × H) :
    ∃! pair : X × (Set.univ ×ˢ D), pair.1.val + pair.2.val = z := by
  have hinj' : ∀ x ∈ X, ∀ y ∈ X,
      AddMonoidHom.snd A H x = AddMonoidHom.snd A H y → x = y :=
    fun x hx y hy hxy => hinj x hx y hy hxy
  have htile' : ∀ h : H, ∃! pair : ((AddMonoidHom.snd A H) '' ↑X) × D,
      pair.1.val + pair.2.val = h := htile
  have h := graph_tiling_lift82C2 (AddMonoidHom.snd A H) hinj' htile' z
  have hT : (AddMonoidHom.snd A H) ⁻¹' D = Set.univ ×ˢ D := by
    ext p
    simp
  rwa [hT] at h

/-! ## Regression examples (true calls of the main theorems) -/

/-- Gram kernel on `B = C = 2 • I` over `ℚ`, `n = 4`. -/
example : IsUnit (2 • (1 : Matrix (Fin 2) (Fin 2) ℚ)).det
    ∧ ∃ Binv : Matrix (Fin 2) (Fin 2) ℚ,
      (2 • (1 : Matrix (Fin 2) (Fin 2) ℚ)) * Binv = 1
        ∧ Binv * (2 • (1 : Matrix (Fin 2) (Fin 2) ℚ)) = 1 := by
  apply gram_unit_invertible82C2 (C := 2 • (1 : Matrix (Fin 2) (Fin 2) ℚ))
    (n := 4)
  · rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul]
    congr 1
  · norm_num

/-- Unitary kernel on `B = 2 • I` over `ℂ`, `n = 4`: `(1/2) • B` unitary. -/
example : ((Real.sqrt 4)⁻¹ : ℂ) • ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  apply gram_unitary82C2 (n := 4) (by norm_num)
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
    Matrix.mul_smul, mul_one, smul_smul]
  exact congrArg (fun a : ℂ => a • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (by simp; norm_num : (2 : ℂ) * star 2 = ((4 : ℕ) : ℂ))

/-- Cyclotomic facts at `s = 3`: `Φ₃(1) = 3`, `Φ₃ ≡ (X-1)²` mod `3`. -/
example : Polynomial.eval 1 (Polynomial.cyclotomic 3 ℤ) = 3 :=
  cyclotomic_eval_one82C2 (by norm_num)

example : (Polynomial.cyclotomic 3 ℤ).map (Int.castRingHom (ZMod 3))
    = (Polynomial.X - 1) ^ 2 :=
  cyclotomic_map_zmod82C2 (by norm_num)

/-- Reduction kernel: `B = C = X + 1` (1×1 over `ℤ[X]`), Gram `n = 4`
after `X ↦ 1` is not the hypothesis — the hypothesis is the polynomial
identity itself, here `B * C = (X+1)²` is not constant, so use
`B = 2 • I`, `C = 2 • I`, `n = 4`, `s = 3 ∤ 4`. -/
example : (Int.castRingHom (ZMod 3)).comp (Polynomial.evalRingHom 1)
      Polynomial.X = 1
    ∧ IsUnit ((2 • (1 : Matrix (Fin 2) (Fin 2) ℤ[X])).map
        ((Int.castRingHom (ZMod 3)).comp (Polynomial.evalRingHom 1))).det
    ∧ ∃ Binv : Matrix (Fin 2) (Fin 2) (ZMod 3),
        (2 • (1 : Matrix (Fin 2) (Fin 2) ℤ[X])).map
            ((Int.castRingHom (ZMod 3)).comp (Polynomial.evalRingHom 1))
            * Binv = 1
          ∧ Binv * (2 • (1 : Matrix (Fin 2) (Fin 2) ℤ[X])).map
              ((Int.castRingHom (ZMod 3)).comp (Polynomial.evalRingHom 1))
              = 1 := by
  apply cyclotomic_reduction82C2 (s := 3) (n := 4)
    (C := 2 • (1 : Matrix (Fin 2) (Fin 2) ℤ[X])) (by norm_num) (by norm_num)
  rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul,
    Nat.cast_smul_eq_nsmul]
  exact congrArg (fun a : ℕ => a • (1 : Matrix (Fin 2) (Fin 2) ℤ[X])) rfl

/-- Graph tiling kernel: `X = {(0,0), (1,1)} ⊆ ZMod 2 × ZMod 2` is a
graph over its second projection (which is all of `ZMod 2`, tiling by
`D = {0}`), so `X` tiles with complement `univ ×ˢ {0}`. -/
example (z : ZMod 2 × ZMod 2) :
    ∃! pair : ({(0, 0), (1, 1)} : Finset (ZMod 2 × ZMod 2))
        × (Set.univ ×ˢ ({0} : Set (ZMod 2))),
      pair.1.val + pair.2.val = z := by
  apply graph_tiling_prod82C2
  · intro x hx y hy hxy
    fin_cases hx <;> fin_cases hy <;> simp_all
  · intro h
    have himg : (Prod.snd : ZMod 2 × ZMod 2 → ZMod 2)
        '' ↑({(0, 0), (1, 1)} : Finset (ZMod 2 × ZMod 2))
        = Set.univ := by
      ext a
      simp only [Set.mem_univ, iff_true]
      fin_cases a
      · exact ⟨(0, 0), by simp, rfl⟩
      · exact ⟨(1, 1), by simp, rfl⟩
    rw [himg]
    refine ⟨(⟨h, trivial⟩, ⟨0, rfl⟩), by simp, ?_⟩
    rintro ⟨⟨a, _⟩, ⟨d, hd⟩⟩ hsum
    simp only [Set.mem_singleton_iff] at hd
    subst hd
    simp at hsum
    exact Prod.ext (Subtype.ext hsum) (Subtype.ext rfl)

#print axioms gram_unit_invertible82C2
#print axioms gram_unitary82C2
#print axioms cyclotomic_eval_one82C2
#print axioms cyclotomic_map_zmod82C2
#print axioms gram_map_invertible82C2
#print axioms cyclotomic_reduction82C2
#print axioms graph_tiling_lift82C2
#print axioms graph_tiling_prod82C2

end Paqbr82C2
