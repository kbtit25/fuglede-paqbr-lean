module
public import Mathlib
public import PaqBRC.PaqbrBatch82B2
@[expose] public section

/-!
# Batch83 B1: P5 actual tag-block rank inputs (paper §4, `s ∣ n` branch)

Actual literal charts: `X Y : Finset (Fin s × ℕ × ℕ)` are the two shores
in `C_s × C_{q^b} × C_{r^c}` (exact tag `Fin s`, horizontal labels in the
box).  `Xl l` / `Yj j` are the horizontal charts at literal tags `l, j`
(possibly empty), `m_l = (Xl l).card`, `b_j = (Yj j).card`.
`Mlj K ζq ζr l j` is the raw horizontal character block over a residue
field `K` with primitive roots `ζq, ζr`; `Ml` concatenates over `j`,
`Nj` stacks over `l`.  Adjoints are reductions of the complex adjoints:
`adjMlj` uses the conjugate-place roots `ζq⁻¹, ζr⁻¹` (no field
involution or Frobenius is assumed on `K`).

Entrance hypotheses are the genuine spectral pair equations only:
row orthogonality and column orthogonality of the unnormalized Fourier
matrix `fourier83B1` (entries `ζs^(l*j) * ξq^(p₁t₁) * ξr^(p₂t₂)`),
nonempty shores, equal cardinalities, box bounds.  No Gram
independence, rank, or balance conclusion is assumed.

Proved (see theorem names below):
* relative primitive-`s` coefficient equality over `ℚ(ζ_H)`, `H = q^b r^c`,
  from cyclotomic transfer to unit conjugates + DFT extraction
  (Batch82B1 `eq_of_mixed_zero`);
* nonnegative integer horizontal mask weights `muY83B1` / `muX83B1`
  (total physical multiplicities across tags), chart weighted complex
  orthogonality, and Batch82B2 `full_rank_F82B2` applied at every
  residue place: full row rank of `Ml`, full column rank of `Nj`, and
  the conjugate-place adjoint ranks (rows of `adjNj`, columns of
  `adjMl`);
* off-diagonal cross-row Gram `Mlj * adjMlj l'` independent of `j`
  (`l ≠ l'`) and cross-column Gram `adjMlj l * Mlk` independent of `l`
  (`j ≠ k`), over `ℂ` and over every residue place `K`;
* same-tag total Gram `∑ j, Mlj * adjMlj = n • 1` and
  `∑ l, adjMlj * Mlj = n • 1` over every residue place `K`
  (cyclotomic transfer of the complex orthogonality; `n = Y.card`).

Not claimed here: `Nj* * Nk = 0` in characteristic `s` (B2, from the
Gram independence + `s ∣ n`), block balance / invertibility (B2),
unitary lift (B3), PAQBR top level.
-/

namespace Paqbr83B1

open Finset Polynomial Matrix

attribute [local instance] Classical.propDecidable

/-! ## Cyclotomic transfer primitives -/

/-- An integer polynomial vanishing at a primitive `N`-th root in `ℂ`
vanishes at every primitive `N`-th root in every field (any
characteristic): over `ℚ` the cyclotomic polynomial divides it, and
monic division descends the divisibility to `ℤ[X]`. -/
theorem eval₂_eq_zero_of_primitive83B1 {N : ℕ} (hN : 0 < N)
    {η : ℂ} (hη : IsPrimitiveRoot η N) (P : ℤ[X])
    (hP : eval₂ (Int.castRingHom ℂ) η P = 0)
    {K : Type*} [Field K] {η' : K} (hη' : IsPrimitiveRoot η' N) :
    eval₂ (Int.castRingHom K) η' P = 0 := by
  haveI : NeZero (N : ℚ) := ⟨by exact_mod_cast hN.ne'⟩
  -- Divisibility over `ℚ`.
  have hPℚ : aeval η (P.map (Int.castRingHom ℚ)) = 0 := by
    rw [aeval_def, eval₂_map]
    have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)
        = Int.castRingHom ℂ := by
      ext n
      simp
    rw [hcomp]
    exact hP
  have hdvdℚ : cyclotomic N ℚ ∣ P.map (Int.castRingHom ℚ) := by
    rw [hη.minpoly_eq_cyclotomic_of_irreducible
      (cyclotomic.irreducible_rat hN)]
    exact minpoly.dvd ℚ η hPℚ
  -- Monic division over `ℤ`; the remainder maps to a multiple of the
  -- cyclotomic polynomial of smaller degree, hence is zero.
  set R := P %ₘ cyclotomic N ℤ with hRdef
  set Q := P /ₘ cyclotomic N ℤ with hQdef
  have hPQ : R + cyclotomic N ℤ * Q = P := modByMonic_add_div P _
  have hmap : R.map (Int.castRingHom ℚ)
      + cyclotomic N ℚ * Q.map (Int.castRingHom ℚ)
      = P.map (Int.castRingHom ℚ) := by
    have h := congrArg (Polynomial.map (Int.castRingHom ℚ)) hPQ
    simpa [map_add, map_mul, map_cyclotomic] using h
  have hdvdR : cyclotomic N ℚ ∣ R.map (Int.castRingHom ℚ) := by
    have h : R.map (Int.castRingHom ℚ)
        = P.map (Int.castRingHom ℚ)
          - cyclotomic N ℚ * Q.map (Int.castRingHom ℚ) := by
      rw [← hmap]; abel
    rw [h]
    exact dvd_sub hdvdℚ (dvd_mul_right _ _)
  have hR0 : R = 0 := by
    by_contra hR
    have hRmap : R.map (Int.castRingHom ℚ) ≠ 0 := by
      intro h0
      apply hR
      have hinj := Polynomial.map_injective (Int.castRingHom ℚ)
        (fun a b hab => by change (a : ℚ) = (b : ℚ) at hab; exact_mod_cast hab)
      apply hinj
      rw [h0, Polynomial.map_zero]
    have h1 : (cyclotomic N ℚ).natDegree
        ≤ (R.map (Int.castRingHom ℚ)).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvdR hRmap
    have h2 : (R.map (Int.castRingHom ℚ)).natDegree ≤ R.natDegree :=
      Polynomial.natDegree_map_le
    have h3 : R.natDegree < (cyclotomic N ℤ).natDegree := by
      rw [Polynomial.natDegree_lt_iff_degree_lt hR,
        Polynomial.natDegree_cyclotomic]
      exact (degree_modByMonic_lt P (cyclotomic.monic N ℤ)).trans_eq
        (degree_cyclotomic N ℤ)
    simp only [Polynomial.natDegree_cyclotomic] at h1 h3
    omega
  -- Hence `P = cyclotomic * Q` over `ℤ`, and evaluation at `η'` is zero.
  have hPeq : P = cyclotomic N ℤ * Q := by
    rw [← hPQ, hR0, zero_add]
  rw [hPeq, eval₂_mul]
  have hroot : eval₂ (Int.castRingHom K) η' (cyclotomic N ℤ) = 0 := by
    have h1 := IsPrimitiveRoot.isRoot_cyclotomic hN hη'
    rw [IsRoot.def] at h1
    rw [eval₂_eq_eval_map, map_cyclotomic]
    exact h1
  rw [hroot, zero_mul]

/-- Combined primitive `q^b * r^c` root with prescribed prime-power
powers (CRT), in any field.  Handles exponent `0` on either axis. -/
theorem exists_primitive_mul83B1 {q r b c : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r) {K : Type*} [Field K] {ξq ξr : K}
    (hξq : IsPrimitiveRoot ξq (q ^ b)) (hξr : IsPrimitiveRoot ξr (r ^ c)) :
    ∃ η : K, IsPrimitiveRoot η (q ^ b * r ^ c) ∧ η ^ (r ^ c) = ξq
      ∧ η ^ (q ^ b) = ξr := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · refine ⟨ξr, ?_, ?_, ?_⟩
    · simpa using hξr
    · have h1 : ξq = 1 := by
        have := hξq.pow_eq_one
        simpa using this
      rw [hξr.pow_eq_one, h1]
    · simp
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · refine ⟨ξq, ?_, ?_, ?_⟩
    · simpa using hξq
    · simp
    · have h1 : ξr = 1 := by
        have := hξr.pow_eq_one
        simpa using this
      rw [hξq.pow_eq_one, h1]
  set Q := q ^ b with hQdef
  set R := r ^ c with hRdef
  have hQ : 1 < Q := Nat.one_lt_pow hb.ne' hq.one_lt
  have hR : 1 < R := Nat.one_lt_pow hc.ne' hr.one_lt
  have hcop : Q.Coprime R :=
    ((Nat.coprime_primes hq hr).mpr hqr).pow b c
  obtain ⟨s, -, hs⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop.symm hQ
  obtain ⟨t, -, ht⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hR
  have hsmod : s * R ≡ 1 [MOD Q] := by
    rw [Nat.ModEq, mul_comm, hs, Nat.mod_eq_of_lt hQ]
  have htmod : t * Q ≡ 1 [MOD R] := by
    rw [Nat.ModEq, mul_comm, ht, Nat.mod_eq_of_lt hR]
  have hsQ : s.Coprime Q := Nat.coprime_of_mul_modEq_one R hsmod
  have htR : t.Coprime R := Nat.coprime_of_mul_modEq_one Q htmod
  refine ⟨ξq ^ s * ξr ^ t, ?_, ?_, ?_⟩
  · rw [IsPrimitiveRoot.iff_orderOf]
    have h1 := (Commute.all (ξq ^ s) (ξr ^ t)).orderOf_mul_eq_mul_orderOf_of_coprime
      (by rw [← (hξq.pow_of_coprime s hsQ).eq_orderOf,
            ← (hξr.pow_of_coprime t htR).eq_orderOf]; exact hcop)
    rw [h1, ← (hξq.pow_of_coprime s hsQ).eq_orderOf,
      ← (hξr.pow_of_coprime t htR).eq_orderOf]
  · have h2 : (ξr ^ t) ^ R = 1 := by
      rw [← pow_mul, mul_comm t R, pow_mul, hξr.pow_eq_one, one_pow]
    rw [mul_pow, h2, mul_one, ← pow_mul,
      pow_eq_pow_of_modEq hsmod hξq.pow_eq_one, pow_one]
  · have h2 : (ξq ^ s) ^ Q = 1 := by
      rw [← pow_mul, mul_comm s Q, pow_mul, hξq.pow_eq_one, one_pow]
    rw [mul_pow, h2, one_mul, ← pow_mul,
      pow_eq_pow_of_modEq htmod hξr.pow_eq_one, pow_one]

/-- Evaluation of the two-axis monomial sum at a combined root. -/
theorem eval₂_monomial_sum83B1 {q r b c : ℕ} {L : Type*} [Field L]
    (θ α β : L) (hα : θ ^ (r ^ c) = α) (hβ : θ ^ (q ^ b) = β)
    {ι : Type*} (T : Finset ι) (a b' : ι → ℕ) (coeff : ι → ℤ) :
    eval₂ (Int.castRingHom L) θ
        (∑ i ∈ T, monomial (a i * r ^ c + b' i * q ^ b) (coeff i))
      = ∑ i ∈ T, (coeff i : L) * α ^ (a i) * β ^ (b' i) := by
  change eval₂RingHom (Int.castRingHom L) θ
      (∑ i ∈ T, monomial (a i * r ^ c + b' i * q ^ b) (coeff i)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change eval₂ (Int.castRingHom L) θ
      (monomial (a i * r ^ c + b' i * q ^ b) (coeff i)) = _
  rw [eval₂_monomial]
  have hcast : Int.castRingHom L (coeff i) = (coeff i : L) := by simp
  rw [hcast, pow_add, pow_mul' θ (a i) (r ^ c), pow_mul' θ (b' i) (q ^ b),
    hα, hβ]
  ring

/-- Integer-coefficient two-axis character sums transfer from the
complex primitive roots to primitive roots in any field. -/
theorem transfer_sum83B1 {q r b c : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r) {ξq ξr : ℂ}
    (hξq : IsPrimitiveRoot ξq (q ^ b)) (hξr : IsPrimitiveRoot ξr (r ^ c))
    {K : Type*} [Field K] {ζq ζr : K}
    (hζq : IsPrimitiveRoot ζq (q ^ b)) (hζr : IsPrimitiveRoot ζr (r ^ c))
    {ι : Type*} (T : Finset ι) (a b' : ι → ℕ) (coeff : ι → ℤ)
    (h : ∑ i ∈ T, (coeff i : ℂ) * ξq ^ (a i) * ξr ^ (b' i) = 0) :
    ∑ i ∈ T, (coeff i : K) * ζq ^ (a i) * ζr ^ (b' i) = 0 := by
  obtain ⟨η, hη, hηR, hηQ⟩ := exists_primitive_mul83B1 hq hr hqr hξq hξr
  obtain ⟨η', hη', hη'R, hη'Q⟩ := exists_primitive_mul83B1 hq hr hqr hζq hζr
  set P : ℤ[X] := ∑ i ∈ T,
    monomial (a i * r ^ c + b' i * q ^ b) (coeff i) with hPdef
  have hPvalℂ : eval₂ (Int.castRingHom ℂ) η P
      = ∑ i ∈ T, (coeff i : ℂ) * ξq ^ (a i) * ξr ^ (b' i) :=
    eval₂_monomial_sum83B1 η ξq ξr hηR hηQ T a b' coeff
  have hPvalK : eval₂ (Int.castRingHom K) η' P
      = ∑ i ∈ T, (coeff i : K) * ζq ^ (a i) * ζr ^ (b' i) :=
    eval₂_monomial_sum83B1 η' ζq ζr hη'R hη'Q T a b' coeff
  have h0 := eval₂_eq_zero_of_primitive83B1
    (N := q ^ b * r ^ c) (mul_pos (pow_pos hq.pos _) (pow_pos hr.pos _)) hη P
    (hPvalℂ.trans h) hη'
  exact hPvalK.symm.trans h0

/-- **Relative primitive-`s` coefficient equality.**  If
`∑ j, ζs^(d*j) * A j = 0` with `s ∤ d` and each `A j` an actual
horizontal character sum (hence in `ℚ(ζ_H)`, `H = q^b * r^c` coprime
to `s`), then all `A j` are equal.  Proof: the relation is a rational
polynomial in a primitive `s*H` root; cyclotomic transfer to the unit
conjugates fixing `ζ_H` gives every nontrivial Fourier coefficient
zero; DFT extraction (Batch82B1) gives constancy. -/
theorem relative_coeff_eq83B1 {s q r b c : ℕ} (hs : s.Prime)
    (hq : q.Prime) (hr : r.Prime) (hsq : s ≠ q) (hsr : s ≠ r)
    (hqr : q ≠ r) {ζs ξq ξr : ℂ}
    (hζs : IsPrimitiveRoot ζs s) (hξq : IsPrimitiveRoot ξq (q ^ b))
    (hξr : IsPrimitiveRoot ξr (r ^ c))
    {d : ℕ} (hd : ¬ s ∣ d) (A : Fin s → ℂ)
    (hA : ∀ j, ∃ (T : Finset (ℕ × ℕ)) (a b' : ℕ × ℕ → ℕ),
      A j = ∑ t ∈ T, ξq ^ (a t) * ξr ^ (b' t))
    (hsum : ∑ j, ζs ^ (d * j.val) * A j = 0) :
    ∀ j j', A j = A j' := by
  choose T a b' hA' using hA
  set H := q ^ b * r ^ c with hHdef
  have hHpos : 0 < H := mul_pos (pow_pos hq.pos _) (pow_pos hr.pos _)
  have hcop_sH : s.Coprime H :=
    ((Nat.coprime_primes hs hq).mpr hsq).pow_right b |>.mul_right
      (((Nat.coprime_primes hs hr).mpr hsr).pow_right c)
  obtain ⟨η, hη, hηR, hηQ⟩ := exists_primitive_mul83B1 hq hr hqr hξq hξr
  -- `u * H ≡ 1 [MOD s]`, `s * v ≡ 1 [MOD H]`.
  obtain ⟨u, -, hu⟩ :=
    Nat.exists_mul_mod_eq_one_of_coprime hcop_sH.symm hs.one_lt
  have humod : u * H ≡ 1 [MOD s] := by
    rw [Nat.ModEq, mul_comm, hu, Nat.mod_eq_of_lt hs.one_lt]
  obtain ⟨v, hvmod⟩ : ∃ v, s * v ≡ 1 [MOD H] := by
    by_cases hH1 : H = 1
    · exact ⟨0, by rw [hH1]; exact Nat.modEq_one⟩
    · have hH1' : 1 < H := lt_of_le_of_ne hHpos (Ne.symm hH1)
      obtain ⟨v, -, hv⟩ :=
        Nat.exists_mul_mod_eq_one_of_coprime hcop_sH hH1'
      exact ⟨v, by rw [Nat.ModEq, hv, Nat.mod_eq_of_lt hH1']⟩
  set θ : ℂ := ζs ^ u * η ^ v with hθdef
  have hθH : θ ^ H = ζs := by
    have h2 : (η ^ v) ^ H = 1 := by
      rw [← pow_mul, mul_comm v H, pow_mul, hη.pow_eq_one, one_pow]
    rw [hθdef, mul_pow, h2, mul_one, ← pow_mul,
      pow_eq_pow_of_modEq humod hζs.pow_eq_one, pow_one]
  have hθs : θ ^ s = η := by
    have h2 : (ζs ^ u) ^ s = 1 := by
      rw [← pow_mul, mul_comm u s, pow_mul, hζs.pow_eq_one, one_pow]
    rw [hθdef, mul_pow, h2, one_mul, ← pow_mul, mul_comm v s,
      pow_eq_pow_of_modEq hvmod hη.pow_eq_one, pow_one]
  have hu_cop : u.Coprime s := Nat.coprime_of_mul_modEq_one H humod
  have hv_cop : v.Coprime H :=
    Nat.coprime_of_mul_modEq_one s (by rw [mul_comm]; exact hvmod)
  have hθ : IsPrimitiveRoot θ (s * H) := by
    rw [IsPrimitiveRoot.iff_orderOf, hθdef]
    have h1 := (Commute.all (ζs ^ u) (η ^ v)).orderOf_mul_eq_mul_orderOf_of_coprime
      (by rw [← (hζs.pow_of_coprime u hu_cop).eq_orderOf,
            ← (hη.pow_of_coprime v hv_cop).eq_orderOf]; exact hcop_sH)
    rw [h1, ← (hζs.pow_of_coprime u hu_cop).eq_orderOf,
      ← (hη.pow_of_coprime v hv_cop).eq_orderOf]
  set P : ℤ[X] := ∑ j, ∑ t ∈ T j,
    monomial (H * (d * j.val) + s * (a j t * r ^ c + b' j t * q ^ b)) 1
    with hPdef
  have hPeval : ∀ (θ' w : ℂ), θ' ^ H = w → (θ' ^ s) ^ (r ^ c) = ξq →
      (θ' ^ s) ^ (q ^ b) = ξr →
      eval₂ (Int.castRingHom ℂ) θ' P = ∑ j, w ^ (d * j.val) * A j := by
    intro θ' w hw hR hQ
    rw [hPdef]
    change eval₂RingHom (Int.castRingHom ℂ) θ'
        (∑ j, ∑ t ∈ T j,
          monomial (H * (d * j.val) + s * (a j t * r ^ c + b' j t * q ^ b)) 1)
      = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change eval₂RingHom (Int.castRingHom ℂ) θ'
        (∑ t ∈ T j,
          monomial (H * (d * j.val) + s * (a j t * r ^ c + b' j t * q ^ b)) 1)
      = _
    rw [map_sum, hA' j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    change eval₂ (Int.castRingHom ℂ) θ'
        (monomial (H * (d * j.val) + s * (a j t * r ^ c + b' j t * q ^ b)) 1)
      = _
    rw [eval₂_monomial]
    simp only [map_one, one_mul]
    rw [pow_add, pow_mul θ' H (d * j.val), hw,
      pow_mul θ' s (a j t * r ^ c + b' j t * q ^ b), pow_add,
      pow_mul' (θ' ^ s) (a j t) (r ^ c), pow_mul' (θ' ^ s) (b' j t) (q ^ b),
      hR, hQ]
  have hPθ : eval₂ (Int.castRingHom ℂ) θ P = 0 :=
    (hPeval θ ζs hθH (by rw [hθs]; exact hηR)
      (by rw [hθs]; exact hηQ)).trans hsum
  -- Unit conjugates fixing the horizontal part.
  have hconj : ∀ t : ℕ, 1 ≤ t → t < s →
      ∑ j, A j * (ζs ^ d) ^ (t * j.val) = 0 := by
    intro t ht1 hts
    obtain ⟨k, hk_s, hk_H⟩ := Nat.chineseRemainder hcop_sH t 1
    have ht_cop : t.Coprime s :=
      ((hs.coprime_iff_not_dvd).mpr
        (fun h => by have := Nat.le_of_dvd (by omega) h; omega)).symm
    have hk_cop_s : k.Coprime s :=
      Paqbr82B1.coprime_of_modEq_coprime hk_s ht_cop hs.one_lt
    have hk_cop_H : k.Coprime H := by
      by_cases hH1 : H = 1
      · rw [hH1]; exact Nat.coprime_one_right k
      · have hH1' : 1 < H := lt_of_le_of_ne hHpos (Ne.symm hH1)
        exact Paqbr82B1.coprime_of_modEq_coprime hk_H
          (Nat.coprime_one_left H) hH1'
    have hk_cop : k.Coprime (s * H) := hk_cop_s.mul_right hk_cop_H
    have hθk : IsPrimitiveRoot (θ ^ k) (s * H) :=
      hθ.pow_of_coprime k hk_cop
    have h0 := eval₂_eq_zero_of_primitive83B1
      (N := s * H) (mul_pos hs.pos hHpos) hθ P hPθ hθk
    have hw : (θ ^ k) ^ H = ζs ^ t := by
      rw [← pow_mul, mul_comm k H, pow_mul, hθH,
        pow_eq_pow_of_modEq hk_s hζs.pow_eq_one]
    have hks : (θ ^ k) ^ s = η ^ k := by
      rw [← pow_mul, mul_comm k s, pow_mul, hθs]
    have hR : ((θ ^ k) ^ s) ^ (r ^ c) = ξq := by
      rw [hks, ← pow_mul, mul_comm k (r ^ c), pow_mul, hηR,
        pow_eq_pow_of_modEq
          (Nat.ModEq.of_dvd (dvd_mul_right (q ^ b) (r ^ c)) hk_H)
          hξq.pow_eq_one, pow_one]
    have hQ : ((θ ^ k) ^ s) ^ (q ^ b) = ξr := by
      rw [hks, ← pow_mul, mul_comm k (q ^ b), pow_mul, hηQ,
        pow_eq_pow_of_modEq
          (Nat.ModEq.of_dvd (dvd_mul_left (r ^ c) (q ^ b)) hk_H)
          hξr.pow_eq_one, pow_one]
    have h0' : ∑ j, (ζs ^ t) ^ (d * j.val) * A j = 0 :=
      (hPeval (θ ^ k) (ζs ^ t) hw hR hQ).symm.trans h0
    rw [← h0']
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpow : (ζs ^ t) ^ (d * j.val) = (ζs ^ d) ^ (t * j.val) := by
      rw [← pow_mul, ← pow_mul]
      congr 1
      ring
    rw [hpow, mul_comm]
  have hd_cop : d.Coprime s := ((hs.coprime_iff_not_dvd).mpr hd).symm
  intro j j'
  have h := Paqbr82B1.eq_of_mixed_zero (hζs.pow_of_coprime d hd_cop)
    hs.pos (fun i => if hi : i < s then A ⟨i, hi⟩ else 0)
    (fun t ht1 hts => by
      rw [← Fin.sum_univ_eq_sum_range
        (fun i => (if hi : i < s then A ⟨i, hi⟩ else 0)
          * (ζs ^ d) ^ (t * i)) s]
      exact (Finset.sum_congr rfl fun i _ => by
        rw [dif_pos i.isLt]).trans (hconj t ht1 hts)) j.isLt j'.isLt
  rwa [dif_pos j.isLt, dif_pos j'.isLt] at h




/-! ## Actual literal charts, masks, and horizontal blocks -/

/-- Horizontal chart of a shore `Z` at literal tag `l` (possibly empty). -/
def chart83B1 {s : ℕ} (Z : Finset (Fin s × ℕ × ℕ)) (l : Fin s) :
    Finset (ℕ × ℕ) :=
  (Z.filter fun z => z.1 = l).image Prod.snd

/-- Source chart `X_l`. -/
def Xl83B1 {s : ℕ} (X : Finset (Fin s × ℕ × ℕ)) (l : Fin s) :
    Finset (ℕ × ℕ) :=
  chart83B1 X l

/-- Target chart `Y_j`. -/
def Yj83B1 {s : ℕ} (Y : Finset (Fin s × ℕ × ℕ)) (j : Fin s) :
    Finset (ℕ × ℕ) :=
  chart83B1 Y j

/-- Source chart size `m_l`. -/
def m83B1 {s : ℕ} (X : Finset (Fin s × ℕ × ℕ)) (l : Fin s) : ℕ :=
  (Xl83B1 X l).card

/-- Target chart size `b_j`. -/
def bj83B1 {s : ℕ} (Y : Finset (Fin s × ℕ × ℕ)) (j : Fin s) : ℕ :=
  (Yj83B1 Y j).card

/-- Nonnegative integer horizontal mask weight: total physical
multiplicity of the horizontal point `(x, y)` across all literal tags. -/
def mu83B1 {s : ℕ} (Z : Finset (Fin s × ℕ × ℕ)) (x y : ℕ) : ℕ :=
  ∑ j, if (j, (x, y)) ∈ Z then 1 else 0

/-- Raw horizontal character value. -/
def horiz83B1 {K : Type*} [Field K] (ζq ζr : K) (p t : ℕ × ℕ) : K :=
  ζq ^ (p.1 * t.1) * ζr ^ (p.2 * t.2)

/-- Horizontal block `M_lj` over a residue field `K`. -/
def Mlj83B1 {s : ℕ} {K : Type*} [Field K] (ζq ζr : K)
    (X Y : Finset (Fin s × ℕ × ℕ)) (l j : Fin s) :
    Matrix (Xl83B1 X l) (Yj83B1 Y j) K :=
  Matrix.of fun p t => horiz83B1 ζq ζr p.1 t.1

/-- Adjoint block `M_lj*`: reduction of the complex adjoint, i.e. the
conjugate-place roots `ζq⁻¹, ζr⁻¹` (no involution on `K` assumed). -/
def adjMlj83B1 {s : ℕ} {K : Type*} [Field K] (ζq ζr : K)
    (X Y : Finset (Fin s × ℕ × ℕ)) (l j : Fin s) :
    Matrix (Yj83B1 Y j) (Xl83B1 X l) K :=
  Matrix.of fun t p => horiz83B1 ζq⁻¹ ζr⁻¹ t.1 p.1

/-- `M_l`: row concatenation of the blocks `M_lj` over all target tags. -/
def Ml83B1 {s : ℕ} {K : Type*} [Field K] (ζq ζr : K)
    (X Y : Finset (Fin s × ℕ × ℕ)) (l : Fin s) :
    Matrix (Xl83B1 X l) (Σ j, Yj83B1 Y j) K :=
  Matrix.of fun p jt => horiz83B1 ζq ζr p.1 jt.2.1

/-- `N_j`: column stack of the blocks `M_lj` over all source tags. -/
def Nj83B1 {s : ℕ} {K : Type*} [Field K] (ζq ζr : K)
    (X Y : Finset (Fin s × ℕ × ℕ)) (j : Fin s) :
    Matrix (Σ l, Xl83B1 X l) (Yj83B1 Y j) K :=
  Matrix.of fun lp t => horiz83B1 ζq ζr lp.2.1 t.1

/-- Adjoint of `M_l` (conjugate-place roots). -/
def adjMl83B1 {s : ℕ} {K : Type*} [Field K] (ζq ζr : K)
    (X Y : Finset (Fin s × ℕ × ℕ)) (l : Fin s) :
    Matrix (Σ j, Yj83B1 Y j) (Xl83B1 X l) K :=
  Matrix.of fun jt p => horiz83B1 ζq⁻¹ ζr⁻¹ jt.2.1 p.1

/-- Adjoint of `N_j` (conjugate-place roots). -/
def adjNj83B1 {s : ℕ} {K : Type*} [Field K] (ζq ζr : K)
    (X Y : Finset (Fin s × ℕ × ℕ)) (j : Fin s) :
    Matrix (Yj83B1 Y j) (Σ l, Xl83B1 X l) K :=
  Matrix.of fun t lp => horiz83B1 ζq⁻¹ ζr⁻¹ t.1 lp.2.1

/-- Unnormalized Fourier entry on `C_s × C_{q^b} × C_{r^c}`. -/
noncomputable def fourier83B1 {s : ℕ} (ζs ξq ξr : ℂ)
    (z w : Fin s × ℕ × ℕ) : ℂ :=
  ζs ^ (z.1.val * w.1.val) * horiz83B1 ξq ξr z.2 w.2

theorem mem_chart83B1 {s : ℕ} {Z : Finset (Fin s × ℕ × ℕ)}
    {l : Fin s} {p : ℕ × ℕ} :
    p ∈ chart83B1 Z l ↔ (l, p) ∈ Z := by
  constructor
  · intro hp
    obtain ⟨z, hz, hzp⟩ := Finset.mem_image.mp hp
    obtain ⟨hzZ, hzl⟩ := Finset.mem_filter.mp hz
    have : z = (l, p) := Prod.ext hzl hzp
    rwa [this] at hzZ
  · intro hp
    exact Finset.mem_image.mpr
      ⟨(l, p), Finset.mem_filter.mpr ⟨hp, rfl⟩, rfl⟩

theorem chart_bounds83B1 {s q r b c : ℕ} {Z : Finset (Fin s × ℕ × ℕ)}
    (hZb : ∀ z ∈ Z, z.2.1 < q ^ b ∧ z.2.2 < r ^ c) (l : Fin s) :
    ∀ p ∈ chart83B1 Z l, p.1 < q ^ b ∧ p.2 < r ^ c := by
  intro p hp
  exact hZb (l, p) (mem_chart83B1.mp hp)

theorem sum_chartCard83B1 {s : ℕ} (Z : Finset (Fin s × ℕ × ℕ)) :
    ∑ l, (chart83B1 Z l).card = Z.card := by
  have hcard : ∀ l : Fin s,
      (chart83B1 Z l).card = (Z.filter fun z => z.1 = l).card := by
    intro l
    apply Finset.card_image_of_injOn
    intro z hz z' hz' hzz'
    obtain ⟨-, hzl⟩ := Finset.mem_filter.mp hz
    obtain ⟨-, hz'l⟩ := Finset.mem_filter.mp hz'
    exact Prod.ext (by rw [hzl, hz'l]) hzz'
  rw [Finset.sum_congr rfl (fun l _ => hcard l)]
  exact (Finset.card_eq_sum_card_fiberwise
    (f := fun z : Fin s × ℕ × ℕ => z.1) (t := Finset.univ)
    (fun z _ => Finset.mem_univ z.1)).symm

theorem sum_m83B1 {s : ℕ} (X : Finset (Fin s × ℕ × ℕ)) :
    ∑ l, m83B1 X l = X.card :=
  sum_chartCard83B1 X

theorem sum_bj83B1 {s : ℕ} (Y : Finset (Fin s × ℕ × ℕ)) :
    ∑ j, bj83B1 Y j = Y.card :=
  sum_chartCard83B1 Y

theorem mu_pos_iff83B1 {s : ℕ} {Z : Finset (Fin s × ℕ × ℕ)}
    {x y : ℕ} :
    mu83B1 Z x y ≠ 0 ↔ ∃ j, (j, (x, y)) ∈ Z := by
  unfold mu83B1
  constructor
  · intro h
    by_contra hcon
    push_neg at hcon
    apply h
    exact Finset.sum_eq_zero fun j _ => if_neg (hcon j)
  · rintro ⟨j, hj⟩ hsum
    have h := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => Nat.zero_le _)).mp hsum j (Finset.mem_univ j)
    rw [if_pos hj] at h
    exact one_ne_zero h

theorem mu_eq_zero_of_outside83B1 {s q r b c : ℕ}
    {Z : Finset (Fin s × ℕ × ℕ)}
    (hZb : ∀ z ∈ Z, z.2.1 < q ^ b ∧ z.2.2 < r ^ c)
    {x y : ℕ} (h : q ^ b ≤ x ∨ r ^ c ≤ y) :
    mu83B1 Z x y = 0 := by
  unfold mu83B1
  refine Finset.sum_eq_zero fun j _ => if_neg fun hj => ?_
  obtain ⟨h1, h2⟩ := hZb (j, (x, y)) hj
  change x < q ^ b at h1
  change y < r ^ c at h2
  rcases h with h | h <;> omega

theorem mu_nonempty83B1 {s q r b c : ℕ} {Z : Finset (Fin s × ℕ × ℕ)}
    (hZb : ∀ z ∈ Z, z.2.1 < q ^ b ∧ z.2.2 < r ^ c)
    (hZne : Z.Nonempty) :
    ∃ x y, x < q ^ b ∧ y < r ^ c ∧ mu83B1 Z x y ≠ 0 := by
  obtain ⟨⟨l, x, y⟩, hz⟩ := hZne
  obtain ⟨h1, h2⟩ := hZb (l, (x, y)) hz
  exact ⟨x, y, h1, h2, mu_pos_iff83B1.mpr ⟨l, hz⟩⟩

/-- Summing a function over all literal charts recovers the shore sum. -/
theorem sum_chart83B1 {s : ℕ} (Z : Finset (Fin s × ℕ × ℕ))
    (g : ℕ × ℕ → ℂ) :
    ∑ j, ∑ t ∈ chart83B1 Z j, g t = ∑ z ∈ Z, g z.2 := by
  have h1 : ∀ j : Fin s, ∑ t ∈ chart83B1 Z j, g t
      = ∑ z ∈ Z.filter (fun z => z.1 = j), g z.2 := by
    intro j
    unfold chart83B1
    rw [Finset.sum_image]
    intro z hz z' hz' hzz'
    obtain ⟨-, hzj⟩ := Finset.mem_filter.mp hz
    obtain ⟨-, hz'j⟩ := Finset.mem_filter.mp hz'
    exact Prod.ext (by rw [hzj, hz'j]) hzz'
  rw [Finset.sum_congr rfl (fun j _ => h1 j)]
  exact Finset.sum_fiberwise_of_maps_to
    (fun z _ => Finset.mem_univ z.1)
    (fun z : Fin s × ℕ × ℕ => g z.2)

/-- Box indicator sum at a fixed tag is the chart sum. -/
theorem box_indicator_sum83B1 {s q r b c : ℕ}
    {Z : Finset (Fin s × ℕ × ℕ)}
    (hZb : ∀ z ∈ Z, z.2.1 < q ^ b ∧ z.2.2 < r ^ c) (j : Fin s)
    (f : ℕ → ℕ → ℂ) :
    ∑ x ∈ range (q ^ b), ∑ y ∈ range (r ^ c),
        (if (j, (x, y)) ∈ Z then f x y else 0)
      = ∑ t ∈ chart83B1 Z j, f t.1 t.2 := by
  rw [← Finset.sum_product']
  have hsub : chart83B1 Z j ⊆ range (q ^ b) ×ˢ range (r ^ c) := by
    intro t ht
    obtain ⟨h1, h2⟩ := chart_bounds83B1 hZb j t ht
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr h1, Finset.mem_range.mpr h2⟩
  have hcond : ∀ t : ℕ × ℕ, ((j, t) ∈ Z) ↔ t ∈ chart83B1 Z j :=
    fun t => mem_chart83B1.symm
  rw [Finset.sum_congr rfl (g := fun t : ℕ × ℕ =>
      if t ∈ chart83B1 Z j then f t.1 t.2 else 0)
    (fun t _ => by by_cases ht : t ∈ chart83B1 Z j <;>
      simp [ht, hcond t])]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]

/-- The weighted moment at a horizontal difference is the shore sum of
the difference character (total physical multiplicities). -/
theorem moment_eq_shore_sum83B1 {s q r b c : ℕ}
    {Y : Finset (Fin s × ℕ × ℕ)}
    (hYb : ∀ z ∈ Y, z.2.1 < q ^ b ∧ z.2.2 < r ^ c)
    {ξq ξr : ℂ} (p p' : ℕ × ℕ) :
    Paqbr82B2.moment2diff q r b c (mu83B1 Y) ξq ξr p.1 p'.1 p.2 p'.2
      = ∑ w ∈ Y, ξq ^ (((p.1 : ℤ) - p'.1) * w.2.1)
          * ξr ^ (((p.2 : ℤ) - p'.2) * w.2.2) := by
  unfold Paqbr82B2.moment2diff mu83B1
  have hterm : ∀ x y : ℕ,
      (((∑ j, if (j, (x, y)) ∈ Y then (1 : ℕ) else 0) : ℕ) : ℂ)
          * ξq ^ (((p.1 : ℤ) - p'.1) * x)
          * ξr ^ (((p.2 : ℤ) - p'.2) * y)
        = ∑ j, (if (j, (x, y)) ∈ Y
            then ξq ^ (((p.1 : ℤ) - p'.1) * x)
              * ξr ^ (((p.2 : ℤ) - p'.2) * y) else 0) := by
    intro x y
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : (j, (x, y)) ∈ Y <;> simp [hj]
  rw [Finset.sum_congr rfl (fun x _ =>
    Finset.sum_congr rfl (fun y _ => hterm x y))]
  rw [← Finset.sum_product']
  rw [Finset.sum_comm]
  rw [← sum_chart83B1 Y
    (fun t => ξq ^ (((p.1 : ℤ) - p'.1) * t.1)
      * ξr ^ (((p.2 : ℤ) - p'.2) * t.2))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hbox := box_indicator_sum83B1 hYb j
    (fun x y => ξq ^ (((p.1 : ℤ) - p'.1) * x)
      * ξr ^ (((p.2 : ℤ) - p'.2) * y))
  rwa [← Finset.sum_product'] at hbox

/-! ## Character algebra -/

theorem star_primitive83B1 {N : ℕ} {ξ : ℂ}
    (hξ : IsPrimitiveRoot ξ N) (hN : 0 < N) : star ξ = ξ⁻¹ := by
  have hnorm : ‖ξ‖ = 1 := by
    have h1 : ‖ξ‖ ^ N = 1 := by
      rw [← norm_pow, hξ.pow_eq_one, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ξ) hN.ne').mp h1
  rw [Complex.star_def, ← Complex.inv_eq_conj hnorm]

theorem primitive_inv83B1 {K : Type*} [Field K] {ζ : K} {N : ℕ}
    (hζ : IsPrimitiveRoot ζ N) (hN : 0 < N) :
    IsPrimitiveRoot ζ⁻¹ N := by
  have hcop : (N - 1).Coprime N := (Nat.coprime_self_sub_left hN).mpr (Nat.coprime_one_left N)
  have heq : ζ ^ (N - 1) = ζ⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, Nat.sub_add_cancel hN, hζ.pow_eq_one]
  rw [← heq]
  exact hζ.pow_of_coprime (N - 1) hcop

theorem horiz_comm83B1 {K : Type*} [Field K] (ζq ζr : K)
    (p t : ℕ × ℕ) :
    horiz83B1 ζq ζr p t = horiz83B1 ζq ζr t p := by
  unfold horiz83B1
  rw [mul_comm p.1 t.1, mul_comm p.2 t.2]

theorem horiz_mul_star83B1 {q r b c : ℕ} {ξq ξr : ℂ}
    (hξq : IsPrimitiveRoot ξq (q ^ b)) (hξr : IsPrimitiveRoot ξr (r ^ c))
    (hq : 0 < q) (hr : 0 < r) (p p' t : ℕ × ℕ) :
    horiz83B1 ξq ξr p t * star (horiz83B1 ξq ξr p' t)
      = ξq ^ (((p.1 : ℤ) - p'.1) * t.1)
        * ξr ^ (((p.2 : ℤ) - p'.2) * t.2) := by
  have e1 : ξq ^ (p.1 * t.1) * (ξq⁻¹) ^ (p'.1 * t.1)
      = ξq ^ (((p.1 : ℤ) - p'.1) * t.1) := by
    rw [inv_pow, ← zpow_natCast ξq (p.1 * t.1),
      ← zpow_natCast ξq (p'.1 * t.1), ← _root_.zpow_neg,
      ← zpow_add₀ (hξq.ne_zero (pow_pos hq b).ne')]
    congr 1
    push_cast
    ring
  have e2 : ξr ^ (p.2 * t.2) * (ξr⁻¹) ^ (p'.2 * t.2)
      = ξr ^ (((p.2 : ℤ) - p'.2) * t.2) := by
    rw [inv_pow, ← zpow_natCast ξr (p.2 * t.2),
      ← zpow_natCast ξr (p'.2 * t.2), ← _root_.zpow_neg,
      ← zpow_add₀ (hξr.ne_zero (pow_pos hr c).ne')]
    congr 1
    push_cast
    ring
  unfold horiz83B1
  rw [star_mul, star_pow, star_pow,
    star_primitive83B1 hξq (pow_pos hq b),
    star_primitive83B1 hξr (pow_pos hr c)]
  calc ξq ^ (p.1 * t.1) * ξr ^ (p.2 * t.2)
        * ((ξr⁻¹) ^ (p'.2 * t.2) * (ξq⁻¹) ^ (p'.1 * t.1))
      = (ξq ^ (p.1 * t.1) * (ξq⁻¹) ^ (p'.1 * t.1))
        * (ξr ^ (p.2 * t.2) * (ξr⁻¹) ^ (p'.2 * t.2)) := by ring
    _ = _ := by rw [e1, e2]

theorem star_horiz_mul83B1 {q r b c : ℕ} {ξq ξr : ℂ}
    (hξq : IsPrimitiveRoot ξq (q ^ b)) (hξr : IsPrimitiveRoot ξr (r ^ c))
    (hq : 0 < q) (hr : 0 < r) (t t' p : ℕ × ℕ) :
    star (horiz83B1 ξq ξr t p) * horiz83B1 ξq ξr t' p
      = ξq ^ (((t'.1 : ℤ) - t.1) * p.1)
        * ξr ^ (((t'.2 : ℤ) - t.2) * p.2) := by
  have e1 : (ξq⁻¹) ^ (t.1 * p.1) * ξq ^ (t'.1 * p.1)
      = ξq ^ (((t'.1 : ℤ) - t.1) * p.1) := by
    rw [inv_pow, ← zpow_natCast ξq (t.1 * p.1),
      ← zpow_natCast ξq (t'.1 * p.1), ← _root_.zpow_neg,
      ← zpow_add₀ (hξq.ne_zero (pow_pos hq b).ne')]
    congr 1
    push_cast
    ring
  have e2 : (ξr⁻¹) ^ (t.2 * p.2) * ξr ^ (t'.2 * p.2)
      = ξr ^ (((t'.2 : ℤ) - t.2) * p.2) := by
    rw [inv_pow, ← zpow_natCast ξr (t.2 * p.2),
      ← zpow_natCast ξr (t'.2 * p.2), ← _root_.zpow_neg,
      ← zpow_add₀ (hξr.ne_zero (pow_pos hr c).ne')]
    congr 1
    push_cast
    ring
  unfold horiz83B1
  rw [star_mul, star_pow, star_pow,
    star_primitive83B1 hξq (pow_pos hq b),
    star_primitive83B1 hξr (pow_pos hr c)]
  calc (ξr⁻¹) ^ (t.2 * p.2) * (ξq⁻¹) ^ (t.1 * p.1)
        * (ξq ^ (t'.1 * p.1) * ξr ^ (t'.2 * p.2))
      = ((ξq⁻¹) ^ (t.1 * p.1) * ξq ^ (t'.1 * p.1))
        * ((ξr⁻¹) ^ (t.2 * p.2) * ξr ^ (t'.2 * p.2)) := by ring
    _ = _ := by rw [e1, e2]

/-- Nat-exponent form of a block times an adjoint block entry factor,
over any field with `ζq ^ Q = ζr ^ R = 1`. -/
theorem horiz_mul_adj_nat83B1 {K : Type*} [Field K] {ζq ζr : K}
    {Q R : ℕ} (hζq : ζq ^ Q = 1) (hζr : ζr ^ R = 1)
    {p p' t : ℕ × ℕ} (hp' : p'.1 ≤ Q) (hp2' : p'.2 ≤ R) :
    horiz83B1 ζq ζr p t * horiz83B1 ζq⁻¹ ζr⁻¹ t p'
      = ζq ^ ((p.1 + (Q - p'.1)) * t.1)
        * ζr ^ ((p.2 + (R - p'.2)) * t.2) := by
  have e1 : ζq ^ (p.1 * t.1) * (ζq⁻¹) ^ (t.1 * p'.1)
      = ζq ^ ((p.1 + (Q - p'.1)) * t.1) := by
    have hinv : ζq ^ ((Q - p'.1) * t.1) = (ζq ^ (p'.1 * t.1))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_add, ← add_mul, Nat.sub_add_cancel hp', pow_mul, hζq,
        one_pow]
    rw [add_mul, pow_add, hinv, inv_pow, mul_comm t.1 p'.1]
  have e2 : ζr ^ (p.2 * t.2) * (ζr⁻¹) ^ (t.2 * p'.2)
      = ζr ^ ((p.2 + (R - p'.2)) * t.2) := by
    have hinv : ζr ^ ((R - p'.2) * t.2) = (ζr ^ (p'.2 * t.2))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_add, ← add_mul, Nat.sub_add_cancel hp2', pow_mul, hζr,
        one_pow]
    rw [add_mul, pow_add, hinv, inv_pow, mul_comm t.2 p'.2]
  unfold horiz83B1
  calc ζq ^ (p.1 * t.1) * ζr ^ (p.2 * t.2)
        * ((ζq⁻¹) ^ (t.1 * p'.1) * (ζr⁻¹) ^ (t.2 * p'.2))
      = (ζq ^ (p.1 * t.1) * (ζq⁻¹) ^ (t.1 * p'.1))
        * (ζr ^ (p.2 * t.2) * (ζr⁻¹) ^ (t.2 * p'.2)) := by ring
    _ = _ := by rw [e1, e2]

/-- Nat-exponent form of an adjoint block times a block entry factor. -/
theorem adj_horiz_mul_nat83B1 {K : Type*} [Field K] {ζq ζr : K}
    {Q R : ℕ} (hζq : ζq ^ Q = 1) (hζr : ζr ^ R = 1)
    {t t' p : ℕ × ℕ} (ht : t.1 ≤ Q) (ht2 : t.2 ≤ R) :
    horiz83B1 ζq⁻¹ ζr⁻¹ t p * horiz83B1 ζq ζr p t'
      = ζq ^ ((t'.1 + (Q - t.1)) * p.1)
        * ζr ^ ((t'.2 + (R - t.2)) * p.2) := by
  have e1 : (ζq⁻¹) ^ (t.1 * p.1) * ζq ^ (p.1 * t'.1)
      = ζq ^ ((t'.1 + (Q - t.1)) * p.1) := by
    have hinv : ζq ^ ((Q - t.1) * p.1) = (ζq ^ (t.1 * p.1))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_add, ← add_mul, Nat.sub_add_cancel ht, pow_mul, hζq,
        one_pow]
    rw [add_mul, pow_add, hinv, inv_pow, mul_comm p.1 t'.1]
    ring
  have e2 : (ζr⁻¹) ^ (t.2 * p.2) * ζr ^ (p.2 * t'.2)
      = ζr ^ ((t'.2 + (R - t.2)) * p.2) := by
    have hinv : ζr ^ ((R - t.2) * p.2) = (ζr ^ (t.2 * p.2))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_add, ← add_mul, Nat.sub_add_cancel ht2, pow_mul, hζr,
        one_pow]
    rw [add_mul, pow_add, hinv, inv_pow, mul_comm p.2 t'.2]
    ring
  unfold horiz83B1
  calc (ζq⁻¹) ^ (t.1 * p.1) * (ζr⁻¹) ^ (t.2 * p.2)
        * (ζq ^ (p.1 * t'.1) * ζr ^ (p.2 * t'.2))
      = ((ζq⁻¹) ^ (t.1 * p.1) * ζq ^ (p.1 * t'.1))
        * ((ζr⁻¹) ^ (t.2 * p.2) * ζr ^ (p.2 * t'.2)) := by ring
    _ = _ := by rw [e1, e2]

/-! ## Genuine spectral pair: chart orthogonality and full rank -/

section Genuine

variable {s q r b c : ℕ} (hs : s.Prime) (hq : q.Prime) (hr : r.Prime)
  (hsq : s ≠ q) (hsr : s ≠ r) (hqr : q ≠ r)
  {X Y : Finset (Fin s × ℕ × ℕ)}
  (hXb : ∀ z ∈ X, z.2.1 < q ^ b ∧ z.2.2 < r ^ c)
  (hYb : ∀ z ∈ Y, z.2.1 < q ^ b ∧ z.2.2 < r ^ c)
  (hXne : X.Nonempty) (hYne : Y.Nonempty) (hcard : X.card = Y.card)
  {ζs ξq ξr : ℂ} (hζs : IsPrimitiveRoot ζs s)
  (hξq : IsPrimitiveRoot ξq (q ^ b)) (hξr : IsPrimitiveRoot ξr (r ^ c))
  (hrow : ∀ z ∈ X, ∀ z' ∈ X, z ≠ z' →
    ∑ w ∈ Y, fourier83B1 ζs ξq ξr z w
      * star (fourier83B1 ζs ξq ξr z' w) = 0)
  (hcol : ∀ w ∈ Y, ∀ w' ∈ Y, w ≠ w' →
    ∑ z ∈ X, star (fourier83B1 ζs ξq ξr z w)
      * fourier83B1 ζs ξq ξr z w' = 0)

include hs hq hr hζs hξq hξr in
theorem fourier_mul_star_same_source83B1 (l : Fin s) (p p' : ℕ × ℕ)
    (w : Fin s × ℕ × ℕ) :
    fourier83B1 ζs ξq ξr (l, p) w
        * star (fourier83B1 ζs ξq ξr (l, p') w)
      = ξq ^ (((p.1 : ℤ) - p'.1) * w.2.1)
        * ξr ^ (((p.2 : ℤ) - p'.2) * w.2.2) := by
  show ζs ^ (l.val * w.1.val) * horiz83B1 ξq ξr p w.2
      * star (ζs ^ (l.val * w.1.val) * horiz83B1 ξq ξr p' w.2) = _
  rw [star_mul, star_pow, star_primitive83B1 hζs hs.pos]
  calc ζs ^ (l.val * w.1.val) * horiz83B1 ξq ξr p w.2
        * (star (horiz83B1 ξq ξr p' w.2)
          * (ζs⁻¹) ^ (l.val * w.1.val))
      = (ζs ^ (l.val * w.1.val) * (ζs⁻¹) ^ (l.val * w.1.val))
        * (horiz83B1 ξq ξr p w.2
          * star (horiz83B1 ξq ξr p' w.2)) := by ring
    _ = _ := by
        rw [inv_pow, mul_inv_cancel₀
          (pow_ne_zero _ (hζs.ne_zero hs.pos.ne')), one_mul,
          horiz_mul_star83B1 hξq hξr hq.pos hr.pos]

include hs hq hr hζs hξq hξr in
theorem star_fourier_mul_same_target83B1 (j : Fin s) (t t' : ℕ × ℕ)
    (z : Fin s × ℕ × ℕ) :
    star (fourier83B1 ζs ξq ξr z (j, t'))
        * fourier83B1 ζs ξq ξr z (j, t)
      = ξq ^ (((t.1 : ℤ) - t'.1) * z.2.1)
        * ξr ^ (((t.2 : ℤ) - t'.2) * z.2.2) := by
  show star (ζs ^ (z.1.val * j.val) * horiz83B1 ξq ξr z.2 t')
      * (ζs ^ (z.1.val * j.val) * horiz83B1 ξq ξr z.2 t) = _
  rw [star_mul, star_pow, star_primitive83B1 hζs hs.pos]
  calc star (horiz83B1 ξq ξr z.2 t')
        * (ζs⁻¹) ^ (z.1.val * j.val)
        * (ζs ^ (z.1.val * j.val) * horiz83B1 ξq ξr z.2 t)
      = ((ζs⁻¹) ^ (z.1.val * j.val) * ζs ^ (z.1.val * j.val))
        * (star (horiz83B1 ξq ξr z.2 t')
          * horiz83B1 ξq ξr z.2 t) := by ring
    _ = _ := by
        rw [inv_pow, inv_mul_cancel₀
          (pow_ne_zero _ (hζs.ne_zero hs.pos.ne')), one_mul]
        have h := star_horiz_mul83B1 hξq hξr hq.pos hr.pos t' t z.2
        rw [horiz_comm83B1 ξq ξr z.2 t', horiz_comm83B1 ξq ξr z.2 t]
        exact h

include hs hq hr hXb hYb hζs hξq hξr hrow in
/-- Source chart frequencies are weighted-orthogonal on the total
target mask `mu83B1 Y` (same-tag `s`-phases cancel). -/
theorem chart_moment_eq_zero83B1 (l : Fin s) {p p' : ℕ × ℕ}
    (hp : p ∈ Xl83B1 X l) (hp' : p' ∈ Xl83B1 X l) (hne : p ≠ p') :
    Paqbr82B2.moment2diff q r b c (mu83B1 Y) ξq ξr p.1 p'.1 p.2 p'.2
      = 0 := by
  rw [moment_eq_shore_sum83B1 hYb p p']
  have horth := hrow (l, p) (mem_chart83B1.mp hp)
    (l, p') (mem_chart83B1.mp hp')
    (fun h => hne (congrArg Prod.snd h))
  rw [← horth]
  exact Finset.sum_congr rfl fun w _ =>
    (fourier_mul_star_same_source83B1 hs hq hr hζs hξq hξr l p p' w).symm

include hs hq hr hXb hYb hζs hξq hξr hcol in
/-- Target chart frequencies are weighted-orthogonal on the total
source mask `mu83B1 X`. -/
theorem chart_moment_eq_zero_target83B1 (j : Fin s) {t t' : ℕ × ℕ}
    (ht : t ∈ Yj83B1 Y j) (ht' : t' ∈ Yj83B1 Y j) (hne : t ≠ t') :
    Paqbr82B2.moment2diff q r b c (mu83B1 X) ξq ξr t.1 t'.1 t.2 t'.2
      = 0 := by
  rw [moment_eq_shore_sum83B1 hXb t t']
  have horth := hcol (j, t') (mem_chart83B1.mp ht')
    (j, t) (mem_chart83B1.mp ht)
    (fun h => hne (congrArg Prod.snd h).symm)
  rw [← horth]
  exact Finset.sum_congr rfl fun z _ =>
    (star_fourier_mul_same_target83B1 hs hq hr hζs hξq hξr j t t' z).symm

include hq hr hqr hξq hξr in
/-- Batch82B2 `F` applied to a chart frequency set on a total mask. -/
theorem coef_eq_zero_of_chart83B1 {E : Finset (ℕ × ℕ)}
    {Z : Finset (Fin s × ℕ × ℕ)}
    (hZb : ∀ z ∈ Z, z.2.1 < q ^ b ∧ z.2.2 < r ^ c) (hZne : Z.Nonempty)
    (hE : ∀ p ∈ E, p.1 < q ^ b ∧ p.2 < r ^ c)
    (horth : ∀ p ∈ E, ∀ p' ∈ E, p ≠ p' →
      Paqbr82B2.moment2diff q r b c (mu83B1 Z) ξq ξr p.1 p'.1 p.2 p'.2
        = 0)
    {K : Type*} [Field K] {ζq ζr : K}
    (hζq : IsPrimitiveRoot ζq (q ^ b)) (hζr : IsPrimitiveRoot ζr (r ^ c))
    (coef : ℕ × ℕ → K)
    (hrel : ∀ x y, x < q ^ b → y < r ^ c → mu83B1 Z x y ≠ 0 →
      ∑ p ∈ E, coef p * ζq ^ (p.1 * x) * ζr ^ (p.2 * y) = 0) :
    ∀ p ∈ E, coef p = 0 :=
  Paqbr82B2.full_rank_F82B2 hq hr hqr b c (mu83B1 Z)
    (fun x y h => mu_eq_zero_of_outside83B1 hZb h)
    (mu_nonempty83B1 hZb hZne) E hE hξq hξr horth hζq hζr coef hrel

include hq hr hqr hξq hξr in
/-- Full row rank in `LinearIndependent` form for horizontal character
rows indexed by a chart, evaluated at points covering the mask support.
This is the common engine for `M_l`, `N_j`, and both adjoints, at every
residue place `K` (roots `ζq, ζr` or conjugate-place `ζq⁻¹, ζr⁻¹`). -/
theorem linearIndependent_horiz_rows83B1 {E : Finset (ℕ × ℕ)}
    {Z : Finset (Fin s × ℕ × ℕ)}
    (hZb : ∀ z ∈ Z, z.2.1 < q ^ b ∧ z.2.2 < r ^ c) (hZne : Z.Nonempty)
    (hE : ∀ p ∈ E, p.1 < q ^ b ∧ p.2 < r ^ c)
    (horth : ∀ p ∈ E, ∀ p' ∈ E, p ≠ p' →
      Paqbr82B2.moment2diff q r b c (mu83B1 Z) ξq ξr p.1 p'.1 p.2 p'.2
        = 0)
    {K : Type*} [Field K] {ζq ζr : K}
    (hζq : IsPrimitiveRoot ζq (q ^ b)) (hζr : IsPrimitiveRoot ζr (r ^ c))
    {ι : Type*} (pt : ι → ℕ × ℕ)
    (hpt : ∀ x y, mu83B1 Z x y ≠ 0 → ∃ i, pt i = (x, y)) :
    LinearIndependent K (fun p : E => fun i => horiz83B1 ζq ζr p.1 (pt i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg p0
  have hrel : ∀ x y, x < q ^ b → y < r ^ c → mu83B1 Z x y ≠ 0 →
      ∑ p ∈ E, (if h : p ∈ E then g ⟨p, h⟩ else 0)
        * ζq ^ (p.1 * x) * ζr ^ (p.2 * y) = 0 := by
    intro x y _ _ hmu
    obtain ⟨i, hi⟩ := hpt x y hmu
    have hg' := congrFun hg i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at hg'
    have hsum : ∑ p ∈ E, (if h : p ∈ E then g ⟨p, h⟩ else 0)
          * ζq ^ (p.1 * x) * ζr ^ (p.2 * y)
        = ∑ x' : E, g x' * horiz83B1 ζq ζr x'.1 (pt i) := by
      rw [← Finset.sum_attach E
        (fun p => (if h : p ∈ E then g ⟨p, h⟩ else 0)
          * ζq ^ (p.1 * x) * ζr ^ (p.2 * y))]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [dif_pos p.2]
      unfold horiz83B1
      rw [hi]
      ring
    rw [hsum, hg']
  have h := coef_eq_zero_of_chart83B1 hq hr hqr hξq hξr hZb hZne hE horth
    hζq hζr (fun p => if h : p ∈ E then g ⟨p, h⟩ else 0) hrel p0.1 p0.2
  rwa [dif_pos p0.2] at h

theorem card_Xl83B1 (l : Fin s) :
    Fintype.card (Xl83B1 X l) = m83B1 X l :=
  Fintype.card_coe _

theorem card_Yj83B1 (j : Fin s) :
    Fintype.card (Yj83B1 Y j) = bj83B1 Y j :=
  Fintype.card_coe _

theorem card_sigma_Yj83B1 :
    Fintype.card (Σ j, Yj83B1 Y j) = Y.card := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe]
  exact sum_bj83B1 Y

theorem card_sigma_Xl83B1 :
    Fintype.card (Σ l, Xl83B1 X l) = X.card := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe]
  exact sum_m83B1 X

include hs hq hr hqr hXb hYb hYne hζs hξq hξr hrow in
/-- **Full row rank of `M_l`** (`m_l` rows) at every residue place. -/
theorem linearIndependent_rows_Ml83B1 (l : Fin s)
    {K : Type*} [Field K] {ζq ζr : K}
    (hζq : IsPrimitiveRoot ζq (q ^ b)) (hζr : IsPrimitiveRoot ζr (r ^ c)) :
    LinearIndependent K (fun p => Ml83B1 ζq ζr X Y l p) := by
  have h := linearIndependent_horiz_rows83B1 hq hr hqr hξq hξr hYb hYne
    (chart_bounds83B1 hXb l)
    (fun p hp p' hp' hne =>
      chart_moment_eq_zero83B1 hs hq hr hXb hYb hζs hξq hξr hrow l hp hp' hne)
    hζq hζr (fun jt : Σ j, Yj83B1 Y j => jt.2.1)
    (fun x y hmu => by
      obtain ⟨j, hj⟩ := mu_pos_iff83B1.mp hmu
      exact ⟨⟨j, ⟨(x, y), mem_chart83B1.mpr hj⟩⟩, rfl⟩)
  exact h

include hs hq hr hqr hXb hYb hXne hζs hξq hξr hcol in
/-- **Full column rank of `N_j`** (`b_j` columns) at every residue place. -/
theorem linearIndependent_cols_Nj83B1 (j : Fin s)
    {K : Type*} [Field K] {ζq ζr : K}
    (hζq : IsPrimitiveRoot ζq (q ^ b)) (hζr : IsPrimitiveRoot ζr (r ^ c)) :
    LinearIndependent K (fun t => fun lp => Nj83B1 ζq ζr X Y j lp t) := by
  have h := linearIndependent_horiz_rows83B1 hq hr hqr hξq hξr hXb hXne
    (chart_bounds83B1 hYb j)
    (fun t ht t' ht' hne =>
      chart_moment_eq_zero_target83B1 hs hq hr hXb hYb hζs hξq hξr hcol
        j ht ht' hne)
    hζq hζr (fun lp : Σ l, Xl83B1 X l => lp.2.1)
    (fun x y hmu => by
      obtain ⟨l, hl⟩ := mu_pos_iff83B1.mp hmu
      exact ⟨⟨l, ⟨(x, y), mem_chart83B1.mpr hl⟩⟩, rfl⟩)
  have hfun : (fun t : Yj83B1 Y j => fun lp => Nj83B1 ζq ζr X Y j lp t)
      = (fun t : Yj83B1 Y j => fun lp : Σ l, Xl83B1 X l =>
          horiz83B1 ζq ζr t.1 lp.2.1) := by
    funext t lp
    show horiz83B1 ζq ζr lp.2.1 t.1 = horiz83B1 ζq ζr t.1 lp.2.1
    exact horiz_comm83B1 ζq ζr lp.2.1 t.1
  rw [hfun]
  exact h

include hs hq hr hqr hXb hYb hXne hζs hξq hξr hcol in
/-- **Full row rank of the adjoint `N_j*`** via conjugate places. -/
theorem linearIndependent_rows_adjNj83B1 (j : Fin s)
    {K : Type*} [Field K] {ζq ζr : K}
    (hζq : IsPrimitiveRoot ζq (q ^ b)) (hζr : IsPrimitiveRoot ζr (r ^ c)) :
    LinearIndependent K (fun t => adjNj83B1 ζq ζr X Y j t) := by
  have h := linearIndependent_horiz_rows83B1 hq hr hqr hξq hξr hXb hXne
    (chart_bounds83B1 hYb j)
    (fun t ht t' ht' hne =>
      chart_moment_eq_zero_target83B1 hs hq hr hXb hYb hζs hξq hξr hcol
        j ht ht' hne)
    (primitive_inv83B1 hζq (pow_pos hq.pos b))
    (primitive_inv83B1 hζr (pow_pos hr.pos c))
    (fun lp : Σ l, Xl83B1 X l => lp.2.1)
    (fun x y hmu => by
      obtain ⟨l, hl⟩ := mu_pos_iff83B1.mp hmu
      exact ⟨⟨l, ⟨(x, y), mem_chart83B1.mpr hl⟩⟩, rfl⟩)
  exact h

include hs hq hr hqr hXb hYb hYne hζs hξq hξr hrow in
/-- **Full column rank of the adjoint `M_l*`** via conjugate places. -/
theorem linearIndependent_cols_adjMl83B1 (l : Fin s)
    {K : Type*} [Field K] {ζq ζr : K}
    (hζq : IsPrimitiveRoot ζq (q ^ b)) (hζr : IsPrimitiveRoot ζr (r ^ c)) :
    LinearIndependent K (fun p => fun jt => adjMl83B1 ζq ζr X Y l jt p) := by
  have h := linearIndependent_horiz_rows83B1 hq hr hqr hξq hξr hYb hYne
    (chart_bounds83B1 hXb l)
    (fun p hp p' hp' hne =>
      chart_moment_eq_zero83B1 hs hq hr hXb hYb hζs hξq hξr hrow l hp hp' hne)
    (primitive_inv83B1 hζq (pow_pos hq.pos b))
    (primitive_inv83B1 hζr (pow_pos hr.pos c))
    (fun jt : Σ j, Yj83B1 Y j => jt.2.1)
    (fun x y hmu => by
      obtain ⟨j, hj⟩ := mu_pos_iff83B1.mp hmu
      exact ⟨⟨j, ⟨(x, y), mem_chart83B1.mpr hj⟩⟩, rfl⟩)
  have hfun : (fun p : Xl83B1 X l =>
        fun jt => adjMl83B1 ζq ζr X Y l jt p)
      = (fun p : Xl83B1 X l => fun jt : Σ j, Yj83B1 Y j =>
          horiz83B1 ζq⁻¹ ζr⁻¹ p.1 jt.2.1) := by
    funext p jt
    show horiz83B1 ζq⁻¹ ζr⁻¹ jt.2.1 p.1
      = horiz83B1 ζq⁻¹ ζr⁻¹ p.1 jt.2.1
    exact horiz_comm83B1 ζq⁻¹ ζr⁻¹ jt.2.1 p.1
  rw [hfun]
  exact h

/-- Difference character in nat-exponent form. -/
theorem zpow_diff_eq_pow_add83B1 {ξ : ℂ} {Q : ℕ}
    (hξ : IsPrimitiveRoot ξ Q) (hξne : ξ ≠ 0)
    {a a' t : ℕ} (ha' : a' ≤ Q) :
    ξ ^ (((a : ℤ) - a') * t) = ξ ^ ((a + (Q - a')) * t) := by
  rw [← zpow_natCast]
  have hexp : (((a + (Q - a')) * t : ℕ) : ℤ)
      = ((a : ℤ) - a') * t + (Q * t : ℕ) := by
    push_cast [Nat.cast_sub ha']
    ring
  rw [hexp, zpow_add₀ hξne, zpow_natCast, pow_mul, hξ.pow_eq_one,
    one_pow, mul_one]

/-- Shore sum grouped by literal tag, as chart sums. -/
theorem sum_shore_grouped83B1 {s : ℕ} (Z : Finset (Fin s × ℕ × ℕ))
    (F : Fin s × ℕ × ℕ → ℂ) :
    ∑ z ∈ Z, F z = ∑ j, ∑ t ∈ chart83B1 Z j, F (j, t) := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun z _ => Finset.mem_univ z.1) F]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold chart83B1
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl fun z hz => ?_
    obtain ⟨-, hzj⟩ := Finset.mem_filter.mp hz
    congr 1
    exact Prod.ext hzj rfl
  · intro z hz z' hz' hzz'
    obtain ⟨-, hzj⟩ := Finset.mem_filter.mp hz
    obtain ⟨-, hz'j⟩ := Finset.mem_filter.mp hz'
    exact Prod.ext (by rw [hzj, hz'j]) hzz'

theorem Mlj_mul_adjMlj_apply83B1 {K : Type*} [Field K] (ζq ζr : K)
    (l l' j : Fin s) (p : Xl83B1 X l) (p' : Xl83B1 X l') :
    (Mlj83B1 ζq ζr X Y l j * adjMlj83B1 ζq ζr X Y l' j) p p'
      = ∑ t : Yj83B1 Y j, horiz83B1 ζq ζr p.1 t.1
          * horiz83B1 ζq⁻¹ ζr⁻¹ t.1 p'.1 :=
  Matrix.mul_apply

theorem adjMlj_mul_Mlj_apply83B1 {K : Type*} [Field K] (ζq ζr : K)
    (l j k : Fin s) (t : Yj83B1 Y j) (t' : Yj83B1 Y k) :
    (adjMlj83B1 ζq ζr X Y l j * Mlj83B1 ζq ζr X Y l k) t t'
      = ∑ p : Xl83B1 X l, horiz83B1 ζq⁻¹ ζr⁻¹ t.1 p.1
          * horiz83B1 ζq ζr p.1 t'.1 :=
  Matrix.mul_apply

theorem not_dvd_tag_diff83B1 {l l' : Fin s} (hne : l ≠ l') :
    ¬ s ∣ l.val + (s - l'.val) := by
  intro hdvd
  obtain ⟨k, hk⟩ := hdvd
  have hl := l.isLt
  have hl' := l'.isLt
  have hval : l.val ≠ l'.val := fun h => hne (Fin.ext h)
  have hk1 : 1 ≤ k := by
    rcases k with _ | k
    · simp at hk
      omega
    · omega
  have hk2 : k ≤ 1 := by
    by_contra hcon
    push_neg at hcon
    have h2 : 2 * s ≤ s * k := by
      have := Nat.mul_le_mul_left s hcon
      omega
    omega
  have : k = 1 := by omega
  subst this
  simp at hk
  omega

include hs hq hr hsq hsr hqr hXb hYb hζs hξq hξr hrow in
/-- **Cross-row Gram independence over `ℂ`**: for `l ≠ l'`,
`M_lj * M_l'j*` is independent of the target tag `j`, from the actual
relative primitive-`s` coefficient equality applied to row
orthogonality.  Empty charts give the zero block and equality holds
for all literal labels. -/
theorem cross_row_gram_indep_complex83B1 {l l' : Fin s} (hne : l ≠ l')
    (j j' : Fin s) (p : Xl83B1 X l) (p' : Xl83B1 X l') :
    (Mlj83B1 ξq ξr X Y l j * adjMlj83B1 ξq ξr X Y l' j) p p'
      = (Mlj83B1 ξq ξr X Y l j' * adjMlj83B1 ξq ξr X Y l' j') p p' := by
  set A : Fin s → ℂ := fun j0 => ∑ t ∈ Yj83B1 Y j0,
    ξq ^ ((p.1.1 + (q ^ b - p'.1.1)) * t.1)
      * ξr ^ ((p.1.2 + (r ^ c - p'.1.2)) * t.2) with hAdef
  have hp'1 : p'.1.1 ≤ q ^ b :=
    (chart_bounds83B1 hXb l' p'.1 p'.2).1.le
  have hp'2 : p'.1.2 ≤ r ^ c :=
    (chart_bounds83B1 hXb l' p'.1 p'.2).2.le
  have hentry : ∀ j0 : Fin s,
      (Mlj83B1 ξq ξr X Y l j0 * adjMlj83B1 ξq ξr X Y l' j0) p p'
        = A j0 := by
    intro j0
    show (Mlj83B1 ξq ξr X Y l j0 * adjMlj83B1 ξq ξr X Y l' j0) p p'
      = ∑ t ∈ Yj83B1 Y j0,
          ξq ^ ((p.1.1 + (q ^ b - p'.1.1)) * t.1)
            * ξr ^ ((p.1.2 + (r ^ c - p'.1.2)) * t.2)
    rw [Mlj_mul_adjMlj_apply83B1,
      ← Finset.sum_attach (Yj83B1 Y j0)
        (fun t => ξq ^ ((p.1.1 + (q ^ b - p'.1.1)) * t.1)
          * ξr ^ ((p.1.2 + (r ^ c - p'.1.2)) * t.2))]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact horiz_mul_adj_nat83B1 hξq.pow_eq_one hξr.pow_eq_one hp'1 hp'2
  rw [hentry j, hentry j']
  apply relative_coeff_eq83B1 hs hq hr hsq hsr hqr hζs hξq hξr
    (not_dvd_tag_diff83B1 hne) A
    (fun j0 => ⟨Yj83B1 Y j0,
      fun t => (p.1.1 + (q ^ b - p'.1.1)) * t.1,
      fun t => (p.1.2 + (r ^ c - p'.1.2)) * t.2, rfl⟩)
  -- Row orthogonality, grouped by target tag.
  have horth := hrow (l, p.1) (mem_chart83B1.mp p.2)
    (l', p'.1) (mem_chart83B1.mp p'.2)
    (fun h => hne (congrArg Prod.fst h))
  rw [sum_shore_grouped83B1] at horth
  rw [← horth]
  refine Finset.sum_congr rfl fun j0 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht1 : t.1 < q ^ b := (chart_bounds83B1 hYb j0 t ht).1
  have ht2 : t.2 < r ^ c := (chart_bounds83B1 hYb j0 t ht).2
  show ζs ^ ((l.val + (s - l'.val)) * j0.val)
      * (ξq ^ ((p.1.1 + (q ^ b - p'.1.1)) * t.1)
        * ξr ^ ((p.1.2 + (r ^ c - p'.1.2)) * t.2))
    = fourier83B1 ζs ξq ξr (l, p.1) (j0, t)
      * star (fourier83B1 ζs ξq ξr (l', p'.1) (j0, t))
  have hζfac : ζs ^ (l.val * j0.val) * (ζs⁻¹) ^ (l'.val * j0.val)
      = ζs ^ ((l.val + (s - l'.val)) * j0.val) := by
    have hinv : ζs ^ ((s - l'.val) * j0.val)
        = (ζs ^ (l'.val * j0.val))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_add, ← add_mul, Nat.sub_add_cancel l'.isLt.le,
        pow_mul, hζs.pow_eq_one, one_pow]
    rw [add_mul, pow_add, hinv, inv_pow]
  have hhoriz : horiz83B1 ξq ξr p.1 t
        * star (horiz83B1 ξq ξr p'.1 t)
      = ξq ^ ((p.1.1 + (q ^ b - p'.1.1)) * t.1)
        * ξr ^ ((p.1.2 + (r ^ c - p'.1.2)) * t.2) := by
    rw [horiz_mul_star83B1 hξq hξr hq.pos hr.pos,
      zpow_diff_eq_pow_add83B1 hξq (hξq.ne_zero (pow_pos hq.pos b).ne')
        hp'1,
      zpow_diff_eq_pow_add83B1 hξr (hξr.ne_zero (pow_pos hr.pos c).ne')
        hp'2]
  show _ = ζs ^ (l.val * j0.val) * horiz83B1 ξq ξr p.1 t
    * star (ζs ^ (l'.val * j0.val) * horiz83B1 ξq ξr p'.1 t)
  rw [star_mul, star_pow, star_primitive83B1 hζs hs.pos]
  calc ζs ^ ((l.val + (s - l'.val)) * j0.val)
        * (ξq ^ ((p.1.1 + (q ^ b - p'.1.1)) * t.1)
          * ξr ^ ((p.1.2 + (r ^ c - p'.1.2)) * t.2))
      = (ζs ^ (l.val * j0.val) * (ζs⁻¹) ^ (l'.val * j0.val))
        * (horiz83B1 ξq ξr p.1 t
          * star (horiz83B1 ξq ξr p'.1 t)) := by
        rw [hζfac, hhoriz]
    _ = ζs ^ (l.val * j0.val) * horiz83B1 ξq ξr p.1 t
        * (star (horiz83B1 ξq ξr p'.1 t)
          * (ζs⁻¹) ^ (l'.val * j0.val)) := by ring

include hs hq hr hsq hsr hqr hXb hYb hζs hξq hξr hcol in
/-- **Cross-column Gram independence over `ℂ`**: for `j ≠ k`,
`M_lj* * M_lk` is independent of the source tag `l`. -/
theorem cross_col_gram_indep_complex83B1 {j k : Fin s} (hne : j ≠ k)
    (l l' : Fin s) (t : Yj83B1 Y j) (t' : Yj83B1 Y k) :
    (adjMlj83B1 ξq ξr X Y l j * Mlj83B1 ξq ξr X Y l k) t t'
      = (adjMlj83B1 ξq ξr X Y l' j * Mlj83B1 ξq ξr X Y l' k) t t' := by
  set B : Fin s → ℂ := fun l0 => ∑ p ∈ Xl83B1 X l0,
    ξq ^ ((t'.1.1 + (q ^ b - t.1.1)) * p.1)
      * ξr ^ ((t'.1.2 + (r ^ c - t.1.2)) * p.2) with hBdef
  have ht1 : t.1.1 ≤ q ^ b :=
    (chart_bounds83B1 hYb j t.1 t.2).1.le
  have ht2 : t.1.2 ≤ r ^ c :=
    (chart_bounds83B1 hYb j t.1 t.2).2.le
  have hentry : ∀ l0 : Fin s,
      (adjMlj83B1 ξq ξr X Y l0 j * Mlj83B1 ξq ξr X Y l0 k) t t'
        = B l0 := by
    intro l0
    show (adjMlj83B1 ξq ξr X Y l0 j * Mlj83B1 ξq ξr X Y l0 k) t t'
      = ∑ p ∈ Xl83B1 X l0,
          ξq ^ ((t'.1.1 + (q ^ b - t.1.1)) * p.1)
            * ξr ^ ((t'.1.2 + (r ^ c - t.1.2)) * p.2)
    rw [adjMlj_mul_Mlj_apply83B1,
      ← Finset.sum_attach (Xl83B1 X l0)
        (fun p => ξq ^ ((t'.1.1 + (q ^ b - t.1.1)) * p.1)
          * ξr ^ ((t'.1.2 + (r ^ c - t.1.2)) * p.2))]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact adj_horiz_mul_nat83B1 hξq.pow_eq_one hξr.pow_eq_one ht1 ht2
  rw [hentry l, hentry l']
  apply relative_coeff_eq83B1 hs hq hr hsq hsr hqr hζs hξq hξr
    (not_dvd_tag_diff83B1 (Ne.symm hne)) B
    (fun l0 => ⟨Xl83B1 X l0,
      fun p => (t'.1.1 + (q ^ b - t.1.1)) * p.1,
      fun p => (t'.1.2 + (r ^ c - t.1.2)) * p.2, rfl⟩)
  have horth := hcol (j, t.1) (mem_chart83B1.mp t.2)
    (k, t'.1) (mem_chart83B1.mp t'.2)
    (fun h => hne (congrArg Prod.fst h))
  rw [sum_shore_grouped83B1] at horth
  rw [← horth]
  refine Finset.sum_congr rfl fun l0 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  show ζs ^ ((k.val + (s - j.val)) * l0.val)
      * (ξq ^ ((t'.1.1 + (q ^ b - t.1.1)) * p.1)
        * ξr ^ ((t'.1.2 + (r ^ c - t.1.2)) * p.2))
    = star (fourier83B1 ζs ξq ξr (l0, p) (j, t.1))
      * fourier83B1 ζs ξq ξr (l0, p) (k, t'.1)
  have hζfac : (ζs⁻¹) ^ (l0.val * j.val) * ζs ^ (l0.val * k.val)
      = ζs ^ ((k.val + (s - j.val)) * l0.val) := by
    have hinv : ζs ^ ((s - j.val) * l0.val)
        = (ζs ^ (j.val * l0.val))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_add, ← add_mul, Nat.sub_add_cancel j.isLt.le,
        pow_mul, hζs.pow_eq_one, one_pow]
    rw [add_mul, pow_add, hinv, inv_pow, mul_comm l0.val j.val,
      mul_comm l0.val k.val]
    ring
  have hhoriz : star (horiz83B1 ξq ξr p t.1)
        * horiz83B1 ξq ξr p t'.1
      = ξq ^ ((t'.1.1 + (q ^ b - t.1.1)) * p.1)
        * ξr ^ ((t'.1.2 + (r ^ c - t.1.2)) * p.2) := by
    rw [horiz_comm83B1 ξq ξr p t.1, horiz_comm83B1 ξq ξr p t'.1,
      star_horiz_mul83B1 hξq hξr hq.pos hr.pos,
      zpow_diff_eq_pow_add83B1 hξq (hξq.ne_zero (pow_pos hq.pos b).ne')
        ht1,
      zpow_diff_eq_pow_add83B1 hξr (hξr.ne_zero (pow_pos hr.pos c).ne')
        ht2]
  show _ = star (ζs ^ (l0.val * j.val) * horiz83B1 ξq ξr p t.1)
    * (ζs ^ (l0.val * k.val) * horiz83B1 ξq ξr p t'.1)
  rw [star_mul, star_pow, star_primitive83B1 hζs hs.pos]
  calc ζs ^ ((k.val + (s - j.val)) * l0.val)
        * (ξq ^ ((t'.1.1 + (q ^ b - t.1.1)) * p.1)
          * ξr ^ ((t'.1.2 + (r ^ c - t.1.2)) * p.2))
      = ((ζs⁻¹) ^ (l0.val * j.val) * ζs ^ (l0.val * k.val))
        * (star (horiz83B1 ξq ξr p t.1)
          * horiz83B1 ξq ξr p t'.1) := by
        rw [hζfac, hhoriz]
    _ = star (horiz83B1 ξq ξr p t.1)
        * (ζs⁻¹) ^ (l0.val * j.val)
        * (ζs ^ (l0.val * k.val) * horiz83B1 ξq ξr p t'.1) := by ring

/-! ## Residue-place Gram independence and same-tag Gram sums -/

theorem sum_sum_type_coeff83B1 {E E' : Finset (ℕ × ℕ)}
    (a b' : ℕ × ℕ → ℕ) {L : Type*} [Field L] (α β : L) :
    ∑ u : E ⊕ E',
        ((Sum.elim (fun _ => (1 : ℤ)) (fun _ => -1) u : ℤ) : L)
          * α ^ (Sum.elim (fun t => a t.1) (fun t => a t.1) u)
          * β ^ (Sum.elim (fun t => b' t.1) (fun t => b' t.1) u)
      = (∑ t ∈ E, α ^ (a t) * β ^ (b' t))
        - (∑ t ∈ E', α ^ (a t) * β ^ (b' t)) := by
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Int.cast_one, Int.cast_neg,
    one_mul, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [Finset.sum_coe_sort E (fun t => α ^ (a t) * β ^ (b' t)),
    Finset.sum_coe_sort E' (fun t => α ^ (a t) * β ^ (b' t))]

include hq hr hqr hξq hξr in
/-- Difference of two chart character sums transfers to any residue
place. -/
theorem transfer_sum_sub83B1 {E E' : Finset (ℕ × ℕ)}
    (a b' : ℕ × ℕ → ℕ)
    (h : (∑ t ∈ E, ξq ^ (a t) * ξr ^ (b' t))
      - (∑ t ∈ E', ξq ^ (a t) * ξr ^ (b' t)) = 0)
    {K : Type*} [Field K] {ζq ζr : K}
    (hζq : IsPrimitiveRoot ζq (q ^ b)) (hζr : IsPrimitiveRoot ζr (r ^ c)) :
    (∑ t ∈ E, ζq ^ (a t) * ζr ^ (b' t))
      - (∑ t ∈ E', ζq ^ (a t) * ζr ^ (b' t)) = 0 := by
  have htr := transfer_sum83B1 hq hr hqr hξq hξr hζq hζr
    (Finset.univ : Finset (E ⊕ E'))
    (fun u => Sum.elim (fun t => a t.1) (fun t => a t.1) u)
    (fun u => Sum.elim (fun t => b' t.1) (fun t => b' t.1) u)
    (fun u => Sum.elim (fun _ => (1 : ℤ)) (fun _ => -1) u)
    ((sum_sum_type_coeff83B1 a b' ξq ξr).trans h)
  exact (sum_sum_type_coeff83B1 a b' ζq ζr).symm.trans htr

include hXb in
theorem Mlj_mul_adjMlj_nat83B1 {K : Type*} [Field K] {ζq ζr : K}
    (hζq : ζq ^ (q ^ b) = 1) (hζr : ζr ^ (r ^ c) = 1)
    (l l' j : Fin s) (p : Xl83B1 X l) (p' : Xl83B1 X l') :
    (Mlj83B1 ζq ζr X Y l j * adjMlj83B1 ζq ζr X Y l' j) p p'
      = ∑ t ∈ Yj83B1 Y j,
          ζq ^ ((p.1.1 + (q ^ b - p'.1.1)) * t.1)
            * ζr ^ ((p.1.2 + (r ^ c - p'.1.2)) * t.2) := by
  rw [Mlj_mul_adjMlj_apply83B1,
    ← Finset.sum_attach (Yj83B1 Y j)
      (fun t => ζq ^ ((p.1.1 + (q ^ b - p'.1.1)) * t.1)
        * ζr ^ ((p.1.2 + (r ^ c - p'.1.2)) * t.2))]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact horiz_mul_adj_nat83B1 hζq hζr
    (chart_bounds83B1 hXb l' p'.1 p'.2).1.le
    (chart_bounds83B1 hXb l' p'.1 p'.2).2.le

include hYb in
theorem adjMlj_mul_Mlj_nat83B1 {K : Type*} [Field K] {ζq ζr : K}
    (hζq : ζq ^ (q ^ b) = 1) (hζr : ζr ^ (r ^ c) = 1)
    (l j k : Fin s) (t : Yj83B1 Y j) (t' : Yj83B1 Y k) :
    (adjMlj83B1 ζq ζr X Y l j * Mlj83B1 ζq ζr X Y l k) t t'
      = ∑ p ∈ Xl83B1 X l,
          ζq ^ ((t'.1.1 + (q ^ b - t.1.1)) * p.1)
            * ζr ^ ((t'.1.2 + (r ^ c - t.1.2)) * p.2) := by
  rw [adjMlj_mul_Mlj_apply83B1,
    ← Finset.sum_attach (Xl83B1 X l)
      (fun p => ζq ^ ((t'.1.1 + (q ^ b - t.1.1)) * p.1)
        * ζr ^ ((t'.1.2 + (r ^ c - t.1.2)) * p.2))]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact adj_horiz_mul_nat83B1 hζq hζr
    (chart_bounds83B1 hYb j t.1 t.2).1.le
    (chart_bounds83B1 hYb j t.1 t.2).2.le

include hs hq hr hsq hsr hqr hXb hYb hζs hξq hξr hrow in
/-- **Cross-row Gram independence at every residue place**: for
`l ≠ l'`, `M_lj * M_l'j*` (adjoint = conjugate-place reduction) is
independent of `j`. -/
theorem cross_row_gram_indep83B1 {l l' : Fin s} (hne : l ≠ l')
    (j j' : Fin s) (p : Xl83B1 X l) (p' : Xl83B1 X l')
    {K : Type*} [Field K] {ζq ζr : K}
    (hζq : IsPrimitiveRoot ζq (q ^ b)) (hζr : IsPrimitiveRoot ζr (r ^ c)) :
    (Mlj83B1 ζq ζr X Y l j * adjMlj83B1 ζq ζr X Y l' j) p p'
      = (Mlj83B1 ζq ζr X Y l j' * adjMlj83B1 ζq ζr X Y l' j') p p' := by
  rw [Mlj_mul_adjMlj_nat83B1 hXb hζq.pow_eq_one hζr.pow_eq_one,
    Mlj_mul_adjMlj_nat83B1 hXb hζq.pow_eq_one hζr.pow_eq_one]
  apply sub_eq_zero.mp
  apply transfer_sum_sub83B1 hq hr hqr hξq hξr
    (fun t => (p.1.1 + (q ^ b - p'.1.1)) * t.1)
    (fun t => (p.1.2 + (r ^ c - p'.1.2)) * t.2) _ hζq hζr
  rw [← Mlj_mul_adjMlj_nat83B1 hXb hξq.pow_eq_one hξr.pow_eq_one l l' j p p',
    ← Mlj_mul_adjMlj_nat83B1 hXb hξq.pow_eq_one hξr.pow_eq_one l l' j' p p',
    cross_row_gram_indep_complex83B1 hs hq hr hsq hsr hqr hXb hYb
      hζs hξq hξr hrow hne j j' p p', sub_self]

include hs hq hr hsq hsr hqr hXb hYb hζs hξq hξr hcol in
/-- **Cross-column Gram independence at every residue place**: for
`j ≠ k`, `M_lj* * M_lk` is independent of `l`. -/
theorem cross_col_gram_indep83B1 {j k : Fin s} (hne : j ≠ k)
    (l l' : Fin s) (t : Yj83B1 Y j) (t' : Yj83B1 Y k)
    {K : Type*} [Field K] {ζq ζr : K}
    (hζq : IsPrimitiveRoot ζq (q ^ b)) (hζr : IsPrimitiveRoot ζr (r ^ c)) :
    (adjMlj83B1 ζq ζr X Y l j * Mlj83B1 ζq ζr X Y l k) t t'
      = (adjMlj83B1 ζq ζr X Y l' j * Mlj83B1 ζq ζr X Y l' k) t t' := by
  rw [adjMlj_mul_Mlj_nat83B1 hYb hζq.pow_eq_one hζr.pow_eq_one,
    adjMlj_mul_Mlj_nat83B1 hYb hζq.pow_eq_one hζr.pow_eq_one]
  apply sub_eq_zero.mp
  apply transfer_sum_sub83B1 hq hr hqr hξq hξr
    (fun p => (t'.1.1 + (q ^ b - t.1.1)) * p.1)
    (fun p => (t'.1.2 + (r ^ c - t.1.2)) * p.2) _ hζq hζr
  rw [← adjMlj_mul_Mlj_nat83B1 hYb hξq.pow_eq_one hξr.pow_eq_one l j k t t',
    ← adjMlj_mul_Mlj_nat83B1 hYb hξq.pow_eq_one hξr.pow_eq_one l' j k t t',
    cross_col_gram_indep_complex83B1 hs hq hr hsq hsr hqr hXb hYb
      hζs hξq hξr hcol hne l l' t t', sub_self]

theorem sum_sigma_chart83B1 {s : ℕ} {Z : Finset (Fin s × ℕ × ℕ)}
    (a b' : ℕ × ℕ → ℕ) {L : Type*} [Field L] (α β : L) :
    ∑ u : Σ j, chart83B1 Z j, ((1 : ℤ) : L) * α ^ (a u.2.1) * β ^ (b' u.2.1)
      = ∑ j, ∑ t ∈ chart83B1 Z j, α ^ (a t) * β ^ (b' t) := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_attach (chart83B1 Z j)
    (fun t => α ^ (a t) * β ^ (b' t))]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp

include hq hr hqr hξq hξr in
/-- A chart-sum over all tags vanishing over `ℂ` vanishes at every
residue place. -/
theorem transfer_sigma_chart83B1 {Z : Finset (Fin s × ℕ × ℕ)}
    (a b' : ℕ × ℕ → ℕ)
    (h : ∑ j, ∑ t ∈ chart83B1 Z j, ξq ^ (a t) * ξr ^ (b' t) = 0)
    {K : Type*} [Field K] {ζq ζr : K}
    (hζq : IsPrimitiveRoot ζq (q ^ b)) (hζr : IsPrimitiveRoot ζr (r ^ c)) :
    ∑ j, ∑ t ∈ chart83B1 Z j, ζq ^ (a t) * ζr ^ (b' t) = 0 := by
  have htr := transfer_sum83B1 hq hr hqr hξq hξr hζq hζr
    (Finset.univ : Finset (Σ j, chart83B1 Z j))
    (fun u => a u.2.1) (fun u => b' u.2.1) (fun _ => (1 : ℤ))
    ((sum_sigma_chart83B1 a b' ξq ξr).trans h)
  exact (sum_sigma_chart83B1 a b' ζq ζr).symm.trans htr

include hs hq hr hqr hXb hYb hζs hξq hξr hrow in
/-- **Same-tag row Gram sum** at every residue place:
`∑ j, M_lj * M_lj* = n • 1` with `n = Y.card` (diagonal by counting,
off-diagonal by cyclotomic transfer of complex orthogonality). -/
theorem sum_Mlj_mul_adjMlj83B1 (l : Fin s)
    {K : Type*} [Field K] {ζq ζr : K}
    (hζq : IsPrimitiveRoot ζq (q ^ b)) (hζr : IsPrimitiveRoot ζr (r ^ c)) :
    ∑ j, Mlj83B1 ζq ζr X Y l j * adjMlj83B1 ζq ζr X Y l j
      = (Y.card : K) • (1 : Matrix (Xl83B1 X l) (Xl83B1 X l) K) := by
  ext p p'
  rw [Matrix.sum_apply]
  by_cases hpp : p = p'
  · subst hpp
    have hterm : ∀ j : Fin s,
        (Mlj83B1 ζq ζr X Y l j * adjMlj83B1 ζq ζr X Y l j) p p
          = (bj83B1 Y j : K) := by
      intro j
      rw [Mlj_mul_adjMlj_nat83B1 hXb hζq.pow_eq_one hζr.pow_eq_one]
      have hp1 : p.1.1 + (q ^ b - p.1.1) = q ^ b :=
        Nat.add_sub_cancel' (chart_bounds83B1 hXb l p.1 p.2).1.le
      have hp2 : p.1.2 + (r ^ c - p.1.2) = r ^ c :=
        Nat.add_sub_cancel' (chart_bounds83B1 hXb l p.1 p.2).2.le
      rw [Finset.sum_congr rfl (g := fun _ : ℕ × ℕ => (1 : K))
        (fun t _ => by rw [hp1, hp2, pow_mul, pow_mul,
          hζq.pow_eq_one, hζr.pow_eq_one, one_pow, one_pow, mul_one])]
      simp [bj83B1]
    rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Nat.cast_sum,
      sum_bj83B1]
    simp
  · have hne : p.1 ≠ p'.1 := fun h => hpp (Subtype.ext h)
    have hcomplex : ∑ j, ∑ t ∈ chart83B1 Y j,
        ξq ^ ((p.1.1 + (q ^ b - p'.1.1)) * t.1)
          * ξr ^ ((p.1.2 + (r ^ c - p'.1.2)) * t.2) = 0 := by
      have h1 : ∀ j : Fin s, ∀ t ∈ chart83B1 Y j,
          ξq ^ ((p.1.1 + (q ^ b - p'.1.1)) * t.1)
            * ξr ^ ((p.1.2 + (r ^ c - p'.1.2)) * t.2)
          = ξq ^ (((p.1.1 : ℤ) - p'.1.1) * t.1)
            * ξr ^ (((p.1.2 : ℤ) - p'.1.2) * t.2) := by
        intro j t _
        rw [zpow_diff_eq_pow_add83B1 hξq
              (hξq.ne_zero (pow_pos hq.pos b).ne')
              (chart_bounds83B1 hXb l p'.1 p'.2).1.le,
            zpow_diff_eq_pow_add83B1 hξr
              (hξr.ne_zero (pow_pos hr.pos c).ne')
              (chart_bounds83B1 hXb l p'.1 p'.2).2.le]
      rw [Finset.sum_congr rfl (fun j _ =>
        Finset.sum_congr rfl (h1 j)), sum_chart83B1,
        ← moment_eq_shore_sum83B1 hYb p.1 p'.1]
      exact chart_moment_eq_zero83B1 hs hq hr hXb hYb hζs hξq hξr hrow
        l p.2 p'.2 hne
    have hK := transfer_sigma_chart83B1 hq hr hqr hξq hξr
      (fun t => (p.1.1 + (q ^ b - p'.1.1)) * t.1)
      (fun t => (p.1.2 + (r ^ c - p'.1.2)) * t.2) hcomplex hζq hζr
    rw [Finset.sum_congr rfl (fun j _ =>
      Mlj_mul_adjMlj_nat83B1 hXb hζq.pow_eq_one hζr.pow_eq_one l l j p p')]
    have hK' : ∑ j, ∑ t ∈ Yj83B1 Y j,
        ζq ^ ((p.1.1 + (q ^ b - p'.1.1)) * t.1)
          * ζr ^ ((p.1.2 + (r ^ c - p'.1.2)) * t.2) = 0 := hK
    rw [hK']
    simp [Matrix.one_apply_ne hpp]

include hs hq hr hqr hXb hYb hζs hξq hξr hcol in
/-- **Same-tag column Gram sum** at every residue place:
`∑ l, M_lj* * M_lj = X.card • 1`. -/
theorem sum_adjMlj_mul_Mlj83B1 (j : Fin s)
    {K : Type*} [Field K] {ζq ζr : K}
    (hζq : IsPrimitiveRoot ζq (q ^ b)) (hζr : IsPrimitiveRoot ζr (r ^ c)) :
    ∑ l, adjMlj83B1 ζq ζr X Y l j * Mlj83B1 ζq ζr X Y l j
      = (X.card : K) • (1 : Matrix (Yj83B1 Y j) (Yj83B1 Y j) K) := by
  ext t t'
  rw [Matrix.sum_apply]
  by_cases htt : t = t'
  · subst htt
    have hterm : ∀ l : Fin s,
        (adjMlj83B1 ζq ζr X Y l j * Mlj83B1 ζq ζr X Y l j) t t
          = (m83B1 X l : K) := by
      intro l
      rw [adjMlj_mul_Mlj_nat83B1 hYb hζq.pow_eq_one hζr.pow_eq_one]
      have ht1 : t.1.1 + (q ^ b - t.1.1) = q ^ b :=
        Nat.add_sub_cancel' (chart_bounds83B1 hYb j t.1 t.2).1.le
      have ht2 : t.1.2 + (r ^ c - t.1.2) = r ^ c :=
        Nat.add_sub_cancel' (chart_bounds83B1 hYb j t.1 t.2).2.le
      rw [Finset.sum_congr rfl (g := fun _ : ℕ × ℕ => (1 : K))
        (fun p _ => by rw [ht1, ht2, pow_mul, pow_mul,
          hζq.pow_eq_one, hζr.pow_eq_one, one_pow, one_pow, mul_one])]
      simp [m83B1]
    rw [Finset.sum_congr rfl (fun l _ => hterm l), ← Nat.cast_sum,
      sum_m83B1]
    simp
  · have hne : t.1 ≠ t'.1 := fun h => htt (Subtype.ext h)
    have hcomplex : ∑ l, ∑ p ∈ chart83B1 X l,
        ξq ^ ((t'.1.1 + (q ^ b - t.1.1)) * p.1)
          * ξr ^ ((t'.1.2 + (r ^ c - t.1.2)) * p.2) = 0 := by
      have h1 : ∀ l : Fin s, ∀ p ∈ chart83B1 X l,
          ξq ^ ((t'.1.1 + (q ^ b - t.1.1)) * p.1)
            * ξr ^ ((t'.1.2 + (r ^ c - t.1.2)) * p.2)
          = ξq ^ (((t'.1.1 : ℤ) - t.1.1) * p.1)
            * ξr ^ (((t'.1.2 : ℤ) - t.1.2) * p.2) := by
        intro l p _
        rw [zpow_diff_eq_pow_add83B1 hξq
              (hξq.ne_zero (pow_pos hq.pos b).ne')
              (chart_bounds83B1 hYb j t.1 t.2).1.le,
            zpow_diff_eq_pow_add83B1 hξr
              (hξr.ne_zero (pow_pos hr.pos c).ne')
              (chart_bounds83B1 hYb j t.1 t.2).2.le]
      rw [Finset.sum_congr rfl (fun l _ =>
        Finset.sum_congr rfl (h1 l)), sum_chart83B1,
        ← moment_eq_shore_sum83B1 hXb t'.1 t.1]
      exact chart_moment_eq_zero_target83B1 hs hq hr hXb hYb hζs hξq hξr
        hcol j t'.2 t.2 (Ne.symm hne)
    have hK := transfer_sigma_chart83B1 hq hr hqr hξq hξr
      (fun p => (t'.1.1 + (q ^ b - t.1.1)) * p.1)
      (fun p => (t'.1.2 + (r ^ c - t.1.2)) * p.2) hcomplex hζq hζr
    rw [Finset.sum_congr rfl (fun l _ =>
      adjMlj_mul_Mlj_nat83B1 hYb hζq.pow_eq_one hζr.pow_eq_one l j j t t')]
    have hK' : ∑ l, ∑ p ∈ Xl83B1 X l,
        ζq ^ ((t'.1.1 + (q ^ b - t.1.1)) * p.1)
          * ζr ^ ((t'.1.2 + (r ^ c - t.1.2)) * p.2) = 0 := hK
    rw [hK']
    simp [Matrix.one_apply_ne htt]

theorem adjNj_mul_Nj_apply83B1 {K : Type*} [Field K] (ζq ζr : K)
    (j k : Fin s) (t : Yj83B1 Y j) (t' : Yj83B1 Y k) :
    (adjNj83B1 ζq ζr X Y j * Nj83B1 ζq ζr X Y k) t t'
      = ∑ l, (adjMlj83B1 ζq ζr X Y l j
          * Mlj83B1 ζq ζr X Y l k) t t' := by
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun y _ => rfl

theorem Ml_mul_adjMl_apply83B1 {K : Type*} [Field K] (ζq ζr : K)
    (l l' : Fin s) (p : Xl83B1 X l) (p' : Xl83B1 X l') :
    (Ml83B1 ζq ζr X Y l * adjMl83B1 ζq ζr X Y l') p p'
      = ∑ j, (Mlj83B1 ζq ζr X Y l j
          * adjMlj83B1 ζq ζr X Y l' j) p p' := by
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun y _ => rfl

include hs hq hr hqr hXb hYb hζs hξq hξr hrow in
/-- `M_l * M_l* = n • 1` at every residue place, `n = Y.card`. -/
theorem Ml_mul_adjMl83B1 (l : Fin s)
    {K : Type*} [Field K] {ζq ζr : K}
    (hζq : IsPrimitiveRoot ζq (q ^ b)) (hζr : IsPrimitiveRoot ζr (r ^ c)) :
    Ml83B1 ζq ζr X Y l * adjMl83B1 ζq ζr X Y l
      = (Y.card : K) • (1 : Matrix (Xl83B1 X l) (Xl83B1 X l) K) := by
  ext p p'
  rw [Ml_mul_adjMl_apply83B1, ← Matrix.sum_apply,
    sum_Mlj_mul_adjMlj83B1 hs hq hr hqr hXb hYb hζs hξq hξr hrow l hζq hζr]

include hs hq hr hqr hXb hYb hcard hζs hξq hξr hcol in
/-- `N_j* * N_j = n • 1` at every residue place, `n = Y.card = X.card`. -/
theorem adjNj_mul_Nj83B1 (j : Fin s)
    {K : Type*} [Field K] {ζq ζr : K}
    (hζq : IsPrimitiveRoot ζq (q ^ b)) (hζr : IsPrimitiveRoot ζr (r ^ c)) :
    adjNj83B1 ζq ζr X Y j * Nj83B1 ζq ζr X Y j
      = (Y.card : K) • (1 : Matrix (Yj83B1 Y j) (Yj83B1 Y j) K) := by
  ext t t'
  rw [adjNj_mul_Nj_apply83B1, ← Matrix.sum_apply,
    sum_adjMlj_mul_Mlj83B1 hs hq hr hqr hXb hYb hζs hξq hξr hcol j hζq hζr,
    ← hcard]

end Genuine

/-! ## Regression: concrete primes/exponents `s = 3, q = 2, r = 5,
b = c = 1`, abstract genuine shores, truly calling the main theorems. -/

theorem regression83B1 {X Y : Finset (Fin 3 × ℕ × ℕ)}
    (hXb : ∀ z ∈ X, z.2.1 < 2 ^ 1 ∧ z.2.2 < 5 ^ 1)
    (hYb : ∀ z ∈ Y, z.2.1 < 2 ^ 1 ∧ z.2.2 < 5 ^ 1)
    (hXne : X.Nonempty) (hYne : Y.Nonempty) (hcard : X.card = Y.card)
    {ζs ξr : ℂ} (hζs : IsPrimitiveRoot ζs 3)
    (hξr : IsPrimitiveRoot ξr 5)
    (hrow : ∀ z ∈ X, ∀ z' ∈ X, z ≠ z' →
      ∑ w ∈ Y, fourier83B1 ζs (-1 : ℂ) ξr z w
        * star (fourier83B1 ζs (-1 : ℂ) ξr z' w) = 0)
    (hcol : ∀ w ∈ Y, ∀ w' ∈ Y, w ≠ w' →
      ∑ z ∈ X, star (fourier83B1 ζs (-1 : ℂ) ξr z w)
        * fourier83B1 ζs (-1 : ℂ) ξr z w' = 0) :
    LinearIndependent ℂ (fun p => Ml83B1 (-1 : ℂ) ξr X Y 0 p)
    ∧ LinearIndependent ℂ
        (fun t => fun lp => Nj83B1 (-1 : ℂ) ξr X Y 0 lp t)
    ∧ LinearIndependent ℂ (fun t => adjNj83B1 (-1 : ℂ) ξr X Y 0 t)
    ∧ LinearIndependent ℂ
        (fun p => fun jt => adjMl83B1 (-1 : ℂ) ξr X Y 0 jt p)
    ∧ (∀ p : Xl83B1 X 0, ∀ p' : Xl83B1 X 1,
        (Mlj83B1 (-1 : ℂ) ξr X Y 0 0
          * adjMlj83B1 (-1 : ℂ) ξr X Y 1 0) p p'
        = (Mlj83B1 (-1 : ℂ) ξr X Y 0 1
          * adjMlj83B1 (-1 : ℂ) ξr X Y 1 1) p p')
    ∧ (∀ t : Yj83B1 Y 0, ∀ t' : Yj83B1 Y 1,
        (adjMlj83B1 (-1 : ℂ) ξr X Y 0 0
          * Mlj83B1 (-1 : ℂ) ξr X Y 0 1) t t'
        = (adjMlj83B1 (-1 : ℂ) ξr X Y 1 0
          * Mlj83B1 (-1 : ℂ) ξr X Y 1 1) t t')
    ∧ Ml83B1 (-1 : ℂ) ξr X Y 0 * adjMl83B1 (-1 : ℂ) ξr X Y 0
        = (Y.card : ℂ) • 1
    ∧ adjNj83B1 (-1 : ℂ) ξr X Y 0 * Nj83B1 (-1 : ℂ) ξr X Y 0
        = (Y.card : ℂ) • 1
    ∧ ∑ l, m83B1 X l = X.card
    ∧ ∑ j, bj83B1 Y j = Y.card := by
  have hs : Nat.Prime 3 := by norm_num
  have hq : Nat.Prime 2 := Nat.prime_two
  have hr : Nat.Prime 5 := by norm_num
  have hξq : IsPrimitiveRoot (-1 : ℂ) (2 ^ 1) := by
    rw [pow_one]
    exact IsPrimitiveRoot.neg_one 0 (by norm_num)
  have hξr' : IsPrimitiveRoot ξr (5 ^ 1) := by
    rw [pow_one]; exact hξr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sum_m83B1 X, sum_bj83B1 Y⟩
  · exact linearIndependent_rows_Ml83B1 hs hq hr (by norm_num) hXb hYb
      hYne hζs hξq hξr' hrow 0 hξq hξr'
  · exact linearIndependent_cols_Nj83B1 hs hq hr (by norm_num) hXb hYb
      hXne hζs hξq hξr' hcol 0 hξq hξr'
  · exact linearIndependent_rows_adjNj83B1 hs hq hr (by norm_num) hXb hYb
      hXne hζs hξq hξr' hcol 0 hξq hξr'
  · exact linearIndependent_cols_adjMl83B1 hs hq hr (by norm_num) hXb hYb
      hYne hζs hξq hξr' hrow 0 hξq hξr'
  · intro p p'
    exact cross_row_gram_indep83B1 hs hq hr (by norm_num) (by norm_num)
      (by norm_num) hXb hYb hζs hξq hξr' hrow (by decide) 0 1 p p'
      hξq hξr'
  · intro t t'
    exact cross_col_gram_indep83B1 hs hq hr (by norm_num) (by norm_num)
      (by norm_num) hXb hYb hζs hξq hξr' hcol (by decide) 0 1 t t'
      hξq hξr'
  · exact Ml_mul_adjMl83B1 hs hq hr (by norm_num) hXb hYb hζs hξq hξr'
      hrow 0 hξq hξr'
  · exact adjNj_mul_Nj83B1 hs hq hr (by norm_num) hXb hYb hcard hζs hξq
      hξr' hcol 0 hξq hξr'

#print axioms relative_coeff_eq83B1
#print axioms transfer_sum83B1
#print axioms linearIndependent_rows_Ml83B1
#print axioms linearIndependent_cols_Nj83B1
#print axioms linearIndependent_rows_adjNj83B1
#print axioms linearIndependent_cols_adjMl83B1
#print axioms cross_row_gram_indep83B1
#print axioms cross_col_gram_indep83B1
#print axioms sum_Mlj_mul_adjMlj83B1
#print axioms sum_adjMlj_mul_Mlj83B1
#print axioms Ml_mul_adjMl83B1
#print axioms adjNj_mul_Nj83B1
#print axioms regression83B1

end Paqbr83B1
