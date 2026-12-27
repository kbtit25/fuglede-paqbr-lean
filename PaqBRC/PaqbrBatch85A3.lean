module

public import Mathlib
public import PaqBRC.PaqbrBatch84C2

@[expose] public section

/-!
# Batch85 A3: P4 consumption bridge (paper §5 step 6, literal)

Paper §5 (PAQBR-main.md): `A ⊆ C_{q^b} × C_{r^c}` CM with genuine
selected pure orders `I, J`, `B` a genuine mate.  Steps 1–5 prove
there is **no mixed zero of `A` with both component orders
unmarked**; step 6 concludes every nonzero mate difference has a
marked order on some axis, and the reflected digitbox is a common
complement of every mate.

This file is the A3 consumption bridge.  It does **not** reprove
steps 1–5 (A1/A2 lines, in parallel) and does not wire the
400-file mate71 closure.  The single explicit input, stated
verbatim as a hypothesis (no new supply `Prop`), is the literal
steps 1–5 conclusion:

```
∀ ξ : ZMod (q ^ b) × ZMod (r ^ c), fourier2 A ξ = 0 →
  ∀ i j : ℕ, 1 ≤ i → i ≤ b → 1 ≤ j → j ≤ c →
  addOrderOf ξ.1 = q ^ i → addOrderOf ξ.2 = r ^ j →
  i ∈ IA ∨ j ∈ JA
```

(**A1+A2 interface point**: A1 steps 1–2 supply the CM digital
complement / selected-word saturation behind this statement, A2
steps 3–5 the both-unmarked mixed-zero exclusion; the displayed
shape is exactly what `mateDiffOR85A3` consumes.  If A1/A2 deliver
it under a `CMProfile2 A IA JA` hypothesis or quantified over
`A IA JA`, `hP4_of_noBothUnmarkedMixed85A3` below is the
quantified form.)

Everything else is proved here unconditionally:

* real `SpectralPair2 A B` difference zeros:
  `fourier2 A (x' - x) = 0` for distinct `x, x' ∈ B`, from the
  literal column orthogonality (`star (char2 a x) * char2 a x'`
  is `char2 a (x' - x)`);
* order classification in `ZMod (q^b)`: every element has order
  `q^i`, `i ≤ b`;
* pure-difference markedness (paper §5 step 6, first sentence):
  a pure zero of order `q^i` (`1 ≤ i ≤ b`) forces `i ∈ IA`, and
  dually for `r`, from `CMProfile2` alone — cyclotomic counting
  (`pow_dvd_card_of_pureZeroAt85A3`, generalising Batch84C2's
  `pow_dvd_card_of_pureZero_sums` from the canonical frequency
  `q^(b-k)` to an arbitrary pure frequency of order `q^k`, which
  is what a mate difference actually gives);
* the literal mate-difference OR in exactly the shape
  `Paqbr84C2.hP4_of_OR` consumes, hence `hP4_85A3`: the
  Batch84D2 top-level `hP4` shape, modulo only the displayed
  steps 1–5 input.
-/

namespace Paqbr85A3

open Finset Polynomial Paqbr83C3 Paqbr84C2

/-! ## Character difference identity and real difference zeros -/

/-- Character values are unit-modulus: `star (char2 a y) * char2 a y = 1`. -/
theorem star_char2_mul_self85A3 {q r b c : ℕ} [NeZero (q ^ b)]
    [NeZero (r ^ c)] (a y : ZMod (q ^ b) × ZMod (r ^ c)) :
    star (char2 a y) * char2 a y = 1 := by
  have h1 : ∀ {n : ℕ} [NeZero n] (u : ZMod n),
      star (ZMod.stdAddChar u) * ZMod.stdAddChar u = 1 := by
    intro n _ u
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq]
    simp [ZMod.stdAddChar_apply, Circle.norm_coe]
  rw [char2, star_mul]
  calc (star (ZMod.stdAddChar (a.2 * y.2))
        * star (ZMod.stdAddChar (a.1 * y.1)))
        * (ZMod.stdAddChar (a.1 * y.1) * ZMod.stdAddChar (a.2 * y.2))
      = (star (ZMod.stdAddChar (a.1 * y.1))
          * ZMod.stdAddChar (a.1 * y.1))
        * (star (ZMod.stdAddChar (a.2 * y.2))
          * ZMod.stdAddChar (a.2 * y.2)) := by ring
    _ = 1 := by rw [h1, h1, mul_one]

/-- `char2` is additive in the frequency argument. -/
theorem char2_add_right85A3 {q r b c : ℕ} [NeZero (q ^ b)]
    [NeZero (r ^ c)] (a y z : ZMod (q ^ b) × ZMod (r ^ c)) :
    char2 a (y + z) = char2 a y * char2 a z := by
  rw [char2, char2, char2, Prod.fst_add, Prod.snd_add, mul_add,
    mul_add, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
  ring

/-- The orthogonality kernel is the difference character:
`star (char2 a x) * char2 a x' = char2 a (x' - x)`. -/
theorem star_char2_mul_char2_85A3 {q r b c : ℕ} [NeZero (q ^ b)]
    [NeZero (r ^ c)] (a x x' : ZMod (q ^ b) × ZMod (r ^ c)) :
    star (char2 a x) * char2 a x' = char2 a (x' - x) := by
  have hsplit : char2 a x' = char2 a x * char2 a (x' - x) := by
    rw [← char2_add_right85A3]
    congr 1
    exact (add_sub_cancel x x').symm
  rw [hsplit, ← mul_assoc, star_char2_mul_self85A3, one_mul]

/-- **Real mate difference zero** (paper §5 step 6, first
sentence): for a genuine spectral pair `SpectralPair2 A B` and
distinct `x, x' ∈ B`, the difference `x' - x` is a Fourier zero
of `A`.  This is the literal column orthogonality of
`SpectralPair2`, rewritten by `star_char2_mul_char2_85A3`. -/
theorem fourier2_diff_eq_zero85A3 {q r b c : ℕ} [NeZero (q ^ b)]
    [NeZero (r ^ c)]
    {A B : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (hspec : SpectralPair2 A B)
    {x x' : ZMod (q ^ b) × ZMod (r ^ c)}
    (hx : x ∈ B) (hx' : x' ∈ B) (hne : x ≠ x') :
    fourier2 A (x' - x) = 0 := by
  have h := hspec.2.1 x hx x' hx' hne
  rw [fourier2, ← h]
  exact Finset.sum_congr rfl
    (fun a _ => (star_char2_mul_char2_85A3 a x x').symm)

/-! ## Order classification and primitive roots at pure frequencies -/

/-- Every element of `ZMod (q^b)`, `q` prime, has order `q^i`
for some `i ≤ b`. -/
theorem exists_le_addOrderOf_eq_pow85A3 {q b : ℕ} (hq : q.Prime)
    (y : ZMod (q ^ b)) :
    ∃ i : ℕ, i ≤ b ∧ addOrderOf y = q ^ i := by
  haveI : NeZero (q ^ b) := ⟨pow_ne_zero b hq.ne_zero⟩
  have hdvd : addOrderOf y ∣ q ^ b := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul]
    simp
  exact (Nat.dvd_prime_pow hq).mp hdvd

/-- `stdAddChar ξ` is a primitive `q^k`-th root when `ξ` has
additive order `q^k` (arbitrary pure frequency, not only the
canonical `q^(b-k)` of Batch84C2). -/
theorem isPrimitiveRoot_stdAddChar_of_addOrderOf85A3
    {q b k : ℕ} [NeZero (q ^ b)] {ξ : ZMod (q ^ b)}
    (hξ : addOrderOf ξ = q ^ k) :
    IsPrimitiveRoot (ZMod.stdAddChar ξ) (q ^ k) := by
  have hiff : ∀ l : ℕ, (ZMod.stdAddChar ξ) ^ l = 1 ↔ q ^ k ∣ l := by
    intro l
    rw [← AddChar.map_nsmul_eq_pow]
    constructor
    · intro h1
      have h0 : l • ξ = 0 := by
        have h00 : ZMod.stdAddChar (0 : ZMod (q ^ b)) = 1 := by simp
        exact ZMod.injective_stdAddChar (h1.trans h00.symm)
      have hdvd : addOrderOf ξ ∣ l :=
        addOrderOf_dvd_iff_nsmul_eq_zero.mpr h0
      rwa [hξ] at hdvd
    · intro hdvd
      have h0 : l • ξ = 0 :=
        addOrderOf_dvd_iff_nsmul_eq_zero.mp (hξ ▸ hdvd)
      rw [h0]
      simp
  exact ⟨(hiff _).mpr dvd_rfl, fun l h => (hiff l).mp h⟩

/-! ## Pure-zero counting at arbitrary pure frequencies -/

/-- Axis count sum at a pure q-frequency is the two-axis Fourier
transform at `(ξ₁, 0)`. -/
theorem sum_stdAddChar_pow_fst_val85A3 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (A : Finset (ZMod (q ^ b) × ZMod (r ^ c))) (ξ₁ : ZMod (q ^ b)) :
    (∑ a ∈ A, (ZMod.stdAddChar ξ₁) ^ a.1.val)
      = fourier2 A (ξ₁, 0) := by
  rw [fourier2]
  apply Finset.sum_congr rfl
  intro a _
  have ha1 : a.1 = ((a.1.val : ℕ) : ZMod (q ^ b)) := by
    rw [ZMod.natCast_val, ZMod.cast_id]
  have hchar : char2 a (ξ₁, 0) = ZMod.stdAddChar (a.1 * ξ₁) := by
    simp [char2]
  rw [hchar, ← AddChar.map_nsmul_eq_pow]
  congr 1
  rw [nsmul_eq_mul]
  conv_rhs => rw [ha1]

/-- Axis count sum at a pure r-frequency is the two-axis Fourier
transform at `(0, ξ₂)`. -/
theorem sum_stdAddChar_pow_snd_val85A3 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (A : Finset (ZMod (q ^ b) × ZMod (r ^ c))) (ξ₂ : ZMod (r ^ c)) :
    (∑ a ∈ A, (ZMod.stdAddChar ξ₂) ^ a.2.val)
      = fourier2 A (0, ξ₂) := by
  rw [fourier2]
  apply Finset.sum_congr rfl
  intro a _
  have ha2 : a.2 = ((a.2.val : ℕ) : ZMod (r ^ c)) := by
    rw [ZMod.natCast_val, ZMod.cast_id]
  have hchar : char2 a (0, ξ₂) = ZMod.stdAddChar (a.2 * ξ₂) := by
    simp [char2]
  rw [hchar, ← AddChar.map_nsmul_eq_pow]
  congr 1
  rw [nsmul_eq_mul]
  conv_rhs => rw [ha2]

/-- **Pure-zero counting at arbitrary pure frequencies**: if for
every `k ∈ L` (`1 ≤ k ≤ b`) the axis count sum vanishes at
`stdAddChar (freq k)` with `addOrderOf (freq k) = q^k`, then
`q ^ L.card ∣ B.card`.  Generalises Batch84C2
`pow_dvd_card_of_pureZero_sums` (canonical frequency
`q^(b-k)`) to the arbitrary pure frequency a mate difference
supplies; same cyclotomic divisibility of the count polynomial
and evaluation at `1`. -/
theorem pow_dvd_card_of_pureZeroAt85A3 {q b : ℕ} [NeZero (q ^ b)]
    (hq : q.Prime)
    {ι : Type*} {B : Finset ι}
    {proj : ι → ZMod (q ^ b)} {L : Finset ℕ}
    (freq : ℕ → ZMod (q ^ b))
    (hL : ∀ k ∈ L, 1 ≤ k ∧ k ≤ b)
    (hord : ∀ k ∈ L, addOrderOf (freq k) = q ^ k)
    (hzero : ∀ k ∈ L, ∑ x ∈ B,
      (ZMod.stdAddChar (freq k)) ^ (proj x).val = 0) :
    q ^ L.card ∣ B.card := by
  classical
  haveI : Fact q.Prime := ⟨hq⟩
  set P : ℤ[X] := ∑ x ∈ B, X ^ (proj x).val with hPdef
  have hdvd_rat : ∀ k ∈ L, cyclotomic (q ^ k) ℚ
      ∣ P.map (Int.castRingHom ℚ) := by
    intro k hk
    obtain ⟨hk1, hkb⟩ := hL k hk
    have hprim := isPrimitiveRoot_stdAddChar_of_addOrderOf85A3
      (hord k hk)
    haveI : NeZero (((q ^ k : ℕ) : ℂ)) :=
      ⟨by exact_mod_cast pow_ne_zero k hq.ne_zero⟩
    have hmin : cyclotomic (q ^ k) ℚ
        = minpoly ℚ (ZMod.stdAddChar (freq k)) :=
      hprim.minpoly_eq_cyclotomic_of_irreducible
        (cyclotomic.irreducible_rat (pow_pos hq.pos k))
    rw [hmin]
    apply minpoly.dvd
    have haeval : Polynomial.aeval (ZMod.stdAddChar (freq k))
          (P.map (Int.castRingHom ℚ))
        = ∑ x ∈ B, (ZMod.stdAddChar (freq k)) ^ (proj x).val := by
      rw [hPdef, Polynomial.map_sum]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro x _
      simp
    rw [haeval]
    exact hzero k hk
  have hprod_rat : (∏ k ∈ L, cyclotomic (q ^ k) ℤ).map
        (Int.castRingHom ℚ) ∣ P.map (Int.castRingHom ℚ) := by
    rw [Polynomial.map_prod]
    have hconv : ∏ k ∈ L, (cyclotomic (q ^ k) ℤ).map
          (Int.castRingHom ℚ)
        = ∏ k ∈ L, cyclotomic (q ^ k) ℚ :=
      Finset.prod_congr rfl (fun k _ => Polynomial.map_cyclotomic _ _)
    rw [hconv]
    exact cyclotomic_prime_pow_prod_dvd hq
      (fun k hk => (hL k hk).1) hdvd_rat
  have hmonic : (∏ k ∈ L, cyclotomic (q ^ k) ℤ).Monic :=
    monic_prod_of_monic _ _
      (fun k _ => cyclotomic.monic _ _)
  obtain ⟨Q, hQ⟩ := monic_dvd_int_of_dvd_rat hmonic hprod_rat
  have heval : (∏ k ∈ L, cyclotomic (q ^ k) ℤ).eval 1 ∣ P.eval 1 := by
    rw [hQ, Polynomial.eval_mul]
    exact Dvd.intro _ rfl
  have heval_prod : (∏ k ∈ L, cyclotomic (q ^ k) ℤ).eval 1
      = (q : ℤ) ^ L.card := by
    rw [Polynomial.eval_prod]
    rw [Finset.prod_congr rfl (g := fun _ => (q : ℤ)) ?_]
    · simp
    · intro k hk
      obtain ⟨hk1, -⟩ := hL k hk
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this]
      exact eval_one_cyclotomic_prime_pow (k - 1)
  have heval_P : P.eval 1 = (B.card : ℤ) := by
    rw [hPdef, Polynomial.eval_finset_sum]
    simp
  rw [heval_prod, heval_P] at heval
  exact Int.natCast_dvd_natCast.mp (by exact_mod_cast heval)

/-! ## Pure-difference markedness (paper §5 step 6, first sentence) -/

/-- **Pure q-zero is marked**: if `A` is CM with lists `IA, JA`
and `fourier2 A (ξ₁, 0) = 0` with `addOrderOf ξ₁ = q^i`,
`1 ≤ i ≤ b`, then `i ∈ IA`.  Otherwise cyclotomic counting at
the levels `insert i IA` (CM T2 zeros at marked levels, the
given zero at level `i`) forces `q^(#IA+1) ∣ #A = q^#IA r^#JA`,
hence `q ∣ r^#JA`, impossible for distinct primes.  This is
the genuineness of the selected list `IA`, proved from
`CMProfile2` alone; no steps 1–5 input is used. -/
theorem mem_IA_of_pureZero85A3 {q r b c : ℕ} [NeZero (q ^ b)]
    [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {A : Finset (ZMod (q ^ b) × ZMod (r ^ c))} {IA JA : Finset ℕ}
    (hA : CMProfile2 A IA JA)
    {i : ℕ} (hi1 : 1 ≤ i) (hib : i ≤ b)
    {ξ₁ : ZMod (q ^ b)} (hord : addOrderOf ξ₁ = q ^ i)
    (hzero : fourier2 A (ξ₁, 0) = 0) :
    i ∈ IA := by
  classical
  by_contra hi
  obtain ⟨hIA, -, hAcard, hT2⟩ := hA
  -- frequency at each level of `insert i IA`
  set freq : ℕ → ZMod (q ^ b) := fun k =>
    if k = i then ξ₁ else ((q ^ (b - k) : ℕ) : ZMod (q ^ b))
    with hfreq
  have hfreq_i : freq i = ξ₁ := if_pos rfl
  have hfreq_mem : ∀ k ∈ IA, freq k
      = ((q ^ (b - k) : ℕ) : ZMod (q ^ b)) := by
    intro k hk
    exact if_neg (fun h : k = i => hi (h ▸ hk))
  have hdvd := pow_dvd_card_of_pureZeroAt85A3 hq
    (B := A) (proj := Prod.fst) (L := insert i IA) freq
    (by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact ⟨hi1, hib⟩
      · have := Finset.mem_Icc.mp (hIA hk)
        exact ⟨this.1, this.2⟩)
    (by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · rw [hfreq_i]; exact hord
      · rw [hfreq_mem k hk]
        exact addOrderOf_pow_cast hq.two_le
          (Finset.mem_Icc.mp (hIA hk)).2)
    (by
      intro k hk
      rw [sum_stdAddChar_pow_fst_val85A3]
      rcases Finset.mem_insert.mp hk with rfl | hk
      · rw [hfreq_i]; exact hzero
      · rw [hfreq_mem k hk]
        have hkIcc := Finset.mem_Icc.mp (hIA hk)
        have hordk : addOrderOf (((q ^ (b - k) : ℕ) : ZMod (q ^ b)))
            = q ^ k := addOrderOf_pow_cast hq.two_le hkIcc.2
        apply hT2 _ _ (Or.inr ⟨k, hk, hordk⟩) (Or.inl (by simp))
        intro hξ
        have h1 : (((q ^ (b - k) : ℕ) : ZMod (q ^ b))) = 0 := by
          have := congrArg Prod.fst hξ
          simpa using this
        rw [h1] at hordk
        simp at hordk
        have h2 : 2 ≤ q ^ k := by
          obtain ⟨t, rfl⟩ :=
            Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          rw [pow_succ]
          have h3 : 1 ≤ q ^ t := Nat.one_le_pow t q hq.one_le
          nlinarith [hq.two_le]
        omega)
  rw [Finset.card_insert_of_notMem hi, hAcard, pow_succ] at hdvd
  have hqdvd : q ∣ r ^ JA.card :=
    (Nat.mul_dvd_mul_iff_left (pow_pos hq.pos IA.card)).mp hdvd
  by_cases hJc : JA.card = 0
  · rw [hJc] at hqdvd
    simp at hqdvd
    have hq2 := hq.two_le
    omega
  · haveI : NeZero JA.card := ⟨hJc⟩
    exact hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp
      (hq.dvd_of_dvd_pow hqdvd))

/-- **Pure r-zero is marked**: dual of `mem_IA_of_pureZero85A3`
on the r-axis. -/
theorem mem_JA_of_pureZero85A3 {q r b c : ℕ} [NeZero (q ^ b)]
    [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {A : Finset (ZMod (q ^ b) × ZMod (r ^ c))} {IA JA : Finset ℕ}
    (hA : CMProfile2 A IA JA)
    {j : ℕ} (hj1 : 1 ≤ j) (hjc : j ≤ c)
    {ξ₂ : ZMod (r ^ c)} (hord : addOrderOf ξ₂ = r ^ j)
    (hzero : fourier2 A (0, ξ₂) = 0) :
    j ∈ JA := by
  classical
  by_contra hj
  obtain ⟨-, hJA, hAcard, hT2⟩ := hA
  set freq : ℕ → ZMod (r ^ c) := fun k =>
    if k = j then ξ₂ else ((r ^ (c - k) : ℕ) : ZMod (r ^ c))
    with hfreq
  have hfreq_j : freq j = ξ₂ := if_pos rfl
  have hfreq_mem : ∀ k ∈ JA, freq k
      = ((r ^ (c - k) : ℕ) : ZMod (r ^ c)) := by
    intro k hk
    exact if_neg (fun h : k = j => hj (h ▸ hk))
  have hdvd := pow_dvd_card_of_pureZeroAt85A3 hr
    (B := A) (proj := Prod.snd) (L := insert j JA) freq
    (by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact ⟨hj1, hjc⟩
      · have := Finset.mem_Icc.mp (hJA hk)
        exact ⟨this.1, this.2⟩)
    (by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · rw [hfreq_j]; exact hord
      · rw [hfreq_mem k hk]
        exact addOrderOf_pow_cast hr.two_le
          (Finset.mem_Icc.mp (hJA hk)).2)
    (by
      intro k hk
      rw [sum_stdAddChar_pow_snd_val85A3]
      rcases Finset.mem_insert.mp hk with rfl | hk
      · rw [hfreq_j]; exact hzero
      · rw [hfreq_mem k hk]
        have hkIcc := Finset.mem_Icc.mp (hJA hk)
        have hordk : addOrderOf (((r ^ (c - k) : ℕ) : ZMod (r ^ c)))
            = r ^ k := addOrderOf_pow_cast hr.two_le hkIcc.2
        apply hT2 _ _ (Or.inl (by simp)) (Or.inr ⟨k, hk, hordk⟩)
        intro hξ
        have h2 : (((r ^ (c - k) : ℕ) : ZMod (r ^ c))) = 0 := by
          have := congrArg Prod.snd hξ
          simpa using this
        rw [h2] at hordk
        simp at hordk
        have h3 : 2 ≤ r ^ k := by
          obtain ⟨t, rfl⟩ :=
            Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          rw [pow_succ]
          have h4 : 1 ≤ r ^ t := Nat.one_le_pow t r hr.one_le
          nlinarith [hr.two_le]
        omega)
  rw [Finset.card_insert_of_notMem hj, hAcard, pow_succ,
    mul_comm (q ^ IA.card)] at hdvd
  have hrdvd : r ∣ q ^ IA.card :=
    (Nat.mul_dvd_mul_iff_left (pow_pos hr.pos JA.card)).mp hdvd
  by_cases hIc : IA.card = 0
  · rw [hIc] at hrdvd
    simp at hrdvd
    have hr2 := hr.two_le
    omega
  · haveI : NeZero IA.card := ⟨hIc⟩
    exact hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp
      (hr.dvd_of_dvd_pow hrdvd)).symm

/-! ## The consumption bridge: difference zeros → literal mate OR -/

/-- **Mate-difference OR from real difference zeros** (paper §5
step 6 assembled): let `A` be CM with lists `IA, JA`, assume the
literal steps 1–5 conclusion — no mixed zero of `A` with both
component orders unmarked, stated verbatim as `hNoBothUnmarked`
(the A1+A2 interface point; not a supply `Prop`) — and let `B`
be a genuine mate, `SpectralPair2 A B`.  Then every pair of
distinct `x, x' ∈ B` satisfies the literal OR consumed by
`Paqbr84C2.hP4_of_OR`: `addOrderOf (x'.1 - x.1) = q^i` for some
`i ∈ IA`, or `addOrderOf (x'.2 - x.2) = r^j` for some `j ∈ JA`.

Proof: `ξ = x' - x` is a Fourier zero of `A`
(`fourier2_diff_eq_zero85A3`); classify the component orders as
`q^i`, `r^j`.  Pure cases (`i = 0` or `j = 0`) are marked by
`mem_IA_of_pureZero85A3` / `mem_JA_of_pureZero85A3`; the mixed
case `i, j ≥ 1` is exactly `hNoBothUnmarked`. -/
theorem mateDiffOR85A3 {q r b c : ℕ} [NeZero (q ^ b)]
    [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {A : Finset (ZMod (q ^ b) × ZMod (r ^ c))} {IA JA : Finset ℕ}
    (hA : CMProfile2 A IA JA)
    (hNoBothUnmarked :
      ∀ ξ : ZMod (q ^ b) × ZMod (r ^ c), fourier2 A ξ = 0 →
        ∀ i j : ℕ, 1 ≤ i → i ≤ b → 1 ≤ j → j ≤ c →
        addOrderOf ξ.1 = q ^ i → addOrderOf ξ.2 = r ^ j →
        i ∈ IA ∨ j ∈ JA)
    {B : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (hspec : SpectralPair2 A B) :
    ∀ x ∈ B, ∀ x' ∈ B, x ≠ x' →
      (∃ i ∈ IA, addOrderOf (x'.1 - x.1) = q ^ i)
        ∨ ∃ j ∈ JA, addOrderOf (x'.2 - x.2) = r ^ j := by
  intro x hx x' hx' hne
  have hzero : fourier2 A (x' - x) = 0 :=
    fourier2_diff_eq_zero85A3 hspec hx hx' hne
  obtain ⟨i, hib, hordi⟩ :=
    exists_le_addOrderOf_eq_pow85A3 hq (x' - x).1
  obtain ⟨j, hjc, hordj⟩ :=
    exists_le_addOrderOf_eq_pow85A3 hr (x' - x).2
  have hfst : (x' - x).1 = x'.1 - x.1 := Prod.fst_sub x' x
  have hsnd : (x' - x).2 = x'.2 - x.2 := Prod.snd_sub x' x
  rcases Nat.eq_zero_or_pos i with hi0 | hi1
  · -- q-component trivial: pure r-difference
    have hξ1 : (x' - x).1 = 0 := by
      apply AddMonoid.addOrderOf_eq_one_iff.mp
      rw [hordi, hi0, pow_zero]
    rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · exfalso
      have hξ2 : (x' - x).2 = 0 := by
        apply AddMonoid.addOrderOf_eq_one_iff.mp
        rw [hordj, hj0, pow_zero]
      have hξ : x' - x = 0 := Prod.ext hξ1 hξ2
      exact hne (sub_eq_zero.mp hξ).symm
    · right
      have hzero' : fourier2 A (0, (x' - x).2) = 0 := by
        have hξ : x' - x = (0, (x' - x).2) :=
          Prod.ext hξ1 rfl
        rwa [hξ] at hzero
      exact ⟨j, mem_JA_of_pureZero85A3 hq hr hqr hA hj1 hjc
        hordj hzero', by rw [← hsnd]; exact hordj⟩
  · rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · -- r-component trivial: pure q-difference
      left
      have hξ2 : (x' - x).2 = 0 := by
        apply AddMonoid.addOrderOf_eq_one_iff.mp
        rw [hordj, hj0, pow_zero]
      have hzero' : fourier2 A ((x' - x).1, 0) = 0 := by
        have hξ : x' - x = ((x' - x).1, 0) :=
          Prod.ext rfl hξ2
        rwa [hξ] at hzero
      exact ⟨i, mem_IA_of_pureZero85A3 hq hr hqr hA hi1 hib
        hordi hzero', by rw [← hfst]; exact hordi⟩
    · -- mixed difference: the steps 1–5 input
      rcases hNoBothUnmarked (x' - x) hzero i j hi1 hib hj1 hjc
          hordi hordj with hiIA | hjJA
      · exact Or.inl ⟨i, hiIA, by rw [← hfst]; exact hordi⟩
      · exact Or.inr ⟨j, hjJA, by rw [← hsnd]; exact hordj⟩

/-! ## hP4 assembly -/

/-- **P4 common complement, modulo only the steps 1–5 input**
(paper §5 assembled): from a CM shore `A` with lists `IA, JA`
and the literal no-both-unmarked-mixed-zero conclusion for `A`,
one complement `D` and one reflected profile `(IB, JB)` serve
every genuine mate `B`.  Conclusion is verbatim the `hP4`
hypothesis shape of the Batch84D2 top
(`paqbr_cyclic_iff_conditional84D2`).  Via `mateDiffOR85A3`
feeding `Paqbr84C2.hP4_of_OR`. -/
theorem hP4_85A3 {q r b c : ℕ} [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) :
    ∀ (A : Finset (ZMod (q ^ b) × ZMod (r ^ c))) (IA JA : Finset ℕ),
      CMProfile2 A IA JA →
      (∀ ξ : ZMod (q ^ b) × ZMod (r ^ c), fourier2 A ξ = 0 →
        ∀ i j : ℕ, 1 ≤ i → i ≤ b → 1 ≤ j → j ≤ c →
        addOrderOf ξ.1 = q ^ i → addOrderOf ξ.2 = r ^ j →
        i ∈ IA ∨ j ∈ JA) →
      ∃ D IB JB, ∀ B : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
        SpectralPair2 A B → Paqbr82D2.TilesWith B D
          ∧ CMProfile2 B IB JB ∧ ExactPureProfile2 B IB JB :=
  fun A IA JA hA hNoBothUnmarked =>
    hP4_of_OR hq hr hqr A IA JA hA
      (fun B hspec =>
        mateDiffOR85A3 hq hr hqr hA hNoBothUnmarked hspec)

/-- **Quantified form**: if the steps 1–5 conclusion holds for
every CM shore (the form A1+A2 deliver if they quantify over
`A IA JA`), then the Batch84D2 top-level `hP4` hypothesis holds
verbatim, with no other residual. -/
theorem hP4_of_noBothUnmarkedMixed85A3 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (hNoBothUnmarked :
      ∀ (A : Finset (ZMod (q ^ b) × ZMod (r ^ c)))
        (IA JA : Finset ℕ), CMProfile2 A IA JA →
        ∀ ξ : ZMod (q ^ b) × ZMod (r ^ c), fourier2 A ξ = 0 →
        ∀ i j : ℕ, 1 ≤ i → i ≤ b → 1 ≤ j → j ≤ c →
        addOrderOf ξ.1 = q ^ i → addOrderOf ξ.2 = r ^ j →
        i ∈ IA ∨ j ∈ JA) :
    ∀ (A : Finset (ZMod (q ^ b) × ZMod (r ^ c))) (IA JA : Finset ℕ),
      CMProfile2 A IA JA →
      ∃ D IB JB, ∀ B : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
        SpectralPair2 A B → Paqbr82D2.TilesWith B D
          ∧ CMProfile2 B IB JB ∧ ExactPureProfile2 B IB JB :=
  fun A IA JA hA =>
    hP4_85A3 hq hr hqr A IA JA hA (hNoBothUnmarked A IA JA hA)

/-- **P6 forward composed with the bridge**: the conclusion of
`Paqbr84C2.p6_forward_of_OR` with its `hOR` hypothesis replaced
by the steps 1–5 no-both-unmarked-mixed-zero input (quantified
form).  Remaining inputs are exactly the chart spectral pairs,
the two-primary spectral→tile endpoint, and tiling→CM. -/
theorem p6_forward_85A3 {s q r b c : ℕ} [NeZero s]
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hs : s.Prime) (hq : q.Prime) (hr : r.Prime)
    (hsq : s ≠ q) (hsr : s ≠ r) (hqr : q ≠ r)
    {X Y : Finset (ZMod s × (ZMod (q ^ b) × ZMod (r ^ c)))}
    (hspec : ∀ l j : ZMod s,
      SpectralPair2 (chartOf X l) (chartOf Y j))
    (hTwoPrimary : ∀ A B : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      SpectralPair2 A B →
      (∃ D, Paqbr82D2.TilesWith A D) ∧
        ∃ D, Paqbr82D2.TilesWith B D)
    (hTileCM : ∀ A : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      (∃ D, Paqbr82D2.TilesWith A D) →
      ∃ I J, CMProfile2 A I J ∧ ExactPureProfile2 A I J)
    (hNoBothUnmarked :
      ∀ (A : Finset (ZMod (q ^ b) × ZMod (r ^ c)))
        (IA JA : Finset ℕ), CMProfile2 A IA JA →
        ∀ ξ : ZMod (q ^ b) × ZMod (r ^ c), fourier2 A ξ = 0 →
        ∀ i j : ℕ, 1 ≤ i → i ≤ b → 1 ≤ j → j ≤ c →
        addOrderOf ξ.1 = q ^ i → addOrderOf ξ.2 = r ^ j →
        i ∈ IA ∨ j ∈ JA) :
    ∃ D I J D' I' J',
      Paqbr82D2.TilesWith X (Paqbr82D2.zeroSlice D) ∧
      CMProfile3 X {1} I J ∧
      Paqbr82D2.TilesWith Y (Paqbr82D2.zeroSlice D') ∧
      CMProfile3 Y {1} I' J' ∧
      (∀ l : ZMod s, ExactPureProfile2 (chartOf X l) I J) ∧
      (∀ j : ZMod s, ExactPureProfile2 (chartOf Y j) I' J') ∧
      ∃ m : ℕ, 0 < m ∧ ¬ s ∣ m ∧ X.card = s * m ∧ Y.card = s * m :=
  p6_forward_of_OR hs hq hr hsq hsr hqr hspec hTwoPrimary hTileCM
    (fun A IA JA hA B hspec =>
      mateDiffOR85A3 hq hr hqr hA (hNoBothUnmarked A IA JA hA)
        hspec)

/-! ## Literal regression tests (including the prime `2`)

Two non-vacuous examples, one with `q = 2`, one with `r = 2`.
In each, the steps 1–5 input is *proved* for the literal shore
(the marked level is forced by `i ≤ b = 1`), and the consumption
bridge, the pure-zero markedness lemmas and `hP4_85A3` are
genuinely applied. -/

/-- `stdAddChar 1 = -1` in `ZMod 2` (the `2^1` of the examples normalises to `2`). -/
theorem stdAddChar_one_zmod_two85A3 :
    ZMod.stdAddChar (1 : ZMod 2) = -1 := by
  have h2 : (ZMod.stdAddChar (1 : ZMod 2)) ^ 2 = 1 := by
    rw [← AddChar.map_nsmul_eq_pow]
    have h0 : (2 : ℕ) • (1 : ZMod 2) = 0 := by decide
    rw [h0]
    simp
  have hne : ZMod.stdAddChar (1 : ZMod 2) ≠ 1 := by
    intro h
    have h00 : ZMod.stdAddChar (0 : ZMod 2) = 1 := by simp
    have h10 : (1 : ZMod 2) = 0 :=
      ZMod.injective_stdAddChar (h.trans h00.symm)
    exact absurd h10 (by decide)
  rcases sq_eq_one_iff.mp h2 with h | h
  · exact absurd h hne
  · exact h

/-- Literal shore `{(0,0), (1,0)} ⊆ ZMod (2^1) × ZMod (3^1)`:
Fourier transform vanishes at every frequency with `ξ₁ = 1`. -/
theorem fourier2_exampleQ85A3
    (ξ : ZMod (2 ^ 1) × ZMod (3 ^ 1)) (hξ : ξ.1 = 1) :
    fourier2 ({(0, 0), (1, 0)} :
      Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))) ξ = 0 := by
  rw [fourier2, Finset.sum_insert (by simp), Finset.sum_singleton]
  have h1 : char2 ((0, 0) : ZMod (2 ^ 1) × ZMod (3 ^ 1)) ξ = 1 := by
    simp [char2]
  have h2 : char2 ((1, 0) : ZMod (2 ^ 1) × ZMod (3 ^ 1)) ξ = -1 := by
    simp [char2, hξ, stdAddChar_one_zmod_two85A3]
  rw [h1, h2]
  norm_num

/-- The literal shore is CM with profile `({1}, ∅)`, `q = 2`. -/
theorem cmProfile2_exampleQ85A3 :
    CMProfile2 (q := 2) (r := 3) (b := 1) (c := 1)
      ({(0, 0), (1, 0)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1)))
      {1} ∅ := by
  refine ⟨by decide, Finset.empty_subset _, by decide, ?_⟩
  intro ξ hξne hq hr
  simp only [Finset.notMem_empty, false_and, exists_false,
    or_false] at hr
  rw [AddMonoid.addOrderOf_eq_one_iff] at hr
  have hξ1 : ξ.1 = 1 := by
    have hcases : ∀ x : ZMod (2 ^ 1), x = 0 ∨ x = 1 := by decide
    rcases hcases ξ.1 with h | h
    · exact absurd (Prod.ext h hr) hξne
    · exact h
  exact fourier2_exampleQ85A3 ξ hξ1

/-- The literal shore is a genuine spectral pair with itself. -/
theorem spectralPair2_exampleQ85A3 :
    SpectralPair2 (q := 2) (r := 3) (b := 1) (c := 1)
      ({(0, 0), (1, 0)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1)))
      ({(0, 0), (1, 0)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))) := by
  refine ⟨rfl, ?_, ?_⟩ <;> intro y hy z hz hyz <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy hz <;>
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
  · exact absurd rfl hyz
  · rw [Finset.sum_insert (by simp), Finset.sum_singleton]
    simp [char2, stdAddChar_one_zmod_two85A3]
  · rw [Finset.sum_insert (by simp), Finset.sum_singleton]
    simp [char2, stdAddChar_one_zmod_two85A3]
  · exact absurd rfl hyz
  · exact absurd rfl hyz
  · rw [Finset.sum_insert (by simp), Finset.sum_singleton]
    simp [char2, stdAddChar_one_zmod_two85A3]
  · rw [Finset.sum_insert (by simp), Finset.sum_singleton]
    simp [char2, stdAddChar_one_zmod_two85A3]
  · exact absurd rfl hyz

/-- Steps 1–5 input proved for the literal shore (`i ≤ b = 1`
forces `i = 1 ∈ {1}`; the mixed zero at e.g. `ξ = (1, 1)` is
genuine, with the q-order marked). -/
theorem noBothUnmarked_exampleQ85A3 :
    ∀ ξ : ZMod (2 ^ 1) × ZMod (3 ^ 1),
      fourier2 ({(0, 0), (1, 0)} :
        Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))) ξ = 0 →
      ∀ i j : ℕ, 1 ≤ i → i ≤ 1 → 1 ≤ j → j ≤ 1 →
      addOrderOf ξ.1 = 2 ^ i → addOrderOf ξ.2 = 3 ^ j →
      i ∈ ({1} : Finset ℕ) ∨ j ∈ (∅ : Finset ℕ) := by
  intro ξ _ i j hi1 hi2 _ _ _ _
  left
  have : i = 1 := by omega
  rw [this]
  exact Finset.mem_singleton_self 1

/-- Bridge genuinely applied, `q = 2`: the mate difference
`(1,0) - (0,0)` has marked q-order (left disjunct, `i = 1`). -/
theorem example_mateDiffOR_Q85A3 :
    (∃ i ∈ ({1} : Finset ℕ),
      addOrderOf ((1 : ZMod (2 ^ 1)) - 0) = 2 ^ i)
      ∨ ∃ j ∈ (∅ : Finset ℕ),
        addOrderOf ((0 : ZMod (3 ^ 1)) - 0) = 3 ^ j :=
  mateDiffOR85A3 (by norm_num) (by norm_num) (by norm_num)
    cmProfile2_exampleQ85A3 noBothUnmarked_exampleQ85A3
    spectralPair2_exampleQ85A3 (0, 0) (by simp) (1, 0) (by simp)
    (by decide)

/-- Pure-zero markedness genuinely applied, `q = 2`:
`fourier2 A (1, 0) = 0` with `addOrderOf 1 = 2^1` gives
`1 ∈ {1}` through `mem_IA_of_pureZero85A3`. -/
theorem example_memIA85A3 : (1 : ℕ) ∈ ({1} : Finset ℕ) :=
  mem_IA_of_pureZero85A3 (by norm_num) (by norm_num) (by norm_num)
    cmProfile2_exampleQ85A3 (i := 1) (ξ₁ := 1) le_rfl le_rfl
    (by simp)
    (fourier2_exampleQ85A3 (1, 0) rfl)

/-- `hP4_85A3` genuinely applied at the literal shore, `q = 2`:
a common complement and reflected exact CM profile for the
mate `{(0,0), (1,0)}` itself. -/
theorem example_hP4_Q85A3 :
    ∃ (D : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))) (IB JB : Finset ℕ),
      Paqbr82D2.TilesWith
          ({(0, 0), (1, 0)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))) D
        ∧ CMProfile2
          ({(0, 0), (1, 0)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1)))
          IB JB
        ∧ ExactPureProfile2
          ({(0, 0), (1, 0)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1)))
          IB JB := by
  obtain ⟨D, IB, JB, h⟩ := hP4_85A3 (q := 2) (r := 3) (b := 1)
    (c := 1) (by norm_num) (by norm_num) (by norm_num)
    {(0, 0), (1, 0)} {1} ∅ cmProfile2_exampleQ85A3
    noBothUnmarked_exampleQ85A3
  exact ⟨D, IB, JB, h _ spectralPair2_exampleQ85A3⟩

/-- Literal shore `{(0,0), (0,1)} ⊆ ZMod (3^1) × ZMod (2^1)`:
Fourier transform vanishes at every frequency with `ξ₂ = 1`. -/
theorem fourier2_exampleR85A3
    (ξ : ZMod (3 ^ 1) × ZMod (2 ^ 1)) (hξ : ξ.2 = 1) :
    fourier2 ({(0, 0), (0, 1)} :
      Finset (ZMod (3 ^ 1) × ZMod (2 ^ 1))) ξ = 0 := by
  rw [fourier2, Finset.sum_insert (by simp), Finset.sum_singleton]
  have h1 : char2 ((0, 0) : ZMod (3 ^ 1) × ZMod (2 ^ 1)) ξ = 1 := by
    simp [char2]
  have h2 : char2 ((0, 1) : ZMod (3 ^ 1) × ZMod (2 ^ 1)) ξ = -1 := by
    simp [char2, hξ, stdAddChar_one_zmod_two85A3]
  rw [h1, h2]
  norm_num

/-- The literal shore is CM with profile `(∅, {1})`, `r = 2`. -/
theorem cmProfile2_exampleR85A3 :
    CMProfile2 (q := 3) (r := 2) (b := 1) (c := 1)
      ({(0, 0), (0, 1)} : Finset (ZMod (3 ^ 1) × ZMod (2 ^ 1)))
      ∅ {1} := by
  refine ⟨Finset.empty_subset _, by decide, by decide, ?_⟩
  intro ξ hξne hq hr
  simp only [Finset.notMem_empty, false_and, exists_false,
    or_false] at hq
  rw [AddMonoid.addOrderOf_eq_one_iff] at hq
  have hξ2 : ξ.2 = 1 := by
    have hcases : ∀ x : ZMod (2 ^ 1), x = 0 ∨ x = 1 := by decide
    rcases hcases ξ.2 with h | h
    · exact absurd (Prod.ext hq h) hξne
    · exact h
  exact fourier2_exampleR85A3 ξ hξ2

/-- The literal shore is a genuine spectral pair with itself. -/
theorem spectralPair2_exampleR85A3 :
    SpectralPair2 (q := 3) (r := 2) (b := 1) (c := 1)
      ({(0, 0), (0, 1)} : Finset (ZMod (3 ^ 1) × ZMod (2 ^ 1)))
      ({(0, 0), (0, 1)} : Finset (ZMod (3 ^ 1) × ZMod (2 ^ 1))) := by
  refine ⟨rfl, ?_, ?_⟩ <;> intro y hy z hz hyz <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy hz <;>
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
  · exact absurd rfl hyz
  · rw [Finset.sum_insert (by simp), Finset.sum_singleton]
    simp [char2, stdAddChar_one_zmod_two85A3]
  · rw [Finset.sum_insert (by simp), Finset.sum_singleton]
    simp [char2, stdAddChar_one_zmod_two85A3]
  · exact absurd rfl hyz
  · exact absurd rfl hyz
  · rw [Finset.sum_insert (by simp), Finset.sum_singleton]
    simp [char2, stdAddChar_one_zmod_two85A3]
  · rw [Finset.sum_insert (by simp), Finset.sum_singleton]
    simp [char2, stdAddChar_one_zmod_two85A3]
  · exact absurd rfl hyz

/-- Steps 1–5 input proved for the literal shore (`j ≤ c = 1`
forces `j = 1 ∈ {1}`). -/
theorem noBothUnmarked_exampleR85A3 :
    ∀ ξ : ZMod (3 ^ 1) × ZMod (2 ^ 1),
      fourier2 ({(0, 0), (0, 1)} :
        Finset (ZMod (3 ^ 1) × ZMod (2 ^ 1))) ξ = 0 →
      ∀ i j : ℕ, 1 ≤ i → i ≤ 1 → 1 ≤ j → j ≤ 1 →
      addOrderOf ξ.1 = 3 ^ i → addOrderOf ξ.2 = 2 ^ j →
      i ∈ (∅ : Finset ℕ) ∨ j ∈ ({1} : Finset ℕ) := by
  intro ξ _ i j _ _ hj1 hj2 _ _
  right
  have : j = 1 := by omega
  rw [this]
  exact Finset.mem_singleton_self 1

/-- Bridge genuinely applied, `r = 2`: the mate difference
`(0,1) - (0,0)` has marked r-order (right disjunct, `j = 1`). -/
theorem example_mateDiffOR_R85A3 :
    (∃ i ∈ (∅ : Finset ℕ),
      addOrderOf ((0 : ZMod (3 ^ 1)) - 0) = 3 ^ i)
      ∨ ∃ j ∈ ({1} : Finset ℕ),
        addOrderOf ((1 : ZMod (2 ^ 1)) - 0) = 2 ^ j :=
  mateDiffOR85A3 (by norm_num) (by norm_num) (by norm_num)
    cmProfile2_exampleR85A3 noBothUnmarked_exampleR85A3
    spectralPair2_exampleR85A3 (0, 0) (by simp) (0, 1) (by simp)
    (by decide)

/-- Pure-zero markedness genuinely applied, `r = 2`:
`fourier2 A (0, 1) = 0` with `addOrderOf 1 = 2^1` gives
`1 ∈ {1}` through `mem_JA_of_pureZero85A3`. -/
theorem example_memJA85A3 : (1 : ℕ) ∈ ({1} : Finset ℕ) :=
  mem_JA_of_pureZero85A3 (by norm_num) (by norm_num) (by norm_num)
    cmProfile2_exampleR85A3 (j := 1) (ξ₂ := 1) le_rfl le_rfl
    (by simp)
    (fourier2_exampleR85A3 (0, 1) rfl)

/-- `hP4_85A3` genuinely applied at the literal shore, `r = 2`. -/
theorem example_hP4_R85A3 :
    ∃ (D : Finset (ZMod (3 ^ 1) × ZMod (2 ^ 1))) (IB JB : Finset ℕ),
      Paqbr82D2.TilesWith
          ({(0, 0), (0, 1)} : Finset (ZMod (3 ^ 1) × ZMod (2 ^ 1))) D
        ∧ CMProfile2
          ({(0, 0), (0, 1)} : Finset (ZMod (3 ^ 1) × ZMod (2 ^ 1)))
          IB JB
        ∧ ExactPureProfile2
          ({(0, 0), (0, 1)} : Finset (ZMod (3 ^ 1) × ZMod (2 ^ 1)))
          IB JB := by
  obtain ⟨D, IB, JB, h⟩ := hP4_85A3 (q := 3) (r := 2) (b := 1)
    (c := 1) (by norm_num) (by norm_num) (by norm_num)
    {(0, 0), (0, 1)} ∅ {1} cmProfile2_exampleR85A3
    noBothUnmarked_exampleR85A3
  exact ⟨D, IB, JB, h _ spectralPair2_exampleR85A3⟩

#check @star_char2_mul_char2_85A3
#check @fourier2_diff_eq_zero85A3
#check @exists_le_addOrderOf_eq_pow85A3
#check @pow_dvd_card_of_pureZeroAt85A3
#check @mem_IA_of_pureZero85A3
#check @mem_JA_of_pureZero85A3
#check @mateDiffOR85A3
#check @hP4_85A3
#check @hP4_of_noBothUnmarkedMixed85A3
#check @p6_forward_85A3
#check @example_mateDiffOR_Q85A3
#check @example_mateDiffOR_R85A3
#check @example_hP4_Q85A3
#check @example_hP4_R85A3

#print axioms star_char2_mul_self85A3
#print axioms char2_add_right85A3
#print axioms star_char2_mul_char2_85A3
#print axioms fourier2_diff_eq_zero85A3
#print axioms exists_le_addOrderOf_eq_pow85A3
#print axioms isPrimitiveRoot_stdAddChar_of_addOrderOf85A3
#print axioms sum_stdAddChar_pow_fst_val85A3
#print axioms sum_stdAddChar_pow_snd_val85A3
#print axioms pow_dvd_card_of_pureZeroAt85A3
#print axioms mem_IA_of_pureZero85A3
#print axioms mem_JA_of_pureZero85A3
#print axioms mateDiffOR85A3
#print axioms hP4_85A3
#print axioms hP4_of_noBothUnmarkedMixed85A3
#print axioms p6_forward_85A3
#print axioms example_mateDiffOR_Q85A3
#print axioms example_mateDiffOR_R85A3
#print axioms example_memIA85A3
#print axioms example_memJA85A3
#print axioms example_hP4_Q85A3
#print axioms example_hP4_R85A3

end Paqbr85A3
