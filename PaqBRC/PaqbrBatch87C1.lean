module

public import Mathlib
public import PaqBRC.PaqbrBatch86C1
public import PaqBRC.PaqbrBatch86C2

@[expose] public section

/-!
# Batch87 C1: Song–Wang §4 row compression, first half

Source: Song–Wang, arXiv:2611.38476v1, §4.1–4.3 and input (1.4)
(§1.2).  Product (CRT dual) coordinates throughout:
`G = ZMod (p^a) × ZMod (q^b)`, points `x = (x_p, x_q)`,
frequencies `y = (y_p, y_q)`, character
`Paqbr83C3.char2 x y = ζ_{p^a}^{x_p y_p} ζ_{q^b}^{x_q y_q}`
(paper §4.1, display after Lemma 4.1).  In these coordinates the
cyclic shifts of the paper are `N/q ↦ (0, q^{b-1})` and
`N/p^k ↦ (p^{a-k}, 0)`, a complete `q`-cycle is
`{(y_p, y_q + j q^{b-1}) : j < q}`, and the mask zeros of (1.4)
read, at the chosen primitive representatives,

* `A[p^j] = 0`  as `fourier2 A (p^{a-j}, 0) = 0`,
* `B[N/p^h] = 0` as `fourier2 B (p^h, 1) = 0`,
* `A[p^K q] = 0` as `fourier2 A (p^{a-K}, q^{b-1}) = 0`,

with all other primitive representatives reached by the unit
invariance `Paqbr85D2.fourier2_unit_mul_eq_zero85D2`.  The input
hypotheses of the assembled theorem are exactly the §1.2(i)(ii)
properties plus (1.4), stated explicitly; no supply `Prop` is
introduced and `hTwoPrimary'` / PAQBR is **not** claimed.

What is proved here (unconditional given those explicit inputs):
spectral matrix and row/column classes; removal of complete
`q`-cycles and residual periodicity (Lemma 4.1); row-class counts
(4.2); commutation of the column projection `Π_D`,
`D = S ∩ D_{v,u}`, with the row-class diagonal projections and
the compression identity `K_X K_X' = K_{X∩X'}` (Lemma 4.2);
cycle representatives and Fourier-cycle DFT concentration /
representative-row normalisation (§4.3, Lemma 4.3 entry formula).
-/

namespace Paqbr87C1

open Finset Matrix Polynomial

variable {p q a b k : ℕ}

/-- The shift generating a complete `q`-cycle in dual coordinates:
paper `N/q ↦ (0, q^{b-1})`. -/
def shiftQ87C1 (q b : ℕ) : ZMod (p ^ a) × ZMod (q ^ b) :=
  (0, ((q ^ (b - 1) : ℕ) : ZMod (q ^ b)))

/-- The periodicity shift of Lemma 4.1: paper `N/p^k ↦ (p^{a-k}, 0)`. -/
def shiftP87C1 (p a k : ℕ) : ZMod (p ^ a) × ZMod (q ^ b) :=
  (((p ^ (a - k) : ℕ) : ZMod (p ^ a)), 0)

/-- Complete `q`-cycle through `y` (§4.1): `{(y_p, y_q + j q^{b-1})}`. -/
def qCycle87C1 (q b : ℕ) (y : ZMod (p ^ a) × ZMod (q ^ b)) :
    Finset (ZMod (p ^ a) × ZMod (q ^ b)) :=
  (Finset.range q).image (fun j => y + j • shiftQ87C1 (p := p) (a := a) q b)

/-- Complete `p`-cycle through `y`: `{(y_p + i p^{a-1}, y_q)}`. -/
def pCycle87C1 (p a : ℕ) (y : ZMod (p ^ a) × ZMod (q ^ b)) :
    Finset (ZMod (p ^ a) × ZMod (q ^ b)) :=
  (Finset.range p).image
    (fun i => y + i • shiftP87C1 (q := q) (b := b) p a 1)

/-- `S` of §4.1: union of the complete `q`-cycles contained in `B`,
as the set of points of `B` whose whole `q`-cycle lies in `B`. -/
def completeQ87C1 (q b : ℕ) (B : Finset (ZMod (p ^ a) × ZMod (q ^ b))) :
    Finset (ZMod (p ^ a) × ZMod (q ^ b)) :=
  B.filter (fun y => qCycle87C1 (p := p) (a := a) q b y ⊆ B)

/-- `R₀ = B ∖ S` of §4.1: residual after removing complete
`q`-cycles. -/
def residual87C1 (q b : ℕ) (B : Finset (ZMod (p ^ a) × ZMod (q ^ b))) :
    Finset (ZMod (p ^ a) × ZMod (q ^ b)) :=
  B \ completeQ87C1 (p := p) (a := a) q b B

/-- Row class `C_{v,ε} = {x ∈ A : x_p ≡ ε (mod p^v)}` (§4.2). -/
def rowClassP87C1 (p v ε : ℕ) (A : Finset (ZMod (p ^ a) × ZMod (q ^ b))) :
    Finset (ZMod (p ^ a) × ZMod (q ^ b)) :=
  A.filter (fun x => x.1.val % p ^ v = ε)

/-- Row class `A_α = {x ∈ A : x_q ≡ α (mod q)}` (§4.2). -/
def rowClassQ87C1 (q α : ℕ) (A : Finset (ZMod (p ^ a) × ZMod (q ^ b))) :
    Finset (ZMod (p ^ a) × ZMod (q ^ b)) :=
  A.filter (fun x => x.2.val % q = α)

/-- Row class `X_{v,ε,α} = C_{v,ε} ∩ A_α` (§4.2). -/
def rowClass87C1 (p q v ε α : ℕ)
    (A : Finset (ZMod (p ^ a) × ZMod (q ^ b))) :
    Finset (ZMod (p ^ a) × ZMod (q ^ b)) :=
  A.filter (fun x => x.1.val % p ^ v = ε ∧ x.2.val % q = α)

/-- Column class `D_{v,u} = {y ∈ B : y_p ≡ u (mod p^{a-v})}` (§4.2). -/
def colClass87C1 (p a v u : ℕ)
    (B : Finset (ZMod (p ^ a) × ZMod (q ^ b))) :
    Finset (ZMod (p ^ a) × ZMod (q ^ b)) :=
  B.filter (fun y => y.1.val % p ^ (a - v) = u)

/-- Spectral matrix `U_{x,y} = |A|^{-1/2} χ_y(x)`, `x ∈ A`, `y ∈ B`
(paper §4.1). -/
noncomputable def specMat87C1 [NeZero (p ^ a)] [NeZero (q ^ b)]
    (A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))) :
    Matrix A B ℂ :=
  fun x y => ((Real.sqrt A.card : ℂ))⁻¹ * Paqbr83C3.char2 x.val y.val

/-- Column projection `Π_T` on `ℂ^A` (paper (4.3)):
`(Π_T)_{x,x'} = |A|^{-1} ∑_{y ∈ T} χ_y(x - x')`. -/
noncomputable def colProj87C1 [NeZero (p ^ a)] [NeZero (q ^ b)]
    (A T : Finset (ZMod (p ^ a) × ZMod (q ^ b))) :
    Matrix A A ℂ :=
  fun x x' => (A.card : ℂ)⁻¹ *
    ∑ y ∈ T, Paqbr83C3.char2 (x.val - x'.val) y

/-- Diagonal coordinate projection `E_X` on `ℂ^A` (§4.2). -/
noncomputable def diagProj87C1 (A X : Finset (ZMod (p ^ a) × ZMod (q ^ b))) :
    Matrix A A ℂ :=
  fun x x' => if x = x' ∧ x.val ∈ X then 1 else 0

/-- Compression `K_X = U_D^* E_X U_D` on `ℂ^D` (Lemma 4.2), where
`U_D` is the submatrix of the spectral matrix with columns in `D`. -/
noncomputable def compress87C1 [NeZero (p ^ a)] [NeZero (q ^ b)]
    (A _B D X : Finset (ZMod (p ^ a) × ZMod (q ^ b))) :
    Matrix D D ℂ :=
  (specMat87C1 A D)ᴴ * diagProj87C1 A X * specMat87C1 A D

/-! ## Shifts, cycles, `S` and `R₀` basics -/

theorem q_nsmul_shiftQ87C1 (_hq : q.Prime) (hb : 1 ≤ b) :
    q • shiftQ87C1 (p := p) (a := a) q b = 0 := by
  unfold shiftQ87C1
  ext <;> simp [nsmul_eq_mul]
  have h : q * q ^ (b - 1) = q ^ b := by
    rw [← pow_succ', Nat.sub_add_cancel hb]
  rw [← Nat.cast_pow, ← Nat.cast_mul, h]
  simp

theorem nsmul_shiftQ_mod87C1 (hq : q.Prime) (hb : 1 ≤ b) (n : ℕ) :
    n • shiftQ87C1 (p := p) (a := a) q b
      = (n % q) • shiftQ87C1 (p := p) (a := a) q b := by
  conv_lhs => rw [← Nat.div_add_mod n q]
  rw [add_nsmul, mul_nsmul, q_nsmul_shiftQ87C1 hq hb, smul_zero,
    zero_add]

theorem pow_nsmul_shiftP87C1 (_hp : p.Prime) (hk : k ≤ a) :
    p ^ k • shiftP87C1 (q := q) (b := b) p a k = 0 := by
  unfold shiftP87C1
  ext <;> simp [nsmul_eq_mul]
  have h : p ^ k * p ^ (a - k) = p ^ a := by
    rw [← pow_add, Nat.add_sub_cancel' hk]
  rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul, h]
  simp

theorem mem_qCycle87C1 {y z : ZMod (p ^ a) × ZMod (q ^ b)} :
    z ∈ qCycle87C1 (p := p) (a := a) q b y ↔
      ∃ j < q, z = y + j • shiftQ87C1 (p := p) (a := a) q b := by
  simp only [qCycle87C1, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, rfl⟩

theorem self_mem_qCycle87C1 (hq : q.Prime)
    (y : ZMod (p ^ a) × ZMod (q ^ b)) :
    y ∈ qCycle87C1 (p := p) (a := a) q b y := by
  rw [mem_qCycle87C1]
  exact ⟨0, hq.pos, by simp⟩

theorem mem_completeQ87C1 {B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    {y : ZMod (p ^ a) × ZMod (q ^ b)} :
    y ∈ completeQ87C1 (p := p) (a := a) q b B ↔
      y ∈ B ∧ qCycle87C1 (p := p) (a := a) q b y ⊆ B := by
  simp [completeQ87C1]

theorem completeQ_subset87C1 {B : Finset (ZMod (p ^ a) × ZMod (q ^ b))} :
    completeQ87C1 (p := p) (a := a) q b B ⊆ B :=
  Finset.filter_subset _ _

theorem mem_residual87C1 {B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    {y : ZMod (p ^ a) × ZMod (q ^ b)} :
    y ∈ residual87C1 (p := p) (a := a) q b B ↔
      y ∈ B ∧ ¬ qCycle87C1 (p := p) (a := a) q b y ⊆ B := by
  simp [residual87C1, mem_completeQ87C1]
  tauto

/-- `R₀` contains no complete `q`-cycle (§4.1): every point of `R₀`
has a missing point in its `q`-cycle. -/
theorem exists_missing_of_mem_residual87C1
    {B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    {y : ZMod (p ^ a) × ZMod (q ^ b)}
    (hy : y ∈ residual87C1 (p := p) (a := a) q b B) :
    ∃ j < q, y + j • shiftQ87C1 (p := p) (a := a) q b ∉ B := by
  rw [mem_residual87C1] at hy
  by_contra hcon
  apply hy.2
  intro z hz
  rw [mem_qCycle87C1] at hz
  obtain ⟨j, hj, rfl⟩ := hz
  by_contra hzB
  exact hcon ⟨j, hj, hzB⟩

/-- Characterisation of `S` by the whole cycle, used for shift
invariance. -/
theorem mem_completeQ_iff_forall87C1 (hq : q.Prime)
    {B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    {y : ZMod (p ^ a) × ZMod (q ^ b)} :
    y ∈ completeQ87C1 (p := p) (a := a) q b B ↔
      ∀ j < q, y + j • shiftQ87C1 (p := p) (a := a) q b ∈ B := by
  rw [mem_completeQ87C1]
  constructor
  · rintro ⟨-, hsub⟩ j hj
    apply hsub
    rw [mem_qCycle87C1]
    exact ⟨j, hj, rfl⟩
  · intro h
    refine ⟨?_, ?_⟩
    · simpa using h 0 hq.pos
    · intro z hz
      rw [mem_qCycle87C1] at hz
      obtain ⟨j, hj, rfl⟩ := hz
      exact h j hj

/-- `S` is invariant under the `q`-cycle shift. -/
theorem mem_completeQ_add_shiftQ87C1 (hq : q.Prime) (hb : 1 ≤ b)
    {B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    {y : ZMod (p ^ a) × ZMod (q ^ b)} :
    y + shiftQ87C1 (p := p) (a := a) q b
        ∈ completeQ87C1 (p := p) (a := a) q b B ↔
      y ∈ completeQ87C1 (p := p) (a := a) q b B := by
  rw [mem_completeQ_iff_forall87C1 hq, mem_completeQ_iff_forall87C1 hq]
  constructor
  · intro h j hj
    by_cases hj0 : j = 0
    · subst hj0
      have hq1 := h (q - 1) (by have := hq.two_le; omega)
      have heq : y + shiftQ87C1 (p := p) (a := a) q b
            + (q - 1) • shiftQ87C1 (p := p) (a := a) q b = y := by
        rw [add_assoc, add_comm (shiftQ87C1 (p := p) (a := a) q b),
          ← succ_nsmul, Nat.sub_add_cancel hq.pos,
          q_nsmul_shiftQ87C1 hq hb, add_zero]
      rw [heq] at hq1
      simpa using hq1
    · have := h (j - 1) (by omega)
      have heq : y + shiftQ87C1 (p := p) (a := a) q b
            + (j - 1) • shiftQ87C1 (p := p) (a := a) q b
          = y + j • shiftQ87C1 (p := p) (a := a) q b := by
        rw [add_assoc, add_comm (shiftQ87C1 (p := p) (a := a) q b),
          ← succ_nsmul, Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)]
      rwa [heq] at this
  · intro h j hj
    have := h ((j + 1) % q) (Nat.mod_lt _ hq.pos)
    have heq : y + ((j + 1) % q) • shiftQ87C1 (p := p) (a := a) q b
        = y + shiftQ87C1 (p := p) (a := a) q b
            + j • shiftQ87C1 (p := p) (a := a) q b := by
      rw [← nsmul_shiftQ_mod87C1 hq hb (j + 1), succ_nsmul]
      abel
    rwa [heq] at this

/-! ## Character phase formulas -/

theorem stdAddChar_mul_natCast87C1 {N : ℕ} [NeZero N]
    (d : ZMod N) (m : ℕ) :
    ZMod.stdAddChar (d * (m : ZMod N))
      = (ZMod.stdAddChar (1 : ZMod N)) ^ (d.val * m) := by
  have h : d * (m : ZMod N) = ((d.val * m : ℕ) : ZMod N) := by
    nth_rewrite 1 [← ZMod.natCast_zmod_val d]
    rw [← Nat.cast_mul]
  rw [h, Paqbr84C1.stdAddChar_natCast]

theorem char2_shiftQ87C1 [NeZero (p ^ a)] [NeZero (q ^ b)]
    (ξ : ZMod (p ^ a) × ZMod (q ^ b)) :
    Paqbr83C3.char2 (shiftQ87C1 (p := p) (a := a) q b) ξ
      = (ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ (q ^ (b - 1) * ξ.2.val) := by
  unfold shiftQ87C1 Paqbr83C3.char2
  simp only [zero_mul, AddChar.map_zero_eq_one, one_mul]
  rw [mul_comm, stdAddChar_mul_natCast87C1]
  congr 1
  ring

theorem char2_shiftP87C1 [NeZero (p ^ a)] [NeZero (q ^ b)]
    (ξ : ZMod (p ^ a) × ZMod (q ^ b)) :
    Paqbr83C3.char2 (shiftP87C1 (q := q) (b := b) p a k) ξ
      = (ZMod.stdAddChar (1 : ZMod (p ^ a))) ^ (p ^ (a - k) * ξ.1.val) := by
  unfold shiftP87C1 Paqbr83C3.char2
  simp only [zero_mul, AddChar.map_zero_eq_one, mul_one]
  rw [mul_comm, stdAddChar_mul_natCast87C1]
  congr 1
  ring

/-- `ζ_{q^b}^{q^{b-1}}` is a primitive `q`-th root. -/
theorem isPrimitiveRoot_stdAddChar_pow_pred87C1 (hq : q.Prime)
    (hb : 1 ≤ b) [NeZero (q ^ b)] :
    IsPrimitiveRoot
      ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ (q ^ (b - 1))) q := by
  apply IsPrimitiveRoot.pow (pow_pos hq.pos b)
    Paqbr84C1.isPrimitiveRoot_stdAddChar_one
  have hb' : b = (b - 1) + 1 := by omega
  conv_lhs => rw [hb']
  rw [pow_succ']
  ring

/-- `ζ_{p^a}^{p^{a-k}}` is a primitive `p^k`-th root (`k ≤ a`). -/
theorem isPrimitiveRoot_stdAddChar_pow_sub87C1 (hp : p.Prime)
    (hk : k ≤ a) [NeZero (p ^ a)] :
    IsPrimitiveRoot
      ((ZMod.stdAddChar (1 : ZMod (p ^ a))) ^ (p ^ (a - k))) (p ^ k) := by
  apply IsPrimitiveRoot.pow (pow_pos hp.pos a)
    Paqbr84C1.isPrimitiveRoot_stdAddChar_one
  rw [← pow_add, Nat.sub_add_cancel hk]

theorem char2_shiftQ_ne_one87C1 (hq : q.Prime) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {ξ : ZMod (p ^ a) × ZMod (q ^ b)} (hξ : ¬ q ∣ ξ.2.val) :
    Paqbr83C3.char2 (shiftQ87C1 (p := p) (a := a) q b) ξ ≠ 1 := by
  rw [char2_shiftQ87C1, pow_mul]
  intro h1
  apply hξ
  have hprim := isPrimitiveRoot_stdAddChar_pow_pred87C1 (q := q) hq hb
  have hdvd := (hprim.pow_eq_one_iff_dvd ξ.2.val).mp h1
  exact hdvd

theorem char2_shiftP_ne_one87C1 (hp : p.Prime) (hk : k ≤ a)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {ξ : ZMod (p ^ a) × ZMod (q ^ b)} (hξ : ¬ p ^ k ∣ ξ.1.val) :
    Paqbr83C3.char2 (shiftP87C1 (q := q) (b := b) p a k) ξ ≠ 1 := by
  rw [char2_shiftP87C1, pow_mul]
  intro h1
  apply hξ
  have hprim := isPrimitiveRoot_stdAddChar_pow_sub87C1 (p := p) hp hk
  exact (hprim.pow_eq_one_iff_dvd ξ.1.val).mp h1

/-! ## Fourier vanishing from shift invariance; residual zeros -/

/-- If `T` is invariant under translation by `τ` and
`χ_ξ(τ) ≠ 1`, then `fourier2 T ξ = 0` (cycle vanishing, §4.1). -/
theorem fourier2_eq_zero_of_invariant87C1 [NeZero (p ^ a)] [NeZero (q ^ b)]
    {T : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    {τ ξ : ZMod (p ^ a) × ZMod (q ^ b)}
    (hinv : ∀ y, y ∈ T ↔ y + τ ∈ T)
    (hχ : Paqbr83C3.char2 τ ξ ≠ 1) :
    Paqbr83C3.fourier2 T ξ = 0 := by
  have himage : T.image (· + τ) = T := by
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hinv z).mp hz
    · intro hy
      exact ⟨y - τ, by
        have := (hinv (y - τ)).mpr (by simpa using hy)
        exact this, by abel⟩
  have hsum : Paqbr83C3.fourier2 T ξ
      = Paqbr83C3.char2 τ ξ * Paqbr83C3.fourier2 T ξ := by
    unfold Paqbr83C3.fourier2
    conv_lhs => rw [← himage]
    rw [Finset.sum_image (fun x _ y _ h => by
      have := congrArg (· - τ) h
      simpa using this)]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [Paqbr86C1.char2_add_left86C1]
    ring
  have h1 : (1 - Paqbr83C3.char2 τ ξ) * Paqbr83C3.fourier2 T ξ = 0 := by
    linear_combination hsum
  exact (mul_eq_zero.mp h1).resolve_left
    (sub_ne_zero.mpr (Ne.symm hχ))

/-- `S[N_h] = 0` in product form: the complete-cycle part vanishes
at every frequency whose second coordinate is prime to `q`. -/
theorem fourier2_completeQ_eq_zero87C1 (hq : q.Prime) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    (B : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    {ξ : ZMod (p ^ a) × ZMod (q ^ b)} (hξ : ¬ q ∣ ξ.2.val) :
    Paqbr83C3.fourier2 (completeQ87C1 (p := p) (a := a) q b B) ξ = 0 := by
  apply fourier2_eq_zero_of_invariant87C1 _ (char2_shiftQ_ne_one87C1 hq hb hξ)
  intro y
  exact (mem_completeQ_add_shiftQ87C1 hq hb).symm

/-- Residual zeros `R₀[N_h] = B[N_h] - S[N_h] = 0` (§4.1, display
after Lemma 4.1 statement), at frequencies prime to `q` in the
second coordinate where `B` vanishes. -/
theorem fourier2_residual_eq_zero87C1 (hq : q.Prime) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    (B : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    {ξ : ZMod (p ^ a) × ZMod (q ^ b)} (hξ : ¬ q ∣ ξ.2.val)
    (hB : Paqbr83C3.fourier2 B ξ = 0) :
    Paqbr83C3.fourier2 (residual87C1 (p := p) (a := a) q b B) ξ = 0 := by
  have hsplit : Paqbr83C3.fourier2 B ξ
      = Paqbr83C3.fourier2 (completeQ87C1 (p := p) (a := a) q b B) ξ
        + Paqbr83C3.fourier2 (residual87C1 (p := p) (a := a) q b B) ξ := by
    unfold Paqbr83C3.fourier2 residual87C1
    rw [← Finset.sum_sdiff completeQ_subset87C1]
    rw [add_comm]
  rw [hB, fourier2_completeQ_eq_zero87C1 hq hb B hξ, zero_add] at hsplit
  exact hsplit.symm

/-! ## Geometric sums and the additive-table rectangle -/

theorem geom_sum_eq_zero_of_ne_one87C1 {z : ℂ} {n : ℕ}
    (hz : z ≠ 1) (hzn : z ^ n = 1) :
    ∑ t ∈ Finset.range n, z ^ t = 0 := by
  have h := geom_sum_mul z n
  rw [hzn, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hz)

/-- Coefficient constancy from DFT vanishing at all nonzero
frequencies, general modulus `n ≥ 2` (generalises
`Paqbr85D2.coeff_eq_of_forall_prim_pow_sum_eq_zero85D2` from prime
to prime-power modulus, needed for the `p^k × q` table). -/
theorem coeff_const_of_dft_zero87C1 {n : ℕ} (hn : 2 ≤ n)
    {ω : ℂ} (hω : IsPrimitiveRoot ω n) (c : ℕ → ℂ)
    (h : ∀ a : ℕ, 1 ≤ a → a < n →
      ∑ j ∈ Finset.range n, c j * ω ^ (a * j) = 0)
    {j j' : ℕ} (hj : j < n) (hj' : j' < n) : c j = c j' := by
  classical
  set P : ℂ[X] := ∑ j ∈ Finset.range n, monomial j (c j) with hPdef
  set G : ℂ[X] := ∑ i ∈ Finset.range n, X ^ i with hGdef
  have hPcoeff : ∀ m : ℕ, P.coeff m = if m < n then c m else 0 := by
    intro m
    rw [hPdef, finsetSum_coeff]
    by_cases hm : m < n
    · rw [ite_eq_left hm, Finset.sum_eq_single m]
      · simp
      · intro u _ hun
        rw [coeff_monomial, ite_eq_right hun]
      · intro hnot
        exact absurd (Finset.mem_range.mpr hm) hnot
    · rw [ite_eq_right hm]
      apply Finset.sum_eq_zero
      intro u hu
      rw [Finset.mem_range] at hu
      simp [coeff_monomial, show u ≠ m by omega]
  have hGcoeff : ∀ m : ℕ, G.coeff m = if m < n then 1 else 0 := by
    intro m
    rw [hGdef, finsetSum_coeff]
    by_cases hm : m < n
    · rw [ite_eq_left hm, Finset.sum_eq_single m]
      · simp
      · intro u _ hun
        simp [coeff_X_pow, Ne.symm hun]
      · intro hnot
        exact absurd (Finset.mem_range.mpr hm) hnot
    · rw [ite_eq_right hm]
      apply Finset.sum_eq_zero
      intro u hu
      rw [Finset.mem_range] at hu
      simp [coeff_X_pow, show m ≠ u by omega]
  set P' : ℂ[X] := P - C (c (n - 1)) * G with hP'def
  have hP'coeff : ∀ m : ℕ, m < n → P'.coeff m = c m - c (n - 1) := by
    intro m hm
    rw [hP'def, coeff_sub, coeff_C_mul, hPcoeff, hGcoeff,
      ite_eq_left hm, ite_eq_left hm, mul_one]
  have hP'0 : P' = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P'
      (f := fun i : Fin (n - 1) => ω ^ (i.val + 1))
    · intro i i' hii'
      have h1 : i.val + 1 < n := by
        have := i.isLt; omega
      have h2 : i'.val + 1 < n := by
        have := i'.isLt; omega
      have := hω.pow_inj h1 h2 hii'
      exact Fin.ext (by omega)
    · intro i
      have ha1 : 1 ≤ i.val + 1 := by omega
      have ha2 : i.val + 1 < n := by
        have := i.isLt; omega
      have hevP : P.eval (ω ^ (i.val + 1)) = 0 := by
        rw [hPdef, eval_finsetSum]
        rw [← h (i.val + 1) ha1 ha2]
        apply Finset.sum_congr rfl
        intro j _
        simp [eval_monomial, ← pow_mul, mul_comm]
      have hevG : G.eval (ω ^ (i.val + 1)) = 0 := by
        rw [hGdef, eval_finsetSum]
        simp only [eval_pow, eval_X]
        apply geom_sum_eq_zero_of_ne_one87C1
        · intro h1
          have hdvd := (hω.pow_eq_one_iff_dvd (i.val + 1)).mp h1
          have := Nat.le_of_dvd (by omega) hdvd
          omega
        · rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
      rw [hP'def, eval_sub, eval_mul, eval_C, hevP, hevG,
        mul_zero, sub_zero]
    · rw [Fintype.card_fin]
      rw [Nat.lt_iff_le_pred (by omega : 0 < n - 1),
        natDegree_le_iff_coeff_eq_zero]
      intro m hm
      by_cases hmn : m < n
      · have hm' : m = n - 1 := by omega
        rw [hP'coeff m hmn, hm', sub_self]
      · rw [hP'def, coeff_sub, coeff_C_mul, hPcoeff, hGcoeff,
          ite_eq_right hmn, ite_eq_right hmn, mul_zero, sub_zero]
  have e1 : c j - c (n - 1) = 0 := by
    have := congrArg (fun p : ℂ[X] => p.coeff j) hP'0
    rw [hP'coeff j hj] at this
    simpa using this
  have e2 : c j' - c (n - 1) = 0 := by
    have := congrArg (fun p : ℂ[X] => p.coeff j') hP'0
    rw [hP'coeff j' hj'] at this
    simpa using this
  have : c j = c (n - 1) := sub_eq_zero.mp e1
  rw [this, sub_eq_zero.mp e2]

/-- Additive rectangle for an `N × Q` table (`N, Q ≥ 2`) whose
phase sums vanish at all `(ω^α, η^β)`, `1 ≤ α < N`, `1 ≤ β < Q`:
the `m_{ij} = a_i + b_j` step of Lemma 4.1's proof, in rectangle
form. -/
theorem rectangle87C1 {N Q : ℕ} (hN : 2 ≤ N) (hQ : 2 ≤ Q)
    {ω η : ℂ} (hω : IsPrimitiveRoot ω N) (hη : IsPrimitiveRoot η Q)
    (m : ℕ → ℕ → ℕ)
    (h : ∀ α β : ℕ, 1 ≤ α → α < N → 1 ≤ β → β < Q →
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range Q,
        (m i j : ℂ) * ω ^ (α * i) * η ^ (β * j) = 0)
    {i i' j j' : ℕ} (hi : i < N) (hi' : i' < N)
    (hj : j < Q) (hj' : j' < Q) :
    m i j + m i' j' = m i j' + m i' j := by
  classical
  have hrow : ∀ β : ℕ, 1 ≤ β → β < Q →
      (∑ j0 ∈ Finset.range Q, (m i j0 : ℂ) * η ^ (β * j0))
        = ∑ j0 ∈ Finset.range Q, (m i' j0 : ℂ) * η ^ (β * j0) := by
    intro β hβ1 hβ2
    apply coeff_const_of_dft_zero87C1 hN hω
      (fun i0 => ∑ j0 ∈ Finset.range Q, (m i0 j0 : ℂ) * η ^ (β * j0))
      _ hi hi'
    intro α hα1 hα2
    rw [← h α β hα1 hα2 hβ1 hβ2]
    apply Finset.sum_congr rfl
    intro i0 _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j0 _
    ring
  have hdiff : (m i j : ℂ) - m i' j = (m i j' : ℂ) - m i' j' := by
    apply coeff_const_of_dft_zero87C1 hQ hη
      (fun j0 => (m i j0 : ℂ) - m i' j0) _ hj hj'
    intro β hβ1 hβ2
    have h1 := hrow β hβ1 hβ2
    rw [← sub_eq_zero] at h1
    rw [← h1, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j0 _
    ring
  have hcast : ((m i j + m i' j' : ℕ) : ℂ)
      = ((m i j' + m i' j : ℕ) : ℂ) := by
    push_cast
    linear_combination hdiff
  exact_mod_cast hcast


/-! ## Lemma 4.1: residual periodicity via the `p^k × q` table

The paper's one-step argument (equation (4.1), `m_{ij} = a_i + b_j`,
row minima) is run here directly at level `k`: for a base point
`x`, the table `m_{ij} = 1_{R₀}(x + i·(p^{a-k},0) + j·(0,q^{b-1}))`
has vanishing phase sums at every `(α, β)`, `1 ≤ α < p^k`,
`1 ≤ β < q`, by averaging the residual zeros `R₀[N_h] = 0`
(`h < k`, from (1.4)) over the annihilator of the grid subgroup —
every averaged frequency `(α + p^k t, β + q s)` is a unit scaling
of `(p^h, 1)` for `h = v_p(α) < k`.  Hence the table is additive,
each row has a zero since `R₀` contains no complete `q`-cycle,
and `m_{0j} = m_{1j}`: `R₀` is invariant under `(p^{a-k}, 0)`,
i.e. `R₀ + N/p^k = R₀`. -/

theorem char2_sub_left87C1 [NeZero (p ^ a)] [NeZero (q ^ b)]
    (y x ξ : ZMod (p ^ a) × ZMod (q ^ b)) :
    Paqbr83C3.char2 (y - x) ξ
      = Paqbr83C3.char2 y ξ * star (Paqbr83C3.char2 x ξ) := by
  have h : Paqbr83C3.char2 (y - x) ξ * Paqbr83C3.char2 x ξ
      = Paqbr83C3.char2 y ξ := by
    rw [← Paqbr86C1.char2_add_left86C1, sub_add_cancel]
  calc Paqbr83C3.char2 (y - x) ξ
      = Paqbr83C3.char2 (y - x) ξ
          * (star (Paqbr83C3.char2 x ξ) * Paqbr83C3.char2 x ξ) := by
        rw [Paqbr86C1.star_mul_self_char2_86C1, mul_one]
    _ = Paqbr83C3.char2 y ξ * star (Paqbr83C3.char2 x ξ) := by
        rw [← mul_assoc, mul_comm (Paqbr83C3.char2 (y - x) ξ)
          (star (Paqbr83C3.char2 x ξ)), mul_assoc, h]
        ring

theorem char2_natCast_freq87C1 [NeZero (p ^ a)] [NeZero (q ^ b)]
    (d : ZMod (p ^ a) × ZMod (q ^ b)) (u v : ℕ) :
    Paqbr83C3.char2 d (((u : ℕ) : ZMod (p ^ a)), ((v : ℕ) : ZMod (q ^ b)))
      = (ZMod.stdAddChar (1 : ZMod (p ^ a))) ^ (d.1.val * u)
        * (ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ (d.2.val * v) := by
  unfold Paqbr83C3.char2
  rw [stdAddChar_mul_natCast87C1, stdAddChar_mul_natCast87C1]

theorem nsmul_shiftP87C1 (i : ℕ) :
    i • shiftP87C1 (q := q) (b := b) p a k
      = (((i * p ^ (a - k) : ℕ) : ZMod (p ^ a)), 0) := by
  unfold shiftP87C1
  ext <;> simp [nsmul_eq_mul, Nat.cast_mul]

theorem nsmul_shiftQ87C1 (j : ℕ) :
    j • shiftQ87C1 (p := p) (a := a) q b
      = (0, ((j * q ^ (b - 1) : ℕ) : ZMod (q ^ b))) := by
  unfold shiftQ87C1
  ext <;> simp [nsmul_eq_mul, Nat.cast_mul]

/-- Grid phase: `χ_{(α,β)}(i·(p^{a-k},0) + j·(0,q^{b-1}))
= ω^{α i} η^{β j}` with `ω = ζ_{p^a}^{p^{a-k}}`,
`η = ζ_{q^b}^{q^{b-1}}`. -/
theorem char2_grid87C1 [NeZero (p ^ a)] [NeZero (q ^ b)]
    (i j α β : ℕ) :
    Paqbr83C3.char2
        (i • shiftP87C1 (q := q) (b := b) p a k
          + j • shiftQ87C1 (p := p) (a := a) q b)
        (((α : ℕ) : ZMod (p ^ a)), ((β : ℕ) : ZMod (q ^ b)))
      = ((ZMod.stdAddChar (1 : ZMod (p ^ a))) ^ (p ^ (a - k))) ^ (α * i)
        * ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ (q ^ (b - 1)))
            ^ (β * j) := by
  rw [Paqbr86C1.char2_add_left86C1, nsmul_shiftP87C1, nsmul_shiftQ87C1]
  unfold Paqbr83C3.char2
  simp only [zero_mul, AddChar.map_zero_eq_one, mul_one, one_mul]
  rw [← Nat.cast_mul, Paqbr84C1.stdAddChar_natCast,
    ← Nat.cast_mul, Paqbr84C1.stdAddChar_natCast,
    ← pow_mul, ← pow_mul]
  congr 1 <;> congr 1 <;> ring

/-- Annihilator extraction: averaging `χ_d` over the frequencies
`(p^k t, q s)` detects the grid subgroup
`⟨(p^{a-k},0), (0,q^{b-1})⟩`. -/
theorem sum_char2_annihilator87C1 (hp : p.Prime) (hq : q.Prime)
    (hb : 1 ≤ b) (hka : k ≤ a)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    (d : ZMod (p ^ a) × ZMod (q ^ b)) :
    ∑ t ∈ Finset.range (p ^ (a - k)),
      ∑ s ∈ Finset.range (q ^ (b - 1)),
        Paqbr83C3.char2 d
          (((p ^ k * t : ℕ) : ZMod (p ^ a)),
            ((q * s : ℕ) : ZMod (q ^ b)))
      = if p ^ (a - k) ∣ d.1.val ∧ q ^ (b - 1) ∣ d.2.val
        then (p ^ (a - k) * q ^ (b - 1) : ℕ) else 0 := by
  classical
  have hρ : IsPrimitiveRoot
      ((ZMod.stdAddChar (1 : ZMod (p ^ a))) ^ (p ^ k)) (p ^ (a - k)) := by
    have h := isPrimitiveRoot_stdAddChar_pow_sub87C1 (p := p) (a := a)
      (k := a - k) hp (by omega)
    rwa [Nat.sub_sub_self hka] at h
  have hσ : IsPrimitiveRoot
      ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q) (q ^ (b - 1)) := by
    apply IsPrimitiveRoot.pow (pow_pos hq.pos b)
      Paqbr84C1.isPrimitiveRoot_stdAddChar_one
    rw [← pow_succ', Nat.sub_add_cancel hb]
  have hterm : ∀ t s : ℕ,
      Paqbr83C3.char2 d
          (((p ^ k * t : ℕ) : ZMod (p ^ a)),
            ((q * s : ℕ) : ZMod (q ^ b)))
        = (((ZMod.stdAddChar (1 : ZMod (p ^ a))) ^ (p ^ k)) ^ d.1.val) ^ t
          * (((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q) ^ d.2.val) ^ s := by
    intro t s
    rw [char2_natCast_freq87C1, ← pow_mul, ← pow_mul, ← pow_mul,
      ← pow_mul]
    congr 1 <;> congr 1 <;> ring
  rw [Finset.sum_congr rfl (fun t _ =>
    Finset.sum_congr rfl (fun s _ => hterm t s)),
    ← Finset.sum_mul_sum]
  have hsumP : ∑ t ∈ Finset.range (p ^ (a - k)),
        (((ZMod.stdAddChar (1 : ZMod (p ^ a))) ^ (p ^ k)) ^ d.1.val) ^ t
      = ((if p ^ (a - k) ∣ d.1.val then p ^ (a - k) else 0 : ℕ) : ℂ) := by
    by_cases hdvd : p ^ (a - k) ∣ d.1.val
    · rw [ite_eq_left hdvd]
      have h1 : ((ZMod.stdAddChar (1 : ZMod (p ^ a))) ^ (p ^ k))
            ^ d.1.val = 1 :=
        (hρ.pow_eq_one_iff_dvd d.1.val).mpr hdvd
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ))
        (fun t _ => by rw [h1, one_pow]), Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one]
    · rw [ite_eq_right hdvd]
      simp only [Nat.cast_zero]
      apply geom_sum_eq_zero_of_ne_one87C1
      · intro h1
        exact hdvd ((hρ.pow_eq_one_iff_dvd d.1.val).mp h1)
      · rw [← pow_mul, mul_comm d.1.val, pow_mul, hρ.pow_eq_one,
          one_pow]
  have hsumQ : ∑ s ∈ Finset.range (q ^ (b - 1)),
        (((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q) ^ d.2.val) ^ s
      = ((if q ^ (b - 1) ∣ d.2.val then q ^ (b - 1) else 0 : ℕ) : ℂ) := by
    by_cases hdvd : q ^ (b - 1) ∣ d.2.val
    · rw [ite_eq_left hdvd]
      have h1 : ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
            ^ d.2.val = 1 :=
        (hσ.pow_eq_one_iff_dvd d.2.val).mpr hdvd
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ))
        (fun s _ => by rw [h1, one_pow]), Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one]
    · rw [ite_eq_right hdvd]
      simp only [Nat.cast_zero]
      apply geom_sum_eq_zero_of_ne_one87C1
      · intro h1
        exact hdvd ((hσ.pow_eq_one_iff_dvd d.2.val).mp h1)
      · rw [← pow_mul, mul_comm d.2.val, pow_mul, hσ.pow_eq_one,
          one_pow]
  rw [hsumP, hsumQ]
  by_cases h1 : p ^ (a - k) ∣ d.1.val <;>
    by_cases h2 : q ^ (b - 1) ∣ d.2.val <;>
    simp [h1, h2, Nat.cast_mul]

/-- Averaged frequencies are unit scalings of `(p^h, 1)`,
`h = v_p(α) < k`, so the residual zeros (1.4) kill them. -/
theorem fourier2_eq_zero_averaged87C1 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (_hb : 1 ≤ b) (_hk : 1 ≤ k) (_hka : k ≤ a)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {R : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hzero : ∀ h < k, Paqbr83C3.fourier2 R
      (((p ^ h : ℕ) : ZMod (p ^ a)), 1) = 0)
    {α β : ℕ} (hα1 : 1 ≤ α) (hα : α < p ^ k)
    (hβ1 : 1 ≤ β) (hβ : β < q) (t s : ℕ) :
    Paqbr83C3.fourier2 R
        (((α + p ^ k * t : ℕ) : ZMod (p ^ a)),
          ((β + q * s : ℕ) : ZMod (q ^ b))) = 0 := by
  obtain ⟨e, u, hu_not, hαeq⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (by omega : α ≠ 0) p hp.one_lt.ne'
  have hu_pos : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h, mul_zero] at hαeq
      omega
    · exact h
  have hek : e < k := by
    by_contra hcon
    have h1 : p ^ k ≤ p ^ e :=
      Nat.pow_le_pow_right hp.pos (Nat.le_of_not_lt hcon)
    have h2 : p ^ e ≤ α := by
      rw [hαeq]
      exact Nat.le_mul_of_pos_right _ hu_pos
    omega
  set u' := u + p ^ (k - e) * t with hu'def
  have hu'cop : Nat.Coprime u' p := by
    refine ((hp.coprime_iff_not_dvd).mpr ?_).symm
    intro hdvd
    apply hu_not
    rw [Nat.dvd_iff_mod_eq_zero] at hdvd ⊢
    have hterm : p ^ (k - e) * t = p * (p ^ (k - e - 1) * t) := by
      conv_lhs => rw [show k - e = (k - e - 1) + 1 by omega, pow_succ']
      ring
    rw [hu'def, hterm, Nat.add_mul_mod_self_left] at hdvd
    exact hdvd
  have hβcop : Nat.Coprime (β + q * s) q := by
    refine ((hq.coprime_iff_not_dvd).mpr ?_).symm
    intro hdvd
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mul_mod_self_left] at hdvd
    have h1 : q ∣ β := Nat.dvd_of_mod_eq_zero hdvd
    have := Nat.le_of_dvd (by omega) h1
    omega
  have h := Paqbr85D2.fourier2_unit_mul_eq_zero85D2 hp hq hpq R
    (((p ^ e : ℕ) : ZMod (p ^ a)), 1) u' (β + q * s) hu'cop hβcop
    (hzero e hek)
  have hfreq : (u' • (((p ^ e : ℕ) : ZMod (p ^ a))),
        (β + q * s) • (1 : ZMod (q ^ b)))
      = (((α + p ^ k * t : ℕ) : ZMod (p ^ a)),
          ((β + q * s : ℕ) : ZMod (q ^ b))) := by
    congr 1
    · rw [nsmul_eq_mul, ← Nat.cast_mul]
      congr 1
      rw [hu'def, hαeq]
      have hpk : p ^ k = p ^ e * p ^ (k - e) := by
        rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hek)]
      rw [hpk]
      ring
    · simp [nsmul_eq_mul]
  rwa [hfreq] at h

/-- Table phase vanishing: the `p^k × q` indicator table of `R`
around `x` has zero phase sums at `(α, β)`, `1 ≤ α < p^k`,
`1 ≤ β < q`, given the residual zeros `R[N_h] = 0` (`h < k`). -/
theorem table_phase_eq_zero87C1 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hb : 1 ≤ b) (hk : 1 ≤ k) (hka : k ≤ a)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {R : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hzero : ∀ h < k, Paqbr83C3.fourier2 R
      (((p ^ h : ℕ) : ZMod (p ^ a)), 1) = 0)
    (x : ZMod (p ^ a) × ZMod (q ^ b))
    {α β : ℕ} (hα1 : 1 ≤ α) (hα : α < p ^ k)
    (hβ1 : 1 ≤ β) (hβ : β < q) :
    ∑ i ∈ Finset.range (p ^ k), ∑ j ∈ Finset.range q,
        (if x + i • shiftP87C1 (q := q) (b := b) p a k
              + j • shiftQ87C1 (p := p) (a := a) q b ∈ R
          then (1 : ℂ) else 0)
          * ((ZMod.stdAddChar (1 : ZMod (p ^ a))) ^ (p ^ (a - k)))
              ^ (α * i)
          * ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ (q ^ (b - 1)))
              ^ (β * j) = 0 := by
  classical
  set ξ0 : ZMod (p ^ a) × ZMod (q ^ b) :=
    (((α : ℕ) : ZMod (p ^ a)), ((β : ℕ) : ZMod (q ^ b))) with hξ0def
  set Hcond : ZMod (p ^ a) × ZMod (q ^ b) → Prop := fun y =>
    p ^ (a - k) ∣ (y - x).1.val ∧ q ^ (b - 1) ∣ (y - x).2.val with hHdef
  set g : ℕ → ℕ → ZMod (p ^ a) × ZMod (q ^ b) := fun i j =>
    x + i • shiftP87C1 (q := q) (b := b) p a k
      + j • shiftQ87C1 (p := p) (a := a) q b with hgdef
  have hpa : p ^ k * p ^ (a - k) = p ^ a := by
    rw [← pow_add, Nat.add_sub_cancel' hka]
  have hqb : q * q ^ (b - 1) = q ^ b := by
    rw [← pow_succ', Nat.sub_add_cancel hb]
  have hg_sub : ∀ i j : ℕ, g i j - x
      = i • shiftP87C1 (q := q) (b := b) p a k
        + j • shiftQ87C1 (p := p) (a := a) q b := by
    intro i j
    show (x + i • shiftP87C1 (q := q) (b := b) p a k
        + j • shiftQ87C1 (p := p) (a := a) q b) - x = _
    rw [add_assoc, add_sub_cancel_left]
  have hcoord1 : ∀ i j : ℕ, (g i j).1
      = x.1 + ((i * p ^ (a - k) : ℕ) : ZMod (p ^ a)) := by
    intro i j
    show (x + i • shiftP87C1 (q := q) (b := b) p a k
        + j • shiftQ87C1 (p := p) (a := a) q b).1 = _
    rw [nsmul_shiftP87C1, nsmul_shiftQ87C1]
    simp [Prod.fst_add]
  have hcoord2 : ∀ i j : ℕ, (g i j).2
      = x.2 + ((j * q ^ (b - 1) : ℕ) : ZMod (q ^ b)) := by
    intro i j
    show (x + i • shiftP87C1 (q := q) (b := b) p a k
        + j • shiftQ87C1 (p := p) (a := a) q b).2 = _
    rw [nsmul_shiftP87C1, nsmul_shiftQ87C1]
    simp [Prod.snd_add]
  -- Step 1: table sum = sum over residual points in the grid coset.
  have htable : (∑ i ∈ Finset.range (p ^ k), ∑ j ∈ Finset.range q,
        (if g i j ∈ R then (1 : ℂ) else 0)
          * ((ZMod.stdAddChar (1 : ZMod (p ^ a))) ^ (p ^ (a - k)))
              ^ (α * i)
          * ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ (q ^ (b - 1)))
              ^ (β * j))
      = ∑ y ∈ R.filter Hcond, Paqbr83C3.char2 (y - x) ξ0 := by
    have hterm : ∀ i j : ℕ,
        (if g i j ∈ R then (1 : ℂ) else 0)
            * ((ZMod.stdAddChar (1 : ZMod (p ^ a))) ^ (p ^ (a - k)))
                ^ (α * i)
            * ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ (q ^ (b - 1)))
                ^ (β * j)
          = if g i j ∈ R then Paqbr83C3.char2 (g i j - x) ξ0 else 0 := by
      intro i j
      by_cases hmem : g i j ∈ R
      · rw [ite_eq_left hmem, ite_eq_left hmem, hg_sub, hξ0def,
          char2_grid87C1, one_mul]
      · rw [ite_eq_right hmem, ite_eq_right hmem, zero_mul, zero_mul]
    rw [Finset.sum_congr rfl (fun i _ =>
      Finset.sum_congr rfl (fun j _ => hterm i j))]
    rw [← Finset.sum_product']
    have hinj : Set.InjOn (fun ij : ℕ × ℕ => g ij.1 ij.2)
        ↑(Finset.range (p ^ k) ×ˢ Finset.range q) := by
      intro ij hij ij' hij' heq
      obtain ⟨i, j⟩ := ij
      obtain ⟨i', j'⟩ := ij'
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod,
        Set.mem_Iio] at hij hij'
      have h1 := congrArg Prod.fst heq
      rw [hcoord1, hcoord1] at h1
      have h1' : ((i * p ^ (a - k) : ℕ) : ZMod (p ^ a))
          = ((i' * p ^ (a - k) : ℕ) : ZMod (p ^ a)) :=
        add_left_cancel h1
      have hlt1 : i * p ^ (a - k) < p ^ a := by
        calc i * p ^ (a - k) < p ^ k * p ^ (a - k) :=
              Nat.mul_lt_mul_of_pos_right hij.1 (pow_pos hp.pos _)
          _ = p ^ a := hpa
      have hlt1' : i' * p ^ (a - k) < p ^ a := by
        calc i' * p ^ (a - k) < p ^ k * p ^ (a - k) :=
              Nat.mul_lt_mul_of_pos_right hij'.1 (pow_pos hp.pos _)
          _ = p ^ a := hpa
      have hii : i = i' := by
        have hmodeq := (ZMod.natCast_eq_natCast_iff _ _ _).mp h1'
        have := hmodeq.eq_of_lt_of_lt hlt1 hlt1'
        exact Nat.mul_right_cancel (pow_pos hp.pos _) this
      have h2 := congrArg Prod.snd heq
      rw [hcoord2, hcoord2] at h2
      have h2' : ((j * q ^ (b - 1) : ℕ) : ZMod (q ^ b))
          = ((j' * q ^ (b - 1) : ℕ) : ZMod (q ^ b)) :=
        add_left_cancel h2
      have hlt2 : j * q ^ (b - 1) < q ^ b := by
        calc j * q ^ (b - 1) < q * q ^ (b - 1) :=
              Nat.mul_lt_mul_of_pos_right hij.2 (pow_pos hq.pos _)
          _ = q ^ b := hqb
      have hlt2' : j' * q ^ (b - 1) < q ^ b := by
        calc j' * q ^ (b - 1) < q * q ^ (b - 1) :=
              Nat.mul_lt_mul_of_pos_right hij'.2 (pow_pos hq.pos _)
          _ = q ^ b := hqb
      have hjj : j = j' := by
        have hmodeq := (ZMod.natCast_eq_natCast_iff _ _ _).mp h2'
        have := hmodeq.eq_of_lt_of_lt hlt2 hlt2'
        exact Nat.mul_right_cancel (pow_pos hq.pos _) this
      simp [hii, hjj]
    have hsum_image := (Finset.sum_image
      (s := Finset.range (p ^ k) ×ˢ Finset.range q)
      (g := fun ij : ℕ × ℕ => g ij.1 ij.2)
      (f := fun y : ZMod (p ^ a) × ZMod (q ^ b) =>
        if y ∈ R then Paqbr83C3.char2 (y - x) ξ0 else 0)
      (fun ij hij ij' hij' heq =>
        hinj (by exact_mod_cast hij) (by exact_mod_cast hij') heq)).symm
    refine hsum_image.trans ?_
    have himage : (Finset.range (p ^ k) ×ˢ Finset.range q).image
          (fun ij : ℕ × ℕ => g ij.1 ij.2)
        = Finset.univ.filter Hcond := by
      ext y
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨i, j⟩, ⟨hi, hj⟩, rfl⟩
        have hlt1 : i * p ^ (a - k) < p ^ a := by
          calc i * p ^ (a - k) < p ^ k * p ^ (a - k) :=
                Nat.mul_lt_mul_of_pos_right hi (pow_pos hp.pos _)
            _ = p ^ a := hpa
        have hlt2 : j * q ^ (b - 1) < q ^ b := by
          calc j * q ^ (b - 1) < q * q ^ (b - 1) :=
                Nat.mul_lt_mul_of_pos_right hj (pow_pos hq.pos _)
            _ = q ^ b := hqb
        refine ⟨?_, ?_⟩
        · have hval : (g i j - x).1.val = i * p ^ (a - k) := by
            rw [hg_sub, nsmul_shiftP87C1, nsmul_shiftQ87C1]
            simp only [Prod.fst_add, add_zero]
            exact ZMod.val_natCast_of_lt hlt1
          show p ^ (a - k) ∣ (g i j - x).1.val
          rw [hval]
          exact dvd_mul_left _ _
        · have hval : (g i j - x).2.val = j * q ^ (b - 1) := by
            rw [hg_sub, nsmul_shiftP87C1, nsmul_shiftQ87C1]
            simp only [Prod.snd_add, zero_add]
            exact ZMod.val_natCast_of_lt hlt2
          show q ^ (b - 1) ∣ (g i j - x).2.val
          rw [hval]
          exact dvd_mul_left _ _
      · intro hy
        obtain ⟨hdvd1, hdvd2⟩ := hy
        set i := (y - x).1.val / p ^ (a - k) with hidef
        set j := (y - x).2.val / q ^ (b - 1) with hjdef
        have hi : i < p ^ k := by
          rw [hidef, Nat.div_lt_iff_lt_mul (pow_pos hp.pos _), hpa]
          exact ZMod.val_lt _
        have hj : j < q := by
          rw [hjdef, Nat.div_lt_iff_lt_mul (pow_pos hq.pos _), hqb]
          exact ZMod.val_lt _
        refine ⟨(i, j), ⟨hi, hj⟩, ?_⟩
        ext
        · rw [hcoord1]
          have hmul : i * p ^ (a - k) = (y - x).1.val :=
            Nat.div_mul_cancel hdvd1
          rw [hmul, ZMod.natCast_zmod_val]
          simp [Prod.fst_sub]
        · rw [hcoord2]
          have hmul : j * q ^ (b - 1) = (y - x).2.val :=
            Nat.div_mul_cancel hdvd2
          rw [hmul, ZMod.natCast_zmod_val]
          simp [Prod.snd_sub]
    rw [himage]
    rw [← Finset.sum_subset
      (Finset.filter_subset_filter Hcond (Finset.subset_univ R))
      (fun y hy hyR => by
        rw [Finset.mem_filter] at hy
        have hyR' : y ∉ R := by
          intro hyR''
          exact hyR (Finset.mem_filter.mpr ⟨hyR'', hy.2⟩)
        rw [ite_eq_right hyR'])]
    apply Finset.sum_congr rfl
    intro y hy
    rw [Finset.mem_filter] at hy
    rw [ite_eq_left hy.1]
  -- Step 2: annihilator average of the residual zeros.
  have hfactor : ((p ^ (a - k) * q ^ (b - 1) : ℕ) : ℂ)
        * ∑ y ∈ R.filter Hcond, Paqbr83C3.char2 (y - x) ξ0 = 0 := by
    have havg : ((p ^ (a - k) * q ^ (b - 1) : ℕ) : ℂ)
          * ∑ y ∈ R.filter Hcond, Paqbr83C3.char2 (y - x) ξ0
        = ∑ t ∈ Finset.range (p ^ (a - k)),
          ∑ s ∈ Finset.range (q ^ (b - 1)),
            star (Paqbr83C3.char2 x
              (((α + p ^ k * t : ℕ) : ZMod (p ^ a)),
                ((β + q * s : ℕ) : ZMod (q ^ b))))
            * Paqbr83C3.fourier2 R
              (((α + p ^ k * t : ℕ) : ZMod (p ^ a)),
                ((β + q * s : ℕ) : ZMod (q ^ b))) := by
      have hexpand : ∀ t s : ℕ,
          star (Paqbr83C3.char2 x
              (((α + p ^ k * t : ℕ) : ZMod (p ^ a)),
                ((β + q * s : ℕ) : ZMod (q ^ b))))
            * Paqbr83C3.fourier2 R
              (((α + p ^ k * t : ℕ) : ZMod (p ^ a)),
                ((β + q * s : ℕ) : ZMod (q ^ b)))
          = ∑ y ∈ R, Paqbr83C3.char2 (y - x) ξ0
              * Paqbr83C3.char2 (y - x)
                (((p ^ k * t : ℕ) : ZMod (p ^ a)),
                  ((q * s : ℕ) : ZMod (q ^ b))) := by
        intro t s
        unfold Paqbr83C3.fourier2
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        have hξ : (((α + p ^ k * t : ℕ) : ZMod (p ^ a)),
              ((β + q * s : ℕ) : ZMod (q ^ b)))
            = ξ0 + (((p ^ k * t : ℕ) : ZMod (p ^ a)),
                ((q * s : ℕ) : ZMod (q ^ b))) := by
          ext <;> simp [hξ0def, Nat.cast_add]
        have h1 : star (Paqbr83C3.char2 x (ξ0
              + (((p ^ k * t : ℕ) : ZMod (p ^ a)),
                  ((q * s : ℕ) : ZMod (q ^ b)))))
            * Paqbr83C3.char2 y (ξ0
              + (((p ^ k * t : ℕ) : ZMod (p ^ a)),
                  ((q * s : ℕ) : ZMod (q ^ b))))
            = Paqbr83C3.char2 (y - x) (ξ0
              + (((p ^ k * t : ℕ) : ZMod (p ^ a)),
                  ((q * s : ℕ) : ZMod (q ^ b)))) := by
          rw [char2_sub_left87C1]
          ring
        rw [hξ, h1, Paqbr86C1.char2_add_right86C1]
      rw [Finset.sum_congr rfl (fun t _ =>
        Finset.sum_congr rfl (fun s _ => hexpand t s))]
      rw [Finset.sum_congr rfl (g := fun t =>
        ∑ y ∈ R, ∑ s ∈ Finset.range (q ^ (b - 1)),
          Paqbr83C3.char2 (y - x) ξ0
            * Paqbr83C3.char2 (y - x)
              (((p ^ k * t : ℕ) : ZMod (p ^ a)),
                ((q * s : ℕ) : ZMod (q ^ b))))
        (fun t _ => Finset.sum_comm)]
      rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro y hy
      have hextr := sum_char2_annihilator87C1 hp hq hb hka (y - x)
      rw [Finset.sum_congr rfl (g := fun t =>
        Paqbr83C3.char2 (y - x) ξ0
          * ∑ s ∈ Finset.range (q ^ (b - 1)),
            Paqbr83C3.char2 (y - x)
              (((p ^ k * t : ℕ) : ZMod (p ^ a)),
                ((q * s : ℕ) : ZMod (q ^ b))))
        (fun t _ => (Finset.mul_sum ..).symm), ← Finset.mul_sum,
        hextr]
      by_cases hcond : p ^ (a - k) ∣ (y - x).1.val
          ∧ q ^ (b - 1) ∣ (y - x).2.val
      · rw [ite_eq_left hcond, ite_eq_left hcond]
        ring
      · rw [ite_eq_right hcond, ite_eq_right hcond]; simp
    rw [havg]
    apply Finset.sum_eq_zero
    intro t _
    apply Finset.sum_eq_zero
    intro s _
    rw [fourier2_eq_zero_averaged87C1 hp hq hpq hb hk hka hzero
      hα1 hα hβ1 hβ t s, mul_zero]
  have hfactor_ne : ((p ^ (a - k) * q ^ (b - 1) : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)).ne'
  have hsum0 : ∑ y ∈ R.filter Hcond, Paqbr83C3.char2 (y - x) ξ0 = 0 :=
    (mul_eq_zero.mp hfactor).resolve_left hfactor_ne
  rw [← htable] at hsum0
  exact hsum0

/-- Residual zeros from (1.4): `R₀[N_h] = 0` for `h < k`. -/
theorem fourier2_residual_zero87C1 (hq : q.Prime) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hBzero : ∀ h < k, Paqbr83C3.fourier2 B
      (((p ^ h : ℕ) : ZMod (p ^ a)), 1) = 0) :
    ∀ h < k, Paqbr83C3.fourier2 (residual87C1 (p := p) (a := a) q b B)
      (((p ^ h : ℕ) : ZMod (p ^ a)), 1) = 0 := by
  intro h hh
  apply fourier2_residual_eq_zero87C1 hq hb B _ (hBzero h hh)
  have h1lt : 1 < q ^ b := by
    have hle : q ^ 1 ≤ q ^ b := Nat.pow_le_pow_right hq.pos hb
    simp only [pow_one] at hle
    have := hq.two_le
    omega
  rw [← Nat.cast_one, ZMod.val_natCast_of_lt h1lt]
  exact fun hdvd => by
    have := Nat.le_of_dvd one_pos hdvd
    have := hq.two_le
    omega

/-- **Lemma 4.1 (periodicity)**: removing the complete `q`-cycles
from `B`, the residual `R₀` is invariant under translation by
`(p^{a-k}, 0)`, i.e. `R₀ + N/p^k = R₀` in cyclic coordinates.
Input is exactly the `B[N_h] = 0` (`h < k`) part of (1.4). -/
theorem residual_periodic87C1 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hb : 1 ≤ b) (hk : 1 ≤ k) (hka : k ≤ a)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hBzero : ∀ h < k, Paqbr83C3.fourier2 B
      (((p ^ h : ℕ) : ZMod (p ^ a)), 1) = 0)
    (x : ZMod (p ^ a) × ZMod (q ^ b)) :
    x ∈ residual87C1 (p := p) (a := a) q b B ↔
      x + shiftP87C1 (q := q) (b := b) p a k
        ∈ residual87C1 (p := p) (a := a) q b B := by
  classical
  set R := residual87C1 (p := p) (a := a) q b B with hRdef
  set sP := shiftP87C1 (q := q) (b := b) p a k with hsPdef
  set sQ := shiftQ87C1 (p := p) (a := a) q b with hsQdef
  set m : ℕ → ℕ → ℕ := fun i j =>
    if x + i • sP + j • sQ ∈ R then 1 else 0 with hmdef
  have hRzero := fourier2_residual_zero87C1 hq hb hBzero
  have hphase : ∀ α β : ℕ, 1 ≤ α → α < p ^ k → 1 ≤ β → β < q →
      ∑ i ∈ Finset.range (p ^ k), ∑ j ∈ Finset.range q,
        (m i j : ℂ)
          * ((ZMod.stdAddChar (1 : ZMod (p ^ a))) ^ (p ^ (a - k)))
              ^ (α * i)
          * ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ (q ^ (b - 1)))
              ^ (β * j) = 0 := by
    intro α β hα1 hα hβ1 hβ
    have h := table_phase_eq_zero87C1 hp hq hpq hb hk hka hRzero x
      hα1 hα hβ1 hβ
    rw [← h]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hmdef, hsPdef, hsQdef, hRdef]
    by_cases hmem : x + i • shiftP87C1 (q := q) (b := b) p a k
        + j • shiftQ87C1 (p := p) (a := a) q b
        ∈ residual87C1 (p := p) (a := a) q b B <;> simp
  have hrect : ∀ i i' j j' : ℕ, i < p ^ k → i' < p ^ k →
      j < q → j' < q →
      m i j + m i' j' = m i j' + m i' j := by
    intro i i' j j' hi hi' hj hj'
    apply rectangle87C1 _ hq.two_le
      (isPrimitiveRoot_stdAddChar_pow_sub87C1 hp hka)
      (isPrimitiveRoot_stdAddChar_pow_pred87C1 hq hb) m hphase
      hi hi' hj hj'
    calc 2 ≤ p := hp.two_le
      _ ≤ p ^ k := Nat.le_self_pow (by omega) p
  have hrow_zero : ∀ i : ℕ, ∃ j < q, m i j = 0 := by
    intro i
    by_cases hiR : x + i • sP ∈ R
    · obtain ⟨j, hj, hmissing⟩ :=
        exists_missing_of_mem_residual87C1 (B := B) hiR
      refine ⟨j, hj, ?_⟩
      rw [hmdef]
      simp only []
      rw [ite_eq_right]
      intro hmem
      apply hmissing
      have hmemB : x + i • sP + j • sQ ∈ B := by
        have := Finset.mem_sdiff.mp hmem
        exact this.1
      have heq : x + i • sP + j • sQ = (x + i • sP) + j • sQ := by
        rw [add_assoc]
      rwa [heq] at hmemB
    · refine ⟨0, hq.pos, ?_⟩
      rw [hmdef]
      simp only []
      rw [ite_eq_right]
      simpa using hiR
  obtain ⟨j0, hj0, hm0⟩ := hrow_zero 0
  obtain ⟨j1, hj1, hm1⟩ := hrow_zero 1
  have hpk1 : 1 < p ^ k := by
    have hle : p ^ 1 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
    simp only [pow_one] at hle
    have := hp.two_le
    omega
  have hr1 := hrect 0 1 0 j1 (by omega) hpk1 hq.pos hj1
  have hr2 := hrect 0 1 j1 j0 (by omega) hpk1 hj1 hj0
  rw [hm1] at hr1
  rw [hm0, hm1] at hr2
  have hm01 : m 0 j1 = 0 := by omega
  have hmain : m 0 0 = m 1 0 := by omega
  have hm00 : m 0 0 = if x ∈ R then 1 else 0 := by
    rw [hmdef]
    simp
  have hm10 : m 1 0 = if x + sP ∈ R then 1 else 0 := by
    rw [hmdef]
    simp
  rw [hm00, hm10] at hmain
  by_cases hx : x ∈ R <;> by_cases hx' : x + sP ∈ R
  · exact iff_of_true hx hx'
  · rw [ite_eq_left hx, ite_eq_right hx'] at hmain
    omega
  · rw [ite_eq_right hx, ite_eq_left hx'] at hmain
    omega
  · exact iff_of_false hx hx'

theorem mem_pCycle87C1 {y z : ZMod (p ^ a) × ZMod (q ^ b)} :
    z ∈ pCycle87C1 (q := q) (b := b) p a y ↔
      ∃ i < p, z = y + i • shiftP87C1 (q := q) (b := b) p a 1 := by
  simp only [pCycle87C1, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩

/-- **Lemma 4.1 (nonemptiness)**: `S` is nonempty, given the
§1.2(ii) input that `B` is not exclusively a union of `p`-cycles:
otherwise `B = R₀` would be `(p^{a-k},0)`-periodic, hence a union
of complete `p`-cycles. -/
theorem completeQ_nonempty87C1 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hb : 1 ≤ b) (hk : 1 ≤ k) (hka : k ≤ a)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hBzero : ∀ h < k, Paqbr83C3.fourier2 B
      (((p ^ h : ℕ) : ZMod (p ^ a)), 1) = 0)
    (hNotP : ¬ ∀ y ∈ B, pCycle87C1 (q := q) (b := b) p a y ⊆ B) :
    (completeQ87C1 (p := p) (a := a) q b B).Nonempty := by
  classical
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  apply hNotP
  intro y hyB
  have hresB : residual87C1 (p := p) (a := a) q b B = B := by
    rw [residual87C1, hempty, Finset.sdiff_empty]
  have hper : ∀ z : ZMod (p ^ a) × ZMod (q ^ b),
      z ∈ B ↔ z + shiftP87C1 (q := q) (b := b) p a k ∈ B := by
    intro z
    have h := residual_periodic87C1 hp hq hpq hb hk hka hBzero z
    rwa [hresB] at h
  have hper_n : ∀ (n : ℕ) (z : ZMod (p ^ a) × ZMod (q ^ b)),
      z ∈ B ↔ z + n • shiftP87C1 (q := q) (b := b) p a k ∈ B := by
    intro n
    induction n with
    | zero => intro z; simp
    | succ n ih =>
      intro z
      rw [succ_nsmul, ← add_assoc, ← hper, ← ih]
  intro z hz
  rw [mem_pCycle87C1] at hz
  obtain ⟨i, hi, rfl⟩ := hz
  have hshift : shiftP87C1 (q := q) (b := b) p a 1
      = p ^ (k - 1) • shiftP87C1 (q := q) (b := b) p a k := by
    rw [nsmul_shiftP87C1]
    unfold shiftP87C1
    congr 1
    congr 1
    rw [← pow_add]
    congr 1
    omega
  rw [hshift, smul_smul]
  exact (hper_n (i * p ^ (k - 1)) y).mp hyB

/-! ## Row-class counts (4.2) -/

theorem mem_rowClassP87C1 {A : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    {x : ZMod (p ^ a) × ZMod (q ^ b)} :
    x ∈ rowClassP87C1 p v ε A ↔ x ∈ A ∧ x.1.val % p ^ v = ε := by
  simp [rowClassP87C1]

theorem mem_rowClassQ87C1 {A : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    {x : ZMod (p ^ a) × ZMod (q ^ b)} :
    x ∈ rowClassQ87C1 q α A ↔ x ∈ A ∧ x.2.val % q = α := by
  simp [rowClassQ87C1]

theorem mem_rowClass87C1 {A : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    {x : ZMod (p ^ a) × ZMod (q ^ b)} :
    x ∈ rowClass87C1 p q v ε α A ↔
      x ∈ A ∧ x.1.val % p ^ v = ε ∧ x.2.val % q = α := by
  simp [rowClass87C1]

theorem mem_colClass87C1 {B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    {y : ZMod (p ^ a) × ZMod (q ^ b)} :
    y ∈ colClass87C1 p a v u B ↔ y ∈ B ∧ y.1.val % p ^ (a - v) = u := by
  simp [colClass87C1]

theorem rowClass_eq_inter87C1 (A : Finset (ZMod (p ^ a) × ZMod (q ^ b))) :
    rowClass87C1 p q v ε α A
      = rowClassP87C1 p v ε A ∩ rowClassQ87C1 q α A := by
  ext x
  simp [mem_rowClass87C1, mem_rowClassP87C1, mem_rowClassQ87C1,
    and_assoc, and_left_comm]

/-- Child decomposition of a residue: `n % (p·m) = n % m + m·((n/m) % p)`. -/
theorem mod_mul_eq87C1 {n m : ℕ} (hm : 0 < m) (hp : 0 < p) :
    n % (p * m) = n % m + m * ((n / m) % p) := by
  have hdecomp : n = (n % m + m * ((n / m) % p)) + (p * m) * (n / m / p) := by
    have h1 : n = m * (n / m) + n % m := (Nat.div_add_mod n m).symm
    have h2 : n / m = p * (n / m / p) + (n / m) % p :=
      (Nat.div_add_mod (n / m) p).symm
    calc n = m * (n / m) + n % m := h1
      _ = (n % m + m * ((n / m) % p)) + (p * m) * (n / m / p) := by
          conv_lhs => rw [h2]
          ring
  have hlt : n % m + m * ((n / m) % p) < p * m := by
    have hmod : (n / m) % p < p := Nat.mod_lt _ hp
    have hlt1 : n % m < m := Nat.mod_lt _ hm
    calc n % m + m * ((n / m) % p)
        < m + m * ((n / m) % p) := by omega
      _ = m * ((n / m) % p + 1) := by ring
      _ ≤ m * p := Nat.mul_le_mul_left m hmod
      _ = p * m := by ring
  conv_lhs => rw [hdecomp]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- **(4.2), `p`-classes**: `|C_{v,ε}| = |A| / p^v` for `v ≤ k`,
from the pure zeros `A[p^j] = 0` (`1 ≤ j ≤ k`) of (1.4), via
child-count equidistribution (84C1). -/
theorem card_rowClassP87C1 (hp : p.Prime) (hka : k ≤ a)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hAzero : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      Paqbr83C3.fourier2 A (((p ^ (a - j) : ℕ) : ZMod (p ^ a)), 0) = 0) :
    ∀ v : ℕ, v ≤ k → ∀ ε : ℕ, ε < p ^ v →
      p ^ v * (rowClassP87C1 p v ε A).card = A.card := by
  intro v
  induction v with
  | zero =>
    intro _ ε hε
    have hε0 : ε = 0 := by
      simp at hε
      omega
    subst hε0
    have hA : rowClassP87C1 p 0 0 A = A := by
      ext x
      simp [mem_rowClassP87C1, Nat.mod_one]
    rw [hA]
    simp
  | succ v ih =>
    intro hvk ε hε
    have hvk' : v ≤ k := by omega
    have hε0lt : ε % p ^ v < p ^ v := Nat.mod_lt _ (pow_pos hp.pos v)
    have hilt : ε / p ^ v < p := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos v)]
      calc ε < p ^ (v + 1) := hε
        _ = p * p ^ v := by rw [pow_succ']
    have hεeq : ε = ε % p ^ v + (ε / p ^ v) * p ^ v := by
      have h := Nat.mod_add_div ε (p ^ v)
      rw [mul_comm (ε / p ^ v) (p ^ v)]
      exact h.symm
    -- Sibling equidistribution at level `v+1`.
    have hsibling : ∀ j : ℕ, j < p →
        (rowClassP87C1 p (v + 1) (ε % p ^ v + j * p ^ v) A).card
          = (rowClassP87C1 p (v + 1) (ε % p ^ v) A).card := by
      intro j hj
      have h := Paqbr84C1.childCountQ_eq_of_pureZero (q := p) (r := q)
        (b := a) (c := b) (s := v + 1) hp (by omega) (by omega) A
        (u := 1) (Nat.coprime_one_left p) (by
          simpa using hAzero (v + 1) (by omega) hvk)
        (r₀ := ε % p ^ v) (by simpa using hε0lt) hj hp.pos
      simpa [rowClassP87C1] using h
    -- Parent = sum of children.
    have hparent : (rowClassP87C1 p v (ε % p ^ v) A).card
        = p * (rowClassP87C1 p (v + 1) (ε % p ^ v) A).card := by
      have hpart : (rowClassP87C1 p v (ε % p ^ v) A).card
          = ∑ j ∈ Finset.range p,
            (rowClassP87C1 p (v + 1) (ε % p ^ v + j * p ^ v) A).card := by
        rw [rowClassP87C1]
        rw [Finset.card_eq_sum_card_fiberwise
          (f := fun x : ZMod (p ^ a) × ZMod (q ^ b) =>
            (x.1.val / p ^ v) % p)
          (t := Finset.range p)
          (fun x _ => Finset.mem_range.mpr (Nat.mod_lt _ hp.pos))]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        congr 1
        ext x
        simp only [Finset.mem_filter, rowClassP87C1]
        constructor
        · rintro ⟨⟨hxA, hxmod⟩, hxfib⟩
          refine ⟨hxA, ?_⟩
          have h := mod_mul_eq87C1 (n := x.1.val) (m := p ^ v)
            (pow_pos hp.pos v) hp.pos
          rw [pow_succ', h, hxmod, hxfib]
          ring
        · rintro ⟨hxA, hxmod⟩
          have h := mod_mul_eq87C1 (n := x.1.val) (m := p ^ v)
            (pow_pos hp.pos v) hp.pos
          rw [pow_succ', h] at hxmod
          have hmodlt : x.1.val % p ^ v < p ^ v :=
            Nat.mod_lt _ (pow_pos hp.pos v)
          have hε0lt' : ε % p ^ v < p ^ v := hε0lt
          have hfiblt : (x.1.val / p ^ v) % p < p :=
            Nat.mod_lt _ hp.pos
          have hmod_eq : x.1.val % p ^ v = ε % p ^ v := by
            have hcong := congrArg (· % p ^ v) hxmod
            rwa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmodlt,
              show ε % p ^ v + j * p ^ v = ε % p ^ v + p ^ v * j by ring,
              Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt hε0lt'] at hcong
          have hfib_eq : (x.1.val / p ^ v) % p = j := by
            have hcong := congrArg (· / p ^ v) hxmod
            rwa [Nat.add_mul_div_left _ _ (pow_pos hp.pos v),
              Nat.div_eq_of_lt hmodlt, zero_add,
              show ε % p ^ v + j * p ^ v = ε % p ^ v + p ^ v * j by ring,
              Nat.add_mul_div_left _ _ (pow_pos hp.pos v),
              Nat.div_eq_of_lt hε0lt', zero_add] at hcong
          exact ⟨⟨hxA, hmod_eq⟩, hfib_eq⟩
      rw [hpart, Finset.sum_congr rfl (g := fun _ =>
        (rowClassP87C1 p (v + 1) (ε % p ^ v) A).card)
        (fun j hj => hsibling j (Finset.mem_range.mp hj)),
        Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hchild : (rowClassP87C1 p (v + 1) ε A).card
        = (rowClassP87C1 p (v + 1) (ε % p ^ v) A).card := by
      nth_rewrite 1 [hεeq]
      exact hsibling (ε / p ^ v) hilt
    calc p ^ (v + 1) * (rowClassP87C1 p (v + 1) ε A).card
        = p ^ v * (p * (rowClassP87C1 p (v + 1) (ε % p ^ v) A).card) := by
          rw [hchild, pow_succ']; ring
      _ = p ^ v * (rowClassP87C1 p v (ε % p ^ v) A).card := by
          rw [hparent]
      _ = A.card := ih hvk' (ε % p ^ v) hε0lt

/-- **(4.2), `q`-classes**: `|A_α| = |A| / q = μ`, from `A[q] = 0`
(§1.2(i)) via child-count equidistribution (84C1). -/
theorem card_rowClassQ87C1 (hq : q.Prime) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hAq : Paqbr83C3.fourier2 A
      (0, ((q ^ (b - 1) : ℕ) : ZMod (q ^ b))) = 0)
    {α : ℕ} (hα : α < q) :
    q * (rowClassQ87C1 q α A).card = A.card := by
  have hsibling : ∀ j : ℕ, j < q →
      (rowClassQ87C1 q j A).card = (rowClassQ87C1 q 0 A).card := by
    intro j hj
    have h := Paqbr84C1.childCountR_eq_of_pureZero (q := p) (r := q)
      (b := a) (c := b) (s := 1) hq le_rfl hb A
      (u := 1) (Nat.coprime_one_left q) (by simpa using hAq)
      (r₀ := 0) (by simp) hj hq.pos
    simpa [rowClassQ87C1] using h
  have hsum : ∑ j ∈ Finset.range q, (rowClassQ87C1 q j A).card
      = A.card := by
    have h := Finset.card_eq_sum_card_fiberwise
      (f := fun x : ZMod (p ^ a) × ZMod (q ^ b) => x.2.val % q)
      (s := A) (t := Finset.range q)
      (fun x _ => Finset.mem_range.mpr (Nat.mod_lt _ hq.pos))
    refine (Finset.sum_congr rfl ?_).trans h.symm
    intro j _
    congr 1
  rw [Finset.sum_congr rfl (g := fun _ => (rowClassQ87C1 q 0 A).card)
    (fun j hj => hsibling j (Finset.mem_range.mp hj)),
    Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
  rw [hsibling α hα]
  exact hsum

/-! ## Lemma 4.2: row classes and commuting column projections -/

/-- If `s ≢ t (mod ℓ^v)` then `(s-t).val ≢ 0 (mod ℓ^v)`. -/
theorem val_sub_mod_ne87C1 {ℓ B v : ℕ} (hℓ : 0 < ℓ) (hv : v ≤ B)
    {s t : ZMod (ℓ ^ B)} (h : s.val % ℓ ^ v ≠ t.val % ℓ ^ v) :
    (s - t).val % ℓ ^ v ≠ 0 := by
  haveI : NeZero (ℓ ^ B) := ⟨pow_ne_zero B hℓ.ne'⟩
  haveI : NeZero (ℓ ^ v) := ⟨pow_ne_zero v hℓ.ne'⟩
  intro h0
  apply h
  have hdvd : ℓ ^ v ∣ ℓ ^ B := pow_dvd_pow ℓ hv
  have hcast : ((s.val : ℕ) : ZMod (ℓ ^ v)) = ((t.val : ℕ) : ZMod (ℓ ^ v)) := by
    have h1 : ZMod.castHom hdvd (ZMod (ℓ ^ v)) (s - t) = 0 := by
      have heq : ZMod.castHom hdvd (ZMod (ℓ ^ v)) (s - t)
          = (((s - t).val : ℕ) : ZMod (ℓ ^ v)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val (s - t)]
        rw [map_natCast]
      rw [heq]
      apply ZMod.val_injective
      rw [ZMod.val_natCast, h0, ZMod.val_zero]
    rw [map_sub] at h1
    have hs : ZMod.castHom hdvd (ZMod (ℓ ^ v)) s
        = ((s.val : ℕ) : ZMod (ℓ ^ v)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val s]
      rw [map_natCast]
    have ht : ZMod.castHom hdvd (ZMod (ℓ ^ v)) t
        = ((t.val : ℕ) : ZMod (ℓ ^ v)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val t]
      rw [map_natCast]
    rw [hs, ht, sub_eq_zero] at h1
    exact h1
  have hmodeq := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  exact hmodeq

theorem sum_char2_eq_of_invariant87C1 [NeZero (p ^ a)] [NeZero (q ^ b)]
    {T : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    {τ δ : ZMod (p ^ a) × ZMod (q ^ b)}
    (hinv : ∀ y, y ∈ T ↔ y + τ ∈ T) :
    ∑ y ∈ T, Paqbr83C3.char2 δ y
      = Paqbr83C3.char2 δ τ * ∑ y ∈ T, Paqbr83C3.char2 δ y := by
  have himage : T.image (· + τ) = T := by
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hinv z).mp hz
    · intro hy
      exact ⟨y - τ, (hinv (y - τ)).mpr (by simpa using hy), by abel⟩
  conv_lhs => rw [← himage]
  rw [Finset.sum_image (fun x _ y _ h => by
    have := congrArg (· - τ) h
    simpa using this), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [Paqbr86C1.char2_add_right86C1]
  ring

theorem sum_char2_eq_zero_of_invariant87C1 [NeZero (p ^ a)] [NeZero (q ^ b)]
    {T : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    {τ δ : ZMod (p ^ a) × ZMod (q ^ b)}
    (hinv : ∀ y, y ∈ T ↔ y + τ ∈ T)
    (hχ : Paqbr83C3.char2 δ τ ≠ 1) :
    ∑ y ∈ T, Paqbr83C3.char2 δ y = 0 := by
  have hsum := sum_char2_eq_of_invariant87C1 hinv (δ := δ)
  have h1 : (1 - Paqbr83C3.char2 δ τ)
      * ∑ y ∈ T, Paqbr83C3.char2 δ y = 0 := by
    linear_combination hsum
  exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr (Ne.symm hχ))

/-- `Π_{R₀}` entries vanish between distinct `C_{v,ε}` classes
(`1 ≤ v ≤ k`), by Lemma 4.1 periodicity (Lemma 4.2 proof). -/
theorem sum_residual_eq_zero87C1 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hb : 1 ≤ b) (hk : 1 ≤ k) (hka : k ≤ a)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hBzero : ∀ h < k, Paqbr83C3.fourier2 B
      (((p ^ h : ℕ) : ZMod (p ^ a)), 1) = 0)
    {v : ℕ} (hv : v ≤ k)
    {x x' : ZMod (p ^ a) × ZMod (q ^ b)}
    (hdiff : x.1.val % p ^ v ≠ x'.1.val % p ^ v) :
    ∑ y ∈ residual87C1 (p := p) (a := a) q b B,
      Paqbr83C3.char2 (x - x') y = 0 := by
  apply sum_char2_eq_zero_of_invariant87C1
    (τ := shiftP87C1 (q := q) (b := b) p a k)
  · intro y
    exact residual_periodic87C1 hp hq hpq hb hk hka hBzero y
  · rw [Paqbr83C3.char2_comm]
    apply char2_shiftP_ne_one87C1 hp hka
    intro hdvd
    have hmod : (x - x').1.val % p ^ v = 0 := by
      apply (Nat.dvd_iff_mod_eq_zero).mp
      exact dvd_trans (pow_dvd_pow p hv) hdvd
    have hne := val_sub_mod_ne87C1 (ℓ := p) (B := a) (v := v) hp.pos
      (le_trans hv hka) hdiff
    exact hne (by simpa [Prod.fst_sub] using hmod)

/-- `Π_S` entries vanish between distinct `C_{v,ε}` classes:
`Σ_S = Σ_B - Σ_{R₀}`, both zero (Lemma 4.2 proof). -/
theorem sum_completeQ_eq_zero87C1 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hb : 1 ≤ b) (hk : 1 ≤ k) (hka : k ≤ a)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B)
    (hBzero : ∀ h < k, Paqbr83C3.fourier2 B
      (((p ^ h : ℕ) : ZMod (p ^ a)), 1) = 0)
    {v : ℕ} (hv : v ≤ k)
    {x x' : ZMod (p ^ a) × ZMod (q ^ b)} (hx : x ∈ A) (hx' : x' ∈ A)
    (hdiff : x.1.val % p ^ v ≠ x'.1.val % p ^ v) :
    ∑ y ∈ completeQ87C1 (p := p) (a := a) q b B,
      Paqbr83C3.char2 (x - x') y = 0 := by
  have hxne : x ≠ x' := by
    intro heq
    apply hdiff
    rw [heq]
  have hBsum : ∑ y ∈ B, Paqbr83C3.char2 (x - x') y = 0 := by
    have h := Paqbr84C1.fourier2_sub_eq_zero_of_spectralPair2_symm
      hspec hx' hx (Ne.symm hxne)
    rw [← h]
    unfold Paqbr83C3.fourier2
    apply Finset.sum_congr rfl
    intro y _
    rw [Paqbr83C3.char2_comm]
  have hsplit := Finset.sum_sdiff (f := fun y =>
    Paqbr83C3.char2 (x - x') y) (completeQ_subset87C1 (B := B))
  rw [hBsum] at hsplit
  have hR := sum_residual_eq_zero87C1 hp hq hpq hb hk hka hBzero hv hdiff
  unfold residual87C1 at hR
  rw [hR, zero_add] at hsplit
  exact hsplit

/-- `D = S ∩ D_{v,u}` is invariant under the `q`-cycle shift
(Lemma 4.2 proof). -/
theorem mem_inter_completeQ_colClass_add_shiftQ87C1 (hq : q.Prime)
    (hb : 1 ≤ b)
    {B : Finset (ZMod (p ^ a) × ZMod (q ^ b))} {v u : ℕ}
    {y : ZMod (p ^ a) × ZMod (q ^ b)} :
    y + shiftQ87C1 (p := p) (a := a) q b
        ∈ completeQ87C1 (p := p) (a := a) q b B
          ∩ colClass87C1 p a v u B ↔
      y ∈ completeQ87C1 (p := p) (a := a) q b B
          ∩ colClass87C1 p a v u B := by
  have hfst : (y + shiftQ87C1 (p := p) (a := a) q b).1 = y.1 := by
    simp [shiftQ87C1, Prod.fst_add]
  constructor
  · intro h
    rw [Finset.mem_inter, mem_colClass87C1] at h ⊢
    refine ⟨(mem_completeQ_add_shiftQ87C1 hq hb).mp h.1, ?_, ?_⟩
    · exact (mem_completeQ87C1.mp
        ((mem_completeQ_add_shiftQ87C1 hq hb).mp h.1)).1
    · rw [hfst] at h
      exact h.2.2
  · intro h
    rw [Finset.mem_inter, mem_colClass87C1] at h ⊢
    refine ⟨(mem_completeQ_add_shiftQ87C1 hq hb).mpr h.1, ?_, ?_⟩
    · have hsub := (mem_completeQ87C1.mp h.1).2
      apply hsub
      rw [mem_qCycle87C1]
      exact ⟨1, hq.one_lt, by simp⟩
    · rw [hfst]
      exact h.2.2

/-- `Π_D` entries vanish between distinct `A_α` classes, by
`q`-cycle invariance of `D` (Lemma 4.2 proof). -/
theorem sum_inter_completeQ_colClass_eq_zero87C1 (hq : q.Prime)
    (hb : 1 ≤ b) [NeZero (p ^ a)] [NeZero (q ^ b)]
    {B : Finset (ZMod (p ^ a) × ZMod (q ^ b))} {v u : ℕ}
    {x x' : ZMod (p ^ a) × ZMod (q ^ b)}
    (hdiff : x.2.val % q ≠ x'.2.val % q) :
    ∑ y ∈ completeQ87C1 (p := p) (a := a) q b B
          ∩ colClass87C1 p a v u B,
      Paqbr83C3.char2 (x - x') y = 0 := by
  apply sum_char2_eq_zero_of_invariant87C1
    (τ := shiftQ87C1 (p := p) (a := a) q b)
  · intro y
    exact (mem_inter_completeQ_colClass_add_shiftQ87C1 (B := B)
      (v := v) (u := u) (y := y) hq hb).symm
  · rw [Paqbr83C3.char2_comm]
    apply char2_shiftQ_ne_one87C1 hq hb
    intro hdvd
    have hmod : (x - x').2.val % q = 0 :=
      (Nat.dvd_iff_mod_eq_zero).mp hdvd
    have hne := val_sub_mod_ne87C1 (ℓ := q) (B := b) (v := 1) hq.pos hb
      (by simpa using hdiff)
    exact hne (by simpa [Prod.snd_sub] using hmod)

/-! ## Diagonal projections and commutation criterion -/

theorem diagProj_mul_diagProj87C1
    {A X Y : Finset (ZMod (p ^ a) × ZMod (q ^ b))} :
    diagProj87C1 A X * diagProj87C1 A Y = diagProj87C1 A (X ∩ Y) := by
  ext x x'
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single x]
  · unfold diagProj87C1
    by_cases hxx' : x = x'
    · subst hxx'
      by_cases hxX : x.val ∈ X <;> by_cases hxY : x.val ∈ Y <;>
        simp [hxX, hxY]
    · simp [hxx']
  · intro z _ hzx
    unfold diagProj87C1
    simp [Ne.symm hzx]
  · simp

/-- Commutation criterion (§4.2, display before Lemma 4.2):
`E_X` commutes with `Π` iff the entries of `Π` between `X` and its
complement vanish. -/
theorem diagProj_commutes_of_vanish87C1 [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A X T : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hvanish : ∀ x x' : A,
      (x.val ∈ X ↔ x'.val ∈ X) ∨ colProj87C1 A T x x' = 0) :
    diagProj87C1 A X * colProj87C1 A T
      = colProj87C1 A T * diagProj87C1 A X := by
  ext x x'
  have hL : (diagProj87C1 A X * colProj87C1 A T) x x'
      = if x.val ∈ X then colProj87C1 A T x x' else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · unfold diagProj87C1
      by_cases hx : x.val ∈ X <;> simp [hx]
    · intro z _ hzx
      unfold diagProj87C1
      simp [Ne.symm hzx]
    · simp
  have hR : (colProj87C1 A T * diagProj87C1 A X) x x'
      = if x'.val ∈ X then colProj87C1 A T x x' else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single x']
    · unfold diagProj87C1
      by_cases hx' : x'.val ∈ X <;> simp [hx']
    · intro z _ hzx'
      unfold diagProj87C1
      simp [hzx']
    · simp
  rw [hL, hR]
  rcases hvanish x x' with hiff | hzero
  · by_cases hx : x.val ∈ X
    · rw [ite_eq_left hx, ite_eq_left (hiff.mp hx)]
    · have hx' : x'.val ∉ X := fun h => hx (hiff.mpr h)
      rw [ite_eq_right hx, ite_eq_right hx']
  · rw [hzero]
    split_ifs <;> simp

theorem colProj_eq_zero_of_sum_eq_zero87C1 [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A T : Finset (ZMod (p ^ a) × ZMod (q ^ b))} {x x' : A}
    (hsum : ∑ y ∈ T, Paqbr83C3.char2 (x.val - x'.val) y = 0) :
    colProj87C1 A T x x' = 0 := by
  unfold colProj87C1
  rw [hsum, mul_zero]

theorem pow_eq_pow_mod87C1 {z : ℂ} {n : ℕ} (hz : z ^ n = 1) (m : ℕ) :
    z ^ m = z ^ (m % n) := by
  conv_lhs => rw [← Nat.div_add_mod m n]
  rw [pow_add, pow_mul, hz, one_pow, one_mul]

/-- `Π_{D_{v,u}}` entries vanish between distinct `C_{v,ε}` classes
(`1 ≤ v ≤ a`, `u < p^{a-v}`): the `γ`-averaging step of Lemma 4.2.
Averaging over `t < p^{a-v}` extracts the column class; each
averaged frequency `δ + (t p^v, 0)` is a unit scaling of
`δ = x - x'` (since `v_p(δ_p) < v`), hence a Fourier zero of `B`
by row orthogonality and unit invariance. -/
theorem sum_colClass_eq_zero87C1 (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hv : 1 ≤ v) (hva : v ≤ a)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B)
    {u : ℕ} (hu : u < p ^ (a - v))
    {x x' : ZMod (p ^ a) × ZMod (q ^ b)} (hx : x ∈ A) (hx' : x' ∈ A)
    (hdiff : x.1.val % p ^ v ≠ x'.1.val % p ^ v) :
    ∑ y ∈ colClass87C1 p a v u B, Paqbr83C3.char2 (x - x') y = 0 := by
  classical
  set δ := x - x' with hδdef
  have hxne : x ≠ x' := by
    intro heq
    apply hdiff
    rw [heq]
  have hδval_ne : δ.1.val % p ^ v ≠ 0 := by
    have h := val_sub_mod_ne87C1 (ℓ := p) (B := a) (v := v) hp.pos hva hdiff
    simpa [hδdef, Prod.fst_sub] using h
  have hδ1ne : δ.1 ≠ 0 := by
    intro h0
    apply hδval_ne
    rw [h0]
    simp
  obtain ⟨s, u0, hs1, hsa, hu0cop, hδ1⟩ :=
    Paqbr86C1.exists_level_repr86C1 hp hδ1ne
  set e := a - s with hedef
  have hev : e < v := by
    by_contra hcon
    apply hδval_ne
    have hve : v ≤ e := Nat.le_of_not_lt hcon
    have hval : δ.1.val = (p ^ e * u0) % p ^ a := by
      rw [hδ1, ZMod.val_natCast]
    rw [hval, Nat.mod_mod_of_dvd _ (pow_dvd_pow p hva)]
    apply (Nat.dvd_iff_mod_eq_zero).mp
    exact dvd_trans (pow_dvd_pow p hve) (dvd_mul_right _ _)
  have hρ : IsPrimitiveRoot
      ((ZMod.stdAddChar (1 : ZMod (p ^ a))) ^ (p ^ v)) (p ^ (a - v)) := by
    have h := isPrimitiveRoot_stdAddChar_pow_sub87C1 (p := p) (a := a)
      (k := a - v) hp (by omega)
    rwa [Nat.sub_sub_self hva] at h
  set ρ : ℂ := (ZMod.stdAddChar (1 : ZMod (p ^ a))) ^ (p ^ v) with hρdef
  -- Each averaged frequency is a Fourier zero of `B`.
  have hfourier_zero : ∀ t : ℕ,
      Paqbr83C3.fourier2 B (δ + (((t * p ^ v : ℕ) : ZMod (p ^ a)), 0)) = 0 := by
    intro t
    obtain ⟨v0, hv0⟩ : ∃ v0 : ℕ,
        ((v0 * u0 : ℕ) : ZMod (p ^ a)) = 1 := by
      set unit := ZMod.unitOfCoprime u0 (hu0cop.pow_right a) with hunitdef
      refine ⟨((unit⁻¹ : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)).val, ?_⟩
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      have hspec_unit : ((unit : (ZMod (p ^ a))ˣ) : ZMod (p ^ a))
          = ((u0 : ℕ) : ZMod (p ^ a)) := by
        simp [hunitdef]
      rw [← hspec_unit, ← Units.val_mul]
      simp
    set w := 1 + t * p ^ (v - e) * v0 with hwdef
    have hwcop : Nat.Coprime w p := by
      refine ((hp.coprime_iff_not_dvd).mpr ?_).symm
      intro hdvd
      have hwform : w = 1 + p * (t * p ^ (v - e - 1) * v0) := by
        rw [hwdef]
        have hpow : p ^ (v - e) = p * p ^ (v - e - 1) := by
          conv_lhs => rw [show v - e = (v - e - 1) + 1 by omega, pow_succ']
        rw [hpow]
        ring
      have hmod : w % p = 1 := by
        rw [hwform, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hp.one_lt]
      rw [Nat.dvd_iff_mod_eq_zero] at hdvd
      omega
    have hwδ : w • δ.1 = δ.1 + ((t * p ^ v : ℕ) : ZMod (p ^ a)) := by
      have hv0' : ((v0 : ℕ) : ZMod (p ^ a)) * ((u0 : ℕ) : ZMod (p ^ a))
          = 1 := by
        rw [← Nat.cast_mul]
        exact hv0
      have hpow : ((p : ℕ) : ZMod (p ^ a)) ^ (v - e)
          * ((p : ℕ) : ZMod (p ^ a)) ^ e
          = ((p : ℕ) : ZMod (p ^ a)) ^ v := by
        rw [← pow_add, Nat.sub_add_cancel hev.le]
      rw [nsmul_eq_mul, hδ1, hwdef]
      push_cast
      linear_combination
        (t : ZMod (p ^ a)) * ((p : ℕ) : ZMod (p ^ a)) ^ (v - e)
            * ((p : ℕ) : ZMod (p ^ a)) ^ e * hv0'
          + (t : ZMod (p ^ a)) * hpow
    have hδzero : Paqbr83C3.fourier2 B δ = 0 := by
      have h := Paqbr84C1.fourier2_sub_eq_zero_of_spectralPair2_symm
        hspec hx' hx (Ne.symm hxne)
      exact h
    have hunit := Paqbr85D2.fourier2_unit_mul_eq_zero85D2 hp hq hpq B δ
      w 1 hwcop (Nat.coprime_one_left q) hδzero
    have hfreq : (w • δ.1, (1 : ℕ) • δ.2)
        = δ + (((t * p ^ v : ℕ) : ZMod (p ^ a)), 0) := by
      ext <;> simp [hwδ, Prod.fst_add, Prod.snd_add]
    rwa [hfreq] at hunit
  -- Annihilator extraction of the column class.
  have hextract : ((p ^ (a - v) : ℕ) : ℂ)
        * ∑ y ∈ colClass87C1 p a v u B, Paqbr83C3.char2 δ y
      = ∑ t ∈ Finset.range (p ^ (a - v)),
          ((ρ ^ u)⁻¹) ^ t
            * Paqbr83C3.fourier2 B (δ + (((t * p ^ v : ℕ) : ZMod (p ^ a)), 0)) := by
    have hexpand : ∀ t : ℕ,
        ((ρ ^ u)⁻¹) ^ t
            * Paqbr83C3.fourier2 B (δ + (((t * p ^ v : ℕ) : ZMod (p ^ a)), 0))
          = ∑ y ∈ B, Paqbr83C3.char2 δ y
              * (((ρ ^ u)⁻¹) * ρ ^ y.1.val) ^ t := by
      intro t
      unfold Paqbr83C3.fourier2
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      have hcharτ : Paqbr83C3.char2 y (((t * p ^ v : ℕ) : ZMod (p ^ a)), 0)
          = (ρ ^ y.1.val) ^ t := by
        unfold Paqbr83C3.char2
        simp only [mul_zero, AddChar.map_zero_eq_one, mul_one]
        rw [stdAddChar_mul_natCast87C1, hρdef, ← pow_mul, ← pow_mul]
        congr 1
        ring
      rw [Paqbr86C1.char2_add_right86C1, hcharτ,
        Paqbr83C3.char2_comm y δ, mul_pow]
      ring
    rw [Finset.sum_congr rfl (fun t _ => hexpand t), Finset.sum_comm]
    rw [Finset.mul_sum, colClass87C1, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y _
    rw [← Finset.mul_sum]
    have hinner : ∑ t ∈ Finset.range (p ^ (a - v)),
          (((ρ ^ u)⁻¹) * ρ ^ y.1.val) ^ t
        = if y.1.val % p ^ (a - v) = u then (p ^ (a - v) : ℕ) else 0 := by
      by_cases hcond : y.1.val % p ^ (a - v) = u
      · rw [ite_eq_left hcond]
        have hratio : ((ρ ^ u)⁻¹) * ρ ^ y.1.val = 1 := by
          rw [pow_eq_pow_mod87C1 hρ.pow_eq_one y.1.val, hcond,
            inv_mul_cancel₀]
          exact pow_ne_zero _ (hρ.ne_zero (pow_pos hp.pos _).ne')
        rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ))
          (fun t _ => by rw [hratio, one_pow]), Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, mul_one]
      · rw [ite_eq_right hcond]
        simp only [Nat.cast_zero]
        apply geom_sum_eq_zero_of_ne_one87C1
        · intro hratio
          apply hcond
          have hρy : ρ ^ y.1.val = ρ ^ u := by
            have hne : ρ ^ u ≠ 0 :=
              pow_ne_zero _ (hρ.ne_zero (pow_pos hp.pos _).ne')
            field_simp at hratio
            linear_combination hratio
          rw [pow_eq_pow_mod87C1 hρ.pow_eq_one y.1.val] at hρy
          exact hρ.pow_inj (Nat.mod_lt _ (pow_pos hp.pos _)) hu hρy
        · have hkey : ∀ m : ℕ, (ρ ^ m) ^ (p ^ (a - v)) = 1 := by
            intro m
            rw [← pow_mul, mul_comm m (p ^ (a - v)), pow_mul,
              hρ.pow_eq_one, one_pow]
          rw [mul_pow, inv_pow, hkey u, hkey y.1.val, inv_one, mul_one]
    rw [hinner]
    by_cases hcond : y.1.val % p ^ (a - v) = u
    · rw [ite_eq_left hcond, ite_eq_left hcond]
      push_cast
      ring
    · rw [ite_eq_right hcond, ite_eq_right hcond]
      simp
  have hfactor_ne : ((p ^ (a - v) : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (pow_pos hp.pos _).ne'
  have hsum0 : ((p ^ (a - v) : ℕ) : ℂ)
      * ∑ y ∈ colClass87C1 p a v u B, Paqbr83C3.char2 δ y = 0 := by
    rw [hextract]
    apply Finset.sum_eq_zero
    intro t _
    rw [hfourier_zero t, mul_zero]
  exact (mul_eq_zero.mp hsum0).resolve_left hfactor_ne

/-- `E_{C_{v,ε}}` commutes with `Π_{D_{v,u}}` (Lemma 4.2). -/
theorem diagProj_rowClassP_commutes_colProj_colClass87C1
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hv : 1 ≤ v) (hva : v ≤ a)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B)
    {ε u : ℕ} (hu : u < p ^ (a - v)) :
    diagProj87C1 A (rowClassP87C1 p v ε A)
        * colProj87C1 A (colClass87C1 p a v u B)
      = colProj87C1 A (colClass87C1 p a v u B)
        * diagProj87C1 A (rowClassP87C1 p v ε A) := by
  apply diagProj_commutes_of_vanish87C1
  intro x x'
  by_cases hval : x.val.1.val % p ^ v = x'.val.1.val % p ^ v
  · left
    simp only [mem_rowClassP87C1, x.property, x'.property, true_and, hval]
  · right
    apply colProj_eq_zero_of_sum_eq_zero87C1
    exact sum_colClass_eq_zero87C1 hp hq hpq hv hva hspec hu
      x.property x'.property hval

/-- `E_{C_{v,ε}}` commutes with `Π_S` (Lemma 4.2). -/
theorem diagProj_rowClassP_commutes_colProj_completeQ87C1
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hb : 1 ≤ b)
    (hk : 1 ≤ k) (hka : k ≤ a) (hv : v ≤ k)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B)
    (hBzero : ∀ h < k, Paqbr83C3.fourier2 B
      (((p ^ h : ℕ) : ZMod (p ^ a)), 1) = 0)
    {ε : ℕ} :
    diagProj87C1 A (rowClassP87C1 p v ε A)
        * colProj87C1 A (completeQ87C1 (p := p) (a := a) q b B)
      = colProj87C1 A (completeQ87C1 (p := p) (a := a) q b B)
        * diagProj87C1 A (rowClassP87C1 p v ε A) := by
  apply diagProj_commutes_of_vanish87C1
  intro x x'
  by_cases hval : x.val.1.val % p ^ v = x'.val.1.val % p ^ v
  · left
    simp only [mem_rowClassP87C1, x.property, x'.property, true_and, hval]
  · right
    apply colProj_eq_zero_of_sum_eq_zero87C1
    exact sum_completeQ_eq_zero87C1 hp hq hpq hb hk hka hspec hBzero hv
      x.property x'.property hval

/-- `E_{A_α}` commutes with `Π_D`, `D = S ∩ D_{v,u}` (Lemma 4.2). -/
theorem diagProj_rowClassQ_commutes_colProj_inter87C1
    (hq : q.Prime) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))} {α v u : ℕ} :
    diagProj87C1 A (rowClassQ87C1 q α A)
        * colProj87C1 A (completeQ87C1 (p := p) (a := a) q b B
            ∩ colClass87C1 p a v u B)
      = colProj87C1 A (completeQ87C1 (p := p) (a := a) q b B
            ∩ colClass87C1 p a v u B)
        * diagProj87C1 A (rowClassQ87C1 q α A) := by
  apply diagProj_commutes_of_vanish87C1
  intro x x'
  by_cases hval : x.val.2.val % q = x'.val.2.val % q
  · left
    simp only [mem_rowClassQ87C1, x.property, x'.property, true_and, hval]
  · right
    apply colProj_eq_zero_of_sum_eq_zero87C1
    exact sum_inter_completeQ_colClass_eq_zero87C1 hq hb hval

/-! ## Column projections as Gram matrices; `K_X` algebra -/

theorem star_specMat87C1 [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A D : Finset (ZMod (p ^ a) × ZMod (q ^ b))} (x : A) (y : D) :
    star (specMat87C1 A D x y)
      = ((Real.sqrt A.card : ℂ))⁻¹ * star (Paqbr83C3.char2 x.val y.val) := by
  unfold specMat87C1
  rw [star_mul, star_inv₀]
  have hstar : star ((Real.sqrt A.card : ℂ)) = (Real.sqrt A.card : ℂ) := by
    simp
  rw [hstar]
  ring

theorem inv_sqrt_mul_self87C1 (A : Finset (ZMod (p ^ a) × ZMod (q ^ b))) :
    ((Real.sqrt A.card : ℂ))⁻¹ * ((Real.sqrt A.card : ℂ))⁻¹
      = (A.card : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg A.card), Complex.ofReal_natCast]

/-- Columns of `U_D` are orthonormal when `D ⊆ B`:
`U_D^* U_D = I_D` (Lemma 4.2 proof). -/
theorem specMat_conjTranspose_mul_self87C1 [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B D : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B) (hD : D ⊆ B)
    (hA : A.Nonempty) :
    (specMat87C1 A D)ᴴ * specMat87C1 A D = 1 := by
  ext y z
  rw [Matrix.mul_apply]
  have hterm : ∀ x : A,
      (specMat87C1 A D)ᴴ y x * specMat87C1 A D x z
        = (A.card : ℂ)⁻¹
          * (star (Paqbr83C3.char2 x.val y.val)
            * Paqbr83C3.char2 x.val z.val) := by
    intro x
    rw [Matrix.conjTranspose_apply, star_specMat87C1]
    unfold specMat87C1
    calc ((Real.sqrt A.card : ℂ))⁻¹ * star (Paqbr83C3.char2 x.val y.val)
          * (((Real.sqrt A.card : ℂ))⁻¹ * Paqbr83C3.char2 x.val z.val)
        = (((Real.sqrt A.card : ℂ))⁻¹ * ((Real.sqrt A.card : ℂ))⁻¹)
          * (star (Paqbr83C3.char2 x.val y.val)
            * Paqbr83C3.char2 x.val z.val) := by ring
      _ = (A.card : ℂ)⁻¹
          * (star (Paqbr83C3.char2 x.val y.val)
            * Paqbr83C3.char2 x.val z.val) := by
          rw [inv_sqrt_mul_self87C1]
  rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Finset.mul_sum]
  have hsum_attach : ∑ x : A,
        star (Paqbr83C3.char2 x.val y.val) * Paqbr83C3.char2 x.val z.val
      = ∑ x ∈ A, star (Paqbr83C3.char2 x y.val)
          * Paqbr83C3.char2 x z.val := by
    have huniv : (Finset.univ : Finset A) = A.attach := by
      ext x
      simp
    rw [huniv]
    exact Finset.sum_attach A (fun x =>
      star (Paqbr83C3.char2 x y.val) * Paqbr83C3.char2 x z.val)
  rw [hsum_attach]
  by_cases hyz : y = z
  · subst hyz
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ))
      (fun x _ => Paqbr86C1.star_mul_self_char2_86C1 x y.val),
      Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Matrix.one_apply_eq]
    have hcard : (A.card : ℂ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr hA).ne'
    field_simp
  · have hyz' : y.val ≠ z.val := fun h => hyz (Subtype.ext h)
    rw [hspec.2.1 y.val (hD y.property) z.val (hD z.property) hyz',
      mul_zero, Matrix.one_apply_ne hyz]

/-- `Π_D = U_D U_D^*` (paper (4.3) and Lemma 4.2 proof). -/
theorem colProj_eq_specMat_mul_conjTranspose87C1
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A D : Finset (ZMod (p ^ a) × ZMod (q ^ b))} :
    colProj87C1 A D = specMat87C1 A D * (specMat87C1 A D)ᴴ := by
  ext x x'
  rw [Matrix.mul_apply]
  have hterm : ∀ y : D,
      specMat87C1 A D x y * (specMat87C1 A D)ᴴ y x'
        = (A.card : ℂ)⁻¹ * Paqbr83C3.char2 (x.val - x'.val) y.val := by
    intro y
    rw [Matrix.conjTranspose_apply, star_specMat87C1, char2_sub_left87C1]
    unfold specMat87C1
    calc ((Real.sqrt A.card : ℂ))⁻¹ * Paqbr83C3.char2 x.val y.val
          * (((Real.sqrt A.card : ℂ))⁻¹
            * star (Paqbr83C3.char2 x'.val y.val))
        = (((Real.sqrt A.card : ℂ))⁻¹ * ((Real.sqrt A.card : ℂ))⁻¹)
          * (Paqbr83C3.char2 x.val y.val
            * star (Paqbr83C3.char2 x'.val y.val)) := by ring
      _ = (A.card : ℂ)⁻¹ * (Paqbr83C3.char2 x.val y.val
            * star (Paqbr83C3.char2 x'.val y.val)) := by
          rw [inv_sqrt_mul_self87C1]
  rw [Finset.sum_congr rfl (fun y _ => hterm y), ← Finset.mul_sum]
  unfold colProj87C1
  congr 1
  simp [Finset.sum_attach]

/-- `Π_{T₁} Π_{T₂} = Π_{T₁ ∩ T₂}` for `T₁, T₂ ⊆ B`, by column
orthonormality (Lemma 4.2 proof: `Π_S Π_{D_{v,u}} = Π_D`). -/
theorem colProj_mul_colProj87C1 [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B T₁ T₂ : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B) (hT₁ : T₁ ⊆ B) (hT₂ : T₂ ⊆ B)
    (hA : A.Nonempty) :
    colProj87C1 A T₁ * colProj87C1 A T₂ = colProj87C1 A (T₁ ∩ T₂) := by
  classical
  ext x x'
  have hcard : (A.card : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hA).ne'
  rw [Matrix.mul_apply]
  have hterm : ∀ z : A,
      colProj87C1 A T₁ x z * colProj87C1 A T₂ z x'
        = ((A.card : ℂ)⁻¹ * (A.card : ℂ)⁻¹)
          * ∑ y ∈ T₁, ∑ w ∈ T₂,
            (Paqbr83C3.char2 x.val y * star (Paqbr83C3.char2 x'.val w))
              * (star (Paqbr83C3.char2 z.val y)
                * Paqbr83C3.char2 z.val w) := by
    intro z
    unfold colProj87C1
    calc ((A.card : ℂ)⁻¹
            * ∑ y ∈ T₁, Paqbr83C3.char2 (x.val - z.val) y)
          * ((A.card : ℂ)⁻¹
            * ∑ w ∈ T₂, Paqbr83C3.char2 (z.val - x'.val) w)
        = ((A.card : ℂ)⁻¹ * (A.card : ℂ)⁻¹)
          * ((∑ y ∈ T₁, Paqbr83C3.char2 (x.val - z.val) y)
            * ∑ w ∈ T₂, Paqbr83C3.char2 (z.val - x'.val) w) := by ring
      _ = ((A.card : ℂ)⁻¹ * (A.card : ℂ)⁻¹)
          * ∑ y ∈ T₁, ∑ w ∈ T₂,
            Paqbr83C3.char2 (x.val - z.val) y
              * Paqbr83C3.char2 (z.val - x'.val) w := by
          rw [Finset.sum_mul_sum]
      _ = ((A.card : ℂ)⁻¹ * (A.card : ℂ)⁻¹)
          * ∑ y ∈ T₁, ∑ w ∈ T₂,
            (Paqbr83C3.char2 x.val y * star (Paqbr83C3.char2 x'.val w))
              * (star (Paqbr83C3.char2 z.val y)
                * Paqbr83C3.char2 z.val w) := by
          congr 1
          apply Finset.sum_congr rfl
          intro y _
          apply Finset.sum_congr rfl
          intro w _
          rw [char2_sub_left87C1, char2_sub_left87C1]
          ring
  rw [Finset.sum_congr rfl (fun z _ => hterm z), ← Finset.mul_sum,
    Finset.sum_comm]
  rw [Finset.sum_congr rfl (g := fun y =>
    ∑ w ∈ T₂, ∑ z : A,
      (Paqbr83C3.char2 x.val y * star (Paqbr83C3.char2 x'.val w))
        * (star (Paqbr83C3.char2 z.val y) * Paqbr83C3.char2 z.val w))
    (fun y _ => Finset.sum_comm)]
  have hinner : ∀ y ∈ T₁, ∀ w ∈ T₂,
      ∑ z : A, (Paqbr83C3.char2 x.val y
            * star (Paqbr83C3.char2 x'.val w))
          * (star (Paqbr83C3.char2 z.val y) * Paqbr83C3.char2 z.val w)
        = (Paqbr83C3.char2 x.val y * star (Paqbr83C3.char2 x'.val w))
          * (if y = w then (A.card : ℂ) else 0) := by
    intro y hy w hw
    rw [← Finset.mul_sum]
    have hsum_attach : ∑ z : A,
          star (Paqbr83C3.char2 z.val y) * Paqbr83C3.char2 z.val w
        = ∑ z ∈ A, star (Paqbr83C3.char2 z y) * Paqbr83C3.char2 z w := by
      have huniv : (Finset.univ : Finset A) = A.attach := by
        ext x
        simp
      rw [huniv]
      exact Finset.sum_attach A (fun z =>
        star (Paqbr83C3.char2 z y) * Paqbr83C3.char2 z w)
    rw [hsum_attach]
    by_cases hyw : y = w
    · subst hyw
      rw [ite_eq_left rfl, Finset.sum_congr rfl (g := fun _ => (1 : ℂ))
        (fun z _ => Paqbr86C1.star_mul_self_char2_86C1 z y),
        Finset.sum_const, nsmul_eq_mul, mul_one]
    · rw [ite_eq_right hyw,
        hspec.2.1 y (hT₁ hy) w (hT₂ hw) hyw, mul_zero]
  rw [Finset.sum_congr rfl (fun y hy =>
    Finset.sum_congr rfl (fun w hw => hinner y hy w hw))]
  have hsum_w : ∀ y ∈ T₁,
      ∑ w ∈ T₂, (Paqbr83C3.char2 x.val y
            * star (Paqbr83C3.char2 x'.val w))
          * (if y = w then (A.card : ℂ) else 0)
        = if y ∈ T₂ then
            (Paqbr83C3.char2 x.val y * star (Paqbr83C3.char2 x'.val y))
              * A.card
          else 0 := by
    intro y _
    rw [Finset.sum_congr rfl (g := fun w =>
      if y = w then
        (Paqbr83C3.char2 x.val y * star (Paqbr83C3.char2 x'.val w))
          * A.card
      else 0) (fun w _ => by
        by_cases hyw : y = w <;> simp [hyw])]
    exact Finset.sum_ite_eq T₂ y _
  rw [Finset.sum_congr rfl (fun y hy => hsum_w y hy)]
  have hfilter : ∑ y ∈ T₁, (if y ∈ T₂ then
        (Paqbr83C3.char2 x.val y * star (Paqbr83C3.char2 x'.val y))
          * A.card
      else 0)
      = ∑ y ∈ T₁ ∩ T₂,
        (Paqbr83C3.char2 x.val y * star (Paqbr83C3.char2 x'.val y))
          * A.card := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
  rw [hfilter, ← Finset.sum_mul]
  unfold colProj87C1
  rw [Finset.sum_congr rfl (g := fun y =>
    Paqbr83C3.char2 x.val y * star (Paqbr83C3.char2 x'.val y))
    (fun y _ => char2_sub_left87C1 x.val x'.val y)]
  field_simp

/-- **Lemma 4.2 (commutation)**: `Π_D` commutes with `E_X` for
`D = S ∩ D_{v,u}`, `X = X_{v,ε,α}`, `1 ≤ v ≤ k`, `u < p^{a-v}`. -/
theorem diagProj_rowClass_commutes_colProj_inter87C1
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hb : 1 ≤ b)
    (hk : 1 ≤ k) (hka : k ≤ a) (hv1 : 1 ≤ v) (hvk : v ≤ k)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B) (hA : A.Nonempty)
    (hBzero : ∀ h < k, Paqbr83C3.fourier2 B
      (((p ^ h : ℕ) : ZMod (p ^ a)), 1) = 0)
    {ε α u : ℕ} (hu : u < p ^ (a - v)) :
    diagProj87C1 A (rowClass87C1 p q v ε α A)
        * colProj87C1 A (completeQ87C1 (p := p) (a := a) q b B
            ∩ colClass87C1 p a v u B)
      = colProj87C1 A (completeQ87C1 (p := p) (a := a) q b B
            ∩ colClass87C1 p a v u B)
        * diagProj87C1 A (rowClass87C1 p q v ε α A) := by
  have hC : diagProj87C1 A (rowClassP87C1 p v ε A)
        * colProj87C1 A (completeQ87C1 (p := p) (a := a) q b B
            ∩ colClass87C1 p a v u B)
      = colProj87C1 A (completeQ87C1 (p := p) (a := a) q b B
            ∩ colClass87C1 p a v u B)
        * diagProj87C1 A (rowClassP87C1 p v ε A) := by
    rw [← colProj_mul_colProj87C1 (T₁ :=
        completeQ87C1 (p := p) (a := a) q b B)
      (T₂ := colClass87C1 p a v u B) hspec completeQ_subset87C1
      (Finset.filter_subset _ _) hA]
    have h1 := diagProj_rowClassP_commutes_colProj_completeQ87C1
      hp hq hpq hb hk hka hvk hspec hBzero (ε := ε)
    have h2 := diagProj_rowClassP_commutes_colProj_colClass87C1
      hp hq hpq hv1 (le_trans hvk hka) hspec hu (ε := ε)
    calc diagProj87C1 A (rowClassP87C1 p v ε A)
          * (colProj87C1 A (completeQ87C1 (p := p) (a := a) q b B)
            * colProj87C1 A (colClass87C1 p a v u B))
        = (diagProj87C1 A (rowClassP87C1 p v ε A)
            * colProj87C1 A (completeQ87C1 (p := p) (a := a) q b B))
          * colProj87C1 A (colClass87C1 p a v u B) := by
          rw [Matrix.mul_assoc]
      _ = (colProj87C1 A (completeQ87C1 (p := p) (a := a) q b B)
            * diagProj87C1 A (rowClassP87C1 p v ε A))
          * colProj87C1 A (colClass87C1 p a v u B) := by rw [h1]
      _ = colProj87C1 A (completeQ87C1 (p := p) (a := a) q b B)
          * (diagProj87C1 A (rowClassP87C1 p v ε A)
            * colProj87C1 A (colClass87C1 p a v u B)) := by
          rw [Matrix.mul_assoc]
      _ = colProj87C1 A (completeQ87C1 (p := p) (a := a) q b B)
          * (colProj87C1 A (colClass87C1 p a v u B)
            * diagProj87C1 A (rowClassP87C1 p v ε A)) := by rw [h2]
      _ = (colProj87C1 A (completeQ87C1 (p := p) (a := a) q b B)
            * colProj87C1 A (colClass87C1 p a v u B))
          * diagProj87C1 A (rowClassP87C1 p v ε A) := by
          rw [Matrix.mul_assoc]
  have hQ := diagProj_rowClassQ_commutes_colProj_inter87C1 hq hb
    (A := A) (B := B) (α := α) (v := v) (u := u)
  have hX : diagProj87C1 A (rowClass87C1 p q v ε α A)
      = diagProj87C1 A (rowClassP87C1 p v ε A)
        * diagProj87C1 A (rowClassQ87C1 q α A) := by
    rw [rowClass_eq_inter87C1, diagProj_mul_diagProj87C1]
  rw [hX]
  calc (diagProj87C1 A (rowClassP87C1 p v ε A)
        * diagProj87C1 A (rowClassQ87C1 q α A))
        * colProj87C1 A (completeQ87C1 (p := p) (a := a) q b B
            ∩ colClass87C1 p a v u B)
      = diagProj87C1 A (rowClassP87C1 p v ε A)
        * (diagProj87C1 A (rowClassQ87C1 q α A)
          * colProj87C1 A (completeQ87C1 (p := p) (a := a) q b B
              ∩ colClass87C1 p a v u B)) := by rw [Matrix.mul_assoc]
    _ = diagProj87C1 A (rowClassP87C1 p v ε A)
        * (colProj87C1 A (completeQ87C1 (p := p) (a := a) q b B
              ∩ colClass87C1 p a v u B)
          * diagProj87C1 A (rowClassQ87C1 q α A)) := by rw [hQ]
    _ = (diagProj87C1 A (rowClassP87C1 p v ε A)
          * colProj87C1 A (completeQ87C1 (p := p) (a := a) q b B
              ∩ colClass87C1 p a v u B))
        * diagProj87C1 A (rowClassQ87C1 q α A) := by
        rw [Matrix.mul_assoc]
    _ = (colProj87C1 A (completeQ87C1 (p := p) (a := a) q b B
            ∩ colClass87C1 p a v u B)
          * diagProj87C1 A (rowClassP87C1 p v ε A))
        * diagProj87C1 A (rowClassQ87C1 q α A) := by rw [hC]
    _ = colProj87C1 A (completeQ87C1 (p := p) (a := a) q b B
            ∩ colClass87C1 p a v u B)
        * (diagProj87C1 A (rowClassP87C1 p v ε A)
          * diagProj87C1 A (rowClassQ87C1 q α A)) := by
        rw [Matrix.mul_assoc]

/-- **Lemma 4.2, equation (4.4)**: `K_X K_{X'} = K_{X ∩ X'}` when
`Π_D` commutes with `E_{X'}`. -/
theorem compress_mul87C1 [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B D X X' : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B) (hD : D ⊆ B)
    (hA : A.Nonempty)
    (hcomm : diagProj87C1 A X' * colProj87C1 A D
      = colProj87C1 A D * diagProj87C1 A X') :
    compress87C1 A B D X * compress87C1 A B D X'
      = compress87C1 A B D (X ∩ X') := by
  unfold compress87C1
  have hUU : (specMat87C1 A D)ᴴ * specMat87C1 A D = 1 :=
    specMat_conjTranspose_mul_self87C1 hspec hD hA
  have hPi : colProj87C1 A D
      = specMat87C1 A D * (specMat87C1 A D)ᴴ :=
    colProj_eq_specMat_mul_conjTranspose87C1
  calc ((specMat87C1 A D)ᴴ * diagProj87C1 A X * specMat87C1 A D)
        * ((specMat87C1 A D)ᴴ * diagProj87C1 A X' * specMat87C1 A D)
      = (specMat87C1 A D)ᴴ * diagProj87C1 A X
          * (specMat87C1 A D * (specMat87C1 A D)ᴴ)
          * diagProj87C1 A X' * specMat87C1 A D := by
        simp only [Matrix.mul_assoc]
    _ = (specMat87C1 A D)ᴴ * diagProj87C1 A X * colProj87C1 A D
          * diagProj87C1 A X' * specMat87C1 A D := by rw [← hPi]
    _ = (specMat87C1 A D)ᴴ * diagProj87C1 A X
          * (colProj87C1 A D * diagProj87C1 A X')
          * specMat87C1 A D := by simp only [Matrix.mul_assoc]
    _ = (specMat87C1 A D)ᴴ * diagProj87C1 A X
          * (diagProj87C1 A X' * colProj87C1 A D)
          * specMat87C1 A D := by rw [← hcomm]
    _ = (specMat87C1 A D)ᴴ * (diagProj87C1 A X * diagProj87C1 A X')
          * (specMat87C1 A D * (specMat87C1 A D)ᴴ)
          * specMat87C1 A D := by
        rw [hPi]
        simp only [Matrix.mul_assoc]
    _ = (specMat87C1 A D)ᴴ * diagProj87C1 A (X ∩ X')
          * ((specMat87C1 A D * (specMat87C1 A D)ᴴ)
            * specMat87C1 A D) := by
        rw [diagProj_mul_diagProj87C1]
        simp only [Matrix.mul_assoc]
    _ = (specMat87C1 A D)ᴴ * diagProj87C1 A (X ∩ X')
          * specMat87C1 A D := by
        have hUUU : (specMat87C1 A D * (specMat87C1 A D)ᴴ)
            * specMat87C1 A D = specMat87C1 A D := by
          rw [Matrix.mul_assoc, hUU, Matrix.mul_one]
        rw [hUUU, Matrix.mul_assoc]

theorem compress_empty87C1 [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B D : Finset (ZMod (p ^ a) × ZMod (q ^ b))} :
    compress87C1 A B D ∅ = 0 := by
  ext x y
  simp [compress87C1, diagProj87C1, Matrix.mul_apply]

/-- The compressions of the row classes at level `v` sum to `I_D`
(Lemma 4.2, final assertion). -/
theorem sum_compress_rowClass87C1 (hp : p.Prime) (hq : q.Prime)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B D : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B) (hD : D ⊆ B)
    (hA : A.Nonempty) :
    ∑ ε ∈ Finset.range (p ^ v), ∑ α ∈ Finset.range q,
      compress87C1 A B D (rowClass87C1 p q v ε α A) = 1 := by
  classical
  have hE : ∑ ε ∈ Finset.range (p ^ v), ∑ α ∈ Finset.range q,
        diagProj87C1 A (rowClass87C1 p q v ε α A) = 1 := by
    ext x x'
    rw [Matrix.sum_apply]
    rw [Finset.sum_congr rfl (g := fun ε =>
      ∑ α ∈ Finset.range q,
        diagProj87C1 A (rowClass87C1 p q v ε α A) x x')
      (fun ε _ => Matrix.sum_apply ..)]
    rw [← Finset.sum_product']
    by_cases hxx' : x = x'
    · subst hxx'
      rw [Matrix.one_apply_eq]
      rw [Finset.sum_eq_single (x.val.1.val % p ^ v, x.val.2.val % q)]
      · unfold diagProj87C1
        simp [mem_rowClass87C1, x.property]
      · intro εα hεα hne
        obtain ⟨ε, α⟩ := εα
        unfold diagProj87C1
        rw [ite_eq_right]
        rintro ⟨-, hmem⟩
        apply hne
        rw [mem_rowClass87C1] at hmem
        simp [hmem.2.1, hmem.2.2]
      · intro hnot
        exfalso
        apply hnot
        simp [Finset.mem_product, Nat.mod_lt _ (pow_pos hp.pos v),
          Nat.mod_lt _ hq.pos]
    · rw [Matrix.one_apply_ne hxx']
      apply Finset.sum_eq_zero
      intro εα _
      obtain ⟨ε, α⟩ := εα
      unfold diagProj87C1
      rw [ite_eq_right]
      rintro ⟨h, -⟩
      exact hxx' h
  calc ∑ ε ∈ Finset.range (p ^ v), ∑ α ∈ Finset.range q,
        compress87C1 A B D (rowClass87C1 p q v ε α A)
      = (specMat87C1 A D)ᴴ
          * (∑ ε ∈ Finset.range (p ^ v), ∑ α ∈ Finset.range q,
            diagProj87C1 A (rowClass87C1 p q v ε α A))
          * specMat87C1 A D := by
        simp only [Matrix.mul_sum, Matrix.sum_mul, compress87C1]
    _ = (specMat87C1 A D)ᴴ * specMat87C1 A D := by
        rw [hE, Matrix.mul_one]
    _ = 1 := specMat_conjTranspose_mul_self87C1 hspec hD hA



/-! ## Representatives of complete `q`-cycles and cycle DFT (§4.3) -/

/-- The representative of the complete `q`-cycle through `y` chosen in
§4.3: same `p`-coordinate, `q`-coordinate reduced modulo `q^{b-1}`. -/
def repQ87C1 (q b : ℕ) (y : ZMod (p ^ a) × ZMod (q ^ b)) :
    ZMod (p ^ a) × ZMod (q ^ b) :=
  (y.1, ((y.2.val % q ^ (b - 1) : ℕ) : ZMod (q ^ b)))

theorem repQ_fst87C1 (y : ZMod (p ^ a) × ZMod (q ^ b)) :
    (repQ87C1 q b y).1 = y.1 := rfl

theorem repQ_snd_val87C1 (hq : q.Prime) (hb : 1 ≤ b)
    [NeZero (q ^ b)] (y : ZMod (p ^ a) × ZMod (q ^ b)) :
    (repQ87C1 q b y).2.val = y.2.val % q ^ (b - 1) := by
  unfold repQ87C1
  apply ZMod.val_natCast_of_lt
  have hm : 0 < q ^ (b - 1) := pow_pos hq.pos _
  have hle : q ^ (b - 1) ≤ q ^ b :=
    Nat.pow_le_pow_right hq.pos (by omega)
  exact lt_of_lt_of_le (Nat.mod_lt _ hm) hle

theorem mem_completeQ_add_nsmul_shiftQ87C1 (hq : q.Prime) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (y : ZMod (p ^ a) × ZMod (q ^ b)) (j : ℕ) :
    y + j • shiftQ87C1 (p := p) (a := a) q b
        ∈ completeQ87C1 (p := p) (a := a) q b B
      ↔ y ∈ completeQ87C1 (p := p) (a := a) q b B := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [succ_nsmul, ← add_assoc, mem_completeQ_add_shiftQ87C1 hq hb]
    exact ih

/-- The representative lies in the same complete `q`-cycle, hence in
`S` when `y ∈ S` (§4.3). -/
theorem repQ_mem_completeQ87C1 (hq : q.Prime) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    {y : ZMod (p ^ a) × ZMod (q ^ b)}
    (hy : y ∈ completeQ87C1 (p := p) (a := a) q b B) :
    repQ87C1 q b y ∈ completeQ87C1 (p := p) (a := a) q b B := by
  classical
  set m := q ^ (b - 1) with hmdef
  have hm : 0 < m := pow_pos hq.pos _
  have hqm : q ^ b = q * m := by
    rw [hmdef, ← pow_succ']
    congr 1
    omega
  have hval_lt : y.2.val < q ^ b := ZMod.val_lt y.2
  set j0 := y.2.val / m with hj0def
  have hj0 : j0 < q := by
    rw [hj0def, Nat.div_lt_iff_lt_mul hm]
    calc y.2.val < q ^ b := hval_lt
      _ = q * m := hqm
  set j := (q - j0) % q with hjdef
  have hrep : repQ87C1 q b y
      = y + j • shiftQ87C1 (p := p) (a := a) q b := by
    refine Prod.ext ?_ ?_
    · simp [repQ87C1, shiftQ87C1]
    show ((y.2.val % m : ℕ) : ZMod (q ^ b))
        = y.2 + (j • shiftQ87C1 (p := p) (a := a) q b).2
    rw [nsmul_shiftQ87C1]
    show ((y.2.val % m : ℕ) : ZMod (q ^ b))
        = y.2 + ((j * m : ℕ) : ZMod (q ^ b))
    have hcast : y.2 = ((y.2.val : ℕ) : ZMod (q ^ b)) := by
      simp
    conv_rhs => rw [hcast]
    rw [← Nat.cast_add]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    have hdecomp : y.2.val = j0 * m + y.2.val % m := by
      rw [hj0def, mul_comm (y.2.val / m) m]
      exact (Nat.div_add_mod _ _).symm
    have hlt2 : y.2.val % m < q ^ b :=
      lt_of_lt_of_le (Nat.mod_lt _ hm) (by
        rw [hqm]
        exact Nat.le_mul_of_pos_left m hq.pos)
    by_cases hj00 : j0 = 0
    · have hjj : j = 0 := by
        rw [hjdef, hj00, Nat.sub_zero, Nat.mod_self]
      have hvalm : y.2.val < m := by
        by_contra h
        have h : m ≤ y.2.val := Nat.le_of_not_lt h
        have h1 : 1 ≤ j0 := by
          rw [hj0def, Nat.one_le_div_iff hm]
          exact h
        omega
      rw [hjj, Nat.ModEq]
      simp only [zero_mul, add_zero]
      rw [Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hval_lt,
        Nat.mod_eq_of_lt hvalm]
    · have hqpos := hq.pos
      have hjj : j = q - j0 := by
        rw [hjdef, Nat.mod_eq_of_lt
          (Nat.sub_lt hq.pos (Nat.pos_of_ne_zero hj00))]
      have hsum : y.2.val + j * m = y.2.val % m + q * m := by
        rw [hjj, Nat.sub_mul]
        have hle : j0 * m ≤ q * m :=
          Nat.mul_le_mul_right m (le_of_lt hj0)
        omega
      rw [Nat.ModEq, hsum, Nat.mod_eq_of_lt hlt2, ← hqm,
        Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
  rw [hrep]
  exact (mem_completeQ_add_nsmul_shiftQ87C1 hq hb y j).mpr hy

/-- Uniqueness of the representative with `q`-coordinate in
`[0, q^{b-1})` in its residue class modulo `q^{b-1}` (§4.3). -/
theorem repQ_unique87C1 (_hq : q.Prime) (_hb : 1 ≤ b)
    [NeZero (q ^ b)] {y z : ZMod (p ^ a) × ZMod (q ^ b)}
    (h1 : z.1 = y.1) (hlt : z.2.val < q ^ (b - 1))
    (hcong : z.2.val % q ^ (b - 1) = y.2.val % q ^ (b - 1)) :
    z = repQ87C1 q b y := by
  refine Prod.ext ?_ ?_
  · exact h1
  show z.2 = ((y.2.val % q ^ (b - 1) : ℕ) : ZMod (q ^ b))
  have hzval : z.2.val = y.2.val % q ^ (b - 1) := by
    rw [← hcong, Nat.mod_eq_of_lt hlt]
  have hcast : z.2 = ((z.2.val : ℕ) : ZMod (q ^ b)) := by
    simp
  rw [hcast, hzval]

/-- **Cycle DFT concentration** (§4.3): the discrete Fourier transform
along a complete `q`-cycle of the character row `x` is supported in
the single channel `s ≡ x_q (mod q)`.  This is the entry computation
behind Lemma 4.3 and formula (4.7), in unnormalized form: with the
paper's `q^{-1/2}` Fourier matrix the matching channel carries
`q^{1/2} χ_y(x)` before the `c^{-1/2}` spectral normalization, i.e.
`μ^{-1/2} χ_y(x)` with `μ = c/q`. -/
theorem sum_char2_qCycle_dft87C1 (hq : q.Prime) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    (x y : ZMod (p ^ a) × ZMod (q ^ b)) {s : ℕ} (hs : s < q) :
    ∑ j ∈ Finset.range q,
        Paqbr83C3.char2 x (y + j • shiftQ87C1 (p := p) (a := a) q b)
          * (((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q ^ (b - 1)) ^ s)⁻¹ ^ j
      = if x.2.val % q = s then (q : ℂ) * Paqbr83C3.char2 x y else 0 := by
  classical
  set η : ℂ := (ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q ^ (b - 1) with hηdef
  have hη : IsPrimitiveRoot η q :=
    isPrimitiveRoot_stdAddChar_pow_pred87C1 hq hb
  have hterm : ∀ j : ℕ,
      Paqbr83C3.char2 x (y + j • shiftQ87C1 (p := p) (a := a) q b)
          * ((η ^ s)⁻¹) ^ j
        = Paqbr83C3.char2 x y * (η ^ x.2.val * (η ^ s)⁻¹) ^ j := by
    intro j
    rw [Paqbr86C1.char2_add_right86C1, nsmul_shiftQ87C1]
    have hchar : Paqbr83C3.char2 x (0, ((j * q ^ (b - 1) : ℕ) : ZMod (q ^ b)))
        = (η ^ x.2.val) ^ j := by
      unfold Paqbr83C3.char2
      simp only [mul_zero, AddChar.map_zero_eq_one, one_mul]
      rw [stdAddChar_mul_natCast87C1, hηdef, ← pow_mul, ← pow_mul]
      congr 1
      ring
    rw [hchar, mul_pow]
    ring
  rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.mul_sum]
  set r : ℂ := η ^ x.2.val * (η ^ s)⁻¹ with hrdef
  have hrq : r ^ q = 1 := by
    rw [hrdef, mul_pow, inv_pow, ← pow_mul, mul_comm x.2.val q, pow_mul,
      hη.pow_eq_one, one_pow, ← pow_mul, mul_comm s q, pow_mul,
      hη.pow_eq_one, one_pow, inv_one, mul_one]
  have hreq : r = 1 ↔ x.2.val % q = s := by
    constructor
    · intro hr
      have hpow : η ^ (x.2.val % q) = η ^ s := by
        have h1 : η ^ x.2.val = η ^ s := by
          have := hr
          rw [hrdef] at this
          field_simp at this
          exact (div_eq_one_iff_eq
            (pow_ne_zero _ (hη.ne_zero hq.pos.ne'))).mp this
        rw [← pow_eq_pow_mod87C1 hη.pow_eq_one x.2.val]
        exact h1
      exact hη.pow_inj (Nat.mod_lt _ hq.pos) hs hpow
    · intro hmod
      rw [hrdef, pow_eq_pow_mod87C1 hη.pow_eq_one x.2.val, hmod,
        mul_inv_cancel₀]
      exact pow_ne_zero _ (hη.ne_zero hq.pos.ne')
  by_cases hmod : x.2.val % q = s
  · rw [ite_eq_left hmod, hreq.mpr hmod]
    simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  · rw [ite_eq_right hmod]
    have hr1 : r ≠ 1 := fun hr => hmod (hreq.mp hr)
    rw [geom_sum_eq_zero_of_ne_one87C1 hr1 hrq, mul_zero]

/-- Spectral-matrix form of cycle DFT concentration: after the cycle
DFT, the representative row of `x ∈ A_α` is supported in channel `α`
with value `q · U_{x,y}` (unnormalized; §4.3, (4.7)). -/
theorem sum_specMat_qCycle_dft87C1 (hq : q.Prime) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (x : A) {y : ZMod (p ^ a) × ZMod (q ^ b)} (hy : y ∈ B)
    (hmem : ∀ j : ℕ, y + j • shiftQ87C1 (p := p) (a := a) q b ∈ B)
    {s : ℕ} (hs : s < q) :
    ∑ j ∈ Finset.range q,
        specMat87C1 A B x ⟨y + j • shiftQ87C1 (p := p) (a := a) q b,
            hmem j⟩
          * (((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q ^ (b - 1)) ^ s)⁻¹ ^ j
      = if x.val.2.val % q = s then
          (q : ℂ) * specMat87C1 A B x ⟨y, hy⟩
        else 0 := by
  unfold specMat87C1
  rw [Finset.sum_congr rfl (g := fun j =>
    ((Real.sqrt A.card : ℂ))⁻¹
      * (Paqbr83C3.char2 x.val
          (y + j • shiftQ87C1 (p := p) (a := a) q b)
        * (((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q ^ (b - 1)) ^ s)⁻¹ ^ j))
    (fun j _ => by ring), ← Finset.mul_sum,
    sum_char2_qCycle_dft87C1 hq hb x.val y hs]
  by_cases hmod : x.val.2.val % q = s <;> simp [hmod] <;> ring

/-- **Representative-row phase factorization (4.6)**: for a
representative column `y = (u + p^{a-v} n_y, z)` and a row `x` with
`x_p ≡ ε (mod p^v)`, `x_q = α + q·t(x)`, the character value splits
as a factor depending only on `x_p` and `u`, a diagonal phase
`ζ_{p^a}^{p^{a-v} ε n_y} ζ_{q^b}^{α z}` (the paper's
`ζ_{p^v}^{ε n_y} ζ_{q^b}^{α z}`), and `(ζ_{q^b}^q)^{t(x) z}` (the
paper's `ζ_{q^{b-1}}^{t(x) z}`). -/
theorem char2_rep_factor87C1 (_hp : p.Prime) (_hq : q.Prime)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {x y : ZMod (p ^ a) × ZMod (q ^ b)} {v ε α n t z u : ℕ}
    (hva : v ≤ a)
    (hy1 : y.1 = ((u + p ^ (a - v) * n : ℕ) : ZMod (p ^ a)))
    (hy2 : y.2 = ((z : ℕ) : ZMod (q ^ b)))
    (hx1 : x.1.val % p ^ v = ε) (hx2 : x.2.val = α + q * t) :
    Paqbr83C3.char2 x y
      = ZMod.stdAddChar (x.1 * ((u : ℕ) : ZMod (p ^ a)))
        * (((ZMod.stdAddChar (1 : ZMod (p ^ a))) ^ p ^ (a - v)) ^ (ε * n)
          * (ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ (α * z))
        * ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q) ^ (t * z) := by
  classical
  set ζp : ℂ := ZMod.stdAddChar (1 : ZMod (p ^ a)) with hζpdef
  set ζq : ℂ := ZMod.stdAddChar (1 : ZMod (q ^ b)) with hζqdef
  have hζp : IsPrimitiveRoot ζp (p ^ a) :=
    Paqbr84C1.isPrimitiveRoot_stdAddChar_one
  have hpfactor : ζp ^ (x.1.val * (u + p ^ (a - v) * n))
      = ζp ^ (x.1.val * u) * (ζp ^ p ^ (a - v)) ^ (ε * n) := by
    have hexp : x.1.val * (u + p ^ (a - v) * n)
        = x.1.val * u + p ^ (a - v) * (ε * n)
          + p ^ a * (x.1.val / p ^ v * n) := by
      have hdecomp : x.1.val = ε + p ^ v * (x.1.val / p ^ v) := by
        conv_lhs => rw [← Nat.mod_add_div x.1.val (p ^ v)]
        rw [hx1]
      have hpow : p ^ (a - v) * p ^ v = p ^ a := by
        rw [← pow_add]
        congr 1
        omega
      linear_combination (p ^ (a - v) * n) * hdecomp
        + (x.1.val / p ^ v * n) * hpow
    rw [hexp, pow_add, pow_add,
      pow_mul ζp (p ^ a) (x.1.val / p ^ v * n), hζp.pow_eq_one,
      one_pow, mul_one, pow_mul ζp (p ^ (a - v)) (ε * n)]
  have hqfactor : ζq ^ (x.2.val * z)
      = ζq ^ (α * z) * (ζq ^ q) ^ (t * z) := by
    rw [hx2]
    have hexp : (α + q * t) * z = α * z + q * (t * z) := by ring
    rw [hexp, pow_add, pow_mul ζq q (t * z)]
  unfold Paqbr83C3.char2
  rw [hy1, hy2, stdAddChar_mul_natCast87C1, stdAddChar_mul_natCast87C1,
    stdAddChar_mul_natCast87C1]
  show ζp ^ (x.1.val * (u + p ^ (a - v) * n)) * ζq ^ (x.2.val * z)
      = ζp ^ (x.1.val * u)
        * ((ζp ^ p ^ (a - v)) ^ (ε * n) * ζq ^ (α * z))
        * (ζq ^ q) ^ (t * z)
  rw [hpfactor, hqfactor]
  ring


/-! ## Assembled §4 first half from the explicit (1.4) input -/

/-- **Song–Wang §4 row compression, first half, assembled.**
The hypotheses are the actual minimal-counterexample structural
shape of §1.2(i)(ii) plus input (1.4), in product coordinates at the
chosen primitive representatives (see file header): `p < q` primes,
`1 ≤ k < K ≤ a`, `A[p^j] = 0` for `1 ≤ j ≤ k`, `A[p^{k+1}] ≠ 0`,
`B[N/p^h] = 0` for `h < k`, `A[p^K] ≠ 0`, `A[p^K q] = 0`, together
with `A[q] = 0`, `B[N] = B[q^b] = 0` (§1.2(i)) and `B` neither a
union of complete `p`-cycles nor of complete `q`-cycles (§1.2(ii)).
Hypotheses marked `_` are part of the literal (1.4)/§1.2 input shape
but are consumed only by the later §4.4/§5 steps, not by this first
half.  Conclusions: Lemma 4.1 (both parts), counts (4.2), Lemma 4.2
commutation for `1 ≤ v ≤ k`, the compression identity (4.4) and
`∑ K_{X_{v,ε,α}} = I_D`, cycle representatives, and cycle-DFT
concentration.  This does **not** prove `hTwoPrimary'` or PAQBR. -/
theorem rowCompression87C1 (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (K : ℕ)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B) (hA : A.Nonempty)
    (hk : 1 ≤ k) (hkK : k < K) (hKa : K ≤ a)
    (hAzero : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      Paqbr83C3.fourier2 A (((p ^ (a - j) : ℕ) : ZMod (p ^ a)), 0) = 0)
    (_hAk1 : Paqbr83C3.fourier2 A
      (((p ^ (a - (k + 1)) : ℕ) : ZMod (p ^ a)), 0) ≠ 0)
    (hBzero : ∀ h < k, Paqbr83C3.fourier2 B
      (((p ^ h : ℕ) : ZMod (p ^ a)), 1) = 0)
    (_hAK : Paqbr83C3.fourier2 A
      (((p ^ (a - K) : ℕ) : ZMod (p ^ a)), 0) ≠ 0)
    (_hAKq : Paqbr83C3.fourier2 A
      (((p ^ (a - K) : ℕ) : ZMod (p ^ a)),
        ((q ^ (b - 1) : ℕ) : ZMod (q ^ b))) = 0)
    (hAq : Paqbr83C3.fourier2 A
      (0, ((q ^ (b - 1) : ℕ) : ZMod (q ^ b))) = 0)
    (_hBN : Paqbr83C3.fourier2 B (1, 1) = 0)
    (_hBqb : Paqbr83C3.fourier2 B (0, 1) = 0)
    (hNotP : ¬ ∀ y ∈ B, pCycle87C1 (q := q) (b := b) p a y ⊆ B)
    (_hNotQ : ¬ ∀ y ∈ B, qCycle87C1 (p := p) (a := a) q b y ⊆ B) :
    (completeQ87C1 (p := p) (a := a) q b B).Nonempty
    ∧ (∀ x : ZMod (p ^ a) × ZMod (q ^ b),
        x ∈ residual87C1 (p := p) (a := a) q b B ↔
          x + shiftP87C1 (q := q) (b := b) p a k
            ∈ residual87C1 (p := p) (a := a) q b B)
    ∧ (∀ v : ℕ, v ≤ k → ∀ ε : ℕ, ε < p ^ v →
        p ^ v * (rowClassP87C1 p v ε A).card = A.card)
    ∧ (∀ α : ℕ, α < q → q * (rowClassQ87C1 q α A).card = A.card)
    ∧ (∀ v ε α u : ℕ, 1 ≤ v → v ≤ k → u < p ^ (a - v) →
        diagProj87C1 A (rowClass87C1 p q v ε α A)
            * colProj87C1 A (completeQ87C1 (p := p) (a := a) q b B
                ∩ colClass87C1 p a v u B)
          = colProj87C1 A (completeQ87C1 (p := p) (a := a) q b B
                ∩ colClass87C1 p a v u B)
            * diagProj87C1 A (rowClass87C1 p q v ε α A))
    ∧ (∀ v ε α ε' α' u : ℕ, 1 ≤ v → v ≤ k → u < p ^ (a - v) →
        compress87C1 A B (completeQ87C1 (p := p) (a := a) q b B
              ∩ colClass87C1 p a v u B) (rowClass87C1 p q v ε α A)
          * compress87C1 A B (completeQ87C1 (p := p) (a := a) q b B
              ∩ colClass87C1 p a v u B) (rowClass87C1 p q v ε' α' A)
          = compress87C1 A B (completeQ87C1 (p := p) (a := a) q b B
              ∩ colClass87C1 p a v u B)
              (rowClass87C1 p q v ε α A ∩ rowClass87C1 p q v ε' α' A))
    ∧ (∀ v u : ℕ,
        ∑ ε ∈ Finset.range (p ^ v), ∑ α ∈ Finset.range q,
          compress87C1 A B (completeQ87C1 (p := p) (a := a) q b B
            ∩ colClass87C1 p a v u B) (rowClass87C1 p q v ε α A) = 1)
    ∧ (∀ y ∈ completeQ87C1 (p := p) (a := a) q b B,
        repQ87C1 q b y ∈ completeQ87C1 (p := p) (a := a) q b B
        ∧ (repQ87C1 q b y).1 = y.1
        ∧ (repQ87C1 q b y).2.val = y.2.val % q ^ (b - 1)
        ∧ ∀ z : ZMod (p ^ a) × ZMod (q ^ b), z.1 = y.1 →
            z.2.val < q ^ (b - 1) →
            z.2.val % q ^ (b - 1) = y.2.val % q ^ (b - 1) →
            z = repQ87C1 q b y)
    ∧ (∀ (x y : ZMod (p ^ a) × ZMod (q ^ b)) (s : ℕ), s < q →
        ∑ j ∈ Finset.range q,
            Paqbr83C3.char2 x (y + j • shiftQ87C1 (p := p) (a := a) q b)
              * (((ZMod.stdAddChar (1 : ZMod (q ^ b)))
                  ^ q ^ (b - 1)) ^ s)⁻¹ ^ j
          = if x.2.val % q = s then (q : ℂ) * Paqbr83C3.char2 x y
            else 0) := by
  have hpq' : p ≠ q := ne_of_lt hpq
  have hka : k ≤ a := le_trans (le_of_lt hkK) hKa
  have hDsub : ∀ v u : ℕ,
      completeQ87C1 (p := p) (a := a) q b B
          ∩ colClass87C1 p a v u B ⊆ B :=
    fun v u => Finset.inter_subset_left.trans completeQ_subset87C1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact completeQ_nonempty87C1 hp hq hpq' hb hk hka hBzero hNotP
  · intro x
    exact residual_periodic87C1 hp hq hpq' hb hk hka hBzero x
  · exact card_rowClassP87C1 hp hka hAzero
  · intro α hα
    exact card_rowClassQ87C1 hq hb hAq hα
  · intro v ε α u hv1 hvk hu
    exact diagProj_rowClass_commutes_colProj_inter87C1 hp hq hpq' hb
      hk hka hv1 hvk hspec hA hBzero hu
  · intro v ε α ε' α' u hv1 hvk hu
    exact compress_mul87C1 hspec (hDsub v u) hA
      (diagProj_rowClass_commutes_colProj_inter87C1 hp hq hpq' hb
        hk hka hv1 hvk hspec hA hBzero hu)
  · intro v u
    exact sum_compress_rowClass87C1 hp hq hspec (hDsub v u) hA
  · intro y hy
    exact ⟨repQ_mem_completeQ87C1 hq hb hy, repQ_fst87C1 y,
      repQ_snd_val87C1 hq hb y,
      fun z h1 hlt hcong => repQ_unique87C1 hq hb h1 hlt hcong⟩
  · intro x y s hs
    exact sum_char2_qCycle_dft87C1 hq hb x y hs

/-- Regression: concrete singleton spectral pair in
`ZMod (2^2) × ZMod (3^1)`; truly calls the compression sum, the
`K_X K_{X'} = K_{X∩X'}` identity (via `E_{A_α}`/`Π_D` commutation),
cycle-DFT concentration, and representative uniqueness. -/
theorem regression87C1 :
    (∑ ε ∈ Finset.range (2 ^ 1), ∑ α ∈ Finset.range 3,
        compress87C1 ({(0, 0)} : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1)))
          {(0, 0)} {(0, 0)}
          (rowClass87C1 2 3 1 ε α {(0, 0)}) = 1)
    ∧ (compress87C1 ({(0, 0)} : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1)))
          {(0, 0)}
          (completeQ87C1 (p := 2) (a := 2) 3 1 {(0, 0)}
            ∩ colClass87C1 2 2 1 0 {(0, 0)})
          (rowClassQ87C1 3 0 {(0, 0)})
        * compress87C1 ({(0, 0)} : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1)))
          {(0, 0)}
          (completeQ87C1 (p := 2) (a := 2) 3 1 {(0, 0)}
            ∩ colClass87C1 2 2 1 0 {(0, 0)})
          (rowClassQ87C1 3 1 {(0, 0)})
        = compress87C1 ({(0, 0)} : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1)))
          {(0, 0)}
          (completeQ87C1 (p := 2) (a := 2) 3 1 {(0, 0)}
            ∩ colClass87C1 2 2 1 0 {(0, 0)})
          (rowClassQ87C1 3 0 {(0, 0)} ∩ rowClassQ87C1 3 1 {(0, 0)}))
    ∧ (∑ j ∈ Finset.range 3,
          Paqbr83C3.char2 (0, 0)
              ((0, 0) + j • shiftQ87C1 (p := 2) (a := 2) 3 1)
            * (((ZMod.stdAddChar (1 : ZMod (3 ^ 1)))
                ^ 3 ^ (1 - 1)) ^ 0)⁻¹ ^ j = 3)
    ∧ ((0, 0) : ZMod (2 ^ 2) × ZMod (3 ^ 1))
        = repQ87C1 3 1 (0, 2) := by
  have hspec : Paqbr83C3.SpectralPair2
      ({(0, 0)} : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))) {(0, 0)} := by
    refine ⟨rfl, ?_, ?_⟩ <;> intro x hx y hy hxy <;>
      simp at hx hy <;> subst hx <;> subst hy <;> exact absurd rfl hxy
  have hA : ({(0, 0)} : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1))).Nonempty :=
    ⟨(0, 0), by simp⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact sum_compress_rowClass87C1 (p := 2) (q := 3) (a := 2) (b := 1)
      (v := 1) (by norm_num) (by norm_num) hspec (by simp) hA
  · exact compress_mul87C1 hspec
      (Finset.inter_subset_left.trans completeQ_subset87C1) hA
      (diagProj_rowClassQ_commutes_colProj_inter87C1 (p := 2) (a := 2)
        (by norm_num) le_rfl)
  · have h := sum_char2_qCycle_dft87C1 (p := 2) (a := 2) (q := 3)
      (b := 1) (by norm_num) le_rfl (0, 0) (0, 0) (s := 0) (by norm_num)
    simpa [Paqbr83C3.char2] using h
  · exact repQ_unique87C1 (p := 2) (a := 2) (q := 3) (b := 1)
      (by norm_num) le_rfl rfl (by decide) (by decide)

#print axioms residual_periodic87C1
#print axioms completeQ_nonempty87C1
#print axioms card_rowClassP87C1
#print axioms card_rowClassQ87C1
#print axioms sum_colClass_eq_zero87C1
#print axioms diagProj_rowClass_commutes_colProj_inter87C1
#print axioms compress_mul87C1
#print axioms sum_compress_rowClass87C1
#print axioms sum_char2_qCycle_dft87C1
#print axioms sum_specMat_qCycle_dft87C1
#print axioms char2_rep_factor87C1
#print axioms rowCompression87C1
#print axioms regression87C1

end Paqbr87C1
