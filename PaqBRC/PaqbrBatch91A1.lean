module

public import Mathlib
public import PaqBRC.PaqbrBatch89B2

@[expose] public section

namespace Paqbr91A1

open Finset Matrix Polynomial
open Paqbr87B2 Paqbr89B2

attribute [local instance] Classical.propDecidable

/-!
# Batch91 A1: Song–Wang Lemma 2.5, one q-adic descent step

Faithful to arXiv:2611.38476v1 §2.4 (Lemma 2.5) and the batch91
paper guide §A.  At a parent residue class `z_ξ ≡ c (mod q^j)`,
`j < k`, a row fixed by the actual weighted projection
`P = proj87B2 ζ z (q^k) w` of the fractional-phase form
`v_ξ = A · η^{a0 t_ξ} · b_ξ`, where `η` is a primitive
`q^(e+k-j)`-th root (`h = q^e`, `s = q^(k-j)`, `η = ζ_{hs}`),
`t_ξ = ((z_ξ - c)/q^j mod q^(k-j))`, `q ∤ a0`, and
`b_ξ = f_ξ(θ) ∈ ℚ(θ)`, `θ = η^(q^(k-j))` a primitive `q^e`-th
root, restricts to a fixed row on every child class
`z_ξ ≡ c + d·q^j (mod q^(j+1))`, `d < q`.

Proof: compression equation on the parent class `J`; partition
`J` by `a0·t_ξ mod q`; each piece, divided by `A·η^ε`, has
coefficients in `ℚ(η^q)` (compression entries lie in `ℚ(ζ_s)`,
`b_ξ ∈ ℚ(θ)`, both inside `ℚ(η^q)` since `e ≥ 1`, `k - j ≥ 1`),
represented literally as `aeval (η^q) F_ε`, `F_ε ∈ ℚ[X]`;
89B2 `coeff_compare_basis89` (degree `q` extension,
`e + k - j ≥ 2`) separates the pieces; each piece row is then
inflated from the compression to the full row by the projection
norm identity (87B2 `fixed_of_restrict87B2`); multiplication by
the unit `a0` permutes the child residues.
-/

/-- The reduced frequency `t_ξ = ((z_ξ - c)/q^j) mod q^(k-j)`,
as a natural number in `[0, q^(k-j))` (exact `Int` ediv/emod). -/
def t91 (q k j c : ℕ) (z : ℤ) : ℕ :=
  (((z - (c : ℤ)) / ((q ^ j : ℕ) : ℤ)) % ((q ^ (k - j) : ℕ) : ℤ)).toNat

/-- Literal representability in `ℚ(ρ)`: `y = g(ρ)` for some
`g ∈ ℚ[X]`.  This is the form 89B2's coefficient comparison
consumes for coefficients in the base field `ℚ(η^q)`. -/
def aevalRep91 (ρ y : ℂ) : Prop :=
  ∃ g : ℚ[X], aeval ρ g = y

theorem aevalRep91_of_pow_eq_one {ρ : ℂ} {N : ℕ} (hN : N ≠ 0)
    (hρ : IsPrimitiveRoot ρ N) {y : ℂ} (hy : y ^ N = 1) :
    aevalRep91 ρ y := by
  have : NeZero N := ⟨hN⟩
  obtain ⟨i, _, hi⟩ := hρ.eq_pow_of_pow_eq_one hy
  exact ⟨X ^ i, by simp [hi]⟩

theorem aevalRep91_zero (ρ : ℂ) : aevalRep91 ρ 0 :=
  ⟨0, by simp⟩

theorem aevalRep91_rat (ρ : ℂ) (r : ℚ) : aevalRep91 ρ (r : ℂ) :=
  ⟨C r, by simp⟩

theorem aevalRep91_mul {ρ x y : ℂ} (hx : aevalRep91 ρ x)
    (hy : aevalRep91 ρ y) : aevalRep91 ρ (x * y) := by
  obtain ⟨g, hg⟩ := hx
  obtain ⟨h, hh⟩ := hy
  exact ⟨g * h, by rw [map_mul, hg, hh]⟩

theorem aevalRep91_sub {ρ x y : ℂ} (hx : aevalRep91 ρ x)
    (hy : aevalRep91 ρ y) : aevalRep91 ρ (x - y) := by
  obtain ⟨g, hg⟩ := hx
  obtain ⟨h, hh⟩ := hy
  exact ⟨g - h, by rw [map_sub, hg, hh]⟩

theorem aevalRep91_sum {ι : Type*} {ρ : ℂ} (s : Finset ι)
    (F : ι → ℂ) (hF : ∀ i ∈ s, aevalRep91 ρ (F i)) :
    aevalRep91 ρ (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using aevalRep91_zero ρ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    obtain ⟨g, hg⟩ := hF a (Finset.mem_insert_self a s)
    obtain ⟨h, hh⟩ := ih (fun i hi =>
      hF i (Finset.mem_insert_of_mem hi))
    exact ⟨g + h, by rw [map_add, hg, hh]⟩

/-- **Compression fact** (Lemma 2.5, zero-extension): a row `r`
supported in `J` whose compression `r_J P[J,J]` equals `r_J`
satisfies `rP = r` for an orthogonal projection `P`
(`r(I-P)r* = 0` and `I - P` a projection; 87B2 norm identity). -/
theorem fixed_of_compression91 {I : Type*} [Fintype I]
    [DecidableEq I] {P : Matrix I I ℂ} (hPh : Pᴴ = P)
    (hP : P * P = P) {r : I → ℂ} {J : Finset I}
    (hsupp : ∀ ξ ∉ J, r ξ = 0)
    (hcomp : ∀ κ ∈ J, ∑ ξ ∈ J, r ξ * P ξ κ = r κ) :
    Matrix.vecMul r P = r :=
  fixed_of_restrict87B2 hPh hP hsupp hcomp

/-- `η^q` is a primitive `q^(e+k-j-1)`-th root when `η` is a
primitive `q^(e+k-j)`-th root and `e + k - j ≥ 1`. -/
theorem isPrimitiveRoot_pow_q91 {q e k j : ℕ} (hq : q.Prime)
    (hℓ : 1 ≤ e + k - j) {η : ℂ}
    (hη : IsPrimitiveRoot η (q ^ (e + k - j))) :
    IsPrimitiveRoot (η ^ q) (q ^ (e + k - j - 1)) := by
  have h := hη.pow_of_dvd (p := q) hq.ne_zero
    ⟨q ^ (e + k - j - 1), by
      rw [← pow_succ']
      congr 1
      omega⟩
  have hdiv : q ^ (e + k - j) / q = q ^ (e + k - j - 1) := by
    have hb : q ^ (e + k - j) = q ^ (e + k - j - 1) * q := by
      conv_lhs => rw [show e + k - j = (e + k - j - 1) + 1 by omega,
        pow_succ]
    rw [hb, Nat.mul_div_cancel _ hq.pos]
  rwa [hdiv] at h

/-- Compression entries lie in the base field: for `ξ, κ` in the
same residue class modulo `q^j` (`j < k`, `e ≥ 1`), the actual
projection entry `P_{ξκ}` is `aeval (η^q)` of a rational
polynomial, where `η` is a primitive `q^(e+k-j)`-th root.
Indeed each term `w_x ζ^{x(z_κ-z_ξ)}` has `ζ^{x(z_κ-z_ξ)}` a
root of unity of order dividing `q^(k-j) ∣ q^(e+k-j-1)`, the
order of `η^q`. -/
theorem aevalRep91_proj_entry {I : Type*} {q k j e : ℕ}
    (hq : q.Prime) (hj : j < k) (he : 1 ≤ e)
    {ζ η : ℂ} (hζ : IsPrimitiveRoot ζ (q ^ k))
    (hη : IsPrimitiveRoot η (q ^ (e + k - j)))
    (z : I → ℤ) (w : ℕ → ℚ) {ξ κ : I}
    (hdvd : ((q ^ j : ℕ) : ℤ) ∣ z κ - z ξ) :
    aevalRep91 (η ^ q) (proj87B2 ζ z (q ^ k) w ξ κ) := by
  have hρ : IsPrimitiveRoot (η ^ q) (q ^ (e + k - j - 1)) :=
    isPrimitiveRoot_pow_q91 hq (by omega) hη
  obtain ⟨Δ, hΔ⟩ := hdvd
  rw [proj87B2_apply]
  apply aevalRep91_sum
  intro x _
  apply aevalRep91_mul (aevalRep91_rat _ _)
  apply aevalRep91_of_pow_eq_one (pow_ne_zero _ hq.ne_zero) hρ
  -- `(ζ^(x(z_κ-z_ξ)))^(q^(e+k-j-1)) = 1`
  have hpowN : q ^ j * q ^ (e + k - j - 1) = q ^ k * q ^ (e - 1) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hexp : (x : ℤ) * (z κ - z ξ) * ((q ^ (e + k - j - 1) : ℕ) : ℤ)
      = ((q ^ k : ℕ) : ℤ) * ((x : ℤ) * Δ * ((q ^ (e - 1) : ℕ) : ℤ)) := by
    have hcast : ((q ^ j : ℕ) : ℤ) * ((q ^ (e + k - j - 1) : ℕ) : ℤ)
        = ((q ^ k : ℕ) : ℤ) * ((q ^ (e - 1) : ℕ) : ℤ) := by
      exact_mod_cast hpowN
    rw [hΔ]
    linear_combination ((x : ℤ) * Δ) * hcast
  calc (ζ ^ ((x : ℤ) * (z κ - z ξ))) ^ (q ^ (e + k - j - 1))
      = ζ ^ (((q ^ k : ℕ) : ℤ)
          * ((x : ℤ) * Δ * ((q ^ (e - 1) : ℕ) : ℤ))) := by
        rw [← zpow_natCast _ (q ^ (e + k - j - 1)), ← _root_.zpow_mul, hexp]
    _ = (ζ ^ (q ^ k)) ^ ((x : ℤ) * Δ * ((q ^ (e - 1) : ℕ) : ℤ)) := by
        rw [_root_.zpow_mul, zpow_natCast]
    _ = 1 := by rw [hζ.pow_eq_one, _root_.one_zpow]

/-- The `b`-coefficients lie in the base field: for
`θ = η^(q^(k-j))` (`j < k`), `aeval θ g` is `aeval (η^q)` of
`g.comp (X^(q^(k-j-1)))`, since `(η^q)^(q^(k-j-1)) = θ`. -/
theorem aevalRep91_aeval_theta {q k j : ℕ} (hj : j < k)
    {η θ : ℂ} (hθ : θ = η ^ (q ^ (k - j))) (g : ℚ[X]) :
    aevalRep91 (η ^ q) (aeval θ g) := by
  refine ⟨g.comp (X ^ (q ^ (k - j - 1))), ?_⟩
  rw [aeval_comp]
  have hpow : (η ^ q) ^ (q ^ (k - j - 1)) = θ := by
    rw [← pow_mul, hθ]
    congr 1
    rw [← pow_succ']
    congr 1
    omega
  simp [hpow]

/-- Integer powers of `η^q` itself are in the base field. -/
theorem aevalRep91_zpow_self {q e k j : ℕ} (hq : q.Prime)
    (hℓ : 1 ≤ e + k - j) {η : ℂ}
    (hη : IsPrimitiveRoot η (q ^ (e + k - j))) (m : ℤ) :
    aevalRep91 (η ^ q) ((η ^ q) ^ m) := by
  have hρ : IsPrimitiveRoot (η ^ q) (q ^ (e + k - j - 1)) :=
    isPrimitiveRoot_pow_q91 hq hℓ hη
  apply aevalRep91_of_pow_eq_one (pow_ne_zero _ hq.ne_zero) hρ
  rw [← zpow_natCast _ (q ^ (e + k - j - 1)), ← _root_.zpow_mul,
    mul_comm, _root_.zpow_mul, zpow_natCast, hρ.pow_eq_one, _root_.one_zpow]

/-- The class of `t` under multiplication by the unit `a0`:
`cls91 a0 q t = (a0·t) mod q ∈ [0, q)`.  The parent class `J`
is partitioned by this class; multiplication by `a0` permutes
the child residues. -/
def cls91 (a0 : ℤ) (q t : ℕ) : ℕ :=
  ((a0 * (t : ℤ)) % (q : ℤ)).toNat

/-- The quotient in `a0·t = q·m91 + cls91`. -/
def m91 (a0 : ℤ) (q t : ℕ) : ℤ :=
  (a0 * (t : ℤ)) / (q : ℤ)

theorem cls91_lt {q : ℕ} (hq : 0 < q) (a0 : ℤ) (t : ℕ) :
    cls91 a0 q t < q := by
  have h1 := Int.emod_nonneg (a0 * (t : ℤ))
    (by exact_mod_cast hq.ne' : (q : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos (a0 * (t : ℤ))
    (by exact_mod_cast hq : (0 : ℤ) < q)
  unfold cls91
  omega

theorem cls91_cast {q : ℕ} (hq : 0 < q) (a0 : ℤ) (t : ℕ) :
    (cls91 a0 q t : ℤ) = (a0 * (t : ℤ)) % (q : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _
    (by exact_mod_cast hq.ne' : (q : ℤ) ≠ 0))

theorem decomp91 {q : ℕ} (hq : 0 < q) (a0 : ℤ) (t : ℕ) :
    a0 * (t : ℤ) = (q : ℤ) * m91 a0 q t + (cls91 a0 q t : ℤ) := by
  rw [cls91_cast hq]
  unfold m91
  rw [mul_comm (q : ℤ) _]
  exact (Int.ediv_mul_add_emod _ _).symm

/-- **Lemma 2.5, one q-adic descent step** (Song–Wang §2.4,
batch91 guide §A).  Let `q` be prime, `k ≥ 1`, `e ≥ 1`,
`j < k`, `c < q^j`, `q ∤ a0`, `ζ` a primitive `q^k`-th root,
`η` a primitive `q^(e+k-j)`-th root (`η = ζ_{hs}`, `h = q^e`,
`s = q^(k-j)`), `θ = η^(q^(k-j))` a primitive `q^e`-th root,
and `P = proj87B2 ζ z (q^k) w` an orthogonal projection for
nonnegative rational weights `w`.  If the row
`v_ξ = A · η^{a0 t_ξ} · b_ξ` on the parent class
`z_ξ ≡ c (mod q^j)` (and `0` off it), with
`t_ξ = t91 q k j c (z_ξ)`, `b_ξ = aeval θ (f ξ)` depending only
on `t_ξ`, is fixed by `P`, then for every `d < q` the child
restriction of `v` to `z_ξ ≡ c + d·q^j (mod q^(j+1))` is also
fixed by `P`.  (The hypotheses `hw`, `hbdep`, `hθp` are part
of the Lemma 2.5 data; the one-step separation uses only that
`b_ξ ∈ ℚ(θ) ⊆ ℚ(η^q)`.) -/
theorem lemma25_descent_step91 {I : Type*} [Fintype I]
    [DecidableEq I] {q k j e c : ℕ} (hq : q.Prime) (_hk : 1 ≤ k)
    (he : 1 ≤ e) (hj : j < k) (hc : c < q ^ j)
    {a0 : ℤ} (ha0 : ¬ (q : ℤ) ∣ a0)
    {z : I → ℤ} {w : ℕ → ℚ} (_hw : ∀ x, 0 ≤ w x)
    {ζ η θ : ℂ} (hζ : IsPrimitiveRoot ζ (q ^ k))
    (hη : IsPrimitiveRoot η (q ^ (e + k - j)))
    (_hθp : IsPrimitiveRoot θ (q ^ e)) (hθ : θ = η ^ (q ^ (k - j)))
    {A : ℂ} {f : I → ℚ[X]} {v : I → ℂ}
    (hv : ∀ ξ, v ξ = if z ξ % ((q ^ j : ℕ) : ℤ) = (c : ℤ)
      then A * η ^ (a0 * (t91 q k j c (z ξ) : ℤ)) * aeval θ (f ξ)
      else 0)
    (_hbdep : ∀ ξ κ, t91 q k j c (z ξ) = t91 q k j c (z κ)
      → aeval θ (f ξ) = aeval θ (f κ))
    (hPh : (proj87B2 ζ z (q ^ k) w)ᴴ = proj87B2 ζ z (q ^ k) w)
    (hP : proj87B2 ζ z (q ^ k) w * proj87B2 ζ z (q ^ k) w
      = proj87B2 ζ z (q ^ k) w)
    (hfix : Matrix.vecMul v (proj87B2 ζ z (q ^ k) w) = v)
    {d : ℕ} (hd : d < q) :
    Matrix.vecMul
        (fun ξ => if z ξ % ((q ^ (j + 1) : ℕ) : ℤ)
            = (c : ℤ) + (d : ℤ) * ((q ^ j : ℕ) : ℤ)
          then v ξ else 0)
        (proj87B2 ζ z (q ^ k) w)
      = fun ξ => if z ξ % ((q ^ (j + 1) : ℕ) : ℤ)
            = (c : ℤ) + (d : ℤ) * ((q ^ j : ℕ) : ℤ)
          then v ξ else 0 := by
  classical
  set P : Matrix I I ℂ := proj87B2 ζ z (q ^ k) w with hPdef
  set J : Finset I := univ.filter
    (fun ξ => z ξ % ((q ^ j : ℕ) : ℤ) = (c : ℤ)) with hJdef
  set t : I → ℕ := fun ξ => t91 q k j c (z ξ) with htdef
  set b : I → ℂ := fun ξ => aeval θ (f ξ) with hbdef
  have ht : ∀ ξ, t ξ = t91 q k j c (z ξ) := fun ξ => rfl
  have hb : ∀ ξ, b ξ = aeval θ (f ξ) := fun ξ => rfl
  have hJmem : ∀ ξ, ξ ∈ J ↔ z ξ % ((q ^ j : ℕ) : ℤ) = (c : ℤ) := by
    intro ξ
    simp only [hJdef, Finset.mem_filter, Finset.mem_univ, true_and]
  have hqpos : 0 < q := hq.pos
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hMpos : (0 : ℤ) < ((q ^ j : ℕ) : ℤ) := by
    exact_mod_cast pow_pos hqpos j
  have hc0 : (0 : ℤ) ≤ (c : ℤ) := by exact_mod_cast Nat.zero_le c
  have hcM : (c : ℤ) < ((q ^ j : ℕ) : ℤ) := by exact_mod_cast hc
  have hη0 : η ≠ 0 := by
    intro h
    have h1 := hη.pow_eq_one
    rw [h, zero_pow (pow_ne_zero _ hq.ne_zero)] at h1
    exact zero_ne_one h1
  -- The row on the parent class, split by `a0·t = q·m + cls`.
  have hvJ : ∀ ξ ∈ J, v ξ
      = A * (η ^ (cls91 a0 q (t ξ) : ℤ)
          * ((η ^ q) ^ (m91 a0 q (t ξ)) * b ξ)) := by
    intro ξ hξ
    have hcond : z ξ % ((q ^ j : ℕ) : ℤ) = (c : ℤ) :=
      (hJmem ξ).mp hξ
    have h := hv ξ
    rw [← ht ξ, ← hb ξ, ite_eq_left hcond] at h
    have hpow : η ^ (a0 * (t ξ : ℤ))
        = η ^ (cls91 a0 q (t ξ) : ℤ) * (η ^ q) ^ (m91 a0 q (t ξ)) := by
      rw [decomp91 hqpos a0 (t ξ), zpow_add₀ hη0,
        _root_.zpow_mul, zpow_natCast, mul_comm]
    rw [h, hpow]
    ring
  have hvsupp : ∀ ξ ∉ J, v ξ = 0 := by
    intro ξ hξ
    rw [hv ξ, ite_eq_right (fun hcond => hξ ((hJmem ξ).mpr hcond))]
  -- Child class versus `t mod q`, on the parent class.
  have hsub_iff : ∀ ξ ∈ J,
      (z ξ % ((q ^ (j + 1) : ℕ) : ℤ)
          = (c : ℤ) + (d : ℤ) * ((q ^ j : ℕ) : ℤ)
        ↔ (t ξ : ℤ) % (q : ℤ) = (d : ℤ)) := by
    intro ξ hξ
    have hzJ : z ξ % ((q ^ j : ℕ) : ℤ) = (c : ℤ) := (hJmem ξ).mp hξ
    set s : ℤ := (z ξ - (c : ℤ)) / ((q ^ j : ℕ) : ℤ) with hsdef
    have hdvd : ((q ^ j : ℕ) : ℤ) ∣ z ξ - (c : ℤ) := by
      apply Int.dvd_of_emod_eq_zero
      rw [Int.sub_emod, hzJ, Int.emod_eq_of_lt hc0 hcM]
      simp
    have hMs : ((q ^ j : ℕ) : ℤ) * s = z ξ - (c : ℤ) :=
      Int.mul_ediv_cancel' hdvd
    have hzdecomp : z ξ = (c : ℤ) + ((q ^ j : ℕ) : ℤ) * s := by
      linear_combination -hMs
    have ht_eq : (t ξ : ℤ) = s % ((q ^ (k - j) : ℕ) : ℤ) := by
      rw [ht ξ]
      unfold t91
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _
        (by exact_mod_cast (pow_pos hqpos (k - j)).ne'))]
    have htmod_eq : (t ξ : ℤ) % (q : ℤ) = s % (q : ℤ) := by
      rw [ht_eq]
      apply Int.emod_emod_of_dvd
      exact_mod_cast dvd_pow_self q (by omega : k - j ≠ 0)
    have hM1 : ((q ^ (j + 1) : ℕ) : ℤ)
        = ((q ^ j : ℕ) : ℤ) * (q : ℤ) := by
      push_cast [pow_succ]
      ring
    have hzmod : z ξ % ((q ^ (j + 1) : ℕ) : ℤ)
        = (c : ℤ) + ((q ^ j : ℕ) : ℤ) * (s % (q : ℤ)) := by
      have hsplit : z ξ = ((c : ℤ) + ((q ^ j : ℕ) : ℤ) * (s % (q : ℤ)))
          + (((q ^ j : ℕ) : ℤ) * (q : ℤ)) * (s / (q : ℤ)) := by
        linear_combination hzdecomp
          - ((q ^ j : ℕ) : ℤ) * (Int.ediv_mul_add_emod s (q : ℤ))
      rw [hsplit, hM1, Int.add_mul_emod_self_left]
      apply Int.emod_eq_of_lt
      · exact add_nonneg hc0 (mul_nonneg hMpos.le
          (Int.emod_nonneg _ hq0))
      · have hr : s % (q : ℤ) < (q : ℤ) :=
          Int.emod_lt_of_pos _ (by exact_mod_cast hqpos)
        have hle : ((q ^ j : ℕ) : ℤ) * (s % (q : ℤ))
            ≤ ((q ^ j : ℕ) : ℤ) * ((q : ℤ) - 1) :=
          mul_le_mul_of_nonneg_left (by omega) hMpos.le
        nlinarith
    rw [hzmod, htmod_eq]
    constructor
    · intro h
      have h2 : ((q ^ j : ℕ) : ℤ) * (s % (q : ℤ))
          = ((q ^ j : ℕ) : ℤ) * (d : ℤ) := by
        linear_combination h
      exact mul_left_cancel₀ hMpos.ne' h2
    · intro h
      rw [h]
      ring
  -- The `a0`-class of `t_ξ` equals that of `d` iff `t_ξ ≡ d`.
  have hcls_iff : ∀ ξ, cls91 a0 q (t ξ) = cls91 a0 q d
      ↔ (t ξ : ℤ) % (q : ℤ) = (d : ℤ) := by
    intro ξ
    have hd0 : (0 : ℤ) ≤ (d : ℤ) := by exact_mod_cast Nat.zero_le d
    have hdq : (d : ℤ) < (q : ℤ) := by exact_mod_cast hd
    constructor
    · intro h
      have hcast := congrArg (fun n : ℕ => (n : ℤ)) h
      rw [cls91_cast hqpos, cls91_cast hqpos] at hcast
      have hdvd : (q : ℤ) ∣ a0 * ((t ξ : ℤ) - (d : ℤ)) := by
        rw [show a0 * ((t ξ : ℤ) - (d : ℤ))
            = a0 * (t ξ : ℤ) - a0 * (d : ℤ) by ring]
        apply Int.dvd_of_emod_eq_zero
        rw [Int.sub_emod, hcast]
        simp
      have hdvd' : (q : ℤ) ∣ (t ξ : ℤ) - (d : ℤ) := by
        rcases (Nat.prime_iff_prime_int.mp hq).dvd_mul.mp hdvd with
          h1 | h1
        · exact absurd h1 ha0
        · exact h1
      obtain ⟨u, hu⟩ := hdvd'
      rw [show (t ξ : ℤ) = (d : ℤ) + (q : ℤ) * u by
        linear_combination hu, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt hd0 hdq]
    · intro h
      have hdvd : (q : ℤ) ∣ (t ξ : ℤ) - (d : ℤ) := by
        apply Int.dvd_of_emod_eq_zero
        rw [Int.sub_emod, h, Int.emod_eq_of_lt hd0 hdq]
        simp
      obtain ⟨u, hu⟩ := hdvd
      have hemodeq : (a0 * (t ξ : ℤ)) % (q : ℤ)
          = (a0 * (d : ℤ)) % (q : ℤ) := by
        rw [show a0 * (t ξ : ℤ) = a0 * (d : ℤ) + (q : ℤ) * (a0 * u) by
          linear_combination a0 * hu, Int.add_mul_emod_self_left]
      unfold cls91
      rw [hemodeq]
  by_cases hA : A = 0
  · -- Zero row: the child restriction is zero.
    have hv0 : ∀ ξ, v ξ = 0 := by
      intro ξ
      by_cases hξ : ξ ∈ J
      · rw [hvJ ξ hξ, hA, zero_mul]
      · exact hvsupp ξ hξ
    have hsub0 : (fun ξ => if z ξ % ((q ^ (j + 1) : ℕ) : ℤ)
          = (c : ℤ) + (d : ℤ) * ((q ^ j : ℕ) : ℤ)
        then v ξ else 0) = 0 := by
      funext ξ
      by_cases hcond : z ξ % ((q ^ (j + 1) : ℕ) : ℤ)
          = (c : ℤ) + (d : ℤ) * ((q ^ j : ℕ) : ℤ) <;>
        simp [hv0 ξ]
    rw [hsub0]
    simp
  -- Coefficient separation on the compression, per column `κ ∈ J`.
  have hSδ : ∀ κ ∈ J, ∀ ε, ε < q →
      (∑ ξ ∈ J.filter (fun ξ => cls91 a0 q (t ξ) = ε),
          (η ^ q) ^ (m91 a0 q (t ξ)) * b ξ * P ξ κ)
        = if cls91 a0 q (t κ) = ε
          then (η ^ q) ^ (m91 a0 q (t κ)) * b κ else 0 := by
    intro κ hκ
    have hrep : ∀ ε, ∃ g : ℚ[X], aeval (η ^ q) g
        = (∑ ξ ∈ J.filter (fun ξ => cls91 a0 q (t ξ) = ε),
            (η ^ q) ^ (m91 a0 q (t ξ)) * b ξ * P ξ κ)
          - (if cls91 a0 q (t κ) = ε
            then (η ^ q) ^ (m91 a0 q (t κ)) * b κ else 0) := by
      intro ε
      apply aevalRep91_sub
      · apply aevalRep91_sum
        intro ξ hξ
        have hξJ : ξ ∈ J := (Finset.mem_filter.mp hξ).1
        apply aevalRep91_mul
        · apply aevalRep91_mul
          · exact aevalRep91_zpow_self hq (by omega) hη _
          · rw [hb ξ]
            exact aevalRep91_aeval_theta hj hθ (f ξ)
        · apply aevalRep91_proj_entry hq hj he hζ hη z w
          apply Int.dvd_of_emod_eq_zero
          rw [Int.sub_emod, (hJmem κ).mp hκ, (hJmem ξ).mp hξJ]
          simp
      · by_cases hε' : cls91 a0 q (t κ) = ε
        · rw [ite_eq_left hε']
          apply aevalRep91_mul
          · exact aevalRep91_zpow_self hq (by omega) hη _
          · rw [hb κ]
            exact aevalRep91_aeval_theta hj hθ (f κ)
        · rw [ite_eq_right hε']
          exact aevalRep91_zero _
    choose F hF using hrep
    have hSsum : ∑ ε ∈ range q, A
          * ((∑ ξ ∈ J.filter (fun ξ => cls91 a0 q (t ξ) = ε),
              (η ^ q) ^ (m91 a0 q (t ξ)) * b ξ * P ξ κ) * η ^ ε)
        = v κ := by
      calc ∑ ε ∈ range q, A
            * ((∑ ξ ∈ J.filter (fun ξ => cls91 a0 q (t ξ) = ε),
                (η ^ q) ^ (m91 a0 q (t ξ)) * b ξ * P ξ κ) * η ^ ε)
          = ∑ ε ∈ range q,
              ∑ ξ ∈ J.filter (fun ξ => cls91 a0 q (t ξ) = ε),
                v ξ * P ξ κ := by
            apply Finset.sum_congr rfl
            intro ε _
            rw [Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro ξ hξ
            have hξJ : ξ ∈ J := (Finset.mem_filter.mp hξ).1
            have hξcls : cls91 a0 q (t ξ) = ε :=
              (Finset.mem_filter.mp hξ).2
            rw [hvJ ξ hξJ, hξcls, zpow_natCast]
            ring
        _ = ∑ ξ ∈ J, v ξ * P ξ κ :=
            Finset.sum_fiberwise_of_maps_to
              (g := fun ξ => cls91 a0 q (t ξ))
              (fun ξ _ => Finset.mem_range.mpr
                (cls91_lt hqpos a0 (t ξ))) _
        _ = v κ := restrict_fixed87B2 hvsupp hfix hκ
    have hδsum : ∑ ε ∈ range q, A
          * ((if cls91 a0 q (t κ) = ε
              then (η ^ q) ^ (m91 a0 q (t κ)) * b κ else 0) * η ^ ε)
        = v κ := by
      calc ∑ ε ∈ range q, A
            * ((if cls91 a0 q (t κ) = ε
                then (η ^ q) ^ (m91 a0 q (t κ)) * b κ else 0) * η ^ ε)
          = ∑ ε ∈ range q, if cls91 a0 q (t κ) = ε
              then A * (((η ^ q) ^ (m91 a0 q (t κ)) * b κ) * η ^ ε)
              else 0 := by
            apply Finset.sum_congr rfl
            intro ε _
            by_cases hε' : cls91 a0 q (t κ) = ε <;> simp [hε']
        _ = A * (((η ^ q) ^ (m91 a0 q (t κ)) * b κ)
              * η ^ (cls91 a0 q (t κ))) := by
            rw [Finset.sum_ite_eq]
            simp [Finset.mem_range, cls91_lt hqpos a0 (t κ)]
        _ = v κ := by
            rw [hvJ κ hκ, zpow_natCast]
            ring
    have heq : ∑ ε ∈ range q, aeval (η ^ q) (F ε) * η ^ ε = 0 := by
      have hAeq : A * ∑ ε ∈ range q,
            ((∑ ξ ∈ J.filter (fun ξ => cls91 a0 q (t ξ) = ε),
                (η ^ q) ^ (m91 a0 q (t ξ)) * b ξ * P ξ κ)
              - (if cls91 a0 q (t κ) = ε
                then (η ^ q) ^ (m91 a0 q (t κ)) * b κ else 0))
              * η ^ ε = 0 := by
        rw [Finset.mul_sum]
        have hterm : ∀ ε ∈ range q, A
              * (((∑ ξ ∈ J.filter (fun ξ => cls91 a0 q (t ξ) = ε),
                    (η ^ q) ^ (m91 a0 q (t ξ)) * b ξ * P ξ κ)
                  - (if cls91 a0 q (t κ) = ε
                    then (η ^ q) ^ (m91 a0 q (t κ)) * b κ else 0))
                  * η ^ ε)
            = A * ((∑ ξ ∈ J.filter (fun ξ => cls91 a0 q (t ξ) = ε),
                    (η ^ q) ^ (m91 a0 q (t ξ)) * b ξ * P ξ κ) * η ^ ε)
              - A * ((if cls91 a0 q (t κ) = ε
                    then (η ^ q) ^ (m91 a0 q (t κ)) * b κ else 0)
                  * η ^ ε) := by
          intro ε _
          ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
          hSsum, hδsum, sub_self]
      have h0 := (mul_eq_zero.mp hAeq).resolve_left hA
      rw [← h0]
      apply Finset.sum_congr rfl
      intro ε _
      rw [hF ε]
    intro ε hε
    have h0 := coeff_compare_basis89 hq (ℓ := e + k - j) (by omega)
      hη hη0 F heq hε
    rw [hF ε] at h0
    exact sub_eq_zero.mp h0
  -- Each `a0`-class piece row is fixed (compression + inflate).
  have hclass_fixed : ∀ ε, ε < q →
      Matrix.vecMul
          (fun ξ => if ξ ∈ J ∧ cls91 a0 q (t ξ) = ε then v ξ else 0)
          P
        = fun ξ => if ξ ∈ J ∧ cls91 a0 q (t ξ) = ε then v ξ else 0 := by
    intro ε hε
    apply fixed_of_compression91 hPh hP (J := J)
    · intro ξ hξ
      simp [hξ]
    · intro κ hκ
      calc ∑ ξ ∈ J, (if ξ ∈ J ∧ cls91 a0 q (t ξ) = ε
              then v ξ else 0) * P ξ κ
          = ∑ ξ ∈ J.filter (fun ξ => cls91 a0 q (t ξ) = ε),
              v ξ * P ξ κ := by
            conv_rhs => rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro ξ hξ
            by_cases hcls : cls91 a0 q (t ξ) = ε <;> simp [hξ, hcls]
        _ = A * ((∑ ξ ∈ J.filter (fun ξ => cls91 a0 q (t ξ) = ε),
                (η ^ q) ^ (m91 a0 q (t ξ)) * b ξ * P ξ κ) * η ^ ε) := by
            rw [Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro ξ hξ
            have hξJ : ξ ∈ J := (Finset.mem_filter.mp hξ).1
            have hξcls : cls91 a0 q (t ξ) = ε :=
              (Finset.mem_filter.mp hξ).2
            rw [hvJ ξ hξJ, hξcls, zpow_natCast]
            ring
        _ = if κ ∈ J ∧ cls91 a0 q (t κ) = ε then v κ else 0 := by
            rw [hSδ κ hκ ε hε]
            by_cases hclsκ : cls91 a0 q (t κ) = ε
            · rw [ite_eq_left hclsκ, ite_eq_left ⟨hκ, hclsκ⟩, hvJ κ hκ, hclsκ,
                zpow_natCast]
              ring
            · rw [ite_eq_right hclsκ]
              simp [hκ, hclsκ]
  -- The child restriction is the `a0·d`-class piece.
  have hsub_eq : (fun ξ => if z ξ % ((q ^ (j + 1) : ℕ) : ℤ)
        = (c : ℤ) + (d : ℤ) * ((q ^ j : ℕ) : ℤ) then v ξ else 0)
      = fun ξ => if ξ ∈ J ∧ cls91 a0 q (t ξ) = cls91 a0 q d
          then v ξ else 0 := by
    funext ξ
    by_cases hsub : z ξ % ((q ^ (j + 1) : ℕ) : ℤ)
        = (c : ℤ) + (d : ℤ) * ((q ^ j : ℕ) : ℤ)
    · have hξJ : ξ ∈ J := by
        apply (hJmem ξ).mpr
        have hdvdM : ((q ^ j : ℕ) : ℤ) ∣ ((q ^ (j + 1) : ℕ) : ℤ) := by
          exact_mod_cast pow_dvd_pow q (by omega : j ≤ j + 1)
        have h1 : z ξ % ((q ^ j : ℕ) : ℤ)
            = (z ξ % ((q ^ (j + 1) : ℕ) : ℤ)) % ((q ^ j : ℕ) : ℤ) :=
          (Int.emod_emod_of_dvd (z ξ) hdvdM).symm
        rw [h1, hsub, show (c : ℤ) + (d : ℤ) * ((q ^ j : ℕ) : ℤ)
            = (c : ℤ) + ((q ^ j : ℕ) : ℤ) * (d : ℤ) by ring,
          Int.add_mul_emod_self_left, Int.emod_eq_of_lt hc0 hcM]
      have htmod : (t ξ : ℤ) % (q : ℤ) = (d : ℤ) :=
        (hsub_iff ξ hξJ).mp hsub
      have hcls : cls91 a0 q (t ξ) = cls91 a0 q d :=
        (hcls_iff ξ).mpr htmod
      rw [ite_eq_left hsub, ite_eq_left ⟨hξJ, hcls⟩]
    · by_cases hξJ : ξ ∈ J
      · have htmod : (t ξ : ℤ) % (q : ℤ) ≠ (d : ℤ) := by
          intro h
          exact hsub ((hsub_iff ξ hξJ).mpr h)
        have hcls : cls91 a0 q (t ξ) ≠ cls91 a0 q d := by
          intro h
          exact htmod ((hcls_iff ξ).mp h)
        rw [ite_eq_right hsub, ite_eq_right (fun h => hcls h.2)]
      · rw [ite_eq_right hsub, ite_eq_right (fun h => hξJ h.1)]
  rw [hsub_eq]
  exact hclass_fixed (cls91 a0 q d) (cls91_lt hqpos a0 d)


/-- Regression, `q = 2` case of the descent step, truly calling
`lemma25_descent_step91`: one index, `z = 0`, `k = 1`, `j = 0`,
`e = 1`, `c = 0`, `a0 = 1`, `ζ = θ = -1`, `η = I`, `A = 1`,
`f = 1`, `v = 1`, weight `w = δ₀` so `P = 1`; child `d = 1`
restriction (the zero row here) is fixed. -/
theorem regression91_q2 :
    Matrix.vecMul
        (fun _ : Fin 1 => if (0 : ℤ) % ((2 ^ (0 + 1) : ℕ) : ℤ)
            = (0 : ℤ) + (1 : ℤ) * ((2 ^ 0 : ℕ) : ℤ)
          then (1 : ℂ) else 0)
        (proj87B2 (-1) (fun _ : Fin 1 => 0) (2 ^ 1)
          (fun x => if x = 0 then (1 : ℚ) else 0))
      = fun _ : Fin 1 => if (0 : ℤ) % ((2 ^ (0 + 1) : ℕ) : ℤ)
            = (0 : ℤ) + (1 : ℤ) * ((2 ^ 0 : ℕ) : ℤ)
          then (1 : ℂ) else 0 := by
  have hneg : IsPrimitiveRoot (-1 : ℂ) 2 := by
    constructor
    · norm_num
    · intro l hl
      by_contra hodd
      have hodd' : Odd l := Nat.not_even_iff_odd.mp
        (fun h => hodd (even_iff_two_dvd.mp h))
      rw [hodd'.neg_one_pow] at hl
      exact neg_ne_self.mpr (by norm_num : (1 : ℂ) ≠ 0) hl
  have hP1 : proj87B2 (-1 : ℂ) (fun _ : Fin 1 => 0) (2 ^ 1)
      (fun x => if x = 0 then (1 : ℚ) else 0) = 1 := by
    ext ξ κ
    fin_cases ξ
    fin_cases κ
    simp [proj87B2, Finset.sum_range_succ]
  exact lemma25_descent_step91 (q := 2) (k := 1) (j := 0) (e := 1)
    (c := 0) (a0 := 1) (z := fun _ : Fin 1 => 0)
    (w := fun x => if x = 0 then (1 : ℚ) else 0)
    (ζ := -1) (η := Complex.I) (θ := -1) (A := 1)
    (f := fun _ => 1) (v := fun _ => 1) (d := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by decide)
    (fun x => by by_cases hx : x = 0 <;> simp [hx])
    (by simpa using hneg)
    (by simpa using Complex.isPrimitiveRoot_I)
    (by simpa using hneg)
    (by simp [Complex.I_sq])
    (fun ξ => by simp [t91])
    (fun ξ κ _ => rfl)
    (by rw [hP1]; simp)
    (by rw [hP1]; simp)
    (by rw [hP1]; simp [Matrix.vecMul_one])
    (by norm_num)

#check @fixed_of_compression91
#check @aevalRep91_proj_entry
#check @lemma25_descent_step91
#print axioms fixed_of_compression91
#print axioms aevalRep91_proj_entry
#print axioms lemma25_descent_step91
#print axioms regression91_q2

end Paqbr91A1
