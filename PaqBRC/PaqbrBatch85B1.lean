module
public import Mathlib
public import PaqBRC.PaqbrBatch83B1
public import PaqBRC.PaqbrBatch83B2
public import PaqBRC.PaqbrBatch83C3
public import PaqBRC.PaqbrBatch84A1
public import PaqBRC.PaqbrBatch84B1
public import PaqBRC.PaqbrBatch84B2
@[expose] public section

/-!
# Batch85 B1: P5 complex entrance, actual source coordinates (first half)

Paper §4 (P5), dispatch Batch85 §B.  This module wires
`Paqbr84B1.p5_s_dvd_actual84B1` to the entrance shape of
`Paqbr84B2.spectralPair2_chartOf84B2` on the SAME physical labels:
literal shores `X Y : Finset (Fin s × ℕ × ℕ)`, exact charts reindexed
by `Paqbr84B1.eX84 / eY84` to `Fin (m83B1 X l) / Fin (bj83B1 Y j)`,
and the canonical `ZMod` shores `Xcanon85B1 X`, `Ycanon85B1 Y` in
`ZMod s × (ZMod (q^b) × ZMod (r^c))` with enumerations
`eXcanon85B1 / eYcanon85B1` of `chartOf _ (l.val : ZMod s)` whose
`i`-th point is the cast of the same physical chart point
`((eX84 X l).symm i).1` that indexes row `i` of the chart matrix.

## Definitions exported for the B2 line (self-contained here; B2 imports)

* `R85B1 q r b c := Paqbr83A2.CycInt 1 (q^b * r^c)`, the horizontal
  cyclotomic integer ring `ℤ[ζ_H]`, `H = q^b * r^c`, with root
  `zeta85B1 q r b c` (primitive `H`-th root in `R85B1`).
* `exp85B1 q r b c p t = r^c * (p.1 * t.1) + q^b * (p.2 * t.2)`, so
  `ζ_H ^ exp85B1 .. p t = ζ_{q^b}^(p.1*t.1) * ζ_{r^c}^(p.2*t.2)` at
  every place where `ζ_H^(r^c)`, `ζ_H^(q^b)` are the primitive
  horizontal roots.
* `A85B1 X Y l j : Matrix (Fin (m83B1 X l)) (Fin (bj83B1 Y j)) (R85B1 ..)`
  the actual cyclotomic chart block, entry `ζ_H ^ exp85B1 .. p t` at
  the physical chart points `p = ((eX84 X l).symm i).1`,
  `t = ((eY84 Y j).symm i').1`.
* `Aadj85B1 X Y l j`, the inverse-character adjoint over `R85B1`:
  entry `ζ_H ^ ((H - 1) * exp85B1 .. p t)` at `(i', i)`.
* `phiC85B1 hN : R85B1 .. →+* ℂ`, `ζ_H ↦ root84A1 H`
  (= `Paqbr83A2.cycEmbed 1 H _`), injective (`phiC85B1_injective`);
  `phiC85B1 (A85B1 ..)` entrywise is `horiz83B1 (root84A1 (q^b))
  (root84A1 (r^c)) p t`, i.e. `(A85B1 X Y l j).map (phiC85B1 hN)
  = Paqbr84B1.M84 (root84A1 (q^b)) (root84A1 (r^c)) X Y l j`
  (`map_phiC_A85B1`), and `(Aadj85B1 X Y l j).map (phiC85B1 hN)
  = Paqbr84B1.B84 (root84A1 (q^b)) (root84A1 (r^c)) X Y l j
  = ((A85B1 X Y l j).map (phiC85B1 hN))ᴴ` (`map_phiC_Aadj85B1`,
  `map_phiC_Aadj_eq_conjTranspose85B1`).  Entry formula against
  `Paqbr83C3.char2` on the canonical enumerations:
  `entry_char2_85B1` (this is the `hentry` shape of
  `spectralPair2_chartOf84B2`, proved here as a lemma, not assumed).
* `phiK85B1 η hη hcop : R85B1 .. →+* Paqbr84B1.K84 s`
  (`K84 s = AlgebraicClosure (ZMod s)`), `ζ_H ↦ η` for a primitive
  `H`-th root `η` at the residue place (`s ∤ H` via `hcop`).
  If `η ^ (r^c) = ζq` and `η ^ (q^b) = ζr` then
  `(A85B1 X Y l j).map (phiK85B1 η hη hcop) = Paqbr84B1.M84 ζq ζr X Y l j`
  and `(Aadj85B1 X Y l j).map (phiK85B1 η hη hcop)
  = Paqbr84B1.B84 ζq ζr X Y l j = B85B1 ζq ζr X Y l j`
  (`map_phiK_A85B1`, `map_phiK_Aadj85B1`).
* `B85B1 ζq ζr X Y l j := Paqbr84B1.B84 ζq ζr X Y l j`, the residue
  inverse-character adjoint block fed to `spectralPair2_chartOf84B2`.
* Determinant/Gram transport: `det_map_A85B1` (reindexed square
  determinant commutes with entrywise ring-hom map),
  `map_mul_A_Aadj85B1` and the complex/residue Gram rewrites in the
  main package.

## Main theorem

`p5_hblock85B1`: entrance exactly that of `p5_s_dvd_actual84B1`
(distinct primes `s q r`, box bounds, nonempty, equal cardinalities,
complex row/column orthogonality at primitive roots, `s ∣ Y.card`).
From the 84B1 output `ζq ζr : K84 s` it builds, by CRT
(`Paqbr83B1.exists_primitive_mul83B1`), a primitive `H`-th root
`η : K84 s` with `η^(r^c) = ζq`, `η^(q^b) = ζr`, and proves the
literal `hblock` hypothesis of `spectralPair2_chartOf84B2`
(sizes, cross vanishing `∑ l, B l j * (A l k).map φK = 0`, `Qact`
annihilation, `Qblock` independence, surjectivity, reindexed unit
determinant) for `A := A85B1 X Y`, `B := B85B1 ζq ζr X Y`,
`φK := phiK85B1 η hη hcop`, `ms := m83B1 X`, `bs := bj83B1 Y`,
`n := Y.card`, `K := K84 s` — no component of `hblock`, `hcrossC`,
`hrowGramC`, `hentry` is assumed.  The package also returns the
residue cross-column/cross-row Gram independence and both same-tag
Gram sums in `A/B` form, the complex map identities above, and the
canonical chart cardinalities.

Residuals (B2 line, not assumed here): `hcrossC` and `hrowGramC`
(complex cross-row Gram independence and same-tag row Gram sum for
`(A85B1 ..).map (phiC85B1 _)`; via `map_phiC_A85B1` /
`map_phiC_Aadj_eq_conjTranspose85B1` these are statements about
`M84 (root84A1 (q^b)) (root84A1 (r^c)) X Y`), the `3 ≤ s` hypothesis
of `spectralPair2_chartOf84B2`, and composition with the two-primary
endpoint.  No new supply `Prop`; no frozen statement changed.
-/

namespace Paqbr85B1

open Finset Matrix Polynomial

attribute [local instance] Classical.propDecidable

/-! ## Actual cyclotomic chart matrices and exact maps -/

/-- Horizontal cyclotomic integer ring `ℤ[ζ_H]`, `H = q^b * r^c`
(83A2 `CycInt` at `s = 1`: chart blocks are purely horizontal, the
moving prime `s` enters only through the residue place). -/
abbrev R85B1 (q r b c : ℕ) : Type :=
  Paqbr83A2.CycInt 1 (q ^ b * r ^ c)

/-- The root `ζ_H` of `R85B1 q r b c`. -/
noncomputable def zeta85B1 (q r b c : ℕ) : R85B1 q r b c :=
  AdjoinRoot.root (cyclotomic (1 * (q ^ b * r ^ c)) ℤ)

/-- Horizontal exponent: `ζ_H ^ exp85B1 q r b c p t
= ζ_{q^b}^(p.1*t.1) * ζ_{r^c}^(p.2*t.2)`. -/
def exp85B1 (q r b c : ℕ) (p t : ℕ × ℕ) : ℕ :=
  r ^ c * (p.1 * t.1) + q ^ b * (p.2 * t.2)

/-- Actual cyclotomic chart block `A_lj` over `R85B1`, on the same
physical `Fin s × ℕ × ℕ` chart labels as 84B1 (`eX84 / eY84`). -/
noncomputable def A85B1 {s q r b c : ℕ} (X Y : Finset (Fin s × ℕ × ℕ))
    (l j : Fin s) :
    Matrix (Fin (Paqbr83B1.m83B1 X l)) (Fin (Paqbr83B1.bj83B1 Y j))
      (R85B1 q r b c) :=
  Matrix.of fun i t =>
    zeta85B1 q r b c ^ exp85B1 q r b c
      ((Paqbr84B1.eX84 X l).symm i).1 ((Paqbr84B1.eY84 Y j).symm t).1

/-- Inverse-character adjoint of `A85B1` over `R85B1`:
entry `ζ_H ^ ((H - 1) * exp85B1 .. p t)` at `(t, i)`. -/
noncomputable def Aadj85B1 {s q r b c : ℕ} (X Y : Finset (Fin s × ℕ × ℕ))
    (l j : Fin s) :
    Matrix (Fin (Paqbr83B1.bj83B1 Y j)) (Fin (Paqbr83B1.m83B1 X l))
      (R85B1 q r b c) :=
  Matrix.of fun t i =>
    zeta85B1 q r b c ^ ((q ^ b * r ^ c - 1) * exp85B1 q r b c
      ((Paqbr84B1.eX84 X l).symm i).1 ((Paqbr84B1.eY84 Y j).symm t).1)

/-- Residue inverse-character adjoint block fed to
`spectralPair2_chartOf84B2`: exactly `Paqbr84B1.B84`. -/
noncomputable def B85B1 {s : ℕ} {K : Type*} [Field K] (ζq ζr : K)
    (X Y : Finset (Fin s × ℕ × ℕ)) (l j : Fin s) :
    Matrix (Fin (Paqbr83B1.bj83B1 Y j)) (Fin (Paqbr83B1.m83B1 X l)) K :=
  Paqbr84B1.B84 ζq ζr X Y l j

/-- Exact complex map `ℤ[ζ_H] → ℂ`, `ζ_H ↦ root84A1 H`. -/
noncomputable def phiC85B1 {q r b c : ℕ} (hN : q ^ b * r ^ c ≠ 0) :
    R85B1 q r b c →+* ℂ :=
  Paqbr83A2.cycEmbed 1 (q ^ b * r ^ c) (by simpa using hN)

theorem phiC85B1_injective {q r b c : ℕ} (hN : q ^ b * r ^ c ≠ 0) :
    Function.Injective (phiC85B1 hN) :=
  Paqbr83A2.cycEmbed_injective83A2 1 (q ^ b * r ^ c) (by simpa using hN)

theorem phiC85B1_zeta {q r b c : ℕ} (hN : q ^ b * r ^ c ≠ 0) :
    phiC85B1 hN (zeta85B1 q r b c)
      = Paqbr84A1.root84A1 (q ^ b * r ^ c) := by
  have h := Paqbr83A2.cycEmbed_root 1 (q ^ b * r ^ c) (by simpa using hN)
  rw [phiC85B1, zeta85B1]
  rw [h]
  simp [Paqbr84A1.root84A1]

/-- Exact residue map `ℤ[ζ_H] → AlgebraicClosure (ZMod s)`,
`ζ_H ↦ η`, for a primitive `H`-th root `η` at the residue place
(`s ∤ H` from `hcop`, so `H ≠ 0` in characteristic `s` and `η` is a
root of `Φ_H` there). -/
noncomputable def phiK85B1 {s q r b c : ℕ} [Fact s.Prime]
    (η : Paqbr84B1.K84 s)
    (hη : IsPrimitiveRoot η (q ^ b * r ^ c))
    (hcop : Nat.Coprime s (q ^ b * r ^ c)) :
    R85B1 q r b c →+* Paqbr84B1.K84 s :=
  AdjoinRoot.lift (Int.castRingHom (Paqbr84B1.K84 s)) η (by
    have hs : s.Prime := Fact.out
    have : NeZero ((q ^ b * r ^ c : ℕ) : Paqbr84B1.K84 s) := by
      refine ⟨?_⟩
      rw [Ne, CharP.cast_eq_zero_iff (Paqbr84B1.K84 s) s (q ^ b * r ^ c)]
      intro hdvd
      have h1 : s ∣ Nat.gcd s (q ^ b * r ^ c) := Nat.dvd_gcd dvd_rfl hdvd
      rw [hcop] at h1
      exact hs.not_dvd_one h1
    rw [one_mul, eval₂_eq_eval_map, map_cyclotomic]
    exact hη.isRoot_cyclotomic (by
      rcases Nat.eq_zero_or_pos (q ^ b * r ^ c) with h0 | h0
      · exfalso
        apply NeZero.ne ((q ^ b * r ^ c : ℕ) : Paqbr84B1.K84 s)
        rw [h0]
        simp
      · exact h0))

theorem phiK85B1_zeta {s q r b c : ℕ} [Fact s.Prime]
    (η : Paqbr84B1.K84 s)
    (hη : IsPrimitiveRoot η (q ^ b * r ^ c))
    (hcop : Nat.Coprime s (q ^ b * r ^ c)) :
    phiK85B1 η hη hcop (zeta85B1 q r b c) = η :=
  AdjoinRoot.lift_root _

/-! ## Entry formulas at the complex and residue places -/

/-- `root84A1 H ^ exp85B1 .. p t` is the horizontal kernel at the
literal primitive roots `root84A1 (q^b)`, `root84A1 (r^c)`. -/
theorem root_pow_exp85B1 {q r b c : ℕ} (hq : q ≠ 0) (hr : r ≠ 0)
    (p t : ℕ × ℕ) :
    Paqbr84A1.root84A1 (q ^ b * r ^ c) ^ exp85B1 q r b c p t
      = Paqbr83B1.horiz83B1 (Paqbr84A1.root84A1 (q ^ b))
          (Paqbr84A1.root84A1 (r ^ c)) p t := by
  have hqb : q ^ b ≠ 0 := pow_ne_zero b hq
  have hrc : r ^ c ≠ 0 := pow_ne_zero c hr
  have h1 : Paqbr84A1.root84A1 (q ^ b * r ^ c) ^ (r ^ c)
      = Paqbr84A1.root84A1 (q ^ b) := by
    rw [mul_comm (q ^ b) (r ^ c)]
    exact Paqbr84A1.root_pow_mul84A1 hrc hqb
  have h2 : Paqbr84A1.root84A1 (q ^ b * r ^ c) ^ (q ^ b)
      = Paqbr84A1.root84A1 (r ^ c) :=
    Paqbr84A1.root_pow_mul84A1 hqb hrc
  rw [exp85B1, pow_add, Paqbr83B1.horiz83B1]
  congr 1
  · rw [pow_mul, h1]
  · rw [pow_mul, h2]

/-- Complex image of the actual chart block is the 84B1 horizontal
block at the literal primitive complex roots. -/
theorem map_phiC_A85B1 {s q r b c : ℕ} (hq : q ≠ 0) (hr : r ≠ 0)
    (X Y : Finset (Fin s × ℕ × ℕ)) (l j : Fin s) :
    (A85B1 X Y l j).map (phiC85B1 (Nat.mul_ne_zero (pow_ne_zero b hq)
        (pow_ne_zero c hr)))
      = Paqbr84B1.M84 (Paqbr84A1.root84A1 (q ^ b))
          (Paqbr84A1.root84A1 (r ^ c)) X Y l j := by
  ext i t
  show phiC85B1 (Nat.mul_ne_zero (pow_ne_zero b hq) (pow_ne_zero c hr))
      (zeta85B1 q r b c ^ exp85B1 q r b c _ _) = _
  rw [map_pow, phiC85B1_zeta, root_pow_exp85B1 hq hr]
  rfl

/-- Inverse-character power at a primitive root: `η ^ ((H-1) * E)
= (η⁻¹) ^ E`. -/
theorem pow_sub_one_mul85B1 {K : Type*} [Field K] {η : K} {H : ℕ}
    (hη : IsPrimitiveRoot η H) (hH : 0 < H) (E : ℕ) :
    η ^ ((H - 1) * E) = (η⁻¹) ^ E := by
  have hinv : η ^ (H - 1) = η⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, Nat.sub_add_cancel hH]
    exact hη.pow_eq_one
  rw [pow_mul, hinv]

/-- Residue image of the actual chart block is the 84B1 residue
block `M84 ζq ζr` when `η^(r^c) = ζq`, `η^(q^b) = ζr`. -/
theorem map_phiK_A85B1 {s q r b c : ℕ} [Fact s.Prime]
    {η ζq ζr : Paqbr84B1.K84 s}
    (hη : IsPrimitiveRoot η (q ^ b * r ^ c))
    (hcop : Nat.Coprime s (q ^ b * r ^ c))
    (hηq : η ^ (r ^ c) = ζq) (hηr : η ^ (q ^ b) = ζr)
    (X Y : Finset (Fin s × ℕ × ℕ)) (l j : Fin s) :
    (A85B1 X Y l j).map (phiK85B1 η hη hcop)
      = Paqbr84B1.M84 ζq ζr X Y l j := by
  ext i t
  show phiK85B1 η hη hcop (zeta85B1 q r b c ^ exp85B1 q r b c _ _) = _
  rw [map_pow, phiK85B1_zeta, exp85B1, pow_add, Paqbr84B1.M84_apply,
    Paqbr83B1.horiz83B1]
  congr 1
  · rw [pow_mul, hηq]
  · rw [pow_mul, hηr]

/-- Residue image of the inverse-character adjoint is `B84 ζq ζr`. -/
theorem map_phiK_Aadj85B1 {s q r b c : ℕ} [Fact s.Prime]
    (hq : q.Prime) (hr : r.Prime)
    {η ζq ζr : Paqbr84B1.K84 s}
    (hη : IsPrimitiveRoot η (q ^ b * r ^ c))
    (hcop : Nat.Coprime s (q ^ b * r ^ c))
    (hηq : η ^ (r ^ c) = ζq) (hηr : η ^ (q ^ b) = ζr)
    (X Y : Finset (Fin s × ℕ × ℕ)) (l j : Fin s) :
    (Aadj85B1 X Y l j).map (phiK85B1 η hη hcop)
      = B85B1 ζq ζr X Y l j := by
  ext t i
  show phiK85B1 η hη hcop
      (zeta85B1 q r b c ^ ((q ^ b * r ^ c - 1) * exp85B1 q r b c _ _)) = _
  rw [map_pow, phiK85B1_zeta,
    pow_sub_one_mul85B1 hη
      (Nat.mul_pos (pow_pos hq.pos b) (pow_pos hr.pos c)),
    exp85B1, pow_add, B85B1, Paqbr84B1.B84_apply, Paqbr83B1.horiz83B1,
    mul_comm (((Paqbr84B1.eY84 Y j).symm t).1.1)
      (((Paqbr84B1.eX84 X l).symm i).1.1),
    mul_comm (((Paqbr84B1.eY84 Y j).symm t).1.2)
      (((Paqbr84B1.eX84 X l).symm i).1.2)]
  congr 1
  · rw [pow_mul, inv_pow, hηq]
  · rw [pow_mul, inv_pow, hηr]

/-- Complex image of the inverse-character adjoint is `B84` at the
literal primitive complex roots. -/
theorem map_phiC_Aadj85B1 {s q r b c : ℕ} (hq : q.Prime) (hr : r.Prime)
    (X Y : Finset (Fin s × ℕ × ℕ)) (l j : Fin s) :
    (Aadj85B1 X Y l j).map (phiC85B1 (Nat.mul_ne_zero
        (pow_ne_zero b hq.pos.ne') (pow_ne_zero c hr.pos.ne')))
      = Paqbr84B1.B84 (Paqbr84A1.root84A1 (q ^ b))
          (Paqbr84A1.root84A1 (r ^ c)) X Y l j := by
  ext t i
  show phiC85B1 (Nat.mul_ne_zero (pow_ne_zero b hq.pos.ne')
        (pow_ne_zero c hr.pos.ne'))
      (zeta85B1 q r b c ^ ((q ^ b * r ^ c - 1) * exp85B1 q r b c _ _)) = _
  rw [map_pow, phiC85B1_zeta,
    pow_sub_one_mul85B1
      (Paqbr84A1.root84A1_primitive
        (Nat.mul_ne_zero (pow_ne_zero b hq.pos.ne')
          (pow_ne_zero c hr.pos.ne')))
      (Nat.mul_pos (pow_pos hq.pos b) (pow_pos hr.pos c)),
    exp85B1, pow_add, Paqbr84B1.B84_apply, Paqbr83B1.horiz83B1,
    mul_comm (((Paqbr84B1.eY84 Y j).symm t).1.1)
      (((Paqbr84B1.eX84 X l).symm i).1.1),
    mul_comm (((Paqbr84B1.eY84 Y j).symm t).1.2)
      (((Paqbr84B1.eX84 X l).symm i).1.2)]
  have h1 : (Paqbr84A1.root84A1 (q ^ b * r ^ c))⁻¹ ^ (r ^ c)
      = (Paqbr84A1.root84A1 (q ^ b))⁻¹ := by
    rw [inv_pow, mul_comm (q ^ b) (r ^ c),
      Paqbr84A1.root_pow_mul84A1 (pow_ne_zero c hr.pos.ne')
        (pow_ne_zero b hq.pos.ne')]
  have h2 : (Paqbr84A1.root84A1 (q ^ b * r ^ c))⁻¹ ^ (q ^ b)
      = (Paqbr84A1.root84A1 (r ^ c))⁻¹ := by
    rw [inv_pow, Paqbr84A1.root_pow_mul84A1
      (pow_ne_zero b hq.pos.ne') (pow_ne_zero c hr.pos.ne')]
  congr 1
  · rw [pow_mul, h1]
  · rw [pow_mul, h2]

/-- The complex adjoint image is the conjugate transpose of the
complex chart block (inverse-character = star at the complex place). -/
theorem map_phiC_Aadj_eq_conjTranspose85B1 {s q r b c : ℕ}
    (hq : q.Prime) (hr : r.Prime)
    (X Y : Finset (Fin s × ℕ × ℕ)) (l j : Fin s) :
    (Aadj85B1 X Y l j).map (phiC85B1 (Nat.mul_ne_zero
        (pow_ne_zero b hq.pos.ne') (pow_ne_zero c hr.pos.ne')))
      = ((A85B1 X Y l j).map (phiC85B1 (Nat.mul_ne_zero
          (pow_ne_zero b hq.pos.ne') (pow_ne_zero c hr.pos.ne'))))ᴴ := by
  rw [map_phiC_Aadj85B1 hq hr, map_phiC_A85B1 hq.pos.ne' hr.pos.ne']
  ext t i
  have hs1 : star (Paqbr84A1.root84A1 (q ^ b))
      = (Paqbr84A1.root84A1 (q ^ b))⁻¹ := by
    have h := Paqbr84A1.star_root_pow84A1 (pow_ne_zero b hq.pos.ne') 1
    simpa using h
  have hs2 : star (Paqbr84A1.root84A1 (r ^ c))
      = (Paqbr84A1.root84A1 (r ^ c))⁻¹ := by
    have h := Paqbr84A1.star_root_pow84A1 (pow_ne_zero c hr.pos.ne') 1
    simpa using h
  rw [Paqbr84B1.B84_apply, conjTranspose_apply, Paqbr84B1.M84_apply,
    Paqbr83B1.horiz83B1, Paqbr83B1.horiz83B1, star_mul, star_pow,
    star_pow, hs1, hs2,
    mul_comm (((Paqbr84B1.eY84 Y j).symm t).1.1)
      (((Paqbr84B1.eX84 X l).symm i).1.1),
    mul_comm (((Paqbr84B1.eY84 Y j).symm t).1.2)
      (((Paqbr84B1.eX84 X l).symm i).1.2)]
  exact mul_comm _ _

/-! ## Determinant and Gram transport -/

theorem det_map_A85B1 {s q r b c mm : ℕ} {S : Type*} [CommRing S]
    (φ : R85B1 q r b c →+* S) (X Y : Finset (Fin s × ℕ × ℕ))
    (l j : Fin s) (e₁ : Fin (Paqbr83B1.m83B1 X l) ≃ Fin mm)
    (e₂ : Fin (Paqbr83B1.bj83B1 Y j) ≃ Fin mm) :
    (Matrix.reindex e₁ e₂ ((A85B1 X Y l j).map φ)).det
      = φ (Matrix.reindex e₁ e₂ (A85B1 X Y l j)).det := by
  rw [Paqbr84B2.reindex_map84B2]
  exact (RingHom.map_det φ _).symm

theorem map_mul_A_Aadj85B1 {s q r b c : ℕ} {S : Type*} [CommRing S]
    (φ : R85B1 q r b c →+* S) (X Y : Finset (Fin s × ℕ × ℕ))
    (l l' j : Fin s) :
    ((A85B1 X Y l j * Aadj85B1 X Y l' j).map φ)
      = (A85B1 X Y l j).map φ * (Aadj85B1 X Y l' j).map φ :=
  Matrix.map_mul

/-! ## Canonical `ZMod` shores and chart enumerations -/

/-- Canonical `ZMod` label of a physical point `z : Fin s × ℕ × ℕ`:
tag cast from `Fin s`, horizontal coordinates cast to
`ZMod (q^b) × ZMod (r^c)`. -/
def canon85B1 {s q r b c : ℕ} (z : Fin s × ℕ × ℕ) :
    ZMod s × ZMod (q ^ b) × ZMod (r ^ c) :=
  ((z.1.val : ZMod s), (z.2.1 : ZMod (q ^ b)), (z.2.2 : ZMod (r ^ c)))

/-- Canonical `ZMod` shore: image of a physical shore under
`canon85B1`.  Injective on box-bounded shores
(`shoreCanon_card85B1`). -/
def shoreCanon85B1 {s : ℕ} (q r b c : ℕ) (Z : Finset (Fin s × ℕ × ℕ)) :
    Finset (ZMod s × ZMod (q ^ b) × ZMod (r ^ c)) :=
  Z.image canon85B1

theorem canon85B1_injOn {s q r b c : ℕ}
    {Z : Finset (Fin s × ℕ × ℕ)}
    (hZb : ∀ z ∈ Z, z.2.1 < q ^ b ∧ z.2.2 < r ^ c) :
    Set.InjOn (canon85B1 (s := s) (q := q) (r := r) (b := b) (c := c)) Z := by
  intro z hz z' hz' h
  have hb := hZb z hz
  have hb' := hZb z' hz'
  have h1 : (z.1.val : ZMod s) = (z'.1.val : ZMod s) := congrArg Prod.fst h
  have h2 : (z.2.1 : ZMod (q ^ b)) = (z'.2.1 : ZMod (q ^ b)) :=
    congrArg (fun w => w.2.1) h
  have h3 : (z.2.2 : ZMod (r ^ c)) = (z'.2.2 : ZMod (r ^ c)) :=
    congrArg (fun w => w.2.2) h
  have htag : z.1 = z'.1 := by
    apply Fin.ext
    have := (ZMod.natCast_eq_natCast_iff z.1.val z'.1.val s).mp h1
    exact Nat.ModEq.eq_of_lt_of_lt this z.1.isLt z'.1.isLt
  have hq1 : z.2.1 = z'.2.1 := by
    have := (ZMod.natCast_eq_natCast_iff z.2.1 z'.2.1 (q ^ b)).mp h2
    exact Nat.ModEq.eq_of_lt_of_lt this hb.1 hb'.1
  have hr1 : z.2.2 = z'.2.2 := by
    have := (ZMod.natCast_eq_natCast_iff z.2.2 z'.2.2 (r ^ c)).mp h3
    exact Nat.ModEq.eq_of_lt_of_lt this hb.2 hb'.2
  exact Prod.ext htag (Prod.ext hq1 hr1)

theorem shoreCanon_card85B1 {s q r b c : ℕ}
    {Z : Finset (Fin s × ℕ × ℕ)}
    (hZb : ∀ z ∈ Z, z.2.1 < q ^ b ∧ z.2.2 < r ^ c) :
    (shoreCanon85B1 q r b c Z).card = Z.card :=
  Finset.card_image_of_injOn (canon85B1_injOn hZb)

/-- Enumeration of the canonical chart `chartOf (shoreCanon85B1 q r b c Z)
(l.val : ZMod s)` by the same `Fin n` labels as a given enumeration
`e` of the physical chart: `i ↦ cast of ((e.symm i).1)`. -/
noncomputable def eChartCanon85B1 {s q r b c n : ℕ}
    (hq : 0 < q ^ b) (hr : 0 < r ^ c)
    {Z : Finset (Fin s × ℕ × ℕ)}
    (hZb : ∀ z ∈ Z, z.2.1 < q ^ b ∧ z.2.2 < r ^ c) (l : Fin s)
    (e : ↥(Paqbr83B1.chart83B1 Z l) ≃ Fin n) :
    Fin n ≃ ↥(Paqbr83C3.chartOf (shoreCanon85B1 q r b c Z) (l.val : ZMod s)) where
  toFun i := ⟨(((e.symm i).1.1 : ZMod (q ^ b)),
      ((e.symm i).1.2 : ZMod (r ^ c))), by
    rw [Paqbr83C3.mem_chartOf]
    exact Finset.mem_image.mpr
      ⟨(l, (e.symm i).1),
        Paqbr83B1.mem_chart83B1.mp (e.symm i).2, rfl⟩⟩
  invFun h := e ⟨(h.1.1.val, h.1.2.val), by
    have : NeZero (q ^ b) := ⟨hq.ne'⟩
    have : NeZero (r ^ c) := ⟨hr.ne'⟩
    obtain ⟨z, hzZ, hz⟩ := Finset.mem_image.mp
      (Paqbr83C3.mem_chartOf.mp h.2)
    have htag : z.1 = l := by
      have h1 : (z.1.val : ZMod s) = (l.val : ZMod s) :=
        congrArg Prod.fst hz
      apply Fin.ext
      have hmod := (ZMod.natCast_eq_natCast_iff z.1.val l.val s).mp h1
      exact Nat.ModEq.eq_of_lt_of_lt hmod z.1.isLt l.isLt
    have hb := hZb z hzZ
    have hq1 : h.1.1.val = z.2.1 := by
      have h2 : (z.2.1 : ZMod (q ^ b)) = h.1.1 :=
        congrArg (fun w => w.2.1) hz
      rw [← h2, ZMod.val_natCast_of_lt hb.1]
    have hr1 : h.1.2.val = z.2.2 := by
      have h3 : (z.2.2 : ZMod (r ^ c)) = h.1.2 :=
        congrArg (fun w => w.2.2) hz
      rw [← h3, ZMod.val_natCast_of_lt hb.2]
    rw [Paqbr83B1.mem_chart83B1, hq1, hr1, ← htag]
    exact hzZ⟩
  left_inv i := by
    have : NeZero (q ^ b) := ⟨hq.ne'⟩
    have : NeZero (r ^ c) := ⟨hr.ne'⟩
    have hb := hZb (l, (e.symm i).1)
      (Paqbr83B1.mem_chart83B1.mp (e.symm i).2)
    change e _ = i
    conv_rhs => rw [← e.apply_symm_apply i]
    congr 1
    apply Subtype.ext
    exact Prod.ext (ZMod.val_natCast_of_lt hb.1)
      (ZMod.val_natCast_of_lt hb.2)
  right_inv h := by
    have : NeZero (q ^ b) := ⟨hq.ne'⟩
    have : NeZero (r ^ c) := ⟨hr.ne'⟩
    apply Subtype.ext
    dsimp only
    rw [Equiv.symm_apply_apply]
    exact Prod.ext (ZMod.natCast_zmod_val h.1.1)
      (ZMod.natCast_zmod_val h.1.2)

/-- Source chart enumeration for `spectralPair2_chartOf84B2`:
`Fin (m83B1 X l) ≃ ↥(chartOf (shoreCanon85B1 q r b c X) (l.val : ZMod s))`,
same physical labels as the rows of `A85B1 X Y l j`. -/
noncomputable def eXcanon85B1 {s q r b c : ℕ}
    (hq : 0 < q ^ b) (hr : 0 < r ^ c)
    {X : Finset (Fin s × ℕ × ℕ)}
    (hXb : ∀ z ∈ X, z.2.1 < q ^ b ∧ z.2.2 < r ^ c) (l : Fin s) :
    Fin (Paqbr83B1.m83B1 X l)
      ≃ ↥(Paqbr83C3.chartOf (shoreCanon85B1 q r b c X) (l.val : ZMod s)) :=
  eChartCanon85B1 hq hr hXb l (Paqbr84B1.eX84 X l)

/-- Target chart enumeration, same physical labels as the columns
of `A85B1 X Y l j`. -/
noncomputable def eYcanon85B1 {s q r b c : ℕ}
    (hq : 0 < q ^ b) (hr : 0 < r ^ c)
    {Y : Finset (Fin s × ℕ × ℕ)}
    (hYb : ∀ z ∈ Y, z.2.1 < q ^ b ∧ z.2.2 < r ^ c) (j : Fin s) :
    Fin (Paqbr83B1.bj83B1 Y j)
      ≃ ↥(Paqbr83C3.chartOf (shoreCanon85B1 q r b c Y) (j.val : ZMod s)) :=
  eChartCanon85B1 hq hr hYb j (Paqbr84B1.eY84 Y j)

theorem eXcanon85B1_apply {s q r b c : ℕ}
    (hq : 0 < q ^ b) (hr : 0 < r ^ c)
    {X : Finset (Fin s × ℕ × ℕ)}
    (hXb : ∀ z ∈ X, z.2.1 < q ^ b ∧ z.2.2 < r ^ c) (l : Fin s)
    (i : Fin (Paqbr83B1.m83B1 X l)) :
    ((eXcanon85B1 hq hr hXb l i : ZMod (q ^ b) × ZMod (r ^ c)))
      = ((((Paqbr84B1.eX84 X l).symm i).1.1 : ZMod (q ^ b)),
          (((Paqbr84B1.eX84 X l).symm i).1.2 : ZMod (r ^ c))) :=
  rfl

theorem eYcanon85B1_apply {s q r b c : ℕ}
    (hq : 0 < q ^ b) (hr : 0 < r ^ c)
    {Y : Finset (Fin s × ℕ × ℕ)}
    (hYb : ∀ z ∈ Y, z.2.1 < q ^ b ∧ z.2.2 < r ^ c) (j : Fin s)
    (t : Fin (Paqbr83B1.bj83B1 Y j)) :
    ((eYcanon85B1 hq hr hYb j t : ZMod (q ^ b) × ZMod (r ^ c)))
      = ((((Paqbr84B1.eY84 Y j).symm t).1.1 : ZMod (q ^ b)),
          (((Paqbr84B1.eY84 Y j).symm t).1.2 : ZMod (r ^ c))) :=
  rfl

theorem chartOf_shoreCanon_card85B1 {s q r b c : ℕ}
    (hq : 0 < q ^ b) (hr : 0 < r ^ c)
    {Z : Finset (Fin s × ℕ × ℕ)}
    (hZb : ∀ z ∈ Z, z.2.1 < q ^ b ∧ z.2.2 < r ^ c) (l : Fin s) :
    (Paqbr83C3.chartOf (shoreCanon85B1 q r b c Z) (l.val : ZMod s)).card
      = (Paqbr83B1.chart83B1 Z l).card := by
  have h := Fintype.card_congr
    (eChartCanon85B1 hq hr hZb l
      (Fintype.equivFinOfCardEq (Fintype.card_coe
        (Paqbr83B1.chart83B1 Z l)))).symm
  rwa [Fintype.card_coe, Fintype.card_fin] at h

/-- Entry formula (`hentry` shape of `spectralPair2_chartOf84B2`,
proved, not assumed): complex chart entry is `char2` of the
canonical chart points with the same physical labels. -/
theorem entry_char2_85B1 {s q r b c : ℕ} [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime)
    {X Y : Finset (Fin s × ℕ × ℕ)}
    (hXb : ∀ z ∈ X, z.2.1 < q ^ b ∧ z.2.2 < r ^ c)
    (hYb : ∀ z ∈ Y, z.2.1 < q ^ b ∧ z.2.2 < r ^ c)
    (l j : Fin s) (i : Fin (Paqbr83B1.m83B1 X l))
    (t : Fin (Paqbr83B1.bj83B1 Y j)) :
    ((A85B1 X Y l j).map (phiC85B1 (Nat.mul_ne_zero
        (pow_ne_zero b hq.pos.ne') (pow_ne_zero c hr.pos.ne')))) i t
      = Paqbr83C3.char2
          ((eXcanon85B1 (pow_pos hq.pos b) (pow_pos hr.pos c) hXb l i :
            ZMod (q ^ b) × ZMod (r ^ c)))
          ((eYcanon85B1 (pow_pos hq.pos b) (pow_pos hr.pos c) hYb j t :
            ZMod (q ^ b) × ZMod (r ^ c))) := by
  have hp := hXb (l, ((Paqbr84B1.eX84 X l).symm i).1)
    (Paqbr83B1.mem_chart83B1.mp ((Paqbr84B1.eX84 X l).symm i).2)
  have ht := hYb (j, ((Paqbr84B1.eY84 Y j).symm t).1)
    (Paqbr83B1.mem_chart83B1.mp ((Paqbr84B1.eY84 Y j).symm t).2)
  rw [map_phiC_A85B1 hq.pos.ne' hr.pos.ne', Paqbr84B1.M84_apply,
    Paqbr83B1.horiz83B1, eXcanon85B1_apply, eYcanon85B1_apply,
    Paqbr83C3.char2, Paqbr84A1.stdAddChar_mul_eq_root_pow84A1,
    Paqbr84A1.stdAddChar_mul_eq_root_pow84A1,
    ZMod.val_natCast_of_lt hp.1, ZMod.val_natCast_of_lt ht.1,
    ZMod.val_natCast_of_lt hp.2, ZMod.val_natCast_of_lt ht.2]

/-! ## Main theorem: `hblock` from the 84B1 output -/

/-- **Batch85 B1 main theorem** (paper §4, `s ∣ n`): entrance exactly
that of `Paqbr84B1.p5_s_dvd_actual84B1`.  The 84B1 residue roots
`ζq ζr : AlgebraicClosure (ZMod s)` are combined by CRT into a
primitive `H`-th root `η` (`H = q^b * r^c`, `η^(r^c) = ζq`,
`η^(q^b) = ζr`), giving the exact residue map
`phiK85B1 η hη hcop : R85B1 q r b c →+* K84 s` with
`(A85B1 X Y l j).map (phiK85B1 η hη hcop) = M84 ζq ζr X Y l j`.
The literal `hblock` hypothesis of
`Paqbr84B2.spectralPair2_chartOf84B2` (sizes, cross vanishing,
`Qact`, range, `Qblock`, surjectivity, unit determinant) is proved
componentwise from the 84B1 output; `hcrossC`, `hrowGramC`,
`hentry` are not assumed (`hentry` is `entry_char2_85B1`).
Also returned: residue Gram independence/sums in `A/B` form,
complex/residue map and Gram/determinant transport identities, and
canonical `ZMod` shore/chart cardinalities. -/
theorem p5_hblock85B1 {s q r b c : ℕ} [Fact s.Prime]
    (hs : s.Prime) (hq : q.Prime) (hr : r.Prime)
    (hsq : s ≠ q) (hsr : s ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Fin s × ℕ × ℕ)}
    (hXb : ∀ z ∈ X, z.2.1 < q ^ b ∧ z.2.2 < r ^ c)
    (hYb : ∀ z ∈ Y, z.2.1 < q ^ b ∧ z.2.2 < r ^ c)
    (hXne : X.Nonempty) (hYne : Y.Nonempty) (hcard : X.card = Y.card)
    {ζs ξq ξr : ℂ} (hζs : IsPrimitiveRoot ζs s)
    (hξq : IsPrimitiveRoot ξq (q ^ b)) (hξr : IsPrimitiveRoot ξr (r ^ c))
    (hrow : ∀ z ∈ X, ∀ z' ∈ X, z ≠ z' →
      ∑ w ∈ Y, Paqbr83B1.fourier83B1 ζs ξq ξr z w
        * star (Paqbr83B1.fourier83B1 ζs ξq ξr z' w) = 0)
    (hcol : ∀ w ∈ Y, ∀ w' ∈ Y, w ≠ w' →
      ∑ z ∈ X, star (Paqbr83B1.fourier83B1 ζs ξq ξr z w)
        * Paqbr83B1.fourier83B1 ζs ξq ξr z w' = 0)
    (hsn : s ∣ Y.card) :
    ∃ η ζq ζr : Paqbr84B1.K84 s, ∃ mm : ℕ,
      ∃ hη : IsPrimitiveRoot η (q ^ b * r ^ c),
      η ^ (r ^ c) = ζq ∧ η ^ (q ^ b) = ζr
      ∧ IsPrimitiveRoot ζq (q ^ b) ∧ IsPrimitiveRoot ζr (r ^ c)
      ∧ 0 < mm ∧ s * mm = Y.card ∧ mm = Y.card / s
      ∧ (∀ l, Paqbr83B1.m83B1 X l = mm)
      ∧ (∀ j, Paqbr83B1.bj83B1 Y j = mm)
      ∧ (∃ mm' : ℕ, 0 < mm' ∧ s * mm' = Y.card
          ∧ (∀ j, Paqbr83B1.bj83B1 Y j = mm')
          ∧ (∀ l, Paqbr83B1.m83B1 X l = mm')
          ∧ (∀ j k, ∑ l, B85B1 ζq ζr X Y l j
              * ((A85B1 X Y l k).map (phiK85B1 η hη
                  ((((Nat.coprime_primes hs hq).mpr hsq).pow_right b).mul_right
                    (((Nat.coprime_primes hs hr).mpr hsr).pow_right c)))) = 0)
          ∧ (∀ j k (z : ∀ l, Fin (Paqbr83B1.m83B1 X l)
                → Paqbr84B1.K84 s),
              Paqbr83B2.Qact (fun l j => (A85B1 X Y l j).map
                  (phiK85B1 η hη
                    ((((Nat.coprime_primes hs hq).mpr hsq).pow_right b).mul_right
                      (((Nat.coprime_primes hs hr).mpr hsr).pow_right c))))
                (B85B1 ζq ζr X Y) j
                (Paqbr83B2.Qact (fun l j => (A85B1 X Y l j).map
                    (phiK85B1 η hη
                      ((((Nat.coprime_primes hs hq).mpr hsq).pow_right b).mul_right
                        (((Nat.coprime_primes hs hr).mpr hsr).pow_right c))))
                  (B85B1 ζq ζr X Y) k z) = 0)
          ∧ (∀ j (z : ∀ l, Fin (Paqbr83B1.m83B1 X l)
                → Paqbr84B1.K84 s),
              (∃ z₀, Paqbr83B2.Qact (fun l j => (A85B1 X Y l j).map
                    (phiK85B1 η hη
                      ((((Nat.coprime_primes hs hq).mpr hsq).pow_right b).mul_right
                        (((Nat.coprime_primes hs hr).mpr hsr).pow_right c))))
                  (B85B1 ζq ζr X Y) j z₀ = z)
                ↔ ∃ y, Paqbr83B2.Nvec (fun l j => (A85B1 X Y l j).map
                    (phiK85B1 η hη
                      ((((Nat.coprime_primes hs hq).mpr hsq).pow_right b).mul_right
                        (((Nat.coprime_primes hs hr).mpr hsr).pow_right c))))
                  j y = z)
          ∧ (∀ j k l l',
              Paqbr83B2.Qblock (fun l j => (A85B1 X Y l j).map
                  (phiK85B1 η hη
                    ((((Nat.coprime_primes hs hq).mpr hsq).pow_right b).mul_right
                      (((Nat.coprime_primes hs hr).mpr hsr).pow_right c))))
                (B85B1 ζq ζr X Y) j l l'
                = Paqbr83B2.Qblock (fun l j => (A85B1 X Y l j).map
                    (phiK85B1 η hη
                      ((((Nat.coprime_primes hs hq).mpr hsq).pow_right b).mul_right
                        (((Nat.coprime_primes hs hr).mpr hsr).pow_right c))))
                  (B85B1 ζq ζr X Y) k l l')
          ∧ (∀ l j, Function.Surjective
              (((A85B1 X Y l j).map (phiK85B1 η hη
                  ((((Nat.coprime_primes hs hq).mpr hsq).pow_right b).mul_right
                    (((Nat.coprime_primes hs hr).mpr hsr).pow_right c)))) *ᵥ ·))
          ∧ (∀ l j, ∃ e₁ : Fin (Paqbr83B1.m83B1 X l) ≃ Fin mm',
              ∃ e₂ : Fin (Paqbr83B1.bj83B1 Y j) ≃ Fin mm',
                IsUnit (Matrix.reindex e₁ e₂ ((A85B1 X Y l j).map
                  (phiK85B1 η hη
                    ((((Nat.coprime_primes hs hq).mpr hsq).pow_right b).mul_right
                      (((Nat.coprime_primes hs hr).mpr hsr).pow_right c))))).det))
      ∧ (∀ l j, (A85B1 X Y l j).map (phiK85B1 η hη
            ((((Nat.coprime_primes hs hq).mpr hsq).pow_right b).mul_right
              (((Nat.coprime_primes hs hr).mpr hsr).pow_right c)))
          = Paqbr84B1.M84 ζq ζr X Y l j)
      ∧ (∀ l j, (Aadj85B1 X Y l j).map (phiK85B1 η hη
            ((((Nat.coprime_primes hs hq).mpr hsq).pow_right b).mul_right
              (((Nat.coprime_primes hs hr).mpr hsr).pow_right c)))
          = B85B1 ζq ζr X Y l j)
      ∧ (∀ l j, (A85B1 X Y l j).map (phiC85B1 (Nat.mul_ne_zero
            (pow_ne_zero b hq.pos.ne') (pow_ne_zero c hr.pos.ne')))
          = Paqbr84B1.M84 (Paqbr84A1.root84A1 (q ^ b))
              (Paqbr84A1.root84A1 (r ^ c)) X Y l j)
      ∧ (∀ l j, (Aadj85B1 X Y l j).map (phiC85B1 (Nat.mul_ne_zero
            (pow_ne_zero b hq.pos.ne') (pow_ne_zero c hr.pos.ne')))
          = Paqbr84B1.B84 (Paqbr84A1.root84A1 (q ^ b))
              (Paqbr84A1.root84A1 (r ^ c)) X Y l j
          ∧ (Aadj85B1 X Y l j).map (phiC85B1 (Nat.mul_ne_zero
              (pow_ne_zero b hq.pos.ne') (pow_ne_zero c hr.pos.ne')))
            = ((A85B1 X Y l j).map (phiC85B1 (Nat.mul_ne_zero
                (pow_ne_zero b hq.pos.ne') (pow_ne_zero c hr.pos.ne'))))ᴴ)
      ∧ (∀ j k, j ≠ k → ∀ l l',
          B85B1 ζq ζr X Y l j * (A85B1 X Y l k).map (phiK85B1 η hη
              ((((Nat.coprime_primes hs hq).mpr hsq).pow_right b).mul_right
                (((Nat.coprime_primes hs hr).mpr hsr).pow_right c)))
            = B85B1 ζq ζr X Y l' j * (A85B1 X Y l' k).map (phiK85B1 η hη
              ((((Nat.coprime_primes hs hq).mpr hsq).pow_right b).mul_right
                (((Nat.coprime_primes hs hr).mpr hsr).pow_right c))))
      ∧ (∀ j, ∑ l, B85B1 ζq ζr X Y l j * (A85B1 X Y l j).map
            (phiK85B1 η hη
              ((((Nat.coprime_primes hs hq).mpr hsq).pow_right b).mul_right
                (((Nat.coprime_primes hs hr).mpr hsr).pow_right c)))
          = (Y.card : Paqbr84B1.K84 s) • (1 : Matrix
              (Fin (Paqbr83B1.bj83B1 Y j))
              (Fin (Paqbr83B1.bj83B1 Y j)) (Paqbr84B1.K84 s)))
      ∧ (∀ l l', l ≠ l' → ∀ j k,
          (A85B1 X Y l j).map (phiK85B1 η hη
              ((((Nat.coprime_primes hs hq).mpr hsq).pow_right b).mul_right
                (((Nat.coprime_primes hs hr).mpr hsr).pow_right c)))
            * B85B1 ζq ζr X Y l' j
            = (A85B1 X Y l k).map (phiK85B1 η hη
              ((((Nat.coprime_primes hs hq).mpr hsq).pow_right b).mul_right
                (((Nat.coprime_primes hs hr).mpr hsr).pow_right c)))
              * B85B1 ζq ζr X Y l' k)
      ∧ (∀ l, ∑ j, (A85B1 X Y l j).map (phiK85B1 η hη
              ((((Nat.coprime_primes hs hq).mpr hsq).pow_right b).mul_right
                (((Nat.coprime_primes hs hr).mpr hsr).pow_right c)))
            * B85B1 ζq ζr X Y l j
          = (Y.card : Paqbr84B1.K84 s) • (1 : Matrix
              (Fin (Paqbr83B1.m83B1 X l))
              (Fin (Paqbr83B1.m83B1 X l)) (Paqbr84B1.K84 s)))
      ∧ (∀ l l' j, ((A85B1 X Y l j * Aadj85B1 X Y l' j).map
            (phiK85B1 η hη
              ((((Nat.coprime_primes hs hq).mpr hsq).pow_right b).mul_right
                (((Nat.coprime_primes hs hr).mpr hsr).pow_right c))))
          = Paqbr84B1.M84 ζq ζr X Y l j * B85B1 ζq ζr X Y l' j)
      ∧ (∀ l l' j, ((A85B1 X Y l j * Aadj85B1 X Y l' j).map
            (phiC85B1 (Nat.mul_ne_zero (pow_ne_zero b hq.pos.ne')
              (pow_ne_zero c hr.pos.ne'))))
          = Paqbr84B1.M84 (Paqbr84A1.root84A1 (q ^ b))
              (Paqbr84A1.root84A1 (r ^ c)) X Y l j
            * Paqbr84B1.B84 (Paqbr84A1.root84A1 (q ^ b))
              (Paqbr84A1.root84A1 (r ^ c)) X Y l' j)
      ∧ (∀ l j (e₁ : Fin (Paqbr83B1.m83B1 X l) ≃ Fin mm)
            (e₂ : Fin (Paqbr83B1.bj83B1 Y j) ≃ Fin mm),
          (Matrix.reindex e₁ e₂ ((A85B1 X Y l j).map (phiK85B1 η hη
              ((((Nat.coprime_primes hs hq).mpr hsq).pow_right b).mul_right
                (((Nat.coprime_primes hs hr).mpr hsr).pow_right c))))).det
            = phiK85B1 η hη
                ((((Nat.coprime_primes hs hq).mpr hsq).pow_right b).mul_right
                  (((Nat.coprime_primes hs hr).mpr hsr).pow_right c))
              (Matrix.reindex e₁ e₂ (A85B1 X Y l j)).det)
      ∧ (shoreCanon85B1 q r b c X).card = X.card
      ∧ (shoreCanon85B1 q r b c Y).card = Y.card
      ∧ (∀ l : Fin s, (Paqbr83C3.chartOf (shoreCanon85B1 q r b c X)
            (l.val : ZMod s)).card = mm)
      ∧ (∀ j : Fin s, (Paqbr83C3.chartOf (shoreCanon85B1 q r b c Y)
            (j.val : ZMod s)).card = mm) := by
  obtain ⟨ζq, ζr, mm, hζq, hζr, hmmpos, hsmm, hmmdiv, hm, hb,
    hcrossCol, hcolGram, hcrossRow, hrowGram, hBM0, hQQ, hrange,
    hQblock, hsurj, hdet⟩ :=
    Paqbr84B1.p5_s_dvd_actual84B1 hs hq hr hsq hsr hqr
      hXb hYb hXne hYne hcard hζs hξq hξr hrow hcol hsn
  obtain ⟨η, hη, hηq, hηr⟩ :=
    Paqbr83B1.exists_primitive_mul83B1 hq hr hqr hζq hζr
  have hcop : Nat.Coprime s (q ^ b * r ^ c) :=
    (((Nat.coprime_primes hs hq).mpr hsq).pow_right b).mul_right
      (((Nat.coprime_primes hs hr).mpr hsr).pow_right c)
  have hAmap : ∀ l j, (A85B1 X Y l j).map (phiK85B1 η hη hcop)
      = Paqbr84B1.M84 ζq ζr X Y l j :=
    fun l j => map_phiK_A85B1 hη hcop hηq hηr X Y l j
  have hAadjMap : ∀ l j, (Aadj85B1 X Y l j).map (phiK85B1 η hη hcop)
      = B85B1 ζq ζr X Y l j :=
    fun l j => map_phiK_Aadj85B1 hq hr hη hcop hηq hηr X Y l j
  have hfun : (fun l j => (A85B1 X Y l j).map (phiK85B1 η hη hcop))
      = Paqbr84B1.M84 ζq ζr X Y :=
    funext fun l => funext fun j => hAmap l j
  refine ⟨η, ζq, ζr, mm, hη, hηq, hηr, hζq, hζr, hmmpos, hsmm,
    hmmdiv, hm, hb, ?_, hAmap, hAadjMap,
    fun l j => map_phiC_A85B1 hq.pos.ne' hr.pos.ne' X Y l j,
    fun l j => ⟨map_phiC_Aadj85B1 hq hr X Y l j,
      map_phiC_Aadj_eq_conjTranspose85B1 hq hr X Y l j⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    shoreCanon_card85B1 hXb, shoreCanon_card85B1 hYb, ?_, ?_⟩
  · -- literal `hblock` of `spectralPair2_chartOf84B2`
    refine ⟨mm, hmmpos, hsmm, hb, hm, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j k
      rw [Finset.sum_congr rfl (fun l _ => by rw [hAmap l k])]
      exact hBM0 j k
    · intro j k z
      rw [hfun]
      exact hQQ j k z
    · intro j z
      rw [hfun]
      exact hrange j z
    · intro j k l l'
      rw [hfun]
      exact hQblock j k l l'
    · intro l j
      rw [hAmap l j]
      exact hsurj l j
    · intro l j
      obtain ⟨e₁, e₂, he⟩ := hdet l j
      exact ⟨e₁, e₂, by rw [hAmap l j]; exact he⟩
  · intro j k hjk l l'
    rw [hAmap l k, hAmap l' k]
    exact hcrossCol j k hjk l l'
  · intro j
    rw [Finset.sum_congr rfl (fun l _ => by rw [hAmap l j])]
    exact hcolGram j
  · intro l l' hll j k
    rw [hAmap l j, hAmap l k]
    exact hcrossRow l l' hll j k
  · intro l
    rw [Finset.sum_congr rfl (fun j _ => by rw [hAmap l j])]
    exact hrowGram l
  · intro l l' j
    rw [map_mul_A_Aadj85B1, hAmap l j, hAadjMap l' j]
  · intro l l' j
    rw [map_mul_A_Aadj85B1,
      map_phiC_A85B1 hq.pos.ne' hr.pos.ne' X Y l j,
      map_phiC_Aadj85B1 hq hr X Y l' j]
  · intro l j e₁ e₂
    exact det_map_A85B1 (phiK85B1 η hη hcop) X Y l j e₁ e₂
  · intro l
    rw [chartOf_shoreCanon_card85B1 (pow_pos hq.pos b)
      (pow_pos hr.pos c) hXb l]
    exact hm l
  · intro j
    rw [chartOf_shoreCanon_card85B1 (pow_pos hq.pos b)
      (pow_pos hr.pos c) hYb j]
    exact hb j

/-! ## Regression: concrete `s = 3, q = 2, r = 5, b = c = 1`, abstract
genuine shores with `3 ∣ Y.card`, truly calling the main theorem and
checking the produced `hblock` against the literal entrance of
`Paqbr84B2.spectralPair2_chartOf84B2` (remaining arguments are
exactly B2's `hcrossC`, `hrowGramC`, enumerations, `hentry`). -/

theorem regression85B1 {X Y : Finset (Fin 3 × ℕ × ℕ)}
    (hXb : ∀ z ∈ X, z.2.1 < 2 ^ 1 ∧ z.2.2 < 5 ^ 1)
    (hYb : ∀ z ∈ Y, z.2.1 < 2 ^ 1 ∧ z.2.2 < 5 ^ 1)
    (hXne : X.Nonempty) (hYne : Y.Nonempty) (hcard : X.card = Y.card)
    {ζs ξr : ℂ} (hζs : IsPrimitiveRoot ζs 3)
    (hξr : IsPrimitiveRoot ξr 5)
    (hrow : ∀ z ∈ X, ∀ z' ∈ X, z ≠ z' →
      ∑ w ∈ Y, Paqbr83B1.fourier83B1 ζs (-1 : ℂ) ξr z w
        * star (Paqbr83B1.fourier83B1 ζs (-1 : ℂ) ξr z' w) = 0)
    (hcol : ∀ w ∈ Y, ∀ w' ∈ Y, w ≠ w' →
      ∑ z ∈ X, star (Paqbr83B1.fourier83B1 ζs (-1 : ℂ) ξr z w)
        * Paqbr83B1.fourier83B1 ζs (-1 : ℂ) ξr z w' = 0)
    (hsn : 3 ∣ Y.card) :
    ∃ mm : ℕ, 0 < mm ∧ 3 * mm = Y.card
      ∧ (∀ l, Paqbr83B1.m83B1 X l = mm)
      ∧ (∀ j, Paqbr83B1.bj83B1 Y j = mm)
      ∧ (∀ l : Fin 3, (Paqbr83C3.chartOf (shoreCanon85B1 2 5 1 1 X)
            (l.val : ZMod 3)).card = mm) := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : NeZero (2 ^ 1) := ⟨by norm_num⟩
  have : NeZero (5 ^ 1) := ⟨by norm_num⟩
  have hξq : IsPrimitiveRoot (-1 : ℂ) (2 ^ 1) := by
    rw [pow_one]
    exact IsPrimitiveRoot.neg_one 0 (by norm_num)
  have hξr' : IsPrimitiveRoot ξr (5 ^ 1) := by
    rw [pow_one]; exact hξr
  obtain ⟨η, ζq, ζr, mm, hη, -, -, -, -, hmmpos, hsmm, -, hm, hb,
    hblock, -, -, -, -, -, -, -, -, -, -, -, -, -, hchartX, -⟩ :=
    p5_hblock85B1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      hXb hYb hXne hYne hcard hζs hξq hξr' hrow hcol hsn
  -- Literal compatibility with `spectralPair2_chartOf84B2`:
  -- the remaining arguments are B2's `hcrossC`, `hrowGramC`,
  -- `eXcanon85B1 / eYcanon85B1` enumerations and `hentry`
  -- (`entry_char2_85B1`).
  have _hcompat := @Paqbr84B2.spectralPair2_chartOf84B2 3 Y.card 2 5 1 1
    _ _ (Paqbr84B1.K84 3) (R85B1 2 5 1 1) _ _ _ _
    (phiC85B1 (by norm_num))
    (phiK85B1 η hη (by norm_num))
    (A85B1 X Y) (B85B1 ζq ζr X Y)
    (phiC85B1_injective _) (by norm_num) hblock
  exact ⟨mm, hmmpos, hsmm, hm, hb, hchartX⟩

#check @p5_hblock85B1
#check @A85B1
#check @Aadj85B1
#check @phiC85B1
#check @phiK85B1
#check @entry_char2_85B1
#check @eXcanon85B1
#check @eYcanon85B1
#check @regression85B1
#print axioms p5_hblock85B1
#print axioms entry_char2_85B1
#print axioms map_phiK_A85B1
#print axioms map_phiC_Aadj_eq_conjTranspose85B1
#print axioms regression85B1

end Paqbr85B1
