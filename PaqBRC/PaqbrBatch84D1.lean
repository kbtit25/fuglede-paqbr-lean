module

public import PaqBRC.PaqbrBatch83A1
public import PaqBRC.PaqbrBatch83C2

@[expose] public section

namespace Paqbr84D1

open Finset Polynomial

/-!
# Batch84 D1: R1 real suppliers — rectangle identity and equal slice
cardinalities from the actual tiling, consumed by
`Paqbr83C2.terminal_digit_cyclic83C2`

Paper: `coordination/papers/paqbr/PAQBR-terminal-reverse.md` R1.
Dispatch: Batch84 D1.

Batch83C2 proved the terminal digit theorem for an actual tiling
`P ⊕ Q = C_s × C_N` (`s` prime, `s ∤ N`) modulo two named inputs:
the rectangle identity `hrect` for the slice convolution masks
`U_ij = 1_{E_i} * 1_{C_j}` and equal positive slice cardinalities
`hCcard`/`hm` for the `Q`-slices.  This module derives both inputs
from the actual tiling itself, by literal finite Fourier analysis:

1. For a primitive `s`-th root `ζs` and any ordinary `H = C_N`
   character value `w = ζN^t` (`ζN` primitive `N`-th root), the mixed
   character `p ↦ ζs^{p.1} w^{p.2}` has total moment `0` over
   `C_s × C_N` (the pure-`s` factor already vanishes), so by unique
   tiling the product of the `P`- and `Q`-moments is `0`; one factor
   moment vanishes.
2. A vanishing mixed moment is `Σ_i ζs^i M_i = 0` with slice moments
   `M_i ∈ ℚ⟮ζN⟯`; the relative coefficient law
   (`Paqbr83A1.relative_basis83A1` + `Paqbr82C1.galois_coeff_eq`,
   using `gcd(s, N) = 1`) forces all `M_i` of that factor equal.
   At `t = 0` this says one factor has all slice cardinalities equal;
   that factor's cardinal is divisible by `s`, the other's is not
   (`|P|·|Q| = sN`, `s ∤ N`): exactly one factor cardinal is
   divisible by `s`.  We rename that factor `Q` (the theorem is a
   disjunction over the two shores, each with its own common
   complement conclusion).
3. For every `t`, one side's slice `χ_t`-moments are all equal, so
   the rectangle contrast
   `U_ij - U_i'j - U_ij' + U_i'j'` has `χ_t`-Fourier coefficient
   `(M_t(E_i) - M_t(E_i'))(M_t(C_j) - M_t(C_j')) = 0`.  Every ordinary
   `H` Fourier coefficient vanishes; literal finite Fourier inversion
   (the contrast polynomial of degree `< N` vanishes at the `N`
   distinct roots `ζN^t`) gives `hrect` in the integer group algebra.
4. `hCcard`/`hm` are the equal positive slice cardinalities from (2)
   on the renamed shore.  Feeding (3)+(4) into
   `terminal_digit_cyclic83C2` yields the common complement `D` to
   all charts of the renamed factor and disjointness of the other
   factor's slices (the original factor is a graph over `D`).

Residual: none for R1.  The two-primary tiling→CM endpoint is an R2
input (Batch84 C3/D2), not used or claimed here; R1 itself is now
unconditional from the actual tiling.
-/

/-- If `w ^ n = 1`, then `w ^ (a+b).val = w ^ a.val * w ^ b.val` on
`ZMod n`: the exponent only matters modulo `n`. -/
theorem pow_val_add84D1 {n : ℕ} [NeZero n] {w : ℂ} (hw : w ^ n = 1)
    (a b : ZMod n) : w ^ (a + b).val = w ^ a.val * w ^ b.val := by
  rw [← pow_add]
  have hcast : ((a + b).val : ZMod n) = ((a.val + b.val : ℕ) : ZMod n) := by
    push_cast
    simp [ZMod.natCast_val, ZMod.cast_id]
  have hmod : (a + b).val ≡ a.val + b.val [MOD n] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  have hval : (a.val + b.val) % n = (a + b).val := by
    rw [← hmod]
    exact Nat.mod_eq_of_lt (ZMod.val_lt _)
  obtain ⟨k, hk⟩ : ∃ k, a.val + b.val = (a + b).val + n * k := by
    refine ⟨(a.val + b.val) / n, ?_⟩
    have h2 := Nat.mod_add_div (a.val + b.val) n
    omega
  rw [hk, pow_add, pow_mul, hw, one_pow, mul_one]

/-- Ordinary `H = C_N` character moment of a finset at character value
`w` (intended `w = ζN^t`): `Σ_{a ∈ A} w^{a.val}`. -/
def moment84D1 {N : ℕ} (w : ℂ) (A : Finset (ZMod N)) : ℂ :=
  ∑ a ∈ A, w ^ a.val

/-- Fourier coefficient of an integer mask at character value `w`. -/
def evalMask84D1 {N : ℕ} [NeZero N] (w : ℂ)
    (X : AddMonoidAlgebra ℤ (ZMod N)) : ℂ :=
  ∑ h, (X.coeff h : ℂ) * w ^ h.val

theorem evalMask_sub84D1 {N : ℕ} [NeZero N] (w : ℂ)
    (X Y : AddMonoidAlgebra ℤ (ZMod N)) :
    evalMask84D1 w (X - Y) = evalMask84D1 w X - evalMask84D1 w Y := by
  rw [evalMask84D1, evalMask84D1, evalMask84D1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Paqbr83C2.coeff_sub83]
  push_cast
  ring

theorem evalMask_add84D1 {N : ℕ} [NeZero N] (w : ℂ)
    (X Y : AddMonoidAlgebra ℤ (ZMod N)) :
    evalMask84D1 w (X + Y) = evalMask84D1 w X + evalMask84D1 w Y := by
  rw [evalMask84D1, evalMask84D1, evalMask84D1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Paqbr83C2.coeff_add83]
  push_cast
  ring

/-- Fourier coefficient of a slice convolution mask factors as the
product of the slice moments (for `w ^ N = 1`). -/
theorem evalMask_mask_mul84D1 {N : ℕ} [NeZero N] {w : ℂ} (hw : w ^ N = 1)
    (A B : Finset (ZMod N)) :
    evalMask84D1 w (Paqbr83C2.mask83 A * Paqbr83C2.mask83 B)
      = moment84D1 w A * moment84D1 w B := by
  rw [evalMask84D1, moment84D1, moment84D1, Finset.sum_mul_sum]
  have hterm : ∀ h : ZMod N,
      ((Paqbr83C2.mask83 A * Paqbr83C2.mask83 B).coeff h : ℂ) * w ^ h.val
        = ∑ a ∈ A, ∑ b ∈ B, (if a + b = h then w ^ h.val else 0) := by
    intro h
    rw [Paqbr83C2.coeff_mask_mul83]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun h _ => hterm h), Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  exact pow_val_add84D1 hw a b

/-- The unique-representation equivalence of an actual tiling. -/
noncomputable def tilesEquiv84D1 {G : Type*} [AddCommGroup G]
    (P Q : Finset G) (htile : Paqbr83C2.TilesWith83 P Q) : P × Q ≃ G where
  toFun a := a.1.val + a.2.val
  invFun z := Classical.choose (htile z).exists
  left_inv a := by
    apply (htile (a.1.val + a.2.val)).unique _ rfl
    exact Classical.choose_spec (htile (a.1.val + a.2.val)).exists
  right_inv z := Classical.choose_spec (htile z).exists

/-- Cardinality of an actual tiling of `C_s × C_N`: `|P| · |Q| = sN`. -/
theorem card_mul_of_tiles84D1 {s N : ℕ} [NeZero s] [NeZero N]
    (P Q : Finset (ZMod s × ZMod N))
    (htile : Paqbr83C2.TilesWith83 P Q) : P.card * Q.card = s * N := by
  have h := Fintype.card_congr (tilesEquiv84D1 P Q htile)
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
    Fintype.card_prod, ZMod.card, ZMod.card] at h
  exact h

/-- Physical slice of `P ⊆ C_s × C_N` at native label `i` (the literal
expression consumed by `terminal_digit_cyclic83C2`). -/
def slice84D1 {s N : ℕ} (P : Finset (ZMod s × ZMod N)) (i : ZMod s) :
    Finset (ZMod N) :=
  (P.filter (fun p => p.1 = i)).image Prod.snd

/-- Mixed moment of `P` decomposes over its slices. -/
theorem mixedMoment_slice84D1 {s N : ℕ} [NeZero s] [NeZero N]
    (ζs w : ℂ) (P : Finset (ZMod s × ZMod N)) :
    (∑ p ∈ P, ζs ^ p.1.val * w ^ p.2.val)
      = ∑ i, ζs ^ i.val * moment84D1 w (slice84D1 P i) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := P) (t := Finset.univ)
    (g := Prod.fst) (fun p _ => Finset.mem_univ p.1)
    (fun p => ζs ^ p.1.val * w ^ p.2.val)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [moment84D1, slice84D1, Finset.sum_image]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2]
  · intro p hp q hq h
    apply Prod.ext
    · exact (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
    · exact h

/-- `Fin s ≃ ZMod s` via values (avoiding `ZMod.finEquiv`'s match). -/
def finZModEquiv84D1 (s : ℕ) [NeZero s] : Fin s ≃ ZMod s where
  toFun k := (k.val : ZMod s)
  invFun i := ⟨i.val, ZMod.val_lt i⟩
  left_inv k := Fin.ext (ZMod.val_natCast_of_lt k.isLt)
  right_inv i := by simp [ZMod.natCast_val, ZMod.cast_id]

theorem finZModEquiv_val84D1 {s : ℕ} [NeZero s] (k : Fin s) :
    (finZModEquiv84D1 s k).val = (k : ℕ) :=
  ZMod.val_natCast_of_lt k.isLt

/-- Sum of a primitive `s`-th root over `C_s` vanishes. -/
theorem sum_primitive_val84D1 {s : ℕ} [NeZero s] {ζs : ℂ}
    (hζs : IsPrimitiveRoot ζs s) (hs : 1 < s) :
    ∑ i : ZMod s, ζs ^ i.val = 0 := by
  rw [← Equiv.sum_comp (finZModEquiv84D1 s) (fun i => ζs ^ i.val)]
  have hterm : ∀ k : Fin s, ζs ^ (finZModEquiv84D1 s k).val = ζs ^ (k : ℕ) :=
    fun k => by rw [finZModEquiv_val84D1]
  rw [Finset.sum_congr rfl (fun k _ => hterm k),
    Fin.sum_univ_eq_sum_range (fun k => ζs ^ k) s]
  exact hζs.geom_sum_eq_zero hs

/-- **Product Fourier zero at mixed primitive `s`.**  For an actual
tiling `P ⊕ Q = C_s × C_N`, primitive `ζs`, and any ordinary character
value `w` with `w ^ N = 1`, the product of the mixed moments of `P`
and `Q` is zero: it equals the total mixed moment over the whole
group, whose pure-`s` factor vanishes. -/
theorem mixedMoment_product_zero84D1 {s N : ℕ} [NeZero s] [NeZero N]
    (hs : 1 < s) {ζs w : ℂ} (hζs : IsPrimitiveRoot ζs s) (hw : w ^ N = 1)
    (P Q : Finset (ZMod s × ZMod N))
    (htile : Paqbr83C2.TilesWith83 P Q) :
    (∑ p ∈ P, ζs ^ p.1.val * w ^ p.2.val)
      * (∑ q ∈ Q, ζs ^ q.1.val * w ^ q.2.val) = 0 := by
  set χ : ZMod s × ZMod N → ℂ := fun z => ζs ^ z.1.val * w ^ z.2.val with hχ
  have hprod : (∑ p ∈ P, χ p) * (∑ q ∈ Q, χ q)
      = ∑ p ∈ P, ∑ q ∈ Q, χ (p + q) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    simp only [hχ, Prod.fst_add, Prod.snd_add,
      pow_val_add84D1 hζs.pow_eq_one p.1 q.1, pow_val_add84D1 hw p.2 q.2]
    ring
  have htotal : (∑ p ∈ P, ∑ q ∈ Q, χ (p + q)) = ∑ z, χ z := by
    have step1 : (∑ p ∈ P, ∑ q ∈ Q, χ (p + q))
        = ∑ a : P × Q, χ (a.1.val + a.2.val) := by
      calc (∑ p ∈ P, ∑ q ∈ Q, χ (p + q))
          = ∑ p ∈ P, ∑ q : Q, χ (p + q.val) :=
            Finset.sum_congr rfl fun p _ =>
              (Finset.sum_coe_sort Q (fun q => χ (p + q))).symm
        _ = ∑ p : P, ∑ q : Q, χ (p.val + q.val) :=
            (Finset.sum_coe_sort P (fun p => ∑ q : Q, χ (p + q.val))).symm
        _ = ∑ a : P × Q, χ (a.1.val + a.2.val) :=
            (Fintype.sum_prod_type (fun a : P × Q => χ (a.1.val + a.2.val))).symm
    rw [step1]
    exact Equiv.sum_comp (tilesEquiv84D1 P Q htile) χ
  have hzero : ∑ z : ZMod s × ZMod N, χ z = 0 := by
    have hfact : (∑ z : ZMod s × ZMod N, χ z)
        = (∑ i : ZMod s, ζs ^ i.val) * (∑ h : ZMod N, w ^ h.val) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    rw [hfact, sum_primitive_val84D1 hζs hs, zero_mul]
  rw [hprod, htotal, hzero]

/-- **Relative prime coefficient law, slice form.**  If the mixed
moment `Σ_i ζs^i M_i` vanishes, where `M_i` is the `ζN^t`-moment of
the slice `A i` (so `M_i ∈ ℚ⟮ζN⟯`), and `gcd(s, N) = 1`, then all
slice moments `M_i` are equal.  This is
`Paqbr83A1.relative_basis83A1` feeding `Paqbr82C1.galois_coeff_eq`. -/
theorem slice_moments_eq_of_mixed_zero84D1 {s N : ℕ} [NeZero s] [NeZero N]
    (hs : s.Prime) (hN : 0 < N) (hcop : Nat.Coprime s N)
    {ζs ζN : ℂ} (hζs : IsPrimitiveRoot ζs s) (hζN : IsPrimitiveRoot ζN N)
    (t : ℕ) (A : ZMod s → Finset (ZMod N))
    (hzero : ∑ i, ζs ^ i.val * moment84D1 (ζN ^ t) (A i) = 0) :
    ∀ i i', moment84D1 (ζN ^ t) (A i) = moment84D1 (ζN ^ t) (A i') := by
  set K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {ζN} with hK
  have hζNK : ζN ∈ K := IntermediateField.mem_adjoin_simple_self ℚ ζN
  have hmem : ∀ i, moment84D1 (ζN ^ t) (A i) ∈ K := by
    intro i
    rw [moment84D1]
    refine sum_mem fun a _ => pow_mem (pow_mem hζNK t) a.val
  set c : Fin s → K :=
    fun k => ⟨moment84D1 (ζN ^ t) (A (finZModEquiv84D1 s k)), hmem _⟩ with hc
  have hsum : ∑ k : Fin s,
      algebraMap K ℂ (c k) * ζs ^ (k : ℕ) = 0 := by
    have hterm : ∀ k : Fin s, algebraMap K ℂ (c k) * ζs ^ (k : ℕ)
        = ζs ^ (finZModEquiv84D1 s k).val
          * moment84D1 (ζN ^ t) (A (finZModEquiv84D1 s k)) := by
      intro k
      rw [finZModEquiv_val84D1]
      simp only [hc]
      rw [mul_comm]
      rfl
    rw [Finset.sum_congr rfl (fun k _ => hterm k),
      Equiv.sum_comp (finZModEquiv84D1 s)
        (fun i => ζs ^ i.val * moment84D1 (ζN ^ t) (A i))]
    exact hzero
  have heq := Paqbr82C1.galois_coeff_eq hs.two_le hζs
    (Paqbr83A1.relative_basis83A1 hs hN hcop hζs hζN) c hsum
  intro i i'
  have h1 : moment84D1 (ζN ^ t) (A i)
      = (c ((finZModEquiv84D1 s).symm i) : ℂ) := by
    simp only [hc]
    rw [Equiv.apply_symm_apply]
  have h2 : moment84D1 (ζN ^ t) (A i')
      = (c ((finZModEquiv84D1 s).symm i') : ℂ) := by
    simp only [hc]
    rw [Equiv.apply_symm_apply]
  rw [h1, h2, heq ((finZModEquiv84D1 s).symm i),
    heq ((finZModEquiv84D1 s).symm i')]

/-- **Literal finite Fourier inversion on `C_N`.**  An integer mask
whose Fourier coefficient vanishes at every ordinary character
`ζN^t`, `t : Fin N`, is zero: its contrast polynomial has degree
`< N` and vanishes at the `N` distinct roots `ζN^t`. -/
theorem eq_zero_of_evalMask_eq_zero84D1 {N : ℕ} [NeZero N] (hN : 0 < N)
    {ζN : ℂ} (hζN : IsPrimitiveRoot ζN N)
    (R : AddMonoidAlgebra ℤ (ZMod N))
    (h : ∀ t : Fin N, evalMask84D1 (ζN ^ (t : ℕ)) R = 0) : R = 0 := by
  set F : ℂ[X] := ∑ h, monomial h.val ((R.coeff h : ℤ) : ℂ) with hF
  have hdeg : F.natDegree < N := by
    have hle : F.natDegree ≤ N - 1 := by
      refine natDegree_sum_le_of_forall_le Finset.univ _ fun h _ => ?_
      refine le_trans (natDegree_monomial_le _) ?_
      have := ZMod.val_lt h
      omega
    omega
  have heval : ∀ t : Fin N, Polynomial.eval (ζN ^ (t : ℕ)) F = 0 := by
    intro t
    rw [hF, eval_finsetSum]
    have hterm : ∀ h : ZMod N,
        Polynomial.eval (ζN ^ (t : ℕ)) (monomial h.val ((R.coeff h : ℤ) : ℂ))
          = (R.coeff h : ℂ) * (ζN ^ (t : ℕ)) ^ h.val := by
      intro h
      rw [eval_monomial]
    rw [Finset.sum_congr rfl (fun h _ => hterm h)]
    exact h t
  have hinj : Function.Injective (fun t : Fin N => ζN ^ (t : ℕ)) := by
    intro a b hab
    apply Fin.ext
    apply hζN.injOn_pow _ _ hab
    · exact Finset.mem_coe.mpr (Finset.mem_range.mpr a.isLt)
    · exact Finset.mem_coe.mpr (Finset.mem_range.mpr b.isLt)
  have hF0 : F = 0 :=
    eq_zero_of_natDegree_lt_card_of_eval_eq_zero F hinj heval
      (by rwa [Fintype.card_fin])
  have hcoeff : ∀ h : ZMod N, R.coeff h = 0 := by
    intro h
    have hFcoeff : F.coeff h.val = ((R.coeff h : ℤ) : ℂ) := by
      rw [hF, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single h]
      · rw [coeff_monomial]
        simp
      · intro h' _ hne
        rw [coeff_monomial]
        split_ifs with hval
        · exfalso
          apply hne
          have hcast : ((h'.val : ℕ) : ZMod N) = ((h.val : ℕ) : ZMod N) := by
            rw [hval]
          simpa [ZMod.natCast_val, ZMod.cast_id] using hcast
        · rfl
      · simp
    rw [hF0] at hFcoeff
    simp only [coeff_zero] at hFcoeff
    exact Int.cast_eq_zero.mp hFcoeff.symm
  ext h
  simp [hcoeff h]

/-- **Rectangle identity from the actual tiling** (R1): for every
ordinary `H` character, one factor's slice moments are all equal, so
every Fourier coefficient of the rectangle contrast
`U_ij - U_i'j - U_ij' + U_i'j'` vanishes; Fourier inversion gives the
identity in the integer group algebra.  This is exactly the `hrect`
input of `terminal_digit_cyclic83C2`, now derived, not assumed. -/
theorem rectangle_of_tiling84D1 {s N : ℕ} [NeZero s] [NeZero N]
    (hs : s.Prime) (hN : 0 < N)
    (h : ¬ s ∣ N) (P Q : Finset (ZMod s × ZMod N))
    (htile : Paqbr83C2.TilesWith83 P Q) :
    ∀ i i' j j' : ZMod s,
      Paqbr83C2.mask83 (slice84D1 P i) * Paqbr83C2.mask83 (slice84D1 Q j)
        - Paqbr83C2.mask83 (slice84D1 P i') * Paqbr83C2.mask83 (slice84D1 Q j)
        - Paqbr83C2.mask83 (slice84D1 P i) * Paqbr83C2.mask83 (slice84D1 Q j')
        + Paqbr83C2.mask83 (slice84D1 P i') * Paqbr83C2.mask83 (slice84D1 Q j')
        = 0 := by
  set ζs : ℂ := Complex.exp (2 * Real.pi * Complex.I / s) with hζsdef
  set ζN : ℂ := Complex.exp (2 * Real.pi * Complex.I / N) with hζNdef
  have hζs : IsPrimitiveRoot ζs s := Complex.isPrimitiveRoot_exp s hs.pos.ne'
  have hζN : IsPrimitiveRoot ζN N := Complex.isPrimitiveRoot_exp N hN.ne'
  have hcop : Nat.Coprime s N := (Nat.Prime.coprime_iff_not_dvd hs).mpr h
  intro i i' j j'
  apply eq_zero_of_evalMask_eq_zero84D1 hN hζN
  intro t
  have hw : (ζN ^ (t : ℕ)) ^ N = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hζN.pow_eq_one, one_pow]
  have heval : evalMask84D1 (ζN ^ (t : ℕ))
        (Paqbr83C2.mask83 (slice84D1 P i) * Paqbr83C2.mask83 (slice84D1 Q j)
          - Paqbr83C2.mask83 (slice84D1 P i') * Paqbr83C2.mask83 (slice84D1 Q j)
          - Paqbr83C2.mask83 (slice84D1 P i) * Paqbr83C2.mask83 (slice84D1 Q j')
          + Paqbr83C2.mask83 (slice84D1 P i')
            * Paqbr83C2.mask83 (slice84D1 Q j'))
      = (moment84D1 (ζN ^ (t : ℕ)) (slice84D1 P i)
          - moment84D1 (ζN ^ (t : ℕ)) (slice84D1 P i'))
        * (moment84D1 (ζN ^ (t : ℕ)) (slice84D1 Q j)
          - moment84D1 (ζN ^ (t : ℕ)) (slice84D1 Q j')) := by
    rw [evalMask_add84D1, evalMask_sub84D1, evalMask_sub84D1,
      evalMask_mask_mul84D1 hw, evalMask_mask_mul84D1 hw,
      evalMask_mask_mul84D1 hw, evalMask_mask_mul84D1 hw]
    ring
  rw [heval]
  have hprod := mixedMoment_product_zero84D1 hs.one_lt hζs hw P Q htile
  rw [mixedMoment_slice84D1, mixedMoment_slice84D1] at hprod
  rcases mul_eq_zero.mp hprod with hP | hQ
  · have heq := slice_moments_eq_of_mixed_zero84D1 hs hN hcop hζs hζN
      (t : ℕ) (slice84D1 P) hP i i'
    rw [heq, sub_self, zero_mul]
  · have heq := slice_moments_eq_of_mixed_zero84D1 hs hN hcop hζs hζN
      (t : ℕ) (slice84D1 Q) hQ j j'
    rw [heq, sub_self, mul_zero]

/-- Rectangle identity with the two shores swapped (mask multiplication
is commutative), for the renamed shore. -/
theorem rectangle_swap84D1 {s N : ℕ} [NeZero s] [NeZero N]
    (P Q : Finset (ZMod s × ZMod N))
    (hrect : ∀ i i' j j' : ZMod s,
      Paqbr83C2.mask83 (slice84D1 P i) * Paqbr83C2.mask83 (slice84D1 Q j)
        - Paqbr83C2.mask83 (slice84D1 P i') * Paqbr83C2.mask83 (slice84D1 Q j)
        - Paqbr83C2.mask83 (slice84D1 P i) * Paqbr83C2.mask83 (slice84D1 Q j')
        + Paqbr83C2.mask83 (slice84D1 P i') * Paqbr83C2.mask83 (slice84D1 Q j')
        = 0) :
    ∀ j j' i i' : ZMod s,
      Paqbr83C2.mask83 (slice84D1 Q j) * Paqbr83C2.mask83 (slice84D1 P i)
        - Paqbr83C2.mask83 (slice84D1 Q j') * Paqbr83C2.mask83 (slice84D1 P i)
        - Paqbr83C2.mask83 (slice84D1 Q j) * Paqbr83C2.mask83 (slice84D1 P i')
        + Paqbr83C2.mask83 (slice84D1 Q j') * Paqbr83C2.mask83 (slice84D1 P i')
        = 0 := by
  intro j j' i i'
  rw [mul_comm (Paqbr83C2.mask83 (slice84D1 Q j))
        (Paqbr83C2.mask83 (slice84D1 P i)),
    mul_comm (Paqbr83C2.mask83 (slice84D1 Q j'))
        (Paqbr83C2.mask83 (slice84D1 P i)),
    mul_comm (Paqbr83C2.mask83 (slice84D1 Q j))
        (Paqbr83C2.mask83 (slice84D1 P i')),
    mul_comm (Paqbr83C2.mask83 (slice84D1 Q j'))
        (Paqbr83C2.mask83 (slice84D1 P i'))]
  linear_combination hrect i i' j j'

/-- Slice cardinalities sum to the factor cardinal. -/
theorem slice_card_sum84D1 {s N : ℕ} [NeZero s] [NeZero N]
    (P : Finset (ZMod s × ZMod N)) :
    ∑ i, (slice84D1 P i).card = P.card := by
  have hcard : ∀ i : ZMod s,
      (slice84D1 P i).card = (P.filter (fun p => p.1 = i)).card := by
    intro i
    rw [slice84D1, Finset.card_image_of_injOn]
    intro p hp q hq hpq
    rw [Finset.mem_coe, Finset.mem_filter] at hp hq
    exact Prod.ext (hp.2.trans hq.2.symm) hpq
  rw [Finset.sum_congr rfl (fun i _ => hcard i)]
  exact (Finset.card_eq_sum_card_fiberwise
    (fun p _ => Finset.mem_univ p.1)).symm

/-- Moment at the trivial character is the cardinality. -/
theorem moment_one84D1 {N : ℕ} (A : Finset (ZMod N)) :
    moment84D1 1 A = (A.card : ℂ) := by
  simp [moment84D1]

/-- Tiling is symmetric in the two factors. -/
theorem tilesWith_symm84D1 {G : Type*} [AddCommGroup G]
    {P Q : Finset G} (h : Paqbr83C2.TilesWith83 P Q) :
    Paqbr83C2.TilesWith83 Q P := by
  intro z
  obtain ⟨⟨p, q⟩, hpq, huniq⟩ := h z
  refine ⟨⟨q, p⟩, ?_, ?_⟩
  · show q.val + p.val = z
    rw [add_comm]
    exact hpq
  rintro ⟨q', p'⟩ hsum
  have hsum' : p'.val + q'.val = z := by
    rw [add_comm]
    exact hsum
  have heq := huniq ⟨p', q'⟩ hsum'
  exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)

/-- Tiling from injective sums plus the cardinality equality. -/
theorem tilesWith_of_inj_card84D1 {G : Type*} [AddCommGroup G] [Fintype G]
    (P Q : Finset G)
    (hinj : Function.Injective (fun a : P × Q => a.1.val + a.2.val))
    (hcard : P.card * Q.card = Fintype.card G) :
    Paqbr83C2.TilesWith83 P Q := by
  have hcard' : Fintype.card (P × Q) = Fintype.card G := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
    exact hcard
  let e := Fintype.equivOfCardEq hcard'
  have hinj' : Function.Injective
      (e.symm ∘ (fun a : P × Q => a.1.val + a.2.val)) :=
    e.symm.injective.comp hinj
  have hsurj' := Finite.surjective_of_injective hinj'
  intro z
  obtain ⟨a, ha⟩ := hsurj' (e.symm z)
  have haz : a.1.val + a.2.val = z := by
    have h2 := congrArg e ha
    simpa using h2
  exact ⟨a, haz, fun b hb => hinj (show b.1.val + b.2.val = a.1.val + a.2.val by rw [hb, haz])⟩

/-- **R1 terminal digit theorem from the actual tiling, unconditional.**
For `P ⊕ Q = C_s × C_N` with `s` prime and `s ∤ N`:

* the rectangle identity `hrect` for the slice convolution masks is
  derived (every ordinary `H` Fourier coefficient of the contrast
  vanishes, then literal Fourier inversion);
* exactly one factor has all slice cardinalities equal (positive),
  equivalently exactly one factor cardinal is divisible by `s`
  (`|P|·|Q| = sN`, `s ∤ N`); renaming that factor `Q` (first
  disjunct) resp. `P` (second disjunct), `hCcard`/`hm` are derived
  and `terminal_digit_cyclic83C2` gives a common complement `D` to
  all charts of the renamed factor, with the other factor's slices
  pairwise disjoint — the original other factor is a graph over `D`.

No residual hypothesis remains for R1: the two-primary tiling→CM
endpoint is an R2 input only and is neither used nor claimed here. -/
theorem terminal_digit_actual84D1 {s N : ℕ} [NeZero s] [NeZero N]
    [Fact s.Prime] (hs : s.Prime) (hN : 0 < N) (h : ¬ s ∣ N)
    (P Q : Finset (ZMod s × ZMod N))
    (htile : Paqbr83C2.TilesWith83 P Q) :
    (∀ i i' j j' : ZMod s,
      Paqbr83C2.mask83 (slice84D1 P i) * Paqbr83C2.mask83 (slice84D1 Q j)
        - Paqbr83C2.mask83 (slice84D1 P i') * Paqbr83C2.mask83 (slice84D1 Q j)
        - Paqbr83C2.mask83 (slice84D1 P i) * Paqbr83C2.mask83 (slice84D1 Q j')
        + Paqbr83C2.mask83 (slice84D1 P i') * Paqbr83C2.mask83 (slice84D1 Q j')
        = 0)
    ∧ ((∃ D : Finset (ZMod N), ∃ m : ℕ, 0 < m
          ∧ (∀ j, (slice84D1 Q j).card = m)
          ∧ s ∣ Q.card ∧ ¬ s ∣ P.card
          ∧ (∀ j, Paqbr83C2.TilesWith83 D (slice84D1 Q j))
          ∧ (∀ i i', i ≠ i' → Disjoint (slice84D1 P i) (slice84D1 P i'))
          ∧ D = Finset.univ.biUnion (slice84D1 P)
          ∧ ∀ i, slice84D1 P i ⊆ D)
        ∨ (∃ D : Finset (ZMod N), ∃ m : ℕ, 0 < m
          ∧ (∀ i, (slice84D1 P i).card = m)
          ∧ s ∣ P.card ∧ ¬ s ∣ Q.card
          ∧ (∀ i, Paqbr83C2.TilesWith83 D (slice84D1 P i))
          ∧ (∀ j j', j ≠ j' → Disjoint (slice84D1 Q j) (slice84D1 Q j'))
          ∧ D = Finset.univ.biUnion (slice84D1 Q)
          ∧ ∀ j, slice84D1 Q j ⊆ D)) := by
  have hrect := rectangle_of_tiling84D1 hs hN h P Q htile
  refine ⟨hrect, ?_⟩
  -- Shore assembly: given equal slice cardinalities on the `B` shore,
  -- derive `hCcard`/`hm`, the divisibility dichotomy, and consume
  -- `terminal_digit_cyclic83C2`.
  have shore : ∀ {A B : Finset (ZMod s × ZMod N)},
      Paqbr83C2.TilesWith83 A B →
      (∀ i i' j j' : ZMod s,
        Paqbr83C2.mask83 (slice84D1 A i) * Paqbr83C2.mask83 (slice84D1 B j)
          - Paqbr83C2.mask83 (slice84D1 A i')
            * Paqbr83C2.mask83 (slice84D1 B j)
          - Paqbr83C2.mask83 (slice84D1 A i)
            * Paqbr83C2.mask83 (slice84D1 B j')
          + Paqbr83C2.mask83 (slice84D1 A i')
            * Paqbr83C2.mask83 (slice84D1 B j') = 0) →
      (∀ j j', (slice84D1 B j).card = (slice84D1 B j').card) →
      A.card * B.card = s * N →
      ∃ D : Finset (ZMod N), ∃ m : ℕ, 0 < m
        ∧ (∀ j, (slice84D1 B j).card = m)
        ∧ s ∣ B.card ∧ ¬ s ∣ A.card
        ∧ (∀ j, Paqbr83C2.TilesWith83 D (slice84D1 B j))
        ∧ (∀ i i', i ≠ i' → Disjoint (slice84D1 A i) (slice84D1 A i'))
        ∧ D = Finset.univ.biUnion (slice84D1 A)
        ∧ ∀ i, slice84D1 A i ⊆ D := by
    intro A B htileAB hrectAB heqcard hcardAB
    set m : ℕ := (slice84D1 B 0).card with hmdef
    have hCcard : ∀ j, (slice84D1 B j).card = m := fun j => heqcard j 0
    have hBcard : B.card = s * m := by
      rw [← slice_card_sum84D1 B,
        Finset.sum_congr rfl (fun j _ => hCcard j)]
      simp [Finset.sum_const, Finset.card_univ, ZMod.card]
    have hm : 0 < m := by
      by_contra hcon
      push Not at hcon
      have hm0 : m = 0 := by omega
      rw [hBcard, hm0, mul_zero, mul_zero] at hcardAB
      have hpos : 0 < s * N := Nat.mul_pos hs.pos hN
      omega
    have hsdvdB : s ∣ B.card := ⟨m, hBcard⟩
    have hnotdvdA : ¬ s ∣ A.card := by
      rintro ⟨k, hk⟩
      have hcancel : s * k * m = N := by
        apply Nat.mul_left_cancel hs.pos
        calc s * (s * k * m) = A.card * B.card := by
              rw [hk, hBcard]; ring
          _ = s * N := hcardAB
      exact h ⟨k * m, by rw [← hcancel]; ring⟩
    obtain ⟨D, hDtiles, hdisj, hDdef, hsub⟩ :=
      Paqbr83C2.terminal_digit_cyclic83C2 hN h A B htileAB m hrectAB hCcard hm
    exact ⟨D, m, hm, hCcard, hsdvdB, hnotdvdA, hDtiles, hdisj, hDdef, hsub⟩
  -- Pure-`s` moment (`t = 0`): one factor's slice cardinalities are
  -- all equal, by the relative coefficient law.
  set ζs : ℂ := Complex.exp (2 * Real.pi * Complex.I / s) with hζsdef
  set ζN : ℂ := Complex.exp (2 * Real.pi * Complex.I / N) with hζNdef
  have hζs : IsPrimitiveRoot ζs s := Complex.isPrimitiveRoot_exp s hs.pos.ne'
  have hζN : IsPrimitiveRoot ζN N := Complex.isPrimitiveRoot_exp N hN.ne'
  have hcop : Nat.Coprime s N := (Nat.Prime.coprime_iff_not_dvd hs).mpr h
  have hprod := mixedMoment_product_zero84D1 hs.one_lt hζs
    (w := ζN ^ 0) (by simp) P Q htile
  rw [mixedMoment_slice84D1, mixedMoment_slice84D1] at hprod
  have hcardPQ : P.card * Q.card = s * N := card_mul_of_tiles84D1 P Q htile
  have heqcard_of : ∀ {A : Finset (ZMod s × ZMod N)},
      (∑ i, ζs ^ i.val * moment84D1 (ζN ^ 0) (slice84D1 A i)) = 0 →
      ∀ j j', (slice84D1 A j).card = (slice84D1 A j').card := by
    intro A hzero j j'
    have heq := slice_moments_eq_of_mixed_zero84D1 hs hN hcop hζs hζN 0
      (slice84D1 A) hzero j j'
    simp only [pow_zero, moment_one84D1] at heq
    exact_mod_cast heq
  rcases mul_eq_zero.mp hprod with hP | hQ
  · -- `P` is the factor divisible by `s`; rename shores.
    right
    exact shore (tilesWith_symm84D1 htile) (rectangle_swap84D1 P Q hrect)
      (heqcard_of hP) (by rw [mul_comm]; exact hcardPQ)
  · -- `Q` is the factor divisible by `s`.
    left
    exact shore htile hrect (heqcard_of hQ) hcardPQ

/-! ## Regression: concrete tiling truly calling the main theorem.
`s = 2`, `N = 3`, `P = {(0,0), (1,1)}`, `Q = {(0,0), (0,1), (0,2)}`
tiles `C_2 × C_3`; the extracted common complement `D` tiles with
every chart of one shore. -/
example : ∃ D : Finset (ZMod 3),
    (∀ j, Paqbr83C2.TilesWith83 D
        (slice84D1 ({(0, 0), (0, 1), (0, 2)} : Finset (ZMod 2 × ZMod 3)) j))
    ∨ (∀ i, Paqbr83C2.TilesWith83 D
        (slice84D1 ({(0, 0), (1, 1)} : Finset (ZMod 2 × ZMod 3)) i)) := by
  obtain ⟨-, hcase⟩ := terminal_digit_actual84D1 (s := 2) (N := 3)
    (by norm_num) (by norm_num) (by norm_num)
    {(0, 0), (1, 1)} {(0, 0), (0, 1), (0, 2)}
    (tilesWith_of_inj_card84D1 _ _ (by decide) (by decide))
  rcases hcase with ⟨D, -, -, -, -, -, hD, -⟩ | ⟨D, -, -, -, -, -, hD, -⟩
  · exact ⟨D, Or.inl hD⟩
  · exact ⟨D, Or.inr hD⟩

#check @terminal_digit_actual84D1
#check @rectangle_of_tiling84D1
#check @slice_moments_eq_of_mixed_zero84D1
#check @mixedMoment_product_zero84D1
#check @eq_zero_of_evalMask_eq_zero84D1
#print axioms terminal_digit_actual84D1
#print axioms rectangle_of_tiling84D1
#print axioms slice_moments_eq_of_mixed_zero84D1
#print axioms mixedMoment_product_zero84D1
#print axioms eq_zero_of_evalMask_eq_zero84D1
#print axioms card_mul_of_tiles84D1

end Paqbr84D1
