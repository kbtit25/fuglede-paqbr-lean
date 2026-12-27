module

public import Mathlib
public import PaqBRC.PaqbrBatch87C1
public import PaqBRC.PaqbrBatch87C2
public import PaqBRC.PaqbrBatch87B1

@[expose] public section

/-!
# Batch88 C1: Song–Wang Lemma 4.3, weighted actual projection equations

Source: Song–Wang, arXiv:2611.38476v1, §4.3 (Lemma 4.3), consuming
Batch87 C1 (`rowCompression87C1`: Lemma 4.1/4.2, (4.4),
representative rows / cycle DFT, `char2_rep_factor87C1`), Batch87 C2
(the actual weight `w_X` of (4.5), `rowWeight87C2`, and its total
weight equation), and Batch87 B1 (the weighted projection
`P(F,w)` of (2.1)–(2.2), `weightProj`, and unit diagonal
conjugation).

Setup (product coordinates as in 87C1): `D = S ∩ D_{v,u}` with
`S = completeQ87C1 q b B`, row class `X = X_{v,ε,α}`, `1 ≤ v ≤ k`.
The frequency list `F_{v,u}` of Lemma 4.3 is indexed here by the
representatives of the complete `q`-cycles in `D`
(`repSet88C1 D`: points of `D` with `q`-coordinate `< q^{b-1}`,
i.e. the §4.3 representatives `repQ87C1`), with frequency
`z_y = y_q ∈ Z_{q^{b-1}}`; the weight is the actual `w_X` on
`t ∈ Fin (q^{b-1})`; the character root is
`ζ' = (stdAddChar 1)^q`, a primitive `q^{b-1}`-th root.

What is proved (no supply `Prop`; hypotheses are the literal
§1.2/(1.4) inputs already used by 87C1 for Lemma 4.2 commutation):

* `compressRep88C1`, the representative compression
  `M_{y,y'} = q · (K_X)_{y,y'}` on representatives, is an
  orthogonal projection: `K_X` is idempotent by (4.4)
  (`compress_mul87C1`) plus Lemma 4.2 commutation, and grouping
  the intermediate sum over `D` into complete `q`-cycles
  (`sum_eq_q_mul_sum_rep88C1`) turns `K_X² = K_X` into `M² = M`
  (the summand is invariant under the cycle shift because every
  `x ∈ X` has `x_q ≡ α (mod q)`).
* Entry equation (4.6)–(4.7): `M = Φ* P(F_{v,u}, w_X) Φ` for the
  explicit diagonal phase `Φ(y) = ζ_{p^v}^{ε n_y} ζ_{q^b}^{α z_y}`
  (`phase88C1`), via `char2_rep_factor87C1` and grouping
  `∑_{x ∈ X}` by `t(x)`.
* Hence `P(F_{v,u}, w_X)` itself is an orthogonal projection
  (Lemma 4.3), by unit diagonal conjugation (87B1), with diagonal
  `q|X|/|A|` (87C2 total weight equation).

This does **not** prove Lemma 4.4 (`R_v` production, which needs
the §§2–3 induction), `hTwoPrimary'`, or PAQBR.
-/

namespace Paqbr88C1

open Finset Matrix

variable {p q a b k v ε α u : ℕ}

/-- Representatives of the complete `q`-cycles in `D` (§4.3):
points of `D` whose `q`-coordinate lies in `[0, q^{b-1})`. -/
def repSet88C1 (q b : ℕ)
    (D : Finset (ZMod (p ^ a) × ZMod (q ^ b))) :
    Finset (ZMod (p ^ a) × ZMod (q ^ b)) :=
  D.filter (fun y => y.2.val < q ^ (b - 1))

theorem mem_repSet88C1 {D : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    {y : ZMod (p ^ a) × ZMod (q ^ b)} :
    y ∈ repSet88C1 q b D ↔ y ∈ D ∧ y.2.val < q ^ (b - 1) := by
  simp [repSet88C1]

/-- The frequency list `F_{v,u}` of Lemma 4.3, indexed by cycle
representatives: `z_y = y_q ∈ Z_{q^{b-1}}`. -/
def freq88C1 {D : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (y : repSet88C1 q b D) : ℤ :=
  (y.val.2.val : ℤ)

/-- The diagonal phase of (4.6):
`Φ(y) = ζ_{p^v}^{ε n_y} ζ_{q^b}^{α z_y}` where
`y_p = u + p^{a-v} n_y` (so `n_y = y_p.val / p^{a-v}`) and
`z_y = y_q.val`.  Written with `ζ_{p^a}^{p^{a-v}}` for `ζ_{p^v}`. -/
noncomputable def phase88C1 [NeZero (p ^ a)] [NeZero (q ^ b)]
    (v ε α : ℕ) (y : ZMod (p ^ a) × ZMod (q ^ b)) : ℂ :=
  ((ZMod.stdAddChar (1 : ZMod (p ^ a))) ^ p ^ (a - v))
      ^ (ε * (y.1.val / p ^ (a - v)))
    * (ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ (α * y.2.val)

/-- `P(F_{v,u}, w_X)`: Batch87 B1's weighted projection (2.1) at
the representative frequencies, root `ζ' = (stdAddChar 1)^q`
(primitive `q^{b-1}`-th root), and Batch87 C2's actual weight
`w_X(t)`, `t ∈ Fin (q^{b-1})`. -/
noncomputable def weightProj88C1 [NeZero (q ^ b)]
    (A X D : Finset (ZMod (p ^ a) × ZMod (q ^ b))) :
    Matrix (repSet88C1 q b D) (repSet88C1 q b D) ℂ :=
  Paqbr87B1.weightProj ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
    (freq88C1 (p := p) (a := a))
    (fun t : Fin (q ^ (b - 1)) => (t.val : ℤ))
    (fun t : Fin (q ^ (b - 1)) =>
      Paqbr87C2.rowWeight87C2 A X t.val)

/-- Representative compression `M_{y,y'} = q · (K_X)_{y,y'}` on
cycle representatives (§4.3: the `α`-channel block of `K_X` after
the cycle DFT, in unnormalized form). -/
noncomputable def compressRep88C1 [NeZero (p ^ a)] [NeZero (q ^ b)]
    (A B D X : Finset (ZMod (p ^ a) × ZMod (q ^ b))) :
    Matrix (repSet88C1 q b D) (repSet88C1 q b D) ℂ :=
  Matrix.of fun y y' => (q : ℂ) *
    Paqbr87C1.compress87C1 A B D X
      ⟨y.val, (mem_repSet88C1.mp y.property).1⟩
      ⟨y'.val, (mem_repSet88C1.mp y'.property).1⟩

theorem compressRep88C1_apply [NeZero (p ^ a)] [NeZero (q ^ b)]
    (A B D X : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (y y' : repSet88C1 q b D) :
    compressRep88C1 A B D X y y' = (q : ℂ) *
      Paqbr87C1.compress87C1 A B D X
        ⟨y.val, (mem_repSet88C1.mp y.property).1⟩
        ⟨y'.val, (mem_repSet88C1.mp y'.property).1⟩ :=
  rfl

/-! ## Unit phases and the root `ζ'` -/

theorem stdAddChar_one_ne_zero88C1 {N : ℕ} [NeZero N] :
    ZMod.stdAddChar (1 : ZMod N) ≠ 0 := by
  intro h
  have hnorm := AddChar.norm_apply ZMod.stdAddChar (1 : ZMod N)
  rw [h] at hnorm
  simp at hnorm

theorem star_pow_stdAddChar_one88C1 {N : ℕ} [NeZero N] (n : ℕ) :
    star ((ZMod.stdAddChar (1 : ZMod N)) ^ n)
      = ((ZMod.stdAddChar (1 : ZMod N)) ^ n)⁻¹ := by
  rw [star_pow, Paqbr84C1.star_stdAddChar, inv_pow]

theorem phase_ne_zero88C1 [NeZero (p ^ a)] [NeZero (q ^ b)]
    (y : ZMod (p ^ a) × ZMod (q ^ b)) :
    phase88C1 v ε α y ≠ 0 := by
  unfold phase88C1
  exact mul_ne_zero
    (pow_ne_zero _ (pow_ne_zero _ stdAddChar_one_ne_zero88C1))
    (pow_ne_zero _ stdAddChar_one_ne_zero88C1)

theorem star_phase88C1 [NeZero (p ^ a)] [NeZero (q ^ b)]
    (y : ZMod (p ^ a) × ZMod (q ^ b)) :
    star (phase88C1 v ε α y)
      = (phase88C1 v ε α y)⁻¹ := by
  unfold phase88C1
  rw [star_mul, star_pow, star_pow, star_pow,
    Paqbr84C1.star_stdAddChar, Paqbr84C1.star_stdAddChar,
    inv_pow, inv_pow, inv_pow, mul_inv, mul_comm]

theorem phase_mul_star_phase88C1 [NeZero (p ^ a)] [NeZero (q ^ b)]
    (y : ZMod (p ^ a) × ZMod (q ^ b)) :
    phase88C1 v ε α y
        * star (phase88C1 v ε α y) = 1 := by
  rw [star_phase88C1]
  exact mul_inv_cancel₀ (phase_ne_zero88C1 y)

theorem star_phase_mul_phase88C1 [NeZero (p ^ a)] [NeZero (q ^ b)]
    (y : ZMod (p ^ a) × ZMod (q ^ b)) :
    star (phase88C1 v ε α y)
        * phase88C1 v ε α y = 1 := by
  rw [star_phase88C1]
  exact inv_mul_cancel₀ (phase_ne_zero88C1 y)

/-- `ζ' = (stdAddChar 1)^q` is a unit root: nonzero with
`star ζ' = ζ'⁻¹` (needed for 87B1's entry formula). -/
theorem zeta'_ne_zero88C1 [NeZero (q ^ b)] :
    (ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q ≠ 0 :=
  pow_ne_zero _ stdAddChar_one_ne_zero88C1

theorem star_zeta'88C1 [NeZero (q ^ b)] :
    star ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
      = ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)⁻¹ :=
  star_pow_stdAddChar_one88C1 q

/-! ## Cycle representatives: decomposition and grouping over `D` -/

theorem q_pow_eq88C1 (hb : 1 ≤ b) : q ^ b = q * q ^ (b - 1) := by
  conv_lhs => rw [← Nat.sub_add_cancel hb]
  rw [pow_succ']

theorem val_add_nsmul_shiftQ_of_rep88C1 (hq : 0 < q) (hb : 1 ≤ b)
    [NeZero (q ^ b)] {y : ZMod (p ^ a) × ZMod (q ^ b)} {j : ℕ}
    (hy : y.2.val < q ^ (b - 1)) (hj : j < q) :
    (y + j • Paqbr87C1.shiftQ87C1 (p := p) (a := a) q b).2.val
      = y.2.val + j * q ^ (b - 1) := by
  rw [Paqbr87C1.nsmul_shiftQ87C1]
  show (y.2 + ((j * q ^ (b - 1) : ℕ) : ZMod (q ^ b))).val = _
  have hcast : y.2 = ((y.2.val : ℕ) : ZMod (q ^ b)) := by simp
  conv_lhs => rw [hcast]
  rw [← Nat.cast_add, ZMod.val_natCast_of_lt]
  have hm : 0 < q ^ (b - 1) := pow_pos hq _
  calc y.2.val + j * q ^ (b - 1)
      < q ^ (b - 1) + j * q ^ (b - 1) :=
        Nat.add_lt_add_right hy _
    _ = (j + 1) * q ^ (b - 1) := by ring
    _ ≤ q * q ^ (b - 1) :=
        Nat.mul_le_mul_right _ hj
    _ = q ^ b := (q_pow_eq88C1 hb).symm

/-- The representative of a point of a complete cycle is the cycle's
representative (§4.3). -/
theorem repQ_add_nsmul_shiftQ88C1 (hq : q.Prime) (hb : 1 ≤ b)
    [NeZero (q ^ b)] {y : ZMod (p ^ a) × ZMod (q ^ b)} {j : ℕ}
    (hy : y.2.val < q ^ (b - 1)) (hj : j < q) :
    Paqbr87C1.repQ87C1 q b
        (y + j • Paqbr87C1.shiftQ87C1 (p := p) (a := a) q b) = y := by
  refine Prod.ext ?_ ?_
  · rw [Paqbr87C1.repQ_fst87C1, Paqbr87C1.nsmul_shiftQ87C1]
    simp
  · show (Paqbr87C1.repQ87C1 q b
        (y + j • Paqbr87C1.shiftQ87C1 (p := p) (a := a) q b)).2 = y.2
    unfold Paqbr87C1.repQ87C1
    rw [val_add_nsmul_shiftQ_of_rep88C1 hq.pos hb hy hj,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
    simp

/-- Every point is its representative plus a cycle shift (§4.3). -/
theorem repQ_decomp88C1 (hq : 0 < q) (hb : 1 ≤ b)
    [NeZero (q ^ b)] (y : ZMod (p ^ a) × ZMod (q ^ b)) :
    y = Paqbr87C1.repQ87C1 q b y
        + (y.2.val / q ^ (b - 1))
          • Paqbr87C1.shiftQ87C1 (p := p) (a := a) q b
      ∧ y.2.val / q ^ (b - 1) < q := by
  have hm : 0 < q ^ (b - 1) := pow_pos hq _
  constructor
  · refine Prod.ext ?_ ?_
    · simp [Paqbr87C1.shiftQ87C1, Paqbr87C1.repQ_fst87C1]
    · show y.2 = (Paqbr87C1.repQ87C1 q b y
          + (y.2.val / q ^ (b - 1))
            • Paqbr87C1.shiftQ87C1 (p := p) (a := a) q b).2
      rw [Paqbr87C1.nsmul_shiftQ87C1]
      show y.2 = ((y.2.val % q ^ (b - 1) : ℕ) : ZMod (q ^ b))
        + (((y.2.val / q ^ (b - 1)) * q ^ (b - 1) : ℕ)
            : ZMod (q ^ b))
      rw [← Nat.cast_add]
      have hdecomp : y.2.val % q ^ (b - 1)
          + (y.2.val / q ^ (b - 1)) * q ^ (b - 1) = y.2.val := by
        rw [mul_comm]
        exact Nat.mod_add_div _ _
      rw [hdecomp]
      simp
  · rw [Nat.div_lt_iff_lt_mul hm, ← q_pow_eq88C1 hb]
    exact ZMod.val_lt y.2

theorem f_add_nsmul_shiftQ88C1 {f : ZMod (p ^ a) × ZMod (q ^ b) → ℂ}
    (hf : ∀ w, f (w + Paqbr87C1.shiftQ87C1 (p := p) (a := a) q b)
      = f w)
    (y : ZMod (p ^ a) × ZMod (q ^ b)) (j : ℕ) :
    f (y + j • Paqbr87C1.shiftQ87C1 (p := p) (a := a) q b) = f y := by
  induction j with
  | zero => simp
  | succ j ih =>
    have harg : y + (j + 1)
          • Paqbr87C1.shiftQ87C1 (p := p) (a := a) q b
        = (y + j • Paqbr87C1.shiftQ87C1 (p := p) (a := a) q b)
          + Paqbr87C1.shiftQ87C1 (p := p) (a := a) q b := by
      rw [succ_nsmul]
      abel
    rw [harg, hf, ih]

/-- **Grouping over complete `q`-cycles**: if `D` is a union of
complete `q`-cycles (representatives stay in `D`, cycles through
representatives stay in `D`) and `f` is invariant under the cycle
shift, then `∑_{w ∈ D} f w = q ∑_{r ∈ repSet D} f r`.  This is
the averaging step behind Lemma 4.3. -/
theorem sum_eq_q_mul_sum_rep88C1 (hq : q.Prime) (hb : 1 ≤ b)
    [NeZero (q ^ b)]
    {D : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hDrep : ∀ w ∈ D, Paqbr87C1.repQ87C1 q b w ∈ D)
    (hDshift : ∀ r ∈ D, r.2.val < q ^ (b - 1) → ∀ j < q,
      r + j • Paqbr87C1.shiftQ87C1 (p := p) (a := a) q b ∈ D)
    {f : ZMod (p ^ a) × ZMod (q ^ b) → ℂ}
    (hf : ∀ w, f (w + Paqbr87C1.shiftQ87C1 (p := p) (a := a) q b)
      = f w) :
    ∑ w ∈ D, f w = (q : ℂ) * ∑ r ∈ repSet88C1 q b D, f r := by
  classical
  have hm : 0 < q ^ (b - 1) := pow_pos hq.pos _
  let e : D ≃ repSet88C1 q b D × Fin q := {
    toFun := fun w =>
      (⟨Paqbr87C1.repQ87C1 q b w.val, mem_repSet88C1.mpr
          ⟨hDrep w.val w.property, by
            rw [Paqbr87C1.repQ_snd_val87C1 hq hb]
            exact Nat.mod_lt _ hm⟩⟩,
        ⟨w.val.2.val / q ^ (b - 1),
          (repQ_decomp88C1 hq.pos hb w.val).2⟩)
    invFun := fun rj =>
      ⟨rj.1.val + rj.2.val
          • Paqbr87C1.shiftQ87C1 (p := p) (a := a) q b,
        hDshift rj.1.val (mem_repSet88C1.mp rj.1.property).1
          (mem_repSet88C1.mp rj.1.property).2 rj.2.val rj.2.isLt⟩
    left_inv := fun w => by
      apply Subtype.ext
      show Paqbr87C1.repQ87C1 q b w.val
          + (w.val.2.val / q ^ (b - 1))
            • Paqbr87C1.shiftQ87C1 (p := p) (a := a) q b = w.val
      exact (repQ_decomp88C1 hq.pos hb w.val).1.symm
    right_inv := fun rj => by
      obtain ⟨r, j⟩ := rj
      have hr : r.val.2.val < q ^ (b - 1) :=
        (mem_repSet88C1.mp r.property).2
      refine Prod.ext ?_ ?_
      · apply Subtype.ext
        exact repQ_add_nsmul_shiftQ88C1 hq hb hr j.isLt
      · apply Fin.ext
        show (r.val + j.val
            • Paqbr87C1.shiftQ87C1 (p := p) (a := a) q b).2.val
            / q ^ (b - 1) = j.val
        rw [val_add_nsmul_shiftQ_of_rep88C1 hq.pos hb hr j.isLt,
          mul_comm j.val (q ^ (b - 1)),
          Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hr, zero_add] }
  calc ∑ w ∈ D, f w
      = ∑ w : D, f w.val := by
        rw [← Finset.sum_attach, ← Finset.univ_eq_attach]
    _ = ∑ rj : repSet88C1 q b D × Fin q, f rj.1.val := by
        apply Fintype.sum_equiv e
        intro w
        show f w.val = f (Paqbr87C1.repQ87C1 q b w.val)
        conv_lhs => rw [(repQ_decomp88C1 hq.pos hb w.val).1]
        exact f_add_nsmul_shiftQ88C1 hf _ _
    _ = ∑ r : repSet88C1 q b D, ∑ _j : Fin q, f r.val :=
        Fintype.sum_prod_type _
    _ = ∑ r : repSet88C1 q b D, (q : ℂ) * f r.val := by
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
    _ = (q : ℂ) * ∑ r ∈ repSet88C1 q b D, f r := by
        rw [← Finset.mul_sum, Finset.univ_eq_attach]
        exact congrArg _ (Finset.sum_attach _ _)


/-! ## Compression entries and cycle-shift invariance -/

/-- Entry formula for `K_X = U_D^* E_X U_D` (Lemma 4.2):
`(K_X)_{y,y'} = |A|⁻¹ ∑_{x ∈ X} conj(χ_y(x)) χ_{y'}(x)`. -/
theorem compress_entry88C1 [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B D X : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hX : X ⊆ A) (y y' : D) :
    Paqbr87C1.compress87C1 A B D X y y'
      = (A.card : ℂ)⁻¹ * ∑ x ∈ X,
          star (Paqbr83C3.char2 x y.val)
            * Paqbr83C3.char2 x y'.val := by
  classical
  have hterm : ∀ x : A,
      (Paqbr87C1.specMat87C1 A D)ᴴ y x
          * Paqbr87C1.diagProj87C1 A X x x
        = if x.val ∈ X then
            star (Paqbr87C1.specMat87C1 A D x y) else 0 := by
    intro x
    unfold Paqbr87C1.diagProj87C1
    by_cases hx : x.val ∈ X <;> simp [hx, Matrix.conjTranspose_apply]
  have hspec : ∀ x : A,
      star (Paqbr87C1.specMat87C1 A D x y)
          * Paqbr87C1.specMat87C1 A D x y'
        = (A.card : ℂ)⁻¹
          * (star (Paqbr83C3.char2 x.val y.val)
            * Paqbr83C3.char2 x.val y'.val) := by
    intro x
    rw [Paqbr87C1.star_specMat87C1]
    unfold Paqbr87C1.specMat87C1
    calc ((Real.sqrt A.card : ℂ))⁻¹
          * star (Paqbr83C3.char2 x.val y.val)
          * (((Real.sqrt A.card : ℂ))⁻¹
            * Paqbr83C3.char2 x.val y'.val)
        = (((Real.sqrt A.card : ℂ))⁻¹
            * ((Real.sqrt A.card : ℂ))⁻¹)
          * (star (Paqbr83C3.char2 x.val y.val)
            * Paqbr83C3.char2 x.val y'.val) := by ring
      _ = (A.card : ℂ)⁻¹
          * (star (Paqbr83C3.char2 x.val y.val)
            * Paqbr83C3.char2 x.val y'.val) := by
          rw [Paqbr87C1.inv_sqrt_mul_self87C1]
  unfold Paqbr87C1.compress87C1
  rw [Matrix.mul_apply]
  have hmid : ∀ x : A,
      ((Paqbr87C1.specMat87C1 A D)ᴴ
          * Paqbr87C1.diagProj87C1 A X) y x
        = if x.val ∈ X then
            star (Paqbr87C1.specMat87C1 A D x y) else 0 := by
    intro x
    rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · exact hterm x
    · intro z _ hzx
      unfold Paqbr87C1.diagProj87C1
      simp [hzx]
    · simp
  rw [Finset.sum_congr rfl (g := fun x : A => (A.card : ℂ)⁻¹
      * (if x.val ∈ X then
          star (Paqbr83C3.char2 x.val y.val)
            * Paqbr83C3.char2 x.val y'.val else 0))
    (fun x _ => by
      rw [hmid x]
      by_cases hx : x.val ∈ X
      · rw [ite_eq_left hx, ite_eq_left hx]
        exact hspec x
      · rw [ite_eq_right hx, ite_eq_right hx, zero_mul, mul_zero])]
  rw [← Finset.mul_sum]
  congr 1
  calc ∑ x : A, (if x.val ∈ X then
          star (Paqbr83C3.char2 x.val y.val)
            * Paqbr83C3.char2 x.val y'.val else 0)
      = ∑ x ∈ A, (if x ∈ X then
          star (Paqbr83C3.char2 x y.val)
            * Paqbr83C3.char2 x y'.val else 0) := by
        rw [Finset.univ_eq_attach]
        exact Finset.sum_attach A (fun x =>
          if x ∈ X then star (Paqbr83C3.char2 x y.val)
            * Paqbr83C3.char2 x y'.val else 0)
    _ = ∑ x ∈ X, (if x ∈ X then
          star (Paqbr83C3.char2 x y.val)
            * Paqbr83C3.char2 x y'.val else 0) :=
        (Finset.sum_subset hX (fun x _ hx => by simp [hx])).symm
    _ = ∑ x ∈ X, star (Paqbr83C3.char2 x y.val)
          * Paqbr83C3.char2 x y'.val :=
        Finset.sum_congr rfl (fun x hx => by simp [hx])

/-- For `x ∈ A_α`, the cycle shift multiplies `χ_x` by `η^α`,
`η = ζ_{q^b}^{q^{b-1}}` (§4.3). -/
theorem char2_shiftQ_of_mem88C1 (hq : q.Prime) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {x : ZMod (p ^ a) × ZMod (q ^ b)} (hx : x.2.val % q = α) :
    Paqbr83C3.char2 x
        (Paqbr87C1.shiftQ87C1 (p := p) (a := a) q b)
      = ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q ^ (b - 1)) ^ α := by
  have hη : IsPrimitiveRoot
      ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q ^ (b - 1)) q :=
    Paqbr87C1.isPrimitiveRoot_stdAddChar_pow_pred87C1 hq hb
  rw [Paqbr83C3.char2_comm, Paqbr87C1.char2_shiftQ87C1,
    pow_mul (ZMod.stdAddChar (1 : ZMod (q ^ b))) (q ^ (b - 1))
      x.2.val,
    Paqbr87C1.pow_eq_pow_mod87C1 hη.pow_eq_one x.2.val, hx]

/-- The intermediate summand in `K_X² = K_X` at representatives is
invariant under the cycle shift, because every `x ∈ X_{v,ε,α}`
has `x_q ≡ α (mod q)` (§4.3 averaging step). -/
theorem compress_entry_mul_shift_invariant88C1 (hq : q.Prime)
    (hb : 1 ≤ b) [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (y y' : ZMod (p ^ a) × ZMod (q ^ b))
    (w : ZMod (p ^ a) × ZMod (q ^ b)) :
    ((A.card : ℂ)⁻¹ * ∑ x ∈ Paqbr87C1.rowClass87C1 p q v ε α A,
        star (Paqbr83C3.char2 x y)
          * Paqbr83C3.char2 x
            (w + Paqbr87C1.shiftQ87C1 (p := p) (a := a) q b))
      * ((A.card : ℂ)⁻¹
        * ∑ x ∈ Paqbr87C1.rowClass87C1 p q v ε α A,
          star (Paqbr83C3.char2 x
              (w + Paqbr87C1.shiftQ87C1 (p := p) (a := a) q b))
            * Paqbr83C3.char2 x y')
    = ((A.card : ℂ)⁻¹ * ∑ x ∈ Paqbr87C1.rowClass87C1 p q v ε α A,
        star (Paqbr83C3.char2 x y) * Paqbr83C3.char2 x w)
      * ((A.card : ℂ)⁻¹
        * ∑ x ∈ Paqbr87C1.rowClass87C1 p q v ε α A,
          star (Paqbr83C3.char2 x w)
            * Paqbr83C3.char2 x y') := by
  set η : ℂ := ((ZMod.stdAddChar (1 : ZMod (q ^ b)))
    ^ q ^ (b - 1)) ^ α with hηdef
  have hηunit : η * star η = 1 := by
    rw [hηdef, star_pow, star_pow, Paqbr84C1.star_stdAddChar,
      inv_pow, inv_pow]
    exact mul_inv_cancel₀
      (pow_ne_zero _ (pow_ne_zero _ stdAddChar_one_ne_zero88C1))
  have h1 : ∀ x ∈ Paqbr87C1.rowClass87C1 p q v ε α A,
      star (Paqbr83C3.char2 x y)
          * Paqbr83C3.char2 x
            (w + Paqbr87C1.shiftQ87C1 (p := p) (a := a) q b)
        = η * (star (Paqbr83C3.char2 x y)
            * Paqbr83C3.char2 x w) := by
    intro x hx
    rw [Paqbr87C1.mem_rowClass87C1] at hx
    rw [Paqbr86C1.char2_add_right86C1,
      char2_shiftQ_of_mem88C1 hq hb hx.2.2]
    ring
  have h2 : ∀ x ∈ Paqbr87C1.rowClass87C1 p q v ε α A,
      star (Paqbr83C3.char2 x
            (w + Paqbr87C1.shiftQ87C1 (p := p) (a := a) q b))
          * Paqbr83C3.char2 x y'
        = star η * (star (Paqbr83C3.char2 x w)
            * Paqbr83C3.char2 x y') := by
    intro x hx
    rw [Paqbr87C1.mem_rowClass87C1] at hx
    rw [Paqbr86C1.char2_add_right86C1,
      char2_shiftQ_of_mem88C1 hq hb hx.2.2, star_mul]
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2,
    ← Finset.mul_sum, ← Finset.mul_sum]
  calc ((A.card : ℂ)⁻¹ * (η * ∑ x ∈ Paqbr87C1.rowClass87C1 p q v ε α A,
          star (Paqbr83C3.char2 x y) * Paqbr83C3.char2 x w))
        * ((A.card : ℂ)⁻¹ * (star η
          * ∑ x ∈ Paqbr87C1.rowClass87C1 p q v ε α A,
            star (Paqbr83C3.char2 x w)
              * Paqbr83C3.char2 x y'))
      = (η * star η)
        * (((A.card : ℂ)⁻¹
            * ∑ x ∈ Paqbr87C1.rowClass87C1 p q v ε α A,
              star (Paqbr83C3.char2 x y) * Paqbr83C3.char2 x w)
          * ((A.card : ℂ)⁻¹
            * ∑ x ∈ Paqbr87C1.rowClass87C1 p q v ε α A,
              star (Paqbr83C3.char2 x w)
                * Paqbr83C3.char2 x y')) := by ring
    _ = _ := by rw [hηunit, one_mul]

/-! ## The representative compression is an orthogonal projection -/

/-- **Lemma 4.3, compression form**: `M = q·K_X` restricted to
cycle representatives is an orthogonal projection, given Lemma 4.2
commutation `E_X Π_D = Π_D E_X` (supplied in the main theorem by
`diagProj_rowClass_commutes_colProj_inter87C1`) and `D` a union
of complete `q`-cycles. -/
theorem compressRep_isOrthProj88C1 (hq : q.Prime) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B D : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B) (hA : A.Nonempty)
    (hDsub : D ⊆ B)
    (hDrep : ∀ w ∈ D, Paqbr87C1.repQ87C1 q b w ∈ D)
    (hDshift : ∀ r ∈ D, r.2.val < q ^ (b - 1) → ∀ j < q,
      r + j • Paqbr87C1.shiftQ87C1 (p := p) (a := a) q b ∈ D)
    (hcomm : Paqbr87C1.diagProj87C1 A
          (Paqbr87C1.rowClass87C1 p q v ε α A)
        * Paqbr87C1.colProj87C1 A D
      = Paqbr87C1.colProj87C1 A D
        * Paqbr87C1.diagProj87C1 A
          (Paqbr87C1.rowClass87C1 p q v ε α A)) :
    Paqbr87B1.IsOrthProj
      (compressRep88C1 A B D (Paqbr87C1.rowClass87C1 p q v ε α A)) := by
  classical
  set X := Paqbr87C1.rowClass87C1 p q v ε α A with hXdef
  have hXsub : X ⊆ A := Finset.filter_subset _ _
  have hKidem : Paqbr87C1.compress87C1 A B D X
        * Paqbr87C1.compress87C1 A B D X
      = Paqbr87C1.compress87C1 A B D X := by
    have h := Paqbr87C1.compress_mul87C1 (X := X) (X' := X) hspec hDsub hA hcomm
    rwa [Finset.inter_self] at h
  constructor
  · ext y y'
    rw [Matrix.conjTranspose_apply, compressRep88C1_apply,
      compressRep88C1_apply, compress_entry88C1 hXsub,
      compress_entry88C1 hXsub]
    simp only [star_mul, star_sum, Complex.star_def,
      Complex.conj_natCast, Complex.conj_inv, Complex.conj_conj]
    ring
  · ext y y'
    have hkey : Paqbr87C1.compress87C1 A B D X
          ⟨y.val, (mem_repSet88C1.mp y.property).1⟩
          ⟨y'.val, (mem_repSet88C1.mp y'.property).1⟩
        = (q : ℂ) * ∑ r : repSet88C1 q b D,
            Paqbr87C1.compress87C1 A B D X
              ⟨y.val, (mem_repSet88C1.mp y.property).1⟩
              ⟨r.val, (mem_repSet88C1.mp r.property).1⟩
            * Paqbr87C1.compress87C1 A B D X
              ⟨r.val, (mem_repSet88C1.mp r.property).1⟩
              ⟨y'.val, (mem_repSet88C1.mp y'.property).1⟩ := by
      have hf : ∀ w : ZMod (p ^ a) × ZMod (q ^ b),
          ((A.card : ℂ)⁻¹ * ∑ x ∈ X,
              star (Paqbr83C3.char2 x y.val)
                * Paqbr83C3.char2 x
                  (w + Paqbr87C1.shiftQ87C1 (p := p) (a := a) q b))
            * ((A.card : ℂ)⁻¹ * ∑ x ∈ X,
              star (Paqbr83C3.char2 x
                  (w + Paqbr87C1.shiftQ87C1 (p := p) (a := a) q b))
                * Paqbr83C3.char2 x y'.val)
          = ((A.card : ℂ)⁻¹ * ∑ x ∈ X,
              star (Paqbr83C3.char2 x y.val)
                * Paqbr83C3.char2 x w)
            * ((A.card : ℂ)⁻¹ * ∑ x ∈ X,
              star (Paqbr83C3.char2 x w)
                * Paqbr83C3.char2 x y'.val) :=
        fun w => compress_entry_mul_shift_invariant88C1 hq hb
          y.val y'.val w
      calc Paqbr87C1.compress87C1 A B D X
            ⟨y.val, (mem_repSet88C1.mp y.property).1⟩
            ⟨y'.val, (mem_repSet88C1.mp y'.property).1⟩
          = ∑ w : D,
              Paqbr87C1.compress87C1 A B D X
                ⟨y.val, (mem_repSet88C1.mp y.property).1⟩ w
              * Paqbr87C1.compress87C1 A B D X w
                ⟨y'.val, (mem_repSet88C1.mp y'.property).1⟩ := by
            conv_lhs => rw [← hKidem]
            rw [Matrix.mul_apply]
        _ = ∑ w ∈ D,
              ((A.card : ℂ)⁻¹ * ∑ x ∈ X,
                star (Paqbr83C3.char2 x y.val)
                  * Paqbr83C3.char2 x w)
              * ((A.card : ℂ)⁻¹ * ∑ x ∈ X,
                star (Paqbr83C3.char2 x w)
                  * Paqbr83C3.char2 x y'.val) := by
            have hattach : ∑ w : D,
                  Paqbr87C1.compress87C1 A B D X
                    ⟨y.val, (mem_repSet88C1.mp y.property).1⟩ w
                  * Paqbr87C1.compress87C1 A B D X w
                    ⟨y'.val, (mem_repSet88C1.mp y'.property).1⟩
                = ∑ w ∈ D.attach,
                  ((A.card : ℂ)⁻¹ * ∑ x ∈ X,
                    star (Paqbr83C3.char2 x y.val)
                      * Paqbr83C3.char2 x w.val)
                  * ((A.card : ℂ)⁻¹ * ∑ x ∈ X,
                    star (Paqbr83C3.char2 x w.val)
                      * Paqbr83C3.char2 x y'.val) :=
              Finset.sum_congr (Finset.univ_eq_attach D)
                (fun w _ => by
                  rw [compress_entry88C1 hXsub,
                    compress_entry88C1 hXsub])
            rw [hattach]
            exact Finset.sum_attach D (fun w => ((A.card : ℂ)⁻¹ * ∑ x ∈ X,
                    star (Paqbr83C3.char2 x y.val)
                      * Paqbr83C3.char2 x w)
                  * ((A.card : ℂ)⁻¹ * ∑ x ∈ X,
                    star (Paqbr83C3.char2 x w)
                      * Paqbr83C3.char2 x y'.val))
        _ = (q : ℂ) * ∑ r ∈ repSet88C1 q b D,
              ((A.card : ℂ)⁻¹ * ∑ x ∈ X,
                star (Paqbr83C3.char2 x y.val)
                  * Paqbr83C3.char2 x r)
              * ((A.card : ℂ)⁻¹ * ∑ x ∈ X,
                star (Paqbr83C3.char2 x r)
                  * Paqbr83C3.char2 x y'.val) :=
            sum_eq_q_mul_sum_rep88C1 hq hb hDrep hDshift hf
        _ = (q : ℂ) * ∑ r : repSet88C1 q b D,
              Paqbr87C1.compress87C1 A B D X
                ⟨y.val, (mem_repSet88C1.mp y.property).1⟩
                ⟨r.val, (mem_repSet88C1.mp r.property).1⟩
              * Paqbr87C1.compress87C1 A B D X
                ⟨r.val, (mem_repSet88C1.mp r.property).1⟩
                ⟨y'.val, (mem_repSet88C1.mp y'.property).1⟩ := by
            congr 1
            symm
            have hattach : ∑ r : repSet88C1 q b D,
                  Paqbr87C1.compress87C1 A B D X
                    ⟨y.val, (mem_repSet88C1.mp y.property).1⟩
                    ⟨r.val, (mem_repSet88C1.mp r.property).1⟩
                  * Paqbr87C1.compress87C1 A B D X
                    ⟨r.val, (mem_repSet88C1.mp r.property).1⟩
                    ⟨y'.val, (mem_repSet88C1.mp y'.property).1⟩
                = ∑ r ∈ (repSet88C1 q b D).attach,
                  ((A.card : ℂ)⁻¹ * ∑ x ∈ X,
                    star (Paqbr83C3.char2 x y.val)
                      * Paqbr83C3.char2 x r.val)
                  * ((A.card : ℂ)⁻¹ * ∑ x ∈ X,
                    star (Paqbr83C3.char2 x r.val)
                      * Paqbr83C3.char2 x y'.val) :=
              Finset.sum_congr (Finset.univ_eq_attach (repSet88C1 q b D))
                (fun r _ => by
                  rw [compress_entry88C1 hXsub,
                    compress_entry88C1 hXsub])
            rw [hattach]
            exact Finset.sum_attach (repSet88C1 q b D) (fun w => ((A.card : ℂ)⁻¹ * ∑ x ∈ X,
                    star (Paqbr83C3.char2 x y.val)
                      * Paqbr83C3.char2 x w)
                  * ((A.card : ℂ)⁻¹ * ∑ x ∈ X,
                    star (Paqbr83C3.char2 x w)
                      * Paqbr83C3.char2 x y'.val))
    rw [Matrix.mul_apply, compressRep88C1_apply]
    rw [Finset.sum_congr rfl (g := fun r : repSet88C1 q b D =>
      (q : ℂ) * ((q : ℂ)
        * (Paqbr87C1.compress87C1 A B D X
            ⟨y.val, (mem_repSet88C1.mp y.property).1⟩
            ⟨r.val, (mem_repSet88C1.mp r.property).1⟩
          * Paqbr87C1.compress87C1 A B D X
            ⟨r.val, (mem_repSet88C1.mp r.property).1⟩
            ⟨y'.val, (mem_repSet88C1.mp y'.property).1⟩)))
      (fun r _ => by
        rw [compressRep88C1_apply, compressRep88C1_apply]
        ring)]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← hkey]


/-! ## Entry equation: `M = Φ* P(F_{v,u}, w_X) Φ` -/

theorem stdAddChar_ne_zero88C1 {N : ℕ} [NeZero N] (a : ZMod N) :
    ZMod.stdAddChar a ≠ 0 := by
  intro h
  have hnorm := AddChar.norm_apply ZMod.stdAddChar a
  rw [h] at hnorm
  simp at hnorm

/-- The 87C1 and 87C2 row classes are the same finset. -/
theorem rowClass87C1_eq87C2 (A : Finset (ZMod (p ^ a) × ZMod (q ^ b))) :
    Paqbr87C1.rowClass87C1 p q v ε α A
      = Paqbr87C2.rowClass87C2 A v ε α := by
  ext x
  simp [Paqbr87C1.mem_rowClass87C1, Paqbr87C2.mem_rowClass87C2]

/-- **Lemma 4.3 entry equation (4.6)–(4.7)**:
`M_{y,y'} = conj(Φ(y)) · P(F_{v,u}, w_X)_{y,y'} · Φ(y')` for
representatives `y, y' ∈ D`, where `D` lies in the column class
`D_{v,u}` (`y_p ≡ u (mod p^{a-v})`).  Via
`char2_rep_factor87C1` and grouping `∑_{x ∈ X}` by `t(x)`, whose
fiber counts are exactly the numerators of `w_X` (4.5). -/
theorem compressRep_eq_phase_weightProj88C1 (hp : p.Prime)
    (hq : q.Prime) (hb : 1 ≤ b) (hva : v ≤ a) (hα : α < q)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B D : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hAcard : A.card ≠ 0)
    (hDcol : ∀ y ∈ D, y.1.val % p ^ (a - v) = u)
    (y y' : repSet88C1 q b D) :
    compressRep88C1 A B D (Paqbr87C1.rowClass87C1 p q v ε α A) y y'
      = star (phase88C1 v ε α y.val)
        * weightProj88C1 A (Paqbr87C2.rowClass87C2 A v ε α) D y y'
        * phase88C1 v ε α y'.val := by
  classical
  set X := Paqbr87C1.rowClass87C1 p q v ε α A with hXdef
  set ζ' : ℂ := (ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q with hζ'def
  set Δ : ℤ := (y'.val.2.val : ℤ) - (y.val.2.val : ℤ) with hΔdef
  have hyD : y.val ∈ D := (mem_repSet88C1.mp y.property).1
  have hy'D : y'.val ∈ D := (mem_repSet88C1.mp y'.property).1
  -- Character factorisation at representatives, for `x ∈ X`.
  have hfactor : ∀ (r : repSet88C1 q b D) (hr : r.val ∈ D)
      {x : ZMod (p ^ a) × ZMod (q ^ b)} (hx : x ∈ X),
      Paqbr83C3.char2 x r.val
        = ZMod.stdAddChar (x.1 * ((u : ℕ) : ZMod (p ^ a)))
          * phase88C1 v ε α r.val
          * ζ' ^ (Paqbr87C2.tCoord87C2 x * r.val.2.val) := by
    intro r hr x hx
    rw [hXdef, Paqbr87C1.mem_rowClass87C1] at hx
    have hr1 : r.val.1
        = ((u + p ^ (a - v) * (r.val.1.val / p ^ (a - v)) : ℕ)
            : ZMod (p ^ a)) := by
      have hval : u + p ^ (a - v) * (r.val.1.val / p ^ (a - v))
          = r.val.1.val := by
        rw [← hDcol r.val hr]
        exact Nat.mod_add_div _ _
      rw [hval]
      simp
    have hr2 : r.val.2 = ((r.val.2.val : ℕ) : ZMod (q ^ b)) := by
      simp
    have hx2 : x.2.val
        = α + q * Paqbr87C2.tCoord87C2 x :=
      (Paqbr87C2.tCoord_spec87C2 hq.pos hb hα hx.2.2).1
    exact Paqbr87C1.char2_rep_factor87C1 hp hq hva hr1 hr2
      hx.2.1 hx2
  -- Termwise: phases and the `t(x)` character survive.
  have hterm : ∀ x ∈ X,
      star (Paqbr83C3.char2 x y.val)
          * Paqbr83C3.char2 x y'.val
        = star (phase88C1 v ε α y.val)
          * phase88C1 v ε α y'.val
          * ζ' ^ ((Paqbr87C2.tCoord87C2 x : ℤ) * Δ) := by
    intro x hx
    rw [hfactor y hyD hx, hfactor y' hy'D hx]
    have hAne : ZMod.stdAddChar (x.1 * ((u : ℕ) : ZMod (p ^ a)))
        ≠ 0 := stdAddChar_ne_zero88C1 _
    have hζ'ne : ζ' ≠ 0 := zeta'_ne_zero88C1
    have hpow : (ζ' ^ (Paqbr87C2.tCoord87C2 x * y.val.2.val))⁻¹
          * ζ' ^ (Paqbr87C2.tCoord87C2 x * y'.val.2.val)
        = ζ' ^ ((Paqbr87C2.tCoord87C2 x : ℤ) * Δ) := by
      rw [← zpow_natCast ζ' (Paqbr87C2.tCoord87C2 x * y.val.2.val),
        ← zpow_natCast ζ' (Paqbr87C2.tCoord87C2 x * y'.val.2.val),
        ← _root_.zpow_neg, ← zpow_add₀ hζ'ne]
      congr 1
      rw [hΔdef]
      push_cast
      ring
    calc star (ZMod.stdAddChar (x.1 * ((u : ℕ) : ZMod (p ^ a)))
            * phase88C1 v ε α y.val
            * ζ' ^ (Paqbr87C2.tCoord87C2 x * y.val.2.val))
          * (ZMod.stdAddChar (x.1 * ((u : ℕ) : ZMod (p ^ a)))
            * phase88C1 v ε α y'.val
            * ζ' ^ (Paqbr87C2.tCoord87C2 x * y'.val.2.val))
        = (star (phase88C1 v ε α y.val)
            * phase88C1 v ε α y'.val)
          * ((ZMod.stdAddChar (x.1 * ((u : ℕ) : ZMod (p ^ a))))⁻¹
            * ZMod.stdAddChar (x.1 * ((u : ℕ) : ZMod (p ^ a))))
          * ((ζ' ^ (Paqbr87C2.tCoord87C2 x * y.val.2.val))⁻¹
            * ζ' ^ (Paqbr87C2.tCoord87C2 x * y'.val.2.val)) := by
          rw [star_mul, star_mul, Paqbr84C1.star_stdAddChar,
            star_pow, star_zeta'88C1, inv_pow]
          ring
      _ = star (phase88C1 v ε α y.val)
            * phase88C1 v ε α y'.val
            * ζ' ^ ((Paqbr87C2.tCoord87C2 x : ℤ) * Δ) := by
          rw [inv_mul_cancel₀ hAne, hpow]
          ring
  -- Group `∑_{x ∈ X}` by `t(x)`.
  have hgroup : ∑ x ∈ X,
        ζ' ^ ((Paqbr87C2.tCoord87C2 x : ℤ) * Δ)
      = ∑ t ∈ Finset.range (q ^ (b - 1)),
          ((X.filter (fun x => Paqbr87C2.tCoord87C2 x = t)).card : ℂ)
            * ζ' ^ ((t : ℤ) * Δ) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := X) (t := Finset.range (q ^ (b - 1)))
      (g := fun x => Paqbr87C2.tCoord87C2 x)
      (fun x hx => by
        rw [hXdef, Paqbr87C1.mem_rowClass87C1] at hx
        exact Finset.mem_range.mpr
          (Paqbr87C2.tCoord_spec87C2 hq.pos hb hα hx.2.2).2)]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.sum_congr rfl (g := fun _ =>
      ζ' ^ ((t : ℤ) * Δ)) (fun x hx => by
        rw [Finset.mem_filter] at hx
        rw [hx.2]),
      Finset.sum_const, nsmul_eq_mul]
  -- The two sides in grouped form.
  have hM : compressRep88C1 A B D X y y'
      = star (phase88C1 v ε α y.val)
        * phase88C1 v ε α y'.val
        * ((q : ℂ) / A.card
          * ∑ t ∈ Finset.range (q ^ (b - 1)),
            ((X.filter (fun x => Paqbr87C2.tCoord87C2 x = t)).card : ℂ)
              * ζ' ^ ((t : ℤ) * Δ)) := by
    have hXsub : X ⊆ A := by
      rw [hXdef]
      exact Finset.filter_subset _ _
    rw [compressRep88C1_apply, compress_entry88C1 hXsub,
      Finset.sum_congr rfl hterm, ← Finset.mul_sum, hgroup]
    rw [div_eq_mul_inv]
    ring
  have hP : weightProj88C1 A (Paqbr87C2.rowClass87C2 A v ε α) D y y'
      = (q : ℂ) / A.card
        * ∑ t ∈ Finset.range (q ^ (b - 1)),
          ((X.filter (fun x => Paqbr87C2.tCoord87C2 x = t)).card : ℂ)
            * ζ' ^ ((t : ℤ) * Δ) := by
    unfold weightProj88C1
    rw [Paqbr87B1.weightProj_entry zeta'_ne_zero88C1
      star_zeta'88C1, ← hζ'def,
      show freq88C1 y' - freq88C1 y = Δ from rfl]
    rw [Fin.sum_univ_eq_sum_range
      (fun t => ((Paqbr87C2.rowWeight87C2 A
            (Paqbr87C2.rowClass87C2 A v ε α) t : ℚ) : ℂ)
        * ζ' ^ ((t : ℤ) * Δ)) (q ^ (b - 1))]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    have hw : ((Paqbr87C2.rowWeight87C2 A
            (Paqbr87C2.rowClass87C2 A v ε α) t : ℚ) : ℂ)
        = (q : ℂ)
          * ((X.filter (fun x => Paqbr87C2.tCoord87C2 x = t)).card : ℂ)
          / A.card := by
      rw [Paqbr87C2.rowWeight_eq87C2 hq.pos A _ hAcard t,
        ← rowClass87C1_eq87C2]
      push_cast
      ring
    rw [hw]
    ring
  rw [hM, hP]
  ring


/-! ## Lemma 4.3 assembled -/

/-- `D = S ∩ D_{v,u}` of §4.2–4.3. -/
def cycleCol88C1 (v u : ℕ)
    (B : Finset (ZMod (p ^ a) × ZMod (q ^ b))) :
    Finset (ZMod (p ^ a) × ZMod (q ^ b)) :=
  Paqbr87C1.completeQ87C1 (p := p) (a := a) q b B
    ∩ Paqbr87C1.colClass87C1 p a v u B

theorem cycleCol_properties88C1 (hq : q.Prime) (hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {B : Finset (ZMod (p ^ a) × ZMod (q ^ b))} :
    (∀ w ∈ cycleCol88C1 v u B, Paqbr87C1.repQ87C1 q b w
        ∈ cycleCol88C1 v u B)
    ∧ (∀ r ∈ cycleCol88C1 v u B, r.2.val < q ^ (b - 1) →
        ∀ j < q, r + j • Paqbr87C1.shiftQ87C1 (p := p) (a := a) q b
          ∈ cycleCol88C1 v u B)
    ∧ cycleCol88C1 v u B ⊆ B
    ∧ ∀ y ∈ cycleCol88C1 v u B, y.1.val % p ^ (a - v) = u := by
  have hmem : ∀ y : ZMod (p ^ a) × ZMod (q ^ b),
      y ∈ cycleCol88C1 v u B
        ↔ y ∈ Paqbr87C1.completeQ87C1 (p := p) (a := a) q b B
          ∧ y ∈ B ∧ y.1.val % p ^ (a - v) = u := by
    intro y
    simp [cycleCol88C1, Paqbr87C1.mem_colClass87C1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [hmem] at hw ⊢
    have hrep := Paqbr87C1.repQ_mem_completeQ87C1 hq hb hw.1
    refine ⟨hrep, Paqbr87C1.completeQ_subset87C1 hrep, ?_⟩
    rw [Paqbr87C1.repQ_fst87C1]
    exact hw.2.2
  · intro r hr _ j _
    rw [hmem] at hr ⊢
    have hshift : r + j • Paqbr87C1.shiftQ87C1 (p := p) (a := a) q b
        ∈ Paqbr87C1.completeQ87C1 (p := p) (a := a) q b B :=
      (Paqbr87C1.mem_completeQ_add_nsmul_shiftQ87C1 hq hb r j).mpr
        hr.1
    refine ⟨hshift, Paqbr87C1.completeQ_subset87C1 hshift, ?_⟩
    rw [Paqbr87C1.nsmul_shiftQ87C1]
    simp [hr.2.2]
  · intro y hy
    exact ((hmem y).mp hy).2.1
  · intro y hy
    exact ((hmem y).mp hy).2.2

/-- **Song–Wang Lemma 4.3 (weighted actual projection equations)**:
for `1 ≤ v ≤ k`, `u < p^{a-v}`, `α < q`, under the literal
§1.2/(1.4) inputs used by 87C1 (`B[N/p^h] = 0` for `h < k`), the
weighted projection `P(F_{v,u}, w_X)` on cycle representatives of
`D = S ∩ D_{v,u}` with the actual weight `w_X` (4.5) is an
orthogonal projection; it is diagonal-phase conjugate to the
representative compression `M = q·K_X`, which is itself an
orthogonal projection by (4.4) and cycle grouping; its diagonal
is the total weight `q|X|/|A|`.  No supply `Prop` is assumed.
Lemma 4.4 (`R_v`) is not claimed. -/
theorem lemma43_weighted_projection88C1 (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hb : 1 ≤ b)
    (hk : 1 ≤ k) (hka : k ≤ a)
    [NeZero (p ^ a)] [NeZero (q ^ b)]
    {A B : Finset (ZMod (p ^ a) × ZMod (q ^ b))}
    (hspec : Paqbr83C3.SpectralPair2 A B) (hA : A.Nonempty)
    (hBzero : ∀ h < k, Paqbr83C3.fourier2 B
      (((p ^ h : ℕ) : ZMod (p ^ a)), 1) = 0)
    (hv1 : 1 ≤ v) (hvk : v ≤ k) (hu : u < p ^ (a - v))
    (hα : α < q) :
    Paqbr87B1.IsOrthProj
        (weightProj88C1 A (Paqbr87C2.rowClass87C2 A v ε α)
          (cycleCol88C1 v u B))
    ∧ Paqbr87B1.IsOrthProj
        (compressRep88C1 A B (cycleCol88C1 v u B)
          (Paqbr87C1.rowClass87C1 p q v ε α A))
    ∧ (∀ y y' : repSet88C1 q b (cycleCol88C1 v u B),
        compressRep88C1 A B (cycleCol88C1 v u B)
            (Paqbr87C1.rowClass87C1 p q v ε α A) y y'
          = star (phase88C1 v ε α y.val)
            * weightProj88C1 A (Paqbr87C2.rowClass87C2 A v ε α)
                (cycleCol88C1 v u B) y y'
            * phase88C1 v ε α y'.val)
    ∧ (∀ y : repSet88C1 q b (cycleCol88C1 v u B),
        weightProj88C1 A (Paqbr87C2.rowClass87C2 A v ε α)
            (cycleCol88C1 v u B) y y
          = (q : ℂ) * (Paqbr87C2.rowClass87C2 A v ε α).card
            / A.card)
    ∧ (∀ y : repSet88C1 q b (cycleCol88C1 v u B),
        y.val.2.val < q ^ (b - 1)
        ∧ freq88C1 y = (y.val.2.val : ℤ)) := by
  classical
  obtain ⟨hDrep, hDshift, hDsub, hDcol⟩ :=
    cycleCol_properties88C1 (p := p) (a := a) (v := v) (u := u)
      (B := B) hq hb
  have hAcard : A.card ≠ 0 := (Finset.card_pos.mpr hA).ne'
  have hcomm : Paqbr87C1.diagProj87C1 A
        (Paqbr87C1.rowClass87C1 p q v ε α A)
      * Paqbr87C1.colProj87C1 A (cycleCol88C1 v u B)
    = Paqbr87C1.colProj87C1 A (cycleCol88C1 v u B)
      * Paqbr87C1.diagProj87C1 A
        (Paqbr87C1.rowClass87C1 p q v ε α A) :=
    Paqbr87C1.diagProj_rowClass_commutes_colProj_inter87C1
      hp hq hpq hb hk hka hv1 hvk hspec hA hBzero hu
  have hMorth : Paqbr87B1.IsOrthProj
      (compressRep88C1 A B (cycleCol88C1 v u B)
        (Paqbr87C1.rowClass87C1 p q v ε α A)) :=
    compressRep_isOrthProj88C1 hq hb hspec hA hDsub hDrep hDshift
      hcomm
  have hentry : ∀ y y' : repSet88C1 q b (cycleCol88C1 v u B),
      compressRep88C1 A B (cycleCol88C1 v u B)
          (Paqbr87C1.rowClass87C1 p q v ε α A) y y'
        = star (phase88C1 v ε α y.val)
          * weightProj88C1 A (Paqbr87C2.rowClass87C2 A v ε α)
              (cycleCol88C1 v u B) y y'
          * phase88C1 v ε α y'.val :=
    fun y y' => compressRep_eq_phase_weightProj88C1 hp hq hb
      (le_trans hvk hka) hα hAcard hDcol y y'
  have hPorth : Paqbr87B1.IsOrthProj
      (weightProj88C1 A (Paqbr87C2.rowClass87C2 A v ε α)
        (cycleCol88C1 v u B)) := by
    have hconj := Paqbr87B1.isOrthProj_diagonal_conj hMorth
      (d := fun y : repSet88C1 q b (cycleCol88C1 v u B) =>
        star (phase88C1 v ε α y.val))
      (fun y => by
        rw [star_star]
        exact star_phase_mul_phase88C1 y.val)
    have hmat : Matrix.diagonal
          (fun y : repSet88C1 q b (cycleCol88C1 v u B) =>
            star (star (phase88C1 v ε α y.val)))
          * compressRep88C1 A B (cycleCol88C1 v u B)
            (Paqbr87C1.rowClass87C1 p q v ε α A)
          * Matrix.diagonal
            (fun y : repSet88C1 q b (cycleCol88C1 v u B) =>
              star (phase88C1 v ε α y.val))
        = weightProj88C1 A (Paqbr87C2.rowClass87C2 A v ε α)
            (cycleCol88C1 v u B) := by
      ext y y'
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul,
        star_star]
      rw [hentry y y']
      calc phase88C1 v ε α y.val
            * (star (phase88C1 v ε α y.val)
              * weightProj88C1 A (Paqbr87C2.rowClass87C2 A v ε α)
                  (cycleCol88C1 v u B) y y'
              * phase88C1 v ε α y'.val)
            * star (phase88C1 v ε α y'.val)
          = (phase88C1 v ε α y.val
              * star (phase88C1 v ε α y.val))
            * weightProj88C1 A (Paqbr87C2.rowClass87C2 A v ε α)
                (cycleCol88C1 v u B) y y'
            * (phase88C1 v ε α y'.val
              * star (phase88C1 v ε α y'.val)) := by ring
        _ = weightProj88C1 A (Paqbr87C2.rowClass87C2 A v ε α)
              (cycleCol88C1 v u B) y y' := by
            rw [phase_mul_star_phase88C1,
              phase_mul_star_phase88C1, one_mul, mul_one]
    rwa [hmat] at hconj
  refine ⟨hPorth, hMorth, hentry, ?_, ?_⟩
  · intro y
    unfold weightProj88C1
    rw [Paqbr87B1.weightProj_diag (zeta'_ne_zero88C1 (q := q) (b := b))
      (star_zeta'88C1 (q := q) (b := b))]
    have htotal : Paqbr87B1.totalWeight
          (fun t : Fin (q ^ (b - 1)) =>
            Paqbr87C2.rowWeight87C2 A
              (Paqbr87C2.rowClass87C2 A v ε α) t.val)
        = Paqbr87C2.totalWeight87C2 A
            (Paqbr87C2.rowClass87C2 A v ε α) := by
      unfold Paqbr87B1.totalWeight Paqbr87C2.totalWeight87C2
      exact Fin.sum_univ_eq_sum_range _ _
    rw [htotal, Paqbr87C2.totalWeight_eq87C2 hq.pos hb A hAcard
      v ε α hα]
    push_cast
    ring
  · intro y
    exact ⟨(mem_repSet88C1.mp y.property).2, rfl⟩

/-! ## Regression: full group spectral pair -/

theorem fourier2_eq_zero_of_invariant88C1 {m n : ℕ}
    [NeZero m] [NeZero n]
    {T : Finset (ZMod m × ZMod n)} {τ ξ : ZMod m × ZMod n}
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
  have h1 : (1 - Paqbr83C3.char2 τ ξ)
      * Paqbr83C3.fourier2 T ξ = 0 := by
    linear_combination hsum
  exact (mul_eq_zero.mp h1).resolve_left
    (sub_ne_zero.mpr (Ne.symm hχ))

theorem fourier2_univ_eq_zero88C1 {m n : ℕ} [NeZero m] [NeZero n]
    {ξ : ZMod m × ZMod n} (hξ : ξ ≠ 0) :
    Paqbr83C3.fourier2 Finset.univ ξ = 0 := by
  by_cases h1 : ξ.1 ≠ 0
  · apply fourier2_eq_zero_of_invariant88C1 (τ := (1, 0))
    · intro y
      simp
    · unfold Paqbr83C3.char2
      simp only [one_mul, zero_mul, AddChar.map_zero_eq_one, mul_one]
      intro hone
      apply h1
      have hprim : IsPrimitiveRoot
          (ZMod.stdAddChar (1 : ZMod m)) m :=
        Paqbr84C1.isPrimitiveRoot_stdAddChar_one
      rw [Paqbr84C1.stdAddChar_eq_pow_val] at hone
      have hdvd : m ∣ ξ.1.val :=
        (hprim.pow_eq_one_iff_dvd ξ.1.val).mp hone
      have hval : ξ.1.val = 0 :=
        Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt ξ.1)
      have hcast : ξ.1 = ((ξ.1.val : ℕ) : ZMod m) := by simp
      rw [hcast, hval]
      simp
  · have h2 : ξ.2 ≠ 0 := by
      intro h2
      apply hξ
      ext <;> simp [not_not.mp h1, h2]
    apply fourier2_eq_zero_of_invariant88C1 (τ := (0, 1))
    · intro y
      simp
    · unfold Paqbr83C3.char2
      simp only [zero_mul, one_mul, AddChar.map_zero_eq_one, one_mul]
      intro hone
      apply h2
      have hprim : IsPrimitiveRoot
          (ZMod.stdAddChar (1 : ZMod n)) n :=
        Paqbr84C1.isPrimitiveRoot_stdAddChar_one
      rw [Paqbr84C1.stdAddChar_eq_pow_val] at hone
      have hdvd : n ∣ ξ.2.val :=
        (hprim.pow_eq_one_iff_dvd ξ.2.val).mp hone
      have hval : ξ.2.val = 0 :=
        Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt ξ.2)
      have hcast : ξ.2 = ((ξ.2.val : ℕ) : ZMod n) := by simp
      rw [hcast, hval]
      simp

theorem spectralPair2_univ88C1 [NeZero (p ^ a)] [NeZero (q ^ b)] :
    Paqbr83C3.SpectralPair2
      (Finset.univ : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
      Finset.univ := by
  refine ⟨rfl, ?_, ?_⟩
  · intro y _ z _ hyz
    have h : ∑ x ∈ (Finset.univ : Finset (ZMod (p ^ a) × ZMod (q ^ b))),
          star (Paqbr83C3.char2 x y) * Paqbr83C3.char2 x z
        = Paqbr83C3.fourier2 Finset.univ (z - y) := by
      unfold Paqbr83C3.fourier2
      apply Finset.sum_congr rfl
      intro x _
      rw [Paqbr84C1.char2_sub]
    rw [h]
    apply fourier2_univ_eq_zero88C1
    exact sub_ne_zero.mpr (Ne.symm hyz)
  · intro x _ x' _ hxx'
    have h : ∑ y ∈ (Finset.univ : Finset (ZMod (p ^ a) × ZMod (q ^ b))),
          star (Paqbr83C3.char2 x y) * Paqbr83C3.char2 x' y
        = Paqbr83C3.fourier2 Finset.univ (x' - x) := by
      unfold Paqbr83C3.fourier2
      apply Finset.sum_congr rfl
      intro y _
      rw [Paqbr83C3.char2_comm x y, Paqbr83C3.char2_comm x' y,
        Paqbr84C1.char2_sub]
    rw [h]
    apply fourier2_univ_eq_zero88C1
    exact sub_ne_zero.mpr (Ne.symm hxx')

/-- Regression: `p = 2, q = 3, a = 2, b = 1, k = v = 1`,
`A = B = univ` in `ZMod (2^2) × ZMod (3^1)`; truly calls
`lemma43_weighted_projection88C1` (hence grouping, (4.4)
idempotence, phase entry equation, diagonal conjugation), and
the representative set is nonempty (`(0,0)` is a representative),
so the projection is not vacuous. -/
theorem regression88C1 :
    Paqbr87B1.IsOrthProj
        (weightProj88C1 (p := 2) (q := 3) (a := 2) (b := 1)
          Finset.univ (Paqbr87C2.rowClass87C2 Finset.univ 1 0 0)
          (cycleCol88C1 (p := 2) (q := 3) (a := 2) (b := 1) 1 0
            Finset.univ))
    ∧ (0, 0) ∈ repSet88C1 (p := 2) (a := 2) 3 1
        (cycleCol88C1 (p := 2) (q := 3) (a := 2) (b := 1) 1 0
          Finset.univ) := by
  have hmain := lemma43_weighted_projection88C1 (p := 2) (q := 3)
    (a := 2) (b := 1) (k := 1) (v := 1) (ε := 0) (α := 0) (u := 0)
    (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl
    (by norm_num) spectralPair2_univ88C1
    ⟨0, Finset.mem_univ 0⟩
    (fun h hh => by
      interval_cases h
      have hξ : (((2 ^ 0 : ℕ) : ZMod (2 ^ 2)), (1 : ZMod (3 ^ 1)))
          ≠ 0 := by
        intro h0
        have := congrArg Prod.snd h0
        simp at this
      exact fourier2_univ_eq_zero88C1 hξ)
    le_rfl le_rfl (by norm_num) (by norm_num)
  refine ⟨hmain.1, ?_⟩
  rw [mem_repSet88C1]
  constructor
  · simp [cycleCol88C1, Paqbr87C1.completeQ87C1,
      Paqbr87C1.colClass87C1]
  · decide

#print axioms sum_eq_q_mul_sum_rep88C1
#print axioms compress_entry88C1
#print axioms compressRep_isOrthProj88C1
#print axioms compressRep_eq_phase_weightProj88C1
#print axioms lemma43_weighted_projection88C1
#print axioms regression88C1


end Paqbr88C1
