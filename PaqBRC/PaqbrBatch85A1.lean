module

public import Mathlib
public import PaqBRC.PaqbrBatch84C2

@[expose] public section

/-!
# Batch85 A1: P4 §5 steps 1–2 (own CM digit complement)

Paper: `coordination/papers/paqbr/PAQBR-main.md` §5, steps 1–2.
`A ⊆ ZMod (q^b) × ZMod (r^c)`, `q ≠ r` primes (either may be `2`),
satisfies `Paqbr83C3.CMProfile2 A I J`: `I, J` are the conductor
(pure cyclotomic zero) orders of `A`, `|A| = q^#I * r^#J` (T1) and
every frequency whose axis orders are trivial or in `I`/`J` is a
Fourier zero of `A` (T2).  No exactness of the profile is assumed.

## Conventions (the point of this line)

* `I, J` are simultaneously (a) conductor orders of `A` and
  (b) the *selected physical digit depths* of `A`'s own digit
  complement: `ownBox85A1 q r b c I J` frees exactly the physical
  depths `d ∉ I` (resp. `d ∉ J`), depth `1` = lowest digit.
  There is **no reflection** here.  Reflected depths
  (`Paqbr82D1.reflSel`) occur only for a mate `B` of `A`
  (84C2 `commonBox`, paper §5 step 6), never for `A` itself.
* Consequently the difference OR for `A` itself is a *depth* OR:
  distinct `a, a' ∈ A` first differ at a selected depth on some
  axis (`difference_depth_OR85A1`).  In order language the
  difference order exponent lies in `reflSel b I` (resp.
  `reflSel c J`) — the reflection is only the depth↔order
  translation `depth = b - i + 1`, not a change of selected list.
  This is **not** the `hP4_of_OR` hypothesis shape (that OR is
  about differences of a mate `B`, order exponent in `I`/`J`);
  A3 must not feed this OR into `hP4_of_OR` directly.

## What is proved (steps 1–2, unconditional)

1. `ownBox85A1` cardinal and Fourier transform: nonzero at
   frequencies with axis orders trivial-or-selected, zero at a
   frequency with an unselected pure axis order in range.
   Hence `TilesWith A (ownBox85A1 …)` and, for **any** axis units
   `uq, ur`, `TilesWith A (unitScale85A1 uq ur (ownBox85A1 …))`
   (unit-invariance: scaling `D` by units permutes frequencies
   preserving axis orders).  The Fourier→tiling step is the
   explicit inversion count `tilesWith_of_fourier2_mul_eq_zero85A1`.
2. Difference valuation exclusion: if both axis first-difference
   depths of `a, a' ∈ A` are inactive (axis equal or depth
   `∉ I`/`∉ J`) then `a = a'`
   (`eq_of_inactive_diffDepths85A1`), by writing `a' - a = u • e`
   for a single-free-digit word `e ∈ ownBox85A1` and axis units
   `u` (dividing out the common prime valuation), contradicting
   direct tiling with `u • ownBox85A1`.  Hence the depth OR.
3. `A` injects into its selected physical word
   `(I → Fin q) × (J → Fin r)` (digits at depths `I`, `J`);
   cardinal saturation gives exact one point per selected word
   (`selectedWord_bijective85A1`, `existsUnique_mem_selectedWord85A1`),
   and partial-word fibres have the exact cardinal
   `q^(#I-#I') * r^(#J-#J')` for `I' ⊆ I, J' ⊆ J`
   (`card_partialWord_fiber85A1`).

## Exact input shapes for A2 (steps 3–5) and A3

* Step 3 (mixed zero ⇒ additive child table) is A2's; it consumes
  a mixed Fourier zero of `A` at orders `q^i, r^j`, `i ∉ I`,
  `j ∉ J`, directly — nothing from here except the convention
  that `i, j` are conductor orders, unselected.
* Step 4: fix selected lower words on `I ∩ [1,i-1]`,
  `J ∩ [1,j-1]` (`i ∉ I`, `j ∉ J`).  The fibre `E` has
  `|E| = q^U * r^V`, `U = #(I ∩ (i,b])`, `V = #(J ∩ (j,c])`,
  by `card_partialWord_fiber85A1` with `I' = I ∩ [1,i-1]`
  (note `#I - #I' = U` since `i ∉ I`).  Pairwise coordinate
  sharing of the through-`i`/`j` prefixes
  (`prefix85A1 q i a.1 = a.1.val % q^i`) is
  `prefix_share_or85A1`: two points of `E` cannot differ in both
  prefixes.  Digit/prefix/depth translations are
  `digitAt_eq_of_lt_diffDepth85A1`, `digitAt_ne_diffDepth85A1`,
  `diffDepth_le_of_prefix_ne85A1`,
  `prefix_eq_of_digitAt_eq85A1`.
* Step 5: complete selected word uniqueness is
  `existsUnique_mem_selectedWord85A1`; the `r^V`-multiple count
  is `card_partialWord_fiber85A1` with `I' = I`,
  `J' = J ∩ [1,j-1]` (fibre over a complete `q` word and the
  selected lower `r` word), and symmetrically.
* A3: the mate OR needed by `Paqbr84C2.hP4_of_OR` comes from
  A2's no-both-unmarked mixed zero plus spectral difference
  zeros; this file's OR is the own-set depth OR above and must
  not be substituted for it.

Literal tests at the end: `q = 2, b = 3, I = {1,3}`
(noncontiguous), `r = 3, c = 2, J = {2}`, with the digit-box
set `A` genuinely calling the tiling / OR / saturation theorems.
-/

namespace Paqbr85A1

open Finset Paqbr83C3 Paqbr84C2

/-! ## Physical digits, prefixes, first-difference depth -/

/-- Physical digit of `x` at depth `d` (depth `1` = lowest digit,
place `q^(d-1)`), as a natural `< q` for `1 ≤ d`, `0 < q`. -/
def digitAt85A1 {q b : ℕ} (x : ZMod (q ^ b)) (d : ℕ) : ℕ :=
  (x.val % q ^ d) / q ^ (d - 1)

/-- Literal through-`e` prefix of `x`: `x.val % q^e`. -/
def prefix85A1 (q e : ℕ) {b : ℕ} (x : ZMod (q ^ b)) : ℕ :=
  x.val % q ^ e

/-- First-difference depth of a difference `x`: `b + 1` if
`x = 0`, else `b - i + 1` where `addOrderOf x = q^i`.  For
`x = a' - a` this is the least depth at which the physical
digits of `a, a'` differ (see `digitAt_eq_of_lt_diffDepth85A1`
and `digitAt_ne_diffDepth85A1`). -/
noncomputable def diffDepth85A1 (q b : ℕ) (x : ZMod (q ^ b)) : ℕ :=
  if x = 0 then b + 1 else b - Nat.log q (addOrderOf x) + 1

theorem digitAt_lt85A1 {q b d : ℕ} (hq : 0 < q) (hd : 1 ≤ d)
    (x : ZMod (q ^ b)) : digitAt85A1 x d < q := by
  rw [digitAt85A1, Nat.div_lt_iff_lt_mul (pow_pos hq _)]
  calc x.val % q ^ d < q ^ d := Nat.mod_lt _ (pow_pos hq _)
    _ = q * q ^ (d - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

/-- Prefix decomposition at one depth. -/
theorem prefix_eq_add_digitAt85A1 {q b d : ℕ} (hd : 1 ≤ d)
    (x : ZMod (q ^ b)) :
    prefix85A1 q d x
      = prefix85A1 q (d - 1) x + digitAt85A1 x d * q ^ (d - 1) := by
  rw [prefix85A1, prefix85A1, digitAt85A1,
    ← Nat.mod_mod_of_dvd x.val (pow_dvd_pow q (by omega : d - 1 ≤ d)),
    mul_comm ((x.val % q ^ d) / q ^ (d - 1)), add_comm]
  exact (Nat.div_add_mod (x.val % q ^ d) (q ^ (d - 1))).symm

theorem digitAt_eq_of_prefix_eq85A1 {q b d e : ℕ} (hde : d ≤ e)
    {x y : ZMod (q ^ b)}
    (h : prefix85A1 q e x = prefix85A1 q e y) :
    digitAt85A1 x d = digitAt85A1 y d := by
  rw [digitAt85A1, digitAt85A1]
  have hdvd : q ^ d ∣ q ^ e := pow_dvd_pow q hde
  have h1 : x.val % q ^ d = y.val % q ^ d := by
    rw [← Nat.mod_mod_of_dvd x.val hdvd,
      ← Nat.mod_mod_of_dvd y.val hdvd]
    exact congrArg (· % q ^ d) h
  rw [h1]

/-- Digits at depths `1..e` determine the through-`e` prefix. -/
theorem prefix_eq_of_digitAt_eq85A1 {q b e : ℕ}
    {x y : ZMod (q ^ b)}
    (h : ∀ d : ℕ, 1 ≤ d → d ≤ e →
      digitAt85A1 x d = digitAt85A1 y d) :
    prefix85A1 q e x = prefix85A1 q e y := by
  induction e with
  | zero => simp [prefix85A1, Nat.mod_one]
  | succ e ih =>
    have hpre := ih (fun d hd1 hde => h d hd1 (by omega))
    rw [prefix_eq_add_digitAt85A1 (by omega : 1 ≤ e + 1) x,
      prefix_eq_add_digitAt85A1 (by omega : 1 ≤ e + 1) y]
    simp only [Nat.add_sub_cancel]
    rw [hpre, h (e + 1) (by omega) le_rfl]

/-- Every element of `ZMod (q^b)`, `q` prime, has prime-power
order `q^i`, `i ≤ b`. -/
theorem exists_addOrderOf_eq_pow85A1 {q b : ℕ} (hq : q.Prime)
    (x : ZMod (q ^ b)) : ∃ i ≤ b, addOrderOf x = q ^ i := by
  have hdvd : addOrderOf x ∣ q ^ b := by
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    rw [nsmul_eq_mul]
    simp
  obtain ⟨i, hi, h⟩ := (Nat.dvd_prime_pow hq).mp hdvd
  exact ⟨i, hi, h⟩

theorem diffDepth_spec85A1 {q b : ℕ} (hq : q.Prime)
    {x : ZMod (q ^ b)} (hx : x ≠ 0) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ b ∧ addOrderOf x = q ^ i
      ∧ diffDepth85A1 q b x = b - i + 1 := by
  obtain ⟨i, hib, hord⟩ := exists_addOrderOf_eq_pow85A1 hq x
  have hi1 : 1 ≤ i := by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · simp at hord
      exact absurd hord hx
    · exact h
  refine ⟨i, hi1, hib, hord, ?_⟩
  simp [diffDepth85A1, hx, hord, Nat.log_pow hq.one_lt]

theorem diffDepth_eq_succ_iff85A1 {q b : ℕ} (hq : q.Prime)
    {x : ZMod (q ^ b)} :
    diffDepth85A1 q b x = b + 1 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    obtain ⟨i, hi1, hib, -, hdepth⟩ := diffDepth_spec85A1 hq hx
    omega
  · intro h
    simp [diffDepth85A1, h]

theorem diffDepth_le85A1 {q b : ℕ} (hq : q.Prime)
    {x : ZMod (q ^ b)} (hx : x ≠ 0) :
    1 ≤ diffDepth85A1 q b x ∧ diffDepth85A1 q b x ≤ b := by
  obtain ⟨i, hi1, hib, -, hdepth⟩ := diffDepth_spec85A1 hq hx
  omega

/-- Casting to `ZMod (q^e)` reads the representative mod `q^e`. -/
theorem castHom_val85A1 {q b e : ℕ} (hq : q.Prime) (he : e ≤ b)
    (x : ZMod (q ^ b)) :
    ZMod.castHom (pow_dvd_pow q he) (ZMod (q ^ e)) x
      = ((x.val : ℕ) : ZMod (q ^ e)) := by
  haveI : NeZero (q ^ b) := ⟨pow_ne_zero b hq.ne_zero⟩
  haveI : NeZero (q ^ e) := ⟨pow_ne_zero e hq.ne_zero⟩
  have h2 : x = ((x.val : ℕ) : ZMod (q ^ b)) := by
    rw [ZMod.natCast_val, ZMod.cast_id]
  conv_lhs => rw [h2]
  exact map_natCast _ _

/-- Prefix equality iff the difference representative is
divisible by the corresponding prime power. -/
theorem prefix_eq_iff_dvd85A1 {q b e : ℕ} (hq : q.Prime) (he : e ≤ b)
    (x y : ZMod (q ^ b)) :
    prefix85A1 q e x = prefix85A1 q e y
      ↔ q ^ e ∣ (y - x).val := by
  haveI : NeZero (q ^ b) := ⟨pow_ne_zero b hq.ne_zero⟩
  haveI : NeZero (q ^ e) := ⟨pow_ne_zero e hq.ne_zero⟩
  have hcast : ((y - x).val : ZMod (q ^ e)) = 0
      ↔ q ^ e ∣ (y - x).val := by
    rw [show (0 : ZMod (q ^ e)) = ((0 : ℕ) : ZMod (q ^ e)) by simp,
      ZMod.natCast_eq_natCast_iff']
    simp [Nat.dvd_iff_mod_eq_zero]
  have hhom : ZMod.castHom (pow_dvd_pow q he) (ZMod (q ^ e)) (y - x)
      = ((y - x).val : ZMod (q ^ e)) := castHom_val85A1 hq he _
  rw [map_sub, castHom_val85A1 hq he y, castHom_val85A1 hq he x] at hhom
  constructor
  · intro h
    apply hcast.mp
    rw [← hhom]
    have hxy : ((y.val : ℕ) : ZMod (q ^ e))
        = ((x.val : ℕ) : ZMod (q ^ e)) := by
      rw [ZMod.natCast_eq_natCast_iff']
      exact h.symm
    rw [hxy, sub_self]
  · intro h
    have hxy : ((y.val : ℕ) : ZMod (q ^ e))
        = ((x.val : ℕ) : ZMod (q ^ e)) := by
      have h0 := hcast.mpr h
      rw [← hhom] at h0
      exact sub_eq_zero.mp h0
    rw [ZMod.natCast_eq_natCast_iff'] at hxy
    exact hxy.symm

/-- Below the first-difference depth, digits agree. -/
theorem digitAt_eq_of_lt_diffDepth85A1 {q b d : ℕ} (hq : q.Prime)
    {a a' : ZMod (q ^ b)} (hd : d < diffDepth85A1 q b (a' - a)) :
    digitAt85A1 a d = digitAt85A1 a' d := by
  by_cases hdiff : a' - a = 0
  · have : a' = a := sub_eq_zero.mp hdiff
    rw [this]
  · obtain ⟨i, hi1, hib, hord, hdepth⟩ :=
      diffDepth_spec85A1 hq hdiff
    have hdvd := (dvd_val_of_addOrderOf hq.two_le hi1 hib hord).1
    have hpre : prefix85A1 q (b - i) a = prefix85A1 q (b - i) a' :=
      (prefix_eq_iff_dvd85A1 hq (by omega) a a').mpr hdvd
    apply digitAt_eq_of_prefix_eq85A1 _ hpre
    omega

/-- At the first-difference depth, digits differ. -/
theorem digitAt_ne_diffDepth85A1 {q b : ℕ} (hq : q.Prime)
    {a a' : ZMod (q ^ b)} (hdiff : a' - a ≠ 0) :
    digitAt85A1 a (diffDepth85A1 q b (a' - a))
      ≠ digitAt85A1 a' (diffDepth85A1 q b (a' - a)) := by
  obtain ⟨i, hi1, hib, hord, hdepth⟩ := diffDepth_spec85A1 hq hdiff
  obtain ⟨hdvd, hndvd⟩ := dvd_val_of_addOrderOf hq.two_le hi1 hib hord
  intro hdig
  have hpre : prefix85A1 q (b - i) a = prefix85A1 q (b - i) a' :=
    (prefix_eq_iff_dvd85A1 hq (by omega) a a').mpr hdvd
  have hpre' : prefix85A1 q (b - i + 1) a
      = prefix85A1 q (b - i + 1) a' := by
    apply prefix_eq_of_digitAt_eq85A1
    intro d hd1 hde
    rcases lt_or_eq_of_le hde with h | h
    · exact digitAt_eq_of_prefix_eq85A1 (by omega) hpre
    · rw [h, ← hdepth]
      exact hdig
  exact hndvd ((prefix_eq_iff_dvd85A1 hq (by omega) a a').mp hpre')

/-- Differing through-`e` prefixes force first-difference
depth `≤ e`. -/
theorem diffDepth_le_of_prefix_ne85A1 {q b e : ℕ} (hq : q.Prime)
    {a a' : ZMod (q ^ b)}
    (h : prefix85A1 q e a ≠ prefix85A1 q e a') :
    diffDepth85A1 q b (a' - a) ≤ e ∧ a' - a ≠ 0 := by
  have hdiff : a' - a ≠ 0 := by
    intro h0
    apply h
    have : a' = a := sub_eq_zero.mp h0
    rw [this]
  refine ⟨?_, hdiff⟩
  by_contra hgt
  have hgt : e < diffDepth85A1 q b (a' - a) := Nat.lt_of_not_ge hgt
  apply h
  apply prefix_eq_of_digitAt_eq85A1
  intro d _ hde
  exact digitAt_eq_of_lt_diffDepth85A1 hq (by omega)

/-! ## Axis-box Fourier factorisation and vanishing -/

/-- Factorisation of the axis-box Fourier sum over free depths
(the sum inside 84C2 `axisBox_fourier_ne_zero`, exported). -/
theorem axisBox_fourier_factor85A1 {q b : ℕ} [NeZero (q ^ b)]
    (hq : q.Prime) {F : Finset ℕ} (hF : F ⊆ Finset.Icc 1 b)
    (ξ : ZMod (q ^ b)) :
    ∑ x ∈ axisBox q b F, ZMod.stdAddChar (x * ξ)
      = ∏ d : F, ∑ t ∈ Finset.range q,
          (ZMod.stdAddChar
            (((q ^ (d.1 - 1) : ℕ) : ZMod (q ^ b)) * ξ)) ^ t := by
  classical
  have hterm : ∀ f : F → Fin q,
      ZMod.stdAddChar
          ((∑ d : F, (f d : ℕ) • ((q ^ (d.1 - 1) : ℕ) : ZMod (q ^ b)))
            * ξ)
        = ∏ d : F, (ZMod.stdAddChar
            (((q ^ (d.1 - 1) : ℕ) : ZMod (q ^ b)) * ξ)) ^ (f d : ℕ) := by
    intro f
    rw [Finset.sum_mul]
    simp only [smul_mul_assoc]
    rw [stdAddChar_sum]
    apply Finset.prod_congr rfl
    intro d _
    exact AddChar.map_nsmul_eq_pow _ _ _
  calc ∑ x ∈ axisBox q b F, ZMod.stdAddChar (x * ξ)
      = ∑ f : F → Fin q, ∏ d : F, (ZMod.stdAddChar
          (((q ^ (d.1 - 1) : ℕ) : ZMod (q ^ b)) * ξ)) ^ (f d : ℕ) := by
        rw [axisBox, Finset.sum_image]
        · exact Finset.sum_congr rfl (fun f _ => hterm f)
        · intro f _ g _ hfg
          dsimp only at hfg
          rw [axisBox_map_eq, axisBox_map_eq] at hfg
          have hbound : ∀ u : F → Fin q,
              ∑ d : F, (u d : ℕ) * q ^ (d.1 - 1) < q ^ b := by
            intro u
            rw [sum_subtype_digit (g := fun x => (if hx : x ∈ F
              then (u ⟨x, hx⟩ : ℕ) else 0) * q ^ (x - 1))
              (fun d => by simp [d.2])]
            apply digitSum_lt hq.one_le hF
            intro x hx
            simp [hx]
          have hval := congrArg ZMod.val hfg
          rw [ZMod.val_natCast_of_lt (hbound f),
            ZMod.val_natCast_of_lt (hbound g)] at hval
          exact digitSum_inj hq.one_le hF hval
    _ = ∏ d : F, ∑ t : Fin q, (ZMod.stdAddChar
          (((q ^ (d.1 - 1) : ℕ) : ZMod (q ^ b)) * ξ)) ^ (t : ℕ) :=
        (Fintype.prod_sum (fun d : F => fun t : Fin q =>
          (ZMod.stdAddChar
            (((q ^ (d.1 - 1) : ℕ) : ZMod (q ^ b)) * ξ))
            ^ (t : ℕ))).symm
    _ = ∏ d : F, ∑ t ∈ Finset.range q, (ZMod.stdAddChar
          (((q ^ (d.1 - 1) : ℕ) : ZMod (q ^ b)) * ξ)) ^ t := by
        apply Finset.prod_congr rfl
        intro d _
        exact Fin.sum_univ_eq_sum_range _ q

/-- **Axis-box Fourier vanishing**: at a frequency of order
`q^i` with `i` a free depth, the box transform is zero.  With
84C2 `axisBox_fourier_ne_zero` this says the pure zero orders
of `axisBox q b F` are exactly `F`. -/
theorem axisBox_fourier_eq_zero85A1 {q b i : ℕ} [NeZero (q ^ b)]
    (hq : q.Prime) {F : Finset ℕ} (hF : F ⊆ Finset.Icc 1 b)
    (hiF : i ∈ F) {ξ : ZMod (q ^ b)}
    (hξ : addOrderOf ξ = q ^ i) :
    ∑ x ∈ axisBox q b F, ZMod.stdAddChar (x * ξ) = 0 := by
  classical
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp (hF hiF)).1
  rw [axisBox_fourier_factor85A1 hq hF ξ]
  apply Finset.prod_eq_zero (Finset.mem_univ ⟨i, hiF⟩)
  set ω : ℂ := ZMod.stdAddChar
    (((q ^ (i - 1) : ℕ) : ZMod (q ^ b)) * ξ) with hω
  have hωq : ω ^ q = 1 := by
    have hpow : ω ^ q
        = ZMod.stdAddChar (((q ^ i : ℕ) : ZMod (q ^ b)) * ξ) := by
      rw [hω, ← AddChar.map_nsmul_eq_pow]
      congr 1
      rw [nsmul_eq_mul]
      have hcast : ((q : ℕ) : ZMod (q ^ b))
            * ((q ^ (i - 1) : ℕ) : ZMod (q ^ b))
          = ((q ^ i : ℕ) : ZMod (q ^ b)) := by
        rw [← Nat.cast_mul, ← pow_succ', Nat.sub_add_cancel hi1]
      calc ((q : ℕ) : ZMod (q ^ b))
            * (((q ^ (i - 1) : ℕ) : ZMod (q ^ b)) * ξ)
          = (((q : ℕ) : ZMod (q ^ b))
            * ((q ^ (i - 1) : ℕ) : ZMod (q ^ b))) * ξ := by ring
        _ = ((q ^ i : ℕ) : ZMod (q ^ b)) * ξ := by rw [hcast]
    rw [hpow]
    have h0 : ((q ^ i : ℕ) : ZMod (q ^ b)) * ξ = 0 := by
      have hnsmul : q ^ i • ξ = 0 :=
        addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hξ])
      rwa [nsmul_eq_mul] at hnsmul
    rw [h0]
    simp
  have hω1 : ω ≠ 1 := by
    intro h1
    have h0 : ((q ^ (i - 1) : ℕ) : ZMod (q ^ b)) * ξ = 0 := by
      have h00 : ZMod.stdAddChar (0 : ZMod (q ^ b)) = 1 := by simp
      exact ZMod.injective_stdAddChar (h1.trans h00.symm)
    have hdvd : addOrderOf ξ ∣ q ^ (i - 1) := by
      apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      rwa [nsmul_eq_mul]
    rw [hξ] at hdvd
    have := (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp hdvd
    omega
  have hgeom := geom_sum_mul ω q
  rw [hωq] at hgeom
  simp only [sub_self] at hgeom
  rcases mul_eq_zero.mp hgeom with h | h
  · exact h
  · exact absurd (sub_eq_zero.mp h) hω1

/-! ## The own digit complement and unit scaling -/

/-- **Own CM digit complement** of a CM set with conductor
orders `I, J` (paper §5 step 1): free physical digit depths
exactly `d ∉ I` resp. `d ∉ J`, other digits zero.  No
reflection — contrast 84C2 `commonBox` (mate complement). -/
def ownBox85A1 (q r b c : ℕ) (I J : Finset ℕ) :
    Finset (ZMod (q ^ b) × ZMod (r ^ c)) :=
  axisBox q b (Finset.Icc 1 b \ I) ×ˢ axisBox r c (Finset.Icc 1 c \ J)

/-- Axis-unit scaling of a finset: `u • D` for units on the two
axes (paper §5 step 1: `A ⊕ uD` for any group unit `u`). -/
def unitScale85A1 {q r b c : ℕ}
    (uq : (ZMod (q ^ b))ˣ) (ur : (ZMod (r ^ c))ˣ)
    (D : Finset (ZMod (q ^ b) × ZMod (r ^ c))) :
    Finset (ZMod (q ^ b) × ZMod (r ^ c)) :=
  D.image (fun d => ((uq : ZMod (q ^ b)) * d.1,
    (ur : ZMod (r ^ c)) * d.2))

theorem card_ownBox85A1 {q r b c : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ r)
    {I J : Finset ℕ} (hI : I ⊆ Finset.Icc 1 b)
    (hJ : J ⊆ Finset.Icc 1 c) :
    (ownBox85A1 q r b c I J).card
      = q ^ (b - I.card) * r ^ (c - J.card) := by
  rw [ownBox85A1, Finset.card_product,
    card_axisBox hq Finset.sdiff_subset,
    card_axisBox hr Finset.sdiff_subset,
    Finset.card_sdiff_of_subset hI,
    Finset.card_sdiff_of_subset hJ, Nat.card_Icc, Nat.card_Icc]
  simp

theorem unit_mul_injective85A1 {n : ℕ} (u : (ZMod n)ˣ) :
    Function.Injective (fun x : ZMod n => (u : ZMod n) * x) := by
  intro x y h
  have h2 := congrArg (fun z => ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * z) h
  simpa [← mul_assoc] using h2

theorem card_unitScale85A1 {q r b c : ℕ}
    (uq : (ZMod (q ^ b))ˣ) (ur : (ZMod (r ^ c))ˣ)
    (D : Finset (ZMod (q ^ b) × ZMod (r ^ c))) :
    (unitScale85A1 uq ur D).card = D.card := by
  classical
  rw [unitScale85A1, Finset.card_image_of_injective]
  intro d d' h
  have h1 : (uq : ZMod (q ^ b)) * d.1 = (uq : ZMod (q ^ b)) * d'.1 :=
    congrArg Prod.fst h
  have h2 : (ur : ZMod (r ^ c)) * d.2 = (ur : ZMod (r ^ c)) * d'.2 :=
    congrArg Prod.snd h
  exact Prod.ext (unit_mul_injective85A1 uq h1)
    (unit_mul_injective85A1 ur h2)

theorem mem_unitScale85A1 {q r b c : ℕ}
    {uq : (ZMod (q ^ b))ˣ} {ur : (ZMod (r ^ c))ˣ}
    {D : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    {z : ZMod (q ^ b) × ZMod (r ^ c)} :
    z ∈ unitScale85A1 uq ur D
      ↔ ∃ d ∈ D, ((uq : ZMod (q ^ b)) * d.1,
          (ur : ZMod (r ^ c)) * d.2) = z := by
  simp [unitScale85A1]

/-- Unit multiplication preserves additive order. -/
theorem addOrderOf_unit_mul85A1 {n : ℕ} (u : (ZMod n)ˣ)
    (x : ZMod n) :
    addOrderOf ((u : ZMod n) * x) = addOrderOf x := by
  apply Nat.dvd_antisymm
  · apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    rw [nsmul_eq_mul, ← mul_assoc, mul_comm ((addOrderOf x : ℕ) : ZMod n),
      mul_assoc, ← nsmul_eq_mul, addOrderOf_nsmul_eq_zero, mul_zero]
  · have hx : x = ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * ((u : ZMod n) * x) := by
      rw [← mul_assoc]
      simp
    conv_lhs => rw [hx]
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    rw [nsmul_eq_mul, ← mul_assoc,
      mul_comm ((addOrderOf ((u : ZMod n) * x) : ℕ) : ZMod n),
      mul_assoc, ← nsmul_eq_mul, addOrderOf_nsmul_eq_zero, mul_zero]

theorem fourier2_ownBox85A1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)] {I J : Finset ℕ}
    (ξ : ZMod (q ^ b) × ZMod (r ^ c)) :
    fourier2 (ownBox85A1 q r b c I J) ξ
      = (∑ x ∈ axisBox q b (Finset.Icc 1 b \ I),
          ZMod.stdAddChar (x * ξ.1))
        * ∑ y ∈ axisBox r c (Finset.Icc 1 c \ J),
          ZMod.stdAddChar (y * ξ.2) := by
  rw [fourier2, ownBox85A1, Finset.sum_product, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rfl

/-- Own-box Fourier transform is nonzero at frequencies whose
axis orders are trivial or selected conductor orders. -/
theorem fourier2_ownBox_ne_zero85A1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime)
    {I J : Finset ℕ} (_hI : I ⊆ Finset.Icc 1 b)
    (_hJ : J ⊆ Finset.Icc 1 c)
    {ξ : ZMod (q ^ b) × ZMod (r ^ c)}
    (hξq : addOrderOf ξ.1 = 1
      ∨ ∃ i ∈ I, addOrderOf ξ.1 = q ^ i)
    (hξr : addOrderOf ξ.2 = 1
      ∨ ∃ j ∈ J, addOrderOf ξ.2 = r ^ j) :
    fourier2 (ownBox85A1 q r b c I J) ξ ≠ 0 := by
  rw [fourier2_ownBox85A1]
  apply mul_ne_zero
  · apply axisBox_fourier_ne_zero hq Finset.sdiff_subset
    rcases hξq with h | ⟨i, hi, h⟩
    · exact Or.inl h
    · refine Or.inr ⟨i, ?_, h⟩
      simp only [Finset.mem_sdiff, not_and]
      intro _
      exact not_not_intro hi
  · apply axisBox_fourier_ne_zero hr Finset.sdiff_subset
    rcases hξr with h | ⟨j, hj, h⟩
    · exact Or.inl h
    · refine Or.inr ⟨j, ?_, h⟩
      simp only [Finset.mem_sdiff, not_and]
      intro _
      exact not_not_intro hj

/-- Own-box Fourier transform vanishes at a frequency whose
`q`-axis order is an unselected conductor order in range. -/
theorem fourier2_ownBox_eq_zero_of_unselected_q85A1
    {q r b c i : ℕ} [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) {I J : Finset ℕ}
    (hi1 : 1 ≤ i) (hib : i ≤ b) (hiI : i ∉ I)
    {ξ : ZMod (q ^ b) × ZMod (r ^ c)}
    (hξ : addOrderOf ξ.1 = q ^ i) :
    fourier2 (ownBox85A1 q r b c I J) ξ = 0 := by
  rw [fourier2_ownBox85A1,
    axisBox_fourier_eq_zero85A1 hq Finset.sdiff_subset
      (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hi1, hib⟩, hiI⟩) hξ,
    zero_mul]

/-- Own-box Fourier transform vanishes at a frequency whose
`r`-axis order is an unselected conductor order in range. -/
theorem fourier2_ownBox_eq_zero_of_unselected_r85A1
    {q r b c j : ℕ} [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hr : r.Prime) {I J : Finset ℕ}
    (hj1 : 1 ≤ j) (hjc : j ≤ c) (hjJ : j ∉ J)
    {ξ : ZMod (q ^ b) × ZMod (r ^ c)}
    (hξ : addOrderOf ξ.2 = r ^ j) :
    fourier2 (ownBox85A1 q r b c I J) ξ = 0 := by
  rw [fourier2_ownBox85A1,
    axisBox_fourier_eq_zero85A1 hr Finset.sdiff_subset
      (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hjc⟩, hjJ⟩) hξ,
    mul_zero]

theorem fourier2_unitScale85A1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (uq : (ZMod (q ^ b))ˣ) (ur : (ZMod (r ^ c))ˣ)
    (D : Finset (ZMod (q ^ b) × ZMod (r ^ c)))
    (ξ : ZMod (q ^ b) × ZMod (r ^ c)) :
    fourier2 (unitScale85A1 uq ur D) ξ
      = fourier2 D ((uq : ZMod (q ^ b)) * ξ.1,
          (ur : ZMod (r ^ c)) * ξ.2) := by
  classical
  rw [fourier2, fourier2, unitScale85A1, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro d _
    simp only [char2]
    congr 1 <;> congr 1 <;> ring
  · intro d _ d' _ h
    have h1 : (uq : ZMod (q ^ b)) * d.1 = (uq : ZMod (q ^ b)) * d'.1 :=
      congrArg Prod.fst h
    have h2 : (ur : ZMod (r ^ c)) * d.2 = (ur : ZMod (r ^ c)) * d'.2 :=
      congrArg Prod.snd h
    exact Prod.ext (unit_mul_injective85A1 uq h1)
      (unit_mul_injective85A1 ur h2)


/-! ## Fourier inversion: product vanishing ⇒ tiling -/

theorem star_stdAddChar85A1 {n : ℕ} [NeZero n] (a : ZMod n) :
    star (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  have h1 : ZMod.stdAddChar (-a) * ZMod.stdAddChar a = 1 := by
    rw [← AddChar.map_add_eq_mul]
    simp
  have h2 : star (ZMod.stdAddChar a) * ZMod.stdAddChar a = 1 := by
    rw [Complex.star_def, Complex.conj_mul']
    simp [ZMod.stdAddChar_apply]
  exact mul_right_cancel₀ (by
    intro hc
    rw [hc, mul_zero] at h2
    exact one_ne_zero h2.symm) (h2.trans h1.symm)

/-- Two-axis character orthogonality over the frequency group. -/
theorem sum_star_char2_mul_char2_85A1 {m n : ℕ} [NeZero m] [NeZero n]
    (z w : ZMod m × ZMod n) :
    ∑ ξ : ZMod m × ZMod n, star (char2 z ξ) * char2 w ξ
      = if w = z then ((m * n : ℕ) : ℂ) else 0 := by
  classical
  have hterm : ∀ ξ : ZMod m × ZMod n,
      star (char2 z ξ) * char2 w ξ
        = ZMod.stdAddChar ((w.1 - z.1) * ξ.1)
          * ZMod.stdAddChar ((w.2 - z.2) * ξ.2) := by
    intro ξ
    simp only [char2, star_mul, star_stdAddChar85A1]
    have hrearr : (ZMod.stdAddChar (-(z.2 * ξ.2))
          * ZMod.stdAddChar (-(z.1 * ξ.1)))
        * (ZMod.stdAddChar (w.1 * ξ.1)
          * ZMod.stdAddChar (w.2 * ξ.2))
        = (ZMod.stdAddChar (-(z.1 * ξ.1))
            * ZMod.stdAddChar (w.1 * ξ.1))
          * (ZMod.stdAddChar (-(z.2 * ξ.2))
            * ZMod.stdAddChar (w.2 * ξ.2)) := by ring
    rw [hrearr, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1 <;> congr 1 <;> ring
  rw [Finset.sum_congr rfl (fun ξ _ => hterm ξ), Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum]
  have haxis : ∀ {k : ℕ} [NeZero k] (t : ZMod k),
      ∑ ξ : ZMod k, ZMod.stdAddChar (t * ξ)
        = if t = 0 then (k : ℂ) else 0 := by
    intro k _ t
    by_cases ht : t = 0
    · rw [if_pos ht]
      simp [ht]
    · rw [if_neg ht]
      have h := sum_stdAddChar_mul_eq_zero ht
      rw [← h]
      apply Finset.sum_congr rfl
      intro ξ _
      rw [mul_comm]
  rw [haxis, haxis]
  by_cases hwz : w = z
  · rw [if_pos hwz, if_pos (by rw [hwz]; simp), if_pos (by rw [hwz]; simp)]
    push_cast
    ring
  · rw [if_neg hwz]
    by_cases h1 : w.1 - z.1 = 0
    · have h2 : w.2 - z.2 ≠ 0 := by
        intro h2
        apply hwz
        exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

/-- **Fourier tiling criterion** (two-axis): cardinal product
equal to the group order and Fourier product vanishing at every
nonzero frequency imply literal unique-representation tiling.
Proof by the inversion count of representations. -/
theorem tilesWith_of_fourier2_mul_eq_zero85A1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    {A D : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (hcard : A.card * D.card = q ^ b * r ^ c)
    (hprod : ∀ ξ : ZMod (q ^ b) × ZMod (r ^ c), ξ ≠ 0 →
      fourier2 A ξ * fourier2 D ξ = 0) :
    Paqbr82D2.TilesWith A D := by
  classical
  intro z
  set N : ℂ := ((q ^ b * r ^ c : ℕ) : ℂ) with hN
  have hN0 : N ≠ 0 := by
    rw [hN]
    have h1 : q ^ b ≠ 0 := NeZero.ne _
    have h2 : r ^ c ≠ 0 := NeZero.ne _
    exact_mod_cast Nat.mul_ne_zero h1 h2
  -- the inversion sum, evaluated at `ξ = 0` only
  have hS1 : ∑ ξ : ZMod (q ^ b) × ZMod (r ^ c),
        star (char2 z ξ) * (fourier2 A ξ * fourier2 D ξ) = N := by
    rw [Finset.sum_eq_single 0]
    · rw [char2_zero_right, fourier2_zero, fourier2_zero]
      simp only [star_one, one_mul]
      rw [hN, ← hcard]
      push_cast
      ring
    · intro ξ _ hξ
      rw [hprod ξ hξ, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ 0) h
  -- the same sum expanded over representations of `z`
  have hS2 : ∑ ξ : ZMod (q ^ b) × ZMod (r ^ c),
        star (char2 z ξ) * (fourier2 A ξ * fourier2 D ξ)
      = N * (((A ×ˢ D).filter (fun p => p.1 + p.2 = z)).card : ℂ) := by
    have hexpand : ∀ ξ : ZMod (q ^ b) × ZMod (r ^ c),
        star (char2 z ξ) * (fourier2 A ξ * fourier2 D ξ)
          = ∑ a ∈ A, ∑ d ∈ D,
              star (char2 z ξ) * char2 (a + d) ξ := by
      intro ξ
      rw [fourier2, fourier2, Finset.sum_mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      rw [char2_add_left]
    rw [Finset.sum_congr rfl (fun ξ _ => hexpand ξ), Finset.sum_comm]
    have hswap : ∀ a ∈ A,
        (∑ ξ : ZMod (q ^ b) × ZMod (r ^ c), ∑ d ∈ D,
            star (char2 z ξ) * char2 (a + d) ξ)
          = ∑ d ∈ D, ∑ ξ : ZMod (q ^ b) × ZMod (r ^ c),
              star (char2 z ξ) * char2 (a + d) ξ :=
      fun a _ => Finset.sum_comm
    rw [Finset.sum_congr rfl hswap]
    have hinner : ∀ a ∈ A, ∀ d ∈ D,
        (∑ ξ : ZMod (q ^ b) × ZMod (r ^ c),
            star (char2 z ξ) * char2 (a + d) ξ)
          = if a + d = z then N else 0 := by
      intro a _ d _
      rw [sum_star_char2_mul_char2_85A1]
    rw [Finset.sum_congr rfl (fun a ha =>
      Finset.sum_congr rfl (fun d hd => hinner a ha d hd))]
    have hprodsum : (∑ a ∈ A, ∑ d ∈ D, if a + d = z then N else 0)
        = ∑ p ∈ A ×ˢ D, if p.1 + p.2 = z then N else 0 :=
      (Finset.sum_product (s := A) (t := D)
        (f := fun p => if p.1 + p.2 = z then N else 0)).symm
    rw [hprodsum, ← Finset.sum_filter]
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hfibercard : ((A ×ˢ D).filter (fun p => p.1 + p.2 = z)).card = 1 := by
    have h : N * (((A ×ˢ D).filter (fun p => p.1 + p.2 = z)).card : ℂ)
        = N * 1 := by
      rw [mul_one, ← hS2, hS1]
    have hcast := mul_left_cancel₀ hN0 h
    exact_mod_cast hcast
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hfibercard
  have hpz : p ∈ (A ×ˢ D).filter (fun p => p.1 + p.2 = z) := by
    rw [hp]
    exact Finset.mem_singleton_self p
  obtain ⟨hpAD, hpsum⟩ := Finset.mem_filter.mp hpz
  obtain ⟨hpA, hpD⟩ := Finset.mem_product.mp hpAD
  refine ⟨(⟨p.1, hpA⟩, ⟨p.2, hpD⟩), hpsum, ?_⟩
  rintro ⟨⟨a, ha⟩, ⟨d, hd⟩⟩ hsum
  have hmem : (a, d) ∈ (A ×ˢ D).filter (fun p => p.1 + p.2 = z) :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hd⟩, hsum⟩
  rw [hp] at hmem
  have had : (a, d) = p := Finset.mem_singleton.mp hmem
  exact Prod.ext (Subtype.ext (congrArg Prod.fst had))
    (Subtype.ext (congrArg Prod.snd had))

/-! ## Step 1: CM set tiles with its own digit complement,
unit-invariantly -/

/-- Fourier product of a CM set with its own digit complement
(at a frequency `η` with the same axis orders as `ξ`) vanishes
at every nonzero `ξ`: either T2 kills `A`, or an unselected
axis order kills the digit complement. -/
theorem fourier2_mul_ownBox_eq_zero85A1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime)
    {A : Finset (ZMod (q ^ b) × ZMod (r ^ c))} {I J : Finset ℕ}
    (hCM : CMProfile2 A I J)
    {ξ η : ZMod (q ^ b) × ZMod (r ^ c)} (hξ : ξ ≠ 0)
    (hη1 : addOrderOf η.1 = addOrderOf ξ.1)
    (hη2 : addOrderOf η.2 = addOrderOf ξ.2) :
    fourier2 A ξ * fourier2 (ownBox85A1 q r b c I J) η = 0 := by
  obtain ⟨i, hib, hiord⟩ := exists_addOrderOf_eq_pow85A1 hq ξ.1
  obtain ⟨j, hjc, hjord⟩ := exists_addOrderOf_eq_pow85A1 hr ξ.2
  by_cases hi : i = 0 ∨ i ∈ I
  · by_cases hj : j = 0 ∨ j ∈ J
    · have hA : fourier2 A ξ = 0 := by
        apply hCM.2.2.2 ξ hξ
        · rcases hi with rfl | hiI
          · exact Or.inl (by rw [hiord]; simp)
          · exact Or.inr ⟨i, hiI, hiord⟩
        · rcases hj with rfl | hjJ
          · exact Or.inl (by rw [hjord]; simp)
          · exact Or.inr ⟨j, hjJ, hjord⟩
      rw [hA, zero_mul]
    · push Not at hj
      have hD : fourier2 (ownBox85A1 q r b c I J) η = 0 :=
        fourier2_ownBox_eq_zero_of_unselected_r85A1 hr
          (Nat.pos_of_ne_zero hj.1) hjc hj.2 (by rw [hη2, hjord])
      rw [hD, mul_zero]
  · push Not at hi
    have hD : fourier2 (ownBox85A1 q r b c I J) η = 0 :=
      fourier2_ownBox_eq_zero_of_unselected_q85A1 hq
        (Nat.pos_of_ne_zero hi.1) hib hi.2 (by rw [hη1, hiord])
    rw [hD, mul_zero]

theorem card_mul_ownBox85A1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime)
    {A : Finset (ZMod (q ^ b) × ZMod (r ^ c))} {I J : Finset ℕ}
    (hCM : CMProfile2 A I J) :
    A.card * (ownBox85A1 q r b c I J).card = q ^ b * r ^ c := by
  obtain ⟨hI, hJ, hAcard, -⟩ := hCM
  have hIb : I.card ≤ b := by
    have h := Finset.card_le_card hI
    simpa using h
  have hJc : J.card ≤ c := by
    have h := Finset.card_le_card hJ
    simpa using h
  rw [hAcard, card_ownBox85A1 hq.one_le hr.one_le hI hJ]
  calc q ^ I.card * r ^ J.card * (q ^ (b - I.card) * r ^ (c - J.card))
      = (q ^ I.card * q ^ (b - I.card))
        * (r ^ J.card * r ^ (c - J.card)) := by ring
    _ = q ^ b * r ^ c := by
        rw [← pow_add, ← pow_add, Nat.add_sub_cancel' hIb,
          Nat.add_sub_cancel' hJc]

/-- **Step 1, plain**: a CM set tiles with its own digit
complement `ownBox85A1` (free depths exactly the unselected
conductor orders, no reflection). -/
theorem tilesWith_ownBox85A1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime)
    {A : Finset (ZMod (q ^ b) × ZMod (r ^ c))} {I J : Finset ℕ}
    (hCM : CMProfile2 A I J) :
    Paqbr82D2.TilesWith A (ownBox85A1 q r b c I J) := by
  apply tilesWith_of_fourier2_mul_eq_zero85A1
    (card_mul_ownBox85A1 hq hr hCM)
  intro ξ hξ
  exact fourier2_mul_ownBox_eq_zero85A1 hq hr hCM hξ rfl rfl

/-- **Step 1, unit-invariance**: the same holds for `A ⊕ uD`
for **any** axis units `uq, ur` (paper §5 step 1: the zero
sets of the integer mask `D` are constant across character
order by Galois; here scaling permutes frequencies preserving
axis orders). -/
theorem tilesWith_unitScale_ownBox85A1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime)
    {A : Finset (ZMod (q ^ b) × ZMod (r ^ c))} {I J : Finset ℕ}
    (hCM : CMProfile2 A I J)
    (uq : (ZMod (q ^ b))ˣ) (ur : (ZMod (r ^ c))ˣ) :
    Paqbr82D2.TilesWith A
      (unitScale85A1 uq ur (ownBox85A1 q r b c I J)) := by
  apply tilesWith_of_fourier2_mul_eq_zero85A1
  · rw [card_unitScale85A1]
    exact card_mul_ownBox85A1 hq hr hCM
  · intro ξ hξ
    rw [fourier2_unitScale85A1]
    apply fourier2_mul_ownBox_eq_zero85A1 hq hr hCM hξ
    · exact addOrderOf_unit_mul85A1 uq ξ.1
    · exact addOrderOf_unit_mul85A1 ur ξ.2

/-- **Step 1, literal group-unit form**: `A ⊕ uD` tiles for
any unit `u` of the product ring `ZMod (q^b) × ZMod (r^c)`. -/
theorem tilesWith_unit_mul_ownBox85A1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime)
    {A : Finset (ZMod (q ^ b) × ZMod (r ^ c))} {I J : Finset ℕ}
    (hCM : CMProfile2 A I J)
    (u : (ZMod (q ^ b) × ZMod (r ^ c))ˣ) :
    Paqbr82D2.TilesWith A
      ((ownBox85A1 q r b c I J).image
        (fun d => (u : ZMod (q ^ b) × ZMod (r ^ c)) * d)) := by
  classical
  have himage : (ownBox85A1 q r b c I J).image
        (fun d => (u : ZMod (q ^ b) × ZMod (r ^ c)) * d)
      = unitScale85A1
          ⟨(u : ZMod (q ^ b) × ZMod (r ^ c)).1,
            ((u⁻¹ : (ZMod (q ^ b) × ZMod (r ^ c))ˣ) :
              ZMod (q ^ b) × ZMod (r ^ c)).1,
            congrArg Prod.fst u.val_inv,
            congrArg Prod.fst u.inv_val⟩
          ⟨(u : ZMod (q ^ b) × ZMod (r ^ c)).2,
            ((u⁻¹ : (ZMod (q ^ b) × ZMod (r ^ c))ˣ) :
              ZMod (q ^ b) × ZMod (r ^ c)).2,
            congrArg Prod.snd u.val_inv,
            congrArg Prod.snd u.inv_val⟩
          (ownBox85A1 q r b c I J) := by
    rw [unitScale85A1]
    apply Finset.image_congr
    intro d _
    exact Prod.ext rfl rfl
  rw [himage]
  exact tilesWith_unitScale_ownBox85A1 hq hr hCM _ _


/-! ## Step 2: difference valuation exclusion and the depth OR -/

/-- A nonzero axis difference is a unit times the single free
digit at its first-difference depth: divide out the common
prime valuation (paper §5 step 2, "lifting the resulting
quotient unit"). -/
theorem exists_unit_mul_pow_diffDepth85A1 {q b : ℕ} (hq : q.Prime)
    {x : ZMod (q ^ b)} (hx : x ≠ 0) :
    ∃ u : (ZMod (q ^ b))ˣ,
      (u : ZMod (q ^ b))
        * ((q ^ (diffDepth85A1 q b x - 1) : ℕ) : ZMod (q ^ b)) = x := by
  haveI : NeZero (q ^ b) := ⟨pow_ne_zero b hq.ne_zero⟩
  obtain ⟨i, hi1, hib, hord, hdepth⟩ := diffDepth_spec85A1 hq hx
  obtain ⟨hdvd, hndvd⟩ := dvd_val_of_addOrderOf hq.two_le hi1 hib hord
  obtain ⟨m, hm⟩ := hdvd
  have hqm : ¬ q ∣ m := by
    intro hqm
    apply hndvd
    obtain ⟨k, hk⟩ := hqm
    use k
    rw [hm, hk]
    have : b - i + 1 = (b - i) + 1 := by omega
    rw [this, pow_succ]
    ring
  have hcop : Nat.Coprime m (q ^ b) :=
    Nat.Coprime.pow_right b ((hq.coprime_iff_not_dvd).mpr hqm).symm
  refine ⟨ZMod.unitOfCoprime m hcop, ?_⟩
  have hdepth1 : diffDepth85A1 q b x - 1 = b - i := by omega
  rw [hdepth1, ZMod.coe_unitOfCoprime, ← Nat.cast_mul,
    show m * q ^ (b - i) = x.val by rw [hm]; ring,
    ZMod.natCast_val, ZMod.cast_id]

theorem zero_mem_axisBox85A1 {q b : ℕ} (hq : 0 < q) {F : Finset ℕ} :
    (0 : ZMod (q ^ b)) ∈ axisBox q b F := by
  classical
  rw [axisBox]
  refine Finset.mem_image.mpr
    ⟨fun _ => ⟨0, hq⟩, Finset.mem_univ _, ?_⟩
  simp

/-- The single free digit `1` at a free depth lies in the axis
box. -/
theorem pow_mem_axisBox85A1 {q b d : ℕ} (hq : 2 ≤ q)
    {F : Finset ℕ} (hdF : d ∈ F) :
    ((q ^ (d - 1) : ℕ) : ZMod (q ^ b)) ∈ axisBox q b F := by
  classical
  rw [axisBox]
  refine Finset.mem_image.mpr
    ⟨fun e : F => if e.1 = d then ⟨1, by omega⟩ else ⟨0, by omega⟩,
      Finset.mem_univ _, ?_⟩
  rw [Finset.sum_eq_single ⟨d, hdF⟩]
  · simp
  · intro e _ he
    have hed : e.1 ≠ d := by
      intro h
      apply he
      exact Subtype.ext h
    simp [hed]
  · intro h
    exact absurd (Finset.mem_univ (⟨d, hdF⟩ : F)) h

theorem zero_mem_ownBox85A1 {q r b c : ℕ} (hq : 0 < q) (hr : 0 < r)
    {I J : Finset ℕ} :
    (0 : ZMod (q ^ b) × ZMod (r ^ c)) ∈ ownBox85A1 q r b c I J := by
  rw [ownBox85A1]
  have h : (0 : ZMod (q ^ b)) ∈ axisBox q b (Finset.Icc 1 b \ I)
      ∧ (0 : ZMod (r ^ c)) ∈ axisBox r c (Finset.Icc 1 c \ J) :=
    ⟨zero_mem_axisBox85A1 hq, zero_mem_axisBox85A1 hr⟩
  exact Finset.mem_product.mpr h

/-- **Difference valuation exclusion** (paper §5 step 2): two
points of a CM set whose axis first-difference depths are both
inactive (axis equal, or depth unselected) are equal.  The
difference is `u • e` for a single-free-digit word
`e ∈ ownBox85A1` and axis units `u`, contradicting direct
tiling with `u • ownBox85A1`. -/
theorem eq_of_inactive_diffDepths85A1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime)
    {A : Finset (ZMod (q ^ b) × ZMod (r ^ c))} {I J : Finset ℕ}
    (hCM : CMProfile2 A I J)
    {a a' : ZMod (q ^ b) × ZMod (r ^ c)} (ha : a ∈ A) (ha' : a' ∈ A)
    (hqdepth : a'.1 = a.1 ∨ diffDepth85A1 q b (a'.1 - a.1) ∉ I)
    (hrdepth : a'.2 = a.2 ∨ diffDepth85A1 r c (a'.2 - a.2) ∉ J) :
    a = a' := by
  classical
  by_contra hne
  -- axis data: unit and single-digit word realising the difference
  have haxis : ∀ {p e : ℕ} (hp : p.Prime) (S : Finset ℕ)
      (hS : S ⊆ Finset.Icc 1 e) {x x' : ZMod (p ^ e)},
      (x' = x ∨ diffDepth85A1 p e (x' - x) ∉ S) →
      ∃ (u : (ZMod (p ^ e))ˣ) (w : ZMod (p ^ e)),
        w ∈ axisBox p e (Finset.Icc 1 e \ S)
          ∧ (u : ZMod (p ^ e)) * w = x' - x := by
    intro p e hp S hS x x' hdepth
    by_cases hdiff : x' - x = 0
    · exact ⟨1, 0, zero_mem_axisBox85A1 hp.pos, by simp [hdiff]⟩
    · have hdnotin : diffDepth85A1 p e (x' - x) ∉ S := by
        rcases hdepth with h | h
        · exact absurd (sub_eq_zero.mpr h) hdiff
        · exact h
      obtain ⟨u, hu⟩ := exists_unit_mul_pow_diffDepth85A1 hp hdiff
      obtain ⟨hd1, hde⟩ := diffDepth_le85A1 hp hdiff
      exact ⟨u, ((p ^ (diffDepth85A1 p e (x' - x) - 1) : ℕ) :
          ZMod (p ^ e)),
        pow_mem_axisBox85A1 hp.two_le
          (Finset.mem_sdiff.mpr
            ⟨Finset.mem_Icc.mpr ⟨hd1, hde⟩, hdnotin⟩), hu⟩
  obtain ⟨uq, wq, hwq, huq⟩ := haxis hq I hCM.1 hqdepth
  obtain ⟨ur, wr, hwr, hur⟩ := haxis hr J hCM.2.1 hrdepth
  have hw : (wq, wr) ∈ ownBox85A1 q r b c I J :=
    Finset.mem_product.mpr ⟨hwq, hwr⟩
  set d : ZMod (q ^ b) × ZMod (r ^ c) :=
    ((uq : ZMod (q ^ b)) * wq, (ur : ZMod (r ^ c)) * wr) with hd
  have hdmem : d ∈ unitScale85A1 uq ur (ownBox85A1 q r b c I J) :=
    mem_unitScale85A1.mpr ⟨(wq, wr), hw, rfl⟩
  have h0mem : (0 : ZMod (q ^ b) × ZMod (r ^ c))
      ∈ unitScale85A1 uq ur (ownBox85A1 q r b c I J) :=
    mem_unitScale85A1.mpr ⟨0, zero_mem_ownBox85A1 hq.pos hr.pos, by simp⟩
  have hTile := tilesWith_unitScale_ownBox85A1 hq hr hCM uq ur
  obtain ⟨p, -, huniq⟩ := hTile a'
  have h1 := huniq (⟨a', ha'⟩, ⟨0, h0mem⟩) (by simp)
  have h2 := huniq (⟨a, ha⟩, ⟨d, hdmem⟩) (by
    show a + d = a'
    rw [hd]
    refine Prod.ext ?_ ?_
    · show a.1 + (uq : ZMod (q ^ b)) * wq = a'.1
      rw [huq]
      abel
    · show a.2 + (ur : ZMod (r ^ c)) * wr = a'.2
      rw [hur]
      abel)
  have haa' : a' = a :=
    congrArg (fun p => p.1.val) (h1.trans h2.symm)
  exact hne haa'.symm

/-- **First-difference depth OR** (paper §5 step 2): distinct
points of a CM set first differ at a *selected physical depth*
on at least one axis.  `I, J` are the conductor orders of `A`
and simultaneously its selected physical depths; no reflection
occurs for `A` itself. -/
theorem difference_depth_OR85A1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime)
    {A : Finset (ZMod (q ^ b) × ZMod (r ^ c))} {I J : Finset ℕ}
    (hCM : CMProfile2 A I J)
    {a a' : ZMod (q ^ b) × ZMod (r ^ c)} (ha : a ∈ A) (ha' : a' ∈ A)
    (hne : a ≠ a') :
    (∃ d ∈ I, diffDepth85A1 q b (a'.1 - a.1) = d)
      ∨ ∃ d ∈ J, diffDepth85A1 r c (a'.2 - a.2) = d := by
  by_cases hOR : (∃ d ∈ I, diffDepth85A1 q b (a'.1 - a.1) = d)
      ∨ ∃ d ∈ J, diffDepth85A1 r c (a'.2 - a.2) = d
  · exact hOR
  · exfalso
    apply hne
    apply eq_of_inactive_diffDepths85A1 hq hr hCM ha ha'
    · right
      intro hdI
      exact hOR (Or.inl ⟨_, hdI, rfl⟩)
    · right
      intro hdJ
      exact hOR (Or.inr ⟨_, hdJ, rfl⟩)

/-- Depth OR translated to difference orders: the order
exponent lies in the *reflected* list `reflSel`.  This is only
the depth↔order translation `depth = b - i + 1`; contrast the
mate OR of `Paqbr84C2.hP4_of_OR`, where the exponent lies in
`I` itself. -/
theorem difference_order_refl_OR85A1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime)
    {A : Finset (ZMod (q ^ b) × ZMod (r ^ c))} {I J : Finset ℕ}
    (hCM : CMProfile2 A I J)
    {a a' : ZMod (q ^ b) × ZMod (r ^ c)} (ha : a ∈ A) (ha' : a' ∈ A)
    (hne : a ≠ a') :
    (∃ i ∈ Paqbr82D1.reflSel b I,
        addOrderOf (a'.1 - a.1) = q ^ i)
      ∨ ∃ j ∈ Paqbr82D1.reflSel c J,
        addOrderOf (a'.2 - a.2) = r ^ j := by
  rcases difference_depth_OR85A1 hq hr hCM ha ha' hne with
    ⟨d, hdI, hd⟩ | ⟨d, hdJ, hd⟩
  · left
    have hdIcc := Finset.mem_Icc.mp (hCM.1 hdI)
    have hdiff : a'.1 - a.1 ≠ 0 := by
      intro h0
      rw [h0] at hd
      have hsent : diffDepth85A1 q b (0 : ZMod (q ^ b)) = b + 1 :=
        (diffDepth_eq_succ_iff85A1 hq).mpr rfl
      omega
    obtain ⟨i, hi1, hib, hord, hdepth⟩ :=
      diffDepth_spec85A1 hq hdiff
    refine ⟨i, ?_, hord⟩
    rw [Paqbr82D1.reflSel]
    exact Finset.mem_image.mpr ⟨d, hdI, by omega⟩
  · right
    have hdIcc := Finset.mem_Icc.mp (hCM.2.1 hdJ)
    have hdiff : a'.2 - a.2 ≠ 0 := by
      intro h0
      rw [h0] at hd
      have hsent : diffDepth85A1 r c (0 : ZMod (r ^ c)) = c + 1 :=
        (diffDepth_eq_succ_iff85A1 hr).mpr rfl
      omega
    obtain ⟨j, hj1, hjc, hord, hdepth⟩ :=
      diffDepth_spec85A1 hr hdiff
    refine ⟨j, ?_, hord⟩
    rw [Paqbr82D1.reflSel]
    exact Finset.mem_image.mpr ⟨d, hdJ, by omega⟩

/-- **Step-4 coordinate sharing, A1 form**: two points of `A`
with equal selected digits below unselected depths `i, j`
cannot differ in both the through-`i` `q`-prefix and the
through-`j` `r`-prefix. -/
theorem prefix_share_or85A1 {q r b c i j : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime)
    {A : Finset (ZMod (q ^ b) × ZMod (r ^ c))} {I J : Finset ℕ}
    (hCM : CMProfile2 A I J)
    {a a' : ZMod (q ^ b) × ZMod (r ^ c)} (ha : a ∈ A) (ha' : a' ∈ A)
    (hiI : i ∉ I) (hjJ : j ∉ J)
    (hqlow : ∀ d ∈ I, d < i →
      digitAt85A1 a.1 d = digitAt85A1 a'.1 d)
    (hrlow : ∀ d ∈ J, d < j →
      digitAt85A1 a.2 d = digitAt85A1 a'.2 d) :
    prefix85A1 q i a.1 = prefix85A1 q i a'.1
      ∨ prefix85A1 r j a.2 = prefix85A1 r j a'.2 := by
  by_cases hshare : prefix85A1 q i a.1 = prefix85A1 q i a'.1
      ∨ prefix85A1 r j a.2 = prefix85A1 r j a'.2
  · exact hshare
  · exfalso
    push Not at hshare
    obtain ⟨hqle, hqdiff⟩ :=
      diffDepth_le_of_prefix_ne85A1 hq hshare.1
    obtain ⟨hrle, hrdiff⟩ :=
      diffDepth_le_of_prefix_ne85A1 hr hshare.2
    have hne : a ≠ a' := by
      intro h
      apply hqdiff
      rw [h]
      simp
    rcases difference_depth_OR85A1 hq hr hCM ha ha' hne with
      ⟨d, hdI, hd⟩ | ⟨d, hdJ, hd⟩
    · have hdlt : d < i := by
        have hdi : d ≠ i := fun h => hiI (h ▸ hdI)
        omega
      exact digitAt_ne_diffDepth85A1 hq hqdiff
        (by rw [hd]; exact hqlow d hdI hdlt)
    · have hdlt : d < j := by
        have hdi : d ≠ j := fun h => hjJ (h ▸ hdJ)
        omega
      exact digitAt_ne_diffDepth85A1 hr hrdiff
        (by rw [hd]; exact hrlow d hdJ hdlt)


/-! ## Selected physical words: injection and saturation -/

theorem digitAt_lt_all85A1 {q b d : ℕ} (hq : 0 < q)
    (x : ZMod (q ^ b)) : digitAt85A1 x d < q := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [digitAt85A1, Nat.mod_one, hq]
  · exact digitAt_lt85A1 hq hd x

/-- Selected physical word of a point: its digits at the
selected depths `I` (q-axis) and `J` (r-axis).  For `I, J` the
conductor orders of a CM set this is the word of paper §5
step 2; with `I' ⊆ I, J' ⊆ J` it is a partial (lower) word. -/
def selectedWord85A1 {q r b c : ℕ} (hq : 0 < q) (hr : 0 < r)
    (I J : Finset ℕ) (x : ZMod (q ^ b) × ZMod (r ^ c)) :
    (I → Fin q) × (J → Fin r) :=
  (fun d => ⟨digitAt85A1 x.1 d.1, digitAt_lt_all85A1 hq x.1⟩,
   fun d => ⟨digitAt85A1 x.2 d.1, digitAt_lt_all85A1 hr x.2⟩)

/-- Restriction of an axis word to a subset of depths. -/
def restrictWord85A1 {q : ℕ} {I I' : Finset ℕ} (hI' : I' ⊆ I)
    (f : I → Fin q) : I' → Fin q :=
  fun d => f ⟨d.1, hI' d.2⟩

theorem selectedWord_restrict85A1 {q r b c : ℕ}
    (hq : 0 < q) (hr : 0 < r) {I J I' J' : Finset ℕ}
    (hI' : I' ⊆ I) (hJ' : J' ⊆ J)
    (x : ZMod (q ^ b) × ZMod (r ^ c)) :
    (restrictWord85A1 hI' (selectedWord85A1 hq hr I J x).1,
     restrictWord85A1 hJ' (selectedWord85A1 hq hr I J x).2)
      = selectedWord85A1 hq hr I' J' x := rfl

/-- **Selected-word injection** (paper §5 step 2, conclusion):
points of a CM set with equal selected physical words are
equal. -/
theorem eq_of_selectedWord_eq85A1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime)
    {A : Finset (ZMod (q ^ b) × ZMod (r ^ c))} {I J : Finset ℕ}
    (hCM : CMProfile2 A I J)
    {a a' : ZMod (q ^ b) × ZMod (r ^ c)} (ha : a ∈ A) (ha' : a' ∈ A)
    (hword : selectedWord85A1 hq.pos hr.pos I J a
      = selectedWord85A1 hq.pos hr.pos I J a') :
    a = a' := by
  by_contra hne
  rcases difference_depth_OR85A1 hq hr hCM ha ha' hne with
    ⟨d, hdI, hd⟩ | ⟨d, hdJ, hd⟩
  · have hdIcc := Finset.mem_Icc.mp (hCM.1 hdI)
    have hdiff : a'.1 - a.1 ≠ 0 := by
      intro h0
      rw [h0] at hd
      have hsent : diffDepth85A1 q b (0 : ZMod (q ^ b)) = b + 1 :=
        (diffDepth_eq_succ_iff85A1 hq).mpr rfl
      omega
    have hdig : digitAt85A1 a.1 d = digitAt85A1 a'.1 d := by
      have hcomp := congrFun (congrArg Prod.fst hword) ⟨d, hdI⟩
      exact congrArg Fin.val hcomp
    exact digitAt_ne_diffDepth85A1 hq hdiff (by rw [hd]; exact hdig)
  · have hdIcc := Finset.mem_Icc.mp (hCM.2.1 hdJ)
    have hdiff : a'.2 - a.2 ≠ 0 := by
      intro h0
      rw [h0] at hd
      have hsent : diffDepth85A1 r c (0 : ZMod (r ^ c)) = c + 1 :=
        (diffDepth_eq_succ_iff85A1 hr).mpr rfl
      omega
    have hdig : digitAt85A1 a.2 d = digitAt85A1 a'.2 d := by
      have hcomp := congrFun (congrArg Prod.snd hword) ⟨d, hdJ⟩
      exact congrArg Fin.val hcomp
    exact digitAt_ne_diffDepth85A1 hr hdiff (by rw [hd]; exact hdig)

/-- **Cardinal saturation**: the selected-word map on a CM set
is a bijection onto all selected words
(`|A| = q^#I * r^#J` by T1). -/
theorem selectedWord_bijective85A1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime)
    {A : Finset (ZMod (q ^ b) × ZMod (r ^ c))} {I J : Finset ℕ}
    (hCM : CMProfile2 A I J) :
    Function.Bijective
      (fun a : A => selectedWord85A1 hq.pos hr.pos I J a.val) := by
  classical
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro a a' h
    exact Subtype.ext
      (eq_of_selectedWord_eq85A1 hq hr hCM a.2 a'.2 h)
  · rw [Fintype.card_coe, hCM.2.2.1, Fintype.card_prod,
      Fintype.card_pi, Fintype.card_pi]
    simp [Finset.prod_const]

/-- **Exact one point per selected word** (subtype form). -/
theorem existsUnique_selectedWord85A1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime)
    {A : Finset (ZMod (q ^ b) × ZMod (r ^ c))} {I J : Finset ℕ}
    (hCM : CMProfile2 A I J)
    (w : (I → Fin q) × (J → Fin r)) :
    ∃! a : A, selectedWord85A1 hq.pos hr.pos I J a.val = w := by
  have hbij := selectedWord_bijective85A1 hq hr hCM
  obtain ⟨a, ha⟩ := hbij.2 w
  exact ⟨a, ha, fun a' ha' => hbij.1 (ha'.trans ha.symm)⟩

/-- **Exact one point per selected word** (membership form,
for direct consumption in step 5 counting). -/
theorem existsUnique_mem_selectedWord85A1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime)
    {A : Finset (ZMod (q ^ b) × ZMod (r ^ c))} {I J : Finset ℕ}
    (hCM : CMProfile2 A I J)
    (w : (I → Fin q) × (J → Fin r)) :
    ∃! a : ZMod (q ^ b) × ZMod (r ^ c), a ∈ A
      ∧ selectedWord85A1 hq.pos hr.pos I J a = w := by
  obtain ⟨⟨a, ha⟩, hword, huniq⟩ :=
    existsUnique_selectedWord85A1 hq hr hCM w
  refine ⟨a, ⟨ha, hword⟩, ?_⟩
  rintro a' ⟨ha', hword'⟩
  have h := huniq ⟨a', ha'⟩ hword'
  exact congrArg Subtype.val h

/-- Cardinal of one axis-word restriction fibre: prescribing
digits on `I' ⊆ I` leaves `q^(#I-#I')` extensions. -/
theorem card_restrictWord_fiber85A1 {q : ℕ} {I I' : Finset ℕ}
    (hI' : I' ⊆ I) (α : I' → Fin q) :
    Fintype.card {f : I → Fin q // restrictWord85A1 hI' f = α}
      = q ^ (I.card - I'.card) := by
  classical
  have hequiv : {f : I → Fin q // restrictWord85A1 hI' f = α}
      ≃ ({d : I // d.1 ∉ I'} → Fin q) :=
    { toFun := fun f d => f.1 d.1
      invFun := fun e => ⟨fun d => if hd : d.1 ∈ I' then α ⟨d.1, hd⟩
          else e ⟨d, hd⟩, by
        funext d
        dsimp only [restrictWord85A1]
        show (if hd : (⟨d.1, hI' d.2⟩ : I).1 ∈ I'
            then α ⟨(⟨d.1, hI' d.2⟩ : I).1, hd⟩
            else e ⟨⟨d.1, hI' d.2⟩, hd⟩) = α d
        rw [dif_pos d.2]⟩
      left_inv := fun f => by
        apply Subtype.ext
        funext d
        dsimp only
        by_cases hd : d.1 ∈ I'
        · rw [dif_pos hd]
          have h := congrFun f.2 ⟨d.1, hd⟩
          exact h.symm
        · rw [dif_neg hd]
      right_inv := fun e => by
        funext d
        dsimp only
        rw [dif_neg d.2] }
  rw [Fintype.card_congr hequiv, Fintype.card_pi]
  simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  congr 1
  have hcompl : Fintype.card {d : I // d.1 ∉ I'}
      = Fintype.card I - Fintype.card {d : I // d.1 ∈ I'} :=
    Fintype.card_subtype_compl _
  have hin : Fintype.card {d : I // d.1 ∈ I'} = I'.card := by
    have hequiv2 : {d : I // d.1 ∈ I'} ≃ I' :=
      { toFun := fun d => ⟨d.1.1, d.2⟩
        invFun := fun d => ⟨⟨d.1, hI' d.2⟩, d.2⟩
        left_inv := fun d => by
          apply Subtype.ext
          apply Subtype.ext
          rfl
        right_inv := fun d => by
          apply Subtype.ext
          rfl }
    rw [Fintype.card_congr hequiv2, Fintype.card_coe]
  rw [hcompl, hin, Fintype.card_coe]

/-- **Partial-word fibre cardinal** (step 4/5 counting input):
prescribing selected digits on `I' ⊆ I`, `J' ⊆ J` leaves
exactly `q^(#I-#I') * r^(#J-#J')` points of `A`.  With
`I' = I ∩ [1,i-1]`, `J' = J ∩ [1,j-1]`, `i ∉ I`, `j ∉ J` this
is `|E| = q^U * r^V` of paper §5 step 4; with `I' = I` it is
the `r^V`-multiple count of step 5. -/
theorem card_partialWord_fiber85A1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime)
    {A : Finset (ZMod (q ^ b) × ZMod (r ^ c))} {I J I' J' : Finset ℕ}
    (hCM : CMProfile2 A I J) (hI' : I' ⊆ I) (hJ' : J' ⊆ J)
    (α : I' → Fin q) (β : J' → Fin r) :
    (A.filter (fun a => selectedWord85A1 hq.pos hr.pos I' J' a
        = (α, β))).card
      = q ^ (I.card - I'.card) * r ^ (J.card - J'.card) := by
  classical
  -- filter cardinal as a subtype cardinal over `A`
  have hfilter : (A.filter (fun a =>
        selectedWord85A1 hq.pos hr.pos I' J' a = (α, β))).card
      = Fintype.card {a : A //
          selectedWord85A1 hq.pos hr.pos I' J' a.val = (α, β)} := by
    rw [← Fintype.card_coe]
    apply Fintype.card_congr
    exact { toFun := fun a => ⟨⟨a.1, (Finset.mem_filter.mp a.2).1⟩,
              (Finset.mem_filter.mp a.2).2⟩
            invFun := fun a => ⟨a.1.1,
              Finset.mem_filter.mpr ⟨a.1.2, a.2⟩⟩
            left_inv := fun a => Subtype.ext rfl
            right_inv := fun a => Subtype.ext (Subtype.ext rfl) }
  -- transport along the selected-word bijection
  have htransport : Fintype.card {a : A //
        selectedWord85A1 hq.pos hr.pos I' J' a.val = (α, β)}
      = Fintype.card {w : (I → Fin q) × (J → Fin r) //
          restrictWord85A1 hI' w.1 = α
            ∧ restrictWord85A1 hJ' w.2 = β} := by
    apply Fintype.card_congr
    exact Equiv.subtypeEquiv
      (Equiv.ofBijective _
        (selectedWord_bijective85A1 hq hr hCM))
      (fun a => by
        have hrestr := selectedWord_restrict85A1 hq.pos hr.pos
          hI' hJ' a.val
        constructor
        · intro h
          rw [← hrestr] at h
          exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
        · rintro ⟨h1, h2⟩
          rw [← hrestr]
          exact Prod.ext h1 h2)
  -- product of the two axis fibres
  have hproduct : Fintype.card {w : (I → Fin q) × (J → Fin r) //
        restrictWord85A1 hI' w.1 = α
          ∧ restrictWord85A1 hJ' w.2 = β}
      = Fintype.card {f : I → Fin q // restrictWord85A1 hI' f = α}
        * Fintype.card {g : J → Fin r // restrictWord85A1 hJ' g = β} := by
    rw [← Fintype.card_prod]
    apply Fintype.card_congr
    exact { toFun := fun w => (⟨w.1.1, w.2.1⟩, ⟨w.1.2, w.2.2⟩)
            invFun := fun p => ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
            left_inv := fun w => Subtype.ext rfl
            right_inv := fun p => Prod.ext (Subtype.ext rfl)
              (Subtype.ext rfl) }
  rw [hfilter, htransport, hproduct,
    card_restrictWord_fiber85A1 hI' α,
    card_restrictWord_fiber85A1 hJ' β]


/-! ## Literal two-primary tests: `q = 2`, noncontiguous marks

`A = axisBox 2 3 {1,3} ×ˢ axisBox 3 2 {2}` in
`ZMod (2^3) × ZMod (3^2)`, conductor orders `I = {1,3}`
(noncontiguous), `J = {2}`.  The digit-box Fourier vanishing
(`axisBox_fourier_eq_zero85A1`) gives the CM profile directly;
the main theorems are then genuinely called on it. -/

theorem fourier2_axisBox_product85A1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)] {F G : Finset ℕ}
    (ξ : ZMod (q ^ b) × ZMod (r ^ c)) :
    fourier2 (axisBox q b F ×ˢ axisBox r c G) ξ
      = (∑ x ∈ axisBox q b F, ZMod.stdAddChar (x * ξ.1))
        * ∑ y ∈ axisBox r c G, ZMod.stdAddChar (y * ξ.2) := by
  rw [fourier2, Finset.sum_product, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rfl

theorem example_cmProfile85A1 :
    CMProfile2 (axisBox 2 3 {1, 3} ×ˢ axisBox 3 2 {2}) {1, 3} {2} := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · rw [Finset.card_product,
      card_axisBox (by norm_num) (by decide),
      card_axisBox (by norm_num) (by decide)]
  · intro ξ hξ hξq hξr
    rw [fourier2_axisBox_product85A1]
    by_cases h1 : ξ.1 = 0
    · have h2 : ξ.2 ≠ 0 := by
        intro h2
        exact hξ (Prod.ext h1 h2)
      have hsum : ∑ y ∈ axisBox 3 2 {2},
          ZMod.stdAddChar (y * ξ.2) = 0 := by
        rcases hξr with h | ⟨j, hj, hord⟩
        · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h) h2
        · exact axisBox_fourier_eq_zero85A1 (by norm_num)
            (by decide) hj hord
      rw [hsum, mul_zero]
    · have hsum : ∑ x ∈ axisBox 2 3 {1, 3},
          ZMod.stdAddChar (x * ξ.1) = 0 := by
        rcases hξq with h | ⟨i, hi, hord⟩
        · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h) h1
        · exact axisBox_fourier_eq_zero85A1 (by norm_num)
            (by decide) hi hord
      rw [hsum, zero_mul]

/-- Literal unit-invariance: `A ⊕ uD` tiles for the nontrivial
units `3` on `ZMod (2^3)` and `2` on `ZMod (3^2)`, where `D`
is the own digit complement (free depths `{2}` and `{1}`). -/
theorem example_tilesWith_unitScale85A1 :
    Paqbr82D2.TilesWith (axisBox 2 3 {1, 3} ×ˢ axisBox 3 2 {2})
      (unitScale85A1 (ZMod.unitOfCoprime 3 (by decide))
        (ZMod.unitOfCoprime 2 (by decide))
        (ownBox85A1 2 3 3 2 {1, 3} {2})) :=
  tilesWith_unitScale_ownBox85A1 (by norm_num) (by norm_num)
    example_cmProfile85A1 _ _

theorem example_card_ownBox85A1 :
    (ownBox85A1 2 3 3 2 {1, 3} {2}).card = 6 := by
  rw [card_ownBox85A1 (by norm_num) (by norm_num) (by decide)
    (by decide)]
  decide

/-- Literal depth OR on the example: `(0,0)` and `(1,0)` first
differ at a selected depth of `{1,3}` (in fact depth `1`). -/
theorem example_difference_depth_OR85A1 :
    (∃ d ∈ ({1, 3} : Finset ℕ),
        diffDepth85A1 2 3
          (((1 : ℕ) : ZMod (2 ^ 3)) - 0) = d)
      ∨ ∃ d ∈ ({2} : Finset ℕ),
        diffDepth85A1 3 2 ((0 : ZMod (3 ^ 2)) - 0) = d := by
  have h0 : (0 : ZMod (2 ^ 3) × ZMod (3 ^ 2))
      ∈ axisBox 2 3 {1, 3} ×ˢ axisBox 3 2 {2} :=
    Finset.mem_product.mpr
      ⟨zero_mem_axisBox85A1 (by norm_num),
       zero_mem_axisBox85A1 (by norm_num)⟩
  have h1 : (((1 : ℕ) : ZMod (2 ^ 3)), (0 : ZMod (3 ^ 2)))
      ∈ axisBox 2 3 {1, 3} ×ˢ axisBox 3 2 {2} :=
    Finset.mem_product.mpr
      ⟨by
        have h := pow_mem_axisBox85A1 (q := 2) (b := 3) (d := 1)
          (by norm_num) (F := {1, 3}) (by decide)
        simpa using h,
       zero_mem_axisBox85A1 (by norm_num)⟩
  have hOR := difference_depth_OR85A1 (by norm_num) (by norm_num)
    example_cmProfile85A1 h0 h1 (by
      intro h
      have h01 : (0 : ZMod (2 ^ 3)) ≠ ((1 : ℕ) : ZMod (2 ^ 3)) := by
        decide
      exact h01 (congrArg Prod.fst h))
  simpa using hOR

/-- Literal saturation: exactly one point of the example has
any prescribed selected word, e.g. all digits `1`. -/
theorem example_existsUnique_selectedWord85A1 :
    ∃! a : ZMod (2 ^ 3) × ZMod (3 ^ 2),
      a ∈ axisBox 2 3 {1, 3} ×ˢ axisBox 3 2 {2}
        ∧ selectedWord85A1 (by norm_num) (by norm_num) {1, 3} {2} a
          = (fun _ => 1, fun _ => 1) :=
  existsUnique_mem_selectedWord85A1 (by norm_num) (by norm_num)
    example_cmProfile85A1 _

/-- Literal partial-word fibre: prescribing the depth-`1`
digit leaves `2^(2-1) * 3^(1-0) = 6` points. -/
theorem example_card_partialWord_fiber85A1 :
    ((axisBox 2 3 {1, 3} ×ˢ axisBox 3 2 {2}).filter
      (fun a => selectedWord85A1 (by norm_num) (by norm_num)
          {1} ∅ a = (fun _ => 1, fun _ => 0))).card = 6 := by
  have h := card_partialWord_fiber85A1 (by norm_num) (by norm_num)
    example_cmProfile85A1 (I' := {1}) (J' := ∅)
    (by decide) (by decide) (fun _ => 1) (fun _ => 0)
  simpa using h

theorem example_digitAt85A1 :
    digitAt85A1 (5 : ZMod (2 ^ 3)) 1 = 1
      ∧ digitAt85A1 (5 : ZMod (2 ^ 3)) 2 = 0
      ∧ digitAt85A1 (5 : ZMod (2 ^ 3)) 3 = 1 := by
  decide

#check @ownBox85A1
#check @unitScale85A1
#check @selectedWord85A1
#check @diffDepth85A1
#check @card_ownBox85A1
#check @fourier2_ownBox_ne_zero85A1
#check @fourier2_ownBox_eq_zero_of_unselected_q85A1
#check @fourier2_ownBox_eq_zero_of_unselected_r85A1
#check @tilesWith_of_fourier2_mul_eq_zero85A1
#check @tilesWith_ownBox85A1
#check @tilesWith_unitScale_ownBox85A1
#check @tilesWith_unit_mul_ownBox85A1
#check @eq_of_inactive_diffDepths85A1
#check @difference_depth_OR85A1
#check @difference_order_refl_OR85A1
#check @prefix_share_or85A1
#check @eq_of_selectedWord_eq85A1
#check @selectedWord_bijective85A1
#check @existsUnique_mem_selectedWord85A1
#check @card_partialWord_fiber85A1
#check @example_cmProfile85A1
#check @example_tilesWith_unitScale85A1
#check @example_difference_depth_OR85A1
#check @example_existsUnique_selectedWord85A1
#check @example_card_partialWord_fiber85A1

#print axioms card_ownBox85A1
#print axioms fourier2_ownBox_ne_zero85A1
#print axioms tilesWith_of_fourier2_mul_eq_zero85A1
#print axioms tilesWith_ownBox85A1
#print axioms tilesWith_unitScale_ownBox85A1
#print axioms tilesWith_unit_mul_ownBox85A1
#print axioms eq_of_inactive_diffDepths85A1
#print axioms difference_depth_OR85A1
#print axioms difference_order_refl_OR85A1
#print axioms prefix_share_or85A1
#print axioms eq_of_selectedWord_eq85A1
#print axioms selectedWord_bijective85A1
#print axioms existsUnique_mem_selectedWord85A1
#print axioms card_partialWord_fiber85A1
#print axioms example_cmProfile85A1
#print axioms example_tilesWith_unitScale85A1
#print axioms example_difference_depth_OR85A1
#print axioms example_existsUnique_selectedWord85A1
#print axioms example_card_partialWord_fiber85A1
#print axioms example_digitAt85A1

end Paqbr85A1
