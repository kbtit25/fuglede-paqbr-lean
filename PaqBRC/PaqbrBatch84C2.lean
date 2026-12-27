module

public import Mathlib
public import PaqBRC.PaqbrBatch82D1
public import PaqBRC.PaqbrBatch83C3

@[expose] public section

/-!
# Batch84 C2: P4 fixed-mate common complement (paper §5, step 6 consumer)

## Route measurement (read-only audit, 2026-12-27)

Route (i), wiring `mate_reflected_cm71`: the Batch81 Palomar tree
(`~[development path omitted]`,
pinned `93b237e1`, read-only checked) has the module header
`module` + `public import PaqBRC.SquareBatch70A1` /
`PaqBRC.SquareBatch70B1`, and at L675

```
theorem mate_reflected_cm71 (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X B : Finset (CRTBox.Crt p q r a b 0)}
    (hCM : CM65 X) (hspec : IsSpectralPair X B) :
    MateCover65 X B ∧ TilesWith B ↑(dBox65 X) ∧ CM65 B ∧
      sel65 B 0 = (sel65 X 0).image (fun α => a + 1 - α) ∧
      sel65 B 1 = (sel65 X 1).image (fun β => b + 1 - β) ∧
      sel65 B 2 = ∅ ∧
      ∀ ξ : CRTBox.Crt p q r a b 0, ξ ≠ 0 →
        (addOrderOf ξ.1 = 1 ∨
          ∃ α ∈ sel65 X 0, addOrderOf ξ.1 = p ^ (a + 1 - α)) →
        (addOrderOf ξ.2.1 = 1 ∨
          ∃ β ∈ sel65 X 1,
            addOrderOf ξ.2.1 = q ^ (b + 1 - β)) →
        fourier B ξ = 0
```

Its transitive `public import` closure in that tree is
**400 files / 165453 lines** (Batch83C1 manifest, import-walk from
`SquareBatch71A1.lean`, Mathlib excluded).  The dispatch forbids
moving that closure wholesale and forbids overwriting frozen
sources; this line writes exactly one new file, so route (i) is
not available here.  Signature comparison against the Batch83C3
consumer hypothesis `hP4` in `p6_forward_of_fixed_mate`
(the task's "hFixedMate" shape; in 83C3 it is named `hP4`):

| 83C3 `hP4` needs | `mate_reflected_cm71` gives |
|---|---|
| two axes `ZMod (q^b) × ZMod (r^c)` | three axes `Crt p q r a b 0`, dummy axis `ZMod 1` |
| `CMProfile2 A IA JA` (named lists) | `CM65 X` (internal `sel65`) |
| `SpectralPair2 A B` | `IsSpectralPair X B` (one orthogonality) |
| one `D`, reflected `(IB, JB)`, all mates `B` | `dBox65 X`, reflected `sel65`, per mate |
| `TilesWith B D ∧ CMProfile2 B IB JB ∧ ExactPureProfile2 B IB JB` | `TilesWith B ↑(dBox65 X) ∧ CM65 B ∧ sel65` reflected `∧` reflected vanishing |

So even with the closure, a two-axis/dummy-axis and
definition-transport layer would remain.

## Route (ii) taken here: direct §5 step-6 consumer, native kernels

Paper §5 steps 1–5 prove the *mate difference OR*: for CM `A`
with selected lists `I, J`, every genuine mate `B` and distinct
`x, x' ∈ B`, `addOrderOf (x'.1 - x.1) = q^i` for some `i ∈ I`
or `addOrderOf (x'.2 - x.2) = r^j` for some `j ∈ J`
(no mixed zero with both component orders unmarked, step 5;
difference of a mate is a zero of `A`, step 6 first sentence).
That OR is the **single remaining mathematical core**; it is
stated verbatim as an explicit hypothesis `hOR` below (not a new
supply `Prop` definition, not proved here — steps 1–5 are the
400-file legacy content / a multi-hundred-line digit argument).

Everything after the OR (step 6) is proved here unconditionally
for arbitrary selected lists `I ⊆ Icc 1 b`, `J ⊆ Icc 1 c`
(primes `q ≠ r`, either may be `2`, exponents arbitrary):

* the canonical common complement `commonBox q r b c I J`
  (digitbox with free physical digit depths the complement of
  the reflected selected depths `reflSel`), depending only on
  `I, J`, with exact cardinal `q^(b-#I) * r^(c-#J)`;
* its Fourier transform is nonzero at every frequency whose
  axis orders are trivial or reflected-selected (digit-factor
  geometric sums; a factor vanishes iff free depth = order
  exponent, excluded by construction);
* any mate `B` with `B.card = q^#I * r^#J` satisfying the OR
  tiles with `commonBox` (separation: a box difference has
  order exponent outside `I` resp. `J` on each axis);
* such `B` is CM with the reflected profile
  `(reflSel b I, reflSel c J)` (T1 by cardinal, T2 by tiling
  Fourier product against the nonzero box transform);
* the reflected profile is exact (an extra pure zero level
  forces `q^(#I+1) ∣ B.card` via cyclotomic divisibility of
  the axis count polynomial, contradicting T1 and `q ≠ r`);
* hence the 83C3 `hP4` shape, modulo exactly `hOR`, and
  `p6_forward_of_fixed_mate` composed with it: the P6 forward
  conclusion from chart spectral pairs + two-primary
  spectral→tile + tiling→CM + `hOR` for the two fixed mates.
-/

namespace Paqbr84C2

open Finset Polynomial

/-- Axis digitbox in `ZMod (q^b)`: free physical digit depths
`F ⊆ Icc 1 b` (depth `d` = digit place `q^(d-1)`), all other
digits zero.  Defined as the image of the digit-choice pi type. -/
def axisBox (q b : ℕ) (F : Finset ℕ) : Finset (ZMod (q ^ b)) :=
  Finset.univ.image (fun f : F → Fin q =>
    ∑ d : F, (f d : ℕ) • ((q ^ (d.1 - 1) : ℕ) : ZMod (q ^ b)))

/-- Canonical P4 common complement in `H = ZMod (q^b) × ZMod (r^c)`
for selected lists `I, J`: free digit depths are the complement
of the reflected selected depths on each axis.  Depends only on
`I, J` (paper §5 step 6: "It depends ONLY on fixed A's genuine
selected lists, so works for EVERY real B"). -/
def commonBox (q r b c : ℕ) (I J : Finset ℕ) :
    Finset (ZMod (q ^ b) × ZMod (r ^ c)) :=
  axisBox q b (Finset.Icc 1 b \ Paqbr82D1.reflSel b I) ×ˢ
    axisBox r c (Finset.Icc 1 c \ Paqbr82D1.reflSel c J)


/-! ## Digit sums: bound, partial-sum modulus, injectivity -/

/-- Geometric bound: `∑ d ∈ Icc 1 e, (q-1) * q^(d-1) = q^e - 1`. -/
theorem sum_Icc_digit_bound {q : ℕ} (hq : 1 ≤ q) (e : ℕ) :
    ∑ d ∈ Finset.Icc 1 e, (q - 1) * q ^ (d - 1) = q ^ e - 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have h1 : q ^ (e + 1) = q ^ e + (q - 1) * q ^ e := by
      rcases q with _ | k
      · omega
      · simp [pow_succ]; ring
    have h2 : 1 ≤ q ^ e := Nat.one_le_pow e q hq
    simp only [Nat.add_sub_cancel]
    omega

/-- Digit sum bound: digits `< q` at depths in `Icc 1 e` sum to
`< q^e`. -/
theorem digitSum_lt {q e : ℕ} (hq : 1 ≤ q) {F : Finset ℕ}
    (hF : F ⊆ Finset.Icc 1 e) {t : ℕ → ℕ}
    (ht : ∀ d ∈ F, t d < q) :
    ∑ d ∈ F, t d * q ^ (d - 1) < q ^ e := by
  have hle : ∑ d ∈ F, t d * q ^ (d - 1)
      ≤ ∑ d ∈ Finset.Icc 1 e, (q - 1) * q ^ (d - 1) := by
    refine le_trans (Finset.sum_le_sum (f := fun d => t d * q ^ (d - 1))
      (g := fun d => (q - 1) * q ^ (d - 1)) fun d hd =>
      Nat.mul_le_mul_right _ (by have := ht d hd; omega)) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg hF
      (fun d _ _ => Nat.zero_le _)
  rw [sum_Icc_digit_bound hq e] at hle
  have h2 : 1 ≤ q ^ e := Nat.one_le_pow e q hq
  omega

/-- Partial digit sum modulus: mod `q^e` only depths `≤ e`
survive, and they already sum to less than `q^e`. -/
theorem digitSum_mod {q e : ℕ} (hq : 1 ≤ q) {F : Finset ℕ}
    (hF1 : ∀ d ∈ F, 1 ≤ d)
    {t : ℕ → ℕ} (ht : ∀ d ∈ F, t d < q) :
    (∑ d ∈ F, t d * q ^ (d - 1)) % q ^ e
      = ∑ d ∈ F.filter (· ≤ e), t d * q ^ (d - 1) := by
  classical
  have hsplit : ∑ d ∈ F, t d * q ^ (d - 1)
      = (∑ d ∈ F.filter (· ≤ e), t d * q ^ (d - 1))
        + q ^ e * ∑ d ∈ F.filter (e < ·),
            t d * q ^ (d - 1 - e) := by
    rw [← Finset.sum_filter_add_sum_filter_not F (· ≤ e)
      (fun d => t d * q ^ (d - 1))]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr _ (fun d hd => ?_)
    · ext d
      simp only [Finset.mem_filter, not_le]
    · have hd' := (Finset.mem_filter.mp hd).2
      have : d - 1 = e + (d - 1 - e) := by omega
      rw [this, pow_add, show e + (d - 1 - e) - e = d - 1 - e by omega]
      ring
  rw [hsplit, Nat.add_mul_mod_self_left]
  apply Nat.mod_eq_of_lt
  apply digitSum_lt hq _ (fun d hd => ht d (Finset.mem_filter.mp hd).1)
  intro d hd
  have hdF := (Finset.mem_filter.mp hd).1
  have hde := (Finset.mem_filter.mp hd).2
  simp only [Finset.mem_Icc]
  exact ⟨hF1 d hdF, hde⟩

/-- Subtype digit sum as a sum over the finset. -/
theorem sum_subtype_digit {F : Finset ℕ} {g : ℕ → ℕ} {u : F → ℕ}
    (hu : ∀ d : F, u d = g d.1) :
    ∑ d : F, u d = ∑ x ∈ F, g x := by
  classical
  apply Finset.sum_bij (fun d _ => d.1)
  · intro d _
    exact d.2
  · intro d _ d' _ h
    exact Subtype.ext h
  · intro x hx
    exact ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩
  · intro d _
    exact hu d

/-- Digit choices are recovered from the digit sum. -/
theorem digitSum_inj {q b : ℕ} (hq : 1 ≤ q) {F : Finset ℕ}
    (hF : F ⊆ Finset.Icc 1 b) {f g : F → Fin q}
    (h : ∑ d : F, (f d : ℕ) * q ^ (d.1 - 1)
      = ∑ d : F, (g d : ℕ) * q ^ (d.1 - 1)) : f = g := by
  classical
  funext d
  -- digit functions on ℕ, zero off `F`
  set tf : ℕ → ℕ := fun d => if hd : d ∈ F then (f ⟨d, hd⟩ : ℕ) else 0
    with htf
  set tg : ℕ → ℕ := fun d => if hd : d ∈ F then (g ⟨d, hd⟩ : ℕ) else 0
    with htg
  have hsumf : ∑ x ∈ F, tf x * q ^ (x - 1)
      = ∑ d : F, (f d : ℕ) * q ^ (d.1 - 1) := by
    rw [sum_subtype_digit (g := fun x => tf x * q ^ (x - 1))
      (fun d => by simp [htf, d.2])]
  have hsumg : ∑ x ∈ F, tg x * q ^ (x - 1)
      = ∑ d : F, (g d : ℕ) * q ^ (d.1 - 1) := by
    rw [sum_subtype_digit (g := fun x => tg x * q ^ (x - 1))
      (fun d => by simp [htg, d.2])]
  have hS : ∑ x ∈ F, tf x * q ^ (x - 1)
      = ∑ x ∈ F, tg x * q ^ (x - 1) := by rw [hsumf, hsumg, h]
  have htf_lt : ∀ x ∈ F, tf x < q := by
    intro x hx; simp [htf, hx]
  have htg_lt : ∀ x ∈ F, tg x < q := by
    intro x hx; simp [htg, hx]
  have hdF : d.1 ∈ F := d.2
  have hd1 : 1 ≤ d.1 := (Finset.mem_Icc.mp (hF hdF)).1
  -- partial sums at `d.1` and `d.1 - 1` isolate the `d` digit
  have hpart : ∀ t : ℕ → ℕ, (∀ x ∈ F, t x < q) →
      (∑ x ∈ F, t x * q ^ (x - 1)) % q ^ d.1
        = (∑ x ∈ F, t x * q ^ (x - 1)) % q ^ (d.1 - 1)
          + t d.1 * q ^ (d.1 - 1) := by
    intro t ht
    have hF1 : ∀ x ∈ F, 1 ≤ x :=
      fun x hx => (Finset.mem_Icc.mp (hF hx)).1
    rw [digitSum_mod hq hF1 ht, digitSum_mod hq hF1 ht]
    have hfil : F.filter (· ≤ d.1)
        = insert d.1 (F.filter (· ≤ d.1 - 1)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hxF, hxd⟩
        by_cases hx : x = d.1
        · exact Or.inl hx
        · exact Or.inr ⟨hxF, by omega⟩
      · rintro (rfl | ⟨hxF, hxd⟩)
        · exact ⟨hdF, le_refl _⟩
        · exact ⟨hxF, by omega⟩
    rw [hfil, Finset.sum_insert]
    · rw [add_comm]
    · simp only [Finset.mem_filter]
      omega
  have h1 := hpart tf htf_lt
  have h2 := hpart tg htg_lt
  rw [hS] at h1
  have hdig : tf d.1 * q ^ (d.1 - 1) = tg d.1 * q ^ (d.1 - 1) := by
    omega
  have hpos : 0 < q ^ (d.1 - 1) := pow_pos (by omega) _
  have : tf d.1 = tg d.1 :=
    Nat.eq_of_mul_eq_mul_right hpos hdig
  simp only [htf, htg, dif_pos hdF] at this
  exact Fin.ext this

/-- The axis box map is the cast of the digit sum. -/
theorem axisBox_map_eq {q b : ℕ} {F : Finset ℕ} (f : F → Fin q) :
    (∑ d : F, (f d : ℕ) • ((q ^ (d.1 - 1) : ℕ) : ZMod (q ^ b)))
      = ((∑ d : F, (f d : ℕ) * q ^ (d.1 - 1) : ℕ) : ZMod (q ^ b)) := by
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro d _
  simp [Nat.cast_mul, nsmul_eq_mul]

/-- Axis box cardinal: `q ^ F.card` for `F ⊆ Icc 1 b`, `q ≥ 1`. -/
theorem card_axisBox {q b : ℕ} (hq : 1 ≤ q) {F : Finset ℕ}
    (hF : F ⊆ Finset.Icc 1 b) :
    (axisBox q b F).card = q ^ F.card := by
  classical
  rw [axisBox, Finset.card_image_of_injective]
  · rw [Finset.card_univ, Fintype.card_pi]
    simp [Finset.prod_const]
  · intro f g hfg
    dsimp only at hfg
    rw [axisBox_map_eq, axisBox_map_eq] at hfg
    have hbound : ∀ u : F → Fin q,
        ∑ d : F, (u d : ℕ) * q ^ (d.1 - 1) < q ^ b := by
      intro u
      rw [sum_subtype_digit (g := fun x => (if hx : x ∈ F
        then (u ⟨x, hx⟩ : ℕ) else 0) * q ^ (x - 1))
        (fun d => by simp [d.2])]
      apply digitSum_lt hq hF
      intro x hx
      simp [hx]
    have hval := congrArg ZMod.val hfg
    rw [ZMod.val_natCast_of_lt (hbound f),
      ZMod.val_natCast_of_lt (hbound g)] at hval
    exact digitSum_inj hq hF hval

/-- Members of the axis box have zero digit at depths outside
`F`: `val % q^e = val % q^(e-1)` for `e ∉ F`. -/
theorem axisBox_val_mod {q b e : ℕ} (hq : 1 ≤ q) {F : Finset ℕ}
    (hF : F ⊆ Finset.Icc 1 b) {x : ZMod (q ^ b)}
    (hx : x ∈ axisBox q b F) (he : e ∉ F) :
    x.val % q ^ e = x.val % q ^ (e - 1) := by
  classical
  obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp hx
  rw [axisBox_map_eq]
  have hbound : ∑ d : F, (f d : ℕ) * q ^ (d.1 - 1) < q ^ b := by
    rw [sum_subtype_digit (g := fun x => (if hx : x ∈ F
      then (f ⟨x, hx⟩ : ℕ) else 0) * q ^ (x - 1))
      (fun d => by simp [d.2])]
    apply digitSum_lt hq hF
    intro x hx
    simp [hx]
  rw [ZMod.val_natCast_of_lt hbound]
  -- rewrite subtype sum as sum over `F`
  have hsum : ∑ d : F, (f d : ℕ) * q ^ (d.1 - 1)
      = ∑ x ∈ F, (if hx : x ∈ F then (f ⟨x, hx⟩ : ℕ) else 0)
          * q ^ (x - 1) :=
    sum_subtype_digit (fun d => by simp [d.2])
  have hF1 : ∀ x ∈ F, 1 ≤ x :=
    fun x hx => (Finset.mem_Icc.mp (hF hx)).1
  rw [hsum, digitSum_mod hq hF1 (t := fun x => if hx : x ∈ F
      then (f ⟨x, hx⟩ : ℕ) else 0)
      (fun x hx => by simp [hx]),
    digitSum_mod hq hF1 (t := fun x => if hx : x ∈ F
      then (f ⟨x, hx⟩ : ℕ) else 0)
      (fun x hx => by simp [hx])]
  congr 1
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hxF, hxe⟩
    refine ⟨hxF, ?_⟩
    by_cases hxx : x = e
    · exact absurd (hxx ▸ hxF) he
    · omega
  · rintro ⟨hxF, hxe⟩
    exact ⟨hxF, by omega⟩


/-! ## Order of a box difference (separation input) -/

/-- `addOrderOf y = q^i` in `ZMod (q^b)`, `1 ≤ i ≤ b`, pins the
`q`-adic valuation of `y.val`: `q^(b-i) ∣ y.val`,
`¬ q^(b-i+1) ∣ y.val`. -/
theorem dvd_val_of_addOrderOf {q b i : ℕ} (hq : 2 ≤ q)
    (hi1 : 1 ≤ i) (hib : i ≤ b) {y : ZMod (q ^ b)}
    (hy : addOrderOf y = q ^ i) :
    q ^ (b - i) ∣ y.val ∧ ¬ q ^ (b - i + 1) ∣ y.val := by
  haveI : NeZero (q ^ b) := ⟨pow_ne_zero b (by omega)⟩
  have hcast : ∀ k : ℕ, k • y = ((k * y.val : ℕ) : ZMod (q ^ b)) := by
    intro k
    have hyv : y = ((y.val : ℕ) : ZMod (q ^ b)) := by
      rw [ZMod.natCast_val, ZMod.cast_id]
    rw [nsmul_eq_mul]
    conv_lhs => rw [hyv]
    rw [← Nat.cast_mul]
  have hzero : ∀ k : ℕ, k • y = 0 ↔ q ^ b ∣ k * y.val := by
    intro k
    rw [hcast k, show (0 : ZMod (q ^ b)) = ((0 : ℕ) : ZMod (q ^ b))
      by simp, ZMod.natCast_eq_natCast_iff']
    simp [Nat.dvd_iff_mod_eq_zero]
  have h1 : q ^ i • y = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hy])
  have h2 : ¬ q ^ (i - 1) • y = 0 := by
    intro h
    have hdvd : addOrderOf y ∣ q ^ (i - 1) :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr h
    rw [hy] at hdvd
    have := (Nat.pow_dvd_pow_iff_le_right (by omega : 1 < q)).mp hdvd
    omega
  constructor
  · have hdvd := (hzero (q ^ i)).mp h1
    have hsplit : q ^ b = q ^ i * q ^ (b - i) := by
      rw [← pow_add, Nat.add_sub_cancel' hib]
    nth_rewrite 1 [hsplit] at hdvd
    exact (Nat.mul_dvd_mul_iff_left (pow_pos (by omega) i)).mp hdvd
  · intro hdvd
    apply h2
    rw [hzero]
    have hsplit : q ^ b = q ^ (i - 1) * q ^ (b - i + 1) := by
      rw [← pow_add]
      congr 1
      omega
    nth_rewrite 1 [hsplit]
    exact Nat.mul_dvd_mul_left _ hdvd

/-- **Separation**: a difference of two axis-box elements cannot
have order `q^i` when the reflected depth `b - i + 1` is not
free.  (Paper §5 step 6: box differences avoid the marked
orders.) -/
theorem axisBox_diff_order_ne {q b i : ℕ} (hq : 2 ≤ q)
    (hi1 : 1 ≤ i) (hib : i ≤ b) {F : Finset ℕ}
    (hF : F ⊆ Finset.Icc 1 b) (he : b - i + 1 ∉ F)
    {d d' : ZMod (q ^ b)} (hd : d ∈ axisBox q b F)
    (hd' : d' ∈ axisBox q b F) :
    addOrderOf (d' - d) ≠ q ^ i := by
  haveI : NeZero (q ^ b) := ⟨pow_ne_zero b (by omega)⟩
  intro hy
  obtain ⟨hdvd, hndvd⟩ := dvd_val_of_addOrderOf hq hi1 hib hy
  -- `d ≡ d' (mod q^(b-i))` from `q^(b-i) ∣ (d'-d).val`
  have hmod1 : d.val % q ^ (b - i) = d'.val % q ^ (b - i) := by
    haveI : NeZero (q ^ b) := ⟨pow_ne_zero b (by omega)⟩
    have hcast : ((d' - d).val : ZMod (q ^ (b - i))) = 0 := by
      rw [show (0 : ZMod (q ^ (b - i))) = ((0 : ℕ) : ZMod (q ^ (b - i)))
        by simp, ZMod.natCast_eq_natCast_iff']
      simp only [Nat.zero_mod]
      exact Nat.dvd_iff_mod_eq_zero.mp hdvd
    have hhom : ZMod.castHom (m := q ^ (b - i)) (n := q ^ b)
        (pow_dvd_pow q (by omega)) (ZMod (q ^ (b - i))) (d' - d) = 0 := by
      have h1 : ZMod.castHom (pow_dvd_pow q (by omega : b - i ≤ b))
          (ZMod (q ^ (b - i))) (d' - d)
          = ((d' - d).val : ZMod (q ^ (b - i))) := by
        have h2 : d' - d = (((d' - d).val : ℕ) : ZMod (q ^ b)) := by
          rw [ZMod.natCast_val, ZMod.cast_id]
        conv_lhs => rw [h2]
        exact map_natCast _ _
      rw [h1, hcast]
    have h3 : (d'.val : ZMod (q ^ (b - i)))
        = (d.val : ZMod (q ^ (b - i))) := by
      have e1 : ∀ z : ZMod (q ^ b),
          ZMod.castHom (pow_dvd_pow q (by omega : b - i ≤ b))
            (ZMod (q ^ (b - i))) z = (z.val : ZMod (q ^ (b - i))) := by
        intro z
        have h2 : z = ((z.val : ℕ) : ZMod (q ^ b)) := by
          rw [ZMod.natCast_val, ZMod.cast_id]
        conv_lhs => rw [h2]
        exact map_natCast _ _
      have := hhom
      rw [map_sub, e1 d', e1 d] at this
      exact sub_eq_zero.mp this
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h3.symm
  -- digit at depth `b-i+1` vanishes for both, lift congruence
  have hdig := axisBox_val_mod (by omega) hF hd he
  have hdig' := axisBox_val_mod (by omega) hF hd' he
  have hmod2 : d.val % q ^ (b - i + 1) = d'.val % q ^ (b - i + 1) := by
    have e1 : b - i + 1 - 1 = b - i := by omega
    rw [hdig, hdig', e1, hmod1]
  -- hence `q^(b-i+1) ∣ (d'-d).val`, contradiction
  apply hndvd
  have hcast : ((d' - d).val : ZMod (q ^ (b - i + 1))) = 0 := by
    have e1 : ∀ z : ZMod (q ^ b),
        ZMod.castHom (pow_dvd_pow q (by omega : b - i + 1 ≤ b))
          (ZMod (q ^ (b - i + 1))) z = (z.val : ZMod (q ^ (b - i + 1))) := by
      intro z
      have h2 : z = ((z.val : ℕ) : ZMod (q ^ b)) := by
        rw [ZMod.natCast_val, ZMod.cast_id]
      conv_lhs => rw [h2]
      exact map_natCast _ _
    have h3 : (d'.val : ZMod (q ^ (b - i + 1)))
        = (d.val : ZMod (q ^ (b - i + 1))) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hmod2.symm
    have h4 : ZMod.castHom (pow_dvd_pow q (by omega : b - i + 1 ≤ b))
        (ZMod (q ^ (b - i + 1))) (d' - d) = 0 := by
      rw [map_sub, e1 d', e1 d, h3, sub_self]
    rw [← e1 (d' - d)]
    exact h4
  rw [show (0 : ZMod (q ^ (b - i + 1)))
    = ((0 : ℕ) : ZMod (q ^ (b - i + 1))) by simp] at hcast
  have := (ZMod.natCast_eq_natCast_iff' _ 0 (q ^ (b - i + 1))).mp hcast
  simpa [Nat.dvd_iff_mod_eq_zero] using this

/-! ## Fourier transform of the axis box is nonzero at
reflected-selected orders -/

/-- Geometric factor: `∑ t < q, ω^t ≠ 0` if `ω = 1` or
`ω^q ≠ 1` (and `q ≥ 2`). -/
theorem geom_sum_ne_zero {q : ℕ} (hq : 2 ≤ q) {ω : ℂ}
    (hω : ω = 1 ∨ ω ^ q ≠ 1) :
    ∑ t ∈ Finset.range q, ω ^ t ≠ 0 := by
  rcases hω with rfl | hω
  · simp [Finset.sum_const, Finset.card_range]
    exact_mod_cast (by omega : q ≠ 0)
  · intro hsum
    have h := geom_sum_mul ω q
    rw [hsum, zero_mul] at h
    exact hω (sub_eq_zero.mp h.symm)

/-- One free-digit factor is nonzero when the frequency order
exponent `i` differs from the free depth `d`. -/
theorem digit_factor_ne_zero {q b d i : ℕ} [NeZero (q ^ b)]
    (hq : q.Prime)
    (hd1 : 1 ≤ d) (hdi : d ≠ i) {ξ : ZMod (q ^ b)}
    (hξ : addOrderOf ξ = q ^ i) :
    ∑ t ∈ Finset.range q,
      (ZMod.stdAddChar (((q ^ (d - 1) : ℕ) : ZMod (q ^ b)) * ξ)) ^ t
      ≠ 0 := by
  haveI : NeZero (q ^ b) := ⟨pow_ne_zero b hq.ne_zero⟩
  apply geom_sum_ne_zero hq.two_le
  by_cases hlt : i < d
  · left
    -- `q^(d-1) • ξ = 0` since `q^i ∣ q^(d-1)`
    have h0 : ((q ^ (d - 1) : ℕ) : ZMod (q ^ b)) * ξ = 0 := by
      have hnsmul : q ^ (d - 1) • ξ = 0 := by
        apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
        rw [hξ]
        exact pow_dvd_pow q (by omega)
      rw [nsmul_eq_mul] at hnsmul
      exact hnsmul
    rw [h0]
    simp
  · right
    -- `ω^q = stdAddChar (q^d * ξ) ≠ 1` since `q^d * ξ ≠ 0`
    have hpow : (ZMod.stdAddChar
        (((q ^ (d - 1) : ℕ) : ZMod (q ^ b)) * ξ)) ^ q
        = ZMod.stdAddChar (((q ^ d : ℕ) : ZMod (q ^ b)) * ξ) := by
      rw [← AddChar.map_nsmul_eq_pow]
      congr 1
      rw [nsmul_eq_mul]
      have : ((q : ℕ) : ZMod (q ^ b)) * ((q ^ (d - 1) : ℕ) : ZMod (q ^ b))
          = ((q ^ d : ℕ) : ZMod (q ^ b)) := by
        rw [← Nat.cast_mul, ← pow_succ']
        congr 2
        omega
      calc ((q : ℕ) : ZMod (q ^ b))
            * (((q ^ (d - 1) : ℕ) : ZMod (q ^ b)) * ξ)
          = (((q : ℕ) : ZMod (q ^ b))
            * ((q ^ (d - 1) : ℕ) : ZMod (q ^ b))) * ξ := by ring
        _ = ((q ^ d : ℕ) : ZMod (q ^ b)) * ξ := by rw [this]
    rw [hpow]
    intro h1
    have h0 : ((q ^ d : ℕ) : ZMod (q ^ b)) * ξ = 0 := by
      have h00 : ZMod.stdAddChar (0 : ZMod (q ^ b)) = 1 := by simp
      exact ZMod.injective_stdAddChar (h1.trans h00.symm)
    have hnsmul : q ^ d • ξ = 0 := by
      rw [nsmul_eq_mul]
      exact h0
    have hdvd : addOrderOf ξ ∣ q ^ d :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr hnsmul
    rw [hξ] at hdvd
    have := (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp hdvd
    omega

/-- `stdAddChar` of a sum is the product. -/
theorem stdAddChar_sum {n : ℕ} [NeZero n] {ι : Type*}
    (s : Finset ι) (f : ι → ZMod n) :
    ZMod.stdAddChar (∑ i ∈ s, f i)
      = ∏ i ∈ s, ZMod.stdAddChar (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha,
      AddChar.map_add_eq_mul, ih]

/-- **Axis box Fourier nonvanishing**: at a frequency whose
order is `1` or `q^i` with `i ∉ F` (free depths avoid the order
exponent), the box transform is nonzero. -/
theorem axisBox_fourier_ne_zero {q b : ℕ} [NeZero (q ^ b)]
    (hq : q.Prime)
    {F : Finset ℕ} (hF : F ⊆ Finset.Icc 1 b)
    {ξ : ZMod (q ^ b)}
    (hξ : addOrderOf ξ = 1 ∨ ∃ i ∉ F, addOrderOf ξ = q ^ i) :
    ∑ x ∈ axisBox q b F, ZMod.stdAddChar (x * ξ) ≠ 0 := by
  classical
  haveI : NeZero (q ^ b) := ⟨pow_ne_zero b hq.ne_zero⟩
  -- sum over digit choices, factorised
  have hsum : ∑ x ∈ axisBox q b F, ZMod.stdAddChar (x * ξ)
      = ∏ d : F, ∑ t ∈ Finset.range q,
          (ZMod.stdAddChar
            (((q ^ (d.1 - 1) : ℕ) : ZMod (q ^ b)) * ξ)) ^ t := by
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
          · -- injectivity of the digit map (as in `card_axisBox`)
            intro f _ g _ hfg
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
  rw [hsum]
  apply Finset.prod_ne_zero_iff.mpr
  intro d _
  rcases hξ with hξ | ⟨i, hiF, hξ⟩
  · -- `ξ = 0`, factor is `q`
    have hξ0 : ξ = 0 := by
      rwa [AddMonoid.addOrderOf_eq_one_iff] at hξ
    rw [hξ0]
    simp [Finset.sum_const, Finset.card_range]
    exact_mod_cast hq.ne_zero
  · apply digit_factor_ne_zero hq
      ((Finset.mem_Icc.mp (hF d.2)).1) _ hξ
    intro hdi
    exact hiF (hdi ▸ d.2)


open Paqbr83C3 Paqbr82D1

/-! ## Common complement: cardinal, Fourier, reflected CM -/

theorem card_commonBox {q r b c : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ r)
    {I J : Finset ℕ} (hI : I ⊆ Finset.Icc 1 b)
    (hJ : J ⊆ Finset.Icc 1 c) :
    (commonBox q r b c I J).card
      = q ^ (b - I.card) * r ^ (c - J.card) := by
  rw [commonBox, Finset.card_product,
    card_axisBox hq Finset.sdiff_subset,
    card_axisBox hr Finset.sdiff_subset,
    card_Icc_sdiff_reflSel hI, card_Icc_sdiff_reflSel hJ]

/-- Common-box Fourier transform is nonzero at reflected-selected
frequencies (paper §6 last paragraph, box side). -/
theorem fourier2_commonBox_ne_zero {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime)
    {I J : Finset ℕ} (hI : I ⊆ Finset.Icc 1 b)
    (hJ : J ⊆ Finset.Icc 1 c)
    {ξ : ZMod (q ^ b) × ZMod (r ^ c)}
    (hξq : addOrderOf ξ.1 = 1
      ∨ ∃ i ∈ reflSel b I, addOrderOf ξ.1 = q ^ i)
    (hξr : addOrderOf ξ.2 = 1
      ∨ ∃ j ∈ reflSel c J, addOrderOf ξ.2 = r ^ j) :
    fourier2 (commonBox q r b c I J) ξ ≠ 0 := by
  classical
  haveI : NeZero (q ^ b) := ⟨pow_ne_zero b hq.ne_zero⟩
  haveI : NeZero (r ^ c) := ⟨pow_ne_zero c hr.ne_zero⟩
  have hfac : fourier2 (commonBox q r b c I J) ξ
      = (∑ x ∈ axisBox q b (Finset.Icc 1 b \ reflSel b I),
          ZMod.stdAddChar (x * ξ.1))
        * ∑ y ∈ axisBox r c (Finset.Icc 1 c \ reflSel c J),
          ZMod.stdAddChar (y * ξ.2) := by
    rw [fourier2, commonBox, Finset.sum_product, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rfl
  rw [hfac]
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

theorem char2_add_left {m n : ℕ} [NeZero m] [NeZero n]
    (x y ξ : ZMod m × ZMod n) :
    char2 (x + y) ξ = char2 x ξ * char2 y ξ := by
  simp only [char2, Prod.fst_add, Prod.snd_add, add_mul,
    AddChar.map_add_eq_mul]
  ring

/-- Tiling Fourier product vanishes at nonzero frequencies. -/
theorem fourier2_mul_eq_zero_of_tilesWith {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    {B D : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (hTile : Paqbr82D2.TilesWith B D)
    {ξ : ZMod (q ^ b) × ZMod (r ^ c)} (hξ : ξ ≠ 0) :
    fourier2 B ξ * fourier2 D ξ = 0 := by
  classical
  have hbij : Function.Bijective
      (fun p : B × D => p.1.val + p.2.val) := by
    constructor
    · intro p p' h
      obtain ⟨c0, -, huniq⟩ := hTile (p.1.val + p.2.val)
      exact (huniq p rfl).trans (huniq p' h.symm).symm
    · intro z
      obtain ⟨p, hp, -⟩ := hTile z
      exact ⟨p, hp⟩
  have hprod : fourier2 B ξ * fourier2 D ξ
      = ∑ z : ZMod (q ^ b) × ZMod (r ^ c), char2 z ξ := by
    calc fourier2 B ξ * fourier2 D ξ
        = ∑ x ∈ B, ∑ y ∈ D, char2 (x + y) ξ := by
          rw [fourier2, fourier2, Finset.sum_mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          apply Finset.sum_congr rfl
          intro y _
          exact (char2_add_left x y ξ).symm
      _ = ∑ p : B × D, char2 (p.1.val + p.2.val) ξ := by
          rw [Fintype.sum_prod_type,
            ← Finset.sum_coe_sort B
              (fun x => ∑ y ∈ D, char2 (x + y) ξ)]
          apply Finset.sum_congr rfl
          intro x _
          rw [← Finset.sum_coe_sort D
            (fun y => char2 (x.val + y) ξ)]
      _ = ∑ z : ZMod (q ^ b) × ZMod (r ^ c), char2 z ξ :=
          Equiv.sum_comp (Equiv.ofBijective _ hbij)
            (fun z => char2 z ξ)
  rw [hprod, Fintype.sum_prod_type]
  have hfac : (∑ z1 : ZMod (q ^ b), ∑ z2 : ZMod (r ^ c),
        char2 (z1, z2) ξ)
      = (∑ z1 : ZMod (q ^ b), ZMod.stdAddChar (z1 * ξ.1))
        * ∑ z2 : ZMod (r ^ c), ZMod.stdAddChar (z2 * ξ.2) := by
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro z1 _
    apply Finset.sum_congr rfl
    intro z2 _
    rfl
  rw [hfac]
  by_cases h1 : ξ.1 = 0
  · have h2 : ξ.2 ≠ 0 := by
      intro h2
      exact hξ (Prod.ext h1 h2)
    rw [sum_stdAddChar_mul_eq_zero h2, mul_zero]
  · rw [sum_stdAddChar_mul_eq_zero h1, zero_mul]

/-- **Reflected CM profile from tiling with the common box**
(paper §5 step 6, CM half): a set of the CM cardinal tiling with
`commonBox I J` is CM with reflected profile
`(reflSel b I, reflSel c J)`. -/
theorem cmProfile2_refl_of_tilesWith_commonBox {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime)
    {I J : Finset ℕ} (hI : I ⊆ Finset.Icc 1 b)
    (hJ : J ⊆ Finset.Icc 1 c)
    {B : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (hBcard : B.card = q ^ I.card * r ^ J.card)
    (hTile : Paqbr82D2.TilesWith B (commonBox q r b c I J)) :
    CMProfile2 B (reflSel b I) (reflSel c J) := by
  haveI : NeZero (q ^ b) := ⟨pow_ne_zero b hq.ne_zero⟩
  haveI : NeZero (r ^ c) := ⟨pow_ne_zero c hr.ne_zero⟩
  refine ⟨reflSel_subset_Icc hI, reflSel_subset_Icc hJ, ?_, ?_⟩
  · rw [hBcard, card_reflSel hI, card_reflSel hJ]
  · intro ξ hξ hξq hξr
    have hprod := fourier2_mul_eq_zero_of_tilesWith hTile hξ
    have hbox := fourier2_commonBox_ne_zero hq hr hI hJ hξq hξr
    rcases mul_eq_zero.mp hprod with h | h
    · exact h
    · exact absurd h hbox


/-! ## Exactness of the reflected profile (cyclotomic counting) -/

/-- `stdAddChar (q^(b-k))` is a primitive `q^k`-th root. -/
theorem isPrimitiveRoot_stdAddChar_pow {q b k : ℕ} [NeZero (q ^ b)]
    (hq : 2 ≤ q) (hkb : k ≤ b) :
    IsPrimitiveRoot
      (ZMod.stdAddChar (((q ^ (b - k) : ℕ) : ZMod (q ^ b)))) (q ^ k) := by
  have hiff : ∀ l : ℕ, (ZMod.stdAddChar
        (((q ^ (b - k) : ℕ) : ZMod (q ^ b)))) ^ l = 1
      ↔ q ^ k ∣ l := by
    intro l
    have hpow : (ZMod.stdAddChar
          (((q ^ (b - k) : ℕ) : ZMod (q ^ b)))) ^ l
        = ZMod.stdAddChar (((l * q ^ (b - k) : ℕ) : ZMod (q ^ b))) := by
      rw [← AddChar.map_nsmul_eq_pow]
      congr 1
      rw [nsmul_eq_mul, ← Nat.cast_mul]
    rw [hpow]
    constructor
    · intro h1
      have h0 : ((l * q ^ (b - k) : ℕ) : ZMod (q ^ b)) = 0 := by
        have h00 : ZMod.stdAddChar (0 : ZMod (q ^ b)) = 1 := by simp
        exact ZMod.injective_stdAddChar (h1.trans h00.symm)
      rw [show (0 : ZMod (q ^ b)) = ((0 : ℕ) : ZMod (q ^ b)) by simp,
        ZMod.natCast_eq_natCast_iff'] at h0
      simp only [Nat.zero_mod] at h0
      have hdvd : q ^ b ∣ l * q ^ (b - k) :=
        Nat.dvd_iff_mod_eq_zero.mpr h0
      have hsplit : q ^ b = q ^ k * q ^ (b - k) := by
        rw [← pow_add, Nat.add_sub_cancel' hkb]
      nth_rewrite 1 [hsplit] at hdvd
      exact (Nat.mul_dvd_mul_iff_right
        (pow_pos (show 0 < q by omega) (b - k))).mp hdvd
    · intro hdvd
      obtain ⟨m, rfl⟩ := hdvd
      have : ((q ^ k * m * q ^ (b - k) : ℕ) : ZMod (q ^ b)) = 0 := by
        rw [show q ^ k * m * q ^ (b - k) = m * q ^ b by
          calc q ^ k * m * q ^ (b - k)
              = m * (q ^ k * q ^ (b - k)) := by ring
            _ = m * q ^ b := by
                rw [← pow_add, Nat.add_sub_cancel' hkb]]
        rw [Nat.cast_mul, ZMod.natCast_self, mul_zero]
      rw [this]
      simp

  exact ⟨(hiff _).mpr dvd_rfl, fun l h => (hiff l).mp h⟩

/-- `addOrderOf (q^(b-k) : ZMod (q^b)) = q^k` for `k ≤ b`. -/
theorem addOrderOf_pow_cast {q b k : ℕ} [NeZero (q ^ b)]
    (hq : 2 ≤ q) (hkb : k ≤ b) :
    addOrderOf (((q ^ (b - k) : ℕ) : ZMod (q ^ b))) = q ^ k := by
  have hprim := isPrimitiveRoot_stdAddChar_pow hq hkb
  rw [addOrderOf_eq_iff (pow_pos (by omega) k)]
  constructor
  · rw [nsmul_eq_mul, ← Nat.cast_mul,
      show q ^ k * q ^ (b - k) = q ^ b by
        rw [← pow_add, Nat.add_sub_cancel' hkb],
      ZMod.natCast_self]
  · intro m hm hm0 hzero
    have h1 : (ZMod.stdAddChar
          (((q ^ (b - k) : ℕ) : ZMod (q ^ b)))) ^ m = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, hzero]
      simp
    have hdvd := (hprim.pow_eq_one_iff_dvd m).mp h1
    have := Nat.le_of_dvd hm0 hdvd
    omega

/-- Monic associated polynomials over `ℚ` are equal. -/
theorem eq_of_monic_associated {p q : ℚ[X]} (hp : p.Monic)
    (hq : q.Monic) (h : Associated p q) : p = q := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨r, hr, hCr⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hr0 : r ≠ 0 := hr.ne_zero
  have hqeq : q = p * C r := by
    rw [← hu, ← hCr]
  have hdeg : q.natDegree = p.natDegree := by
    rw [hqeq, natDegree_mul_C hr0]
  have hcoeff : q.coeff p.natDegree = r := by
    rw [hqeq, coeff_mul_C, hp.coeff_natDegree, one_mul]
  have h1r : (1 : ℚ) = r := by
    have h1 := hq.coeff_natDegree
    rw [hdeg, hcoeff] at h1
    exact h1.symm
  rw [hqeq, ← h1r, map_one, mul_one]

/-- Distinct prime-power cyclotomics are coprime, so their
product divides any common multiple in `ℚ[X]`. -/
theorem cyclotomic_prime_pow_prod_dvd {q : ℕ} (hq : q.Prime)
    {L : Finset ℕ} (hL : ∀ k ∈ L, 1 ≤ k) {P : ℚ[X]}
    (hP : ∀ k ∈ L, cyclotomic (q ^ k) ℚ ∣ P) :
    ∏ k ∈ L, cyclotomic (q ^ k) ℚ ∣ P := by
  classical
  induction L using Finset.induction with
  | empty => simp
  | insert a L ha ih =>
    rw [Finset.prod_insert ha]
    apply IsCoprime.mul_dvd _ (hP a (Finset.mem_insert_self a L))
      (ih (fun k hk => hL k (Finset.mem_insert_of_mem hk))
        (fun k hk => hP k (Finset.mem_insert_of_mem hk)))
    have hirr_a : Irreducible (cyclotomic (q ^ a) ℚ) :=
      cyclotomic.irreducible_rat (pow_pos hq.pos a)
    rw [Prime.coprime_iff_not_dvd hirr_a.prime]
    intro hdvd
    obtain ⟨k, hkL, hkdvd⟩ :=
      (Prime.dvd_finsetProd_iff hirr_a.prime _).mp hdvd
    have hirr_k : Irreducible (cyclotomic (q ^ k) ℚ) :=
      cyclotomic.irreducible_rat (pow_pos hq.pos k)
    have heq : cyclotomic (q ^ a) ℚ = cyclotomic (q ^ k) ℚ :=
      eq_of_monic_associated (cyclotomic.monic _ _)
        (cyclotomic.monic _ _)
        (hirr_a.associated_of_dvd hirr_k hkdvd)
    have hdeg := congrArg Polynomial.natDegree heq
    rw [natDegree_cyclotomic, natDegree_cyclotomic,
      Nat.totient_prime_pow hq (hL a (Finset.mem_insert_self a L)),
      Nat.totient_prime_pow hq
        (hL k (Finset.mem_insert_of_mem hkL))] at hdeg
    have hcancel : q ^ (a - 1) = q ^ (k - 1) :=
      Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hq.one_lt) hdeg
    have hak : a = k := by
      have h := Nat.pow_right_injective hq.two_le hcancel
      have ha1 := hL a (Finset.mem_insert_self a L)
      have hk1 := hL k (Finset.mem_insert_of_mem hkL)
      omega
    exact ha (hak ▸ hkL)

/-- Monic divisor over `ℤ` can be checked over `ℚ`. -/
theorem monic_dvd_int_of_dvd_rat {P Q : ℤ[X]} (hQ : Q.Monic)
    (h : Q.map (Int.castRingHom ℚ) ∣ P.map (Int.castRingHom ℚ)) :
    Q ∣ P := by
  have hrem : P %ₘ Q = 0 := by
    apply Polynomial.map_injective (Int.castRingHom ℚ)
      (fun a b hab => by
        have hab' : (a : ℚ) = (b : ℚ) := hab
        exact_mod_cast hab')
    rw [Polynomial.map_zero, Polynomial.map_modByMonic _ hQ]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd
      (hQ.map _)).mpr h
  have hdecomp := Polynomial.modByMonic_add_div P Q
  rw [hrem, zero_add] at hdecomp
  exact ⟨P /ₘ Q, hdecomp.symm⟩

/-- **Pure-zero counting**: if the axis count sums vanish at
primitive `q^k` roots for every `k ∈ L` (`1 ≤ k ≤ b`), then
`q ^ L.card ∣ B.card`.  Via cyclotomic divisibility of the
count polynomial and evaluation at `1`. -/
theorem pow_dvd_card_of_pureZero_sums {q b : ℕ} [NeZero (q ^ b)]
    (hq : q.Prime) {ι : Type*} {B : Finset ι}
    {proj : ι → ZMod (q ^ b)} {L : Finset ℕ}
    (hL : ∀ k ∈ L, 1 ≤ k ∧ k ≤ b)
    (hzero : ∀ k ∈ L, ∑ x ∈ B,
      (ZMod.stdAddChar (((q ^ (b - k) : ℕ) : ZMod (q ^ b))))
        ^ (proj x).val = 0) :
    q ^ L.card ∣ B.card := by
  classical
  haveI : Fact q.Prime := ⟨hq⟩
  set P : ℤ[X] := ∑ x ∈ B, X ^ (proj x).val with hPdef
  -- each cyclotomic divides `P` over `ℚ`
  have hdvd_rat : ∀ k ∈ L, cyclotomic (q ^ k) ℚ
      ∣ P.map (Int.castRingHom ℚ) := by
    intro k hk
    obtain ⟨hk1, hkb⟩ := hL k hk
    have hprim := isPrimitiveRoot_stdAddChar_pow hq.two_le hkb
    haveI : NeZero (((q ^ k : ℕ) : ℂ)) :=
      ⟨by exact_mod_cast pow_ne_zero k hq.ne_zero⟩
    have hmin : cyclotomic (q ^ k) ℚ
        = minpoly ℚ (ZMod.stdAddChar
            (((q ^ (b - k) : ℕ) : ZMod (q ^ b)))) :=
      hprim.minpoly_eq_cyclotomic_of_irreducible
        (cyclotomic.irreducible_rat (pow_pos hq.pos k))
    rw [hmin]
    apply minpoly.dvd
    have haeval : Polynomial.aeval
          (ZMod.stdAddChar (((q ^ (b - k) : ℕ) : ZMod (q ^ b))))
          (P.map (Int.castRingHom ℚ))
        = ∑ x ∈ B, (ZMod.stdAddChar
            (((q ^ (b - k) : ℕ) : ZMod (q ^ b))))
            ^ (proj x).val := by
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
  -- evaluate at `1`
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


/-- **Exact reflected profile**: a CM set with reflected profile
and the CM cardinal has no extra pure zero level on either axis
(cyclotomic counting, `pow_dvd_card_of_pureZero_sums`). -/
theorem exactPureProfile2_refl {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {I J : Finset ℕ} (hI : I ⊆ Finset.Icc 1 b)
    (hJ : J ⊆ Finset.Icc 1 c)
    {B : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (hCM : CMProfile2 B (reflSel b I) (reflSel c J))
    (hBcard : B.card = q ^ I.card * r ^ J.card) :
    ExactPureProfile2 B (reflSel b I) (reflSel c J) := by
  classical
  have hpow2 : ∀ {p k : ℕ}, p.Prime → 1 ≤ k → 2 ≤ p ^ k := by
    intro p k hp hk
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [pow_succ]
    have h1 : 1 ≤ p ^ t := Nat.one_le_pow t p hp.one_le
    nlinarith [hp.two_le]
  -- pure zero from CM at reflected levels
  have hPureQ : ∀ k ∈ reflSel b I, PureZeroQ B k := by
    intro k hk ξ hξ2 hξord
    have hkIcc := reflSel_subset_Icc hI hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hkIcc).1
    apply hCM.2.2.2 ξ _ (Or.inr ⟨k, hk, hξord⟩) (Or.inl ?_)
    · intro hξ
      have h1 : ξ.1 = 0 := by
        have := congrArg Prod.fst hξ
        simpa using this
      rw [h1] at hξord
      simp at hξord
      have := hpow2 hq hk1
      omega
    · rw [hξ2]; simp
  have hPureR : ∀ k ∈ reflSel c J, PureZeroR B k := by
    intro k hk ξ hξ1 hξord
    have hkIcc := reflSel_subset_Icc hJ hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hkIcc).1
    apply hCM.2.2.2 ξ _ (Or.inl ?_) (Or.inr ⟨k, hk, hξord⟩)
    · intro hξ
      have h2 : ξ.2 = 0 := by
        have := congrArg Prod.snd hξ
        simpa using this
      rw [h2] at hξord
      simp at hξord
      have := hpow2 hr hk1
      omega
    · rw [hξ1]; simp
  -- pure-zero sum form, q-axis
  have hsumQ : ∀ k : ℕ, k ≤ b → PureZeroQ B k →
      ∑ x ∈ B, (ZMod.stdAddChar
          (((q ^ (b - k) : ℕ) : ZMod (q ^ b)))) ^ x.1.val = 0 := by
    intro k hkb hP
    have h := hP (((q ^ (b - k) : ℕ) : ZMod (q ^ b)), 0) rfl
      (addOrderOf_pow_cast hq.two_le hkb)
    rw [fourier2] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro x _
    have hx1 : x.1 = ((x.1.val : ℕ) : ZMod (q ^ b)) := by
      rw [ZMod.natCast_val, ZMod.cast_id]
    show (ZMod.stdAddChar _) ^ x.1.val = char2 x _
    have hchar : char2 x (((q ^ (b - k) : ℕ) : ZMod (q ^ b)), 0)
        = ZMod.stdAddChar
          (x.1 * ((q ^ (b - k) : ℕ) : ZMod (q ^ b))) := by
      simp [char2]
    rw [hchar, ← AddChar.map_nsmul_eq_pow]
    congr 1
    rw [nsmul_eq_mul]
    conv_rhs => rw [hx1]
  have hsumR : ∀ k : ℕ, k ≤ c → PureZeroR B k →
      ∑ x ∈ B, (ZMod.stdAddChar
          (((r ^ (c - k) : ℕ) : ZMod (r ^ c)))) ^ x.2.val = 0 := by
    intro k hkc hP
    have h := hP (0, ((r ^ (c - k) : ℕ) : ZMod (r ^ c))) rfl
      (addOrderOf_pow_cast hr.two_le hkc)
    rw [fourier2] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro x _
    have hx2 : x.2 = ((x.2.val : ℕ) : ZMod (r ^ c)) := by
      rw [ZMod.natCast_val, ZMod.cast_id]
    show (ZMod.stdAddChar _) ^ x.2.val = char2 x _
    have hchar : char2 x (0, ((r ^ (c - k) : ℕ) : ZMod (r ^ c)))
        = ZMod.stdAddChar
          (x.2 * ((r ^ (c - k) : ℕ) : ZMod (r ^ c))) := by
      simp [char2]
    rw [hchar, ← AddChar.map_nsmul_eq_pow]
    congr 1
    rw [nsmul_eq_mul]
    conv_rhs => rw [hx2]
  -- no extra pure zero level, q-axis
  have keyQ : ∀ i : ℕ, 1 ≤ i → i ≤ b → i ∉ reflSel b I →
      ¬ PureZeroQ B i := by
    intro i hi1 hib hi hP
    have hdvd := pow_dvd_card_of_pureZero_sums hq
      (B := B) (proj := Prod.fst) (L := insert i (reflSel b I))
      (by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact ⟨hi1, hib⟩
        · have := reflSel_subset_Icc hI hk
          exact ⟨(Finset.mem_Icc.mp this).1,
            (Finset.mem_Icc.mp this).2⟩)
      (by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact hsumQ k hib hP
        · have hkb : k ≤ b :=
            (Finset.mem_Icc.mp (reflSel_subset_Icc hI hk)).2
          exact hsumQ k hkb (hPureQ k hk))
    rw [Finset.card_insert_of_notMem hi, card_reflSel hI,
      hBcard, pow_succ] at hdvd
    have hqdvd : q ∣ r ^ J.card :=
      (Nat.mul_dvd_mul_iff_left (pow_pos hq.pos I.card)).mp hdvd
    by_cases hJc : J.card = 0
    · rw [hJc] at hqdvd
      simp at hqdvd
      have hq2 := hq.two_le
      omega
    · haveI : NeZero J.card := ⟨hJc⟩
      exact hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp
        (hq.dvd_of_dvd_pow hqdvd))
  have keyR : ∀ j : ℕ, 1 ≤ j → j ≤ c → j ∉ reflSel c J →
      ¬ PureZeroR B j := by
    intro j hj1 hjc hj hP
    have hdvd := pow_dvd_card_of_pureZero_sums hr
      (B := B) (proj := Prod.snd) (L := insert j (reflSel c J))
      (by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact ⟨hj1, hjc⟩
        · have := reflSel_subset_Icc hJ hk
          exact ⟨(Finset.mem_Icc.mp this).1,
            (Finset.mem_Icc.mp this).2⟩)
      (by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact hsumR k hjc hP
        · have hkc : k ≤ c :=
            (Finset.mem_Icc.mp (reflSel_subset_Icc hJ hk)).2
          exact hsumR k hkc (hPureR k hk))
    rw [Finset.card_insert_of_notMem hj, card_reflSel hJ,
      hBcard, pow_succ, mul_comm (q ^ I.card)] at hdvd
    have hrdvd : r ∣ q ^ I.card :=
      (Nat.mul_dvd_mul_iff_left (pow_pos hr.pos J.card)).mp hdvd
    by_cases hIc : I.card = 0
    · rw [hIc] at hrdvd
      simp at hrdvd
      have hr2 := hr.two_le
      omega
    · haveI : NeZero I.card := ⟨hIc⟩
      exact hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp
        (hr.dvd_of_dvd_pow hrdvd)).symm
  constructor
  · intro i hi1 hib
    constructor
    · intro hP
      by_contra hi
      exact keyQ i hi1 hib hi hP
    · intro hi
      exact hPureQ i hi
  · intro j hj1 hjc
    constructor
    · intro hP
      by_contra hj
      exact keyR j hj1 hjc hj hP
    · intro hj
      exact hPureR j hj

/-- **Tiling from the mate difference OR** (paper §5 step 6,
tiling half): a set of CM cardinal whose nonzero differences
have a marked order on some axis tiles with the canonical
common box. -/
theorem tilesWith_commonBox_of_OR {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime)
    {I J : Finset ℕ} (hI : I ⊆ Finset.Icc 1 b)
    (hJ : J ⊆ Finset.Icc 1 c)
    {B : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (hBcard : B.card = q ^ I.card * r ^ J.card)
    (hOR : ∀ x ∈ B, ∀ x' ∈ B, x ≠ x' →
      (∃ i ∈ I, addOrderOf (x'.1 - x.1) = q ^ i)
        ∨ ∃ j ∈ J, addOrderOf (x'.2 - x.2) = r ^ j) :
    Paqbr82D2.TilesWith B (commonBox q r b c I J) := by
  classical
  apply Paqbr82D2.tilesWith_of_injective_card
  · intro p p' h
    dsimp only at h
    by_cases hb : p.1.val = p'.1.val
    · have hd : p.2.val = p'.2.val := by
        rw [hb] at h
        exact add_left_cancel h
      exact Prod.ext (Subtype.ext hb) (Subtype.ext hd)
    · exfalso
      have hdmem : p.2.val.1
          ∈ axisBox q b (Finset.Icc 1 b \ reflSel b I)
          ∧ p.2.val.2
            ∈ axisBox r c (Finset.Icc 1 c \ reflSel c J) :=
        Finset.mem_product.mp p.2.2
      have hdmem' : p'.2.val.1
          ∈ axisBox q b (Finset.Icc 1 b \ reflSel b I)
          ∧ p'.2.val.2
            ∈ axisBox r c (Finset.Icc 1 c \ reflSel c J) :=
        Finset.mem_product.mp p'.2.2
      rcases hOR p.1.val p.1.2 p'.1.val p'.1.2 hb with
        ⟨i, hiI, hord⟩ | ⟨j, hjJ, hord⟩
      · have hiIcc := hI hiI
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hiIcc).1
        have hib : i ≤ b := (Finset.mem_Icc.mp hiIcc).2
        have he : b - i + 1 ∉ Finset.Icc 1 b \ reflSel b I := by
          simp only [Finset.mem_sdiff, not_and]
          intro _
          refine not_not_intro ?_
          show b - i + 1 ∈ reflSel b I
          rw [reflSel]
          exact Finset.mem_image.mpr
            ⟨i, hiI, by omega⟩
        have hne := axisBox_diff_order_ne hq.two_le hi1 hib
          Finset.sdiff_subset he hdmem.1 hdmem'.1
        apply hne
        have h1 : p.1.val.1 + p.2.val.1
            = p'.1.val.1 + p'.2.val.1 := by
          have := congrArg Prod.fst h
          simpa using this
        have hdiff : p'.2.val.1 - p.2.val.1
            = p.1.val.1 - p'.1.val.1 := by
          linear_combination -h1
        rw [hdiff, ← neg_sub, addOrderOf_neg, hord]
      · have hjJcc := hJ hjJ
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hjJcc).1
        have hjc : j ≤ c := (Finset.mem_Icc.mp hjJcc).2
        have he : c - j + 1 ∉ Finset.Icc 1 c \ reflSel c J := by
          simp only [Finset.mem_sdiff, not_and]
          intro _
          refine not_not_intro ?_
          show c - j + 1 ∈ reflSel c J
          rw [reflSel]
          exact Finset.mem_image.mpr
            ⟨j, hjJ, by omega⟩
        have hne := axisBox_diff_order_ne hr.two_le hj1 hjc
          Finset.sdiff_subset he hdmem.2 hdmem'.2
        apply hne
        have h2 : p.1.val.2 + p.2.val.2
            = p'.1.val.2 + p'.2.val.2 := by
          have := congrArg Prod.snd h
          simpa using this
        have hdiff : p'.2.val.2 - p.2.val.2
            = p.1.val.2 - p'.1.val.2 := by
          linear_combination -h2
        rw [hdiff, ← neg_sub, addOrderOf_neg, hord]
  · rw [hBcard, card_commonBox hq.one_le hr.one_le hI hJ,
      Fintype.card_prod, ZMod.card, ZMod.card]
    apply card_mul_compl_two_axis
    · have := Finset.card_le_card hI
      simpa using this
    · have := Finset.card_le_card hJ
      simpa using this

/-- **P4 common complement, modulo the mate difference OR**
(paper §5 step 6 assembled): from a CM shore `A` with lists
`IA, JA`, one complement `commonBox IA JA` and the reflected
profile serve *every* genuine mate `B` satisfying the OR.
The OR is paper §5 steps 1–5 (no mixed zero with both
component orders unmarked); it is the single explicit
remaining hypothesis, stated verbatim, not a supply `Prop`.
Conclusion is exactly the `hP4` hypothesis shape of
`Paqbr83C3.p6_forward_of_fixed_mate`. -/
theorem hP4_of_OR {q r b c : ℕ} [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) :
    ∀ (A : Finset (ZMod (q ^ b) × ZMod (r ^ c))) (IA JA : Finset ℕ),
      CMProfile2 A IA JA →
      (∀ B : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
        SpectralPair2 A B →
        ∀ x ∈ B, ∀ x' ∈ B, x ≠ x' →
          (∃ i ∈ IA, addOrderOf (x'.1 - x.1) = q ^ i)
            ∨ ∃ j ∈ JA, addOrderOf (x'.2 - x.2) = r ^ j) →
      ∃ D IB JB, ∀ B : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
        SpectralPair2 A B → Paqbr82D2.TilesWith B D
          ∧ CMProfile2 B IB JB ∧ ExactPureProfile2 B IB JB := by
  intro A IA JA hA hOR
  obtain ⟨hIA, hJA, hAcard, -⟩ := hA
  refine ⟨commonBox q r b c IA JA, reflSel b IA, reflSel c JA,
    fun B hspec => ?_⟩
  have hBcard : B.card = q ^ IA.card * r ^ JA.card := by
    rw [← hspec.1, hAcard]
  have hTile := tilesWith_commonBox_of_OR hq hr hIA hJA hBcard
    (hOR B hspec)
  have hCM := cmProfile2_refl_of_tilesWith_commonBox hq hr
    hIA hJA hBcard hTile
  exact ⟨hTile, hCM,
    exactPureProfile2_refl hq hr hqr hIA hJA hCM hBcard⟩

/-- **P6 forward composed with P4-from-OR**: the conclusion of
`Paqbr83C3.p6_forward_of_fixed_mate` from chart spectral pairs,
the two-primary spectral→tile endpoint, tiling→CM necessity,
and the mate difference OR for every CM shore (paper §5
steps 1–5, explicit).  Adds `q ≠ r` (paper §5: distinct
primes), which exactness of the reflected profile needs. -/
theorem p6_forward_of_OR {s q r b c : ℕ} [NeZero s]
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
    (hOR : ∀ (A : Finset (ZMod (q ^ b) × ZMod (r ^ c)))
        (IA JA : Finset ℕ), CMProfile2 A IA JA →
      ∀ B : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
        SpectralPair2 A B →
        ∀ x ∈ B, ∀ x' ∈ B, x ≠ x' →
          (∃ i ∈ IA, addOrderOf (x'.1 - x.1) = q ^ i)
            ∨ ∃ j ∈ JA, addOrderOf (x'.2 - x.2) = r ^ j) :
    ∃ D I J D' I' J',
      Paqbr82D2.TilesWith X (Paqbr82D2.zeroSlice D) ∧
      CMProfile3 X {1} I J ∧
      Paqbr82D2.TilesWith Y (Paqbr82D2.zeroSlice D') ∧
      CMProfile3 Y {1} I' J' ∧
      (∀ l : ZMod s, ExactPureProfile2 (chartOf X l) I J) ∧
      (∀ j : ZMod s, ExactPureProfile2 (chartOf Y j) I' J') ∧
      ∃ m : ℕ, 0 < m ∧ ¬ s ∣ m ∧ X.card = s * m ∧ Y.card = s * m :=
  p6_forward_of_fixed_mate hs hq hr hsq hsr hspec hTwoPrimary
    hTileCM (fun A IA JA hA =>
      hP4_of_OR hq hr hqr A IA JA hA (hOR A IA JA hA))

/-! ## Regression examples (genuine application) -/

/-- `commonBox 2 5 1 1 ∅ ∅` has cardinal `2 * 5 = 10`. -/
example : (commonBox 2 5 1 1 ∅ ∅).card = 10 := by
  rw [card_commonBox (by norm_num) (by norm_num) (by simp) (by simp)]
  norm_num

/-- `hP4_of_OR` genuinely applied at the singleton CM shore
`{(0,0)} ⊆ ZMod 2 × ZMod 5` (OR vacuous: every mate is a
singleton), giving a common complement, reflected CM and exact
profile for the singleton mate. -/
example [NeZero (2 ^ 1)] [NeZero (5 ^ 1)] :
    ∃ (D : Finset (ZMod (2 ^ 1) × ZMod (5 ^ 1))) (IB JB : Finset ℕ),
    Paqbr82D2.TilesWith
        ({(0, 0)} : Finset (ZMod (2 ^ 1) × ZMod (5 ^ 1))) D
      ∧ CMProfile2
        ({(0, 0)} : Finset (ZMod (2 ^ 1) × ZMod (5 ^ 1))) IB JB
      ∧ ExactPureProfile2
        ({(0, 0)} : Finset (ZMod (2 ^ 1) × ZMod (5 ^ 1))) IB JB := by
  haveI : NeZero (2 ^ 1) := ⟨by norm_num⟩
  haveI : NeZero (5 ^ 1) := ⟨by norm_num⟩
  obtain ⟨D, IB, JB, h⟩ := hP4_of_OR (q := 2) (r := 5) (b := 1)
    (c := 1) (by norm_num) (by norm_num) (by norm_num)
    {(0, 0)} ∅ ∅ example_cmProfile2_singleton
    (by
      intro B hspec x hx x' hx' hne
      exfalso
      have hcard : B.card = 1 := by
        have := hspec.1
        simpa using this.symm
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard
      rw [hy] at hx hx'
      simp only [Finset.mem_singleton] at hx hx'
      exact hne (hx.trans hx'.symm))
  obtain ⟨hTile, hCM, hExact⟩ :=
    h {(0, 0)} example_spectralPair2_singleton
  exact ⟨D, IB, JB, hTile, hCM, hExact⟩

#check @card_commonBox
#check @fourier2_commonBox_ne_zero
#check @cmProfile2_refl_of_tilesWith_commonBox
#check @pow_dvd_card_of_pureZero_sums
#check @exactPureProfile2_refl
#check @tilesWith_commonBox_of_OR
#check @hP4_of_OR
#check @p6_forward_of_OR

#print axioms card_axisBox
#print axioms axisBox_val_mod
#print axioms axisBox_diff_order_ne
#print axioms axisBox_fourier_ne_zero
#print axioms fourier2_commonBox_ne_zero
#print axioms fourier2_mul_eq_zero_of_tilesWith
#print axioms cmProfile2_refl_of_tilesWith_commonBox
#print axioms isPrimitiveRoot_stdAddChar_pow
#print axioms cyclotomic_prime_pow_prod_dvd
#print axioms pow_dvd_card_of_pureZero_sums
#print axioms exactPureProfile2_refl
#print axioms tilesWith_commonBox_of_OR
#print axioms hP4_of_OR
#print axioms p6_forward_of_OR

end Paqbr84C2
