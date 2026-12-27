module

public import Mathlib
public import PaqBRC.PaqbrBatch85D2

@[expose] public section

/-!
# Batch86 C1: Song–Wang two-primary spectral⇒tile,
# minimal-counterexample framework

Dispatch: batch86 §C.  Paper `PAQBR-main.md` cites Song–Wang
(arXiv:2611.38476v1) as reference [2] for the ordinary two-primary
endpoint `hTwoPrimary`; it contains no proof of it.  Batch84C1
proved (1.1) difference zeros, pure-level child equidistribution
and `q ∣ |X|`, the P2 rank bound; Batch85D2 proved Galois unit
invariance and the mixed-level additive rectangle.  This file
formalises the next structural step: the minimal-counterexample
framework (Malikiosis/Song–Wang §1.2 shape) on the literal
`Paqbr83C3.SpectralPair2` / `Paqbr82D2.TilesWith` definitions,
arbitrary exponents, either prime may be `2`, both shores, with
NO cardinal-divisibility assumption.

## Headline correction (proved below)

The literal `hTwoPrimary` hypothesis shape consumed by
`Paqbr85D3.twoPrimaryCM_of_endpoints85D3` /
`paqbr_cyclic_iff_conditional85D3`,

  ∀ A B, SpectralPair2 A B →
    (∃ D, TilesWith A D) ∧ ∃ D, TilesWith B D,

is **false as stated**: `A = B = ∅` is a spectral pair (equal
cards, vacuous orthogonality) but `∅` tiles nothing
(`not_hTwoPrimary_literal86C1`).  Hence every conditional top
consuming that shape is vacuous until a nonempty hypothesis is
added.  The correct endpoint goal is the nonempty form; all
consumers in the PAQBR assembly apply it to nonempty charts, so
adding `A.Nonempty` (equivalently `0 < A.card`) is the exact fix.
This file works with the nonempty form throughout and does not
assume it.

## What is proved here (unconditional, no supply Prop)

* Translation invariance of `SpectralPair2` in each shore
  separately and of tiling existence; normalisation of a nonempty
  spectral pair to `0 ∈ X`, `0 ∈ Y` preserving cards and both
  shores' tiling status (Song–Wang §1.2(i) normalisation).
* Base cases: empty never tiles; card `1` tiles both shores;
  card `q^b * r^c` (full) tiles both shores.
* Minimal counterexample: if some nonempty spectral pair (some
  exponents `b c`, fixed distinct primes `q r` incl. `2`) fails to
  tile on a shore, there is one with `b + c` minimal, normalised
  `0 ∈ X ∩ Y`, `2 ≤ |X| < q^b * r^c`, such that every nonempty
  spectral pair with smaller exponent sum tiles on both shores.
* Level representation: every nonzero `a : ZMod (q^b)` is
  `q^(b-s) * u`, `1 ≤ s ≤ b`, `u` prime to `q` (exact pure level).
* Pure/mixed dichotomy for a normalised pair: either a pure
  difference exists on a shore — forcing child-count
  equidistribution, sibling occupancy and `q ∣ |X|` resp.
  `r ∣ |X|` (84C1) — or every nonzero point of both shores is
  mixed, and each such point forces the additive child rectangle
  (85D2) on the opposite shore at its exact levels.  This is the
  remaining shape after pure-layer peeling.

## Residual (exact, NOT assumed)

The nonempty Song–Wang endpoint itself remains open: from the
minimal-counterexample shape above one still needs the
Song–Wang/Malikiosis structural exclusion (their §§2–5:
Lemma 2.2 coset/order, 2.3 channel splitting, 2.4 induction,
2.5 fixed-row saturation, 3.1–3.2 block/diagonal phase, §4
Lam–Leung cycles/periodicity, §5.1 proportion denominator) to
derive a contradiction / an actual complement.  No circular
Song–Wang hypothesis is introduced; the endpoint appears only
as the explicit conclusion whose failure is analysed.
-/

namespace Paqbr86C1

open Finset

/-! ## Character additivity and translation invariance -/

theorem char2_add_left86C1 {m n : ℕ} [NeZero m] [NeZero n]
    (x t y : ZMod m × ZMod n) :
    Paqbr83C3.char2 (x + t) y
      = Paqbr83C3.char2 x y * Paqbr83C3.char2 t y := by
  unfold Paqbr83C3.char2
  simp only [Prod.fst_add, Prod.snd_add, add_mul,
    AddChar.map_add_eq_mul]
  ring

theorem char2_add_right86C1 {m n : ℕ} [NeZero m] [NeZero n]
    (x y t : ZMod m × ZMod n) :
    Paqbr83C3.char2 x (y + t)
      = Paqbr83C3.char2 x y * Paqbr83C3.char2 x t := by
  rw [Paqbr83C3.char2_comm, char2_add_left86C1,
    Paqbr83C3.char2_comm y x, Paqbr83C3.char2_comm t x]

theorem star_mul_self_char2_86C1 {m n : ℕ} [NeZero m] [NeZero n]
    (x y : ZMod m × ZMod n) :
    star (Paqbr83C3.char2 x y) * Paqbr83C3.char2 x y = 1 := by
  unfold Paqbr83C3.char2
  rw [star_mul, Paqbr84C1.star_stdAddChar,
    Paqbr84C1.star_stdAddChar,
    ← AddChar.map_neg_eq_inv, ← AddChar.map_neg_eq_inv]
  have h1 : ZMod.stdAddChar (-(x.1 * y.1))
      * ZMod.stdAddChar (x.1 * y.1) = 1 := by
    rw [← AddChar.map_add_eq_mul, neg_add_cancel,
      AddChar.map_zero_eq_one]
  have h2 : ZMod.stdAddChar (-(x.2 * y.2))
      * ZMod.stdAddChar (x.2 * y.2) = 1 := by
    rw [← AddChar.map_add_eq_mul, neg_add_cancel,
      AddChar.map_zero_eq_one]
  calc ZMod.stdAddChar (-(x.2 * y.2))
          * ZMod.stdAddChar (-(x.1 * y.1))
        * (ZMod.stdAddChar (x.1 * y.1)
          * ZMod.stdAddChar (x.2 * y.2))
      = (ZMod.stdAddChar (-(x.1 * y.1))
          * ZMod.stdAddChar (x.1 * y.1))
        * (ZMod.stdAddChar (-(x.2 * y.2))
          * ZMod.stdAddChar (x.2 * y.2)) := by ring
    _ = 1 := by rw [h1, h2, mul_one]

/-- Translating the point shore preserves the spectral pair. -/
theorem spectralPair2_translate_left86C1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    {X Y : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr83C3.SpectralPair2 X Y)
    (t : ZMod (q ^ b) × ZMod (r ^ c)) :
    Paqbr83C3.SpectralPair2 (X.image (· + t)) Y := by
  classical
  have hinj : Function.Injective (· + t :
      ZMod (q ^ b) × ZMod (r ^ c) → ZMod (q ^ b) × ZMod (r ^ c)) :=
    fun a a' haa => by
      have := congrArg (· - t) haa
      simpa using this
  refine ⟨by rw [Finset.card_image_of_injective _ hinj]; exact h.1,
    ?_, ?_⟩
  · intro y hy z hz hyz
    rw [Finset.sum_image (fun a _ a' _ haa => hinj haa)]
    have hterm : ∀ x : ZMod (q ^ b) × ZMod (r ^ c),
        star (Paqbr83C3.char2 (x + t) y)
            * Paqbr83C3.char2 (x + t) z
          = (star (Paqbr83C3.char2 t y) * Paqbr83C3.char2 t z)
            * (star (Paqbr83C3.char2 x y)
              * Paqbr83C3.char2 x z) := by
      intro x
      rw [char2_add_left86C1, char2_add_left86C1, star_mul]
      ring
    rw [Finset.sum_congr rfl (fun x _ => hterm x),
      ← Finset.mul_sum, h.2.1 y hy z hz hyz, mul_zero]
  · intro w hw w' hw' hww'
    rw [Finset.mem_image] at hw hw'
    obtain ⟨x, hx, rfl⟩ := hw
    obtain ⟨x', hx', rfl⟩ := hw'
    have hxx' : x ≠ x' := fun he => hww' (by rw [he])
    have hterm : ∀ y : ZMod (q ^ b) × ZMod (r ^ c),
        star (Paqbr83C3.char2 (x + t) y)
            * Paqbr83C3.char2 (x' + t) y
          = star (Paqbr83C3.char2 x y)
            * Paqbr83C3.char2 x' y := by
      intro y
      rw [char2_add_left86C1, char2_add_left86C1, star_mul]
      calc star (Paqbr83C3.char2 t y)
              * star (Paqbr83C3.char2 x y)
            * (Paqbr83C3.char2 x' y * Paqbr83C3.char2 t y)
          = (star (Paqbr83C3.char2 x y)
              * Paqbr83C3.char2 x' y)
            * (star (Paqbr83C3.char2 t y)
              * Paqbr83C3.char2 t y) := by ring
        _ = star (Paqbr83C3.char2 x y)
              * Paqbr83C3.char2 x' y := by
            rw [star_mul_self_char2_86C1, mul_one]
    rw [Finset.sum_congr rfl (fun y _ => hterm y)]
    exact h.2.2 x hx x' hx' hxx'

/-- Translating the spectrum shore preserves the spectral pair
(via symmetry). -/
theorem spectralPair2_translate_right86C1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    {X Y : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr83C3.SpectralPair2 X Y)
    (t : ZMod (q ^ b) × ZMod (r ^ c)) :
    Paqbr83C3.SpectralPair2 X (Y.image (· + t)) :=
  (spectralPair2_translate_left86C1 h.symm t).symm

/-- Moving a translation from the first tiling shore to the
complement: `(X + t) ⊕ D = G` gives `X ⊕ (D + t) = G`. -/
theorem tilesWith_translate_image86C1 {G : Type*}
    [AddCommGroup G] [DecidableEq G]
    {X D : Finset G} (t : G)
    (h : Paqbr82D2.TilesWith (X.image (· + t)) D) :
    Paqbr82D2.TilesWith X (D.image (· + t)) := by
  classical
  intro z
  obtain ⟨⟨w, d⟩, hw, huniq⟩ := h z
  obtain ⟨x, hx, hxw⟩ := Finset.mem_image.mp w.2
  have hwval : w.val = x + t := hxw.symm
  rw [hwval] at hw
  refine ⟨⟨⟨x, hx⟩, ⟨d.val + t,
    Finset.mem_image.mpr ⟨d.val, d.2, rfl⟩⟩⟩, ?_, ?_⟩
  · show x + (d.val + t) = z
    rw [← hw, add_assoc, add_comm d.val t, ← add_assoc]
  · rintro ⟨⟨x', hx'⟩, ⟨e, he⟩⟩ heq
    rw [Finset.mem_image] at he
    obtain ⟨d', hd', rfl⟩ := he
    have hpair := huniq ⟨⟨x' + t,
      Finset.mem_image.mpr ⟨x', hx', rfl⟩⟩, ⟨d', hd'⟩⟩ (by
      show x' + t + d' = z
      rw [← heq, add_assoc, add_comm t d'])
    have h1 : x' + t = x + t := by
      have := congrArg (fun a : (X.image (· + t)) × D => a.1.val)
        hpair
      simpa [hwval] using this
    have h2 : d' = d.val := by
      have := congrArg (fun a : (X.image (· + t)) × D => a.2.val)
        hpair
      simpa using this
    have hxeq : x' = x := by
      have := congrArg (· - t) h1
      simpa using this
    apply Prod.ext <;> apply Subtype.ext <;> simp [hxeq, h2]

/-- Tiling existence is translation invariant. -/
theorem exists_tilesWith_translate_iff86C1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (X : Finset (ZMod (q ^ b) × ZMod (r ^ c)))
    (t : ZMod (q ^ b) × ZMod (r ^ c)) :
    (∃ D, Paqbr82D2.TilesWith (X.image (· + t)) D)
      ↔ ∃ D, Paqbr82D2.TilesWith X D := by
  classical
  constructor
  · rintro ⟨D, hD⟩
    exact ⟨D.image (· + t), tilesWith_translate_image86C1 t hD⟩
  · rintro ⟨D, hD⟩
    refine ⟨D.image (· + (-t)), ?_⟩
    have hXX : (X.image (· + t)).image (· + (-t)) = X := by
      rw [Finset.image_image]
      have hcomp : (· + (-t)) ∘ (· + t) = id := by
        funext a; simp
      rw [hcomp, Finset.image_id]
    have h := tilesWith_translate_image86C1 (X := X.image (· + t))
      (D := D) (-t) (by rwa [hXX])
    exact h

/-! ## Normalisation `0 ∈ X`, `0 ∈ Y` (Song–Wang §1.2(i)) -/

theorem card_translate86C1 {G : Type*} [AddCommGroup G]
    [DecidableEq G] (X : Finset G) (t : G) :
    (X.image (· + t)).card = X.card := by
  apply Finset.card_image_of_injective
  intro a a' haa
  have := congrArg (· - t) haa
  simpa using this

/-- **Normalisation**: a nonempty spectral pair can be translated
in each shore separately to one with `0 ∈ X'`, `0 ∈ Y'`, same
cards, and identical tiling status on both shores.  Hence a
minimal counterexample may be assumed normalised. -/
theorem exists_normalised_spectralPair2_86C1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    {X Y : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr83C3.SpectralPair2 X Y)
    (hX : X.Nonempty) (hY : Y.Nonempty) :
    ∃ X' Y' : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      Paqbr83C3.SpectralPair2 X' Y' ∧ (0 : ZMod (q ^ b) × ZMod (r ^ c)) ∈ X'
        ∧ (0 : ZMod (q ^ b) × ZMod (r ^ c)) ∈ Y'
        ∧ X'.card = X.card ∧ Y'.card = Y.card
        ∧ ((∃ D, Paqbr82D2.TilesWith X' D)
            ↔ ∃ D, Paqbr82D2.TilesWith X D)
        ∧ ((∃ D, Paqbr82D2.TilesWith Y' D)
            ↔ ∃ D, Paqbr82D2.TilesWith Y D) := by
  classical
  obtain ⟨x0, hx0⟩ := hX
  obtain ⟨y0, hy0⟩ := hY
  refine ⟨X.image (· + (-x0)), Y.image (· + (-y0)),
    spectralPair2_translate_right86C1
      (spectralPair2_translate_left86C1 h (-x0)) (-y0),
    Finset.mem_image.mpr ⟨x0, hx0, by simp⟩,
    Finset.mem_image.mpr ⟨y0, hy0, by simp⟩,
    card_translate86C1 X (-x0), card_translate86C1 Y (-y0),
    exists_tilesWith_translate_iff86C1 X (-x0),
    exists_tilesWith_translate_iff86C1 Y (-y0)⟩

/-! ## Base cases and the empty-set correction -/

/-- The empty set tiles nothing. -/
theorem not_exists_tilesWith_empty86C1 {G : Type*}
    [AddCommGroup G] [DecidableEq G] :
    ¬ ∃ D : Finset G, Paqbr82D2.TilesWith (∅ : Finset G) D := by
  rintro ⟨D, hD⟩
  obtain ⟨⟨w, d⟩, -, -⟩ := hD 0
  exact absurd w.2 (Finset.notMem_empty _)

/-- `∅, ∅` is a spectral pair in the literal `SpectralPair2`
sense (equal cards, vacuous orthogonality). -/
theorem spectralPair2_empty_empty86C1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)] :
    Paqbr83C3.SpectralPair2
      (∅ : Finset (ZMod (q ^ b) × ZMod (r ^ c))) ∅ := by
  refine ⟨rfl, ?_, ?_⟩ <;> intro y hy <;> simp at hy

/-- **The literal `hTwoPrimary` shape is false.**  Without a
nonempty hypothesis, `∀ A B, SpectralPair2 A B → tiles both`
fails at `A = B = ∅`, for every `q r b c` (in particular distinct
primes including `2`, arbitrary exponents).  Any conditional top
consuming this shape is vacuous until `A.Nonempty` is added; the
nonempty form is the true Song–Wang endpoint goal. -/
theorem not_hTwoPrimary_literal86C1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)] :
    ¬ ∀ A B : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
        Paqbr83C3.SpectralPair2 A B →
        (∃ D, Paqbr82D2.TilesWith A D)
          ∧ ∃ D, Paqbr82D2.TilesWith B D := by
  intro h
  obtain ⟨hA, -⟩ := h ∅ ∅ spectralPair2_empty_empty86C1
  exact not_exists_tilesWith_empty86C1 hA

/-- A singleton tiles with the whole group. -/
theorem tilesWith_singleton_univ86C1 {G : Type*}
    [AddCommGroup G] [DecidableEq G] [Fintype G] (x : G) :
    Paqbr82D2.TilesWith ({x} : Finset G) Finset.univ := by
  intro z
  refine ⟨⟨⟨x, by simp⟩, ⟨z - x, Finset.mem_univ _⟩⟩, by simp, ?_⟩
  intro y hsum
  have ha : y.1.val = x := by
    have hmem := y.1.2
    simp only [Finset.mem_singleton] at hmem
    exact hmem
  have hd_eq : y.2.val = z - x :=
    eq_sub_iff_add_eq.mpr (by
      rw [add_comm]; simpa [ha] using hsum)
  apply Prod.ext <;> apply Subtype.ext
  · exact ha
  · exact hd_eq

/-- The whole group tiles with `{0}`. -/
theorem tilesWith_univ_singleton86C1 {G : Type*}
    [AddCommGroup G] [DecidableEq G] [Fintype G] :
    Paqbr82D2.TilesWith (Finset.univ : Finset G) {0} := by
  intro z
  refine ⟨⟨⟨z, Finset.mem_univ _⟩, ⟨0, by simp⟩⟩, by simp, ?_⟩
  intro y hsum
  have hd : y.2.val = 0 := by
    have hmem := y.2.2
    simp only [Finset.mem_singleton] at hmem
    exact hmem
  have ha_eq : y.1.val = z := by simpa [hd] using hsum
  apply Prod.ext <;> apply Subtype.ext
  · exact ha_eq
  · exact hd

/-- Card `1` spectral pair tiles on both shores. -/
theorem tiles_both_of_card_eq_one86C1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    {X Y : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr83C3.SpectralPair2 X Y) (hcard : X.card = 1) :
    (∃ D, Paqbr82D2.TilesWith X D)
      ∧ ∃ D, Paqbr82D2.TilesWith Y D := by
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
  have hYcard : Y.card = 1 := by rw [← h.1]; simp
  obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hYcard
  exact ⟨⟨Finset.univ, tilesWith_singleton_univ86C1 x⟩,
    ⟨Finset.univ, tilesWith_singleton_univ86C1 y⟩⟩

/-- Full-card spectral pair (`|X| = q^b * r^c`) tiles on both
shores. -/
theorem tiles_both_of_card_eq_full86C1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    {X Y : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr83C3.SpectralPair2 X Y)
    (hcard : X.card = q ^ b * r ^ c) :
    (∃ D, Paqbr82D2.TilesWith X D)
      ∧ ∃ D, Paqbr82D2.TilesWith Y D := by
  have hfull : ∀ Z : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      Z.card = q ^ b * r ^ c → Z = Finset.univ := by
    intro Z hZ
    apply Finset.eq_univ_of_card
    rw [hZ, Fintype.card_prod, ZMod.card, ZMod.card]
  rw [hfull X hcard, hfull Y (by rw [← h.1]; exact hcard)]
  exact ⟨⟨{0}, tilesWith_univ_singleton86C1⟩,
    ⟨{0}, tilesWith_univ_singleton86C1⟩⟩


/-! ## Exact pure level of a nonzero coordinate -/

/-- Every nonzero `a : ZMod (q^b)` (`q` prime, possibly `2`) has
an exact pure level `1 ≤ s ≤ b` and unit part `u` prime to `q`
with `a = q^(b-s) * u`.  This is the frequency shape consumed by
84C1 equidistribution and 85D2 additive rectangles; no cardinal
divisibility is assumed. -/
theorem exists_level_repr86C1 {q b : ℕ} (hq : q.Prime)
    [NeZero (q ^ b)] {a : ZMod (q ^ b)} (ha : a ≠ 0) :
    ∃ s u : ℕ, 1 ≤ s ∧ s ≤ b ∧ Nat.Coprime u q
      ∧ a = ((q ^ (b - s) * u : ℕ) : ZMod (q ^ b)) := by
  have hv0 : a.val ≠ 0 := by
    intro hv
    apply ha
    rw [← ZMod.natCast_zmod_val a, hv]
    simp
  have hvlt : a.val < q ^ b := ZMod.val_lt a
  obtain ⟨k, u, hu_not_dvd, hv_eq⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd hv0 q hq.one_lt.ne'
  have hu_pos : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h, mul_zero] at hv_eq
      exact absurd hv_eq hv0
    · exact h
  have hqk_lt : q ^ k < q ^ b := by
    rw [hv_eq] at hvlt
    calc q ^ k = q ^ k * 1 := (mul_one _).symm
      _ ≤ q ^ k * u := by
          apply Nat.mul_le_mul_left
          exact hu_pos
      _ < q ^ b := hvlt
  have hkb : k < b := by
    by_contra hcon
    exact absurd hqk_lt (not_lt.mpr
      (Nat.pow_le_pow_right hq.pos (Nat.le_of_not_lt hcon)))
  refine ⟨b - k, u, by omega, by omega,
    ((Nat.Prime.coprime_iff_not_dvd hq).mpr hu_not_dvd).symm, ?_⟩
  have hbs : b - (b - k) = k := by omega
  rw [hbs, ← hv_eq, ZMod.natCast_zmod_val]

/-! ## Minimal counterexample (fixed primes, minimal `b + c`) -/

/-- **Minimal-counterexample framework.**  Fix distinct primes
`q r` (either may be `2`).  If some nonempty spectral pair, at
some exponents `b c`, fails to tile on at least one shore, then
there is such a pair with `b + c` minimal, normalised
`0 ∈ X ∩ Y`, with `2 ≤ |X| < q^b * r^c` (card `1` and full card
tile by the base cases; the rank bound caps the card), and every
nonempty spectral pair at strictly smaller exponent sum tiles on
both shores.  This is the induction skeleton into which the
Song–Wang structural steps (§§2–5) must feed; it assumes no
cardinal divisibility and no Song–Wang hypothesis. -/
theorem exists_minimal_counterexample86C1 {q r : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (hex : ∃ b c : ℕ, ∃ _ : NeZero (q ^ b),
      ∃ _ : NeZero (r ^ c),
      ∃ X Y : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
        Paqbr83C3.SpectralPair2 X Y ∧ X.Nonempty
          ∧ ¬ ((∃ D, Paqbr82D2.TilesWith X D)
              ∧ ∃ D, Paqbr82D2.TilesWith Y D)) :
    ∃ b c : ℕ, ∃ _ : NeZero (q ^ b), ∃ _ : NeZero (r ^ c),
      ∃ X Y : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
        Paqbr83C3.SpectralPair2 X Y
          ∧ (0 : ZMod (q ^ b) × ZMod (r ^ c)) ∈ X
          ∧ (0 : ZMod (q ^ b) × ZMod (r ^ c)) ∈ Y
          ∧ ¬ ((∃ D, Paqbr82D2.TilesWith X D)
              ∧ ∃ D, Paqbr82D2.TilesWith Y D)
          ∧ 2 ≤ X.card ∧ X.card < q ^ b * r ^ c
          ∧ ∀ b' c' : ℕ, ∀ _ : NeZero (q ^ b'),
              ∀ _ : NeZero (r ^ c'), b' + c' < b + c →
              ∀ X' Y' : Finset (ZMod (q ^ b') × ZMod (r ^ c')),
                Paqbr83C3.SpectralPair2 X' Y' → X'.Nonempty →
                (∃ D, Paqbr82D2.TilesWith X' D)
                  ∧ ∃ D, Paqbr82D2.TilesWith Y' D := by
  classical
  set P : ℕ → Prop := fun n =>
    ∃ b c : ℕ, b + c = n ∧ ∃ _ : NeZero (q ^ b),
      ∃ _ : NeZero (r ^ c),
      ∃ X Y : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
        Paqbr83C3.SpectralPair2 X Y ∧ X.Nonempty
          ∧ ¬ ((∃ D, Paqbr82D2.TilesWith X D)
              ∧ ∃ D, Paqbr82D2.TilesWith Y D) with hPdef
  have hexP : ∃ n, P n := by
    obtain ⟨b, c, i1, i2, X, Y, hspec, hX, hfail⟩ := hex
    exact ⟨b + c, b, c, rfl, i1, i2, X, Y, hspec, hX, hfail⟩
  obtain ⟨b, c, hbc, i1, i2, X, Y, hspec, hX, hfail⟩ :=
    Nat.find_spec hexP
  have hmin : ∀ m : ℕ, m < b + c → ¬ P m := by
    intro m hm
    have hlt : m < Nat.find hexP := by rw [← hbc]; exact hm
    exact Nat.find_min hexP hlt
  haveI := i1
  haveI := i2
  have hY : Y.Nonempty := by
    rw [← Finset.card_pos, ← hspec.1, Finset.card_pos]
    exact hX
  obtain ⟨X', Y', hspec', h0X, h0Y, hcardX, hcardY, htX, htY⟩ :=
    exists_normalised_spectralPair2_86C1 hspec hX hY
  have hfail' : ¬ ((∃ D, Paqbr82D2.TilesWith X' D)
      ∧ ∃ D, Paqbr82D2.TilesWith Y' D) := by
    intro hcon
    exact hfail ⟨htX.mp hcon.1, htY.mp hcon.2⟩
  have hX' : X'.Nonempty := ⟨0, h0X⟩
  have hcard_ge : 2 ≤ X'.card := by
    have hpos : 0 < X'.card := Finset.card_pos.mpr hX'
    by_contra hcon
    have h1 : X'.card = 1 := by omega
    exact hfail' (tiles_both_of_card_eq_one86C1 hspec' h1)
  have hcard_lt : X'.card < q ^ b * r ^ c := by
    have hle : X'.card ≤ q ^ b * r ^ c := by
      have h := Paqbr84C1.card_le_of_spectralPair2_rank
        hq hr hqr hspec' hX'
      rwa [← hspec'.1] at h
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact absurd (tiles_both_of_card_eq_full86C1 hspec' heq)
        hfail'
    · exact hlt
  refine ⟨b, c, i1, i2, X', Y', hspec', h0X, h0Y, hfail',
    hcard_ge, hcard_lt, ?_⟩
  intro b' c' i1' i2' hsum X' Y' hspec'' hX''
  by_contra hcon
  exact hmin (b' + c') hsum
    ⟨b', c', rfl, i1', i2', X', Y', hspec'', hX'', hcon⟩


/-! ## Normalised zeros, pure differences, mixed rectangles -/

/-- Normalised (1.1): every nonzero spectrum point is itself a
Fourier zero of the point shore. -/
theorem fourier2_eq_zero_of_mem86C1 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    {X Y : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr83C3.SpectralPair2 X Y)
    (h0 : (0 : ZMod (q ^ b) × ZMod (r ^ c)) ∈ Y)
    {y : ZMod (q ^ b) × ZMod (r ^ c)} (hy : y ∈ Y) (hy0 : y ≠ 0) :
    Paqbr83C3.fourier2 X y = 0 := by
  have hzero := Paqbr84C1.fourier2_sub_eq_zero_of_spectralPair2
    h h0 hy (fun he => hy0 he.symm)
  rwa [sub_zero] at hzero

/-- **Pure `q`-difference in a normalised spectrum** forces
`q ∣ |X|` and constant `q`-child counts at the exact level of
the difference (84C1 equidistribution; sibling occupancy is
immediate: one nonempty child class forces all siblings to have
the same positive count). -/
theorem dvd_and_childCount_of_pureQ_mem86C1 {q r b c : ℕ}
    (hq : q.Prime) [NeZero (q ^ b)] [NeZero (r ^ c)]
    {X Y : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr83C3.SpectralPair2 X Y)
    (h0 : (0 : ZMod (q ^ b) × ZMod (r ^ c)) ∈ Y)
    {y : ZMod (q ^ b) × ZMod (r ^ c)} (hy : y ∈ Y)
    (hy2 : y.2 = 0) (hy1 : y.1 ≠ 0) :
    q ∣ X.card ∧ ∃ s : ℕ, 1 ≤ s ∧ s ≤ b ∧
      ∀ r₀ : ℕ, r₀ < q ^ (s - 1) → ∀ j j' : ℕ,
        j < q → j' < q →
        (X.filter (fun x => x.1.val % q ^ s
            = r₀ + j * q ^ (s - 1))).card
          = (X.filter (fun x => x.1.val % q ^ s
            = r₀ + j' * q ^ (s - 1))).card := by
  obtain ⟨s, u, hs1, hsb, hu, hy1eq⟩ :=
    exists_level_repr86C1 hq hy1
  have hyeq : y = (((q ^ (b - s) * u : ℕ) : ZMod (q ^ b)), 0) :=
    Prod.ext hy1eq hy2
  have hy0 : y ≠ 0 := fun he => hy1 (by rw [he]; rfl)
  have hzero : Paqbr83C3.fourier2 X
      (((q ^ (b - s) * u : ℕ) : ZMod (q ^ b)), 0) = 0 := by
    rw [← hyeq]
    exact fourier2_eq_zero_of_mem86C1 h h0 hy hy0
  exact ⟨Paqbr84C1.dvd_card_of_pureZeroQ hq hs1 hsb X hu hzero,
    s, hs1, hsb, fun r₀ hr₀ j j' hj hj' =>
      Paqbr84C1.childCountQ_eq_of_pureZero hq hs1 hsb X hu hzero
        hr₀ hj hj'⟩

/-- **Pure `r`-difference in a normalised spectrum** forces
`r ∣ |X|` and constant `r`-child counts at its exact level. -/
theorem dvd_and_childCount_of_pureR_mem86C1 {q r b c : ℕ}
    (hr : r.Prime) [NeZero (q ^ b)] [NeZero (r ^ c)]
    {X Y : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr83C3.SpectralPair2 X Y)
    (h0 : (0 : ZMod (q ^ b) × ZMod (r ^ c)) ∈ Y)
    {y : ZMod (q ^ b) × ZMod (r ^ c)} (hy : y ∈ Y)
    (hy1 : y.1 = 0) (hy2 : y.2 ≠ 0) :
    r ∣ X.card ∧ ∃ s : ℕ, 1 ≤ s ∧ s ≤ c ∧
      ∀ r₀ : ℕ, r₀ < r ^ (s - 1) → ∀ j j' : ℕ,
        j < r → j' < r →
        (X.filter (fun x => x.2.val % r ^ s
            = r₀ + j * r ^ (s - 1))).card
          = (X.filter (fun x => x.2.val % r ^ s
            = r₀ + j' * r ^ (s - 1))).card := by
  obtain ⟨s, u, hs1, hsc, hu, hy2eq⟩ :=
    exists_level_repr86C1 hr hy2
  have hyeq : y = (0, ((r ^ (c - s) * u : ℕ) : ZMod (r ^ c))) :=
    Prod.ext hy1 hy2eq
  have hy0 : y ≠ 0 := fun he => hy2 (by rw [he]; rfl)
  have hzero : Paqbr83C3.fourier2 X
      (0, ((r ^ (c - s) * u : ℕ) : ZMod (r ^ c))) = 0 := by
    rw [← hyeq]
    exact fourier2_eq_zero_of_mem86C1 h h0 hy hy0
  exact ⟨Paqbr84C1.dvd_card_of_pureZeroR hr hs1 hsc X hu hzero,
    s, hs1, hsc, fun r₀ hr₀ j j' hj hj' =>
      Paqbr84C1.childCountR_eq_of_pureZero hr hs1 hsc X hu hzero
        hr₀ hj hj'⟩

/-- **Mixed normalised spectrum point** forces the additive
child rectangle (85D2) on `X` at the point's exact levels
`s, t`. -/
theorem rectangle_of_mixed_mem86C1 {q r b c : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    {X Y : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr83C3.SpectralPair2 X Y)
    (h0 : (0 : ZMod (q ^ b) × ZMod (r ^ c)) ∈ Y)
    {y : ZMod (q ^ b) × ZMod (r ^ c)} (hy : y ∈ Y)
    (hy1 : y.1 ≠ 0) (hy2 : y.2 ≠ 0) :
    ∃ s t : ℕ, 1 ≤ s ∧ s ≤ b ∧ 1 ≤ t ∧ t ≤ c ∧
      ∀ g hh j j' k k' : ℕ,
        g < q ^ (s - 1) → hh < r ^ (t - 1) →
        j < q → j' < q → k < r → k' < r →
        (X.filter (fun x => x.1.val % q ^ s = g + j * q ^ (s - 1)
            ∧ x.2.val % r ^ t = hh + k * r ^ (t - 1))).card
          + (X.filter (fun x => x.1.val % q ^ s
              = g + j' * q ^ (s - 1)
              ∧ x.2.val % r ^ t = hh + k' * r ^ (t - 1))).card
        = (X.filter (fun x => x.1.val % q ^ s
              = g + j * q ^ (s - 1)
              ∧ x.2.val % r ^ t = hh + k' * r ^ (t - 1))).card
          + (X.filter (fun x => x.1.val % q ^ s
              = g + j' * q ^ (s - 1)
              ∧ x.2.val % r ^ t = hh + k * r ^ (t - 1))).card := by
  obtain ⟨s, u, hs1, hsb, hu, hy1eq⟩ :=
    exists_level_repr86C1 hq hy1
  obtain ⟨t, v, ht1, htc, hv, hy2eq⟩ :=
    exists_level_repr86C1 hr hy2
  have hyeq : y = (((q ^ (b - s) * u : ℕ) : ZMod (q ^ b)),
      ((r ^ (c - t) * v : ℕ) : ZMod (r ^ c))) :=
    Prod.ext hy1eq hy2eq
  have hy0 : y ≠ 0 := fun he => hy1 (by rw [he]; rfl)
  have hzero : Paqbr83C3.fourier2 X
      (((q ^ (b - s) * u : ℕ) : ZMod (q ^ b)),
        ((r ^ (c - t) * v : ℕ) : ZMod (r ^ c))) = 0 := by
    rw [← hyeq]
    exact fourier2_eq_zero_of_mem86C1 h h0 hy hy0
  exact ⟨s, t, hs1, hsb, ht1, htc,
    fun g hh j j' k k' hg hhh hj hj' hk hk' =>
      Paqbr85D2.rectangle_eq_of_fourier2_mixed_zero85D2
        hq hr hqr hs1 hsb ht1 htc X u v hu hv hzero
        hg hhh hj hj' hk hk'⟩

/-! ## Pure/mixed dichotomy: remaining shape after peeling -/

/-- **Remaining-shape dichotomy** for a normalised spectral pair
(both shores, arbitrary exponents, either prime `2`): either a
pure difference exists on some shore, forcing a prime to divide
the opposite shore's card (with child equidistribution at the
exact level, previous theorems), or every nonzero point of both
shores is mixed, and every such point forces an additive child
rectangle on the opposite shore at its exact levels.  A minimal
counterexample therefore either carries a pure layer to peel
(`q ∣ n` or `r ∣ n`, `n = |X| = |Y|`) or is purely mixed with
additive tables everywhere.  No cardinal divisibility is
assumed; divisibility is derived in the pure branch. -/
theorem pure_or_all_mixed86C1 {q r b c : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    {X Y : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr83C3.SpectralPair2 X Y)
    (h0X : (0 : ZMod (q ^ b) × ZMod (r ^ c)) ∈ X)
    (h0Y : (0 : ZMod (q ^ b) × ZMod (r ^ c)) ∈ Y) :
    (q ∣ X.card ∨ r ∣ X.card ∨ q ∣ Y.card ∨ r ∣ Y.card)
    ∨ ((∀ y ∈ Y, y ≠ 0 → y.1 ≠ 0 ∧ y.2 ≠ 0)
        ∧ (∀ x ∈ X, x ≠ 0 → x.1 ≠ 0 ∧ x.2 ≠ 0)
        ∧ (∀ y ∈ Y, y ≠ 0 → ∃ s t : ℕ,
            1 ≤ s ∧ s ≤ b ∧ 1 ≤ t ∧ t ≤ c ∧
            ∀ g hh j j' k k' : ℕ,
              g < q ^ (s - 1) → hh < r ^ (t - 1) →
              j < q → j' < q → k < r → k' < r →
              (X.filter (fun x => x.1.val % q ^ s
                  = g + j * q ^ (s - 1)
                  ∧ x.2.val % r ^ t
                    = hh + k * r ^ (t - 1))).card
                + (X.filter (fun x => x.1.val % q ^ s
                    = g + j' * q ^ (s - 1)
                    ∧ x.2.val % r ^ t
                      = hh + k' * r ^ (t - 1))).card
              = (X.filter (fun x => x.1.val % q ^ s
                    = g + j * q ^ (s - 1)
                    ∧ x.2.val % r ^ t
                      = hh + k' * r ^ (t - 1))).card
                + (X.filter (fun x => x.1.val % q ^ s
                    = g + j' * q ^ (s - 1)
                    ∧ x.2.val % r ^ t
                      = hh + k * r ^ (t - 1))).card)
        ∧ (∀ x ∈ X, x ≠ 0 → ∃ s t : ℕ,
            1 ≤ s ∧ s ≤ b ∧ 1 ≤ t ∧ t ≤ c ∧
            ∀ g hh j j' k k' : ℕ,
              g < q ^ (s - 1) → hh < r ^ (t - 1) →
              j < q → j' < q → k < r → k' < r →
              (Y.filter (fun y => y.1.val % q ^ s
                  = g + j * q ^ (s - 1)
                  ∧ y.2.val % r ^ t
                    = hh + k * r ^ (t - 1))).card
                + (Y.filter (fun y => y.1.val % q ^ s
                    = g + j' * q ^ (s - 1)
                    ∧ y.2.val % r ^ t
                      = hh + k' * r ^ (t - 1))).card
              = (Y.filter (fun y => y.1.val % q ^ s
                    = g + j * q ^ (s - 1)
                    ∧ y.2.val % r ^ t
                      = hh + k' * r ^ (t - 1))).card
                + (Y.filter (fun y => y.1.val % q ^ s
                    = g + j' * q ^ (s - 1)
                    ∧ y.2.val % r ^ t
                      = hh + k * r ^ (t - 1))).card)) := by
  classical
  by_cases hYpure : ∃ y ∈ Y, y ≠ 0 ∧ (y.2 = 0 ∨ y.1 = 0)
  · obtain ⟨y, hy, hy0, hy2 | hy1⟩ := hYpure
    · have hy1 : y.1 ≠ 0 :=
        fun he => hy0 (Prod.ext he hy2)
      exact Or.inl (Or.inl
        (dvd_and_childCount_of_pureQ_mem86C1 hq h h0Y hy hy2
          hy1).1)
    · have hy2 : y.2 ≠ 0 :=
        fun he => hy0 (Prod.ext hy1 he)
      exact Or.inl (Or.inr (Or.inl
        (dvd_and_childCount_of_pureR_mem86C1 hr h h0Y hy hy1
          hy2).1))
  by_cases hXpure : ∃ x ∈ X, x ≠ 0 ∧ (x.2 = 0 ∨ x.1 = 0)
  · obtain ⟨x, hx, hx0, hx2 | hx1⟩ := hXpure
    · have hx1 : x.1 ≠ 0 :=
        fun he => hx0 (Prod.ext he hx2)
      exact Or.inl (Or.inr (Or.inr (Or.inl
        (dvd_and_childCount_of_pureQ_mem86C1 hq h.symm h0X hx hx2
          hx1).1)))
    · have hx2 : x.2 ≠ 0 :=
        fun he => hx0 (Prod.ext hx1 he)
      exact Or.inl (Or.inr (Or.inr (Or.inr
        (dvd_and_childCount_of_pureR_mem86C1 hr h.symm h0X hx hx1
          hx2).1)))
  right
  have hYmixed : ∀ y ∈ Y, y ≠ 0 → y.1 ≠ 0 ∧ y.2 ≠ 0 := by
    intro y hy hy0
    constructor
    · intro he
      exact hYpure ⟨y, hy, hy0, Or.inr he⟩
    · intro he
      exact hYpure ⟨y, hy, hy0, Or.inl he⟩
  have hXmixed : ∀ x ∈ X, x ≠ 0 → x.1 ≠ 0 ∧ x.2 ≠ 0 := by
    intro x hx hx0
    constructor
    · intro he
      exact hXpure ⟨x, hx, hx0, Or.inr he⟩
    · intro he
      exact hXpure ⟨x, hx, hx0, Or.inl he⟩
  refine ⟨hYmixed, hXmixed, ?_, ?_⟩
  · intro y hy hy0
    obtain ⟨hy1, hy2⟩ := hYmixed y hy hy0
    exact rectangle_of_mixed_mem86C1 hq hr hqr h h0Y hy hy1 hy2
  · intro x hx hx0
    obtain ⟨hx1, hx2⟩ := hXmixed x hx hx0
    exact rectangle_of_mixed_mem86C1 hq hr hqr h.symm h0X hx
      hx1 hx2

/-! ## Regression -/

/-- Regression at `q = 2, r = 3, b = c = 1` truly calling the
main steps: singleton spectral pair tiles both shores and
normalises to contain `0`; the literal `hTwoPrimary` shape is
false; `(2 : ZMod (2^2))` has exact level representation. -/
theorem regression86C1 :
    (∃ D, Paqbr82D2.TilesWith
        ({(1, 0)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))) D)
      ∧ (∃ X' Y' : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1)),
          Paqbr83C3.SpectralPair2 X' Y'
            ∧ (0 : ZMod (2 ^ 1) × ZMod (3 ^ 1)) ∈ X'
            ∧ (0 : ZMod (2 ^ 1) × ZMod (3 ^ 1)) ∈ Y')
      ∧ (¬ ∀ A B : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1)),
          Paqbr83C3.SpectralPair2 A B →
          (∃ D, Paqbr82D2.TilesWith A D)
            ∧ ∃ D, Paqbr82D2.TilesWith B D)
      ∧ ∃ s u : ℕ, 1 ≤ s ∧ s ≤ 2 ∧ Nat.Coprime u 2
          ∧ (2 : ZMod (2 ^ 2))
            = ((2 ^ (2 - s) * u : ℕ) : ZMod (2 ^ 2)) := by
  have hspec : Paqbr83C3.SpectralPair2
      ({(1, 0)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1)))
      ({(0, 1)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))) := by
    refine ⟨rfl, ?_, ?_⟩
    · intro y hy z hz hyz
      simp only [Finset.mem_singleton] at hy hz
      exact absurd (hy.trans hz.symm) hyz
    · intro y hy z hz hyz
      simp only [Finset.mem_singleton] at hy hz
      exact absurd (hy.trans hz.symm) hyz
  obtain ⟨X', Y', hspec', h0X, h0Y, -, -, -, -⟩ :=
    exists_normalised_spectralPair2_86C1 hspec
      (by simp) (by simp)
  exact ⟨(tiles_both_of_card_eq_one86C1 hspec (by simp)).1,
    ⟨X', Y', hspec', h0X, h0Y⟩,
    not_hTwoPrimary_literal86C1,
    exists_level_repr86C1 Nat.prime_two (by decide)⟩

#check @spectralPair2_translate_left86C1
#check @exists_normalised_spectralPair2_86C1
#check @not_hTwoPrimary_literal86C1
#check @exists_minimal_counterexample86C1
#check @exists_level_repr86C1
#check @dvd_and_childCount_of_pureQ_mem86C1
#check @rectangle_of_mixed_mem86C1
#check @pure_or_all_mixed86C1
#check @regression86C1

#print axioms char2_add_left86C1
#print axioms spectralPair2_translate_left86C1
#print axioms spectralPair2_translate_right86C1
#print axioms tilesWith_translate_image86C1
#print axioms exists_tilesWith_translate_iff86C1
#print axioms exists_normalised_spectralPair2_86C1
#print axioms not_exists_tilesWith_empty86C1
#print axioms not_hTwoPrimary_literal86C1
#print axioms tiles_both_of_card_eq_one86C1
#print axioms tiles_both_of_card_eq_full86C1
#print axioms exists_level_repr86C1
#print axioms exists_minimal_counterexample86C1
#print axioms fourier2_eq_zero_of_mem86C1
#print axioms dvd_and_childCount_of_pureQ_mem86C1
#print axioms dvd_and_childCount_of_pureR_mem86C1
#print axioms rectangle_of_mixed_mem86C1
#print axioms pure_or_all_mixed86C1
#print axioms regression86C1


end Paqbr86C1
