module

public import Mathlib
public import PaqBRC.PaqbrBatch86B1
public import PaqBRC.PaqbrBatch86C1
public import PaqBRC.PaqbrBatch86C2
public import PaqBRC.UyarCyclic.Saturation

@[expose] public section

namespace Paqbr87A3

open Finset

/-!
# Batch87 A3: prime-power boundary, indicator cycle decomposition,
# lower-group interface, axis-swap symmetrization

Dispatch: batch87 (base `cac8840`), line A3 of
`coordination/BATCH87.md` §A.3: "Supply real prime-power
spectral⇒tile boundary, p-cycle/q-cycle decomposition at
primitive full mixed zero from current C2 additive tables
(weights to actual disjoint cycles when indicator), and
integrate existing lower-group induction."  Plus the dispatch
target note: the unordered two-prime statement symmetrizes
under `p < q` by CRT axis swap.

## What is proved here, unconditionally

1. **Prime-power spectral⇒tile boundary**
   (`primePower_tiles_both87A3`, and the one-axis
   `SpectralPair1` form `primePower_tiles_both_of_spectralPair1_87A3`):
   for a prime `p` (including `2`), a positive exponent `a`,
   and a spectral pair `A B` in `ZMod (p^a)` (Uyar's
   `FugledeCyclic.IsSpectralPair`, which already carries
   `A.Nonempty`), **both** shores tile:
   `(∃ D, Paqbr82D2.TilesWith A D) ∧ ∃ D, Paqbr82D2.TilesWith B D`.
   Proof is a genuine consumption of the compiled Uyar theorem
   `FugledeCyclic.IsSpectralPair.saturated_tiles`
   (`PaqBRC/UyarCyclic/Saturation.lean`) at cofactor `m = 1`:
   `N = p^a * 1`, `p.Coprime 1`, `1 ∣ A.card` are the literal
   hypotheses; no positivity of `a` is used in the proof (the
   statement keeps `0 < a` as dispatched, and the proof does
   not smuggle in an induction on `a`).  The mate shore uses
   `IsSpectralPair.symm` (compiled, `UyarCyclic/Pairing.lean`).
   Definition bridges proved here: Uyar `TilesWith N` ⇒
   `Paqbr82D2.TilesWith` (`tilesWith_of_fuglede87A3`), and the
   one-axis analogue `SpectralPair1` of `Paqbr83C3.SpectralPair2`
   (equal cards, both `star`-orthogonalities with
   `ZMod.stdAddChar`) plus nonempty ⇒ `IsSpectralPair`
   (`isSpectralPair_of_spectralPair1_87A3`), so the boundary is
   available in the same definitional dialect as the
   two-primary endpoint.  Note `Saturation`/`Complement` were
   not in the batch86 UyarCyclic olean closure; they are
   compiled unchanged from the square tree for this line
   (their imports `Orders`/`Tiling` were already compiled).

2. **Indicator cycle decomposition at a primitive full mixed
   zero** (see §2 below): from the 86C2 additive child tables,
   when the child table is an indicator table (weights `0/1`),
   the set itself is a disjoint union of complete row cycles
   and complete column cycles, as actual finsets.

3. **Lower-group interface** (see §3 below): exponent-drop
   reduction lemmas at the level that is actually provable
   from the compiled interfaces, with the exact remaining
   gap stated.

4. **Axis-swap symmetrization to `p < q`** (see §4 below):
   `SpectralPair2` transport under `Prod.swap` (new; 86B1 has
   tiling/fourier/sel transport but no spectral-pair
   transport), and the ordered-form reduction: the unordered
   `hTwoPrimary'`-shaped conclusion for distinct primes
   follows from the `p < q` case, by trichotomy and swap.
   This is a conditional-on-ordered-case reduction lemma with
   the ordered case as an explicit hypothesis of exactly the
   dispatched shape — it is **not** advertised as the
   endpoint, and no supply `Prop` is introduced.

Residual (exact, NOT assumed): `hTwoPrimary'` itself
(Song–Wang arXiv:2611.38476 §1.2 Malikiosis structure +
§§2–5) remains open; this line supplies only the boundary /
cycle / interface / symmetrization pieces above.  PAQBR is
not unconditional.
-/

/-! ## 1. Prime-power spectral ⇒ tile boundary -/

/-- Uyar's cyclic `TilesWith N A D` (both shores nonempty,
unique representation as a pair of elements) implies the
paqbr `Paqbr82D2.TilesWith A D` (unique representation as a
pair of subtype elements).  Pure definition bridge. -/
theorem tilesWith_of_fuglede87A3 {N : ℕ}
    {A D : Finset (ZMod N)}
    (h : FugledeCyclic.TilesWith N A D) :
    Paqbr82D2.TilesWith A D := by
  intro z
  obtain ⟨⟨a, d⟩, ⟨ha, hd, hsum⟩, huniq⟩ := h.2.2 z
  refine ⟨⟨⟨a, ha⟩, ⟨d, hd⟩⟩, hsum, ?_⟩
  rintro ⟨⟨a', ha'⟩, ⟨d', hd'⟩⟩ hsum'
  have hpair := huniq ⟨a', d'⟩ ⟨ha', hd', hsum'⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. |>.mp hpair
  rfl

/-- One-axis analogue of `Paqbr83C3.SpectralPair2`: equal
cardinalities and both `star`-orthogonalities, with the
one-axis character `ZMod.stdAddChar (x * y)`. -/
def SpectralPair1 {p a : ℕ} [NeZero (p ^ a)]
    (X Y : Finset (ZMod (p ^ a))) : Prop :=
  X.card = Y.card ∧
  (∀ y ∈ Y, ∀ z ∈ Y, y ≠ z →
    ∑ x ∈ X, star (ZMod.stdAddChar (x * y))
      * ZMod.stdAddChar (x * z) = 0) ∧
  (∀ x ∈ X, ∀ x' ∈ X, x ≠ x' →
    ∑ y ∈ Y, star (ZMod.stdAddChar (x * y))
      * ZMod.stdAddChar (x' * y) = 0)

/-- `SpectralPair1` is symmetric in the two shores (same proof
shape as `Paqbr83C3.SpectralPair2.symm`, using commutativity
of the product inside `stdAddChar`). -/
theorem SpectralPair1.symm {p a : ℕ} [NeZero (p ^ a)]
    {X Y : Finset (ZMod (p ^ a))}
    (h : SpectralPair1 X Y) : SpectralPair1 Y X := by
  refine ⟨h.1.symm, ?_, ?_⟩
  · intro y hy z hz hyz
    have := h.2.2 y hy z hz hyz
    rwa [Finset.sum_congr rfl (fun w _ => by
      rw [mul_comm y w, mul_comm z w])] at this
  · intro y hy z hz hyz
    have := h.2.1 y hy z hz hyz
    rwa [Finset.sum_congr rfl (fun w _ => by
      rw [mul_comm w y, mul_comm w z])] at this

/-- Bridge: a nonempty one-axis spectral pair in the
`SpectralPair2` dialect is a Uyar `IsSpectralPair`
(difference orthogonality with `charPair`).  The character
identity is `star (ψ (x*y)) * ψ (x*z) = ψ (x*(z-y))`. -/
theorem isSpectralPair_of_spectralPair1_87A3 {p a : ℕ}
    [NeZero (p ^ a)] {X Y : Finset (ZMod (p ^ a))}
    (hX : X.Nonempty) (h : SpectralPair1 X Y) :
    FugledeCyclic.IsSpectralPair (p ^ a) X Y := by
  refine ⟨hX, h.1, ?_⟩
  intro b₁ hb₁ b₂ hb₂ hb
  have horth := h.2.1 b₂ hb₂ b₁ hb₁ (fun he => hb he.symm)
  rw [← horth]
  apply Finset.sum_congr rfl
  intro x _
  rw [FugledeCyclic.charPair_std, Paqbr84C1.star_stdAddChar,
    ← AddChar.map_neg_eq_inv, ← AddChar.map_add_eq_mul]
  congr 1
  ring

/-- **Prime-power spectral⇒tile boundary, both shores**
(Uyar form).  Prime `p` including `2`, positive exponent
`a`, spectral pair `A B` in `ZMod (p^a)`: both shores tile
in the literal `Paqbr82D2.TilesWith` sense.  Genuine
consumption of compiled
`FugledeCyclic.IsSpectralPair.saturated_tiles` at cofactor
`m = 1`; the mate shore via `IsSpectralPair.symm`.  No
induction on `a` and no use of `0 < a` beyond the dispatched
statement shape. -/
theorem primePower_tiles_both87A3 {p a : ℕ} [NeZero (p ^ a)]
    (hp : p.Prime) (_ha : 0 < a)
    {A B : Finset (ZMod (p ^ a))}
    (h : FugledeCyclic.IsSpectralPair (p ^ a) A B) :
    (∃ D, Paqbr82D2.TilesWith A D)
      ∧ ∃ D, Paqbr82D2.TilesWith B D := by
  constructor
  · exact ⟨_, tilesWith_of_fuglede87A3
      (h.saturated_tiles hp (m := 1) (by rw [mul_one])
        (Nat.coprime_one_right p) (one_dvd _))⟩
  · exact ⟨_, tilesWith_of_fuglede87A3
      (h.symm.saturated_tiles hp (m := 1) (by rw [mul_one])
        (Nat.coprime_one_right p) (one_dvd _))⟩

/-- **Prime-power spectral⇒tile boundary, both shores**
(one-axis `SpectralPair1` dialect, matching
`Paqbr83C3.SpectralPair2`): nonempty `A`, spectral pair
`A B` in `ZMod (p^a)`, `p` prime including `2`, `0 < a`:
both shores tile. -/
theorem primePower_tiles_both_of_spectralPair1_87A3
    {p a : ℕ} [NeZero (p ^ a)]
    (hp : p.Prime) (ha : 0 < a)
    {A B : Finset (ZMod (p ^ a))}
    (hA : A.Nonempty) (h : SpectralPair1 A B) :
    (∃ D, Paqbr82D2.TilesWith A D)
      ∧ ∃ D, Paqbr82D2.TilesWith B D :=
  primePower_tiles_both87A3 hp ha
    (isSpectralPair_of_spectralPair1_87A3 hA h)

/-! ## 2. Indicator tables: actual disjoint complete cycles

At a primitive mixed zero the 85D2/86C2 child table is
additive.  When the child table is an **indicator** table
(weights `0/1` — e.g. at full levels `s = b`, `t = c`, where
each child cell is a single point), additivity forces a
dichotomy stronger than a mixed row+column union: the table
is a disjoint union of complete row cycles **or** a disjoint
union of complete column cycles.  (A row cycle and a column
cycle cannot both occur: their crossing cell would have
weight `2`.)  This is the set-level content behind the
Lam–Leung semigroup conclusion `|X| ∈ qℕ + rℕ` of 86C2 in
the indicator case. -/

/-- Complete row cycle: row `j` across all `r` columns. -/
def rowCycle87A3 (r j : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range r).image (fun k => (j, k))

/-- Complete column cycle: column `k` across all `q` rows. -/
def colCycle87A3 (q k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range q).image (fun j => (j, k))

theorem mem_rowCycle87A3 {r j j' k : ℕ} :
    (j', k) ∈ rowCycle87A3 r j ↔ j' = j ∧ k < r := by
  simp [rowCycle87A3, Prod.ext_iff]
  tauto

theorem mem_colCycle87A3 {q k j k' : ℕ} :
    (j, k') ∈ colCycle87A3 q k ↔ k' = k ∧ j < q := by
  simp [colCycle87A3, Prod.ext_iff]
  tauto

theorem card_rowCycle87A3 (r j : ℕ) :
    (rowCycle87A3 r j).card = r := by
  rw [rowCycle87A3, Finset.card_image_of_injective]
  · exact Finset.card_range r
  · intro k k' h
    exact (Prod.mk.injEq .. |>.mp h).2

theorem card_colCycle87A3 (q k : ℕ) :
    (colCycle87A3 q k).card = q := by
  rw [colCycle87A3, Finset.card_image_of_injective]
  · exact Finset.card_range q
  · intro j j' h
    exact (Prod.mk.injEq .. |>.mp h).1

/-- **Indicator additive table = disjoint complete cycles,
dichotomy form.**  Let `S ⊆ range q × range r` (`q r ≥ 1`)
whose indicator table has vanishing rectangle contrasts
(the 85D2 conclusion at a mixed zero, in indicator form).
Then either `S` is a disjoint union of complete row cycles
(one per row in an explicit row set `JR`, `|S| = r * |JR|`),
or `S` is a disjoint union of complete column cycles
(`|S| = q * |KC|`).  Proof: consume
`Paqbr86C2.additive_table_decomp86C2` for the indicator
table `m j k = if (j,k) ∈ S then 1 else 0`, giving
`m j k = A j + B k` with `A j0 = 0`; the bound `m ≤ 1`
forces `A j ≤ 1`, `B k ≤ 1`, and `A j = 1` for some `j`
forces `B ≡ 0` on `range r` (else a crossing cell has
weight `2`), while `A ≡ 0` leaves the column form. -/
theorem indicator_cycle_decomp87A3 {q r : ℕ}
    (hq : 0 < q) (hr : 0 < r) (S : Finset (ℕ × ℕ))
    (hS : ∀ p ∈ S, p.1 < q ∧ p.2 < r)
    (hrect : ∀ j j' k k' : ℕ, j < q → j' < q → k < r → k' < r →
      (if (j, k) ∈ S then 1 else 0)
        + (if (j', k') ∈ S then 1 else 0)
      = (if (j, k') ∈ S then 1 else 0)
        + (if (j', k) ∈ S then 1 else 0)) :
    (∃ JR : Finset ℕ, JR ⊆ Finset.range q
        ∧ S = JR.biUnion (rowCycle87A3 r)
        ∧ S.card = r * JR.card)
      ∨ ∃ KC : Finset ℕ, KC ⊆ Finset.range r
        ∧ S = KC.biUnion (colCycle87A3 q)
        ∧ S.card = q * KC.card := by
  classical
  set m : ℕ → ℕ → ℕ := fun j k => if (j, k) ∈ S then 1 else 0
    with hmdef
  obtain ⟨A, B, j0, hj0, hAj0, hm⟩ :=
    Paqbr86C2.additive_table_decomp86C2 hq hr m hrect
  have hmle : ∀ j k : ℕ, j < q → k < r → A j + B k ≤ 1 := by
    intro j k hj hk
    rw [← hm j k hj hk]
    simp only [hmdef]
    split <;> omega
  have hA1 : ∀ j : ℕ, j < q → A j ≤ 1 := by
    intro j hj
    have := hmle j 0 hj hr
    omega
  have hB1 : ∀ k : ℕ, k < r → B k ≤ 1 := by
    intro k hk
    have := hmle j0 k hj0 hk
    rw [hAj0] at this
    omega
  by_cases hAex : ∃ j : ℕ, j < q ∧ A j = 1
  · -- Row form: every B k = 0.
    obtain ⟨j1, hj1, hAj1⟩ := hAex
    have hB0 : ∀ k : ℕ, k < r → B k = 0 := by
      intro k hk
      have := hmle j1 k hj1 hk
      rw [hAj1] at this
      omega
    left
    have hSeq : S = ((Finset.range q).filter
        (fun j => A j = 1)).biUnion (rowCycle87A3 r) := by
      ext ⟨j, k⟩
      constructor
      · intro hmem
        obtain ⟨hjq, hkr⟩ := hS (j, k) hmem
        have hmk : m j k = 1 := by
          simp only [hmdef]
          rw [if_pos hmem]
        rw [hm j k hjq hkr, hB0 k hkr, add_zero] at hmk
        rw [Finset.mem_biUnion]
        exact ⟨j, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hjq, hmk⟩,
          mem_rowCycle87A3.mpr ⟨rfl, hkr⟩⟩
      · intro hmem
        rw [Finset.mem_biUnion] at hmem
        obtain ⟨j', hj'mem, hcell⟩ := hmem
        rw [Finset.mem_filter] at hj'mem
        obtain ⟨hj'q, hAj'⟩ := hj'mem
        rw [Finset.mem_range] at hj'q
        obtain ⟨rfl, hkr⟩ := mem_rowCycle87A3.mp hcell
        have hmk : m j k = 1 := by
          rw [hm j k hj'q hkr, hAj', hB0 k hkr]
        simp only [hmdef] at hmk
        by_contra hnot
        rw [if_neg hnot] at hmk
        exact absurd hmk (by norm_num)
    refine ⟨(Finset.range q).filter (fun j => A j = 1),
      Finset.filter_subset _ _, hSeq, ?_⟩
    rw [hSeq, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (g := fun _ => r)
          (fun j _ => card_rowCycle87A3 r j),
          Finset.sum_const, smul_eq_mul, mul_comm]
    · intro j _ j' _ hjj'
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨j'', k⟩ hcell hcell'
      obtain ⟨rfl, -⟩ := mem_rowCycle87A3.mp hcell
      obtain ⟨hjj'', -⟩ := mem_rowCycle87A3.mp hcell'
      exact hjj' hjj''
  · -- Column form: every A j = 0.
    have hA0 : ∀ j : ℕ, j < q → A j = 0 := by
      intro j hj
      have hle := hA1 j hj
      by_contra hne
      exact hAex ⟨j, hj, by omega⟩
    right
    have hSeq : S = ((Finset.range r).filter
        (fun k => B k = 1)).biUnion (colCycle87A3 q) := by
      ext ⟨j, k⟩
      constructor
      · intro hmem
        obtain ⟨hjq, hkr⟩ := hS (j, k) hmem
        have hmk : m j k = 1 := by
          simp only [hmdef]
          rw [if_pos hmem]
        rw [hm j k hjq hkr, hA0 j hjq, zero_add] at hmk
        rw [Finset.mem_biUnion]
        exact ⟨k, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hkr, hmk⟩,
          mem_colCycle87A3.mpr ⟨rfl, hjq⟩⟩
      · intro hmem
        rw [Finset.mem_biUnion] at hmem
        obtain ⟨k', hk'mem, hcell⟩ := hmem
        rw [Finset.mem_filter] at hk'mem
        obtain ⟨hk'r, hBk'⟩ := hk'mem
        rw [Finset.mem_range] at hk'r
        obtain ⟨rfl, hjq⟩ := mem_colCycle87A3.mp hcell
        have hmk : m j k = 1 := by
          rw [hm j k hjq hk'r, hA0 j hjq, hBk']
        simp only [hmdef] at hmk
        by_contra hnot
        rw [if_neg hnot] at hmk
        exact absurd hmk (by norm_num)
    refine ⟨(Finset.range r).filter (fun k => B k = 1),
      Finset.filter_subset _ _, hSeq, ?_⟩
    rw [hSeq, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (g := fun _ => q)
          (fun k _ => card_colCycle87A3 q k),
          Finset.sum_const, smul_eq_mul, mul_comm]
    · intro k _ k' _ hkk'
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨j, k''⟩ hcell hcell'
      obtain ⟨rfl, -⟩ := mem_colCycle87A3.mp hcell
      obtain ⟨hkk'', -⟩ := mem_colCycle87A3.mp hcell'
      exact hkk' hkk''

/-- Child fiber of `X` at lower prefixes `(g, h)` and levels
`(s, t)`: the set of child offsets `(j, k)` whose cell
`(g + j*q^(s-1), h + k*r^(t-1))` (residues mod `(q^s, r^t)`)
is occupied by a point of `X`.  At full levels `s = b`,
`t = c` each cell is a single point, so this is the literal
indicator table of the fiber. -/
def childFiber87A3 {q r b c s t : ℕ}
    (X : Finset (ZMod (q ^ b) × ZMod (r ^ c))) (g h : ℕ) :
    Finset (ℕ × ℕ) :=
  (Finset.range q ×ˢ Finset.range r).filter (fun p =>
    ∃ x ∈ X, x.1.val % q ^ s = g + p.1 * q ^ (s - 1)
      ∧ x.2.val % r ^ t = h + p.2 * r ^ (t - 1))

/-- **Primitive full mixed zero ⇒ fiber cycle dichotomy.**
Distinct primes `q r` (either may be `2`), exponents
`b c ≥ 1`, `X ⊆ ZMod (q^b) × ZMod (r^c)` with a Fourier
zero at the primitive full mixed frequency `(u, v)`
(`u` coprime to `q`, `v` coprime to `r`).  Then every
lower-prefix fiber `(g, h)`, `g < q^(b-1)`, `h < r^(c-1)`,
is a disjoint union of complete row cycles or a disjoint
union of complete column cycles in its `q × r` child grid,
with fiber card `r * |JR|` resp. `q * |KC|`.
Proof: 85D2 rectangle identity at levels `(b, c)`
(`rectangle_eq_of_fourier2_mixed_zero85D2`, genuine
consumption), where each child cell is a single point so
cell counts are the indicator of `childFiber87A3`, then
`indicator_cycle_decomp87A3` (which consumes the 86C2
additive table decomposition).  At non-full levels cell
counts can exceed `1` and only the 86C2 weighted
decomposition applies; no indicator claim is made there. -/
theorem fiber_cycle_decomp_of_full_mixed_zero87A3
    {q r b c : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (hb : 1 ≤ b) (hc : 1 ≤ c)
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (X : Finset (ZMod (q ^ b) × ZMod (r ^ c))) (u v : ℕ)
    (hu : Nat.Coprime u q) (hv : Nat.Coprime v r)
    (hzero : Paqbr83C3.fourier2 X
        (((u : ℕ) : ZMod (q ^ b)), ((v : ℕ) : ZMod (r ^ c))) = 0)
    {g h : ℕ} (hg : g < q ^ (b - 1)) (hh : h < r ^ (c - 1)) :
    (∃ JR : Finset ℕ, JR ⊆ Finset.range q
        ∧ childFiber87A3 (s := b) (t := c) X g h
            = JR.biUnion (rowCycle87A3 r)
        ∧ (childFiber87A3 (s := b) (t := c) X g h).card
            = r * JR.card)
      ∨ ∃ KC : Finset ℕ, KC ⊆ Finset.range r
        ∧ childFiber87A3 (s := b) (t := c) X g h
            = KC.biUnion (colCycle87A3 q)
        ∧ (childFiber87A3 (s := b) (t := c) X g h).card
            = q * KC.card := by
  classical
  -- Cell count at full levels is the fiber indicator.
  have hcount : ∀ j k : ℕ, j < q → k < r →
      (X.filter (fun x => x.1.val % q ^ b
            = g + j * q ^ (b - 1)
          ∧ x.2.val % r ^ c = h + k * r ^ (c - 1))).card
        = if (j, k) ∈ childFiber87A3 (s := b) (t := c) X g h
          then 1 else 0 := by
    intro j k hj hk
    by_cases hmem : (j, k) ∈ childFiber87A3 (s := b) (t := c) X g h
    · rw [if_pos hmem]
      rw [childFiber87A3, Finset.mem_filter] at hmem
      obtain ⟨-, x0, hx0X, hx01, hx02⟩ := hmem
      apply Finset.card_eq_one.mpr
      refine ⟨x0, ?_⟩
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hxX, hx1, hx2⟩
        apply Prod.ext
        · apply ZMod.val_injective (q ^ b)
          have hlt : x.1.val < q ^ b := ZMod.val_lt x.1
          have hlt0 : x0.1.val < q ^ b := ZMod.val_lt x0.1
          rw [Nat.mod_eq_of_lt hlt] at hx1
          rw [Nat.mod_eq_of_lt hlt0] at hx01
          rw [hx1, hx01]
        · apply ZMod.val_injective (r ^ c)
          have hlt : x.2.val < r ^ c := ZMod.val_lt x.2
          have hlt0 : x0.2.val < r ^ c := ZMod.val_lt x0.2
          rw [Nat.mod_eq_of_lt hlt] at hx2
          rw [Nat.mod_eq_of_lt hlt0] at hx02
          rw [hx2, hx02]
      · intro rfl
        exact ⟨hx0X, hx01, hx02⟩
    · rw [if_neg hmem]
      apply Finset.card_eq_zero.mpr
      rw [Finset.filter_eq_empty_iff]
      intro x hxX hcell
      apply hmem
      rw [childFiber87A3, Finset.mem_filter]
      exact ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hj, Finset.mem_range.mpr hk⟩,
        x, hxX, hcell.1, hcell.2⟩
  have hzero' : Paqbr83C3.fourier2 X
      (((q ^ (b - b) * u : ℕ) : ZMod (q ^ b)),
        ((r ^ (c - c) * v : ℕ) : ZMod (r ^ c))) = 0 := by
    simpa using hzero
  refine indicator_cycle_decomp87A3 hq.pos hr.pos
    (childFiber87A3 (s := b) (t := c) X g h) ?_ ?_
  · intro p hp
    rw [childFiber87A3, Finset.mem_filter] at hp
    obtain ⟨hprod, -⟩ := hp
    rw [Finset.mem_product] at hprod
    exact ⟨Finset.mem_range.mp hprod.1,
      Finset.mem_range.mp hprod.2⟩
  · intro j j' k k' hj hj' hk hk'
    rw [← hcount j k hj hk, ← hcount j' k' hj' hk',
      ← hcount j k' hj hk', ← hcount j' k hj' hk]
    exact Paqbr85D2.rectangle_eq_of_fourier2_mixed_zero85D2
      hq hr hqr hb (le_refl b) hc (le_refl c) X u v hu hv
      hzero' hg hh hj hj' hk hk'

/-- Corollary: at a primitive full mixed zero, every fiber
card is divisible by `q` or by `r` (the local packing
content of the cycle dichotomy). -/
theorem fiber_card_dvd_of_full_mixed_zero87A3
    {q r b c : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (hb : 1 ≤ b) (hc : 1 ≤ c)
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (X : Finset (ZMod (q ^ b) × ZMod (r ^ c))) (u v : ℕ)
    (hu : Nat.Coprime u q) (hv : Nat.Coprime v r)
    (hzero : Paqbr83C3.fourier2 X
        (((u : ℕ) : ZMod (q ^ b)), ((v : ℕ) : ZMod (r ^ c))) = 0)
    {g h : ℕ} (hg : g < q ^ (b - 1)) (hh : h < r ^ (c - 1)) :
    r ∣ (childFiber87A3 (s := b) (t := c) X g h).card
      ∨ q ∣ (childFiber87A3 (s := b) (t := c) X g h).card := by
  rcases fiber_cycle_decomp_of_full_mixed_zero87A3
      hq hr hqr hb hc X u v hu hv hzero hg hh with
    ⟨JR, -, -, hcard⟩ | ⟨KC, -, -, hcard⟩
  · exact Or.inl ⟨JR.card, hcard⟩
  · exact Or.inr ⟨KC.card, hcard⟩

/-! ## 4. Axis-swap symmetrization to `p < q`

86B1 already has tiling/fourier/selected-level transport
under `Prod.swap` (`Paqbr86B1.tilesWith_swap86B1`,
`fourier2_swap86B1`, `selQ_swap86B1`, `selR_swap86B1`,
consumed here, not reproved).  Missing there, and proved
here: `SpectralPair2` transport, and the resulting
reduction of the unordered distinct-prime endpoint shape
to the ordered `p < q` case. -/

/-- `SpectralPair2` transports under axis swap
(`Paqbr86B1.swapSet86B1`). -/
theorem spectralPair2_swap87A3 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    {X Y : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr83C3.SpectralPair2 X Y) :
    Paqbr83C3.SpectralPair2
      (Paqbr86B1.swapSet86B1 X) (Paqbr86B1.swapSet86B1 Y) := by
  classical
  have hchar : ∀ x y : ZMod (q ^ b) × ZMod (r ^ c),
      Paqbr83C3.char2 x.swap y.swap = Paqbr83C3.char2 x y := by
    intro x y
    rw [Paqbr83C3.char2, Paqbr83C3.char2]
    simp only [Prod.swap]
    ring
  refine ⟨by rw [Paqbr86B1.card_swapSet86B1,
      Paqbr86B1.card_swapSet86B1]; exact h.1, ?_, ?_⟩
  · intro y hy z hz hyz
    obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨z0, hz0, rfl⟩ := Finset.mem_image.mp hz
    have hyz0 : y0 ≠ z0 := fun he => hyz (by rw [he])
    have horth := h.2.1 y0 hy0 z0 hz0 hyz0
    rw [Paqbr86B1.swapSet86B1,
      Finset.sum_image (fun x _ x' _ he =>
        Prod.swap_injective he)]
    rw [← horth]
    apply Finset.sum_congr rfl
    intro x _
    rw [hchar x y0, hchar x z0]
  · intro x hx x' hx' hxx'
    obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨x'0, hx'0, rfl⟩ := Finset.mem_image.mp hx'
    have hxx0 : x0 ≠ x'0 := fun he => hxx' (by rw [he])
    have horth := h.2.2 x0 hx0 x'0 hx'0 hxx0
    rw [Paqbr86B1.swapSet86B1,
      Finset.sum_image (fun y _ y' _ he =>
        Prod.swap_injective he)]
    rw [← horth]
    apply Finset.sum_congr rfl
    intro y _
    rw [hchar x0 y, hchar x'0 y]

theorem swapSet_swapSet87A3 {q r b c : ℕ}
    (X : Finset (ZMod (q ^ b) × ZMod (r ^ c))) :
    Paqbr86B1.swapSet86B1 (Paqbr86B1.swapSet86B1 X) = X := by
  rw [Paqbr86B1.swapSet86B1, Paqbr86B1.swapSet86B1,
    Finset.image_image]
  simp [Function.comp_def, Prod.swap_swap]

/-- Existence of a tiling complement transports back across
axis swap (via compiled `Paqbr86B1.tilesWith_swap86B1`). -/
theorem exists_tilesWith_of_swap87A3 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    {X : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : ∃ D, Paqbr82D2.TilesWith (Paqbr86B1.swapSet86B1 X) D) :
    ∃ D, Paqbr82D2.TilesWith X D := by
  obtain ⟨D, hD⟩ := h
  refine ⟨Paqbr86B1.swapSet86B1 D, ?_⟩
  have := Paqbr86B1.tilesWith_swap86B1 hD
  rwa [swapSet_swapSet87A3] at this

/-- **Unordered endpoint shape from the ordered `p < q`
case.**  If the `hTwoPrimary'` conclusion (nonempty
spectral pair ⇒ both shores tile, positive exponents) is
known for ordered prime pairs `p < q`, then it holds for
all distinct prime pairs `p ≠ q`: the `q < p` case is
axis swap (`spectralPair2_swap87A3` +
`exists_tilesWith_of_swap87A3`, consuming 86B1 tiling
transport).  The ordered case is an explicit hypothesis
of exactly the dispatched shape; this lemma does not
prove it and introduces no supply `Prop`. -/
theorem hTwoPrimary'_of_ordered87A3
    (hord : ∀ p q a b : ℕ, p.Prime → q.Prime → p < q →
      0 < a → 0 < b → ∀ [NeZero (p ^ a)] [NeZero (q ^ b)],
      ∀ A B : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
        A.Nonempty → Paqbr83C3.SpectralPair2 A B →
        (∃ D, Paqbr82D2.TilesWith A D)
          ∧ ∃ D, Paqbr82D2.TilesWith B D)
    (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 0 < a) (hb : 0 < b) [NeZero (p ^ a)] [NeZero (q ^ b)]
    (A B : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
    (hA : A.Nonempty) (h : Paqbr83C3.SpectralPair2 A B) :
    (∃ D, Paqbr82D2.TilesWith A D)
      ∧ ∃ D, Paqbr82D2.TilesWith B D := by
  haveI : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  haveI : NeZero (q ^ b) := ⟨pow_ne_zero b hq.ne_zero⟩
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · exact hord p q a b hp hq hlt ha hb A B hA h
  · obtain ⟨hA', hB'⟩ := hord q p b a hq hp hgt hb ha
      (Paqbr86B1.swapSet86B1 A) (Paqbr86B1.swapSet86B1 B)
      (hA.image Prod.swap) (spectralPair2_swap87A3 h)
    exact ⟨exists_tilesWith_of_swap87A3 hA',
      exists_tilesWith_of_swap87A3 hB'⟩

/-! ## 3. Lower-group interface: exponent-zero boundary and
minimal-counterexample positivity

The dispatched induction must not assume `a, b ≥ 1` when
reducing: the boundary where one exponent is `0` is a
prime-power group, handled genuinely by §1.  Concretely,
the `hTwoPrimary'` conclusion holds whenever `a = 0` or
`b = 0` (distinct primes not even needed), and therefore a
minimal counterexample from
`Paqbr86C1.exists_minimal_counterexample86C1` necessarily
has both exponents `≥ 1` — the exact point where the
Song–Wang structural argument (other lines) takes over.
The remaining lower-group step (peeling a pure layer to
reduce `b + c` by one inside the structural argument) is
**not** proved here; see the residual note at the end. -/

/-- `ZMod (r^0)` is a subsingleton (it is `ZMod 1`). -/
instance subsingleton_zmod_pow_zero87A3 (r : ℕ) :
    Subsingleton (ZMod (r ^ 0)) := by
  rw [pow_zero]
  infer_instance

/-- Projection to the first axis is injective when the
second axis is `ZMod (r^0) = ZMod 1`. -/
theorem fst_injective_of_exp_zero87A3 {q r b : ℕ} :
    Function.Injective
      (Prod.fst : ZMod (q ^ b) × ZMod (r ^ 0) → ZMod (q ^ b)) := by
  intro x y hxy
  apply Prod.ext hxy
  exact Subsingleton.elim _ _

/-- A two-axis spectral pair with second exponent `0`
projects to a one-axis spectral pair on the first axis:
the second character factor is `1` since `ZMod 1` is a
subsingleton. -/
theorem spectralPair1_fst_of_exp_zero87A3 {q r b : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ 0)]
    {X Y : Finset (ZMod (q ^ b) × ZMod (r ^ 0))}
    (h : Paqbr83C3.SpectralPair2 X Y) :
    SpectralPair1 (X.image Prod.fst) (Y.image Prod.fst) := by
  classical
  have hchar : ∀ x y : ZMod (q ^ b) × ZMod (r ^ 0),
      Paqbr83C3.char2 x y = ZMod.stdAddChar (x.1 * y.1) := by
    intro x y
    rw [Paqbr83C3.char2]
    have h2 : x.2 * y.2 = 0 := Subsingleton.elim _ _
    rw [h2, AddChar.map_zero_eq_one, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective X
        fst_injective_of_exp_zero87A3,
      Finset.card_image_of_injective Y
        fst_injective_of_exp_zero87A3]
    exact h.1
  · intro y hy z hz hyz
    obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨z0, hz0, rfl⟩ := Finset.mem_image.mp hz
    have hyz0 : y0 ≠ z0 := fun he => hyz (by rw [he])
    have horth := h.2.1 y0 hy0 z0 hz0 hyz0
    rw [Finset.sum_image (fun x _ x' _ he =>
      fst_injective_of_exp_zero87A3 he)]
    rw [← horth]
    apply Finset.sum_congr rfl
    intro x _
    rw [hchar x y0, hchar x z0]
  · intro x hx x' hx' hxx'
    obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨x'0, hx'0, rfl⟩ := Finset.mem_image.mp hx'
    have hxx0 : x0 ≠ x'0 := fun he => hxx' (by rw [he])
    have horth := h.2.2 x0 hx0 x'0 hx'0 hxx0
    rw [Finset.sum_image (fun y _ y' _ he =>
      fst_injective_of_exp_zero87A3 he)]
    rw [← horth]
    apply Finset.sum_congr rfl
    intro y _
    rw [hchar x0 y, hchar x'0 y]

/-- Lifting a tiling complement from the first axis to the
product with a trivial second axis. -/
theorem tilesWith_lift_exp_zero87A3 {q r b : ℕ}
    {X : Finset (ZMod (q ^ b) × ZMod (r ^ 0))}
    {D : Finset (ZMod (q ^ b))}
    (h : Paqbr82D2.TilesWith (X.image Prod.fst) D) :
    ∃ D' : Finset (ZMod (q ^ b) × ZMod (r ^ 0)),
      Paqbr82D2.TilesWith X D' := by
  classical
  refine ⟨D.image (fun d => (d, 0)), ?_⟩
  intro z
  obtain ⟨⟨⟨a, ha⟩, ⟨d, hd⟩⟩, hsum, huniq⟩ := h z.1
  obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp ha
  refine ⟨⟨⟨x0, hx0⟩, ⟨(d, 0),
    Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩⟩, ?_, ?_⟩
  · apply Prod.ext
    · exact hsum
    · exact Subsingleton.elim _ _
  · rintro ⟨⟨x, hx⟩, ⟨d', hd'⟩⟩ hsum'
    obtain ⟨d0, hd0, rfl⟩ := Finset.mem_image.mp hd'
    have hpair := huniq
      (⟨⟨x.1, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩, ⟨d0, hd0⟩⟩ :
        (X.image Prod.fst) × D)
      (congrArg Prod.fst hsum')
    have hx1 : x.1 = x0.1 :=
      congrArg (fun p : (X.image Prod.fst) × D => p.1.val) hpair
    have hd1 : d0 = d :=
      congrArg (fun p : (X.image Prod.fst) × D => p.2.val) hpair
    have hxx : x = x0 := fst_injective_of_exp_zero87A3 hx1
    subst hxx
    subst hd1
    rfl

/-- **Exponent-zero boundary, `hTwoPrimary'` shape**: if the
second exponent is `0`, every nonempty two-axis spectral
pair tiles on both shores (prime-power boundary §1 via
projection).  Only `q` prime is needed. -/
theorem tiles_both_of_exp_zero_right87A3 {q r b : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ 0)]
    (hq : q.Prime) (hb : 0 < b)
    {X Y : Finset (ZMod (q ^ b) × ZMod (r ^ 0))}
    (hX : X.Nonempty) (h : Paqbr83C3.SpectralPair2 X Y) :
    (∃ D, Paqbr82D2.TilesWith X D)
      ∧ ∃ D, Paqbr82D2.TilesWith Y D := by
  classical
  have hX' : (X.image Prod.fst).Nonempty :=
    hX.image Prod.fst
  obtain ⟨⟨D1, hD1⟩, ⟨D2, hD2⟩⟩ :=
    primePower_tiles_both_of_spectralPair1_87A3 hq hb hX'
      (spectralPair1_fst_of_exp_zero87A3 h)
  exact ⟨tilesWith_lift_exp_zero87A3 hD1,
    tilesWith_lift_exp_zero87A3 hD2⟩

/-- **Exponent-zero boundary, left form**: first exponent
`0`, second positive: both shores tile (axis swap +
right form). -/
theorem tiles_both_of_exp_zero_left87A3 {q r c : ℕ}
    [NeZero (q ^ 0)] [NeZero (r ^ c)]
    (hr : r.Prime) (hc : 0 < c)
    {X Y : Finset (ZMod (q ^ 0) × ZMod (r ^ c))}
    (hX : X.Nonempty) (h : Paqbr83C3.SpectralPair2 X Y) :
    (∃ D, Paqbr82D2.TilesWith X D)
      ∧ ∃ D, Paqbr82D2.TilesWith Y D := by
  obtain ⟨hX', hY'⟩ := tiles_both_of_exp_zero_right87A3
    hr hc (hX.image Prod.swap) (spectralPair2_swap87A3 h)
  exact ⟨exists_tilesWith_of_swap87A3 hX',
    exists_tilesWith_of_swap87A3 hY'⟩

/-- **Minimal counterexample has positive exponents.**
Consuming `Paqbr86C1.exists_minimal_counterexample86C1`:
if a nonempty nontiling spectral pair exists at some
exponents for distinct primes `q r`, then there is a
minimal one (normalised, `2 ≤ |X| < q^b * r^c`, all smaller
exponent sums tile) with moreover `1 ≤ b` and `1 ≤ c`.
Positivity is derived from the exponent-zero boundary
above, not assumed: this is the lower-group induction
base the structural argument starts from. -/
theorem exists_minimal_counterexample_pos87A3 {q r : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (hex : ∃ b c : ℕ, ∃ _ : NeZero (q ^ b),
      ∃ _ : NeZero (r ^ c),
      ∃ X Y : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
        Paqbr83C3.SpectralPair2 X Y ∧ X.Nonempty
          ∧ ¬ ((∃ D, Paqbr82D2.TilesWith X D)
              ∧ ∃ D, Paqbr82D2.TilesWith Y D)) :
    ∃ b c : ℕ, ∃ _ : NeZero (q ^ b), ∃ _ : NeZero (r ^ c),
      ∃ X Y : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
        1 ≤ b ∧ 1 ≤ c
          ∧ Paqbr83C3.SpectralPair2 X Y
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
  obtain ⟨b, c, i1, i2, X, Y, hspec, h0X, h0Y, hfail,
    hcard_ge, hcard_lt, hmin⟩ :=
    Paqbr86C1.exists_minimal_counterexample86C1 hq hr hqr hex
  haveI := i1
  haveI := i2
  have hX : X.Nonempty := ⟨0, h0X⟩
  have hb : 1 ≤ b := by
    by_contra hcon
    have hb0 : b = 0 := by omega
    subst hb0
    rcases Nat.eq_zero_or_pos c with hc0 | hcpos
    · subst hc0
      -- Both axes trivial: |X| ≤ 1, against 2 ≤ |X|.
      have hle : X.card ≤ 1 := by
        have hsub : X ⊆ {0} := by
          intro x _
          rw [Finset.mem_singleton]
          exact Subsingleton.elim _ _
        calc X.card ≤ ({0} : Finset (ZMod (q ^ 0)
                × ZMod (r ^ 0))).card :=
              Finset.card_le_card hsub
          _ = 1 := Finset.card_singleton 0
      omega
    · exact hfail (tiles_both_of_exp_zero_left87A3 hr hcpos
        hX hspec)
  have hc : 1 ≤ c := by
    by_contra hcon
    have hc0 : c = 0 := by omega
    subst hc0
    exact hfail (tiles_both_of_exp_zero_right87A3 hq hb
      hX hspec)
  exact ⟨b, c, i1, i2, X, Y, hb, hc, hspec, h0X, h0Y, hfail,
    hcard_ge, hcard_lt, hmin⟩

/-! ## Regression (true calls, including `p = 2`) -/

/-- Regression: (1) prime-power boundary at `p = 2`, `a = 3`,
singleton spectral pair in `ZMod (2^3)` tiles on both
shores; (2) exponent-zero boundary at `(q, r, b) = (2, 3, 2)`
for the singleton pair in `ZMod (2^2) × ZMod (3^0)`;
(3) indicator cycle dichotomy for the full row
`{(0,0), (0,1)}` in the `2 × 2` grid (rectangle by
`decide`); (4) spectral-pair axis swap at
`ZMod (2^1) × ZMod (5^1)` from the compiled 83C3 singleton
example, transported back to a tiling complement. -/
theorem regression87A3 :
    ((∃ D, Paqbr82D2.TilesWith ({0} : Finset (ZMod (2 ^ 3))) D)
      ∧ ∃ D, Paqbr82D2.TilesWith ({0} : Finset (ZMod (2 ^ 3))) D)
    ∧ ((∃ D, Paqbr82D2.TilesWith
          ({(0, 0)} : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 0))) D)
        ∧ ∃ D, Paqbr82D2.TilesWith
          ({(0, 0)} : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 0))) D)
    ∧ ((∃ JR : Finset ℕ, JR ⊆ Finset.range 2
          ∧ ({(0, 0), (0, 1)} : Finset (ℕ × ℕ))
              = JR.biUnion (rowCycle87A3 2)
          ∧ ({(0, 0), (0, 1)} : Finset (ℕ × ℕ)).card
              = 2 * JR.card)
        ∨ ∃ KC : Finset ℕ, KC ⊆ Finset.range 2
          ∧ ({(0, 0), (0, 1)} : Finset (ℕ × ℕ))
              = KC.biUnion (colCycle87A3 2)
          ∧ ({(0, 0), (0, 1)} : Finset (ℕ × ℕ)).card
              = 2 * KC.card)
    ∧ Paqbr83C3.SpectralPair2
        (Paqbr86B1.swapSet86B1
          ({(0, 0)} : Finset (ZMod (2 ^ 1) × ZMod (5 ^ 1))))
        (Paqbr86B1.swapSet86B1
          ({(0, 0)} : Finset (ZMod (2 ^ 1) × ZMod (5 ^ 1)))) := by
  have hspec1 : SpectralPair1 (p := 2) (a := 3)
      ({0} : Finset (ZMod (2 ^ 3))) {0} := by
    refine ⟨rfl, ?_, ?_⟩ <;> intro y hy z hz hyz <;>
      simp only [Finset.mem_singleton] at hy hz <;>
      exact absurd (hy.trans hz.symm) hyz
  have hspec2 : Paqbr83C3.SpectralPair2 (q := 2) (r := 3)
      (b := 2) (c := 0)
      ({(0, 0)} : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 0)))
      {(0, 0)} := by
    refine ⟨rfl, ?_, ?_⟩ <;> intro y hy z hz hyz <;>
      simp only [Finset.mem_singleton] at hy hz <;>
      exact absurd (hy.trans hz.symm) hyz
  refine ⟨primePower_tiles_both_of_spectralPair1_87A3
      Nat.prime_two (by norm_num)
      (Finset.singleton_nonempty 0) hspec1,
    tiles_both_of_exp_zero_right87A3 Nat.prime_two
      (by norm_num) (Finset.singleton_nonempty (0, 0)) hspec2,
    indicator_cycle_decomp87A3 (by norm_num) (by norm_num)
      {(0, 0), (0, 1)} (by decide)
      (by intro j j' k k' hj hj' hk hk'
          interval_cases j <;> interval_cases j' <;>
            interval_cases k <;> interval_cases k' <;> decide),
    spectralPair2_swap87A3
      Paqbr83C3.example_spectralPair2_singleton⟩

/-! ## Residual (exact)

* `hTwoPrimary'` for positive exponents and distinct
  primes remains open (Song–Wang arXiv:2611.38476 §§1.2–5;
  Malikiosis Theorem 10.9 / Lemma 10.3 / Proposition 10.4
  structure is other lines' work).  This file proves the
  prime-power boundary (§1), the indicator cycle dichotomy
  at primitive full mixed zeros (§2), the exponent-zero
  boundary and minimal-counterexample exponent positivity
  (§3), and unordered-from-ordered symmetrization (§4).
* Lower-group peeling inside the structural argument
  (pure layer ⇒ spectral pair at exponent sum one less,
  with tiling lifting back) is not proved here: the
  compiled interfaces (86B1 slice/divide for *tiling*,
  86C1 pure-difference equidistribution) do not directly
  give a spectral-pair descent, and no such descent is
  claimed.  The minimal-counterexample interface above is
  exactly the form into which such a descent would feed.
* Indicator dichotomy is at full levels only; at non-full
  levels the weighted 86C2 decomposition is the correct
  statement and is not upgraded here.
-/

#check @tilesWith_of_fuglede87A3
#check @primePower_tiles_both87A3
#check @primePower_tiles_both_of_spectralPair1_87A3
#check @indicator_cycle_decomp87A3
#check @fiber_cycle_decomp_of_full_mixed_zero87A3
#check @tiles_both_of_exp_zero_right87A3
#check @tiles_both_of_exp_zero_left87A3
#check @exists_minimal_counterexample_pos87A3
#check @spectralPair2_swap87A3
#check @hTwoPrimary'_of_ordered87A3

#print axioms tilesWith_of_fuglede87A3
#print axioms SpectralPair1.symm
#print axioms isSpectralPair_of_spectralPair1_87A3
#print axioms primePower_tiles_both87A3
#print axioms primePower_tiles_both_of_spectralPair1_87A3
#print axioms mem_rowCycle87A3
#print axioms mem_colCycle87A3
#print axioms card_rowCycle87A3
#print axioms card_colCycle87A3
#print axioms indicator_cycle_decomp87A3
#print axioms fiber_cycle_decomp_of_full_mixed_zero87A3
#print axioms fiber_card_dvd_of_full_mixed_zero87A3
#print axioms spectralPair2_swap87A3
#print axioms swapSet_swapSet87A3
#print axioms exists_tilesWith_of_swap87A3
#print axioms hTwoPrimary'_of_ordered87A3
#print axioms fst_injective_of_exp_zero87A3
#print axioms spectralPair1_fst_of_exp_zero87A3
#print axioms tilesWith_lift_exp_zero87A3
#print axioms tiles_both_of_exp_zero_right87A3
#print axioms tiles_both_of_exp_zero_left87A3
#print axioms exists_minimal_counterexample_pos87A3
#print axioms regression87A3

end Paqbr87A3
