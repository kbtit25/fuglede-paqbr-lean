module

public import Mathlib
public import PaqBRC.PaqbrBatch85D2

@[expose] public section

/-!
# Batch86 C2: Lam–Leung cycle/proportion/packing blocks

Dispatch: batch86 C (Song–Wang two-primary spectral⇒tile
endpoint, arXiv:2611.38476), line C2: the Lam–Leung cycle
vanishing / proportion / packing step.  Existing inputs, not
reproved: Batch83C1 complete-cycle Fourier vanishing
(`mask_cycle_eq_zero83C1`) and the §5.2 uniform-or-contained
proportion dichotomy (`proportion_dichotomy83C1`); Batch85D2
mixed-level additive child table
(`cnt_rectangle_eq_of_mixed_zero85D2`,
`rectangle_eq_of_fourier2_mixed_zero85D2`,
`rectangle_eq_of_spectralPair2_mixedDiff85D2`).

What is proved here, unconditionally (distinct primes `q r`,
either may be `2`; no cardinal divisibility assumed):

* **Cycle decomposition of an additive table**: a nonnegative
  integer `q × r` table with vanishing rectangle contrasts is
  a sum of a row-constant table and a column-constant table
  with nonnegative integer weights, normalized so one row
  weight is `0` (`additive_table_decomp86C2`).  Row-constant
  pieces are unions of complete `r`-cycles, column-constant
  pieces unions of complete `q`-cycles, in the Lam–Leung
  sense.
* **Proportion/packing semigroup**: hence the table total is
  `q * x + r * y` for explicit nonnegative `x y`
  (`additive_table_total_semigroup86C2`).
* **Lam–Leung conclusion at a mixed zero**: if a two-axis
  count mask vanishes at mixed level `(s,t)`, `s,t ≥ 1`, the
  total count lies in the semigroup `qℕ + rℕ`
  (`cnt_total_semigroup_of_mixed_zero86C2`); likewise
  `|X| ∈ qℕ + rℕ` for a set `X` with a mixed Fourier zero
  (`card_semigroup_of_fourier2_mixed_zero86C2`) and for a
  genuine `SpectralPair2` with a mixed-level spectrum
  difference (`card_semigroup_of_spectralPair2_mixedDiff86C2`).
  This is exactly the Lam–Leung total-count conclusion for
  orders `q^s r^t`, obtained through the 85D2 additive tables
  rather than assumed.
* **Packing gap**: a nonempty such `X` has `min q r ≤ |X|`,
  and below `q + r` its size is a pure-prime multiple
  (`min_le_card_of_mixed_zero86C2`,
  `card_pure_of_lt_add_of_mixed_zero86C2`).
* **Converse cycle vanishing**: an additive (row+column
  constant) table has vanishing phase sums at all primitive
  child phases (`phase_sum_eq_zero_of_additive86C2`), the
  converse direction to 85D2's rectangle extraction.

Residual (exact, NOT assumed): the full Song–Wang endpoint
`hTwoPrimary`/`hSongWang` remains open.  Still missing are
the Malikiosis minimal-counterexample structure, Lemmas
2.2–2.5 and 3.1–3.2, the §4 periodicity/commuting-projection
assembly beyond the cycle total-count conclusion proved
here, the §5.1 proportion denominator derivation from an
actual spectral pair (83C1 has the dichotomy conclusion
only), and the final assembly into an actual complement.
The one-axis cyclic form (coefficients on `ZMod (q^s * r^t)`
with a single primitive root) is not stated here; the
two-axis form above is the one consumed by `SpectralPair2`.
No supply Prop is introduced.
-/

namespace Paqbr86C2

open Finset

/-! ## Additive table = row cycles + column cycles -/

/-- **Cycle decomposition of an additive table**: a `q × r`
table of naturals (`q, r ≥ 1`) whose rectangle contrasts all
vanish decomposes as `m j k = A j + B k` with `A B` natural
valued and `A` normalized to vanish at some row `j0 < q`
(the row minimizing the first column).  `A j` is the number
of complete `r`-cycles in row `j` beyond the baseline row,
`B k` the baseline column profile, a union of `q`-cycles. -/
theorem additive_table_decomp86C2 {q r : ℕ} (hq : 0 < q)
    (hr : 0 < r) (m : ℕ → ℕ → ℕ)
    (hrect : ∀ j j' k k' : ℕ, j < q → j' < q → k < r → k' < r →
      m j k + m j' k' = m j k' + m j' k) :
    ∃ A B : ℕ → ℕ, ∃ j0 : ℕ, j0 < q ∧ A j0 = 0 ∧
      ∀ j k : ℕ, j < q → k < r → m j k = A j + B k := by
  classical
  obtain ⟨j0, hj0mem, hj0min⟩ :=
    Finset.exists_min_image (Finset.range q) (fun j => m j 0)
      ⟨0, Finset.mem_range.mpr hq⟩
  rw [Finset.mem_range] at hj0mem
  refine ⟨fun j => m j 0 - m j0 0, fun k => m j0 k, j0, hj0mem,
    Nat.sub_self _, ?_⟩
  intro j k hj hk
  have hmin : m j0 0 ≤ m j 0 :=
    hj0min j (Finset.mem_range.mpr hj)
  have h := hrect j j0 k 0 hj hj0mem hk hr
  show m j k = (m j 0 - m j0 0) + m j0 k
  omega

/-- **Table total in the Lam–Leung semigroup**: the total of
an additive `q × r` table of naturals is `q * x + r * y` for
explicit nonnegative `x = ∑ k, B k`, `y = ∑ j, A j` from the
cycle decomposition. -/
theorem additive_table_total_semigroup86C2 {q r : ℕ}
    (hq : 0 < q) (hr : 0 < r) (m : ℕ → ℕ → ℕ)
    (hrect : ∀ j j' k k' : ℕ, j < q → j' < q → k < r → k' < r →
      m j k + m j' k' = m j k' + m j' k) :
    ∃ x y : ℕ,
      (∑ j ∈ Finset.range q, ∑ k ∈ Finset.range r, m j k)
        = q * x + r * y := by
  obtain ⟨A, B, _j0, _hj0, _hA0, hm⟩ :=
    additive_table_decomp86C2 hq hr m hrect
  refine ⟨∑ k ∈ Finset.range r, B k, ∑ j ∈ Finset.range q, A j, ?_⟩
  have hsum : (∑ j ∈ Finset.range q, ∑ k ∈ Finset.range r, m j k)
      = ∑ j ∈ Finset.range q, ∑ k ∈ Finset.range r, (A j + B k) := by
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro k hk
    exact hm j k (Finset.mem_range.mp hj) (Finset.mem_range.mp hk)
  rw [hsum]
  rw [Finset.sum_congr rfl (g := fun j =>
    r * A j + ∑ k ∈ Finset.range r, B k) (fun j _ => by
    rw [Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, smul_eq_mul])]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, smul_eq_mul]
  ring

/-! ## From child tables to the total count -/

/-- Natural-valued child decomposition of a prime-power range
sum (cast form of `Paqbr85D2.sum_range_pow_decomp85D2`). -/
theorem sum_range_pow_decomp_nat86C2 {ℓ s : ℕ} (hℓ : ℓ.Prime)
    (hs : 1 ≤ s) (F : ℕ → ℕ) :
    (∑ i ∈ Finset.range (ℓ ^ s), F i)
      = ∑ g ∈ Finset.range (ℓ ^ (s - 1)),
          ∑ j ∈ Finset.range ℓ, F (g + j * ℓ ^ (s - 1)) := by
  have h := Paqbr85D2.sum_range_pow_decomp85D2 hℓ hs
    (fun i => (F i : ℂ))
  have h2 : ((∑ i ∈ Finset.range (ℓ ^ s), F i : ℕ) : ℂ)
      = ((∑ g ∈ Finset.range (ℓ ^ (s - 1)),
          ∑ j ∈ Finset.range ℓ, F (g + j * ℓ ^ (s - 1)) : ℕ) : ℂ) := by
    push_cast
    exact h
  exact_mod_cast h2

/-- **Total semigroup from additive child tables**: if every
`(g,h)` child table of a two-axis count `cnt` (levels
`s,t ≥ 1`) is additive, the total count over
`range (q^s) × range (r^t)` lies in `qℕ + rℕ`.  This is the
assembly step consuming the 85D2 rectangle conclusion at
every lower-prefix pair. -/
theorem total_semigroup_of_rectangle_tables86C2 {q r s t : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (cnt : ℕ → ℕ → ℕ)
    (hrect : ∀ g h : ℕ, g < q ^ (s - 1) → h < r ^ (t - 1) →
      ∀ j j' k k' : ℕ, j < q → j' < q → k < r → k' < r →
        cnt (g + j * q ^ (s - 1)) (h + k * r ^ (t - 1))
            + cnt (g + j' * q ^ (s - 1)) (h + k' * r ^ (t - 1))
          = cnt (g + j * q ^ (s - 1)) (h + k' * r ^ (t - 1))
            + cnt (g + j' * q ^ (s - 1)) (h + k * r ^ (t - 1))) :
    ∃ x y : ℕ,
      (∑ i ∈ Finset.range (q ^ s), ∑ j ∈ Finset.range (r ^ t),
          cnt i j)
        = q * x + r * y := by
  classical
  -- Per-table semigroup data, chosen uniformly in `(g,h)`.
  have hex : ∀ g h : ℕ, ∃ x y : ℕ,
      g < q ^ (s - 1) → h < r ^ (t - 1) →
        (∑ j ∈ Finset.range q, ∑ k ∈ Finset.range r,
            cnt (g + j * q ^ (s - 1)) (h + k * r ^ (t - 1)))
          = q * x + r * y := by
    intro g h
    by_cases hg : g < q ^ (s - 1)
    · by_cases hh : h < r ^ (t - 1)
      · obtain ⟨x, y, hxy⟩ := additive_table_total_semigroup86C2
          hq.pos hr.pos
          (fun j k => cnt (g + j * q ^ (s - 1))
            (h + k * r ^ (t - 1)))
          (fun j j' k k' hj hj' hk hk' =>
            hrect g h hg hh j j' k k' hj hj' hk hk')
        exact ⟨x, y, fun _ _ => hxy⟩
      · exact ⟨0, 0, fun _ hh' => absurd hh' hh⟩
    · exact ⟨0, 0, fun hg' _ => absurd hg' hg⟩
  choose X Y hXY using hex
  refine ⟨∑ g ∈ Finset.range (q ^ (s - 1)),
      ∑ h ∈ Finset.range (r ^ (t - 1)), X g h,
    ∑ g ∈ Finset.range (q ^ (s - 1)),
      ∑ h ∈ Finset.range (r ^ (t - 1)), Y g h, ?_⟩
  -- Decompose the total into child tables.
  have hdecomp : (∑ i ∈ Finset.range (q ^ s),
        ∑ j ∈ Finset.range (r ^ t), cnt i j)
      = ∑ g ∈ Finset.range (q ^ (s - 1)),
          ∑ h ∈ Finset.range (r ^ (t - 1)),
            ∑ j ∈ Finset.range q, ∑ k ∈ Finset.range r,
              cnt (g + j * q ^ (s - 1)) (h + k * r ^ (t - 1)) := by
    rw [sum_range_pow_decomp_nat86C2 hq hs
      (fun i => ∑ j ∈ Finset.range (r ^ t), cnt i j)]
    apply Finset.sum_congr rfl
    intro g _
    rw [Finset.sum_congr rfl (g := fun j =>
      ∑ h ∈ Finset.range (r ^ (t - 1)), ∑ k ∈ Finset.range r,
        cnt (g + j * q ^ (s - 1)) (h + k * r ^ (t - 1)))
      (fun j _ => sum_range_pow_decomp_nat86C2 hr ht
        (fun j' => cnt (g + j * q ^ (s - 1)) j'))]
    exact Finset.sum_comm
  rw [hdecomp]
  rw [Finset.sum_congr rfl (g := fun g =>
    ∑ h ∈ Finset.range (r ^ (t - 1)), (q * X g h + r * Y g h))
    (fun g hg => Finset.sum_congr rfl (fun h hh =>
      hXY g h (Finset.mem_range.mp hg) (Finset.mem_range.mp hh)))]
  have hfact : ∀ (F : ℕ → ℕ → ℕ) (a : ℕ),
      (∑ g ∈ Finset.range (q ^ (s - 1)),
          ∑ h ∈ Finset.range (r ^ (t - 1)), a * F g h)
        = a * ∑ g ∈ Finset.range (q ^ (s - 1)),
            ∑ h ∈ Finset.range (r ^ (t - 1)), F g h := by
    intro F a
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl (g := fun g =>
    (∑ h ∈ Finset.range (r ^ (t - 1)), q * X g h)
      + ∑ h ∈ Finset.range (r ^ (t - 1)), r * Y g h)
    (fun g _ => Finset.sum_add_distrib),
    Finset.sum_add_distrib, hfact X q, hfact Y r]

/-- **Lam–Leung total-count conclusion at a mixed zero**
(count-mask form): if the count mask of `cnt` vanishes at
mixed level `(s,t)`, `s,t ≥ 1`, with unit frequency exponents
(distinct primes `q r`, either may be `2`), then the total
count is in the semigroup `qℕ + rℕ`.  No divisibility of the
total by `q` or `r` separately is claimed or assumed. -/
theorem cnt_total_semigroup_of_mixed_zero86C2 {q r s t : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (hs : 1 ≤ s) (ht : 1 ≤ t)
    {ζ η : ℂ} (hζ : IsPrimitiveRoot ζ (q ^ s))
    (hη : IsPrimitiveRoot η (r ^ t))
    (cnt : ℕ → ℕ → ℕ) (u v : ℕ)
    (hu : Nat.Coprime u q) (hv : Nat.Coprime v r)
    (hsum : ∑ i ∈ Finset.range (q ^ s), ∑ j ∈ Finset.range (r ^ t),
        (cnt i j : ℂ) * ζ ^ (u * i) * η ^ (v * j) = 0) :
    ∃ x y : ℕ,
      (∑ i ∈ Finset.range (q ^ s), ∑ j ∈ Finset.range (r ^ t),
          cnt i j)
        = q * x + r * y :=
  total_semigroup_of_rectangle_tables86C2 hq hr hs ht cnt
    (fun _g _h hg hh _j _j' _k _k' hj hj' hk hk' =>
      Paqbr85D2.cnt_rectangle_eq_of_mixed_zero85D2 hq hr hqr hs ht
        hζ hη cnt u v hu hv hsum hg hh hj hj' hk hk')

/-! ## Set form: `|X| ∈ qℕ + rℕ` -/

/-- **Card semigroup from additive residue tables**: if every
`(g,h)` residue child table of `X` modulo `(q^s, r^t)` is
additive, then `|X| ∈ qℕ + rℕ`. -/
theorem card_semigroup_of_rectangle86C2 {q r b c s t : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hs : 1 ≤ s) (ht : 1 ≤ t)
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (X : Finset (ZMod (q ^ b) × ZMod (r ^ c)))
    (hrect : ∀ g h : ℕ, g < q ^ (s - 1) → h < r ^ (t - 1) →
      ∀ j j' k k' : ℕ, j < q → j' < q → k < r → k' < r →
        (X.filter (fun x => x.1.val % q ^ s = g + j * q ^ (s - 1)
            ∧ x.2.val % r ^ t = h + k * r ^ (t - 1))).card
          + (X.filter (fun x => x.1.val % q ^ s = g + j' * q ^ (s - 1)
            ∧ x.2.val % r ^ t = h + k' * r ^ (t - 1))).card
        = (X.filter (fun x => x.1.val % q ^ s = g + j * q ^ (s - 1)
            ∧ x.2.val % r ^ t = h + k' * r ^ (t - 1))).card
          + (X.filter (fun x => x.1.val % q ^ s = g + j' * q ^ (s - 1)
            ∧ x.2.val % r ^ t = h + k * r ^ (t - 1))).card) :
    ∃ x y : ℕ, X.card = q * x + r * y := by
  classical
  set cnt : ℕ → ℕ → ℕ := fun i j =>
    (X.filter (fun x => x.1.val % q ^ s = i
      ∧ x.2.val % r ^ t = j)).card with hcntdef
  obtain ⟨x, y, hxy⟩ :=
    total_semigroup_of_rectangle_tables86C2 hq hr hs ht cnt
      (fun g h hg hh j j' k k' hj hj' hk hk' =>
        hrect g h hg hh j j' k k' hj hj' hk hk')
  refine ⟨x, y, ?_⟩
  rw [← hxy]
  -- `|X|` is the sum of its residue-class counts mod `(q^s, r^t)`.
  have hcard : X.card
      = ∑ p ∈ Finset.range (q ^ s) ×ˢ Finset.range (r ^ t),
          (X.filter (fun x =>
            (x.1.val % q ^ s, x.2.val % r ^ t) = p)).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro x _
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt _ (pow_pos hq.pos s)),
        Finset.mem_range.mpr (Nat.mod_lt _ (pow_pos hr.pos t))⟩
  rw [hcard, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1

/-- **Lam–Leung conclusion for a set with a mixed Fourier
zero**: `X ⊆ ZMod (q^b) × ZMod (r^c)` vanishing at the mixed
frequency of levels `1 ≤ s ≤ b`, `1 ≤ t ≤ c` with unit
exponents has `|X| = q * x + r * y`.  Distinct primes, either
may be `2`. -/
theorem card_semigroup_of_fourier2_mixed_zero86C2
    {q r b c s t : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (hs : 1 ≤ s) (hsb : s ≤ b) (ht : 1 ≤ t) (htc : t ≤ c)
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (X : Finset (ZMod (q ^ b) × ZMod (r ^ c))) (u v : ℕ)
    (hu : Nat.Coprime u q) (hv : Nat.Coprime v r)
    (hzero : Paqbr83C3.fourier2 X
        (((q ^ (b - s) * u : ℕ) : ZMod (q ^ b)),
          ((r ^ (c - t) * v : ℕ) : ZMod (r ^ c))) = 0) :
    ∃ x y : ℕ, X.card = q * x + r * y :=
  card_semigroup_of_rectangle86C2 hq hr hs ht X
    (fun _g _h hg hh _j _j' _k _k' hj hj' hk hk' =>
      Paqbr85D2.rectangle_eq_of_fourier2_mixed_zero85D2 hq hr hqr
        hs hsb ht htc X u v hu hv hzero hg hh hj hj' hk hk')

/-- **Lam–Leung conclusion from a mixed spectral
difference**: for a genuine `SpectralPair2 X Y`, a mixed-level
difference of two distinct spectrum points forces
`|X| = q * x + r * y` (hence also `|Y|`, the shores having
equal size).  This is the proportion/packing input the
Song–Wang §4–§5 assembly consumes; it does not by itself
give a complement. -/
theorem card_semigroup_of_spectralPair2_mixedDiff86C2
    {q r b c s t : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (hs : 1 ≤ s) (hsb : s ≤ b) (ht : 1 ≤ t) (htc : t ≤ c)
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    {X Y : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr83C3.SpectralPair2 X Y)
    {y z : ZMod (q ^ b) × ZMod (r ^ c)}
    (hy : y ∈ Y) (hz : z ∈ Y) (hyz : y ≠ z)
    (u v : ℕ) (hu : Nat.Coprime u q) (hv : Nat.Coprime v r)
    (hdiff : z - y = (((q ^ (b - s) * u : ℕ) : ZMod (q ^ b)),
      ((r ^ (c - t) * v : ℕ) : ZMod (r ^ c)))) :
    ∃ x y' : ℕ, X.card = q * x + r * y' :=
  card_semigroup_of_rectangle86C2 hq hr hs ht X
    (fun _g _hh hg hhh _j _j' _k _k' hj hj' hk hk' =>
      Paqbr85D2.rectangle_eq_of_spectralPair2_mixedDiff85D2 hq hr
        hqr hs hsb ht htc h hy hz hyz u v hu hv hdiff hg hhh
        hj hj' hk hk')

/-! ## Packing consequences -/

/-- **Packing lower bound**: a nonempty set with a mixed
Fourier zero (levels `≥ 1` on both axes) has at least
`min q r` points; in particular no mixed zero occurs for
`0 < |X| < min q r`, including when one prime is `2`. -/
theorem min_le_card_of_mixed_zero86C2 {q r b c s t : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (hs : 1 ≤ s) (hsb : s ≤ b) (ht : 1 ≤ t) (htc : t ≤ c)
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (X : Finset (ZMod (q ^ b) × ZMod (r ^ c))) (u v : ℕ)
    (hu : Nat.Coprime u q) (hv : Nat.Coprime v r)
    (hzero : Paqbr83C3.fourier2 X
        (((q ^ (b - s) * u : ℕ) : ZMod (q ^ b)),
          ((r ^ (c - t) * v : ℕ) : ZMod (r ^ c))) = 0)
    (hX : X.Nonempty) :
    min q r ≤ X.card := by
  obtain ⟨x, y, hxy⟩ := card_semigroup_of_fourier2_mixed_zero86C2
    hq hr hqr hs hsb ht htc X u v hu hv hzero
  have hcard : 0 < X.card := Finset.card_pos.mpr hX
  by_cases hx : x = 0
  · have hy : 1 ≤ y := by
      by_contra hy
      have hy0 : y = 0 := by omega
      have h2 : q * x = 0 := by simp [hx]
      have h3 : r * y = 0 := by simp [hy0]
      omega
    have h1 : r ≤ r * y := Nat.le_mul_of_pos_right r (by omega)
    omega
  · have hx1 : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr hx
    have h1 : q ≤ q * x := Nat.le_mul_of_pos_right q (by omega)
    omega

/-- **Packing dichotomy below `q + r`**: a set with a mixed
Fourier zero and `|X| < q + r` has pure-prime size: `|X|` is
a multiple of `q` alone or of `r` alone (the mixed term
`q * x + r * y` with both `x y ≥ 1` already reaches `q + r`). -/
theorem card_pure_of_lt_add_of_mixed_zero86C2 {q r b c s t : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (hs : 1 ≤ s) (hsb : s ≤ b) (ht : 1 ≤ t) (htc : t ≤ c)
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (X : Finset (ZMod (q ^ b) × ZMod (r ^ c))) (u v : ℕ)
    (hu : Nat.Coprime u q) (hv : Nat.Coprime v r)
    (hzero : Paqbr83C3.fourier2 X
        (((q ^ (b - s) * u : ℕ) : ZMod (q ^ b)),
          ((r ^ (c - t) * v : ℕ) : ZMod (r ^ c))) = 0)
    (hlt : X.card < q + r) :
    (∃ x : ℕ, X.card = q * x) ∨ ∃ y : ℕ, X.card = r * y := by
  obtain ⟨x, y, hxy⟩ := card_semigroup_of_fourier2_mixed_zero86C2
    hq hr hqr hs hsb ht htc X u v hu hv hzero
  by_cases hx : x = 0
  · right
    exact ⟨y, by rw [hxy, hx]; simp⟩
  · by_cases hy : y = 0
    · left
      exact ⟨x, by rw [hxy, hy]; simp⟩
    · exfalso
      have hx1 : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr hx
      have hy1 : 1 ≤ y := Nat.one_le_iff_ne_zero.mpr hy
      have h1 : q ≤ q * x := Nat.le_mul_of_pos_right q (by omega)
      have h2 : r ≤ r * y := Nat.le_mul_of_pos_right r (by omega)
      omega

/-! ## Converse: additive tables vanish at primitive phases -/

/-- **Cycle vanishing, table form (converse to 85D2 rectangle
extraction)**: a row+column constant table `A j + B k` has
vanishing phase sum at every primitive child phase
`(ω^a, η^b)`, `1 ≤ a < q`, `1 ≤ b < r`, `ω` primitive `q`-th,
`η` primitive `r`-th root, `q r` prime.  Each summand is a
union of complete cycles, matching Batch83C1
`mask_cycle_eq_zero83C1`. -/
theorem phase_sum_eq_zero_of_additive86C2 {q r : ℕ}
    (hq : q.Prime) (hr : r.Prime)
    {ω η : ℂ} (hω : IsPrimitiveRoot ω q)
    (hη : IsPrimitiveRoot η r) (A B : ℕ → ℕ)
    {a b : ℕ} (ha1 : 1 ≤ a) (haq : a < q)
    (hb1 : 1 ≤ b) (hbr : b < r) :
    ∑ j ∈ Finset.range q, ∑ k ∈ Finset.range r,
        ((A j + B k : ℕ) : ℂ) * ω ^ (a * j) * η ^ (b * k) = 0 := by
  have hcopA : Nat.Coprime a q :=
    (hq.coprime_iff_not_dvd).mpr (fun hdvd => by
      have := Nat.le_of_dvd (by omega) hdvd; omega) |>.symm
  have hcopB : Nat.Coprime b r :=
    (hr.coprime_iff_not_dvd).mpr (fun hdvd => by
      have := Nat.le_of_dvd (by omega) hdvd; omega) |>.symm
  have hgeomω : ∑ j ∈ Finset.range q, ω ^ (a * j) = 0 := by
    have hprim : IsPrimitiveRoot (ω ^ a) q :=
      hω.pow_of_coprime a hcopA
    rw [Finset.sum_congr rfl (g := fun j => (ω ^ a) ^ j)
      (fun j _ => by rw [pow_mul])]
    exact hprim.geom_sum_eq_zero (by omega)
  have hgeomη : ∑ k ∈ Finset.range r, η ^ (b * k) = 0 := by
    have hprim : IsPrimitiveRoot (η ^ b) r :=
      hη.pow_of_coprime b hcopB
    rw [Finset.sum_congr rfl (g := fun k => (η ^ b) ^ k)
      (fun k _ => by rw [pow_mul])]
    exact hprim.geom_sum_eq_zero (by omega)
  have hexpand : ∀ j k : ℕ,
      ((A j + B k : ℕ) : ℂ) * ω ^ (a * j) * η ^ (b * k)
        = ((A j : ℂ) * ω ^ (a * j)) * η ^ (b * k)
          + ω ^ (a * j) * ((B k : ℂ) * η ^ (b * k)) := by
    intro j k
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun j _ =>
    Finset.sum_congr rfl (fun k _ => hexpand j k))]
  rw [Finset.sum_congr rfl (g := fun j =>
    (∑ k ∈ Finset.range r, ((A j : ℂ) * ω ^ (a * j)) * η ^ (b * k))
      + ∑ k ∈ Finset.range r,
          ω ^ (a * j) * ((B k : ℂ) * η ^ (b * k)))
    (fun j _ => Finset.sum_add_distrib), Finset.sum_add_distrib]
  have hfirst : (∑ j ∈ Finset.range q,
        ∑ k ∈ Finset.range r,
          ((A j : ℂ) * ω ^ (a * j)) * η ^ (b * k)) = 0 := by
    rw [Finset.sum_congr rfl (g := fun j =>
      ((A j : ℂ) * ω ^ (a * j))
        * ∑ k ∈ Finset.range r, η ^ (b * k))
      (fun j _ => (Finset.mul_sum ..).symm), hgeomη]
    simp
  have hsecond : (∑ j ∈ Finset.range q,
        ∑ k ∈ Finset.range r,
          ω ^ (a * j) * ((B k : ℂ) * η ^ (b * k))) = 0 := by
    rw [Finset.sum_congr rfl (g := fun j =>
      ω ^ (a * j)
        * ∑ k ∈ Finset.range r, (B k : ℂ) * η ^ (b * k))
      (fun j _ => (Finset.mul_sum ..).symm),
      ← Finset.sum_mul, hgeomω]
    simp
  rw [hfirst, hsecond, add_zero]

/-! ## Regression -/

/-- Regression, truly calling the main steps at `q = 2, r = 3`:
(1) the count mask `cnt i j = if j < 2 then 1 else 0` vanishes
at the mixed level `(1,1)` (as in 85D2), so its total `4` lies
in `2ℕ + 3ℕ`; (2) the additive table `A j + B k = j + k` has
vanishing primitive phase sum at `(-1, stdAddChar 1)`;
(3) the empty set's card lies in `2ℕ + 3ℕ` via the set form. -/
theorem regression86C2 :
    (∃ x y : ℕ, 4 = 2 * x + 3 * y)
      ∧ (∑ j ∈ Finset.range 2, ∑ k ∈ Finset.range 3,
          ((j + k : ℕ) : ℂ) * (-1 : ℂ) ^ (1 * j)
            * (ZMod.stdAddChar (1 : ZMod 3)) ^ (1 * k) = 0)
      ∧ (∃ x y : ℕ,
          (∅ : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))).card
            = 2 * x + 3 * y) := by
  have hη : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod (3 ^ 1)))
      (3 ^ 1) := Paqbr84C1.isPrimitiveRoot_stdAddChar_one
  have hζ : IsPrimitiveRoot (-1 : ℂ) (2 ^ 1) := by
    rw [pow_one]
    constructor
    · norm_num
    · intro l hl
      by_contra hdvd
      have hodd : Odd l := by
        rw [Nat.odd_iff]
        omega
      rw [hodd.neg_one_pow] at hl
      norm_num at hl
  have hsum : ∑ i ∈ Finset.range (2 ^ 1),
        ∑ j ∈ Finset.range (3 ^ 1),
          (((fun i j : ℕ => if j < 2 then 1 else 0) i j : ℕ) : ℂ)
            * (-1 : ℂ) ^ (1 * i)
            * (ZMod.stdAddChar (1 : ZMod (3 ^ 1))) ^ (1 * j) = 0 := by
    norm_num [Finset.sum_range_succ]
    ring
  obtain ⟨x, y, hxy⟩ := cnt_total_semigroup_of_mixed_zero86C2
    (s := 1) (t := 1) Nat.prime_two (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hζ hη
    (fun i j : ℕ => if j < 2 then 1 else 0) 1 1 (by norm_num)
    (by norm_num) hsum
  have htotal : (∑ i ∈ Finset.range (2 ^ 1),
        ∑ j ∈ Finset.range (3 ^ 1),
          (fun i j : ℕ => if j < 2 then 1 else 0) i j) = 4 := by
    decide
  refine ⟨⟨x, y, by rw [← htotal]; exact hxy⟩, ?_, ?_⟩
  · have h := phase_sum_eq_zero_of_additive86C2 (q := 2) (r := 3)
      Nat.prime_two
      (by norm_num) (ω := (-1 : ℂ))
      (η := ZMod.stdAddChar (1 : ZMod 3))
      (by simpa using hζ) (by simpa using hη)
      (fun j => j) (fun k => k) (a := 1) (b := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact h
  · exact card_semigroup_of_fourier2_mixed_zero86C2
      (q := 2) (r := 3) (b := 1) (c := 1)
      (s := 1) (t := 1) Nat.prime_two (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ∅ 1 1 (by norm_num) (by norm_num)
      (by simp [Paqbr83C3.fourier2])

#print axioms additive_table_decomp86C2
#print axioms additive_table_total_semigroup86C2
#print axioms sum_range_pow_decomp_nat86C2
#print axioms total_semigroup_of_rectangle_tables86C2
#print axioms cnt_total_semigroup_of_mixed_zero86C2
#print axioms card_semigroup_of_rectangle86C2
#print axioms card_semigroup_of_fourier2_mixed_zero86C2
#print axioms card_semigroup_of_spectralPair2_mixedDiff86C2
#print axioms min_le_card_of_mixed_zero86C2
#print axioms card_pure_of_lt_add_of_mixed_zero86C2
#print axioms phase_sum_eq_zero_of_additive86C2
#print axioms regression86C2

end Paqbr86C2
