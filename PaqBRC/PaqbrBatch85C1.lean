module

public import PaqBRC.PaqbrBatch84D1
public import PaqBRC.PaqbrBatch84D2

@[expose] public section

namespace Paqbr85C1

open Finset

/-!
# Batch85 C1: actual reverse assembly — CRT identity, terminal slice
transport, literal `hR1`

Paper: `coordination/papers/paqbr/PAQBR-terminal-reverse.md` R1/R2;
dispatch Batch85 §C.  Batch84 D1 proved the terminal digit theorem
unconditionally on `ZMod s × ZMod N` (`s ∤ N`); Batch84 D2's top
still takes the R1-data supplier `hR1` as a hypothesis for tiles in
`ZMod r × (ZMod (p^a) × ZMod (q^b))`.  This module discharges that
supplier literally: with `N = q^b * r^c`, the actual CRT identity
`ZMod (q^b * r^c) ≃+ ZMod (q^b) × ZMod (r^c)` transports a product
tile to `ZMod s × ZMod N`, D1 applies (`s ∤ q^b * r^c` for distinct
primes), and the terminal `E`/`C`/`D` slices are transported back
along the same CRT map.  No supply function is assumed.  The reverse
assembly then consumes only the genuine two-primary tiling→CM
endpoint, stated literally; there is no `hReverse` placeholder.
-/

/-- Actual CRT identity, additive form:
`ZMod (q^b * r^c) ≃+ ZMod (q^b) × ZMod (r^c)` for coprime factors.
This is `ZMod.chineseRemainder` (Batch83C3 `crtPhi`) as an additive
equivalence — the literal identity between the `ZMod N` side of
Batch84 D1 (`N = q^b * r^c`) and the two-primary product side. -/
def crt85C1 {q r b c : ℕ} (h : (q ^ b).Coprime (r ^ c)) :
    ZMod (q ^ b * r ^ c) ≃+ ZMod (q ^ b) × ZMod (r ^ c) :=
  (Paqbr83C3.crtPhi h).toAddEquiv

/-- CRT identity on elements: reduction of the representative modulo
each prime power. -/
theorem crt85C1_apply {q r b c : ℕ} [NeZero (q ^ b)] [NeZero (r ^ c)]
    (h : (q ^ b).Coprime (r ^ c)) (x : ZMod (q ^ b * r ^ c)) :
    crt85C1 h x = ((x.val : ZMod (q ^ b)), (x.val : ZMod (r ^ c))) :=
  Paqbr83C3.crtPhi_apply h x

/-- CRT identity on natural casts: `k ↦ (k mod q^b, k mod r^c)` in
cast form. -/
theorem crt85C1_natCast {q r b c : ℕ} (h : (q ^ b).Coprime (r ^ c))
    (k : ℕ) :
    crt85C1 h (k : ZMod (q ^ b * r ^ c))
      = ((k : ZMod (q ^ b)), (k : ZMod (r ^ c))) := by
  show Paqbr83C3.crtPhi h (k : ZMod (q ^ b * r ^ c)) = _
  rw [map_natCast]
  rfl

/-- The two prime powers are coprime for distinct primes `q ≠ r`
(any exponents, including `0`). -/
theorem coprime_pow85C1 {q r b c : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r) : (q ^ b).Coprime (r ^ c) :=
  Nat.Coprime.pow b c ((Nat.coprime_primes hq hr).mpr hqr)

/-- `s ∤ q^b * r^c` for a prime `s` distinct from both `q` and `r`:
the exact `s ∤ N` input of Batch84 D1 at `N = q^b * r^c`. -/
theorem not_dvd_pow_mul85C1 {s q r b c : ℕ} (hs : s.Prime)
    (hq : q.Prime) (hr : r.Prime) (hsq : s ≠ q) (hsr : s ≠ r) :
    ¬ s ∣ q ^ b * r ^ c := by
  intro h
  rcases (Nat.Prime.dvd_mul hs).mp h with h1 | h1
  · exact hsq ((Nat.prime_dvd_prime_iff_eq hs hq).mp
      (hs.dvd_of_dvd_pow h1))
  · exact hsr ((Nat.prime_dvd_prime_iff_eq hs hr).mp
      (hs.dvd_of_dvd_pow h1))

/-- Transport of a product tile to the cyclic side: the additive
equivalence `ZMod s × (ZMod (q^b) × ZMod (r^c)) ≃+
ZMod s × ZMod (q^b * r^c)`, identity on the terminal coordinate and
inverse CRT on the two-primary coordinate. -/
def toCyclic85C1 {s q r b c : ℕ} (h : (q ^ b).Coprime (r ^ c)) :
    (ZMod s × (ZMod (q ^ b) × ZMod (r ^ c)))
      ≃+ (ZMod s × ZMod (q ^ b * r ^ c)) :=
  AddEquiv.prodCongr (AddEquiv.refl (ZMod s)) (crt85C1 h).symm

theorem toCyclic85C1_apply {s q r b c : ℕ}
    (h : (q ^ b).Coprime (r ^ c))
    (x : ZMod s × (ZMod (q ^ b) × ZMod (r ^ c))) :
    toCyclic85C1 h x = (x.1, (crt85C1 h).symm x.2) := rfl

/-- Slice transport: the literal chart of a product set `X` at label
`i` is the CRT image of the Batch84 D1 slice of the transported set.
This is the `E`/`C` slice identity used in both shore cases. -/
theorem chartOf_eq_image_slice85C1 {s q r b c : ℕ}
    (h : (q ^ b).Coprime (r ^ c))
    (X : Finset (ZMod s × (ZMod (q ^ b) × ZMod (r ^ c))))
    (i : ZMod s) :
    Paqbr83C3.chartOf X i
      = (Paqbr84D1.slice84D1 (X.image (toCyclic85C1 h)) i).image
          (crt85C1 h) := by
  classical
  ext x
  rw [Paqbr83C3.mem_chartOf]
  constructor
  · intro hx
    refine Finset.mem_image.mpr
      ⟨(crt85C1 h).symm x, ?_, by simp⟩
    rw [Paqbr84D1.slice84D1]
    refine Finset.mem_image.mpr ⟨(i, (crt85C1 h).symm x), ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨?_, rfl⟩
    refine Finset.mem_image.mpr ⟨(i, x), hx, ?_⟩
    rfl
  · intro hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    rw [Paqbr84D1.slice84D1] at ht
    obtain ⟨⟨i', t'⟩, hmem, rfl⟩ := Finset.mem_image.mp ht
    rw [Finset.mem_filter] at hmem
    obtain ⟨hmem, rfl⟩ := hmem
    obtain ⟨⟨i'', x''⟩, hx'', heq⟩ := Finset.mem_image.mp hmem
    have h1 : i'' = i' := congrArg Prod.fst heq
    have h2 : (crt85C1 h).symm x'' = t' := congrArg Prod.snd heq
    subst h1
    have : x'' = crt85C1 h t' := by
      rw [← h2]
      simp
    rw [this] at hx''
    exact hx''

/-- Reassembly transport: a product set is the chart set of its
transported D1 slices. -/
theorem eq_chartSet_image_slice85C1 {s q r b c : ℕ} [NeZero s]
    (h : (q ^ b).Coprime (r ^ c))
    (X : Finset (ZMod s × (ZMod (q ^ b) × ZMod (r ^ c)))) :
    X = Paqbr82D2.chartSet
      (fun i => (Paqbr84D1.slice84D1 (X.image (toCyclic85C1 h)) i).image
        (crt85C1 h)) := by
  calc X = Paqbr82D2.chartSet (Paqbr83C3.chartOf X) :=
        (Paqbr83C3.chartSet_chartOf X).symm
    _ = Paqbr82D2.chartSet
          (fun i => (Paqbr84D1.slice84D1
            (X.image (toCyclic85C1 h)) i).image (crt85C1 h)) := by
        congr 1
        funext i
        exact chartOf_eq_image_slice85C1 h X i

/-- Disjointness transport: CRT images of disjoint D1 slices are
disjoint (CRT is injective). -/
theorem disjoint_image_crt85C1 {q r b c : ℕ}
    (h : (q ^ b).Coprime (r ^ c))
    {A B : Finset (ZMod (q ^ b * r ^ c))} (hdisj : Disjoint A B) :
    Disjoint (A.image (crt85C1 h)) (B.image (crt85C1 h)) := by
  classical
  rw [Finset.disjoint_left] at hdisj ⊢
  intro x hx hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b', hb, heq⟩ := Finset.mem_image.mp hy
  exact hdisj ha ((crt85C1 h).injective heq ▸ hb)

/-- Common-complement transport: `D = ⋃ i, E_i` on the cyclic side
transports to the same identity for the CRT images. -/
theorem image_biUnion_crt85C1 {s q r b c : ℕ} [NeZero s]
    (h : (q ^ b).Coprime (r ^ c))
    (E : ZMod s → Finset (ZMod (q ^ b * r ^ c))) :
    (Finset.univ.biUnion E).image (crt85C1 h)
      = Finset.univ.biUnion (fun i => (E i).image (crt85C1 h)) := by
  classical
  ext x
  simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨t, ⟨i, hi⟩, rfl⟩
    exact ⟨i, t, hi, rfl⟩
  · rintro ⟨i, t, hi, rfl⟩
    exact ⟨t, ⟨i, hi⟩, rfl⟩

/-- Tiling transport for the common complement: if `D₀` tiles the
cyclic `H = ZMod (q^b * r^c)` against a slice, their CRT images tile
the two-primary product.  (`TilesWith83` and `TilesWith` are the
same unique-representation predicate.) -/
theorem tilesWith_image_crt85C1 {q r b c : ℕ}
    (h : (q ^ b).Coprime (r ^ c))
    {D₀ C₀ : Finset (ZMod (q ^ b * r ^ c))}
    (htile : Paqbr83C2.TilesWith83 D₀ C₀) :
    Paqbr82D2.TilesWith (D₀.image (crt85C1 h))
      (C₀.image (crt85C1 h)) :=
  Paqbr83C3.tilesWith_image_addEquiv (crt85C1 h) htile


/-- One shore of the terminal transport: given D1 data on the cyclic
side for graph shore `A` and equal-chart shore `B` (slices of the
transported sets, common complement `D₀`, equal chart cardinality
`m`), the CRT images `E`, `C`, `D` satisfy the product-side shore
conclusion, with `E`/`C` literally the charts of `A`/`B`. -/
theorem terminal_shore85C1 {s q r b c : ℕ} [NeZero s]
    (hcop : (q ^ b).Coprime (r ^ c))
    (A B : Finset (ZMod s × (ZMod (q ^ b) × ZMod (r ^ c))))
    (D₀ : Finset (ZMod (q ^ b * r ^ c))) (m : ℕ)
    (hCcard : ∀ j, (Paqbr84D1.slice84D1
      (B.image (toCyclic85C1 hcop)) j).card = m)
    (hDtiles : ∀ j, Paqbr83C2.TilesWith83 D₀
      (Paqbr84D1.slice84D1 (B.image (toCyclic85C1 hcop)) j))
    (hdisj : ∀ i i', i ≠ i' → Disjoint
      (Paqbr84D1.slice84D1 (A.image (toCyclic85C1 hcop)) i)
      (Paqbr84D1.slice84D1 (A.image (toCyclic85C1 hcop)) i'))
    (hDdef : D₀ = Finset.univ.biUnion
      (Paqbr84D1.slice84D1 (A.image (toCyclic85C1 hcop)))) :
    ∃ (E C : ZMod s → Finset (ZMod (q ^ b) × ZMod (r ^ c)))
      (D : Finset (ZMod (q ^ b) × ZMod (r ^ c))),
      (A = Paqbr82D2.chartSet E
        ∧ (∀ i, E i = Paqbr83C3.chartOf A i)
        ∧ ∀ j, C j = Paqbr83C3.chartOf B j)
      ∧ (∀ i i', i ≠ i' → Disjoint (E i) (E i'))
      ∧ D = Finset.univ.biUnion E
      ∧ (∀ j, Paqbr82D2.TilesWith D (C j))
      ∧ ∀ j, (C j).card = m := by
  classical
  refine ⟨fun i => (Paqbr84D1.slice84D1
      (A.image (toCyclic85C1 hcop)) i).image (crt85C1 hcop),
    fun j => (Paqbr84D1.slice84D1
      (B.image (toCyclic85C1 hcop)) j).image (crt85C1 hcop),
    D₀.image (crt85C1 hcop), ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact eq_chartSet_image_slice85C1 hcop A
  · intro i
    exact (chartOf_eq_image_slice85C1 hcop A i).symm
  · intro j
    exact (chartOf_eq_image_slice85C1 hcop B j).symm
  · intro i i' hii
    exact disjoint_image_crt85C1 hcop (hdisj i i' hii)
  · rw [hDdef]
    exact image_biUnion_crt85C1 hcop _
  · intro j
    exact tilesWith_image_crt85C1 hcop (hDtiles j)
  · intro j
    rw [Finset.card_image_of_injective _ (crt85C1 hcop).injective]
    exact hCcard j

/-- Unique-representation tiling transports along an additive
equivalence (`TilesWith83` form, proved directly to keep the
concrete CRT application below from unfolding instance paths). -/
theorem tilesWith83_image_addEquiv85C1 {G H : Type*}
    [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
    (e : G ≃+ H) {X Y : Finset G}
    (h : Paqbr83C2.TilesWith83 X Y) :
    Paqbr83C2.TilesWith83 (X.image e) (Y.image e) := by
  intro z
  obtain ⟨a, ha, huniq⟩ := h (e.symm z)
  refine ⟨(⟨e a.1.val, Finset.mem_image.mpr
      ⟨a.1.val, a.1.property, rfl⟩⟩,
    ⟨e a.2.val, Finset.mem_image.mpr
      ⟨a.2.val, a.2.property, rfl⟩⟩), ?_, ?_⟩
  · show e a.1.val + e a.2.val = z
    rw [← map_add, ha, e.apply_symm_apply]
  · intro b hb
    obtain ⟨x0, hx0, hx0'⟩ := Finset.mem_image.mp b.1.2
    obtain ⟨y0, hy0, hy0'⟩ := Finset.mem_image.mp b.2.2
    have hb' : x0 + y0 = e.symm z := by
      apply e.injective
      rw [map_add, e.apply_symm_apply]
      have hb'' : b.1.val + b.2.val = z := hb
      rw [← hx0', ← hy0'] at hb''
      exact hb''
    have heq := huniq (⟨x0, hx0⟩, ⟨y0, hy0⟩) hb'
    have hx1 : x0 = a.1.val :=
      congrArg (fun b : X × Y => b.1.val) heq
    have hy1 : y0 = a.2.val :=
      congrArg (fun b : X × Y => b.2.val) heq
    apply Prod.ext <;> apply Subtype.ext
    · rw [← hx0', hx1]
    · rw [← hy0', hy1]

/-- The product tiling transported to `ZMod s × ZMod (q^b * r^c)`
along inverse CRT on the two-primary coordinate. -/
theorem transported_tile85C1 {s q r b c : ℕ}
    (hcop : (q ^ b).Coprime (r ^ c))
    (X Y : Finset (ZMod s × (ZMod (q ^ b) × ZMod (r ^ c))))
    (htile : Paqbr82D2.TilesWith X Y) :
    Paqbr83C2.TilesWith83 (X.image (toCyclic85C1 hcop))
      (Y.image (toCyclic85C1 hcop)) := by
  have htile83 : Paqbr83C2.TilesWith83 X Y := htile
  exact tilesWith83_image_addEquiv85C1 (toCyclic85C1 hcop) htile83

/-- Batch84 D1 applied at `N = q^b * r^c` to the CRT-transported
tiling, keeping only the shore data consumed by
`terminal_shore85C1` (rectangle identity and divisibility dropped). -/
theorem d1_cases85C1 {s q r b c : ℕ} [NeZero s]
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hs : s.Prime) (hq : q.Prime) (hr : r.Prime)
    (hsq : s ≠ q) (hsr : s ≠ r) (hqr : q ≠ r)
    (hcop : (q ^ b).Coprime (r ^ c))
    (X Y : Finset (ZMod s × (ZMod (q ^ b) × ZMod (r ^ c))))
    (htile' : Paqbr83C2.TilesWith83 (X.image (toCyclic85C1 hcop))
      (Y.image (toCyclic85C1 hcop))) :
    (∃ (D₀ : Finset (ZMod (q ^ b * r ^ c))) (m : ℕ), 0 < m
        ∧ (∀ j, (Paqbr84D1.slice84D1
            (Y.image (toCyclic85C1 hcop)) j).card
            = m)
        ∧ (∀ j, Paqbr83C2.TilesWith83 D₀ (Paqbr84D1.slice84D1
            (Y.image (toCyclic85C1 hcop)) j))
        ∧ (∀ i i', i ≠ i' → Disjoint
            (Paqbr84D1.slice84D1
              (X.image (toCyclic85C1 hcop)) i)
            (Paqbr84D1.slice84D1
              (X.image (toCyclic85C1 hcop)) i'))
        ∧ D₀ = Finset.univ.biUnion (Paqbr84D1.slice84D1
            (X.image (toCyclic85C1 hcop))))
      ∨ (∃ (D₀ : Finset (ZMod (q ^ b * r ^ c))) (m : ℕ), 0 < m
        ∧ (∀ j, (Paqbr84D1.slice84D1
            (X.image (toCyclic85C1 hcop)) j).card
            = m)
        ∧ (∀ j, Paqbr83C2.TilesWith83 D₀ (Paqbr84D1.slice84D1
            (X.image (toCyclic85C1 hcop)) j))
        ∧ (∀ i i', i ≠ i' → Disjoint
            (Paqbr84D1.slice84D1
              (Y.image (toCyclic85C1 hcop)) i)
            (Paqbr84D1.slice84D1
              (Y.image (toCyclic85C1 hcop)) i'))
        ∧ D₀ = Finset.univ.biUnion (Paqbr84D1.slice84D1
            (Y.image (toCyclic85C1 hcop)))) := by
  haveI : NeZero (q ^ b * r ^ c) :=
    ⟨Nat.mul_ne_zero (NeZero.ne (q ^ b)) (NeZero.ne (r ^ c))⟩
  haveI : Fact s.Prime := ⟨hs⟩
  obtain ⟨-, hcase⟩ := Paqbr84D1.terminal_digit_actual84D1 hs
    (Nat.mul_pos (pow_pos hq.pos b) (pow_pos hr.pos c))
    (not_dvd_pow_mul85C1 hs hq hr hsq hsr)
    (X.image (toCyclic85C1 hcop)) (Y.image (toCyclic85C1 hcop)) htile'
  rcases hcase with
    ⟨D₀, m, hm, hCcard, -, -, hDtiles, hdisj, hDdef, -⟩ |
    ⟨D₀, m, hm, hCcard, -, -, hDtiles, hdisj, hDdef, -⟩
  · exact Or.inl ⟨D₀, m, hm, hCcard, hDtiles, hdisj, hDdef⟩
  · exact Or.inr ⟨D₀, m, hm, hCcard, hDtiles, hdisj, hDdef⟩

/-- **Actual terminal data in the product group, unconditional.**
For distinct primes `s q r` (any exponents `b c`) and an actual
tiling `X ⊕ Y = C_s × (C_{q^b} × C_{r^c})`, transport along the CRT
identity `ZMod (q^b * r^c) ≃+ ZMod (q^b) × ZMod (r^c)` and apply
Batch84 D1 at `N = q^b * r^c` (`s ∤ N`).  Conclusion: actual slices
`E i`, `C j` and common complement `D` in the two-primary product,
with `E`/`C` literally the charts of the two shores (graph shore
first in the first disjunct, equal-chart shore first in the second),
`E` slices pairwise disjoint, `D = ⋃ i, E i`, `D` tiling against
every `C j`, and all `C j` of one positive cardinality `m`.  No
supply function, rectangle, or equal-card hypothesis is assumed. -/
theorem terminal_data85C1 {s q r b c : ℕ} [NeZero s]
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hs : s.Prime) (hq : q.Prime) (hr : r.Prime)
    (hsq : s ≠ q) (hsr : s ≠ r) (hqr : q ≠ r)
    (X Y : Finset (ZMod s × (ZMod (q ^ b) × ZMod (r ^ c))))
    (htile : Paqbr82D2.TilesWith X Y) :
    ∃ (E C : ZMod s → Finset (ZMod (q ^ b) × ZMod (r ^ c)))
      (D : Finset (ZMod (q ^ b) × ZMod (r ^ c))) (m : ℕ),
      ((X = Paqbr82D2.chartSet E
          ∧ (∀ i, E i = Paqbr83C3.chartOf X i)
          ∧ ∀ j, C j = Paqbr83C3.chartOf Y j)
        ∨ (X = Paqbr82D2.chartSet C
          ∧ (∀ i, E i = Paqbr83C3.chartOf Y i)
          ∧ ∀ j, C j = Paqbr83C3.chartOf X j))
      ∧ (∀ i i', i ≠ i' → Disjoint (E i) (E i'))
      ∧ D = Finset.univ.biUnion E
      ∧ (∀ j, Paqbr82D2.TilesWith D (C j))
      ∧ 0 < m ∧ ∀ j, (C j).card = m := by
  have hcop : (q ^ b).Coprime (r ^ c) := coprime_pow85C1 hq hr hqr
  rcases d1_cases85C1 hs hq hr hsq hsr hqr hcop X Y
      (transported_tile85C1 hcop X Y htile) with
    ⟨D₀, m, hm, hCcard, hDtiles, hdisj, hDdef⟩ |
    ⟨D₀, m, hm, hCcard, hDtiles, hdisj, hDdef⟩
  · obtain ⟨E, C, D, hshore, hdisj', hunion, htileD, hcard⟩ :=
      terminal_shore85C1 hcop X Y D₀ m hCcard hDtiles hdisj hDdef
    exact ⟨E, C, D, m, Or.inl hshore, hdisj', hunion, htileD, hm,
      hcard⟩
  · obtain ⟨E, C, D, hshore, hdisj', hunion, htileD, hcard⟩ :=
      terminal_shore85C1 hcop Y X D₀ m hCcard hDtiles hdisj hDdef
    refine ⟨E, C, D, m, Or.inr ⟨?_, hshore.2.1, hshore.2.2⟩,
      hdisj', hunion, htileD, hm, hcard⟩
    have hCeq : C = Paqbr83C3.chartOf X := funext hshore.2.2
    rw [hCeq]
    exact (Paqbr83C3.chartSet_chartOf X).symm

/-- **Literal `hR1` supplier, generic terminal prime.**  Exactly the
R1-data shape consumed by Batch84 D2 (`reverse_of_r1_data` and the
top's `hR1`), now proved from the actual tiling: every nonempty
product tile is, after the R1 shore choice, the graph shore
`chartSet E` or the equal-chart shore `chartSet C`, with `E` slices
disjoint, `D = ⋃ i, E i`, and `D` tiling against every `C j`. -/
theorem hR1_85C1 {s q r b c : ℕ} [NeZero s]
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hs : s.Prime) (hq : q.Prime) (hr : r.Prime)
    (hsq : s ≠ q) (hsr : s ≠ r) (hqr : q ≠ r) :
    ∀ X : Finset (ZMod s × (ZMod (q ^ b) × ZMod (r ^ c))),
      X.Nonempty → (∃ D, Paqbr82D2.TilesWith X D) →
      ∃ (E C : ZMod s → Finset (ZMod (q ^ b) × ZMod (r ^ c)))
        (D : Finset (ZMod (q ^ b) × ZMod (r ^ c))),
        (X = Paqbr82D2.chartSet E ∨ X = Paqbr82D2.chartSet C) ∧
        (∀ i i', i ≠ i' → Disjoint (E i) (E i')) ∧
        D = Finset.univ.biUnion E ∧
        ∀ j, Paqbr82D2.TilesWith D (C j) := by
  intro X _ ⟨Y, hY⟩
  obtain ⟨E, C, D, -, hcase, hdisj, hunion, htileD, -, -⟩ :=
    terminal_data85C1 hs hq hr hsq hsr hqr X Y hY
  exact ⟨E, C, D, hcase.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1),
    hdisj, hunion, htileD⟩

/-- **Literal `hR1` of the Batch84 D2 top**, verbatim shape:
terminal prime `r`, two-primary horizontal group
`ZMod (p^a) × ZMod (q^b)`.  This is the exact hypothesis argument
`hR1` of `Paqbr84D2.paqbr_cyclic_iff_conditional84D2`, discharged. -/
theorem hR1_top85C1 {p q r a b : ℕ}
    [NeZero (p ^ a)] [NeZero (q ^ b)] [NeZero r]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∀ X : Finset (ZMod r × (ZMod (p ^ a) × ZMod (q ^ b))),
      X.Nonempty → (∃ D, Paqbr82D2.TilesWith X D) →
      ∃ (E C : ZMod r → Finset (ZMod (p ^ a) × ZMod (q ^ b)))
        (D : Finset (ZMod (p ^ a) × ZMod (q ^ b))),
        (X = Paqbr82D2.chartSet E ∨ X = Paqbr82D2.chartSet C) ∧
        (∀ i i', i ≠ i' → Disjoint (E i) (E i')) ∧
        D = Finset.univ.biUnion E ∧
        ∀ j, Paqbr82D2.TilesWith D (C j) :=
  hR1_85C1 hr hp hq (fun h => hpr h.symm) (fun h => hqr h.symm) hpq

/-- **Reverse assembly with only the genuine two-primary endpoint.**
Remaining input, literally: every actual tile `A` of the
two-primary product `ZMod (q^b) × ZMod (r^c)` (distinct primes
`q r`, any exponents, `2` allowed on either axis) has a CM profile
with exact pure profile.  Output: `X` itself is CM, graph profile
`(∅, ID, JD)` or equal-chart profile
`({1}, Icc 1 b \ ID, Icc 1 c \ JD)`, with the standard digit
spectrum.  No `hReverse` placeholder and no R1 supplier hypothesis:
R1 is `terminal_data85C1`/`hR1_85C1` above. -/
theorem reverse_cm85C1 {s q r b c : ℕ} [NeZero s]
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hs : s.Prime) (hq : q.Prime) (hr : r.Prime)
    (hsq : s ≠ q) (hsr : s ≠ r) (hqr : q ≠ r)
    (hTileCM : ∀ A : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      (∃ D, Paqbr82D2.TilesWith A D) →
      ∃ I J, Paqbr83C3.CMProfile2 A I J ∧
        Paqbr83C3.ExactPureProfile2 A I J)
    (X : Finset (ZMod s × (ZMod (q ^ b) × ZMod (r ^ c))))
    (htile : ∃ D, Paqbr82D2.TilesWith X D) :
    ∃ ID JD,
      (Paqbr83C3.CMProfile3 X ∅ ID JD ∧
        Paqbr83C3.SpectralPair3 X
          (Paqbr84D2.digitSpectrum s q r b c ∅ ID JD))
      ∨ (Paqbr83C3.CMProfile3 X {1} (Finset.Icc 1 b \ ID)
            (Finset.Icc 1 c \ JD) ∧
        Paqbr83C3.SpectralPair3 X
          (Paqbr84D2.digitSpectrum s q r b c {1}
            (Finset.Icc 1 b \ ID) (Finset.Icc 1 c \ JD))) := by
  obtain ⟨E, C, D, hXcase, hdisj, hunion, htileD⟩ :=
    hR1_85C1 hs hq hr hsq hsr hqr X
      (by
        obtain ⟨Y, hY⟩ := htile
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        obtain ⟨⟨⟨x, hx⟩, -⟩, -, -⟩ := hY 0
        rw [hne] at hx
        exact Finset.notMem_empty x hx) htile
  have hTileCM_D := hTileCM D ⟨C 0, htileD 0⟩
  have hTileCM_C : ∀ j, ∃ I J, Paqbr83C3.CMProfile2 (C j) I J ∧
      Paqbr83C3.ExactPureProfile2 (C j) I J :=
    fun j => hTileCM (C j) ⟨D, Paqbr84D2.tilesWith_symm (htileD j)⟩
  obtain ⟨ID, JD, -, hEcm, hCcm, -, -, hspecE, hspecC⟩ :=
    Paqbr84D2.reverse_of_r1_data hs hq hr hqr hdisj hunion htileD
      hTileCM_D hTileCM_C
  rcases hXcase with rfl | rfl
  · exact ⟨ID, JD, Or.inl ⟨hEcm, hspecE⟩⟩
  · exact ⟨ID, JD, Or.inr ⟨hCcm, hspecC⟩⟩

/-- **Reverse direction, spectral form**: a nonempty actual tile of
`C_s × (C_{q^b} × C_{r^c})` is spectral, consuming only the literal
two-primary tiling→CM endpoint above. -/
theorem reverse85C1 {s q r b c : ℕ} [NeZero s]
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hs : s.Prime) (hq : q.Prime) (hr : r.Prime)
    (hsq : s ≠ q) (hsr : s ≠ r) (hqr : q ≠ r)
    (hTileCM : ∀ A : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      (∃ D, Paqbr82D2.TilesWith A D) →
      ∃ I J, Paqbr83C3.CMProfile2 A I J ∧
        Paqbr83C3.ExactPureProfile2 A I J)
    (X : Finset (ZMod s × (ZMod (q ^ b) × ZMod (r ^ c))))
    (hXne : X.Nonempty) (htile : ∃ D, Paqbr82D2.TilesWith X D) :
    ∃ Y, Y.Nonempty ∧ Paqbr83C3.SpectralPair3 X Y := by
  obtain ⟨ID, JD, hcase⟩ :=
    reverse_cm85C1 hs hq hr hsq hsr hqr hTileCM X htile
  rcases hcase with ⟨-, hspec⟩ | ⟨-, hspec⟩
  · refine ⟨Paqbr84D2.digitSpectrum s q r b c ∅ ID JD, ?_, hspec⟩
    rw [← Finset.card_pos, ← hspec.1]
    exact Finset.card_pos.mpr hXne
  · refine ⟨Paqbr84D2.digitSpectrum s q r b c {1}
      (Finset.Icc 1 b \ ID) (Finset.Icc 1 c \ JD), ?_, hspec⟩
    rw [← Finset.card_pos, ← hspec.1]
    exact Finset.card_pos.mpr hXne

/-- **PAQBR literal cyclic iff with `hR1` discharged.**  Batch84
D2's conditional top with its `hR1` argument supplied by
`hR1_top85C1`.  Remaining hypotheses are exactly the forward /
two-primary endpoints `hTwoPrimary`, `hTileCM`, `hP4`,
`hChartsOrTile` — the reverse side now rests only on the genuine
two-primary tiling→CM endpoint inside `hTileCM`.  The top is still
**conditional** on those named endpoints. -/
theorem paqbr_cyclic_iff_conditional85C1 {p q r a b : ℕ}
    [NeZero (p ^ a)] [NeZero (q ^ b)] [NeZero r]
    [NeZero (p ^ a * q ^ b * r)]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hTwoPrimary :
      ∀ A B : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
        Paqbr83C3.SpectralPair2 A B →
        (∃ D, Paqbr82D2.TilesWith A D) ∧
          ∃ D, Paqbr82D2.TilesWith B D)
    (hTileCM : ∀ A : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
      (∃ D, Paqbr82D2.TilesWith A D) →
      ∃ I J, Paqbr83C3.CMProfile2 A I J ∧
        Paqbr83C3.ExactPureProfile2 A I J)
    (hP4 : ∀ (A : Finset (ZMod (p ^ a) × ZMod (q ^ b)))
        (IA JA : Finset ℕ), Paqbr83C3.CMProfile2 A IA JA →
      ∃ D IB JB, ∀ B : Finset (ZMod (p ^ a) × ZMod (q ^ b)),
        Paqbr83C3.SpectralPair2 A B → Paqbr82D2.TilesWith B D ∧
          Paqbr83C3.CMProfile2 B IB JB ∧
          Paqbr83C3.ExactPureProfile2 B IB JB)
    (hChartsOrTile :
      ∀ X Y : Finset (ZMod r × (ZMod (p ^ a) × ZMod (q ^ b))),
        Paqbr83C3.SpectralPair3 X Y → X.Nonempty →
        (∀ l j : ZMod r,
          Paqbr83C3.SpectralPair2 (Paqbr83C3.chartOf X l)
            (Paqbr83C3.chartOf Y j)) ∨
        ∃ D, Paqbr82D2.TilesWith X D) :
    ∀ X : Finset (ZMod (p ^ a * q ^ b * r)), X.Nonempty →
      ((∃ Y, Y.Nonempty ∧ Paqbr83C3.CyclicSpectralPair X Y) ↔
        ∃ D, Paqbr82D2.TilesWith X D) :=
  Paqbr84D2.paqbr_cyclic_iff_conditional84D2 hp hq hr hpq hpr hqr
    hTwoPrimary hTileCM hP4 hChartsOrTile
    (hR1_top85C1 hp hq hr hpq hpr hqr)

/-! ## Literal regression tests (genuine calls) -/

/-- CRT identity at `q^b = 3`, `r^c = 5`: `7 ↦ (1, 2)`. -/
theorem example_crt85C1 :
    crt85C1 (q := 3) (r := 5) (b := 1) (c := 1) (by norm_num)
        (7 : ZMod (3 ^ 1 * 5 ^ 1))
      = ((1 : ZMod (3 ^ 1)), (2 : ZMod (5 ^ 1))) := by
  rw [show (7 : ZMod (3 ^ 1 * 5 ^ 1))
      = ((7 : ℕ) : ZMod (3 ^ 1 * 5 ^ 1)) by norm_num,
    crt85C1_natCast]
  decide

/-- Literal `hR1` call: `s = 2`, `H = ZMod (3^1) × ZMod (5^1)`,
`X = {0}` tiling against the whole group.  The produced
`E C D` satisfy the exact D2-top conclusion shape. -/
theorem example_hR1_85C1 :
    ∃ (E C : ZMod 2 → Finset (ZMod (3 ^ 1) × ZMod (5 ^ 1)))
      (D : Finset (ZMod (3 ^ 1) × ZMod (5 ^ 1))),
      (({0} :
          Finset (ZMod 2 × (ZMod (3 ^ 1) × ZMod (5 ^ 1))))
        = Paqbr82D2.chartSet E
        ∨ ({0} :
            Finset (ZMod 2 × (ZMod (3 ^ 1) × ZMod (5 ^ 1))))
          = Paqbr82D2.chartSet C) ∧
      (∀ i i', i ≠ i' → Disjoint (E i) (E i')) ∧
      D = Finset.univ.biUnion E ∧
      ∀ j, Paqbr82D2.TilesWith D (C j) := by
  have htile : Paqbr82D2.TilesWith
      ({0} :
        Finset (ZMod 2 × (ZMod (3 ^ 1) × ZMod (5 ^ 1))))
      Finset.univ := by
    intro z
    refine ⟨⟨⟨0, by simp⟩, ⟨z, Finset.mem_univ z⟩⟩, by simp, ?_⟩
    intro b hsum
    have hx0 : b.1.val = 0 := Finset.mem_singleton.mp b.1.2
    have hd : b.2.val = z := by
      have hb' : b.1.val + b.2.val = z := hsum
      rw [hx0, zero_add] at hb'
      exact hb'
    exact Prod.ext (Subtype.ext hx0) (Subtype.ext hd)
  exact hR1_85C1 (s := 2) (q := 3) (r := 5) (b := 1) (c := 1)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    _ (by simp) ⟨Finset.univ, htile⟩

/-- Literal D2-top `hR1` type ascription at `p = 2, q = 3, r = 5,
a = b = 1` (terminal prime `5`, horizontal `ZMod 2 × ZMod 3`):
`hR1_top85C1` has exactly the top's supplier type. -/
theorem example_hR1_top85C1 :
    ∀ X : Finset (ZMod 5 × (ZMod (2 ^ 1) × ZMod (3 ^ 1))),
      X.Nonempty → (∃ D, Paqbr82D2.TilesWith X D) →
      ∃ (E C : ZMod 5 → Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1)))
        (D : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))),
        (X = Paqbr82D2.chartSet E ∨ X = Paqbr82D2.chartSet C) ∧
        (∀ i i', i ≠ i' → Disjoint (E i) (E i')) ∧
        D = Finset.univ.biUnion E ∧
        ∀ j, Paqbr82D2.TilesWith D (C j) :=
  hR1_top85C1 (p := 2) (q := 3) (r := 5) (a := 1) (b := 1)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Literal reverse call: the only remaining input is the named
two-primary tiling→CM endpoint for `ZMod (3^1) × ZMod (5^1)`;
the singleton tile of `C_2 × H` is spectral from it, with no
`hReverse`/R1 hypothesis. -/
theorem example_reverse85C1
    (hTileCM : ∀ A : Finset (ZMod (3 ^ 1) × ZMod (5 ^ 1)),
      (∃ D, Paqbr82D2.TilesWith A D) →
      ∃ I J, Paqbr83C3.CMProfile2 A I J ∧
        Paqbr83C3.ExactPureProfile2 A I J) :
    ∃ Y, Y.Nonempty ∧ Paqbr83C3.SpectralPair3
      ({0} :
        Finset (ZMod 2 × (ZMod (3 ^ 1) × ZMod (5 ^ 1)))) Y := by
  have htile : Paqbr82D2.TilesWith
      ({0} :
        Finset (ZMod 2 × (ZMod (3 ^ 1) × ZMod (5 ^ 1))))
      Finset.univ := by
    intro z
    refine ⟨⟨⟨0, by simp⟩, ⟨z, Finset.mem_univ z⟩⟩, by simp, ?_⟩
    intro b hsum
    have hx0 : b.1.val = 0 := Finset.mem_singleton.mp b.1.2
    have hd : b.2.val = z := by
      have hb' : b.1.val + b.2.val = z := hsum
      rw [hx0, zero_add] at hb'
      exact hb'
    exact Prod.ext (Subtype.ext hx0) (Subtype.ext hd)
  exact reverse85C1 (s := 2) (q := 3) (r := 5) (b := 1) (c := 1)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    hTileCM _ (by simp) ⟨Finset.univ, htile⟩

#check @crt85C1_apply
#check @crt85C1_natCast
#check @not_dvd_pow_mul85C1
#check @chartOf_eq_image_slice85C1
#check @eq_chartSet_image_slice85C1
#check @image_biUnion_crt85C1
#check @tilesWith_image_crt85C1
#check @terminal_shore85C1
#check @transported_tile85C1
#check @d1_cases85C1
#check @terminal_data85C1
#check @hR1_85C1
#check @hR1_top85C1
#check @reverse_cm85C1
#check @reverse85C1
#check @paqbr_cyclic_iff_conditional85C1
#check @example_crt85C1
#check @example_hR1_85C1
#check @example_hR1_top85C1
#check @example_reverse85C1
#print axioms crt85C1_apply
#print axioms chartOf_eq_image_slice85C1
#print axioms terminal_shore85C1
#print axioms d1_cases85C1
#print axioms terminal_data85C1
#print axioms hR1_85C1
#print axioms hR1_top85C1
#print axioms reverse_cm85C1
#print axioms reverse85C1
#print axioms paqbr_cyclic_iff_conditional85C1
#print axioms example_crt85C1
#print axioms example_hR1_85C1
#print axioms example_hR1_top85C1
#print axioms example_reverse85C1

end Paqbr85C1
