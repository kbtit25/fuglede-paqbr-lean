module

public import Mathlib
public import PaqBRC.PaqbrBatch88B1
public import PaqBRC.PaqbrBatch88B2
public import PaqBRC.PaqbrBatch91C2

@[expose] public section

/-!
# Batch91 F2: union-support common-coset reduction
# (Song–Wang Theorem 2, paper step B2; the `hReduce`
# residual of 91C2 `theorem2_91`)

`reduce91` proves the `hReduce` hypothesis of
`Paqbr91C2.theorem2_91` verbatim: from an all-nonzero
family at exponent `e ≥ 1`, take the union weight
`W = ∑ i, w i`, a support point `x₀` of one child, and
the least coset level `r ≤ e` with `supp W` in one class
modulo `q^r` (88B1 `exists_least_coset88`).  With
`a = x₀ % q^r`, `e' = e - r`, `ζ' = ζ^(q^r)`, `z' = z`,
`w' i = restrictWeight87B2 a (q^r) (w i)`, every child
support lies in the common coset `a + q^r ℤ`, so by 87B2
`proj_ambient87B2` each `P_i = Dᴴ P'_i D` for the common
diagonal gauge `D = phaseDiag87B2 ζ z a`.  Hence:

* `hP'`: 87B2 `proj_ambient87B2_isProj`;
* `horth'`: dephasing phases (depending only on `part`)
  and the gauge (depending only on `z`) are diagonal,
  hence commute; `conjPhase` composition turns
  `S'_i S'_j` into the gauge conjugate of `S_i S_j = 0`;
* `hH'`: the block of `∑ P'_i` is the gauge conjugate
  (restricted to the part) of the block of `∑ P_i`;
* parent `R_d` and the goal transport by component
  correspondence (88B2 `compWeight_ambient88`), the
  off-coset classes being singletons of weight `0`;
* if `e' ≥ 1`, leastness of `r` gives a union support
  point in a different class modulo `q^(r+1)`, i.e. two
  reduced support points at difference prime to `q`;
  a third child (any `k ≠ i₀`, `p ≥ 2`) forces a
  cross-child pair at difference prime to `q` even when
  the first pair lies in one child.
-/

namespace Paqbr91F2

open Finset Matrix

attribute [local instance] Classical.propDecidable

/-! ## Diagonal gauge algebra -/

/-- Composition of diagonal conjugations. -/
theorem conjPhase_comp91 {I : Type*} [Fintype I] [DecidableEq I]
    (φ ψ : I → ℂ) (P : Matrix I I ℂ) :
    Paqbr87B3.conjPhase87 φ (Paqbr87B3.conjPhase87 ψ P)
      = Paqbr87B3.conjPhase87 (φ * ψ) P := by
  ext ξ η
  rw [Paqbr87B3.conjPhase_entry87, Paqbr87B3.conjPhase_entry87,
    Paqbr87B3.conjPhase_entry87]
  simp only [Pi.mul_apply, map_mul]
  ring

/-- A unit diagonal conjugation is multiplicative. -/
theorem conjPhase_mul_unit91 {I : Type*} [Fintype I] [DecidableEq I]
    {φ : I → ℂ}
    (hφ : ∀ ξ, φ ξ * starRingEnd ℂ (φ ξ) = 1)
    (A B : Matrix I I ℂ) :
    Paqbr87B3.conjPhase87 φ A * Paqbr87B3.conjPhase87 φ B
      = Paqbr87B3.conjPhase87 φ (A * B) := by
  obtain ⟨-, h2⟩ := Paqbr87B3.diagonal_unit87 hφ
  have hcc : Paqbr87B3.conjPhase87 φ A
        * Paqbr87B3.conjPhase87 φ B
      = Matrix.diagonal φ
        * (A * ((Matrix.diagonal φ)ᴴ * Matrix.diagonal φ) * B)
        * (Matrix.diagonal φ)ᴴ := by
    unfold Paqbr87B3.conjPhase87; noncomm_ring
  rw [hcc, h2]
  simp [Paqbr87B3.conjPhase87, mul_assoc]

/-- The gauge phase `ξ ↦ ζ^(a z_ξ)` is a unit phase. -/
theorem gauge_unit91 {I : Type*} {ζ : ℂ} (hζ : ζ ≠ 0)
    (hstar : star ζ = ζ⁻¹) (z : I → ℤ) (a : ℤ) :
    ∀ ξ : I, ζ ^ (a * z ξ)
      * starRingEnd ℂ (ζ ^ (a * z ξ)) = 1 := by
  intro ξ
  have hstar' : starRingEnd ℂ ζ = ζ⁻¹ := by
    rw [starRingEnd_apply]; exact hstar
  simp only [map_zpow₀, hstar', _root_.inv_zpow,
    ← _root_.zpow_neg]
  rw [← zpow_add₀ hζ]; simp

/-! ## Component weights off the support -/

/-- A vertex of weight `0` has component weight `0`:
its class is `{x}` since every adjacency step needs
positive weight at the source. -/
theorem compWeight_eq_zero_of_weight_zero91 {I : Type*}
    [Fintype I] (ζ : ℂ) (z : I → ℤ) (n : ℕ) (w : ℕ → ℚ)
    {x : ℕ} (hx : w x = 0) :
    Paqbr88B2.compWeight88 ζ z n w x = 0 := by
  rw [Paqbr88B2.compWeight88]
  apply Finset.sum_eq_zero
  intro y hy
  obtain ⟨-, hcomp⟩ := Paqbr88B2.mem_compClass88.mp hy
  have hyx : y = x := by
    rcases Relation.ReflTransGen.cases_head hcomp with
      h | ⟨c, hadj, -⟩
    · exact h.symm
    · exact absurd hx (ne_of_gt hadj.2.2.1)
  rw [hyx, hx]

/-- **`R_d` transport across the ambient coset
reduction** (87B2 §2.2 / 88B2 `compWeight_ambient88`):
for weights supported in `a + mℤ` representatives,
`R_d` of the restricted weight at size `L` with root
`ζ^m` is equivalent to `R_d` of the original at size
`L * m`.  Off-coset vertices have weight `0`, hence
component weight `0`. -/
theorem rdSupp_ambient_iff91 {I : Type*} [Fintype I]
    {p d : ℕ} (hp : p.Prime) (ζ : ℂ) (z : I → ℤ)
    {L m a : ℕ} (ha : a < m) (hm : 0 < m) (w : ℕ → ℚ)
    (hsupp : ∀ x ∈ range (L * m),
      (∀ t ∈ range L, x ≠ a + m * t) → w x = 0) :
    Paqbr88B2.RdSupp88 p d (ζ ^ (m : ℤ)) z L
        (Paqbr87B2.restrictWeight87B2 a m w)
      ↔ Paqbr88B2.RdSupp88 p d ζ z (L * m) w := by
  constructor
  · intro hred x hx
    by_cases hxw : w x = 0
    · rw [compWeight_eq_zero_of_weight_zero91 ζ z (L * m) w hxw]
      exact ⟨0, 1, hp.not_dvd_one, by simp⟩
    · have hex : ∃ t ∈ range L, x = a + m * t := by
        by_contra hcon
        push Not at hcon
        exact hxw (hsupp x (Finset.mem_range.mpr hx)
          (fun t ht hxt => hcon t ht hxt))
      obtain ⟨t, ht, rfl⟩ := hex
      rw [← Paqbr88B2.compWeight_ambient88 ζ z ha hm w hsupp
        (Finset.mem_range.mp ht)]
      exact hred t (Finset.mem_range.mp ht)
  · intro horig t ht
    rw [Paqbr88B2.compWeight_ambient88 ζ z ha hm w hsupp ht]
    exact horig (a + m * t) (Paqbr87B2.coset_lt87B2 ha ht)

/-- A nonzero weighted projection has a support point
in range. -/
theorem exists_support_of_proj_ne_zero91 {I : Type*}
    (ζ : ℂ) (z : I → ℤ) (n : ℕ) (w : ℕ → ℚ)
    (h : Paqbr87B2.proj87B2 ζ z n w ≠ 0) :
    ∃ x : ℕ, x < n ∧ w x ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply h
  ext ξ η
  rw [Paqbr87B2.proj87B2_apply]
  simp only [Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro x hx
  rw [hcon x (Finset.mem_range.mp hx)]
  simp

/-! ## Gauge transport of the family conditions -/

/-- **Common-coset gauge transport**: if every child
weight `w i` is supported in the coset representatives
`a + m·t` (`t < L`), then the reduced family
`w' i = restrictWeight87B2 a m (w i)` at root `ζ^m`,
size `L`, same `part`/`z`, satisfies `hP'`, `horth'`,
`hH'` and all-nonzero whenever the original family at
size `L * m` does.  The common gauge is
`D = phaseDiag87B2 ζ z a`, `P_i = Dᴴ P'_i D`; dephasing
phases and gauge are both diagonal, hence commute. -/
theorem gauge_family91 {I : Type*} [Fintype I] [DecidableEq I]
    {p : ℕ} {ω ζ : ℂ} (hζ : ζ ≠ 0) (hstar : star ζ = ζ⁻¹)
    (part : I → Fin p) (z : I → ℤ)
    {L m a : ℕ} (ha : a < m) (hm : 0 < m)
    (w : Fin p → ℕ → ℚ)
    (hsupp : ∀ i, ∀ x ∈ range (L * m),
      (∀ t ∈ range L, x ≠ a + m * t) → w i x = 0)
    (hP : ∀ i, Paqbr87B3.IsProj87
      (Paqbr87B2.proj87B2 ζ z (L * m) (w i)))
    (horth : ∀ i j : Fin p, i ≠ j →
      Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω i part)
          (Paqbr87B2.proj87B2 ζ z (L * m) (w i))
        * Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω j part)
            (Paqbr87B2.proj87B2 ζ z (L * m) (w j)) = 0)
    (hH : ∀ β : Fin p, Paqbr87B3.IsProj87
      (Paqbr87B3.block87 part β
        (∑ i, Paqbr87B2.proj87B2 ζ z (L * m) (w i))))
    (hne : ∀ i, Paqbr87B2.proj87B2 ζ z (L * m) (w i) ≠ 0) :
    (∀ i, Paqbr87B3.IsProj87
      (Paqbr87B2.proj87B2 (ζ ^ (m : ℤ)) z L
        (Paqbr87B2.restrictWeight87B2 a m (w i))))
    ∧ (∀ i j : Fin p, i ≠ j →
      Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω i part)
          (Paqbr87B2.proj87B2 (ζ ^ (m : ℤ)) z L
            (Paqbr87B2.restrictWeight87B2 a m (w i)))
        * Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω j part)
            (Paqbr87B2.proj87B2 (ζ ^ (m : ℤ)) z L
              (Paqbr87B2.restrictWeight87B2 a m (w j))) = 0)
    ∧ (∀ β : Fin p, Paqbr87B3.IsProj87
      (Paqbr87B3.block87 part β
        (∑ i, Paqbr87B2.proj87B2 (ζ ^ (m : ℤ)) z L
          (Paqbr87B2.restrictWeight87B2 a m (w i)))))
    ∧ (∀ i, Paqbr87B2.proj87B2 (ζ ^ (m : ℤ)) z L
        (Paqbr87B2.restrictWeight87B2 a m (w i)) ≠ 0) := by
  classical
  set δ : I → ℂ := fun ξ => ζ ^ ((a : ℤ) * z ξ) with hδ
  set D : Matrix I I ℂ := Paqbr87B2.phaseDiag87B2 ζ z (a : ℤ)
    with hD
  have hDdiag : D = Matrix.diagonal δ := rfl
  have hδunit : ∀ ξ, δ ξ * starRingEnd ℂ (δ ξ) = 1 :=
    gauge_unit91 hζ hstar z (a : ℤ)
  have hunit := Paqbr87B2.phaseDiag87B2_unitary hζ hstar z (a : ℤ)
  -- `P'_i = D P_i Dᴴ = conjPhase δ P_i`
  have hconj : ∀ i,
      Paqbr87B2.proj87B2 (ζ ^ (m : ℤ)) z L
          (Paqbr87B2.restrictWeight87B2 a m (w i))
        = Paqbr87B3.conjPhase87 δ
            (Paqbr87B2.proj87B2 ζ z (L * m) (w i)) := by
    intro i
    have hamb := Paqbr87B2.proj_ambient87B2 hζ hstar z ha hm
      (w i) (hsupp i)
    have hrec : D * Paqbr87B2.proj87B2 ζ z (L * m) (w i) * Dᴴ
        = Paqbr87B2.proj87B2 (ζ ^ (m : ℤ)) z L
            (Paqbr87B2.restrictWeight87B2 a m (w i)) := by
      rw [hamb]
      calc D * (Dᴴ
              * Paqbr87B2.proj87B2 (ζ ^ (m : ℤ)) z L
                  (Paqbr87B2.restrictWeight87B2 a m (w i)) * D)
            * Dᴴ
          = (D * Dᴴ)
            * Paqbr87B2.proj87B2 (ζ ^ (m : ℤ)) z L
                (Paqbr87B2.restrictWeight87B2 a m (w i))
            * (D * Dᴴ) := by noncomm_ring
        _ = Paqbr87B2.proj87B2 (ζ ^ (m : ℤ)) z L
              (Paqbr87B2.restrictWeight87B2 a m (w i)) := by
            rw [hunit.2]; simp
    rw [← hrec]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    exact Paqbr87B2.proj_ambient87B2_isProj hζ hstar z ha hm
      (w i) (hsupp i) (hP i).1 (hP i).2
  · intro i j hij
    have hswap : ∀ k : Fin p,
        Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω k part)
            (Paqbr87B2.proj87B2 (ζ ^ (m : ℤ)) z L
              (Paqbr87B2.restrictWeight87B2 a m (w k)))
          = Paqbr87B3.conjPhase87 δ
              (Paqbr87B3.conjPhase87
                (Paqbr87B3.omegaPhase87 ω k part)
                (Paqbr87B2.proj87B2 ζ z (L * m) (w k))) := by
      intro k
      rw [hconj k, conjPhase_comp91, conjPhase_comp91]
      congr 1
      funext ξ
      exact mul_comm _ _
    rw [hswap i, hswap j, conjPhase_mul_unit91 hδunit,
      horth i j hij]
    simp [Paqbr87B3.conjPhase87]
  · intro β
    have hsum : (∑ i, Paqbr87B2.proj87B2 (ζ ^ (m : ℤ)) z L
          (Paqbr87B2.restrictWeight87B2 a m (w i)))
        = Paqbr87B3.conjPhase87 δ
            (∑ i, Paqbr87B2.proj87B2 ζ z (L * m) (w i)) := by
      rw [Finset.sum_congr rfl (fun i _ => hconj i)]
      simp [Paqbr87B3.conjPhase87, Finset.mul_sum, Finset.sum_mul]
    have hblock : Paqbr87B3.block87 part β
          (∑ i, Paqbr87B2.proj87B2 (ζ ^ (m : ℤ)) z L
            (Paqbr87B2.restrictWeight87B2 a m (w i)))
        = Paqbr87B3.conjPhase87
            (fun ξ : {ξ : I // part ξ = β} => δ ξ.1)
            (Paqbr87B3.block87 part β
              (∑ i, Paqbr87B2.proj87B2 ζ z (L * m) (w i))) := by
      ext ξ η
      rw [hsum, Paqbr87B3.block87_apply,
        Paqbr87B3.conjPhase_entry87, Paqbr87B3.conjPhase_entry87,
        Paqbr87B3.block87_apply]
    rw [hblock]
    exact Paqbr87B3.conjPhase_isProj87
      (fun ξ => hδunit ξ.1) (hH β)
  · intro i hi
    apply hne i
    have hamb := Paqbr87B2.proj_ambient87B2 hζ hstar z ha hm
      (w i) (hsupp i)
    rw [hamb, hi]
    simp

/-! ## Cross-child support difference prime to `q` -/

/-- **Cross-child unit difference** (paper B2, Lemma 2.2
union partition step): if two reduced support points
(in possibly the same child) differ by an amount prime
to `q`, and every child is nonzero, then some two
support points in *different* children differ by an
amount prime to `q`.  Indeed pick any third child
`k ≠ i₀` (`p ≥ 2`) and a support point `u` of it; if
`u ≢ t₀ (mod q)` the pair `(i₀,t₀),(k,u)` works, else
`u ≢ s (mod q)` and `(k,u),(j,s)` works unless `k = j`,
in which case `j ≠ i₀` and the original pair works.
(Equivalently: if all cross-child differences were
`0 mod q`, all children would share one residue class
mod `q`, contradicting the unit difference.) -/
theorem cross_child91 {p q L : ℕ} (hp : p.Prime)
    {I : Type*} [Fintype I] (ζ' : ℂ) (z : I → ℤ)
    (w' : Fin p → ℕ → ℚ) (hw' : ∀ i x, 0 ≤ w' i x)
    (hne' : ∀ i, Paqbr87B2.proj87B2 ζ' z L (w' i) ≠ 0)
    {i₀ j : Fin p} {t₀ s : ℕ}
    (ht₀ : t₀ < L) (h₀ : 0 < w' i₀ t₀)
    (hs : s < L) (hjs : 0 < w' j s)
    (hunit : ¬ (q : ℤ) ∣ (s : ℤ) - (t₀ : ℤ)) :
    ∃ i j : Fin p, ∃ x y : ℕ, i ≠ j
      ∧ x < L ∧ 0 < w' i x
      ∧ y < L ∧ 0 < w' j y
      ∧ ¬ (q : ℤ) ∣ ((x : ℤ) - (y : ℤ)) := by
  have hsmod : s % q ≠ t₀ % q := fun h =>
    hunit (Paqbr88B1.dvd_sub_of_mod_eq88 h)
  have hndvd : ∀ {x y : ℕ}, x % q ≠ y % q →
      ¬ (q : ℤ) ∣ ((x : ℤ) - (y : ℤ)) := fun h hd =>
    h (Paqbr88B1.mod_eq_of_dvd_sub88 hd)
  obtain ⟨k, hk⟩ : ∃ k : Fin p, k ≠ i₀ := by
    by_cases hi₀ : i₀ = ⟨0, hp.pos⟩
    · refine ⟨⟨1, hp.one_lt⟩, fun h => ?_⟩
      have h1 := congrArg Fin.val h
      rw [hi₀] at h1
      simp at h1
    · exact ⟨⟨0, hp.pos⟩, fun h => hi₀ h.symm⟩
  obtain ⟨u, huL, hu⟩ :=
    exists_support_of_proj_ne_zero91 ζ' z L (w' k) (hne' k)
  have hupos : 0 < w' k u :=
    lt_of_le_of_ne (hw' k u) (Ne.symm hu)
  by_cases humod : u % q = t₀ % q
  · by_cases hkj : k = j
    · refine ⟨i₀, j, t₀, s, fun h => hk (hkj.trans h.symm),
        ht₀, h₀, hs, hjs, fun hd => hunit ?_⟩
      obtain ⟨c, hc⟩ := hd
      exact ⟨-c, by linear_combination -hc⟩
    · exact ⟨k, j, u, s, hkj, huL, hupos, hs, hjs,
        hndvd (fun h => hsmod (humod.symm.trans h).symm)⟩
  · exact ⟨i₀, k, t₀, u, Ne.symm hk, ht₀, h₀, huL, hupos,
      hndvd (Ne.symm humod)⟩

/-! ## The reduction (`hReduce` of 91C2 `theorem2_91`) -/

/-- **Song–Wang Theorem 2, union-coset reduction**
(paper step B2): the `hReduce` hypothesis of
`Paqbr91C2.theorem2_91`, verbatim.  From an all-nonzero
family at `e ≥ 1`, the least common coset of the union
support gives a reduced family at `e' = e - r ≤ e`
(same `I`, `part`, `β0`, `d`, and `z' = z`) satisfying
the same family conditions, all children nonzero, with
either `e' = 0` or a cross-child support difference
prime to `q`, and transport of the conclusion back. -/
theorem reduce91.{u} {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (_hpq : p ≠ q) {ω : ℂ} (_hω : IsPrimitiveRoot ω p)
    (_hωstar : starRingEnd ℂ ω = ω⁻¹) :
    ∀ (e : ℕ), 1 ≤ e → ∀ (ζ : ℂ),
        IsPrimitiveRoot ζ (q ^ e) →
      ∀ {I : Type u} [Fintype I] [DecidableEq I]
      (part : I → Fin p) (z : I → ℤ)
      (w : Fin p → ℕ → ℚ) (β0 : Fin p) (d : ℕ),
      (∀ i x, 0 ≤ w i x) →
      (∀ i, Paqbr87B3.IsProj87
        (Paqbr87B2.proj87B2 ζ z (q ^ e) (w i))) →
      (∀ i j : Fin p, i ≠ j →
        Paqbr87B3.conjPhase87
            (Paqbr87B3.omegaPhase87 ω i part)
            (Paqbr87B2.proj87B2 ζ z (q ^ e) (w i))
          * Paqbr87B3.conjPhase87
            (Paqbr87B3.omegaPhase87 ω j part)
            (Paqbr87B2.proj87B2 ζ z (q ^ e) (w j)) = 0) →
      (∀ β : Fin p, Paqbr87B3.IsProj87
        (Paqbr87B3.block87 part β
          (∑ i, Paqbr87B2.proj87B2 ζ z (q ^ e) (w i)))) →
      (∃ ξ, part ξ = β0) →
      Paqbr88B2.RdSupp88 p d ζ
        (fun ξ : {ξ : I // part ξ = β0} => z ξ.1)
        (q ^ e) (∑ i, w i) →
      (∀ i, Paqbr87B2.proj87B2 ζ z (q ^ e) (w i) ≠ 0) →
      ∃ (e' : ℕ) (ζ' : ℂ) (z' : I → ℤ) (w' : Fin p → ℕ → ℚ),
        e' ≤ e ∧ IsPrimitiveRoot ζ' (q ^ e')
        ∧ (∀ i x, 0 ≤ w' i x)
        ∧ (∀ i, Paqbr87B3.IsProj87
            (Paqbr87B2.proj87B2 ζ' z' (q ^ e') (w' i)))
        ∧ (∀ i j : Fin p, i ≠ j →
            Paqbr87B3.conjPhase87
                (Paqbr87B3.omegaPhase87 ω i part)
                (Paqbr87B2.proj87B2 ζ' z' (q ^ e') (w' i))
              * Paqbr87B3.conjPhase87
                (Paqbr87B3.omegaPhase87 ω j part)
                (Paqbr87B2.proj87B2 ζ' z' (q ^ e') (w' j)) = 0)
        ∧ (∀ β : Fin p, Paqbr87B3.IsProj87
            (Paqbr87B3.block87 part β
              (∑ i, Paqbr87B2.proj87B2 ζ' z' (q ^ e') (w' i))))
        ∧ Paqbr88B2.RdSupp88 p d ζ'
            (fun ξ : {ξ : I // part ξ = β0} => z' ξ.1)
            (q ^ e') (∑ i, w' i)
        ∧ (∀ i, Paqbr87B2.proj87B2 ζ' z' (q ^ e') (w' i) ≠ 0)
        ∧ (e' = 0 ∨ ∃ i j : Fin p, ∃ x y : ℕ, i ≠ j
            ∧ x < q ^ e' ∧ 0 < w' i x
            ∧ y < q ^ e' ∧ 0 < w' j y
            ∧ ¬ (q : ℤ) ∣ ((x : ℤ) - (y : ℤ)))
        ∧ ((∀ i, Paqbr88B2.RdSupp88 p (d + 1) ζ' z'
              (q ^ e') (w' i))
            → ∀ i, Paqbr88B2.RdSupp88 p (d + 1) ζ z
              (q ^ e) (w i)) := by
  intro e _he ζ hζ I _inst1 _inst2 part z w β0 d hw hP horth
    hH _hβ0 hparent hne
  have hqe : q ^ e ≠ 0 := pow_ne_zero e hq.ne_zero
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hqe
  have hstar : star ζ = ζ⁻¹ :=
    Paqbr83A1.star_primitive83A1 hζ hqe
  -- a support point of the union weight
  obtain ⟨x₀, hx₀, hwx₀ne⟩ := exists_support_of_proj_ne_zero91
    ζ z (q ^ e) (w ⟨0, hp.pos⟩) (hne ⟨0, hp.pos⟩)
  have hwx₀ : 0 < w ⟨0, hp.pos⟩ x₀ :=
    lt_of_le_of_ne (hw _ x₀) (Ne.symm hwx₀ne)
  set W : ℕ → ℚ := ∑ i, w i with hWdef
  have hWapply : ∀ x, W x = ∑ i, w i x := fun x =>
    Finset.sum_apply x Finset.univ w
  have hWnonneg : ∀ x, 0 ≤ W x := by
    intro x
    rw [hWapply]
    exact Finset.sum_nonneg fun i _ => hw i x
  have hWx₀ : 0 < W x₀ := by
    rw [hWapply]
    exact Finset.sum_pos' (fun i _ => hw i x₀)
      ⟨⟨0, hp.pos⟩, Finset.mem_univ _, hwx₀⟩
  have hWge : ∀ i x, w i x ≤ W x := by
    intro i x
    rw [hWapply]
    exact Finset.single_le_sum (fun j _ => hw j x)
      (Finset.mem_univ i)
  -- least common coset of the union support
  obtain ⟨r, hrle, hcoset, hmax⟩ :=
    Paqbr88B1.exists_least_coset88 (b := e) (x₀ := x₀) hq W
  set m : ℕ := q ^ r with hmdef
  set L : ℕ := q ^ (e - r) with hLdef
  set a : ℕ := x₀ % m with hadef
  have hm : 0 < m := pow_pos hq.pos r
  have ha : a < m := Nat.mod_lt x₀ hm
  have hn : q ^ e = L * m := by
    rw [hLdef, hmdef, ← pow_add, Nat.sub_add_cancel hrle]
  have hsuppW : ∀ x ∈ range (L * m),
      (∀ t ∈ range L, x ≠ a + m * t) → W x = 0 := by
    intro x hx hnot
    by_contra hne0
    have hpos : 0 < W x :=
      lt_of_le_of_ne (hWnonneg x) (Ne.symm hne0)
    have hxlt : x < q ^ e := by
      rw [hn]; exact Finset.mem_range.mp hx
    have hmod : x % m = a := hcoset x hxlt hpos
    refine hnot (x / m) (Finset.mem_range.mpr ?_) ?_
    · rw [Nat.div_lt_iff_lt_mul hm, ← hn]; exact hxlt
    · have h := Nat.div_add_mod x m
      omega
  have hsupp : ∀ i, ∀ x ∈ range (L * m),
      (∀ t ∈ range L, x ≠ a + m * t) → w i x = 0 := by
    intro i x hx hnot
    exact le_antisymm
      (by rw [← hsuppW x hx hnot]; exact hWge i x) (hw i x)
  rw [hn] at hP horth hH hne hparent ⊢
  obtain ⟨hP', horth', hH', hne'⟩ := gauge_family91 hζ0 hstar
    part z ha hm w hsupp hP horth hH hne
  have hζm : ζ ^ (q ^ r) = ζ ^ ((m : ℤ)) := by
    rw [zpow_natCast]
  have hw' : ∀ i x,
      0 ≤ Paqbr87B2.restrictWeight87B2 a m (w i) x :=
    fun i x => hw i _
  have hP'' : ∀ i, Paqbr87B3.IsProj87
      (Paqbr87B2.proj87B2 (ζ ^ (q ^ r)) z (q ^ (e - r))
        (Paqbr87B2.restrictWeight87B2 a m (w i))) := by
    rw [hζm]; exact hP'
  have horth'' : ∀ i j : Fin p, i ≠ j →
      Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω i part)
          (Paqbr87B2.proj87B2 (ζ ^ (q ^ r)) z (q ^ (e - r))
            (Paqbr87B2.restrictWeight87B2 a m (w i)))
        * Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω j part)
            (Paqbr87B2.proj87B2 (ζ ^ (q ^ r)) z (q ^ (e - r))
              (Paqbr87B2.restrictWeight87B2 a m (w j))) = 0 := by
    rw [hζm]; exact horth'
  have hH'' : ∀ β : Fin p, Paqbr87B3.IsProj87
      (Paqbr87B3.block87 part β
        (∑ i, Paqbr87B2.proj87B2 (ζ ^ (q ^ r)) z (q ^ (e - r))
          (Paqbr87B2.restrictWeight87B2 a m (w i)))) := by
    rw [hζm]; exact hH'
  have hne'' : ∀ i, Paqbr87B2.proj87B2 (ζ ^ (q ^ r)) z
      (q ^ (e - r)) (Paqbr87B2.restrictWeight87B2 a m (w i))
      ≠ 0 := by
    rw [hζm]; exact hne'
  have hparent' : Paqbr88B2.RdSupp88 p d (ζ ^ (q ^ r))
      (fun ξ : {ξ : I // part ξ = β0} => z ξ.1)
      (q ^ (e - r))
      (∑ i, Paqbr87B2.restrictWeight87B2 a m (w i)) := by
    have hsumw' : (∑ i, Paqbr87B2.restrictWeight87B2 a m (w i))
        = Paqbr87B2.restrictWeight87B2 a m W := by
      funext t
      rw [Finset.sum_apply]
      simp only [Paqbr87B2.restrictWeight87B2]
      rw [hWapply]
    rw [hsumw', hζm]
    exact (rdSupp_ambient_iff91 hp ζ
      (fun ξ : {ξ : I // part ξ = β0} => z ξ.1)
      ha hm W hsuppW).mpr hparent
  have htransport : (∀ i, Paqbr88B2.RdSupp88 p (d + 1)
        (ζ ^ (q ^ r)) z (q ^ (e - r))
        (Paqbr87B2.restrictWeight87B2 a m (w i)))
      → ∀ i, Paqbr88B2.RdSupp88 p (d + 1) ζ z (L * m) (w i) := by
    intro hgoal i
    have hg := hgoal i
    rw [hζm] at hg
    exact (rdSupp_ambient_iff91 hp ζ z ha hm (w i)
      (hsupp i)).mp hg
  have hcross : e - r = 0 ∨ ∃ i j : Fin p, ∃ x y : ℕ, i ≠ j
      ∧ x < q ^ (e - r)
      ∧ 0 < Paqbr87B2.restrictWeight87B2 a m (w i) x
      ∧ y < q ^ (e - r)
      ∧ 0 < Paqbr87B2.restrictWeight87B2 a m (w j) y
      ∧ ¬ (q : ℤ) ∣ ((x : ℤ) - (y : ℤ)) := by
    by_cases hre : r = e
    · exact Or.inl (by omega)
    · right
      have hrlt : r < e := lt_of_le_of_ne hrle hre
      obtain ⟨y, hy, hWy, hymod⟩ : ∃ y : ℕ, y < q ^ e
          ∧ 0 < W y ∧ y % (q ^ (r + 1)) ≠ x₀ % (q ^ (r + 1)) := by
        by_contra hcon
        push Not at hcon
        exact hmax hrlt (fun x hx hWx => hcon x hx hWx)
      have hymodm : y % m = a := hcoset y hy hWy
      have hsL : y / m < L := by
        rw [Nat.div_lt_iff_lt_mul hm, ← hn]; exact hy
      have hyeq : y = a + m * (y / m) := by
        have h := Nat.div_add_mod y m
        omega
      obtain ⟨j, hjy⟩ : ∃ j, 0 < w j y := by
        by_contra hcon
        push Not at hcon
        have hle : W y ≤ 0 := by
          rw [hWapply]
          exact Finset.sum_nonpos fun i _ => hcon i
        linarith
      have ht₀L : x₀ / m < L := by
        rw [Nat.div_lt_iff_lt_mul hm, ← hn]; exact hx₀
      have hx₀eq : x₀ = a + m * (x₀ / m) := by
        have h := Nat.div_add_mod x₀ m
        omega
      have hunit : ¬ (q : ℤ) ∣ ((y / m : ℕ) : ℤ)
          - ((x₀ / m : ℕ) : ℤ) := by
        intro hd
        apply hymod
        apply Paqbr88B1.mod_eq_of_dvd_sub88 (m := q ^ (r + 1))
        obtain ⟨c, hc⟩ := hd
        refine ⟨c, ?_⟩
        have hdiff : (y : ℤ) - (x₀ : ℤ)
            = (m : ℤ) * (((y / m : ℕ) : ℤ)
              - ((x₀ / m : ℕ) : ℤ)) := by
          have hy' := congrArg (Nat.cast (R := ℤ)) hyeq
          have hx₀' := congrArg (Nat.cast (R := ℤ)) hx₀eq
          rw [Nat.cast_add, Nat.cast_mul] at hy'
          rw [Nat.cast_add, Nat.cast_mul] at hx₀'
          rw [hy', hx₀']; ring
        rw [hdiff, hc, hmdef]
        push_cast [pow_succ]
        ring
      exact cross_child91 hp (ζ ^ (q ^ r)) z
        (fun i => Paqbr87B2.restrictWeight87B2 a m (w i))
        hw' hne'' ht₀L
        (by show 0 < Paqbr87B2.restrictWeight87B2 a m
              (w ⟨0, hp.pos⟩) (x₀ / m)
            rw [Paqbr87B2.restrictWeight87B2, ← hx₀eq]
            exact hwx₀)
        hsL
        (by show 0 < Paqbr87B2.restrictWeight87B2 a m
              (w j) (y / m)
            rw [Paqbr87B2.restrictWeight87B2, ← hyeq]
            exact hjy)
        hunit
  exact ⟨e - r, ζ ^ (q ^ r), z,
    fun i => Paqbr87B2.restrictWeight87B2 a m (w i),
    by omega, Paqbr88B1.isPrimitiveRoot_pow_q88 hq hζ hrle,
    hw', hP'', horth'', hH'', hparent', hne'', hcross,
    htransport⟩

/-! ## Regression: `p = 2`, `q = 3` small model -/

/-- Regression (true call of `reduce91`): `p = 2`,
`q = 3`, `e = 1`, `I = Fin 2`, `part = id`, `z = 0`,
`w i = (1/2)·1_{x=0}`, `ω = -1`, `ζ` a primitive cube
root.  Each `P_i` is the all-`1/2` projection, dephased
children are orthogonal, blocks are `[1]`, parent
`R_0` holds; the reduction returns `e' ≤ 1` with the
cross-child alternative and goal transport. -/
theorem regression91 :
    ∃ (ζ : ℂ) (e' : ℕ) (ζ' : ℂ) (z' : Fin 2 → ℤ)
      (w' : Fin 2 → ℕ → ℚ),
      IsPrimitiveRoot ζ (3 ^ 1) ∧ e' ≤ 1
      ∧ IsPrimitiveRoot ζ' (3 ^ e')
      ∧ (∀ i, Paqbr87B2.proj87B2 ζ' z' (3 ^ e') (w' i) ≠ 0)
      ∧ (e' = 0 ∨ ∃ i j : Fin 2, ∃ x y : ℕ, i ≠ j
          ∧ x < 3 ^ e' ∧ 0 < w' i x
          ∧ y < 3 ^ e' ∧ 0 < w' j y
          ∧ ¬ (3 : ℤ) ∣ ((x : ℤ) - (y : ℤ)))
      ∧ ((∀ i : Fin 2, Paqbr88B2.RdSupp88 2 1 ζ' z' (3 ^ e')
            (w' i))
          → ∀ i : Fin 2, Paqbr88B2.RdSupp88 2 1 ζ
              (fun _ : Fin 2 => (0 : ℤ)) (3 ^ 1)
              ((fun (_ : Fin 2) x =>
                if x = 0 then (1 : ℚ) / 2 else 0) i)) := by
  classical
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ (3 ^ 1) :=
    ⟨_, Complex.isPrimitiveRoot_exp _ (by norm_num)⟩
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by norm_num)
  have hstar : star ζ = ζ⁻¹ :=
    Paqbr83A1.star_primitive83A1 hζ (by norm_num)
  have hω : IsPrimitiveRoot (-1 : ℂ) 2 :=
    IsPrimitiveRoot.neg_one 0 (by norm_num)
  have hωstar : starRingEnd ℂ (-1 : ℂ) = (-1 : ℂ)⁻¹ := by
    simp
  set w : Fin 2 → ℕ → ℚ :=
    fun _ x => if x = 0 then (1 : ℚ) / 2 else 0 with hw_def
  have hw : ∀ i x, 0 ≤ w i x := by
    intro i x
    simp only [hw_def]
    split_ifs <;> norm_num
  have hentry : ∀ (i : Fin 2) (ξ η : Fin 2),
      Paqbr87B2.proj87B2 ζ (fun _ : Fin 2 => (0 : ℤ)) (3 ^ 1)
          (w i) ξ η = 1 / 2 := by
    intro i ξ η
    simp [Paqbr87B2.proj87B2_apply, hw_def,
      Finset.sum_range_succ]
  have hentry3 : ∀ (i : Fin 2) (ξ η : Fin 2),
      Paqbr87B2.proj87B2 ζ (fun _ : Fin 2 => (0 : ℤ)) 3
          (w i) ξ η = 1 / 2 :=
    fun i ξ η => hentry i ξ η
  have hP : ∀ i, Paqbr87B3.IsProj87
      (Paqbr87B2.proj87B2 ζ (fun _ : Fin 2 => (0 : ℤ)) (3 ^ 1)
        (w i)) := by
    intro i
    constructor
    · ext ξ η
      simp only [Matrix.conjTranspose_apply]
      rw [hentry i η ξ, hentry i ξ η]
      norm_num
    · ext ξ η
      rw [Matrix.mul_apply]
      simp only [Fin.sum_univ_two]
      rw [hentry i ξ 0, hentry i 0 η, hentry i ξ 1,
        hentry i 1 η, hentry i ξ η]
      norm_num
  have horth : ∀ i j : Fin 2, i ≠ j →
      Paqbr87B3.conjPhase87
          (Paqbr87B3.omegaPhase87 (-1 : ℂ) i id)
          (Paqbr87B2.proj87B2 ζ (fun _ : Fin 2 => (0 : ℤ))
            (3 ^ 1) (w i))
        * Paqbr87B3.conjPhase87
            (Paqbr87B3.omegaPhase87 (-1 : ℂ) j id)
            (Paqbr87B2.proj87B2 ζ (fun _ : Fin 2 => (0 : ℤ))
              (3 ^ 1) (w j)) = 0 := by
    intro i j hij
    ext ξ η
    fin_cases i <;> fin_cases j <;> simp at hij
    · fin_cases ξ <;> fin_cases η <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two,
          Paqbr87B3.omegaConj_entry87 (by norm_num : (-1 : ℂ) ≠ 0)
            hωstar, hentry3]
    · fin_cases ξ <;> fin_cases η <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two,
          Paqbr87B3.omegaConj_entry87 (by norm_num : (-1 : ℂ) ≠ 0)
            hωstar, hentry3]
  have hH : ∀ β : Fin 2, Paqbr87B3.IsProj87
      (Paqbr87B3.block87 id β
        (∑ i, Paqbr87B2.proj87B2 ζ (fun _ : Fin 2 => (0 : ℤ))
          (3 ^ 1) (w i))) := by
    intro β
    have hblock : ∀ ξ η : {ξ : Fin 2 // id ξ = β},
        Paqbr87B3.block87 id β
          (∑ i, Paqbr87B2.proj87B2 ζ (fun _ : Fin 2 => (0 : ℤ))
            (3 ^ 1) (w i)) ξ η = 1 := by
      intro ξ η
      simp only [Paqbr87B3.block87_apply,
        Fin.sum_univ_two, Matrix.add_apply]
      rw [hentry 0 ξ.1 η.1]
      norm_num
    constructor
    · ext ξ η
      simp only [Matrix.conjTranspose_apply, hblock]
      norm_num
    · ext ξ η
      rw [Matrix.mul_apply, Finset.sum_eq_single ξ]
      · simp only [hblock]
        norm_num
      · intro κ _ hκ
        exact absurd (Subtype.ext (by
          have h1 : κ.1 = β := κ.2
          have h2 : ξ.1 = β := ξ.2
          rw [h1, h2])) hκ
      · intro h
        exact absurd (Finset.mem_univ ξ) h
  have hW : ∀ x, (∑ i, w i) x
      = if x = 0 then (1 : ℚ) else 0 := by
    intro x
    rw [Finset.sum_apply, Fin.sum_univ_two]
    simp only [hw_def]
    split_ifs <;> norm_num
  have hparent : Paqbr88B2.RdSupp88 2 0 ζ
      (fun ξ : {ξ : Fin 2 // id ξ = 0} =>
        (fun _ : Fin 2 => (0 : ℤ)) ξ.1) (3 ^ 1) (∑ i, w i) := by
    have htot : Paqbr87B2.total87B2 (3 ^ 1) (∑ i, w i) = 1 := by
      simp [Paqbr87B2.total87B2, hW]
    refine Paqbr89B2.lemma24_RdSupp89 (by norm_num)
      (by norm_num) (by norm_num) ζ _ (∑ i, w i) hζ hζ0
      hstar ?_ ?_ ?_ ?_
    · intro x
      rw [hW]
      split_ifs <;> norm_num
    · ext ξ η
      rw [Matrix.mul_apply, Finset.sum_eq_single ξ]
      · simp only [Paqbr87B2.proj87B2_apply]
        simp [Finset.sum_range_succ, hW]
      · intro κ _ hκ
        exact absurd (Subtype.ext (by
          have h1 : κ.1 = 0 := κ.2
          have h2 : ξ.1 = 0 := ξ.2
          rw [h1, h2])) hκ
      · intro h
        exact absurd (Finset.mem_univ ξ) h
    · refine ⟨0, by norm_num, ?_⟩
      have hcnt : Paqbr87B2.cnt87B2
          (fun ξ : {ξ : Fin 2 // id ξ = 0} =>
            (fun _ : Fin 2 => (0 : ℤ)) ξ.1) (3 ^ 1) 0 = 1 := by
        decide
      rw [hcnt, htot]
      norm_num
    · rw [htot]
      exact ⟨1, 1, by norm_num, by norm_num⟩
  have hne : ∀ i, Paqbr87B2.proj87B2 ζ
      (fun _ : Fin 2 => (0 : ℤ)) (3 ^ 1) (w i) ≠ 0 := by
    intro i hi
    have h := congrFun (congrFun hi 0) 0
    rw [hentry i 0 0] at h
    norm_num at h
  obtain ⟨e', ζ', z', w', hle, hprim, -, -, -, -, -, hne',
    hcross, htransport⟩ :=
    reduce91 (p := 2) (q := 3) (by norm_num) (by norm_num)
      (by norm_num) hω hωstar 1 (by norm_num) ζ hζ id
      (fun _ : Fin 2 => (0 : ℤ)) w 0 0 hw hP horth hH
      ⟨0, rfl⟩ hparent hne
  exact ⟨ζ, e', ζ', z', w', hζ, hle, hprim, hne', hcross,
    htransport⟩

#check @conjPhase_comp91
#check @conjPhase_mul_unit91
#check @gauge_unit91
#check @compWeight_eq_zero_of_weight_zero91
#check @rdSupp_ambient_iff91
#check @exists_support_of_proj_ne_zero91
#check @gauge_family91
#check @cross_child91
#check @reduce91
#check @regression91

#print axioms conjPhase_comp91
#print axioms conjPhase_mul_unit91
#print axioms gauge_unit91
#print axioms compWeight_eq_zero_of_weight_zero91
#print axioms rdSupp_ambient_iff91
#print axioms exists_support_of_proj_ne_zero91
#print axioms gauge_family91
#print axioms cross_child91
#print axioms reduce91
#print axioms regression91

end Paqbr91F2
