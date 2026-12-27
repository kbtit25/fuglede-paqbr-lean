module

public import Mathlib
public import PaqBRC.PaqbrBatch91B2
public import PaqBRC.PaqbrBatch91B3
public import PaqBRC.PaqbrBatch91F1
public import PaqBRC.PaqbrBatch91F2
public import PaqBRC.PaqbrBatch91F3
public import PaqBRC.PaqbrBatch91F4

@[expose] public section

/-!
# Batch91 G2: final assembly of Song–Wang Theorem 2,
# modulo the literal zero-child branch `hZero` only

Strong induction on the `q`-exponent `e`, assembling the
already-proved pieces (no new supply `Prop`, no
`sorry`/`admit`/custom axioms):

* `e = 0`: F1 `hR1_91F1` (unconditional).
* some child projection zero: the sole residual literal
  hypothesis `hZero`, verbatim the `hZero` shape of 91C2
  `theorem2_91` (G1 supplies it; integration then deletes
  it).  Nothing else is assumed.
* all children nonzero, `e ≥ 1`: F2 `reduce91` (the 91C2
  `hReduce` shape, unconditional) reduces to a common-coset
  family at exponent `e' ≤ e` with goal transport.
  `e' = 0` is F1 `hR1_91F1` again.  For `e' ≥ 1` the
  cross-child unit difference feeds F3
  `mask_dichotomy_refined91` (91C2's own dichotomy is not
  fine enough: its full-frequency alternative does not give
  B3's `hmaskNZ`):
  - equal lift counts (`cntPart91` form, converted to B2's
    `res89` subtype-card form) + the strong-induction
    hypothesis at `e' - 1` (B2's `hIH` is the full
    Theorem 2 at `e' - 1`) feed B2
    `theorem2_mask_zero91`;
  - full frequency in every part + `mask88 ζ' z' 1 ≠ 0`
    feed B3 `theorem2_mask_nonzero91`, whose `h25` is
    supplied per disconnected child by F3 `h25_of_sat91`:
    the relative unit `y` is chosen from the reduced
    family's cross-child pair (one of the two support
    points differs from the child's `x0` modulo `q`, since
    they differ from each other), and F3's literal `h25sat`
    is F1 `lemma25_fixed_row91F1` specialised at
    `η₀ = ζ'`, `e := r`, `k := e' - r`,
    `a₀ := y - (x0 % q^r)`, `θ = ζ'^(q^(e'-r))`
    (F3 header, residual 1), with idempotence of the
    reduced projection from 87B2 `proj_ambient87B2_isProj`
    on the child's least coset (as in B3's own proof).

`hThm2_91G2` is the 91F4 `hThm2` family statement
(`e = b - 1`, `ζ' = (stdAddChar 1)^(q)`, `ω` the given
primitive `p`-th root — no existence construction needed,
primitivity/star are hypotheses of that shape), relative
to `hZero` quantified over the instance.  **Deviation,
flagged:** 91F4's `hThm2` variable quantifies over all
`p q` with no primality/distinctness hypotheses, which
Theorem 2 as proved (B2/B3/F2/F3 all consume
`hp hq hpq`) does not supply; `hThm2_91G2` therefore
inserts `p.Prime → q.Prime → p ≠ q` after `∀ p q`.
Consequently the 91F4 tops (`hTwoPrimary_of_hThm2` etc.),
which consume the literal prime-free `hThm2`, are not fed
here; that is the exact remaining signature gap, to be
closed by restating 91F4's variable with the prime
hypotheses (its only call site already has them).
-/

namespace Paqbr91G2

open Finset Matrix Polynomial

attribute [local instance] Classical.propDecidable

/-- `cntPart91` (filter-card form, F3 dichotomy output) is
B2's subtype-card form with `res89`. -/
theorem cntPart91_eq_card91 {I : Type*} [Fintype I]
    [DecidableEq I] {p : ℕ} (part : I → Fin p) (z : I → ℤ)
    (β : Fin p) (n t : ℕ) :
    Paqbr91B1.cntPart91 part z β n t
      = Fintype.card {ξ : I // part ξ = β
          ∧ Paqbr89B1.res89 z n ξ = t} := by
  rw [Paqbr91B1.cntPart91, Fintype.card_subtype]
  congr 1

/-- **Theorem 2, full statement, modulo `hZero` only.**
`hZero` is verbatim the zero-child hypothesis shape of
91C2 `theorem2_91`; every other branch is unconditional
(F1 `hR1`, F2 `reduce91`, F3 refined dichotomy + B6,
B2 mask-zero, B3 mask-nonzero, F1 Lemma 2.5). -/
theorem theorem2_91G2.{u} {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) {ω : ℂ}
    (hω : IsPrimitiveRoot ω p)
    (hωstar : starRingEnd ℂ ω = ω⁻¹)
    (hZero : ∀ (e : ℕ) (ζ : ℂ), IsPrimitiveRoot ζ (q ^ e) →
      ∀ {I : Type u} [Fintype I] [DecidableEq I]
      (part : I → Fin p) (z : I → ℤ)
      (w : Fin p → ℕ → ℚ) (β0 : Fin p) (d : ℕ),
      (∀ i x, 0 ≤ w i x) →
      (∀ i, Paqbr87B3.IsProj87
        (Paqbr87B2.proj87B2 ζ z (q ^ e) (w i))) →
      (∀ i j : Fin p, i ≠ j →
        Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω i part)
            (Paqbr87B2.proj87B2 ζ z (q ^ e) (w i))
          * Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω j part)
              (Paqbr87B2.proj87B2 ζ z (q ^ e) (w j)) = 0) →
      (∀ β : Fin p, Paqbr87B3.IsProj87
        (Paqbr87B3.block87 part β
          (∑ i, Paqbr87B2.proj87B2 ζ z (q ^ e) (w i)))) →
      (∃ ξ, part ξ = β0) →
      Paqbr88B2.RdSupp88 p d ζ
        (fun ξ : {ξ : I // part ξ = β0} => z ξ.1)
        (q ^ e) (∑ i, w i) →
      (∃ i, Paqbr87B2.proj87B2 ζ z (q ^ e) (w i) = 0) →
      ∀ i, Paqbr88B2.RdSupp88 p (d + 1) ζ z (q ^ e) (w i)) :
    ∀ (e : ℕ) (ζ : ℂ), IsPrimitiveRoot ζ (q ^ e) →
      ∀ {I : Type u} [Fintype I] [DecidableEq I]
      (part : I → Fin p) (z : I → ℤ)
      (w : Fin p → ℕ → ℚ) (β0 : Fin p) (d : ℕ),
      (∀ i x, 0 ≤ w i x) →
      (∀ i, Paqbr87B3.IsProj87
        (Paqbr87B2.proj87B2 ζ z (q ^ e) (w i))) →
      (∀ i j : Fin p, i ≠ j →
        Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω i part)
            (Paqbr87B2.proj87B2 ζ z (q ^ e) (w i))
          * Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω j part)
              (Paqbr87B2.proj87B2 ζ z (q ^ e) (w j)) = 0) →
      (∀ β : Fin p, Paqbr87B3.IsProj87
        (Paqbr87B3.block87 part β
          (∑ i, Paqbr87B2.proj87B2 ζ z (q ^ e) (w i)))) →
      (∃ ξ, part ξ = β0) →
      Paqbr88B2.RdSupp88 p d ζ
        (fun ξ : {ξ : I // part ξ = β0} => z ξ.1)
        (q ^ e) (∑ i, w i) →
      ∀ i, Paqbr88B2.RdSupp88 p (d + 1) ζ z (q ^ e) (w i) := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    intro ζ hζ I instF instD part z w β0 d hw hP horth hH
      hβ0 hparent
    by_cases he0 : e = 0
    · subst he0
      exact @Paqbr91F1.hR1_91F1 p q hp hq hpq ω hω hωstar ζ hζ
        I instF instD part z w β0 d hw hP horth hH hβ0 hparent
    have he : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr he0
    by_cases hzero : ∃ i,
        Paqbr87B2.proj87B2 ζ z (q ^ e) (w i) = 0
    · exact hZero e ζ hζ part z w β0 d hw hP horth hH hβ0
        hparent hzero
    have hne : ∀ i, Paqbr87B2.proj87B2 ζ z (q ^ e) (w i) ≠ 0 := by
      push Not at hzero
      exact hzero
    obtain ⟨e', ζ', z', w', he'le, hζ', hw', hP', horth', hH',
      hparent', hne', hcross, htransport⟩ :=
      @Paqbr91F2.reduce91 p q hp hq hpq ω hω hωstar e he ζ hζ
        I instF instD part z w β0 d hw hP horth hH hβ0 hparent
        hne
    apply htransport
    by_cases he'0 : e' = 0
    · subst he'0
      exact @Paqbr91F1.hR1_91F1 p q hp hq hpq ω hω hωstar ζ'
        hζ' I instF instD part z' w' β0 d hw' hP' horth' hH'
        hβ0 hparent'
    have he' : 1 ≤ e' := Nat.one_le_iff_ne_zero.mpr he'0
    obtain ⟨ci, cj, cx, cy, hcij, hcx, hwx, hcy, hwy, hunit⟩ :=
      hcross.resolve_left he'0
    rcases Paqbr91F3.mask_dichotomy_refined91 hp hq hpq he'
        hω hωstar hζ' part hw' hP' horth' hcij hcx hcy hwx hwy
        hunit with
      hcounts | ⟨hfull, hmaskNZ⟩
    · -- Mask zero: B2 with IH at `e' - 1`.
      have hnz : ∀ i, Paqbr87B2.total87B2 (q ^ e') (w' i) ≠ 0 := by
        intro i htot
        obtain ⟨x, hx, hxne⟩ :=
          Paqbr91F2.exists_support_of_proj_ne_zero91 ζ' z'
            (q ^ e') (w' i) (hne' i)
        have hpos : 0 < w' i x :=
          lt_of_le_of_ne (hw' i x) (Ne.symm hxne)
        have hle : w' i x ≤ Paqbr87B2.total87B2 (q ^ e') (w' i) :=
          Finset.single_le_sum (fun t _ => hw' i t)
            (Finset.mem_range.mpr hx)
        rw [htot] at hle
        linarith
      have hmask : ∀ β : Fin p, ∀ s : ℕ, s < q ^ (e' - 1) →
          ∀ j : ℕ, j < q →
          Fintype.card {ξ : I // part ξ = β
              ∧ Paqbr89B1.res89 z' (q ^ e') ξ
                = s + j * q ^ (e' - 1)}
            = Fintype.card {ξ : I // part ξ = β
                ∧ Paqbr89B1.res89 z' (q ^ e') ξ = s} := by
        intro β s hs j hj
        rw [← cntPart91_eq_card91, ← cntPart91_eq_card91]
        exact hcounts β s j hs hj
      have hIH : ∀ (I' : Type u) [Fintype I'] [DecidableEq I']
          (part' : I' → Fin p) (z' : I' → ℤ)
          (w' : Fin p → ℕ → ℚ) (ζ'' : ℂ),
          IsPrimitiveRoot ζ'' (q ^ (e' - 1)) →
          (∀ i x, 0 ≤ w' i x) →
          (∀ i, Paqbr87B3.IsProj87
            (Paqbr87B2.proj87B2 ζ'' z' (q ^ (e' - 1)) (w' i))) →
          (∀ i j : Fin p, i ≠ j →
            Paqbr87B3.conjPhase87
                (Paqbr87B3.omegaPhase87 ω i part')
                (Paqbr87B2.proj87B2 ζ'' z' (q ^ (e' - 1)) (w' i))
              * Paqbr87B3.conjPhase87
                  (Paqbr87B3.omegaPhase87 ω j part')
                  (Paqbr87B2.proj87B2 ζ'' z' (q ^ (e' - 1))
                    (w' j))
              = 0) →
          (∀ β : Fin p, Paqbr87B3.IsProj87
            (Paqbr87B3.block87 part' β
              (∑ i, Paqbr87B2.proj87B2 ζ'' z' (q ^ (e' - 1))
                (w' i)))) →
          ∀ (β0' : Fin p) (d' : ℕ), (∃ ξ : I', part' ξ = β0') →
          Paqbr88B2.RdSupp88 p d' ζ''
            (fun ξ : {ξ : I' // part' ξ = β0'} => z' ξ.1)
            (q ^ (e' - 1)) (∑ i, w' i) →
          ∀ i, Paqbr88B2.RdSupp88 p (d' + 1) ζ'' z'
            (q ^ (e' - 1)) (w' i) := by
        intro I' _ _ part' z'' w'' ζ'' hζ'' hw'' hP'' horth''
          hH'' β0' d' hβ0' hparent''
        exact ih (e' - 1) (by omega) ζ'' hζ'' part' z'' w''
          β0' d' hw'' hP'' horth'' hH'' hβ0' hparent''
      exact Paqbr91B2.theorem2_mask_zero91 hp hq hpq he' hω
        hωstar hζ' part hw' hP' horth' hH' β0 hβ0 hparent' hnz
        hmask hIH
    · -- Mask nonzero: B3, `h25` from F3 + F1 Lemma 2.5.
      intro i0
      apply Paqbr91B3.theorem2_mask_nonzero91 hp hq hpq he' hω
        hωstar hζ' part hw' hP' horth' hH' β0 hparent' hfull
        hmaskNZ _ i0
      intro i0 x0 r hr1 hre hx0 hwx0 hcoset hnotnext hmask0 hdis
      -- Relative unit from the cross-child pair.
      obtain ⟨j, y, hy, hwy', hunit'⟩ :
          ∃ j y, y < q ^ e' ∧ 0 < w' j y
            ∧ ¬ (q : ℤ) ∣ ((y : ℤ) - (x0 : ℤ)) := by
        by_cases h1 : (q : ℤ) ∣ ((cx : ℤ) - (x0 : ℤ))
        · refine ⟨cj, cy, hcy, hwy, ?_⟩
          intro h2
          apply hunit
          have h3 : (q : ℤ) ∣ ((cx : ℤ) - (x0 : ℤ))
              - ((cy : ℤ) - (x0 : ℤ)) := dvd_sub h1 h2
          have h4 : ((cx : ℤ) - (x0 : ℤ))
              - ((cy : ℤ) - (x0 : ℤ)) = (cx : ℤ) - (cy : ℤ) := by
            ring
          rwa [h4] at h3
        · exact ⟨ci, cx, hcx, hwx, h1⟩
      apply Paqbr91F3.h25_of_sat91 hp hq hpq hω hωstar hζ' part
        hw' hP' horth' hH' hr1 hre hx0 hwx0 hcoset hy hwy'
        hunit' hfull hnotnext hmask0 hdis
      -- `h25sat`: F1 Lemma 2.5 at `η₀ = ζ'`, `e := r`,
      -- `k := e' - r`, `a₀ := y - (x0 % q^r)`.
      intro f hbdep hfix ξ hξ
      have hζ'0 : ζ' ≠ 0 := hζ'.ne_zero (pow_pos hq.pos e').ne'
      have hstar' : star ζ' = ζ'⁻¹ :=
        Paqbr91B3.star_eq_inv_of_prim91 hζ' (pow_pos hq.pos e').ne'
      have ha0 : ¬ (q : ℤ)
          ∣ ((y : ℤ) - ((x0 % q ^ r : ℕ) : ℤ)) := by
        intro hdvd
        apply hunit'
        have hqr : (q : ℤ) ∣ ((q ^ r : ℕ) : ℤ) := by
          exact_mod_cast dvd_pow_self q (by omega : r ≠ 0)
        have hmod : ((x0 : ℤ) - ((x0 % q ^ r : ℕ) : ℤ))
            = (q ^ r : ℕ) * ((x0 / q ^ r : ℕ) : ℤ) := by
          have h := Nat.div_add_mod x0 (q ^ r)
          have h' := congrArg (Nat.cast (R := ℤ)) h
          rw [Nat.cast_add, Nat.cast_mul] at h'
          push_cast
          linarith [h']
        have hsub : (q : ℤ) ∣ ((y : ℤ) - ((x0 % q ^ r : ℕ) : ℤ))
            - ((x0 : ℤ) - ((x0 % q ^ r : ℕ) : ℤ)) :=
          dvd_sub hdvd (by
            rw [hmod]
            exact dvd_mul_of_dvd_left hqr _)
        have heq : ((y : ℤ) - ((x0 % q ^ r : ℕ) : ℤ))
            - ((x0 : ℤ) - ((x0 % q ^ r : ℕ) : ℤ))
            = (y : ℤ) - (x0 : ℤ) := by ring
        rwa [heq] at hsub
      -- Idempotence of the reduced projection (B3 route).
      have hLm : q ^ (e' - r) * q ^ r = q ^ e' := by
        rw [← pow_add, Nat.sub_add_cancel hre.le]
      have hsupp : ∀ x ∈ range (q ^ (e' - r) * q ^ r),
          (∀ t ∈ range (q ^ (e' - r)),
            x ≠ x0 % q ^ r + q ^ r * t) → w' i0 x = 0 := by
        intro x hx hnot
        by_contra hwne
        have hpos : 0 < w' i0 x :=
          lt_of_le_of_ne (hw' i0 x) (Ne.symm hwne)
        have hxlt : x < q ^ e' := hLm ▸ Finset.mem_range.mp hx
        have hmod : x % q ^ r = x0 % q ^ r := hcoset x hxlt hpos
        have hxeq : x = x0 % q ^ r + q ^ r * (x / q ^ r) := by
          have h := Nat.mod_add_div x (q ^ r)
          omega
        have ht : x / q ^ r < q ^ (e' - r) := by
          have h1 : q ^ r * (x / q ^ r) ≤ x := Nat.mul_div_le x _
          have h2 : x < q ^ r * q ^ (e' - r) := by
            rw [mul_comm]; exact Finset.mem_range.mp hx
          exact (Nat.mul_lt_mul_left (pow_pos hq.pos r)).mp
            (lt_of_le_of_lt h1 h2)
        exact hnot (x / q ^ r) (Finset.mem_range.mpr ht) hxeq
      have hPred : Paqbr87B2.proj87B2 (ζ' ^ (q ^ r)) z'
            (q ^ (e' - r))
            (Paqbr87B2.restrictWeight87B2 (x0 % q ^ r) (q ^ r)
              (w' i0))
          * Paqbr87B2.proj87B2 (ζ' ^ (q ^ r)) z' (q ^ (e' - r))
            (Paqbr87B2.restrictWeight87B2 (x0 % q ^ r) (q ^ r)
              (w' i0))
          = Paqbr87B2.proj87B2 (ζ' ^ (q ^ r)) z' (q ^ (e' - r))
            (Paqbr87B2.restrictWeight87B2 (x0 % q ^ r) (q ^ r)
              (w' i0)) := by
        have h := (Paqbr87B2.proj_ambient87B2_isProj hζ'0 hstar'
          z' (Nat.mod_lt _ (pow_pos hq.pos r)) (pow_pos hq.pos r)
          (w' i0) hsupp (by rw [hLm]; exact (hP' i0).1)
          (by rw [hLm]; exact (hP' i0).2)).2
        rwa [zpow_natCast] at h
      have hζred : IsPrimitiveRoot (ζ' ^ (q ^ r))
          (q ^ (e' - r)) :=
        Paqbr88B1.isPrimitiveRoot_pow_q88 hq hζ' hre.le
      have hθ : IsPrimitiveRoot (ζ' ^ (q ^ (e' - r))) (q ^ r) := by
        have h := Paqbr88B1.isPrimitiveRoot_pow_q88 hq hζ'
          (r := e' - r) (by omega)
        rwa [Nat.sub_sub_self hre.le] at h
      have hη0 : IsPrimitiveRoot ζ' (q ^ (r + (e' - r))) := by
        rwa [Nat.add_sub_cancel' hre.le]
      exact Paqbr91F1.lemma25_fixed_row91F1 hq hr1 ha0 z'
        (Paqbr87B2.restrictWeight87B2 (x0 % q ^ r) (q ^ r)
          (w' i0))
        (fun t => hw' i0 _) hζred hη0 hθ rfl hPred f 1 one_ne_zero
        hbdep hfix ξ hξ

/-- **91F4 `hThm2` shape, relative to `hZero`** (instance-
quantified), with `p.Prime → q.Prime → p ≠ q` inserted
after `∀ p q` — see module header for the exact deviation
from 91F4's prime-free variable.  Here `e = b - 1`,
`ζ' = (stdAddChar (1 : ZMod (q^b)))^q` and `ω` are the
given primitive roots; the parent weight
`(fun t => ∑ i, w i t)` is `(∑ i, w i)` by `sum_apply`. -/
theorem hThm2_91G2
    (hZero : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
      ∀ ω : ℂ, IsPrimitiveRoot ω p →
      starRingEnd ℂ ω = ω⁻¹ →
      ∀ (e : ℕ) (ζ : ℂ), IsPrimitiveRoot ζ (q ^ e) →
      ∀ {I : Type} [Fintype I] [DecidableEq I]
      (part : I → Fin p) (z : I → ℤ)
      (w : Fin p → ℕ → ℚ) (β0 : Fin p) (d : ℕ),
      (∀ i x, 0 ≤ w i x) →
      (∀ i, Paqbr87B3.IsProj87
        (Paqbr87B2.proj87B2 ζ z (q ^ e) (w i))) →
      (∀ i j : Fin p, i ≠ j →
        Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω i part)
            (Paqbr87B2.proj87B2 ζ z (q ^ e) (w i))
          * Paqbr87B3.conjPhase87 (Paqbr87B3.omegaPhase87 ω j part)
              (Paqbr87B2.proj87B2 ζ z (q ^ e) (w j)) = 0) →
      (∀ β : Fin p, Paqbr87B3.IsProj87
        (Paqbr87B3.block87 part β
          (∑ i, Paqbr87B2.proj87B2 ζ z (q ^ e) (w i)))) →
      (∃ ξ, part ξ = β0) →
      Paqbr88B2.RdSupp88 p d ζ
        (fun ξ : {ξ : I // part ξ = β0} => z ξ.1)
        (q ^ e) (∑ i, w i) →
      (∃ i, Paqbr87B2.proj87B2 ζ z (q ^ e) (w i) = 0) →
      ∀ i, Paqbr88B2.RdSupp88 p (d + 1) ζ z (q ^ e) (w i)) :
    ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
    ∀ a b v : ℕ, ∀ [NeZero (p ^ a)] [NeZero (q ^ b)],
    ∀ {I : Type} [Fintype I] [DecidableEq I]
      (part : I → Fin p) (z : I → ℤ) (w : Fin p → ℕ → ℚ),
      IsPrimitiveRoot
          ((ZMod.stdAddChar (1 : ZMod (p ^ a))) ^ p ^ (a - 1)) p
        → starRingEnd ℂ
            ((ZMod.stdAddChar (1 : ZMod (p ^ a))) ^ p ^ (a - 1))
          = ((ZMod.stdAddChar (1 : ZMod (p ^ a)))
              ^ p ^ (a - 1))⁻¹
        → IsPrimitiveRoot
            ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
            (q ^ (b - 1))
        → (∀ i t, 0 ≤ w i t)
        → (∀ i : Fin p, Paqbr87B3.IsProj87
            (Paqbr87B2.proj87B2
              ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q) z
              (q ^ (b - 1)) (w i)))
        → (∀ i j : Fin p, i ≠ j →
            Paqbr87B3.conjPhase87
                (Paqbr87B3.omegaPhase87
                  ((ZMod.stdAddChar (1 : ZMod (p ^ a)))
                    ^ p ^ (a - 1)) i part)
                (Paqbr87B2.proj87B2
                  ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q) z
                  (q ^ (b - 1)) (w i))
              * Paqbr87B3.conjPhase87
                  (Paqbr87B3.omegaPhase87
                    ((ZMod.stdAddChar (1 : ZMod (p ^ a)))
                      ^ p ^ (a - 1)) j part)
                  (Paqbr87B2.proj87B2
                    ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q) z
                    (q ^ (b - 1)) (w j)) = 0)
        → (∀ β : Fin p, Paqbr87B3.IsProj87
            (Paqbr87B3.block87 part β
              (∑ i : Fin p, Paqbr87B2.proj87B2
                ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q) z
                (q ^ (b - 1)) (w i))))
        → ∀ β₀ : Fin p, (∃ ξ : I, part ξ = β₀)
          → Paqbr88B2.RdSupp88 p v
              ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q)
              (fun ξ : {ξ : I // part ξ = β₀} => z ξ.1)
              (q ^ (b - 1)) (fun t : ℕ => ∑ i : Fin p, w i t)
          → ∀ i : Fin p, Paqbr88B2.RdSupp88 p (v + 1)
              ((ZMod.stdAddChar (1 : ZMod (q ^ b))) ^ q) z
              (q ^ (b - 1)) (w i) := by
  intro p q hp hq hpq a b v _ _ I _ _ part z w hω hωstar hζ
    hw hP horth hH β₀ hβ₀ hparent
  have hsum : (fun t : ℕ => ∑ i : Fin p, w i t) = ∑ i, w i :=
    funext fun t => (Finset.sum_apply t Finset.univ w).symm
  rw [hsum] at hparent
  exact theorem2_91G2 hp hq hpq hω hωstar
    (hZero p q hp hq hpq _ hω hωstar) (b - 1) _ hζ part z w
    β₀ v hw hP horth hH hβ₀ hparent

/-! ## Regression: `p = 2`, `q = 3` small family, truly
called with `hZero` as a lambda hypothesis -/

/-- Regression: `theorem2_91G2` at `p = 2`, `q = 3`,
`ω = -1`, `e = 0`, `I = Fin 2`, zero family (family
conditions proved concretely, `hZero` fed as a lambda
binder); and `hThm2_91G2` at `p = 2`, `q = 3`, `a = b = 1`
applied to the same zero family shape. -/
theorem regression91G2 : True := by
  have key := fun hZero =>
    theorem2_91G2 (p := 2) (q := 3) (ω := -1) (by norm_num)
      (by norm_num) (by norm_num)
      (IsPrimitiveRoot.neg_one 0 (by norm_num)) (by simp)
      hZero 0 1 IsPrimitiveRoot.one (I := Fin 2) id (fun _ => 0)
      (fun _ _ => 0) 0 0 (by simp)
      (by
        intro i
        refine ⟨?_, ?_⟩ <;> ext a b <;>
          simp [Paqbr87B2.proj87B2_apply, Matrix.mul_apply])
      (by
        intro i j _
        ext a b
        simp [Paqbr87B3.conjPhase87, Paqbr87B2.proj87B2_apply,
          Matrix.mul_apply])
      (by
        intro β
        refine ⟨?_, ?_⟩ <;> ext a b <;>
          simp [Paqbr87B3.block87,
            Paqbr87B2.proj87B2_apply, Matrix.mul_apply])
      ⟨0, rfl⟩
      (by
        intro x _
        have h0 : Paqbr88B2.compWeight88 (1 : ℂ)
            (fun ξ : {ξ : Fin 2 // id ξ = 0}
              => (fun _ => (0 : ℤ)) ξ.1)
            (3 ^ 0) (∑ i : Fin 2, (fun _ _ => (0 : ℚ)) i) x = 0 := by
          simp [Paqbr88B2.compWeight88]
        rw [h0]
        exact ⟨0, 1, by norm_num, by simp⟩)
  have key2 := fun hZero =>
    hThm2_91G2 hZero 2 3 (by norm_num) (by norm_num)
      (by norm_num) 1 1 0 (I := Fin 2) id (fun _ => 0)
      (fun _ _ => 0)
  trivial

#check @cntPart91_eq_card91
#check @theorem2_91G2
#check @hThm2_91G2
#check @regression91G2

#print axioms cntPart91_eq_card91
#print axioms theorem2_91G2
#print axioms hThm2_91G2
#print axioms regression91G2

end Paqbr91G2
