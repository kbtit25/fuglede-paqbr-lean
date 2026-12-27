module
public import Mathlib
public import PaqBRC.PaqbrBatch82A1
@[expose] public section

/-!
Batch82 A2: P1 characteristic-independent one-primary weighted category
separation and singleton-category full row rank. Self-contained (Mathlib + A1).

Route (paper §1): strong induction on `b`. For a support point `x₀`, take the
A1 homogeneous subtree `B'` marked at cross-comparison orders `T`; cross
orthogonality persists for the indicator weight of `B'` (full branching at the
marked level kills the moment), so recursion runs on `B'`. Marked TOP:
DFT along the full TOP fibre separates source LOW tags, then strip LOW and
recurse at `b-1`. Unmarked TOP: all frequencies share one LOW tag (or one
category), gauge cancels along the unique TOP digit, recurse at `b-1`.
-/

namespace Paqbr82A2

open Finset


/-- If `N ∣ a - b` in `ℤ` with `a, b < N` then `a = b`. -/
theorem eq_of_int_dvd_sub82A2 {N a b : ℕ} (ha : a < N) (hb : b < N)
    (h : (N : ℤ) ∣ (a : ℤ) - b) : a = b := by
  obtain ⟨k, hk⟩ := h
  by_cases hk0 : k = 0
  · subst hk0
    simp at hk
    omega
  · exfalso
    have h1 : (N : ℤ) ≤ |(a : ℤ) - b| := by
      rw [hk, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ N)]
      have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
      nlinarith [hk1, (by positivity : (0 : ℤ) ≤ N)]
    have h2 : |(a : ℤ) - b| < N := by
      rw [abs_lt]
      constructor <;> omega
    omega

/-- The order of any power of a primitive `q^b`-th root is `q^e`, `e ≤ b`. -/
theorem exists_orderOf_zpow82A2 {q b : ℕ} (hq : q.Prime) {ξ : ℂ}
    (hξ : IsPrimitiveRoot ξ (q ^ b)) (d : ℤ) :
    ∃ e ≤ b, orderOf (ξ ^ d) = q ^ e := by
  have hdvd : orderOf (ξ ^ d) ∣ q ^ b := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      hξ.pow_eq_one, one_zpow]
  exact (Nat.dvd_prime_pow hq).mp hdvd

/-- Cross order of two distinct frequencies below `q^b` is `q^e`, `1 ≤ e ≤ b`. -/
theorem exists_cross_order82A2 {q b : ℕ} (hq : q.Prime) {ξ : ℂ}
    (hξ : IsPrimitiveRoot ξ (q ^ b)) {e₁ e₂ : ℕ}
    (h₁ : e₁ < q ^ b) (h₂ : e₂ < q ^ b) (hne : e₁ ≠ e₂) :
    ∃ e, 1 ≤ e ∧ e ≤ b ∧ orderOf (ξ ^ ((e₁ : ℤ) - e₂)) = q ^ e := by
  obtain ⟨e, heb, hord⟩ := exists_orderOf_zpow82A2 hq hξ ((e₁ : ℤ) - e₂)
  refine ⟨e, ?_, heb, hord⟩
  by_contra he0
  push Not at he0
  interval_cases e
  simp at hord
  have hdvd : ((q ^ b : ℕ) : ℤ) ∣ (e₁ : ℤ) - e₂ :=
    (hξ.zpow_eq_one_iff_dvd _).mp hord
  exact hne (eq_of_int_dvd_sub82A2 h₁ h₂ hdvd)

/-- A field containing a primitive `q`-th root (`q` prime) has `(q : K) ≠ 0`:
characteristic is external automatically. -/
theorem cast_prime_ne_zero_of_primitive82A2 {K : Type*} [Field K] {q : ℕ}
    (hq : q.Prime) {ω : K} (hω : IsPrimitiveRoot ω q) : (q : K) ≠ 0 := by
  intro hq0
  haveI : CharP K (ringChar K) := ringChar.charP K
  have hdvd : ringChar K ∣ q := (CharP.cast_eq_zero_iff K (ringChar K) q).mp hq0
  have hrc : ringChar K = q := by
    rcases (Nat.dvd_prime hq).mp hdvd with h | h
    · exfalso
      have h1 : ((1 : ℕ) : K) = 0 :=
        (CharP.cast_eq_zero_iff K (ringChar K) 1).mpr (by rw [h])
      simp at h1
    · exact h
  haveI : CharP K q := hrc.symm ▸ ringChar.charP K
  haveI : Fact q.Prime := ⟨hq⟩
  have hω1 : ω = 1 := by
    have h := frobenius_inj K q (a₁ := ω) (a₂ := 1)
    apply h
    show ω ^ q = (1 : K) ^ q
    rw [hω.pow_eq_one, one_pow]
  exact hω.ne_one hq.one_lt hω1

/-- DFT separation along a full fibre: vanishing of all `q` twists forces each
LOW-tag coefficient to vanish. -/
theorem dft_sep82A2 {K : Type*} [Field K] {q : ℕ} (hq : q.Prime) {ω : K}
    (hω : IsPrimitiveRoot ω q) (a : ℕ → K)
    (h : ∀ i < q, ∑ t ∈ Finset.range q, a t * ω ^ (t * i) = 0)
    {t₀ : ℕ} (ht₀ : t₀ < q) : a t₀ = 0 := by
  have hqK : (q : K) ≠ 0 := cast_prime_ne_zero_of_primitive82A2 hq hω
  have hω0 : ω ≠ 0 := hω.ne_zero hq.ne_zero
  have key : ∑ t ∈ Finset.range q,
      a t * (∑ i ∈ Finset.range q, (ω ^ ((t : ℤ) - t₀)) ^ i) = 0 := by
    have step : ∀ t ∈ Finset.range q,
        a t * (∑ i ∈ Finset.range q, (ω ^ ((t : ℤ) - t₀)) ^ i)
          = ∑ i ∈ Finset.range q, ω ^ (-(t₀ : ℤ) * i) * (a t * ω ^ (t * i)) := by
      intro t _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hpow : (ω ^ ((t : ℤ) - t₀)) ^ i
          = ω ^ (-(t₀ : ℤ) * i) * ω ^ (t * i) := by
        have e1 : (ω ^ ((t : ℤ) - t₀)) ^ i = ω ^ (((t : ℤ) - t₀) * (i : ℤ)) := by
          rw [← zpow_natCast, ← zpow_mul]
        have e2 : ω ^ (-(t₀ : ℤ) * i) * ω ^ (t * i)
            = ω ^ (((t : ℤ) - t₀) * (i : ℤ)) := by
          rw [← zpow_natCast ω (t * i), ← zpow_add₀ hω0]
          congr 1
          push_cast
          ring
        rw [e1, e2]
      rw [hpow]
      ring
    rw [Finset.sum_congr rfl step, Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i hi
    rw [← Finset.mul_sum, h i (Finset.mem_range.mp hi), mul_zero]
  have hinner : ∀ t ∈ Finset.range q,
      (∑ i ∈ Finset.range q, (ω ^ ((t : ℤ) - t₀)) ^ i)
        = if t = t₀ then (q : K) else 0 := by
    intro t ht
    by_cases htt : t = t₀
    · subst htt
      simp
    · rw [ite_eq_right htt]
      set η := ω ^ ((t : ℤ) - t₀) with hη
      have hηq : η ^ q = 1 := by
        rw [hη, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
          hω.pow_eq_one, one_zpow]
      have hη1 : η ≠ 1 := by
        intro hcon
        have hdvd : (q : ℤ) ∣ (t : ℤ) - t₀ := (hω.zpow_eq_one_iff_dvd _).mp hcon
        have htq : t < q := Finset.mem_range.mp ht
        exact htt (eq_of_int_dvd_sub82A2 htq ht₀ hdvd)
      have hgeom := geom_sum_mul η q
      rw [hηq, sub_self] at hgeom
      rcases mul_eq_zero.mp hgeom with hs | hs
      · exact hs
      · exfalso
        exact hη1 (sub_eq_zero.mp hs)
  rw [show (∑ t ∈ Finset.range q,
        a t * (∑ i ∈ Finset.range q, (ω ^ ((t : ℤ) - t₀)) ^ i))
      = ∑ t ∈ Finset.range q, a t * (if t = t₀ then (q : K) else 0) from
    Finset.sum_congr rfl fun t ht => by rw [hinner t ht]] at key
  rw [Finset.sum_eq_single t₀] at key
  · rw [ite_eq_left rfl] at key
    rcases mul_eq_zero.mp key with h1 | h1
    · exact h1
    · exact absurd h1 hqK
  · intro t _ htt
    rw [ite_eq_right htt, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_range.mpr ht₀) hnot

/-- Child prefix bound: `v + i q^f < q^(f+1)` for `v < q^f`, `i < q`. -/
theorem child_lt82A2 {q f v i : ℕ} (hq : 0 < q) (hv : v < q ^ f) (hi : i < q) :
    v + i * q ^ f < q ^ (f + 1) := by
  have h1 : i * q ^ f ≤ (q - 1) * q ^ f := Nat.mul_le_mul_right _ (by omega)
  have h2 : (q - 1) * q ^ f + q ^ f = q ^ (f + 1) := by
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    simp [pow_succ']
    ring
  omega

/-- The fibre over a child prefix is the digit fibre inside the parent fibre. -/
theorem filter_digit_eq82A2 {q : ℕ} (hq : 0 < q) (B' : Finset ℕ) (f v i : ℕ)
    (hv : v < q ^ f) :
    (B'.filter (fun x => x % q ^ f = v)).filter (fun x => (x / q ^ f) % q = i)
      = B'.filter (fun x => x % q ^ (f + 1) = v + i * q ^ f) := by
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨hxB, hxmod⟩, hdig⟩
    refine ⟨hxB, ?_⟩
    have hdec := Paqbr82A1.mod_pow_eq q (f + 1) x hq (by omega)
    simp only [Nat.add_sub_cancel] at hdec
    rw [hdec, hxmod, hdig]
  · rintro ⟨hxB, hxmod⟩
    have hmodf : x % q ^ f = v := by
      have h1 : x % q ^ f = (x % q ^ (f + 1)) % q ^ f :=
        (Nat.mod_mod_of_dvd x (pow_dvd_pow q (by omega))).symm
      rw [h1, hxmod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
    refine ⟨⟨hxB, hmodf⟩, ?_⟩
    have hdec := Paqbr82A1.mod_pow_eq q (f + 1) x hq (by omega)
    simp only [Nat.add_sub_cancel] at hdec
    rw [hxmod, hmodf] at hdec
    have h2 := Nat.add_left_cancel hdec
    exact (Nat.mul_right_cancel (pow_pos hq f) h2).symm

/-- Fibre counts of a homogeneous subtree are uniform over occupied prefixes
at each level: marked levels branch `q`-fold, unmarked levels choose one
child, so the leaf count above an occupied node depends only on the level. -/
theorem cnt_uniform82A2 {q b : ℕ} (hq : q.Prime) {B' : Finset ℕ} {T : Finset ℕ}
    (hBlt : ∀ x ∈ B', x < q ^ b)
    (hB : ∀ e : ℕ, 1 ≤ e → e ≤ b → ∀ u < q ^ (e - 1),
      (∃ x ∈ B', x % q ^ (e - 1) = u)
      → (e ∈ T → ∀ i < q, ∃ x ∈ B', x % q ^ e = u + i * q ^ (e - 1))
        ∧ (e ∉ T → ∃! i : ℕ, i < q ∧ ∃ x ∈ B', x % q ^ e = u + i * q ^ (e - 1))) :
    ∀ (k f : ℕ), f + k = b → ∀ v w : ℕ, v < q ^ f → w < q ^ f →
      (∃ x ∈ B', x % q ^ f = v) → (∃ x ∈ B', x % q ^ f = w) →
      (B'.filter (fun x => x % q ^ f = v)).card
        = (B'.filter (fun x => x % q ^ f = w)).card := by
  intro k
  induction k with
  | zero =>
    intro f hf v w hv hw hoccv hoccw
    simp only [Nat.add_zero] at hf
    have hmod : ∀ x ∈ B', x % q ^ f = x := by
      intro x hx
      rw [hf]
      exact Nat.mod_eq_of_lt (hBlt x hx)
    have hfv : B'.filter (fun x => x % q ^ f = v) = {v} := by
      obtain ⟨x, hxB, hxmod⟩ := hoccv
      have hxv : x = v := by
        rw [hmod x hxB] at hxmod
        exact hxmod
      ext y
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hyB, hymod⟩
        rw [hmod y hyB] at hymod
        exact hymod
      · intro hy
        subst hy
        exact ⟨hxv.symm ▸ hxB, Nat.mod_eq_of_lt hv⟩
    have hfw : B'.filter (fun x => x % q ^ f = w) = {w} := by
      obtain ⟨x, hxB, hxmod⟩ := hoccw
      have hxw : x = w := by
        rw [hmod x hxB] at hxmod
        exact hxmod
      ext y
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hyB, hymod⟩
        rw [hmod y hyB] at hymod
        exact hymod
      · intro hy
        subst hy
        exact ⟨hxw.symm ▸ hxB, Nat.mod_eq_of_lt hw⟩
    rw [hfv, hfw, Finset.card_singleton, Finset.card_singleton]
  | succ k ih =>
    intro f hf v w hv hw hoccv hoccw
    have hfb : f + 1 ≤ b := by omega
    have hpart : ∀ u : ℕ, u < q ^ f →
        (B'.filter (fun x => x % q ^ f = u)).card
          = ∑ i ∈ Finset.range q,
            (B'.filter (fun x => x % q ^ (f + 1) = u + i * q ^ f)).card := by
      intro u hu
      rw [Finset.card_eq_sum_card_fiberwise
        (f := fun x => (x / q ^ f) % q) (t := Finset.range q)]
      · apply Finset.sum_congr rfl
        intro i _
        rw [filter_digit_eq82A2 hq.pos B' f u i hu]
      · intro x _
        simp only [Finset.coe_range, Set.mem_Iio]
        exact Nat.mod_lt _ hq.pos
    rw [hpart v hv, hpart w hw]
    by_cases hT : f + 1 ∈ T
    · have hchild : ∀ u : ℕ, u < q ^ f → (∃ x ∈ B', x % q ^ f = u) →
          ∀ i < q, ∃ x ∈ B', x % q ^ (f + 1) = u + i * q ^ f := by
        intro u hu hocc i hi
        have h := (hB (f + 1) (by omega) hfb u (by simpa using hu)
          (by simpa using hocc)).1 hT i hi
        simpa using h
      have hsum : ∀ u : ℕ, u < q ^ f → (∃ x ∈ B', x % q ^ f = u) →
          (∑ i ∈ Finset.range q,
            (B'.filter (fun x => x % q ^ (f + 1) = u + i * q ^ f)).card)
          = q * (B'.filter (fun x => x % q ^ (f + 1) = u)).card := by
        intro u hu hocc
        rw [Finset.sum_congr rfl (g := fun _ =>
          (B'.filter (fun x => x % q ^ (f + 1) = u)).card) ?_]
        · rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        · intro i hi
          have hiq : i < q := Finset.mem_range.mp hi
          exact ih (f + 1) (by omega) (u + i * q ^ f) u
            (child_lt82A2 hq.pos hu hiq)
            (lt_of_lt_of_le hu (Nat.pow_le_pow_right hq.pos (by omega)))
            (hchild u hu hocc i hiq)
            (by simpa using hchild u hu hocc 0 hq.pos)
      rw [hsum v hv hoccv, hsum w hw hoccw]
      congr 1
      exact ih (f + 1) (by omega) v w
        (lt_of_lt_of_le hv (Nat.pow_le_pow_right hq.pos (by omega)))
        (lt_of_lt_of_le hw (Nat.pow_le_pow_right hq.pos (by omega)))
        (by simpa using hchild v hv hoccv 0 hq.pos)
        (by simpa using hchild w hw hoccw 0 hq.pos)
    · have huniq : ∀ u : ℕ, u < q ^ f → (∃ x ∈ B', x % q ^ f = u) →
          ∃! i : ℕ, i < q ∧ ∃ x ∈ B', x % q ^ (f + 1) = u + i * q ^ f := by
        intro u hu hocc
        have h := (hB (f + 1) (by omega) hfb u (by simpa using hu)
          (by simpa using hocc)).2 hT
        simpa using h
      obtain ⟨iv, hiv, hivuniq⟩ := huniq v hv hoccv
      obtain ⟨iw, hiw, hiwuniq⟩ := huniq w hw hoccw
      have hsum : ∀ (u : ℕ) (iu : ℕ), iu < q →
          (∃ x ∈ B', x % q ^ (f + 1) = u + iu * q ^ f) →
          (∀ i : ℕ, i < q → (∃ x ∈ B', x % q ^ (f + 1) = u + i * q ^ f) → i = iu) →
          (∑ i ∈ Finset.range q,
            (B'.filter (fun x => x % q ^ (f + 1) = u + i * q ^ f)).card)
          = (B'.filter (fun x => x % q ^ (f + 1) = u + iu * q ^ f)).card := by
        intro u iu hiu hocc huniq'
        rw [Finset.sum_eq_single iu]
        · intro i hi hiiu
          have hiq : i < q := Finset.mem_range.mp hi
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro x hxB hxmod
          exact hiiu (huniq' i hiq ⟨x, hxB, hxmod⟩)
        · intro hnot
          exact absurd (Finset.mem_range.mpr hiu) hnot
      rw [hsum v iv hiv.1 hiv.2 (fun i hi hocc => hivuniq i ⟨hi, hocc⟩),
        hsum w iw hiw.1 hiw.2 (fun i hi hocc => hiwuniq i ⟨hi, hocc⟩)]
      exact ih (f + 1) (by omega) (v + iv * q ^ f) (w + iw * q ^ f)
        (child_lt82A2 hq.pos hv hiv.1) (child_lt82A2 hq.pos hw hiw.1)
        hiv.2 hiw.2

/-- Cross moment vanishes for the indicator weight of a homogeneous subtree
at a marked level: full branching there makes the fibre sum a geometric sum
of a primitive `q`-th root, with uniform fibre counts. -/
theorem momentZ_indicator_subtree_eq_zero82A2 {q b : ℕ} (hq : q.Prime)
    {B' : Finset ℕ} {T : Finset ℕ}
    (hBlt : ∀ x ∈ B', x < q ^ b)
    (hB : ∀ e : ℕ, 1 ≤ e → e ≤ b → ∀ u < q ^ (e - 1),
      (∃ x ∈ B', x % q ^ (e - 1) = u)
      → (e ∈ T → ∀ i < q, ∃ x ∈ B', x % q ^ e = u + i * q ^ (e - 1))
        ∧ (e ∉ T → ∃! i : ℕ, i < q ∧ ∃ x ∈ B', x % q ^ e = u + i * q ^ (e - 1)))
    {ξ : ℂ} {d : ℤ} {e : ℕ} (he1 : 1 ≤ e) (heb : e ≤ b) (heT : e ∈ T)
    (hord : orderOf (ξ ^ d) = q ^ e) :
    Paqbr82A1.momentZ q b (fun x => if x ∈ B' then 1 else 0) ξ d = 0 := by
  obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
  have hξd : IsPrimitiveRoot (ξ ^ d) (q ^ (f + 1)) :=
    IsPrimitiveRoot.iff_orderOf.mpr hord
  set ω := (ξ ^ d) ^ (q ^ f) with hωdef
  have hω : IsPrimitiveRoot ω q := by
    have h := hξd.pow_of_dvd (p := q ^ f) (pow_pos hq.pos f).ne'
      (pow_dvd_pow q (by omega))
    rwa [pow_succ', Nat.mul_div_cancel _ (pow_pos hq.pos f)] at h
  have hsumB : Paqbr82A1.momentZ q b (fun x => if x ∈ B' then 1 else 0) ξ d
      = ∑ x ∈ B', ξ ^ (d * (x : ℤ)) := by
    unfold Paqbr82A1.momentZ
    have hsub : B' ⊆ Finset.range (q ^ b) :=
      fun x hx => Finset.mem_range.mpr (hBlt x hx)
    rw [← Finset.sum_subset hsub (fun x _ hx => by simp [hx])]
    apply Finset.sum_congr rfl
    intro x hx
    simp [hx]
  rw [hsumB, ← Finset.sum_fiberwise_of_maps_to
    (s := B') (t := Finset.range (q ^ f)) (g := fun x => x % q ^ f)
    (fun x _ => Finset.mem_range.mpr (Nat.mod_lt _ (pow_pos hq.pos f)))]
  apply Finset.sum_eq_zero
  intro u hu
  have huq : u < q ^ f := Finset.mem_range.mp hu
  by_cases hocc : ∃ x ∈ B', x % q ^ f = u
  · rw [← Finset.sum_fiberwise_of_maps_to
      (s := B'.filter (fun x => x % q ^ f = u)) (t := Finset.range q)
      (g := fun x => (x / q ^ f) % q)
      (fun x _ => Finset.mem_range.mpr (Nat.mod_lt _ hq.pos))]
    have hchild : ∀ i < q, ∃ x ∈ B', x % q ^ (f + 1) = u + i * q ^ f := by
      intro i hi
      have h := (hB (f + 1) (by omega) heb u (by simpa using huq)
        (by simpa using hocc)).1 heT i hi
      simpa using h
    have hterm : ∀ i ∈ Finset.range q,
        (∑ x ∈ (B'.filter (fun x => x % q ^ f = u)).filter
            (fun x => (x / q ^ f) % q = i), ξ ^ (d * (x : ℤ)))
        = ((ξ ^ d) ^ u * ((B'.filter
            (fun x => x % q ^ (f + 1) = u)).card : ℂ)) * ω ^ i := by
      intro i hi
      have hiq : i < q := Finset.mem_range.mp hi
      rw [filter_digit_eq82A2 hq.pos B' f u i huq]
      have hcnt : (B'.filter (fun x => x % q ^ (f + 1) = u + i * q ^ f)).card
          = (B'.filter (fun x => x % q ^ (f + 1) = u)).card :=
        cnt_uniform82A2 hq hBlt hB (b - (f + 1)) (f + 1) (by omega)
          (u + i * q ^ f) u (child_lt82A2 hq.pos huq hiq)
          (lt_of_lt_of_le huq (Nat.pow_le_pow_right hq.pos (by omega)))
          (hchild i hiq) (by simpa using hchild 0 hq.pos)
      rw [Finset.sum_congr rfl (g := fun _ =>
          (ξ ^ d) ^ u * ω ^ i)]
      · rw [Finset.sum_const, hcnt, nsmul_eq_mul]
        ring
      · intro x hx
        have hxmod : x % q ^ (f + 1) = u + i * q ^ f :=
          (Finset.mem_filter.mp hx).2
        have h1 : ξ ^ (d * (x : ℤ)) = (ξ ^ d) ^ x := by
          rw [zpow_mul, zpow_natCast]
        have h2 : x = (u + i * q ^ f) + q ^ (f + 1) * (x / q ^ (f + 1)) := by
          have h := Nat.div_add_mod x (q ^ (f + 1))
          rw [hxmod] at h
          omega
        rw [h1, h2, pow_add, pow_mul, ← hord, pow_orderOf_eq_one, one_pow,
          mul_one, pow_add, mul_comm i (q ^ f), pow_mul]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      hω.geom_sum_eq_zero hq.one_lt, mul_zero]
  · rw [Finset.filter_eq_empty_iff.mpr
      (fun x hxB hxmod => hocc ⟨x, hxB, hxmod⟩)]
    simp

/-- Gauge factorisation: stripping the source LOW digit `t = e % q` and the
target TOP digit `i₀` from `ζ ^ (e * x₀)`. -/
theorem pow_gauge82A2 {K : Type*} [Field K] {q b' : ℕ} {ζ : K}
    (hζ : IsPrimitiveRoot ζ (q ^ (b' + 1))) {e t u₀ i₀ x₀ : ℕ}
    (he : e % q = t) (hx : x₀ = u₀ + i₀ * q ^ b') :
    ζ ^ (e * x₀)
      = (ζ ^ (t * u₀) * (ζ ^ (q ^ b')) ^ (t * i₀)) * (ζ ^ q) ^ ((e / q) * u₀) := by
  have heq : e = t + q * (e / q) := by
    have h := Nat.mod_add_div e q
    rw [he] at h
    omega
  have hexp : e * x₀ = t * u₀ + q * ((e / q) * u₀) + q ^ b' * (t * i₀)
      + q ^ (b' + 1) * ((e / q) * i₀) := by
    conv_lhs => rw [heq, hx]
    rw [pow_succ']
    ring
  rw [hexp, pow_add, pow_add, pow_add, pow_mul ζ q ((e / q) * u₀),
    pow_mul ζ (q ^ b') (t * i₀), pow_mul ζ (q ^ (b' + 1)) ((e / q) * i₀),
    hζ.pow_eq_one, one_pow, mul_one]
  ring

/-- Reduced moment identity: projecting the weight to lower prefixes and
squaring the root corresponds to multiplying the frequency by `q`. -/
theorem momentZ_prefixMass82A2 {q b' : ℕ} (hq : q.Prime) (μB : ℕ → ℕ)
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ (q ^ (b' + 1))) (d' : ℤ) :
    Paqbr82A1.momentZ q b'
        (fun u => Paqbr82A1.prefixMass q (b' + 1) b' u μB) (ξ ^ q) d'
      = Paqbr82A1.momentZ q (b' + 1) μB ξ ((q : ℤ) * d') := by
  have hξ0 : ξ ≠ 0 := hξ.ne_zero (pow_pos hq.pos _).ne'
  unfold Paqbr82A1.momentZ Paqbr82A1.prefixMass
  have step : ∀ u ∈ Finset.range (q ^ b'),
      ((∑ x ∈ Finset.range (q ^ (b' + 1)),
          if x % q ^ b' = u then μB x else 0 : ℕ) : ℂ) * (ξ ^ q) ^ (d' * (u : ℤ))
        = ∑ x ∈ Finset.range (q ^ (b' + 1)),
          (if x % q ^ b' = u then (μB x : ℂ) else 0) * (ξ ^ q) ^ (d' * (u : ℤ)) := by
    intro u _
    rw [Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : x % q ^ b' = u <;> simp [h]
  rw [Finset.sum_congr rfl step, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_eq_single (x % q ^ b')]
  · -- main term
    rw [ite_eq_left rfl]
    congr 1
    · -- (ξ^q)^(d' * (x % q^b')) = ξ^((q*d') * x)
      have hpow : (ξ ^ q) ^ (d' * ((x % q ^ b' : ℕ) : ℤ))
          = ξ ^ (((q : ℤ) * d') * (x : ℤ)) := by
        have hcast : (x : ℤ) = ((x % q ^ b' : ℕ) : ℤ)
            + ((q ^ b' : ℕ) : ℤ) * ((x / q ^ b' : ℕ) : ℤ) := by
          have h := Nat.div_add_mod x (q ^ b')
          have h2 : x = x % q ^ b' + q ^ b' * (x / q ^ b') := by omega
          exact_mod_cast h2
        have hexp : ((q : ℤ) * d') * (x : ℤ)
            = (q : ℤ) * (d' * ((x % q ^ b' : ℕ) : ℤ))
              + ((q ^ (b' + 1) : ℕ) : ℤ) * (d' * ((x / q ^ b' : ℕ) : ℤ)) := by
          have hpow' : ((q ^ (b' + 1) : ℕ) : ℤ)
              = (q : ℤ) * ((q ^ b' : ℕ) : ℤ) := by
            rw [pow_succ']
            push_cast
            ring
          rw [hcast, hpow']
          ring
        rw [hexp, zpow_add₀ hξ0,
          zpow_mul ξ ((q ^ (b' + 1) : ℕ) : ℤ) (d' * ((x / q ^ b' : ℕ) : ℤ)),
          zpow_natCast, hξ.pow_eq_one, one_zpow, mul_one,
          ← zpow_natCast ξ q, ← zpow_mul]
      exact hpow
  · intro u _ hu
    rw [ite_eq_right (Ne.symm hu), zero_mul]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.mod_lt x (pow_pos hq.pos b'))) hnot

attribute [local instance] Classical.propDecidable

/-- **P1 category separation** (paper §1): disjoint frequency categories,
cross-orthogonal for the integer weight `μ` over `ℂ`, have separately vanishing
relation components over any field `K` containing a primitive `q^b`-th root
(characteristic external automatically; `b = 0` trivial axis included). -/
theorem category_separation82A2 {q : ℕ} (hq : q.Prime) :
    ∀ (b : ℕ) (μ : ℕ → ℕ) (E : Finset ℕ), (∀ e ∈ E, e < q ^ b) →
      (∃ x, x < q ^ b ∧ μ x ≠ 0) →
      ∀ {ι : Type*} (cat : ℕ → ι) {ξ : ℂ}, IsPrimitiveRoot ξ (q ^ b) →
        (∀ e ∈ E, ∀ e' ∈ E, cat e ≠ cat e' →
          Paqbr82A1.momentZ q b μ ξ ((e : ℤ) - e') = 0) →
        ∀ {K : Type*} [Field K] {ζ : K}, IsPrimitiveRoot ζ (q ^ b) →
          ∀ (c : ℕ → K),
            (∀ x, x < q ^ b → μ x ≠ 0 → ∑ e ∈ E, c e * ζ ^ (e * x) = 0) →
            ∀ (κ : ι) (x : ℕ), x < q ^ b → μ x ≠ 0 →
              ∑ e ∈ E.filter (fun e => cat e = κ), c e * ζ ^ (e * x) = 0 := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro μ E hE hμ ι cat ξ hξ hcross K _ ζ hζ c hrel κ x₀ hx₀ hμx₀
    rcases Nat.eq_zero_or_pos b with rfl | hbpos
    · -- b = 0: E ⊆ {0}
      simp only [pow_zero] at hE hx₀
      by_cases h0E : (0 : ℕ) ∈ E
      · have hEeq : E = {0} := by
          ext e
          simp only [Finset.mem_singleton]
          constructor
          · intro he
            have := hE e he
            omega
          · intro he
            rw [he]
            exact h0E
        by_cases hcat : cat 0 = κ
        · have hrel0 := hrel x₀ (by simpa using hx₀) hμx₀
          rw [hEeq] at hrel0 ⊢
          rw [Finset.filter_singleton, ite_eq_left hcat]
          simpa using hrel0
        · rw [hEeq, Finset.filter_singleton, ite_eq_right hcat]
          simp
      · rw [Finset.filter_eq_empty_iff.mpr]
        · simp
        · intro e he _
          apply h0E
          have := hE e he
          have : e = 0 := by omega
          rw [this] at he
          exact he
    · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      -- marked levels: cross-comparison orders
      set T := (Finset.Icc 1 (b' + 1)).filter (fun e =>
        ∃ e₁ ∈ E, ∃ e₂ ∈ E, cat e₁ ≠ cat e₂
          ∧ orderOf (ξ ^ ((e₁ : ℤ) - e₂)) = q ^ e) with hTdef
      have hTchild : ∀ e ∈ T, ∀ u < q ^ (e - 1), ∀ i j : ℕ, i < q → j < q →
          Paqbr82A1.prefixMass q (b' + 1) e (u + i * q ^ (e - 1)) μ
            = Paqbr82A1.prefixMass q (b' + 1) e (u + j * q ^ (e - 1)) μ := by
        intro e he u hu i j hi hj
        obtain ⟨heIcc, e₁, he₁, e₂, he₂, hcat, hord⟩ := Finset.mem_filter.mp he
        obtain ⟨he1, heb⟩ := Finset.mem_Icc.mp heIcc
        exact Paqbr82A1.pureZero_child_eq82A1 q (b' + 1) e μ hq he1 heb ξ
          ((e₁ : ℤ) - e₂) hξ hord (hcross e₁ he₁ e₂ he₂ hcat) u hu i j hi hj
      obtain ⟨B', hx₀B, hBsupp, hBbranch⟩ :=
        Paqbr82A1.homogeneous_subtree82A1 q (b' + 1) μ hq T
          (Finset.filter_subset _ _) hTchild x₀ hx₀ hμx₀
      have hBlt : ∀ x ∈ B', x < q ^ (b' + 1) := fun x hx => (hBsupp x hx).1
      set μB : ℕ → ℕ := fun x => if x ∈ B' then 1 else 0 with hμBdef
      -- cross orthogonality persists for the indicator weight of B'
      have hcrossB : ∀ e₁ ∈ E, ∀ e₂ ∈ E, cat e₁ ≠ cat e₂ →
          Paqbr82A1.momentZ q (b' + 1) μB ξ ((e₁ : ℤ) - e₂) = 0 := by
        intro e₁ he₁ e₂ he₂ hcat
        obtain ⟨e, he1, heb, hord⟩ := exists_cross_order82A2 hq hξ
          (hE e₁ he₁) (hE e₂ he₂) (fun h => hcat (by rw [h]))
        have heT : e ∈ T := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨he1, heb⟩, e₁, he₁, e₂, he₂, hcat, hord⟩
        exact momentZ_indicator_subtree_eq_zero82A2 hq hBlt hBbranch he1 heb
          heT hord
      set u₀ := x₀ % q ^ b' with hu₀def
      set i₀ := (x₀ / q ^ b') % q with hi₀def
      have hx₀decomp : x₀ = u₀ + i₀ * q ^ b' := by
        have h := Paqbr82A1.mod_pow_eq q (b' + 1) x₀ hq.pos (by omega)
        simp only [Nat.add_sub_cancel] at h
        rw [Nat.mod_eq_of_lt hx₀] at h
        exact h
      have hu₀ : u₀ < q ^ b' := Nat.mod_lt _ (pow_pos hq.pos _)
      have hi₀ : i₀ < q := Nat.mod_lt _ hq.pos
      set μ' : ℕ → ℕ := fun u => Paqbr82A1.prefixMass q (b' + 1) b' u μB
        with hμ'def
      have hμ'u₀ : μ' u₀ ≠ 0 := by
        have hle : μB x₀ ≤ μ' u₀ := Paqbr82A1.le_prefixMass q (b' + 1) b' μB hx₀
        have h1 : μB x₀ = 1 := by simp [hμBdef, hx₀B]
        omega
      have hocc_of_mu' : ∀ u : ℕ, μ' u ≠ 0 → ∃ x ∈ B', x % q ^ b' = u := by
        intro u hu
        by_contra hocc
        push Not at hocc
        apply hu
        show Paqbr82A1.prefixMass q (b' + 1) b' u μB = 0
        unfold Paqbr82A1.prefixMass
        apply Finset.sum_eq_zero
        intro x _
        by_cases hxB : x ∈ B'
        · rw [ite_eq_right (hocc x hxB)]
        · by_cases h : x % q ^ b' = u <;> simp [h, hμBdef, hxB]
      have hξ' : IsPrimitiveRoot (ξ ^ q) (q ^ b') := by
        have h := hξ.pow_of_dvd (p := q) hq.ne_zero ⟨q ^ b', pow_succ' q b'⟩
        rwa [pow_succ', Nat.mul_div_cancel_left _ hq.pos] at h
      have hζ' : IsPrimitiveRoot (ζ ^ q) (q ^ b') := by
        have h := hζ.pow_of_dvd (p := q) hq.ne_zero ⟨q ^ b', pow_succ' q b'⟩
        rwa [pow_succ', Nat.mul_div_cancel_left _ hq.pos] at h
      set ω : K := ζ ^ (q ^ b') with hωdef
      have hω : IsPrimitiveRoot ω q := by
        have h := hζ.pow_of_dvd (p := q ^ b') (pow_pos hq.pos b').ne'
          (pow_dvd_pow q (by omega))
        rwa [pow_succ', Nat.mul_div_cancel _ (pow_pos hq.pos b')] at h
      have hζ0 : ζ ≠ 0 := hζ.ne_zero (pow_pos hq.pos _).ne'
      have hω0 : ω ≠ 0 := hω.ne_zero hq.ne_zero
      -- key recursion step for a fixed LOW tag t
      have key : ∀ t : ℕ, t < q →
          (∀ u : ℕ, u < q ^ b' → μ' u ≠ 0 →
            ∑ e' ∈ (E.filter (fun e => e % q = t)).image (fun e => e / q),
              c (t + q * e') * (ζ ^ q) ^ (e' * u) = 0) →
          ∑ e ∈ E.filter (fun e => cat e = κ ∧ e % q = t),
            c e * ζ ^ (e * x₀) = 0 := by
        intro t ht hrel'
        set E't := (E.filter (fun e => e % q = t)).image (fun e => e / q)
          with hE'tdef
        have hmem : ∀ e' : ℕ, e' ∈ E't ↔ t + q * e' ∈ E := by
          intro e'
          constructor
          · intro he'
            obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
            obtain ⟨heE, het⟩ := Finset.mem_filter.mp he
            have : t + q * (e / q) = e := by
              have h := Nat.mod_add_div e q
              rw [het] at h
              omega
            rw [this]
            exact heE
          · intro he'
            apply Finset.mem_image.mpr
            refine ⟨t + q * e', Finset.mem_filter.mpr ⟨he', ?_⟩, ?_⟩
            · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
            · rw [Nat.add_mul_div_left t e' hq.pos, Nat.div_eq_of_lt ht,
                Nat.zero_add]
        have hE'bound : ∀ e' ∈ E't, e' < q ^ b' := by
          intro e' he'
          have h1 : t + q * e' < q ^ (b' + 1) := hE _ ((hmem e').mp he')
          have h2 : q * e' < q * q ^ b' := by
            have h3 : q * e' ≤ t + q * e' := Nat.le_add_left _ _
            rw [pow_succ'] at h1
            omega
          exact (Nat.mul_lt_mul_left hq.pos).mp h2
        have hcross' : ∀ e₁' ∈ E't, ∀ e₂' ∈ E't,
            cat (t + q * e₁') ≠ cat (t + q * e₂') →
            Paqbr82A1.momentZ q b' μ' (ξ ^ q) ((e₁' : ℤ) - e₂') = 0 := by
          intro e₁' he₁' e₂' he₂' hcat
          show Paqbr82A1.momentZ q b'
              (fun u => Paqbr82A1.prefixMass q (b' + 1) b' u μB) (ξ ^ q)
              ((e₁' : ℤ) - e₂') = 0
          rw [momentZ_prefixMass82A2 hq μB hξ ((e₁' : ℤ) - e₂'),
            show (q : ℤ) * ((e₁' : ℤ) - e₂')
              = ((t + q * e₁' : ℕ) : ℤ) - ((t + q * e₂' : ℕ) : ℤ) by
              push_cast; ring]
          exact hcrossB _ ((hmem e₁').mp he₁') _ ((hmem e₂').mp he₂') hcat
        have hih := ih b' (by omega) μ' E't hE'bound ⟨u₀, hu₀, hμ'u₀⟩
          (fun e' => cat (t + q * e')) hξ' hcross' hζ'
          (fun e' => c (t + q * e')) hrel' κ u₀ hu₀ hμ'u₀
        -- convert the IH conclusion back to frequencies in E
        have hconv : ∑ e' ∈ E't.filter (fun e' => cat (t + q * e') = κ),
              c (t + q * e') * (ζ ^ q) ^ (e' * u₀)
            = ∑ e ∈ E.filter (fun e => e % q = t ∧ cat e = κ),
              c (t + q * (e / q)) * (ζ ^ q) ^ ((e / q) * u₀) := by
          have hset : E't.filter (fun e' => cat (t + q * e') = κ)
              = (E.filter (fun e => e % q = t ∧ cat e = κ)).image
                (fun e => e / q) := by
            rw [hE'tdef, Finset.filter_image]
            congr 1
            ext e
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨⟨heE, het⟩, hcat⟩
              have hte : t + q * (e / q) = e := by
                have h := Nat.mod_add_div e q
                rw [het] at h
                omega
              exact ⟨heE, het, by rwa [hte] at hcat⟩
            · rintro ⟨heE, het, hcat⟩
              have hte : t + q * (e / q) = e := by
                have h := Nat.mod_add_div e q
                rw [het] at h
                omega
              exact ⟨⟨heE, het⟩, by rw [hte]; exact hcat⟩
          rw [hset, Finset.sum_image]
          intro e₁ he₁ e₂ he₂ hdiv
          obtain ⟨-, het₁, -⟩ := Finset.mem_filter.mp he₁
          obtain ⟨-, het₂, -⟩ := Finset.mem_filter.mp he₂
          have h1 : e₁ = t + q * (e₁ / q) := by
            have h := Nat.mod_add_div e₁ q
            rw [het₁] at h
            omega
          have h2 : e₂ = t + q * (e₂ / q) := by
            have h := Nat.mod_add_div e₂ q
            rw [het₂] at h
            omega
          change e₁ / q = e₂ / q at hdiv
          rw [h1, h2, hdiv]
        rw [hconv] at hih
        -- goal sum is a gauge multiple of the IH sum
        have hgoal : ∑ e ∈ E.filter (fun e => cat e = κ ∧ e % q = t),
              c e * ζ ^ (e * x₀)
            = (ζ ^ (t * u₀) * ω ^ (t * i₀))
              * ∑ e ∈ E.filter (fun e => e % q = t ∧ cat e = κ),
                c (t + q * (e / q)) * (ζ ^ q) ^ ((e / q) * u₀) := by
          rw [Finset.mul_sum]
          have hfilter : E.filter (fun e => cat e = κ ∧ e % q = t)
              = E.filter (fun e => e % q = t ∧ cat e = κ) := by
            apply Finset.filter_congr
            intro e _
            exact and_comm
          rw [hfilter]
          apply Finset.sum_congr rfl
          intro e he
          obtain ⟨-, het, -⟩ := Finset.mem_filter.mp he
          have hte : t + q * (e / q) = e := by
            have h := Nat.mod_add_div e q
            rw [het] at h
            omega
          rw [hte, pow_gauge82A2 hζ het hx₀decomp, hωdef]
          ring
        rw [hgoal, hih, mul_zero]
      -- relation conversion for a fixed LOW tag (used in marked case)
      have hrelconv : ∀ t : ℕ, t < q → ∀ u : ℕ,
          (∑ e ∈ E.filter (fun e => e % q = t), c e * ζ ^ (e * u))
            = ζ ^ (t * u)
              * ∑ e' ∈ (E.filter (fun e => e % q = t)).image (fun e => e / q),
                c (t + q * e') * (ζ ^ q) ^ (e' * u) := by
        intro t ht u
        rw [Finset.sum_image, Finset.mul_sum]
        · apply Finset.sum_congr rfl
          intro e he
          obtain ⟨-, het⟩ := Finset.mem_filter.mp he
          have hte : t + q * (e / q) = e := by
            have h := Nat.mod_add_div e q
            rw [het] at h
            omega
          have hgauge : ζ ^ (e * u)
              = ζ ^ (t * u) * (ζ ^ q) ^ ((e / q) * u) := by
            have h := pow_gauge82A2 hζ het (x₀ := u) (u₀ := u) (i₀ := 0)
              (by simp)
            simpa using h
          rw [hte, hgauge]
          ring
        · intro e₁ he₁ e₂ he₂ hdiv
          obtain ⟨-, het₁⟩ := Finset.mem_filter.mp he₁
          obtain ⟨-, het₂⟩ := Finset.mem_filter.mp he₂
          have h1 : e₁ = t + q * (e₁ / q) := by
            have h := Nat.mod_add_div e₁ q
            rw [het₁] at h
            omega
          have h2 : e₂ = t + q * (e₂ / q) := by
            have h := Nat.mod_add_div e₂ q
            rw [het₂] at h
            omega
          change e₁ / q = e₂ / q at hdiv
          rw [h1, h2, hdiv]
      by_cases hT : b' + 1 ∈ T
      · -- marked TOP: DFT along the full TOP fibre separates LOW tags
        have hkey : ∀ t : ℕ, t < q →
            ∑ e ∈ E.filter (fun e => cat e = κ ∧ e % q = t),
              c e * ζ ^ (e * x₀) = 0 := by
          intro t ht
          apply key t ht
          intro u hu hμ'u
          obtain ⟨xb, hxbB, hxbmod⟩ := hocc_of_mu' u hμ'u
          -- DFT coefficients
          have hdft : ∀ i < q,
              ∑ s ∈ Finset.range q,
                (∑ e ∈ E.filter (fun e => e % q = s), c e * ζ ^ (e * u))
                  * ω ^ (s * i) = 0 := by
            intro i hi
            have hmemB : u + i * q ^ b' ∈ B' := by
              have h := (hBbranch (b' + 1) (by omega) le_rfl u
                (by simpa using hu) ⟨xb, hxbB, by simpa using hxbmod⟩).1 hT i hi
              obtain ⟨x, hxB, hxmod⟩ := h
              simp only [Nat.add_sub_cancel] at hxmod
              rw [Nat.mod_eq_of_lt (hBlt x hxB)] at hxmod
              rw [← hxmod]
              exact hxB
            have hrelx := hrel (u + i * q ^ b')
              (child_lt82A2 hq.pos hu hi) (hBsupp _ hmemB).2
            rw [← hrelx, ← Finset.sum_fiberwise_of_maps_to
              (s := E) (t := Finset.range q) (g := fun e => e % q)
              (fun e _ => Finset.mem_range.mpr (Nat.mod_lt _ hq.pos))]
            apply Finset.sum_congr rfl
            intro s _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro e he
            obtain ⟨-, hes⟩ := Finset.mem_filter.mp he
            have h1 : ζ ^ (e * (u + i * q ^ b'))
                = (ζ ^ (s * u) * ω ^ (s * i)) * (ζ ^ q) ^ ((e / q) * u) :=
              pow_gauge82A2 hζ hes rfl
            have h2 : ζ ^ (e * u) = ζ ^ (s * u) * (ζ ^ q) ^ ((e / q) * u) := by
              have h := pow_gauge82A2 hζ hes (x₀ := u) (u₀ := u) (i₀ := 0)
                (by simp)
              simpa using h
            rw [h1, h2]
            ring
          have hat := dft_sep82A2 hq hω
            (fun s => ∑ e ∈ E.filter (fun e => e % q = s), c e * ζ ^ (e * u))
            hdft ht
          rw [hrelconv t ht u] at hat
          rcases mul_eq_zero.mp hat with h | h
          · exact absurd h (pow_ne_zero _ hζ0)
          · exact h
        -- assemble over LOW tags
        rw [← Finset.sum_fiberwise_of_maps_to
          (s := E.filter (fun e => cat e = κ)) (t := Finset.range q)
          (g := fun e => e % q)
          (fun e _ => Finset.mem_range.mpr (Nat.mod_lt _ hq.pos))]
        apply Finset.sum_eq_zero
        intro t ht
        rw [Finset.filter_filter]
        exact hkey t (Finset.mem_range.mp ht)
      · -- unmarked TOP
        by_cases hcat2 : ∃ e₁ ∈ E, ∃ e₂ ∈ E, cat e₁ ≠ cat e₂
        · obtain ⟨e₁, he₁, e₂, he₂, hcat⟩ := hcat2
          set t := e₁ % q with htdef
          have ht : t < q := Nat.mod_lt _ hq.pos
          have hcmp : ∀ a ∈ E, ∀ b ∈ E, cat a ≠ cat b → a % q = b % q := by
            intro a ha b hb hcatab
            obtain ⟨s, hs1, hsb, hord⟩ := exists_cross_order82A2 hq hξ
              (hE a ha) (hE b hb) (fun h => hcatab (by rw [h]))
            have hsT : s ∈ T := Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨hs1, hsb⟩, a, ha, b, hb, hcatab, hord⟩
            have hsle : s ≤ b' := by
              by_contra hgt
              push Not at hgt
              have : s = b' + 1 := by omega
              subst this
              exact hT hsT
            -- ξ^(a-b) has order q^s ∣ q^b', so q ∣ a - b
            have hpow1 : (ξ ^ ((a : ℤ) - b)) ^ (q ^ b') = 1 := by
              have h1 : (ξ ^ ((a : ℤ) - b)) ^ (q ^ s) = 1 := by
                rw [← hord]
                exact pow_orderOf_eq_one _
              have h2 : q ^ b' = q ^ s * q ^ (b' - s) := by
                rw [← pow_add]
                congr 1
                omega
              rw [h2, pow_mul, h1, one_pow]
            have hdvd : ((q ^ (b' + 1) : ℕ) : ℤ)
                ∣ ((q ^ b' : ℕ) : ℤ) * ((a : ℤ) - b) := by
              have h : ξ ^ (((q ^ b' : ℕ) : ℤ) * ((a : ℤ) - b)) = 1 := by
                rw [mul_comm, zpow_mul, zpow_natCast]
                exact hpow1
              exact (hξ.zpow_eq_one_iff_dvd _).mp h
            have hdvdq : (q : ℤ) ∣ (a : ℤ) - b := by
              have h1 : ((q ^ (b' + 1) : ℕ) : ℤ)
                  = ((q ^ b' : ℕ) : ℤ) * (q : ℤ) := by
                rw [pow_succ']
                push_cast
                ring
              rw [h1] at hdvd
              exact (Int.mul_dvd_mul_iff_left
                (by exact_mod_cast (pow_pos hq.pos b').ne' : ((q ^ b' : ℕ) : ℤ) ≠ 0)).mp hdvd
            have hmodeq : a ≡ b [MOD q] := by
              rw [Nat.modEq_iff_dvd]
              have h : (q : ℤ) ∣ (b : ℤ) - a := by
                obtain ⟨k, hk⟩ := hdvdq
                exact ⟨-k, by linear_combination -hk⟩
              exact h
            exact hmodeq
          have hall : ∀ e ∈ E, e % q = t := by
            intro e he
            by_cases hc : cat e = cat e₁
            · have h1 : e % q = e₂ % q :=
                hcmp e he e₂ he₂ (by rw [hc]; exact hcat)
              have h2 : e₁ % q = e₂ % q := hcmp e₁ he₁ e₂ he₂ hcat
              exact h1.trans h2.symm
            · exact hcmp e he e₁ he₁ hc
          have hrel' : ∀ u : ℕ, u < q ^ b' → μ' u ≠ 0 →
              ∑ e' ∈ (E.filter (fun e => e % q = t)).image (fun e => e / q),
                c (t + q * e') * (ζ ^ q) ^ (e' * u) = 0 := by
            intro u hu hμ'u
            obtain ⟨xb, hxbB, hxbmod⟩ := hocc_of_mu' u hμ'u
            obtain ⟨i, ⟨hi, x, hxB, hxmod⟩, -⟩ :=
              (hBbranch (b' + 1) (by omega) le_rfl u (by simpa using hu)
                ⟨xb, hxbB, by simpa using hxbmod⟩).2 hT
            simp only [Nat.add_sub_cancel] at hxmod
            rw [Nat.mod_eq_of_lt (hBlt x hxB)] at hxmod
            have hmemB : u + i * q ^ b' ∈ B' := hxmod ▸ hxB
            have hrelx := hrel (u + i * q ^ b')
              (child_lt82A2 hq.pos hu hi) (hBsupp _ hmemB).2
            have hconv : ∑ e' ∈ (E.filter (fun e => e % q = t)).image
                  (fun e => e / q), c (t + q * e') * (ζ ^ q) ^ (e' * u)
                = ∑ e ∈ E, c e * (ζ ^ q) ^ ((e / q) * u) := by
              rw [Finset.sum_image]
              · rw [Finset.filter_true_of_mem hall]
                apply Finset.sum_congr rfl
                intro e he
                have hte : t + q * (e / q) = e := by
                  have h := Nat.mod_add_div e q
                  rw [hall e he] at h
                  omega
                rw [hte]
              · intro e₁' he₁' e₂' he₂' hdiv
                obtain ⟨-, het₁⟩ := Finset.mem_filter.mp he₁'
                obtain ⟨-, het₂⟩ := Finset.mem_filter.mp he₂'
                have h1 : e₁' = t + q * (e₁' / q) := by
                  have h := Nat.mod_add_div e₁' q
                  rw [het₁] at h
                  omega
                have h2 : e₂' = t + q * (e₂' / q) := by
                  have h := Nat.mod_add_div e₂' q
                  rw [het₂] at h
                  omega
                change e₁' / q = e₂' / q at hdiv
                rw [h1, h2, hdiv]
            rw [hconv]
            have hgauge : (ζ ^ (t * u) * ω ^ (t * i))
                * ∑ e ∈ E, c e * (ζ ^ q) ^ ((e / q) * u) = 0 := by
              rw [Finset.mul_sum, ← hrelx]
              apply Finset.sum_congr rfl
              intro e he
              have h1 : ζ ^ (e * (u + i * q ^ b'))
                  = (ζ ^ (t * u) * ω ^ (t * i)) * (ζ ^ q) ^ ((e / q) * u) :=
                pow_gauge82A2 hζ (hall e he) rfl
              rw [h1]
              ring
            rcases mul_eq_zero.mp hgauge with h | h
            · exact absurd h (mul_ne_zero (pow_ne_zero _ hζ0)
                (pow_ne_zero _ hω0))
            · exact h
          have hgoal := key t ht hrel'
          have hfilter : E.filter (fun e => cat e = κ)
              = E.filter (fun e => cat e = κ ∧ e % q = t) := by
            apply Finset.filter_congr
            intro e he
            simp [hall e he]
          rw [hfilter]
          exact hgoal
        · -- at most one category present
          push Not at hcat2
          by_cases hκ : ∃ e ∈ E, cat e = κ
          · obtain ⟨e₀, he₀, hκ0⟩ := hκ
            have hfilter : E.filter (fun e => cat e = κ) = E := by
              apply Finset.filter_true_of_mem
              intro e he
              rw [hcat2 e he e₀ he₀, hκ0]
            rw [hfilter]
            exact hrel x₀ hx₀ hμx₀
          · push Not at hκ
            rw [Finset.filter_eq_empty_iff.mpr]
            · simp
            · intro e he hcatκ
              exact hκ e he hcatκ


/-- **Singleton-category full row rank**: pairwise cross-orthogonal frequencies
have linearly independent relation rows; any pointwise relation on the support
forces every coefficient to vanish, over any field containing a primitive
`q^b`-th root. -/
theorem full_row_rank82A2 {q : ℕ} (hq : q.Prime) (b : ℕ) (μ : ℕ → ℕ)
    (E : Finset ℕ) (hE : ∀ e ∈ E, e < q ^ b)
    (hμ : ∃ x, x < q ^ b ∧ μ x ≠ 0)
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ (q ^ b))
    (horth : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' →
      Paqbr82A1.momentZ q b μ ξ ((e : ℤ) - e') = 0)
    {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ (q ^ b))
    (c : ℕ → K)
    (hrel : ∀ x, x < q ^ b → μ x ≠ 0 → ∑ e ∈ E, c e * ζ ^ (e * x) = 0) :
    ∀ e ∈ E, c e = 0 := by
  intro e₀ he₀
  have hμ' := hμ
  obtain ⟨x, hx, hμx⟩ := hμ'
  have h := category_separation82A2 hq b μ E hE hμ id hξ
    (fun e he e' he' hne => horth e he e' he' hne) hζ c hrel e₀ x hx hμx
  rw [Finset.sum_eq_single e₀] at h
  · rcases mul_eq_zero.mp h with h1 | h1
    · exact h1
    · exact absurd h1 (pow_ne_zero _ (hζ.ne_zero (pow_pos hq.pos b).ne'))
  · intro e he hne
    obtain ⟨-, hid⟩ := (@Finset.mem_filter ℕ (fun e => id e = e₀)
      (fun a => Classical.propDecidable (id a = e₀)) E e).mp he
    exact absurd hid hne
  · intro hnot
    exact absurd ((@Finset.mem_filter ℕ (fun e => id e = e₀)
      (fun a => Classical.propDecidable (id a = e₀)) E e₀).mpr
      ⟨he₀, rfl⟩) hnot

/-- Full row rank in `LinearIndependent` form: the Fourier rows indexed by
`E`, restricted to the support of `μ`, are linearly independent over `K`. -/
theorem linearIndependent_rows82A2 {q : ℕ} (hq : q.Prime) (b : ℕ) (μ : ℕ → ℕ)
    (E : Finset ℕ) (hE : ∀ e ∈ E, e < q ^ b)
    (hμ : ∃ x, x < q ^ b ∧ μ x ≠ 0)
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ (q ^ b))
    (horth : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' →
      Paqbr82A1.momentZ q b μ ξ ((e : ℤ) - e') = 0)
    {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ (q ^ b)) :
    LinearIndependent K
      (fun e : E => fun x : {x : ℕ // x < q ^ b ∧ μ x ≠ 0} =>
        ζ ^ ((e : ℕ) * (x : ℕ))) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg e₀
  have hrel : ∀ x, x < q ^ b → μ x ≠ 0 →
      ∑ e ∈ E, (if h : e ∈ E then g ⟨e, h⟩ else 0) * ζ ^ (e * x) = 0 := by
    intro x hx hμx
    have hg' := congrFun hg ⟨x, hx, hμx⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at hg'
    have h2 : (∑ e : E, g e * ζ ^ ((e : ℕ) * x))
        = ∑ e ∈ E, (if h : e ∈ E then g ⟨e, h⟩ else 0) * ζ ^ (e * x) := by
      rw [← Finset.sum_attach E
        (fun e => (if h : e ∈ E then g ⟨e, h⟩ else 0) * ζ ^ (e * x))]
      apply Finset.sum_congr rfl
      intro e _
      rw [dite_eq_left e.2]
    rw [← h2]
    exact hg'
  have h := full_row_rank82A2 hq b μ E hE hμ hξ horth hζ
    (fun e => if h : e ∈ E then g ⟨e, h⟩ else 0) hrel e₀.1 e₀.2
  rw [dite_eq_left e₀.2] at h
  exact h

/-- Regression example: `q = 2`, `b = 1`, `μ ≡ 1`, `E = {0, 1}`, `ξ = ζ = -1`,
truly calling both main theorems. -/
theorem regression82A2 :
    (∀ c : ℕ → ℂ, (∀ x, x < 2 ^ 1 → (fun _ => 1) x ≠ 0 →
        ∑ e ∈ ({0, 1} : Finset ℕ), c e * (-1 : ℂ) ^ (e * x) = 0) →
      c 0 = 0 ∧ c 1 = 0)
    ∧ (∀ c : ℕ → ℂ, (∀ x, x < 2 ^ 1 → (fun _ => 1) x ≠ 0 →
        ∑ e ∈ ({0, 1} : Finset ℕ), c e * (-1 : ℂ) ^ (e * x) = 0) →
      ∀ κ : ℕ, ∀ x, x < 2 ^ 1 → (fun _ => 1) x ≠ 0 →
        ∑ e ∈ ({0, 1} : Finset ℕ).filter (fun e => e = κ),
          c e * (-1 : ℂ) ^ (e * x) = 0) := by
  have hξ : IsPrimitiveRoot (-1 : ℂ) (2 ^ 1) := by
    rw [pow_one]
    exact IsPrimitiveRoot.neg_one 0 (by norm_num)
  have horth : ∀ e ∈ ({0, 1} : Finset ℕ), ∀ e' ∈ ({0, 1} : Finset ℕ),
      e ≠ e' → Paqbr82A1.momentZ 2 1 (fun _ => 1) (-1) ((e : ℤ) - e') = 0 := by
    intro e he e' he' hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at he he'
    unfold Paqbr82A1.momentZ
    rcases he with rfl | rfl <;> rcases he' with rfl | rfl
    · exact absurd rfl hne
    · norm_num [Finset.sum_range_succ]
    · norm_num [Finset.sum_range_succ]
    · exact absurd rfl hne
  have hE : ∀ e ∈ ({0, 1} : Finset ℕ), e < 2 ^ 1 := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> norm_num
  constructor
  · intro c hc
    have h := full_row_rank82A2 Nat.prime_two 1 (fun _ => 1) {0, 1} hE
      ⟨0, by norm_num, by norm_num⟩ hξ horth hξ c hc
    exact ⟨h 0 (by simp), h 1 (by simp)⟩
  · intro c hc κ x hx hμx
    have h := category_separation82A2 Nat.prime_two 1 (fun _ => 1) {0, 1} hE
      ⟨0, by norm_num, by norm_num⟩ (fun e => e) hξ
      (fun e he e' he' hne => horth e he e' he' hne) hξ c hc κ x hx hμx
    -- h is the category component; the goal filter carries the Nat
    -- decidability instance, so convert via filter_congr_decidable
    have hfeq := @Finset.filter_congr_decidable ℕ ({0, 1} : Finset ℕ)
      (fun e => e = κ) (fun a => Classical.propDecidable (a = κ)) _
    rw [hfeq] at h
    exact h


#print axioms category_separation82A2
#print axioms full_row_rank82A2
#print axioms linearIndependent_rows82A2
#print axioms regression82A2

end Paqbr82A2
