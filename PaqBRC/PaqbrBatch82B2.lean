module
public import Mathlib
public import PaqBRC.PaqbrBatch82A1
public import PaqBRC.PaqbrBatch82A2
public import PaqBRC.PaqbrBatch82B1
@[expose] public section

/-!
Batch82 B2: P2 simultaneous induction on `b + c` for the two-primary
weighted full rank theorem `F(b,c)` and the LOW tag separations
`P_r(b,c)` / `P_q(b,c)` (paper §2). Consumes A1/A2 (one-primary) and
B1 (FULL comparison line decomposition + fixed LOW compression).

`moment2diff` is the literal cross moment at frequency difference
`(e-e', f-f')`. Orthogonality is over `ℂ` at primitive roots; the
relation lives over an arbitrary field `K` with primitive roots, so
the characteristic is external automatically. No arbitrary-category
or mod-only generalization is claimed: only the literal LOW tags.
-/

namespace Paqbr82B2

open Finset

attribute [local instance] Classical.propDecidable

/-- Two-primary weighted moment at frequency difference `(e-e', f-f')`. -/
noncomputable def moment2diff (q r b c : ℕ) (μ : ℕ → ℕ → ℕ) (ξq ξr : ℂ)
    (e e' f f' : ℕ) : ℂ :=
  ∑ x ∈ range (q ^ b), ∑ y ∈ range (r ^ c),
    (μ x y : ℂ) * ξq ^ (((e : ℤ) - e') * x) * ξr ^ (((f : ℤ) - f') * y)

/-- `P_r(b,c)`: rLOW tag separation. Cross-rLOW orthogonality over `ℂ`
implies each rLOW component of any `K`-relation vanishes on the support. -/
def PrStmt.{u} (q r b c : ℕ) : Prop :=
  ∀ (μ : ℕ → ℕ → ℕ), (∀ x y, q ^ b ≤ x ∨ r ^ c ≤ y → μ x y = 0) →
    (∃ x y, x < q ^ b ∧ y < r ^ c ∧ μ x y ≠ 0) →
    ∀ (E : Finset (ℕ × ℕ)), (∀ p ∈ E, p.1 < q ^ b ∧ p.2 < r ^ c) →
      ∀ {ξq ξr : ℂ}, IsPrimitiveRoot ξq (q ^ b) → IsPrimitiveRoot ξr (r ^ c) →
        (∀ p ∈ E, ∀ p' ∈ E, p.2 % r ≠ p'.2 % r →
          moment2diff q r b c μ ξq ξr p.1 p'.1 p.2 p'.2 = 0) →
        ∀ {K : Type u} [Field K] {ζq ζr : K},
          IsPrimitiveRoot ζq (q ^ b) → IsPrimitiveRoot ζr (r ^ c) →
          ∀ (coef : ℕ × ℕ → K),
            (∀ x y, x < q ^ b → y < r ^ c → μ x y ≠ 0 →
              ∑ p ∈ E, coef p * ζq ^ (p.1 * x) * ζr ^ (p.2 * y) = 0) →
            ∀ (j x y : ℕ), x < q ^ b → y < r ^ c → μ x y ≠ 0 →
              ∑ p ∈ E.filter (fun p => p.2 % r = j),
                coef p * ζq ^ (p.1 * x) * ζr ^ (p.2 * y) = 0

/-- `P_q(b,c)`: qLOW tag separation (dual). -/
def PqStmt.{u} (q r b c : ℕ) : Prop :=
  ∀ (μ : ℕ → ℕ → ℕ), (∀ x y, q ^ b ≤ x ∨ r ^ c ≤ y → μ x y = 0) →
    (∃ x y, x < q ^ b ∧ y < r ^ c ∧ μ x y ≠ 0) →
    ∀ (E : Finset (ℕ × ℕ)), (∀ p ∈ E, p.1 < q ^ b ∧ p.2 < r ^ c) →
      ∀ {ξq ξr : ℂ}, IsPrimitiveRoot ξq (q ^ b) → IsPrimitiveRoot ξr (r ^ c) →
        (∀ p ∈ E, ∀ p' ∈ E, p.1 % q ≠ p'.1 % q →
          moment2diff q r b c μ ξq ξr p.1 p'.1 p.2 p'.2 = 0) →
        ∀ {K : Type u} [Field K] {ζq ζr : K},
          IsPrimitiveRoot ζq (q ^ b) → IsPrimitiveRoot ζr (r ^ c) →
          ∀ (coef : ℕ × ℕ → K),
            (∀ x y, x < q ^ b → y < r ^ c → μ x y ≠ 0 →
              ∑ p ∈ E, coef p * ζq ^ (p.1 * x) * ζr ^ (p.2 * y) = 0) →
            ∀ (i x y : ℕ), x < q ^ b → y < r ^ c → μ x y ≠ 0 →
              ∑ p ∈ E.filter (fun p => p.1 % q = i),
                coef p * ζq ^ (p.1 * x) * ζr ^ (p.2 * y) = 0

/-- `F(b,c)`: pairwise orthogonal frequencies have full row rank over `K`. -/
def FStmt.{u} (q r b c : ℕ) : Prop :=
  ∀ (μ : ℕ → ℕ → ℕ), (∀ x y, q ^ b ≤ x ∨ r ^ c ≤ y → μ x y = 0) →
    (∃ x y, x < q ^ b ∧ y < r ^ c ∧ μ x y ≠ 0) →
    ∀ (E : Finset (ℕ × ℕ)), (∀ p ∈ E, p.1 < q ^ b ∧ p.2 < r ^ c) →
      ∀ {ξq ξr : ℂ}, IsPrimitiveRoot ξq (q ^ b) → IsPrimitiveRoot ξr (r ^ c) →
        (∀ p ∈ E, ∀ p' ∈ E, p ≠ p' →
          moment2diff q r b c μ ξq ξr p.1 p'.1 p.2 p'.2 = 0) →
        ∀ {K : Type u} [Field K] {ζq ζr : K},
          IsPrimitiveRoot ζq (q ^ b) → IsPrimitiveRoot ζr (r ^ c) →
          ∀ (coef : ℕ × ℕ → K),
            (∀ x y, x < q ^ b → y < r ^ c → μ x y ≠ 0 →
              ∑ p ∈ E, coef p * ζq ^ (p.1 * x) * ζr ^ (p.2 * y) = 0) →
            ∀ p ∈ E, coef p = 0

/-- Fixed-qLOW target compression: project `x` modulo `q^b'`, summing
weights over the `q` lifts (guarded to vanish outside the smaller box). -/
def compQ (q b' : ℕ) (μ : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ :=
  fun u y => if u < q ^ b' then ∑ t ∈ range q, μ (u + t * q ^ b') y else 0

/-- Fixed-rLOW target compression (dual). -/
def compR (r c' : ℕ) (μ : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ :=
  fun x v => if v < r ^ c' then ∑ s ∈ range r, μ x (v + s * r ^ c') else 0

/-- Fixed-qLOW source compression of a frequency set: keep frequencies
with `e % q = i`, divide the q-coordinate by `q`. -/
def compEq (q i : ℕ) (E : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  (E.filter (fun p => p.1 % q = i)).image (fun p => (p.1 / q, p.2))

/-- Fixed-rLOW source compression (dual). -/
def compEr (r j : ℕ) (E : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  (E.filter (fun p => p.2 % r = j)).image (fun p => (p.1, p.2 / r))

/-- Coefficient map for q-compression at fixed qLOW `i`. -/
def compCq {K : Type*} (i q : ℕ) (coef : ℕ × ℕ → K) : ℕ × ℕ → K :=
  fun p' => coef (i + q * p'.1, p'.2)

/-- Coefficient map for r-compression at fixed rLOW `j`. -/
def compCr {K : Type*} (j r : ℕ) (coef : ℕ × ℕ → K) : ℕ × ℕ → K :=
  fun p' => coef (p'.1, j + r * p'.2)

/-! ### Small helpers -/

theorem prim_pow_prime {M : Type*} [CommMonoid M] {q b' : ℕ} (hq : 0 < q)
    {ζ : M} (hζ : IsPrimitiveRoot ζ (q ^ (b' + 1))) :
    IsPrimitiveRoot (ζ ^ q) (q ^ b') := by
  have h := hζ.pow_of_dvd (p := q) hq.ne' ⟨q ^ b', by rw [pow_succ']⟩
  rwa [pow_succ', Nat.mul_div_cancel_left _ hq] at h

theorem prim_top {M : Type*} [CommMonoid M] {q b' : ℕ} (hq : 0 < q)
    {ζ : M} (hζ : IsPrimitiveRoot ζ (q ^ (b' + 1))) :
    IsPrimitiveRoot (ζ ^ (q ^ b')) q := by
  have h := hζ.pow_of_dvd (pow_pos hq _).ne' (p := q ^ b') ⟨q, pow_succ q b'⟩
  rwa [pow_succ, Nat.mul_div_cancel_left _ (pow_pos hq b')] at h

theorem not_dvd_sub_of_mod_ne {q e e' : ℕ} (h : e % q ≠ e' % q) :
    ¬ (q : ℤ) ∣ (e : ℤ) - e' := by
  intro hdvd
  apply h
  have hmod : (e : ℤ) ≡ (e' : ℤ) [ZMOD (q : ℤ)] := by
    rw [Int.modEq_iff_dvd, ← neg_sub]
    exact dvd_neg.mpr hdvd
  exact Int.natCast_modEq_iff.mp hmod

/-- A frequency difference prime to `q` gives FULL order `q^(b'+1)`. -/
theorem orderOf_zpow_full {q b' : ℕ} (hq : q.Prime) {ξ : ℂ}
    (hξ : IsPrimitiveRoot ξ (q ^ (b' + 1))) {δ : ℤ} (hδ : ¬ (q : ℤ) ∣ δ) :
    orderOf (ξ ^ δ) = q ^ (b' + 1) := by
  obtain ⟨e, he, hord⟩ := Paqbr82A2.exists_orderOf_zpow82A2 hq hξ δ
  by_cases hee : e = b' + 1
  · rw [hee] at hord
    exact hord
  · exfalso
    have hele : e ≤ b' := by omega
    have hω : IsPrimitiveRoot (ξ ^ (q ^ b')) q := prim_top hq.pos hξ
    have h1 : (ξ ^ δ) ^ (q ^ b') = 1 := by
      rw [← orderOf_dvd_iff_pow_eq_one, hord]
      exact pow_dvd_pow q hele
    have h2 : (ξ ^ (q ^ b')) ^ δ = (ξ ^ δ) ^ (q ^ b') := by
      rw [← zpow_natCast (ξ ^ δ) (q ^ b'), ← zpow_mul,
        ← zpow_natCast ξ (q ^ b'), ← zpow_mul]
      congr 1
      push_cast
      ring
    exact hδ ((hω.zpow_eq_one_iff_dvd δ).mp (h2.trans h1))

theorem div_lt_pow_succ {q b' e : ℕ} (hq : 0 < q) (he : e < q ^ (b' + 1)) :
    e / q < q ^ b' := by
  rw [Nat.div_lt_iff_lt_mul hq, ← pow_succ]
  exact he

theorem div_penult_lt {q b' x : ℕ} (hq : 0 < q) (hx : x < q ^ (b' + 1)) :
    x / q ^ b' < q := by
  rw [Nat.div_lt_iff_lt_mul (pow_pos hq b'), ← pow_succ']
  exact hx

theorem decomp_penult (q b' x : ℕ) : x = x % q ^ b' + (x / q ^ b') * q ^ b' := by
  have h := Nat.mod_add_div x (q ^ b')
  rw [mul_comm (q ^ b') (x / q ^ b')] at h
  exact h.symm

/-! ### Compression weight lemmas -/

theorem compQ_apply_of_lt {q b' : ℕ} {μ : ℕ → ℕ → ℕ} {u : ℕ}
    (hu : u < q ^ b') (y : ℕ) :
    compQ q b' μ u y = ∑ t ∈ range q, μ (u + t * q ^ b') y :=
  ite_eq_left hu

theorem compR_apply_of_lt {r c' : ℕ} {μ : ℕ → ℕ → ℕ} {v : ℕ}
    (hv : v < r ^ c') (x : ℕ) :
    compR r c' μ x v = ∑ s ∈ range r, μ x (v + s * r ^ c') :=
  ite_eq_left hv

theorem compQ_hsupp {q r b' cexp : ℕ} {μ : ℕ → ℕ → ℕ}
    (hsupp : ∀ x y, q ^ (b' + 1) ≤ x ∨ r ^ cexp ≤ y → μ x y = 0) :
    ∀ u y, q ^ b' ≤ u ∨ r ^ cexp ≤ y → compQ q b' μ u y = 0 := by
  intro u y h
  by_cases hu : u < q ^ b'
  · rw [compQ_apply_of_lt hu]
    apply Finset.sum_eq_zero
    intro t _
    apply hsupp
    rcases h with h | h
    · omega
    · exact Or.inr h
  · show (if u < q ^ b' then _ else 0) = 0
    rw [ite_eq_right hu]

theorem compR_hsupp {q r bexp c' : ℕ} {μ : ℕ → ℕ → ℕ}
    (hsupp : ∀ x y, q ^ bexp ≤ x ∨ r ^ (c' + 1) ≤ y → μ x y = 0) :
    ∀ x v, q ^ bexp ≤ x ∨ r ^ c' ≤ v → compR r c' μ x v = 0 := by
  intro x v h
  by_cases hv : v < r ^ c'
  · rw [compR_apply_of_lt hv]
    apply Finset.sum_eq_zero
    intro s _
    apply hsupp
    rcases h with h | h
    · exact Or.inl h
    · omega
  · show (if v < r ^ c' then _ else 0) = 0
    rw [ite_eq_right hv]

theorem compQ_ne_zero {q b' : ℕ} {μ : ℕ → ℕ → ℕ} {u y : ℕ}
    (h : compQ q b' μ u y ≠ 0) :
    u < q ^ b' ∧ ∃ t < q, μ (u + t * q ^ b') y ≠ 0 := by
  by_cases hu : u < q ^ b'
  · refine ⟨hu, ?_⟩
    rw [compQ_apply_of_lt hu] at h
    by_contra hc
    push Not at hc
    exact h (Finset.sum_eq_zero fun t ht => hc t (mem_range.mp ht))
  · exfalso
    apply h
    show (if u < q ^ b' then _ else 0) = 0
    rw [ite_eq_right hu]

theorem compR_ne_zero {r c' : ℕ} {μ : ℕ → ℕ → ℕ} {x v : ℕ}
    (h : compR r c' μ x v ≠ 0) :
    v < r ^ c' ∧ ∃ s < r, μ x (v + s * r ^ c') ≠ 0 := by
  by_cases hv : v < r ^ c'
  · refine ⟨hv, ?_⟩
    rw [compR_apply_of_lt hv] at h
    by_contra hc
    push Not at hc
    exact h (Finset.sum_eq_zero fun s hs => hc s (mem_range.mp hs))
  · exfalso
    apply h
    show (if v < r ^ c' then _ else 0) = 0
    rw [ite_eq_right hv]

theorem compQ_pos_of {q b' : ℕ} (hq : 0 < q) {μ : ℕ → ℕ → ℕ} {x y : ℕ}
    (hx : x < q ^ (b' + 1)) (hμ : μ x y ≠ 0) :
    compQ q b' μ (x % q ^ b') y ≠ 0 := by
  rw [compQ_apply_of_lt (Nat.mod_lt _ (pow_pos hq b'))]
  intro hsum
  have hle : μ x y ≤ ∑ t ∈ range q, μ (x % q ^ b' + t * q ^ b') y := by
    have hterm : μ x y = μ (x % q ^ b' + (x / q ^ b') * q ^ b') y := by
      conv_lhs => rw [decomp_penult q b' x]
    rw [hterm]
    exact Finset.single_le_sum (f := fun t => μ (x % q ^ b' + t * q ^ b') y) (fun t _ => Nat.zero_le _)
      (mem_range.mpr (div_penult_lt hq hx))
  omega

theorem compR_pos_of {r c' : ℕ} (hr : 0 < r) {μ : ℕ → ℕ → ℕ} {x y : ℕ}
    (hy : y < r ^ (c' + 1)) (hμ : μ x y ≠ 0) :
    compR r c' μ x (y % r ^ c') ≠ 0 := by
  rw [compR_apply_of_lt (Nat.mod_lt _ (pow_pos hr c'))]
  intro hsum
  have hle : μ x y ≤ ∑ s ∈ range r, μ x (y % r ^ c' + s * r ^ c') := by
    have hterm : μ x y = μ x (y % r ^ c' + (y / r ^ c') * r ^ c') := by
      conv_lhs => rw [decomp_penult r c' y]
    rw [hterm]
    exact Finset.single_le_sum (f := fun s => μ x (y % r ^ c' + s * r ^ c')) (fun s _ => Nat.zero_le _)
      (mem_range.mpr (div_penult_lt hr hy))
  omega

/-! ### Compressed frequency set lemmas -/

theorem mem_compEq {q i : ℕ} {E : Finset (ℕ × ℕ)} {p' : ℕ × ℕ} :
    p' ∈ compEq q i E ↔ ∃ p ∈ E, p.1 % q = i ∧ (p.1 / q, p.2) = p' := by
  simp only [compEq, mem_image, mem_filter]
  exact ⟨fun ⟨p, ⟨hp, h1⟩, h2⟩ => ⟨p, hp, h1, h2⟩,
    fun ⟨p, hp, h1, h2⟩ => ⟨p, ⟨hp, h1⟩, h2⟩⟩

theorem mem_compEr {r j : ℕ} {E : Finset (ℕ × ℕ)} {p' : ℕ × ℕ} :
    p' ∈ compEr r j E ↔ ∃ p ∈ E, p.2 % r = j ∧ (p.1, p.2 / r) = p' := by
  simp only [compEr, mem_image, mem_filter]
  exact ⟨fun ⟨p, ⟨hp, h1⟩, h2⟩ => ⟨p, hp, h1, h2⟩,
    fun ⟨p, hp, h1, h2⟩ => ⟨p, ⟨hp, h1⟩, h2⟩⟩

theorem mem_compEq_of_mem {q i : ℕ} {E : Finset (ℕ × ℕ)} {p : ℕ × ℕ}
    (hp : p ∈ E) (hi : p.1 % q = i) : (p.1 / q, p.2) ∈ compEq q i E :=
  mem_compEq.mpr ⟨p, hp, hi, rfl⟩

theorem mem_compEr_of_mem {r j : ℕ} {E : Finset (ℕ × ℕ)} {p : ℕ × ℕ}
    (hp : p ∈ E) (hj : p.2 % r = j) : (p.1, p.2 / r) ∈ compEr r j E :=
  mem_compEr.mpr ⟨p, hp, hj, rfl⟩

theorem compEq_bounds {q r b' cexp i : ℕ} (hq : 0 < q)
    {E : Finset (ℕ × ℕ)}
    (hE : ∀ p ∈ E, p.1 < q ^ (b' + 1) ∧ p.2 < r ^ cexp) :
    ∀ p' ∈ compEq q i E, p'.1 < q ^ b' ∧ p'.2 < r ^ cexp := by
  intro p' hp'
  obtain ⟨p, hp, -, rfl⟩ := mem_compEq.mp hp'
  exact ⟨div_lt_pow_succ hq (hE p hp).1, (hE p hp).2⟩

theorem compEr_bounds {q r bexp c' j : ℕ} (hr : 0 < r)
    {E : Finset (ℕ × ℕ)}
    (hE : ∀ p ∈ E, p.1 < q ^ bexp ∧ p.2 < r ^ (c' + 1)) :
    ∀ p' ∈ compEr r j E, p'.1 < q ^ bexp ∧ p'.2 < r ^ c' := by
  intro p' hp'
  obtain ⟨p, hp, -, rfl⟩ := mem_compEr.mp hp'
  exact ⟨(hE p hp).1, div_lt_pow_succ hr (hE p hp).2⟩

/-- Reconstruction: a compressed frequency at fixed qLOW `i < q` comes
from the literal frequency `(i + q * p'.1, p'.2) ∈ E`. -/
theorem compEq_reconstruct {q i : ℕ} (hi : i < q) {E : Finset (ℕ × ℕ)}
    {p' : ℕ × ℕ} (hp' : p' ∈ compEq q i E) :
    (i + q * p'.1, p'.2) ∈ E ∧ (i + q * p'.1) % q = i
      ∧ ((i + q * p'.1) / q, p'.2) = p' := by
  obtain ⟨p, hp, hpi, hpp'⟩ := mem_compEq.mp hp'
  have hp1 : p.1 = i + q * p'.1 := by
    have h1 := Nat.mod_add_div p.1 q
    rw [hpi] at h1
    have h2 : p.1 / q = p'.1 := congrArg (Prod.fst : ℕ × ℕ → ℕ) hpp'
    rw [h2] at h1
    omega
  have hp2 : (p.1 / q, p.2).2 = p'.2 := congrArg (Prod.snd : ℕ × ℕ → ℕ) hpp'
  have hpeq : p = (i + q * p'.1, p'.2) := Prod.ext hp1 hp2
  refine ⟨hpeq ▸ hp, ?_, ?_⟩
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  · have hdiv : (i + q * p'.1) / q = p'.1 := by
      rw [Nat.add_mul_div_left i p'.1 (by omega : 0 < q), Nat.div_eq_of_lt hi,
        zero_add]
    rw [hdiv]

theorem compEr_reconstruct {r j : ℕ} (hj : j < r) {E : Finset (ℕ × ℕ)}
    {p' : ℕ × ℕ} (hp' : p' ∈ compEr r j E) :
    (p'.1, j + r * p'.2) ∈ E ∧ (j + r * p'.2) % r = j
      ∧ (p'.1, (j + r * p'.2) / r) = p' := by
  obtain ⟨p, hp, hpj, hpp'⟩ := mem_compEr.mp hp'
  have hp2 : p.2 = j + r * p'.2 := by
    have h1 := Nat.mod_add_div p.2 r
    rw [hpj] at h1
    have h2 : p.2 / r = p'.2 := congrArg (Prod.snd : ℕ × ℕ → ℕ) hpp'
    rw [h2] at h1
    omega
  have hp1 : (p.1, p.2 / r).1 = p'.1 := congrArg (Prod.fst : ℕ × ℕ → ℕ) hpp'
  have hpeq : p = (p'.1, j + r * p'.2) := Prod.ext hp1 hp2
  refine ⟨hpeq ▸ hp, ?_, ?_⟩
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  · have hdiv : (j + r * p'.2) / r = p'.2 := by
      rw [Nat.add_mul_div_left j p'.2 (by omega : 0 < r), Nat.div_eq_of_lt hj,
        zero_add]
    rw [hdiv]

/-! ### Moment compression identities -/

theorem moment2diff_add {q r b c : ℕ} {μ1 μ2 : ℕ → ℕ → ℕ} {ξq ξr : ℂ}
    {e e' f f' : ℕ} :
    moment2diff q r b c (fun x y => μ1 x y + μ2 x y) ξq ξr e e' f f'
      = moment2diff q r b c μ1 ξq ξr e e' f f'
        + moment2diff q r b c μ2 ξq ξr e e' f f' := by
  unfold moment2diff
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  push_cast
  ring

/-- Compressing the q-target at fixed qLOW `i` preserves the moment:
the compressed moment at `(e1,e2)` equals the original at
`(i + q*e1, i + q*e2)`. -/
theorem moment2diff_compQ {q r b' cexp i e1 e2 f1 f2 : ℕ} (hq : 0 < q)
    {μ : ℕ → ℕ → ℕ} {ξq ξr : ℂ} (hξq : IsPrimitiveRoot ξq (q ^ (b' + 1))) :
    moment2diff q r b' cexp (compQ q b' μ) (ξq ^ q) ξr e1 e2 f1 f2
      = moment2diff q r (b' + 1) cexp μ ξq ξr (i + q * e1) (i + q * e2) f1 f2 := by
  have hξ0 : ξq ≠ 0 := hξq.ne_zero (pow_pos hq _).ne'
  have hexp : ∀ u t : ℕ, (ξq ^ q) ^ (((e1 : ℤ) - e2) * (u : ℤ))
      = ξq ^ ((((i + q * e1 : ℕ) : ℤ) - (i + q * e2)) * ((u + t * q ^ b' : ℕ) : ℤ)) := by
    intro u t
    have hδ : (((i + q * e1 : ℕ) : ℤ) - (i + q * e2))
        = (q : ℤ) * ((e1 : ℤ) - e2) := by
      push_cast
      ring
    have hexp2 : (((i + q * e1 : ℕ) : ℤ) - (i + q * e2))
          * ((u + t * q ^ b' : ℕ) : ℤ)
        = (q : ℤ) * (((e1 : ℤ) - e2) * (u : ℤ))
          + ((q ^ (b' + 1) : ℕ) : ℤ) * (((e1 : ℤ) - e2) * (t : ℤ)) := by
      have hpow : ((q ^ (b' + 1) : ℕ) : ℤ) = (q : ℤ) * ((q ^ b' : ℕ) : ℤ) := by
        rw [pow_succ']
        push_cast
        ring
      rw [hδ, hpow]
      push_cast
      ring
    rw [hexp2, zpow_add₀ hξ0,
      zpow_mul ξq ((q ^ (b' + 1) : ℕ) : ℤ) (((e1 : ℤ) - e2) * (t : ℤ)),
      zpow_natCast, hξq.pow_eq_one, one_zpow, mul_one,
      ← zpow_natCast ξq q, ← zpow_mul]
  unfold moment2diff
  rw [pow_succ q b', Paqbr82B1.sum_range_mul_top]
  apply Finset.sum_congr rfl
  intro u hu
  have hu' : u < q ^ b' := mem_range.mp hu
  calc (∑ y ∈ range (r ^ cexp), (compQ q b' μ u y : ℂ)
        * (ξq ^ q) ^ (((e1 : ℤ) - e2) * (u : ℤ))
        * ξr ^ (((f1 : ℤ) - f2) * (y : ℤ)))
      = ∑ y ∈ range (r ^ cexp), ∑ t ∈ range q, (μ (u + t * q ^ b') y : ℂ)
          * (ξq ^ q) ^ (((e1 : ℤ) - e2) * (u : ℤ))
          * ξr ^ (((f1 : ℤ) - f2) * (y : ℤ)) := by
        apply Finset.sum_congr rfl
        intro y _
        rw [compQ_apply_of_lt hu']
        simp only [Nat.cast_sum, Finset.sum_mul]
    _ = ∑ t ∈ range q, ∑ y ∈ range (r ^ cexp), (μ (u + t * q ^ b') y : ℂ)
          * ξq ^ ((((i + q * e1 : ℕ) : ℤ) - (i + q * e2))
              * ((u + t * q ^ b' : ℕ) : ℤ))
          * ξr ^ (((f1 : ℤ) - f2) * (y : ℤ)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        apply Finset.sum_congr rfl
        intro y _
        rw [hexp u t]

theorem moment2diff_compR {q r bexp c' j e1 e2 f1 f2 : ℕ} (hr : 0 < r)
    {μ : ℕ → ℕ → ℕ} {ξq ξr : ℂ} (hξr : IsPrimitiveRoot ξr (r ^ (c' + 1))) :
    moment2diff q r bexp c' (compR r c' μ) ξq (ξr ^ r) e1 e2 f1 f2
      = moment2diff q r bexp (c' + 1) μ ξq ξr e1 e2 (j + r * f1) (j + r * f2) := by
  have hξ0 : ξr ≠ 0 := hξr.ne_zero (pow_pos hr _).ne'
  have hexp : ∀ v s : ℕ, (ξr ^ r) ^ (((f1 : ℤ) - f2) * (v : ℤ))
      = ξr ^ ((((j + r * f1 : ℕ) : ℤ) - (j + r * f2)) * ((v + s * r ^ c' : ℕ) : ℤ)) := by
    intro v s
    have hδ : (((j + r * f1 : ℕ) : ℤ) - (j + r * f2))
        = (r : ℤ) * ((f1 : ℤ) - f2) := by
      push_cast
      ring
    have hexp2 : (((j + r * f1 : ℕ) : ℤ) - (j + r * f2))
          * ((v + s * r ^ c' : ℕ) : ℤ)
        = (r : ℤ) * (((f1 : ℤ) - f2) * (v : ℤ))
          + ((r ^ (c' + 1) : ℕ) : ℤ) * (((f1 : ℤ) - f2) * (s : ℤ)) := by
      have hpow : ((r ^ (c' + 1) : ℕ) : ℤ) = (r : ℤ) * ((r ^ c' : ℕ) : ℤ) := by
        rw [pow_succ']
        push_cast
        ring
      rw [hδ, hpow]
      push_cast
      ring
    rw [hexp2, zpow_add₀ hξ0,
      zpow_mul ξr ((r ^ (c' + 1) : ℕ) : ℤ) (((f1 : ℤ) - f2) * (s : ℤ)),
      zpow_natCast, hξr.pow_eq_one, one_zpow, mul_one,
      ← zpow_natCast ξr r, ← zpow_mul]
  unfold moment2diff
  apply Finset.sum_congr rfl
  intro x _
  rw [pow_succ r c', Paqbr82B1.sum_range_mul_top]
  apply Finset.sum_congr rfl
  intro v hv
  have hv' : v < r ^ c' := mem_range.mp hv
  calc (compR r c' μ x v : ℂ) * ξq ^ (((e1 : ℤ) - e2) * (x : ℤ))
        * (ξr ^ r) ^ (((f1 : ℤ) - f2) * (v : ℤ))
      = ∑ s ∈ range r, (μ x (v + s * r ^ c') : ℂ)
          * ξq ^ (((e1 : ℤ) - e2) * (x : ℤ))
          * (ξr ^ r) ^ (((f1 : ℤ) - f2) * (v : ℤ)) := by
        rw [compR_apply_of_lt hv']
        simp only [Nat.cast_sum, Finset.sum_mul]
    _ = ∑ s ∈ range r, (μ x (v + s * r ^ c') : ℂ)
          * ξq ^ (((e1 : ℤ) - e2) * (x : ℤ))
          * ξr ^ ((((j + r * f1 : ℕ) : ℤ) - (j + r * f2))
              * ((v + s * r ^ c' : ℕ) : ℤ)) := by
        apply Finset.sum_congr rfl
        intro s _
        rw [hexp v s]

/-! ### B1 fixed-LOW compression in `moment2diff` form -/

theorem moment2diff_muQ_compress {q r b' c' i e1 e2 f1 f2 : ℕ}
    (hq : q.Prime) (hr : r.Prime)
    {ξq ξr : ℂ} (hξq : IsPrimitiveRoot ξq (q ^ (b' + 1)))
    (hξr : IsPrimitiveRoot ξr (r ^ (c' + 1)))
    {μQ μR νQ νR : ℕ → ℕ → ℕ}
    (hQline : ∀ u < q ^ b', ∀ t < q, ∀ y < r ^ (c' + 1),
      μQ (u + t * q ^ b') y = νQ u y)
    (hRline : ∀ v < r ^ c', ∀ s < r, ∀ x < q ^ (b' + 1),
      μR x (v + s * r ^ c') = νR x v) :
    moment2diff q r (b' + 1) (c' + 1) μQ ξq ξr (i + q * e1) (i + q * e2) f1 f2
      = q * moment2diff q r b' (c' + 1) νQ (ξq ^ q) ξr e1 e2 f1 f2 := by
  obtain ⟨h1, -, -, -⟩ := Paqbr82B1.fixed_low_compression82B1 hq hr
    (by omega : 1 ≤ b' + 1) (by omega : 1 ≤ c' + 1) hξq hξr
    (μQ := μQ) (μR := μR) (νQ := νQ) (νR := νR)
    (fun u hu t ht y hy => hQline u hu t ht y hy)
    (fun v hv s hs x hx => hRline v hv s hs x hx)
  have h := h1 ((e1 : ℤ) - e2) ((f1 : ℤ) - f2)
  unfold moment2diff
  have hδ : (((i + q * e1 : ℕ) : ℤ) - ((i + q * e2 : ℕ) : ℤ))
      = (q : ℤ) * ((e1 : ℤ) - e2) := by
    push_cast
    ring
  rw [hδ]
  exact h

theorem moment2diff_muR_eq_zero {q r b' c' e1 e2 f1 f2 : ℕ}
    (hq : q.Prime) (hr : r.Prime)
    {ξq ξr : ℂ} (hξq : IsPrimitiveRoot ξq (q ^ (b' + 1)))
    (hξr : IsPrimitiveRoot ξr (r ^ (c' + 1)))
    {μQ μR νQ νR : ℕ → ℕ → ℕ}
    (hQline : ∀ u < q ^ b', ∀ t < q, ∀ y < r ^ (c' + 1),
      μQ (u + t * q ^ b') y = νQ u y)
    (hRline : ∀ v < r ^ c', ∀ s < r, ∀ x < q ^ (b' + 1),
      μR x (v + s * r ^ c') = νR x v)
    (hf : f1 % r ≠ f2 % r) :
    moment2diff q r (b' + 1) (c' + 1) μR ξq ξr e1 e2 f1 f2 = 0 := by
  obtain ⟨-, h2, -, -⟩ := Paqbr82B1.fixed_low_compression82B1 hq hr
    (by omega : 1 ≤ b' + 1) (by omega : 1 ≤ c' + 1) hξq hξr
    (μQ := μQ) (μR := μR) (νQ := νQ) (νR := νR)
    (fun u hu t ht y hy => hQline u hu t ht y hy)
    (fun v hv s hs x hx => hRline v hv s hs x hx)
  have h := h2 ((e1 : ℤ) - e2) ((f1 : ℤ) - f2) (not_dvd_sub_of_mod_ne hf)
  unfold moment2diff
  exact h

theorem moment2diff_muR_compress {q r b' c' j e1 e2 f1 f2 : ℕ}
    (hq : q.Prime) (hr : r.Prime)
    {ξq ξr : ℂ} (hξq : IsPrimitiveRoot ξq (q ^ (b' + 1)))
    (hξr : IsPrimitiveRoot ξr (r ^ (c' + 1)))
    {μQ μR νQ νR : ℕ → ℕ → ℕ}
    (hQline : ∀ u < q ^ b', ∀ t < q, ∀ y < r ^ (c' + 1),
      μQ (u + t * q ^ b') y = νQ u y)
    (hRline : ∀ v < r ^ c', ∀ s < r, ∀ x < q ^ (b' + 1),
      μR x (v + s * r ^ c') = νR x v) :
    moment2diff q r (b' + 1) (c' + 1) μR ξq ξr e1 e2 (j + r * f1) (j + r * f2)
      = r * moment2diff q r (b' + 1) c' νR ξq (ξr ^ r) e1 e2 f1 f2 := by
  obtain ⟨-, -, h3, -⟩ := Paqbr82B1.fixed_low_compression82B1 hq hr
    (by omega : 1 ≤ b' + 1) (by omega : 1 ≤ c' + 1) hξq hξr
    (μQ := μQ) (μR := μR) (νQ := νQ) (νR := νR)
    (fun u hu t ht y hy => hQline u hu t ht y hy)
    (fun v hv s hs x hx => hRline v hv s hs x hx)
  have h := h3 ((e1 : ℤ) - e2) ((f1 : ℤ) - f2)
  unfold moment2diff
  have hδ : (((j + r * f1 : ℕ) : ℤ) - ((j + r * f2 : ℕ) : ℤ))
      = (r : ℤ) * ((f1 : ℤ) - f2) := by
    push_cast
    ring
  rw [hδ]
  exact h

theorem moment2diff_muQ_eq_zero {q r b' c' e1 e2 f1 f2 : ℕ}
    (hq : q.Prime) (hr : r.Prime)
    {ξq ξr : ℂ} (hξq : IsPrimitiveRoot ξq (q ^ (b' + 1)))
    (hξr : IsPrimitiveRoot ξr (r ^ (c' + 1)))
    {μQ μR νQ νR : ℕ → ℕ → ℕ}
    (hQline : ∀ u < q ^ b', ∀ t < q, ∀ y < r ^ (c' + 1),
      μQ (u + t * q ^ b') y = νQ u y)
    (hRline : ∀ v < r ^ c', ∀ s < r, ∀ x < q ^ (b' + 1),
      μR x (v + s * r ^ c') = νR x v)
    (he : e1 % q ≠ e2 % q) :
    moment2diff q r (b' + 1) (c' + 1) μQ ξq ξr e1 e2 f1 f2 = 0 := by
  obtain ⟨-, -, -, h4⟩ := Paqbr82B1.fixed_low_compression82B1 hq hr
    (by omega : 1 ≤ b' + 1) (by omega : 1 ≤ c' + 1) hξq hξr
    (μQ := μQ) (μR := μR) (νQ := νQ) (νR := νR)
    (fun u hu t ht y hy => hQline u hu t ht y hy)
    (fun v hv s hs x hx => hRline v hv s hs x hx)
  have h := h4 ((e1 : ℤ) - e2) ((f1 : ℤ) - f2) (not_dvd_sub_of_mod_ne he)
  unfold moment2diff
  exact h

/-! ### Gauge identities for relation sums -/

/-- The fixed-qLOW `i` part of a relation sum at a line point
`(u + t*q^b', y)` is the common gauge `ζq^(i*(u+t*q^b'))` times the
compressed relation sum at `(u, y)`. `P` selects on the r-coordinate. -/
theorem sum_filter_q_gauge {K : Type*} [Field K] {q b' i : ℕ} (_hi : i < q)
    {ζq ζr : K} (hζq : IsPrimitiveRoot ζq (q ^ (b' + 1)))
    (E : Finset (ℕ × ℕ)) (coef : ℕ × ℕ → K) (P : ℕ → Prop)
    (u t y : ℕ) :
    ∑ p ∈ E.filter (fun p => p.1 % q = i ∧ P p.2),
        coef p * ζq ^ (p.1 * (u + t * q ^ b')) * ζr ^ (p.2 * y)
      = ζq ^ (i * (u + t * q ^ b')) *
        ∑ p' ∈ (compEq q i E).filter (fun p' => P p'.2),
          compCq i q coef p' * (ζq ^ q) ^ (p'.1 * u) * ζr ^ (p'.2 * y) := by
  have hset : (compEq q i E).filter (fun p' => P p'.2)
      = (E.filter (fun p => p.1 % q = i ∧ P p.2)).image
          (fun p => (p.1 / q, p.2)) := by
    unfold compEq
    rw [Finset.filter_image, Finset.filter_filter]
  rw [hset, Finset.sum_image, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨-, hpi, -⟩ := mem_filter.mp hp
    set e := p.1 / q with he
    have hp1 : p.1 = i + q * e := by
      have h1 := Nat.mod_add_div p.1 q
      rw [hpi, ← he] at h1
      omega
    have hcoef : coef p = compCq i q coef (e, p.2) := by
      unfold compCq
      congr 1
      exact Prod.ext hp1 rfl
    have hpow : ζq ^ (p.1 * (u + t * q ^ b'))
        = ζq ^ (i * (u + t * q ^ b')) * (ζq ^ q) ^ (e * u) := by
      have hexp : p.1 * (u + t * q ^ b')
          = i * (u + t * q ^ b') + q * (e * u)
            + q ^ (b' + 1) * (e * t) := by
        rw [hp1, pow_succ']
        ring
      rw [hexp, pow_add, pow_add, pow_mul ζq q (e * u),
        pow_mul ζq (q ^ (b' + 1)) (e * t), hζq.pow_eq_one,
        one_pow, mul_one]
    rw [hcoef, hpow]
    ring
  · intro p hp p' hp' h
    obtain ⟨-, hpi, -⟩ := mem_filter.mp hp
    obtain ⟨-, hp'i, -⟩ := mem_filter.mp hp'
    have h' : (p.1 / q, p.2) = (p'.1 / q, p'.2) := h
    have h1 : p.1 / q = p'.1 / q := congrArg (Prod.fst : ℕ × ℕ → ℕ) h'
    have h2 : (p.1 / q, p.2).2 = (p'.1 / q, p'.2).2 :=
      congrArg (Prod.snd : ℕ × ℕ → ℕ) h'
    have h2' : p.2 = p'.2 := h2
    apply Prod.ext _ h2'
    have e1 := Nat.mod_add_div p.1 q
    rw [hpi, h1] at e1
    have e2 := Nat.mod_add_div p'.1 q
    rw [hp'i] at e2
    omega

theorem sum_filter_r_gauge {K : Type*} [Field K] {r c' j : ℕ} (_hj : j < r)
    {ζq ζr : K} (hζr : IsPrimitiveRoot ζr (r ^ (c' + 1)))
    (E : Finset (ℕ × ℕ)) (coef : ℕ × ℕ → K) (P : ℕ → Prop)
    (x v s : ℕ) :
    ∑ p ∈ E.filter (fun p => p.2 % r = j ∧ P p.1),
        coef p * ζq ^ (p.1 * x) * ζr ^ (p.2 * (v + s * r ^ c'))
      = ζr ^ (j * (v + s * r ^ c')) *
        ∑ p' ∈ (compEr r j E).filter (fun p' => P p'.1),
          compCr j r coef p' * ζq ^ (p'.1 * x) * (ζr ^ r) ^ (p'.2 * v) := by
  have hset : (compEr r j E).filter (fun p' => P p'.1)
      = (E.filter (fun p => p.2 % r = j ∧ P p.1)).image
          (fun p => (p.1, p.2 / r)) := by
    unfold compEr
    rw [Finset.filter_image, Finset.filter_filter]
  rw [hset, Finset.sum_image, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨-, hpj, -⟩ := mem_filter.mp hp
    set e := p.2 / r with he
    have hp2 : p.2 = j + r * e := by
      have h1 := Nat.mod_add_div p.2 r
      rw [hpj, ← he] at h1
      omega
    have hcoef : coef p = compCr j r coef (p.1, e) := by
      unfold compCr
      congr 1
      exact Prod.ext rfl hp2
    have hpow : ζr ^ (p.2 * (v + s * r ^ c'))
        = ζr ^ (j * (v + s * r ^ c')) * (ζr ^ r) ^ (e * v) := by
      have hexp : p.2 * (v + s * r ^ c')
          = j * (v + s * r ^ c') + r * (e * v)
            + r ^ (c' + 1) * (e * s) := by
        rw [hp2, pow_succ']
        ring
      rw [hexp, pow_add, pow_add, pow_mul ζr r (e * v),
        pow_mul ζr (r ^ (c' + 1)) (e * s), hζr.pow_eq_one,
        one_pow, mul_one]
    rw [hcoef, hpow]
    ring
  · intro p hp p' hp' h
    obtain ⟨-, hpj, -⟩ := mem_filter.mp hp
    obtain ⟨-, hp'j, -⟩ := mem_filter.mp hp'
    have h' : (p.1, p.2 / r) = (p'.1, p'.2 / r) := h
    have h1 : (p.1, p.2 / r).1 = (p'.1, p'.2 / r).1 :=
      congrArg (Prod.fst : ℕ × ℕ → ℕ) h'
    have h1' : p.1 = p'.1 := h1
    have h2 : p.2 / r = p'.2 / r := congrArg (Prod.snd : ℕ × ℕ → ℕ) h'
    apply Prod.ext h1'
    have e1 := Nat.mod_add_div p.2 r
    rw [hpj, h2] at e1
    have e2 := Nat.mod_add_div p'.2 r
    rw [hp'j] at e2
    omega


theorem sum_filter_q_gauge_true {K : Type*} [Field K] {q b' i : ℕ} (_hi : i < q)
    {ζq ζr : K} (hζq : IsPrimitiveRoot ζq (q ^ (b' + 1)))
    (E : Finset (ℕ × ℕ)) (coef : ℕ × ℕ → K) (u t y : ℕ) :
    ∑ p ∈ E.filter (fun p => p.1 % q = i),
        coef p * ζq ^ (p.1 * (u + t * q ^ b')) * ζr ^ (p.2 * y)
      = ζq ^ (i * (u + t * q ^ b')) *
        ∑ p' ∈ compEq q i E,
          compCq i q coef p' * (ζq ^ q) ^ (p'.1 * u) * ζr ^ (p'.2 * y) := by
  have hset : compEq q i E
      = (E.filter (fun p => p.1 % q = i)).image
          (fun p => (p.1 / q, p.2)) := rfl
  rw [hset, Finset.sum_image, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨-, hpi⟩ := mem_filter.mp hp
    set e := p.1 / q with he
    have hp1 : p.1 = i + q * e := by
      have h1 := Nat.mod_add_div p.1 q
      rw [hpi, ← he] at h1
      omega
    have hcoef : coef p = compCq i q coef (e, p.2) := by
      unfold compCq
      congr 1
      exact Prod.ext hp1 rfl
    have hpow : ζq ^ (p.1 * (u + t * q ^ b'))
        = ζq ^ (i * (u + t * q ^ b')) * (ζq ^ q) ^ (e * u) := by
      have hexp : p.1 * (u + t * q ^ b')
          = i * (u + t * q ^ b') + q * (e * u)
            + q ^ (b' + 1) * (e * t) := by
        rw [hp1, pow_succ']
        ring
      rw [hexp, pow_add, pow_add, pow_mul ζq q (e * u),
        pow_mul ζq (q ^ (b' + 1)) (e * t), hζq.pow_eq_one,
        one_pow, mul_one]
    rw [hcoef, hpow]
    ring
  · intro p hp p' hp' h
    obtain ⟨-, hpi⟩ := mem_filter.mp hp
    obtain ⟨-, hp'i⟩ := mem_filter.mp hp'
    have h' : (p.1 / q, p.2) = (p'.1 / q, p'.2) := h
    have h1 : p.1 / q = p'.1 / q := congrArg (Prod.fst : ℕ × ℕ → ℕ) h'
    have h2 : (p.1 / q, p.2).2 = (p'.1 / q, p'.2).2 :=
      congrArg (Prod.snd : ℕ × ℕ → ℕ) h'
    have h2' : p.2 = p'.2 := h2
    apply Prod.ext _ h2'
    have e1 := Nat.mod_add_div p.1 q
    rw [hpi, h1] at e1
    have e2 := Nat.mod_add_div p'.1 q
    rw [hp'i] at e2
    omega

theorem sum_filter_q_gauge_rLOW {K : Type*} [Field K] {q r b' i j : ℕ} (_hi : i < q)
    {ζq ζr : K} (hζq : IsPrimitiveRoot ζq (q ^ (b' + 1)))
    (E : Finset (ℕ × ℕ)) (coef : ℕ × ℕ → K) (u t y : ℕ) :
    ∑ p ∈ E.filter (fun p => p.1 % q = i ∧ p.2 % r = j),
        coef p * ζq ^ (p.1 * (u + t * q ^ b')) * ζr ^ (p.2 * y)
      = ζq ^ (i * (u + t * q ^ b')) *
        ∑ p' ∈ (compEq q i E).filter (fun p' => p'.2 % r = j),
          compCq i q coef p' * (ζq ^ q) ^ (p'.1 * u) * ζr ^ (p'.2 * y) := by
  have hset : (compEq q i E).filter (fun p' => p'.2 % r = j)
      = (E.filter (fun p => p.1 % q = i ∧ p.2 % r = j)).image
          (fun p => (p.1 / q, p.2)) := by
    unfold compEq
    rw [Finset.filter_image, Finset.filter_filter]
  rw [hset, Finset.sum_image, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨-, hpi, -⟩ := mem_filter.mp hp
    set e := p.1 / q with he
    have hp1 : p.1 = i + q * e := by
      have h1 := Nat.mod_add_div p.1 q
      rw [hpi, ← he] at h1
      omega
    have hcoef : coef p = compCq i q coef (e, p.2) := by
      unfold compCq
      congr 1
      exact Prod.ext hp1 rfl
    have hpow : ζq ^ (p.1 * (u + t * q ^ b'))
        = ζq ^ (i * (u + t * q ^ b')) * (ζq ^ q) ^ (e * u) := by
      have hexp : p.1 * (u + t * q ^ b')
          = i * (u + t * q ^ b') + q * (e * u)
            + q ^ (b' + 1) * (e * t) := by
        rw [hp1, pow_succ']
        ring
      rw [hexp, pow_add, pow_add, pow_mul ζq q (e * u),
        pow_mul ζq (q ^ (b' + 1)) (e * t), hζq.pow_eq_one,
        one_pow, mul_one]
    rw [hcoef, hpow]
    ring
  · intro p hp p' hp' h
    obtain ⟨-, hpi, -⟩ := mem_filter.mp hp
    obtain ⟨-, hp'i, -⟩ := mem_filter.mp hp'
    have h' : (p.1 / q, p.2) = (p'.1 / q, p'.2) := h
    have h1 : p.1 / q = p'.1 / q := congrArg (Prod.fst : ℕ × ℕ → ℕ) h'
    have h2 : (p.1 / q, p.2).2 = (p'.1 / q, p'.2).2 :=
      congrArg (Prod.snd : ℕ × ℕ → ℕ) h'
    have h2' : p.2 = p'.2 := h2
    apply Prod.ext _ h2'
    have e1 := Nat.mod_add_div p.1 q
    rw [hpi, h1] at e1
    have e2 := Nat.mod_add_div p'.1 q
    rw [hp'i] at e2
    omega

theorem sum_filter_r_gauge_true {K : Type*} [Field K] {r c' j : ℕ} (_hj : j < r)
    {ζq ζr : K} (hζr : IsPrimitiveRoot ζr (r ^ (c' + 1)))
    (E : Finset (ℕ × ℕ)) (coef : ℕ × ℕ → K) (x v s : ℕ) :
    ∑ p ∈ E.filter (fun p => p.2 % r = j),
        coef p * ζq ^ (p.1 * x) * ζr ^ (p.2 * (v + s * r ^ c'))
      = ζr ^ (j * (v + s * r ^ c')) *
        ∑ p' ∈ compEr r j E,
          compCr j r coef p' * ζq ^ (p'.1 * x) * (ζr ^ r) ^ (p'.2 * v) := by
  have hset : compEr r j E
      = (E.filter (fun p => p.2 % r = j)).image
          (fun p => (p.1, p.2 / r)) := rfl
  rw [hset, Finset.sum_image, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨-, hpj⟩ := mem_filter.mp hp
    set e := p.2 / r with he
    have hp2 : p.2 = j + r * e := by
      have h1 := Nat.mod_add_div p.2 r
      rw [hpj, ← he] at h1
      omega
    have hcoef : coef p = compCr j r coef (p.1, e) := by
      unfold compCr
      congr 1
      exact Prod.ext rfl hp2
    have hpow : ζr ^ (p.2 * (v + s * r ^ c'))
        = ζr ^ (j * (v + s * r ^ c')) * (ζr ^ r) ^ (e * v) := by
      have hexp : p.2 * (v + s * r ^ c')
          = j * (v + s * r ^ c') + r * (e * v)
            + r ^ (c' + 1) * (e * s) := by
        rw [hp2, pow_succ']
        ring
      rw [hexp, pow_add, pow_add, pow_mul ζr r (e * v),
        pow_mul ζr (r ^ (c' + 1)) (e * s), hζr.pow_eq_one,
        one_pow, mul_one]
    rw [hcoef, hpow]
    ring
  · intro p hp p' hp' h
    obtain ⟨-, hpj⟩ := mem_filter.mp hp
    obtain ⟨-, hp'j⟩ := mem_filter.mp hp'
    have h' : (p.1, p.2 / r) = (p'.1, p'.2 / r) := h
    have h1 : (p.1, p.2 / r).1 = (p'.1, p'.2 / r).1 :=
      congrArg (Prod.fst : ℕ × ℕ → ℕ) h'
    have h1' : p.1 = p'.1 := h1
    have h2 : p.2 / r = p'.2 / r := congrArg (Prod.snd : ℕ × ℕ → ℕ) h'
    apply Prod.ext h1'
    have e1 := Nat.mod_add_div p.2 r
    rw [hpj, h2] at e1
    have e2 := Nat.mod_add_div p'.2 r
    rw [hp'j] at e2
    omega

/-! ### Partition by LOW tag -/

theorem sum_filter_r_gauge_qLOW {K : Type*} [Field K] {q r c' i j : ℕ} (_hj : j < r)
    {ζq ζr : K} (hζr : IsPrimitiveRoot ζr (r ^ (c' + 1)))
    (E : Finset (ℕ × ℕ)) (coef : ℕ × ℕ → K) (x v s : ℕ) :
    ∑ p ∈ E.filter (fun p => p.2 % r = j ∧ p.1 % q = i),
        coef p * ζq ^ (p.1 * x) * ζr ^ (p.2 * (v + s * r ^ c'))
      = ζr ^ (j * (v + s * r ^ c')) *
        ∑ p' ∈ (compEr r j E).filter (fun p' => p'.1 % q = i),
          compCr j r coef p' * ζq ^ (p'.1 * x) * (ζr ^ r) ^ (p'.2 * v) := by
  have hset : (compEr r j E).filter (fun p' => p'.1 % q = i)
      = (E.filter (fun p => p.2 % r = j ∧ p.1 % q = i)).image
          (fun p => (p.1, p.2 / r)) := by
    unfold compEr
    rw [Finset.filter_image, Finset.filter_filter]
  rw [hset, Finset.sum_image, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨-, hpj, -⟩ := mem_filter.mp hp
    set e := p.2 / r with he
    have hp2 : p.2 = j + r * e := by
      have h1 := Nat.mod_add_div p.2 r
      rw [hpj, ← he] at h1
      omega
    have hcoef : coef p = compCr j r coef (p.1, e) := by
      unfold compCr
      congr 1
      exact Prod.ext rfl hp2
    have hpow : ζr ^ (p.2 * (v + s * r ^ c'))
        = ζr ^ (j * (v + s * r ^ c')) * (ζr ^ r) ^ (e * v) := by
      have hexp : p.2 * (v + s * r ^ c')
          = j * (v + s * r ^ c') + r * (e * v)
            + r ^ (c' + 1) * (e * s) := by
        rw [hp2, pow_succ']
        ring
      rw [hexp, pow_add, pow_add, pow_mul ζr r (e * v),
        pow_mul ζr (r ^ (c' + 1)) (e * s), hζr.pow_eq_one,
        one_pow, mul_one]
    rw [hcoef, hpow]
    ring
  · intro p hp p' hp' h
    obtain ⟨-, hpj, -⟩ := mem_filter.mp hp
    obtain ⟨-, hp'j, -⟩ := mem_filter.mp hp'
    have h' : (p.1, p.2 / r) = (p'.1, p'.2 / r) := h
    have h1 : (p.1, p.2 / r).1 = (p'.1, p'.2 / r).1 :=
      congrArg (Prod.fst : ℕ × ℕ → ℕ) h'
    have h1' : p.1 = p'.1 := h1
    have h2 : p.2 / r = p'.2 / r := congrArg (Prod.snd : ℕ × ℕ → ℕ) h'
    apply Prod.ext h1'
    have e1 := Nat.mod_add_div p.2 r
    rw [hpj, h2] at e1
    have e2 := Nat.mod_add_div p'.2 r
    rw [hp'j] at e2
    omega

/-! ### Partition by LOW tag -/


/-! ### Partition by LOW tag -/

theorem sum_partition_q {K : Type*} [AddCommMonoid K] {q : ℕ} (hq : 0 < q)
    (E : Finset (ℕ × ℕ)) (F : ℕ × ℕ → K) :
    ∑ p ∈ E, F p
      = ∑ i ∈ range q, ∑ p ∈ E.filter (fun p => p.1 % q = i), F p := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := E) (t := range q)
    (g := fun p => p.1 % q) (fun p _ => mem_range.mpr (Nat.mod_lt _ hq)) F]

theorem sum_partition_r {K : Type*} [AddCommMonoid K] {r : ℕ} (hr : 0 < r)
    (E : Finset (ℕ × ℕ)) (F : ℕ × ℕ → K) :
    ∑ p ∈ E, F p
      = ∑ j ∈ range r, ∑ p ∈ E.filter (fun p => p.2 % r = j), F p := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := E) (t := range r)
    (g := fun p => p.2 % r) (fun p _ => mem_range.mpr (Nat.mod_lt _ hr)) F]

theorem sum_filter_partition_q {K : Type*} [AddCommMonoid K] {q r j : ℕ}
    (hq : 0 < q) (E : Finset (ℕ × ℕ)) (F : ℕ × ℕ → K) :
    ∑ p ∈ E.filter (fun p => p.2 % r = j), F p
      = ∑ i ∈ range q,
        ∑ p ∈ E.filter (fun p => p.1 % q = i ∧ p.2 % r = j), F p := by
  rw [sum_partition_q hq (E.filter (fun p => p.2 % r = j)) F]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.filter_filter]
  apply Finset.sum_congr _ (fun p _ => rfl)
  ext p
  simp only [mem_filter]
  tauto

theorem sum_filter_partition_r {K : Type*} [AddCommMonoid K] {r : ℕ}
    (hr : 0 < r) (E : Finset (ℕ × ℕ)) (P : ℕ × ℕ → Prop) (F : ℕ × ℕ → K) :
    ∑ p ∈ E.filter P, F p
      = ∑ j ∈ range r, ∑ p ∈ E.filter (fun p => p.2 % r = j ∧ P p), F p := by
  rw [sum_partition_r hr (E.filter P) F]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.filter_filter]
  apply Finset.sum_congr _ (fun p _ => rfl)
  ext p
  simp only [mem_filter]
  tauto

/-! ### DFT separation along a full TOP line -/

/-- On a full qTOP line where the relation holds at every point, DFT
separates qLOW tags: each fixed-qLOW component vanishes on the line. -/
theorem qline_filter_eq_zero {K : Type*} [Field K] {q b' i : ℕ}
    (hq : q.Prime) (hi : i < q)
    {ζq ζr : K} (hζq : IsPrimitiveRoot ζq (q ^ (b' + 1)))
    (E : Finset (ℕ × ℕ)) (coef : ℕ × ℕ → K) (u y t : ℕ)
    (hrel : ∀ t' < q, ∑ p ∈ E,
      coef p * ζq ^ (p.1 * (u + t' * q ^ b')) * ζr ^ (p.2 * y) = 0) :
    ∑ p ∈ E.filter (fun p => p.1 % q = i),
      coef p * ζq ^ (p.1 * (u + t * q ^ b')) * ζr ^ (p.2 * y) = 0 := by
  have hω : IsPrimitiveRoot (ζq ^ (q ^ b')) q := prim_top hq.pos hζq
  have htwist : ∀ (i' : ℕ) (p : ℕ × ℕ) (t' : ℕ), p.1 % q = i' →
      coef p * ζq ^ (p.1 * (u + t' * q ^ b')) * ζr ^ (p.2 * y)
        = (ζq ^ (q ^ b')) ^ (i' * t')
          * (coef p * ζq ^ (p.1 * u) * ζr ^ (p.2 * y)) := by
    intro i' p t' hpi
    set e := p.1 / q with he
    have hp1 : p.1 = i' + q * e := by
      have h1 := Nat.mod_add_div p.1 q
      rw [hpi, ← he] at h1
      omega
    have hpow : ζq ^ (p.1 * (u + t' * q ^ b'))
        = (ζq ^ (q ^ b')) ^ (i' * t') * ζq ^ (p.1 * u) := by
      have hexp : p.1 * (u + t' * q ^ b')
          = p.1 * u + q ^ b' * (i' * t') + q ^ (b' + 1) * (e * t') := by
        rw [hp1, pow_succ']
        ring
      rw [hexp, pow_add, pow_add, pow_mul ζq (q ^ b') (i' * t'),
        pow_mul ζq (q ^ (b' + 1)) (e * t'), hζq.pow_eq_one,
        one_pow, mul_one]
      ring
    rw [hpow]
    ring
  set a : ℕ → K := fun i' => ∑ p ∈ E.filter (fun p => p.1 % q = i'),
    coef p * ζq ^ (p.1 * u) * ζr ^ (p.2 * y) with ha
  have hdft : ∀ t' < q, ∑ i' ∈ range q, a i' * (ζq ^ (q ^ b')) ^ (i' * t') = 0 := by
    intro t' ht'
    have hpart : (∑ p ∈ E, coef p * ζq ^ (p.1 * (u + t' * q ^ b'))
          * ζr ^ (p.2 * y))
        = ∑ i' ∈ range q, a i' * (ζq ^ (q ^ b')) ^ (i' * t') := by
      rw [sum_partition_q hq.pos E]
      apply Finset.sum_congr rfl
      intro i' _
      show (∑ p ∈ E.filter (fun p => p.1 % q = i'),
          coef p * ζq ^ (p.1 * (u + t' * q ^ b')) * ζr ^ (p.2 * y))
        = (∑ p ∈ E.filter (fun p => p.1 % q = i'),
          coef p * ζq ^ (p.1 * u) * ζr ^ (p.2 * y))
          * (ζq ^ (q ^ b')) ^ (i' * t')
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨-, hpi⟩ := mem_filter.mp hp
      rw [htwist i' p t' hpi]
      ring
    exact hpart.symm.trans (hrel t' ht')
  have hai : a i = 0 := Paqbr82A2.dft_sep82A2 hq hω a hdft hi
  have hgoal : (∑ p ∈ E.filter (fun p => p.1 % q = i),
        coef p * ζq ^ (p.1 * (u + t * q ^ b')) * ζr ^ (p.2 * y))
      = (ζq ^ (q ^ b')) ^ (i * t) * a i := by
    show (∑ p ∈ E.filter (fun p => p.1 % q = i),
        coef p * ζq ^ (p.1 * (u + t * q ^ b')) * ζr ^ (p.2 * y))
      = (ζq ^ (q ^ b')) ^ (i * t)
        * ∑ p ∈ E.filter (fun p => p.1 % q = i),
          coef p * ζq ^ (p.1 * u) * ζr ^ (p.2 * y)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨-, hpi⟩ := mem_filter.mp hp
    exact htwist i p t hpi
  rw [hgoal, hai, mul_zero]

theorem rline_filter_eq_zero {K : Type*} [Field K] {r c' j : ℕ}
    (hr : r.Prime) (hj : j < r)
    {ζq ζr : K} (hζr : IsPrimitiveRoot ζr (r ^ (c' + 1)))
    (E : Finset (ℕ × ℕ)) (coef : ℕ × ℕ → K) (x v s : ℕ)
    (hrel : ∀ s' < r, ∑ p ∈ E,
      coef p * ζq ^ (p.1 * x) * ζr ^ (p.2 * (v + s' * r ^ c')) = 0) :
    ∑ p ∈ E.filter (fun p => p.2 % r = j),
      coef p * ζq ^ (p.1 * x) * ζr ^ (p.2 * (v + s * r ^ c')) = 0 := by
  have hω : IsPrimitiveRoot (ζr ^ (r ^ c')) r := prim_top hr.pos hζr
  have htwist : ∀ (j' : ℕ) (p : ℕ × ℕ) (s' : ℕ), p.2 % r = j' →
      coef p * ζq ^ (p.1 * x) * ζr ^ (p.2 * (v + s' * r ^ c'))
        = (ζr ^ (r ^ c')) ^ (j' * s')
          * (coef p * ζq ^ (p.1 * x) * ζr ^ (p.2 * v)) := by
    intro j' p s' hpj
    set e := p.2 / r with he
    have hp2 : p.2 = j' + r * e := by
      have h1 := Nat.mod_add_div p.2 r
      rw [hpj, ← he] at h1
      omega
    have hpow : ζr ^ (p.2 * (v + s' * r ^ c'))
        = (ζr ^ (r ^ c')) ^ (j' * s') * ζr ^ (p.2 * v) := by
      have hexp : p.2 * (v + s' * r ^ c')
          = p.2 * v + r ^ c' * (j' * s') + r ^ (c' + 1) * (e * s') := by
        rw [hp2, pow_succ']
        ring
      rw [hexp, pow_add, pow_add, pow_mul ζr (r ^ c') (j' * s'),
        pow_mul ζr (r ^ (c' + 1)) (e * s'), hζr.pow_eq_one,
        one_pow, mul_one]
      ring
    rw [hpow]
    ring
  set a : ℕ → K := fun j' => ∑ p ∈ E.filter (fun p => p.2 % r = j'),
    coef p * ζq ^ (p.1 * x) * ζr ^ (p.2 * v) with ha
  have hdft : ∀ s' < r, ∑ j' ∈ range r, a j' * (ζr ^ (r ^ c')) ^ (j' * s') = 0 := by
    intro s' hs'
    have hpart : (∑ p ∈ E, coef p * ζq ^ (p.1 * x)
          * ζr ^ (p.2 * (v + s' * r ^ c')))
        = ∑ j' ∈ range r, a j' * (ζr ^ (r ^ c')) ^ (j' * s') := by
      rw [sum_partition_r hr.pos E]
      apply Finset.sum_congr rfl
      intro j' _
      show (∑ p ∈ E.filter (fun p => p.2 % r = j'),
          coef p * ζq ^ (p.1 * x) * ζr ^ (p.2 * (v + s' * r ^ c')))
        = (∑ p ∈ E.filter (fun p => p.2 % r = j'),
          coef p * ζq ^ (p.1 * x) * ζr ^ (p.2 * v))
          * (ζr ^ (r ^ c')) ^ (j' * s')
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨-, hpj⟩ := mem_filter.mp hp
      rw [htwist j' p s' hpj]
      ring
    exact hpart.symm.trans (hrel s' hs')
  have haj : a j = 0 := Paqbr82A2.dft_sep82A2 hr hω a hdft hj
  have hgoal : (∑ p ∈ E.filter (fun p => p.2 % r = j),
        coef p * ζq ^ (p.1 * x) * ζr ^ (p.2 * (v + s * r ^ c')))
      = (ζr ^ (r ^ c')) ^ (j * s) * a j := by
    show (∑ p ∈ E.filter (fun p => p.2 % r = j),
        coef p * ζq ^ (p.1 * x) * ζr ^ (p.2 * (v + s * r ^ c')))
      = (ζr ^ (r ^ c')) ^ (j * s)
        * ∑ p ∈ E.filter (fun p => p.2 % r = j),
          coef p * ζq ^ (p.1 * x) * ζr ^ (p.2 * v)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨-, hpj⟩ := mem_filter.mp hp
    exact htwist j p s hpj
  rw [hgoal, haj, mul_zero]


/-! ### FULL pair gives the B1 line decomposition -/

theorem exists_line_decomp {q r b' c' : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r) {μ : ℕ → ℕ → ℕ}
    (hsupp : ∀ x y, q ^ (b' + 1) ≤ x ∨ r ^ (c' + 1) ≤ y → μ x y = 0)
    {ξq ξr : ℂ} (hξq : IsPrimitiveRoot ξq (q ^ (b' + 1)))
    (hξr : IsPrimitiveRoot ξr (r ^ (c' + 1)))
    {p p' : ℕ × ℕ} (hqLOW : p.1 % q ≠ p'.1 % q) (hrLOW : p.2 % r ≠ p'.2 % r)
    (hmom : moment2diff q r (b' + 1) (c' + 1) μ ξq ξr p.1 p'.1 p.2 p'.2 = 0) :
    ∃ μQ μR νQ νR : ℕ → ℕ → ℕ,
      (∀ x y, μ x y = μQ x y + μR x y)
      ∧ (∀ u < q ^ b', ∀ t < q, ∀ y < r ^ (c' + 1), μQ (u + t * q ^ b') y = νQ u y)
      ∧ (∀ v < r ^ c', ∀ s < r, ∀ x < q ^ (b' + 1), μR x (v + s * r ^ c') = νR x v)
      ∧ (∀ x y, μ x y ≠ 0 ↔ μQ x y ≠ 0 ∨ μR x y ≠ 0)
      ∧ (∀ u y, q ^ b' ≤ u ∨ r ^ (c' + 1) ≤ y → νQ u y = 0)
      ∧ (∀ x v, q ^ (b' + 1) ≤ x ∨ r ^ c' ≤ v → νR x v = 0) := by
  have hordq : orderOf (ξq ^ ((p.1 : ℤ) - p'.1)) = q ^ (b' + 1) :=
    orderOf_zpow_full hq hξq (not_dvd_sub_of_mod_ne hqLOW)
  have hordr : orderOf (ξr ^ ((p.2 : ℤ) - p'.2)) = r ^ (c' + 1) :=
    orderOf_zpow_full hr hξr (not_dvd_sub_of_mod_ne hrLOW)
  have h0 : Paqbr82B1.moment2 μ (q ^ (b' + 1)) (r ^ (c' + 1))
      (ξq ^ ((p.1 : ℤ) - p'.1)) (ξr ^ ((p.2 : ℤ) - p'.2)) = 0 := by
    unfold Paqbr82B1.moment2
    rw [← hmom]
    unfold moment2diff
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rw [← zpow_natCast (ξq ^ ((p.1 : ℤ) - p'.1)) x,
      ← zpow_natCast (ξr ^ ((p.2 : ℤ) - p'.2)) y, ← zpow_mul, ← zpow_mul]
  obtain ⟨μQ, μR, νQ, νR, -, -, hdecomp, hQline, hRline, -, -, -, -,
    hsuppU, -, -, hνQ, hνR⟩ :=
    Paqbr82B1.line_decomposition82B1 hq hr hqr (by omega) (by omega)
      (IsPrimitiveRoot.iff_orderOf.mpr hordq)
      (IsPrimitiveRoot.iff_orderOf.mpr hordr) h0 hsupp
  exact ⟨μQ, μR, νQ, νR, hdecomp, hQline, hRline, hsuppU, hνQ, hνR⟩

/-! ### Joint LOW component vanishes on μQ / μR support -/

/-- At a `μQ`-support point, the joint `(i,j)` LOW component vanishes:
q-line DFT gives the compressed relation on `νQ`, cross-rLOW
orthogonality transfers (μR contribution automatic), and smaller
`P_r(b', c'+1)` splits the compressed relation by rLOW tag. -/
theorem muQ_joint_eq_zero.{u} {q r b' c' : ℕ} (hq : q.Prime) (hr : r.Prime)
    (ihPr : PrStmt.{u} q r b' (c' + 1))
    {μ μQ μR νQ νR : ℕ → ℕ → ℕ}
    (hdecomp : ∀ x y, μ x y = μQ x y + μR x y)
    (hQline : ∀ u < q ^ b', ∀ t < q, ∀ y < r ^ (c' + 1),
      μQ (u + t * q ^ b') y = νQ u y)
    (hRline : ∀ v < r ^ c', ∀ s < r, ∀ x < q ^ (b' + 1),
      μR x (v + s * r ^ c') = νR x v)
    (hνQsupp : ∀ u y, q ^ b' ≤ u ∨ r ^ (c' + 1) ≤ y → νQ u y = 0)
    {E : Finset (ℕ × ℕ)} (hE : ∀ p ∈ E, p.1 < q ^ (b' + 1) ∧ p.2 < r ^ (c' + 1))
    {ξq ξr : ℂ} (hξq : IsPrimitiveRoot ξq (q ^ (b' + 1)))
    (hξr : IsPrimitiveRoot ξr (r ^ (c' + 1)))
    (horthQ : ∀ p ∈ E, ∀ p'' ∈ E, p.1 % q = p''.1 % q → p.2 % r ≠ p''.2 % r →
      moment2diff q r (b' + 1) (c' + 1) μ ξq ξr p.1 p''.1 p.2 p''.2 = 0)
    {K : Type u} [Field K] {ζq ζr : K}
    (hζq : IsPrimitiveRoot ζq (q ^ (b' + 1)))
    (hζr : IsPrimitiveRoot ζr (r ^ (c' + 1)))
    (coef : ℕ × ℕ → K)
    (hrel : ∀ x y, x < q ^ (b' + 1) → y < r ^ (c' + 1) → μ x y ≠ 0 →
      ∑ p ∈ E, coef p * ζq ^ (p.1 * x) * ζr ^ (p.2 * y) = 0)
    {x y : ℕ} (hx : x < q ^ (b' + 1)) (hy : y < r ^ (c' + 1))
    (hμQ : μQ x y ≠ 0) {i j : ℕ} (hi : i < q) :
    ∑ p ∈ E.filter (fun p => p.1 % q = i ∧ p.2 % r = j),
      coef p * ζq ^ (p.1 * x) * ζr ^ (p.2 * y) = 0 := by
  set u := x % q ^ b' with hu
  set t := x / q ^ b' with ht
  have hu' : u < q ^ b' := Nat.mod_lt _ (pow_pos hq.pos b')
  have ht' : t < q := div_penult_lt hq.pos hx
  have hxeq : x = u + t * q ^ b' := decomp_penult q b' x
  have hνQ : νQ u y ≠ 0 := by
    have h1 := hQline u hu' t ht' y hy
    rw [← hxeq] at h1
    rw [← h1]
    exact hμQ
  have hrelν : ∀ u1 y1, u1 < q ^ b' → y1 < r ^ (c' + 1) → νQ u1 y1 ≠ 0 →
      ∑ p' ∈ compEq q i E,
        compCq i q coef p' * (ζq ^ q) ^ (p'.1 * u1) * ζr ^ (p'.2 * y1) = 0 := by
    intro u1 y1 hu1 hy1 hν1
    have hline : ∀ t' < q, ∑ p ∈ E,
        coef p * ζq ^ (p.1 * (u1 + t' * q ^ b')) * ζr ^ (p.2 * y1) = 0 := by
      intro t' ht'
      apply hrel _ _ (Paqbr82A2.child_lt82A2 hq.pos hu1 ht') hy1
      rw [hdecomp]
      intro hsum
      apply hν1
      have h1 : μQ (u1 + t' * q ^ b') y1 = νQ u1 y1 :=
        hQline u1 hu1 t' ht' y1 hy1
      have h2 : μQ (u1 + t' * q ^ b') y1 = 0 := by omega
      rw [h1] at h2
      exact h2
    have hfilt := qline_filter_eq_zero (ζr := ζr) hq hi hζq E coef u1 y1 0 hline
    have hgauge : (∑ p ∈ E.filter (fun p => p.1 % q = i),
          coef p * ζq ^ (p.1 * u1) * ζr ^ (p.2 * y1))
        = ζq ^ (i * u1) * ∑ p' ∈ compEq q i E,
          compCq i q coef p' * (ζq ^ q) ^ (p'.1 * u1) * ζr ^ (p'.2 * y1) := by
      have h := sum_filter_q_gauge_true (ζr := ζr) hi hζq E coef u1 0 y1
      simpa only [zero_mul, add_zero] using h
    simp only [zero_mul, add_zero] at hfilt
    rw [hfilt] at hgauge
    have hζ0 : ζq ≠ 0 := hζq.ne_zero (pow_pos hq.pos _).ne'
    exact (mul_eq_zero.mp hgauge.symm).resolve_left (pow_ne_zero _ hζ0)
  have hcrossν : ∀ p' ∈ compEq q i E, ∀ p'' ∈ compEq q i E,
      p'.2 % r ≠ p''.2 % r →
      moment2diff q r b' (c' + 1) νQ (ξq ^ q) ξr p'.1 p''.1 p'.2 p''.2 = 0 := by
    intro p' hp' p'' hp'' hrLOW
    obtain ⟨hpE, hpi, -⟩ := compEq_reconstruct hi hp'
    obtain ⟨hp''E, hp''i, -⟩ := compEq_reconstruct hi hp''
    have hμ0 : moment2diff q r (b' + 1) (c' + 1) μ ξq ξr
        (i + q * p'.1) (i + q * p''.1) p'.2 p''.2 = 0 :=
      horthQ (i + q * p'.1, p'.2) hpE (i + q * p''.1, p''.2) hp''E
        (by show (i + q * p'.1) % q = (i + q * p''.1) % q; rw [hpi, hp''i])
        (by show p'.2 % r ≠ p''.2 % r; exact hrLOW)
    have hμR0 : moment2diff q r (b' + 1) (c' + 1) μR ξq ξr
        (i + q * p'.1) (i + q * p''.1) p'.2 p''.2 = 0 :=
      moment2diff_muR_eq_zero hq hr hξq hξr hQline hRline hrLOW
    have hμQeq : moment2diff q r (b' + 1) (c' + 1) μQ ξq ξr
        (i + q * p'.1) (i + q * p''.1) p'.2 p''.2
        = q * moment2diff q r b' (c' + 1) νQ (ξq ^ q) ξr p'.1 p''.1 p'.2 p''.2 :=
      moment2diff_muQ_compress hq hr hξq hξr hQline hRline
    have hsplit : moment2diff q r (b' + 1) (c' + 1) μ ξq ξr
        (i + q * p'.1) (i + q * p''.1) p'.2 p''.2
        = moment2diff q r (b' + 1) (c' + 1) μQ ξq ξr
            (i + q * p'.1) (i + q * p''.1) p'.2 p''.2
          + moment2diff q r (b' + 1) (c' + 1) μR ξq ξr
            (i + q * p'.1) (i + q * p''.1) p'.2 p''.2 := by
      have hμfun : μ = fun x y => μQ x y + μR x y :=
        funext fun x => funext fun y => hdecomp x y
      rw [hμfun]
      exact moment2diff_add
    rw [hsplit, hμQeq, hμR0, add_zero] at hμ0
    exact (mul_eq_zero.mp hμ0).resolve_left (by exact_mod_cast hq.pos.ne')
  have hcomp := ihPr νQ hνQsupp ⟨u, y, hu', hy, hνQ⟩ (compEq q i E)
    (compEq_bounds hq.pos hE) (prim_pow_prime hq.pos hξq) hξr hcrossν
    (prim_pow_prime hq.pos hζq) hζr (compCq i q coef) hrelν j u y hu' hy hνQ
  have hgauge : (∑ p ∈ E.filter (fun p => p.1 % q = i ∧ p.2 % r = j),
        coef p * ζq ^ (p.1 * x) * ζr ^ (p.2 * y))
      = ζq ^ (i * x) * ∑ p' ∈ (compEq q i E).filter (fun p' => p'.2 % r = j),
        compCq i q coef p' * (ζq ^ q) ^ (p'.1 * u) * ζr ^ (p'.2 * y) := by
    have h := sum_filter_q_gauge_rLOW (ζr := ζr) (r := r) (j := j) hi hζq E coef u t y
    rw [hxeq]
    exact h
  rw [hgauge, hcomp, mul_zero]

/-- Dual: joint `(i,j)` component vanishes at a `μR`-support point,
via smaller `P_q(b'+1, c')` on `νR`. -/
theorem muR_joint_eq_zero.{u} {q r b' c' : ℕ} (hq : q.Prime) (hr : r.Prime)
    (ihPq : PqStmt.{u} q r (b' + 1) c')
    {μ μQ μR νQ νR : ℕ → ℕ → ℕ}
    (hdecomp : ∀ x y, μ x y = μQ x y + μR x y)
    (hQline : ∀ u < q ^ b', ∀ t < q, ∀ y < r ^ (c' + 1),
      μQ (u + t * q ^ b') y = νQ u y)
    (hRline : ∀ v < r ^ c', ∀ s < r, ∀ x < q ^ (b' + 1),
      μR x (v + s * r ^ c') = νR x v)
    (hνRsupp : ∀ x v, q ^ (b' + 1) ≤ x ∨ r ^ c' ≤ v → νR x v = 0)
    {E : Finset (ℕ × ℕ)} (hE : ∀ p ∈ E, p.1 < q ^ (b' + 1) ∧ p.2 < r ^ (c' + 1))
    {ξq ξr : ℂ} (hξq : IsPrimitiveRoot ξq (q ^ (b' + 1)))
    (hξr : IsPrimitiveRoot ξr (r ^ (c' + 1)))
    (horthR : ∀ p ∈ E, ∀ p'' ∈ E, p.2 % r = p''.2 % r → p.1 % q ≠ p''.1 % q →
      moment2diff q r (b' + 1) (c' + 1) μ ξq ξr p.1 p''.1 p.2 p''.2 = 0)
    {K : Type u} [Field K] {ζq ζr : K}
    (hζq : IsPrimitiveRoot ζq (q ^ (b' + 1)))
    (hζr : IsPrimitiveRoot ζr (r ^ (c' + 1)))
    (coef : ℕ × ℕ → K)
    (hrel : ∀ x y, x < q ^ (b' + 1) → y < r ^ (c' + 1) → μ x y ≠ 0 →
      ∑ p ∈ E, coef p * ζq ^ (p.1 * x) * ζr ^ (p.2 * y) = 0)
    {x y : ℕ} (hx : x < q ^ (b' + 1)) (hy : y < r ^ (c' + 1))
    (hμR : μR x y ≠ 0) {i j : ℕ} (hj : j < r) :
    ∑ p ∈ E.filter (fun p => p.1 % q = i ∧ p.2 % r = j),
      coef p * ζq ^ (p.1 * x) * ζr ^ (p.2 * y) = 0 := by
  set v := y % r ^ c' with hv
  set s := y / r ^ c' with hs
  have hv' : v < r ^ c' := Nat.mod_lt _ (pow_pos hr.pos c')
  have hs' : s < r := div_penult_lt hr.pos hy
  have hyeq : y = v + s * r ^ c' := decomp_penult r c' y
  have hνR : νR x v ≠ 0 := by
    have h1 := hRline v hv' s hs' x hx
    rw [← hyeq] at h1
    rw [← h1]
    exact hμR
  have hrelν : ∀ x1 v1, x1 < q ^ (b' + 1) → v1 < r ^ c' → νR x1 v1 ≠ 0 →
      ∑ p' ∈ compEr r j E,
        compCr j r coef p' * ζq ^ (p'.1 * x1) * (ζr ^ r) ^ (p'.2 * v1) = 0 := by
    intro x1 v1 hx1 hv1 hν1
    have hline : ∀ s' < r, ∑ p ∈ E,
        coef p * ζq ^ (p.1 * x1) * ζr ^ (p.2 * (v1 + s' * r ^ c')) = 0 := by
      intro s' hs'
      apply hrel _ _ hx1 (Paqbr82A2.child_lt82A2 hr.pos hv1 hs')
      rw [hdecomp]
      intro hsum
      apply hν1
      have h1 : μR x1 (v1 + s' * r ^ c') = νR x1 v1 :=
        hRline v1 hv1 s' hs' x1 hx1
      have h2 : μR x1 (v1 + s' * r ^ c') = 0 := by omega
      rw [h1] at h2
      exact h2
    have hfilt := rline_filter_eq_zero (ζq := ζq) hr hj hζr E coef x1 v1 0 hline
    have hgauge : (∑ p ∈ E.filter (fun p => p.2 % r = j),
          coef p * ζq ^ (p.1 * x1) * ζr ^ (p.2 * v1))
        = ζr ^ (j * v1) * ∑ p' ∈ compEr r j E,
          compCr j r coef p' * ζq ^ (p'.1 * x1) * (ζr ^ r) ^ (p'.2 * v1) := by
      have h := sum_filter_r_gauge_true (ζq := ζq) hj hζr E coef x1 v1 0
      simpa only [zero_mul, add_zero] using h
    simp only [zero_mul, add_zero] at hfilt
    rw [hfilt] at hgauge
    have hζ0 : ζr ≠ 0 := hζr.ne_zero (pow_pos hr.pos _).ne'
    exact (mul_eq_zero.mp hgauge.symm).resolve_left (pow_ne_zero _ hζ0)
  have hcrossν : ∀ p' ∈ compEr r j E, ∀ p'' ∈ compEr r j E,
      p'.1 % q ≠ p''.1 % q →
      moment2diff q r (b' + 1) c' νR ξq (ξr ^ r) p'.1 p''.1 p'.2 p''.2 = 0 := by
    intro p' hp' p'' hp'' hqLOW
    obtain ⟨hpE, hpj, -⟩ := compEr_reconstruct hj hp'
    obtain ⟨hp''E, hp''j, -⟩ := compEr_reconstruct hj hp''
    have hμ0 : moment2diff q r (b' + 1) (c' + 1) μ ξq ξr
        p'.1 p''.1 (j + r * p'.2) (j + r * p''.2) = 0 :=
      horthR (p'.1, j + r * p'.2) hpE (p''.1, j + r * p''.2) hp''E
        (by show (j + r * p'.2) % r = (j + r * p''.2) % r; rw [hpj, hp''j])
        (by show p'.1 % q ≠ p''.1 % q; exact hqLOW)
    have hμQ0 : moment2diff q r (b' + 1) (c' + 1) μQ ξq ξr
        p'.1 p''.1 (j + r * p'.2) (j + r * p''.2) = 0 :=
      moment2diff_muQ_eq_zero hq hr hξq hξr hQline hRline hqLOW
    have hμReq : moment2diff q r (b' + 1) (c' + 1) μR ξq ξr
        p'.1 p''.1 (j + r * p'.2) (j + r * p''.2)
        = r * moment2diff q r (b' + 1) c' νR ξq (ξr ^ r) p'.1 p''.1 p'.2 p''.2 :=
      moment2diff_muR_compress hq hr hξq hξr hQline hRline
    have hsplit : moment2diff q r (b' + 1) (c' + 1) μ ξq ξr
        p'.1 p''.1 (j + r * p'.2) (j + r * p''.2)
        = moment2diff q r (b' + 1) (c' + 1) μQ ξq ξr
            p'.1 p''.1 (j + r * p'.2) (j + r * p''.2)
          + moment2diff q r (b' + 1) (c' + 1) μR ξq ξr
            p'.1 p''.1 (j + r * p'.2) (j + r * p''.2) := by
      have hμfun : μ = fun x y => μQ x y + μR x y :=
        funext fun x => funext fun y => hdecomp x y
      rw [hμfun]
      exact moment2diff_add
    rw [hsplit, hμQ0, hμReq, zero_add] at hμ0
    exact (mul_eq_zero.mp hμ0).resolve_left (by exact_mod_cast hr.pos.ne')
  have hcomp := ihPq νR hνRsupp ⟨x, v, hx, hv', hνR⟩ (compEr r j E)
    (compEr_bounds hr.pos hE) hξq (prim_pow_prime hr.pos hξr) hcrossν
    hζq (prim_pow_prime hr.pos hζr) (compCr j r coef) hrelν i x v hx hv' hνR
  have hgauge : (∑ p ∈ E.filter (fun p => p.2 % r = j ∧ p.1 % q = i),
        coef p * ζq ^ (p.1 * x) * ζr ^ (p.2 * y))
      = ζr ^ (j * y) * ∑ p' ∈ (compEr r j E).filter (fun p' => p'.1 % q = i),
        compCr j r coef p' * ζq ^ (p'.1 * x) * (ζr ^ r) ^ (p'.2 * v) := by
    have h := sum_filter_r_gauge_qLOW (ζq := ζq) (q := q) (i := i) hj hζr E coef x v s
    rw [hyeq]
    exact h
  have hfilter : E.filter (fun p => p.1 % q = i ∧ p.2 % r = j)
      = E.filter (fun p => p.2 % r = j ∧ p.1 % q = i) :=
    Finset.filter_congr (fun p _ => and_comm)
  rw [hfilter, hgauge, hcomp, mul_zero]


/-! ### Base cases: one axis trivial, reduce to A2 -/

theorem pr_base_b0.{u} {q r c : ℕ} (hr : r.Prime) : PrStmt.{u} q r 0 c := by
  intro μ _ hμ E hE ξq ξr _ hξr hcross K _ ζq ζr _ hζr coef hrel
    j x y hx hy hμxy
  rw [pow_zero] at hx
  have hx0 : x = 0 := by omega
  subst hx0
  have hE1 : ∀ p ∈ E, p.1 = 0 := by
    intro p hp
    have h := (hE p hp).1
    rw [pow_zero] at h
    omega
  have hμ1 : ∃ y, y < r ^ c ∧ (fun y => μ 0 y) y ≠ 0 := by
    obtain ⟨x0, y0, hx0, hy0, hμ0⟩ := hμ
    rw [pow_zero] at hx0
    have hx00 : x0 = 0 := by omega
    subst hx00
    exact ⟨y0, hy0, hμ0⟩
  have hinj : Set.InjOn (Prod.snd : ℕ × ℕ → ℕ) ↑E := by
    intro p hp p' hp' h
    exact Prod.ext (by rw [hE1 p hp, hE1 p' hp']) h
  have hcross1 : ∀ f ∈ E.image Prod.snd, ∀ f' ∈ E.image Prod.snd,
      f % r ≠ f' % r →
      Paqbr82A1.momentZ r c (fun y => μ 0 y) ξr ((f : ℤ) - f') = 0 := by
    intro f hf f' hf' hne
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hf
    obtain ⟨p', hp', rfl⟩ := mem_image.mp hf'
    have h := hcross p hp p' hp' hne
    rw [hE1 p hp, hE1 p' hp'] at h
    have heq : Paqbr82A1.momentZ r c (fun y => μ 0 y) ξr ((p.2 : ℤ) - p'.2)
        = moment2diff q r 0 c μ ξq ξr 0 0 p.2 p'.2 := by
      unfold Paqbr82A1.momentZ moment2diff
      rw [pow_zero, Finset.sum_range_one]
      apply Finset.sum_congr rfl
      intro y _
      simp
    rw [heq]
    exact h
  have hrel1 : ∀ y, y < r ^ c → (fun y => μ 0 y) y ≠ 0 →
      ∑ f ∈ E.image Prod.snd, (fun f => coef (0, f)) f * ζr ^ (f * y) = 0 := by
    intro y hy hμy
    have h := hrel 0 y (by rw [pow_zero]; exact one_pos) hy hμy
    rw [Finset.sum_image hinj]
    have hsum : (∑ p ∈ E, coef (0, p.2) * ζr ^ (p.2 * y))
        = ∑ p ∈ E, coef p * ζq ^ (p.1 * 0) * ζr ^ (p.2 * y) := by
      apply Finset.sum_congr rfl
      intro p hp
      have hcoef : coef (0, p.2) = coef p := by
        congr 1
        exact Prod.ext (hE1 p hp).symm rfl
      rw [hcoef]
      simp
    rw [hsum]
    exact h
  have hA2 := Paqbr82A2.category_separation82A2 hr c (fun y => μ 0 y)
    (E.image Prod.snd)
    (by
      intro f hf
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hf
      exact (hE p hp).2)
    hμ1 (fun f => f % r) hξr hcross1 hζr (fun f => coef (0, f)) hrel1
    j y hy hμxy
  have hset : (E.image Prod.snd).filter (fun f => f % r = j)
      = (E.filter (fun p => p.2 % r = j)).image Prod.snd := by
    rw [Finset.filter_image]
  have hA2' : (∑ f ∈ (E.image Prod.snd).filter (fun f => f % r = j),
      coef (0, f) * ζr ^ (f * y)) = 0 := by
    convert hA2 using 2
    ext f
    simp only [mem_filter]
  rw [hset, Finset.sum_image] at hA2'
  · have hsum : (∑ p ∈ E.filter (fun p => p.2 % r = j),
        coef p * ζq ^ (p.1 * 0) * ζr ^ (p.2 * y))
        = ∑ p ∈ E.filter (fun p => p.2 % r = j),
          coef (0, p.2) * ζr ^ (p.2 * y) := by
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨hpE, -⟩ := mem_filter.mp hp
      have hcoef : coef (0, p.2) = coef p := by
        congr 1
        exact Prod.ext (hE1 p hpE).symm rfl
      rw [hcoef]
      simp
    rw [hsum]
    exact hA2'
  · intro p hp p' hp' h
    obtain ⟨hpE, -⟩ := mem_filter.mp hp
    obtain ⟨hp'E, -⟩ := mem_filter.mp hp'
    exact Prod.ext (by rw [hE1 p hpE, hE1 p' hp'E]) h

theorem pq_base_c0.{u} {q r b : ℕ} (hq : q.Prime) : PqStmt.{u} q r b 0 := by
  intro μ _ hμ E hE ξq ξr hξq _ hcross K _ ζq ζr hζq _ coef hrel
    i x y hx hy hμxy
  rw [pow_zero] at hy
  have hy0 : y = 0 := by omega
  subst hy0
  have hE2 : ∀ p ∈ E, p.2 = 0 := by
    intro p hp
    have h := (hE p hp).2
    rw [pow_zero] at h
    omega
  have hμ1 : ∃ x, x < q ^ b ∧ (fun x => μ x 0) x ≠ 0 := by
    obtain ⟨x0, y0, hx0, hy0, hμ0⟩ := hμ
    rw [pow_zero] at hy0
    have hy00 : y0 = 0 := by omega
    subst hy00
    exact ⟨x0, hx0, hμ0⟩
  have hinj : Set.InjOn (Prod.fst : ℕ × ℕ → ℕ) ↑E := by
    intro p hp p' hp' h
    exact Prod.ext h (by rw [hE2 p hp, hE2 p' hp'])
  have hcross1 : ∀ e ∈ E.image Prod.fst, ∀ e' ∈ E.image Prod.fst,
      e % q ≠ e' % q →
      Paqbr82A1.momentZ q b (fun x => μ x 0) ξq ((e : ℤ) - e') = 0 := by
    intro e he e' he' hne
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    obtain ⟨p', hp', rfl⟩ := mem_image.mp he'
    have h := hcross p hp p' hp' hne
    rw [hE2 p hp, hE2 p' hp'] at h
    have heq : Paqbr82A1.momentZ q b (fun x => μ x 0) ξq ((p.1 : ℤ) - p'.1)
        = moment2diff q r b 0 μ ξq ξr p.1 p'.1 0 0 := by
      unfold Paqbr82A1.momentZ moment2diff
      rw [pow_zero]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_range_one]
      simp
    rw [heq]
    exact h
  have hrel1 : ∀ x, x < q ^ b → (fun x => μ x 0) x ≠ 0 →
      ∑ e ∈ E.image Prod.fst, (fun e => coef (e, 0)) e * ζq ^ (e * x) = 0 := by
    intro x hx hμx
    have h := hrel x 0 hx (by rw [pow_zero]; exact one_pos) hμx
    rw [Finset.sum_image hinj]
    have hsum : (∑ p ∈ E, coef (p.1, 0) * ζq ^ (p.1 * x))
        = ∑ p ∈ E, coef p * ζq ^ (p.1 * x) * ζr ^ (p.2 * 0) := by
      apply Finset.sum_congr rfl
      intro p hp
      have hcoef : coef (p.1, 0) = coef p := by
        congr 1
        exact Prod.ext rfl (hE2 p hp).symm
      rw [hcoef]
      simp
    rw [hsum]
    exact h
  have hA2 := Paqbr82A2.category_separation82A2 hq b (fun x => μ x 0)
    (E.image Prod.fst)
    (by
      intro e he
      obtain ⟨p, hp, rfl⟩ := mem_image.mp he
      exact (hE p hp).1)
    hμ1 (fun e => e % q) hξq hcross1 hζq (fun e => coef (e, 0)) hrel1
    i x hx hμxy
  have hset : (E.image Prod.fst).filter (fun e => e % q = i)
      = (E.filter (fun p => p.1 % q = i)).image Prod.fst := by
    rw [Finset.filter_image]
  have hA2' : (∑ e ∈ (E.image Prod.fst).filter (fun e => e % q = i),
      coef (e, 0) * ζq ^ (e * x)) = 0 := by
    convert hA2 using 2
    ext e
    simp only [mem_filter]
  rw [hset, Finset.sum_image] at hA2'
  · have hsum : (∑ p ∈ E.filter (fun p => p.1 % q = i),
        coef p * ζq ^ (p.1 * x) * ζr ^ (p.2 * 0))
        = ∑ p ∈ E.filter (fun p => p.1 % q = i),
          coef (p.1, 0) * ζq ^ (p.1 * x) := by
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨hpE, -⟩ := mem_filter.mp hp
      have hcoef : coef (p.1, 0) = coef p := by
        congr 1
        exact Prod.ext rfl (hE2 p hpE).symm
      rw [hcoef]
      simp
    rw [hsum]
    exact hA2'
  · intro p hp p' hp' h
    obtain ⟨hpE, -⟩ := mem_filter.mp hp
    obtain ⟨hp'E, -⟩ := mem_filter.mp hp'
    exact Prod.ext h (by rw [hE2 p hpE, hE2 p' hp'E])

theorem f_base_b0.{u} {q r c : ℕ} (hr : r.Prime) : FStmt.{u} q r 0 c := by
  intro μ _ hμ E hE ξq ξr _ hξr horth K _ ζq ζr _ hζr coef hrel p hp
  have hE1 : ∀ p ∈ E, p.1 = 0 := by
    intro p hp
    have h := (hE p hp).1
    rw [pow_zero] at h
    omega
  have hμ1 : ∃ y, y < r ^ c ∧ (fun y => μ 0 y) y ≠ 0 := by
    obtain ⟨x0, y0, hx0, hy0, hμ0⟩ := hμ
    rw [pow_zero] at hx0
    have hx00 : x0 = 0 := by omega
    subst hx00
    exact ⟨y0, hy0, hμ0⟩
  have hinj : Set.InjOn (Prod.snd : ℕ × ℕ → ℕ) ↑E := by
    intro p hp p' hp' h
    exact Prod.ext (by rw [hE1 p hp, hE1 p' hp']) h
  have horth1 : ∀ f ∈ E.image Prod.snd, ∀ f' ∈ E.image Prod.snd, f ≠ f' →
      Paqbr82A1.momentZ r c (fun y => μ 0 y) ξr ((f : ℤ) - f') = 0 := by
    intro f hf f' hf' hne
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hf
    obtain ⟨p', hp', rfl⟩ := mem_image.mp hf'
    have hne' : p ≠ p' := fun h => hne (by rw [h])
    have h := horth p hp p' hp' hne'
    rw [hE1 p hp, hE1 p' hp'] at h
    have heq : Paqbr82A1.momentZ r c (fun y => μ 0 y) ξr ((p.2 : ℤ) - p'.2)
        = moment2diff q r 0 c μ ξq ξr 0 0 p.2 p'.2 := by
      unfold Paqbr82A1.momentZ moment2diff
      rw [pow_zero, Finset.sum_range_one]
      apply Finset.sum_congr rfl
      intro y _
      simp
    rw [heq]
    exact h
  have hrel1 : ∀ y, y < r ^ c → (fun y => μ 0 y) y ≠ 0 →
      ∑ f ∈ E.image Prod.snd, (fun f => coef (0, f)) f * ζr ^ (f * y) = 0 := by
    intro y hy hμy
    have h := hrel 0 y (by rw [pow_zero]; exact one_pos) hy hμy
    rw [Finset.sum_image hinj]
    have hsum : (∑ p ∈ E, coef (0, p.2) * ζr ^ (p.2 * y))
        = ∑ p ∈ E, coef p * ζq ^ (p.1 * 0) * ζr ^ (p.2 * y) := by
      apply Finset.sum_congr rfl
      intro p hp
      have hcoef : coef (0, p.2) = coef p := by
        congr 1
        exact Prod.ext (hE1 p hp).symm rfl
      rw [hcoef]
      simp
    rw [hsum]
    exact h
  have hA2 := Paqbr82A2.full_row_rank82A2 hr c (fun y => μ 0 y)
    (E.image Prod.snd)
    (by
      intro f hf
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hf
      exact (hE p hp).2)
    hμ1 hξr horth1 hζr (fun f => coef (0, f)) hrel1 p.2
    (mem_image.mpr ⟨p, hp, rfl⟩)
  have hcoef : coef (0, p.2) = coef p := by
    congr 1
    exact Prod.ext (hE1 p hp).symm rfl
  rw [hcoef] at hA2
  exact hA2

theorem f_base_c0.{u} {q r b : ℕ} (hq : q.Prime) : FStmt.{u} q r b 0 := by
  intro μ _ hμ E hE ξq ξr hξq _ horth K _ ζq ζr hζq _ coef hrel p hp
  have hE2 : ∀ p ∈ E, p.2 = 0 := by
    intro p hp
    have h := (hE p hp).2
    rw [pow_zero] at h
    omega
  have hμ1 : ∃ x, x < q ^ b ∧ (fun x => μ x 0) x ≠ 0 := by
    obtain ⟨x0, y0, hx0, hy0, hμ0⟩ := hμ
    rw [pow_zero] at hy0
    have hy00 : y0 = 0 := by omega
    subst hy00
    exact ⟨x0, hx0, hμ0⟩
  have hinj : Set.InjOn (Prod.fst : ℕ × ℕ → ℕ) ↑E := by
    intro p hp p' hp' h
    exact Prod.ext h (by rw [hE2 p hp, hE2 p' hp'])
  have horth1 : ∀ e ∈ E.image Prod.fst, ∀ e' ∈ E.image Prod.fst, e ≠ e' →
      Paqbr82A1.momentZ q b (fun x => μ x 0) ξq ((e : ℤ) - e') = 0 := by
    intro e he e' he' hne
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    obtain ⟨p', hp', rfl⟩ := mem_image.mp he'
    have hne' : p ≠ p' := fun h => hne (by rw [h])
    have h := horth p hp p' hp' hne'
    rw [hE2 p hp, hE2 p' hp'] at h
    have heq : Paqbr82A1.momentZ q b (fun x => μ x 0) ξq ((p.1 : ℤ) - p'.1)
        = moment2diff q r b 0 μ ξq ξr p.1 p'.1 0 0 := by
      unfold Paqbr82A1.momentZ moment2diff
      rw [pow_zero]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_range_one]
      simp
    rw [heq]
    exact h
  have hrel1 : ∀ x, x < q ^ b → (fun x => μ x 0) x ≠ 0 →
      ∑ e ∈ E.image Prod.fst, (fun e => coef (e, 0)) e * ζq ^ (e * x) = 0 := by
    intro x hx hμx
    have h := hrel x 0 hx (by rw [pow_zero]; exact one_pos) hμx
    rw [Finset.sum_image hinj]
    have hsum : (∑ p ∈ E, coef (p.1, 0) * ζq ^ (p.1 * x))
        = ∑ p ∈ E, coef p * ζq ^ (p.1 * x) * ζr ^ (p.2 * 0) := by
      apply Finset.sum_congr rfl
      intro p hp
      have hcoef : coef (p.1, 0) = coef p := by
        congr 1
        exact Prod.ext rfl (hE2 p hp).symm
      rw [hcoef]
      simp
    rw [hsum]
    exact h
  have hA2 := Paqbr82A2.full_row_rank82A2 hq b (fun x => μ x 0)
    (E.image Prod.fst)
    (by
      intro e he
      obtain ⟨p, hp, rfl⟩ := mem_image.mp he
      exact (hE p hp).1)
    hμ1 hξq horth1 hζq (fun e => coef (e, 0)) hrel1 p.1
    (mem_image.mpr ⟨p, hp, rfl⟩)
  have hcoef : coef (p.1, 0) = coef p := by
    congr 1
    exact Prod.ext rfl (hE2 p hp).symm
  rw [hcoef] at hA2
  exact hA2

/-! ### Swap symmetry between `P_r` and `P_q` -/

theorem moment2diff_swap {q r b c : ℕ} {μ : ℕ → ℕ → ℕ} {ξq ξr : ℂ}
    {e e' f f' : ℕ} :
    moment2diff r q c b (fun y x => μ x y) ξr ξq f f' e e'
      = moment2diff q r b c μ ξq ξr e e' f f' := by
  unfold moment2diff
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem pq_of_pr_swap.{u} {q r b c : ℕ} (h : PrStmt.{u} q r b c) :
    PqStmt.{u} r q c b := by
  intro μ hsupp hμ E hE ξr ξq hξr hξq hcross K _ ζr ζq hζr hζq coef hrel
    i y x hy hx hμyx
  have hres := h (fun x y => μ y x)
    (by
      intro x y hxy
      apply hsupp
      rcases hxy with h1 | h1
      · exact Or.inr h1
      · exact Or.inl h1)
    (by
      obtain ⟨y0, x0, hy0, hx0, hμ0⟩ := hμ
      exact ⟨x0, y0, hx0, hy0, hμ0⟩)
    (E.image Prod.swap)
    (by
      intro p' hp'
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hp'
      exact ⟨(hE p hp).2, (hE p hp).1⟩)
    hξq hξr
    (by
      intro p' hp' p'' hp'' hne
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hp'
      obtain ⟨a', ha', rfl⟩ := mem_image.mp hp''
      show moment2diff q r b c (fun x y => μ y x) ξq ξr
        a.2 a'.2 a.1 a'.1 = 0
      rw [moment2diff_swap]
      exact hcross a ha a' ha' hne)
    hζq hζr (fun p => coef p.swap)
    (by
      intro x y hx hy hμxy
      rw [Finset.sum_image (fun p _ p' _ hh => Prod.swap_injective hh)]
      have hh := hrel y x hy hx hμxy
      rw [← hh]
      apply Finset.sum_congr rfl
      intro p _
      simp only [Prod.swap]
      ring)
    i x y hx hy hμyx
  have hset : (E.image Prod.swap).filter (fun p' => p'.2 % r = i)
      = (E.filter (fun p => p.1 % r = i)).image Prod.swap := by
    rw [Finset.filter_image]
    congr 1
  rw [hset, Finset.sum_image (fun p _ p' _ hh => Prod.swap_injective hh)] at hres
  rw [← hres]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Prod.swap, Prod.mk.eta]
  ring

theorem pr_of_pq_swap.{u} {q r b c : ℕ} (h : PqStmt.{u} q r b c) :
    PrStmt.{u} r q c b := by
  intro μ hsupp hμ E hE ξr ξq hξr hξq hcross K _ ζr ζq hζr hζq coef hrel
    j y x hy hx hμyx
  have hres := h (fun x y => μ y x)
    (by
      intro x y hxy
      apply hsupp
      rcases hxy with h1 | h1
      · exact Or.inr h1
      · exact Or.inl h1)
    (by
      obtain ⟨y0, x0, hy0, hx0, hμ0⟩ := hμ
      exact ⟨x0, y0, hx0, hy0, hμ0⟩)
    (E.image Prod.swap)
    (by
      intro p' hp'
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hp'
      exact ⟨(hE p hp).2, (hE p hp).1⟩)
    hξq hξr
    (by
      intro p' hp' p'' hp'' hne
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hp'
      obtain ⟨a', ha', rfl⟩ := mem_image.mp hp''
      show moment2diff q r b c (fun x y => μ y x) ξq ξr
        a.2 a'.2 a.1 a'.1 = 0
      rw [moment2diff_swap]
      exact hcross a ha a' ha' hne)
    hζq hζr (fun p => coef p.swap)
    (by
      intro x y hx hy hμxy
      rw [Finset.sum_image (fun p _ p' _ hh => Prod.swap_injective hh)]
      have hh := hrel y x hy hx hμxy
      rw [← hh]
      apply Finset.sum_congr rfl
      intro p _
      simp only [Prod.swap]
      ring)
    j x y hx hy hμyx
  have hset : (E.image Prod.swap).filter (fun p' => p'.1 % q = j)
      = (E.filter (fun p => p.2 % q = j)).image Prod.swap := by
    rw [Finset.filter_image]
    congr 1
  rw [hset, Finset.sum_image (fun p _ p' _ hh => Prod.swap_injective hh)] at hres
  rw [← hres]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Prod.swap, Prod.mk.eta]
  ring


/-! ### Induction steps -/

/-- `P_r` step: smaller `P_r` only. Case 1 (no FULL pair): either all
qLOW equal (compress q) or one rLOW class (trivial). Case 2 (FULL
pair): B1 line decomposition; μR part by r-line DFT, μQ part by
partition into joint components and `muQ_joint_eq_zero`. -/
theorem pr_step.{u} {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (b c : ℕ) (ihPr : ∀ b' c', b' + c' < b + c → PrStmt.{u} q r b' c') :
    PrStmt.{u} q r b c := by
  intro μ hsupp hμ E hE ξq ξr hξq hξr hcross K _ ζq ζr hζq hζr coef hrel
    j x y hx hy hμxy
  rcases Nat.eq_zero_or_pos c with rfl | hcpos
  · have hE2 : ∀ p ∈ E, p.2 = 0 := by
      intro p hp
      have h := (hE p hp).2
      rw [pow_zero] at h
      omega
    by_cases hj : j = 0
    · subst hj
      have hfilter : E.filter (fun p => p.2 % r = 0) = E := by
        apply Finset.filter_true_of_mem
        intro p hp
        rw [hE2 p hp, Nat.zero_mod]
      rw [hfilter]
      exact hrel x y hx hy hμxy
    · have hfilter : E.filter (fun p => p.2 % r = j) = ∅ := by
        apply Finset.filter_false_of_mem
        intro p hp
        rw [hE2 p hp, Nat.zero_mod]
        exact fun h => hj h.symm
      rw [hfilter]
      simp
  rcases Nat.eq_zero_or_pos b with rfl | hbpos
  · exact pr_base_b0 hr μ hsupp hμ E hE hξq hξr hcross hζq hζr coef hrel
      j x y hx hy hμxy
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  by_cases hfull : ∃ p ∈ E, ∃ p' ∈ E, p.1 % q ≠ p'.1 % q ∧ p.2 % r ≠ p'.2 % r
  · obtain ⟨p, hp, p', hp', hqLOW, hrLOW⟩ := hfull
    obtain ⟨μQ, μR, νQ, νR, hdecomp, hQline, hRline, hsuppU, hνQsupp, -⟩ :=
      exists_line_decomp hq hr hqr hsupp hξq hξr hqLOW hrLOW
        (hcross p hp p' hp' hrLOW)
    rcases (hsuppU x y).mp hμxy with hμQ | hμR
    · have hpart : (∑ p ∈ E.filter (fun p => p.2 % r = j),
            coef p * ζq ^ (p.1 * x) * ζr ^ (p.2 * y))
          = ∑ i ∈ range q,
            ∑ p ∈ E.filter (fun p => p.1 % q = i ∧ p.2 % r = j),
              coef p * ζq ^ (p.1 * x) * ζr ^ (p.2 * y) :=
        sum_filter_partition_q hq.pos E
          (fun p => coef p * ζq ^ (p.1 * x) * ζr ^ (p.2 * y))
      rw [hpart]
      apply Finset.sum_eq_zero
      intro i hi
      exact muQ_joint_eq_zero hq hr (ihPr b' (c' + 1) (by omega))
        hdecomp hQline hRline hνQsupp hE hξq hξr
        (fun p hp p'' hp'' _ hrLOW => hcross p hp p'' hp'' hrLOW)
        hζq hζr coef hrel hx hy hμQ (mem_range.mp hi)
    · set v := y % r ^ c' with hv
      set s := y / r ^ c' with hs
      have hv' : v < r ^ c' := Nat.mod_lt _ (pow_pos hr.pos c')
      have hslt : s < r := div_penult_lt hr.pos hy
      have hyeq : y = v + s * r ^ c' := decomp_penult r c' y
      by_cases hj : j < r
      · have hline : ∀ s' < r, ∑ p ∈ E,
            coef p * ζq ^ (p.1 * x) * ζr ^ (p.2 * (v + s' * r ^ c')) = 0 := by
          intro s' hs'
          apply hrel _ _ hx (Paqbr82A2.child_lt82A2 hr.pos hv' hs')
          rw [hdecomp]
          intro hsum
          apply hμR
          have h1 : μR x (v + s' * r ^ c') = νR x v :=
            hRline v hv' s' hs' x hx
          have h2 : μR x (v + s * r ^ c') = νR x v :=
            hRline v hv' s hslt x hx
          have h3 : μR x (v + s' * r ^ c') = 0 := by omega
          rw [h1, ← h2, ← hyeq] at h3
          exact h3
        have hfilt := rline_filter_eq_zero (ζq := ζq) hr hj hζr E coef x v s hline
        rw [← hyeq] at hfilt
        exact hfilt
      · have hfilter : E.filter (fun p => p.2 % r = j) = ∅ := by
          apply Finset.filter_false_of_mem
          intro p _
          have hlt : p.2 % r < r := Nat.mod_lt _ hr.pos
          omega
        rw [hfilter]
        simp
  · push Not at hfull
    by_cases htwo : ∃ p ∈ E, ∃ p' ∈ E, p.2 % r ≠ p'.2 % r
    · obtain ⟨p1, hp1, p2, hp2, hr12⟩ := htwo
      set i := p1.1 % q with hi_def
      have hi : i < q := Nat.mod_lt _ hq.pos
      have hq12 : i = p2.1 % q := by
        by_contra hne
        exact hr12 (hfull p1 hp1 p2 hp2 hne)
      have hall : ∀ p ∈ E, p.1 % q = i := by
        intro p hp
        by_cases h1 : p.2 % r = p1.2 % r
        · have hne : p.2 % r ≠ p2.2 % r := by
            rw [h1]
            exact hr12
          by_contra hqne
          exact hne (hfull p hp p2 hp2 (by rw [← hq12]; exact hqne))
        · by_contra hqne
          exact h1 (hfull p hp p1 hp1 hqne)
      have hrelν : ∀ u1 y1, u1 < q ^ b' → y1 < r ^ (c' + 1) →
          compQ q b' μ u1 y1 ≠ 0 →
          ∑ p' ∈ compEq q i E,
            compCq i q coef p' * (ζq ^ q) ^ (p'.1 * u1) * ζr ^ (p'.2 * y1) = 0 := by
        intro u1 y1 hu1 hy1 hμ1
        obtain ⟨-, t1, ht1, hμt1⟩ := compQ_ne_zero hμ1
        have h := hrel (u1 + t1 * q ^ b') y1
          (Paqbr82A2.child_lt82A2 hq.pos hu1 ht1) hy1 hμt1
        have hgauge : (∑ p ∈ E.filter (fun p => p.1 % q = i),
              coef p * ζq ^ (p.1 * (u1 + t1 * q ^ b')) * ζr ^ (p.2 * y1))
            = ζq ^ (i * (u1 + t1 * q ^ b')) * ∑ p' ∈ compEq q i E,
              compCq i q coef p' * (ζq ^ q) ^ (p'.1 * u1) * ζr ^ (p'.2 * y1) :=
          sum_filter_q_gauge_true (ζr := ζr) hi hζq E coef u1 t1 y1
        have hfilterE : E.filter (fun p => p.1 % q = i) = E :=
          Finset.filter_true_of_mem hall
        rw [hfilterE, h] at hgauge
        have hζ0 : ζq ≠ 0 := hζq.ne_zero (pow_pos hq.pos _).ne'
        exact (mul_eq_zero.mp hgauge.symm).resolve_left (pow_ne_zero _ hζ0)
      have hcrossν : ∀ p' ∈ compEq q i E, ∀ p'' ∈ compEq q i E,
          p'.2 % r ≠ p''.2 % r →
          moment2diff q r b' (c' + 1) (compQ q b' μ) (ξq ^ q) ξr
            p'.1 p''.1 p'.2 p''.2 = 0 := by
        intro p' hp' p'' hp'' hrLOW
        obtain ⟨hpE, -, -⟩ := compEq_reconstruct hi hp'
        obtain ⟨hp''E, -, -⟩ := compEq_reconstruct hi hp''
        rw [moment2diff_compQ (i := i) hq.pos hξq]
        exact hcross (i + q * p'.1, p'.2) hpE (i + q * p''.1, p''.2) hp''E hrLOW
      set u := x % q ^ b' with hu
      set t := x / q ^ b' with ht
      have hu' : u < q ^ b' := Nat.mod_lt _ (pow_pos hq.pos b')
      have hxeq : x = u + t * q ^ b' := decomp_penult q b' x
      have hμ' : compQ q b' μ u y ≠ 0 := compQ_pos_of hq.pos hx hμxy
      have hcomp := ihPr b' (c' + 1) (by omega) (compQ q b' μ)
        (compQ_hsupp hsupp) ⟨u, y, hu', hy, hμ'⟩ (compEq q i E)
        (compEq_bounds hq.pos hE) (prim_pow_prime hq.pos hξq) hξr hcrossν
        (prim_pow_prime hq.pos hζq) hζr (compCq i q coef) hrelν
        j u y hu' hy hμ'
      have hgauge : (∑ p ∈ E.filter (fun p => p.1 % q = i ∧ p.2 % r = j),
            coef p * ζq ^ (p.1 * x) * ζr ^ (p.2 * y))
          = ζq ^ (i * x)
            * ∑ p' ∈ (compEq q i E).filter (fun p' => p'.2 % r = j),
              compCq i q coef p' * (ζq ^ q) ^ (p'.1 * u) * ζr ^ (p'.2 * y) := by
        have h := sum_filter_q_gauge_rLOW (ζr := ζr) (r := r) (j := j)
          hi hζq E coef u t y
        rw [hxeq]
        exact h
      have hfilter : E.filter (fun p => p.2 % r = j)
          = E.filter (fun p => p.1 % q = i ∧ p.2 % r = j) := by
        apply Finset.filter_congr
        intro p hp
        constructor
        · intro hj
          exact ⟨hall p hp, hj⟩
        · intro h
          exact h.2
      rw [hfilter, hgauge, hcomp, mul_zero]
    · push Not at htwo
      by_cases hfilter : ∃ p ∈ E, p.2 % r = j
      · obtain ⟨p0, hp0, hp0j⟩ := hfilter
        have hfilterE : E.filter (fun p => p.2 % r = j) = E := by
          apply Finset.filter_true_of_mem
          intro p hp
          have h := htwo p hp p0 hp0
          rw [h, hp0j]
        rw [hfilterE]
        exact hrel x y hx hy hμxy
      · have hfilterE : E.filter (fun p => p.2 % r = j) = ∅ := by
          apply Finset.filter_false_of_mem
          intro p hp hpj
          exact hfilter ⟨p, hp, hpj⟩
        rw [hfilterE]
        simp

/-- `P_q` step, via swap symmetry from `pr_step`. -/
theorem pq_step.{u} {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (b c : ℕ) (ihPq : ∀ b' c', b' + c' < b + c → PqStmt.{u} q r b' c') :
    PqStmt.{u} q r b c := by
  apply pq_of_pr_swap (q := r) (r := q) (b := c) (c := b)
  apply pr_step hr hq (Ne.symm hqr) c b
  intro b' c' hlt
  apply pr_of_pq_swap (q := q) (r := r) (b := c') (c := b')
  exact ihPq c' b' (by omega)


/-- `F` step: FULL pair gives line decomposition, joint components
vanish on all support (`muQ/muR_joint_eq_zero`), then double LOW
compression and smaller `F(b',c')`. No FULL pair: LOW support lies on
a rook line, one axis LOW fixed, compress that axis and recurse. -/
theorem f_step.{u} {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (b c : ℕ)
    (ihPr : ∀ b' c', b' + c' < b + c → PrStmt.{u} q r b' c')
    (ihPq : ∀ b' c', b' + c' < b + c → PqStmt.{u} q r b' c')
    (ihF : ∀ b' c', b' + c' < b + c → FStmt.{u} q r b' c') :
    FStmt.{u} q r b c := by
  intro μ hsupp hμ E hE ξq ξr hξq hξr horth K _ ζq ζr hζq hζr coef hrel
    p0 hp0
  by_cases hfull : ∃ p ∈ E, ∃ p' ∈ E, p.1 % q ≠ p'.1 % q ∧ p.2 % r ≠ p'.2 % r
  · obtain ⟨p, hp, p', hp', hqLOW, hrLOW⟩ := hfull
    have hbpos : 0 < b := by
      by_contra hb0
      have hb : b = 0 := by omega
      subst hb
      have h1 : p.1 = 0 := by
        have h := (hE p hp).1
        rw [pow_zero] at h
        omega
      have h2 : p'.1 = 0 := by
        have h := (hE p' hp').1
        rw [pow_zero] at h
        omega
      exact hqLOW (by rw [h1, h2])
    have hcpos : 0 < c := by
      by_contra hc0
      have hc : c = 0 := by omega
      subst hc
      have h1 : p.2 = 0 := by
        have h := (hE p hp).2
        rw [pow_zero] at h
        omega
      have h2 : p'.2 = 0 := by
        have h := (hE p' hp').2
        rw [pow_zero] at h
        omega
      exact hrLOW (by rw [h1, h2])
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    obtain ⟨μQ, μR, νQ, νR, hdecomp, hQline, hRline, hsuppU,
      hνQsupp, hνRsupp⟩ :=
      exists_line_decomp hq hr hqr hsupp hξq hξr hqLOW hrLOW
        (horth p hp p' hp' (fun h => hqLOW (by rw [h])))
    have hjoint : ∀ i j, i < q → j < r → ∀ x y,
        x < q ^ (b' + 1) → y < r ^ (c' + 1) → μ x y ≠ 0 →
        ∑ p ∈ E.filter (fun p => p.1 % q = i ∧ p.2 % r = j),
          coef p * ζq ^ (p.1 * x) * ζr ^ (p.2 * y) = 0 := by
      intro i j hi hj x y hx hy hμxy
      rcases (hsuppU x y).mp hμxy with hμQ | hμR
      · exact muQ_joint_eq_zero hq hr (ihPr b' (c' + 1) (by omega))
          hdecomp hQline hRline hνQsupp hE hξq hξr
          (fun p hp p'' hp'' _ hrLOW =>
            horth p hp p'' hp'' (fun h => hrLOW (by rw [h])))
          hζq hζr coef hrel hx hy hμQ hi
      · exact muR_joint_eq_zero hq hr (ihPq (b' + 1) c' (by omega))
          hdecomp hQline hRline hνRsupp hE hξq hξr
          (fun p hp p'' hp'' _ hqLOW =>
            horth p hp p'' hp'' (fun h => hqLOW (by rw [h])))
          hζq hζr coef hrel hx hy hμR hj
    set i := p0.1 % q with hi_def
    set j := p0.2 % r with hj_def
    have hi : i < q := Nat.mod_lt _ hq.pos
    have hj : j < r := Nat.mod_lt _ hr.pos
    have hμ'' : ∃ x v, x < q ^ b' ∧ v < r ^ c'
        ∧ compR r c' (compQ q b' μ) x v ≠ 0 := by
      obtain ⟨x0, y0, hx0, hy0, hμ0⟩ := hμ
      exact ⟨x0 % q ^ b', y0 % r ^ c', Nat.mod_lt _ (pow_pos hq.pos b'),
        Nat.mod_lt _ (pow_pos hr.pos c'),
        compR_pos_of hr.pos hy0 (compQ_pos_of hq.pos hx0 hμ0)⟩
    have horth'' : ∀ a ∈ compEr r j (compEq q i E),
        ∀ a' ∈ compEr r j (compEq q i E), a ≠ a' →
        moment2diff q r b' c' (compR r c' (compQ q b' μ)) (ξq ^ q) (ξr ^ r)
          a.1 a'.1 a.2 a'.2 = 0 := by
      intro a ha a' ha' hne
      obtain ⟨haE, -, -⟩ := compEr_reconstruct hj ha
      obtain ⟨ha'E, -, -⟩ := compEr_reconstruct hj ha'
      obtain ⟨haEE, -, -⟩ := compEq_reconstruct hi haE
      obtain ⟨ha'EE, -, -⟩ := compEq_reconstruct hi ha'E
      rw [moment2diff_compR (j := j) hr.pos hξr,
        moment2diff_compQ (i := i) hq.pos hξq]
      apply horth _ haEE _ ha'EE
      intro h
      apply hne
      have h1 : i + q * a.1 = i + q * a'.1 := congrArg (Prod.fst : ℕ × ℕ → ℕ) h
      have h2 : j + r * a.2 = j + r * a'.2 := congrArg (Prod.snd : ℕ × ℕ → ℕ) h
      have ha1 : a.1 = a'.1 := by
        have h3 : q * a.1 = q * a'.1 := by omega
        exact Nat.eq_of_mul_eq_mul_left hq.pos h3
      have ha2 : a.2 = a'.2 := by
        have h3 : r * a.2 = r * a'.2 := by omega
        exact Nat.eq_of_mul_eq_mul_left hr.pos h3
      exact Prod.ext ha1 ha2
    have hrel'' : ∀ u v, u < q ^ b' → v < r ^ c' →
        compR r c' (compQ q b' μ) u v ≠ 0 →
        ∑ a ∈ compEr r j (compEq q i E),
          compCr j r (compCq i q coef) a * (ζq ^ q) ^ (a.1 * u)
            * (ζr ^ r) ^ (a.2 * v) = 0 := by
      intro u v hu hv hμuv
      obtain ⟨-, s, hs, hμs⟩ := compR_ne_zero hμuv
      obtain ⟨-, t, ht, hμt⟩ := compQ_ne_zero hμs
      have hj0 := hjoint i j hi hj (u + t * q ^ b') (v + s * r ^ c')
        (Paqbr82A2.child_lt82A2 hq.pos hu ht)
        (Paqbr82A2.child_lt82A2 hr.pos hv hs) hμt
      have hgauge1 : (∑ p ∈ E.filter (fun p => p.1 % q = i ∧ p.2 % r = j),
            coef p * ζq ^ (p.1 * (u + t * q ^ b'))
              * ζr ^ (p.2 * (v + s * r ^ c')))
          = ζq ^ (i * (u + t * q ^ b'))
            * ∑ p' ∈ (compEq q i E).filter (fun p' => p'.2 % r = j),
              compCq i q coef p' * (ζq ^ q) ^ (p'.1 * u)
                * ζr ^ (p'.2 * (v + s * r ^ c')) :=
        sum_filter_q_gauge_rLOW (ζr := ζr) (r := r) (j := j)
          hi hζq E coef u t (v + s * r ^ c')
      rw [hj0] at hgauge1
      have hgauge2 : (∑ p' ∈ (compEq q i E).filter (fun p' => p'.2 % r = j),
            compCq i q coef p' * (ζq ^ q) ^ (p'.1 * u)
              * ζr ^ (p'.2 * (v + s * r ^ c')))
          = ζr ^ (j * (v + s * r ^ c'))
            * ∑ a ∈ compEr r j (compEq q i E),
              compCr j r (compCq i q coef) a * (ζq ^ q) ^ (a.1 * u)
                * (ζr ^ r) ^ (a.2 * v) :=
        sum_filter_r_gauge_true (ζq := ζq ^ q) hj hζr (compEq q i E)
          (compCq i q coef) u v s
      rw [hgauge2] at hgauge1
      have hζq0 : ζq ≠ 0 := hζq.ne_zero (pow_pos hq.pos _).ne'
      have hζr0 : ζr ≠ 0 := hζr.ne_zero (pow_pos hr.pos _).ne'
      exact (mul_eq_zero.mp
        ((mul_eq_zero.mp hgauge1.symm).resolve_left
          (pow_ne_zero _ hζq0))).resolve_left (pow_ne_zero _ hζr0)
    have hcomp := ihF b' c' (by omega) (compR r c' (compQ q b' μ))
      (compR_hsupp (compQ_hsupp hsupp)) hμ'' (compEr r j (compEq q i E))
      (compEr_bounds hr.pos (compEq_bounds hq.pos hE))
      (prim_pow_prime hq.pos hξq) (prim_pow_prime hr.pos hξr) horth''
      (prim_pow_prime hq.pos hζq) (prim_pow_prime hr.pos hζr)
      (compCr j r (compCq i q coef)) hrel'' (p0.1 / q, p0.2 / r)
      (mem_compEr_of_mem (mem_compEq_of_mem hp0 rfl) rfl)
    have hp01 : p0.1 = i + q * (p0.1 / q) := by
      have h1 := Nat.mod_add_div p0.1 q
      rw [← hi_def] at h1
      omega
    have hp02 : p0.2 = j + r * (p0.2 / r) := by
      have h1 := Nat.mod_add_div p0.2 r
      rw [← hj_def] at h1
      omega
    have hcoef : compCr j r (compCq i q coef) (p0.1 / q, p0.2 / r)
        = coef p0 := by
      unfold compCr compCq
      congr 1
      exact Prod.ext hp01.symm hp02.symm
    rw [hcoef] at hcomp
    exact hcomp
  · push Not at hfull
    by_cases hqdiff : ∃ p ∈ E, ∃ p' ∈ E, p.1 % q ≠ p'.1 % q
    · obtain ⟨p1, hp1, p2, hp2, hq12⟩ := hqdiff
      set j := p1.2 % r with hj_def
      have hj : j < r := Nat.mod_lt _ hr.pos
      have hr12 : j = p2.2 % r := hfull p1 hp1 p2 hp2 hq12
      have hall : ∀ p ∈ E, p.2 % r = j := by
        intro p hp
        by_contra hne
        have hq1 : p.1 % q = p1.1 % q := by
          by_contra hqne
          exact hne (hfull p hp p1 hp1 hqne)
        have hq2 : p.1 % q = p2.1 % q := by
          by_contra hqne
          have hrne : p.2 % r ≠ p2.2 % r := by
            intro h
            apply hne
            rw [h]
            exact hr12.symm
          exact hrne (hfull p hp p2 hp2 hqne)
        exact hq12 (hq1.symm.trans hq2)
      rcases Nat.eq_zero_or_pos c with rfl | hcpos
      · exact f_base_c0 hq μ hsupp hμ E hE hξq hξr horth hζq hζr coef hrel
          p0 hp0
      obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      have hrelν : ∀ x1 v1, x1 < q ^ b → v1 < r ^ c' →
          compR r c' μ x1 v1 ≠ 0 →
          ∑ p' ∈ compEr r j E,
            compCr j r coef p' * ζq ^ (p'.1 * x1) * (ζr ^ r) ^ (p'.2 * v1) = 0 := by
        intro x1 v1 hx1 hv1 hμ1
        obtain ⟨-, s, hs, hμs⟩ := compR_ne_zero hμ1
        have h := hrel x1 (v1 + s * r ^ c') hx1
          (Paqbr82A2.child_lt82A2 hr.pos hv1 hs) hμs
        have hgauge : (∑ p ∈ E.filter (fun p => p.2 % r = j),
              coef p * ζq ^ (p.1 * x1) * ζr ^ (p.2 * (v1 + s * r ^ c')))
            = ζr ^ (j * (v1 + s * r ^ c')) * ∑ p' ∈ compEr r j E,
              compCr j r coef p' * ζq ^ (p'.1 * x1) * (ζr ^ r) ^ (p'.2 * v1) :=
          sum_filter_r_gauge_true (ζq := ζq) hj hζr E coef x1 v1 s
        have hfilterE : E.filter (fun p => p.2 % r = j) = E :=
          Finset.filter_true_of_mem hall
        rw [hfilterE, h] at hgauge
        have hζ0 : ζr ≠ 0 := hζr.ne_zero (pow_pos hr.pos _).ne'
        exact (mul_eq_zero.mp hgauge.symm).resolve_left (pow_ne_zero _ hζ0)
      have horthν : ∀ p' ∈ compEr r j E, ∀ p'' ∈ compEr r j E, p' ≠ p'' →
          moment2diff q r b c' (compR r c' μ) ξq (ξr ^ r)
            p'.1 p''.1 p'.2 p''.2 = 0 := by
        intro p' hp' p'' hp'' hne
        obtain ⟨hpE, -, -⟩ := compEr_reconstruct hj hp'
        obtain ⟨hp''E, -, -⟩ := compEr_reconstruct hj hp''
        rw [moment2diff_compR (j := j) hr.pos hξr]
        apply horth _ hpE _ hp''E
        intro h
        apply hne
        have h1 : (p'.1, j + r * p'.2).1 = (p''.1, j + r * p''.2).1 :=
          congrArg (Prod.fst : ℕ × ℕ → ℕ) h
        have h1' : p'.1 = p''.1 := h1
        have h2 : (p'.1, j + r * p'.2).2 = (p''.1, j + r * p''.2).2 :=
          congrArg (Prod.snd : ℕ × ℕ → ℕ) h
        have h3 : r * p'.2 = r * p''.2 := by omega
        exact Prod.ext h1' (Nat.eq_of_mul_eq_mul_left hr.pos h3)
      have hμ' : ∃ x v, x < q ^ b ∧ v < r ^ c' ∧ compR r c' μ x v ≠ 0 := by
        obtain ⟨x0, y0, hx0, hy0, hμ0⟩ := hμ
        exact ⟨x0, y0 % r ^ c', hx0, Nat.mod_lt _ (pow_pos hr.pos c'),
          compR_pos_of hr.pos hy0 hμ0⟩
      have hcomp := ihF b c' (by omega) (compR r c' μ)
        (compR_hsupp hsupp) hμ' (compEr r j E)
        (compEr_bounds hr.pos hE) hξq (prim_pow_prime hr.pos hξr) horthν
        hζq (prim_pow_prime hr.pos hζr) (compCr j r coef) hrelν
        (p0.1, p0.2 / r) (mem_compEr_of_mem hp0 (hall p0 hp0))
      have hp02 : p0.2 = j + r * (p0.2 / r) := by
        have h1 := Nat.mod_add_div p0.2 r
        rw [hall p0 hp0] at h1
        omega
      have hcoef : compCr j r coef (p0.1, p0.2 / r) = coef p0 := by
        unfold compCr
        congr 1
        exact Prod.ext rfl hp02.symm
      rw [hcoef] at hcomp
      exact hcomp
    · push Not at hqdiff
      set i := p0.1 % q with hi_def
      have hi : i < q := Nat.mod_lt _ hq.pos
      have hall : ∀ p ∈ E, p.1 % q = i := fun p hp => hqdiff p hp p0 hp0
      rcases Nat.eq_zero_or_pos b with rfl | hbpos
      · exact f_base_b0 hr μ hsupp hμ E hE hξq hξr horth hζq hζr coef hrel
          p0 hp0
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      have hrelν : ∀ u1 y1, u1 < q ^ b' → y1 < r ^ c →
          compQ q b' μ u1 y1 ≠ 0 →
          ∑ p' ∈ compEq q i E,
            compCq i q coef p' * (ζq ^ q) ^ (p'.1 * u1) * ζr ^ (p'.2 * y1) = 0 := by
        intro u1 y1 hu1 hy1 hμ1
        obtain ⟨-, t, ht, hμt⟩ := compQ_ne_zero hμ1
        have h := hrel (u1 + t * q ^ b') y1
          (Paqbr82A2.child_lt82A2 hq.pos hu1 ht) hy1 hμt
        have hgauge : (∑ p ∈ E.filter (fun p => p.1 % q = i),
              coef p * ζq ^ (p.1 * (u1 + t * q ^ b')) * ζr ^ (p.2 * y1))
            = ζq ^ (i * (u1 + t * q ^ b')) * ∑ p' ∈ compEq q i E,
              compCq i q coef p' * (ζq ^ q) ^ (p'.1 * u1) * ζr ^ (p'.2 * y1) :=
          sum_filter_q_gauge_true (ζr := ζr) hi hζq E coef u1 t y1
        have hfilterE : E.filter (fun p => p.1 % q = i) = E :=
          Finset.filter_true_of_mem hall
        rw [hfilterE, h] at hgauge
        have hζ0 : ζq ≠ 0 := hζq.ne_zero (pow_pos hq.pos _).ne'
        exact (mul_eq_zero.mp hgauge.symm).resolve_left (pow_ne_zero _ hζ0)
      have horthν : ∀ p' ∈ compEq q i E, ∀ p'' ∈ compEq q i E, p' ≠ p'' →
          moment2diff q r b' c (compQ q b' μ) (ξq ^ q) ξr
            p'.1 p''.1 p'.2 p''.2 = 0 := by
        intro p' hp' p'' hp'' hne
        obtain ⟨hpE, -, -⟩ := compEq_reconstruct hi hp'
        obtain ⟨hp''E, -, -⟩ := compEq_reconstruct hi hp''
        rw [moment2diff_compQ (i := i) hq.pos hξq]
        apply horth _ hpE _ hp''E
        intro h
        apply hne
        have h1 : (i + q * p'.1, p'.2).1 = (i + q * p''.1, p''.2).1 :=
          congrArg (Prod.fst : ℕ × ℕ → ℕ) h
        have h2 : (i + q * p'.1, p'.2).2 = (i + q * p''.1, p''.2).2 :=
          congrArg (Prod.snd : ℕ × ℕ → ℕ) h
        have h2' : p'.2 = p''.2 := h2
        have h3 : q * p'.1 = q * p''.1 := by omega
        exact Prod.ext (Nat.eq_of_mul_eq_mul_left hq.pos h3) h2'
      have hμ' : ∃ u y, u < q ^ b' ∧ y < r ^ c ∧ compQ q b' μ u y ≠ 0 := by
        obtain ⟨x0, y0, hx0, hy0, hμ0⟩ := hμ
        exact ⟨x0 % q ^ b', y0, Nat.mod_lt _ (pow_pos hq.pos b'), hy0,
          compQ_pos_of hq.pos hx0 hμ0⟩
      have hcomp := ihF b' c (by omega) (compQ q b' μ)
        (compQ_hsupp hsupp) hμ' (compEq q i E)
        (compEq_bounds hq.pos hE) (prim_pow_prime hq.pos hξq) hξr horthν
        (prim_pow_prime hq.pos hζq) hζr (compCq i q coef) hrelν
        (p0.1 / q, p0.2) (mem_compEq_of_mem hp0 (hall p0 hp0))
      have hp01 : p0.1 = i + q * (p0.1 / q) := by
        have h1 := Nat.mod_add_div p0.1 q
        rw [hall p0 hp0] at h1
        omega
      have hcoef : compCq i q coef (p0.1 / q, p0.2) = coef p0 := by
        unfold compCq
        congr 1
        exact Prod.ext hp01.symm rfl
      rw [hcoef] at hcomp
      exact hcomp


/-! ### Simultaneous induction and main theorems -/

theorem main82B2.{u} {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) :
    ∀ n b c, b + c = n →
      PrStmt.{u} q r b c ∧ PqStmt.{u} q r b c ∧ FStmt.{u} q r b c := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro b c hbc
    subst hbc
    have ihPr : ∀ b' c', b' + c' < b + c → PrStmt.{u} q r b' c' :=
      fun b' c' hlt => (ih (b' + c') hlt b' c' rfl).1
    have ihPq : ∀ b' c', b' + c' < b + c → PqStmt.{u} q r b' c' :=
      fun b' c' hlt => (ih (b' + c') hlt b' c' rfl).2.1
    have ihF : ∀ b' c', b' + c' < b + c → FStmt.{u} q r b' c' :=
      fun b' c' hlt => (ih (b' + c') hlt b' c' rfl).2.2
    exact ⟨pr_step hq hr hqr b c ihPr, pq_step hq hr hqr b c ihPq,
      f_step hq hr hqr b c ihPr ihPq ihF⟩

/-- **P_r(b,c) rLOW tag separation** (paper §2): cross-rLOW complex
orthogonality implies each rLOW component of any relation over any
field `K` with primitive roots (characteristic external automatically)
vanishes separately on the support. -/
theorem tag_separation_r82B2.{u} {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r) (b c : ℕ) (μ : ℕ → ℕ → ℕ)
    (hsupp : ∀ x y, q ^ b ≤ x ∨ r ^ c ≤ y → μ x y = 0)
    (hμ : ∃ x y, x < q ^ b ∧ y < r ^ c ∧ μ x y ≠ 0)
    (E : Finset (ℕ × ℕ)) (hE : ∀ p ∈ E, p.1 < q ^ b ∧ p.2 < r ^ c)
    {ξq ξr : ℂ} (hξq : IsPrimitiveRoot ξq (q ^ b))
    (hξr : IsPrimitiveRoot ξr (r ^ c))
    (hcross : ∀ p ∈ E, ∀ p' ∈ E, p.2 % r ≠ p'.2 % r →
      moment2diff q r b c μ ξq ξr p.1 p'.1 p.2 p'.2 = 0)
    {K : Type u} [Field K] {ζq ζr : K}
    (hζq : IsPrimitiveRoot ζq (q ^ b)) (hζr : IsPrimitiveRoot ζr (r ^ c))
    (coef : ℕ × ℕ → K)
    (hrel : ∀ x y, x < q ^ b → y < r ^ c → μ x y ≠ 0 →
      ∑ p ∈ E, coef p * ζq ^ (p.1 * x) * ζr ^ (p.2 * y) = 0) :
    ∀ (j x y : ℕ), x < q ^ b → y < r ^ c → μ x y ≠ 0 →
      ∑ p ∈ E.filter (fun p => p.2 % r = j),
        coef p * ζq ^ (p.1 * x) * ζr ^ (p.2 * y) = 0 :=
  (main82B2 hq hr hqr (b + c) b c rfl).1 μ hsupp hμ E hE hξq hξr hcross
    hζq hζr coef hrel

/-- **P_q(b,c) qLOW tag separation** (dual). -/
theorem tag_separation_q82B2.{u} {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r) (b c : ℕ) (μ : ℕ → ℕ → ℕ)
    (hsupp : ∀ x y, q ^ b ≤ x ∨ r ^ c ≤ y → μ x y = 0)
    (hμ : ∃ x y, x < q ^ b ∧ y < r ^ c ∧ μ x y ≠ 0)
    (E : Finset (ℕ × ℕ)) (hE : ∀ p ∈ E, p.1 < q ^ b ∧ p.2 < r ^ c)
    {ξq ξr : ℂ} (hξq : IsPrimitiveRoot ξq (q ^ b))
    (hξr : IsPrimitiveRoot ξr (r ^ c))
    (hcross : ∀ p ∈ E, ∀ p' ∈ E, p.1 % q ≠ p'.1 % q →
      moment2diff q r b c μ ξq ξr p.1 p'.1 p.2 p'.2 = 0)
    {K : Type u} [Field K] {ζq ζr : K}
    (hζq : IsPrimitiveRoot ζq (q ^ b)) (hζr : IsPrimitiveRoot ζr (r ^ c))
    (coef : ℕ × ℕ → K)
    (hrel : ∀ x y, x < q ^ b → y < r ^ c → μ x y ≠ 0 →
      ∑ p ∈ E, coef p * ζq ^ (p.1 * x) * ζr ^ (p.2 * y) = 0) :
    ∀ (i x y : ℕ), x < q ^ b → y < r ^ c → μ x y ≠ 0 →
      ∑ p ∈ E.filter (fun p => p.1 % q = i),
        coef p * ζq ^ (p.1 * x) * ζr ^ (p.2 * y) = 0 :=
  (main82B2 hq hr hqr (b + c) b c rfl).2.1 μ hsupp hμ E hE hξq hξr hcross
    hζq hζr coef hrel

/-- **F(b,c) two-primary weighted full rank** (paper §2): pairwise
complex-orthogonal frequencies have full row rank over any field `K`
with primitive `q^b`- and `r^c`-th roots, for all residue places
simultaneously. -/
theorem full_rank_F82B2.{u} {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r) (b c : ℕ) (μ : ℕ → ℕ → ℕ)
    (hsupp : ∀ x y, q ^ b ≤ x ∨ r ^ c ≤ y → μ x y = 0)
    (hμ : ∃ x y, x < q ^ b ∧ y < r ^ c ∧ μ x y ≠ 0)
    (E : Finset (ℕ × ℕ)) (hE : ∀ p ∈ E, p.1 < q ^ b ∧ p.2 < r ^ c)
    {ξq ξr : ℂ} (hξq : IsPrimitiveRoot ξq (q ^ b))
    (hξr : IsPrimitiveRoot ξr (r ^ c))
    (horth : ∀ p ∈ E, ∀ p' ∈ E, p ≠ p' →
      moment2diff q r b c μ ξq ξr p.1 p'.1 p.2 p'.2 = 0)
    {K : Type u} [Field K] {ζq ζr : K}
    (hζq : IsPrimitiveRoot ζq (q ^ b)) (hζr : IsPrimitiveRoot ζr (r ^ c))
    (coef : ℕ × ℕ → K)
    (hrel : ∀ x y, x < q ^ b → y < r ^ c → μ x y ≠ 0 →
      ∑ p ∈ E, coef p * ζq ^ (p.1 * x) * ζr ^ (p.2 * y) = 0) :
    ∀ p ∈ E, coef p = 0 :=
  (main82B2 hq hr hqr (b + c) b c rfl).2.2 μ hsupp hμ E hE hξq hξr horth
    hζq hζr coef hrel

/-- Full rank in `LinearIndependent` row form. -/
theorem linearIndependent_rows82B2.{u} {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r) (b c : ℕ) (μ : ℕ → ℕ → ℕ)
    (hsupp : ∀ x y, q ^ b ≤ x ∨ r ^ c ≤ y → μ x y = 0)
    (hμ : ∃ x y, x < q ^ b ∧ y < r ^ c ∧ μ x y ≠ 0)
    (E : Finset (ℕ × ℕ)) (hE : ∀ p ∈ E, p.1 < q ^ b ∧ p.2 < r ^ c)
    {ξq ξr : ℂ} (hξq : IsPrimitiveRoot ξq (q ^ b))
    (hξr : IsPrimitiveRoot ξr (r ^ c))
    (horth : ∀ p ∈ E, ∀ p' ∈ E, p ≠ p' →
      moment2diff q r b c μ ξq ξr p.1 p'.1 p.2 p'.2 = 0)
    {K : Type u} [Field K] {ζq ζr : K}
    (hζq : IsPrimitiveRoot ζq (q ^ b)) (hζr : IsPrimitiveRoot ζr (r ^ c)) :
    LinearIndependent K
      (fun p : E =>
        fun xy : {xy : ℕ × ℕ // xy.1 < q ^ b ∧ xy.2 < r ^ c ∧ μ xy.1 xy.2 ≠ 0} =>
          ζq ^ (p.1.1 * xy.1.1) * ζr ^ (p.1.2 * xy.1.2)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg p0
  have hrel : ∀ x y, x < q ^ b → y < r ^ c → μ x y ≠ 0 →
      ∑ p ∈ E, (if h : p ∈ E then g ⟨p, h⟩ else 0)
        * ζq ^ (p.1 * x) * ζr ^ (p.2 * y) = 0 := by
    intro x y hx hy hμxy
    have hg' := congrFun hg ⟨(x, y), hx, hy, hμxy⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at hg'
    have h2 : (∑ p : E, g p * (ζq ^ (p.1.1 * x) * ζr ^ (p.1.2 * y)))
        = ∑ p ∈ E, (if h : p ∈ E then g ⟨p, h⟩ else 0)
          * ζq ^ (p.1 * x) * ζr ^ (p.2 * y) := by
      rw [← Finset.sum_attach E
        (fun p => (if h : p ∈ E then g ⟨p, h⟩ else 0)
          * ζq ^ (p.1 * x) * ζr ^ (p.2 * y))]
      apply Finset.sum_congr rfl
      intro p _
      rw [dite_eq_left p.2]
      ring
    rw [← h2]
    exact hg'
  have h := full_rank_F82B2 hq hr hqr b c μ hsupp hμ E hE hξq hξr horth
    hζq hζr (fun p => if h : p ∈ E then g ⟨p, h⟩ else 0) hrel p0.1 p0.2
  rw [dite_eq_left p0.2] at h
  exact h

/-- Regression: `q = 2, r = 3, b = c = 1`, `μ ≡ 1` on the box,
`E = {(0,0), (1,1)}`, truly calling all three main theorems. -/
theorem regression82B2 (ξr : ℂ) (hξr : IsPrimitiveRoot ξr 3) :
    (∀ coef : ℕ × ℕ → ℂ,
      (∀ x y, x < 2 ^ 1 → y < 3 ^ 1 →
        (fun x y => if x < 2 ∧ y < 3 then 1 else 0) x y ≠ 0 →
        ∑ p ∈ ({(0, 0), (1, 1)} : Finset (ℕ × ℕ)),
          coef p * (-1 : ℂ) ^ (p.1 * x) * ξr ^ (p.2 * y) = 0) →
      coef (0, 0) = 0 ∧ coef (1, 1) = 0)
    ∧ (∀ coef : ℕ × ℕ → ℂ,
      (∀ x y, x < 2 ^ 1 → y < 3 ^ 1 →
        (fun x y => if x < 2 ∧ y < 3 then 1 else 0) x y ≠ 0 →
        ∑ p ∈ ({(0, 0), (1, 1)} : Finset (ℕ × ℕ)),
          coef p * (-1 : ℂ) ^ (p.1 * x) * ξr ^ (p.2 * y) = 0) →
      ∀ x y, x < 2 ^ 1 → y < 3 ^ 1 →
        (fun x y => if x < 2 ∧ y < 3 then 1 else 0) x y ≠ 0 →
        ∑ p ∈ ({(0, 0), (1, 1)} : Finset (ℕ × ℕ)).filter
            (fun p => p.2 % 3 = 1),
          coef p * (-1 : ℂ) ^ (p.1 * x) * ξr ^ (p.2 * y) = 0)
    ∧ (∀ coef : ℕ × ℕ → ℂ,
      (∀ x y, x < 2 ^ 1 → y < 3 ^ 1 →
        (fun x y => if x < 2 ∧ y < 3 then 1 else 0) x y ≠ 0 →
        ∑ p ∈ ({(0, 0), (1, 1)} : Finset (ℕ × ℕ)),
          coef p * (-1 : ℂ) ^ (p.1 * x) * ξr ^ (p.2 * y) = 0) →
      ∀ x y, x < 2 ^ 1 → y < 3 ^ 1 →
        (fun x y => if x < 2 ∧ y < 3 then 1 else 0) x y ≠ 0 →
        ∑ p ∈ ({(0, 0), (1, 1)} : Finset (ℕ × ℕ)).filter
            (fun p => p.1 % 2 = 1),
          coef p * (-1 : ℂ) ^ (p.1 * x) * ξr ^ (p.2 * y) = 0) := by
  have hξq : IsPrimitiveRoot (-1 : ℂ) (2 ^ 1) := by
    rw [pow_one]
    exact IsPrimitiveRoot.neg_one 0 (by norm_num)
  have hξr' : IsPrimitiveRoot ξr (3 ^ 1) := by
    rw [pow_one]
    exact hξr
  have hsupp : ∀ x y, 2 ^ 1 ≤ x ∨ 3 ^ 1 ≤ y →
      (fun x y => if x < 2 ∧ y < 3 then 1 else 0) x y = 0 := by
    intro x y h
    show (if x < 2 ∧ y < 3 then 1 else 0) = 0
    rw [ite_eq_right]
    intro hxy
    rcases h with h | h <;> omega
  have hμ : ∃ x y, x < 2 ^ 1 ∧ y < 3 ^ 1
      ∧ (fun x y => if x < 2 ∧ y < 3 then 1 else 0) x y ≠ 0 :=
    ⟨0, 0, by norm_num, by norm_num, by norm_num⟩
  have hE : ∀ p ∈ ({(0, 0), (1, 1)} : Finset (ℕ × ℕ)),
      p.1 < 2 ^ 1 ∧ p.2 < 3 ^ 1 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> norm_num
  have hmom : ∀ p ∈ ({(0, 0), (1, 1)} : Finset (ℕ × ℕ)),
      ∀ p' ∈ ({(0, 0), (1, 1)} : Finset (ℕ × ℕ)), p ≠ p' →
      moment2diff 2 3 1 1 (fun x y => if x < 2 ∧ y < 3 then 1 else 0)
        (-1) ξr p.1 p'.1 p.2 p'.2 = 0 := by
    intro p hp p' hp' hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hp'
    rcases hp with rfl | rfl <;> rcases hp' with rfl | rfl
    · exact absurd rfl hne
    · unfold moment2diff
      norm_num [Finset.sum_range_succ]
      ring
    · unfold moment2diff
      norm_num [Finset.sum_range_succ]
      ring
    · exact absurd rfl hne
  refine ⟨?_, ?_, ?_⟩
  · intro coef hrel
    have h := full_rank_F82B2 Nat.prime_two (by norm_num) (by norm_num) 1 1
      _ hsupp hμ _ hE hξq hξr' hmom hξq hξr' coef hrel
    exact ⟨h (0, 0) (by simp), h (1, 1) (by simp)⟩
  · intro coef hrel x y hx hy hμxy
    exact tag_separation_r82B2 Nat.prime_two (by norm_num) (by norm_num) 1 1
      _ hsupp hμ _ hE hξq hξr'
      (fun p hp p' hp' hne => hmom p hp p' hp' (fun h => hne (by rw [h])))
      hξq hξr' coef hrel 1 x y hx hy hμxy
  · intro coef hrel x y hx hy hμxy
    exact tag_separation_q82B2 Nat.prime_two (by norm_num) (by norm_num) 1 1
      _ hsupp hμ _ hE hξq hξr'
      (fun p hp p' hp' hne => hmom p hp p' hp' (fun h => hne (by rw [h])))
      hξq hξr' coef hrel 1 x y hx hy hμxy

#print axioms main82B2
#print axioms tag_separation_r82B2
#print axioms tag_separation_q82B2
#print axioms full_rank_F82B2
#print axioms linearIndependent_rows82B2
#print axioms regression82B2


end Paqbr82B2
