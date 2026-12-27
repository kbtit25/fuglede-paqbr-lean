module

public import Mathlib
public import PaqBRC.PaqbrBatch90B1

@[expose] public section

namespace Paqbr91A2

open Finset Matrix Polynomial
open Paqbr87B2 Paqbr88B2 Paqbr89B2 Paqbr90B1

attribute [local instance] Classical.propDecidable

/-!
# Batch91 A2: Song–Wang Lemma 2.5 FIXED ROW, full assembly
(arXiv:2611.38476v1, §2.4 Lemma 2.5; batch91 dispatch §A)

The one-step q-adic descent (coefficient separation in the
relative cyclotomic extension, A1's line) is consumed here as a
literal `∀`-hypothesis `hstep` in the statement of
`lemma25_fixed_row91` — no supply `Prop` is defined.  Once A1
delivers the one-step descent, the integration line feeds it
into `hstep` verbatim; nothing else in this file is conditional.

Assembly: for the target index `ξ₀` with residue
`r = (z ξ₀ mod q^k).toNat`, restrict the fixed row
`v ξ = A · η₀^(a₀·r_ξ) · b_ξ` (with `b_ξ = aeval θ (f ξ)`
depending only on `r_ξ`) successively to the classes
`{z ≡ r (mod q^j)}`, `j = 0, …, k`, via `hstep`.  At level `j`
the restriction has the one-step shape with
`A' = A·η₀^(a₀·(r mod q^j))`, `η = η₀^(q^j)` (primitive
`q^(e+k-j)`-th root), and `b'` chosen (via choice on the
quotient digit `t`) to depend only on `t` and to be
`aeval θ` of a polynomial depending only on `t`, agreeing with
`b` on the class.  At `j = k` the restriction is the constant
`C = A·η₀^(a₀·r)·b_{ξ₀} ≠ 0` times the fibre indicator, and
evaluating the fixed equation at `ξ₀` (all fibre entries of
`P` equal `σ = total87B2 (q^k) w`) gives the saturation
`(cnt87B2 z (q^k) r : ℚ) · σ = 1`.  The case `k = 0` is
covered by the same induction (no step is taken).

Corollary `lemma25_RdSupp91`: saturation plus
`σ ∈ InLocal83C1 p d` gives `RdSupp88 p d ζ z (q^k) w` via
89B2 `lemma24_RdSupp89` (Lemma 2.4), with `hstep` the only
residual input.
-/

/-- Residue splitting: if `ξ` lies in the class `c` modulo
`q^j` (`j ≤ k`, `c < q^j`), then its residue modulo `q^k` is
`c + q^j · t` where `t` is the quotient digit
`((z_ξ - c)/q^j mod q^(k-j)).toNat`. -/
theorem res_split91 {I : Type*} {q j k : ℕ} (hq : q.Prime)
    (hjk : j ≤ k) (z : I → ℤ) {c : ℕ} (hc : c < q ^ j) {ξ : I}
    (hξ : (z ξ % ((q ^ j : ℕ) : ℤ)).toNat = c) :
    (z ξ % ((q ^ k : ℕ) : ℤ)).toNat
      = c + q ^ j
        * (((z ξ - (c : ℤ)) / ((q ^ j : ℕ) : ℤ))
            % ((q ^ (k - j) : ℕ) : ℤ)).toNat := by
  set m := q ^ j with hm
  set M := q ^ (k - j) with hM
  have hmpos : 0 < m := pow_pos hq.pos _
  have hMpos : 0 < M := pow_pos hq.pos _
  have hmk : q ^ k = m * M := by
    rw [hm, hM, ← pow_add, Nat.add_sub_cancel' hjk]
  have hmne : ((m : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hmpos.ne'
  have hMne : ((M : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hMpos.ne'
  -- `z ξ % m = c` as integers.
  have hzmod : z ξ % ((m : ℕ) : ℤ) = (c : ℤ) := by
    have h1 : ((z ξ % ((m : ℕ) : ℤ)).toNat : ℤ)
        = z ξ % ((m : ℕ) : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hmne)
    rw [hξ] at h1
    exact h1.symm
  -- Write `z ξ = m * s + c` with `s = z ξ / m`.
  set s := z ξ / ((m : ℕ) : ℤ) with hs
  have hzdecomp : z ξ = ((m : ℕ) : ℤ) * s + (c : ℤ) := by
    have h := Int.ediv_mul_add_emod (z ξ) ((m : ℕ) : ℤ)
    rw [hzmod] at h
    linear_combination -h
  have hquot : (z ξ - (c : ℤ)) / ((m : ℕ) : ℤ) = s := by
    have h1 : z ξ - (c : ℤ) = ((m : ℕ) : ℤ) * s := by
      linear_combination hzdecomp
    rw [h1]
    exact Int.mul_ediv_cancel_left s hmne
  -- The digit `t`, with `s = M * (s / M) + t`, `t < M`.
  set t := (s % ((M : ℕ) : ℤ)).toNat with ht
  have htcast : ((t : ℕ) : ℤ) = s % ((M : ℕ) : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hMne)
  have htM : t < M := by
    have hlt : s % ((M : ℕ) : ℤ) < ((M : ℕ) : ℤ) :=
      Int.emod_lt_of_pos _ (by exact_mod_cast hMpos)
    rw [← htcast] at hlt
    exact_mod_cast hlt
  have hsdecomp : s = ((M : ℕ) : ℤ) * (s / ((M : ℕ) : ℤ))
      + ((t : ℕ) : ℤ) := by
    have h := Int.ediv_mul_add_emod s ((M : ℕ) : ℤ)
    rw [← htcast] at h
    linear_combination -h
  -- Hence `z ξ = (c + m * t) + (m * M) * (s / M)`.
  have hzfull : z ξ
      = ((c + m * t : ℕ) : ℤ)
        + ((m * M : ℕ) : ℤ) * (s / ((M : ℕ) : ℤ)) := by
    push_cast
    linear_combination hzdecomp + ((m : ℕ) : ℤ) * hsdecomp
  have hbound : c + m * t < m * M := by
    calc c + m * t < m + m * t := by omega
      _ = m * (t + 1) := by ring
      _ ≤ m * M := Nat.mul_le_mul_left m htM
  have hzmodk : z ξ % ((q ^ k : ℕ) : ℤ)
      = ((c + m * t : ℕ) : ℤ) := by
    rw [hmk, hzfull, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by positivity)
      (by exact_mod_cast hbound)
  rw [hzmodk, Int.toNat_natCast, hquot]

/-- **Fibre saturation from a fixed constant fibre row**
(Lemma 2.5 final step): if `u` is the constant `C ≠ 0` on the
fibre class `{z ≡ r (mod q^k)}` and `0` elsewhere, and
`u P = u` for the actual weighted projection
`P = proj87B2 ζ z (q^k) w` with `ζ` a primitive `q^k`-th
root, then `(cnt87B2 z (q^k) r : ℚ) · total87B2 (q^k) w = 1`.
No projection/idempotence hypothesis is needed: evaluate at a
fibre index, where every fibre entry of `P` equals `σ`. -/
theorem saturated_of_fixed_const_fibre91 {I : Type*} [Fintype I]
    [DecidableEq I] {q k : ℕ} (hq : q.Prime)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (q ^ k)) (_hζ0 : ζ ≠ 0)
    (z : I → ℤ) (w : ℕ → ℚ) {r : ℕ} (_hr : r < q ^ k)
    {C : ℂ} (hC : C ≠ 0) {u : I → ℂ}
    (hu : ∀ ξ : I, u ξ
      = if (z ξ % ((q ^ k : ℕ) : ℤ)).toNat = r then C else 0)
    (hfix : Matrix.vecMul u (proj87B2 ζ z (q ^ k) w) = u)
    {η : I} (hη : (z η % ((q ^ k : ℕ) : ℤ)).toNat = r) :
    (cnt87B2 z (q ^ k) r : ℚ) * total87B2 (q ^ k) w = 1 := by
  have hpos : 0 < q ^ k := pow_pos hq.pos _
  have hζk : ζ ^ ((q ^ k : ℕ) : ℤ) = 1 := by
    rw [zpow_natCast]; exact hζ.pow_eq_one
  -- Every fibre index satisfies `z ξ = r + q^k * (z ξ / q^k)`.
  have hdecomp : ∀ ξ : I,
      (z ξ % ((q ^ k : ℕ) : ℤ)).toNat = r →
      z ξ = (r : ℤ) + ((q ^ k : ℕ) : ℤ)
        * (z ξ / ((q ^ k : ℕ) : ℤ)) := by
    intro ξ hξ
    have hne : ((q ^ k : ℕ) : ℤ) ≠ 0 := by
      exact_mod_cast hpos.ne'
    have hzmod : z ξ % ((q ^ k : ℕ) : ℤ) = (r : ℤ) := by
      have h1 : ((z ξ % ((q ^ k : ℕ) : ℤ)).toNat : ℤ)
          = z ξ % ((q ^ k : ℕ) : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ hne)
      rw [hξ] at h1
      exact h1.symm
    have h := Int.ediv_mul_add_emod (z ξ) ((q ^ k : ℕ) : ℤ)
    rw [hzmod] at h
    linear_combination -h
  obtain ⟨kη, hkη⟩ : ∃ t : ℤ, z η = (r : ℤ)
      + ((q ^ k : ℕ) : ℤ) * t :=
    ⟨_, hdecomp η hη⟩
  -- Fibre entries of `P` equal `σ`.
  have hentry : ∀ ξ : I,
      (z ξ % ((q ^ k : ℕ) : ℤ)).toNat = r →
      proj87B2 ζ z (q ^ k) w ξ η
        = (total87B2 (q ^ k) w : ℂ) := by
    intro ξ hξ
    obtain ⟨kξ, hkξ⟩ : ∃ t : ℤ, z ξ = (r : ℤ)
        + ((q ^ k : ℕ) : ℤ) * t :=
      ⟨_, hdecomp ξ hξ⟩
    rw [proj87B2_apply, total87B2, Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    have hexp : (x : ℤ) * (z η - z ξ)
        = ((q ^ k : ℕ) : ℤ) * ((x : ℤ) * (kη - kξ)) := by
      rw [hkη, hkξ]; ring
    rw [hexp, _root_.zpow_mul, hζk, _root_.one_zpow, mul_one]
  -- Evaluate the fixed equation at `η`.
  have hsum := restrict_fixed87B2
    (J := J90 z (q ^ k) r) (v := u)
    (P := proj87B2 ζ z (q ^ k) w)
    (fun ξ hξ => by
      simp only [mem_J90] at hξ
      rw [hu ξ]
      by_cases hcond : (z ξ % ((q ^ k : ℕ) : ℤ)).toNat = r
      · exact absurd hcond hξ
      · exact ite_eq_right (hcond))
    hfix (by rw [mem_J90]; exact hη)
  have hterm : ∀ ξ ∈ J90 z (q ^ k) r,
      u ξ * proj87B2 ζ z (q ^ k) w ξ η
        = C * (total87B2 (q ^ k) w : ℂ) := by
    intro ξ hξ
    rw [mem_J90] at hξ
    rw [hu ξ, hentry ξ hξ, ite_eq_left (hξ)]
  have huη : u η = C := by
    rw [hu η, ite_eq_left (hη)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const,
    nsmul_eq_mul, huη] at hsum
  -- Cancel `C ≠ 0`.
  have hcomplex : ((cnt87B2 z (q ^ k) r : ℕ) : ℂ)
      * (total87B2 (q ^ k) w : ℂ) = 1 := by
    rw [← card_J90]
    have h : C * (((J90 z (q ^ k) r).card : ℂ)
          * (total87B2 (q ^ k) w : ℂ))
        = C * 1 := by
      linear_combination hsum
    exact mul_left_cancel₀ hC h
  have hcast : (((cnt87B2 z (q ^ k) r : ℚ)
        * total87B2 (q ^ k) w : ℚ) : ℂ) = ((1 : ℚ) : ℂ) := by
    push_cast
    exact hcomplex
  exact_mod_cast hcast

/-- **Lemma 2.5 FIXED ROW, full assembly** (Song–Wang
arXiv:2611.38476v1 §2.4, batch91 dispatch §A).

`P = proj87B2 ζ z (q^k) w` with `ζ` primitive `q^k`-th root,
`η₀` primitive `q^(e+k)`-th root (`e ≥ 1`), `θ = η₀^(q^k)`
primitive `q^e`-th root, `q ∤ a₀`, and the row
`v ξ = A · η₀^(a₀·r_ξ) · b_ξ`, `r_ξ = (z_ξ mod q^k).toNat`,
`b_ξ = aeval θ (f ξ)` depending only on `r_ξ`, `A ≠ 0`, is
fixed by `P`.  Then every occurring residue with `b_ξ ≠ 0` is
saturated: `(cnt87B2 z (q^k) r_ξ : ℚ) · total87B2 (q^k) w = 1`.

The one-step descent is the literal hypothesis `hstep`
(A1's delivery, to be fed in by the integration line; no
supply `Prop` is introduced): for `j < k`, `c < q^j`, any row
`u` supported on `{z ≡ c (mod q^j)}` of the form
`u ξ = A' · η^(a₀·t_ξ) · b'_ξ` there, with `η` a primitive
`q^(e+k-j)`-th root, `t_ξ = ((z_ξ-c)/q^j mod q^(k-j)).toNat`,
`b'_ξ = aeval θ (f' ξ)` and `b'` depending only on `t_ξ`, if
`u` is fixed by `P` then so is its restriction to each child
class `{z ≡ c + d·q^j (mod q^(j+1))}`, `d < q`.

The hypotheses `ha0`, `hθ`, `hθeq`, `hw` are part of the
Lemma 2.5 setup consumed by the one-step descent (A1); the
assembly itself does not use them. -/
theorem lemma25_fixed_row91 {I : Type*} [Fintype I]
    [DecidableEq I] {q e k : ℕ} (hq : q.Prime) (he : 1 ≤ e)
    {a0 : ℤ} (_ha0 : ¬ (q : ℤ) ∣ a0)
    (z : I → ℤ) (w : ℕ → ℚ) (_hw : ∀ x, 0 ≤ w x)
    {ζ η0 θ : ℂ} (hζ : IsPrimitiveRoot ζ (q ^ k))
    (hη0 : IsPrimitiveRoot η0 (q ^ (e + k)))
    (_hθ : IsPrimitiveRoot θ (q ^ e))
    (_hθeq : θ = η0 ^ (q ^ k))
    (f : I → ℚ[X]) (A : ℂ) (hA : A ≠ 0)
    (hbdep : ∀ ξ η : I,
      (z ξ % ((q ^ k : ℕ) : ℤ)).toNat
        = (z η % ((q ^ k : ℕ) : ℤ)).toNat →
      aeval θ (f ξ) = aeval θ (f η))
    (hfix : Matrix.vecMul
        (fun ξ => A
          * η0 ^ (a0 * ((z ξ % ((q ^ k : ℕ) : ℤ)).toNat : ℤ))
          * aeval θ (f ξ))
        (proj87B2 ζ z (q ^ k) w)
      = fun ξ => A
          * η0 ^ (a0 * ((z ξ % ((q ^ k : ℕ) : ℤ)).toNat : ℤ))
          * aeval θ (f ξ))
    (hstep : ∀ j : ℕ, j < k → ∀ c : ℕ, c < q ^ j →
      ∀ (A' : ℂ) (η : ℂ),
        IsPrimitiveRoot η (q ^ (e + k - j)) →
      ∀ (f' : I → ℚ[X]) (b' : I → ℂ),
        (∀ ξ : I, b' ξ = aeval θ (f' ξ)) →
        (∀ ξ η' : I,
          (((z ξ - (c : ℤ)) / ((q ^ j : ℕ) : ℤ))
              % ((q ^ (k - j) : ℕ) : ℤ)).toNat
            = (((z η' - (c : ℤ)) / ((q ^ j : ℕ) : ℤ))
                % ((q ^ (k - j) : ℕ) : ℤ)).toNat →
          b' ξ = b' η') →
      ∀ u : I → ℂ,
        (∀ ξ : I, u ξ
          = if (z ξ % ((q ^ j : ℕ) : ℤ)).toNat = c
            then A'
              * η ^ (a0
                * ((((z ξ - (c : ℤ)) / ((q ^ j : ℕ) : ℤ))
                    % ((q ^ (k - j) : ℕ) : ℤ)).toNat : ℤ))
              * b' ξ
            else 0) →
        Matrix.vecMul u (proj87B2 ζ z (q ^ k) w) = u →
        ∀ d : ℕ, d < q →
          Matrix.vecMul
              (fun ξ => if (z ξ % ((q ^ (j + 1) : ℕ) : ℤ)).toNat
                  = c + d * q ^ j
                then u ξ else 0)
              (proj87B2 ζ z (q ^ k) w)
            = fun ξ => if (z ξ % ((q ^ (j + 1) : ℕ) : ℤ)).toNat
                  = c + d * q ^ j
                then u ξ else 0) :
    ∀ ξ : I, aeval θ (f ξ) ≠ 0 →
      (cnt87B2 z (q ^ k)
          ((z ξ % ((q ^ k : ℕ) : ℤ)).toNat) : ℚ)
        * total87B2 (q ^ k) w = 1 := by
  intro ξ0 hb0
  set r := (z ξ0 % ((q ^ k : ℕ) : ℤ)).toNat with hrdef
  have hqkpos : 0 < q ^ k := pow_pos hq.pos k
  have hr : r < q ^ k := by
    have h1 : z ξ0 % ((q ^ k : ℕ) : ℤ) < ((q ^ k : ℕ) : ℤ) :=
      Int.emod_lt_of_pos _ (by exact_mod_cast hqkpos)
    have h2 : ((r : ℕ) : ℤ) = z ξ0 % ((q ^ k : ℕ) : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _
        (by exact_mod_cast hqkpos.ne'))
    have h3 : ((r : ℕ) : ℤ) < ((q ^ k : ℕ) : ℤ) := by
      rw [h2]; exact h1
    exact_mod_cast h3
  have hη0ne : η0 ≠ 0 := by
    intro h
    have h1 := hη0.pow_eq_one
    rw [h] at h1
    simp [zero_pow (pow_pos hq.pos (e + k)).ne'] at h1
  have hζne : ζ ≠ 0 := by
    intro h
    have h1 := hζ.pow_eq_one
    rw [h] at h1
    by_cases hk0 : k = 0
    · subst hk0
      simp at hζ
      rw [h] at hζ
      exact one_ne_zero hζ.symm
    · simp [zero_pow (pow_pos hq.pos k).ne'] at h1
  set v : I → ℂ := fun ξ => A
    * η0 ^ (a0 * ((z ξ % ((q ^ k : ℕ) : ℤ)).toNat : ℤ))
    * aeval θ (f ξ) with hvdef
  -- Successive restrictions to `{z ≡ r (mod q^j)}` are fixed.
  have hRfix : ∀ j : ℕ, j ≤ k →
      Matrix.vecMul
          (fun ξ => if (z ξ % ((q ^ j : ℕ) : ℤ)).toNat
              = r % q ^ j then v ξ else 0)
          (proj87B2 ζ z (q ^ k) w)
        = fun ξ => if (z ξ % ((q ^ j : ℕ) : ℤ)).toNat
            = r % q ^ j then v ξ else 0 := by
    intro j
    induction j with
    | zero =>
      intro _
      have hrow : (fun ξ => if (z ξ % ((q ^ 0 : ℕ) : ℤ)).toNat
            = r % q ^ 0 then v ξ else 0) = v := by
        funext ξ
        show (if (z ξ % ((q ^ 0 : ℕ) : ℤ)).toNat = r % q ^ 0
            then v ξ else 0) = v ξ
        rw [ite_eq_left (by simp [Nat.mod_one])]
      rw [hrow]
      exact hfix
    | succ j ih =>
      intro hjk1
      have hjk : j < k := by omega
      have ih' := ih (by omega)
      set c := r % q ^ j with hcdef
      have hc : c < q ^ j := Nat.mod_lt _ (pow_pos hq.pos j)
      set d := (r % q ^ (j + 1)) / q ^ j with hddef
      have hd : d < q := by
        rw [hddef, Nat.div_lt_iff_lt_mul (pow_pos hq.pos j)]
        calc r % q ^ (j + 1) < q ^ (j + 1) :=
              Nat.mod_lt _ (pow_pos hq.pos _)
          _ = q * q ^ j := by rw [pow_succ']
      have hcnext : r % q ^ (j + 1) = c + d * q ^ j := by
        have h1 := Nat.mod_add_div (r % q ^ (j + 1)) (q ^ j)
        have h2 : (r % q ^ (j + 1)) % q ^ j = c :=
          Nat.mod_mod_of_dvd r (pow_dvd_pow q (by omega))
        linear_combination -h1 + h2
      -- The quotient digit and the chosen `b'`, `f'`.
      set t : I → ℕ := fun ξ =>
        (((z ξ - (c : ℤ)) / ((q ^ j : ℕ) : ℤ))
          % ((q ^ (k - j) : ℕ) : ℤ)).toNat with htdef
      set gf : ℕ → ℚ[X] := fun s =>
        if h : ∃ η : I, (z η % ((q ^ j : ℕ) : ℤ)).toNat = c
            ∧ t η = s
        then f h.choose else 0 with hgfdef
      set f' : I → ℚ[X] := fun ξ => gf (t ξ) with hf'def
      set b' : I → ℂ := fun ξ => aeval θ (gf (t ξ)) with hb'def
      have hb'aeval : ∀ ξ : I, b' ξ = aeval θ (f' ξ) :=
        fun _ => rfl
      have hb'dep : ∀ ξ η' : I,
          (((z ξ - (c : ℤ)) / ((q ^ j : ℕ) : ℤ))
              % ((q ^ (k - j) : ℕ) : ℤ)).toNat
            = (((z η' - (c : ℤ)) / ((q ^ j : ℕ) : ℤ))
                % ((q ^ (k - j) : ℕ) : ℤ)).toNat →
          b' ξ = b' η' := by
        intro ξ η' h
        have hteq : t ξ = t η' := h
        show aeval θ (gf (t ξ)) = aeval θ (gf (t η'))
        rw [hteq]
      have hηprim : IsPrimitiveRoot (η0 ^ (q ^ j))
          (q ^ (e + k - j)) := by
        refine ⟨?_, ?_⟩
        · rw [← pow_mul, ← pow_add,
            show j + (e + k - j) = e + k by omega]
          exact hη0.pow_eq_one
        · intro l hl
          have hl' : η0 ^ (q ^ j * l) = 1 := by
            rw [pow_mul]; exact hl
          have hdvd := hη0.dvd_of_pow_eq_one _ hl'
          have hsplit : q ^ (e + k) = q ^ j * q ^ (e + k - j) := by
            rw [← pow_add, show j + (e + k - j) = e + k by omega]
          rw [hsplit] at hdvd
          exact (Nat.mul_dvd_mul_iff_left
            (pow_pos hq.pos j)).mp hdvd
      -- The level-`j` restriction has the one-step shape.
      have hRform : ∀ ξ : I,
          (fun ξ => if (z ξ % ((q ^ j : ℕ) : ℤ)).toNat = c
              then v ξ else 0) ξ
            = if (z ξ % ((q ^ j : ℕ) : ℤ)).toNat = c
              then (A * η0 ^ (a0 * (c : ℤ)))
                * (η0 ^ (q ^ j)) ^ (a0
                  * ((((z ξ - (c : ℤ)) / ((q ^ j : ℕ) : ℤ))
                      % ((q ^ (k - j) : ℕ) : ℤ)).toNat : ℤ))
                * b' ξ
              else 0 := by
        intro ξ
        dsimp only
        by_cases hξ : (z ξ % ((q ^ j : ℕ) : ℤ)).toNat = c
        · rw [ite_eq_left (hξ),
            ite_eq_left (hξ)]
          have hex : ∃ η : I,
              (z η % ((q ^ j : ℕ) : ℤ)).toNat = c ∧ t η = t ξ :=
            ⟨ξ, hξ, rfl⟩
          have hgf : gf (t ξ) = f hex.choose := dite_eq_left hex
          obtain ⟨hchoose_class, hchoose_t⟩ := hex.choose_spec
          have hrchoose :
              (z hex.choose % ((q ^ k : ℕ) : ℤ)).toNat
                = (z ξ % ((q ^ k : ℕ) : ℤ)).toNat := by
            rw [res_split91 hq (by omega) z hc hchoose_class,
              res_split91 hq (by omega) z hc hξ]
            show c + q ^ j * t hex.choose = c + q ^ j * t ξ
            rw [hchoose_t]
          have hb'eq : b' ξ = aeval θ (f ξ) := by
            show aeval θ (gf (t ξ)) = aeval θ (f ξ)
            rw [hgf]
            exact hbdep _ _ hrchoose
          have hrξ : (z ξ % ((q ^ k : ℕ) : ℤ)).toNat
              = c + q ^ j * t ξ :=
            res_split91 hq (by omega) z hc hξ
          show A
              * η0 ^ (a0
                * ((z ξ % ((q ^ k : ℕ) : ℤ)).toNat : ℤ))
              * aeval θ (f ξ)
            = (A * η0 ^ (a0 * (c : ℤ)))
              * (η0 ^ (q ^ j)) ^ (a0 * ((t ξ : ℕ) : ℤ))
              * b' ξ
          rw [hb'eq, hrξ]
          have hexp : η0 ^ (a0 * (((c + q ^ j * t ξ : ℕ)) : ℤ))
              = η0 ^ (a0 * (c : ℤ))
                * (η0 ^ (q ^ j)) ^ (a0 * ((t ξ : ℕ) : ℤ)) := by
            rw [← zpow_natCast η0 (q ^ j), ← _root_.zpow_mul,
              ← zpow_add₀ hη0ne]
            congr 1
            push_cast
            ring
          rw [hexp]
          ring
        · rw [ite_eq_right (hξ),
            ite_eq_right (hξ)]
      have hstepped := hstep j hjk c hc
        (A * η0 ^ (a0 * (c : ℤ))) (η0 ^ (q ^ j)) hηprim
        f' b' hb'aeval hb'dep
        (fun ξ => if (z ξ % ((q ^ j : ℕ) : ℤ)).toNat = c
          then v ξ else 0)
        hRform ih' d hd
      -- Identify the child restriction with level `j + 1`.
      have hrow : (fun ξ =>
            if (z ξ % ((q ^ (j + 1) : ℕ) : ℤ)).toNat
                = c + d * q ^ j
              then (fun ξ =>
                if (z ξ % ((q ^ j : ℕ) : ℤ)).toNat = c
                then v ξ else 0) ξ
              else 0)
          = fun ξ => if (z ξ % ((q ^ (j + 1) : ℕ) : ℤ)).toNat
              = r % q ^ (j + 1) then v ξ else 0 := by
        funext ξ
        dsimp only
        by_cases hξ : (z ξ % ((q ^ (j + 1) : ℕ) : ℤ)).toNat
            = r % q ^ (j + 1)
        · have hξj : (z ξ % ((q ^ j : ℕ) : ℤ)).toNat = c := by
            have hred := res_mod_mul90 (z := z ξ) hq.pos
              (pow_pos hq.pos j)
            rw [← pow_succ'] at hred
            rw [hξ] at hred
            rw [← hred]
            exact Nat.mod_mod_of_dvd r
              (pow_dvd_pow q (by omega))
          rw [ite_eq_left ((by
                rw [hξ]; exact hcnext)),
            ite_eq_left (hξj),
            ite_eq_left (hξ)]
        · have hξ' : ¬ (z ξ % ((q ^ (j + 1) : ℕ) : ℤ)).toNat
              = c + d * q ^ j := by
            rw [← hcnext]; exact hξ
          rw [ite_eq_right (hξ'),
            ite_eq_right (hξ)]
      rw [hrow] at hstepped
      exact hstepped
  -- Level `k`: constant fibre row, hence saturation.
  have hfinal := hRfix k le_rfl
  refine saturated_of_fixed_const_fibre91 hq hζ hζne z w hr
    (C := A * η0 ^ (a0 * (r : ℤ)) * aeval θ (f ξ0))
    (mul_ne_zero (mul_ne_zero hA (zpow_ne_zero _ hη0ne)) hb0)
    ?_ hfinal (η := ξ0) rfl
  intro ξ
  by_cases hξ : (z ξ % ((q ^ k : ℕ) : ℤ)).toNat = r
  · rw [ite_eq_left ((by
          rw [hξ, Nat.mod_eq_of_lt hr])),
      ite_eq_left (hξ)]
    show A
        * η0 ^ (a0 * ((z ξ % ((q ^ k : ℕ) : ℤ)).toNat : ℤ))
        * aeval θ (f ξ)
      = A * η0 ^ (a0 * (r : ℤ)) * aeval θ (f ξ0)
    rw [hξ, hbdep ξ ξ0 hξ]
  · have hξ' : ¬ (z ξ % ((q ^ k : ℕ) : ℤ)).toNat
        = r % q ^ k := by
      rw [Nat.mod_eq_of_lt hr]; exact hξ
    rw [ite_eq_right (hξ'),
      ite_eq_right (hξ)]

/-- **Corollary: `RdSupp88` form** (Lemma 2.5 saturation fed
into Lemma 2.4, 89B2 `lemma24_RdSupp89`): under the
`lemma25_fixed_row91` setup plus `star ζ = ζ⁻¹`, `P` idempotent,
`σ = total87B2 (q^k) w ∈ InLocal83C1 p d` with `p ∤ q`, and
some `b_ξ ≠ 0`, every component weight lies in
`p^{-d} Z_(p)`, i.e. `RdSupp88 p d ζ z (q^k) w`.  The only
residual input is `hstep` (A1's one-step descent). -/
theorem lemma25_RdSupp91 {I : Type*} [Fintype I]
    [DecidableEq I] {p d q e k : ℕ} (hp : p.Prime)
    (hpq : ¬ p ∣ q) (hq : q.Prime) (he : 1 ≤ e)
    {a0 : ℤ} (ha0 : ¬ (q : ℤ) ∣ a0)
    (z : I → ℤ) (w : ℕ → ℚ) (hw : ∀ x, 0 ≤ w x)
    {ζ η0 θ : ℂ} (hζ : IsPrimitiveRoot ζ (q ^ k))
    (hη0 : IsPrimitiveRoot η0 (q ^ (e + k)))
    (hθ : IsPrimitiveRoot θ (q ^ e))
    (hθeq : θ = η0 ^ (q ^ k))
    (hstar : star ζ = ζ⁻¹)
    (hP : proj87B2 ζ z (q ^ k) w * proj87B2 ζ z (q ^ k) w
      = proj87B2 ζ z (q ^ k) w)
    (hσ : Paqbr83C1.InLocal83C1 p d (total87B2 (q ^ k) w))
    (f : I → ℚ[X]) (A : ℂ) (hA : A ≠ 0)
    (hbdep : ∀ ξ η : I,
      (z ξ % ((q ^ k : ℕ) : ℤ)).toNat
        = (z η % ((q ^ k : ℕ) : ℤ)).toNat →
      aeval θ (f ξ) = aeval θ (f η))
    (hfix : Matrix.vecMul
        (fun ξ => A
          * η0 ^ (a0 * ((z ξ % ((q ^ k : ℕ) : ℤ)).toNat : ℤ))
          * aeval θ (f ξ))
        (proj87B2 ζ z (q ^ k) w)
      = fun ξ => A
          * η0 ^ (a0 * ((z ξ % ((q ^ k : ℕ) : ℤ)).toNat : ℤ))
          * aeval θ (f ξ))
    (hstep : ∀ j : ℕ, j < k → ∀ c : ℕ, c < q ^ j →
      ∀ (A' : ℂ) (η : ℂ),
        IsPrimitiveRoot η (q ^ (e + k - j)) →
      ∀ (f' : I → ℚ[X]) (b' : I → ℂ),
        (∀ ξ : I, b' ξ = aeval θ (f' ξ)) →
        (∀ ξ η' : I,
          (((z ξ - (c : ℤ)) / ((q ^ j : ℕ) : ℤ))
              % ((q ^ (k - j) : ℕ) : ℤ)).toNat
            = (((z η' - (c : ℤ)) / ((q ^ j : ℕ) : ℤ))
                % ((q ^ (k - j) : ℕ) : ℤ)).toNat →
          b' ξ = b' η') →
      ∀ u : I → ℂ,
        (∀ ξ : I, u ξ
          = if (z ξ % ((q ^ j : ℕ) : ℤ)).toNat = c
            then A'
              * η ^ (a0
                * ((((z ξ - (c : ℤ)) / ((q ^ j : ℕ) : ℤ))
                    % ((q ^ (k - j) : ℕ) : ℤ)).toNat : ℤ))
              * b' ξ
            else 0) →
        Matrix.vecMul u (proj87B2 ζ z (q ^ k) w) = u →
        ∀ d : ℕ, d < q →
          Matrix.vecMul
              (fun ξ => if (z ξ % ((q ^ (j + 1) : ℕ) : ℤ)).toNat
                  = c + d * q ^ j
                then u ξ else 0)
              (proj87B2 ζ z (q ^ k) w)
            = fun ξ => if (z ξ % ((q ^ (j + 1) : ℕ) : ℤ)).toNat
                  = c + d * q ^ j
                then u ξ else 0)
    (hex : ∃ ξ : I, aeval θ (f ξ) ≠ 0) :
    RdSupp88 p d ζ z (q ^ k) w := by
  obtain ⟨ξ0, hb0⟩ := hex
  have hζne : ζ ≠ 0 := by
    intro h
    have h1 := hζ.pow_eq_one
    rw [h] at h1
    by_cases hk0 : k = 0
    · subst hk0
      simp at hζ
      rw [h] at hζ
      exact one_ne_zero hζ.symm
    · simp [zero_pow (pow_pos hq.pos k).ne'] at h1
  have hr : (z ξ0 % ((q ^ k : ℕ) : ℤ)).toNat < q ^ k := by
    have hqkpos : 0 < q ^ k := pow_pos hq.pos k
    have h1 : z ξ0 % ((q ^ k : ℕ) : ℤ) < ((q ^ k : ℕ) : ℤ) :=
      Int.emod_lt_of_pos _ (by exact_mod_cast hqkpos)
    have h2 : (((z ξ0 % ((q ^ k : ℕ) : ℤ)).toNat : ℕ) : ℤ)
        = z ξ0 % ((q ^ k : ℕ) : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _
        (by exact_mod_cast hqkpos.ne'))
    have h3 : (((z ξ0 % ((q ^ k : ℕ) : ℤ)).toNat : ℕ) : ℤ)
        < ((q ^ k : ℕ) : ℤ) := by
      rw [h2]; exact h1
    exact_mod_cast h3
  exact lemma24_RdSupp89 hp hq hpq ζ z w hζ hζne hstar hw hP
    ⟨(z ξ0 % ((q ^ k : ℕ) : ℤ)).toNat, hr,
      lemma25_fixed_row91 hq he ha0 z w hw hζ hη0 hθ hθeq
        f A hA hbdep hfix hstep ξ0 hb0⟩
    hσ

/-- Regression: `lemma25_fixed_row91` at `q = 2`, `e = 1`,
`k = 0` (so `hstep` is vacuous), `I = Fin 1`, `z = 0`,
`w = 1`, `ζ = 1`, `η₀ = θ = -1`, `a₀ = 1`, `f = 1`, `A = 1`:
the conclusion `cnt · σ = 1` is obtained by truly calling
the main theorem. -/
example :
    (cnt87B2 (fun _ : Fin 1 => (0 : ℤ)) (2 ^ 0)
        (((fun _ : Fin 1 => (0 : ℤ)) 0
          % ((2 ^ 0 : ℕ) : ℤ)).toNat) : ℚ)
      * total87B2 (2 ^ 0) (fun _ => (1 : ℚ)) = 1 := by
  have hprim : IsPrimitiveRoot (-1 : ℂ) (2 ^ 1) := by
    refine ⟨by norm_num, ?_⟩
    intro l hl
    by_contra hcon
    have hodd : Odd l := Nat.not_even_iff_odd.mp
      (fun hev => hcon (even_iff_two_dvd.mp hev))
    rw [hodd.neg_one_pow] at hl
    norm_num at hl
  have hfix : Matrix.vecMul
        (fun ξ : Fin 1 => (1 : ℂ)
          * (-1 : ℂ) ^ ((1 : ℤ)
            * ((((fun _ : Fin 1 => (0 : ℤ)) ξ
              % ((2 ^ 0 : ℕ) : ℤ)).toNat : ℤ)))
          * aeval (-1 : ℂ) ((fun _ : Fin 1 => (1 : ℚ[X])) ξ))
        (proj87B2 (1 : ℂ) (fun _ : Fin 1 => (0 : ℤ)) (2 ^ 0)
          (fun _ => (1 : ℚ)))
      = fun ξ : Fin 1 => (1 : ℂ)
          * (-1 : ℂ) ^ ((1 : ℤ)
            * ((((fun _ : Fin 1 => (0 : ℤ)) ξ
              % ((2 ^ 0 : ℕ) : ℤ)).toNat : ℤ)))
          * aeval (-1 : ℂ) ((fun _ : Fin 1 => (1 : ℚ[X])) ξ) := by
    ext ξ
    fin_cases ξ
    simp [Matrix.vecMul, dotProduct, proj87B2]
  exact lemma25_fixed_row91 (q := 2) (e := 1) (k := 0)
    (a0 := 1) (ζ := 1) (η0 := -1) (θ := -1)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ : Fin 1 => (0 : ℤ)) (fun _ => (1 : ℚ))
    (fun _ => by norm_num)
    (by simp)
    (by simpa using hprim) hprim (by norm_num)
    (fun _ : Fin 1 => (1 : ℚ[X])) 1 (by norm_num)
    (by intro ξ η _; rfl) hfix
    (by intro j hj; omega) 0 (by simp)

#check @res_split91
#check @saturated_of_fixed_const_fibre91
#check @lemma25_fixed_row91
#check @lemma25_RdSupp91
#print axioms res_split91
#print axioms saturated_of_fixed_const_fibre91
#print axioms lemma25_fixed_row91
#print axioms lemma25_RdSupp91

end Paqbr91A2
