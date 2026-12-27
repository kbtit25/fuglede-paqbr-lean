module

public import Mathlib

@[expose] public section

/-!
# Batch82 D1：P4 核实（batch71 mate-cover / common reflected CM）
# + 自包含 consumer 核

## 审计结论（只读核实，2026-12-27；本文件不 import 旧模块）

旧文件 `square/PaqBRC/SquareBatch71A1.lean`（legacy import 头，
namespace `PaqBRC.SquareBatch71A1`，变量
`{p q r a b : ℕ} [NeZero p] [NeZero q] [NeZero r]`）三定理逐字签名：

* L99 `theorem mateCover71 (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X B : Finset (CRTBox.Crt p q r a b 0)}
    (hCM : CM65 X) (hspec : IsSpectralPair X B) :
    MateCover65 X B`
* L166 `theorem mate_common_complement71 (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r)
    {X B : Finset (CRTBox.Crt p q r a b 0)}
    (hCM : CM65 X) (hspec : IsSpectralPair X B) :
    MateCover65 X B ∧ TilesWith B ↑(dBox65 X) ∧
      ∀ x ∈ B, ∀ x' ∈ B, ∀ d ∈ dBox65 X, ∀ d' ∈ dBox65 X,
        x + d = x' + d' → x = x' ∧ d = d'`
* L671 `theorem mate_reflected_cm71 (hp : p.Prime) (hq : q.Prime)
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
        fourier B ξ = 0`

定义位置/展开：
* `CRTBox.Crt p q r A B C := ZMod (p^A) × ZMod (q^B) × ZMod (r^C)`
  （CRTBox.lean:18，abbrev）。第三轴指数字面 `0`，即
  `ZMod (r^0) = ZMod 1` 平凡轴；两主轴指数 `a b` 任意 ℕ
  （无 `≥1` 假设，比纸稿 P4 的 `b,c ≥ 1` 更宽）。
* `CM65 X := FiniteT1 X ∧ FiniteT2' X`
  （SquareBatch65A1.lean:117，ns `PaqBRC.SquareBatch65A1`）；
  `FiniteT1 X := X.card = ∏ i, (axes p q r i)^(pureLevels X i).card`
  （ReverseDirection.lean:468）；`FiniteT2'` 为层级不全零的
  混合频率全消失形（ReverseT2.lean:112）。
* `sel65 X i := pureLevels X i`（65A1:105），
  `e ∈ sel65 X i ↔ 1 ≤ e ∧ e ≤ axes a b c i ∧ PureZero X i e`。
* `unsel65 X i := Finset.Icc 1 (axes a b c i) \ sel65 X i`（65A1:426）；
  `dBox65 X := axisBox65 p a (unsel65 X 0) ×ˢ
    (axisBox65 q b (unsel65 X 1) ×ˢ axisBox65 r c (unsel65 X 2))`
  （65A1:455），`axisBox65 s e L` 为自由 digit 在反射位
  `e-α (α ∈ L)` 的 digitbox（65A1:325）。只依赖 `X`。
* `MateCover65 X B := ∀ x ∈ B, ∀ x' ∈ B, x ≠ x' →
    (∃ α ∈ sel65 X 0, addOrderOf (x'.1 - x.1) = p^α) ∨
    (∃ β ∈ sel65 X 1, addOrderOf (x'.2.1 - x.2.1) = q^β) ∨
    (∃ γ ∈ sel65 X 2, addOrderOf (x'.2.2 - x.2.2) = r^γ)`
  （65A1:1743；第三轴 sel 恒空，实际是两轴 OR）。
* `IsSpectralPair X Y := IsSpectralTable productChar X Y`
  （SpectralPair.lean:19，ns `PaqBRC`）：等势 +
  `∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → gram productChar X y z = 0`，
  `productChar` 为三轴 stdAddChar 乘积。真谱对，非空性由
  CM65 的 T1 基数 `> 0` 推出，不需另加。
* `TilesWith X T := ∀ z, ∃! a : X × T, a.1.val + a.2.val = z`
  （SquareMissing.lean:551）；`fourier X y = ∑ x ∈ X, productChar x y`
  （ReverseDirection.lean:50）。

覆盖判定（对纸稿 §5 P4：`H = C_{q^b} × C_{r^c}`，一素数可 2，
`A` CM，`B` 真谱 mate，共同补集只依赖 `A`）：
逐项覆盖且更强——把纸稿 `(q,b) ↦ (p,a)`、`(r,c) ↦ (q,b)`，
`r` 取与两主素数不同的 dummy 素数（指数 0 平凡轴）：
两主素数只需 distinct、无奇偶限制（含 2 ✓）、指数任意
（含 0，⊇ `≥1` ✓）、无基数/门槛假设、`dBox65 X` 只依赖
CM 岸 `X` 且对一切 mate `B` 共用（✓ 步6），结论另含
`CM65 B`、`sel65 B` 逐轴恰为反射像、reflected selected
纯/混合频率全消失（§6 末段所需，✓）。

缺口（不在 71 本体、consumer 须供给）：
1. `hCM : CM65 X` 是假设：纸稿 §6 中 `Y_0` 的 CM 来自两素数
   终端 + 铺砌 CM 必要性；Lean 侧 `cm65_of_tiles`
   （65A1，`CRTBox.Tiles X → CM65 X`，三素数 distinct）已真证，
   但「水平 chart 铺砌 ⇒ `CRTBox.Tiles`（dummy 轴形）」的搬运
   与两素数终端供给不在 71 签名内。
2. 两轴 vs 三轴 dummy：纸稿 `H` 是两轴直积，71 是三轴
   `Crt p q r a b 0`；consumer 须做 `x ↦ (x.1, x.2, 0)` 嵌入
   并选 dummy 素数 `r ≠ p, q`（71A1 §2 `embedS71` 只做了
   square 指数 2 的转移，一般指数两轴↔dummy 三轴的
   CM/谱对/TilesWith 搬运未在 71 顶层签名中给出）。
3. 谱对朝向：`IsSpectralPair X B` 中 `X` 是 CM 岸；
   若 chart 给的是反向，用 `IsSpectralPair.symm`
   （FourierDuality.lean:53，已真证）。
4. module 迁移障碍：batch82 仓库版 71A1 是 legacy import 头，
   module 文件不能 import；batch81 Palomar 树
   `~[development path omitted]`
   存在且为 module 头（`module` + `public import
   PaqBRC.SquareBatch70A1/SquareBatch70B1`，三定理在
   L103/170/675，签名同上），但不在 batch82 仓库/编译路径内；
   wiring 须协调把 71A1 依赖闭包自 batch81 树迁入（或等
   batch81 合并），本线不做假 wiring。

本文件自包含核（纸稿 §5 步6 的 consumer 形 + 反射基数 +
dummy 素数存在性），供 P6 组装在 module 侧直接消费：
差避免 OR + 基数相等 ⇒ 唯一表示铺砌。
-/

namespace Paqbr82D1

open Finset

/-- **差避免 + 基数相等 ⇒ 唯一表示铺砌**（纸稿 §5 步6：
「actual difference avoidance OR plus cardinal equality makes
this a true complement」）。`A` 为 mate、`D` 为共同补集候选；
分离形假设即 OR 的和唯一性后果。 -/
theorem tilesWith_of_sep_card {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {A D : Finset G}
    (hcard : A.card * D.card = Fintype.card G)
    (hsep : ∀ a ∈ A, ∀ a' ∈ A, ∀ d ∈ D, ∀ d' ∈ D,
      a + d = a' + d' → a = a' ∧ d = d') :
    ∀ z : G, ∃! p : A × D, p.1.1 + p.2.1 = z := by
  classical
  intro z
  -- 和映射 `A × D → G` 单射（分离形）
  have hinj : Set.InjOn (fun p : A × D => p.1.1 + p.2.1)
      ↑(Finset.univ : Finset (A × D)) := by
    intro p _ p' _ h
    obtain ⟨h1, h2⟩ := hsep p.1.1 p.1.2 p'.1.1 p'.1.2
      p.2.1 p.2.2 p'.2.1 p'.2.2 h
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  -- 基数相等 ⇒ 和的像为全群
  have himg : Finset.univ.image (fun p : A × D => p.1.1 + p.2.1)
      = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hinj, Finset.card_univ,
      Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
    exact hcard
  have hz : z ∈ Finset.univ.image
      (fun p : A × D => p.1.1 + p.2.1) := by
    rw [himg]; exact Finset.mem_univ z
  obtain ⟨p, -, hp⟩ := Finset.mem_image.mp hz
  refine ⟨p, hp, ?_⟩
  intro p' hp'
  obtain ⟨h1, h2⟩ := hsep p'.1.1 p'.1.2 p.1.1 p.1.2
    p'.2.1 p'.2.2 p.2.1 p.2.2 (hp'.trans hp.symm)
  exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)

/-- 差集形：`A` 的非零差避开 `D - D`（纸稿步2/步6 的 OR
后果形）+ 基数相等 ⇒ 唯一表示铺砌。 -/
theorem tilesWith_of_diffAvoid_card {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {A D : Finset G}
    (hcard : A.card * D.card = Fintype.card G)
    (havoid : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' →
      ∀ d ∈ D, ∀ d' ∈ D, a - a' ≠ d' - d) :
    ∀ z : G, ∃! p : A × D, p.1.1 + p.2.1 = z := by
  apply tilesWith_of_sep_card hcard
  intro a ha a' ha' d hd d' hd' h
  by_cases haa : a = a'
  · exact ⟨haa, by rw [haa] at h; exact add_left_cancel h⟩
  · exfalso
    exact havoid a ha a' ha' haa d hd d' hd'
      (sub_eq_sub_iff_add_eq_add.mpr (h.trans (add_comm a' d')))

/-- 回归例：`ZMod 6` 中 `A = {0,2,4}`、`D = {0,1}` 真调用
差避免形（基数 `3*2=6`、差避开由 decide 核）。 -/
example : ∀ z : ZMod 6,
    ∃! p : ({0, 2, 4} : Finset (ZMod 6)) × ({0, 1} : Finset (ZMod 6)),
      p.1.1 + p.2.1 = z := by
  apply tilesWith_of_diffAvoid_card (by decide)
  decide

/-- **一族 mate 共用同一补集**（纸稿 §6 形：单一 `D_H`
服务一切 chart `X_i`）：每族员差避免同一 `D` + 基数相等
⇒ 每族员与同一 `D` 唯一表示铺砌。 -/
theorem common_complement_family {G ι : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {B : ι → Finset G} {D : Finset G}
    (hcard : ∀ i, (B i).card * D.card = Fintype.card G)
    (havoid : ∀ i, ∀ a ∈ B i, ∀ a' ∈ B i, a ≠ a' →
      ∀ d ∈ D, ∀ d' ∈ D, a - a' ≠ d' - d) :
    ∀ i, ∀ z : G, ∃! p : B i × D, p.1.1 + p.2.1 = z :=
  fun i => tilesWith_of_diffAvoid_card (hcard i) (havoid i)

/-- 反射 selected 集：`α ↦ e + 1 - α`（71 结论
`sel65 B 0 = (sel65 X 0).image (fun α => a + 1 - α)` 的形）。 -/
def reflSel (e : ℕ) (I : Finset ℕ) : Finset ℕ :=
  I.image (fun α => e + 1 - α)

theorem reflSel_subset_Icc {e : ℕ} {I : Finset ℕ}
    (hI : I ⊆ Finset.Icc 1 e) : reflSel e I ⊆ Finset.Icc 1 e := by
  intro x hx
  obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hx
  have h := Finset.mem_Icc.mp (hI hα)
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

theorem card_reflSel {e : ℕ} {I : Finset ℕ}
    (hI : I ⊆ Finset.Icc 1 e) : (reflSel e I).card = I.card := by
  apply Finset.card_image_of_injOn
  intro α hα β hβ h
  have hα' := Finset.mem_Icc.mp (hI hα)
  have hβ' := Finset.mem_Icc.mp (hI hβ)
  simp only at h
  omega

theorem reflSel_reflSel {e : ℕ} {I : Finset ℕ}
    (hI : I ⊆ Finset.Icc 1 e) : reflSel e (reflSel e I) = I := by
  ext x
  simp only [reflSel, Finset.mem_image]
  constructor
  · rintro ⟨y, ⟨α, hα, rfl⟩, rfl⟩
    have h := Finset.mem_Icc.mp (hI hα)
    have : e + 1 - (e + 1 - α) = α := by omega
    rw [this]; exact hα
  · intro hx
    have h := Finset.mem_Icc.mp (hI hx)
    exact ⟨e + 1 - x, ⟨x, hx, rfl⟩, by omega⟩

/-- 补集 digitbox 自由位数：未选反射位个数 `= e - #I`
（`dBox65` 单轴基数 `s^(e - #sel)` 的指数）。 -/
theorem card_Icc_sdiff_reflSel {e : ℕ} {I : Finset ℕ}
    (hI : I ⊆ Finset.Icc 1 e) :
    (Finset.Icc 1 e \ reflSel e I).card = e - I.card := by
  rw [Finset.card_sdiff_of_subset (reflSel_subset_Icc hI),
    Nat.card_Icc,
    card_reflSel hI]
  omega

/-- **两轴基数等式**（纸稿 §5 步6 基数半边）：mate 基数
`q^#I * r^#J` 乘共同补集基数 `q^(b-#I) * r^(c-#J)`
恰为 `|H| = q^b * r^c`（含素数 2、无门槛）。 -/
theorem card_mul_compl_two_axis {q r b c : ℕ} {I J : Finset ℕ}
    (hI : I.card ≤ b) (hJ : J.card ≤ c) :
    (q ^ I.card * r ^ J.card)
        * (q ^ (b - I.card) * r ^ (c - J.card))
      = q ^ b * r ^ c := by
  have e1 : q ^ I.card * q ^ (b - I.card) = q ^ b := by
    rw [← pow_add, Nat.add_sub_cancel' hI]
  have e2 : r ^ J.card * r ^ (c - J.card) = r ^ c := by
    rw [← pow_add, Nat.add_sub_cancel' hJ]
  calc (q ^ I.card * r ^ J.card)
        * (q ^ (b - I.card) * r ^ (c - J.card))
      = (q ^ I.card * q ^ (b - I.card))
        * (r ^ J.card * r ^ (c - J.card)) := by ring
    _ = q ^ b * r ^ c := by rw [e1, e2]

/-- dummy 素数存在性（71 三轴形 consumer 供给：选
`s ≠ q, r` 作指数 0 平凡轴素数，两主素数可含 2）。 -/
theorem exists_dummy_prime (q r : ℕ) :
    ∃ s : ℕ, s.Prime ∧ s ≠ q ∧ s ≠ r := by
  obtain ⟨s, hsge, hsprime⟩ :=
    Nat.exists_infinite_primes (max q r + 1)
  exact ⟨s, hsprime, by omega, by omega⟩

/-- 回归例：反射 sel 基数/对合/补集位数真调用
（`e = 3`、`I = {1,3}`，反射像 `{3,1}`）。 -/
example : (reflSel 3 {1, 3}).card = 2
    ∧ reflSel 3 (reflSel 3 {1, 3}) = {1, 3}
    ∧ (Finset.Icc 1 3 \ reflSel 3 {1, 3}).card = 1 := by
  have hI : ({1, 3} : Finset ℕ) ⊆ Finset.Icc 1 3 := by decide
  exact ⟨by rw [card_reflSel hI]; decide, reflSel_reflSel hI,
    by rw [card_Icc_sdiff_reflSel hI]; decide⟩

/-- 回归例：两轴基数等式含素数 2 真调用
（`q=2,b=3,#I=1`；`r=3,c=2,#J=2`）。 -/
example : (2 ^ 1 * 3 ^ 2) * (2 ^ (3 - 1) * 3 ^ (2 - 2))
    = 2 ^ 3 * 3 ^ 2 :=
  card_mul_compl_two_axis (I := {1}) (J := {1, 2})
    (by decide) (by decide)

end Paqbr82D1

#print axioms Paqbr82D1.tilesWith_of_sep_card
#print axioms Paqbr82D1.tilesWith_of_diffAvoid_card
#print axioms Paqbr82D1.common_complement_family
#print axioms Paqbr82D1.card_reflSel
#print axioms Paqbr82D1.reflSel_reflSel
#print axioms Paqbr82D1.card_Icc_sdiff_reflSel
#print axioms Paqbr82D1.card_mul_compl_two_axis
#print axioms Paqbr82D1.exists_dummy_prime
