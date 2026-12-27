module

public import Mathlib
public import PaqBRC.PaqbrBatch91H1

@[expose] public section

/-! Literal ordinary cyclic character orthogonality and unique translational tiling.
No residual supply proposition or extra size hypothesis. The matching challenge contains
intentional placeholders; the actual solution below imports the checked proof. -/

namespace FugledePAQBR

/-- Ordered PAQBR, arbitrary positive exponents; includes `p = 2`. -/
theorem spectral_iff_tiles {p q r a b : ℕ}
    [NeZero (p ^ a)] [NeZero (q ^ b)] [NeZero r]
    [NeZero (p ^ a * q ^ b * r)]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (X : Finset (ZMod (p ^ a * q ^ b * r))) (hX : X.Nonempty) :
    (∃ Y : Finset (ZMod (p ^ a * q ^ b * r)), Y.Nonempty ∧ X.card = Y.card ∧
      (∀ y ∈ Y, ∀ z ∈ Y, y ≠ z →
        ∑ x ∈ X, star (ZMod.stdAddChar (x * y)) * ZMod.stdAddChar (x * z) = 0) ∧
      (∀ x ∈ X, ∀ x' ∈ X, x ≠ x' →
        ∑ y ∈ Y, star (ZMod.stdAddChar (x * y)) * ZMod.stdAddChar (x' * y) = 0)) ↔
    (∃ T : Finset (ZMod (p ^ a * q ^ b * r)),
      ∀ z : ZMod (p ^ a * q ^ b * r), ∃! a : X × T, a.1.val + a.2.val = z) := by
  exact Paqbr91H1.paqbr_cyclic_iff91H1 hp hq hr hpq hqr ha hb X hX

/-- Arbitrary odd terminal prime, with either horizontal prime possibly two. -/
theorem spectral_iff_tiles_terminal {s q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)] [NeZero s]
    [NeZero (q ^ b * r ^ c * s)]
    (hs : s.Prime) (hq : q.Prime) (hr : r.Prime)
    (hsq : s ≠ q) (hsr : s ≠ r) (hqr : q ≠ r)
    (hsodd : Odd s) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (X : Finset (ZMod (q ^ b * r ^ c * s))) (hX : X.Nonempty) :
    (∃ Y : Finset (ZMod (q ^ b * r ^ c * s)), Y.Nonempty ∧ X.card = Y.card ∧
      (∀ y ∈ Y, ∀ z ∈ Y, y ≠ z →
        ∑ x ∈ X, star (ZMod.stdAddChar (x * y)) * ZMod.stdAddChar (x * z) = 0) ∧
      (∀ x ∈ X, ∀ x' ∈ X, x ≠ x' →
        ∑ y ∈ Y, star (ZMod.stdAddChar (x * y)) * ZMod.stdAddChar (x' * y) = 0)) ↔
    (∃ T : Finset (ZMod (q ^ b * r ^ c * s)),
      ∀ z : ZMod (q ^ b * r ^ c * s), ∃! a : X × T, a.1.val + a.2.val = z) := by
  exact Paqbr91H1.paqbr_cyclic_iff91H1_terminal hs hq hr hsq hsr hqr hsodd hb hc X hX

end FugledePAQBR
