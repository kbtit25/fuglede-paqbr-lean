module

public import Mathlib
public import PaqBRC.PaqbrBatch85D2
public import PaqBRC.PaqbrBatch85D3

@[expose] public section

/-!
# Batch86 C3: hTwoPrimary — existing-theorem audit, bridges, and
# endpoint assembly reconciliation

Dispatch: batch86 §C (Song–Wang two-primary spectral ⇒ tile,
`hTwoPrimary`).  This line searched the compiled modules for a
theorem literally equivalent to `hTwoPrimary` (two distinct
primes including `2`, arbitrary exponents, both shores
`Paqbr83C3.SpectralPair2` ⇒ `Paqbr82D2.TilesWith`), audited each
candidate's signature / hypotheses / thresholds, bridged what is
bridgeable inside the Batch82–85 module tree, and formalized the
exact remaining assembly steps.  No threshold version is labelled
threshold-free, and no new supply `Prop` is introduced: every
residual below is an explicit named hypothesis in its literal
shape.

## Audit of existing compiled candidates (2026-12-27, read-only)

1. **Uyar Theorem A** (`FugledeCyclic.theoremA` /
   `theoremA_common_complement`, square tree
   `PaqBRC/UyarCyclic/TheoremsAB.lean`, legacy non-module):
   `p` prime, `1 ≤ n`, `Squarefree m`, `p.Coprime m`,
   `A ⊆ ZMod (p^n * m)` nonempty ⇒
   `IsSpectral (p^n*m) A ↔ Tiles (p^n*m) A`, where
   `IsSpectralPair N A B` is the cyclic one-orthogonality form
   (nonempty explicit) and `TilesWith N A D` requires both shores
   nonempty.  Specialising to two primes forces `m = r^c`
   (resp. `q^b`) squarefree, i.e. **`c ≤ 1` (resp. `b ≤ 1`)**:
   only the region where one axis has exponent `≤ 1` is covered
   (§4 formalizes this arithmetic).  Not literally equivalent;
   the module is also not importable into this module tree
   (legacy file, nested `UyarCyclic/` path, no olean in the
   Batch82–85 flat olean set), so no bridge is claimed — the gap
   is a port/recompile of that chain plus a CRT dictionary
   between `ZMod (q^b * r^c)` cyclic pairs and `SpectralPair2`.

2. **Uyar Theorem B** (`theoremB` / `theoremB_common_complement`,
   same file): `N = p^n * s * t`, `p.Coprime (s*t)`,
   `s.Coprime t`, threshold **`2 ^ padicValNat 2 t < p`**, and
   the cardinality shape **`A.card = p^v * s`** (`v ≤ n` for the
   iff form).  Two-prime specialisations: `(p,s,t) = (q, r^c, 1)`
   covers only pairs whose cardinality contains the full `r^c`
   factor; `(p,s,t) = (q, 1, r^c)` covers only `A.card = q^v`
   and, when `r = 2`, only under the threshold `2^c < q`
   (§4: for odd `r` the threshold is `1 < q`, automatic).
   Partial regions only; same importability gap as (1).

3. **Uyar Theorem C** (`theoremC_tile_to_spectral`,
   `UyarCyclic/TheoremC.lean`): tiling ⇒ spectral for
   `p^n * q^a * m`, `m` squarefree — the **reverse** direction,
   no use for `hTwoPrimary`.

4. **Threshold-tree two-prime endpoints** (square tree, legacy):
   `PaqBRC.TwoPrimeV7.tiles₂_of_card_gt_snd/fst` prove both
   shores tile under the **large-cardinality** hypotheses
   `p^a * q^(b-1) < N` resp. `q^b * p^(a-1) < N`
   (`BranchCover.IsSpectralPair₂` / `Tiles₂` shapes, nonempty
   explicit); `PaqBRC.SongWangCore.tiles₂_of_padicVal_snd_ge/fst_ge`
   add the saturated-valuation region `b ≤ v_q(N)` resp.
   `a ≤ v_p(N)`.  The complement is exactly the core region
   `N ≤ p^a * q^(b-1) ∧ N ≤ q^b * p^(a-1)` (§4), packaged there
   as the **unproved** `SongWangCoreGap` / `SongWangCoreGap'`
   (`songWangTwoPrime_of_coreGap'` is conditional on it), and
   `BranchCover.SongWangTwoPrime` itself is a declared `Prop`,
   not a proof.  Legacy shapes differ from `SpectralPair2` /
   `TilesWith` and the chain is not in this module tree; no
   bridge claimed.

5. **Batch84C1 / Batch85D2 blocks** (this tree, unconditional):
   literal (1.1) difference zeros, pure-level child-count
   equidistribution and `q ∣ |X|`, P2 rank bound, tiling
   cardinal arithmetic (84C1); unit/Galois invariance of Fourier
   zeros, mixed-level additive rectangle table, empty-row
   consumption (85D2).  These are the actual Song–Wang §1–§2/§5
   steps available; §3 below re-exports them in endpoint form
   by genuine calls.  They do **not** assemble into the endpoint
   yet (residual list below).

## §1 finding: the literal `hTwoPrimary` shape is false as stated

The hypothesis shape consumed by
`Paqbr83C3.p6_forward_of_fixed_mate` and
`Paqbr85D3.twoPrimaryCM_of_endpoints85D3` (and 84C1's
`hSongWang`) has **no nonempty hypothesis**.  But
`SpectralPair2 ∅ ∅` holds vacuously while `TilesWith ∅ D` is
impossible in a nonempty group.  So the literal shape is
unprovable for every `(q, r, b, c)`; the true residual endpoint
is the nonempty-corrected shape used in §2.  (In the PAQBR
application the charts fed to `hTwoPrimary` are nonempty, so
this is a statement-shape repair, not a mathematical gap; the
parent lines owning 83C3/85D3 signatures should add the
nonempty hypothesis there.  This file does not edit them.)

## Residual steps from 84C1 + 85D2 blocks to the endpoint

Exactly the following Song–Wang steps are still missing; none is
assumed anywhere below except the corrected endpoint itself as
an explicit hypothesis in §2:

* (R1) Malikiosis minimal-counterexample / maximal-pair
  structure (§1.2 (i)–(iii), root relations (1.3)–(1.4));
* (R2) Lemmas 2.2 (coset/order), 2.3 (channel splitting),
  2.4 (induction), 2.5 (fixed-row saturation);
* (R3) Lemmas 3.1–3.2 (block / diagonal phase);
* (R4) §4 Lam–Leung cycle decomposition, periodicity, commuting
  projections;
* (R5) §5.1 proportion denominator derivation (in particular
  cardinal divisibility `|X| ∣ q^b * r^c` is **not** yet known
  unconditionally — §2 derives it only from the corrected
  endpoint hypothesis);
* (R6) final assembly: equidistribution (84C1) + additive
  tables (85D2) + rank (84C1) + proportions (R5) into an actual
  complement `D` with `TilesWith X D` and `TilesWith Y D`.
-/

namespace Paqbr86C3

open Finset

/-! ## §1. The literal shape is false: empty-shore counterexample -/

/-- The empty pair is a literal `SpectralPair2` (vacuous
orthogonality, equal cards `0 = 0`), for arbitrary exponents. -/
theorem spectralPair2_empty {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)] :
    Paqbr83C3.SpectralPair2
      (∅ : Finset (ZMod (q ^ b) × ZMod (r ^ c))) ∅ := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp

/-- The empty set tiles with no complement: a representation
`a : (∅ : Finset G) × D` does not exist. -/
theorem not_tilesWith_empty {G : Type*} [AddCommGroup G]
    (D : Finset G) :
    ¬ Paqbr82D2.TilesWith (∅ : Finset G) D := by
  intro h
  obtain ⟨a, -, -⟩ := h 0
  exact absurd a.1.2 (Finset.notMem_empty _)

/-- **The literal `hTwoPrimary` shape is false** for every
`(q, r, b, c)` (no primality needed): it is the exact hypothesis
shape of `Paqbr83C3.p6_forward_of_fixed_mate` /
`Paqbr85D3.twoPrimaryCM_of_endpoints85D3`, and the empty pair
refutes it.  The endpoint must carry a nonempty hypothesis. -/
theorem not_hTwoPrimary_literal {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)] :
    ¬ (∀ A B : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      Paqbr83C3.SpectralPair2 A B →
      (∃ D, Paqbr82D2.TilesWith A D) ∧
        ∃ D, Paqbr82D2.TilesWith B D) := by
  intro h
  obtain ⟨⟨D, hD⟩, -⟩ := h ∅ ∅ spectralPair2_empty
  exact not_tilesWith_empty D hD

/-- Likewise 84C1's global `hSongWang` shape (no nonempty) is
false as stated; its corrected form is the §2 hypothesis. -/
theorem not_hSongWang_literal :
    ¬ (∀ (q r b c : ℕ) [NeZero (q ^ b)] [NeZero (r ^ c)],
      q.Prime → r.Prime → q ≠ r →
      ∀ X Y : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
        Paqbr83C3.SpectralPair2 X Y →
        (∃ D, Paqbr82D2.TilesWith X D)
          ∧ ∃ D, Paqbr82D2.TilesWith Y D) := by
  intro h
  exact not_hTwoPrimary_literal (q := 2) (r := 3) (b := 1) (c := 1)
    (fun A B hAB =>
      h 2 3 1 1 Nat.prime_two (by norm_num) (by norm_num) A B hAB)

/-! ## §2. Corrected endpoint: bridges and assembly reconciliation

The corrected residual endpoint, always written out literally
(no new `Prop` definition): distinct primes `q r` (either may be
`2`), arbitrary exponents, nonempty spectral pair ⇒ both shores
tile.  This is exactly Song–Wang (arXiv:2611.38476) spectral ⇒
tile in `SpectralPair2` form; it is **not** proved here. -/

/-- One nonempty shore of a spectral pair forces the other
nonempty (equal cardinalities), so the corrected endpoint needs
only one nonempty hypothesis. -/
theorem nonempty_snd_of_spectralPair2 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    {X Y : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr83C3.SpectralPair2 X Y) (hX : X.Nonempty) :
    Y.Nonempty := by
  rw [← Finset.card_pos, ← h.1, Finset.card_pos]
  exact hX

/-- The literal shape would imply the corrected shape (the
converse fails by §1: the literal shape is false, the corrected
shape is the genuine Song–Wang residual). -/
theorem hTwoPrimary_nonempty_of_literal {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (h : ∀ A B : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      Paqbr83C3.SpectralPair2 A B →
      (∃ D, Paqbr82D2.TilesWith A D) ∧
        ∃ D, Paqbr82D2.TilesWith B D) :
    ∀ A B : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      A.Nonempty → Paqbr83C3.SpectralPair2 A B →
      (∃ D, Paqbr82D2.TilesWith A D) ∧
        ∃ D, Paqbr82D2.TilesWith B D :=
  fun A B _ hAB => h A B hAB

/-- **Assembly reconciliation.**  The corrected endpoint plus
`hMixed` (the D1/B-line mixed-T2 residual, verbatim 85D3 shape)
give the combined two-primary CM conclusion of
`Paqbr85D3.twoPrimaryCM_of_endpoints85D3`, with the nonempty
hypothesis that §1 shows is necessary, via
`Paqbr85D3.hTileCM_of_mixed85D3` (84C3 T1/exact/partition
unconditional).  Conditional on exactly the two named residuals;
nothing else is missing at this assembly layer. -/
theorem twoPrimaryCM_nonempty_of_endpoints86C3 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (hTwoPrimary : ∀ A B : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      A.Nonempty → Paqbr83C3.SpectralPair2 A B →
      (∃ D, Paqbr82D2.TilesWith A D) ∧
        ∃ D, Paqbr82D2.TilesWith B D)
    (hMixed : ∀ A D : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      Paqbr82D2.TilesWith A D →
      ∀ ξ : ZMod (q ^ b) × ZMod (r ^ c), ξ.1 ≠ 0 → ξ.2 ≠ 0 →
        (∃ i ∈ Paqbr84C3.selQ A, addOrderOf ξ.1 = q ^ i) →
        (∃ j ∈ Paqbr84C3.selR A, addOrderOf ξ.2 = r ^ j) →
        Paqbr83C3.fourier2 A ξ = 0) :
    ∀ A B : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      A.Nonempty → Paqbr83C3.SpectralPair2 A B →
      ∃ (D : Finset (ZMod (q ^ b) × ZMod (r ^ c))) (I J : Finset ℕ),
        Paqbr82D2.TilesWith B D ∧ Paqbr83C3.CMProfile2 B I J ∧
          Paqbr83C3.ExactPureProfile2 B I J := by
  intro A B hA hAB
  obtain ⟨-, ⟨D, hD⟩⟩ := hTwoPrimary A B hA hAB
  obtain ⟨I, J, hCM, hExact⟩ :=
    Paqbr85D3.hTileCM_of_mixed85D3 hq hr hqr hMixed B ⟨D, hD⟩
  exact ⟨D, I, J, hD, hCM, hExact⟩

/-- Cardinal divisibility from the corrected endpoint (84C1
tiling cardinal arithmetic).  Unconditionally this is residual
(R5); it is **not** claimed without the endpoint hypothesis. -/
theorem card_dvd_of_corrected_endpoint86C3 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hTwoPrimary : ∀ A B : Finset (ZMod (q ^ b) × ZMod (r ^ c)),
      A.Nonempty → Paqbr83C3.SpectralPair2 A B →
      (∃ D, Paqbr82D2.TilesWith A D) ∧
        ∃ D, Paqbr82D2.TilesWith B D)
    {X Y : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (hX : X.Nonempty) (h : Paqbr83C3.SpectralPair2 X Y) :
    X.card ∣ q ^ b * r ^ c ∧ Y.card ∣ q ^ b * r ^ c := by
  obtain ⟨⟨D, hD⟩, ⟨D', hD'⟩⟩ := hTwoPrimary X Y hX h
  exact ⟨Paqbr84C1.card_dvd_of_tilesWith hD,
    Paqbr84C1.card_dvd_of_tilesWith hD'⟩

/-! ## §3. Unconditional 84C1 + 85D2 blocks in endpoint form

Genuine calls; these are exactly the Song–Wang steps already
compiled.  Together with (R1)–(R6) they would give the endpoint;
alone they do not. -/

/-- Rank bound, both shores (84C1 P2 rank consumption). -/
theorem card_le_both86C3 {q r b c : ℕ}
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {X Y : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr83C3.SpectralPair2 X Y) (hX : X.Nonempty) :
    X.card ≤ q ^ b * r ^ c ∧ Y.card ≤ q ^ b * r ^ c :=
  ⟨by rw [h.1]; exact
      Paqbr84C1.card_le_of_spectralPair2_rank hq hr hqr h hX,
    Paqbr84C1.card_le_of_spectralPair2_rank hq hr hqr h hX⟩

/-- Pure-level equidistribution from a pure spectral difference
(84C1, Song–Wang Lemma 1.1 step). -/
theorem pureDiff_childCount86C3 {q r b c s : ℕ}
    (hq : q.Prime) (hs : 1 ≤ s) (hsb : s ≤ b)
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    {X Y : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr83C3.SpectralPair2 X Y)
    {y z : ZMod (q ^ b) × ZMod (r ^ c)} (hy : y ∈ Y) (hz : z ∈ Y)
    {u : ℕ} (hu : Nat.Coprime u q)
    (hdiff : z - y = (((q ^ (b - s) * u : ℕ) : ZMod (q ^ b)), 0))
    {r₀ : ℕ} (hr₀ : r₀ < q ^ (s - 1)) {j j' : ℕ}
    (hj : j < q) (hj' : j' < q) :
    (X.filter (fun x => x.1.val % q ^ s
        = r₀ + j * q ^ (s - 1))).card
      = (X.filter (fun x => x.1.val % q ^ s
        = r₀ + j' * q ^ (s - 1))).card :=
  Paqbr84C1.childCountQ_eq_of_spectralPair2_pureDiff hq hs hsb h
    hy hz hu hdiff hr₀ hj hj'

/-- Mixed-level additive rectangle table from a mixed spectral
difference (85D2, via Galois/unit invariance). -/
theorem mixedDiff_rectangle86C3 {q r b c s t : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (hs : 1 ≤ s) (hsb : s ≤ b) (ht : 1 ≤ t) (htc : t ≤ c)
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    {X Y : Finset (ZMod (q ^ b) × ZMod (r ^ c))}
    (h : Paqbr83C3.SpectralPair2 X Y)
    {y z : ZMod (q ^ b) × ZMod (r ^ c)}
    (hy : y ∈ Y) (hz : z ∈ Y) (hyz : y ≠ z)
    (u v : ℕ) (hu : Nat.Coprime u q) (hv : Nat.Coprime v r)
    (hdiff : z - y = (((q ^ (b - s) * u : ℕ) : ZMod (q ^ b)),
      ((r ^ (c - t) * v : ℕ) : ZMod (r ^ c))))
    {g hh : ℕ} (hg : g < q ^ (s - 1)) (hhh : hh < r ^ (t - 1))
    {j j' k k' : ℕ} (hj : j < q) (hj' : j' < q)
    (hk : k < r) (hk' : k' < r) :
    (X.filter (fun x => x.1.val % q ^ s = g + j * q ^ (s - 1)
        ∧ x.2.val % r ^ t = hh + k * r ^ (t - 1))).card
      + (X.filter (fun x => x.1.val % q ^ s = g + j' * q ^ (s - 1)
        ∧ x.2.val % r ^ t = hh + k' * r ^ (t - 1))).card
    = (X.filter (fun x => x.1.val % q ^ s = g + j * q ^ (s - 1)
        ∧ x.2.val % r ^ t = hh + k' * r ^ (t - 1))).card
      + (X.filter (fun x => x.1.val % q ^ s = g + j' * q ^ (s - 1)
        ∧ x.2.val % r ^ t = hh + k * r ^ (t - 1))).card :=
  Paqbr85D2.rectangle_eq_of_spectralPair2_mixedDiff85D2 hq hr hqr
    hs hsb ht htc h hy hz hyz u v hu hv hdiff hg hhh hj hj' hk hk'

/-- Fourier zeros are invariant under independent unit scaling
of the two axes (85D2 Galois step), in endpoint notation. -/
theorem fourier2_unit_mul86C3 {q r b c : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    [NeZero (q ^ b)] [NeZero (r ^ c)]
    (X : Finset (ZMod (q ^ b) × ZMod (r ^ c)))
    (ξ : ZMod (q ^ b) × ZMod (r ^ c)) (a b' : ℕ)
    (ha : Nat.Coprime a q) (hb : Nat.Coprime b' r)
    (hzero : Paqbr83C3.fourier2 X ξ = 0) :
    Paqbr83C3.fourier2 X (a • ξ.1, b' • ξ.2) = 0 :=
  Paqbr85D2.fourier2_unit_mul_eq_zero85D2 hq hr hqr X ξ a b' ha hb
    hzero

/-! ## §4. Coverage arithmetic for the audited partial regions

Pure arithmetic delimiting exactly where the audited theorems
apply; this section proves no spectral statement and imports no
legacy theorem. -/

/-- `r^c` is squarefree iff `c ≤ 1` (`r` prime): Uyar Theorem A
specialised to two primes therefore covers only `c ≤ 1`
(resp. `b ≤ 1`). -/
theorem squarefree_pow_prime_iff86C3 {r c : ℕ} (hr : r.Prime) :
    Squarefree (r ^ c) ↔ c ≤ 1 := by
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have hdvd : r ^ 2 ∣ r ^ c := pow_dvd_pow r hc
    have hunit := h r (by rwa [pow_two] at hdvd)
    rw [Nat.isUnit_iff] at hunit
    have := hr.two_le
    omega
  · intro hc
    interval_cases c
    · simpa using squarefree_one
    · simpa using hr.squarefree

/-- Uyar-A region in two-prime exponents: one axis exponent
`≤ 1`.  In particular `b ≥ 2 ∧ c ≥ 2` is outside Theorem A in
both orderings. -/
theorem uyarA_region86C3 {q r b c : ℕ}
    (hq : q.Prime) (hr : r.Prime) :
    (Squarefree (q ^ b) ∨ Squarefree (r ^ c)) ↔ b ≤ 1 ∨ c ≤ 1 := by
  rw [squarefree_pow_prime_iff86C3 hq,
    squarefree_pow_prime_iff86C3 hr]

/-- Uyar-B threshold for odd `r` is automatic: with
`(p, s, t) = (q, 1, r^c)`, `r` odd prime, the threshold
`2 ^ padicValNat 2 (r^c) < q` holds for every prime `q`
(including `q = 2`); the remaining restriction of that
specialisation is the cardinality shape `A.card = q^v`.  For
`r = 2` the threshold is instead `2^c < q` (not automatic). -/
theorem uyarB_threshold_odd86C3 {q r c : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hr2 : r ≠ 2) :
    2 ^ padicValNat 2 (r ^ c) < q := by
  have hndvd : ¬ 2 ∣ r ^ c := by
    intro h
    have h2r : 2 ∣ r :=
      (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h)
    rcases (Nat.dvd_prime hr).mp h2r with h1 | h1
    · norm_num at h1
    · exact hr2 h1.symm
  rw [padicValNat.eq_zero_of_not_dvd hndvd, pow_zero]
  exact hq.one_lt

/-- Large-cardinality dichotomy delimiting the threshold-tree
endpoints: every cardinality `N` is in a proved large-card
region (`TwoPrimeV7.tiles₂_of_card_gt_snd/fst`, legacy shapes)
or in the exact core region
`N ≤ q^b * r^(c-1) ∧ N ≤ r^c * q^(b-1)` where
`SongWangCoreGap` remains unproved.  Arithmetic only. -/
theorem largeCard_or_core86C3 {q r b c N : ℕ} :
    q ^ b * r ^ (c - 1) < N ∨ r ^ c * q ^ (b - 1) < N ∨
      (N ≤ q ^ b * r ^ (c - 1) ∧ N ≤ r ^ c * q ^ (b - 1)) := by
  rcases lt_or_ge N (q ^ b * r ^ (c - 1) + 1) with h1 | h1
  · rcases lt_or_ge N (r ^ c * q ^ (b - 1) + 1) with h2 | h2
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inl (by omega))
  · exact Or.inl (by omega)

/-! ## §5. Regression (genuine calls, prime `2` included) -/

/-- Singleton tiles with the full complement, in any additive
group: the corrected endpoint's conclusion at the trivial pair. -/
theorem tilesWith_singleton_univ86C3 {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] (x : G) :
    Paqbr82D2.TilesWith ({x} : Finset G) Finset.univ := by
  intro z
  refine ⟨⟨⟨x, Finset.mem_singleton_self x⟩,
    ⟨z - x, Finset.mem_univ _⟩⟩, by simp, ?_⟩
  intro y hy
  change y.1.val + y.2.val = z at hy
  have hx : y.1.val = x := Finset.mem_singleton.mp y.1.2
  apply Prod.ext <;> apply Subtype.ext
  · exact hx
  · rw [← hy, hx]
    abel

/-- Regression: (1) the literal shape fails already at
`q = 2, r = 3, b = c = 1`; (2) the singleton spectral pair in
`ZMod (2^1) × ZMod (3^1)` is nonempty, satisfies the rank bound
via `card_le_both86C3`, and both shores tile explicitly;
(3) exponents `b = c = 2` lie outside the Uyar-A region in both
orderings; (4) `N = 6` at `(q,r,b,c) = (2,3,2,2)` lies in the
core region (`6 ≤ 4*3 ∧ 6 ≤ 9*2`), i.e. outside both
large-card regions. -/
theorem regression86C3 :
    (¬ ∀ A B : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1)),
      Paqbr83C3.SpectralPair2 A B →
      (∃ D, Paqbr82D2.TilesWith A D) ∧
        ∃ D, Paqbr82D2.TilesWith B D)
    ∧ ({(0, 0)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))).card
        ≤ 2 ^ 1 * 3 ^ 1
    ∧ (∃ D, Paqbr82D2.TilesWith
        ({(0, 0)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))) D)
    ∧ ¬ (Squarefree (2 ^ 2) ∨ Squarefree (3 ^ 2))
    ∧ (6 ≤ 2 ^ 2 * 3 ^ (2 - 1) ∧ 6 ≤ 3 ^ 2 * 2 ^ (2 - 1)) := by
  have hspec : Paqbr83C3.SpectralPair2
      ({(0, 0)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1)))
      ({(0, 0)} : Finset (ZMod (2 ^ 1) × ZMod (3 ^ 1))) := by
    refine ⟨rfl, ?_, ?_⟩ <;> intro y hy z hz hyz <;> simp_all
  refine ⟨not_hTwoPrimary_literal,
    (card_le_both86C3 Nat.prime_two (by norm_num) (by norm_num)
      hspec (by simp)).1,
    ⟨Finset.univ, tilesWith_singleton_univ86C3 (0, 0)⟩, ?_,
    by norm_num⟩
  rw [uyarA_region86C3 Nat.prime_two (by norm_num)]
  norm_num

#check @not_hTwoPrimary_literal
#check @not_hSongWang_literal
#check @twoPrimaryCM_nonempty_of_endpoints86C3
#check @card_dvd_of_corrected_endpoint86C3
#check @card_le_both86C3
#check @pureDiff_childCount86C3
#check @mixedDiff_rectangle86C3
#check @fourier2_unit_mul86C3
#check @squarefree_pow_prime_iff86C3
#check @uyarB_threshold_odd86C3
#check @largeCard_or_core86C3
#check @regression86C3

#print axioms spectralPair2_empty
#print axioms not_tilesWith_empty
#print axioms not_hTwoPrimary_literal
#print axioms not_hSongWang_literal
#print axioms nonempty_snd_of_spectralPair2
#print axioms hTwoPrimary_nonempty_of_literal
#print axioms twoPrimaryCM_nonempty_of_endpoints86C3
#print axioms card_dvd_of_corrected_endpoint86C3
#print axioms card_le_both86C3
#print axioms pureDiff_childCount86C3
#print axioms mixedDiff_rectangle86C3
#print axioms fourier2_unit_mul86C3
#print axioms squarefree_pow_prime_iff86C3
#print axioms uyarA_region86C3
#print axioms uyarB_threshold_odd86C3
#print axioms largeCard_or_core86C3
#print axioms tilesWith_singleton_univ86C3
#print axioms regression86C3

end Paqbr86C3
