# Fuglede's conjecture in three-prime cyclic groups with one odd prime of exponent one

**Author:** 鼠田源五郎  
**Paper and archive:** https://doi.org/10.5281/zenodo.25688500

This module-native package contains the complete transitive source dependency closure of the two unconditional theorems in `PaqBRC.PaqbrBatch91H1`:

- `paqbr_cyclic_iff91H1`: all nonempty subsets of the cyclic group of order `p^a*q^b*r`, distinct ordered primes `p<q<r`, arbitrary positive `a,b`, including `p=2`.
- `paqbr_cyclic_iff91H1_terminal`: arbitrary odd exponent-one terminal prime `s`, with either other prime possibly two.
- `hTwoPrimary91H1`: the unconditional two-primary endpoint.

The underlying definitions use literal standard additive characters and unique sums. No cardinality-divisibility, relative-size, or unproved supply condition is part of either final theorem. The 16 final modules were compiled in Lean 4.35.0 with Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`; all 16 source hashes matched the delivered logs, with 122 standard axiom reports and an integrated root exit 0. `SOURCE_PROVENANCE.json` identifies the accepted proof source and hashes; three older dependency comments have only development paths removed, not mathematical code. The wrapper and cleaned archive are prepared for independent replay; the supplied logs predate these wrappers. No independent archive replay is claimed here.

## Build

```sh
lake update
lake exe cache get
lake build PaqBRC.PaqbrBatch91H1
lake build Solution Verify
lake env lean Verify.lean
```

`Challenge.lean` contains intentional comparator placeholders and is not part of the default proof build. `Solution.lean` contains no placeholders. `Verify.lean` prints the final axiom dependencies. `comparator.json` lists the two public wrapper theorems for independent comparison.

The original mathematical proof and new Lean code are licensed CC BY 4.0; the vendored `PaqBRC/UyarCyclic` sources retain their original Apache-2.0 license and attribution. AI-assisted development under the author's direction is disclosed in the paper. Only the PAQBR scope is claimed, not arbitrary three-prime exponents or a higher-dimensional result.
