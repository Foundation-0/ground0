# Weight-6 qLDPC Exact Branch-and-Bound Pruning and 12-Port $\mathbb{Q}[i]$ Coupler Cliff Certificates

Exact minimum-weight logical operator certification for weight-6 girth-6 quantum LDPC codes relies on aggressive branch-and-bound pruning — half-weight stabilizer overlap pruning, pairwise-disjoint unsatisfied-check packing lower bounds, and tight-packing complement bans — and any bug in those pruning guards would silently drop a true minimum-weight logical. Alongside that GF(2) code-distance certifier, the hardware layer faces a parallel floating-point failure mode: an active-defect $2\times 2$ parasitic block in a 12-port dual-plaquette $\mathbb{Q}[i]$ coupler array has a strictly negative exact determinant while IEEE-754 binary64 round-to-nearest-even flips its Schur pivot positive (`+1/2 > 0`), hiding a non-passive port mode and underestimating cross-plaquette crosstalk by more than $282\times$. This two-module package proves both sides in Pure-`Init` Lean `4.36.0`.

## Pure-`Init` Lean `4.36.0` Verification (`2` proof modules)

All `29/29` public theorems (`0` private helpers) compile against Lean `4.36.0`'s core `Init` prelude alone (`packages = []`, zero Mathlib, zero `omega`, zero `sorry`, zero `native_decide`) with axioms strictly inside `{propext}` (`15 []`, `14 [propext]`, `0 [Quot.sound]`) and pass cold kernel replay under `leanchecker --fresh` (`3/3` modules, including `VerifyAxioms`):

- **`HalfWeightPruning.lean` (`22` public theorems):** bitwise XOR Hamming-weight identity (`wt_xor_add_two_and`), stabilizer half-weight overlap pruning soundness (`min_weight_stab_overlap_le_half`, `min_weight_stab_overlap_le_div2`), mask weight splitting and disjoint union additivity (`wt_split_by_mask`, `length_zeros`, `length_bor`, `length_unionAll`, `wt_band_zeros`, `wt_band_bor_disjoint`), disjoint unsatisfied-check packing lower bound and tight-packing complement ban (`odd_overlap_ge_one`, `validPacking_lengths`, `validPacking_union_lb`, `disjoint_packing_lower_bound`, `disjoint_packing_tight_ban`), normal-subgroup even-projection kernel membership (`even_coset_intersection_in_kernel`), cleared-denominator $kd^2/n$ frontier inequalities (`fom_obj1_closure_15_exact`, `fom_gb_z105_beats_gross`, `fom_gb_z126_beats_gross`, `fom_na_z42_beats_gross`, `fom_na_z42_beats_abelian_z126_same_n`, `fom_bravyi_and_z36x4_beat_na_z42`), and the $\mathbb{Z}_{36} \times \mathbb{Z}_4 \not\cong \mathbb{Z}_{12} \times \mathbb{Z}_{12}$ exponent witness (`z36x4_not_isomorphic_z12x12_exponent`).
- **`DualPlaquetteCouplerQi.lean` (`7` public theorems):** exact Gaussian-integer $\mathbb{Z}[i]$ scalar Cayley passivity identity (`zi_cayley_passivity_identity`), exact binary64 input representability (`cliff_inputs_exact_binary64`), strict negative determinant (`cliff_exact_det_negative`), tie-free IEEE-754 RNE quotient and product uniqueness (`cliff_rne_quotient_unique`, `cliff_rne_product_unique`), exact binary64 Schur pivot sign flip (`cliff_ieee754_schur_flips_positive`), and the negative port quadratic-form witness with $>282\times$ crosstalk ratio (`cliff_port_witness_and_crosstalk_ratio`).

## Scope and Provenance

- **Upstream provenance:** [`Foundation-0/math0#109`](https://github.com/Foundation-0/math0/pull/109) at commit [`fe4eb8c58e1f28beb71973addc1d3ae97052921c`](https://github.com/Foundation-0/math0/commit/fe4eb8c58e1f28beb71973addc1d3ae97052921c) (`Apache-2.0`).
- **Hosting adaptation:** To satisfy `ground0`'s zero-`omega` and `axioms ⊆ {propext}` purity rule, `omega` steps in `HalfWeightPruning.lean` and `DualPlaquetteCouplerQi.lean` are replaced with direct `Nat`/`Int` algebraic proofs (`0` `Quot.sound`). Every public theorem statement and namespace is preserved verbatim.
- **Scope boundary:** The Lean theorems verify the exact GF(2) pruning guards, rational $kd^2/n$ comparisons, and exact 12-port $\mathbb{Z}[i]$ / IEEE-754 RNE Schur-flip certificates. Full C11 branch-and-bound code-distance search logs and 12-port network-parameter sweeps live in the upstream pull request.

## Reproducing Everything

```bash
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env lean VerifyAxioms.lean
LEAN_NUM_THREADS=1 lake env leanchecker --fresh HalfWeightPruning
LEAN_NUM_THREADS=1 lake env leanchecker --fresh DualPlaquetteCouplerQi
LEAN_NUM_THREADS=1 lake env leanchecker --fresh VerifyAxioms
```
