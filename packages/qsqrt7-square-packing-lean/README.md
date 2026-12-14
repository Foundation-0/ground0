# Exact $\mathbb{Q}(\sqrt{7})$ Unit-Square Packing, Stabbing Rack, and Krzyż Certificates

Unit-square packings at $n \in \{5, 10, 18\}$ sit right on algebraic boundaries where ordinary `binary64` clearance checks can lose sign when two tilted squares meet near tangency. Working directly in cleared-denominator quadratic integer arithmetic $\mathbb{Z}[\sqrt{d}]$ removes floating-point tolerance from both feasibility and failure certificates: for $n = 18$, the side length $s(18) = (7 + \sqrt{7}) / 2$ satisfies the minimal polynomial $4s^2 - 28s + 42 = 0$, sits strictly below the rack cap, and admits both eight-tilt and six-tilt exact packing certificates together with shrunk-box and overlap counterexamples that fail cleanly in the kernel.

Alongside the square-packing certificates, [`QSqrt7PackingCerts.lean`](QSqrt7PackingCerts.lean) establishes universal rational-tangent stabbing and wall-chord inequalities, certifies the 48 close pairs and minimum squared distance below $1/2$ in the 21-point stabbing rack, and verifies the Krzyż contour margin and Laguerre ODE identities for $k = 1, \dots, 8$.

## Pure-`Init` Lean `4.36.0` Verification (`QSqrt7PackingCerts.lean`)

All `27/27` public theorems (`0` private helpers) compile against Lean `4.36.0`'s core `Init` prelude alone (`packages = []`, zero Mathlib, zero `omega`, zero `sorry`, zero `native_decide`) with **literal `[]` kernel axioms** (`27 []`, `0 [propext]`, `0 [Quot.sound]`) and pass cold kernel replay under `leanchecker --fresh` (`2/2` modules: `QSqrt7PackingCerts`, `VerifyAxioms`):

- **Constructive order and $\mathbb{Z}[\sqrt{d}]$ sign exclusivity:** `nat_mul_assoc_af`, `nat_add_mul_af`, `nat_mul_lt_mul_left_af`, `nat_ble_succ_zero`, `nat_ble_asym`, `intLtBool_asym`, `zsqrt_zero_not_pos`, `zsqrt_pos_neg_exclusive`.
- **Stabbing and wall-chord inequalities:** `tangent_sum_ge_one_nat`, `five_twelfths_gt_sqrt2_minus_1`, `wall_pair_terminal_tangent_ineq`, `rack21_has_48_close_pairs`, `rack21_min_dist_sq_lt_half`.
- **Exact $s(5)$, $s(10)$, and $s(18) = (7 + \sqrt{7})/2$ packings and negative controls:** `s18_minimal_poly`, `s18_cauchy_schwarz_and_unit_norm`, `sqrt7_rational_enclosure`, `s18_strictly_below_rack_cap`, `s5_s10_tilted_unit_norm`, `s5_s10_rational_enclosure`, `s5_exact_packing_cert`, `s10_exact_packing_cert`, `s18_eight_tilt_exact_packing_cert`, `s18_six_tilt_exact_packing_cert`, `s18_eight_tilt_shrunk_fails_cert`, `s18_eight_tilt_overlap_fails_cert`.
- **Krzyż Laguerre extremal identities:** `krzyz_contour_margin_exact`, `krzyz_laguerre_k1_to_k8_ode_cert`.

## Scope and Provenance

- **Upstream provenance:** [`Foundation-0/incentre-lattices#123`](https://github.com/Foundation-0/incentre-lattices/pull/123) at commit [`6358d9fdecdb2ef2314c512c2118ad68ea30a639`](https://github.com/Foundation-0/incentre-lattices/commit/6358d9fdecdb2ef2314c512c2118ad68ea30a639) (`MIT` license).
- **Scope boundary:** The Lean module certifies the stated algebraic identities, finite packing configurations, negative controls, stabbing-rack pair counts, and finite-order Krzyż Laguerre ODE checks over exact integers; global optimality of $s(18)$ over all continuum placements and the full Krzyż conjecture are not claimed. Numerical `binary64` cliff sweeps and companion Python verifiers live in the upstream pull request.

## Reproducing Everything

```bash
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env lean VerifyAxioms.lean
LEAN_NUM_THREADS=1 lake env leanchecker --fresh QSqrt7PackingCerts
LEAN_NUM_THREADS=1 lake env leanchecker --fresh VerifyAxioms
```
