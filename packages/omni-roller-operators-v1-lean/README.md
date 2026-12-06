<!-- SPDX-License-Identifier: Apache-2.0 -->
# Omnidirectional Roller & Holonomic Actuation Operators (`OmniRollerOperators`, Pure-`Init` Lean `4.36.0`)

A rolling constraint that removes one lateral degree of freedom forces every sideways manoeuvre into a multi-arc commutator detour whose path length grows like $1/\sqrt{\delta}$ or $1/\epsilon$. Breaking that constraint with free-spinning peripheral rollers or redundant four-wheel actuation replaces non-holonomic steering with a full-rank linear velocity map, yet introduces a sharper design tension: nullspace actuation can eliminate gear backlash and even shave peak wheel load through negative minimax preload, or it can push a tyre across its Kamm friction circle and leak parasitic effort.

This package certifies `282/282` public theorems in `OmniRollerOperators.lean` (`157` domain theorems across five operator families `R1`–`R5` plus `125` axiom-free arithmetic and reflective polynomial-ring core theorems), every one depending on zero axioms (`[]` literal).

## What the Lean Kernel Certifies

- **`R1` Pfaffian Obstruction vs. Full-Rank Holonomic Span & Commutator Penalty:** Exact non-holonomic lateral velocity obstruction across rational Pythagorean headings, full-rank three-omni ($\mathbb{Q}(\sqrt{3})$ and Pythagorean) and four-Mecanum velocity synthesis, and exact $L_{\mathrm{lb}}^2/\delta^2 = 4R/\delta$ two-arc and $4/(\kappa\epsilon)$ four-step commutator scaling bounds.
- **`R2` Redundancy Nullspace, Minimum-Slip Pythagoras & Singularity Witnesses:** All four Moore–Penrose equations for four-wheel Mecanum actuation, exact integer Parseval decomposition $4\|u\|^2 = \|Mu\|^2 + (n_0 \cdot u)^2$, strict minimum-slip optimality at $\alpha = 0$ ($\|J^+ v + \alpha n_0\|^2 = \|J^+ v\|^2 + 4\alpha^2$), wrong-null sign regression witness producing pure yaw drift, and five constructive rank-deficient roller-alignment obstructions (all-$+45^\circ$ Mecanum, mirrored Mecanum, skid-steer, collinear three-omni, and zenith-collapsed ballbot).
- **`R3` Controlled Nullspace Preload vs. Kamm Friction-Circle Saturation:** Constructive 1-D Helly interval necessity and sufficiency for four-wheel preload placement, deadzone elimination at zero velocity error, forced-negative minimax preload cutting peak wheel load from $3$ to $2$, empty feasible-window obstruction, and 2-D lateral-disturbance Kamm saturation rejecting scalar-safe preloads.
- **`R4` Hexagonal Active Roller-Bed Multi-Payload Superposition:** Eisenstein norm multiplicativity over $\mathbb{Q}(\sqrt{3})$, radial and tangential rigidity across disjoint hexagonal cells, exact rosette inertia, zero-drift rational Cayley $SE(2)$ transport versus Euler radius inflation, stale-centroid handoff torque leak, and shared-cell Apollonius/variance scrub lower bounds.
- **`R5` Spherical Cayley Holonomy & Dual-Gram Isomorphism:** Denominator-cleared homogeneous 3-D and 4-D spherical Cayley retractions with zero norm drift, spherical tangent projector Pythagoras, and the exact algebraic isomorphism between Mecanum $\operatorname{row}(J) \oplus \ker(J)$ and Dual-Gram $P_b \oplus P_{\mathrm{null}}$ subspace compilation.

## Scope Boundaries

- Lean certifies the exact integer and rational kinematic identities, Kamm/Helly inequalities, Cayley sphere retractions, and constructive rank/scrub obstructions (`282/282 []`).
- Companion floating-point ODE simulations (28.29x parallel-park penalty, 100-step backlash-vs-Kamm RMSE trajectories, and 256-trial energy-matched ring permutations) live outside the kernel.

## Verification

```bash
python3 -I -B ../../scripts/verify_lean_packages.py --package omni-roller-operators-v1-lean --build
```
