<!-- SPDX-License-Identifier: Apache-2.0 -->
# Ordered $\mathbb{Z}[\sqrt{2}]$ Incentre Shell Bridge and Cyclic $(23, 8, 5)$ Constant-Weight Code Closure (Pure-`Init` Lean `4.36.0`)

`IncentreCWCBridge.lean` bridges the constructive $\mathbb{Z}[\sqrt{2}]$ geometry of the truncated cube and incentre contact framework to binary constant-weight packings $A(24, 8, 6)$, certifying `243/243` public theorems with `[]` empty axioms in Pure-`Init` Lean `4.36.0`.

## What the Lean Kernel Certifies

- **Constructive $\mathbb{Z}[\sqrt{2}]$ order & shell clearance:** Constructive 2-adic irrationality of $\sqrt{2}$, quadrant-complete `ZSqrt2.Nonneg` ordering, `ZSqrt2.silverC_sq_eq_two_silverR_sq` ($c^2 = 2r^2$), and `silverR_cwc_clearance` proving $4c^2 = 8r^2 = 24 - 16\sqrt{2} \le d^2_{\mathbb{Z}[\sqrt{2}]}$ for weight-`6` codewords with overlap $\le 2$.
- **Sharp $(23, 8, 5)$ link attainment and local obstruction:** `CyclicLink.a23_link_upper` ($|L| \le 23$), `CyclicLink.a23_link_attained` via `{0, 1, 3, 8, 14} mod 23`, and the $d_0 = 18$ single-coordinate obstruction explaining why Johnson's per-coordinate degree bound stalls at $23 + 69 = 92$.
- **19-orbit integer triple duality on the cyclic link:** Using a `D = 1000` triple-duality certificate (`23 * 2608 = 59984 < 60000`), `cyclicC1_extension_le_59` and `cyclicC1_total_le_82_le_88` prove $|C_0| \le 59$ and $|C| \le 82 \le 88$ for the cyclic link.

## Scope Boundaries

- The $|C_0| \le 59$ / $|C| \le 82 \le 88$ bound holds specifically for the unique (up to $\mathrm{AGL}(1, 23)$) cyclic `(23, 8, 5)` link `{0, 1, 3, 8, 14} mod 23`; closing arbitrary non-cyclic `(23, 8, 5)` packings of size `23` remains open, so unconditional $A(24, 8, 6) \le 88$ is not claimed.
- Also submitted as [Foundation-0/incentre-lattices#115](https://github.com/Foundation-0/incentre-lattices/pull/115).

## Verification

```bash
python3 -I -B ../../scripts/verify_lean_packages.py --package incentre-cwc-bridge-lean --build
```
