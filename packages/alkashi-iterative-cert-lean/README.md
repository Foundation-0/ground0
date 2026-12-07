<!-- SPDX-License-Identifier: Apache-2.0 -->
# al-Kāshī Cubic Contraction, Sexagesimal Conjugacy, and Telescopic Error Absorption (Pure-`Init` Lean `4.36.0`)

Jamshīd al-Kāshī's fixed-point computation of $\sin(1^\circ)$ in *Risālat al-Watar wa-l-Jayb* (1427 CE) rests on an exact rational cubic contraction $T_{c,D}(x) = (x^3 + c)/D$ with Lipschitz constant $\rho = 3B^2/D$ on $[0, B]$, so its historical sexagesimal table, its literal $D = 45$ form, and its unit-circle normalisation are conjugate faces of the same convergence mechanism once the factor-of-$60$ scaling is preserved.

`AlKashiIterativeCert.lean` certifies `295/295` public theorems in Pure-`Init` Lean `4.36.0` (`[]` empty axioms throughout).

## What the Lean Kernel Certifies

- **Exact rational arithmetic & general contraction:** `QFrac` (`0 < den`), zero-axiom multivariate polynomial normalisation (`qexpr_eq_of_norms`), `qcube_sub_factor`, `cubicOp_contraction`, fixed-point error iteration, and `cauchy_range_bound`.
- **Three regimes and the $60\times$ conjugacy catch:** Literal $D = 45$ ($\rho = 1/540$ on $[0, 1/6]$; $49/37500 < 1/600$ on $[0, 7/50]$), sexagesimal $R = 60$ ($D = 2700, B = 6/5$) and unit-circle $D = 3/4, B = 1/50$ ($\rho = 1/625$), plus explicit counterexamples showing $c = 900\sin(3^\circ)$ breaks conjugacy whereas $c = 54000\sin(3^\circ)$ preserves it.
- **Radical enclosure, monotone sandwich, and depth-$L$ telescopic bounds:** Rational square brackets enclosing $\sin(3^\circ)$ inside `[52335956242, 52335956244] / 10^12`, `fixed_point_sandwich_four` trapping any fixed point inside sexagesimal cell `1;02,49,43,11,14` (`[814259474, 814259475] / 777600000`), all-$k$ base-60/base-10 bounds (`sexagesimal_precision_all_k`, `decimal_precision_all_k`), and depth-$L$ defect absorption (`telescopic_error_absorption_stageA`, `telescopic_uniform_ceiling_stageB`, `alkashi_telescopic_uniform_ceiling_625`).

## Scope Boundaries

- Lean verifies the exact rational algebraic contractions, radical-square enclosures, and telescopic error bounds; identifying the radical algebraic form with transcendental $\sin(3^\circ)$ and the unit-circle fixed point with $\sin(1^\circ)$ is classical trigonometric context outside the kernel.
- Also submitted as [Foundation-0/bayt-al-hikma#28](https://github.com/Foundation-0/bayt-al-hikma/pull/28).

## Verification

```bash
python3 -I -B ../../scripts/verify_lean_packages.py --package alkashi-iterative-cert-lean --build
```
