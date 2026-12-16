<!-- SPDX-License-Identifier: Apache-2.0 -->
# Frontier Exact-Certificate Atlas: Delsarte Kissing Bounds, Bilinear Matrix Multiplication, Farkas Subtree Pruning, and Erdős–Straus Mod-840 Reduction (Pure-`Init` Lean `4.36.0`)

Floating-point LP duals, heuristic tensor factorisations, and ad-hoc integer scans all fail in the same quiet place: a rounding residual or unverified bit flip turns an apparent proof into an unchecked claim. This package closes that gap across four self-contained Pure-`Init` Lean `4.36.0` modules (`130` public theorems, zero external dependencies, zero `Classical.choice`, zero `sorryAx`; every theorem depends strictly on a subset of `{propext, Quot.sound}`).

## What the Lean Kernel Certifies

- **`KissingDelsarteCert.lean` (`56` public theorems):** Exact integer-cleared Gegenbauer recurrence $G_k^{(d)}(t)$ with kernel-checked normalisation $G_k^{(d)}(1) = 1$, homogeneous polynomial ring homomorphisms over $\mathbb{Z}$, universal non-positivity on $[-1, 1/2]$ from factored right-linear / left-linear / sum-of-squares quadratics plus diagonally-dominant residuals (`kissing_cert_nonpos_all_t`), universal exact Delsarte finite-sum upper-bound soundness (`delsarte_kissing_bound_sound`), and pure-`decide` certificates across all `15` dimensions $d \in \{3..16, 24\}$: sharp anchors $d = 8 \implies \tau_8 \le 240$ ($E_8$) and $d = 24 \implies \tau_{24} \le 196{,}560$ (Leech lattice), together with $d = 3..7, 9..16$ matching the Odlyzko–Sloane (1979) Delsarte LP bounds (`13, 25, 46, 82, 140, 380, 595, 915, 1416, 2233, 3492, 5431, 8313`).
- **`BilinearMatMulCert.lean` (`29` public theorems):** Universal soundness of exact $\mathbb{Z}$ sparse active-term verification (`checkMatMulZ_sound`) and carry-free radix-64 packed verification over $\mathbb{F}_2$ (`checkMatMulF2_sound` for `terms.length < 64`), plus kernel-checked 6-index Brent tensor identities for all six schemes: Strassen $\langle 2,2,2\rangle \le 7$ over $\mathbb{Z}$ (`64` entries), Laderman $\langle 3,3,3\rangle \le 23$ over $\mathbb{Z}$ (`729` entries), and $\mathbb{F}_2$ flip-graph schemes $\langle 2,4,4\rangle \le 26$ (`1,024` entries), $\langle 3,3,4\rangle \le 29$ (`1,296` entries), $\langle 3,4,4\rangle \le 39$ (`2,304` entries), and $\langle 4,4,4\rangle \le 47$ (`4,096` entries).
- **`FarkasPrunerCert.lean` (`20` public theorems):** Universal exact integer Farkas infeasibility soundness for non-negative cones (`farkas_nonneg_sound`), mixed equality/inequality linear systems (`farkas_general_sound`), positive denominator-clearing invariance (`farkas_scale_pos_invariant`), decidable verifier soundness (`checkFarkasNonnegBool_sound`), and a concrete kernel-checked packing subtree witness.
- **`ErdosStrausReductionCert.lean` (`25` public theorems):** Multiplicative propagation (`erdos_straus_mul_closed`), `12` explicit parametric polynomial identities, exact elimination of `834/840` residue classes modulo `840` (`erdos_straus_covered_count`, `erdos_straus_mod840_universal`) leaving only the classical six Mordell classes $\{1, 121, 169, 289, 361, 529\} \pmod{840}$, and kernel-checked witnesses for the five hardest primes up to $10^8$.

## Scope Boundaries

- For Delsarte kissing bounds, the Lean kernel certifies polynomial non-positivity on all rational $p/q \in [-1, 1/2]$, exact normalisation $G_k^{(d)}(1) = 1$, coefficient non-negativity, integer floor bounds, and the finite-sum inequality from Schoenberg positivity; Schoenberg's theorem that $\sum_{i,j} G_k^{(d)}(\langle x_i, x_j\rangle) \ge 0$ on $S^{d-1}$ is classical harmonic analysis outside the Pure-`Init` kernel.
- For Erdős–Straus, the Lean kernel certifies the universal `834/840` reduction for all $n \ge 2$ and five concrete hardest prime witnesses; the full exhaustive scan across all `179,468` open-residue primes up to $10^8$ sits in the companion overflow-proof C11 scanner under `theorems/frontier-math-certificates/`.

## Verification

```bash
python3 -I -B ../../scripts/verify_lean_packages.py --package frontier-math-certificates-lean --build
```
