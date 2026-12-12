<!-- SPDX-License-Identifier: Apache-2.0 -->
# Split Four-Cube Antipodal Sphere Cover

Displacing the face ray of a parity-weighted four-dimensional cube and splitting its edge from the corner ray permits a separate orthogonal reflection on each half-cone, raising the certified asymptotic antipodal sphere-covering constant to

$$L \ge \frac{34961521}{63245986} = 0.5527864013\ldots > \frac{11}{20} > \frac{67}{130},$$

and reaching the exact algebraic endpoint $L \ge 1 - 1/\sqrt{5}$ in $\mathbb{Z}[\sqrt{5}]$. That endpoint is sharp among covers preserving the specified corner incidences; the unrestricted asymptotic optimum and independent mathematical review remain open.

**Originating Public Study (under open review):** [`Foundation-0/incentre-lattices#121`](https://github.com/Foundation-0/incentre-lattices/pull/121) at commit [`15ea5092928591a945de74a801ba93812c4ddae5`](https://github.com/Foundation-0/incentre-lattices/commit/15ea5092928591a945de74a801ba93812c4ddae5) ([`studies/nonsimplex_sphere_cover/REPORT.md`](https://github.com/Foundation-0/incentre-lattices/blob/15ea5092928591a945de74a801ba93812c4ddae5/studies/nonsimplex_sphere_cover/REPORT.md)). Uses the sphere-covering normalization of Kalai (arXiv:1505.04952, §4.4) and the block-repetition reduction from Cinna Davis's *Solved conjectures*.

**Verification & Provenance Scope:** `verify_exact_q.py` and `odd.py` locally verify the exact rational and $\mathbb{Z}[\sqrt{5}]$ four-cube certificates, the 8D lift, the negative controls, and the $m = 6, 8$ algebraic obstructions. The finite-dimension repetition comparisons, `SmolLM2-135M` neural quantization numbers, and dyadic rank controls reported below are **provisional upstream summaries from `incentre-lattices#121` (under open review) and are not re-established by this dossier's verifier**.

## Exact Construction and Certificates

Index $\mathbb{R}^4$ coordinates $0,\dots,3$ with mates $(0,1)$ and $(2,3)$, signature $\eta=(1,1,-1,-1)$, sign vector $s\in\{\pm 1\}^4$, parity $\epsilon=\prod_j s_j$, and corner ray $w_j = s_j(1 + t\epsilon\eta_j)$. Each flag $(i,j,l,k)$ splits into two tetrahedral cones $\operatorname{pos}(w,B,D,A)$ and $\operatorname{pos}(B,P,D,A)$ assigned to cell $(i, s_i)$, where $A=s_i e_i$, $D=A+s_j e_j$, and $P,B$ lie in the displaced half-orthants (`768` cones across `8` antipodal cells).

- **Baseline replay ($t=1/8$, $C=63/130$, $L=67/130$):** `512` ordered cone pairs, `32,768` generator pairs, `64` tight zeros, minimum positive slack exactly `19/1040`.
- **Rational split cover ($t=1292/5473$, $C=28284465/63245986$):** `1,536` paired facets with strictly opposite cofactor-normal signs, Cramer-rule inverse verified on every chart, `73,728` ordered cone pairs and `1,179,648` generator-pair bilinear checks $x\cdot y + C\,x\cdot Ry \ge 0$ (`2,304` tight zeros), giving $L = 34961521/63245986 > 11/20$.
- **Algebraic endpoint ($t=\sqrt{5}-2$, $C=1/\sqrt{5}$):** Verified in exact denominator-cleared $\mathbb{Z}[\sqrt{5}]$ arithmetic across `1,536` facets and `1,179,648` generator pairs (`6,784` zeros, every zero strictly improving as $C$ increases because $x\cdot y < 0$ and $x\cdot Ry > 0$), confirming $L \ge 1 - 1/\sqrt{5}$ is the supremum of rational bounds in this family.
- **Eight-dimensional lift ($C_8 = 29/40$, $L \ge 11/20$):** Two dominant four-blocks with $R_8 = \operatorname{diag}(R,-I_4)$ pass `147,456` ordered cone pairs and `2,359,296` lifted generator-family checks with `0` tight zeros.
- **Negative controls:** Deliberately removing one cone (`missing_cone`), supplying a non-isometry (`nonisometry`), and overshooting to $t=1/4$ (`overshot_tau`) are all rejected.

## Honest Obstructions and Scope Boundaries

- **Single-tier higher-dimension obstructions ($m = 6, 8$):** Unsplit balanced parity cubes fail the mixed full/partial bilinear derivative at $t=1/8$ (`B_mixed = -9/40` for $m=6$, `-157/416` for $m=8$) and violate the target partial diameter directly at $t=1/4$ (`B_partial = -67/119` for $m=6$, `-1565/1564` for $m=8$, raw partial cosines `-3/5` and `-5/7`).
- **Finite-dimension repetition loss:** Although the split four-cube beats the earlier $t=1/8$ block across $n \in \{5,6,7,8,9,12,16\}$, block repetition loses to the simplex in those finite dimensions, whereas direct six-cycle deformations beat the simplex in every row.
- **Mixed neural quantization readout (`HuggingFaceTB/SmolLM2-135M`, offline CPU):** Across `5,308,416` weights and a 128-token prefill cache at 3 bits/scalar, the $m=4$ cover improves cache attention KL (`0.73853` vs. `0.76841` nats for nearest axis) but worsens weight p99.9 chord error (`1.06166` vs. `0.96045`) and weight MSE (`0.01577` vs. `0.01539`), with $D_4$ (`0.00822`) and $E_8$ leading single-stage MSE; $m=8$ shows the same trade-off.
- **Dyadic rank control scope:** The robust cut-rank theorem is evaluated only on shared-index identity controls ($Y=I_{128}, q=8, G=0$), where exact elimination and singular-value ranks agree on all `84` controls; no general-tensor rank guarantee follows for transformer weights.

## Verification

Standard-library Python only, zero floating-point arithmetic:

```bash
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  PYTHONDONTWRITEBYTECODE=1 python3 $flags theorems/split-four-cube-sphere-cover/verify_exact_q.py
done
```
