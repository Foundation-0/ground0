<!-- SPDX-License-Identifier: Apache-2.0 -->
# Cancellation and resonance when a rounded weight is reused

For the step $\operatorname{diag}(1,-1)$ and shear errors $e\sigma_j e_1e_2^\top$, the exact upper defect after $T$ steps is $e\sum_{j<T}(-1)^j\sigma_j$. Reuse cancels at even depth. Alternating the signs gives $Te$.

**Originating public study (open)** [`Moissanite-Labs/transverse-interp#28`](https://github.com/Moissanite-Labs/transverse-interp/pull/28) at [`c09dd9bea895811e87d520f249178a2a3647d0f1`](https://github.com/Moissanite-Labs/transverse-interp/commit/c09dd9bea895811e87d520f249178a2a3647d0f1) ([`experiments/looped_quant_resonance/`](https://github.com/Moissanite-Labs/transverse-interp/tree/c09dd9bea895811e87d520f249178a2a3647d0f1/experiments/looped_quant_resonance)). The arguments are in [`THEORY.md`](https://github.com/Moissanite-Labs/transverse-interp/blob/c09dd9bea895811e87d520f249178a2a3647d0f1/experiments/looped_quant_resonance/THEORY.md), [`GAUGES.md`](https://github.com/Moissanite-Labs/transverse-interp/blob/c09dd9bea895811e87d520f249178a2a3647d0f1/experiments/looped_quant_resonance/GAUGES.md), [`NONLINEAR.md`](https://github.com/Moissanite-Labs/transverse-interp/blob/c09dd9bea895811e87d520f249178a2a3647d0f1/experiments/looped_quant_resonance/NONLINEAR.md).

## What propagates

Write $B_j=A_j+E_j$ and $A_{t:s}=A_{t-1}\cdots A_s$, with empty product $I$. Telescoping gives

$$
B_{T:0}-A_{T:0}=\sum_{j<T} A_{T:j+1}E_j B_{j:0}.
$$

For fixed nominal steps and errors centred conditional on the past, the summands acting on a fixed input are orthogonal in mean square when the products have finite second moments. With $y_j=B_{j:0}x_0$ the mean squared error is $\sum_j\mathbb E\lVert A_{T:j+1}E_jy_j\rVert_2^2$. A reused error can violate conditional centring. With nominal identity and a single square-zero shear, tied signs give magnitude $T|e|$ on $e_2$, independent fair signs give root mean square $\sqrt T|e|$.

## One stored copy

Take $m=(-1,1,1,1)^\top$, $H=I-mm^\top/2$, $u=(1,-1,3,-1)^\top/4$, $v=(1,1,0,0)^\top$ and $W=uv^\top$. The Walsh symmetry fixes $W$ and reverses its unit-tick rounding residual $\Delta W=mv^\top/4$. Every product of two factors drawn from $W,\Delta W$ vanishes. Alternating identity and Walsh conjugation of the stored copy gives full discrepancy $(T\bmod 2)\alpha\Delta W$ relative to $(I+\alpha W)^T$.

## What changes first

The stable Jordan block $(1-\delta)I+Ke_1e_2^\top$ with $0<\delta<1$, $K>0$ reaches multiplier one at reverse coupling $\delta^2/K$. A changed winner instead requires a propagated pairwise margin to cross zero or lose a tie. With continuous scalar state, $b>0$, $w\ge0$ and $\operatorname{sign}(0)=0$, the map $(h+b-w\operatorname{sign}h)/2$ has a locally attracting alternating pair iff $w>3b$. The plus-sign map has two attracting fixed points iff $w>b$. The [rounded-state study](../lowbit-wilkinson-caustic-cliffs/README.md) rounds the state as well.

The four-grid sweep tests weight rounding at fixed scale. The binary64 [paired panel](panel.json) uses synthetic inputs and separate reference trajectories for damping. Its measurements give no general ordering of tied and fresh errors.

## Verification

Standard-library Python 3.12. The certificate records 2,344 checks. The script verifies the panel and certificate bytes, independent controls and source mutations in four isolated modes, including optimisation with warnings treated as errors. The verifier and certificate are byte-identical to the pinned study. The [MIT license](LICENSE) covers the files from the study.

```bash
cd theorems/looped-quant-resonance
bash check.sh
sha256sum -c SHA256SUMS
```

| Certificate | SHA-256 |
|---|---|
| [`certificate.json`](certificate.json) | `dfe7df1293e439139559431758ac9bfbbe49bb97564b3ac2adcd6e424af02e7b` |
