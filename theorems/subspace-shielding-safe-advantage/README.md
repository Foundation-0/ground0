<!-- SPDX-License-Identifier: Apache-2.0 -->
# Pointwise subspace shielding and the sign of a policy update

An edit can write into a protected subspace while vanishing on every input from it. A second distinction arises when the edit is a policy update. Zeroing the coefficient of a wrong answer still lets the other answers move its probability.

**Originating public study (open)** [`Moissanite-Labs/transverse-interp#27`](https://github.com/Moissanite-Labs/transverse-interp/pull/27) at [`bb737de710e98e031512a0ab3095ca2037ad8ecb`](https://github.com/Moissanite-Labs/transverse-interp/commit/bb737de710e98e031512a0ab3095ca2037ad8ecb) ([`studies/subspace-shielding-safe-advantage/`](https://github.com/Moissanite-Labs/transverse-interp/tree/bb737de710e98e031512a0ab3095ca2037ad8ecb/studies/subspace-shielding-safe-advantage)). The arguments are in [`PROOFS.md`](https://github.com/Moissanite-Labs/transverse-interp/blob/bb737de710e98e031512a0ab3095ca2037ad8ecb/studies/subspace-shielding-safe-advantage/PROOFS.md).

## Three projections

Let $P$ project orthogonally onto $U\subseteq\mathbb R^d$, $N=I-P$ and $X$ be a proposed square edit. Deleting the forbidden orthogonal blocks gives the unique Frobenius-nearest edit in each case.

| Requirement | Edit |
|---|---|
| Preserve $U$ as a subspace | $X-NXP$ |
| Vanish on $U$ | $XN$ |
| Also forbid output in $U$ | $NXN$ |

When each base layer preserves $U$, agreement on $U$ after every word of layers, including singletons, is equivalent to $E_jP=0$ for every edit. The right mask restores the block $PXN$. Its squared norm is the exact gain in retained squared Frobenius norm over two-sided masking. With $u=\dim U$ and proposal rank at most $r$, the sharp rank gain is $\min(r,u,d-u)$. A base layer that sends protected inputs outside $U$ can break the composition argument.

## From rewards to probability

For accepted indices $C$ and wrong indices $W$, the nearest sign-constrained coefficients to $a_i$ are $\max(0,a_i)$ on $C$ and $\min(0,a_i)$ on $W$. For centred rewards in $\{0,\alpha,1\}$ with counts $n_0,n_\alpha,k$, the middle tier gets positive weight exactly when $\alpha n_0>(1-\alpha)k$.

For score matrices $g_i$ write $h_i=g_iN$ and $K_{ji}=\langle h_j,h_i\rangle_F$. The projected step $\eta\sum_i z_i h_i$, $\eta>0$, has nonpositive directional derivatives of all monitored wrong log-probabilities iff $K_{W,:}z\le0$. For affine logits concavity extends the guarantee to every positive step on that ray. For nonlinear features the derivative alone gives only local information.

Across 20,343 multisets on the quarter grid, 78,533 of 271,315 entries were wrong and positively weighted before clipping at threshold one, zero afterwards. In a separate synthetic policy experiment, the probability of partial credit still rose on 282 of 3,200 guarded steps.

## Verification

Standard-library Python 3.12. The certificate includes 6,561 signed tuples and 15 rejected controls. The independent replay checks 100 dense edit runs and 60 multiplicative policy runs, with all means, on synthetic data. The verifier and certificate are byte-identical to the pinned study. The [MIT license](LICENSE) covers the files from the study.

```bash
cd theorems/subspace-shielding-safe-advantage
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify.py | cmp - CERT.json
  python3 $flags check_replay.py
done
sha256sum -c SHA256SUMS
```

| Certificate | SHA-256 |
|---|---|
| [`CERT.json`](CERT.json) | `522c6f0ca64f8f6be8ff12b9ed2131b448a84f27dc976bcf5e3d8426bb27801f` |
