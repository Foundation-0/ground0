<!-- SPDX-License-Identifier: Apache-2.0 -->
# Wilkinson storage thresholds, logit margins and folds in tied updates

Rounding can make the smaller eigenvalue of a symmetric block vanish while leaving the block positive semidefinite. Changing the two diagonal entries independently can take the determinant below zero. The same rounding cells also decide when two attracting targets can share a stored state.

**Originating public study (open)** [`Foundation-0/f0#96`](https://github.com/Foundation-0/f0/pull/96) at [`8817042153f75a2f3eeba1dcac3905ba6a5fd496`](https://github.com/Foundation-0/f0/commit/8817042153f75a2f3eeba1dcac3905ba6a5fd496) ([`studies/lowbit-wilkinson-caustic-cliffs/`](https://github.com/Foundation-0/f0/tree/8817042153f75a2f3eeba1dcac3905ba6a5fd496/studies/lowbit-wilkinson-caustic-cliffs)). The arguments are in [`PROOFS.md`](https://github.com/Foundation-0/f0/blob/8817042153f75a2f3eeba1dcac3905ba6a5fd496/studies/lowbit-wilkinson-caustic-cliffs/PROOFS.md), [`SHARED_CELLS.md`](https://github.com/Foundation-0/f0/blob/8817042153f75a2f3eeba1dcac3905ba6a5fd496/studies/lowbit-wilkinson-caustic-cliffs/SHARED_CELLS.md).

## Loss of strict positivity

Take a positive grid point $a$, $0<d\le a$, diagonal $a+d$ and off-diagonal $a-d$. The eigenvalues are $2a,2d$. With nearest rounding, saturation and ties to even rank, the stored entries coincide exactly when $d<d^*=\min(g_-,g_+)/2$ or $d=d^*$ at even rank, where $g_\pm$ are adjacent gaps and a missing successor has infinite gap.

For E2M1, E5M2, E4M3, BF16, FP16, FP32 and FP64 the respective precisions are $2,3,4,8,11,24,53$. Above the minimum normal, $e=\lfloor\log_2 a\rfloor$ gives $d^*=2^{e-p-1}$ at powers of two and $2^{e-p}$ elsewhere. At or below the minimum normal $2^L$, gradual underflow gives $2^{L-p}$. The symmetric INT2, INT3 and INT4 grids give half the step. This extends the [binary64 calculation](../binary64-storage-walls-sound-abstention/README.md).

For unequal diagonals $a-3g/4,a+g/4$ and off-diagonal $a-3g/8$, with $g=g_-$ and $a\ge2g$, the positive definite input stores with determinant $-ag$. To find the least safe diagonal shift after storage, test the ordered diagonal midpoints and their right limits against the required eigenvalue floor. The infimum can be excluded at a tie, and saturation can prevent repair.

## A margin, a smooth fold and a rounded orbit

Independent coefficient errors bounded by $b_{ik}$ can reduce the logit gap of winner $i$ over rival $j$ by exactly $\sum_k |x_k|(b_{ik}+b_{jk})$. Opposite corners attain the bound. A unique winner survives every allowed perturbation iff each gap strictly exceeds its own bound.

At a fixed point of $F_\mu(h)=h+\alpha(\mu-h^2)$, $\alpha>0$, one has $(1-F_\mu')^2=4\alpha^2\mu$. On a grid of smallest positive step $\delta$, both roots for $\mu>0$ round to zero iff $\mu\le\delta^2/4$. The rounded origin stays fixed iff $|\alpha\mu|\le\delta/2$. Even a contraction $h\mapsto\pm r h$ on $[-a,a]$, $0\le r<1$, can fix or exchange the endpoint codes after rounding, exactly for $(1-r)a<g_-/2$ or equality at even rank.

For a symmetric unit-step INT4 block $B\succ I$, take $T_\pm(h)=Q(h-B(h-c\mp v)/4)$, $c=(1,1)$, $v=r(1,-1)$ and $r\in\{3/4,1,5/4,3/2\}$. The two maps share a fixed state iff $r=3/4$ and $\lVert B(1,-1)^\top\rVert_\infty=2$. Then $c$ works. The study's Walsh-transformed pair has no such state. This classification concerns those maps and the common start, with no trained-network claim.

## Verification

Standard-library Python 3.12. The certificate records 91,780 checks, including 26,290 before the paired and spectral experiments, and 15 rejected mutations. The shared-state sweep covers 226 matrices and 406,800 joint tests. The paired experiments use synthetic inputs. The verifier and certificate are byte-identical to the pinned study.

```bash
cd theorems/lowbit-wilkinson-caustic-cliffs
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify_wilkinson_caustic.py
  sha256sum -c SHA256SUMS
done
sha256sum -c SHA256SUMS
```

| Certificate | SHA-256 |
|---|---|
| [`WILKINSON_CAUSTIC_CERT.json`](WILKINSON_CAUSTIC_CERT.json) | `cbf4042e4b8a33f52fdd5733062c39982fb019618c267a9f98f886286d265a2b` |
