<!-- SPDX-License-Identifier: Apache-2.0 -->
# Exact Binary64 Storage Walls, the Collapse Angle, and the Narrowest Sound Abstention Band

When the sign of a stability operator is a cancellation between stored numbers, storage is a projection onto the rounding lattice rather than a small perturbation, and the boundary can be written down exactly. A cancelling symmetric block stops being positive definite precisely when both entries round to the same float, which puts the condition-number wall at $\kappa^*\in(2^{53},2^{54}]$, equal to $2^{54}$ exactly at powers of two. A rotated velocity collapses under subtraction at $\phi^*=\min_ig_i/(2|n_i|)$, here $2^{-53.5507}$. And the abstention band $\lambda_{\min}(B)\in(-\rho,\rho]$ of the obvious Weyl rule cannot be narrowed by any sound rule.

**Originating public study (open):** [`Foundation-0/f0#95`](https://github.com/Foundation-0/f0/pull/95) at [`1aaa69a015c722112d569c4731a812584c66288a`](https://github.com/Foundation-0/f0/commit/1aaa69a015c722112d569c4731a812584c66288a) ([`studies/vector4-wilkinson-cliffs/`](https://github.com/Foundation-0/f0/tree/1aaa69a015c722112d569c4731a812584c66288a/studies/vector4-wilkinson-cliffs), exact derivations in `PEEL.md`). None of the mechanisms is new: each reduces to round-to-nearest-even, Sylvester's law of inertia and Weyl's inequality. What the study adds is exact formulas for the two storage boundaries and the proof that the abstention band is optimal.

## The storage wall

For binary64 $a>0$ with $e=\lfloor\log_2a\rfloor$, the block $\begin{psmallmatrix}a+\delta&a-\delta\\a-\delta&a+\delta\end{psmallmatrix}$ has eigenvalues $2a,2\delta$ and $\kappa=a/\delta$. Rounding is monotone, so the stored block stops being positive definite exactly when both entries round to $a$:

$$\delta^*(a)=\begin{cases}2^{e-54}, & a=2^e,\ \text{boundary included},\\ 2^{e-53}, & \text{otherwise, included iff the significand of } a \text{ is even},\end{cases}\qquad \kappa^*(a)=\frac a{\delta^*}\in(2^{53},2^{54}].$$

The spacing just below a power of two is half the spacing above it, so $\kappa^*=2^{54}$ exactly there and strictly less elsewhere. Forming a Gram matrix squares the condition number: $F=\begin{psmallmatrix}1&s\\1&-s\end{psmallmatrix}$ with $s=2^{-k}$ is stored exactly for every $k$, while the stored $FF^\top$ is singular exactly from $k=27$, that is $\kappa=2^{54}$; with $s=2^{-k}/3$ the rounded factor keeps the sign of its determinant through $k=1072$ and loses it only to underflow. Through the factor the binary64 quadratic form has worst relative error $0.889u$ up to $\kappa\approx9\cdot2^{120}$, while the same form on the stored Gram matrix is already off by $1.7\cdot10^{-4}$ at $k=20$. That is why retaining the factor works.

## The collapse angle

Rotate a stored velocity $v$ by $\phi=2\arctan t$ toward $n\perp v$ with $|n|=|v|$. Component $i$ reaches its rounding midpoint at the smallest positive root of $(2s_iv_i+g_i/2)t^2-2|n_i|t+g_i/2=0$, $s_i=\operatorname{sgn}n_i$, where $g_i$ is the float gap in the direction of motion (the smaller one when moving down from a power of two). Subtraction returns zero iff $t$ is at or below the least root, so to relative order $\phi$

$$\phi^*=\min_i\frac{g_i}{2|n_i|}.$$

For $v=(4500,6000,0)$ rotating toward $(-6000,4500,0)$ both gaps are $2^{-40}$, the first component binds, and $\phi^*\approx2^{-41}/6000=u\cdot4096/6000=2^{-53.5507}$; the exact root of $(9000-h)t^2+12000t-h=0$, $h=2^{-41}$, bracketed within $2^{-380}$, gives an angle rounding to $7.5791225147744018\cdot10^{-17}$, and since 4500 has an even significand the boundary is included.

## A shift is not a congruence

Sylvester gives $\operatorname{In}(P^\top HP)=\operatorname{In}(H)$ for nonsingular $P$, so reorderings and orthogonal frames never change the answer. For every $a>0$ the map $H\mapsto\operatorname{In}(H+aI)$ is constant on $\{\lambda_{\min}(H)>-a\}$, a set holding positive definite matrices and matrices with $\lambda_{\min}\in(-a,0]$, so no function of the shifted inertia recovers $\operatorname{sgn}\lambda_{\min}(H)$, and any shift that changes the verdict is at least as large as the quantity whose sign was asked. On swing Hessians $A+wbb^\top$, $\operatorname{sgn}\lambda_{\min}=\operatorname{sgn}(G+w)$ with $G=1/(b^\top A^{-1}b)$.

## The abstention band cannot be narrowed

Let $B$ be the stored matrix and $\mathcal U_\rho(B)=\{H=H^\top:\|H-B\|_2\le\rho\}$. A rule is sound when every decisive verdict holds on all of $\mathcal U_\rho(B)$. The rule

$$R^*:\quad \text{PD}\iff B-\rho I\succ0,\qquad\text{not PD}\iff B+\rho I\not\succ0,\qquad\text{otherwise abstain}$$

is sound by Weyl and abstains exactly on $\lambda_{\min}(B)\in(-\rho,\rho]$. Every sound rule must abstain there, because $B+\rho I$ (positive definite) and $B-\rho I$ (not) both lie in $\mathcal U_\rho(B)$, so $R^*$ has the largest decisive coverage and needs two exact eliminations and no eigenvalue. For a Frobenius ball the sharp rule is PD iff $\lambda_{\min}(B)>\rho$ and not PD iff $\|B_-\|_F\ge\rho$; the two coincide with at most one negative eigenvalue and part at the spectrum $(-\tfrac34\rho,-\tfrac34\rho,1)$, where $\|B_-\|_F^2=\tfrac98\rho^2$. A binary64 solver needs the band widened to $\rho+\beta$ with $\beta$ its backward-error bound.

## Scope

The formulas are elementary consequences of round-to-nearest-even, checked exactly for these families and the listed sweeps. This dossier vendors only the standard-library verifier. The power-flow, swing-Hessian and conjunction experiments, which need NumPy, SciPy and mpmath, their 12.7 MB recorded results and the solver measurements drawn from them (the 25 solver errors outside the storage-only band, the absence of a universal $u\kappa$ cliff) stay in the originating study as measurements on its software stack.

## Verification

Standard-library Python only. `verify_peel.py` is byte-identical to the study head above. Without the recorded results beside it the verifier skips their 12 comparisons and certifies the exact sections alone: 73 storage values on both sides and at the tie (60 random 53-bit significands), the study block through exact inertia at $2^{-54}$, $2^{-54}\pm2^{-120}$ and $2^{-53}$, an integer rounding oracle on 4,000 random rationals and 234 exact ties including subnormals, the collapse-angle sweep, 63 congruences, 105 shift tests, 42 swing Hessians and 260 perturbations at $\rho=2^{-40}$ with no false decisive verdict.

```bash
cd theorems/binary64-storage-walls-sound-abstention
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify_peel.py --cert STORAGE_WALLS_CERT.json   # PASS 6259 checks, eb415b4d...
done
sha256sum -c SHA256SUMS
```

`STORAGE_WALLS_CERT.json` SHA-256 is `eb415b4d0cef5a77f104eecf5d6bd68f7fa7d6cb48b516d2e5564cabb9a97378`. The unmodified verifier generated it with `--write --cert STORAGE_WALLS_CERT.json`. All five exact result sections match [`PEEL_CERT.json`](https://github.com/Foundation-0/f0/blob/1aaa69a015c722112d569c4731a812584c66288a/studies/vector4-wilkinson-cliffs/PEEL_CERT.json) (SHA-256 `5e4153245a0d9f2b7757d616775a58183e626d4e9e17953d0207d9e63da5482e`). The local `checks_passed` count is 6,259. The study includes 12 more comparisons against recorded experiments for 6,271 checks and adds `recorded_separators` and `results_payload_sha256`.
