# Exact rewrite-loop holonomy

A sequence of rewrites can restore the input schema and still change the state.
For a loop with composite $T(x)=Ax+b$, the residual is
$H(x)=(A-I)x+b$. Its value at zero recovers $b$. Subtracting that value from
$H(e_j)$ recovers column $j$ of $A-I$. These $n+1$ probes decide whether
every input is preserved, including when a pass is singular.

## What the certificate establishes

The 91 constructed loops include 24 faithful and 67 drifting cases in two and
three dimensions. Every drifting case scores above every faithful one. The
1,608 strict wins in 1,608 cross-class comparisons give empirical AUROC 1.
Labels come from the construction and are checked independently on zero and
the basis vectors. This tests exact affine identity. A claim about preservation
of meaning in a specific application also requires a justified state encoding.

For integer coefficients the score is

$$E=\sum_{ij}(A_{ij}-I_{ij})^2+\sum_i b_i^2.$$

For rational coefficients write $T(x)=(Mx+c)/d$ with a common nonzero integer
denominator. Score the cleared pair $(M-dI,c)$ by the same sum of squares.
The rational squared norm is the integer score divided by $d^2$. The threshold
of one applies to the integer score. Rescaling a representation can change the
score, while preserving its zero set. Each summand is nonnegative, so zero
means that every coefficient vanishes. This gives strict ranking for any
finite pair of correctly labelled families. AUROC requires both classes.

## Square and loop

Products act from right to left. The square compares $TU$ and $UT$. With
$T=(A,b)$ and $U=(B,c)$ in ordinary affine coordinates,

$$\Delta(x)=(AB-BA)x+(A-I)c-(B-I)b.$$

The probe argument shows that all inputs agree exactly when $AB=BA$ and
$(A-I)c=(B-I)b$. For example, a shear and a translation can have commuting
linear parts and disagree by a constant shift. For invertible passes the
four-pass loop satisfies

$$TUT^{-1}U^{-1}-I=(TU-UT)T^{-1}U^{-1}$$

in homogeneous coordinates. Thus the square detects precisely the identity
of this particular loop. For a general path, checking only the first square
can miss drift. Repeating a single shear is one such example.

For square-zero $N$, induction gives $(I+N)^m=I+mN$. Every nonzero entry
of $N$ gives a witness of unbounded drift on a basis vector, and the
Frobenius norm of the operator defect is $m\|N\|_F$. Inputs in the kernel
stay fixed. For $N=uv^\top$ with $v^\top u=0$, the increment has square
and trace zero. Every power has the trace and determinant of the identity.

The elementary case $X=kE_{12}$, $Y=E_{23}$ isolates the first bracket
in the Baker–Campbell–Hausdorff expansion. Here $X^2=Y^2=YX=0$ and
$[X,Y]=kE_{13}$ commutes with both increments. Direct multiplication gives
$(I+X)(I+Y)(I-X)(I-Y)=I+kE_{13}$. No convergence assumption is needed.

## Rational gauge changes

The proof stores $G=P/p$ and $G^{-1}=R/q$ through the identities
$PR=RP=pqI$. Re-encoding a pass changes $(M,c,d)$ to
$(PMR,qPc,pqd)$. Adjacent inverse factors cancel along a path. If the
denominator grows by a factor $f$, the new numerator $M'$ satisfies
$M'P=fPM$. Cyclic trace gives $\operatorname{tr}M'=f\operatorname{tr}M$.
The corresponding factors for the second and third trace moments are
$f^2$ and $f^3$.

With $p_j=\operatorname{tr}(M^j)$ the proof uses the Newton formulas
$2\det M=p_1^2-p_2$ in dimension two and
$6\det M=p_1^3-3p_1p_2+2p_3$ in dimension three. The definitions
`det2` and `det3` store these cleared numerators. The executable checks
also evaluate determinants directly by minors. Dividing by the fixed
factor and the matching power of the denominator gives identical
determinants in both gauges. The full affine identity is preserved in
both directions, including the translation term.

## Where binary64 loses the signal

Set $\epsilon=2^{-54}$, $A=\mathrm{diag}(1+\epsilon,1,1)$ and
$B=I+E_{12}$. Then $AB-BA=\epsilon E_{12}$ and
$ABA^{-1}B^{-1}=I+\epsilon E_{12}$. The loop has determinant 1,
trace 3, cleared energy 1 and rational squared norm $2^{-108}$.

Under round-to-nearest binary64, both $1+\epsilon$ and
$1/(1+\epsilon)$ round to 1. Composing the rounded passes produces
the identity and measured energy `0.0`. The loss occurs before scoring.
Converting the exact residual first and squaring it gives exactly
$2^{-108}$ in binary64. The certificate records both controls.

## Replay and data format

Run `./check.sh` on Linux with the pinned Lean toolchain, its kernel
checker, Python 3.10 or later, and a C11 compiler supporting signed 128-bit
integers and address and undefined-behavior sanitizers. The script uses
a temporary directory inside the study and checks the following results.

- Three isolated Python modes reproduce the same read-only verification.
  Only `python3 -I -B python/verify_rewrite_holonomy.py --write` replaces
  `certificate.json`. Each of 1,274 mutations must fail verification.
  The suite changes individual fields, order, coefficients, denominators,
  labels, totals, floating controls and serialization.
- Optimized and instrumented C builds reproduce every byte independently.
  C multiplies homogeneous matrices left to right. Python composes affine
  pairs right to left. C reduces fractions to checked signed 64-bit fields
  and uses signed 128-bit intermediates. An out-of-range result stops replay.
  `--bench` times 100,000 four-pass products and energy evaluations.
  Each score feeds the next input through a volatile checksum. Throughput
  depends on the host and is excluded from the certificate.
- A clean build and fresh kernel replay share a lock. The script checks
  all 118 theorem reports for empty axiom sets and enforces a peak RSS
  below 250 MiB for each command.

Rows store the dimension `n`, family `kind`, parameter `k` and product-order
`passes`. Each affine block starts with its least positive denominator,
followed by the row-major integer entries of the augmented matrix
$[M\mid c]$. The `square` block compares the first two passes, `loop`
is the full product and `gauge` is its conjugate by
$\mathrm{diag}(3/2,1,\ldots)(I+E_{21})$. Trace and determinant are
reduced numerator-denominator pairs. Parse integer tokens exactly.

| Proof obligation | Main declarations in `lean/RewriteHolonomyCert.lean` |
| --- | --- |
| Path residual and affine equality | `composeEval`, `determine`, `fullDrift`, `faithfulCriterion` |
| Square and group loop | `squareFormula`, `pathIndependence`, `groupDefect`, `commutatorLoop` |
| Re-encoding | `pathGauge`, `gaugeLoop`, `gaugeTrace`, `pathSpectrum`, `clearedDet2`, `clearedDet3` |
| Shear and bracket | `shearBracket`, `shearPower`, `unbounded`, `shearBlind2`, `shearBlind3` |
| Classification | `zeroEnergy`, `driftEnergy`, `perfectRanking` |

The universal proofs use integer arithmetic and pointwise finite sums.
The finite replay checks concrete data, arithmetic implementations and
rounding behavior. It does not formalize floating-point arithmetic.
