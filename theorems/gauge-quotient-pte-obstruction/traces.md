# Whitened traces and what survives a change of gauge

[`GaugeTraces.lean`](../../packages/gauge-quotient-weightspace-lean/GaugeTraces.lean) builds on [finite matrix algebra](../../packages/gauge-quotient-weightspace-lean/GaugeMatrix.lean).
Write $C$ for $Q^\top K$ or $VO$, and $A=C^\top C$.
For a calibration design $Z$ and scalar $a$, let

```math
 H_a=I+a Z^\top Z,\qquad B=H_a^{-1/2},\qquad S=BAB,\qquad
 p_k=\operatorname{tr}(S^k),\quad 1\leq k\leq3.
```

The dimensions of $B$ index the exposed columns of $C$. Both head gauges
act on internal indices. A fixed calibration therefore makes sense even for
an arbitrary invertible head change. The benchmark uses one Gaussian
$8\times4$ design, seed 916, and $a=1/8$.

## Proofs

* `gl_spectral` takes an arbitrary whitening matrix and any pair of compatible
  factors. It applies `Matrix.invariant` to the internal gauge
  $(L,R)\mapsto(Lg^{-1},gR)$, then transports equality through the Gram,
  sandwich, three traces and three coefficients. `orthogonal_spectral`
  covers the simultaneous rotation of $Q,K$.
* `gl_wishart` specializes this result to a fixed design and any deterministic
  estimator of $B$. `wishart_invariant` also allows re-estimation from
  entrywise equal designs. A materialized list of rows provides equality of
  the estimator's inputs without function extensionality.
* `cyclic_powers` proves equality of the first three traces of powers of
  $UV$ and $VU$, including rectangular factors. The proof exchanges two
  finite sums and reassociates the factors. With $U=BA,V=B$,
  `whitened_powers` gives $p_k=\operatorname{tr}((H_a^{-1}A)^k)$
  whenever $B^2=H_a^{-1}$. Thus rational input matrices admit exact
  calculation even if the symmetric inverse square root is irrational.
  `similarity` handles any conjugation $PAQ$ with $QP=I$.

For $p=p_1,q=p_2,r=p_3$ the signed Faddeev–LeVerrier coefficients are

```math
 c_1=-p,\qquad c_2=(p^2-q)/2,\qquad c_3=-(p^3-3pq+2r)/6.
```

`flv_newton` verifies $2c_2=-(c_1 p+q)$ and
$3c_3=-(c_2 p+c_1 q+r)$ using the displayed scalar laws in
`Matrix.Laws` and `SmallDiv`. These hold over commutative rational algebras.
`Example.rational_check` reduces all six outputs for
$A=\mathrm{diag}(2,3,4)$, $B=\mathrm{diag}(1/2,1/3,1/4)$
to integer equalities by cross multiplication. [The oracle](verify_pte_and_traces.py)
also compares the coefficients to the signed sums of principal minors on
rational test matrices. Exact rational arithmetic verifies all six trace and Faddeev–LeVerrier coordinates directly.

## Boundaries

The Lean results are algebraic. They assume the stated scalar laws and,
for the reduction to a single inverse, the square relation. They leave
existence and computation of a positive inverse square root, the general
characteristic polynomial theorem and floating-point error analysis outside
the proof. Over the reals and $a\ge0$, existence follows from positive
definiteness since $x^\top H_a x=\|x\|^2+a\|Zx\|^2$. A design built
from raw head coordinates can change with the gauge and invalidate the
fixed-design argument. Three traces cannot determine a general matrix.

`Example.raw_flip` applies reflection in a one-dimensional head to
$(Q,K,V,O)=(1,2,3,4)$. Both products stay equal and all four raw entries
change. The 0% worst-case agreement concerns exact raw coordinates.
A learned predictor may still give the same answer on these two examples.
