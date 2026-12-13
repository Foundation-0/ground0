<!-- SPDX-License-Identifier: Apache-2.0 -->
# Exact certificates for periodic flow, optimisation, Boolean spectra, continued fractions and codes

The same periodic shift that moves a difference off the pressure field
also moves a flux off the Arakawa Jacobian. In the first calculation
the two work terms cancel. In the second the three fields cycle, so
repeating either input in the pairing gives zero.

This standalone Lean 4.36.0 package imports only `Init` and local modules.
All 922 public theorems have empty axiom sets.

| Module | Public theorems | Selected results |
| --- | ---: | --- |
| [ArakawaCoriolisFluidCore](ArakawaCoriolisFluidCore.lean) | 216 | Arakawa conservation, MAC duality, Hodge projection and Rossby waves |
| [MuonAdamWOptimizerCore](MuonAdamWOptimizerCore.lean) | 179 | Polar iterations, trace bounds, velocity prediction, moment estimates and pipelines |
| [BooleanFourierBentCore](BooleanFourierBentCore.lean) | 169 | Walsh butterflies, autocorrelation, influence and bent duality |
| [ContinuedFracPellJacobiCore](ContinuedFracPellJacobiCore.lean) | 181 | Farey brackets, Pell composition, Eisenstein reciprocity and factor extraction |
| [KrawtchoukMacWilliamsCore](KrawtchoukMacWilliamsCore.lean) | 177 | Hamming schemes, weight enumerators, Delsarte bounds and Tutte polynomials |

The first module includes 60 shared results on integer arithmetic,
polynomial normalisation and finite sums adapted from
[KalmanJosephSchurCore](../exact-cert-foundations-4-lean/KalmanJosephSchurCore.lean).
The five domains contribute 862 further theorems.

## Periodic flow

`nine_point` expands the Jacobian after multiplication by
$12\,\Delta x\,\Delta y$. The proofs use the shift invariance of a finite
sum, with explicit cycles and quadratures for the three-by-three and
four-by-four grids. The sums of $J$, $\psi J$ and $\zeta J$ all vanish.
For an implicit midpoint step, `midpoint_enstrophy` turns the last
cancellation into equality of the two squared norms.

A site owns its east and north faces. Forward pressure differences are
adjoint to the negative backward divergence. This gives the Pythagorean
identity for a solenoidal field plus a gradient. For a stationary Stokes
field the surplus in the forced quadratic functional is exactly the
viscosity times the dissipation of the solenoidal variation.

Coriolis work vanishes pointwise. An explicit step can still gain energy,
whereas the midpoint step preserves it. For positive $\beta$ and a
regular wave, the zonal phase velocity is westward. The zonal group
velocity changes sign at $k^2=\ell^2+R^2$, with $R$ the inverse
deformation radius.

## Polar iterations and training

Write $P=3q^2p-p^3$. The exact cubic defect is

$$
(2q^3)^2-P^2=(q^2-p^2)^2(4q^2-p^2).
$$

The last factor vanishes at $p=2q$. Replacing its minus sign with a
plus gives 72 instead of zero at $(p,q)=(2,1)$. The defect is nonnegative
for $p^2\leq 4q^2$. For $p,q>0$ the sign changes at $p^2=3q^2$,
and the magnitude grows beyond the input for $p^2>5q^2$.

The trace bounds take a finite list of singular values. The upper
bound follows by summing their squared pairwise differences. The
velocity-prediction matrix has determinant $a^2+b^2=d^2$. At $a=0$
its velocity output still determines the clean sample if $b\ne0$.

`decay_gap` compares AdamW and coupled regularisation at a common
incoming direction. Separate identities track the changed moments.
The EMA proof sums the geometric weights for arbitrary history length.
AMSGrad compares variances in common units.

For $p$ balanced stages and $m$ microbatches the bubble fraction is
$(p-1)/(m+p-1)$. Stage $s$ of 1F1B holds $\min(m,p-s)$ activations,
with stages numbered from zero. The zero-bubble bounds take the amount
of independent work moved into idle slots and the additional live
microbatches as inputs.

## Boolean spectra

`W4`, `W8` and `W16` specialise the recursive butterfly. Its equality
with the Walsh transform holds in every dimension. With $N=2^n$,
Parseval gives total squared spectrum $N^2$ for sign tables.
Wiener–Khinchin identifies the transform of autocorrelation with the
pointwise squared spectrum.

If $C$ undirected cube edges change sign, `cuts_poincare` gives
$2NC\geq N^2-(\sum_x\chi_f(x))^2$. Every dictator attains equality.
A flat spectrum in even dimension has amplitude $2^{n/2}$, including
at zero frequency. The dual operation is involutive, and paired
quadratic functions are self-dual. In odd dimension descent rules out
the required integer square root.

## Continued fractions and quadratic orders

Each continued-fraction step has determinant $-1$. The determinant of
adjacent convergents alternates, and the mediant preserves the two unit
gaps. For neighbours with denominators $b,d$, `best_bracket` compares
the signed errors of a target in the bracket with any competitor of
positive denominator below $b+d$.

Multiplication in the basis $1,\sqrt D$ gives Pell norm composition.
For coprime odd sides $2m+1,2n+1$, a Bézout witness excludes lattice
points on the diagonal and the two Eisenstein floor sums add to $mn$.
An Euler–Jacobi congruence with a unit sign implies the corresponding
Fermat congruence. When the final power passes Fermat and the strong
test fails, `miller_rabin_factor` finds a proper factor and a gcd witness.

## Codes

A distance profile records agreements and disagreements. With $t=q-1$,
`K_binomial` computes the coefficients of $(1+tz)^x(1-z)^y$.
The three-term recurrence, weighted orthogonality and $K^2=q^n I$
hold for symbolic $t$ and arbitrary length $n$. The MacWilliams
transform evaluates the homogeneous enumerator at $(X+tY,X-Y)$.
For an equal-length binary code invariant under translation by its
members, `binary_macWilliams` derives the formula by summing characters
and computing the annihilator.

`delsarte_lp` pairs the test polynomial with the distance distribution
in two ways. The minimum-distance gap and sign conditions bound the
pairing above by $f(0)$. Nonnegative dual weights bound it below by
$f_0\sum_i A_i$. The first dual coordinate gives Plotkin's inequality.
Singleton uses a puncturing label and Griesmer uses a chain of residual
lengths and coset weight bounds. The Tutte proofs evaluate a supplied
tree of minors, with factors $X$ for a bridge and $Y$ for a loop.

## Replay

From the repository root run

```bash
python3 -I -B scripts/verify_lean_packages.py --package exact-cert-foundations-5-lean --build
```

The verifier builds a temporary copy with warnings treated as errors,
compares [VerifyAxioms](VerifyAxioms.lean) output byte for byte with the
[manifest](axioms_manifest.txt) and replays all six targets with
`leanchecker --fresh`.
