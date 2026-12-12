<!-- SPDX-License-Identifier: Apache-2.0 -->
# Exact certificates for attention, braids, radiation, transforms and stability

A scaling that leaves a matrix product unchanged trades rounding error
across channels and can either improve or worsen the total squared error.
In `awq_net_improvement` (weights 2 and 3 on seven intervals), scaling the
first channel by two moves the grid endpoint from 3 to 4: the second channel
acquires an error of 1/7, while the first becomes exact and total squared
error drops from 16/49 to 1/49. Conversely, `awq_net_regression` (weights
1 and 1 on three intervals, scaling the first channel from 1 to 2) turns an
exact quantization into a net regression, raising total squared error from
0 to 1/9. Both proofs compute the exact codes and compare squared errors.

This standalone Lean 4.36.0 package imports only `Init` and local modules.
All 1,222 public theorems and 40 private helpers have empty axiom sets.

| Module | Public theorems | Selected results |
| --- | ---: | --- |
| [QuantizationAttentionRingCore](QuantizationAttentionRingCore.lean) | 310 | Channel scaling, Hessian compensation, latent attention and causal routing |
| [SymmetricOrthogonalBraidCore](SymmetricOrthogonalBraidCore.lean) | 225 | Symmetric functions, polynomial kernels, quadrature and braid representations |
| [RelativityQuantumStatsCore](RelativityQuantumStatsCore.lean) | 230 | Boosts, scattering, production thresholds, occupations and radiative transfer |
| [RigidBodyFourierNttCore](RigidBodyFourierNttCore.lean) | 228 | Torque-free rotation, Walsh and Fourier transforms and modular minors |
| [NumericalStabilityPercolationCore](NumericalStabilityPercolationCore.lean) | 229 | Runge–Kutta methods, product measures, paging and floating-point formats |

There are 1,160 domain results. The first module includes 62 shared
results on integers, polynomial normalization and finite sums adapted
from [NetworkFlowMatchingOrderCore](../exact-cert-foundations-7-lean/NetworkFlowMatchingOrderCore.lean).
The normalization proof evaluates both expressions in an integer
environment and compares their coefficient lists by reduction. Rational
identities clear denominators. A quotient interpretation requires a
nonzero denominator, and comparisons use positive denominators.

## Channel scaling and attention

`smooth_matrix` works entrywise over an arbitrary list of channels.
For the activation and weight maxima X and W, the two transformed peaks
coincide exactly when s²W = X. Uniform scaling preserves the 32-fold
range of the row (128, 4). Independent scales 8 and 2 reduce it to eight.

The AWQ examples use activation ratio four. The exponents 0, 1/2 and 1
give scales 1, 2 and 4. With three grid intervals and two independent
test rows, each of the three scales wins strictly for a different weight
pair. These are comparisons on the stated grid.

The GPTQ calculation clears the pivot of the inverse Hessian. For a
column (P, X, Y) and rounding residual δ, the two correction numerators
are −δX and −δY over P. The residual loss of any further perturbation is
the trailing quadratic form. A duplicated row obstructs inversion, and
the inverse entry of diag(1, 1/n) grows without bound. Positive damping
restores a positive determinant in the rank-one case.

Latent keys contract into the query and the value projection commutes
with pooling. With m extra predictions and backbone cost b, sharing
saves mb operations in the fixed-head model. The sequential variant
also charges for auxiliary modules and rejected predictions.

For P ranks with B cyclic tokens per rank, the extreme loads differ by
B(P−1). Three ranks with two tokens have loads 5, 7 and 9. Mirroring
blocks gives 7 throughout. In general the mirrored peak equals the mean
and the variance vanishes. The ring visits every source once. Of P²
block visits, P(P−1)/2 are wholly masked. Coverage of PB tokens divided
by a working set of two B-token blocks is P/2.

## Symmetric functions, quadrature and braids

Newton–Girard and the alternating elementary/complete homogeneous
convolutions hold through degree six for arbitrary finite lists of
integers. The discriminant calculations factor the quadratic and cubic
forms in root coordinates.

A common three-term recurrence gives a telescoping Christoffel–Darboux
identity. Legendre and Laguerre polynomials use factorial scaling.
The discrete Krawtchouk transform on the four-cube has an exact inverse
up to a factor of 16. The eight- and nine-panel Newton–Cotes rules
integrate monomials through degree nine and both fail at degree ten.
The eight-panel weights at 2, 4 and 6 are −464/14175, −454/2835 and
−464/14175. All ten weights of the nine-panel rule are positive.

`Word n` represents braids on n+1 strands. The inductive relation
`Moves` generates the Artin congruence. Writhe is invariant under every
move and additive on products. The three-strand half twist exchanges
the generators by conjugation and its square is central. The two Burau
matrix calculations allow arbitrary integer t. At t = −1 the reduced
matrices also represent inverse letters and distinguish the two orders
of the generators.

## Relativity and radiation

For a positive Doppler factor p/q the boost uses p²+q² and p²−q² over
2pq. Light-cone components give the multiplicative Doppler law. A
positive mass shell excludes single-photon annihilation and absorption
by a free electron. Compton recoil satisfies the mass shell exactly
when the cleared scattering equation holds for a unit outgoing direction.

At invariant mass 4m, opposite beams each need total energy 2m and
kinetic energy m. With a target at rest the incident beam needs total
energy 7m and kinetic energy 6m.

The occupation proofs take a/b as the exponential input. For a>b>0
the Fermi, classical and Bose occupations are strictly ordered.
Simultaneous frequency and temperature dilation preserves the spectral
ranking and scales the integrated finite-bin radiation by the fourth
power. Equal normal stresses in a weighted collection of null beams give
three times pressure equal to energy density. The adiabatic invariant
is T³V. The thermal results use algebraic equations of state and finite
sums, without a continuum integration assumption in the proofs.

## Rigid bodies and transforms

In principal coordinates, `energy` denotes twice the kinetic energy.
Euler's equations annihilate the rates of that quadratic form and the
squared angular momentum. The midpoint identities preserve both.
The Poinsot bounds follow from weighted squares. Linearization gives a
positive growth factor on the intermediate axis and negative factors
on the other two axes.

The Walsh results include dyadic inversion, Plancherel and XOR
convolution. Four-point Fourier identities use integer real and
imaginary components. General modular orthogonality uses an exact order
certificate and the prime zero-product property. A coefficient split
at the transform length implements cyclic wraparound.

The minor checks enumerate every nonempty square submatrix at orders
2, 3 and 5 over the fields modulo 3, 7 and 11 respectively. At order 4
modulo 17 the full matrix is invertible but a two-row minor vanishes.

## Stability, percolation and memory

Explicit stages give stability polynomials through order four. A
Horner induction makes any nonconstant integer polynomial exceed any
fixed squared bound at a negative integer. This also handles a fixed
denominator for rational coefficients. Implicit midpoint and trapezoidal
steps share a rational map. Its squared modulus is at most one exactly
in the closed left half-plane and equals one at projective infinity.

The Harris inequality follows by induction on the Boolean cube.
For general rectangular bond and triangular site boards, the probability
identity takes path-or-cut, separation and rotation wiring certificates.
The 2 by 3 bond and 2 by 2 triangular boards verify the crossing relation
directly. The Bethe threshold uses unit mean offspring, with a separate
survival fixed point for binary branching.

The block count is characterized by the least capacity covering the
sequence. Unused capacity is at most one less than the page size.
Copy-on-write preserves the total number of references. Finite FP8
magnitudes use units of 1/512 for E4M3 and 1/65536 for E5M2, including
subnormals. The maximum finite values are 448 and 57344.

## Replay

From the repository root run

```bash
python3 -I -B scripts/verify_lean_packages.py --package exact-cert-foundations-8-lean --build
```

The verifier builds a temporary copy with warnings treated as errors,
compares [VerifyAxioms](VerifyAxioms.lean) output byte for byte with the
[manifest](axioms_manifest.txt) and replays all six targets with
`leanchecker --fresh`.
