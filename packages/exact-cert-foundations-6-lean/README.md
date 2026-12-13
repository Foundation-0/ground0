<!-- SPDX-License-Identifier: Apache-2.0 -->
# Exact certificates for relativity, frames, cohomology, plasma waves and arithmetic

A nonzero circulation rules out a potential. On the triangulated torus
two integer circulations separate two independent classes. On the
projective plane every closed integer cochain gives zero on the loop
in question, because twice the loop bounds a sheet. A parity test
still detects the loop.

This standalone Lean 4.36.0 package imports only `Init` and local modules.
All 972 public theorems have empty axiom sets.

| Module | Public theorems | Selected results |
| --- | ---: | --- |
| [LorentzSchwarzschildRelativityCore](LorentzSchwarzschildRelativityCore.lean) | 245 | Boost composition, scattering, circular orbits and capture |
| [WelchSuperpositionGaLoreGqaCore](WelchSuperpositionGaLoreGqaCore.lean) | 181 | Frame bounds, projection energy, shared heads and causal reach |
| [HodgeSimplicialCohomologyCore](HodgeSimplicialCohomologyCore.lean) | 176 | Discrete Stokes, weighted decompositions, periods and torsion |
| [PlasmaWaveguideQuantumSpinCore](PlasmaWaveguideQuantumSpinCore.lean) | 191 | Screening, interference, dispersion and spin coupling |
| [DirichletCyclotomicCatalanCore](DirichletCyclotomicCatalanCore.lean) | 179 | Inversion, path counts, elimination and coalition games |

The first module contains 183 relativity results and 62 shared results on
integer arithmetic, polynomial normalisation and finite sums, drawing on
[ArakawaCoriolisFluidCore](../exact-cert-foundations-5-lean/ArakawaCoriolisFluidCore.lean).
The five domains contribute 910 theorems. Rational identities use integer
numerators and explicit scales. A quotient interpretation requires nonzero
denominators.

## Relativity

In light-cone coordinates a collinear boost multiplies the two components
by $c-s$ and $c+s$. Their product gives the interval multiplier $d^2$.
`mandelstam_sum` eliminates the fourth momentum by conservation and sums
the four coordinate identities with signs $(+,-,-,-)$. For an endothermic
reaction, `endothermic_excess` proves both the equality
$2m_Xc^2(T_{\mathrm{rel}}-T_{\mathrm{NR}})=Q^2$ and the strict threshold ordering.

The Schwarzschild calculation uses $G=c=1$. The ingoing radial metric
has determinant $-1$ even at the horizon, where the stationary Killing
field becomes null. With $l=L^2$, the effective
potential has numerator $(r-2M)(r^2+l)$ over $r^3$. Its first three
derivatives keep $l$ fixed. At $r=6M$ and $l=12M^2$ the first two vanish
and the third has numerator $144M^3$. With $E^2=8/9$ the cleared radial
polynomial is $-(r-6M)^3$. At the marginally bound orbit it becomes
$2M(r-4M)^2$. For light the critical polynomial is
$(r-3M)^2(r+6M)$ at $b^2=27M^2$.

## Frame bounds and attention

`welch_variance` resolves the slack in the equal-norm bound into the
off-diagonal energy of the column Gram matrix and squared differences
between diagonal entries. `gerzon_lines` packs the symmetric projectors,
constructs a dual family and eliminates one pivot at a time to prove
$2M\le d(d+1)$.

GaLore splits the Frobenius energy across complementary projections.
Its left basis and two compressed moments save space exactly when
$r(m+2n)<2mn$. DoRA splits a scaled gradient into orthogonal radial and
tangential terms. The same squared-error expansion gives the cost of
moving a grouped head away from its centroid and the logit error removed
by centring.

The decode work per cache byte reduces to $2H/(Gb)$ for $G$ key/value
heads and $b$ bytes per scalar. For a causal window of width $W$, the
missing edges form a triangle of side $\max(S-W,0)$. When $W\ge1$,
`light_cone` constructs a path to every integer distance from zero to
$L(W-1)$.

## Simplicial complexes

Both boundary compositions vanish on arbitrary coefficients. Stokes
moves a coboundary across the chain pairing. The Euler certificates use
triangular incidence pivots and relations for the remaining columns.

| Complex | Betti numbers | Euler characteristic |
| --- | --- | ---: |
| Filled triangle | (1, 0, 0) | 1 |
| Tetrahedral and octahedral surfaces | (1, 0, 1) | 2 |
| Annulus | (1, 1, 0) | 0 |
| Torus | (1, 2, 1) | 0 |

`weighted_hodge` takes a decomposition and three vanishing weighted
pairings and proves energy conservation. The annulus has period 6 on
both rims. The torus period matrix is $3I$. On the six-vertex projective
plane the parity cochain has period 1 and even curl on every face.
Consequently no odd multiple of the crosscap loop bounds.

## Screening, dispersion and spin

The screened stencil on a geometric mode of ratio $p/q$ vanishes for
$\alpha=u/v$ when $upq=v(p-q)^2$. Closing the chain cancels both end
fluxes, giving $\sum \rho=\alpha\sum \phi$. Nonzero net charge therefore
precludes an unscreened periodic solution.

For $H_c^2>0$, $H_{c2}^2-H_c^2$ has the sign of $2\kappa^2-1$.
The SQUID contrast is $I_{\max}^2-I_{\min}^2=4I_{c1}I_{c2}$.
The dispersion proofs cover
Bohm–Gross, cold electromagnetic waves, waveguide cutoff and the two
circular polarisations. For symmetric streams put $a=k^2v_0^2$,
$b=\omega_b^2$ per beam and $g=\gamma^2$. The growing branch satisfies

$$
(g+a-b)^2+b(4g-b)=0.
$$

For $b>0$ and $g\ge0$, the maximum $4g=b$ occurs exactly at $4a=3b$.
The spin calculation uses $n=2j$, so the scaled Casimir is $n(n+2)$.
`selection_iff` constructs coupling labels from the triangle inequalities
and parity. Telescoping over the allowed spins gives the tensor dimension
and Casimir trace.

## Arithmetic and games

The convolution table covers 1 through 12. `basis_product` checks it
against ordinary multiplication and `recover_prefix` proves Möbius
inversion on every initial segment. Cyclotomic products hold at symbolic
integer arguments for orders 2 through 12, 15, 16, 18, 20, 24 and 30.

At every semilength the Narayana polynomial evaluated at one gives the
Catalan number. The Segner recurrence and the Motzkin–Catalan binomial
transform also hold for arbitrary natural indices.
For Hankel sizes 2, 3 and 4 the determinants at shifts zero and one are
all 1. At shift two they are 3, 4 and 5. The elimination proofs include
quadratic resultants and the cubic discriminant under translation.

The three-player Shapley numerators sum to six times the grand value.
For majority, adding the three pair demands counts each player twice.
The resulting lower bound exceeds the budget for every positive common
denominator. Relaxing each pair demand by one third is sharp.

## Replay

From the repository root run

```bash
python3 -I -B scripts/verify_lean_packages.py --package exact-cert-foundations-6-lean --build
```

The verifier builds a temporary copy with warnings treated as errors,
compares [VerifyAxioms](VerifyAxioms.lean) output byte for byte with the
[manifest](axioms_manifest.txt) and replays all six targets with
`leanchecker --fresh`.
