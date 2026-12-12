<!-- SPDX-License-Identifier: Apache-2.0 -->
# Exact certificates for covariance, transfer matrices, interpolation, waves and training

A covariance can have a zero pivot, and interpolation nodes can coincide.
Clearing the denominators first lets us prove the identities in both
cases and state exactly when we can cancel a factor.

This standalone Lean 4.36.0 package imports only `Init` and its own
modules. All 758 public theorems have empty axiom sets.

| Module | Public theorems | Selected results |
| --- | ---: | --- |
| [KalmanJosephSchurCore](KalmanJosephSchurCore.lean) | 198 | Principal minors, Joseph covariance, optimal gain and Woodbury updates |
| [TransferMatrixChebyshevCore](TransferMatrixChebyshevCore.lean) | 148 | Cayley–Hamilton, Chebyshev composition, Floquet powers and band edges |
| [ShamirLagrangeVandermondeCore](ShamirLagrangeVandermondeCore.lean) | 135 | Interpolation through degree three, share products and Schnorr extraction |
| [StokesLorentzMhdCore](StokesLorentzMhdCore.lean) | 135 | Polarisation, the future cone, cross helicity and wave ordering |
| [ZeroShardFlashRingCore](ZeroShardFlashRingCore.lean) | 142 | Sharding, causal work, group centring, PPO, W4A8 and the softmax Hessian |

The first module includes 60 shared results on integer arithmetic,
polynomial normalisation, order and finite sums adapted from
[OnlineSoftmaxMonoidCore](../exact-cert-foundations-3-lean/OnlineSoftmaxMonoidCore.lean).
The five domains contribute 698 theorems beyond those results.

## Covariance

For symmetric matrices of orders two and three, nonnegativity of all
principal minors is equivalent to nonnegativity of the quadratic form on
integer vectors. If a diagonal entry vanishes, the two-coordinate minors
force the corresponding off-diagonal entries to vanish. This gives the
singular branch of `principal_minors3`. With a positive pivot,
`schur3_complete` separates a square and a smaller quadratic form.

For gain $K/t$, the numerator of the Joseph covariance is

$$
J(K)=(tI-KH)P(tI-KH)^\top+KRK^\top.
$$

For arbitrary finite coordinate lists, `joseph_psd` proves positivity
by congruence. Write $S=HPH^\top+R$. The condition $KS=tPH^\top$
makes the residual orthogonal to the innovation. Thus the two mixed
terms cancel and $J(K+D)-J(K)=DSD^\top$. The entry, bilinear and
trace identities imply both quadratic and trace optimality even when
$S$ is singular. The rank-one Woodbury formula retains both the old
and the updated determinant.

## Transfer matrices

For a cell $M$ of determinant one and trace $2x$, `floquet` gives
$M^{n+1}=U_n(x)M-F_n(x)I$, where $F_0=0$ and $F_{n+1}=U_n$.
Cayley–Hamilton gives the recurrence. The Cassini determinant stays
equal to one, and substituting $T_n=U_n-xF_n$ yields the Pell identity.

At $x=1$, $F_n=n$ and $M^n=I+n(M-I)$. The lower edge carries an
alternating sign. Both formulas include the scalar matrices where the
nilpotent part vanishes. The cell `gap d * scatter k` has
trace $2-dk$ and discriminant $dk(dk-4)$.

## Interpolation and sharing

The determinant of the evaluation matrix is a common denominator for
the Lagrange weights. The proof expands the determinants of orders
two through four and factors each into pairwise node differences.
Distinct nodes permit cancellation. Evaluating at zero recovers the
constant coefficient.

Multiplying two affine shares raises the degree to two.
`product_two_node_defect` gives the exact error from using only two
nodes. Three evaluations recover the product, and `reduce_degree_affine`
shows how re-sharing returns it to degree one. Below threshold, a
polynomial vanishing at the observed nonzero nodes can change the secret.

Two accepting Schnorr transcripts with a common commitment satisfy
$g(z_1-z_2)=(e_1-e_2)y$. Over the integers the response difference
must be divisible by the nonzero challenge difference for the quotient
to give an integral witness. These proofs concern the algebra of the
transcripts and shares. They make no computational security claim.

## Polarisation and waves

The spatial Gram determinant is a squared cross product. It bounds the
spatial dot product of two future Stokes vectors by the product of their
intensities. Adding the vectors therefore preserves the future cone.
Boosts and Pythagorean rotations retain the square of the common scale
in the Minkowski form.

The sum and difference of the two Elsässer energies recover the total
energy and cross helicity. Their product gives the slack in the helicity
bound. For the magnetosonic polynomial, write $C=c^2$ and $S=s^2$,
with angular scale $C+S$. At the Alfvén point $bC$ the value is
$-b^2CS$. This sign holds unconditionally. Given a nonnegative integer
square root of the discriminant, `magnetosonic_order` brackets the
Alfvén point between the slow and fast roots.

## Sharding and training

The ZeRO and FSDP memory sums allow uneven shards. With equally sized
parameter and gradient payloads, resharding between forward and backward
passes costs three ring passes against two for a DDP all-reduce.
`mixed_width_ratio` gives the correction when the payloads differ.

For $P$ ranks and chunks of width $w$, count one visit per visible
query–key pair, including the diagonal. Pairing chunk $r$ with
$2P-1-r$ gives exactly $w(2Pw+1)$ visits on every rank. Contiguous
assignment gives a gap of $4w^2(s-r)$ visits between ranks $s$ and $r$.
The proofs double the counts to keep triangular sums integral.

For unnormalised weights, the softmax Hessian with its denominator
cleared has quadratic form

$$
\left(\sum_i p_i\right)\sum_i p_i v_i^2 -
\left(\sum_i p_i v_i\right)^2
=\sum_{i<j}p_i p_j(v_i-v_j)^2.
$$

Unit weights give the variance identity for Dr. GRPO. The advantage
numerators sum to zero. The PPO proofs track which endpoint clips
each sign of the advantage. For unsigned W4A8 codes and zero points,
the corrected dot product has magnitude at most $3825G$ for $G$ lanes.
The bound is attained. A signed 32-bit accumulator fits every such sum
through 561,433 lanes, and a positive overflow is possible at 561,434.

## Replay

From the repository root run

```bash
python3 -I -B scripts/verify_lean_packages.py --package exact-cert-foundations-4-lean --build
```

The verifier builds a temporary copy, compares the output of
[VerifyAxioms](VerifyAxioms.lean) byte for byte with the
[manifest](axioms_manifest.txt) and replays all six modules with
`leanchecker --fresh`. The build treats warnings as errors.
