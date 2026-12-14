# Zero-Float Quantum Bootstrap and Hankel Sylvester-Obstruction Certificates

Heisenberg moment bootstraps for 1D harmonic and quartic anharmonic oscillators ($H = p^2 + \mu x^2 + g x^4$, $[x, p] = i$) exclude candidate $(E, \langle x^2 \rangle)$ pairs whenever a finite Hankel moment matrix $M^{(K)}$ drops an eigenvalue below zero, yet floating-point Cholesky and eigenvalue solvers routinely lose sign accuracy right on the positivity boundary. [`QuantumBootstrapCerts.lean`](QuantumBootstrapCerts.lean) proves the exact integer and cleared-denominator algebraic structure behind a zero-float certifier: the quartic virial identity from kinetic energy, the $K = 2$ Hankel Cauchy–Schwarz global $\langle x^2 \rangle$ cap and negative-energy impossibility for non-negative potentials, Gaussian Rayleigh–Ritz global caps, exact $2 \times 2$ and $3 \times 3$ adjugate/Sylvester Hankel obstruction witnesses, the exact $K = 6$ harmonic ground-state $LDL^\top$ strict positive-definiteness check, and explicit rational off-eigenstate and quartic $g = 1$ boundary exclusion witnesses.

## Pure-`Init` Lean `4.36.0` Verification (`QuantumBootstrapCerts.lean`)

All `14/14` public theorems (`4` private helpers) compile against Lean `4.36.0`'s core `Init` prelude alone (`packages = []`, zero Mathlib, zero `omega`, zero `sorry`, zero `native_decide`) with axioms strictly inside `{propext}` (`3 []`, `11 [propext]`, `0 [Quot.sound]`) and pass cold kernel replay under `leanchecker --fresh` (`2/2` modules: `QuantumBootstrapCerts`, `VerifyAxioms`):

- **Virial, Cauchy–Schwarz, and global Rayleigh–Ritz bounds (`6` theorems):** `int_sq_nonneg` (`[]`), `virial_quartic_from_kinetic`, `hankel_k2_virial_m2_bound`, `negative_energy_impossible_nonneg_potential`, `rescaling_half_hamiltonian_identity`, `gaussian_global_caps_verified`.
- **Universal $2 \times 2$ and $3 \times 3$ Hankel Sylvester obstructions (`4` theorems):** `hankel_2x2_witness_identity`, `hankel_2x2_witness_obstruction`, `hankel_3x3_adjugate_rows`, `hankel_3x3_sylvester_obstruction`.
- **Harmonic $K = 6$ positivity and explicit exclusion certificates (`4` theorems):** `harmonic_E0_k6_moments_exact` (`[]`), `harmonic_E0_k6_ldlt_strict_pd`, `harmonic_off_eigenstate_exclusions_verified`, `anharmonic_g1_boundary_witnesses_verified`.

## Scope and Provenance

- **Upstream provenance:** [`Foundation-0/continuum#63`](https://github.com/Foundation-0/continuum/pull/63) at commit [`7ba67e6d195a526dd8baad9617cf2420c4b5d06a`](https://github.com/Foundation-0/continuum/commit/7ba67e6d195a526dd8baad9617cf2420c4b5d06a) (`Apache-2.0`).
- **Scope boundary:** The Lean theorems verify the exact algebraic virial/Cauchy–Schwarz bounds, $2\times 2$/$3\times 3$ Hankel obstruction lemmas, $K = 6$ harmonic $LDL^\top$ witness, and finite rational exclusion certificates. Numerical sweeps across wider $(E, \langle x^2 \rangle)$ grids and C/Python Hankel Wilkinson-tube comparisons live in the upstream pull request.

## Reproducing Everything

```bash
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env lean VerifyAxioms.lean
LEAN_NUM_THREADS=1 lake env leanchecker --fresh QuantumBootstrapCerts
LEAN_NUM_THREADS=1 lake env leanchecker --fresh VerifyAxioms
```
