# Relativistic $O^+(1, d)$ Invariants & Signature Obstructions

Companion exact-$\mathbb{Q}$ oracle to the Pure-`Init` Lean `4.36.0` package [`packages/relativistic-verge-causalgram-lean/`](../../packages/relativistic-verge-causalgram-lean/README.md) (`181/181 []` theorems, including `24/24 []` new relativistic Lorentz, quartic Hamiltonian, and signature-obstruction theorems in `RelativisticVerge.lean`).

[`relativistic_verge_oracle.py`](relativistic_verge_oracle.py) executes entirely in `fractions.Fraction` arithmetic (`0` floats, `0` bare `assert`s) and outputs [`relativistic_braid_oracle.json`](relativistic_braid_oracle.json):

- **Lorentz-force Casimir & causal inversion:** exact rational implicit-midpoint step on a $(1+3)$ charged particle conserving $Q(P) = 6$ with `0` drift across `10` steps (`11` events), Lorentz-boost invariance ($\beta = 3/5$, $\gamma = 5/4$), and `121/121` exact `CausalGram` directed causal-arrow decodings.
- **Covariant quartic compiler vs. Euclidean breakdown:** exact recovery of $(a, b) = (2, 1)$ with `0` held-out residual in both rest and boosted frames alongside exact conservation of $H_\eta$, $K_1, K_2, K_3$, and $L_{12}, L_{23}, L_{31}$, contrasted with Euclidean $SO(3)$ spatial Gram failure on the boosted trajectory (`recovered_a_b = [4479/32, -6]`, residual `67821/512`).
- **Indefinite-signature obstructions:** explicit nonzero null vector ($Q = 0$) and timelike-spacelike negative Gram determinant (`-36`).

## Verification

```bash
python3 -I -B relativistic_verge_oracle.py
```
