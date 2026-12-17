<!-- SPDX-License-Identifier: Apache-2.0 -->
# Schwarzschild parity, Ising dual gaps and CaB₆ bounds

Certify Schwarzschild parity, Ising dual gaps and CaB₆ percolation bounds · open on 16 December 2026. [Foundation-0/physics0#24](https://github.com/Foundation-0/physics0/pull/24) · [`56fe98241ec80919fba2bb7e9b4a9905b1e95d2f`](https://github.com/Foundation-0/physics0/commit/56fe98241ec80919fba2bb7e9b4a9905b1e95d2f)

The polar factor of the Chandrasekhar–Darboux operator is unitary on the full tortoise line and conjugates the self-adjoint Regge–Wheeler and Zerilli operators. For real $\omega>0$ and incidence from infinity, $T_+=T_-$ and $R_+=(A+i\omega)R_-/(A-i\omega)$, where $A=\lambda(\lambda+1)/(3M)$. The complex frequencies where $i\omega=\pm A$ require their own resonance analysis.

For each noninitial Pell convergent $p/q$ to $\sqrt2-1$, the dual $M(p/q)=(q-p)/(q+p)$ is the mediant with the previous convergent and the gap is $1/[q(p+q)]$. The dual lift multiplies the Pell norm by $-2$. Counting exits from a bridged CaB₆ octahedron gives $p_c^{\mathrm{bond}}>3473/10000$ and $p_c^{\mathrm{site}}>4513/10000$. For the galaxy proxy $Y_i=A E_i^qv_i^4/m_i$, the full positive calibration fibre is $(A,q,v_i,m_i)\mapsto(sA,q+\delta,t_i v_i,sE_i^\delta t_i^4m_i)$.

N1 for local algebraic certificates. N0 for priority of the percolation bounds. The exact thresholds and survey inference remain open.

[`ANALYSIS.md`](https://github.com/Foundation-0/physics0/blob/56fe98241ec80919fba2bb7e9b4a9905b1e95d2f/studies/darboux-ising-exact/ANALYSIS.md) · [`FUTURE_BACK_UNLOCKS.md`](https://github.com/Foundation-0/physics0/blob/56fe98241ec80919fba2bb7e9b4a9905b1e95d2f/studies/darboux-ising-exact/FUTURE_BACK_UNLOCKS.md) · [`README.md`](https://github.com/Foundation-0/physics0/blob/56fe98241ec80919fba2bb7e9b4a9905b1e95d2f/studies/darboux-ising-exact/README.md)

## Verification

812 exact checks. Standard-library Python. The verifier and certificate are byte-identical to the pinned commit.

```bash
cd theorems/darboux-ising-exact
set -euo pipefail
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify.py | cmp - CERT.json
done
sha256sum -c SHA256SUMS
```

[`CERT.json`](https://github.com/Foundation-0/physics0/blob/56fe98241ec80919fba2bb7e9b4a9905b1e95d2f/studies/darboux-ising-exact/CERT.json) · [`verify.py`](https://github.com/Foundation-0/physics0/blob/56fe98241ec80919fba2bb7e9b4a9905b1e95d2f/studies/darboux-ising-exact/verify.py)
