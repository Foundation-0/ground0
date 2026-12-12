# Recursive Constraint Sharpness & Cross-Domain Obstructions

An algebraic identity only constrains a problem as far as its hidden degrees of freedom are eliminated: once the latent variables are projected out, a necessary condition and an explicit construction can still separate sharply. This dossier (source commit `17efd0b6352a`) brings together five local derivations and one cross-cluster lower bound with pure-stdlib exact-$\mathbb{Q}$ checkers (`66/66` single-site mutations killed, zero floating-point literals, zero bare `assert`s).

## Core Results (`WHY_PEEL_REPORT.md`)

1. **Arithmetic classification of Barba completions & tensor Hadamard sharpness (Cluster A):** Every eligible $2n+1$ passes the local 2-adic square test, and coprimality forces $n = 2k(k+1)$ on the completion branch. For $n = 2^t p^a$ ($t \ge 2$, odd prime $p$), only $a = 1$ with $p = 2^{t-1} \pm 1$ or $n = 144$ survives (existence at $n = 144$ remains unclaimed; $n = 24$ refutes a naive modulo-16 exclusion). For every Hadamard order $h \ge 2$ and integer $d \ge 2$, tensoring orthogonal rows forces **$M(2h^d) = 2h^d$** (generalizing $M(2^t) = 2^t$, witnessed at $n \in \{8, 44, 48, 88, 288\}$ alongside $M = n+1$ frames at $12, 24, 112$).
2. **Three-apex pinned consistency & null-face infinity (Cluster B):** Over $K_6 - K_3$ in codimension one, pairwise distance compatibility $r_{ij}^2 = q_i q_j$ leaves a parity obstruction resolved by the 3-apex cycle identity $\det M / \det G = 2(r_{12} r_{13} r_{23} - q_1 q_2 q_3) = 0$ (`64` signed choices checked, rejecting wrong inertia and wrong magnitudes). On a null plane in Lorentz signature, polarization survives while inverse distance recovery admits infinitely many solutions.
3. **Confluent $k$-node divided differences & strict power-shell margins (Cluster C):** For $X_1 < \cdots < X_k$, $c = [X_1, \dots, X_k] Y = \sum_i w_i Y_i$ annihilates degree-$\le k-2$ secants and yields exact weighted orthogonal projection $\min_{\deg P \le k-2} \sum_j a_j (s_j - s_j(P))^2 = c^2 / \sum_j a_j \gamma_j^2$, while confluent divided differences give exact positive remainders $R_{p,q}(x,m)$ for $p > q \ge 1$ (`913` Newton vs series checks, `66` exponent pairs, `111` rational root isolations).
4. **Rayleigh two-contrast spectral monotonicity & $2r$-Loewner mode detector (Cluster D & Cross):** For a fixed network with $s > 0$, the inferred divider $k(t)$ is nonincreasing in nonunit positive contrasts $t$ (equality at two distinct contrasts forces a single divider plus spur across all contrasts, whereas separately feasible choices at two contrasts can fail jointly). Across $2r$ distinct positive contrasts $(x_i, y_j)$, the Loewner determinant $\det [(g(y_j) - g(x_i)) / (x_i - y_j)]$ strictly detects at least $r$ distinct active modes (two-divider witness $1/5400$), and $R$ distinct active modes plus at most one floating spur for $A$ are sharp over real conductances.
5. **Depth-$L$ linear-chain nilpotence & two-parameter rational Cayley bypass (Cluster E):** Ordered sums $C_2 = \cdots = C_L = 0$ characterize exactness of $F(t) = \prod_{i=L}^1 (A_i + t E_i)$ on the interpolation chord; for constant products with invertible square bases, transported increments sharply satisfy $N_i^L = 0$ (though reversing factors can preserve individual Jordan types while reintroducing drift). Paired rational Cayley paths remove synthetic bilinear and two-layer ReLU midpoint MSE (`1/64`, `1/128`) and CE jumps (`0.098278`, `0.030388` nats).

## Scope & Replay

- **Scope:** Classical/inherited identities carry novelty tier `N0`; the combined arithmetic classifications, 3-apex consistency criterion, power-shell margins, two-contrast monotonicity test, $2r$-Loewner mode detector, and depth-$L$ sharp chains are `N1` candidates within these exact receipts.
- **Files:** [`WHY_PEEL_REPORT.md`](WHY_PEEL_REPORT.md), [`verify.py`](verify.py), [`prediction_a.py`](prediction_a.py), [`prediction_diff.py`](prediction_diff.py), [`prediction_gram.py`](prediction_gram.py), [`prediction_e.py`](prediction_e.py), [`VERIFIED.txt`](VERIFIED.txt).
- **Replay:**
```bash
python3 -I -B verify.py
python3 -I -O -B verify.py
python3 -I -B -W error verify.py
```
