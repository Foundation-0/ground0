# Unique Barba Completion & Dyadic Extremal Theorem ($M(2^t) = 2^t$, $t \ge 3$)

For $n \ge 3$, let $M(n)$ be the maximum row count of a $\{\pm 1\}$ sign matrix of width $n$ with distinct-row inner products bounded by $|x_i x_k^\top| \le 2$. Closing such a packing under complements doubles its size, so $2 M(n)$ is the largest self-complementary binary code of length $n$ and minimum distance at least $n/2 - 1$.

## Main Results (`BarbaFrame` / `CoreInit`, Pure-`Init` Lean `4.36.0`)

1. **General upper bound & forced Barba completion (`BarbaFrame/Bound.lean` .. `BarbaFrame/Barba.lean`):** Whenever $4 \mid n$ and $n \ge 8$, every frame satisfies $M(n) \le n + 1$. Any $(n+1)$-row frame admits a unique completion (up to two global signs, [`BarbaFrame/Uniqueness.lean`](BarbaFrame/Uniqueness.lean)) $Y = [\operatorname{diag}(\sigma) X \mid p]$ satisfying $Y Y^\top = n I + J$, forcing $2n + 1 = r^2$ (`r` odd) so $n = 2q(q+1)$ for an integer $q$.
2. **Dyadic tightness (`BarbaFrame/Dyadic.lean`, `BarbaFrame/Sylvester.lean`, `BarbaFrame/Results.lean`):** If $n = 2^t$ with $t \ge 3$, then $q(q+1) = 2^{t-1}$ has no integer solution because consecutive integers have opposite parity, ruling out $n + 1$. Doubling by the Sylvester construction achieves $n$, proving **$M(2^t) = 2^t$ for all $t \ge 3$** (`sharp_dyadic`), while $n = 4$ fails at the boundary (`BarbaFrame.Boundary.obstruction`).
3. **Explicit conference-matrix witnesses (`BarbaFrame/Design.lean`, `BarbaFrame/Examples.lean`):** Constructive realizations of $M(n) = n + 1$ for $n = 2q(q+1)$ across $n \in \{12, 24, 112, 264, 760\}$.

See [`PROOF.md`](PROOF.md) for the mathematical argument, [`VERIFICATION.md`](VERIFICATION.md) for the `401` `[]`-axiom Lean `4.36.0` theorem record (`246` explicit public declarations + `private`/generated, `N1` candidate pending full prior-art check), and run the exact integer replay locally:

```bash
python3 -I -B verify.py
python3 -I -B rigidity_tests.py
```
