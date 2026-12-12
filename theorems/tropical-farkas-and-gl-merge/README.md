# Exact Farkas Tropical ReLU Folding & Bilinear/GL Merge Nilpotence Law

Two standalone exact-$\mathbb{Q}$ algebraic theorems and certificate checkers addressing piecewise-linear elimination and linear mode connectivity across neural weight blocks.

## 1. Exact Farkas Tropical ReLU Folding ([`tropical_farkas/`](tropical_farkas/CERTIFICATES.md))

Over prefix polyhedral constraints $A v \le r$ enclosing every ReLU by its lower bounds ($y \ge z$, $y \ge 0$) and upper secant ($(U - L) y \le U (z - L)$), a preactivation $z = a^\top v + b$ is globally dead ($s = +1$) or globally affine-active ($s = -1$) across the entire input box whenever dual Farkas multipliers $\lambda \ge 0$ satisfy

$$\lambda^\top A = s a^\top, \qquad \lambda^\top r + s b \le 0 \implies s(a^\top v + b) \le 0,$$

with case-splitting leaves ($y \le 0$ vs. $y \le z$) covering both phases including their shared boundary. Folding dead units to zero and active units via $W_2[:, A](W_1[A, :] x + b_1[A]) = (W_2[:, A] W_1[A, :]) x + W_2[:, A] b_1[A]$ preserves the real-box function with zero error.

- [`tropical_farkas/CERTIFICATES.md`](tropical_farkas/CERTIFICATES.md) & [`tropical_farkas/RESULTS.md`](tropical_farkas/RESULTS.md): derivation, Bareiss fraction-free certificate structure, and measured scope boundaries.
- [`tropical_farkas/replay.py`](tropical_farkas/replay.py) + 27 rational proof bundles in `tropical_farkas/proofs/`: pure-stdlib `fractions.Fraction` dual verifier (`0` bare `assert`s).

## 2. Bilinear / GL Merge Nilpotence Law $(D - I)^2 = 0$ ([`gl_merge/`](gl_merge/THEORY.md))

For aligned ReLU units ($e(t) = -t(1-t)\,\Delta w\,\Delta h - \bar w_t g_t$) and attention factor pairs $M = L^\top R$ ($M_t - \bar M_t = -t(1-t)\,\Delta L^\top \Delta R$), a full-row-rank relative invertible map $(D L, D^{-\top} R)$ preserves endpoint products everywhere on the gauge orbit, yet its interior interpolation error is

$$M_t - \bar M_t = t(1-t)\,L_A^\top (D^\top + D^{-\top} - 2I) R_A,$$

which vanishes at any interior $t \in (0, 1)$ at full row rank **if and only if** $(D - I)^2 = 0$ (satisfied by shears $D = I + N$ with $N^2 = 0$, and impossible for pure rescalings $D = sP$ whenever $s \ne 1$).

- [`gl_merge/THEORY.md`](gl_merge/THEORY.md) & [`gl_merge/RESULTS.md`](gl_merge/RESULTS.md): full derivation across ReLU chord gaps, Procrustes orthogonal lifting, Gram balancing $T = H^{-1/2}(H^{1/2} J H^{1/2})^{1/2} H^{-1/2}$, exact softmax error decomposition, and unbounded positive-scale counterexamples.
- [`gl_merge/exact.py`](gl_merge/exact.py): pure-stdlib `fractions.Fraction` oracle (`0` bare `assert`s) checking `2,012` exact rational equalities across all identities and obstructions.

## Verification

```bash
python3 -I -B tropical_farkas/replay.py tropical_farkas/proofs/*.json
python3 -I -B gl_merge/exact.py
```
