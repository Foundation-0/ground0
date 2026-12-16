# 10D Lattice Kissing Number (`κ*(B¹⁰) = 336`): Dual Rational & Lean 4.36.0 Certification and Cross-Dimension Harmonic LP Obstruction Atlas

Li and Zong (`arXiv:2612.18655`) proved that the ten-dimensional lattice kissing number is exact: $\kappa^*(B^{10}) = 336$, attained by the laminated lattice $\Lambda_{10}$. The harmonic core of their proof turns on a structural twist that is easy to misread as an ordinary Delsarte linear programme. In $d = 10$, the degree-4 even antipodal Delsarte LP has no feasible polynomial with strictly positive constant term $c_0 > 0$: a two-point Farkas certificate $(3, 2)$ supported at $t \in \{0, 1/2\}$ annihilates both $P_2^{(10)}$ and $P_4^{(10)}$ simultaneously, closing the classical $P(1)/c_0$ route altogether.

Li and Zong work around that wall by keeping the exact $c_0 = 0$ zonal spherical harmonic
$$
P(t) = P_4^{(10)}(t) = \frac{56 t^4 - 24 t^2 + 1}{33},
$$
whose Gegenbauer expansion is $(c_0, c_2, c_4) = (0, 0, 1)$, and pairing its unconditional positive-semidefinite Gram inequality (Lemma 6.10) with the Voronoï parity decomposition of minimal vectors across the $2^{10} - 1 = 1023$ nonzero cosets of $L / 2L$. Where $P(t)$ stays strictly negative across $[1/4, 1/2]$ (achieving its global minimum $-1/21$ at $t^2 = 3/14$ and taking $-3/352$ at $t = 1/4$ and $-1/22$ at $t = 1/2$), summing over the parity cosets cancels the $D_4$-coset count $n_L$ identically and collapses the bound to the sharp integer quadratic $25(s^2 - 34s) < 551397$, forcing $s \le 166$ ($2s \le 332 < 336$).

This study provides a zero-shared-code dual verification of the entire algebraic, harmonic, analytic, and lattice-witness core of that argument—once in pure Python `fractions.Fraction` (zero floats, zero bare `assert`s) and once in Pure-`Init` Lean `4.36.0` (33 public theorems, `leanchecker --fresh` exit code `0`, axioms strictly within `[propext, Quot.sound]`, zero `Classical.choice`)—together with an exact cross-dimension transfer and obstruction atlas for $d = 3 \dots 24$ (and universal theorems for all $d \ge 10$ and $d \ge 18$).

## What Is Verified

### 1. Exact Harmonic Polynomial & Unconditional Traceless 4-Tensor PSD (`Part 1`–`Part 2`)
- **Normalized Gegenbauer specialization (`d = 3..24`):** Orthogonal projection against the exact spherical measure $(1 - t^2)^{(d-3)/2}\,dt$ confirms $P_4^{(d)}(t) = ((d+2)(d+4)t^4 - 6(d+2)t^2 + 3)/(d^2 - 1)$ and $P_4^{(10)}(t) = (56t^4 - 24t^2 + 1)/33$ with Gegenbauer coefficients $(c_0, c_2, c_4) = (0, 0, 1)$.
- **Exact key evaluations and global minimum:** $P(0) = 1/33$, $P(1/4) = -3/352$, $P(1/2) = -1/22$, $P(1) = 1$, and universally
  $$
  (d + 4)\, P_4^{(d)}(t) + \frac{6(d + 1)}{d^2 - 1} = \frac{d + 2}{d^2 - 1}\bigl((d + 4)t^2 - 3\bigr)^2 \ge 0,
  $$
  giving $P_4^{(10)}(t) \ge -1/21$ for all rational $t$ (`P10_global_min_bound`, `P4_global_min_bound`).
- **Unconditional Lemma 6.10 PSD via traceless 4-tensor:** Defining the exact integer traceless symmetric 4-tensor $\tilde{T}_{ijkl}^{(d)}(x)$, we prove universal trace-vanishing $\sum_{i=0}^{d-1} \tilde{T}_{iikl}^{(d)}(x) = 0$ (`T4_trace_zero`), the exact Frobenius inner product identity $\langle \tilde{T}^{(d)}(x), \tilde{T}^{(d)}(y) \rangle_F = (d + 2)(d + 4)(d^2 - 1) \|x\|^4 \|y\|^4 P_4^{(d)}(\langle x, y\rangle / (\|x\|\|y\|))$ (`T4_gram_identity`), and hence $\sum_{a, b} P_4^{(d)}(\langle u_a, u_b \rangle) \ge 0$ unconditionally for every finite unit-vector configuration in every dimension $d \ge 2$ (`P4_gram_sum_nonneg`, `lemma610_unconditional_psd`).

### 2. Li & Zong Theorem 1.4 Analytic & Combinatorial Core (`Part 3`)
- **Pointwise and universal coset positivity:**
  - $G_6(4) = F_6(4) - 7137/2500 = 239/13750 > 0$ (`G6_at_4_scaled_pos`).
  - $G_h(2) > 0$ for all integers $h \ge 0$, verified directly for $h \le 24$ and via the exact positive-coefficient quadratic tail $1320000\, G_{25+k}(2) = 81972 k^2 + 4076628 k + 4192800 > 0$ for all $k \ge 0$ (`G_at_2_scaled_pos_all`).
  - Exact degree-4 homogeneous Bernstein positivity certificates (`F_scaled_bernstein_pos`) proving $F_h(\mu) > 0$ for all rational $\mu \in [2, 3]$ when $0 \le h \le 18$ (`Fh_pos_on_2_3`, 19 total certified subintervals summed across the 19 values of $h$ in Python) and for all rational $\mu \in [3, 4]$ when $0 \le h \le 10$ (`Fh_pos_on_3_4`, 15 total certified subintervals summed across the 11 values of $h$ in Python). Mutation tests confirm that $h = 19$ on $[2, 3]$ and $h = 11$ on $[3, 4]$ both fail positivity, so the boundary indices are sharp.
- **Exact $n_L$ cancellation and sharp quadratic ceiling:**
  $$
  \frac{1137}{10000} \cdot 12 + \frac{3}{5} \cdot 12 - \frac{7137}{2500} \cdot 3 = 0
  $$
  (`nL_exact_cancellation`). Summing the coset bounds over $1023$ nonzero cosets reduces the problem to $25(s^2 - 34s) < 551397$, where $25(166^2 - 34 \cdot 166) = 547800 < 551397 < 555275 = 25(167^2 - 34 \cdot 167)$, forcing $s \le 166$ and $2s \le 332 < 336$ (`thm14_quadratic_bound`, `thm14_quadratic_tight`, `thm14_coset_aggregation`).

### 3. Unconditional Lower-Bound Witness $L_{336} \cong 2\Lambda_{10}$ (`Part 4`)
- Constructed explicitly by gluing $\tfrac{1}{2} E_8$ to $A_2$ along the 4-element glue group $\mathbb{Z}_2 \times \mathbb{Z}_2$ under the exact integer quadratic form $\sum_{i=0}^8 x_i^2 + 3 x_9^2$.
- Both Lean and Python prove that $L_{336}$ is a genuine additive lattice (`inL336_zero`, `inL336_add`, `inL336_neg`, `inL336_sub`), that every nonzero vector satisfies $\langle v, v\rangle \ge 8$ (`inE8_min_norm`, `L336_min_norm_ge_8`), and that any two distinct minimal vectors automatically satisfy $2\langle u, v\rangle \le 8$ (angular separation $\ge 60^\circ$, `L336_distinct_minimal_angle`).
- All 336 explicit minimal vectors (coset split $240 + 32 + 32 + 32$; 168 antipodal lines; Gram determinant $786432 = 3 \cdot 2^{18}$; center density squared $\delta^2 = 1/768$; line-pair cosine histogram $0 \mapsto 6012$, $1/4 \mapsto 3456$, $1/2 \mapsto 4560$; Lemma 6.10 half-shell sum $648/11 > 0$) are certified as distinct minimal vectors of $L_{336}$, giving $\kappa^*(B^{10}) \ge 336$ unconditionally (`lambda10_kissing_lower_bound_336`).

### 4. Cross-Dimension Harmonic LP Transfer & Obstruction Atlas (`Part 5`)

Testing whether low-degree even harmonic LPs or parity-coset bounds transfer across dimensions $d \in \{3 \dots 24\}$ yields exact algebraic phase boundaries rather than numerical guesses:

| Regime | Dimensions | Exact Behaviour | Formal Certificate |
| :--- | :--- | :--- | :--- |
| Degree-4 even antipodal LP | $d = 3 \dots 9$ | Feasible; exact even upper bounds `12, 24, 42, 72, 126, 240, 594` (sharp for $d = 3, 4, 6, 7, 8$ lattices; $D_5$ has 40 vs 42; $\Lambda_9$ has 272 vs 594) | `deg4_antipodal_parametric_d3_to_9` |
| Degree-4 Farkas wall | **All $d \ge 10$** | **Infeasible** ($c_0 > 0$ impossible): exact two-point Farkas weights $(w_0, w_{1/2}) = (d - 4, 4)$ satisfy $\langle w, P_2^{(d)} \rangle = 0$ and $\langle w, P_4^{(d)} \rangle \ge 0$ (equality at $d = 10$, strictly positive for $d \ge 11$) | `deg4_farkas_obstruction_all_d_ge_10` |
| Degree-6 even antipodal LP | $d = 8 \dots 17$ | Feasible via exact double-root maximizer $h_r(u) = (u - r)^2(u - 1/4)$: even upper bounds `240, 366, 550, 820, 1228, 1866, 2940, 4962, 9792, 32946` (at $d = 10$, `550` is far weaker than `336`; for $d = 3 \dots 7$, setting $c_6 = 0$ recovers the tighter degree-4 bounds) | `python/verify_all.py` |
| Shared $(d^2 - 18d + 8)$ wall | **All $d \ge 18$** | Both $P_4^{(d)}(1/2)$ (which flips from $-1/512$ at $d = 17$ to $+1/646$ at $d = 18$) and the universal degree-6 even antipodal two-point Farkas obstruction at $u_1 = \frac{d - 10}{(d - 4)(d + 2)}, u_2 = \frac{1}{4}$ share the exact quadratic factor $(d^2 - 18d + 8) > 0$ | `P4_half_reflection_and_wall_d_ge_18`, `deg6_farkas_obstruction_all_d_ge_18` |

Beyond the pure harmonic walls, the Voronoï $L/2L$ antipodal-line occupancy ratio $(\kappa_{\text{best}}/2)/(2^d - 1)$ decays exponentially with dimension: $8/17 \approx 47.1\%$ at $d = 8$, $136/511 \approx 26.6\%$ at $d = 9$, $56/341 \approx 16.4\%$ at $d = 10$, $219/2047 \approx 10.7\%$ at $d = 11$, $6/65 \approx 9.2\%$ at $d = 12$, $144/4369 \approx 3.3\%$ at $d = 16$, and $24/4097 \approx 0.59\%$ at $d = 24$. That dilution explains why Li and Zong's parity-coset coupling gives exact leverage at $d = 10$ but cannot simply be copied onto higher-dimensional kissing frontiers without stronger harmonic degrees or non-binary quotient structure.

## Novelty, Citations, and Scope Boundaries

- **Novelty accounting (`N0` / `N1`):**
  - `N0` (independent formalization & exact verification): Parts 1–4 independently formalize and dual-verify the exact harmonic polynomial, unconditional traceless 4-tensor PSD inequality (Lemma 6.10), analytic Bernstein/quadratic core (Theorem 1.4), and 336-vector lattice lower bound $\Lambda_{10}$ from Li & Zong (`arXiv:2612.18655`), building on classical Delsarte–Goethals–Seidel / Levenshtein harmonic linear programming.
  - `N1` (exact obstruction certificates & formal atlas): Part 5 provides machine-checked universal Farkas obstruction certificates for all $d \ge 10$ (degree 4) and all $d \ge 18$ (degree 6), explicitly isolating the shared $(d^2 - 18d + 8)$ factor linking the $P_4^{(d)}(1/2)$ sign flip to the degree-6 antipodal feasibility boundary, together with the exact rational $L/2L$ occupancy decay profile across $d = 3 \dots 24$.
- **Honest scope boundary:** Lean formally proves all 33 theorems listed in `lean/VerifyAxioms.lean` (`5` with empty axiom footprint `[]`, `5` depending only on `[propext]`, `23` depending only on `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`, zero `native_decide`, zero `Lean.ofReduceBool`/`Lean.trustCompiler`, and `leanchecker --fresh` exit code `0`). Specifically, the Lean upper-bound theorem `thm14_coset_aggregation` takes as explicit hypotheses the per-coset multiplicity bounds from the Voronoï geometric classification in Sections 2–5 of `arXiv:2612.18655` (that any lattice with $n_L > 0$ or the stated coset bounds satisfies the aggregated coset inequality); the geometric casework of Sections 2–5 of Li & Zong reducing arbitrary 10D lattices with $\kappa^*(L) \ge 336$ to those coset inequalities is **not** formalized here. The lower-bound theorem `lambda10_kissing_lower_bound_336` ($\kappa^*(B^{10}) \ge 336$) and all harmonic PSD and Farkas obstruction theorems are completely unconditional.

## Reproducing Locally

```bash
bash studies/lattice-kissing-10d-harmonic-lp/check.sh
```

To run individual checks directly:

```bash
# Exact rational verifier (3-mode R4 parity: -I -B, -I -O -B, -I -B -W error)
python3 -I -B studies/lattice-kissing-10d-harmonic-lp/python/verify_all.py

# Adversarial mutation suite (16/16 mutants killed)
python3 -I -B studies/lattice-kissing-10d-harmonic-lp/tests/test_mutations.py

# Isolated Lean 4.36.0 build, axiom manifest check, and leanchecker --fresh
python3 -I -B studies/lattice-kissing-10d-harmonic-lp/python/verify_all.py --build

# Checksum integrity
(cd studies/lattice-kissing-10d-harmonic-lp && sha256sum -c SHA256SUMS)
```

## References

- Z. Li and C. Zong, *The Kissing Number of the 10-Dimensional Ball is 336* (lattice kissing number $\kappa^*(B^{10}) = 336$), `arXiv:2612.18655` (2026).
- P. Delsarte, J. M. Goethals, and J. J. Seidel, *Spherical codes and designs*, Geometriae Dedicata 6 (1977), 363–388.
- A. M. Odlyzko and N. J. A. Sloane, *New bounds on the number of unit spheres that can touch a unit sphere in $n$ dimensions*, J. Combin. Theory Ser. A 26 (1979), 210–214.
- V. I. Levenshtein, *On bounds for packings in $n$-dimensional Euclidean space*, Soviet Math. Dokl. 20 (1979), 417–421.
- J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Springer (1999).
