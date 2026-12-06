<!-- SPDX-License-Identifier: Apache-2.0 -->
# Sum-vs-OR Wire Overhead `|P| + |Q| = 148` and `q = 149` Crossover (Pure-`Init` Lean `4.36.0`)

Lowering the 24-rectangle disjoint partition overhead of Watson's Kronecker square $B \otimes B$ to $|P| + |Q| = 63 + 85 = 148$ moves the cancellation-free sum-vs-OR wire crossover $24(q+1) + (|P| + |Q|) < 25(q+1)$ down to $q \ge 148$; because $148 = 4 \times 37$ is not a prime power while $149$ is prime, the projective-plane separation already triggers at $q = 149$ ($N = 22{,}351$) rather than waiting until $q = 154$ or $q = 157$ ($N = 24{,}807$).

`SumOrGap154Tighten.lean` formalises this end-to-end inside standalone Pure-`Init` Lean `4.36.0` (`packages = []`, zero Mathlib, `306/306` public theorems reporting `[]` empty axioms in `VerifyAxioms.lean` and `leanchecker --fresh`).

## What the Lean Kernel Certifies

1. **Disjoint 24-rectangle partition (`|P| + |Q| = 148 < 154 < 157`) and $\mathrm{rank}_{\mathrm{SUM}}(B) = 5$:**
   - `watsonBB_rects24_valid_partition` verifies that `24` arbitrary `List Nat` combinatorial rectangles cover all `225` ones of `watsonBB` exactly once across all `625` entries, with `0` overlaps and `0` zeros touched (`watsonBB_rects24_P_weight`, `watsonBB_rects24_Q_weight`, `watsonBB_rects24_PQ_sum`, `watsonBB_rects24_strictly_below_154`, `watsonBB_rects24_strictly_below_157`).
   - `watsonB_rank_sum_eq_5` combines an explicit score-`643` integer dual ruling out every $4$-rectangle disjoint partition (`watsonB_rank_sum_ge_5`) with an explicit $5$-rectangle witness (`watsonB_rank_sum_le_5`).
2. **Universal `PG(2, q)` incidence and `SumCircuit` bounds (`∀` prime `q >= 148`):**
   - `NatPrime`, `pg2Mat_symm`, `pg2Mat_weight`, `pg2Mat_k22_free`, `not_prime_power_148`, `prime_149`, and `prime_157` certify the universal projective-plane family and prime thresholds.
   - `cylinder_cut_lower_bound` bounds every cancellation-free `SumCircuit` DAG (`empty`, `wire`, `overlay`, `relabel`, `gather`, `scatter`), while `threeLayerDAG` and `copiesDAG` establish `find_q1_148_unequal_disproof` and `find_q1_148_equal_disproof` for every prime `q >= 148`.
3. **Explicit `q = 149` and `q = 157` integer separations:**
   - **`q = 149` (`N = 22,351`):** unequal `83,771,548 < 83,816,250` (gap `44,702 = 2N`, ratio `1874/1875`); equal `1,872,377,869,348 < 1,873,377,003,750` (gap `999,134,402 = 2N^2`) via `find_q1_q149_unequal_certified` and `find_q1_q149_equal_certified`.
   - **`q = 157` (`N = 24,807`):** unequal `97,739,580 < 97,987,650` (gap `248,070 = 10N`, ratio `394/395`); equal `2,424,625,761,060 < 2,430,779,633,550` (gap `6,153,872,490 = 10N^2`) via `find_q1_q157_unequal_certified` and `find_q1_q157_equal_certified`.

## Scope Boundaries

- Lean verifies the explicit 24-rectangle partition, `148 < 154 < 157` arithmetic bounds, `SumCircuit` upper and lower bounds, and universal `q >= 148` separation; comparing `148` against earlier `154` or `157` constructions (`arXiv:1304.0513`) is bibliographic context rather than a formal optimality proof over all `24`-rectangle covers.
- `SumCircuit` models monotone/cancellation-free sum DAGs over `Nat`, `HasSumRankLe` denotes disjoint combinatorial rectangle partition rank (`rank_SUM`), and the asymptotic conjecture $\mathrm{gap}_{\mathrm{SUM/OR}}(n) = n^{1-o(1)}$ remains open.
- Also submitted as [Foundation-0/math0#80](https://github.com/Foundation-0/math0/pull/80).

## Verification

```bash
python3 -I -B ../../scripts/verify_lean_packages.py --package sum-or-gap-148-q149-lean --build
```
