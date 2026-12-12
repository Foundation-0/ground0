# Exact tropical compilation of compact ReLU networks

**Margin training produced a useful exact speedup.** It put 143 of 288 hidden units on one side of zero throughout the box. After folding, mean CPU time fell from 91.72 to 62.70 ns per sample, a **1.463×** speedup. Vanilla yielded just 7 stable units and 1.013×. L1 yielded 106 but only 1.029× because many were already disconnected. The small speed differences are within the observed run-to-run variation.

**The stronger solver changed very little on these trained networks.** Exact intervals found 253 stable units, linear back-substitution found 254, and LP with case splits found 256. We verified inputs of opposite signs for all 608 remaining units. Training changed the opportunity to fold far more than changing the bound method did.

**Zero error holds for the exported model.** Each of 81 parent/method folds has maximum absolute raw score difference **0 over the whole real box** by proof. The generated C11 expressions preserve this identity on every representable input under their integer-box precondition. Two native builds separately passed 35,356,656 kernel-versus-reference comparisons combined. Training, quantization and pruning can all change the original function.

## Design and denominators

Three tasks use the same input scale, with raw coordinates in [−128,128] representing [−1,1]. The 2D ellipse, 8D stroke orientation and 16D coordinate-envelope tasks are synthetic binary classification problems. Each has 4,096 distinct training and 2,048 disjoint held-out inputs. Each run uses a d → 16 → 16 → 1 ReLU MLP, two hidden layers, Adam and one of three losses. The tropical-margin penalty targets the eight least salient units per layer after ten warm-up epochs. It encourages a fixed sign over the box. Only post-training certificates authorize changes.

Seeds 0, 1 and 2 give 27 parents. From each floating checkpoint we separately kept widths 12 and 8 by outgoing L1 magnitude and fine-tuned for 15 extra epochs. All 81 models were quantized with a weight denominator of 32 and matching bias scales. Labels use a nonnegative raw logit for class 1. Training uses floating point. All certification, folding and forward evaluation of the exported functions use integers or exact rationals. See the training protocol (`d -> 16 -> 16 -> 1` ReLU MLP, denominator 32).

Each pooled regime has 9 parents, 288 hidden units and 18,432 test predictions. These reuse the same held-out set across seeds. Accuracy is a count of correct predictions, with no independence assumption across repeated test points. Each row below compares one method with its own equally specialized unfolded baseline. A dead unit has maximum preactivation ≤ 0. An active unit has minimum ≥ 0 and is replaced by its affine form. A neuron can define many local hyperplanes downstream. Counts refer to units, with planar cell counts reported separately.

## Collapsing and CPU cost

Linear means exact CROWN-style back-substitution with the interval fallback. LP includes exact simplex and case splits. For each task and regime, equal plans share one timed function. Speedup is the ratio of the means of per-model median CPU ns/sample. The nine task/seed pairs receive equal weight.

| Training | Method | Correct / 18,432 | Dead | Active | Folded / 288 | MACs before → after | 32-bit bytes before → after | CPU ns before → after | Speedup |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Vanilla | IBP | 17,789 | 0 | 4 | 4 (1.39%) | 3607 → 3631 | 15616 → 15696 | 127.01 → 127.55 | 0.996× |
| Vanilla | Linear | 17,789 | 1 | 4 | 5 (1.74%) | 3607 → 3614 | 15616 → 15624 | 127.01 → 126.77 | 1.002× |
| Vanilla | LP | 17,789 | 3 | 4 | 7 (2.43%) | 3607 → 3578 | 15616 → 15472 | 127.01 → 125.33 | 1.013× |
| L1 | IBP | 17,967 | 41 | 65 | 106 (36.81%) | 1487 → 1440 | 7136 → 6524 | 48.84 → 47.48 | 1.029× |
| L1 | Linear | 17,967 | 41 | 65 | 106 (36.81%) | 1487 → 1440 | 7136 → 6524 | 48.84 → 47.48 | 1.029× |
| L1 | LP | 17,967 | 41 | 65 | 106 (36.81%) | 1487 → 1440 | 7136 → 6524 | 48.84 → 47.48 | 1.029× |
| Margin | IBP | 17,724 | 49 | 94 | 143 (49.65%) | 3173 → 1840 | 13880 → 7976 | 91.72 → 62.70 | 1.463× |
| Margin | Linear | 17,724 | 49 | 94 | 143 (49.65%) | 3173 → 1840 | 13880 → 7976 | 91.72 → 62.70 | 1.463× |
| Margin | LP | 17,724 | 49 | 94 | 143 (49.65%) | 3173 → 1840 | 13880 → 7976 | 91.72 → 62.70 | 1.463× |

All three methods replayed **100%** of their sign eliminations, respectively 253/253, 254/254 and 256/256. Per-task counts use 96 units across three seeds. Entries below give dead + active and CPU speedup.

| Task | Training | Correct / 6,144 | IBP | Linear | LP |
|---|---|---:|---:|---:|---:|
| Ellipse | Vanilla | 6093 | 0 + 4 · 0.983× | 1 + 4 · 1.008× | 3 + 4 · 1.058× |
| Ellipse | L1 | 6054 | 14 + 20 · 1.037× | 14 + 20 · 1.037× | 14 + 20 · 1.037× |
| Ellipse | Margin | 6078 | 22 + 26 · 2.247× | 22 + 26 · 2.247× | 22 + 26 · 2.247× |
| Strokes | Vanilla | 5978 | 0 + 0 · 1.000× | 0 + 0 · 1.000× | 0 + 0 · 1.000× |
| Strokes | L1 | 6065 | 13 + 24 · 0.995× | 13 + 24 · 0.995× | 13 + 24 · 0.995× |
| Strokes | Margin | 6014 | 12 + 36 · 1.472× | 12 + 36 · 1.472× | 12 + 36 · 1.472× |
| Envelope | Vanilla | 5718 | 0 + 0 · 1.000× | 0 + 0 · 1.000× | 0 + 0 · 1.000× |
| Envelope | L1 | 5848 | 14 + 21 · 1.043× | 14 + 21 · 1.043× | 14 + 21 · 1.043× |
| Envelope | Margin | 5632 | 15 + 32 · 1.141× | 15 + 32 · 1.141× | 15 + 32 · 1.141× |

### What actually shrank

MACs count nonzero affine edges, including unit multipliers. Parameters add one bias slot per node. Both unfolded and folded kernels skip literal zero weights. Totals sum the nine plans, excluding graph indices. The 32-bit coefficient payload is a storage convention. Actual release function sizes come from `nm -S`. Packed estimates use the narrowest signed width per row's coefficient block and separately for its bias. Compiled functions embed literals, so these sizes are alternatives.

| LP comparison | Parameters | Parameter saving | MAC saving | Packed bytes | Native function bytes | Wall ns before → after |
|---|---:|---:|---:|---:|---:|---:|
| Vanilla | 3904 → 3868 | 0.92% | 0.80% | 4352 → 4872 | 49124 → 48654 | 152.03 → 148.63 |
| L1 | 1784 → 1631 | 8.58% | 3.16% | 2178 → 2008 | 18023 → 14566 | 61.55 → 57.66 |
| Margin | 3470 → 1994 | 42.54% | 42.01% | 3964 → 3427 | 37240 → 21670 | 100.92 → 66.50 |

* **Fill-in matters.** Replacing an active unit by a skip can create more edges than it removes. Vanilla IBP increased MACs by 24 and payload by 80 bytes. Even vanilla LP increased the packed estimate by 520 bytes because products can require wider weights.
* **Structural redundancy overlaps sign stability.** L1 produced 74/288 units with zero outgoing columns, including 39 dead, 34 active and one sign-changing unit. Thus 107/288 have at least one of these two reasons for redundancy. Vanilla and margin had no such columns. Counting only rows reachable from the output, L1 went from 214 to 181 ReLUs, 1,486 to 1,439 MACs and 6,836 to 6,516 bytes. GCC can eliminate disconnected expressions in either baseline. The sign folder retains the disconnected crossing unit in its plan.
* Margin sped up all nine pairs, L1 six, and vanilla two with six identical plans. Larger d made skips more costly. Even with nearly half the units stable, margin's speedup fell from 2.247× at d = 2 to 1.141× at d = 16.

## Pruning and the measured frontier

Entries below give **correct predictions out of 6,144 / mean CPU ns per sample**. A point dominates another when it is at least as accurate and at least as fast, strictly better on one. The frontier uses means across seeds within each task. It describes this run and its noise, with no claim of statistical separation.

| Task | Training | Parent | LP folded | Prune 12 + tune | Prune 8 + tune |
|---|---|---:|---:|---:|---:|
| Ellipse | Vanilla | 6093 / 92.68 | 6093 / 87.63 | 6094 / 55.68 | 6067 / 25.22 |
| Ellipse | L1 | 6054 / 37.24 | 6054 / 35.91 | 6084 / 53.63 | 6067 / 34.62 |
| Ellipse | Margin | 6078 / 83.97 | 6078 / 37.37 | 6081 / 52.11 | 6067 / 31.03 |
| Strokes | Vanilla | 5978 / 113.81 | 5978 / 113.81 | 5988 / 66.95 | 5969 / 38.20 |
| Strokes | L1 | 6065 / 37.45 | 6065 / 37.65 | 6057 / 57.54 | 6073 / 32.32 |
| Strokes | Margin | 6014 / 85.51 | 6014 / 58.09 | 6037 / 61.18 | 5996 / 36.05 |
| Envelope | Vanilla | 5718 / 174.55 | 5718 / 174.55 | 5671 / 118.39 | 5458 / 65.57 |
| Envelope | L1 | 5848 / 71.84 | 5848 / 68.87 | 5844 / 79.99 | 5597 / 49.06 |
| Envelope | Margin | 5632 / 105.70 | 5632 / 92.63 | 5656 / 80.61 | 5456 / 50.93 |

**No general Pareto win.** On ellipse, folded margin lies between fast width-8 vanilla and more accurate width-12 models. On strokes, width-8 L1 beats every other point in both metrics. On envelope, folded L1 has the highest accuracy, tied with its parent, and is faster than every width-12 model. The other frontier point is width-8 L1. The 16D margin model lost 216 correct predictions relative to L1 even before folding. Pruning receives extra optimization and has no equality requirement. The scientific advantage of folding is preserving every score of an already chosen model.

## Why zero error holds

For each preactivation aᵀv + b over the valid prefix constraints A v ≤ r, use s = +1 for dead and −1 for active. The two invariants are

```
λ ≥ 0, λᵀ A = s aᵀ, λᵀ r + s b ≤ 0  ⇒  s(aᵀv + b) ≤ 0.
W2[:,A] (W1[A,:] x + b1[A]) = (W2[:,A] W1[A,:]) x + W2[:,A] b1[A].
```

In the second line A denotes the active index set. Interval rows follow by induction. Secants and lower planes enclose every feasible ReLU. A split covers both phases, including their common boundary. A dual bound on every leaf therefore proves the sign for the entire box. Every dead contribution vanishes, each active contribution becomes its affine form, and the rest retain ReLU. Induction composes the identity through any consecutive folds. An independent backward expansion checks every surviving row. See [the exact proof construction](CERTIFICATES.md).

The standalone [checker](replay.py) replayed 763/763 method-specific eliminations with **774/774 dual leaves**. Two final LP decisions required multi-leaf proofs. It also verified 1,728 exact primal/dual equalities for root optima and 608 pairs of strict crossing witnesses. Every trained unit is classified. The independent 2D polygon census covered 2,846 final cells and agreed on all 288 planar hidden units. The per-network counts of distinct output formulas sum to 2,820. Sign elimination is complete here for individual units. Global minimization of the network or connected regions is a separate problem.

The C source checker parses a restricted straight-line grammar and compares signed expressions, references and ReLU assignments with the verified plans. With B(input) = 128 and B(row) = |b| + Σ |wᵢ| B(sourceᵢ), the largest bound over all plans was 3,359,807,365, including every partial sum and product. Signed 64-bit arithmetic suffices. The mathematical proof applies to real x in the box and to C semantics on **every integer input in [−128,128]ᵈ** with a valid pointer and conforming compiler. There is no floating-point inference, hot-path proof check, saturation, intermediate division or rounding. There is no claim about arbitrary outside inputs or a formal verification of GCC.

## Law 4 · Where certification stops paying

All first-layer preactivation ranges are exact by interval arithmetic. For layer two, width ratios below are medians of per-unit interval width divided by IBP width, omitting zero IBP widths. The simplex optimizes an outer relaxation. Even a tight relaxation optimum need not be the true network optimum.

| d | Positive IBP widths / 144 | Linear / IBP | LP / IBP | Root LP stable / 288 | After splits | Pivots | Splits | Max pivot denominator bits |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 127 | 0.547 | 0.515 | 87 | 89 | 3740 | 30 | 190 |
| 8 | 129 | 0.688 | 0.631 | 85 | 85 | 7485 | 0 | 194 |
| 16 | 115 | 0.720 | 0.710 | 82 | 82 | 11951 | 0 | 187 |

Exact planar enumeration gives a median true/IBP width of 0.361. Only 20 of 144 second-layer LP intervals match both exact extrema, including 17 with zero width. In ellipse vanilla seed 0, layer 1 unit 7 (zero-based), IBP gives upper bound 46,992 but linear relaxation proves −3,187. In seed 1 unit 14, the relaxed LP upper bound exceeds 126,151 while the true maximum is −17233891/398. Branching proves this unit dead. The 27-model certification run including replay took 18.324 CPU seconds. No trained case exhausted the 256-split budget per direction. These shallow tasks cannot establish tractability for deeper or wider trained models.

### Adversarial synthetic probes

All probes have a known maximum of **zero**. In the pair family the target sums differences of identical ReLUs without an equality presolve. In the tent family each pair encodes the two signed parts of t. Repeating t ← 128 − 2|t| preserves [−128,128]. The target is Σ|tᵢ| − 128d. The final target counts as a hidden layer. These probes use a separate 128-split cap **per direction**. Unknown means the correct conservative action was to keep the target.

| Family | d | Hidden layers | IBP upper | Linear upper | LP upper | Total splits | Decision |
|---|---:|---:|---:|---:|---:|---:|---|
| Pair | 2 | 2 | 256 | 256 | 128 | 3 | dead |
| Pair | 4 | 2 | 512 | 512 | 256 | 15 | dead |
| Pair | 8 | 2 | 1024 | 1024 | 512 | 256 | unknown |
| Pair | 16 | 2 | 2048 | 2048 | 1024 | 256 | unknown |
| Tent | 2 | 2 | 256 | 0 | 0 | 0 | dead |
| Tent | 2 | 3 | 768 | 256 | 256 | 6 | dead |
| Tent | 2 | 4 | 1792 | 768 | 768 | 22 | dead |
| Tent | 8 | 2 | 1024 | 0 | 0 | 0 | dead |
| Tent | 8 | 3 | 3072 | 1024 | 1024 | 128 | unknown |
| Tent | 8 | 4 | 7168 | 3072 | 3072 | 128 | unknown |

In the pair case, each unsplit input coordinate permits a spurious positive difference at zero. This split rule must distinguish the 2ᵈ independent sign patterns to prove the upper bound. Direct duplicate elimination would bypass this constructed wall. At d = 8 and four hidden layers, the tent probe reached a 425-bit pivot denominator. Exact arithmetic protects validity while leaving the combinatorial cost intact. See probe data and trained width statistics.

## Native tests, verification and resources

* Intel Core i9-11900H, Linux logical CPU 0 for timing, GCC 16.2.1, `-std=c11 -O3 -march=native` and separate `-O1 -march=native -fsanitize=undefined -fno-sanitize-recover=all`. Both builds compared raw scores to a separate generic integer C loop. UBSan was clean. The third training replicate also ran under UBSan.
* 105 distinct functions, 102,560–233,120 evaluations per function per build. Each family included 100,000 deterministic random draws, all corners, all corners one coordinate step inward on each axis, held-out inputs and, in 2D, all 66,049 integer points plus floor/ceiling neighbors of exact vertices. Repetitions are possible. Both builds produced max |Δ| = 0 on 17,678,328 comparisons each.
* Each warmed kernel used 21 rotating-order trials of 16 × 2,048 single-sample calls with a consumed checksum. Primary timings use thread CPU time. Wall readings include descheduling. The host was shared. Across distinct kernels the median within-kernel interquartile range was 12.53% of median CPU time. Frequency, contention and SMT make small differences uncertain. Raw observations and measurement conventions give the full protocol.
* CPython 3.14.8 modes `-I -B`, `-I -O -B` and `-I -B -W error` produced byte-identical stdout separately for training, solving, stress and deterministic replay. All regenerated model and proof files matched byte for byte. Clock readings are stored separately. Zero bare Python assertions. **920/920 defined mutants rejected**, including one changed multiplier per leaf, 82 wrong folds, 54 changed C expressions, two missing cases, and an actual out-of-box failure at x = −129 where the original gives −18 and the extrapolated fold gives 2. See the replay transcript.
* CUDA was disabled. No Lean or Lake commands, paid APIs, remotes, pushes or PRs. Linux kernel high-water RSS among measured children was **181,244 KiB**. The largest process-tree sample was **228,288 KiB** (repeat suite), native validation peaked at 123,996 KiB, and certification at 29,568 KiB. Supervisors sampled combined RSS about every 20 ms, with a 1,100 MiB per-process address-space limit. Some jobs overlapped. Summing every top-level measured stage peak, even disjoint stages, gives 608,292 KiB versus the 1,572,864 KiB budget. Sampling may miss short-lived spikes. Raw measurements are in the metric logs.

## Reproducibility and SHA-256

Run `replay.py` or inspect all 162 per-seed rows and the aggregates. `sha256sum -c SHA256SUMS` checks the delivered files including this report. The manifest excludes itself and local build scratch.

| File | SHA-256 |
|---|---|
| `tropical_cert.py` | `1a8603a138c1983067e232d7020c1075b5c3f2fccd152d331544e601d612b9df` |
| `replay.py` | `f0896ff82918e8d2e408ea1ab11283d944cc20d3236a22625da9aa07bf0fbafc` |
| `compile_c11.py` | `1c226ed66484b1b438084f1dbd987d82b8f47568224dd7fe105f1e3872ab8a1b` |
| `timings.json` | `98dbe5e4fc11d34212dd0749e4844c659636a41709f599be5cfe53d7ad595ef1` |
| `cases.csv` | `4fc874c71e615fba160ed39aa810250c455807b519280891b246db8d36ba7c1c` |
| `metrics/replay.txt` | `e858aae15f851a92504c422375b6e7e3bda2ff9bca28c8a40c39af1be6d0deb9` |
