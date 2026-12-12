# Joint gauge alignment and linear mode connectivity

**Joint alignment lowered the mean clean midpoint loss barrier on both tasks.** Against permutation-only matching it won 10 of 10 geometry pairs and 9 of 10 lookup pairs. The gains were 0.401328 and 0.527638 nats per example. On lookup it still lost 11.123 percentage points of midpoint accuracy relative to the endpoints. Exact zero is a theorem for copies on a shared gauge orbit. Independent seeds have no such guarantee.

| Clean, independent | Mean endpoint accuracy | Perm midpoint accuracy | Joint midpoint accuracy | Perm barrier | Joint barrier | Paired gain ± SE |
|---|---:|---:|---:|---:|---:|---:|
| Geometry | 98.0225% | 82.4512% | 93.7988% | 0.475980 | 0.074652 | 0.401328 ± 0.044978 |
| Lookup | 100% | 68.7207% | 88.8770% | 0.866154 | 0.338517 | 0.527638 ± 0.136753 |

* [Derivations and proofs](THEORY.md) cover arbitrary pairings, exact softmax output error, path lifting, zero weights, singular heads, full-rank GL balancing and the sharp product-path obstruction.
* Grid points, per-pair barriers, unrounded means, paired effects and layer interventions give the results at full binary64 print precision. All reductions below use the same ten pairs per task with no exclusions.

## What is exact

Take $t=\alpha$, $\Delta x=x_B-x_A$ and bars for endpoint chords. A ReLU unit has incoming row $a$ including its bias, activation $h=[ax]_+$ and output weight $w$. Its activation chord gap at fixed input is $g_t=\bar h_t-[\bar a_t x]_+$. Let $s$ be a positive scale taking the incoming weights of A to those of the correctly paired copy and dividing the outgoing weights. The identities below are per unit or factor pair.

> ReLU gives e(t)=-t(1-t)Δw Δh-w_t g_t and e(1/2)=(s+1/s-2)w h/4 after correct permutation.
>
> For M=LᵀR, M_t-M̄_t=-t(1-t)ΔLᵀΔR and M₁/₂-M̄₁/₂=-ΔLᵀΔR/4.

For attention use $(L,R)=(Q,K)$ or $(V,O)$, storing $W_V^\top$ as $V$. For scores $C=XQ^\top K Y^\top/\sqrt{k}$, probabilities $S=\mathrm{softmax}(C)$ and $Z=YV^\top O$, the head error is

$$F_t-\bar F_t=S_t(Z_t-\bar Z_t)+(S_t-\bar S_t)\bar Z_t-t(1-t)\Delta S\,\Delta Z.$$

The midpoint uses $t=1/2$ in every term, including the correction to the scores. Changes in softmax matter. For logits $z$, label $y$ and partition function $Z_*(z)=\sum_j e^{z_j}$, the exact per-example midpoint cross-entropy barrier is

$$b(1/2)=\log\frac{Z_*(z_{1/2})}{\sqrt{Z_*(z_A)Z_*(z_B)}}-(z_{1/2}-\bar z_{1/2})_y.$$

1. **ReLU.** Multiply the incoming row by $d^*=\sqrt{\|w\|/\|a\|}$ and divide the outgoing row by it. The two norms equal $\sqrt{\|a\|\|w\|}$. The pair is invariant because $d^*$ transforms inversely. Unit-normalize a surviving one-sided row and fix the double zero. Match in these coordinates, then apply $d^*_B/d^*_A$ to the matched B row and its reciprocal to the outgoing row. This leaves A fixed and is functionally equivalent along the entire line to interpolating two balanced endpoints.
2. **Heads.** Solve independent orthogonal Procrustes problems for stacked $[Q\ K]$ and $[V\ O]$ for every candidate head match. Sum their squared residuals before Hungarian assignment. Orthogonal maps include reflections. Permutations act on basis and scale slots, giving the semidirect products detailed in the proof.
3. **Zero barrier.** On the same orbit a zero-cost assignment exists for each block. All selected terms at the minimum must vanish. The lifted B then equals A coordinate by coordinate, including untouched parameters. Every interpolated point equals A, for all real $t\in[0,1]$. Finite rational examples and floating-point checks have separate roles.
4. **Limits.** With a true logit of zero and wrong logit $[1]_+-2$, endpoint wrong logits equal $-1$. Rescaling the unit by $s=e^\sigma$ yields midpoint wrong logit $-1+(s+1/s-2)/4$. Cross-entropy can diverge even with the right permutation. Two identical half-weight units scaled by $e^{\pm\sigma}$ give literal log-scale SD $\sigma$. This is an existence result. Accuracy is bounded. Rotations alone on a fixed finite network and dataset form a compact family, so they cannot cause an unbounded continuous loss. A half-turn can erase a product, and changing network norms can make that loss arbitrarily large.
5. **GL obstruction.** Full-row-rank pairs admit a Gram balance via $T(LL^\top)T=RR^\top$, followed by an orthogonal match. A remaining GL map $D$ on the left and $D^{-\top}$ on the right preserves the endpoint product. The interior product stays exact iff $(D-I)^2=0$ at full row rank. This includes some shears. If $D=sP$ with $s>0$, $s\ne1$ and $P$ orthogonal, no orthogonal choice can remove the product error. GL can restore the factors by changing their norms. The measured attention basis changes are orthogonal. GL is a theoretical extension.

## Experimental design

Each task uses 20 independently sampled initializations and minibatch streams, grouped into ten disjoint pairs. Geometry uses adjacent seeds 6000–6019 and lookup uses 6100–6119. The training data are shared within task. All 40 checkpoints and training accuracies are included. Each checkpoint contains 546 binary64 parameters. No warm start, shared initialization, interpolation training or post-merge optimization was used.

* Each input has five 8-dimensional tokens. The first queries the other four with three heads of dimension two. Add the sum of projected head outputs to the query and use a 32-unit ReLU block with biases and two logits. Both tasks train all four projections and both MLP matrices. The attention output feeds the MLP directly.
* **Geometry** asks whether a two-dimensional query falls within radius 0.82 of the mean of four noisy context points. **Lookup** asks for the bit at a one-hot query address in a shuffled table of four one-hot keys with independent bits and nuisance coordinates. Each task uses 4,096 training and 1,024 held-out test examples. Development checks used separate examples and seeds 0–4. The fixed training schedule uses Adam, 500 steps, batch 96 sampled with replacement and learning rate 0.01 decaying linearly over the final 100 steps. The model and sampling conventions give the complete sampling conventions.
* All test inputs differ from training inputs as full arrays. Lookup is a finite i.i.d. task. Ignoring nuisance noise, **966 of 1,024** test rows repeat an ordered symbolic training case. Ignoring context order too, all 64 possible address and bit-table combinations occur in training. Perfect lookup endpoints provide limited evidence about generalization to new algorithms or longer tables.
* **Same orbit** uses A and a gauge copy of A. **Independent** uses A and B or a gauged B. PDO.5 and PDO2 force neuron and head derangements, with centered Gaussian log-scales standardized to population SD 0.5 or 2. Each projected pair gets the largest squared displacement among four independent $O(2)$ draws in its slot. This is a weight-based stress test, with no path selection using losses or labels. The two severities reuse the permutations, directions and rotations. The same random stream is used for both families but candidate selection depends on the weights. A mild shift can improve a baseline. All shifts reuse the same seed pairs.
* The matcher receives only weights and, for Act, unlabeled probes. **Raw** copies B. **Perm** uses Hungarian squared Euclidean costs on incident MLP weights including bias, and on unrotated whole heads. This is a local implementation of Git Re-Basin-style permutation-only weight matching for this architecture. **Path** balances MLP units, matches and lifts them, keeping the Perm head rule. **Joint** also matches and rotates the heads. **Act** uses squared differences of unit-normalized ReLU response vectors on the first 128 training examples plus 0.01 times balanced weight cost. A zero trace stays zero. It applies the same head algorithm to projections of the four factors on the first 120 flattened training tokens augmented by eight identity rows. These anchors resolve null and duplicate probe ambiguities. O is probed in its stored orientation. All alignments are frozen before test loading.

## Scoring

For each pair and method, evaluate all weights on the straight line $(1-t)A+t\mathcal T(B)$ at $t=0,0.1,\ldots,1$. Let $b(t)=L_t-[(1-t)L_0+tL_1]$ for test mean cross-entropy in nats. **Mid** is signed $b(0.5)$ and **Drop** is the endpoint mean accuracy minus midpoint accuracy in percentage points. **Area** is the trapezoid integral of the grid values $\max(b(t),0)$. The CSV also records the signed area. **Peak** is the mean of the ten per-pair grid maxima. **Largest** is the single maximum over those pairs and grid points. These finite-grid peaks can miss a larger value between samples. Tables show six decimals. The CSV retains all roundoff.

## Same-orbit copies

| Task | Gauge | Method | Mid | Drop (pp) | Area | Peak | Largest |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: |
| Geometry | PDO.5 | Raw | 0.640491 | 22.539062 | 0.336045 | 0.643172 | 1.295509 |
| Geometry | PDO.5 | Perm | 0.292751 | 10.507812 | 0.152196 | 0.292751 | 0.597669 |
| Geometry | PDO.5 | Path | 0.275176 | 10.458984 | 0.144645 | 0.275176 | 0.548993 |
| Geometry | PDO.5 | Joint | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.000000 |
| Geometry | PDO.5 | Act | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.000000 |
| Geometry | PDO2 | Raw | 25.060790 | 43.593750 | 15.753668 | 25.060790 | 67.055846 |
| Geometry | PDO2 | Perm | 7.689089 | 26.171875 | 4.689090 | 7.689089 | 17.446496 |
| Geometry | PDO2 | Path | 0.275176 | 10.458984 | 0.144645 | 0.275176 | 0.548993 |
| Geometry | PDO2 | Joint | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.000000 |
| Geometry | PDO2 | Act | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.000000 |
| Lookup | PDO.5 | Raw | 0.915652 | 29.687500 | 0.424890 | 0.915873 | 2.618305 |
| Lookup | PDO.5 | Perm | 1.531977 | 32.363281 | 0.642624 | 1.533259 | 3.731659 |
| Lookup | PDO.5 | Path | 1.451594 | 32.226562 | 0.612801 | 1.452791 | 3.552677 |
| Lookup | PDO.5 | Joint | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.000000 |
| Lookup | PDO.5 | Act | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.000000 |
| Lookup | PDO2 | Raw | 5.475907 | 40.849609 | 2.908844 | 5.475907 | 13.357593 |
| Lookup | PDO2 | Perm | 8.216790 | 33.320312 | 3.489535 | 8.216790 | 29.485946 |
| Lookup | PDO2 | Path | 1.451594 | 32.226562 | 0.612801 | 1.452791 | 3.552677 |
| Lookup | PDO2 | Joint | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.000000 |
| Lookup | PDO2 | Act | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.000000 |

Joint and Act have zero mathematical barrier. On these 80 aligned paths the largest absolute measured loss deviation was $2.776\times10^{-17}$ nats, with zero accuracy change. The largest aligned parameter deviation from A was $2.304\times10^{-15}$. Over **all** 500 transformed endpoints the maximum logit error relative to the original partner was $1.7764\times10^{-14}$ and no predicted label changed. The repeated Path values reflect identical head gauges and removal of positive scales.

## Independent initializations

| Task | Gauge | Method | Mid | Drop (pp) | Area | Peak | Largest |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: |
| Geometry | clean | Raw | 0.573839 | 24.213867 | 0.304522 | 0.573839 | 0.999293 |
| Geometry | clean | Perm | 0.475980 | 15.571289 | 0.250495 | 0.475980 | 0.666617 |
| Geometry | clean | Path | 0.476776 | 15.678711 | 0.251032 | 0.476776 | 0.666561 |
| Geometry | clean | Joint | 0.074652 | 4.223633 | 0.039083 | 0.074652 | 0.130726 |
| Geometry | clean | Act | 0.039447 | 2.436523 | 0.021210 | 0.039613 | 0.074616 |
| Geometry | PDO.5 | Raw | 0.799654 | 27.329102 | 0.422451 | 0.805999 | 1.774729 |
| Geometry | PDO.5 | Perm | 0.269035 | 10.219727 | 0.141158 | 0.269035 | 0.513570 |
| Geometry | PDO.5 | Path | 0.243692 | 9.780273 | 0.128539 | 0.243692 | 0.461628 |
| Geometry | PDO.5 | Joint | 0.074652 | 4.223633 | 0.039083 | 0.074652 | 0.130726 |
| Geometry | PDO.5 | Act | 0.039447 | 2.436523 | 0.021210 | 0.039613 | 0.074616 |
| Geometry | PDO2 | Raw | 24.096195 | 48.110352 | 15.087961 | 24.096195 | 79.292494 |
| Geometry | PDO2 | Perm | 7.961542 | 27.641602 | 4.806634 | 7.967156 | 21.809131 |
| Geometry | PDO2 | Path | 0.243692 | 9.780273 | 0.128539 | 0.243692 | 0.461628 |
| Geometry | PDO2 | Joint | 0.074652 | 4.223633 | 0.039083 | 0.074652 | 0.130726 |
| Geometry | PDO2 | Act | 0.039447 | 2.436523 | 0.021210 | 0.039613 | 0.074616 |
| Lookup | clean | Raw | 0.698188 | 35.517578 | 0.294195 | 0.703867 | 1.294143 |
| Lookup | clean | Perm | 0.866154 | 31.279297 | 0.364156 | 0.913821 | 1.846674 |
| Lookup | clean | Path | 0.956563 | 29.882812 | 0.399782 | 1.006693 | 2.425161 |
| Lookup | clean | Joint | 0.338517 | 11.123047 | 0.128296 | 0.345213 | 0.667576 |
| Lookup | clean | Act | 0.375984 | 13.603516 | 0.138875 | 0.376565 | 1.211486 |
| Lookup | PDO.5 | Raw | 0.668829 | 30.361328 | 0.308691 | 0.707818 | 1.200594 |
| Lookup | PDO.5 | Perm | 0.653386 | 22.216797 | 0.290899 | 0.719331 | 1.746023 |
| Lookup | PDO.5 | Path | 0.664822 | 21.162109 | 0.300033 | 0.747451 | 1.726842 |
| Lookup | PDO.5 | Joint | 0.338517 | 11.123047 | 0.128296 | 0.345213 | 0.667576 |
| Lookup | PDO.5 | Act | 0.375984 | 13.603516 | 0.138875 | 0.376565 | 1.211486 |
| Lookup | PDO2 | Raw | 5.483138 | 46.884766 | 3.351693 | 6.619230 | 19.293538 |
| Lookup | PDO2 | Perm | 4.260286 | 33.691406 | 2.585728 | 5.714390 | 21.849964 |
| Lookup | PDO2 | Path | 0.664822 | 21.162109 | 0.300033 | 0.747451 | 1.726842 |
| Lookup | PDO2 | Joint | 0.338517 | 11.123047 | 0.128296 | 0.345213 | 0.667576 |
| Lookup | PDO2 | Act | 0.375984 | 13.603516 | 0.138875 | 0.376565 | 1.211486 |

Regauging B changed Joint and Act aligned parameters by at most $2.221\times10^{-15}$ across both tasks. Their barriers consequently repeat to displayed precision. This stability can fail on unrelated networks with tied assignments or nonunique Procrustes optima. Joint's positive barriers here rule out exact straight-line connectivity for these chosen transforms. We did not optimize over all possible paths.

### Paired results and failures

Gains are Perm minus Joint. Standard errors use sample SD of the ten paired midpoint differences divided by $\sqrt{10}$, conditional on the shared data. A tie means absolute difference at most $10^{-10}$. Wins and losses refer to Joint. These are descriptive summaries.

| Task | Gauge | Mid gain | Paired SE | Median gain | Wins / ties / losses | Drop gain (pp) |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Geometry | clean | 0.401328 | 0.044978 | 0.416055 | 10 / 0 / 0 | 11.347656 |
| Geometry | PDO.5 | 0.194383 | 0.053098 | 0.161511 | 10 / 0 / 0 | 5.996094 |
| Geometry | PDO2 | 7.886890 | 1.928579 | 5.208468 | 10 / 0 / 0 | 23.417969 |
| Lookup | clean | 0.527638 | 0.136753 | 0.513862 | 9 / 0 / 1 | 20.156250 |
| Lookup | PDO.5 | 0.314869 | 0.113555 | 0.246773 | 8 / 0 / 2 | 11.093750 |
| Lookup | PDO2 | 3.921770 | 1.358887 | 2.229328 | 10 / 0 / 0 | 22.568359 |

* On clean lookup, pair 4 (6108, 6109) goes from **0.540998 to 0.559109** under Joint. Its drop also increases from 22.168 to 22.363 points, though area improves. With PDO.5, pairs 4 and 6 lose to Perm. On clean lookup even Raw beats Perm in mean loss barrier, despite worse mean accuracy drop.
* Switching from Joint to Act improves geometry by 0.035205 nats on average (9/10 wins). It worsens lookup by 0.037468 despite 7/10 wins. Pair 3 (6106, 6107) moves from 0.358824 to 1.211009. The mean is sensitive to individual seeds.
* The clean gain is smaller than the large PDO2 gain. This stress test measures robustness to chosen gauge corruption and cannot establish the prevalence of such corruption in other models.

### Which block contributed

These additional clean midpoint comparisons hold the trained endpoints fixed. After Path, **Reassign** uses the head permutation selected by Joint with no basis rotations applied. **QK only** and **VO only** then apply just the named rotations, both keeping that same permutation and Path MLP. Joint applies both. The interventions isolate changes in the alignment rule. Their effects need not add through the nonlinear network.

| Task | Perm | Path | Reassign | QK only | VO only | Joint |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Geometry | 0.475980 | 0.476776 | 0.454948 | 0.454229 | 0.075068 | 0.074652 |
| Lookup | 0.866154 | 0.956563 | 1.052411 | 0.892372 | 0.637592 | 0.338517 |

* Path alone worsens clean mean CE by 0.000796 on geometry and 0.090408 on lookup. It beats Perm on 4/10 and 2/10 pairs, respectively. On lookup, changing just the head permutation after Path helps two, ties three and hurts five.
* On geometry, adding V/O after Q/K cuts 0.379577 nats and helps all ten. Adding Q/K after V/O cuts only 0.000416 on average and hurts three. A context mean requires little score selectivity.
* On lookup, Q/K after V/O helps all ten by a mean 0.299075. V/O after Q/K helps nine by a mean 0.553855. For pair 4, Q/K alone reaches 0.481150. Applying V/O too raises this to 0.559109, above Perm. Orthogonal weight fit does not minimize test loss.

## Alignment time

A single thread ran the C11 batch kernel on an Intel Core i9-11900H, GCC 16.2.1 with `-std=c11 -O3 -march=native`. All 11 rounds include wall and process CPU measurements. Each batch covers all 100 partner settings across tasks and families. Times are medians of round averages after one warm-up, in ms per pair. Calls include output writes and an amortized Python-to-C call. They exclude training, gauge generation and scoring. Act is shown with and without freshly computing both endpoints’ activation features.

| Method | Median wall ms/pair | Median CPU ms/pair |
| --- | ---: | ---: |
| Raw | 0.000267085 | 0.000263685 |
| Perm | 0.135131639 | 0.125869248 |
| Path | 0.077642004 | 0.075355154 |
| Joint | 0.076951654 | 0.071192558 |
| Act | 0.429886865 | 0.342633545 |
| Act with NumPy probes | 1.330051590 | 1.312200660 |

Raw measures copying. C matching uses dense squared distances and exact Hungarian assignment for each cost matrix. Its execution time depends on the instance. Here Joint had a lower median than Perm. The ordering may differ on other workloads. System load varies across trials.

## Verification and reproducibility

The final three-way scientific replay ran in one Linux cgroup with a 1,300 MiB hard limit and zero swap. **Peak process RSS was 72,128 KiB** (Linux maximum of self and waited children). The cgroup peak across workers including charged cache was **173,694,976 bytes**. CPU only, `CUDA_VISIBLE_DEVICES=""`, one BLAS thread per process. Three isolated runs retrained all 40 models from scratch per run. The comparisons include the **5,500** test-grid rows, weights, training log, summaries, plot and stdout. The replay record gives all three hashes and memory values. Timing and resource telemetry are collected separately from deterministic stdout.

* [Rational checks](exact.py) passed 2,012 equalities with `fractions.Fraction`. The universal claims come from [the algebraic proofs](THEORY.md). General exponential softmax values need not be rational. The rational forward example uses equal context tokens. Nonuniform rational probabilities separately check the output identity.
* The maximum analytic versus finite-difference directional gradient error across both tasks and seven parameter blocks was $7.787\times10^{-11}$. The numerical oracle evaluated 332 outputs per C build, including SVD and exhaustive assignments on small cases, rank-deficient heads and one-sided zero units. The checkpoint audit checked every actual match including a no-negative-cycle optimality check for neuron assignments, head enumeration and SVD. The UBSan build used `-fsanitize=undefined -fno-sanitize-recover=all` and returned identical weights on all 500 actual alignments. Binary64 guarantees are limited to the tested ranges. The divergence examples use exact mathematics.
* Source mutation tests rejected **19/19** live source mutations, 11 C and 8 Python. These include nonorthogonal and transposed maps, omitting reflections, incorrect weight pairing, reversed lift ratio, scaling both sides the same way, calibration with test labels, seed reuse, and barrier sign, midpoint and integration mistakes. Original controls passed. An AST check rejects bare Python assertions. The deterministic transcript lists each outcome.
* All work is local. No Lean tooling, build pool, remote repository or upstream source changes were needed. This is a study of small supervised attention classifiers on two synthetic distributions. It provides no guarantee for larger models, SwiGLU, unseen task families, or different optimizers.

### Replay

From this repository on Linux with a user systemd manager, cgroup v2, GCC, GNU Make, uv and Python 3.14.8, check the snapshot first. The local virtual environment is already set up. Run `make setup` once only on a fresh checkout to install NumPy 2.5.5.

```sh
make check
make verify
```

The driver uses `-I -B`, `-I -O -B` and `-I -B -W error` for the scientific programs. It compares bytes directly, with explicit exceptions active under optimization. Regeneration replaces output files. Latency, memory and therefore the snapshot hashes of telemetry files can change on rerun. Cross-platform binary64 identity is not assumed.

### SHA-256

The source manifest includes this report. The following digests identify the recorded run.

| File | SHA-256 |
| --- | --- |
| `THEORY.md` | `13ef38d2e79a68a4608ace4926a10d0d188a448c7c907b88c9d06e1a28c14139` |
| `exact.py` | `4fa82c111a2102a0f870f3674be0b7797c0a038b0d41dc6629e99b3bc8a67a53` |
| `align.c` | `a3348298f21ad9ef3dc1742440e7d23946f55966f4927a75644975262bb8066a` |
| `results/checkpoints.npy` | `66516ce59172fa38b994a24dbd136f33840f534c65f39c2f6c3ce9e8653abeeb` |
| `results/curves.csv` | `85135b0ec71769784b552f6e45b0836c10d50ac24c3ccde1e89ac835393c2d4c` |
| `results/means.csv` | `0224a453fe72c496a6ceac3b83ab9f13e0a37c69e8f939799e41249673446615` |
| `results/stdout.txt` | `24a4c5ca6ad7b00c7cedec6e49a72bd95dd6b2e77400485c82cc5b0340fb95fc` |
| `results/latency.txt` | `68be70fc371389b7debb5ce3e5908837a920758bc773718bb9b0a3f7780cf2b0` |
| `results/replay.txt` | `4e3d466538a8c149dffa57324a986a31f2ceb2246a9ae7ecf2099acf894b0036` |
