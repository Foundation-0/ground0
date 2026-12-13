# Depth stress test

**The benefit of exact bilinear chords grew with depth on lookup only.** Balanced-Product won 38 of the 40 clean deep comparisons against Joint Linear in midpoint CE. Paired Cayley won 16. At depth four on geometry, Cayley reduced logit drift slightly but increased both CE and accuracy loss. The two Balanced midpoint losses were lookup 6104/6105 at depth three (0.740527 to 0.768201) and 6116/6117 at depth four (0.375033 to 0.406051). At depths three and four on lookup, Raw beat even Joint Linear on mean CE while losing over 40 points of accuracy.

## Do the gaps grow?

Each entry below is the mean of ten within-pair differences in midpoint CE barrier, Joint Linear minus the named method. Positive values favor the new method. The last column compares gains at depths four and two using the same seed pairs. SE is the sample SD of those ten changes divided by $\sqrt{10}$.

| Task | Method | L=2 | L=3 | L=4 | Change from L=2 to L=4 ± SE |
|---|---|---:|---:|---:|---:|
| Geometry | Paired Cayley | 0.001388 | 0.002080 | −0.008859 | −0.010247 ± 0.010087 |
| Geometry | Balanced-Product | 0.048383 | 0.072104 | 0.054770 | 0.006386 ± 0.017862 |
| Lookup | Paired Cayley | 0.001582 | −0.046035 | 0.026594 | 0.025012 ± 0.032990 |
| Lookup | Balanced-Product | 0.139715 | 0.273211 | 0.325636 | 0.185921 ± 0.055448 |

For the same depths the Balanced-Product reduction in midpoint logit RMSE was 0.406, 0.539, 0.362 on geometry and 0.535, 0.712, 1.010 on lookup. These are descriptive comparisons. Changing depth changes the trained weights, alignment problem, gate patterns and logit magnitudes. A second-order word count for linear maps does not predict a universal quadratic CE trend. The [nilpotence result](THEORY.md) requires a constant matrix product with square invertible bases. These trained networks contain rectangular layers, changing ReLU masks and softmax.

## Independent pairs

The table shows the clean results. Linear, Cayley and Balanced use the same Joint alignment. Mid is signed CE excess over the endpoint loss chord in nats. Drop uses percentage points. Area integrates the positive part on the grid by trapezoids. Peak averages the individual grid maxima. RMSE compares the midpoint logits with the average original endpoint logits over both logits and all 1,024 test examples before averaging over pairs.

| Task | L | Method | Mid | Drop | Area | Peak | RMSE |
|---|---:|---|---:|---:|---:|---:|---:|
| Geometry | 2 | Raw | 0.573839 | 24.213867 | 0.304522 | 0.573839 | 3.494143 |
| Geometry | 2 | Perm | 0.475980 | 15.571289 | 0.250495 | 0.475980 | 2.494807 |
| Geometry | 2 | Linear | 0.074652 | 4.223633 | 0.039083 | 0.074652 | 1.098601 |
| Geometry | 2 | Cayley | 0.073264 | 4.204102 | 0.038256 | 0.073264 | 1.074628 |
| Geometry | 2 | Balanced | 0.026269 | 1.635742 | 0.013534 | 0.027058 | 0.692413 |
| Geometry | 3 | Raw | 0.587324 | 23.710938 | 0.356458 | 0.606429 | 6.704745 |
| Geometry | 3 | Perm | 0.798218 | 15.722656 | 0.435305 | 0.798218 | 4.216550 |
| Geometry | 3 | Linear | 0.112011 | 4.160156 | 0.060188 | 0.112091 | 1.796301 |
| Geometry | 3 | Cayley | 0.109931 | 4.033203 | 0.059260 | 0.110623 | 1.779622 |
| Geometry | 3 | Balanced | 0.039908 | 2.050781 | 0.020540 | 0.040757 | 1.257157 |
| Geometry | 4 | Raw | 1.020669 | 38.300781 | 0.636324 | 1.049622 | 7.010808 |
| Geometry | 4 | Perm | 0.755573 | 16.376953 | 0.428671 | 0.755573 | 4.326042 |
| Geometry | 4 | Linear | 0.168278 | 5.546875 | 0.090281 | 0.169182 | 2.418733 |
| Geometry | 4 | Cayley | 0.177137 | 5.683594 | 0.094960 | 0.178386 | 2.392129 |
| Geometry | 4 | Balanced | 0.113508 | 4.091797 | 0.057980 | 0.114463 | 2.056280 |
| Lookup | 2 | Raw | 0.698188 | 35.517578 | 0.294195 | 0.703867 | 6.936611 |
| Lookup | 2 | Perm | 0.866154 | 31.279297 | 0.364156 | 0.913821 | 6.650585 |
| Lookup | 2 | Linear | 0.338517 | 11.123047 | 0.128296 | 0.345213 | 4.933060 |
| Lookup | 2 | Cayley | 0.336934 | 11.230469 | 0.126057 | 0.344019 | 4.908324 |
| Lookup | 2 | Balanced | 0.198802 | 7.265625 | 0.068838 | 0.201733 | 4.398137 |
| Lookup | 3 | Raw | 0.858002 | 41.855469 | 0.457468 | 0.973137 | 8.480804 |
| Lookup | 3 | Perm | 1.459649 | 36.552734 | 0.719824 | 1.552102 | 8.184879 |
| Lookup | 3 | Linear | 0.886989 | 20.703125 | 0.394495 | 0.893191 | 6.318363 |
| Lookup | 3 | Cayley | 0.933023 | 20.644531 | 0.416993 | 0.943412 | 6.307305 |
| Lookup | 3 | Balanced | 0.613778 | 14.589844 | 0.253523 | 0.620104 | 5.606319 |
| Lookup | 4 | Raw | 0.784473 | 41.611328 | 0.454748 | 0.901079 | 11.155512 |
| Lookup | 4 | Perm | 1.620989 | 38.134766 | 0.834761 | 1.737553 | 10.751127 |
| Lookup | 4 | Linear | 0.897293 | 20.634766 | 0.421092 | 1.035636 | 8.253074 |
| Lookup | 4 | Cayley | 0.870699 | 19.248047 | 0.409549 | 1.021110 | 8.113506 |
| Lookup | 4 | Balanced | 0.571657 | 13.164062 | 0.223689 | 0.617796 | 7.243044 |

## PDO2

For Joint Linear, Cayley and Balanced on same-orbit copies, **Mid / Drop / Area / Peak = 0 / 0 / 0 / 0** in exact arithmetic for a recovered match. We measured all 1,980 grid points in these 180 paths without replacing the transformed endpoint by A or rounding the scores. No label changed. The largest absolute grid CE deviation was $6.94\times10^{-17}$ nats, the largest absolute logit error was $7.11\times10^{-14}$ and roundoff in the accuracy chord reached $1.12\times10^{-14}$ pp. Midpoint accuracy drop was exactly zero. On independent regauged B the largest change in any Joint per-pair midpoint barrier relative to clean was below $1.6\times10^{-15}$ nats.

| Same orbit, PDO2 | Raw mid L=2 / 3 / 4 | Perm mid L=2 / 3 / 4 |
|---|---:|---:|
| Geometry | 25.061 / 79.348 / 190.452 | 7.689 / 40.130 / 226.992 |
| Lookup | 5.476 / 19.732 / 43.952 | 8.217 / 34.504 / 160.297 |

## Experiment and controls

* **Depth** counts the affine layers following one trainable depth-2 attention block, including the final classifier. The first $L-1$ affine maps have 32 outputs with ReLU. We reuse all 40 original depth-two checkpoints and train 80 more models, extending the depth-2 readout to depths three and four. Within each depth there are ten disjoint pairs per task. Across depths we reuse seeds 6000–6019 and 6100–6119, initialization of shared blocks, minibatches, task splits and Adam schedule (500 steps, batch 96, rate 0.01 with 100-step decay). Each extra hidden matrix has independent Gaussian entries of variance $2/32$, biases of SD 0.05, drawn from a separate stream keyed by seed and 1927. All parameters train jointly. Geometry endpoint accuracy averaged 98.0225%, 98.4570%, 98.4668% at successive depths. Lookup endpoints all reached 100% on this small table task.
* **Deep PDO2** applies the depth-2 head permutation and orthogonal changes to the trained attention weights. At every hidden layer derange the rows and apply positive scales with centered log SD 2, updating the following columns by the same permutation and inverse scales. Biases scale with the incoming row. Matching receives only weights.
* **Perm** starts with identity hidden ordering and performs Git Re-Basin-style coordinate descent. Each layer solves a Hungarian assignment using its incoming rows including bias and outgoing columns, accepting strict improvements. Sweeps run input to output until unchanged. The independent head assignment uses the depth-2 Perm head matcher.
* **Joint** removes scales by normalizing incoming rows from input to output, transferring their lengths to the next columns. Then one reverse sweep balances incident norms, scaling each row by the square root of outgoing over incoming norm and its outgoing column inversely. The forward pass removes positive gauges, and the reverse pass preserves permutation equivariance. Match first by incoming rows from input to output, then refine by the same incident updates as Perm. Invert A's recorded scales on the matched B. On the tested copies, after each previous permutation is recovered, the distinct canonical incoming rows admit a unique zero-cost match. The resulting full zero-residual fit cannot improve further. This argument requires nondegenerate rows and does not guarantee unique recovery with arbitrary ties. Heads use depth-2 Joint alignment. At depth two use the single incident assignment and balancing directly.
* **Paths** use the common [head routines](paths.py). Balanced-Product realizes both attention product chords with up to four latent rows and the trained score divisor $\sqrt{2}$. For both nonlinear methods, normalize hidden rows forward again, compensating the next columns, and interpolate the normalized weights. Restore each hidden scale by the geometric mean of the two removed lengths with exponents $1-t,t$ and the inverse on the next columns. These lifts cancel through ReLU. Bending the weight path in this way changes the choice of chord in normalized coordinates. It does not force the whole network to follow an output chord. Linear interpolates directly in the matched gauge.
* **Checks** compare central differences for each parameter block at every depth and task, check the depth-two derivative against the depth-2 implementation and verify every transformed endpoint against the original logits and labels. Maximum absolute directional derivative discrepancy was $1.25\times10^{-10}$. All 1,980 overlapping depth-two Raw, Perm and Joint Linear grid points matched the depth-2 baseline exactly on CE, accuracy, barrier and drop. Each full replay retrains the deep models.

[Implementation](depth.py) · [Test accuracies and model hashes](results/depth_training.csv) · [9,900 grid scores](results/depth_curves.csv) · [900 paths](results/depth_pairs.csv) · [All means](results/depth_means.csv) · [Paired effects](results/depth_effects.csv) · [Verification maxima](results/depth_checks.json)
