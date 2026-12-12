# Balanced-Product Weight-Space Merging & Depth-$L$ Scaling

When two independently trained attention heads have rank-2 query-key or value-output factors whose invariant products have disjoint two-dimensional row and column spaces (for instance, the disjoint orthogonal projectors analyzed in [`THEORY.md`](THEORY.md); merely distinct two-dimensional supports do not force rank four, since the midpoint of $\operatorname{diag}(1,1,0,0)$ and $\operatorname{diag}(1,0,1,0)$ is $\operatorname{diag}(1,1/2,1/2,0)$ of rank three), the midpoint of their product chord has rank four: exact product matching cannot stay within the original two-channel width, and even zero product error does not guarantee lower cross-entropy after softmax and moving ReLU gates. This dossier (source commit `048f39b02695`, `WEIGHTS=0`) summarizes the theoretical bounds, empirical depth-$L$ measurements, and explicit counterexamples, and bundles the depth runner (`depth.py`, `paths.py`, `models.py`, `merge.py`), the recorded CSV/JSON score tables under [`results/`](results/depth_checks.json), and the standalone exact-$\mathbb{Q}$ witness checker [`exact.py`](exact.py).

## Main Results & Honest Negative Boundaries

- **Exact product chords lower both task means at depth 2, at `2×` interior width cost:** Across `10` independent clean pairs per task after data-free Joint alignment, width-4 Balanced-Product reduced mean midpoint CE barrier from `0.074652` to `0.026269` nats (`2.84×`, `9/10` wins) on geometry and `0.338517` to `0.198802` nats (`1.70×`, `9/10` wins) on lookup. Fixed-width Rank-2 SVD still reduced both means (`0.053150` and `0.239679` nats, `7/10` and `9/10` wins), though all `3,240` independent interior products had numerical rank `4` with discarded Frobenius tail up to `3.0833` (all `2,160` same-orbit products had rank `2`). Realizing width `4` cost `3.02×` Joint Linear's C11 midpoint wall time (`0.1390` vs `0.0460` ms/pair) and `15.79×` for an 11-point grid (`0.7795` vs `0.0494` ms/pair), plus doubled attention inference arithmetic.
- **Depth $L \in \{2, 3, 4\}$ (`80` additional checkpoints, `9,900` grid points):** Balanced-Product won `38/40` clean comparisons at $L \in \{3, 4\}$ against Joint Linear (mean gains `0.0484, 0.0721, 0.0548` nats on geometry; `0.1397, 0.2732, 0.3256` nats on lookup), while Paired Cayley won `16/40`. Depth-4 geometry showed `+0.0064 ± 0.0179` nat gain change vs. $L=2$: the depth-$L$ nilpotence law $N_i^L = 0$ assumes constant linear products with invertible square bases rather than forcing a universal quadratic CE trend through rectangular ReLU layers and softmax.
- **Explicit counterexamples and negative controls:** Balanced-Product lost `2/20` clean depth-2 pairs (`6018/6019` geometry `0.033728 -> 0.035076`; `6104/6105` lookup `0.433922 -> 0.529367`) and `2/40` deeper pairs (`6104/6105` at $L=3$, `6116/6117` at $L=4$). [`exact.py`](exact.py) and [`THEORY.md`](THEORY.md) give a rank-free softmax counterexample where exact QK/VO products (`< 1e-14`) raise CE over linear factors. Paired Cayley won `11/20` depth-2 clean pairs (`5/10` geometry, `6/10` lookup) with worse peak barriers (`0.143704` vs `0.130726` and `0.696340` vs `0.667576`); Polar raised both task means (`0.084956` and `0.414899`); and ReLU-only normalization without product correction hurt both means (`3/10` and `4/10` wins).

## Files & Local Exact-$\mathbb{Q}$ Replay

- [`THEORY.md`](THEORY.md) — derivations across scalar margin ordering, paired Cayley lifts, polar Cayley/SPD interpolation, width-$k$ SVD optimality, softmax reversal, and sharp depth-$L$ nilpotence / square-zero commutator bounds.
- [`DEPTH.md`](DEPTH.md) — depth $L \in \{2, 3, 4\}$ protocol, `PDO2` gauge controls (`0/0/0/0` exact-arithmetic orbit invariance; max `6.94e-17` nat drift), and full mean/effect tables.
- [`exact.py`](exact.py) — zero-dependency stdlib `fractions.Fraction` checker verifying Cayley charts, ReLU gate gaps, sharp `L=2,3,4` nilpotence, square-zero commutator drift at `L=4,8,16`, width `2 -> 4` SVD tails, and the softmax CE reversal:

```bash
python3 -I -B exact.py
python3 -I -O -B exact.py
python3 -I -B -W error exact.py
```
