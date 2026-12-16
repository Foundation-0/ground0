# SmolLM2-135M Shifted-$E_8$ Voronoi & `down_proj` Obstruction (`Moissanite-Labs/siliquant#148`)

- **Verified source:** [Moissanite-Labs/siliquant#148](https://github.com/Moissanite-Labs/siliquant/pull/148) (`studies/smollm2_e8_2bpw/`, source commit `07f8fbd8e45e`).
- **Question:** Within `2.05–2.50` linear bits per weight on a `30`-layer transformer (`210` matrices, `106,168,320` weights, FP32 `37.89682` held-out test / `36.90742` validation PPL), why do shifted-$E_8$ codes + Gram feedback + KL scale calibration improve sharply over H128 E15 and `Q2_K` yet still stall above `55 PPL`?

## Quantitative Obstruction & Mechanism

1. **Positive operating points (`4,064` held-out test tokens, `32` disjoint `128`-token windows):**
   - `p-tuned-64` (`2.25 bpw`, `29,859,840 B` linear / `143,246,592 B` total): **`87.66564 PPL`** (`87.98782` at `A8`), `0.4882×` E15 G (`179.56604 PPL`, paired 95% bootstrap `[0.4454, 0.5349]`, `32/32` wins) and ~`103×` below `Q2_K` (`9,050.77761 PPL`).
   - `p-small-32` (`2.50 bpw`, `33,177,600 B` linear / `146,564,352 B` total): **`82.11654 PPL`** (`83.24885` at `A8`), `0.4573×` E15 G (`[0.4219, 0.4924]`, `32/32` wins vs E15 and `Q2_K`, `22/32` wins over `p-tuned-64`) and ~`110×` below `Q2_K`.
   - Calibration KL tuning on scales improves `26/32` test windows for group-64 (`101.66531 -> 87.66564 PPL`) **while raising teacher-input projection MSE** (`0.130489 -> 0.143932`), showing that local activation MSE alone misses end-to-end logit behavior.
2. **The `down_proj` & single-projection budget wall:**
   - Clearing `55 PPL` from `36.90742` FP32 validation allows only $\log(55 / 36.90742) \approx 0.39892$ extra nats per token.
   - Replacing **`down_proj` alone** across the `30` layers with E15 G adds **`+0.445144` nats** (`57.60194 PPL`), exceeding the entire budget on one projection family. Across all seven families, feedforward layers (`gate`, `up`, `down`) carry `79.83%` of the sum of isolated KL increases (`0.995415 / 1.246922`).
   - Under the exact log-ratio decomposition $\log(P_{\mathrm{all}}/P_{\mathrm{fp}}) = \sum_j \delta_j + I$, partitioning by projection family gives $1.533088 = 1.236493 + 0.296595$ nats (nonadditive amplification **$1.3453\times$**, 95% CI `[0.1992, 0.3927]`), whereas partitioning by depth band (`0–3`, `4–25`, `26–29`) leaves only `0.021644` nats of interaction (`[-0.0511, 0.0857]`).
3. **Unbounded $E_8$ Voronoi error dominates clipping (`geometry.json`):**
   - On `13,271,040` octets at stored E15 steps (`weight_energy = 3,919,525.3821`), nearest-E15 weight SSE (`475,331.2724`) decomposes as **`91.2052%` unbounded lattice Voronoi cell error** (`433,526.8540`), `0.2578%` radius-8 clipping (`1,225.2953`, across `40,159` octets = `0.303%`), and `8.5370%` missing orbits (`40,579.1231`). Simply expanding codebook radius at fixed rates cannot break the wall.
4. **Honest scope:** Even `2.50 bpw` remains `2.17×` FP32 PPL, and `INT2 WS` still leads full `8T` CPU decode (`143.49` vs `123.56 tok/s`) while the tied FP32 vocabulary head consumes `5.52 ms` of `8.09 ms`.

## Verification

```bash
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags theorems/smollm2-e8-voronoi-downproj-obstruction/verify_obstruction.py
done
```
