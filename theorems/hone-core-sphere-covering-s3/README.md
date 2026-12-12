# HoneCore & Exact $S^3$ Minimax Covering (`Moissanite-Labs/hone#7`)

- **Verified source:** `Moissanite-Labs/hone#7` at commit `4f0c49a068d000a8bd9ff3e726b901b6a1993540`.
- **Layout note:** Placed under `theorems/` because `lean/` uses an `8`-submodule hierarchy under `HoneCore/` (`Arith`, `GaugeInvariance`, `ContractiveRefinement`, `WishartPullback`, `SphericalQuantization`, `SphereCoveringS3`, `Layer2Operators`, `BedrockHorizon`) without altering `scripts/verify_lean_packages.py`.

## Lean 4.36.0 Kernel Scope (`116/116 []` Verified + `98` Constructive Arithmetic Lemmas)

At source commit `4f0c49a068d0`, `lean/` builds cleanly from core `Init` (`packages = []`, `-DwarningAsError=true`) and passes `leanchecker --fresh HoneCore` (`rc = 0`). `lean/VerifyAxioms.lean` certifies **`116/116` exported theorems with literally `[]` axioms** (`0` `propext`, `0` `Quot.sound`, `0` `Classical.choice`, `0` `sorryAx`):

- `GaugeInvariance` (`14`), `ContractiveRefinement` (`11`), `WishartPullback` (`9`), `SphericalQuantization` (`9`), `Layer2Operators` (`25`), `BedrockHorizon` (`35`), and `SphereCoveringS3` (`13`), built atop `98` constructive `[]`-axiom lemmas in `HoneCore/Arith.lean`.
- `SphereCoveringS3.lean` proves exact Weyl-chamber minimax bounds on $S^3$: the `48`-vector $F_4 = \hat{D}_4 \cup \hat{D}_4^*$ codebook (`1.3962 bpw`) drops globally to $(3 + 2\sqrt{2})/8 \approx 0.728553$ (`288` dual facets; rational witness `(2,1,1,0)` gives `3/4`, Pell `(239,99,99,41)` gives `28561/39202`), whereas the `120`-vertex regular `600`-cell ($2I \subset S^3$, `1.7267 bpw`, `600` facets) reaches $(7 + 3\sqrt{5})/16 \approx 0.856763$, saturating the Coxeter–Few–Rogers tetrahedron bound (`120.00/120`), and exact Scale-2 byte accounting recovers `67,571 B` of `5`-trit row-tail waste.

## Companion Exact-Arithmetic & CPU Diagnostics (`study/`)

- `study/s3_covering_and_e8_oracle.py`: verifies the $S^3$ minimax covering table, Coxeter simplex lower bounds, Gosset $E_8$ shaping ratios (`929/12960` vs `1/12` = `929/1080` equal-rate and `929/1920` at `2.00 bpw`), and exact Scale-2 byte footprints (`119,744` rows, `122,159,104` quantized weights, `478,976 B` FP32 row scales, `21,966,976 B` iso-byte L3 core+memory allocation).
- `study/hone0_v2_cpu_ablation.py`: 3-seed CPU ablation (`seeds = {42, 137, 2026}`, `160` steps, `70,340` train / `12,921` held-out tokens) closing `90.47%` of the Scale-2 PPL gap (`16.8603 -> 13.0862` vs `12.6887` BF16) at `-10.81%` bytes (`33,792 B` vs `37,888 B`).

## Scope Boundary

Both Lean and Python exact checks remain structural/algebraic bounds and small-vocabulary CPU ablations; the preregistered full `1,800`-step Scale-2 WikiText-103 / FineWeb-Edu falsification run (`< 40%` gap closure kill gate) remains downstream.
