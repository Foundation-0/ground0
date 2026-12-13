# BedrockTheorems Lean 4.36.0 Verification Scope

- **Verified source commit:** `57a59055c5102cc2ed1baa1d7f257503cb48f479` (`BedrockTheorems` standalone Pure-`Init` Lean `4.36.0` package).
- **Layout note:** Placed under `theorems/` alongside `barba-completion-dyadic-extremal` and `simplex-completion-dirichlet-elimination` because it uses `set_option genInjectivity false` / `genSizeOf false` and a 21-module hierarchy (`BedrockTheorems/*.lean`) checked by `scripts/Audit.lean` without altering `scripts/verify_lean_packages.py`.
- **Kernel verification record (source commit `57a59055c510`):**
  - `21` Pure-`Init` Lean `4.36.0` modules (`packages = []`, zero Mathlib, `-DwarningAsError=true`).
  - `694/694` compiled `.thmInfo` kernel theorems (`543` public + `64` private explicit source declarations = `607`, plus `87` compiler-generated equation theorems), every single one verified with literal `[]` axioms (`0` `Classical.choice`, `0` `propext`, `0` `Quot.sound`, `0` `sorryAx`), `0/575` unused `Prop` binders via `scripts/Audit.lean`, and `leanchecker --fresh BedrockTheorems` exit code `0`.
  - Pure-stdlib exact-`Fraction` Python oracle (`scripts/verify_all.py`) kills `62/62` single-site mutations across all five families (`frame` `12/12`, `apex` `13/13`, `differences` `14/14`, `modes` `12/12`, `transport` `11/11`); internal `SHA256SUMS` covers all `32` original source files untouched.
