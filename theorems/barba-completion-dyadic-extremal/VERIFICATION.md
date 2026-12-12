# Verification Record — Barba Completion & Dyadic Extremal Theorem

The root import is [`BarbaFrame.lean`](BarbaFrame.lean), whose transitive closure covers every file in `BarbaFrame/` and both vendored arithmetic modules in [`CoreInit/`](CoreInit/). No Python module, external theorem library, or certificate decoder participates in any Lean proof.

## Source Lean Kernel Verification

- **Toolchain & purity:** Lean `4.36.0` (`packages = []`, zero Mathlib, zero `Classical.choice`, zero `Quot.sound`, zero `sorryAx`).
- **Declaration counts:** `246` explicit public theorems (`108` in `BarbaFrame`, `138` in `CoreInit`) and `401` total environment theorems including `private` and generated declarations (`379` propositional binders, `0` unused), all carrying empty `[]` axiom sets.
- **Originating kernel replay:** At originating commit `8781a397dd4a`, isolated `lake build` (`46` jobs) and `lake env leanchecker --fresh` exited `0` (module prefix `BarbaFrame` renamed cleanly here from the source namespace).

## Python Exact Integer & Rigidity Replay

Both [`verify.py`](verify.py) and [`rigidity_tests.py`](rigidity_tests.py) use only the Python standard library (`0` bare `assert` statements) and emit deterministic results under `-I -B`, `-I -O -B`, and `-I -B -W error`:

- [`verify.py`](verify.py): `16` Paley/conference cases up to width `7,920`, exact binary Gram verification across `2,909,868` pairs in the `6` explicit cases (`q <= 31`), and `389/389` certificate and geometry mutation rejections (`148` leaves, `13` encodings, `228` geometry perturbations).
- [`rigidity_tests.py`](rigidity_tests.py): `5,210` exact-rational Krawtchouk LP constraints across `14` widths, exhaustive `n = 4` search (`56` normalized codes, `48` unswitchable), `n = 8` anchored clique census (`444,630` cliques of size `8`, `0` of size `9`), `n = 12` `12,288` mask checks, and `11/11` rigidity step rejections.

## Novelty Status

`N1` candidate pending a full-text, mechanism-first prior-art audit against the coding-theory and sign-matrix literature.
