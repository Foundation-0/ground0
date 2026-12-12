# Exact Gauge-Quotient Invariance & Width-4 PTE Obstruction

Companion derivations and pure-stdlib exact-$\mathbb{Q}$ oracle for [`packages/gauge-quotient-weightspace-lean/`](../../packages/gauge-quotient-weightspace-lean/README.md) (`55` public + `35` `private` = `90/90 []` Pure-`Init` Lean `4.36.0` theorems).

## Contents

- [`orbit.md`](orbit.md): hidden-unit monomial quotient $(\mathbb{R}_{>0}^d \rtimes S_d)$, geometric balancing, width-2/3 moment completeness, the width-4 Prouhet–Tarry–Escott collision `(1, 5, 8, 12)` vs. `(2, 3, 10, 11)` at $(26, 234, 2366)$, and the width-8 all-live sign-parity collision yielding identical balanced Grams with ReLU outputs $4$ and $8$.
- [`factorizations.md`](factorizations.md): finite rectangular matrix algebra, full-rank `GL` and orthogonal separation on $XY$, $Q^\top K$, and $VO$, and rank-deficient kernel/image boundaries.
- [`traces.md`](traces.md): fixed-whitening Wishart spectral invariance $S = H_a^{-1/2} A H_a^{-1/2}$ and exact Faddeev–LeVerrier Newton recurrences.
- [`verify_pte_and_traces.py`](verify_pte_and_traces.py): standalone `fractions.Fraction` checker (`0` floats, `0` bare `assert`s) verifying the width-4 PTE collision, degree-4 separation ($25{,}458 \ne 24{,}738$), width-8 parity collision, GL shear product invariance, and Newton recurrences against exact principal minors.

## Verification

```bash
python3 -I -B verify_pte_and_traces.py
```
