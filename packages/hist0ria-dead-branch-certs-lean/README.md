# Classical Exact-Operator Cliff Certificates: al-Ṭūsī, Ibn al-Haytham, al-Kāshī, and al-Bīrūnī

Four historical treatises — Sharaf al-Dīn al-Ṭūsī's *al-Muʿādalāt* (c. 1200), Ibn al-Haytham's *Kitāb al-Manāẓir* (c. 1021, Book V), Jamshīd al-Kāshī's *Risālat al-Watar wa'l-Jayb* (1427), and Abū al-Rayḥān al-Bīrūnī's *al-Qānūn al-Masʿūdī* (c. 1030) and *Istikhrāj al-Awtār* — each confront an algebraic boundary where naive floating-point rootfinding or subtractive iteration collapses: cubic fold discriminants, spherical-mirror double-root caustics, sexagesimal contraction conjugacy, and irrational chord bisection.

This package verifies the exact cleared-denominator polynomial, inequality, and contraction identities behind all four operators over $\mathbb{Z}$, built atop a small reflective multivariate integer polynomial normaliser (`IntPolyNorm`).

## Pure-`Init` Lean `4.36.0` Verification (5 Modules)

All `29/29` public theorems (`21` private helpers) across `IntPolyNorm`, `TusiCubic`, `HaythamMirror`, `KashiContraction`, and `BiruniNonagon` compile against Lean `4.36.0`'s core `Init` prelude alone (`packages = []`, zero Mathlib, zero `omega`, zero `sorry`, zero `native_decide`) with axioms strictly inside `{propext}` (`3 []`, `26 [propext]`, `0 [Quot.sound]`) and pass cold kernel replay under `leanchecker --fresh` (`6/6` modules including `VerifyAxioms`):

- **`IntPolyNorm` (`1` theorem):** `poly_eq_of_norm_eq` — soundness of canonical polynomial normalisation over $\mathbb{Z}$.
- **`TusiCubic` (`7` theorems):** `tusi_discriminant_identity` ($4b^3 - 27(bx - x^3)^2 = (b - 3x^2)^2(4b - 3x^2)$), `tusi_scaled_discriminant_identity`, `tusi_no_positive_rational_root_below_fold`, `tusi_fold_uniqueness_rational`, `tusi_critical_surplus_factorization`, `tusi_critical_maximum_bound`, `tusi_maximum_strict_away_from_critical`.
- **`HaythamMirror` (`7` theorems):** `haytham_hyperbola_from_reflection_law`, `haytham_reciprocity_hyperbola`, `haytham_weierstrass_circle_identity`, `haytham_weierstrass_pullback`, `haytham_reciprocity_quartic`, `haytham_double_root_factorization`, `haytham_caustic_witness_exact`.
- **`KashiContraction` (`7` theorems):** `kashi_unit_diff_identity`, `kashi_radius60_diff_identity`, `kashi_unit_radius60_conjugacy`, `kashi_strict_contraction_one_sixteenth`, `kashi_strict_contraction_base60_step`, `kashi_strict_contraction_one_fiftieth`, `kashi_monotone_trapping_one_sixteenth`.
- **`BiruniNonagon` (`7` theorems):** `biruni_tusi_specialization_discriminant` (`[]`), `biruni_nonagon_no_rational_root`, `biruni_nonagon_three_brackets` (`[]`), `biruni_nonagon_sharp_bracket_x1` (`[]`), `biruni_chord_bisection_rationalization`, `biruni_pythagorean_half_angle_identities`, `biruni_rationalized_half_sine_exact`.

## Scope and Provenance

- **Upstream provenance:** [`Foundation-0/hist0ria#9`](https://github.com/Foundation-0/hist0ria/pull/9) at commit [`37747ea9d650a84ba57fd8d7e629b81937f09c53`](https://github.com/Foundation-0/hist0ria/commit/37747ea9d650a84ba57fd8d7e629b81937f09c53) (`Apache-2.0` license). Module paths are flattened to top-level Pure-`Init` libraries (`IntPolyNorm`, `TusiCubic`, `HaythamMirror`, `KashiContraction`, `BiruniNonagon`) with identical mathematical statements and proofs.
- **Scope boundary:** The Lean modules certify the exact algebraic identities, rational root obstructions, sign-change brackets, and integer contraction inequalities over $\mathbb{Z}$ and $\mathbb{Q}$. The companion 1024-bit floating-point cliff benchmarks and historical commentary live in the upstream pull request.

## Reproducing Everything

```bash
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env lean VerifyAxioms.lean
for mod in IntPolyNorm TusiCubic HaythamMirror KashiContraction BiruniNonagon VerifyAxioms; do
  LEAN_NUM_THREADS=1 lake env leanchecker --fresh "$mod"
done
```
