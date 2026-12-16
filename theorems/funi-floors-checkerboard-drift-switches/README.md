# Exact-$\mathbb{Q}$ Checkerboard, Anchor & 2% Drift Switches (`aska-physical/funi-floors#11`)

- **Verified source:** `aska-physical/funi-floors` at commit `6e40943913d8cd776099d7597059cf4a96027f68` (companion PR `aska-physical/funi-floors#11`).
- **Scope:** Standalone pure-stdlib exact-$\mathbb{Q}$ Python model/checker (`arch.py`, `connections.py`, `seismic.py`, `tied.py`, `certify.py`, `test_mechanics.py`) plus canonical rational certificates `case-20000.json` and `case-200000.json`.

## Exact Structural Switches Verified

- **Uniform load conceals half-span bending (`arch.md`):** On the `9 m × 3 m` (`f = 0.285 m`) cassette with `g = 2.91 kPa`, equal live load cancels bending identically (`M = 0`), whereas half-span `15/0 kPa` rack loading shifts thrust by `e = ±285/5552 m` (`±51.33 mm`, `M = ±3645/64 kN·m`, `H = 84321/76 kN`). Both the `55 mm` shell (`kern` crossed at `1 kPa`, outer face at `4 kPa`) and the `115 mm` local T-section (`T` bottom at `1 kPa`, `T` top at `2 kPa`, service `0.45 * 50 MPa` compression screen at `6 kPa`) lose uncracked full compression locally; substituting the `380 mm` corner depth here would mask tension. One trial `44 kN` longitudinal shear key per half cannot preserve kern compression past `8 kPa`, and equalizing three adjacent panels still leaves `10/5 kPa` (`|e|max = 11875/694 mm`).
- **Web clearance & discrete Volkersen pocket bounds (`connections.md`):** `45°` web legs (`65 mm²`) pass the quarter-span shear cut (`238.487–238.488 kN` vs `185.571 kN`, threshold `50 mm²/leg`), yet a `200 mm` duct with two `48 mm` ligaments needs `296 mm` against a `60 mm` local web. Graded `(1,4,1)` four-pin spacing lowers peak pin demand to `245 kN` at nominal `700 kN` (`720 kN` proxy) and clears outward-rounded compatible tie thrust (`H/4 in [714.204178268, 714.204178552] kN`), while uniform four-pin, graded four-pin, and six-pin layouts all fail rigid crown-hinge full load (`556713/760 kN`).
- **2% drift detailing & stiffness-dependent collar switch (`seismic.md`):** Under `6g/5 + q + E_v` (`E_v = g/5`), the ACI 318-19 §18.14.5 nonprestressed detailing trigger activates above `0.5%` drift (`r in (0.846084586, 0.846084587)` vs `0.30` threshold at `2%` drift; `q_crit in (2.68915358, 2.68915359) kPa`). Eccentric punching crosses the `0.5%` detailing threshold at `177296.663 < K < 177296.664 kN·m` per unit drift and the `2.5%` collector limit at `35459.3326 < K < 35459.3328`, separating `K = 20000` (`D* in (0.044324165, 0.044324166)`) from `K = 200000` (`D* in (0.004432416, 0.004432417)`).

## Open Physical Gaps

All values are `MODEL / CHECKER` outputs against stated equations and trial properties. End-pocket pull-out behavior (`#3`), prototype panels P1–P4 (`#4`), fire-delay spray furnace testing (`#5`), and column-joint/mould fabrication and cyclic testing (`#6`) remain physically untested.

## Reproduction

```bash
python3 -I -B test_mechanics.py
python3 -I -B certify.py --check < case-20000.json
python3 -I -B certify.py --check < case-200000.json
```
