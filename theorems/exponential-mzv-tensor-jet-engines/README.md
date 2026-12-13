<!-- SPDX-License-Identifier: Apache-2.0 -->
# Constructive Operators for Exponential Equations, Hoffman MZVs, Shared-Index Cut Rank, and Bivariate Jets

Constructive arithmetic engines turn existence statements from transcendental number theory, multiple zeta values, tensor cut rank, and multiplicity coding into replayable rational certificates, while exposing exact regime boundaries where naive generalizations stop winning.

**Originating Public Study (merged):** [`Foundation-0/math0#91`](https://github.com/Foundation-0/math0/pull/91) at commit [`306b407ffa05f583bb1910aa9dc69b709109688a`](https://github.com/Foundation-0/math0/commit/306b407ffa05f583bb1910aa9dc69b709109688a) ([`dec12_engines/README.md`](https://github.com/Foundation-0/math0/blob/306b407ffa05f583bb1910aa9dc69b709109688a/dec12_engines/README.md)). Based on the December 11, 2026 editions of four OpenAI preprints (*Schanuel's conjecture*, *Algebraic independence of odd zeta values*, *Arithmetic tensor geometry*, and *The abc conjecture*).

**Verification & Provenance Scope:** `verify_dec12_oracles.py` locally replays the exact-$\mathbb{Q}$ benchmark identities shipped in this dossier (Krawczyk interval isolation, Hoffman MZV Zagier/duality identities through weight `12`, shared-index `r = 32` cut-rank attainment witnesses, and exact confluent Welch–Berlekamp `21/21` two-fault jet recovery). The full C11/GMP (`realbox.c`, `hoffman.c`, `tensor.c`, `abc_scan.c`, `jet_lines.c`) sweeps, 55-digit Borwein checks, and synthetic dense-codec comparisons summarized below are upstream results established in merged `Foundation-0/math0#91`, not re-executed by this dossier's standalone Python script.

## Verified Engines and Exact Invariants

1. **Real exponential systems on closed boxes (`real/`, `realbox.c`):** Extracts homogeneous linear and exponential binomial relations, eliminates redundant coordinates, and applies outward-rounded dyadic Taylor enclosures with Krawczyk interval Newton contraction (`K ⊆ X` and `‖I - C J(X)‖_∞ < 1`), Schanuel-based differential rank, origin-contact certification through order `8`, and an unbounded first-order fallback from Corollary 1.4. All `21/21` benchmark systems close on the fast path (`209` boxes, `21` roots isolated; C11 GMP `realbox` independently certifies `13` unreduced simple-root boxes after `10^-8` expansion; $x e^x = -1/4$ isolates `2` roots on `[-4, 0]` vs. `0` at `-1/2`; coupled heat balances isolate all `4` equilibria on `[0, 4]^2`).
2. **Hoffman MZV coordinates through weight `12` (`mzv/`, `hoffman.c`):** Computes exact rational expansions in the `{2, 3}^*` Hoffman basis (increasing index convention, Zagier recurrence $d_w = d_{w-2} + d_{w-3}$, $d_{12} = 12$, `2,048` admissible words including the empty word) via five-prime modular elimination and CRT reconstruction, independently certified by denominator-cleared integer residuals, full mod-`127` nonbasis column rank, direct `Fraction` elimination through weight `9`, and 55-digit Borwein Hölder convolution (`4,079` relations; max residuals `1.20e-47` and `6.38e-46`). Example:
   $$\zeta(1,2,5) = \frac{361}{55}\zeta(3,3,2) + \frac{314}{55}\zeta(3,2,3) + \frac{246}{55}\zeta(2,3,3) - \frac{21016}{825}\zeta(2,2,2,2).$$
3. **Shared-index cut rank & synthetic modular coding (`tensor/`, `tensor.c`):** Certifies exact integer rank floors for `thm:robust-cut-rank` and constructs matching diagonal-block witnesses $A_{ij} = 2^{q(i-j)}$. At $r=32$, $q=4$, $\epsilon=1/16$, the certified lower bound and achieved witness rank coincide at $b \in \{0, 4, 8, 12, 16\}$ (`ranks 32, 16, 11, 8, 7`; exact squared errors `0`, `1/512`, `2693/1048576`, `197121/67108864`, `210306563/68719476736`), leaving an open gap (`13` vs. `16`) at $b=6$.
4. **Effective `abc` sweep & bivariate order-two jet packets (`abc/`, `abc_scan.c`, `jet_lines.c`):** Keeps tower bounds symbolic ($K = \operatorname{tow}_6(3\cdot 10^{15})$ at $\epsilon=1/2$) while sieving all `60,795,198` primitive sums through $c = 20{,}000$ (`204` hits; top `(1, 4374, 4375)`, $R=210$, exact squared $\epsilon=1/2$ multiplier `3125/1512`; Reyssat `(2, 6436341, 6436343)`, $R=15042$). On `5` lines × `7` nodes, exact confluent Welch–Berlekamp decoding on order-two jets recovers `21/21` two-fault patterns per line versus `0/21` for Reed–Solomon and `1/21` for plain Lagrange (`0/35` for all three at `3` faults); the dual-packet Hermite selector $h(t) = 1 - 3t^2 + 2t^3$ verifies all `120` basis products.

## Honest Scope Boundaries and Obstructions

- **Unbounded first-order fallback:** The optional Corollary 1.4 tableau search has no practical time or memory bound; practical closure rests on the interval Krawczyk path.
- **MZV weight ceiling:** Sufficiency of the finite relation set above weight `12` is untested and rejected by input validation.
- **Dense synthetic codec crossovers:** On synthetic `32 × 32` heavy-tail matrices, modular wraps strongly beat uniform quantization at `2` bits/scalar (`0.002566` vs. `0.631011`), whereas uniform quantization overtakes the rank-limited wrap search at `7` bits (`0.087502` vs. `0.095183`), and rank-two SVD wins when spikes are absent (`0.004817`); no shared-index bound applies to dense weights.
- **Jet bandwidth & floating-point scale loss:** Order-two jets transmit `3` scalars per node versus `1` for Reed–Solomon and Lagrange, and binary64 decoding loses precision when the constant term is $2^{60}+1$ where exact `Fraction` decoding succeeds.

## Verification

Standard-library Python only, zero floating-point arithmetic:

```bash
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  PYTHONDONTWRITEBYTECODE=1 python3 $flags theorems/exponential-mzv-tensor-jet-engines/verify_dec12_oracles.py
done
```
