# `RelativisticVerge` & `CausalGram` (Pure-`Init` Lean `4.36.0`)

Standalone Pure-`Init` Lean `4.36.0` theorem library (`packages = []`, zero Mathlib, zero `sorry`, literal `[]` axiom set across all `181` public theorems: `157` core `CausalGram` theorems and `24` new theorems in `RelativisticVerge.lean`).

An indefinite Minkowski metric flips two geometric facts that Euclidean stiffness recovery takes for granted: reflection of time reverses orientation without changing the Gram table, and nonzero null vectors carry zero quadratic form. Denominator-cleared integer equations keep those symmetries and obstructions exact across arbitrary spatial dimension $1 + d$.

## What is proved

1. **Lorentz-Force Casimir & Einstein Future-Cone Preservation (`RelativisticVerge`):**
   - Skew electromagnetic maps (`emField_skew`, `cross3_skew`, `emForce3_skew`) preserve the quadratic form $Q(P)$ along discrete-midpoint momentum steps (`lorentz_casimir_exact`), and small steps remain inside the strict future cone whenever initial momentum is future timelike (`lorentz_worldline_future`).
2. **Covariant Quartic Oscillator & $O^+(1,d)$ Gram Lift (`RelativisticVerge`, `CausalGramFrames`):**
   - Conformal Lorentz transforms rescale the Minkowski interval table uniformly (`minkowskiGram_conformal`), leaving the quartic Hamiltonian $H_\eta$ (`covariantQuarticH_lorentz_invariant`, `minkowski_quartic_hamiltonian_exact`), boost bivectors $K_i$ (`minkowski_boost_charge_exact`), and spatial angular bivectors $L_{ij}$ (`minkowski_angular_charge_exact`) conserved step by step (`relativistic_step_decodes_table`).
3. **Signature-Indefiniteness Obstructions & Causal Inversion (`RelativisticVerge`, `CausalGramInversion`, `CausalGramObstructions`, `CausalGramAmbiguity`):**
   - `obstruction_null_stiffness_blind` exhibits nonzero null rays invisible to $Q$, `obstruction_gram_det_negative` establishes negative Minkowski Gram determinants on timelike-spacelike pairs, and `obstruction_noncoercive_zero_shell` constructs arbitrarily large displacements on the zero shell.
   - Core modules (`CausalGramArithmetic` through `CausalGramAmbiguity`) certify balanced three-event timelike probes and unique time-arrow decoding up to a single calibrated future edge, plus the companion exact-$\mathbb{Q}$ oracle under [`theorems/relativistic-verge-invariants/`](../../theorems/relativistic-verge-invariants/README.md).

## Scope

The Lean proofs work in denominator-cleared integer arithmetic over `Int` and `Nat` (`0` real-analysis imports, `0` floating point, `0` uninterpreted division); physical units, rational Lorentz boosts, and explicit trajectories are checked separately in exact `fractions.Fraction` arithmetic by the companion oracle.

## Replay

```bash
lake build RelativisticVerge VerifyAxioms
lake env lean VerifyAxioms.lean
LEAN_PATH="$(lake env printenv LEAN_PATH)" leanchecker --fresh RelativisticVerge
```
