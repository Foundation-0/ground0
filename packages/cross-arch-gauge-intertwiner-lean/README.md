# Exact gauge and rotary intertwiners

Ahraz Arifuddin

Positive diagonal rescaling cancels across a ReLU layer when the next matrix applies the inverse scale. Rational planar rotations preserve dot products. The proof also identifies the gain that restores a normalized residual branch.

The identities use exact arithmetic. The soft-cap bounds concern rational functions before rounding. Tier N1 records the formal result without a priority claim.

All 136 public theorems have empty axiom sets (`[]`). Lean 4.36.0 imports only Init. Fresh kernel replay covers the proof module and VerifyAxioms.

The Lean sources, toolchain pin and dependency manifest match [`Foundation-0/continuum`](https://github.com/Foundation-0/continuum) at [`fc90dfcade494c94a0f0e2301bb11f20d4207d47`](https://github.com/Foundation-0/continuum/commit/fc90dfcade494c94a0f0e2301bb11f20d4207d47). The local Lake file adds the `VerifyAxioms` library target for kernel replay. See the [source study](https://github.com/Foundation-0/continuum/blob/fc90dfcade494c94a0f0e2301bb11f20d4207d47/studies/cross-arch-gauge-intertwiner/README.md) and [ledger entry](../../08-inference-kernels-and-silicon-architectures/README.md#cross-arch-gauge-intertwiner).

```sh
lake build
lake env lean VerifyAxioms.lean | diff - axioms_manifest.txt
lake env leanchecker --fresh CrossArchGaugeIntertwiner
lake env leanchecker --fresh VerifyAxioms
```
