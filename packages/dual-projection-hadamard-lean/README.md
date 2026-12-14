# Zero-Inner-Loop-FWHT Dual-Projection Hadamard Identities

Applying a $16 \times 16$ Walsh–Hadamard rotation inside a decode GEMV inner loop normally forces a butterfly transform on every weight tile. Because $H_{16}$ is symmetric ($H_{16}^\top = H_{16}$) and satisfies $H_{16}^2 = 16 I_{16}$, the transform moves once onto the activation vector $x$:

$$\langle \mu \mathbf{1}_{16} + H_{16} z,\; x \rangle = \mu (\mathbf{1}_{16}^\top x) + \langle z,\; H_{16} x \rangle.$$

That single adjoint identity eliminates the inner-loop Hadamard butterfly across every block of an arbitrary $K = 16m$ row, while keeping gated mixed-precision (`Joint1b x 4/6`) blocks algebraically identical to the uncompressed formulation.

## Pure-`Init` Lean `4.36.0` Verification (`DualProjectionHadamard.lean`)

All `20/20` public theorems (`29` private helpers) compile against Lean `4.36.0`'s core `Init` prelude alone (`packages = []`, zero Mathlib, zero `omega`, zero `sorry`, zero `native_decide`) with axioms strictly inside `{propext}` (`1 []`, `19 [propext]`, `0 [Quot.sound]`) and pass cold kernel replay under `leanchecker --fresh` (`2/2` modules: `DualProjectionHadamard`, `VerifyAxioms`):

- **$H_{16}$ structure and butterfly equivalence:** `h16Entry_symm`, `h16Entry_sq_one`, `h16_gram_eq_16_id`, `fwht16_eq_matVecH16_basis`, `fwht16_eq_matVecH16`, `fwht16_involution`.
- **Stagewise self-adjointness, Parseval, and DC concentration:** `fwhtStage1_adjoint` through `fwhtStage4_adjoint`, `fwht16_adjoint_dot`, `dot16_scale_left`, `fwht16_parseval`, `fwht16_const_one`.
- **Dual-projection block, gated, and arbitrary-length row equivalence:** `dot16_add_left`, `dot16_const_left`, `dual_projection_block_identity`, `gated_block_dual_projection_equiv`, `multi_block_row_dual_projection_equiv`.
- **Exact bitwidth and compression ratios (`[]`):** `joint1b46_bitwidth_and_compression_exact` ($256/89$ vs. BF16 and $89/72$ vs. plain NVFP4).

## Scope and Provenance

- **Upstream provenance:** [`Moissanite-Labs/silikernels#35`](https://github.com/Moissanite-Labs/silikernels/pull/35) at commit [`810f625070369313811ce1f1e1746d721def6280`](https://github.com/Moissanite-Labs/silikernels/commit/810f625070369313811ce1f1e1746d721def6280) (`Apache-2.0` license).
- **Scope boundary:** The Lean package certifies exact integer algebra for the 4-stage `fwht16` butterfly, dual-projection inner-product identity, multi-block gated row equivalence, and exact bit-accounting ratios. CUDA PTX/SASS lowering, floating-point rounding drift, and Blackwell throughput measurements live in the companion pull request and are outside this kernel proof.

## Reproducing Everything

```bash
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env lean VerifyAxioms.lean
LEAN_NUM_THREADS=1 lake env leanchecker --fresh DualProjectionHadamard
LEAN_NUM_THREADS=1 lake env leanchecker --fresh VerifyAxioms
```
