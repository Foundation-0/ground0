# Dyadic Haar energy and sharp spherical designs

Ahraz Arifuddin

The dyadic Haar identity accounts for all centered energy. On the unit 3-sphere the 24-cell matches moments through degree 5 and fails at 6. The 600-cell matches through degree 11 and fails at 12.

The proof checks the algebraic moment formula on explicit vertices. Integration lies outside the formalization. Tier N1 records the formal result without a priority claim.

All 123 public theorems have empty axiom sets (`[]`). Lean 4.36.0 imports only Init. Fresh kernel replay covers the proof module and VerifyAxioms.

The Lean sources, toolchain pin and dependency manifest match [`Foundation-0/math0`](https://github.com/Foundation-0/math0) at [`52b29b822e1686343e7609341caa39dd9e1227ca`](https://github.com/Foundation-0/math0/commit/52b29b822e1686343e7609341caa39dd9e1227ca). The local Lake file adds the `VerifyAxioms` library target for kernel replay. See the [source study](https://github.com/Foundation-0/math0/blob/52b29b822e1686343e7609341caa39dd9e1227ca/studies/haar-spherical-designs/README.md) and [ledger entry](../../01-pi-base-polytopes-and-lattices/README.md#haar-spherical-designs).

```sh
lake build
lake env lean VerifyAxioms.lean | diff - axioms_manifest.txt
lake env leanchecker --fresh HaarSphericalDesigns
lake env leanchecker --fresh VerifyAxioms
```
