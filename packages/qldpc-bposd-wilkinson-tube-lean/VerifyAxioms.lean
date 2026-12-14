/-
  VerifyAxioms.lean
  Exact 1-to-1 ordered `#print axioms` audit for `qldpc-bposd-wilkinson-tube-lean`.
  Origin: Foundation-0/math0#111 @ 5da03f8e9f38206c8721d7958ab84c78f2eef208
-/

import CssSyndromeSoundness
import MinSumAlgebra
import OsdWilkinsonTube

-- CssSyndromeSoundness.lean (21 public theorems)
#print axioms QldpcBposdCert.CssSyndromeSoundness.bxor_self
#print axioms QldpcBposdCert.CssSyndromeSoundness.bxor_false_right
#print axioms QldpcBposdCert.CssSyndromeSoundness.bxor_false_left
#print axioms QldpcBposdCert.CssSyndromeSoundness.bxor_comm
#print axioms QldpcBposdCert.CssSyndromeSoundness.bxor_assoc
#print axioms QldpcBposdCert.CssSyndromeSoundness.band_bxor_right
#print axioms QldpcBposdCert.CssSyndromeSoundness.dotBool_zeroVec_right
#print axioms QldpcBposdCert.CssSyndromeSoundness.dotBool_xor_right
#print axioms QldpcBposdCert.CssSyndromeSoundness.syndrome_xor_linear
#print axioms QldpcBposdCert.CssSyndromeSoundness.xorVec_self_zero
#print axioms QldpcBposdCert.CssSyndromeSoundness.xorVec_false_right
#print axioms QldpcBposdCert.CssSyndromeSoundness.syndrome_length
#print axioms QldpcBposdCert.CssSyndromeSoundness.xorVec_length
#print axioms QldpcBposdCert.CssSyndromeSoundness.zeroVec_length
#print axioms QldpcBposdCert.CssSyndromeSoundness.inRowSpace_length
#print axioms QldpcBposdCert.CssSyndromeSoundness.dotBool_inRowSpace_zero
#print axioms QldpcBposdCert.CssSyndromeSoundness.syndrome_inRowSpace_zero
#print axioms QldpcBposdCert.CssSyndromeSoundness.css_syndrome_invariance
#print axioms QldpcBposdCert.CssSyndromeSoundness.residual_in_kernel_of_valid_decode
#print axioms QldpcBposdCert.CssSyndromeSoundness.logical_parity_stabilizer_invariant
#print axioms QldpcBposdCert.CssSyndromeSoundness.fom_champions_and_null_exact

-- MinSumAlgebra.lean (12 public theorems)
#print axioms QldpcBposdCert.MinSumAlgebra.smul_assoc
#print axioms QldpcBposdCert.MinSumAlgebra.smul_comm
#print axioms QldpcBposdCert.MinSumAlgebra.smul_involution
#print axioms QldpcBposdCert.MinSumAlgebra.signProd_append
#print axioms QldpcBposdCert.MinSumAlgebra.signProd_extrinsic_cancel
#print axioms QldpcBposdCert.MinSumAlgebra.signedMsg_natAbs
#print axioms QldpcBposdCert.MinSumAlgebra.signedMsg_roundtrip
#print axioms QldpcBposdCert.MinSumAlgebra.listMinMag_le_mem
#print axioms QldpcBposdCert.MinSumAlgebra.listMinMag_nonneg_int
#print axioms QldpcBposdCert.MinSumAlgebra.scale58Rne_zero
#print axioms QldpcBposdCert.MinSumAlgebra.scale58Rne_contractive
#print axioms QldpcBposdCert.MinSumAlgebra.scale58Rne_monotone

-- OsdWilkinsonTube.lean (7 public theorems)
#print axioms QldpcBposdCert.OsdWilkinsonTube.wilkinson_tube_preserves_lt
#print axioms QldpcBposdCert.OsdWilkinsonTube.wilkinson_tube_no_inversion
#print axioms QldpcBposdCert.OsdWilkinsonTube.wilkinson_observed_gap_certifies_exact
#print axioms QldpcBposdCert.OsdWilkinsonTube.wilkinson_boundary_tie_witness
#print axioms QldpcBposdCert.OsdWilkinsonTube.wilkinson_subboundary_inversion_witness
#print axioms QldpcBposdCert.OsdWilkinsonTube.osd_comparator_invariant_when_tube_separated
#print axioms QldpcBposdCert.OsdWilkinsonTube.wilkinson_guarded_comparator_exact
