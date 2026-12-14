/-
  VerifyAxioms.lean
  Exact 1-to-1 ordered `#print axioms` audit for `fern-cayley-tangent-braid-lean`.
  Origin: Moissanite-Labs/transverse-interp#17 @ 46ddeff5d0a608883f4572749499cda492356387
-/

import FieldQ
import FernCayley
import RidgeWoodbury
import RmsNormTangent
import CayleyMengerGram

-- FieldQ.lean (70 public theorems)
#print axioms PortalBraid.OrderedField.add_zero
#print axioms PortalBraid.OrderedField.neg_add
#print axioms PortalBraid.OrderedField.mul_one
#print axioms PortalBraid.OrderedField.right_distrib
#print axioms PortalBraid.OrderedField.add_right_cancel
#print axioms PortalBraid.OrderedField.add_left_cancel
#print axioms PortalBraid.OrderedField.mul_zero
#print axioms PortalBraid.OrderedField.zero_mul
#print axioms PortalBraid.OrderedField.neg_unique
#print axioms PortalBraid.OrderedField.neg_zero
#print axioms PortalBraid.OrderedField.neg_neg
#print axioms PortalBraid.OrderedField.neg_add_distrib
#print axioms PortalBraid.OrderedField.mul_neg
#print axioms PortalBraid.OrderedField.neg_mul
#print axioms PortalBraid.OrderedField.neg_mul_neg
#print axioms PortalBraid.OrderedField.sub_self
#print axioms PortalBraid.OrderedField.sub_zero
#print axioms PortalBraid.OrderedField.zero_sub
#print axioms PortalBraid.OrderedField.sub_eq_zero_iff
#print axioms PortalBraid.OrderedField.inv_mul_cancel
#print axioms PortalBraid.OrderedField.ne_zero_of_pos
#print axioms PortalBraid.OrderedField.lt_add_right
#print axioms PortalBraid.OrderedField.le_refl
#print axioms PortalBraid.OrderedField.le_trans
#print axioms PortalBraid.OrderedField.le_add_left
#print axioms PortalBraid.OrderedField.le_add_right
#print axioms PortalBraid.OrderedField.add_nonneg
#print axioms PortalBraid.OrderedField.add_pos_nonneg
#print axioms PortalBraid.OrderedField.add_nonneg_pos
#print axioms PortalBraid.OrderedField.neg_pos_of_lt_zero
#print axioms PortalBraid.OrderedField.sq_pos_of_ne_zero
#print axioms PortalBraid.OrderedField.sq_nonneg
#print axioms PortalBraid.OrderedField.sq_eq_zero_imp
#print axioms PortalBraid.OrderedField.add_eq_zero_of_nonneg
#print axioms PortalBraid.OrderedField.lt_of_sub_pos
#print axioms PortalBraid.OrderedField.le_of_sub_nonneg
#print axioms PortalBraid.OrderedField.mul_nonneg
#print axioms PortalBraid.OrderedField.mul_le_mul_pos_right
#print axioms PortalBraid.OrderedField.inv_pos_of_pos
#print axioms PortalBraid.OrderedField.two_pos
#print axioms PortalBraid.OrderedField.four_pos
#print axioms PortalBraid.OrderedField.two_ne_zero
#print axioms PortalBraid.OrderedField.four_ne_zero
#print axioms PortalBraid.OrderedField.mul_two_eq_add
#print axioms PortalBraid.OrderedField.mul_four_eq_two_mul_two
#print axioms PortalBraid.OrderedField.mul_cancel_left
#print axioms PortalBraid.OrderedField.mul_eq_zero_imp
#print axioms PortalBraid.finSum_congr
#print axioms PortalBraid.finSum_zero
#print axioms PortalBraid.finSum_add
#print axioms PortalBraid.finSum_smul_left
#print axioms PortalBraid.finSum_smul_right
#print axioms PortalBraid.finSum_neg
#print axioms PortalBraid.finSum_swap
#print axioms PortalBraid.finSum_nonneg
#print axioms PortalBraid.fin_cases_last
#print axioms PortalBraid.finSum_eq_zero_of_nonneg
#print axioms PortalBraid.dot_comm
#print axioms PortalBraid.dot_add_left
#print axioms PortalBraid.dot_add_right
#print axioms PortalBraid.dot_smul_left
#print axioms PortalBraid.dot_smul_right
#print axioms PortalBraid.dot_neg_left
#print axioms PortalBraid.dot_neg_right
#print axioms PortalBraid.dot_sub_left
#print axioms PortalBraid.dot_sub_right
#print axioms PortalBraid.normSq_nonneg
#print axioms PortalBraid.normSq_eq_zero_imp
#print axioms PortalBraid.normSq_add
#print axioms PortalBraid.normSq_sub

-- FernCayley.lean (12 public theorems)
#print axioms PortalBraid.rmsNormalize_scale_invariant
#print axioms PortalBraid.fern_zero_homogeneous_anchor_invariant
#print axioms PortalBraid.dual_bank_half_measure_conservation
#print axioms PortalBraid.dual_bank_unscaled_strictly_inflates
#print axioms PortalBraid.finSum_kronDelta_right
#print axioms PortalBraid.orth_preserves_dot
#print axioms PortalBraid.orth_preserves_normSq
#print axioms PortalBraid.orth_iterated_normSq
#print axioms PortalBraid.skew_quadratic_form_zero
#print axioms PortalBraid.cayley_normSq_preservation
#print axioms PortalBraid.cayley_dot_preservation
#print axioms PortalBraid.cayley_one_plus_skew_injective

-- RidgeWoodbury.lean (10 public theorems)
#print axioms PortalBraid.rank1_intercept_fold_identity
#print axioms PortalBraid.woodbury_tikhonov_denom_pos
#print axioms PortalBraid.woodbury_tikhonov_eigenvalue_lower_bound
#print axioms PortalBraid.sq_add_sub_four_mul
#print axioms PortalBraid.woodbury_tikhonov_sq_ceiling
#print axioms PortalBraid.woodbury_tikhonov_filter_sq_bound
#print axioms PortalBraid.woodbury_tikhonov_exact_peak
#print axioms PortalBraid.woodbury_tikhonov_strictly_damps_pinv
#print axioms PortalBraid.pinv_unbounded_above_any_bound
#print axioms PortalBraid.woodbury_scalar_resolvent_identity

-- RmsNormTangent.lean (8 public theorems)
#print axioms PortalBraid.rmsnorm_tangent_annihilates_radial
#print axioms PortalBraid.rmsnorm_tangent_annihilates_radial_smul
#print axioms PortalBraid.rmsnorm_tangent_preserves_orthogonal
#print axioms PortalBraid.rmsnorm_tangent_output_orthogonal
#print axioms PortalBraid.rmsnorm_tangent_idempotent
#print axioms PortalBraid.rmsnorm_tangent_symmetric
#print axioms PortalBraid.rmsnorm_tangent_preinversion_exact
#print axioms PortalBraid.rmsnorm_tangent_normSq_eq_gram

-- CayleyMengerGram.lean (7 public theorems)
#print axioms PortalBraid.lagrange_identity
#print axioms PortalBraid.cayley_menger_gram_nonneg
#print axioms PortalBraid.cayley_menger_gram_zero_of_collinear
#print axioms PortalBraid.cayley_menger_gram_zero_imp_collinear
#print axioms PortalBraid.cayley_menger_collinear_iff
#print axioms PortalBraid.cayley_menger_pos_of_noncollinear
#print axioms PortalBraid.heron_algebraic_eq_four_gram
