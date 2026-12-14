/-
  VerifyAxioms.lean
  Exact 1-to-1 ordered `#print axioms` audit for `anisotropic-qra-newton-schulz-lean`.
  Origin: Moissanite-Labs/transverse-interp#18 @ 801b34d43464669f2046308f8f6c70c7b5e596fa
-/

import Algebra
import HOrthogonal
import QraNullspace
import NewtonSchulz

-- Algebra.lean (64 public theorems)
#print axioms SleepAblations.OrderedField.add_zero
#print axioms SleepAblations.OrderedField.neg_add
#print axioms SleepAblations.OrderedField.mul_one
#print axioms SleepAblations.OrderedField.right_distrib
#print axioms SleepAblations.OrderedField.add_left_cancel
#print axioms SleepAblations.OrderedField.add_right_cancel
#print axioms SleepAblations.OrderedField.mul_zero
#print axioms SleepAblations.OrderedField.zero_mul
#print axioms SleepAblations.OrderedField.neg_unique
#print axioms SleepAblations.OrderedField.neg_zero
#print axioms SleepAblations.OrderedField.neg_neg
#print axioms SleepAblations.OrderedField.neg_add_distrib
#print axioms SleepAblations.OrderedField.mul_neg
#print axioms SleepAblations.OrderedField.neg_mul
#print axioms SleepAblations.OrderedField.neg_mul_neg
#print axioms SleepAblations.OrderedField.sub_self
#print axioms SleepAblations.OrderedField.sub_zero
#print axioms SleepAblations.OrderedField.zero_sub
#print axioms SleepAblations.OrderedField.add_sub_cancel
#print axioms SleepAblations.OrderedField.sub_add_cancel
#print axioms SleepAblations.OrderedField.mul_sub_left
#print axioms SleepAblations.OrderedField.mul_sub_right
#print axioms SleepAblations.OrderedField.inv_mul_cancel
#print axioms SleepAblations.OrderedField.inv_one
#print axioms SleepAblations.OrderedField.add_pos
#print axioms SleepAblations.OrderedField.lt_add_right
#print axioms SleepAblations.OrderedField.lt_of_sub_pos
#print axioms SleepAblations.OrderedField.sub_pos_of_lt
#print axioms SleepAblations.OrderedField.neg_pos_of_neg
#print axioms SleepAblations.OrderedField.lt_neg_of_pos
#print axioms SleepAblations.OrderedField.ne_zero_of_pos
#print axioms SleepAblations.OrderedField.inv_pos
#print axioms SleepAblations.OrderedField.le_refl
#print axioms SleepAblations.OrderedField.le_trans
#print axioms SleepAblations.OrderedField.add_nonneg
#print axioms SleepAblations.OrderedField.add_pos_of_pos_of_nonneg
#print axioms SleepAblations.OrderedField.mul_nonneg
#print axioms SleepAblations.OrderedField.le_of_sub_nonneg
#print axioms SleepAblations.OrderedField.sub_nonneg_of_le
#print axioms SleepAblations.OrderedField.ofNat_succ
#print axioms SleepAblations.OrderedField.ofNat_one
#print axioms SleepAblations.OrderedField.ofNat_pos
#print axioms SleepAblations.OrderedField.two_pos
#print axioms SleepAblations.OrderedField.two_ne_zero
#print axioms SleepAblations.OrderedField.four_pos
#print axioms SleepAblations.OrderedField.eight_pos
#print axioms SleepAblations.OrderedField.eight_ne_zero
#print axioms SleepAblations.OrderedField.sq_nonneg
#print axioms SleepAblations.OrderedField.add_add_add_comm
#print axioms SleepAblations.OrderedField.mul_mul_mul_comm
#print axioms SleepAblations.OrderedField.add3_add3
#print axioms SleepAblations.OrderedField.sum3x3_transpose
#print axioms SleepAblations.OrderedField.sum2x2_transpose
#print axioms SleepAblations.OrderedField.lagrange_identity_2d
#print axioms SleepAblations.OrderedField.cauchy_schwarz_2d
#print axioms SleepAblations.OrderedField.am_gm_identity_2
#print axioms SleepAblations.OrderedField.am_gm_2
#print axioms SleepAblations.matMul3_vec
#print axioms SleepAblations.matMul3_assoc
#print axioms SleepAblations.matT3_mul
#print axioms SleepAblations.matMul3_one_right
#print axioms SleepAblations.matMul2_assoc
#print axioms SleepAblations.matT2_mul
#print axioms SleepAblations.matMul2_one_right

-- HOrthogonal.lean (12 public theorems)
#print axioms SleepAblations.euc_orth_vanishes
#print axioms SleepAblations.euc_h_orth_leakage
#print axioms SleepAblations.rem_h_orth_vanishes
#print axioms SleepAblations.anisotropic_gain_matched
#print axioms SleepAblations.retLoss_euc_closed
#print axioms SleepAblations.retLoss_rem_closed
#print axioms SleepAblations.isotropic_kappa_one_coincidence
#print axioms SleepAblations.anisotropic_retention_ratio_exact
#print axioms SleepAblations.anisotropic_retention_strict_gap
#print axioms SleepAblations.outer2_idempotent
#print axioms SleepAblations.linear_comb_outer2_mul
#print axioms SleepAblations.woodbury_rank1_2d_exact

-- QraNullspace.lean (15 public theorems)
#print axioms SleepAblations.nullspace_erasure_perturbation_exact
#print axioms SleepAblations.OrderedField.add_le_add
#print axioms SleepAblations.qra_nullspace_norm_bound_2d
#print axioms SleepAblations.orth2_preserves_norm
#print axioms SleepAblations.orth2_preserves_frob
#print axioms SleepAblations.right_orth_gram_isospectral_2d
#print axioms SleepAblations.right_orth_gram_isospectral_3d
#print axioms SleepAblations.pionEntry_symm
#print axioms SleepAblations.pionSwap3_vec
#print axioms SleepAblations.mat3_ext_vec
#print axioms SleepAblations.pion_swap_involution_symmetric_and_orth_3d
#print axioms SleepAblations.pion_swap_action_exact_3d
#print axioms SleepAblations.pion_erasure_preserves_retain_and_gram_3d
#print axioms SleepAblations.parallelogram_sq
#print axioms SleepAblations.fwht4_isometry_and_spike_flattening

-- NewtonSchulz.lean (10 public theorems)
#print axioms SleepAblations.OrderedField.ofNat_add
#print axioms SleepAblations.OrderedField.ofNat_mul
#print axioms SleepAblations.cubic_ns_fixed_point
#print axioms SleepAblations.cubic_ns_deriv_zero
#print axioms SleepAblations.cubic_ns_factorizations
#print axioms SleepAblations.cubic_ns_unit_interval_bound
#print axioms SleepAblations.quintic_ns_fixed_point_and_derivs
#print axioms SleepAblations.quintic_ns_overshoot_at_two
#print axioms SleepAblations.muon_ns5_repelling_fixed_point_bracket
#print axioms SleepAblations.polar_express_step1_cancellation_and_overshoot
