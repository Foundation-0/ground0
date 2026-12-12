/-
  VerifyAxioms.lean
  Exact 1-to-1 ordered `#print axioms` manifest covering all 181 public theorems
  across CausalGram core modules and RelativisticVerge (literal `[]` axioms).
-/

import CausalGramArithmetic
import CausalGramGeometry
import CausalGramCone
import CausalGramMoments
import CausalGramProbe
import CausalGramInversion
import CausalGramObstructions
import CausalGramAmbiguity
import CausalGramFrames
import RelativisticVerge

-- CausalGramArithmetic.lean (70 theorems)
#print axioms CausalGram.Arithmetic.nat_add_mul_af
#print axioms CausalGram.Arithmetic.nat_mul_assoc_af
#print axioms CausalGram.Arithmetic.zdiff_pos
#print axioms CausalGram.Arithmetic.zdiff_succ_succ
#print axioms CausalGram.Arithmetic.zdiff_add_add
#print axioms CausalGram.Arithmetic.zdiff_pos_shift
#print axioms CausalGram.Arithmetic.zdiff_neg_shift
#print axioms CausalGram.Arithmetic.zdiff_self_zero
#print axioms CausalGram.Arithmetic.nat_exists_add_of_le
#print axioms CausalGram.Arithmetic.zdiff_decomp
#print axioms CausalGram.Arithmetic.zdiff_eq_of_cross
#print axioms CausalGram.Arithmetic.int_as_zdiff
#print axioms CausalGram.Arithmetic.nat_four_swap
#print axioms CausalGram.Arithmetic.zdiff_add
#print axioms CausalGram.Arithmetic.zdiff_neg
#print axioms CausalGram.Arithmetic.zdiff_mul
#print axioms CausalGram.Arithmetic.iadd_comm
#print axioms CausalGram.Arithmetic.iadd_assoc
#print axioms CausalGram.Arithmetic.iadd_four_swap
#print axioms CausalGram.Arithmetic.iadd_zero
#print axioms CausalGram.Arithmetic.izero_add
#print axioms CausalGram.Arithmetic.iadd_neg_right
#print axioms CausalGram.Arithmetic.iadd_neg_left
#print axioms CausalGram.Arithmetic.ineg_neg
#print axioms CausalGram.Arithmetic.ineg_add
#print axioms CausalGram.Arithmetic.isub_eq
#print axioms CausalGram.Arithmetic.isub_self
#print axioms CausalGram.Arithmetic.imul_comm
#print axioms CausalGram.Arithmetic.imul_assoc
#print axioms CausalGram.Arithmetic.imul_four_swap
#print axioms CausalGram.Arithmetic.imul_add
#print axioms CausalGram.Arithmetic.iadd_mul
#print axioms CausalGram.Arithmetic.imul_zero
#print axioms CausalGram.Arithmetic.izero_mul
#print axioms CausalGram.Arithmetic.imul_one
#print axioms CausalGram.Arithmetic.ione_mul
#print axioms CausalGram.Arithmetic.ineg_mul
#print axioms CausalGram.Arithmetic.imul_neg
#print axioms CausalGram.Arithmetic.imul_sub
#print axioms CausalGram.Arithmetic.isub_mul
#print axioms CausalGram.Arithmetic.iadd_left_cancel
#print axioms CausalGram.Arithmetic.isub_eq_zero_iff
#print axioms CausalGram.Arithmetic.itwo_mul
#print axioms CausalGram.Arithmetic.izdiff_le_iff_nonneg
#print axioms CausalGram.Arithmetic.ile_refl_af
#print axioms CausalGram.Arithmetic.ile_trans_af
#print axioms CausalGram.Arithmetic.iadd_le_iadd_af
#print axioms CausalGram.Arithmetic.imul_nonneg_af
#print axioms CausalGram.Arithmetic.isq_nonneg_af
#print axioms CausalGram.Arithmetic.finSum_zero
#print axioms CausalGram.Arithmetic.finSum_ext
#print axioms CausalGram.Arithmetic.finSum_add
#print axioms CausalGram.Arithmetic.finSum_scale
#print axioms CausalGram.Arithmetic.finSum_neg
#print axioms CausalGram.Arithmetic.finSum_sub
#print axioms CausalGram.Arithmetic.finSum_nonneg
#print axioms CausalGram.Arithmetic.dot_comm
#print axioms CausalGram.Arithmetic.dot_add_left
#print axioms CausalGram.Arithmetic.dot_sub_left
#print axioms CausalGram.Arithmetic.dot_sub_right
#print axioms CausalGram.Arithmetic.dot_scale_left
#print axioms CausalGram.Arithmetic.dot_scale_right
#print axioms CausalGram.Arithmetic.normSq_nonneg
#print axioms CausalGram.Arithmetic.int_zero_or_pos_of_nonneg
#print axioms CausalGram.Arithmetic.int_mul_pos_of_pos
#print axioms CausalGram.Arithmetic.int_nonneg_of_mul_pos_left
#print axioms CausalGram.Arithmetic.int_eq_zero_of_add_nonneg
#print axioms CausalGram.Arithmetic.int_eq_zero_of_sq_zero
#print axioms CausalGram.Arithmetic.normSq_zero_entry
#print axioms CausalGram.Arithmetic.dot_zero_of_normSq_zero

-- CausalGramGeometry.lean (20 theorems)
#print axioms CausalGram.pos_ne
#print axioms CausalGram.sign_cases
#print axioms CausalGram.nonneg_of_pos
#print axioms CausalGram.pos_add
#print axioms CausalGram.pos_mul
#print axioms CausalGram.pos_cancel
#print axioms CausalGram.pos_sq
#print axioms CausalGram.pos_two
#print axioms CausalGram.opposite
#print axioms CausalGram.sub_swap
#print axioms CausalGram.sub_sub
#print axioms CausalGram.sub_cancel
#print axioms CausalGram.eta_sym
#print axioms CausalGram.eta_origin
#print axioms CausalGram.eta_add
#print axioms CausalGram.eta_diff
#print axioms CausalGram.eta_scale
#print axioms CausalGram.q_diff
#print axioms CausalGram.causal_zero
#print axioms CausalGram.timelike_time

-- CausalGramCone.lean (10 theorems)
#print axioms CausalGram.spatial_square
#print axioms CausalGram.square_balance
#print axioms CausalGram.cone_identity
#print axioms CausalGram.eta_zero_time
#print axioms CausalGram.pair_pos
#print axioms CausalGram.q_reverse
#print axioms CausalGram.neg_unit
#print axioms CausalGram.cone_test
#print axioms CausalGram.orientation_exists
#print axioms CausalGram.oriented_cone

-- CausalGramMoments.lean (13 theorems)
#print axioms CausalGram.integral_congr
#print axioms CausalGram.integral_const
#print axioms CausalGram.integral_add
#print axioms CausalGram.integral_sub
#print axioms CausalGram.integral_scale
#print axioms CausalGram.integrated_pairing
#print axioms CausalGram.intervals_sym
#print axioms CausalGram.interval_diagonal
#print axioms CausalGram.potential_formula
#print axioms CausalGram.centered
#print axioms CausalGram.tau_eq
#print axioms CausalGram.delta_eq
#print axioms CausalGram.recover

-- CausalGramProbe.lean (9 theorems)
#print axioms CausalGram.balanced
#print axioms CausalGram.triangle_pairing
#print axioms CausalGram.triangle_square
#print axioms CausalGram.cancel_base
#print axioms CausalGram.polar
#print axioms CausalGram.synthesis_identity
#print axioms CausalGram.synthetic_square
#print axioms CausalGram.probe_mass
#print axioms CausalGram.probe_timelike

-- CausalGramInversion.lean (10 theorems)
#print axioms CausalGram.integral_gap
#print axioms CausalGram.calibrate
#print axioms CausalGram.visible_iff
#print axioms CausalGram.probe_score
#print axioms CausalGram.delta_congr
#print axioms CausalGram.tau_congr
#print axioms CausalGram.probe_congr
#print axioms CausalGram.reconstruct
#print axioms CausalGram.realization_invariance
#print axioms CausalGram.decode_correct

-- CausalGramObstructions.lean (8 theorems)
#print axioms CausalGram.reflection_gram
#print axioms CausalGram.reflection_table
#print axioms CausalGram.reflection_flips
#print axioms CausalGram.collapse
#print axioms CausalGram.collapsed_arrow
#print axioms CausalGram.null_line
#print axioms CausalGram.anchored_ambiguity
#print axioms CausalGram.visible_null_example

-- CausalGramAmbiguity.lean (8 theorems)
#print axioms CausalGram.future_asymm
#print axioms CausalGram.radical
#print axioms CausalGram.offset_pairing
#print axioms CausalGram.null_shift
#print axioms CausalGram.invisible_rows
#print axioms CausalGram.move_table
#print axioms CausalGram.moved_time
#print axioms CausalGram.reversible_iff

-- CausalGramFrames.lean (9 theorems)
#print axioms CausalGram.frame_interval
#print axioms CausalGram.frame_pairing
#print axioms CausalGram.frame_future
#print axioms CausalGram.translate_pairing
#print axioms CausalGram.translate_interval
#print axioms CausalGram.translate_future
#print axioms CausalGram.boost_product
#print axioms CausalGram.boost_gram
#print axioms CausalGram.boost_future

-- RelativisticVerge.lean (24 theorems)
#print axioms CausalGram.add_sub_add_right
#print axioms CausalGram.add_sub_add
#print axioms CausalGram.mul_zero_cancel
#print axioms CausalGram.sq_diff_int
#print axioms CausalGram.quartic_potential_diff
#print axioms CausalGram.q_sq_diff
#print axioms CausalGram.q_add
#print axioms CausalGram.q_scale
#print axioms CausalGram.emField_skew
#print axioms CausalGram.cross3_skew
#print axioms CausalGram.emForce3_skew
#print axioms CausalGram.lorentz_casimir_exact
#print axioms CausalGram.lorentz_worldline_future
#print axioms CausalGram.relativistic_step_decodes_table
#print axioms CausalGram.minkowskiGram_conformal
#print axioms CausalGram.covariantQuarticH_lorentz_invariant
#print axioms CausalGram.minkowski_quartic_hamiltonian_exact
#print axioms CausalGram.bivector_double_diff
#print axioms CausalGram.symplectic_plane_exact
#print axioms CausalGram.minkowski_boost_charge_exact
#print axioms CausalGram.minkowski_angular_charge_exact
#print axioms CausalGram.obstruction_null_stiffness_blind
#print axioms CausalGram.obstruction_gram_det_negative
#print axioms CausalGram.obstruction_noncoercive_zero_shell
