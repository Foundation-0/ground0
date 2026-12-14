/-
  VerifyAxioms.lean
  Exact 1-to-1 ordered `#print axioms` audit for `hist0ria-dead-branch-certs-lean`.
  Origin: Foundation-0/hist0ria#9 @ 37747ea9d650a84ba57fd8d7e629b81937f09c53
-/

import IntPolyNorm
import TusiCubic
import HaythamMirror
import KashiContraction
import BiruniNonagon

-- IntPolyNorm.lean (1 public theorems)
#print axioms DeadBranchCerts.IntPolyNorm.poly_eq_of_norm_eq

-- TusiCubic.lean (7 public theorems)
#print axioms DeadBranchCerts.TusiCubic.tusi_discriminant_identity
#print axioms DeadBranchCerts.TusiCubic.tusi_scaled_discriminant_identity
#print axioms DeadBranchCerts.TusiCubic.tusi_no_positive_rational_root_below_fold
#print axioms DeadBranchCerts.TusiCubic.tusi_fold_uniqueness_rational
#print axioms DeadBranchCerts.TusiCubic.tusi_critical_surplus_factorization
#print axioms DeadBranchCerts.TusiCubic.tusi_critical_maximum_bound
#print axioms DeadBranchCerts.TusiCubic.tusi_maximum_strict_away_from_critical

-- HaythamMirror.lean (7 public theorems)
#print axioms DeadBranchCerts.HaythamMirror.haytham_hyperbola_from_reflection_law
#print axioms DeadBranchCerts.HaythamMirror.haytham_reciprocity_hyperbola
#print axioms DeadBranchCerts.HaythamMirror.haytham_weierstrass_circle_identity
#print axioms DeadBranchCerts.HaythamMirror.haytham_weierstrass_pullback
#print axioms DeadBranchCerts.HaythamMirror.haytham_reciprocity_quartic
#print axioms DeadBranchCerts.HaythamMirror.haytham_double_root_factorization
#print axioms DeadBranchCerts.HaythamMirror.haytham_caustic_witness_exact

-- KashiContraction.lean (7 public theorems)
#print axioms DeadBranchCerts.KashiContraction.kashi_unit_diff_identity
#print axioms DeadBranchCerts.KashiContraction.kashi_radius60_diff_identity
#print axioms DeadBranchCerts.KashiContraction.kashi_unit_radius60_conjugacy
#print axioms DeadBranchCerts.KashiContraction.kashi_strict_contraction_one_sixteenth
#print axioms DeadBranchCerts.KashiContraction.kashi_strict_contraction_base60_step
#print axioms DeadBranchCerts.KashiContraction.kashi_strict_contraction_one_fiftieth
#print axioms DeadBranchCerts.KashiContraction.kashi_monotone_trapping_one_sixteenth

-- BiruniNonagon.lean (7 public theorems)
#print axioms DeadBranchCerts.BiruniNonagon.biruni_tusi_specialization_discriminant
#print axioms DeadBranchCerts.BiruniNonagon.biruni_nonagon_no_rational_root
#print axioms DeadBranchCerts.BiruniNonagon.biruni_nonagon_three_brackets
#print axioms DeadBranchCerts.BiruniNonagon.biruni_nonagon_sharp_bracket_x1
#print axioms DeadBranchCerts.BiruniNonagon.biruni_chord_bisection_rationalization
#print axioms DeadBranchCerts.BiruniNonagon.biruni_pythagorean_half_angle_identities
#print axioms DeadBranchCerts.BiruniNonagon.biruni_rationalized_half_sine_exact
