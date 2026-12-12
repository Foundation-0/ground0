/-
  VerifyAxioms.lean
  Exact 1-to-1 ordered `#print axioms` manifest covering all 55 public theorems
  across GaugeMatrix, GaugeOrbit, GaugeTraces, and GaugeExamples (plus 35 private
  helper theorems verified in the originating library; literal `[]` axioms).
-/

import GaugeMatrix
import GaugeOrbit
import GaugeTraces
import GaugeExamples

-- GaugeMatrix.lean (20 public theorems)
#print axioms Gauge.Matrix.Same.rev
#print axioms Gauge.Matrix.Same.chain
#print axioms Gauge.Matrix.congrSum
#print axioms Gauge.Matrix.post
#print axioms Gauge.Matrix.pre
#print axioms Gauge.Matrix.exchange
#print axioms Gauge.Matrix.assoc
#print axioms Gauge.Matrix.right
#print axioms Gauge.Matrix.left
#print axioms Gauge.Matrix.middle
#print axioms Gauge.Matrix.act_id
#print axioms Gauge.Matrix.act_comp
#print axioms Gauge.Matrix.act_inv
#print axioms Gauge.Matrix.invariant
#print axioms Gauge.Matrix.transpose_mul
#print axioms Gauge.Matrix.attention
#print axioms Gauge.Matrix.rotate
#print axioms Gauge.Matrix.separation
#print axioms Gauge.Matrix.orthogonal_separation
#print axioms Gauge.Matrix.group_laws

-- GaugeOrbit.lean (19 public theorems)
#print axioms Hidden.move_one
#print axioms Hidden.move_mul
#print axioms Hidden.canon_invariant
#print axioms Hidden.geometric_balance
#print axioms Hidden.reindex
#print axioms Hidden.reaches_canon
#print axioms Hidden.orbit_symm
#print axioms Hidden.orbit_iff
#print axioms Hidden.universal
#print axioms Hidden.path_fixed
#print axioms Hidden.pool_fixed
#print axioms Hidden.contraction
#print axioms Hidden.path_energy
#print axioms Hidden.balanced_gram
#print axioms Hidden.sign_obstruction
#print axioms Hidden.moment_obstruction
#print axioms Hidden.Parity.collision
#print axioms Hidden.Sharp.two
#print axioms Hidden.Sharp.three

-- GaugeTraces.lean (13 public theorems)
#print axioms Gauge.Traces.powers_congr
#print axioms Gauge.Traces.cyclic
#print axioms Gauge.Traces.cyclic_powers
#print axioms Gauge.Traces.similarity
#print axioms Gauge.Traces.whitened_powers
#print axioms Gauge.Traces.spectral_congr
#print axioms Gauge.Traces.gl_spectral
#print axioms Gauge.Traces.orthogonal_spectral
#print axioms Gauge.Traces.wishart_invariant
#print axioms Gauge.Traces.gl_wishart
#print axioms Gauge.Traces.flv_newton
#print axioms Gauge.Traces.Example.rational_check
#print axioms Gauge.Traces.Example.raw_flip

-- GaugeExamples.lean (3 public theorems)
#print axioms Gauge.Examples.raw_zero
#print axioms Gauge.Examples.finite_obstructions
#print axioms Gauge.Examples.missing_determinant
