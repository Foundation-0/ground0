-- SPDX-License-Identifier: Apache-2.0
import MixedPrecisionBitnetQloraCore

/-!
# Orthogonalization, factored curvature and discrete diffusion

All scalar identities use integer coordinates. In the polynomial section the
input is x/d. The denominators of the cubic and quintic outputs are 2d³ and
8d⁵, respectively. Ordered rational interpretations require d positive.
-/

namespace ExactCert9.Updates

open PExpr

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

private theorem weaken {x y : Int} (h : x < y) : x ≤ y :=
  ile_of_sub_nonneg (pos_nonneg (gap_pos h))

private theorem separate {x : Int} (h : 0 ≤ x) : x = 0 ∨ 0 < x := by
  obtain ⟨n, e⟩ := (izdiff_le_iff_nonneg _ _).mp h
  cases n with
  | zero => exact .inl (e.trans (iadd_zero _))
  | succ n => exact .inr ((ilt_iff_exists_succ _ _).mpr ⟨n, e⟩)

private theorem pos_factor {x y : Int} (h : 0 ≤ x) (hp : 0 < x*y) : 0 < x := by
  rcases separate h with e|e
  · rw [e, izero_mul] at hp
    exact False.elim (pos_ne hp rfl)
  · exact e

private theorem pos_cofactor {x y : Int} (h : 0 < x) (hp : 0 < x*y) : 0 < y := by
  apply unscale_lt h
  rw [imul_zero]
  exact hp

private theorem nonneg_cofactor {x y : Int} (h : 0 < x) (hp : 0 ≤ x*y) : 0 ≤ y := by
  rcases separate hp with e|e
  · have he := imul_cancel_ne_zero_af (pos_ne h) (e.trans (imul_zero x).symm)
    rw [he]
    exact ile_refl_af _
  · exact pos_nonneg (pos_cofactor h e)

private theorem sq_lt {x y : Int} (hx : 0 ≤ x) (h : x < y) : x*x < y*y := by
  apply lt_of_gap
  have e :
      y*y - x*x = (y-x)*(y+x) :=
    poly_eq_of_norm (values [y, x])
      (var 0*var 0 - var 1*var 1)
      ((var 0-var 1)*(var 0+var 1)) rfl
  rw [e]
  have a := ilt_add_pos_nonneg (gap_pos h) hx
  rw [Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero] at a
  exact imul_pos_af (gap_pos h) (ilt_add_pos_nonneg a hx)

/-! ## Scalar Newton–Schulz iterates -/

def cubic (x d : Int) := 3*x*d*d - x*x*x
def cDen (d : Int) := 2*d*d*d
def cSlope (x y d : Int) := 3*d*d - (x*x + x*y + y*y)

theorem cubic_factor (x d : Int) :
    cubic x d = x*(3*d*d - x*x) :=
  poly_eq_of_norm (values [x, d])
    (3*var 0*var 1*var 1 - var 0*var 0*var 0)
    (var 0*(3*var 1*var 1 - var 0*var 0)) rfl

theorem cubic_homogeneous (x d s : Int) :
    cubic (s*x) (s*d) = s*s*s*cubic x d :=
  poly_eq_of_norm (values [s, x, d])
    (3*(var 0*var 1)*(var 0*var 2)*(var 0*var 2) - (var 0*var 1)*(var 0*var 1)*(var 0*var 1))
    (var 0*var 0*var 0*(3*var 1*var 2*var 2 - var 1*var 1*var 1)) rfl

theorem cubic_odd (x d : Int) :
    cubic (-x) d = -(cubic x d) :=
  poly_eq_of_norm (values [x, d])
    (3*(-var 0)*var 1*var 1 - (-var 0)*(-var 0)*(-var 0))
    (-((3*var 0*var 1*var 1 - var 0*var 0*var 0))) rfl

theorem cubic_zero (d : Int) :
    cubic 0 d = 0 :=
  poly_eq_of_norm (values [d])
    (3*0*var 0*var 0 - 0*0*0)
    (0) rfl

theorem cubic_one (d : Int) :
    cubic d d = cDen d :=
  poly_eq_of_norm (values [d])
    (3*var 0*var 0*var 0 - var 0*var 0*var 0)
    (2*var 0*var 0*var 0) rfl

theorem cubic_neg_one (d : Int) : cubic (-d) d = -(cDen d) := by
  rw [cubic_odd, cubic_one]

theorem cubic_displacement (x d : Int) :
    cubic x d - 2*d*d*x = x*(d*d - x*x) :=
  poly_eq_of_norm (values [x, d])
    ((3*var 0*var 1*var 1 - var 0*var 0*var 0) - 2*var 1*var 1*var 0)
    (var 0*(var 1*var 1 - var 0*var 0)) rfl

theorem cubic_reflected_gap (x d : Int) :
    cubic x d + 2*d*d*x = x*(5*d*d - x*x) :=
  poly_eq_of_norm (values [x, d])
    ((3*var 0*var 1*var 1 - var 0*var 0*var 0) + 2*var 1*var 1*var 0)
    (var 0*(5*var 1*var 1 - var 0*var 0)) rfl

theorem cubic_residual (x d : Int) :
    cDen d - cubic x d = (d-x)*(d-x)*(2*d+x) :=
  poly_eq_of_norm (values [d, x])
    ((2*var 0*var 0*var 0) - (3*var 1*var 0*var 0 - var 1*var 1*var 1))
    ((var 0-var 1)*(var 0-var 1)*(2*var 0+var 1)) rfl

theorem cubic_negative_residual (x d : Int) :
    cDen d + cubic x d = (d+x)*(d+x)*(2*d-x) :=
  poly_eq_of_norm (values [d, x])
    ((2*var 0*var 0*var 0) + (3*var 1*var 0*var 0 - var 1*var 1*var 1))
    ((var 0+var 1)*(var 0+var 1)*(2*var 0-var 1)) rfl

theorem cubic_gram_residual (x d : Int) :
    cDen d*cDen d - cubic x d*cubic x d = (d*d-x*x)*(d*d-x*x)*(4*d*d-x*x) :=
  poly_eq_of_norm (values [d, x])
    ((2*var 0*var 0*var 0)*(2*var 0*var 0*var 0) - (3*var 1*var 0*var 0 - var 1*var 1*var 1)*(3*
      var 1*var 0*var 0 - var 1*var 1*var 1))
    ((var 0*var 0-var 1*var 1)*(var 0*var 0-var 1*var 1)*(4*var 0*var 0-var 1*var 1)) rfl

theorem cubic_secant (x y d : Int) :
    cubic y d - cubic x d = (y-x)*cSlope x y d :=
  poly_eq_of_norm (values [y, d, x])
    ((3*var 0*var 1*var 1 - var 0*var 0*var 0) - (3*var 2*var 1*var 1 - var 2*var 2*var 2))
    ((var 0-var 2)*(3*var 1*var 1 - (var 2*var 2 + var 2*var 0 + var 0*var 0))) rfl

theorem cubic_slope_bound (x y d : Int) :
    2*(3*d*d-cSlope x y d) = x*x+y*y+(x+y)*(x+y) :=
  poly_eq_of_norm (values [d, x, y])
    (2*(3*var 0*var 0-(3*var 0*var 0 - (var 1*var 1 + var 1*var 2 + var 2*var 2))))
    (var 1*var 1+var 2*var 2+(var 1+var 2)*(var 1+var 2)) rfl

theorem cubic_slope_complement (x y d : Int) :
    2*cSlope x y d = 3*(d*d-x*x) + 3*(d*d-y*y) + (x-y)*(x-y) :=
  poly_eq_of_norm (values [d, x, y])
    (2*(3*var 0*var 0 - (var 1*var 1 + var 1*var 2 + var 2*var 2)))
    (3*(var 0*var 0-var 1*var 1) + 3*(var 0*var 0-var 2*var 2) + (var 1-var 2)*(var 1-var 2)) rfl

theorem cubic_slope_at_one (d : Int) :
    cSlope d d d = 0 :=
  poly_eq_of_norm (values [d])
    (3*var 0*var 0 - (var 0*var 0 + var 0*var 0 + var 0*var 0))
    (0) rfl

theorem cubic_positive_iff {x : Int} (hx : 0 ≤ x) (d : Int) :
    0 < cubic x d ↔ 0 < x ∧ x*x < 3*d*d := by
  rw [cubic_factor]
  constructor
  · intro h
    have h1 := pos_factor hx h
    exact ⟨h1, lt_of_gap (pos_cofactor h1 h)⟩
  · intro h
    exact imul_pos_af h.1 (gap_pos h.2)

theorem cubic_flip_iff {x : Int} (hx : 0 < x) (d : Int) :
    cubic x d < 0 ↔ 3*d*d < x*x := by
  have e :
      0 - cubic x d = x*(x*x-3*d*d) :=
    poly_eq_of_norm (values [x, d])
      (0 - (3*var 0*var 1*var 1 - var 0*var 0*var 0))
      (var 0*(var 0*var 0-3*var 1*var 1)) rfl
  constructor
  · intro h
    have g := gap_pos h
    rw [e] at g
    exact lt_of_gap (pos_cofactor hx g)
  · intro h
    apply lt_of_gap
    rw [e]
    exact imul_pos_af hx (gap_pos h)

theorem cubic_basin_boundary {x d : Int} (h : x*x = 3*d*d) : cubic x d = 0 := by
  rw [cubic_factor, h, isub_self, imul_zero]

theorem cubic_double (d : Int) :
    cubic (2*d) d = -(cDen d) :=
  poly_eq_of_norm (values [d])
    (3*(2*var 0)*var 0*var 0 - (2*var 0)*(2*var 0)*(2*var 0))
    (-((2*var 0*var 0*var 0))) rfl

theorem cubic_negative_double (d : Int) :
    cubic (-(2*d)) d = cDen d :=
  poly_eq_of_norm (values [d])
    (3*(-(2*var 0))*var 0*var 0 - (-(2*var 0))*(-(2*var 0))*(-(2*var 0)))
    (2*var 0*var 0*var 0) rfl

theorem cubic_growth_iff {x : Int} (hx : 0 < x) (d : Int) :
    2*d*d*x < cubic x d ↔ x*x < d*d := by
  constructor
  · intro h
    have g := gap_pos h
    rw [cubic_displacement] at g
    exact lt_of_gap (pos_cofactor hx g)
  · intro h
    apply lt_of_gap
    rw [cubic_displacement]
    exact imul_pos_af hx (gap_pos h)

theorem cubic_upper {x d : Int} (h : 0 ≤ 2*d+x) : cubic x d ≤ cDen d := by
  apply ile_of_sub_nonneg
  rw [cubic_residual]
  exact imul_nonneg_af (isq_nonneg_af _) h

theorem cubic_lower {x d : Int} (h : 0 ≤ 2*d-x) : -(cDen d) ≤ cubic x d := by
  apply ile_of_sub_nonneg
  rw [Int.sub_eq_add_neg, ineg_neg, iadd_comm, cubic_negative_residual]
  exact imul_nonneg_af (isq_nonneg_af _) h

theorem cubic_increasing {x y d : Int} (h : x < y) (hx : x*x ≤ d*d) (hy : y*y ≤ d*d) :
    cubic x d < cubic y d := by
  apply lt_of_gap
  rw [cubic_secant]
  apply imul_pos_af (gap_pos h)
  apply pos_cofactor (show (0:Int) < 2 by decide)
  rw [cubic_slope_complement]
  exact ilt_add_nonneg_pos (ile_add_nonneg
    (imul_nonneg_af (by decide) (isub_nonneg_of_le hx))
    (imul_nonneg_af (by decide) (isub_nonneg_of_le hy)))
    (isq_pos_of_ne_zero_af (fun e => pos_ne (gap_pos h)
      (isub_eq_zero_iff.mpr (isub_eq_zero_iff.mp e).symm)))

theorem cubic_reversed_gap (x d : Int) :
    -(2*d*d*x) - cubic x d = x*(x*x-5*d*d) :=
  poly_eq_of_norm (values [d, x])
    (-(2*var 0*var 0*var 1) - (3*var 1*var 0*var 0 - var 1*var 1*var 1))
    (var 1*(var 1*var 1-5*var 0*var 0)) rfl

theorem cubic_escape_iff {x : Int} (hx : 0 < x) (d : Int) :
    cubic x d < -(2*d*d*x) ↔ 5*d*d < x*x := by
  constructor
  · intro h
    have g := gap_pos h
    rw [cubic_reversed_gap] at g
    exact lt_of_gap (pos_cofactor hx g)
  · intro h
    apply lt_of_gap
    rw [cubic_reversed_gap]
    exact imul_pos_af hx (gap_pos h)

theorem cubic_escape_boundary {x d : Int} (h : x*x = 5*d*d) :
    cubic x d = -(2*d*d*x) := by
  apply Eq.symm
  apply isub_eq_zero_iff.mp
  rw [cubic_reversed_gap, h, isub_self, imul_zero]

theorem cubic_power_gap (x d : Int) :
    cubic x d*cubic x d - (2*d*d*x)*(2*d*d*x) = x*x*((x*x-d*d)*(x*x-5*d*d)) :=
  poly_eq_of_norm (values [x, d])
    ((3*var 0*var 1*var 1 - var 0*var 0*var 0)*(3*var 0*var 1*var 1 - var 0*var 0*var 0) - (2*
      var 1*var 1*var 0)*(2*var 1*var 1*var 0))
    (var 0*var 0*((var 0*var 0-var 1*var 1)*(var 0*var 0-5*var 1*var 1))) rfl

theorem cubic_escape_power {x d : Int} (h : 5*d*d < x*x) :
    (2*d*d*x)*(2*d*d*x) < cubic x d*cubic x d := by
  have hn : 0 ≤ 5*d*d := by
    rw [imul_assoc]
    exact imul_nonneg_af (by decide) (isq_nonneg_af _)
  have e :
      x*x-d*d = (x*x-5*d*d) + 4*(d*d) :=
    poly_eq_of_norm (values [x, d])
      (var 0*var 0-var 1*var 1)
      ((var 0*var 0-5*var 1*var 1) + 4*(var 1*var 1)) rfl
  have hp := gap_pos h
  have hp' := ilt_add_pos_nonneg hp hn
  rw [Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero] at hp'
  apply lt_of_gap
  rw [cubic_power_gap, e]
  exact imul_pos_af hp' (imul_pos_af
    (ilt_add_pos_nonneg hp (imul_nonneg_af (by decide) (isq_nonneg_af _))) hp)

theorem cubic_escape_power_iff {x d : Int} (h : d*d < x*x) :
    (2*d*d*x)*(2*d*d*x) < cubic x d*cubic x d ↔ 5*d*d < x*x := by
  refine ⟨?_, cubic_escape_power⟩
  intro g
  have a := gap_pos g
  rw [cubic_power_gap] at a
  have b := ilt_add_pos_nonneg (gap_pos h) (isq_nonneg_af d)
  rw [Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero] at b
  exact lt_of_gap (pos_cofactor (gap_pos h) (pos_cofactor b a))

theorem cubic_gram_contract {x d : Int} (h : x*x ≤ 4*d*d) :
    cubic x d*cubic x d ≤ cDen d*cDen d := by
  apply ile_of_sub_nonneg
  rw [cubic_gram_residual]
  exact imul_nonneg_af (isq_nonneg_af _) (isub_nonneg_of_le h)

theorem cubic_fixed_squared {x : Int} (hx : x ≠ 0) (d : Int) :
    cubic x d = 2*d*d*x ↔ x*x = d*d := by
  constructor
  · intro h
    have g := isub_eq_zero_iff.mpr h
    rw [cubic_displacement] at g
    exact (isub_eq_zero_iff.mp (imul_cancel_ne_zero_af hx (g.trans (imul_zero x).symm))).symm
  · intro h
    apply isub_eq_zero_iff.mp
    rw [cubic_displacement, h, isub_self, imul_zero]

/-! The fifth-order inverse-square-root polynomial. The secant has an
explicit sum-of-squares certificate even across its two flat points. -/

def fifth (x d : Int) := x*(15*d*d*d*d - 10*x*x*d*d + 3*x*x*x*x)
def fDen (d : Int) := 8*d*d*d*d*d
def fLinear (x d : Int) := 8*d*d*d*d*x
def fSlope (x y d : Int) := 15*d*d*d*d - 10*d*d*(x*x+x*y+y*y) + 3*(x*x*x*x+x*x*x*y+x*x*y*y+x*y*y*y+y*y*y*y)
def rmsDefect (x y d : Int) := 12*d*d - 3*(x+y)*(x+y) - (y-x)*(y-x)

theorem fifth_homogeneous (x d s : Int) :
    fifth (s*x) (s*d) = s*s*s*s*s*fifth x d :=
  poly_eq_of_norm (values [s, x, d])
    ((var 0*var 1)*(15*(var 0*var 2)*(var 0*var 2)*(var 0*var 2)*(var 0*var 2) - 10*(var 0*
      var 1)*(var 0*var 1)*(var 0*var 2)*(var 0*var 2) + 3*(var 0*var 1)*(var 0*var 1)*(var 0*
      var 1)*(var 0*var 1)))
    (var 0*var 0*var 0*var 0*var 0*(var 1*(15*var 2*var 2*var 2*var 2 - 10*var 1*var 1*var 2*
      var 2 + 3*var 1*var 1*var 1*var 1))) rfl

theorem fifth_odd (x d : Int) :
    fifth (-x) d = -(fifth x d) :=
  poly_eq_of_norm (values [x, d])
    ((-var 0)*(15*var 1*var 1*var 1*var 1 - 10*(-var 0)*(-var 0)*var 1*var 1 + 3*(-var 0)*(-
      var 0)*(-var 0)*(-var 0)))
    (-((var 0*(15*var 1*var 1*var 1*var 1 - 10*var 0*var 0*var 1*var 1 + 3*var 0*var 0*var 0*
      var 0)))) rfl

theorem fifth_zero (d : Int) :
    fifth 0 d = 0 :=
  poly_eq_of_norm (values [d])
    (0*(15*var 0*var 0*var 0*var 0 - 10*0*0*var 0*var 0 + 3*0*0*0*0))
    (0) rfl

theorem fifth_one (d : Int) :
    fifth d d = fDen d :=
  poly_eq_of_norm (values [d])
    (var 0*(15*var 0*var 0*var 0*var 0 - 10*var 0*var 0*var 0*var 0 + 3*var 0*var 0*var 0*var 0))
    (8*var 0*var 0*var 0*var 0*var 0) rfl

theorem fifth_neg_one (d : Int) : fifth (-d) d = -(fDen d) := by
  rw [fifth_odd, fifth_one]

theorem fifth_correction (x d : Int) :
    fifth x d - 4*d*d*cubic x d = 3*x*((d*d-x*x)*(d*d-x*x)) :=
  poly_eq_of_norm (values [x, d])
    ((var 0*(15*var 1*var 1*var 1*var 1 - 10*var 0*var 0*var 1*var 1 + 3*var 0*var 0*var 0*
      var 0)) - 4*var 1*var 1*(3*var 0*var 1*var 1 - var 0*var 0*var 0))
    (3*var 0*((var 1*var 1-var 0*var 0)*(var 1*var 1-var 0*var 0))) rfl

theorem fifth_displacement (x d : Int) :
    fifth x d - fLinear x d = x*((d*d-x*x)*(7*d*d-3*x*x)) :=
  poly_eq_of_norm (values [x, d])
    ((var 0*(15*var 1*var 1*var 1*var 1 - 10*var 0*var 0*var 1*var 1 + 3*var 0*var 0*var 0*
      var 0)) - (8*var 1*var 1*var 1*var 1*var 0))
    (var 0*((var 1*var 1-var 0*var 0)*(7*var 1*var 1-3*var 0*var 0))) rfl

theorem fifth_above_gap (x d : Int) :
    fLinear x d - fifth x d = x*((x*x-d*d)*(7*d*d-3*x*x)) :=
  poly_eq_of_norm (values [d, x])
    ((8*var 0*var 0*var 0*var 0*var 1) - (var 1*(15*var 0*var 0*var 0*var 0 - 10*var 1*var 1*
      var 0*var 0 + 3*var 1*var 1*var 1*var 1)))
    (var 1*((var 1*var 1-var 0*var 0)*(7*var 0*var 0-3*var 1*var 1))) rfl

theorem fifth_error (x d : Int) :
    fDen d - fifth x d = (d-x)*(d-x)*(d-x)*(3*x*x+9*x*d+8*d*d) :=
  poly_eq_of_norm (values [d, x])
    ((8*var 0*var 0*var 0*var 0*var 0) - (var 1*(15*var 0*var 0*var 0*var 0 - 10*var 1*var 1*
      var 0*var 0 + 3*var 1*var 1*var 1*var 1)))
    ((var 0-var 1)*(var 0-var 1)*(var 0-var 1)*(3*var 1*var 1+9*var 1*var 0+8*var 0*var 0)) rfl

theorem fifth_error_factor (x d : Int) :
    4*(3*x*x+9*x*d+8*d*d) = 3*(2*x+3*d)*(2*x+3*d)+5*d*d :=
  poly_eq_of_norm (values [x, d])
    (4*(3*var 0*var 0+9*var 0*var 1+8*var 1*var 1))
    (3*(2*var 0+3*var 1)*(2*var 0+3*var 1)+5*var 1*var 1) rfl

theorem fifth_gram_error (x d : Int) :
    fDen d*fDen d - fifth x d*fifth x d =
      (d*d-x*x)*(d*d-x*x)*(d*d-x*x)*(9*x*x*x*x-33*x*x*d*d+64*d*d*d*d) :=
  poly_eq_of_norm (values [d, x])
    ((8*var 0*var 0*var 0*var 0*var 0)*(8*var 0*var 0*var 0*var 0*var 0) - (var 1*(15*var 0*
      var 0*var 0*var 0 - 10*var 1*var 1*var 0*var 0 + 3*var 1*var 1*var 1*var 1))*(var 1*(15*
      var 0*var 0*var 0*var 0 - 10*var 1*var 1*var 0*var 0 + 3*var 1*var 1*var 1*var 1)))
    ((var 0*var 0-var 1*var 1)*(var 0*var 0-var 1*var 1)*(var 0*var 0-var 1*var 1)*(9*var 1*
      var 1*var 1*var 1-33*var 1*var 1*var 0*var 0+64*var 0*var 0*var 0*var 0)) rfl

theorem fifth_gram_factor (x d : Int) :
    4*(9*x*x*x*x-33*x*x*d*d+64*d*d*d*d) =
      (6*x*x-11*d*d)*(6*x*x-11*d*d)+135*d*d*d*d :=
  poly_eq_of_norm (values [x, d])
    (4*(9*var 0*var 0*var 0*var 0-33*var 0*var 0*var 1*var 1+64*var 1*var 1*var 1*var 1))
    ((6*var 0*var 0-11*var 1*var 1)*(6*var 0*var 0-11*var 1*var 1)+135*var 1*var 1*var 1*var 1) rfl

theorem fifth_secant (x y d : Int) :
    fifth y d - fifth x d = (y-x)*fSlope x y d :=
  poly_eq_of_norm (values [y, d, x])
    ((var 0*(15*var 1*var 1*var 1*var 1 - 10*var 0*var 0*var 1*var 1 + 3*var 0*var 0*var 0*
      var 0)) - (var 2*(15*var 1*var 1*var 1*var 1 - 10*var 2*var 2*var 1*var 1 + 3*var 2*var 2*
      var 2*var 2)))
    ((var 0-var 2)*(15*var 1*var 1*var 1*var 1 - 10*var 1*var 1*(var 2*var 2+var 2*var 0+var 0*
      var 0) + 3*(var 2*var 2*var 2*var 2+var 2*var 2*var 2*var 0+var 2*var 2*var 0*var 0+var 2*
      var 0*var 0*var 0+var 0*var 0*var 0*var 0))) rfl

theorem fifth_slope_diagonal (x d : Int) :
    fSlope x x d = 15*(d*d-x*x)*(d*d-x*x) :=
  poly_eq_of_norm (values [d, x])
    (15*var 0*var 0*var 0*var 0 - 10*var 0*var 0*(var 1*var 1+var 1*var 1+var 1*var 1) + 3*
      (var 1*var 1*var 1*var 1+var 1*var 1*var 1*var 1+var 1*var 1*var 1*var 1+var 1*var 1*var 1*
      var 1+var 1*var 1*var 1*var 1))
    (15*(var 0*var 0-var 1*var 1)*(var 0*var 0-var 1*var 1)) rfl

theorem fifth_slope_certificate (x y d : Int) :
    48*fSlope x y d = 5*(rmsDefect x y d*rmsDefect x y d) +
      60*((x+y)*(y-x)*((x+y)*(y-x))) + 4*((y-x)*(y-x)*((y-x)*(y-x))) :=
  poly_eq_of_norm (values [d, x, y])
    (48*(15*var 0*var 0*var 0*var 0 - 10*var 0*var 0*(var 1*var 1+var 1*var 2+var 2*var 2) + 3*
      (var 1*var 1*var 1*var 1+var 1*var 1*var 1*var 2+var 1*var 1*var 2*var 2+var 1*var 2*var 2*
      var 2+var 2*var 2*var 2*var 2)))
    (5*((12*var 0*var 0 - 3*(var 1+var 2)*(var 1+var 2) - (var 2-var 1)*(var 2-var 1))*(12*var 0*
      var 0 - 3*(var 1+var 2)*(var 1+var 2) - (var 2-var 1)*(var 2-var 1))) + 60*((var 1+var 2)*
      (var 2-var 1)*((var 1+var 2)*(var 2-var 1))) + 4*((var 2-var 1)*(var 2-var 1)*((var 2-var 1)*
      (var 2-var 1)))) rfl

theorem fifth_slope_positive {x y : Int} (h : x < y) (d : Int) :
    0 < fSlope x y d := by
  apply pos_cofactor (show (0:Int) < 48 by decide)
  rw [fifth_slope_certificate]
  have hh := imul_pos_af (gap_pos h) (gap_pos h)
  exact ilt_add_nonneg_pos (ile_add_nonneg
    (imul_nonneg_af (by decide) (isq_nonneg_af _))
    (imul_nonneg_af (by decide) (isq_nonneg_af _)))
    (imul_pos_af (by decide) (imul_pos_af hh hh))

theorem fifth_increasing {x y : Int} (h : x < y) (d : Int) :
    fifth x d < fifth y d := by
  apply lt_of_gap
  rw [fifth_secant]
  exact imul_pos_af (gap_pos h) (fifth_slope_positive h d)

theorem fifth_positive {x : Int} (h : 0 < x) (d : Int) : 0 < fifth x d := by
  have e := fifth_increasing h d
  rw [fifth_zero] at e
  exact e

theorem fifth_under_target {x d : Int} (h : x < d) : fifth x d < fDen d := by
  rw [← fifth_one]
  exact fifth_increasing h d

theorem fifth_over_target {x d : Int} (h : d < x) : fDen d < fifth x d := by
  rw [← fifth_one]
  exact fifth_increasing h d

theorem fifth_improves_cubic {x : Int} (h : 0 ≤ x) (d : Int) :
    4*d*d*cubic x d ≤ fifth x d := by
  apply ile_of_sub_nonneg
  rw [fifth_correction]
  exact imul_nonneg_af (imul_nonneg_af (by decide) h) (isq_nonneg_af _)

theorem fifth_gain {x d : Int} (h : x*x < d*d) : 3*x*x < 7*d*d := by
  apply lt_of_gap
  have e :
      7*d*d - 3*x*x = 7*(d*d-x*x) + 4*(x*x) :=
    poly_eq_of_norm (values [d, x])
      (7*var 0*var 0 - 3*var 1*var 1)
      (7*(var 0*var 0-var 1*var 1) + 4*(var 1*var 1)) rfl
  rw [e]
  exact ilt_add_pos_nonneg (imul_pos_af (by decide) (gap_pos h))
    (imul_nonneg_af (by decide) (isq_nonneg_af _))

theorem fifth_upward {x d : Int} (hx : 0 < x) (h : x*x < d*d) :
    fLinear x d < fifth x d := by
  apply lt_of_gap
  rw [fifth_displacement]
  exact imul_pos_af hx (imul_pos_af (gap_pos h) (gap_pos (fifth_gain h)))

theorem fifth_downward {x d : Int} (hx : 0 < x) (h : d*d < x*x) (k : 3*x*x < 7*d*d) :
    fifth x d < fLinear x d := by
  apply lt_of_gap
  rw [fifth_above_gap]
  exact imul_pos_af hx (imul_pos_af (gap_pos h) (gap_pos k))

theorem fifth_low_contraction {x d : Int} (hx : 0 < x) (h : x < d) :
    fLinear x d < fifth x d ∧ fifth x d < fDen d :=
  ⟨fifth_upward hx (sq_lt (pos_nonneg hx) h), fifth_under_target h⟩

theorem fifth_high_contraction {x d : Int} (hd : 0 < d) (h : d < x) (k : 3*x*x < 7*d*d) :
    fDen d < fifth x d ∧ fifth x d < fLinear x d := by
  have hx := ilt_add_pos_nonneg hd (isub_nonneg_of_le (weaken h))
  rw [Int.sub_eq_add_neg, iadd_comm x, ← iadd_assoc, iadd_neg_right, izero_add] at hx
  exact ⟨fifth_over_target h, fifth_downward hx (sq_lt (pos_nonneg hd) h) k⟩

theorem fifth_outer_fixed {x d : Int} (h : 3*x*x = 7*d*d) :
    fifth x d = fLinear x d := by
  apply isub_eq_zero_iff.mp
  rw [fifth_displacement, h, isub_self, imul_zero, imul_zero]

theorem fifth_escape {x d : Int} (hx : 0 < x) (h : 7*d*d < 3*x*x) :
    fLinear x d < fifth x d := by
  have e :
      3*(x*x - d*d) = (3*x*x-7*d*d) + 4*(d*d) :=
    poly_eq_of_norm (values [x, d])
      (3*(var 0*var 0 - var 1*var 1))
      ((3*var 0*var 0-7*var 1*var 1) + 4*(var 1*var 1)) rfl
  have g : 0 < 3*(x*x - d*d) := by
    rw [e]
    exact ilt_add_pos_nonneg (gap_pos h) (imul_nonneg_af (by decide) (isq_nonneg_af _))
  apply lt_of_gap
  have a :
      fifth x d - fLinear x d = x*((x*x-d*d)*(3*x*x-7*d*d)) :=
    poly_eq_of_norm (values [x, d])
      ((var 0*(15*var 1*var 1*var 1*var 1 - 10*var 0*var 0*var 1*var 1 + 3*var 0*var 0*var 0*
        var 0)) - (8*var 1*var 1*var 1*var 1*var 0))
      (var 0*((var 0*var 0-var 1*var 1)*(3*var 0*var 0-7*var 1*var 1))) rfl
  rw [a]
  exact imul_pos_af hx (imul_pos_af (pos_cofactor (by decide) g) (gap_pos h))

/-! The denominator is independent of the initial numerator. All steps of
a run starting between zero and one stay inside that interval, and their
relative distance to the upper endpoint decreases strictly. -/

def stepDen (d : Int) : Nat → Int
  | 0 => d
  | n+1 => fDen (stepDen d n)

def iterate (x d : Int) : Nat → Int
  | 0 => x
  | n+1 => fifth (iterate x d n) (stepDen d n)

theorem iterate_fixed (d : Int) (n : Nat) : iterate d d n = stepDen d n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate, ih, fifth_one, stepDen]

theorem iterate_odd (x d : Int) (n : Nat) : iterate (-x) d n = -(iterate x d n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate, ih, fifth_odd, iterate]

theorem iterate_monotone {x y : Int} (h : x < y) (d : Int) (n : Nat) :
    iterate x d n < iterate y d n := by
  induction n with
  | zero => exact h
  | succ n ih => exact fifth_increasing ih (stepDen d n)

theorem iterate_positive {x : Int} (h : 0 < x) (d : Int) (n : Nat) : 0 < iterate x d n := by
  induction n with
  | zero => exact h
  | succ n ih => exact fifth_positive ih (stepDen d n)

theorem iterate_bounded {x d : Int} (h : x < d) (n : Nat) : iterate x d n < stepDen d n := by
  rw [← iterate_fixed]
  exact iterate_monotone h d n

theorem iterate_growth {x d : Int} (hx : 0 < x) (h : x < d) (n : Nat) :
    iterate x d n*stepDen d (n+1) < iterate x d (n+1)*stepDen d n := by
  have u := iterate_positive hx d n
  have v := iterate_bounded h n
  have hp := ilt_add_pos_nonneg (gap_pos v) (pos_nonneg u)
  rw [Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero] at hp
  have e (a b : Int) :
      a*fDen b = b*fLinear a b :=
    poly_eq_of_norm (values [a, b])
      (var 0*(8*var 1*var 1*var 1*var 1*var 1))
      (var 1*(8*var 1*var 1*var 1*var 1*var 0)) rfl
  rw [stepDen, iterate, e, imul_comm (fifth _ _)]
  exact scale_lt hp (fifth_low_contraction u v).1

/-! ## The tuned quintic

Here the coefficients are (3.4445, −4.7750, 2.0315), and the denominator
is 10000 d⁵. Unlike the inverse-square-root series, this map reverses order
near 1. On [1, 21/20] it is decreasing with Lipschitz constant 723/1000.
The secant bounds below use offsets u,v in units of 1/(20t). -/

def tuned (x d : Int) := x*(34445*d*d*d*d - 47750*d*d*x*x + 20315*x*x*x*x)
def fourth (x : Int) := x*x*x*x
def tRise (u v d : Int) := 59900*d*d*d*(u+v) + 155400*d*d*(u*u+u*v+v*v) +
    101575*d*((u+v)*(u*u+v*v)) + 20315*((u*u+u*v)*(u*u+v*v)+v*v*v*v)

theorem tuned_odd (x d : Int) :
    tuned (-x) d = -(tuned x d) :=
  poly_eq_of_norm (values [x, d])
    ((-var 0)*(34445*var 1*var 1*var 1*var 1 - 47750*var 1*var 1*(-var 0)*(-var 0) + 20315*(-
      var 0)*(-var 0)*(-var 0)*(-var 0)))
    (-((var 0*(34445*var 1*var 1*var 1*var 1 - 47750*var 1*var 1*var 0*var 0 + 20315*var 0*var 0*
      var 0*var 0)))) rfl

theorem tuned_homogeneous (x d s : Int) :
    tuned (s*x) (s*d) = s*s*s*s*s*tuned x d :=
  poly_eq_of_norm (values [s, x, d])
    ((var 0*var 1)*(34445*(var 0*var 2)*(var 0*var 2)*(var 0*var 2)*(var 0*var 2) - 47750*(var 0*
      var 2)*(var 0*var 2)*(var 0*var 1)*(var 0*var 1) + 20315*(var 0*var 1)*(var 0*var 1)*(var 0*
      var 1)*(var 0*var 1)))
    (var 0*var 0*var 0*var 0*var 0*(var 1*(34445*var 2*var 2*var 2*var 2 - 47750*var 2*var 2*
      var 1*var 1 + 20315*var 1*var 1*var 1*var 1))) rfl

theorem tuned_unit_bias (d : Int) :
    tuned d d = 7010*d*d*d*d*d :=
  poly_eq_of_norm (values [d])
    (var 0*(34445*var 0*var 0*var 0*var 0 - 47750*var 0*var 0*var 0*var 0 + 20315*var 0*var 0*
      var 0*var 0))
    (7010*var 0*var 0*var 0*var 0*var 0) rfl

theorem tuned_square_completion (x d : Int) :
    20315*tuned x d = x*((20315*x*x-23875*d*d)*(20315*x*x-23875*d*d) + 129734550*fourth d) :=
  poly_eq_of_norm (values [x, d])
    (20315*(var 0*(34445*var 1*var 1*var 1*var 1 - 47750*var 1*var 1*var 0*var 0 + 20315*var 0*
      var 0*var 0*var 0)))
    (var 0*((20315*var 0*var 0-23875*var 1*var 1)*(20315*var 0*var 0-23875*var 1*var 1) +
      129734550*(var 1*var 1*var 1*var 1))) rfl

theorem tuned_positive {x d : Int} (hx : 0 < x) (hd : d ≠ 0) : 0 < tuned x d := by
  apply pos_cofactor (show (0:Int) < 20315 by decide)
  rw [tuned_square_completion]
  have h := isq_pos_of_ne_zero_af hd
  have e : 0 < fourth d := by
    unfold fourth
    rw [imul_assoc (d*d)]
    exact imul_pos_af h h
  exact imul_pos_af hx (ilt_add_nonneg_pos (isq_nonneg_af _) (imul_pos_af (by decide) e))

theorem tuned_centered (d u : Int) :
    tuned (d+u) d = 7010*d*d*d*d*d - 7230*fourth d*u +
      u*u*(59900*d*d*d + 155400*d*d*u + 101575*d*u*u + 20315*u*u*u) :=
  poly_eq_of_norm (values [d, u])
    ((var 0+var 1)*(34445*var 0*var 0*var 0*var 0 - 47750*var 0*var 0*(var 0+var 1)*(var 0+
      var 1) + 20315*(var 0+var 1)*(var 0+var 1)*(var 0+var 1)*(var 0+var 1)))
    (7010*var 0*var 0*var 0*var 0*var 0 - 7230*(var 0*var 0*var 0*var 0)*var 1 + var 1*var 1*
      (59900*var 0*var 0*var 0 + 155400*var 0*var 0*var 1 + 101575*var 0*var 1*var 1 + 20315*var 1*
      var 1*var 1)) rfl

theorem tuned_secant (d u v : Int) :
    tuned (d+u) d - tuned (d+v) d = (v-u)*(7230*fourth d - tRise u v d) :=
  poly_eq_of_norm (values [d, u, v])
    (((var 0+var 1)*(34445*var 0*var 0*var 0*var 0 - 47750*var 0*var 0*(var 0+var 1)*(var 0+
      var 1) + 20315*(var 0+var 1)*(var 0+var 1)*(var 0+var 1)*(var 0+var 1))) - ((var 0+var 2)*
      (34445*var 0*var 0*var 0*var 0 - 47750*var 0*var 0*(var 0+var 2)*(var 0+var 2) + 20315*
      (var 0+var 2)*(var 0+var 2)*(var 0+var 2)*(var 0+var 2))))
    ((var 2-var 1)*(7230*(var 0*var 0*var 0*var 0) - (59900*var 0*var 0*var 0*(var 1+var 2) +
      155400*var 0*var 0*(var 1*var 1+var 1*var 2+var 2*var 2) + 101575*var 0*((var 1+var 2)*
      (var 1*var 1+var 2*var 2)) + 20315*((var 1*var 1+var 1*var 2)*(var 1*var 1+var 2*var 2)+
      var 2*var 2*var 2*var 2)))) rfl

theorem tuned_upper_turn (t : Int) :
    7230*fourth (20*t) - tRise t t (20*t) = 3692425*fourth t :=
  poly_eq_of_norm (values [t])
    (7230*((20*var 0)*(20*var 0)*(20*var 0)*(20*var 0)) - (59900*(20*var 0)*(20*var 0)*(20*
      var 0)*(var 0+var 0) + 155400*(20*var 0)*(20*var 0)*(var 0*var 0+var 0*var 0+var 0*var 0) +
      101575*(20*var 0)*((var 0+var 0)*(var 0*var 0+var 0*var 0)) + 20315*((var 0*var 0+var 0*
      var 0)*(var 0*var 0+var 0*var 0)+var 0*var 0*var 0*var 0)))
    (3692425*(var 0*var 0*var 0*var 0)) rfl

private def Below (x y : Int) := 0 ≤ x ∧ x ≤ y

private theorem fixed {x : Int} (h : 0 ≤ x) : Below x x := ⟨h, ile_refl_af _⟩

private theorem plus {x y a b : Int} (h : Below x y) (k : Below a b) : Below (x+a) (y+b) :=
  ⟨ile_add_nonneg h.1 k.1, iadd_le_iadd_af h.2 k.2⟩

private theorem times {x y a b : Int} (h : Below x y) (k : Below a b) : Below (x*a) (y*b) :=
  ⟨imul_nonneg_af h.1 k.1,
    ile_trans_af (imul_le_right k.1 h.2) (imul_le_left (ile_trans_af h.1 h.2) k.2)⟩

private theorem rise_mono {u v t d : Int} (hu : Below u t) (hv : Below v t) (hd : 0 ≤ d) :
    Below (tRise u v d) (tRise t t d) := by
  have f := fixed hd
  have s := plus hu hv
  have q := plus (times hu hu) (times hv hv)
  have r := plus (times hu hu) (times hu hv)
  exact plus (plus (plus
    (times (times (times (times (fixed (by decide)) f) f) f) s)
    (times (times (times (fixed (by decide)) f) f) (plus r (times hv hv))))
    (times (times (fixed (by decide)) f) (times s q)))
    (times (fixed (by decide)) (plus (times r q) (times (times (times hv hv) hv) hv)))

theorem tuned_slope_lower {t u v : Int}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ut : u ≤ t) (vt : v ≤ t) :
    3692425*fourth t ≤ 7230*fourth (20*t) - tRise u v (20*t) := by
  have ht := ile_trans_af hu ut
  have h := (rise_mono ⟨hu, ut⟩ ⟨hv, vt⟩ (imul_nonneg_af (show (0:Int) ≤ 20 by decide) ht)).2
  rw [← tuned_upper_turn]
  apply ile_of_sub_nonneg
  have e (a b c : Int) :
      (a-b) - (a-c) = c-b :=
    poly_eq_of_norm (values [a, b, c])
      ((var 0-var 1) - (var 0-var 2))
      (var 2-var 1) rfl
  rw [e]
  exact isub_nonneg_of_le h

theorem tuned_slope_upper {u v d : Int} (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : 0 ≤ d) :
    7230*fourth d - tRise u v d ≤ 7230*fourth d := by
  have h : 0 ≤ tRise u v d := by
    rcases ile_total u v with h|h
    · exact (rise_mono ⟨hu,h⟩ (fixed hv) hd).1
    · exact (rise_mono (fixed hu) ⟨hv,h⟩ hd).1
  apply ile_of_sub_nonneg
  have e (a b : Int) :
      a - (a-b) = b :=
    poly_eq_of_norm (values [a, b])
      (var 0 - (var 0-var 1))
      (var 1) rfl
  rw [e]
  exact h

theorem tuned_decreasing {t u v : Int} (ht : 0 < t)
    (hu : 0 ≤ u) (h : u < v) (vt : v ≤ t) :
    tuned (20*t+v) (20*t) < tuned (20*t+u) (20*t) := by
  have l := weaken h
  have g := tuned_slope_lower hu (ile_trans_af hu l) (ile_trans_af l vt) vt
  have hp : 0 < 3692425*fourth t :=
    imul_pos_af (by decide) (imul_pos_af (imul_pos_af (imul_pos_af ht ht) ht) ht)
  have b := ilt_add_nonneg_pos (isub_nonneg_of_le g) hp
  rw [Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero] at b
  apply lt_of_gap
  rw [tuned_secant]
  exact imul_pos_af (gap_pos h) b

theorem tuned_contraction {d u v : Int} (hd : 0 ≤ d) (hu : 0 ≤ u) (uv : u ≤ v) :
    tuned (d+u) d - tuned (d+v) d ≤ (v-u)*(7230*fourth d) := by
  rw [tuned_secant]
  exact imul_le_left (isub_nonneg_of_le uv) (tuned_slope_upper hu (ile_trans_af hu uv) hd)

theorem tuned_global_order_fails :
    tuned 21 20 < tuned 20 20 ∧ tuned 20 20 < tuned 22 20 := by decide

/-! ## Two-factor preconditioners

Rows and columns of a large matrix use lexicographic pairs. All matrix
equations are pointwise, including inverse and transpose equations. A
scaled inverse with denominator e has products e I on both sides. -/

abbrev Block := Bool → Bool → Int
abbrev Ix := Bool × Bool
abbrev Large := Ix → Ix → Int

def block (a b c d : Int) : Block
  | false, false => a
  | false, true => b
  | true, false => c
  | true, true => d

def eye := block 1 0 0 1
def tr (A : Block) := A false false + A true true
def det (A : Block) := A false false*A true true - A false true*A true false
def adj (A : Block) := block (A true true) (-(A false true)) (-(A true false)) (A false false)

def mm (A B : Block) (i j : Bool) := A i false*B false j + A i true*B true j
def trans {I : Type} (A : I → I → Int) (i j : I) := A j i
def scale {I : Type} (s : Int) (A : I → I → Int) (i j : I) := s*A i j
def addM {I : Type} (A B : I → I → Int) (i j : I) := A i j + B i j
def diag (a b : Int) := block a 0 0 b
def tensor (A B : Block) (i j : Ix) := A i.1 j.1 * B i.2 j.2

def sum4 (f : Ix → Int) :=
  (f (false,false) + f (false,true)) + (f (true,false) + f (true,true))

def kk (K L : Large) (i j : Ix) := sum4 (fun m => K i m * L m j)
def trace4 (K : Large) := sum4 (fun i => K i i)
def id4 : Large := fun i j => if i.1 == j.1 && i.2 == j.2 then 1 else 0

variable (A B C D : Block)

theorem block_identity_left (i j : Bool) : mm eye A i j = A i j := by
  cases i
  · change 1*A false j + 0*A true j = A false j
    rw [ione_mul, izero_mul, iadd_zero]
  · change 0*A false j + 1*A true j = A true j
    rw [izero_mul, ione_mul, izero_add]

theorem block_identity_right (i j : Bool) : mm A eye i j = A i j := by
  cases j
  · change A i false*1 + A i true*0 = A i false
    rw [imul_one, imul_zero, iadd_zero]
  · change A i false*0 + A i true*1 = A i true
    rw [imul_zero, imul_one, izero_add]

theorem block_associative (i j : Bool) : mm (mm A B) C i j = mm A (mm B C) i j := by
  unfold mm
  rw [iadd_mul, iadd_mul, imul_add, imul_add, imul_assoc, imul_assoc, imul_assoc, imul_assoc,
    iadd_four_swap]

theorem block_transpose (i j : Bool) :
    trans (mm A B) i j = mm (trans B) (trans A) i j := by
  unfold trans mm
  rw [imul_comm, imul_comm (A j true)]

theorem block_trace_cycle : tr (mm A B) = tr (mm B A) := by
  unfold tr mm
  rw [imul_comm, imul_comm (A false true), imul_comm (A true false), imul_comm (A true true)]
  exact iadd_four_swap _ _ _ _

theorem block_trace_scale (s : Int) : tr (scale s A) = s*tr A := (imul_add _ _ _).symm

theorem block_trace_sum : tr (addM A B) = tr A + tr B := iadd_four_swap _ _ _ _

theorem adjugate_left (i j : Bool) : mm (adj A) A i j = det A*eye i j := by
  cases i <;> cases j <;> dsimp only [mm, adj, eye, det, block]
  · rw [imul_one, ineg_mul, imul_comm]
    rfl
  · rw [imul_zero, ineg_mul, imul_comm, iadd_neg_right]
  · rw [imul_zero, ineg_mul, imul_comm, iadd_neg_left]
  · rw [imul_one, ineg_mul, imul_comm (A true false), iadd_comm]
    rfl

theorem adjugate_right (i j : Bool) : mm A (adj A) i j = det A*eye i j := by
  cases i <;> cases j <;> dsimp only [mm, adj, eye, det, block]
  · rw [imul_one, imul_neg]
    rfl
  · rw [imul_zero, imul_neg, imul_comm, iadd_neg_left]
  · rw [imul_zero, imul_neg, imul_comm, iadd_neg_right]
  · rw [imul_one, imul_neg, imul_comm, imul_comm (A true true), iadd_comm]
    rfl

theorem block_cayley_hamilton (i j : Bool) :
    mm A A i j + det A*eye i j = tr A*A i j := by
  have h (u v : Bool) : A u v + adj A u v = tr A*eye u v := by
    cases u <;> cases v
    · exact (imul_one _).symm
    · exact (iadd_neg_right _).trans (imul_zero _).symm
    · exact (iadd_neg_right _).trans (imul_zero _).symm
    · exact (iadd_comm _ _).trans (imul_one _).symm
  rw [← adjugate_left]
  unfold mm
  rw [iadd_four_swap, ← iadd_mul, ← iadd_mul, h, h, imul_assoc, imul_assoc, ← imul_add]
  exact congrArg (tr A * ·) (block_identity_left A i j)

theorem block_det_transpose : det (trans A) = det A := by
  unfold det trans
  rw [imul_comm (A true false)]

theorem block_det_scale (s : Int) : det (scale s A) = s*s*det A := by
  unfold det scale
  rw [imul_sub, imul_four_swap s, imul_four_swap s (A false true)]

theorem block_det_product : det (mm A B) = det A*det B := by
  have h (a b c d e f g h : Int) :
      (a*e+b*g)*(c*f+d*h) - (a*f+b*h)*(c*e+d*g) = (a*d-b*c)*(e*h-f*g) :=
    poly_eq_of_norm (values [a, e, b, g, c, f, d, h])
      ((var 0*var 1+var 2*var 3)*(var 4*var 5+var 6*var 7) - (var 0*var 5+var 2*var 7)*(var 4*
        var 1+var 6*var 3))
      ((var 0*var 6-var 2*var 4)*(var 1*var 7-var 5*var 3)) rfl
  exact h _ _ _ _ _ _ _ _

theorem block_trace_gram : tr (mm (trans A) A) =
    sq (A false false) + sq (A true false) + (sq (A false true) + sq (A true true)) := rfl

theorem block_gram_nonnegative : 0 ≤ tr (mm (trans A) A) :=
  ile_add_nonneg (ile_add_nonneg (isq_nonneg_af _) (isq_nonneg_af _))
    (ile_add_nonneg (isq_nonneg_af _) (isq_nonneg_af _))

theorem block_gram_determinant : det (mm (trans A) A) = sq (det A) := by
  rw [block_det_product, block_det_transpose]
  rfl

theorem block_gram_symmetric (i j : Bool) : mm (trans A) A i j = mm (trans A) A j i :=
  block_transpose (trans A) A j i

theorem tensor_identity (i j : Ix) : tensor eye eye i j = id4 i j := by
  rcases i with ⟨i₁,i₂⟩
  rcases j with ⟨j₁,j₂⟩
  cases i₁ <;> cases i₂ <;> cases j₁ <;> cases j₂ <;> rfl

theorem tensor_product (i j : Ix) :
    kk (tensor A B) (tensor C D) i j = tensor (mm A C) (mm B D) i j := by
  unfold kk sum4 tensor mm
  dsimp only
  rw [imul_four_swap, imul_four_swap (A i.1 false) (B i.2 true),
    imul_four_swap (A i.1 true) (B i.2 false), imul_four_swap (A i.1 true) (B i.2 true),
    ← imul_add, ← imul_add, ← iadd_mul]

theorem tensor_transpose (i j : Ix) :
    trans (tensor A B) i j = tensor (trans A) (trans B) i j := rfl

theorem tensor_trace : trace4 (tensor A B) = tr A*tr B := by
  unfold trace4 sum4 tensor tr
  dsimp only
  rw [← imul_add, ← imul_add, ← iadd_mul]

theorem tensor_trace_pair :
    trace4 (kk (tensor A B) (tensor C D)) = tr (mm A C)*tr (mm B D) := by
  rw [← tensor_trace]
  unfold trace4 sum4
  dsimp only
  rw [tensor_product, tensor_product, tensor_product, tensor_product]

theorem tensor_trace_cycle :
    trace4 (kk (tensor A B) (tensor C D)) = trace4 (kk (tensor C D) (tensor A B)) := by
  rw [tensor_trace_pair, tensor_trace_pair, block_trace_cycle, block_trace_cycle B]

theorem tensor_frobenius_squared :
    trace4 (kk (trans (tensor A B)) (tensor A B)) = tr (mm (trans A) A)*tr (mm (trans B) B) :=
  tensor_trace_pair (trans A) (trans B) A B

theorem tensor_sum_left (i j : Ix) :
    tensor (addM A B) C i j = tensor A C i j + tensor B C i j := iadd_mul _ _ _

theorem tensor_sum_right (i j : Ix) :
    tensor A (addM B C) i j = tensor A B i j + tensor A C i j := imul_add _ _ _

theorem tensor_scale_left (a : Int) (i j : Ix) :
    tensor (scale a A) B i j = a*tensor A B i j := imul_assoc _ _ _

theorem tensor_scale_right (a : Int) (i j : Ix) :
    tensor A (scale a B) i j = a*tensor A B i j := by
  unfold tensor scale
  rw [← imul_assoc, imul_comm (A i.1 j.1), imul_assoc]

theorem tensor_scale_both (a b : Int) (i j : Ix) :
    tensor (scale a A) (scale b B) i j = (a*b)*tensor A B i j := imul_four_swap _ _ _ _

theorem tensor_rebalance (a : Int) (i j : Ix) :
    tensor (scale a A) B i j = tensor A (scale a B) i j := by
  rw [tensor_scale_left, tensor_scale_right]

theorem tensor_shuffle (i j : Ix) :
    tensor A B i j = tensor B A (i.2,i.1) (j.2,j.1) := imul_comm _ _

theorem tensor_left_right (i j : Ix) :
    kk (tensor A eye) (tensor eye B) i j = tensor A B i j := by
  rw [tensor_product]
  unfold tensor
  rw [block_identity_right, block_identity_left]

theorem tensor_right_left (i j : Ix) :
    kk (tensor eye B) (tensor A eye) i j = tensor A B i j := by
  rw [tensor_product]
  unfold tensor
  rw [block_identity_left, block_identity_right]

theorem tensor_symmetry (ha : ∀ i j, A i j = A j i) (hb : ∀ i j, B i j = B j i)
    (i j : Ix) : tensor A B i j = tensor A B j i := by
  unfold tensor
  rw [ha, hb]

theorem tensor_gram (i j : Ix) :
    kk (trans (tensor A B)) (tensor A B) i j =
      tensor (mm (trans A) A) (mm (trans B) B) i j :=
  tensor_product (trans A) (trans B) A B i j

theorem tensor_gram_symmetric (i j : Ix) :
    kk (trans (tensor A B)) (tensor A B) i j = kk (trans (tensor A B)) (tensor A B) j i := by
  rw [tensor_gram, tensor_gram]
  exact tensor_symmetry _ _ (block_gram_symmetric A) (block_gram_symmetric B) i j

theorem tensor_square_root (ha : ∀ i j, mm A A i j = C i j)
    (hb : ∀ i j, mm B B i j = D i j) (i j : Ix) :
    kk (tensor A B) (tensor A B) i j = tensor C D i j := by
  rw [tensor_product]
  unfold tensor
  rw [ha, hb]

theorem tensor_inverse_right {a b : Int} (ha : ∀ i j, mm A C i j = a*eye i j)
    (hb : ∀ i j, mm B D i j = b*eye i j) (i j : Ix) :
    kk (tensor A B) (tensor C D) i j = (a*b)*id4 i j := by
  rw [tensor_product, ← tensor_identity]
  unfold tensor
  rw [ha, hb, imul_four_swap]

def Inverse {I : Type} (mul : (I → I → Int) → (I → I → Int) → I → I → Int)
    (unit M N : I → I → Int) (a : Int) :=
  a ≠ 0 ∧ (∀ i j, mul M N i j = a*unit i j) ∧ (∀ i j, mul N M i j = a*unit i j)

private theorem nonzero_mul {a b : Int} (ha : a ≠ 0) (hb : b ≠ 0) : a*b ≠ 0 :=
  fun e => hb (imul_cancel_ne_zero_af ha (e.trans (imul_zero a).symm))

theorem block_inverse (ha : det A ≠ 0) : Inverse mm eye A (adj A) (det A) :=
  ⟨ha, adjugate_right A, adjugate_left A⟩

theorem tensor_inverse {a b : Int} (ha : Inverse mm eye A C a) (hb : Inverse mm eye B D b) :
    Inverse kk id4 (tensor A B) (tensor C D) (a*b) :=
  ⟨nonzero_mul ha.1 hb.1, tensor_inverse_right A B C D ha.2.1 hb.2.1,
    tensor_inverse_right C D A B ha.2.2 hb.2.2⟩

theorem tensor_adjugate_inverse (ha : det A ≠ 0) (hb : det B ≠ 0) :
    Inverse kk id4 (tensor A B) (tensor (adj A) (adj B)) (det A*det B) :=
  tensor_inverse A B _ _ (block_inverse A ha) (block_inverse B hb)

theorem tensor_orthogonal (ha : ∀ i j, mm (trans A) A i j = eye i j)
    (hb : ∀ i j, mm (trans B) B i j = eye i j) (i j : Ix) :
    kk (trans (tensor A B)) (tensor A B) i j = id4 i j := by
  rw [tensor_gram, ← tensor_identity]
  unfold tensor
  rw [ha, hb]

/-! ## Action on an update, in row-major order -/

def act (K : Large) (v : Ix → Int) (i : Ix) := sum4 (fun j => K i j * v j)
def vec (A : Block) (i : Ix) := A i.1 i.2
def apply2 (A : Block) (v : Bool → Int) (i : Bool) := A i false*v false + A i true*v true
def outer (x y : Bool → Int) (i j : Bool) := x i*y j

theorem tensor_action (i j : Bool) :
    act (tensor A B) (vec C) (i,j) = mm A (mm C (trans B)) i j := by
  unfold act sum4 tensor vec mm trans
  dsimp only
  rw [imul_assoc, imul_assoc, imul_assoc, imul_assoc, ← imul_add, ← imul_add]
  rw [imul_comm (B j false) (C false false), imul_comm (B j true) (C false true),
    imul_comm (B j false) (C true false), imul_comm (B j true) (C true true)]

theorem tensor_action_left (i j : Bool) :
    act (tensor A eye) (vec C) (i,j) = mm A C i j := by
  rw [tensor_action, ← block_associative]
  have h (a b : Bool) : mm (mm A C) (trans eye) a b = mm (mm A C) eye a b := by
    cases b <;> rfl
  rw [h, block_identity_right]

theorem tensor_action_right (i j : Bool) :
    act (tensor eye B) (vec C) (i,j) = mm C (trans B) i j := by
  rw [tensor_action, block_identity_left]

theorem tensor_outer (x y : Bool → Int) (i j : Bool) :
    act (tensor A B) (vec (outer x y)) (i,j) = apply2 A x i * apply2 B y j := by
  unfold act tensor sum4 vec outer apply2
  dsimp only
  rw [imul_four_swap, imul_four_swap (A i false) (B j true), imul_four_swap (A i true) (B j false),
    imul_four_swap (A i true) (B j true), ← imul_add, ← imul_add, ← iadd_mul]

theorem tensor_eigenvector (x y : Bool → Int) {a b : Int}
    (ha : ∀ i, apply2 A x i = a*x i) (hb : ∀ i, apply2 B y i = b*y i) (i j : Bool) :
    act (tensor A B) (vec (outer x y)) (i,j) = (a*b)*vec (outer x y) (i,j) := by
  rw [tensor_outer, ha, hb, imul_four_swap]
  rfl

theorem tensor_zero_mode (x y : Bool → Int) (ha : ∀ i, apply2 A x i = 0) (i j : Bool) :
    act (tensor A B) (vec (outer x y)) (i,j) = 0 := by
  rw [tensor_outer, ha, izero_mul]

theorem tensor_update_sum (i : Ix) :
    act (tensor A B) (vec (addM C D)) i = act (tensor A B) (vec C) i + act (tensor A B) (vec D) i := by
  unfold act sum4 vec addM
  dsimp only
  rw [imul_add, imul_add, imul_add, imul_add, iadd_four_swap (tensor A B i (false,false)*C false false),
    iadd_four_swap (tensor A B i (true,false)*C true false), iadd_four_swap
    (tensor A B i (false,false)*C false false + tensor A B i (false,true)*C false true)]

/-! ## Positive semidefiniteness for arbitrary inputs

The proof eliminates a pivot over the integers. If the leading pivot
vanishes, a test vector forces the entire first row to vanish. -/

def form (A : Block) (x y : Int) :=
  x*(A false false*x + A false true*y) + y*(A true false*x + A true true*y)

def energy (K : Large) (v : Ix → Int) := sum4 (fun i => v i * act K v i)
def PSD (A : Block) := (∀ i j, A i j = A j i) ∧ ∀ x y, 0 ≤ form A x y
def PSD4 (K : Large) := (∀ i j, K i j = K j i) ∧ ∀ v, 0 ≤ energy K v
def binary (a b c x y : Int) := x*(a*x+b*y) + y*(b*x+c*y)
def cross (a b c x y z w : Int) := x*(a*z+b*w) + y*(b*z+c*w)

theorem form_symmetric (h : ∀ i j, A i j = A j i) (x y : Int) :
    form A x y = binary (A false false) (A false true) (A true true) x y := by
  unfold form
  rw [h true false]
  rfl

theorem form_scale (s x y : Int) : form (scale s A) x y = s*form A x y := by
  have h (a b c d : Int) :
      x*(s*a*x+s*b*y)+y*(s*c*x+s*d*y) = s*(x*(a*x+b*y)+y*(c*x+d*y)) :=
    poly_eq_of_norm (values [x, s, a, b, y, c, d])
      (var 0*(var 1*var 2*var 0+var 1*var 3*var 4)+var 4*(var 1*var 5*var 0+var 1*var 6*var 4))
      (var 1*(var 0*(var 2*var 0+var 3*var 4)+var 4*(var 5*var 0+var 6*var 4))) rfl
  exact h _ _ _ _

theorem form_sum (x y : Int) : form (addM A B) x y = form A x y + form B x y := by
  have h (a b c d e f g k : Int) :
      x*((a+e)*x+(b+f)*y)+y*((c+g)*x+(d+k)*y) =
        (x*(a*x+b*y)+y*(c*x+d*y)) + (x*(e*x+f*y)+y*(g*x+k*y)) :=
    poly_eq_of_norm (values [x, a, e, b, f, y, c, g, d, k])
      (var 0*((var 1+var 2)*var 0+(var 3+var 4)*var 5)+var 5*((var 6+var 7)*var 0+(var 8+var 9)*
        var 5))
      ((var 0*(var 1*var 0+var 3*var 5)+var 5*(var 6*var 0+var 8*var 5)) + (var 0*(var 2*var 0+
        var 4*var 5)+var 5*(var 7*var 0+var 9*var 5))) rfl
  exact h _ _ _ _ _ _ _ _

theorem psd_scale (h : PSD A) {s : Int} (hs : 0 ≤ s) : PSD (scale s A) := by
  refine ⟨fun i j => congrArg (s * ·) (h.1 i j), ?_⟩
  intro x y
  rw [form_scale]
  exact imul_nonneg_af hs (h.2 x y)

theorem psd_sum (ha : PSD A) (hb : PSD B) : PSD (addM A B) := by
  constructor
  · intro i j
    unfold addM
    rw [ha.1, hb.1]
  · intro x y
    rw [form_sum]
    exact ile_add_nonneg (ha.2 x y) (hb.2 x y)

theorem gram_form (x y : Int) :
    form (mm (trans A) A) x y =
      sq (A false false*x + A false true*y) + sq (A true false*x + A true true*y) := by
  have h (a b c d : Int) :
      x*((a*a+c*c)*x+(a*b+c*d)*y)+y*((b*a+d*c)*x+(b*b+d*d)*y) =
        (a*x+b*y)*(a*x+b*y)+(c*x+d*y)*(c*x+d*y) :=
    poly_eq_of_norm (values [x, a, c, b, d, y])
      (var 0*((var 1*var 1+var 2*var 2)*var 0+(var 1*var 3+var 2*var 4)*var 5)+var 5*((var 3*
        var 1+var 4*var 2)*var 0+(var 3*var 3+var 4*var 4)*var 5))
      ((var 1*var 0+var 3*var 5)*(var 1*var 0+var 3*var 5)+(var 2*var 0+var 4*var 5)*(var 2*
        var 0+var 4*var 5)) rfl
  exact h _ _ _ _

theorem gram_psd : PSD (mm (trans A) A) := by
  refine ⟨block_gram_symmetric A, ?_⟩
  intro x y
  rw [gram_form]
  exact ile_add_nonneg (isq_nonneg_af _) (isq_nonneg_af _)

theorem psd_diagonal (h : PSD A) (i : Bool) : 0 ≤ A i i := by
  cases i
  · have e := h.2 1 0
    unfold form at e
    rw [ione_mul, izero_mul, imul_one, imul_zero, iadd_zero, iadd_zero] at e
    exact e
  · have e := h.2 0 1
    unfold form at e
    rw [izero_mul, ione_mul, imul_zero, imul_one, izero_add, izero_add] at e
    exact e

theorem psd_trace (h : PSD A) : 0 ≤ tr A :=
  ile_add_nonneg (psd_diagonal A h false) (psd_diagonal A h true)

theorem zero_pivot_test (b c : Int) :
    binary 0 b c (-(c+1)) (2*b) = 0 - (2*b)*(2*b) :=
  poly_eq_of_norm (values [c, b])
    ((-(var 0+1))*(0*(-(var 0+1))+var 1*(2*var 1)) + (2*var 1)*(var 1*(-(var 0+1))+var 0*(2*var 1)))
    (0 - (2*var 1)*(2*var 1)) rfl

theorem psd_zero_pivot (h : PSD A) (hz : A false false = 0) : A false true = 0 := by
  have t := h.2 (-(A true true+1)) (2*A false true)
  rw [form_symmetric A h.1, hz, zero_pivot_test] at t
  have e := ile_antisymm (ile_of_sub_nonneg t) (isq_nonneg_af _)
  by_cases hz' : A false true = 0
  · exact hz'
  · have hn := nonzero_mul (pos_ne (show (0:Int) < 2 by decide)) hz'
    exact False.elim (nonzero_mul hn hn e)

theorem schur_test (a b c : Int) :
    binary a b c (-b) a = a*(a*c-b*b) :=
  poly_eq_of_norm (values [b, a, c])
    ((-var 0)*(var 1*(-var 0)+var 0*var 1) + var 1*(var 0*(-var 0)+var 2*var 1))
    (var 1*(var 1*var 2-var 0*var 0)) rfl

theorem psd_determinant (h : PSD A) : 0 ≤ det A := by
  unfold det
  rw [h.1 true false]
  rcases separate (psd_diagonal A h false) with ha|ha
  · rw [ha, psd_zero_pivot A h ha, izero_mul, izero_mul, isub_self]
    exact ile_refl_af _
  · have t := h.2 (-(A false true)) (A false false)
    rw [form_symmetric A h.1, schur_test] at t
    exact nonneg_cofactor ha t

theorem schur_completion (a b c x y : Int) :
    a*binary a b c x y = (a*x+b*y)*(a*x+b*y)+(a*c-b*b)*(y*y) :=
  poly_eq_of_norm (values [a, x, b, y, c])
    (var 0*(var 1*(var 0*var 1+var 2*var 3) + var 3*(var 2*var 1+var 4*var 3)))
    ((var 0*var 1+var 2*var 3)*(var 0*var 1+var 2*var 3)+(var 0*var 4-var 2*var 2)*(var 3*var 3)) rfl

theorem psd_of_pivot (hs : ∀ i j, A i j = A j i) (ha : 0 < A false false)
    (hd : 0 ≤ det A) : PSD A := by
  refine ⟨hs, ?_⟩
  intro x y
  unfold det at hd
  rw [hs true false] at hd
  apply nonneg_cofactor ha
  rw [form_symmetric A hs, schur_completion]
  exact ile_add_nonneg (isq_nonneg_af _) (imul_nonneg_af hd (isq_nonneg_af _))

def pairEnergy (a b c e f g x y z w : Int) :=
  a*binary e f g x y + 2*b*cross e f g x y z w + c*binary e f g z w

theorem tensor_energy (ha : ∀ i j, A i j = A j i) (hb : ∀ i j, B i j = B j i) (v : Ix → Int) :
    energy (tensor A B) v =
      pairEnergy (A false false) (A false true) (A true true) (B false false) (B false true)
        (B true true) (v (false,false)) (v (false,true)) (v (true,false)) (v (true,true)) := by
  have h (a b c e f g x y z w : Int) :
      (x*((a*e*x+a*f*y)+(b*e*z+b*f*w))+y*((a*f*x+a*g*y)+(b*f*z+b*g*w))) +
      (z*((b*e*x+b*f*y)+(c*e*z+c*f*w))+w*((b*f*x+b*g*y)+(c*f*z+c*g*w))) =
        pairEnergy a b c e f g x y z w :=
    poly_eq_of_norm (values [x, a, e, f, y, b, z, w, g, c])
      ((var 0*((var 1*var 2*var 0+var 1*var 3*var 4)+(var 5*var 2*var 6+var 5*var 3*var 7))+
        var 4*((var 1*var 3*var 0+var 1*var 8*var 4)+(var 5*var 3*var 6+var 5*var 8*var 7))) +
        (var 6*((var 5*var 2*var 0+var 5*var 3*var 4)+(var 9*var 2*var 6+var 9*var 3*var 7))+var 7*
        ((var 5*var 3*var 0+var 5*var 8*var 4)+(var 9*var 3*var 6+var 9*var 8*var 7))))
      (var 1*(var 0*(var 2*var 0+var 3*var 4) + var 4*(var 3*var 0+var 8*var 4)) + 2*var 5*
        (var 0*(var 2*var 6+var 3*var 7) + var 4*(var 3*var 6+var 8*var 7)) + var 9*(var 6*(var 2*
        var 6+var 3*var 7) + var 7*(var 3*var 6+var 8*var 7))) rfl
  dsimp only [energy, sum4, act, tensor]
  rw [ha true false, hb true false]
  exact h _ _ _ _ _ _ _ _ _ _

theorem tensor_completion (a b c e f g x y z w : Int) :
    a*pairEnergy a b c e f g x y z w =
      binary e f g (a*x+b*z) (a*y+b*w) + (a*c-b*b)*binary e f g z w :=
  poly_eq_of_norm (values [a, x, e, f, y, g, b, z, w, c])
    (var 0*(var 0*(var 1*(var 2*var 1+var 3*var 4) + var 4*(var 3*var 1+var 5*var 4)) + 2*var 6*
      (var 1*(var 2*var 7+var 3*var 8) + var 4*(var 3*var 7+var 5*var 8)) + var 9*(var 7*(var 2*
      var 7+var 3*var 8) + var 8*(var 3*var 7+var 5*var 8))))
    (((var 0*var 1+var 6*var 7)*(var 2*(var 0*var 1+var 6*var 7)+var 3*(var 0*var 4+var 6*
      var 8)) + (var 0*var 4+var 6*var 8)*(var 3*(var 0*var 1+var 6*var 7)+var 5*(var 0*var 4+
      var 6*var 8))) + (var 0*var 9-var 6*var 6)*(var 7*(var 2*var 7+var 3*var 8) + var 8*(var 3*
      var 7+var 5*var 8))) rfl

theorem psd_binary (h : PSD A) (x y : Int) :
    0 ≤ binary (A false false) (A false true) (A true true) x y := by
  rw [← form_symmetric A h.1]
  exact h.2 x y

theorem tensor_psd (ha : PSD A) (hb : PSD B) : PSD4 (tensor A B) := by
  refine ⟨tensor_symmetry A B ha.1 hb.1, ?_⟩
  intro v
  rw [tensor_energy A B ha.1 hb.1]
  rcases separate (psd_diagonal A ha false) with h|h
  · unfold pairEnergy
    rw [h, psd_zero_pivot A ha h, imul_zero, izero_mul, izero_mul, izero_add, izero_add]
    exact imul_nonneg_af (psd_diagonal A ha true) (psd_binary B hb _ _)
  · apply nonneg_cofactor h
    rw [tensor_completion]
    have e := psd_determinant A ha
    unfold det at e
    rw [ha.1 true false] at e
    exact ile_add_nonneg (psd_binary B hb _ _) (imul_nonneg_af e (psd_binary B hb _ _))

theorem factor_gram_psd : PSD4 (tensor (mm (trans A) A) (mm (trans B) B)) :=
  tensor_psd _ _ (gram_psd A) (gram_psd B)

/-! ## Separability obstructions

The reshuffled matrix must have all minors of order two equal to zero.
The converse recovers rational factors by clearing one nonzero pivot.
Damping the entire curvature matrix can destroy this property. -/

def rearrange (K : Large) (i j : Ix) := K (i.1,j.1) (i.2,j.2)
def minor (M : Large) (i k j l : Ix) := M i j*M k l - M i l*M k j
def Separable (K : Large) := ∃ (s : Int) (U V : Block), s ≠ 0 ∧ ∀ i j, s*K i j = tensor U V i j
def sliceA (K : Large) (q : Ix) (a b : Bool) := rearrange K (a,b) q
def sliceB (K : Large) (p : Ix) (c d : Bool) := rearrange K p (c,d)

theorem rearrange_inverse (K : Large) (i j : Ix) : rearrange (rearrange K) i j = K i j := rfl

theorem rearrange_tensor (i j : Ix) : rearrange (tensor A B) i j = vec A i * vec B j := rfl

theorem tensor_minor (i k j l : Ix) : minor (rearrange (tensor A B)) i k j l = 0 := by
  unfold minor
  rw [rearrange_tensor, rearrange_tensor, rearrange_tensor, rearrange_tensor,
    imul_four_swap, imul_four_swap (vec A i) (vec B l), imul_comm (vec B j), isub_self]

theorem minor_scale (K : Large) (s : Int) (i k j l : Ix) :
    minor (scale s K) i k j l = s*s*minor K i k j l := by
  unfold minor scale
  rw [imul_four_swap, imul_four_swap s (K i l), imul_sub]

theorem separable_minors {K : Large} (h : Separable K) (i k j l : Ix) :
    minor (rearrange K) i k j l = 0 := by
  obtain ⟨s,U,V,hs,hk⟩ := h
  apply imul_cancel_ne_zero_af (nonzero_mul hs hs)
  rw [imul_zero, ← minor_scale]
  change minor (rearrange (scale s K)) i k j l = 0
  have g (r c : Ix) : rearrange (scale s K) r c = rearrange (tensor U V) r c :=
    hk _ _
  unfold minor
  rw [g, g, g, g]
  exact tensor_minor U V i k j l

theorem tensor_reconstruction {K : Large} {p q : Ix}
    (h : ∀ i j, minor (rearrange K) p i q j = 0) (r c : Ix) :
    rearrange K p q * K r c = tensor (sliceA K q) (sliceB K p) r c := by
  have g := isub_eq_zero_iff.mp (h (r.1,c.1) (r.2,c.2))
  exact g.trans (imul_comm _ _)

theorem separable_criterion {K : Large} {p q : Ix} (hp : rearrange K p q ≠ 0) :
    Separable K ↔ ∀ i j, minor (rearrange K) p i q j = 0 :=
  ⟨fun h i j => separable_minors h p i q j,
    fun h => ⟨_, _, _, hp, tensor_reconstruction h⟩⟩

def damp (A : Block) (s : Int) := addM A (scale s eye)
def ridge (K : Large) (s : Int) := addM K (scale s id4)
def spread (A : Block) := A false false - A true true

theorem factored_damping (s t : Int) (i j : Ix) :
    tensor (damp A s) (damp B t) i j = ridge (tensor A B) (s*t) i j +
      (s*tensor eye B i j + t*tensor A eye i j) := by
  unfold damp ridge
  rw [tensor_sum_left, tensor_sum_right, tensor_sum_right, tensor_scale_left,
    tensor_scale_right, tensor_scale_both, tensor_identity]
  unfold addM scale
  have h (a b c d : Int) :
      (a+b)+(c+d) = a+d+(c+b) :=
    poly_eq_of_norm (values [a, b, c, d])
      ((var 0+var 1)+(var 2+var 3))
      (var 0+var 3+(var 2+var 1)) rfl
  exact h _ _ _ _

theorem damp_determinant (s : Int) : det (damp A s) = det A + s*tr A + s*s := by
  have h (a b c d : Int) :
      (a+s*1)*(d+s*1)-(b+s*0)*(c+s*0) = a*d-b*c+s*(a+d)+s*s :=
    poly_eq_of_norm (values [a, s, d, b, c])
      ((var 0+var 1*1)*(var 2+var 1*1)-(var 3+var 1*0)*(var 4+var 1*0))
      (var 0*var 2-var 3*var 4+var 1*(var 0+var 2)+var 1*var 1) rfl
  exact h _ _ _ _

theorem damp_keeps_psd (h : PSD A) {s : Int} (hs : 0 ≤ s) : PSD (damp A s) := by
  have he : PSD eye := by
    constructor
    · intro i j
      cases i <;> cases j <;> rfl
    · intro x y
      dsimp only [form, eye, block]
      rw [ione_mul, izero_mul, izero_mul, ione_mul, iadd_zero, izero_add]
      exact ile_add_nonneg (isq_nonneg_af _) (isq_nonneg_af _)
  exact psd_sum A _ h (psd_scale eye he hs)

theorem damp_positive_det (h : PSD A) {s : Int} (hs : 0 < s) : 0 < det (damp A s) := by
  rw [damp_determinant]
  exact ilt_add_nonneg_pos (ile_add_nonneg (psd_determinant A h)
    (imul_nonneg_af (pos_nonneg hs) (psd_trace A h))) (imul_pos_af hs hs)

theorem damped_inverse (ha : PSD A) (hb : PSD B) {s t : Int} (hs : 0 < s) (ht : 0 < t) :
    Inverse kk id4 (tensor (damp A s) (damp B t)) (tensor (adj (damp A s)) (adj (damp B t)))
      (det (damp A s)*det (damp B t)) :=
  tensor_adjugate_inverse _ _ (pos_ne (damp_positive_det A ha hs)) (pos_ne (damp_positive_det B hb ht))

theorem ridge_minor (s : Int) :
    minor (rearrange (ridge (tensor A B) s)) (false,false) (true,true) (false,false) (true,true)
      = s*(spread A*spread B) := by
  have h (a b c d : Int) :
      (a*c+s*1)*(b*d+s*1)-(a*d+s*1)*(b*c+s*1) = s*((a-b)*(c-d)) :=
    poly_eq_of_norm (values [a, c, s, b, d])
      ((var 0*var 1+var 2*1)*(var 3*var 4+var 2*1)-(var 0*var 4+var 2*1)*(var 3*var 1+var 2*1))
      (var 2*((var 0-var 3)*(var 1-var 4))) rfl
  exact h _ _ _ _

theorem ridge_obstruction {s : Int} (hs : s ≠ 0) (ha : spread A ≠ 0) (hb : spread B ≠ 0) :
    ¬ Separable (ridge (tensor A B) s) := by
  intro h
  have e := separable_minors h (false,false) (true,true) (false,false) (true,true)
  rw [ridge_minor] at e
  exact nonzero_mul hs (nonzero_mul ha hb) e

theorem anisotropic_counterexample : ¬ Separable (ridge (tensor (diag 1 2) (diag 3 5)) 1) :=
  ridge_obstruction _ _ (by decide) (by decide) (by decide)

/-! ## Products of retained signal fractions

For a forward step with noise variance β, keep/den is α = 1−β.
The same representation stores cumulative signal power. The fields of
Rate require the complete closed interval [0,1]. Ratios are compared
by cross multiplication, with a positive noise mass needed for finite SNR.
-/

structure Rate where
  keep : Int
  den : Int
  nonneg : 0 ≤ keep
  bounded : keep ≤ den
  positive : 0 < den

namespace Rate

def noise (r : Rate) := r.den-r.keep

theorem noise_nonneg (r : Rate) : 0 ≤ noise r := isub_nonneg_of_le r.bounded

theorem mass (r : Rate) : r.keep + noise r = r.den := by
  unfold noise
  rw [Int.sub_eq_add_neg, iadd_comm r.den, ← iadd_assoc, iadd_neg_right, izero_add]

theorem noise_bounded (r : Rate) : noise r ≤ r.den := by
  have t := iadd_le_iadd_af r.nonneg (ile_refl_af (noise r))
  rw [izero_add, mass] at t
  exact t

theorem recover_keep (r : Rate) : r.den-noise r = r.keep := by
  rw [← mass r, Int.sub_eq_add_neg, iadd_assoc, iadd_neg_right, iadd_zero]

theorem noise_free_iff (r : Rate) : noise r = 0 ↔ r.den = r.keep := isub_eq_zero_iff

theorem pure_noise_iff (r : Rate) : r.keep = 0 ↔ r.den = noise r := by
  apply Iff.trans _ isub_eq_zero_iff
  rw [recover_keep]

theorem positive_noise_iff (r : Rate) : 0 < noise r ↔ r.keep < r.den :=
  ⟨lt_of_gap, gap_pos⟩

theorem positive_signal_iff (r : Rate) : 0 < r.keep ↔ noise r < r.den := by
  constructor
  · intro h
    apply lt_of_gap
    rw [recover_keep]
    exact h
  · intro h
    have g := gap_pos h
    rw [recover_keep] at g
    exact g

def complement (r : Rate) : Rate := ⟨noise r,r.den,noise_nonneg r,noise_bounded r,r.positive⟩

def mix (r s : Rate) : Rate :=
  ⟨r.keep*s.keep, r.den*s.den, imul_nonneg_af r.nonneg s.nonneg,
    ile_trans_af (imul_le_right s.nonneg r.bounded)
      (imul_le_left (pos_nonneg r.positive) s.bounded),
    imul_pos_af r.positive s.positive⟩

def clean : Rate := ⟨1,1,by decide,by decide,by decide⟩
def erase : Rate := ⟨0,1,by decide,by decide,by decide⟩

private theorem extensional {r s : Rate} (ha : r.keep = s.keep) (hd : r.den = s.den) : r = s := by
  cases r
  cases s
  dsimp only at ha hd
  cases ha
  cases hd
  rfl

theorem complement_twice (r : Rate) : complement (complement r) = r :=
  extensional (recover_keep r) rfl

theorem mix_comm (r s : Rate) : mix r s = mix s r := extensional (imul_comm _ _) (imul_comm _ _)

theorem mix_assoc (r s t : Rate) : mix (mix r s) t = mix r (mix s t) :=
  extensional (imul_assoc _ _ _) (imul_assoc _ _ _)

theorem mix_clean (r : Rate) : mix r clean = r := extensional (imul_one _) (imul_one _)

theorem mix_erase (r : Rate) : (mix r erase).keep = 0 := imul_zero _

theorem mix_cancel {r s t : Rate} (hr : r.keep ≠ 0) (h : mix r s = mix r t) : s = t :=
  extensional (imul_cancel_ne_zero_af hr (congrArg keep h))
    (imul_cancel_ne_zero_af (pos_ne r.positive) (congrArg den h))

theorem mix_noise (r s : Rate) :
    noise (mix r s) = noise r*s.keep + r.den*noise s := by
  have h (a b d e : Int) :
      d*e-a*b = (d-a)*b+d*(e-b) :=
    poly_eq_of_norm (values [d, e, a, b])
      (var 0*var 1-var 2*var 3)
      ((var 0-var 2)*var 3+var 0*(var 1-var 3)) rfl
  exact h _ _ _ _

theorem mix_union (r s : Rate) :
    noise (mix r s) + noise r*noise s = noise r*s.den + r.den*noise s := by
  have h (a b d e : Int) :
      d*e-a*b+(d-a)*(e-b) = (d-a)*e+d*(e-b) :=
    poly_eq_of_norm (values [d, e, a, b])
      (var 0*var 1-var 2*var 3+(var 0-var 2)*(var 1-var 3))
      ((var 0-var 2)*var 1+var 0*(var 1-var 3)) rfl
  exact h _ _ _ _

theorem mix_retention (r s : Rate) :
    (mix r s).keep = (r.den-noise r)*(s.den-noise s) := by
  rw [recover_keep, recover_keep]
  rfl

theorem mix_signal_gap (r s : Rate) :
    r.keep*(mix r s).den - (mix r s).keep*r.den = r.keep*r.den*noise s := by
  have h (a b d e : Int) :
      a*(d*e) - a*b*d = a*d*(e-b) :=
    poly_eq_of_norm (values [a, d, e, b])
      (var 0*(var 1*var 2) - var 0*var 3*var 1)
      (var 0*var 1*(var 2-var 3)) rfl
  exact h _ _ _ _

theorem mix_signal_decay (r s : Rate) :
    (mix r s).keep*r.den ≤ r.keep*(mix r s).den := by
  apply ile_of_sub_nonneg
  rw [mix_signal_gap]
  exact imul_nonneg_af (imul_nonneg_af r.nonneg (pos_nonneg r.positive)) (noise_nonneg s)

theorem mix_signal_strict {r s : Rate} (hr : 0 < r.keep) (hs : 0 < noise s) :
    (mix r s).keep*r.den < r.keep*(mix r s).den := by
  apply lt_of_gap
  rw [mix_signal_gap]
  exact imul_pos_af (imul_pos_af hr r.positive) hs

theorem mix_noise_growth (r s : Rate) : noise r*(mix r s).den ≤ noise (mix r s)*r.den := by
  have h (a b d e : Int) :
      (d*e-a*b)*d - (d-a)*(d*e) = a*d*(e-b) :=
    poly_eq_of_norm (values [d, e, a, b])
      ((var 0*var 1-var 2*var 3)*var 0 - (var 0-var 2)*(var 0*var 1))
      (var 2*var 0*(var 1-var 3)) rfl
  apply ile_of_sub_nonneg
  dsimp only [noise, mix]
  rw [h]
  exact imul_nonneg_af (imul_nonneg_af r.nonneg (pos_nonneg r.positive)) (noise_nonneg s)

theorem snr_difference (r s : Rate) :
    r.keep*noise s - s.keep*noise r = r.keep*s.den - s.keep*r.den := by
  have h (a b d e : Int) :
      a*(e-b)-b*(d-a) = a*e-b*d :=
    poly_eq_of_norm (values [a, e, b, d])
      (var 0*(var 1-var 2)-var 2*(var 3-var 0))
      (var 0*var 1-var 2*var 3) rfl
  exact h _ _ _ _

theorem snr_order (r s : Rate) :
    r.keep*noise s ≤ s.keep*noise r ↔ r.keep*s.den ≤ s.keep*r.den := by
  constructor
  · intro h
    apply ile_of_sub_nonneg
    rw [← snr_difference]
    exact isub_nonneg_of_le h
  · intro h
    apply ile_of_sub_nonneg
    rw [snr_difference]
    exact isub_nonneg_of_le h

theorem snr_drop (r s : Rate) :
    r.keep*noise (mix r s) - (mix r s).keep*noise r = r.keep*r.den*noise s := by
  rw [snr_difference, mix_signal_gap]

theorem snr_strict_iff (r s : Rate) :
    (mix r s).keep*noise r < r.keep*noise (mix r s) ↔ 0 < r.keep ∧ 0 < noise s := by
  constructor
  · intro h
    have g := gap_pos h
    rw [snr_drop, imul_assoc] at g
    have a := pos_factor r.nonneg g
    exact ⟨a, pos_cofactor r.positive (pos_cofactor a g)⟩
  · intro h
    apply lt_of_gap
    rw [snr_drop]
    exact imul_pos_af (imul_pos_af h.1 r.positive) h.2

theorem mix_zero_iff (r s : Rate) : (mix r s).keep = 0 ↔ r.keep = 0 ∨ s.keep = 0 := by
  change r.keep*s.keep = 0 ↔ _
  constructor
  · intro h
    rcases separate r.nonneg with e|e
    · exact .inl e
    · exact .inr (imul_cancel_ne_zero_af (pos_ne e) (h.trans (imul_zero _).symm))
  · intro h
    rcases h with e|e
    · rw [e, izero_mul]
    · rw [e, imul_zero]

theorem mix_positive_iff (r s : Rate) : 0 < (mix r s).keep ↔ 0 < r.keep ∧ 0 < s.keep := by
  constructor
  · intro h
    have a := pos_factor r.nonneg (show 0 < r.keep*s.keep from h)
    exact ⟨a, pos_cofactor a h⟩
  · intro h
    exact imul_pos_af h.1 h.2

theorem mix_noise_positive {s : Rate} (hs : 0 < noise s) (r : Rate) :
    0 < noise (mix r s) := by
  rw [mix_noise]
  exact ilt_add_nonneg_pos (imul_nonneg_af (noise_nonneg r) s.nonneg) (imul_pos_af r.positive hs)

/-! The product of a schedule is defined recursively so prefix results
apply for any time step and any appended block of future transitions. -/

def bar : List Rate → Rate
  | [] => clean
  | r :: rs => mix r (bar rs)

def prod (f : Rate → Int) : List Rate → Int
  | [] => 1
  | r :: rs => f r*prod f rs

theorem bar_singleton (r : Rate) : bar [r] = r := mix_clean r

theorem bar_append (rs ss : List Rate) : bar (rs ++ ss) = mix (bar rs) (bar ss) := by
  induction rs with
  | nil => exact ((mix_comm _ _).trans (mix_clean _)).symm
  | cons r rs ih =>
    change mix r (bar (rs ++ ss)) = mix (mix r (bar rs)) (bar ss)
    rw [ih, mix_assoc]

theorem bar_last (rs : List Rate) (r : Rate) : bar (rs ++ [r]) = mix (bar rs) r := by
  rw [bar_append, bar_singleton]

theorem bar_product (rs : List Rate) :
    (bar rs).keep = prod (fun r => r.den-noise r) rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change r.keep*(bar rs).keep = (r.den-noise r)*prod (fun r => r.den-noise r) rs
    rw [recover_keep, ih]

theorem bar_denominator (rs : List Rate) : (bar rs).den = prod den rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => exact congrArg (r.den * ·) ih

theorem bar_swap (rs ss : List Rate) : bar (rs ++ ss) = bar (ss ++ rs) := by
  rw [bar_append, bar_append, mix_comm]

theorem bar_decay (rs ss : List Rate) :
    (bar (rs ++ ss)).keep*(bar rs).den ≤ (bar rs).keep*(bar (rs ++ ss)).den := by
  rw [bar_append]
  exact mix_signal_decay _ _

theorem bar_strict {rs ss : List Rate} (ha : 0 < (bar rs).keep) (hb : 0 < noise (bar ss)) :
    (bar (rs ++ ss)).keep*(bar rs).den < (bar rs).keep*(bar (rs ++ ss)).den := by
  rw [bar_append]
  exact mix_signal_strict ha hb

theorem bar_noise_growth (rs ss : List Rate) :
    noise (bar rs)*(bar (rs ++ ss)).den ≤ noise (bar (rs ++ ss))*(bar rs).den := by
  rw [bar_append]
  exact mix_noise_growth _ _

theorem bar_snr_decay (rs ss : List Rate) :
    (bar (rs ++ ss)).keep*noise (bar rs) ≤ (bar rs).keep*noise (bar (rs ++ ss)) :=
  (snr_order _ _).mpr (bar_decay rs ss)

theorem bar_snr_strict_iff (rs ss : List Rate) :
    (bar (rs ++ ss)).keep*noise (bar rs) < (bar rs).keep*noise (bar (rs ++ ss)) ↔
      0 < (bar rs).keep ∧ 0 < noise (bar ss) := by
  rw [bar_append]
  exact snr_strict_iff _ _

theorem bar_zero_iff (rs : List Rate) :
    (bar rs).keep = 0 ↔ ∃ r, r ∈ rs ∧ r.keep = 0 := by
  induction rs with
  | nil =>
    constructor
    · intro h
      exact False.elim (pos_ne (show 0 < (bar []).keep by decide) h)
    · rintro ⟨_, h, _⟩
      cases h
  | cons r rs ih =>
    change (mix r (bar rs)).keep = 0 ↔ _
    apply Iff.trans (mix_zero_iff _ _)
    constructor
    · rintro (h|h)
      · exact ⟨r, .head _, h⟩
      · obtain ⟨t, ht, he⟩ := ih.mp h
        exact ⟨t, .tail _ ht, he⟩
    · rintro ⟨t, ht, he⟩
      cases ht with
      | head => exact .inl he
      | tail _ ht => exact .inr (ih.mpr ⟨t, ht, he⟩)

theorem bar_positive_iff (rs : List Rate) :
    0 < (bar rs).keep ↔ ∀ r, r ∈ rs → 0 < r.keep := by
  constructor
  · intro h r hr
    rcases separate r.nonneg with e|e
    · exact False.elim (pos_ne h ((bar_zero_iff rs).mpr ⟨r,hr,e⟩))
    · exact e
  · intro h
    rcases separate (bar rs).nonneg with e|e
    · obtain ⟨r, hr, he⟩ := (bar_zero_iff rs).mp e
      exact False.elim (pos_ne (h r hr) he)
    · exact e

theorem bar_stays_zero {rs : List Rate} (h : (bar rs).keep = 0) (ss : List Rate) :
    (bar (rs ++ ss)).keep = 0 := by
  rw [bar_append]
  exact (mix_zero_iff _ _).mpr (.inl h)

theorem force_terminal (rs : List Rate) : (bar (rs ++ [erase])).keep = 0 := by
  rw [bar_last, mix_erase]

theorem terminal_noise (rs : List Rate) : noise (bar (rs ++ [erase])) = (bar rs).den := by
  rw [← (pure_noise_iff _).mp (force_terminal rs), bar_last]
  exact imul_one _

/-! For previous cumulative fraction r and next step s the posterior
variance is post / noise (mix r s), with a positive denominator whenever
the next step adds noise. The rate q represents η². Its endpoints erase
and clean select η = 0 and η = 1, respectively. -/

def post (r s : Rate) := noise r*noise s

theorem posterior_rescale (r s : Rate) {u v : Rate} {a b : Int}
    (hr : u.keep = a*r.keep) (hd : u.den = a*r.den)
    (hs : v.keep = b*s.keep) (he : v.den = b*s.den) :
    post u v = a*b*post r s ∧ noise (mix u v) = a*b*noise (mix r s) := by
  dsimp only [post, noise, mix]
  rw [hr, hd, hs, he, ← imul_sub, ← imul_sub, imul_four_swap,
    imul_four_swap a r.den, imul_four_swap a r.keep, ← imul_sub]
  exact ⟨rfl,rfl⟩

theorem posterior_precision (r s : Rate) :
    noise (mix r s) = r.den*noise s + s.keep*noise r := by
  rw [mix_noise, imul_comm s.keep, iadd_comm]

theorem posterior_nonnegative (r s : Rate) : 0 ≤ post r s :=
  imul_nonneg_af (noise_nonneg r) (noise_nonneg s)

theorem posterior_positive_iff (r s : Rate) :
    0 < post r s ↔ 0 < noise r ∧ 0 < noise s := by
  constructor
  · intro h
    have g := pos_factor (noise_nonneg r) (show 0 < noise r*noise s from h)
    exact ⟨g, pos_cofactor g h⟩
  · intro h
    exact imul_pos_af h.1 h.2

theorem posterior_initial (s : Rate) : post clean s = 0 := izero_mul _

theorem posterior_frozen (r : Rate) : post r clean = 0 := imul_zero _

theorem posterior_terminal (r : Rate) :
    post r erase*r.den = noise r*noise (mix r erase) := by
  have h := (pure_noise_iff _).mp (mix_erase r)
  rw [← h]
  change noise r*1*r.den = noise r*(r.den*1)
  rw [imul_one, imul_one]

theorem posterior_no_signal (s : Rate) :
    post erase s*s.den = noise s*noise (mix erase s) := by
  have h : (mix erase s).keep = 0 := (mix_zero_iff _ _).mpr (.inl rfl)
  rw [← (pure_noise_iff _).mp h]
  change 1*noise s*s.den = noise s*(1*s.den)
  rw [ione_mul, ione_mul]

theorem posterior_step_gap (r s : Rate) :
    noise s*noise (mix r s) - post r s*s.den = r.keep*(noise s*noise s) := by
  have h (a b d e : Int) :
      (e-b)*(d*e-a*b) - (d-a)*(e-b)*e = a*((e-b)*(e-b)) :=
    poly_eq_of_norm (values [e, b, d, a])
      ((var 0-var 1)*(var 2*var 0-var 3*var 1) - (var 2-var 3)*(var 0-var 1)*var 0)
      (var 3*((var 0-var 1)*(var 0-var 1))) rfl
  exact h _ _ _ _

theorem posterior_history_gap (r s : Rate) :
    noise r*noise (mix r s) - post r s*r.den = s.keep*(noise r*noise r) := by
  have h (a b d e : Int) :
      (d-a)*(d*e-a*b) - (d-a)*(e-b)*d = b*((d-a)*(d-a)) :=
    poly_eq_of_norm (values [d, a, e, b])
      ((var 0-var 1)*(var 0*var 2-var 1*var 3) - (var 0-var 1)*(var 2-var 3)*var 0)
      (var 3*((var 0-var 1)*(var 0-var 1))) rfl
  exact h _ _ _ _

theorem posterior_le_step (r s : Rate) : post r s*s.den ≤ noise s*noise (mix r s) := by
  apply ile_of_sub_nonneg
  rw [posterior_step_gap]
  exact imul_nonneg_af r.nonneg (isq_nonneg_af _)

theorem posterior_le_history (r s : Rate) : post r s*r.den ≤ noise r*noise (mix r s) := by
  apply ile_of_sub_nonneg
  rw [posterior_history_gap]
  exact imul_nonneg_af s.nonneg (isq_nonneg_af _)

theorem posterior_strict {r s : Rate} (hr : 0 < r.keep) (hs : 0 < noise s) :
    post r s*s.den < noise s*noise (mix r s) := by
  apply lt_of_gap
  rw [posterior_step_gap]
  exact imul_pos_af hr (imul_pos_af hs hs)

def variance (q r s : Rate) := q.keep*post r s
def divisor (q r s : Rate) := q.den*noise (mix r s)
def carried (q r s : Rate) := noise r*divisor q r s - r.den*variance q r s

theorem variance_den_positive {s : Rate} (hs : 0 < noise s) (q r : Rate) :
    0 < divisor q r s := imul_pos_af q.positive (mix_noise_positive hs r)

theorem ddim_deterministic (r s : Rate) : variance erase r s = 0 := izero_mul _

theorem ddpm_stochastic (r s : Rate) :
    variance clean r s = post r s ∧ divisor clean r s = noise (mix r s) :=
  ⟨ione_mul _, ione_mul _⟩

theorem variance_interval (q r s : Rate) :
    0 ≤ variance q r s ∧ variance q r s ≤ q.den*post r s :=
  ⟨imul_nonneg_af q.nonneg (posterior_nonnegative r s),
    imul_le_right (posterior_nonnegative r s) q.bounded⟩

theorem variance_positive_iff (q r s : Rate) :
    0 < variance q r s ↔ 0 < q.keep ∧ 0 < noise r ∧ 0 < noise s := by
  constructor
  · intro h
    have g := pos_factor q.nonneg (show 0 < q.keep*post r s from h)
    exact ⟨g, (posterior_positive_iff _ _).mp (pos_cofactor g h)⟩
  · intro h
    exact imul_pos_af h.1 ((posterior_positive_iff _ _).mpr h.2)

theorem variance_order {q t : Rate} (h : q.keep*t.den ≤ t.keep*q.den) (r s : Rate) :
    variance q r s*divisor t r s ≤ variance t r s*divisor q r s := by
  unfold variance divisor
  rw [imul_four_swap, imul_four_swap t.keep]
  exact imul_le_right (imul_nonneg_af (posterior_nonnegative r s) (noise_nonneg _)) h

theorem variance_strict {q t r s : Rate} (h : q.keep*t.den < t.keep*q.den)
    (hr : 0 < noise r) (hs : 0 < noise s) :
    variance q r s*divisor t r s < variance t r s*divisor q r s := by
  unfold variance divisor
  rw [imul_four_swap, imul_four_swap t.keep, imul_comm (q.keep*t.den), imul_comm (t.keep*q.den)]
  exact scale_lt (imul_pos_af (imul_pos_af hr hs) (mix_noise_positive hs r)) h

theorem variance_budget (q r s : Rate) :
    carried q r s + r.den*variance q r s = noise r*divisor q r s := by
  unfold carried
  rw [Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero]

theorem carried_split (q r s : Rate) :
    carried q r s = q.den*(s.keep*(noise r*noise r)) + noise q*(r.den*post r s) := by
  rw [← posterior_history_gap]
  unfold carried divisor variance noise
  have h (a b d e n p : Int) :
      a*(d*n)-e*(b*p) = d*(a*n-p*e)+(d-b)*(e*p) :=
    poly_eq_of_norm (values [a, d, n, e, b, p])
      (var 0*(var 1*var 2)-var 3*(var 4*var 5))
      (var 1*(var 0*var 2-var 5*var 3)+(var 1-var 4)*(var 3*var 5)) rfl
  exact h _ _ _ _ _ _

theorem carried_nonnegative (q r s : Rate) : 0 ≤ carried q r s := by
  rw [carried_split]
  exact ile_add_nonneg
    (imul_nonneg_af (pos_nonneg q.positive) (imul_nonneg_af s.nonneg (isq_nonneg_af _)))
    (imul_nonneg_af (noise_nonneg q) (imul_nonneg_af (pos_nonneg r.positive)
      (posterior_nonnegative r s)))

theorem deterministic_carrier (r s : Rate) :
    carried erase r s = noise r*noise (mix r s) := by
  unfold carried
  rw [ddim_deterministic, imul_zero]
  change noise r*(1*noise (mix r s)) + 0 = _
  rw [ione_mul, iadd_zero]

theorem stochastic_carrier (r s : Rate) :
    carried clean r s = s.keep*(noise r*noise r) := by
  rw [carried_split]
  change 1*_ + 0*_ = _
  rw [ione_mul, izero_mul, iadd_zero]

theorem carrier_decreases {q t : Rate} (h : q.keep*t.den ≤ t.keep*q.den) (r s : Rate) :
    carried t r s*q.den ≤ carried q r s*t.den := by
  have e (a b c x y z n p : Int) :
      (z*(x*n)-a*(b*p))*y - (z*(y*n)-a*(c*p))*x = a*((c*x-b*y)*p) :=
    poly_eq_of_norm (values [z, x, n, a, b, p, y, c])
      ((var 0*(var 1*var 2)-var 3*(var 4*var 5))*var 6 - (var 0*(var 6*var 2)-var 3*(var 7*
        var 5))*var 1)
      (var 3*((var 7*var 1-var 4*var 6)*var 5)) rfl
  apply ile_of_sub_nonneg
  unfold carried divisor variance
  rw [e]
  exact imul_nonneg_af (pos_nonneg r.positive)
    (imul_nonneg_af (isub_nonneg_of_le h) (posterior_nonnegative r s))

/-! ## Terminal leakage and velocity coordinates

Use a common positive amplitude denominator d. The equalities of squares
are the rational certificates for c/d = √ᾱ and s/d = √(1−ᾱ), up to signs.
The zero-signal obstruction in power coordinates applies even when neither
amplitude has a rational representation.
-/

def Power (r : Rate) (c d : Int) := c*c*r.den = r.keep*(d*d)
def forward (c s x z : Int) := c*x+s*z
def velocity (c s x z : Int) := c*z-s*x

theorem power_zero_iff {r : Rate} {c d : Int} (hd : d ≠ 0) (h : Power r c d) :
    c = 0 ↔ r.keep = 0 := by
  unfold Power at h
  constructor
  · intro e
    rw [e, izero_mul, izero_mul, imul_comm r.keep] at h
    exact imul_cancel_ne_zero_af (nonzero_mul hd hd) (h.symm.trans (imul_zero _).symm)
  · intro e
    rw [e, izero_mul] at h
    by_cases hc : c = 0
    · exact hc
    · exact False.elim (nonzero_mul (nonzero_mul hc hc) (pos_ne r.positive) h)

theorem power_composition {r t : Rate} {a b d e : Int} (hr : Power r a d) (ht : Power t b e) :
    Power (mix r t) (a*b) (d*e) := by
  dsimp only [Power, mix]
  unfold Power at hr ht
  rw [imul_four_swap a b a b, imul_four_swap (a*a), hr, ht, imul_four_swap r.keep, imul_four_swap d e]

theorem power_partition {r : Rate} {c s d : Int} (hc : Power r c d)
    (hs : Power (complement r) s d) : c*c+s*s = d*d := by
  apply imul_cancel_ne_zero_af (pos_ne r.positive)
  change s*s*r.den = noise r*(d*d) at hs
  unfold Power at hc
  rw [imul_comm, iadd_mul, hc, hs, ← iadd_mul, mass]

theorem forward_signal_gap (c s x y z : Int) :
    forward c s x z - forward c s y z = c*(x-y) :=
  poly_eq_of_norm (values [c, x, s, z, y])
    ((var 0*var 1+var 2*var 3) - (var 0*var 4+var 2*var 3))
    (var 0*(var 1-var 4)) rfl

theorem forward_noise_gap (c s x z w : Int) :
    forward c s x z - forward c s x w = s*(z-w) :=
  poly_eq_of_norm (values [c, x, s, z, w])
    ((var 0*var 1+var 2*var 3) - (var 0*var 1+var 2*var 4))
    (var 2*(var 3-var 4)) rfl

theorem leak_energy {r : Rate} {c d : Int} (h : Power r c d) (s x y z : Int) :
    sq (forward c s x z - forward c s y z)*r.den = r.keep*sq (d*(x-y)) := by
  unfold Power at h
  unfold sq
  rw [forward_signal_gap, imul_four_swap, imul_comm (c*c), imul_assoc, h, imul_four_swap d]
  rw [imul_comm ((x-y)*(x-y)), imul_assoc r.keep]

theorem terminal_independence {r : Rate} {c d : Int} (hd : d ≠ 0) (h : Power r c d)
    (hr : r.keep = 0) (s x z : Int) : forward c s x z = s*z := by
  unfold forward
  rw [(power_zero_iff hd h).mpr hr, izero_mul, izero_add]

theorem leakage_obstruction {r : Rate} {c d x y : Int} (hd : d ≠ 0) (h : Power r c d)
    (hr : 0 < r.keep) (hxy : x ≠ y) (s z : Int) : forward c s x z ≠ forward c s y z := by
  intro e
  have g := isub_eq_zero_iff.mpr e
  rw [forward_signal_gap] at g
  exact nonzero_mul (fun k => pos_ne hr ((power_zero_iff hd h).mp k))
    (fun k => hxy (isub_eq_zero_iff.mp k)) g

theorem terminal_criterion {rs : List Rate} {c d : Int} (hd : d ≠ 0)
    (h : Power (bar rs) c d) (s z : Int) :
    (∀ x y, forward c s x z = forward c s y z) ↔ ∃ r, r ∈ rs ∧ r.keep = 0 := by
  constructor
  · intro g
    apply (bar_zero_iff _).mp
    rcases separate (bar rs).nonneg with e|e
    · exact e
    · exact False.elim (leakage_obstruction hd h e (show (0:Int) ≠ 1 by decide) s z (g 0 1))
  · intro g x y
    have e := (bar_zero_iff _).mpr g
    rw [terminal_independence hd h e, terminal_independence hd h e]

theorem velocity_signal_gap (c s x y z : Int) :
    velocity c s x z - velocity c s y z = s*(y-x) :=
  poly_eq_of_norm (values [c, z, s, x, y])
    ((var 0*var 1-var 2*var 3) - (var 0*var 1-var 2*var 4))
    (var 2*(var 4-var 3)) rfl

theorem velocity_terminal (s x z : Int) :
    velocity 0 s x z = -(s*x) :=
  poly_eq_of_norm (values [z, s, x])
    (0*var 0-var 1*var 2)
    (-(var 1*var 2)) rfl

theorem velocity_norm (c s x z : Int) :
    sq (forward c s x z) + sq (velocity c s x z) = (c*c+s*s)*(x*x+z*z) := by
  have e :
      forward c s x z*forward c s x z + velocity c s x z*velocity c s x z =
        (c*c+s*s)*(x*x+z*z) :=
    poly_eq_of_norm (values [c, x, s, z])
      ((var 0*var 1+var 2*var 3)*(var 0*var 1+var 2*var 3) + (var 0*var 3-var 2*var 1)*(var 0*
        var 3-var 2*var 1))
      ((var 0*var 0+var 2*var 2)*(var 1*var 1+var 3*var 3)) rfl
  exact e

theorem velocity_conservation {r : Rate} {c s d : Int} (hc : Power r c d)
    (hs : Power (complement r) s d) (x z : Int) :
    sq (forward c s x z) + sq (velocity c s x z) = d*d*(x*x+z*z) := by
  rw [velocity_norm, power_partition hc hs]

theorem velocity_recovers_data (c s x z : Int) :
    c*forward c s x z-s*velocity c s x z = (c*c+s*s)*x :=
  poly_eq_of_norm (values [c, x, s, z])
    (var 0*(var 0*var 1+var 2*var 3)-var 2*(var 0*var 3-var 2*var 1))
    ((var 0*var 0+var 2*var 2)*var 1) rfl

theorem velocity_recovers_noise (c s x z : Int) :
    s*forward c s x z+c*velocity c s x z = (c*c+s*s)*z :=
  poly_eq_of_norm (values [s, c, x, z])
    (var 0*(var 1*var 2+var 0*var 3)+var 1*(var 1*var 3-var 0*var 2))
    ((var 1*var 1+var 0*var 0)*var 3) rfl

theorem velocity_transport (c s a b x z : Int) :
    (a*c+b*s)*forward c s x z+(b*c-a*s)*velocity c s x z =
      (c*c+s*s)*forward a b x z :=
  poly_eq_of_norm (values [a, c, b, s, x, z])
    ((var 0*var 1+var 2*var 3)*(var 1*var 4+var 3*var 5)+(var 2*var 1-var 0*var 3)*(var 1*var 5-
      var 3*var 4))
    ((var 1*var 1+var 3*var 3)*(var 0*var 4+var 2*var 5)) rfl

theorem noise_prediction_transport (c s a b x z : Int) :
    a*forward c s x z + (b*c-a*s)*z = c*forward a b x z :=
  poly_eq_of_norm (values [a, c, x, s, z, b])
    (var 0*(var 1*var 2+var 3*var 4) + (var 5*var 1-var 0*var 3)*var 4)
    (var 1*(var 0*var 2+var 5*var 4)) rfl

theorem noise_prediction_drift (c s a b x z w : Int) :
    a*forward c s x z + (b*c-a*s)*w - c*forward a b x z = (b*c-a*s)*(w-z) :=
  poly_eq_of_norm (values [a, c, x, s, z, b, w])
    (var 0*(var 1*var 2+var 3*var 4) + (var 5*var 1-var 0*var 3)*var 6 - var 1*(var 0*var 2+
      var 5*var 4))
    ((var 5*var 1-var 0*var 3)*(var 6-var 4)) rfl

theorem velocity_prediction_drift (c s a b x z w : Int) :
    (a*c+b*s)*forward c s x z+(b*c-a*s)*w - (c*c+s*s)*forward a b x z =
      (b*c-a*s)*(w-velocity c s x z) :=
  poly_eq_of_norm (values [a, c, b, s, x, z, w])
    ((var 0*var 1+var 2*var 3)*(var 1*var 4+var 3*var 5)+(var 2*var 1-var 0*var 3)*var 6 -
      (var 1*var 1+var 3*var 3)*(var 0*var 4+var 2*var 5))
    ((var 2*var 1-var 0*var 3)*(var 6-(var 1*var 5-var 3*var 4))) rfl

end Rate
end ExactCert9.Updates
