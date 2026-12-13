-- SPDX-License-Identifier: Apache-2.0
import NetworkFlowMatchingOrderCore

/-!
# Hydraulic jumps, discrete velocities and equations of state

All quantities are integer numerators after clearing the displayed scales.
Strict comparisons carry explicit positivity assumptions where signs matter.
The moment identities use arbitrary projections in two dimensions.
-/

namespace ExactCert7.Fluids
open PExpr

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem add_pos {x y : Int} (hx : 0 < x) (hy : 0 < y) : 0 < x+y :=
  ilt_add_pos_nonneg hx (pos_nonneg hy)

private theorem sq_pos {x : Int} (hx : 0 < x) : 0 < sq x := imul_pos_af hx hx

private theorem three_pos {x : Int} (hx : 0 < x) : 0 < 3*x :=
  imul_pos_af (by decide) hx

private theorem two_pos {x : Int} (hx : 0 < x) : 0 < 2*x :=
  imul_pos_af (by decide) hx

private theorem pos_factor {x y : Int} (hx : 0 < x) : 0 < x*y ↔ 0 < y := by
  constructor
  · intro h
    apply unscale_lt hx
    rw [imul_zero]
    exact h
  · exact imul_pos_af hx

private theorem lift_pos {x y : Int} (hx : 0 < x) (hy : x < y) : 0 < y := by
  have g := add_pos (gap_pos hy) hx
  rw [Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero] at g
  exact g

private theorem gap_iff {a b : Int} : 0 < b-a ↔ a < b := ⟨lt_of_gap, gap_pos⟩

def cube (x : Int) := x*x*x

private theorem cube_pos_iff {x : Int} : 0 < cube x ↔ 0 < x := by
  constructor
  · intro h
    have hx : x ≠ 0 := by
      intro e
      rw [e] at h
      exact pos_ne h rfl
    exact (pos_factor (isq_pos_of_ne_zero_af hx)).mp h
  · intro h
    exact imul_pos_af (sq_pos h) h

/-! ## Stationary shallow-water discontinuities

For depths x and y let c = 2q²/g with common discharge q.
Momentum flux in units of g/2 is momentum x c / x.
Specific energy is headNum x c / (4x²). A conjugate pair satisfies
c = conjugate x y. This is forced by momentum balance off the diagonal.
-/

def momentum (x c : Int) := cube x + c
def headNum (x c : Int) := 4*cube x + c
def conjugate (x y : Int) := x*y*(x+y)
def critical (x : Int) := 2*cube x
def headDrop (x y c : Int) := headNum x c * sq y - headNum y c * sq x
def jumpLoss (x y : Int) := cube (y-x)

theorem momentum_defect (x c y : Int) :
    momentum x c*y - momentum y c*x = (x-y)*(conjugate x y - c) :=
  poly_eq_of_norm (values [x, c, y])
    ((var 0*var 0*var 0 + var 1)*var 2 - (var 2*var 2*var 2 + var 1)*var 0)
    ((var 0-var 2)*(var 0*var 2*(var 0+var 2) - var 1)) rfl

theorem conjugate_symmetric (x y : Int) :
    conjugate x y = conjugate y x :=
  poly_eq_of_norm (values [x, y])
    (var 0*var 1*(var 0+var 1))
    (var 1*var 0*(var 1+var 0)) rfl

theorem conjugate_dilation (r x y : Int) :
    conjugate (r*x) (r*y) = cube r*conjugate x y :=
  poly_eq_of_norm (values [r, x, y])
    ((var 0*var 1)*(var 0*var 2)*(var 0*var 1+var 0*var 2))
    (var 0*var 0*var 0*(var 1*var 2*(var 1+var 2))) rfl

theorem conjugate_diagonal (x : Int) :
    conjugate x x = critical x :=
  poly_eq_of_norm (values [x])
    (var 0*var 0*(var 0+var 0))
    (2*(var 0*var 0*var 0)) rfl

theorem conjugate_increment (x z y : Int) :
    conjugate x z - conjugate x y = (x*(x+z+y))*(z-y) :=
  poly_eq_of_norm (values [x, z, y])
    (var 0*var 1*(var 0+var 1) - var 0*var 2*(var 0+var 2))
    ((var 0*(var 0+var 1+var 2))*(var 1-var 2)) rfl

theorem belanger_identity (y x : Int) :
    sq (2*y+x)*x = cube x + 4*conjugate x y :=
  poly_eq_of_norm (values [y, x])
    ((2*var 0+var 1)*(2*var 0+var 1)*var 1)
    (var 1*var 1*var 1 + 4*(var 1*var 0*(var 1+var 0))) rfl

theorem froude_excess (x y : Int) :
    conjugate x y - critical x = (x*(y+2*x))*(y-x) :=
  poly_eq_of_norm (values [x, y])
    (var 0*var 1*(var 0+var 1) - 2*(var 0*var 0*var 0))
    ((var 0*(var 1+2*var 0))*(var 1-var 0)) rfl

theorem froude_deficit (y x : Int) :
    critical y - conjugate x y = (y*(2*y+x))*(y-x) :=
  poly_eq_of_norm (values [y, x])
    (2*(var 0*var 0*var 0) - var 1*var 0*(var 1+var 0))
    ((var 0*(2*var 0+var 1))*(var 0-var 1)) rfl

theorem momentum_iff {x y c : Int} (hne : x ≠ y) :
    momentum x c*y = momentum y c*x ↔ conjugate x y = c := by
  refine isub_eq_zero_iff.symm.trans ?_
  rw [momentum_defect]
  constructor
  · intro h
    apply isub_eq_zero_iff.mp
    apply imul_cancel_ne_zero_af (k := x-y) (fun e => hne (isub_eq_zero_iff.mp e))
    rw [h, imul_zero]
  · intro e
    rw [e, isub_self, imul_zero]

/-- Multiply (2y/x+1)² = 1+8 Fr₁² by x³. -/
theorem belanger {x y c : Int} (hne : x ≠ y) (hm : momentum x c*y = momentum y c*x) :
    sq (2*y+x)*x = cube x + 4*c :=
  (belanger_identity y x).trans (by rw [(momentum_iff hne).mp hm])

theorem belanger_converse {x y c : Int} (h : sq (2*y+x)*x = cube x + 4*c) :
    conjugate x y = c := by
  rw [belanger_identity] at h
  exact imul_cancel_ne_zero_af (by decide : (4 : Int) ≠ 0) (iadd_left_cancel h)

theorem unique_conjugate {x y z : Int} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (e : conjugate x z = conjugate x y) : z = y := by
  have eq := isub_eq_zero_iff.mpr e
  rw [conjugate_increment] at eq
  apply isub_eq_zero_iff.mp
  apply imul_cancel_ne_zero_af (pos_ne (imul_pos_af hx (add_pos (add_pos hx hz) hy)))
  rw [eq, imul_zero]

theorem inflow_supercritical_iff {x y : Int} (hx : 0 < x) (hy : 0 < y) :
    critical x < conjugate x y ↔ x < y := by
  refine gap_iff.symm.trans ?_
  rw [froude_excess]
  exact (pos_factor (imul_pos_af hx (add_pos hy (two_pos hx)))).trans gap_iff

theorem outflow_subcritical_iff {x y : Int} (hx : 0 < x) (hy : 0 < y) :
    conjugate x y < critical y ↔ x < y := by
  refine gap_iff.symm.trans ?_
  rw [froude_deficit]
  exact (pos_factor (imul_pos_af hy (add_pos (two_pos hy) hx))).trans gap_iff

theorem subcritical_no_jump {x y c : Int} (hx : 0 < x) (hfr : c ≤ critical x)
    (hm : momentum x c*y = momentum y c*x) : ¬ x < y := by
  intro h
  have hy := gap_pos h
  have hp := lift_pos hx h
  have hn : x ≠ y := fun e => pos_ne hy (isub_eq_zero_iff.mpr e.symm)
  rw [← (momentum_iff hn).mp hm] at hfr
  exact exclude_le ((inflow_supercritical_iff hx hp).mpr h) hfr

theorem critical_only_uniform {x y : Int} (hx : 0 < x) (hy : 0 < y)
    (h : conjugate x y = critical x) : y = x :=
  unique_conjugate hx hx hy (h.trans (conjugate_diagonal x).symm)

theorem head_defect (x c y : Int) :
    headDrop x y c = x*y*jumpLoss x y + (sq y-sq x)*(c-conjugate x y) :=
  poly_eq_of_norm (values [x, c, y])
    ((4*(var 0*var 0*var 0)+var 1)*(var 2*var 2) - (4*(var 2*var 2*var 2)+var 1)*(var 0*var 0))
    (var 0*var 2*((var 2-var 0)*(var 2-var 0)*(var 2-var 0)) + (var 2*var 2-var 0*var 0)*(var
      1-var 0*var 2*(var 0+var 2))) rfl

theorem head_reversal (y c x : Int) :
    headDrop y x c = -headDrop x y c :=
  poly_eq_of_norm (values [y, c, x])
    ((4*(var 0*var 0*var 0)+var 1)*(var 2*var 2) - (4*(var 2*var 2*var 2)+var 1)*(var 0*var 0))
    (-((4*(var 2*var 2*var 2)+var 1)*(var 0*var 0) - (4*(var 0*var 0*var 0)+var 1)*(var 2*var
      2))) rfl

theorem weak_jump_loss (x d : Int) :
    jumpLoss x (x+d) = cube d :=
  poly_eq_of_norm (values [x, d])
    ((var 0+var 1-var 0)*(var 0+var 1-var 0)*(var 0+var 1-var 0))
    (var 1*var 1*var 1) rfl

theorem loss_homogeneous (r y x : Int) :
    jumpLoss (r*x) (r*y) = cube r*jumpLoss x y :=
  poly_eq_of_norm (values [r, y, x])
    ((var 0*var 1-var 0*var 2)*(var 0*var 1-var 0*var 2)*(var 0*var 1-var 0*var 2))
    (var 0*var 0*var 0*((var 1-var 2)*(var 1-var 2)*(var 1-var 2))) rfl

theorem loss_split (z x y : Int) :
    jumpLoss x z - (jumpLoss x y + jumpLoss y z) = 3*(y-x)*(z-y)*(z-x) :=
  poly_eq_of_norm (values [z, x, y])
    ((var 0-var 1)*(var 0-var 1)*(var 0-var 1) - ((var 2-var 1)*(var 2-var 1)*(var 2-var 1)+(var
      0-var 2)*(var 0-var 2)*(var 0-var 2)))
    (3*(var 2-var 1)*(var 0-var 2)*(var 0-var 1)) rfl

theorem critical_head_gap (x d : Int) :
    headNum x (critical d) - 6*d*sq x = (4*x+2*d)*sq (x-d) :=
  poly_eq_of_norm (values [x, d])
    ((4*(var 0*var 0*var 0)+2*(var 1*var 1*var 1)) - 6*var 1*(var 0*var 0))
    ((4*var 0+2*var 1)*((var 0-var 1)*(var 0-var 1))) rfl

theorem critical_momentum_gap (x d : Int) :
    momentum x (critical d) - 3*sq d*x = (x+2*d)*sq (x-d) :=
  poly_eq_of_norm (values [x, d])
    (var 0*var 0*var 0+2*(var 1*var 1*var 1)-3*(var 1*var 1)*var 0)
    ((var 0+2*var 1)*((var 0-var 1)*(var 0-var 1))) rfl

theorem jump_efficiency (x y : Int) :
    headNum x (conjugate x y) = x*(sq (y-x) + 3*x*(x+y)) :=
  poly_eq_of_norm (values [x, y])
    (4*(var 0*var 0*var 0)+var 0*var 1*(var 0+var 1))
    (var 0*((var 1-var 0)*(var 1-var 0) + 3*var 0*(var 0+var 1))) rfl

theorem entropy_sign {x y : Int} : 0 < jumpLoss x y ↔ y > x :=
  cube_pos_iff.trans gap_iff

theorem hydraulic_loss {x y c : Int} (hm : momentum x c*y = momentum y c*x) :
    headDrop x y c = x*y*jumpLoss x y := by
  rw [head_defect]
  by_cases h : x = y
  · rw [h, isub_self, izero_mul, iadd_zero]
  · rw [(momentum_iff h).mp hm, isub_self, imul_zero, iadd_zero]

theorem entropy_admissible {x y c : Int} (hx : 0 < x) (hy : 0 < y)
    (hm : momentum x c*y = momentum y c*x) :
    headNum y c*sq x < headNum x c*sq y ↔ x < y := by
  refine gap_iff.symm.trans ?_
  change 0 < headDrop x y c ↔ _
  rw [hydraulic_loss hm]
  exact (pos_factor (imul_pos_af hx hy)).trans entropy_sign

theorem critical_min_head {x d : Int} (hx : 0 < x) (hd : 0 < d) :
    6*d*sq x ≤ headNum x (critical d) := by
  apply ile_of_sub_nonneg
  rw [critical_head_gap]
  exact imul_nonneg_af (pos_nonneg (add_pos (imul_pos_af (by decide) hx) (two_pos hd)))
    (isq_nonneg_af _)

theorem critical_min_momentum {x d : Int} (hx : 0 < x) (hd : 0 < d) :
    3*sq d*x ≤ momentum x (critical d) := by
  apply ile_of_sub_nonneg
  rw [critical_momentum_gap]
  exact imul_nonneg_af (pos_nonneg (add_pos hx (two_pos hd))) (isq_nonneg_af _)

/-! ## Hirota interaction of two KdV pulses

Use phases kX − k³T. On an exponential pair the bilinear operator
D_X D_T + D_X⁴ has symbol a(b+a³) at differences (a,b).
-/

def symbol (a b : Int) := a*(b+cube a)
def interaction (k l : Int) := sq (k-l)
def carrier (k l : Int) := sq (k+l)
def tau (d n u v : Int) := d*(1+u+v)+n*u*v

theorem one_soliton (k : Int) :
    symbol k (-cube k) = 0 :=
  poly_eq_of_norm (values [k])
    (var 0*(-(var 0*var 0*var 0)+var 0*var 0*var 0))
    (0) rfl

theorem phase_exchange (a b : Int) :
    symbol (-a) (-b) = symbol a b :=
  poly_eq_of_norm (values [a, b])
    ((-var 0)*(-var 1+(-var 0)*(-var 0)*(-var 0)))
    (var 0*(var 1+var 0*var 0*var 0)) rfl

theorem sum_symbol (k l : Int) :
    symbol (k+l) (-cube k-cube l) = 3*k*l*carrier k l :=
  poly_eq_of_norm (values [k, l])
    ((var 0+var 1)*(-(var 0*var 0*var 0)-var 1*var 1*var 1+(var 0+var 1)*(var 0+var 1)*(var 0+var
      1)))
    (3*var 0*var 1*((var 0+var 1)*(var 0+var 1))) rfl

theorem difference_symbol (k l : Int) :
    symbol (k-l) (-cube k+cube l) = -(3*k*l)*interaction k l :=
  poly_eq_of_norm (values [k, l])
    ((var 0-var 1)*(-(var 0*var 0*var 0)+var 1*var 1*var 1+(var 0-var 1)*(var 0-var 1)*(var 0-var
      1)))
    (-(3*var 0*var 1)*((var 0-var 1)*(var 0-var 1))) rfl

theorem phase_gap (k l : Int) :
    carrier k l - interaction k l = 4*k*l :=
  poly_eq_of_norm (values [k, l])
    ((var 0+var 1)*(var 0+var 1) - (var 0-var 1)*(var 0-var 1))
    (4*var 0*var 1) rfl

theorem phase_sum (k l : Int) :
    carrier k l + interaction k l = 2*(sq k+sq l) :=
  poly_eq_of_norm (values [k, l])
    ((var 0+var 1)*(var 0+var 1) + (var 0-var 1)*(var 0-var 1))
    (2*(var 0*var 0+var 1*var 1)) rfl

theorem phase_product (k l : Int) :
    carrier k l * interaction k l = sq (sq k-sq l) :=
  poly_eq_of_norm (values [k, l])
    ((var 0+var 1)*(var 0+var 1)*((var 0-var 1)*(var 0-var 1)))
    ((var 0*var 0-var 1*var 1)*(var 0*var 0-var 1*var 1)) rfl

theorem phase_exchange_pulses (k l : Int) :
    interaction k l*carrier l k = interaction l k*carrier k l :=
  poly_eq_of_norm (values [k, l])
    ((var 0-var 1)*(var 0-var 1)*((var 1+var 0)*(var 1+var 0)))
    ((var 1-var 0)*(var 1-var 0)*((var 0+var 1)*(var 0+var 1))) rfl

theorem phase_scale (r k l : Int) :
    interaction (r*k) (r*l)*carrier k l = interaction k l*carrier (r*k) (r*l) :=
  poly_eq_of_norm (values [r, k, l])
    ((var 0*var 1-var 0*var 2)*(var 0*var 1-var 0*var 2)*((var 1+var 2)*(var 1+var 2)))
    ((var 1-var 2)*(var 1-var 2)*((var 0*var 1+var 0*var 2)*(var 0*var 1+var 0*var 2))) rfl

theorem phase_monotone_gap (k l m : Int) :
    interaction k l*carrier k m - interaction k m*carrier k l = 4*k*(m-l)*(sq k-l*m) :=
  poly_eq_of_norm (values [k, l, m])
    ((var 0-var 1)*(var 0-var 1)*((var 0+var 2)*(var 0+var 2)) - (var 0-var 2)*(var 0-var
      2)*((var 0+var 1)*(var 0+var 1)))
    (4*var 0*(var 2-var 1)*(var 0*var 0-var 1*var 2)) rfl

theorem tau_independent (d u v : Int) :
    tau d d u v = d*(1+u)*(1+v) :=
  poly_eq_of_norm (values [d, u, v])
    (var 0*(1+var 1+var 2)+var 0*var 1*var 2)
    (var 0*(1+var 1)*(1+var 2)) rfl

theorem tau_correction (d u v n : Int) :
    d*(1+u)*(1+v) - tau d n u v = (d-n)*u*v :=
  poly_eq_of_norm (values [d, u, v, n])
    (var 0*(1+var 1)*(1+var 2) - (var 0*(1+var 1+var 2)+var 3*var 1*var 2))
    ((var 0-var 3)*var 1*var 2) rfl

theorem tau_shift (d u v n : Int) :
    tau d n u v = d*(1+v)+(d+n*v)*u :=
  poly_eq_of_norm (values [d, u, v, n])
    (var 0*(1+var 1+var 2)+var 3*var 1*var 2)
    (var 0*(1+var 2)+(var 0+var 3*var 2)*var 1) rfl

theorem tau_cross_ratio (d u v n x y : Int) :
    tau d n u v*tau d n x y - tau d n u y*tau d n x v = d*(n-d)*(u-x)*(v-y) :=
  poly_eq_of_norm (values [d, u, v, n, x, y])
    ((var 0*(1+var 1+var 2)+var 3*var 1*var 2)*(var 0*(1+var 4+var 5)+var 3*var 4*var 5) - (var
      0*(1+var 1+var 5)+var 3*var 1*var 5)*(var 0*(1+var 4+var 2)+var 3*var 4*var 2))
    (var 0*(var 3-var 0)*(var 1-var 4)*(var 2-var 5)) rfl

theorem hirota_balance (k l : Int) :
    interaction k l*symbol (k+l) (-cube k-cube l) +
    carrier k l*symbol (k-l) (-cube k+cube l) = 0 := by
  rw [sum_symbol, difference_symbol, ineg_mul, imul_neg, imul_comm (carrier k l),
      imul_comm (interaction k l), imul_assoc (3*k*l), imul_assoc (3*k*l), imul_comm (carrier k l),
      iadd_neg_right]

theorem coincident_pulses {k l : Int} : interaction k l = 0 ↔ k = l := by
  constructor
  · intro h
    by_cases e : k = l
    · exact e
    · exact False.elim (pos_ne (isq_pos_of_ne_zero_af
        (fun z => e (isub_eq_zero_iff.mp z))) h)
  · intro h
    unfold interaction
    rw [h, isub_self]
    rfl

theorem interaction_below_one {k l : Int} (hk : 0 < k) (hl : 0 < l) :
    interaction k l < carrier k l := by
  apply lt_of_gap
  rw [phase_gap]
  exact imul_pos_af (imul_pos_af (by decide) hk) hl

theorem hirota_ratio {k l : Int} (hk : 0 < k) (hl : 0 < l) (hne : k ≠ l) :
    0 < interaction k l ∧ interaction k l < carrier k l :=
  ⟨isq_pos_of_ne_zero_af (fun e => hne (isub_eq_zero_iff.mp e)), interaction_below_one hk hl⟩

theorem tau_positive {k l u v : Int} (hk : 0 < k) (hl : 0 < l) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 < tau (carrier k l) (interaction k l) u v :=
  ilt_add_pos_nonneg (imul_pos_af (sq_pos (add_pos hk hl))
    (ilt_add_pos_nonneg (ilt_add_pos_nonneg (by decide) hu) hv))
    (imul_nonneg_af (imul_nonneg_af (isq_nonneg_af _) hu) hv)

/-! ## Quadrature on a square velocity stencil

Group weights per velocity into rest, axial and diagonal classes (r,a,d).
D2Q9 uses (16,4,1)/36 and D2Q5 uses (2,1,0)/6. Their marginals
coincide with D1Q3 of weights (1,4,1)/6. Test with a polynomial
of the projection u cₓ + v cᵧ.
-/

def line (f : Int → Int) := f (-1) + 4*f 0 + f 1

def stencil (r a d : Int) (f : Int → Int → Int) :=
  r*f 0 0 + a*(f 1 0 + f (-1) 0 + f 0 1 + f 0 (-1)) +
  d*(f 1 1 + f (-1) (-1) + f 1 (-1) + f (-1) 1)

def nine := stencil 16 4 1
def five := stencil 2 1 0
def mass (r a d : Int) := r + 4*a + 4*d
def sound (a d : Int) := 2*a+4*d
def project (u v x y : Int) := u*x + v*y
def fourth (x : Int) := sq (sq x)
def sixth (x : Int) := cube (sq x)

theorem line_precision :
    line (fun _ => 1) = 6 ∧ line (fun x => x) = 0 ∧
    3*line sq = 6 ∧ line cube = 0 ∧ 3*line fourth = 6 := by decide

theorem line_gaussian_defect : 9*line sixth ≠ 5*line (fun _ => 1) := by decide

theorem line_cubic_alias (f : Int → Int) :
    line (fun x => f (cube x)) = line f := rfl

theorem line_quadratic (a b c : Int) :
    line (fun x => a+b*x+c*x*x) = 6*a + 2*c :=
  poly_eq_of_norm (values [a, b, c])
    (var 0+var 1*(-1)+var 2*(-1)*(-1) + 4*(var 0+var 1*0+var 2*0*0) + (var 0+var 1*1+var 2*1*1))
    (6*var 0 + 2*var 2) rfl

theorem line_quartic (a b c d e : Int) :
    line (fun x => a+b*x+c*x*x+d*x*x*x+e*x*x*x*x) = 6*a + 2*c + 2*e :=
  poly_eq_of_norm (values [a, b, c, d, e])
    (var 0+var 1*(-1)+var 2*(-1)*(-1)+var 3*(-1)*(-1)*(-1)+var 4*(-1)*(-1)*(-1)*(-1) + 4*(var
      0+var 1*0+var 2*0*0+var 3*0*0*0+var 4*0*0*0*0) + (var 0+var 1*1+var 2*1*1+var 3*1*1*1+var
      4*1*1*1*1))
    (6*var 0 + 2*var 2 + 2*var 4) rfl

theorem line_translation_variance (u : Int) :
    line (fun x => (x-u)*(x-u)) = 2 + 6*u*u :=
  poly_eq_of_norm (values [u])
    (((-1)-var 0)*((-1)-var 0) + 4*((0-var 0)*(0-var 0)) + ((1-var 0)*(1-var 0)))
    (2 + 6*var 0*var 0) rfl

theorem line_translation_skew (u : Int) :
    line (fun x => (x+u)*(x+u)*(x+u)) = 6*u + 6*u*u*u :=
  poly_eq_of_norm (values [u])
    (((-1)+var 0)*((-1)+var 0)*((-1)+var 0) + 4*((0+var 0)*(0+var 0)*(0+var 0)) + ((1+var
      0)*(1+var 0)*(1+var 0)))
    (6*var 0 + 6*var 0*var 0*var 0) rfl

theorem nine_marginal_x (f : Int → Int) :
    nine (fun x _ => f x) = 6*line f :=
  poly_eq_of_norm (values [f 0, f 1, f (-1)])
    (16*var 0 + 4*(var 1+var 2+var 0+var 0) + 1*(var 1+var 2+var 1+var 2))
    (6*(var 2+4*var 0+var 1)) rfl

theorem nine_marginal_y (f : Int → Int) :
    nine (fun _ y => f y) = 6*line f :=
  poly_eq_of_norm (values [f 0, f 1, f (-1)])
    (16*var 0 + 4*(var 0+var 0+var 1+var 2) + 1*(var 1+var 2+var 2+var 1))
    (6*(var 2+4*var 0+var 1)) rfl

theorem five_marginal_x (f : Int → Int) :
    five (fun x _ => f x) = 1*line f :=
  poly_eq_of_norm (values [f 0, f 1, f (-1)])
    (2*var 0 + 1*(var 1+var 2+var 0+var 0) + 0*(var 1+var 2+var 1+var 2))
    (1*(var 2+4*var 0+var 1)) rfl

theorem five_marginal_y (f : Int → Int) :
    five (fun _ y => f y) = 1*line f :=
  poly_eq_of_norm (values [f 0, f 1, f (-1)])
    (2*var 0 + 1*(var 0+var 0+var 1+var 2) + 0*(var 1+var 2+var 2+var 1))
    (1*(var 2+4*var 0+var 1)) rfl

theorem nine_tensor_product (f g : Int → Int) :
    nine (fun x y => f x * g y) = line f * line g :=
  poly_eq_of_norm (values [f 0, g 0, f 1, f (-1), g 1, g (-1)])
    (16*(var 0*var 1) + 4*(var 2*var 1+var 3*var 1+var 0*var 4+var 0*var 5) + 1*(var 2*var 4+var
      3*var 5+var 2*var 5+var 3*var 4))
    ((var 3+4*var 0+var 2)*(var 5+4*var 1+var 4)) rfl

/-- Odd total degree vanishes for any weights constant on the three shells. -/
theorem odd_stencil (r a d : Int) (f : Int → Int → Int)
    (h0 : f 0 0 = 0) (h : ∀ x y, f (-x) (-y) = -(f x y)) : stencil r a d f = 0 := by
  have hx : f (-1) 0 = -(f 1 0) := h 1 0
  have hy : f 0 (-1) = -(f 0 1) := h 0 1
  have hd : f (-1) 1 = -(f 1 (-1)) := by
    have t := h 1 (-1)
    rw [ineg_neg] at t
    exact t
  unfold stencil
  rw [h0, hx, hy, h 1 1, hd, iadd_neg_right, izero_add, iadd_neg_right,
      iadd_neg_right, izero_add, iadd_neg_right, imul_zero, imul_zero, imul_zero]
  rfl

theorem project_odd (u v x y : Int) : project u v (-x) (-y) = -(project u v x y) := by
  unfold project
  rw [imul_neg, imul_neg, ineg_add]

theorem drift_free (r a d u v : Int) : stencil r a d (project u v) = 0 := by
  apply odd_stencil r a d _ _ (project_odd u v)
  unfold project
  rw [imul_zero, imul_zero]
  rfl

theorem skew_free (r a d u v : Int) :
    stencil r a d (fun x y => cube (project u v x y)) = 0 := by
  apply odd_stencil
  · unfold project
    rw [imul_zero, imul_zero]
    rfl
  · intro x y
    rw [project_odd]
    unfold cube
    rw [ineg_mul, imul_neg (project u v x y), ineg_neg, imul_neg]

theorem shell_mass (r a d : Int) :
    stencil r a d (fun _ _ => 1) = mass r a d :=
  poly_eq_of_norm (values [r, a, d])
    (var 0*(1) + var 1*((1)+(1)+(1)+(1)) + var 2*((1)+(1)+(1)+(1)))
    (var 0+4*var 1+4*var 2) rfl

theorem shell_second (r u v a d : Int) :
    stencil r a d (fun x y => sq (project u v x y)) = sound a d*(sq u+sq v) :=
  poly_eq_of_norm (values [r, u, v, a, d])
    (var 0*((var 1*0+var 2*0)*(var 1*0+var 2*0)) + var 3*(((var 1*1+var 2*0)*(var 1*1+var
      2*0))+((var 1*(-1)+var 2*0)*(var 1*(-1)+var 2*0))+((var 1*0+var 2*1)*(var 1*0+var
      2*1))+((var 1*0+var 2*(-1))*(var 1*0+var 2*(-1)))) + var 4*(((var 1*1+var 2*1)*(var 1*1+var
      2*1))+((var 1*(-1)+var 2*(-1))*(var 1*(-1)+var 2*(-1)))+((var 1*1+var 2*(-1))*(var 1*1+var
      2*(-1)))+((var 1*(-1)+var 2*1)*(var 1*(-1)+var 2*1))))
    ((2*var 3+4*var 4)*(var 1*var 1+var 2*var 2)) rfl

theorem shell_covariance (r u v p q a d : Int) :
    stencil r a d (fun x y => project u v x y*project p q x y) = sound a d*(u*p+v*q) :=
  poly_eq_of_norm (values [r, u, v, p, q, a, d])
    (var 0*((var 1*0+var 2*0)*(var 3*0+var 4*0)) + var 5*(((var 1*1+var 2*0)*(var 3*1+var
      4*0))+((var 1*(-1)+var 2*0)*(var 3*(-1)+var 4*0))+((var 1*0+var 2*1)*(var 3*0+var
      4*1))+((var 1*0+var 2*(-1))*(var 3*0+var 4*(-1)))) + var 6*(((var 1*1+var 2*1)*(var 3*1+var
      4*1))+((var 1*(-1)+var 2*(-1))*(var 3*(-1)+var 4*(-1)))+((var 1*1+var 2*(-1))*(var 3*1+var
      4*(-1)))+((var 1*(-1)+var 2*1)*(var 3*(-1)+var 4*1))))
    ((2*var 5+4*var 6)*(var 1*var 3+var 2*var 4)) rfl

theorem shell_mixed_fourth (r a d : Int) :
    stencil r a d (fun x y => sq x*sq y) = 4*d :=
  poly_eq_of_norm (values [r, a, d])
    (var 0*(0*0*(0*0)) + var 1*((1*1*(0*0))+((-1)*(-1)*(0*0))+(0*0*(1*1))+(0*0*((-1)*(-1)))) +
      var 2*((1*1*(1*1))+((-1)*(-1)*((-1)*(-1)))+(1*1*((-1)*(-1)))+((-1)*(-1)*(1*1))))
    (4*var 2) rfl

theorem shell_fourth (r u v a d : Int) :
    stencil r a d (fun x y => fourth (project u v x y)) = sound a d*sq (sq u+sq v) + 4*(4*d-a)*sq
      u*sq v :=
  poly_eq_of_norm (values [r, u, v, a, d])
    (var 0*(((var 1*0+var 2*0)*(var 1*0+var 2*0))*((var 1*0+var 2*0)*(var 1*0+var 2*0))) + var
      3*((((var 1*1+var 2*0)*(var 1*1+var 2*0))*((var 1*1+var 2*0)*(var 1*1+var 2*0)))+(((var
      1*(-1)+var 2*0)*(var 1*(-1)+var 2*0))*((var 1*(-1)+var 2*0)*(var 1*(-1)+var 2*0)))+(((var
      1*0+var 2*1)*(var 1*0+var 2*1))*((var 1*0+var 2*1)*(var 1*0+var 2*1)))+(((var 1*0+var
      2*(-1))*(var 1*0+var 2*(-1)))*((var 1*0+var 2*(-1))*(var 1*0+var 2*(-1))))) + var 4*((((var
      1*1+var 2*1)*(var 1*1+var 2*1))*((var 1*1+var 2*1)*(var 1*1+var 2*1)))+(((var 1*(-1)+var
      2*(-1))*(var 1*(-1)+var 2*(-1)))*((var 1*(-1)+var 2*(-1))*(var 1*(-1)+var 2*(-1))))+(((var
      1*1+var 2*(-1))*(var 1*1+var 2*(-1)))*((var 1*1+var 2*(-1))*(var 1*1+var 2*(-1))))+(((var
      1*(-1)+var 2*1)*(var 1*(-1)+var 2*1))*((var 1*(-1)+var 2*1)*(var 1*(-1)+var 2*1)))))
    ((2*var 3+4*var 4)*((var 1*var 1+var 2*var 2)*(var 1*var 1+var 2*var 2)) + 4*(4*var 4-var
      3)*(var 1*var 1)*(var 2*var 2)) rfl

theorem sound_residual (r a d : Int) :
    mass r a d - 3*sound a d = r-(2*a+8*d) :=
  poly_eq_of_norm (values [r, a, d])
    (var 0+4*var 1+4*var 2 - 3*(2*var 1+4*var 2))
    (var 0-(2*var 1+8*var 2)) rfl

theorem fourth_residual (a d : Int) :
    sound a d - 3*(4*d) = 2*(a-4*d) :=
  poly_eq_of_norm (values [a, d])
    ((2*var 0+4*var 1) - 3*(4*var 1))
    (2*(var 0-4*var 1)) rfl

theorem sound_speed_iff {r a d : Int} : mass r a d = 3*sound a d ↔ r = 2*a+8*d := by
  refine isub_eq_zero_iff.symm.trans ?_
  rw [sound_residual]
  exact isub_eq_zero_iff

theorem isotropic_weights_iff {a d : Int} : sound a d = 3*(4*d) ↔ a = 4*d := by
  refine isub_eq_zero_iff.symm.trans ?_
  rw [fourth_residual]
  constructor
  · intro h
    exact isub_eq_zero_iff.mp
      (imul_cancel_ne_zero_af (by decide : (2 : Int) ≠ 0) (h.trans (imul_zero 2).symm))
  · intro h
    rw [h, isub_self, imul_zero]

theorem nine_unique_ratios {r a d : Int} (hs : mass r a d = 3*sound a d)
    (hi : sound a d = 3*(4*d)) : a = 4*d ∧ r = 16*d := by
  have ha := isotropic_weights_iff.mp hi
  refine ⟨ha, ?_⟩
  rw [sound_speed_iff.mp hs, ha]
  exact poly_eq_of_norm (values [d]) (2*(4*var 0)+8*var 0) (16*var 0) rfl

theorem nine_mass_sound : nine (fun _ _ => 1) = 36 ∧ 3*nine (fun x _ => sq x) = 36 := by
  decide

theorem nine_second (u v : Int) :
    nine (fun x y => sq (project u v x y)) = 12*(sq u+sq v) :=
  shell_second 16 u v 4 1

theorem nine_fourth (u v : Int) :
    nine (fun x y => fourth (project u v x y)) = 12*sq (sq u+sq v) := by
  unfold nine
  rw [shell_fourth]
  change 12*sq (sq u+sq v) + 0*sq u*sq v = _
  rw [izero_mul, izero_mul, iadd_zero]

theorem nine_sixth_anisotropy :
    nine (fun x y => sixth (x+y)) ≠ 8*nine (fun x _ => sixth x) := by decide

theorem five_mass_sound : five (fun _ _ => 1) = 6 ∧ 3*five (fun x _ => sq x) = 6 := by
  decide

theorem five_second (u v : Int) :
    five (fun x y => sq (project u v x y)) = 2*(sq u+sq v) :=
  shell_second 2 u v 1 0

theorem five_fourth_defect (u v : Int) :
    five (fun x y => fourth (project u v x y)) = 2*sq (sq u+sq v) + (-4)*sq u*sq v :=
  shell_fourth 2 u v 1 0

theorem five_anisotropy :
    five (fun x y => fourth (x+y)) ≠ 4*five (fun x _ => fourth x) := by decide

theorem axial_no_isotropy {a : Int} (ha : 0 < a) :
    ¬ sound a 0 = 3*(4*0) := fun h => pos_ne ha (isotropic_weights_iff.mp h)

/-! ## Low-Mach equilibrium

twiceEq returns twice the polynomial factor multiplying the rest weight.
The D1Q3 moments include the common denominator twelve. On the square
the common denominator is seventy-two.
-/

def twiceEq (z e : Int) := 2+6*z+9*sq z-3*e
def eq1 (u x : Int) := twiceEq (u*x) (sq u)
def eq2 (u v x y : Int) := twiceEq (project u v x y) (sq u + sq v)

theorem eq1_mass (u : Int) :
    line (fun x => eq1 u x) = 12 :=
  poly_eq_of_norm (values [u])
    ((2+6*(var 0*(-1))+9*((var 0*(-1))*(var 0*(-1)))-3*(var 0*var 0)) + 4*((2+6*(var 0*0)+9*((var
      0*0)*(var 0*0))-3*(var 0*var 0))) + ((2+6*(var 0*1)+9*((var 0*1)*(var 0*1))-3*(var 0*var
      0))))
    (12) rfl

theorem eq1_momentum (u : Int) :
    line (fun x => x*eq1 u x) = 12*u :=
  poly_eq_of_norm (values [u])
    ((-1)*(2+6*(var 0*(-1))+9*((var 0*(-1))*(var 0*(-1)))-3*(var 0*var 0)) + 4*(0*(2+6*(var
      0*0)+9*((var 0*0)*(var 0*0))-3*(var 0*var 0))) + (1*(2+6*(var 0*1)+9*((var 0*1)*(var
      0*1))-3*(var 0*var 0))))
    (12*var 0) rfl

theorem eq1_stress (u : Int) :
    line (fun x => x*x*eq1 u x) = 4+12*u*u :=
  poly_eq_of_norm (values [u])
    ((-1)*(-1)*(2+6*(var 0*(-1))+9*((var 0*(-1))*(var 0*(-1)))-3*(var 0*var 0)) +
      4*(0*0*(2+6*(var 0*0)+9*((var 0*0)*(var 0*0))-3*(var 0*var 0))) + (1*1*(2+6*(var
      0*1)+9*((var 0*1)*(var 0*1))-3*(var 0*var 0))))
    (4+12*var 0*var 0) rfl

theorem eq1_third (u : Int) :
    line (fun x => x*x*x*eq1 u x) = 12*u :=
  poly_eq_of_norm (values [u])
    ((-1)*(-1)*(-1)*(2+6*(var 0*(-1))+9*((var 0*(-1))*(var 0*(-1)))-3*(var 0*var 0)) +
      4*(0*0*0*(2+6*(var 0*0)+9*((var 0*0)*(var 0*0))-3*(var 0*var 0))) + (1*1*1*(2+6*(var
      0*1)+9*((var 0*1)*(var 0*1))-3*(var 0*var 0))))
    (12*var 0) rfl

theorem equilibrium_reversal (z e : Int) :
    twiceEq z e - twiceEq (-z) e = 12*z :=
  poly_eq_of_norm (values [z, e])
    ((2+6*var 0+9*(var 0*var 0)-3*var 1)-(2+6*(-var 0)+9*((-var 0)*(-var 0))-3*var 1))
    (12*var 0) rfl

theorem equilibrium_even (z e : Int) :
    twiceEq z e + twiceEq (-z) e = 4+18*sq z-6*e :=
  poly_eq_of_norm (values [z, e])
    ((2+6*var 0+9*(var 0*var 0)-3*var 1)+(2+6*(-var 0)+9*((-var 0)*(-var 0))-3*var 1))
    (4+18*(var 0*var 0)-6*var 1) rfl

theorem eq1_skew_defect (u : Int) :
    line (fun x => x*x*x*eq1 u x) - (12*cube u+12*u) = -(12*cube u) := by
  rw [eq1_third]
  exact poly_eq_of_norm (values [u,cube u]) (12*var 0-(12*var 1+12*var 0)) (-(12*var 1)) rfl

theorem eq1_rest_negative : eq1 1 0 < 0 := by decide

theorem eq1_endpoint_positive (u : Int) : 0 < eq1 u 1 := by
  have e : 2*eq1 u 1 = 1 + 3*sq (2*u+1) :=
    poly_eq_of_norm (values [u])
      (2*(2+6*(var 0*1)+9*((var 0*1)*(var 0*1))-3*(var 0*var 0)))
      (1+3*((2*var 0+1)*(2*var 0+1))) rfl
  apply (pos_factor (by decide : (0 : Int) < 2)).mp
  rw [e]
  exact ilt_add_pos_nonneg (by decide) (imul_nonneg_af (by decide) (isq_nonneg_af _))

theorem eq2_mass (u v : Int) :
    nine (eq2 u v) = 72 :=
  poly_eq_of_norm (values [u, v])
    (16*((2+6*(var 0*0+var 1*0)+9*((var 0*0+var 1*0)*(var 0*0+var 1*0))-3*(var 0*var 0+var 1*var
      1))) + 4*(((2+6*(var 0*1+var 1*0)+9*((var 0*1+var 1*0)*(var 0*1+var 1*0))-3*(var 0*var
      0+var 1*var 1)))+((2+6*(var 0*(-1)+var 1*0)+9*((var 0*(-1)+var 1*0)*(var 0*(-1)+var
      1*0))-3*(var 0*var 0+var 1*var 1)))+((2+6*(var 0*0+var 1*1)+9*((var 0*0+var 1*1)*(var
      0*0+var 1*1))-3*(var 0*var 0+var 1*var 1)))+((2+6*(var 0*0+var 1*(-1))+9*((var 0*0+var
      1*(-1))*(var 0*0+var 1*(-1)))-3*(var 0*var 0+var 1*var 1)))) + 1*(((2+6*(var 0*1+var
      1*1)+9*((var 0*1+var 1*1)*(var 0*1+var 1*1))-3*(var 0*var 0+var 1*var 1)))+((2+6*(var
      0*(-1)+var 1*(-1))+9*((var 0*(-1)+var 1*(-1))*(var 0*(-1)+var 1*(-1)))-3*(var 0*var 0+var
      1*var 1)))+((2+6*(var 0*1+var 1*(-1))+9*((var 0*1+var 1*(-1))*(var 0*1+var 1*(-1)))-3*(var
      0*var 0+var 1*var 1)))+((2+6*(var 0*(-1)+var 1*1)+9*((var 0*(-1)+var 1*1)*(var 0*(-1)+var
      1*1))-3*(var 0*var 0+var 1*var 1)))))
    (72) rfl

theorem eq2_momentum (p q u v : Int) :
    nine (fun x y => project p q x y*eq2 u v x y) = 72*(p*u+q*v) :=
  poly_eq_of_norm (values [p, q, u, v])
    (16*((var 0*0+var 1*0)*(2+6*(var 2*0+var 3*0)+9*((var 2*0+var 3*0)*(var 2*0+var 3*0))-3*(var
      2*var 2+var 3*var 3))) + 4*(((var 0*1+var 1*0)*(2+6*(var 2*1+var 3*0)+9*((var 2*1+var
      3*0)*(var 2*1+var 3*0))-3*(var 2*var 2+var 3*var 3)))+((var 0*(-1)+var 1*0)*(2+6*(var
      2*(-1)+var 3*0)+9*((var 2*(-1)+var 3*0)*(var 2*(-1)+var 3*0))-3*(var 2*var 2+var 3*var
      3)))+((var 0*0+var 1*1)*(2+6*(var 2*0+var 3*1)+9*((var 2*0+var 3*1)*(var 2*0+var
      3*1))-3*(var 2*var 2+var 3*var 3)))+((var 0*0+var 1*(-1))*(2+6*(var 2*0+var 3*(-1))+9*((var
      2*0+var 3*(-1))*(var 2*0+var 3*(-1)))-3*(var 2*var 2+var 3*var 3)))) + 1*(((var 0*1+var
      1*1)*(2+6*(var 2*1+var 3*1)+9*((var 2*1+var 3*1)*(var 2*1+var 3*1))-3*(var 2*var 2+var
      3*var 3)))+((var 0*(-1)+var 1*(-1))*(2+6*(var 2*(-1)+var 3*(-1))+9*((var 2*(-1)+var
      3*(-1))*(var 2*(-1)+var 3*(-1)))-3*(var 2*var 2+var 3*var 3)))+((var 0*1+var
      1*(-1))*(2+6*(var 2*1+var 3*(-1))+9*((var 2*1+var 3*(-1))*(var 2*1+var 3*(-1)))-3*(var
      2*var 2+var 3*var 3)))+((var 0*(-1)+var 1*1)*(2+6*(var 2*(-1)+var 3*1)+9*((var 2*(-1)+var
      3*1)*(var 2*(-1)+var 3*1))-3*(var 2*var 2+var 3*var 3)))))
    (72*(var 0*var 2+var 1*var 3)) rfl

theorem eq2_pressure (p q u v : Int) :
    nine (fun x y => sq (project p q x y)*eq2 u v x y) = 24*(sq p+sq q)+72*sq (p*u+q*v) :=
  poly_eq_of_norm (values [p, q, u, v])
    (16*(((var 0*0+var 1*0)*(var 0*0+var 1*0))*(2+6*(var 2*0+var 3*0)+9*((var 2*0+var 3*0)*(var
      2*0+var 3*0))-3*(var 2*var 2+var 3*var 3))) + 4*((((var 0*1+var 1*0)*(var 0*1+var
      1*0))*(2+6*(var 2*1+var 3*0)+9*((var 2*1+var 3*0)*(var 2*1+var 3*0))-3*(var 2*var 2+var
      3*var 3)))+(((var 0*(-1)+var 1*0)*(var 0*(-1)+var 1*0))*(2+6*(var 2*(-1)+var 3*0)+9*((var
      2*(-1)+var 3*0)*(var 2*(-1)+var 3*0))-3*(var 2*var 2+var 3*var 3)))+(((var 0*0+var
      1*1)*(var 0*0+var 1*1))*(2+6*(var 2*0+var 3*1)+9*((var 2*0+var 3*1)*(var 2*0+var
      3*1))-3*(var 2*var 2+var 3*var 3)))+(((var 0*0+var 1*(-1))*(var 0*0+var 1*(-1)))*(2+6*(var
      2*0+var 3*(-1))+9*((var 2*0+var 3*(-1))*(var 2*0+var 3*(-1)))-3*(var 2*var 2+var 3*var
      3)))) + 1*((((var 0*1+var 1*1)*(var 0*1+var 1*1))*(2+6*(var 2*1+var 3*1)+9*((var 2*1+var
      3*1)*(var 2*1+var 3*1))-3*(var 2*var 2+var 3*var 3)))+(((var 0*(-1)+var 1*(-1))*(var
      0*(-1)+var 1*(-1)))*(2+6*(var 2*(-1)+var 3*(-1))+9*((var 2*(-1)+var 3*(-1))*(var 2*(-1)+var
      3*(-1)))-3*(var 2*var 2+var 3*var 3)))+(((var 0*1+var 1*(-1))*(var 0*1+var
      1*(-1)))*(2+6*(var 2*1+var 3*(-1))+9*((var 2*1+var 3*(-1))*(var 2*1+var 3*(-1)))-3*(var
      2*var 2+var 3*var 3)))+(((var 0*(-1)+var 1*1)*(var 0*(-1)+var 1*1))*(2+6*(var 2*(-1)+var
      3*1)+9*((var 2*(-1)+var 3*1)*(var 2*(-1)+var 3*1))-3*(var 2*var 2+var 3*var 3)))))
    (24*(var 0*var 0+var 1*var 1)+72*((var 0*var 2+var 1*var 3)*(var 0*var 2+var 1*var 3))) rfl

/-! ## Relaxation, viscosity and transport

For τ = a/b the update numerator is collision a b f e with scale a.
At fixed equilibrium e, the error is multiplied by (a−b)/a.
The kinematic viscosity in lattice units is (2a−b)/(6b).
-/

def collision (a b f e : Int) := a*f+b*(e-f)
def viscosity (a b : Int) := 2*a-b

theorem collision_affine (a f b e : Int) :
    collision a b f e = (a-b)*f+b*e :=
  poly_eq_of_norm (values [a, f, b, e])
    (var 0*var 1+var 2*(var 3-var 1))
    ((var 0-var 2)*var 1+var 2*var 3) rfl

theorem collision_fixed (a e b : Int) :
    collision a b e e = a*e :=
  poly_eq_of_norm (values [a, e, b])
    (var 0*var 1+var 2*(var 1-var 1))
    (var 0*var 1) rfl

theorem collision_projection (a f e : Int) :
    collision a a f e = a*e :=
  poly_eq_of_norm (values [a, f, e])
    (var 0*var 1+var 0*(var 2-var 1))
    (var 0*var 2) rfl

theorem collision_reflection (a f e : Int) :
    collision a (2*a) f e = a*(2*e-f) :=
  poly_eq_of_norm (values [a, f, e])
    (var 0*var 1+2*var 0*(var 2-var 1))
    (var 0*(2*var 2-var 1)) rfl

theorem collision_add (a f g b e h : Int) :
    collision a b (f+g) (e+h) = collision a b f e + collision a b g h :=
  poly_eq_of_norm (values [a, f, g, b, e, h])
    (var 0*(var 1+var 2)+var 3*((var 4+var 5)-(var 1+var 2)))
    (var 0*var 1+var 3*(var 4-var 1)+(var 0*var 2+var 3*(var 5-var 2))) rfl

theorem collision_linear (a s f b e : Int) :
    collision a b (s*f) (s*e) = s*collision a b f e :=
  poly_eq_of_norm (values [a, s, f, b, e])
    (var 0*(var 1*var 2)+var 3*(var 1*var 4-var 1*var 2))
    (var 1*(var 0*var 2+var 3*(var 4-var 2))) rfl

theorem collision_residual (a f b e : Int) :
    collision a b f e - a*e = (a-b)*(f-e) :=
  poly_eq_of_norm (values [a, f, b, e])
    (var 0*var 1+var 2*(var 3-var 1)-var 0*var 3)
    ((var 0-var 2)*(var 1-var 3)) rfl

theorem collision_composition (c a f b e d : Int) :
    collision c d (collision a b f e) (a*e) = collision (a*c) (a*d+b*c-b*d) f e :=
  poly_eq_of_norm (values [c, a, f, b, e, d])
    (var 0*(var 1*var 2+var 3*(var 4-var 2))+var 5*(var 1*var 4-(var 1*var 2+var 3*(var 4-var
      2))))
    ((var 1*var 0)*var 2+(var 1*var 5+var 3*var 0-var 3*var 5)*(var 4-var 2)) rfl

theorem collision_dissipation (a f e b : Int) :
    sq (a*(f-e))-sq (collision a b f e-a*e) = b*viscosity a b*sq (f-e) :=
  poly_eq_of_norm (values [a, f, e, b])
    ((var 0*(var 1-var 2))*(var 0*(var 1-var 2))-(var 0*var 1+var 3*(var 2-var 1)-var 0*var
      2)*(var 0*var 1+var 3*(var 2-var 1)-var 0*var 2))
    (var 3*(2*var 0-var 3)*((var 1-var 2)*(var 1-var 2))) rfl

theorem viscosity_units (s a b : Int) :
    viscosity (s*a) (s*b) = s*viscosity a b :=
  poly_eq_of_norm (values [s, a, b])
    (2*(var 0*var 1)-var 0*var 2)
    (var 0*(2*var 1-var 2)) rfl

theorem viscosity_order (a b d c : Int) :
    viscosity a b*(6*d)-viscosity c d*(6*b) = 12*(a*d-c*b) :=
  poly_eq_of_norm (values [a, b, d, c])
    ((2*var 0-var 1)*(6*var 2)-(2*var 3-var 2)*(6*var 1))
    (12*(var 0*var 2-var 3*var 1)) rfl

open Finite

theorem collision_moment {I : Type} (is : List I) (w f e : I → Int) (a b : Int) :
    dot is w (fun i => collision a b (f i) (e i)) = collision a b (dot is w f) (dot is w e) := by
  induction is with
  | nil =>
    change 0 = collision a b 0 0
    unfold collision
    rw [imul_zero, isub_self, imul_zero]
    rfl
  | cons i is ih =>
    change w i*collision a b (f i) (e i) + dot is w (fun j => collision a b (f j) (e j)) =
      collision a b (w i*f i + dot is w f) (w i*e i + dot is w e)
    rw [collision_add, collision_linear, ih]

theorem collision_invariant {I : Type} (is : List I) (w f e : I → Int) (a b : Int)
    (h : dot is w f = dot is w e) :
    dot is w (fun i => collision a b (f i) (e i)) = a*dot is w f := by
  rw [collision_moment, h, collision_fixed]

theorem viscosity_positive_iff {a b : Int} : 0 < viscosity a b ↔ b < 2*a := gap_iff

theorem bgk_decay_iff {a b f e : Int} (hb : 0 < b) (hne : f ≠ e) :
    sq (collision a b f e-a*e) < sq (a*(f-e)) ↔ b < 2*a := by
  refine gap_iff.symm.trans ?_
  rw [collision_dissipation, imul_comm (b*viscosity a b)]
  have hp : 0 < sq (f-e) := isq_pos_of_ne_zero_af (fun h => hne (isub_eq_zero_iff.mp h))
  exact (pos_factor hp).trans ((pos_factor hb).trans viscosity_positive_iff)

theorem viscosity_strict_order {a b c d : Int} :
    viscosity c d*(6*b) < viscosity a b*(6*d) ↔ c*b < a*d := by
  refine gap_iff.symm.trans ?_
  rw [viscosity_order]
  exact (pos_factor (by decide : (0 : Int) < 12)).trans gap_iff

/-- Compare Pr = ν/α for equal diffusivities and for 2α = 3ν. -/
theorem monatomic_bgk_conflict {nu alpha : Int} (hp : 0 < nu) (he : alpha = nu) :
    ¬ 2*alpha = 3*nu := by
  intro h
  rw [he] at h
  have e : 3*nu-2*nu = nu := poly_eq_of_norm (values [nu]) (3*var 0-2*var 0) (var 0) rfl
  rw [← h, isub_self] at e
  exact pos_ne hp e.symm

theorem monatomic_thermal_excess {nu alpha : Int} (hp : 0 < nu) (h : 2*alpha = 3*nu) :
    nu < alpha := by
  apply unscale_lt (by decide : (0 : Int) < 2)
  rw [h, imul_comm 2, imul_comm 3]
  exact scale_lt hp (by decide)

/-! ## Critical constants for the van der Waals gas

The dimensional variables are pressure p, volume v, and t = RT. The
slope and half-curvature numerators have denominators v³(v−b)² and
v⁴(v−b)³, respectively. Eliminate temperature before dividing.
-/

def gas (p v t a b : Int) := (p*sq v+a)*(v-b)-t*sq v
def slope (v t a b : Int) := 2*a*sq (v-b)-t*cube v
def curvature (v t a b : Int) := t*fourth v-3*a*cube (v-b)

theorem critical_elimination (v a b t : Int) :
    v*slope v t a b + curvature v t a b = a*sq (v-b)*(3*b-v) :=
  poly_eq_of_norm (values [v, a, b, t])
    (var 0*(2*var 1*((var 0-var 2)*(var 0-var 2))-var 3*(var 0*var 0*var 0)) + (var 3*((var 0*var
      0)*(var 0*var 0))-3*var 1*((var 0-var 2)*(var 0-var 2)*(var 0-var 2))))
    ((var 1*((var 0-var 2)*(var 0-var 2)))*(3*var 2-var 0)) rfl

theorem critical_temperature_residual (a b t : Int) :
    slope (3*b) t a b = sq b*(8*a-27*b*t) :=
  poly_eq_of_norm (values [a, b, t])
    (2*var 0*((3*var 1-var 1)*(3*var 1-var 1))-var 2*(3*var 1*(3*var 1)*(3*var 1)))
    ((var 1*var 1)*(8*var 0-27*var 1*var 2)) rfl

theorem critical_pressure_residual (p b a t : Int) :
    3*gas p (3*b) t a b - b*(8*a-27*b*t) = 2*b*(27*sq b*p-a) :=
  poly_eq_of_norm (values [p, b, a, t])
    (3*((var 0*(3*var 1*(3*var 1))+var 2)*(3*var 1-var 1)-var 3*(3*var 1*(3*var 1))) - var
      1*(8*var 2-27*var 1*var 3))
    ((2*var 1)*(27*(var 1*var 1)*var 0-var 2)) rfl

theorem critical_ratio_residual (b p t a : Int) :
    27*b*(8*p*(3*b)-3*t) = 24*(27*sq b*p-a)+3*(8*a-27*b*t) :=
  poly_eq_of_norm (values [b, p, t, a])
    (27*var 0*(8*var 1*(3*var 0)-3*var 2))
    (24*(27*(var 0*var 0)*var 1-var 3)+3*(8*var 3-27*var 0*var 2)) rfl

theorem gas_free_volume (p b a t : Int) :
    gas p b t a b = -(t*sq b) :=
  poly_eq_of_norm (values [p, b, a, t])
    ((var 0*(var 1*var 1)+var 2)*(var 1-var 1)-var 3*(var 1*var 1))
    (-(var 3*(var 1*var 1))) rfl

theorem gas_pressure_change (p v a b t q : Int) :
    gas p v t a b - gas q v t a b = sq v*(v-b)*(p-q) :=
  poly_eq_of_norm (values [p, v, a, b, t, q])
    (((var 0*(var 1*var 1)+var 2)*(var 1-var 3)-var 4*(var 1*var 1))-((var 5*(var 1*var 1)+var
      2)*(var 1-var 3)-var 4*(var 1*var 1)))
    (((var 1*var 1)*(var 1-var 3))*(var 0-var 5)) rfl

theorem gas_ideal_departure (p v a b t : Int) :
    gas p v t a b = sq v*(p*v-t)+a*(v-b)-p*b*sq v :=
  poly_eq_of_norm (values [p, v, a, b, t])
    ((var 0*(var 1*var 1)+var 2)*(var 1-var 3)-var 4*(var 1*var 1))
    ((var 1*var 1)*(var 0*var 1-var 4)+var 2*(var 1-var 3)-var 0*var 3*(var 1*var 1)) rfl

theorem critical_volume {v t a b : Int} (ha : 0 < a) (hv : b < v)
    (hs : slope v t a b = 0) (hc : curvature v t a b = 0) : v = 3*b := by
  have h := critical_elimination v a b t
  rw [hs, hc, imul_zero, iadd_zero] at h
  apply Eq.symm
  apply isub_eq_zero_iff.mp
  apply imul_cancel_ne_zero_af (pos_ne (imul_pos_af ha (sq_pos (gap_pos hv))))
  exact h.symm.trans (imul_zero _).symm

theorem critical_temperature {t a b : Int} (hb : 0 < b)
    (hs : slope (3*b) t a b = 0) : 8*a = 27*b*t := by
  rw [critical_temperature_residual] at hs
  exact isub_eq_zero_iff.mp
    (imul_cancel_ne_zero_af (pos_ne (sq_pos hb)) (hs.trans (imul_zero _).symm))

theorem critical_pressure {p t a b : Int} (hb : 0 < b) (ht : 8*a = 27*b*t)
    (hg : gas p (3*b) t a b = 0) : 27*sq b*p = a := by
  have h := critical_pressure_residual p b a t
  rw [hg, ht, isub_self, imul_zero, imul_zero, isub_self] at h
  apply isub_eq_zero_iff.mp
  apply imul_cancel_ne_zero_af (pos_ne (two_pos hb))
  rw [← h, imul_zero]

theorem critical_compressibility {p t a b : Int} (hb : 0 < b)
    (ht : 8*a = 27*b*t) (hp : 27*sq b*p = a) : 8*p*(3*b) = 3*t := by
  have h := critical_ratio_residual b p t a
  rw [hp, ht, isub_self, isub_self, imul_zero, imul_zero, iadd_zero] at h
  apply isub_eq_zero_iff.mp
  apply imul_cancel_ne_zero_af (pos_ne (imul_pos_af (by decide : (0 : Int) < 27) hb))
  rw [h, imul_zero]

/-- Zc = 3/8 follows from the state equation and two stationary conditions. -/
theorem universal_Zc {p v t a b : Int} (ha : 0 < a) (hb : 0 < b) (hv : b < v)
    (he : gas p v t a b = 0) (hs : slope v t a b = 0) (hc : curvature v t a b = 0) :
    8*p*v = 3*t := by
  have eq := critical_volume ha hv hs hc
  rw [eq] at he hs ⊢
  have ht := critical_temperature hb hs
  exact critical_compressibility hb ht (critical_pressure hb ht he)

/-! ## Corresponding states

Use reduced coordinates vᵣ = x/y, pᵣ = p/d and tᵣ = t/d. The cleared
pressure, temperature, and volume scales are a, 8ab, 3b, with common
denominator 27b² on the first two. The dimensional equation below
uses v = 3bx/y directly.
-/

def reduced (x y p t d : Int) := (p*sq x + 3*d*sq y)*(3*x-y) - 8*t*sq x*y
def dimensional (a b x y p t d : Int) :=
  (a*p*sq (3*b*x)+a*(27*sq b*d)*sq y)*(3*b*x-b*y) - 8*a*b*t*sq (3*b*x)*y

theorem dimensional_factor (a b x y p t d : Int) :
    dimensional a b x y p t d = 9*a*cube b*reduced x y p t d :=
  poly_eq_of_norm (values [a, p, b, x, d, y, t])
    ((var 0*var 1*((3*var 2*var 3)*(3*var 2*var 3))+var 0*(27*(var 2*var 2)*var 4)*(var 5*var
      5))*(3*var 2*var 3-var 2*var 5)-8*var 0*var 2*var 6*((3*var 2*var 3)*(3*var 2*var 3))*var
      5)
    ((9*var 0*(var 2*var 2*var 2))*((var 1*(var 3*var 3)+3*var 4*(var 5*var 5))*(3*var 3-var
      5)-8*var 6*(var 3*var 3)*var 5)) rfl

theorem reduced_cubic (x y p t d : Int) :
    reduced x y p t d = 3*p*cube x-(p+8*t)*sq x*y+9*d*x*sq y-3*d*cube y :=
  poly_eq_of_norm (values [p, x, d, y, t])
    (((var 0*(var 1*var 1)+3*var 2*(var 3*var 3))*(3*var 1-var 3)-8*var 4*(var 1*var 1)*var 3))
    (3*var 0*(var 1*var 1*var 1)-(var 0+8*var 4)*(var 1*var 1)*var 3+9*var 2*var 1*(var 3*var
      3)-3*var 2*(var 3*var 3*var 3)) rfl

theorem reduced_thermal_gap (x y p t d u : Int) :
    reduced x y p t d - reduced x y p u d = 8*sq x*y*(u-t) :=
  poly_eq_of_norm (values [p, x, d, y, t, u])
    (((var 0*(var 1*var 1)+3*var 2*(var 3*var 3))*(3*var 1-var 3)-8*var 4*(var 1*var 1)*var
      3)-((var 0*(var 1*var 1)+3*var 2*(var 3*var 3))*(3*var 1-var 3)-8*var 5*(var 1*var 1)*var
      3))
    ((8*(var 1*var 1)*var 3)*(var 5-var 4)) rfl

theorem reduced_pressure_gap (x y p t d q : Int) :
    reduced x y p t d - reduced x y q t d = sq x*(3*x-y)*(p-q) :=
  poly_eq_of_norm (values [p, x, d, y, t, q])
    (((var 0*(var 1*var 1)+3*var 2*(var 3*var 3))*(3*var 1-var 3)-8*var 4*(var 1*var 1)*var
      3)-((var 5*(var 1*var 1)+3*var 2*(var 3*var 3))*(3*var 1-var 3)-8*var 4*(var 1*var 1)*var
      3))
    (((var 1*var 1)*(3*var 1-var 3))*(var 0-var 5)) rfl

theorem critical_isochore (y p t d : Int) :
    reduced y y p t d = 2*cube y*(p+3*d-4*t) :=
  poly_eq_of_norm (values [p, y, d, t])
    (((var 0*(var 1*var 1)+3*var 2*(var 1*var 1))*(3*var 1-var 1)-8*var 3*(var 1*var 1)*var 1))
    ((2*(var 1*var 1*var 1))*(var 0+3*var 2-4*var 3)) rfl

theorem critical_isotherm (x y d : Int) :
    reduced x y d d d = 3*d*cube (x-y) :=
  poly_eq_of_norm (values [d, x, y])
    (((var 0*(var 1*var 1)+3*var 0*(var 2*var 2))*(3*var 1-var 2)-8*var 0*(var 1*var 1)*var 2))
    (3*var 0*((var 1-var 2)*(var 1-var 2)*(var 1-var 2))) rfl

theorem critical_pressure_defect (x y d p : Int) :
    sq x*(3*x-y)*(d-p) = 3*d*cube (x-y) - reduced x y p d d :=
  poly_eq_of_norm (values [x, y, d, p])
    (((var 0*var 0)*(3*var 0-var 1))*(var 2-var 3))
    (3*var 2*((var 0-var 1)*(var 0-var 1)*(var 0-var 1))-((var 3*(var 0*var 0)+3*var 2*(var 1*var
      1))*(3*var 0-var 1)-8*var 2*(var 0*var 0)*var 1)) rfl

theorem corresponding_states {a b x y p t d : Int} (ha : 0 < a) (hb : 0 < b) :
    dimensional a b x y p t d = 0 ↔
      (p*sq x+3*d*sq y)*(3*x-y) = 8*t*sq x*y := by
  rw [dimensional_factor]
  have hn := pos_ne (imul_pos_af (imul_pos_af (by decide : (0 : Int) < 9) ha)
    (cube_pos_iff.mpr hb))
  constructor
  · intro h
    exact isub_eq_zero_iff.mp (imul_cancel_ne_zero_af hn (h.trans (imul_zero _).symm))
  · intro he
    unfold reduced
    rw [he, isub_self, imul_zero]

theorem reduced_pressure_unique {x y p q t d : Int} (hx : 0 < x) (hv : y < 3*x)
    (hp : reduced x y p t d = 0) (hq : reduced x y q t d = 0) : p = q := by
  have h := reduced_pressure_gap x y p t d q
  rw [hp, hq, isub_self] at h
  exact isub_eq_zero_iff.mp (imul_cancel_ne_zero_af
    (pos_ne (imul_pos_af (sq_pos hx) (gap_pos hv))) (h.symm.trans (imul_zero _).symm))

theorem reduced_pressure_thermal {x y p q t u d : Int} (hx : 0 < x) (hy : 0 < y)
    (hv : y < 3*x) (hp : reduced x y p t d = 0) (hq : reduced x y q u d = 0) :
    q < p ↔ u < t := by
  have h := reduced_pressure_gap x y p t d q
  have g := reduced_thermal_gap x y q t d u
  rw [hp] at h
  rw [hq, Int.sub_eq_add_neg, show -(0 : Int) = 0 from rfl, iadd_zero] at g
  have e : sq x*(3*x-y)*(p-q) = 8*sq x*y*(t-u) := by
    rw [← h, Int.sub_eq_add_neg, izero_add]
    have t1 : -(u-t) = t-u := by
      rw [Int.sub_eq_add_neg, ineg_add, ineg_neg, iadd_comm]
      rfl
    rw [show reduced x y q t d = 8*sq x*y*(u-t) from g, ← imul_neg, t1]
  refine gap_iff.symm.trans ?_
  refine (pos_factor (imul_pos_af (sq_pos hx) (gap_pos hv))).symm.trans ?_
  rw [e]
  exact (pos_factor (imul_pos_af (imul_pos_af (by decide) (sq_pos hx)) hy)).trans gap_iff

theorem critical_isotherm_below {x y p d : Int} (hx : 0 < x) (hv : y < 3*x)
    (hd : 0 < d) (he : reduced x y p d d = 0) : p < d ↔ y < x := by
  refine gap_iff.symm.trans ?_
  refine (pos_factor (imul_pos_af (sq_pos hx) (gap_pos hv))).symm.trans ?_
  rw [critical_pressure_defect, he, Int.sub_eq_add_neg]
  change 0 < 3*d*cube (x-y) + 0 ↔ _
  rw [iadd_zero]
  exact (pos_factor (three_pos hd)).trans (cube_pos_iff.trans gap_iff)

theorem critical_isotherm_unique {x y d : Int} (hd : 0 < d)
    (he : reduced x y d d d = 0) : x = y := by
  rw [critical_isotherm] at he
  have h := imul_cancel_ne_zero_af (pos_ne (three_pos hd)) (he.trans (imul_zero _).symm)
  by_cases e : x = y
  · exact e
  · have hn : x-y ≠ 0 := fun z => e (isub_eq_zero_iff.mp z)
    exact False.elim (hn (imul_cancel_ne_zero_af (pos_ne (isq_pos_of_ne_zero_af hn))
      (h.trans (imul_zero _).symm)))

/-! ## Mechanical stability and the spinodal

Compare pressures by taking a secant before specializing the two volume
arguments to the same value. The resulting slope has the sign of spin.
An increasing isotherm violates positive compressibility.
-/

def pNum (x y t d : Int) := 8*t*sq x*y - 3*d*sq y*(3*x-y)
def pDen (x y : Int) := sq x*(3*x-y)
def chord (z x y t d : Int) :=
  3*d*sq y*(z+x)*(3*z-y)*(3*x-y) - 24*t*y*sq z*sq x
def spin (x y t d : Int) := d*y*sq (3*x-y)-4*t*cube x
def spinT (x y : Int) := y*sq (3*x-y)
def spinP (x y : Int) := 4*sq y*(3*x-2*y)
def spinDen (x : Int) := 4*cube x

theorem reduced_pressure_form (x y p t d : Int) :
    reduced x y p t d = pDen x y*p - pNum x y t d :=
  poly_eq_of_norm (values [p, x, d, y, t])
    (((var 0*(var 1*var 1)+3*var 2*(var 3*var 3))*(3*var 1-var 3)-8*var 4*(var 1*var 1)*var 3))
    (((var 1*var 1)*(3*var 1-var 3))*var 0-(8*var 4*(var 1*var 1)*var 3-3*var 2*(var 3*var
      3)*(3*var 1-var 3))) rfl

theorem pressure_secant (z y t d x : Int) :
    pNum z y t d*pDen x y - pNum x y t d*pDen z y = (z-x)*chord z x y t d :=
  poly_eq_of_norm (values [t, z, y, d, x])
    ((8*var 0*(var 1*var 1)*var 2-3*var 3*(var 2*var 2)*(3*var 1-var 2))*((var 4*var 4)*(3*var
      4-var 2))-(8*var 0*(var 4*var 4)*var 2-3*var 3*(var 2*var 2)*(3*var 4-var 2))*((var 1*var
      1)*(3*var 1-var 2)))
    ((var 1-var 4)*(3*var 3*(var 2*var 2)*(var 1+var 4)*(3*var 1-var 2)*(3*var 4-var 2)-24*var
      0*var 2*(var 1*var 1)*(var 4*var 4))) rfl

theorem chord_exchange (z x y t d : Int) :
    chord z x y t d = chord x z y t d :=
  poly_eq_of_norm (values [d, y, z, x, t])
    ((3*var 0*(var 1*var 1)*(var 2+var 3)*(3*var 2-var 1)*(3*var 3-var 1)-24*var 4*var 1*(var
      2*var 2)*(var 3*var 3)))
    ((3*var 0*(var 1*var 1)*(var 3+var 2)*(3*var 3-var 1)*(3*var 2-var 1)-24*var 4*var 1*(var
      3*var 3)*(var 2*var 2))) rfl

theorem tangent_factor (x y t d : Int) :
    chord x x y t d = 6*x*y*spin x y t d :=
  poly_eq_of_norm (values [d, y, x, t])
    ((3*var 0*(var 1*var 1)*(var 2+var 2)*(3*var 2-var 1)*(3*var 2-var 1)-24*var 3*var 1*(var
      2*var 2)*(var 2*var 2)))
    (6*var 2*var 1*(var 0*var 1*((3*var 2-var 1)*(3*var 2-var 1))-4*var 3*(var 2*var 2*var 2)))
      rfl

theorem chord_departure (z x y t d : Int) :
    chord z x y t d - chord x x y t d = (z-x)*(3*d*sq y*(3*x-y)*(3*z+6*x-y)-24*t*y*sq x*(z+x)) :=
  poly_eq_of_norm (values [d, y, z, x, t])
    ((3*var 0*(var 1*var 1)*(var 2+var 3)*(3*var 2-var 1)*(3*var 3-var 1)-24*var 4*var 1*(var
      2*var 2)*(var 3*var 3))-(3*var 0*(var 1*var 1)*(var 3+var 3)*(3*var 3-var 1)*(3*var 3-var
      1)-24*var 4*var 1*(var 3*var 3)*(var 3*var 3)))
    ((var 2-var 3)*(3*var 0*(var 1*var 1)*(3*var 3-var 1)*(3*var 2+6*var 3-var 1)-24*var 4*var
      1*(var 3*var 3)*(var 2+var 3))) rfl

theorem spinodal_equation (x y t d : Int) :
    spin x y t d = d*spinT x y-t*spinDen x :=
  poly_eq_of_norm (values [d, y, x, t])
    ((var 0*var 1*((3*var 2-var 1)*(3*var 2-var 1))-4*var 3*(var 2*var 2*var 2)))
    (var 0*(var 1*((3*var 2-var 1)*(3*var 2-var 1)))-var 3*(4*(var 2*var 2*var 2))) rfl

theorem spinodal_pressure (x y t d : Int) :
    pNum x y t d*spinDen x - pDen x y*(d*spinP x y) = -(8*sq x*y)*spin x y t d :=
  poly_eq_of_norm (values [t, x, y, d])
    ((8*var 0*(var 1*var 1)*var 2-3*var 3*(var 2*var 2)*(3*var 1-var 2))*(4*(var 1*var 1*var
      1))-((var 1*var 1)*(3*var 1-var 2))*(var 3*(4*(var 2*var 2)*(3*var 1-2*var 2))))
    (-(8*(var 1*var 1)*var 2)*(var 3*var 2*((3*var 1-var 2)*(3*var 1-var 2))-4*var 0*(var 1*var
      1*var 1))) rfl

theorem spinodal_T_gap (x y : Int) :
    spinDen x-spinT x y = (4*x-y)*sq (x-y) :=
  poly_eq_of_norm (values [x, y])
    ((4*(var 0*var 0*var 0))-(var 1*((3*var 0-var 1)*(3*var 0-var 1))))
    ((4*var 0-var 1)*((var 0-var 1)*(var 0-var 1))) rfl

theorem spinodal_P_gap (x y : Int) :
    spinDen x-spinP x y = 4*(x+2*y)*sq (x-y) :=
  poly_eq_of_norm (values [x, y])
    ((4*(var 0*var 0*var 0))-(4*(var 1*var 1)*(3*var 0-2*var 1)))
    ((4*(var 0+2*var 1))*((var 0-var 1)*(var 0-var 1))) rfl

theorem spinodal_PT_gap (x y : Int) :
    spinT x y-spinP x y = 9*y*sq (x-y) :=
  poly_eq_of_norm (values [y, x])
    ((var 0*((3*var 1-var 0)*(3*var 1-var 0)))-(4*(var 0*var 0)*(3*var 1-2*var 0)))
    ((9*var 0)*((var 1-var 0)*(var 1-var 0))) rfl

theorem spinodal_temperature_shift (x y t d u : Int) :
    spin x y t d-spin x y u d = spinDen x*(u-t) :=
  poly_eq_of_norm (values [d, y, x, t, u])
    ((var 0*var 1*((3*var 2-var 1)*(3*var 2-var 1))-4*var 3*(var 2*var 2*var 2))-(var 0*var
      1*((3*var 2-var 1)*(3*var 2-var 1))-4*var 4*(var 2*var 2*var 2)))
    ((4*(var 2*var 2*var 2))*(var 4-var 3)) rfl

theorem above_critical_margin (x y t d : Int) :
    0-spin x y t d = d*(4*x-y)*sq (x-y) + spinDen x*(t-d) :=
  poly_eq_of_norm (values [d, y, x, t])
    (0-(var 0*var 1*((3*var 2-var 1)*(3*var 2-var 1))-4*var 3*(var 2*var 2*var 2)))
    (var 0*(4*var 2-var 1)*((var 2-var 1)*(var 2-var 1)) + (4*(var 2*var 2*var 2))*(var 3-var 0))
      rfl

theorem critical_slope (x y d : Int) :
    spin x y d d = -(d*(4*x-y))*sq (x-y) :=
  poly_eq_of_norm (values [d, y, x])
    ((var 0*var 1*((3*var 2-var 1)*(3*var 2-var 1))-4*var 0*(var 2*var 2*var 2)))
    (-(var 0*(4*var 2-var 1))*((var 2-var 1)*(var 2-var 1))) rfl

theorem critical_isochore_spin (y t d : Int) :
    spin y y t d = spinDen y*(d-t) :=
  poly_eq_of_norm (values [d, y, t])
    ((var 0*var 1*((3*var 1-var 1)*(3*var 1-var 1))-4*var 2*(var 1*var 1*var 1)))
    ((4*(var 1*var 1*var 1))*(var 0-var 2)) rfl

theorem pressure_den_positive {x y : Int} (hx : 0 < x) (hv : y < 3*x) :
    0 < pDen x y := imul_pos_af (sq_pos hx) (gap_pos hv)

theorem increasing_secant_iff {x z y t d : Int} (hz : x < z) :
    pNum x y t d*pDen z y < pNum z y t d*pDen x y ↔ 0 < chord z x y t d := by
  refine gap_iff.symm.trans ?_
  rw [pressure_secant]
  exact pos_factor (gap_pos hz)

theorem equal_pressure_chord {x z y t d p : Int} (hne : z ≠ x)
    (hx : reduced x y p t d = 0) (hz : reduced z y p t d = 0) :
    chord z x y t d = 0 := by
  rw [reduced_pressure_form] at hx hz
  have h := pressure_secant z y t d x
  rw [← isub_eq_zero_iff.mp hz, ← isub_eq_zero_iff.mp hx, imul_assoc, imul_assoc,
      imul_comm p, imul_comm p, ← imul_assoc, ← imul_assoc, imul_comm (pDen z y),
      isub_self] at h
  apply imul_cancel_ne_zero_af (k := z-x) (fun e => hne (isub_eq_zero_iff.mp e))
  exact h.symm.trans (imul_zero _).symm

theorem spinodal_temperature {x y t d : Int} :
    spin x y t d = 0 ↔ d*spinT x y = t*spinDen x := by
  rw [spinodal_equation]
  exact isub_eq_zero_iff

theorem spinodal_locus {x y : Int} :
    spin x y (spinT x y) (spinDen x) = 0 ∧
    reduced x y (spinP x y) (spinT x y) (spinDen x) = 0 := by
  have h : spin x y (spinT x y) (spinDen x) = 0 :=
    spinodal_temperature.mpr (imul_comm _ _)
  refine ⟨h, ?_⟩
  rw [reduced_pressure_form]
  unfold pNum pDen spinP spinT spinDen sq cube
  exact poly_eq_of_norm (values [x,y])
    ((var 0*var 0)*(3*var 0-var 1)*(4*(var 1*var 1)*(3*var 0-2*var 1))-
      (8*(var 1*((3*var 0-var 1)*(3*var 0-var 1)))*(var 0*var 0)*var 1-
        3*(4*(var 0*var 0*var 0))*(var 1*var 1)*(3*var 0-var 1))) 0 rfl

theorem instability_iff {x y t d : Int} (hx : 0 < x) (hy : 0 < y) :
    0 < chord x x y t d ↔ t*spinDen x < d*spinT x y := by
  rw [tangent_factor, spinodal_equation]
  exact (pos_factor (imul_pos_af (imul_pos_af (by decide) hx) hy)).trans gap_iff

theorem spinodal_two_thirds :
    spinT 2 3 = 27 ∧ spinDen 2 = 32 ∧ spinP 2 3 = 0 ∧
    reduced 2 3 0 27 32 = 0 ∧ chord 2 2 3 27 32 = 0 := by decide

theorem two_thirds_unstable {t d : Int} (h : t*32 < d*27) :
    ¬ chord 2 2 3 t d ≤ 0 :=
  exclude_le ((instability_iff (by decide : (0 : Int) < 2) (by decide : (0 : Int) < 3)).mpr h)

theorem spinodal_temperature_bound {x y : Int} (hv : y < 4*x) :
    spinT x y ≤ spinDen x := by
  apply ile_of_sub_nonneg
  rw [spinodal_T_gap]
  exact imul_nonneg_af (pos_nonneg (gap_pos hv)) (isq_nonneg_af _)

theorem spinodal_pressure_bound {x y : Int} (hx : 0 < x) (hy : 0 < y) :
    spinP x y ≤ spinDen x := by
  apply ile_of_sub_nonneg
  rw [spinodal_P_gap]
  exact imul_nonneg_af (pos_nonneg (imul_pos_af (by decide) (add_pos hx (two_pos hy))))
    (isq_nonneg_af _)

theorem spinodal_pressure_sign {x y : Int} (hy : 0 < y) :
    0 < spinP x y ↔ 2*y < 3*x :=
  (pos_factor (imul_pos_af (by decide) (sq_pos hy))).trans gap_iff

theorem spinodal_PT_strict {x y : Int} (hy : 0 < y) (hne : x ≠ y) :
    spinP x y < spinT x y := by
  apply lt_of_gap
  rw [spinodal_PT_gap]
  exact imul_pos_af (imul_pos_af (by decide) hy)
    (isq_pos_of_ne_zero_af (fun h => hne (isub_eq_zero_iff.mp h)))

theorem supercritical_stable {x y t d : Int} (hx : 0 < x) (hv : y < 4*x)
    (hd : 0 < d) (ht : d < t) : spin x y t d < 0 := by
  apply lt_of_gap
  rw [above_critical_margin]
  exact ilt_add_nonneg_pos
    (imul_nonneg_af (pos_nonneg (imul_pos_af hd (gap_pos hv))) (isq_nonneg_af _))
    (imul_pos_af (imul_pos_af (by decide) (cube_pos_iff.mpr hx)) (gap_pos ht))

/-! ## Hard spheres

Use packing fraction η = x/y. The Carnahan–Starling numerator and
both Percus–Yevick routes share denominator (y−x)³. The contact
numerator has denominator 2(y−x)³. The excess Helmholtz energy per
particle and excess chemical potential are in thermal units.
-/

def cs (x y : Int) := cube y+x*sq y+sq x*y-cube x
def free (x y : Int) := cube (y-x)
def pyC (x y : Int) := cube y+x*sq y+sq x*y
def pyV (x y : Int) := (sq y+2*x*y+3*x*x)*(y-x)
def contact (x y : Int) := (2*y-x)*sq y
def energy (x y : Int) := x*(4*y-3*x)
def chemical (x y : Int) := 8*x*sq y-9*sq x*y+3*cube x
def stiffness (x y : Int) :=
  fourth y + 4*x*cube y + 4*x*x*y*y - 4*x*x*x*y + x*x*x*x

theorem carnahan_starling (x y : Int) :
    2*pyC x y + pyV x y = 3*cs x y :=
  poly_eq_of_norm (values [y, x])
    (2*(var 0*var 0*var 0+var 1*(var 0*var 0)+var 1*var 1*var 0) + ((var 0*var 0+2*var 1*var
      0+3*var 1*var 1)*(var 0-var 1)))
    (3*(var 0*var 0*var 0+var 1*(var 0*var 0)+var 1*var 1*var 0-var 1*var 1*var 1)) rfl

theorem route_width (x y : Int) :
    pyC x y - pyV x y = 3*cube x :=
  poly_eq_of_norm (values [y, x])
    ((var 0*var 0*var 0+var 1*(var 0*var 0)+var 1*var 1*var 0)-((var 0*var 0+2*var 1*var 0+3*var
      1*var 1)*(var 0-var 1)))
    (3*(var 1*var 1*var 1)) rfl

theorem compressibility_excess (x y : Int) :
    pyC x y - cs x y = cube x :=
  poly_eq_of_norm (values [y, x])
    ((var 0*var 0*var 0+var 1*(var 0*var 0)+var 1*var 1*var 0)-(var 0*var 0*var 0+var 1*(var
      0*var 0)+var 1*var 1*var 0-var 1*var 1*var 1))
    (var 1*var 1*var 1) rfl

theorem virial_deficit (x y : Int) :
    cs x y - pyV x y = 2*cube x :=
  poly_eq_of_norm (values [y, x])
    ((var 0*var 0*var 0+var 1*(var 0*var 0)+var 1*var 1*var 0-var 1*var 1*var 1)-((var 0*var
      0+2*var 1*var 0+3*var 1*var 1)*(var 0-var 1)))
    (2*(var 1*var 1*var 1)) rfl

theorem mixed_route_bias (a x y b : Int) :
    a*pyC x y + (b-a)*pyV x y - b*cs x y = (3*a-2*b)*cube x :=
  poly_eq_of_norm (values [a, y, x, b])
    (var 0*(var 1*var 1*var 1+var 2*(var 1*var 1)+var 2*var 2*var 1)+(var 3-var 0)*((var 1*var
      1+2*var 2*var 1+3*var 2*var 2)*(var 1-var 2))-var 3*(var 1*var 1*var 1+var 2*(var 1*var
      1)+var 2*var 2*var 1-var 2*var 2*var 2))
    ((3*var 0-2*var 3)*(var 2*var 2*var 2)) rfl

theorem cs_pressure_excess (x y : Int) :
    cs x y - free x y = 2*x*y*(2*y-x) :=
  poly_eq_of_norm (values [y, x])
    ((var 0*var 0*var 0+var 1*(var 0*var 0)+var 1*var 1*var 0-var 1*var 1*var 1)-((var 0-var
      1)*(var 0-var 1)*(var 0-var 1)))
    (2*var 1*var 0*(2*var 0-var 1)) rfl

theorem py_virial_contact (x y : Int) :
    pyV x y - free x y = 2*x*(2*y+x)*(y-x) :=
  poly_eq_of_norm (values [y, x])
    (((var 0*var 0+2*var 1*var 0+3*var 1*var 1)*(var 0-var 1))-((var 0-var 1)*(var 0-var 1)*(var
      0-var 1)))
    (2*var 1*(2*var 0+var 1)*(var 0-var 1)) rfl

theorem contact_difference (x y : Int) :
    contact x y - (2*y+x)*y*(y-x) = sq x*y :=
  poly_eq_of_norm (values [y, x])
    ((2*var 0-var 1)*(var 0*var 0)-(2*var 0+var 1)*var 0*(var 0-var 1))
    ((var 1*var 1)*var 0) rfl

theorem contact_excess (x y : Int) :
    contact x y - 2*free x y = x*(5*sq (y-x)+4*x*(y-x)+sq x) :=
  poly_eq_of_norm (values [y, x])
    ((2*var 0-var 1)*(var 0*var 0)-2*((var 0-var 1)*(var 0-var 1)*(var 0-var 1)))
    (var 1*(5*((var 0-var 1)*(var 0-var 1))+4*var 1*(var 0-var 1)+(var 1*var 1))) rfl

theorem contact_virial (y x : Int) :
    y*(cs x y - free x y) = 2*x*contact x y :=
  poly_eq_of_norm (values [y, x])
    (var 0*((var 0*var 0*var 0+var 1*(var 0*var 0)+var 1*var 1*var 0-var 1*var 1*var 1)-((var
      0-var 1)*(var 0-var 1)*(var 0-var 1))))
    (2*var 1*((2*var 0-var 1)*(var 0*var 0))) rfl

theorem chemical_potential (x y : Int) :
    chemical x y = energy x y*(y-x) + (cs x y-free x y) :=
  poly_eq_of_norm (values [x, y])
    (8*var 0*(var 1*var 1)-9*(var 0*var 0)*var 1+3*(var 0*var 0*var 0))
    ((var 0*(4*var 1-3*var 0)*(var 1-var 0)) + ((var 1*var 1*var 1+var 0*(var 1*var 1)+var 0*var
      0*var 1-var 0*var 0*var 0)-((var 1-var 0)*(var 1-var 0)*(var 1-var 0)))) rfl

theorem energy_derivative (x y : Int) :
    x*((4*y-6*x)*(y-x)+2*energy x y) = cs x y - free x y :=
  poly_eq_of_norm (values [x, y])
    (var 0*((4*var 1-6*var 0)*(var 1-var 0)+2*(var 0*(4*var 1-3*var 0))))
    ((var 1*var 1*var 1+var 0*(var 1*var 1)+var 0*var 0*var 1-var 0*var 0*var 0)-((var 1-var
      0)*(var 1-var 0)*(var 1-var 0))) rfl

theorem cs_derivative (y x : Int) :
    (sq y+2*x*y-3*sq x)*(y-x)+3*cs x y = 2*y*(2*sq y+2*x*y-sq x) :=
  poly_eq_of_norm (values [y, x])
    (((var 0*var 0)+2*var 1*var 0-3*(var 1*var 1))*(var 0-var 1)+3*(var 0*var 0*var 0+var 1*(var
      0*var 0)+var 1*var 1*var 0-var 1*var 1*var 1))
    (2*var 0*(2*(var 0*var 0)+2*var 1*var 0-var 1*var 1)) rfl

theorem stiffness_decomposition (x y : Int) :
    stiffness x y = cs x y*(y-x)+2*x*y*(2*sq y+2*x*y-sq x) :=
  poly_eq_of_norm (values [y, x])
    (((var 0*var 0)*(var 0*var 0)+4*var 1*(var 0*var 0*var 0)+4*var 1*var 1*var 0*var 0-4*var
      1*var 1*var 1*var 0+var 1*var 1*var 1*var 1))
    ((var 0*var 0*var 0+var 1*(var 0*var 0)+var 1*var 1*var 0-var 1*var 1*var 1)*(var 0-var
      1)+2*var 1*var 0*(2*(var 0*var 0)+2*var 1*var 0-var 1*var 1)) rfl

theorem gibbs_duhem (x y : Int) :
    stiffness x y - fourth (y-x) = x*((8*sq y-18*x*y+9*sq x)*(y-x)+3*chemical x y) :=
  poly_eq_of_norm (values [y, x])
    (((var 0*var 0)*(var 0*var 0)+4*var 1*(var 0*var 0*var 0)+4*var 1*var 1*var 0*var 0-4*var
      1*var 1*var 1*var 0+var 1*var 1*var 1*var 1)-((var 0-var 1)*(var 0-var 1))*((var 0-var
      1)*(var 0-var 1)))
    (var 1*((8*(var 0*var 0)-18*var 1*var 0+9*(var 1*var 1))*(var 0-var 1)+3*(8*var 1*(var 0*var
      0)-9*(var 1*var 1)*var 0+3*(var 1*var 1*var 1)))) rfl

theorem stiffness_excess (x y : Int) :
    stiffness x y - fourth (y-x) = 2*x*y*y*(4*y-x) :=
  poly_eq_of_norm (values [y, x])
    (((var 0*var 0)*(var 0*var 0)+4*var 1*(var 0*var 0*var 0)+4*var 1*var 1*var 0*var 0-4*var
      1*var 1*var 1*var 0+var 1*var 1*var 1*var 1)-((var 0-var 1)*(var 0-var 1))*((var 0-var
      1)*(var 0-var 1)))
    (2*var 1*var 0*var 0*(4*var 0-var 1)) rfl

theorem cs_close_packing (x : Int) :
    cs x x = 2*cube x :=
  poly_eq_of_norm (values [x])
    ((var 0*var 0*var 0+var 0*(var 0*var 0)+var 0*var 0*var 0-var 0*var 0*var 0))
    (2*(var 0*var 0*var 0)) rfl

theorem cs_monotone_gap (x y z : Int) :
    cs x y*free z y - cs z y*free x y = (x-z)*2*y*(2*fourth y-(x+z)*cube
      y-3*x*z*y*y+2*x*z*y*(x+z)-x*x*z*z) :=
  poly_eq_of_norm (values [y, x, z])
    ((var 0*var 0*var 0+var 1*(var 0*var 0)+var 1*var 1*var 0-var 1*var 1*var 1)*((var 0-var
      2)*(var 0-var 2)*(var 0-var 2))-(var 0*var 0*var 0+var 2*(var 0*var 0)+var 2*var 2*var
      0-var 2*var 2*var 2)*((var 0-var 1)*(var 0-var 1)*(var 0-var 1)))
    ((var 1-var 2)*2*var 0*(2*((var 0*var 0)*(var 0*var 0))-(var 1+var 2)*(var 0*var 0*var
      0)-3*var 1*var 2*var 0*var 0+2*var 1*var 2*var 0*(var 1+var 2)-var 1*var 1*var 2*var 2))
      rfl

theorem mixing_unique {a b x y : Int} (hx : 0 < x)
    (h : a*pyC x y+(b-a)*pyV x y = b*cs x y) : 3*a = 2*b := by
  have e := isub_eq_zero_iff.mpr h
  rw [mixed_route_bias, imul_comm] at e
  exact isub_eq_zero_iff.mp
    (imul_cancel_ne_zero_af (pos_ne (cube_pos_iff.mpr hx)) (e.trans (imul_zero _).symm))

theorem route_bracketing {x y : Int} (hx : 0 < x) :
    pyV x y < cs x y ∧ cs x y < pyC x y := by
  constructor
  · apply lt_of_gap
    rw [virial_deficit]
    exact two_pos (cube_pos_iff.mpr hx)
  · apply lt_of_gap
    rw [compressibility_excess]
    exact cube_pos_iff.mpr hx

theorem contact_enhancement {x y : Int} (hx : 0 < x) (hy : x < y) :
    2*free x y < contact x y := by
  apply lt_of_gap
  rw [contact_excess]
  have hz := gap_pos hy
  exact imul_pos_af hx (add_pos (add_pos (imul_pos_af (by decide) (sq_pos hz))
    (imul_pos_af (imul_pos_af (by decide) hx) hz)) (sq_pos hx))

theorem cs_above_ideal {x y : Int} (hx : 0 < x) (hy : x < y) : free x y < cs x y := by
  apply lt_of_gap
  rw [cs_pressure_excess]
  have h := lift_pos hx hy
  have t : 2*y-x = y+(y-x) := by rw [itwo_mul, Int.sub_eq_add_neg, iadd_assoc]; rfl
  rw [t]
  exact imul_pos_af (imul_pos_af (two_pos hx) h) (add_pos h (gap_pos hy))

theorem cs_mechanical_stability {x y : Int} (hx : 0 < x) (hy : x < y) :
    0 < stiffness x y := by
  have h := lift_pos hx hy
  have hcs := lift_pos (cube_pos_iff.mpr (gap_pos hy)) (cs_above_ideal hx hy)
  have he : 2*sq y+2*x*y-sq x = sq y + (y+x)*(y-x)+2*x*y :=
    poly_eq_of_norm (values [x,y]) (2*(var 1*var 1)+2*var 0*var 1-var 0*var 0)
      (var 1*var 1+(var 1+var 0)*(var 1-var 0)+2*var 0*var 1) rfl
  rw [stiffness_decomposition, he]
  exact add_pos (imul_pos_af hcs (gap_pos hy))
    (imul_pos_af (imul_pos_af (two_pos hx) h)
      (add_pos (add_pos (sq_pos h) (imul_pos_af (add_pos h hx) (gap_pos hy)))
        (imul_pos_af (two_pos hx) h)))

/-! ## Virial expansion with an exact remainder

The coefficient at η^(n−1) for n ≥ 2 is virial n. The prefix of length
m includes the ideal constant and m nonconstant terms. The remaining
numerator is η^(m+1) times a quadratic polynomial. No convergence
assumption enters the finite identity.
-/

def virial (n : Int) := (n-1)*(n+2)

def tailNum (n x : Int) :=
  virial (n+2) - (2*n*n+8*n+2)*x + n*(n+3)*sq x

def monomial (x : Int) : Nat → Int
  | 0 => 1
  | n+1 => x*monomial x n

def prefixZ (x : Int) : Nat → Int
  | 0 => 1
  | n+1 => prefixZ x n + virial (Int.ofNat n+2)*monomial x (n+1)

theorem virial_shift (n : Int) :
    virial n = sq n+n-2 :=
  poly_eq_of_norm (values [n])
    (((var 0-1)*(var 0+2)))
    (var 0*var 0+var 0-2) rfl

theorem virial_increment (n : Int) :
    virial (n+1)-virial n = 2*(n+1) :=
  poly_eq_of_norm (values [n])
    ((var 0+1-1)*(var 0+1+2)-((var 0-1)*(var 0+2)))
    (2*(var 0+1)) rfl

theorem virial_second (n : Int) :
    virial (n+2)-2*virial (n+1)+virial n = 2 :=
  poly_eq_of_norm (values [n])
    ((var 0+2-1)*(var 0+2+2)-2*((var 0+1-1)*(var 0+1+2))+((var 0-1)*(var 0+2)))
    (2) rfl

theorem virial_recurrence (n : Int) :
    virial (n+3) = 3*virial (n+2)-3*virial (n+1)+virial n :=
  poly_eq_of_norm (values [n])
    ((var 0+3-1)*(var 0+3+2))
    (3*((var 0+2-1)*(var 0+2+2))-3*((var 0+1-1)*(var 0+1+2))+((var 0-1)*(var 0+2))) rfl

theorem virial_antidifference (n : Int) :
    n*(n-1)*(n+4)-(n-1)*(n-2)*(n+3) = 3*virial n :=
  poly_eq_of_norm (values [n])
    (var 0*(var 0-1)*(var 0+4)-(var 0-1)*(var 0-2)*(var 0+3))
    (3*((var 0-1)*(var 0+2))) rfl

theorem virial_dilute (x : Int) :
    cs x 1 = free x 1+x*tailNum 0 x :=
  poly_eq_of_norm (values [x])
    ((1*1*1+var 0*(1*1)+var 0*var 0*1-var 0*var 0*var 0))
    ((1-var 0)*(1-var 0)*(1-var 0)+var 0*((0+2-1)*(0+2+2)-(2*0*0+8*0+2)*var 0+0*(0+3)*(var 0*var
      0))) rfl

theorem virial_tail_step (n x : Int) :
    tailNum n x = free x 1*virial (n+2)+x*tailNum (n+1) x :=
  poly_eq_of_norm (values [n, x])
    ((var 0+2-1)*(var 0+2+2)-(2*var 0*var 0+8*var 0+2)*var 1+var 0*(var 0+3)*(var 1*var 1))
    (((1-var 1)*(1-var 1)*(1-var 1))*((var 0+2-1)*(var 0+2+2))+var 1*(((var 0+1+2)-1)*(var
      0+1+2+2)-(2*(var 0+1)*(var 0+1)+8*(var 0+1)+2)*var 1+(var 0+1)*(var 0+1+3)*(var 1*var 1)))
      rfl

theorem virial_tail_contact (n : Int) :
    tailNum n 1 = 2 :=
  poly_eq_of_norm (values [n])
    ((var 0+2-1)*(var 0+2+2)-(2*var 0*var 0+8*var 0+2)*1+var 0*(var 0+3)*(1*1))
    (2) rfl

theorem virial_growth {n : Int} (hn : 0 ≤ n) : virial n < virial (n+1) := by
  apply lt_of_gap
  rw [virial_increment]
  exact two_pos (ilt_add_nonneg_pos hn (by decide))

theorem first_virial_terms :
    virial 2 = 4 ∧ virial 3 = 10 ∧ virial 4 = 18 ∧ virial 5 = 28 ∧ virial 6 = 40 := by
  decide

theorem virial_expansion (x : Int) (m : Nat) :
    cs x 1 = free x 1*prefixZ x m + monomial x (m+1)*tailNum (Int.ofNat m) x := by
  induction m with
  | zero =>
    change cs x 1 = free x 1*1 + x*1*tailNum 0 x
    rw [imul_one, imul_one, virial_dilute]
  | succ m ih =>
    change cs x 1 = free x 1*(prefixZ x m + virial (Int.ofNat m+2)*monomial x (m+1)) +
      x*monomial x (m+1)*tailNum (Int.ofNat m+1) x
    rw [ih, virial_tail_step, imul_add, imul_add, iadd_assoc, imul_comm (monomial x (m+1)),
        imul_assoc (free x 1), imul_comm x (monomial x (m+1)),
        imul_assoc (monomial x (m+1))]

theorem virial_prefix_increment (x : Int) (m : Nat) :
    prefixZ x (m+1)-prefixZ x m = virial (Int.ofNat m+2)*monomial x (m+1) := by
  change prefixZ x m + _ - prefixZ x m = _
  rw [iadd_comm, Int.sub_eq_add_neg, iadd_assoc, iadd_neg_right, iadd_zero]

end ExactCert7.Fluids
