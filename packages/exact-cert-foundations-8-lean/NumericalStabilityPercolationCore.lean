-- SPDX-License-Identifier: Apache-2.0
import QuantizationAttentionRingCore

/-!
# Stability, discrete probability and memory layout

Stability functions use a numerator and a fixed common scale. A bound on
the squared modulus can therefore be checked over integers. Finite product
measures use unnormalized sums, with both masses explicit at every split.
Page counts and magnitude codes are natural numbers.
-/

namespace ExactCert8.Stability

open PExpr

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-! ## Explicit stages on y' = λ y

All stages have starting value one. The scale factors 2 and 4 clear
the successive half steps. The fourth stage takes a full step.
-/

def r1 (z : Int) := 1+z
def r2 (z : Int) := 2+2*z+z*z
def r3 (z : Int) := 6+6*z+3*z*z+z*z*z
def r4 (z : Int) := 24+24*z+12*z*z+4*z*z*z+z*z*z*z

def halfStage (z : Int) := 2+z
def thirdStage (z : Int) := 4+z*halfStage z
def lastStage (z : Int) := 4+z*thirdStage z
def kuttaLast (z : Int) := 1+z*(halfStage z-1)

theorem forward_euler_increment (z : Int) :
    r1 z-1 = z :=
  poly_eq_of_norm (values [z])
    ((1+var 0)-1)
    (var 0) rfl

theorem explicit_midpoint (z : Int) :
    2+z*halfStage z = r2 z :=
  poly_eq_of_norm (values [z])
    (2+var 0*(2+var 0))
    ((2+2*var 0+var 0*var 0)) rfl

theorem heun_predictor_corrector (z : Int) :
    2+z*(1+r1 z) = r2 z :=
  poly_eq_of_norm (values [z])
    (2+var 0*(1+(1+var 0)))
    ((2+2*var 0+var 0*var 0)) rfl

theorem kutta_third_order (z : Int) :
    6+z*(1+2*halfStage z+kuttaLast z) = r3 z :=
  poly_eq_of_norm (values [z])
    (6+var 0*(1+2*(2+var 0)+(1+var 0*((2+var 0)-1))))
    ((6+6*var 0+3*var 0*var 0+var 0*var 0*var 0)) rfl

theorem classical_fourth_order (z : Int) :
    24+z*(4+4*halfStage z+2*thirdStage z+lastStage z) = r4 z :=
  poly_eq_of_norm (values [z])
    (24+var 0*(4+4*(2+var 0)+2*(4+var 0*(2+var 0))+(4+var 0*(4+var 0*(2+var 0)))))
    ((24+24*var 0+12*var 0*var 0+4*var 0*var 0*var 0+var 0*var 0*var 0*var 0)) rfl

theorem midpoint_increment (z : Int) :
    r2 z-2*r1 z = z*z :=
  poly_eq_of_norm (values [z])
    ((2+2*var 0+var 0*var 0)-2*(1+var 0))
    (var 0*var 0) rfl

theorem kutta_increment (z : Int) :
    r3 z-3*r2 z = z*z*z :=
  poly_eq_of_norm (values [z])
    ((6+6*var 0+3*var 0*var 0+var 0*var 0*var 0)-3*(2+2*var 0+var 0*var 0))
    (var 0*var 0*var 0) rfl

theorem classical_increment (z : Int) :
    r4 z-4*r3 z = z*z*z*z :=
  poly_eq_of_norm (values [z])
    ((24+24*var 0+12*var 0*var 0+4*var 0*var 0*var 0+var 0*var 0*var 0*var 0)-4*(6+6*var 0+3*var 0*var 0+
      var 0*var 0*var 0))
    (var 0*var 0*var 0*var 0) rfl

theorem midpoint_step_doubling (z : Int) :
    r2 z*r2 z-2*r2 (2*z) = z*z*z*(4+z) :=
  poly_eq_of_norm (values [z])
    ((2+2*var 0+var 0*var 0)*(2+2*var 0+var 0*var 0)-2*(2+2*(2*var 0)+(2*var 0)*(2*var 0)))
    (var 0*var 0*var 0*(4+var 0)) rfl

theorem kutta_step_doubling (z : Int) :
    r3 z*r3 z-6*r3 (2*z) = z*z*z*z*(21+6*z+z*z) :=
  poly_eq_of_norm (values [z])
    ((6+6*var 0+3*var 0*var 0+var 0*var 0*var 0)*(6+6*var 0+3*var 0*var 0+var 0*var 0*var 0)-6*(6+6*(2*
      var 0)+3*(2*var 0)*(2*var 0)+(2*var 0)*(2*var 0)*(2*var 0)))
    (var 0*var 0*var 0*var 0*(21+6*var 0+var 0*var 0)) rfl

theorem classical_step_doubling (z : Int) :
    r4 z*r4 z-24*r4 (2*z) = z*z*z*z*z*(144+40*z+8*z*z+z*z*z) :=
  poly_eq_of_norm (values [z])
    ((24+24*var 0+12*var 0*var 0+4*var 0*var 0*var 0+var 0*var 0*var 0*var 0)*(24+24*var 0+12*var 0*var 0+
      4*var 0*var 0*var 0+var 0*var 0*var 0*var 0)-24*(24+24*(2*var 0)+12*(2*var 0)*(2*var 0)+4*(2*var 0)*
      (2*var 0)*(2*var 0)+(2*var 0)*(2*var 0)*(2*var 0)*(2*var 0)))
    (var 0*var 0*var 0*var 0*var 0*(144+40*var 0+8*var 0*var 0+var 0*var 0*var 0)) rfl

theorem euler_reversal (z : Int) :
    r1 z*r1 (-z)-1 = -(z*z) :=
  poly_eq_of_norm (values [z])
    ((1+var 0)*(1+(-var 0))-1)
    (-(var 0*var 0)) rfl

theorem midpoint_reversal (z : Int) :
    r2 z*r2 (-z)-4 = z*z*z*z :=
  poly_eq_of_norm (values [z])
    ((2+2*var 0+var 0*var 0)*(2+2*(-var 0)+(-var 0)*(-var 0))-4)
    (var 0*var 0*var 0*var 0) rfl

theorem kutta_reversal (z : Int) :
    r3 z*r3 (-z)-36 = -(z*z*z*z*(3+z*z)) :=
  poly_eq_of_norm (values [z])
    ((6+6*var 0+3*var 0*var 0+var 0*var 0*var 0)*(6+6*(-var 0)+3*(-var 0)*(-var 0)+(-var 0)*(-var 0)*(-
      var 0))-36)
    (-(var 0*var 0*var 0*var 0*(3+var 0*var 0))) rfl

theorem classical_reversal (z : Int) :
    r4 z*r4 (-z)-576 = z*z*z*z*z*z*(8+z*z) :=
  poly_eq_of_norm (values [z])
    ((24+24*var 0+12*var 0*var 0+4*var 0*var 0*var 0+var 0*var 0*var 0*var 0)*(24+24*(-var 0)+12*(-var 0)*
      (-var 0)+4*(-var 0)*(-var 0)*(-var 0)+(-var 0)*(-var 0)*(-var 0)*(-var 0))-576)
    (var 0*var 0*var 0*var 0*var 0*var 0*(8+var 0*var 0)) rfl

theorem midpoint_real_axis (z : Int) :
    r2 (-z)-2 = z*(z-2) :=
  poly_eq_of_norm (values [z])
    ((2+2*(-var 0)+(-var 0)*(-var 0))-2)
    (var 0*(var 0-2)) rfl

theorem kutta_real_axis (z : Int) :
    r3 (-z)+6 = 12-z*((z-3)*z+6) :=
  poly_eq_of_norm (values [z])
    ((6+6*(-var 0)+3*(-var 0)*(-var 0)+(-var 0)*(-var 0)*(-var 0))+6)
    (12-var 0*((var 0-3)*var 0+6)) rfl

theorem classical_real_axis (z : Int) :
    r4 (-z)-24 = z*(z*z*z-4*z*z+12*z-24) :=
  poly_eq_of_norm (values [z])
    ((24+24*(-var 0)+12*(-var 0)*(-var 0)+4*(-var 0)*(-var 0)*(-var 0)+(-var 0)*(-var 0)*(-var 0)*(-var 0))-24)
    (var 0*(var 0*var 0*var 0-4*var 0*var 0+12*var 0-24)) rfl

/-- Squared modulus on the imaginary axis, with denominators cleared. -/
def norm2 (x y : Int) := x*x+y*y

theorem euler_imaginary (t : Int) :
    norm2 (1) (t)-1 = t*t :=
  poly_eq_of_norm (values [t])
    (((1)*(1)+(var 0)*(var 0))-1)
    (var 0*var 0) rfl

theorem midpoint_imaginary (t : Int) :
    norm2 (2-t*t) (2*t)-4 = t*t*t*t :=
  poly_eq_of_norm (values [t])
    (((2-var 0*var 0)*(2-var 0*var 0)+(2*var 0)*(2*var 0))-4)
    (var 0*var 0*var 0*var 0) rfl

theorem kutta_imaginary (t : Int) :
    norm2 (6-3*t*t) (6*t-t*t*t)-36 = t*t*t*t*(t*t-3) :=
  poly_eq_of_norm (values [t])
    (((6-3*var 0*var 0)*(6-3*var 0*var 0)+(6*var 0-var 0*var 0*var 0)*(6*var 0-var 0*var 0*var 0))-36)
    (var 0*var 0*var 0*var 0*(var 0*var 0-3)) rfl

theorem classical_imaginary (t : Int) :
    norm2 (24-12*t*t+t*t*t*t) (24*t-4*t*t*t)-576 = t*t*t*t*t*t*(t*t-8) :=
  poly_eq_of_norm (values [t])
    (((24-12*var 0*var 0+var 0*var 0*var 0*var 0)*(24-12*var 0*var 0+var 0*var 0*var 0*var 0)+(24*var 0-4*
      var 0*var 0*var 0)*(24*var 0-4*var 0*var 0*var 0))-576)
    (var 0*var 0*var 0*var 0*var 0*var 0*(var 0*var 0-8)) rfl

theorem euler_damped_iff (x y : Int) :
    norm2 (1+x) y ≤ 1 ↔ 0 ≤ -(2*x+x*x+y*y) := by
  have e : 1-norm2 (1+x) y = -(2*x+x*x+y*y) :=
    poly_eq_of_norm (values [x, y])
      (1-((1+var 0)*(1+var 0)+var 1*var 1)) (-(2*var 0+var 0*var 0+var 1*var 1)) rfl
  rw [← e]
  exact ⟨isub_nonneg_of_le, ile_of_sub_nonneg⟩

theorem rk2_no_imaginary_damping {t : Int} (h : t ≠ 0) :
    4 < norm2 (2-t*t) (2*t) := by
  apply lt_of_gap
  rw [midpoint_imaginary, imul_assoc (t*t)]
  exact isq_pos_of_ne_zero_af (pos_ne (isq_pos_of_ne_zero_af h))

/-! ## Butcher conditions

A four-stage tableau represented with a single integer scale d. Each
entry is d times the corresponding rational coefficient. Here c = A 1.
The elementary weights check all trees through order four.
-/

structure Row where
  a : Int
  b : Int
  c : Int
  d : Int

def pair (x y : Row) := x.a*y.a+x.b*y.b+x.c*y.c+x.d*y.d
def pointwise (x y : Row) : Row := ⟨x.a*y.a,x.b*y.b,x.c*y.c,x.d*y.d⟩
def unitRow : Row := ⟨1,1,1,1⟩

structure Tableau where
  scale : Int
  weights : Row
  first : Row
  second : Row
  third : Row
  fourth : Row

def stages (t : Tableau) (x : Row) : Row :=
  ⟨pair t.first x, pair t.second x, pair t.third x, pair t.fourth x⟩

def nodes (t : Tableau) := stages t unitRow
def moment (t : Tableau) (x : Row) := pair t.weights x

def classical : Tableau :=
  ⟨6, ⟨1,2,2,1⟩, ⟨0,0,0,0⟩, ⟨3,0,0,0⟩, ⟨0,3,0,0⟩, ⟨0,0,6,0⟩⟩

def threeEighths : Tableau :=
  ⟨24, ⟨3,9,9,3⟩, ⟨0,0,0,0⟩, ⟨8,0,0,0⟩, ⟨-8,24,0,0⟩, ⟨24,-24,24,0⟩⟩

def kutta : Tableau :=
  ⟨6, ⟨1,4,1,0⟩, ⟨0,0,0,0⟩, ⟨3,0,0,0⟩, ⟨-6,12,0,0⟩, ⟨0,0,0,0⟩⟩

def heun : Tableau :=
  ⟨2, ⟨1,1,0,0⟩, ⟨0,0,0,0⟩, ⟨2,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩⟩

theorem classical_mass :
    let t := classical
    moment t unitRow = t.scale := rfl

theorem classical_linear :
    let t := classical
    let c := nodes t
    2*moment t c = t.scale*t.scale := rfl

theorem classical_quadratic :
    let t := classical
    let c := nodes t
    3*moment t (pointwise c c) = t.scale*t.scale*t.scale := rfl

theorem classical_chain_three :
    let t := classical
    let c := nodes t
    6*moment t (stages t c) = t.scale*t.scale*t.scale := rfl

theorem classical_cubic :
    let t := classical
    let c := nodes t
    4*moment t (pointwise c (pointwise c c)) = t.scale*t.scale*t.scale*t.scale := rfl

theorem classical_mixed :
    let t := classical
    let c := nodes t
    8*moment t (pointwise c (stages t c)) = t.scale*t.scale*t.scale*t.scale := rfl

theorem classical_fork :
    let t := classical
    let c := nodes t
    12*moment t (stages t (pointwise c c)) = t.scale*t.scale*t.scale*t.scale := rfl

theorem classical_chain_four :
    let t := classical
    let c := nodes t
    24*moment t (stages t (stages t c)) = t.scale*t.scale*t.scale*t.scale := rfl

theorem threeEighths_mass :
    let t := threeEighths
    moment t unitRow = t.scale := rfl

theorem threeEighths_linear :
    let t := threeEighths
    let c := nodes t
    2*moment t c = t.scale*t.scale := rfl

theorem threeEighths_quadratic :
    let t := threeEighths
    let c := nodes t
    3*moment t (pointwise c c) = t.scale*t.scale*t.scale := rfl

theorem threeEighths_chain_three :
    let t := threeEighths
    let c := nodes t
    6*moment t (stages t c) = t.scale*t.scale*t.scale := rfl

theorem threeEighths_cubic :
    let t := threeEighths
    let c := nodes t
    4*moment t (pointwise c (pointwise c c)) = t.scale*t.scale*t.scale*t.scale := rfl

theorem threeEighths_mixed :
    let t := threeEighths
    let c := nodes t
    8*moment t (pointwise c (stages t c)) = t.scale*t.scale*t.scale*t.scale := rfl

theorem threeEighths_fork :
    let t := threeEighths
    let c := nodes t
    12*moment t (stages t (pointwise c c)) = t.scale*t.scale*t.scale*t.scale := rfl

theorem threeEighths_chain_four :
    let t := threeEighths
    let c := nodes t
    24*moment t (stages t (stages t c)) = t.scale*t.scale*t.scale*t.scale := rfl

theorem kutta_mass :
    let t := kutta
    moment t unitRow = t.scale := rfl

theorem kutta_linear :
    let t := kutta
    let c := nodes t
    2*moment t c = t.scale*t.scale := rfl

theorem kutta_quadratic :
    let t := kutta
    let c := nodes t
    3*moment t (pointwise c c) = t.scale*t.scale*t.scale := rfl

theorem kutta_chain_three :
    let t := kutta
    let c := nodes t
    6*moment t (stages t c) = t.scale*t.scale*t.scale := rfl

theorem kutta_order_barrier :
    let t := kutta
    moment t (stages t (stages t (nodes t))) = 0 ∧ t.scale ≠ 0 := by decide

theorem heun_mass :
    let t := heun
    moment t unitRow = t.scale := rfl

theorem heun_linear :
    let t := heun
    let c := nodes t
    2*moment t c = t.scale*t.scale := rfl

theorem heun_order_barrier :
    let t := heun
    moment t (stages t (nodes t)) = 0 ∧ t.scale ≠ 0 := by decide

theorem classical_stage_nilpotence (x : Row) :
    let a := stages classical
    a (a (a (a x))) = ⟨0,0,0,0⟩ := by
  dsimp only [stages, classical, pair]
  repeat first | rw [izero_mul] | rw [imul_zero] | rw [izero_add] | rw [iadd_zero]

/-! ## Every nonconstant explicit stability polynomial escapes

A signed, nonzero integer top coefficient and a nonempty list of lower
coefficients encode any nonconstant polynomial after clearing denominators.
Each Horner step uses the fact that a nonzero integer has square at least one.
-/

def horner (lead x : Int) : List Int → Int
  | [] => lead
  | a::as => a+x*horner lead x as

theorem horner_step_bound (a b : Int) : sq b ≤ 2*(sq a+sq (a+b)) := by
  apply ile_of_sub_nonneg
  have e : 2*(sq a+sq (a+b))-sq b = sq (2*a+b) :=
    poly_eq_of_norm (values [a,b])
      (2*(var 0*var 0+(var 0+var 1)*(var 0+var 1))-var 1*var 1)
      ((2*var 0+var 1)*(2*var 0+var 1)) rfl
  rw [e]
  exact isq_nonneg_af _

theorem integral_factor_bound {v : Int} (h : v ≠ 0) (x : Int) :
    sq x ≤ sq (x*v) := by
  have hv : (1 : Int) ≤ v*v := isq_pos_of_ne_zero_af h
  have g := imul_le_left (isq_nonneg_af x) hv
  rw [imul_one, imul_four_swap] at g
  exact g

theorem horner_step_escape {x v a b : Int} (h : v ≠ 0)
    (hx : 2*(sq a+b) < sq x) : b < sq (a+x*v) := by
  rcases ile_total (sq (a+x*v)) b with small|large
  · have g := imul_le_left (by decide : (0:Int) ≤ 2) (iadd_le_iadd_af (ile_refl_af (sq a)) small)
    exact False.elim (exclude_le hx (ile_trans_af (integral_factor_bound h x)
      (ile_trans_af (horner_step_bound _ _) g)))
  · apply lt_of_gap
    rcases (izdiff_le_iff_nonneg _ _).mp large with ⟨n,hn⟩
    cases n with
    | zero =>
      change sq (a+x*v) = b+0 at hn
      rw [iadd_zero] at hn
      rw [← hn] at hx
      exact False.elim (exclude_le hx (ile_trans_af (integral_factor_bound h x)
        (horner_step_bound _ _)))
    | succ k => exact gap_pos ((ilt_iff_exists_succ _ _).mpr ⟨k, hn⟩)

private theorem common_bound (a b : Int) : ∃ t : Int, a ≤ t ∧ b ≤ t := by
  rcases ile_total a b with e|e
  · exact ⟨b,e,ile_refl_af _⟩
  · exact ⟨a,ile_refl_af _,e⟩

private theorem lt_after_le {a b c : Int} (h : a ≤ b) (k : b < c) : a < c := by
  apply lt_of_gap
  have e : c-a = (c-b)+(b-a) :=
    poly_eq_of_norm (values [a,b,c]) (var 2-var 0) ((var 2-var 1)+(var 1-var 0)) rfl
  rw [e]
  exact ilt_add_pos_nonneg (gap_pos k) (isub_nonneg_of_le h)

theorem eventually_nonzero {lead : Int} (hl : lead ≠ 0) (cs : List Int) :
    ∃ t : Int, ∀ x : Int, t < sq x → horner lead x cs ≠ 0 := by
  induction cs with
  | nil => exact ⟨0, fun _ _ => hl⟩
  | cons a as ih =>
    rcases ih with ⟨t, ht⟩
    rcases common_bound t (2*(sq a+0)) with ⟨k,hk,ha⟩
    refine ⟨k, fun x hx hz => ?_⟩
    have g := horner_step_escape (ht x (lt_after_le hk hx)) (lt_after_le ha hx)
    change 0 < sq (horner lead x (a::as)) at g
    rw [hz] at g
    exact pos_ne g rfl

theorem polynomial_escape {lead : Int} (hl : lead ≠ 0) (a : Int) (as : List Int)
    (b : Int) : ∃ t : Int, ∀ x : Int, t < sq x → b < sq (horner lead x (a::as)) := by
  rcases eventually_nonzero hl as with ⟨t,ht⟩
  rcases common_bound t (2*(sq a+b)) with ⟨k,hk,ha⟩
  exact ⟨k, fun x hx => horner_step_escape (ht x (lt_after_le hk hx)) (lt_after_le ha hx)⟩

theorem negative_test_point (t : Int) : ∃ x : Int, x < 0 ∧ t < sq x := by
  refine ⟨-(1+sq t), ?_, ?_⟩
  · apply lt_of_gap
    rw [Int.sub_eq_add_neg, ineg_neg, izero_add]
    exact ilt_add_pos_nonneg (by decide) (isq_nonneg_af _)
  · apply lt_of_gap
    apply unscale_lt (by decide : (0:Int) < 4)
    have e : 4*(sq (-(1+sq t))-t) = 3+sq (2*t-1)+4*(sq t+sq (sq t)) :=
      poly_eq_of_norm (values [t])
        (4*((-(1+var 0*var 0))*(-(1+var 0*var 0))-var 0))
        (3+(2*var 0-1)*(2*var 0-1)+4*(var 0*var 0+var 0*var 0*(var 0*var 0))) rfl
    rw [imul_zero,e]
    exact ilt_add_pos_nonneg (ilt_add_pos_nonneg (by decide) (isq_nonneg_af _))
      (imul_nonneg_af (by decide) (ile_add_nonneg (isq_nonneg_af _) (isq_nonneg_af _)))

theorem negative_axis_unbounded {lead : Int} (hl : lead ≠ 0)
    (a : Int) (as : List Int) (b : Int) :
    ∃ x : Int, x < 0 ∧ b < sq (horner lead x (a::as)) := by
  rcases polynomial_escape hl a as b with ⟨t,ht⟩
  rcases negative_test_point t with ⟨x,hx,htx⟩
  exact ⟨x,hx,ht x htx⟩

theorem explicit_not_A_stable {lead : Int} (hl : lead ≠ 0)
    (d a : Int) (as : List Int) :
    ¬ ∀ x : Int, x ≤ 0 → sq (horner lead x (a::as)) ≤ sq d := by
  intro stable
  rcases negative_axis_unbounded hl a as (sq d) with ⟨x,hx,he⟩
  exact exclude_le he (stable x (ile_of_sub_nonneg (pos_nonneg (gap_pos hx))))

/-! ## Implicit rational maps and the projective point at infinity -/

def trap (z : Int) := 2+z
def gauss2 (z : Int) := 12+6*z+z*z
def gauss3 (z : Int) := 120+60*z+12*z*z+z*z*z

theorem implicit_midpoint_residual (z u v : Int) :
    2*(v-u)-z*(u+v) = trap (-z)*v-trap z*u :=
  poly_eq_of_norm (values [z, u, v])
    (2*(var 2-var 1)-var 0*(var 1+var 2))
    ((2+(-var 0))*var 2-(2+var 0)*var 1) rfl

theorem trapezoid_residual (z u v : Int) :
    2*v-(2*u+z*u+z*v) = trap (-z)*v-trap z*u :=
  poly_eq_of_norm (values [z, u, v])
    (2*var 2-(2*var 1+var 0*var 1+var 0*var 2))
    ((2+(-var 0))*var 2-(2+var 0)*var 1) rfl

theorem pade11_matching (z : Int) :
    trap (-z)*r2 z-2*trap z = -(z*z*z) :=
  poly_eq_of_norm (values [z])
    ((2+(-var 0))*(2+2*var 0+var 0*var 0)-2*(2+var 0))
    (-(var 0*var 0*var 0)) rfl

theorem pade22_matching (z : Int) :
    gauss2 (-z)*r4 z-24*gauss2 z = z*z*z*z*z*(z-2) :=
  poly_eq_of_norm (values [z])
    ((12+6*(-var 0)+(-var 0)*(-var 0))*(24+24*var 0+12*var 0*var 0+4*var 0*var 0*var 0+var 0*var 0*var 0*
      var 0)-24*(12+6*var 0+var 0*var 0))
    (var 0*var 0*var 0*var 0*var 0*(var 0-2)) rfl

theorem pade33_matching (z : Int) :
    gauss3 (-z)*(30*r4 z+6*z*z*z*z*z+z*z*z*z*z*z)-720*gauss3 z = -(z*z*z*z*z*z*z*(z*z-6*z+18)) :=
  poly_eq_of_norm (values [z])
    ((120+60*(-var 0)+12*(-var 0)*(-var 0)+(-var 0)*(-var 0)*(-var 0))*(30*(24+24*var 0+12*var 0*var 0+4*
      var 0*var 0*var 0+var 0*var 0*var 0*var 0)+6*var 0*var 0*var 0*var 0*var 0+var 0*var 0*var 0*var 0*
      var 0*var 0)-720*(120+60*var 0+12*var 0*var 0+var 0*var 0*var 0))
    (-(var 0*var 0*var 0*var 0*var 0*var 0*var 0*(var 0*var 0-6*var 0+18))) rfl

theorem trapezoid_poles (z : Int) :
    trap z*trap (-z) = 4-z*z :=
  poly_eq_of_norm (values [z])
    ((2+var 0)*(2+(-var 0)))
    (4-var 0*var 0) rfl

theorem gauss2_poles (z : Int) :
    gauss2 z*gauss2 (-z) = 144-12*z*z+z*z*z*z :=
  poly_eq_of_norm (values [z])
    ((12+6*var 0+var 0*var 0)*(12+6*(-var 0)+(-var 0)*(-var 0)))
    (144-12*var 0*var 0+var 0*var 0*var 0*var 0) rfl

theorem gauss3_poles (z : Int) :
    gauss3 z*gauss3 (-z) = 14400-720*z*z+24*z*z*z*z-z*z*z*z*z*z :=
  poly_eq_of_norm (values [z])
    ((120+60*var 0+12*var 0*var 0+var 0*var 0*var 0)*(120+60*(-var 0)+12*(-var 0)*(-var 0)+(-var 0)*(-
      var 0)*(-var 0)))
    (14400-720*var 0*var 0+24*var 0*var 0*var 0*var 0-var 0*var 0*var 0*var 0*var 0*var 0) rfl

theorem gauss2_denominator (z : Int) :
    gauss2 (-z) = (z-3)*(z-3)+3 :=
  poly_eq_of_norm (values [z])
    ((12+6*(-var 0)+(-var 0)*(-var 0)))
    ((var 0-3)*(var 0-3)+3) rfl

theorem gauss2_no_real_pole (z : Int) : 0 < gauss2 (-z) := by
  rw [gauss2_denominator]
  exact ilt_add_nonneg_pos (isq_nonneg_af _) (by decide)

theorem trap_norm_gap (x y : Int) :
    norm2 (2-x) y - norm2 (2+x) y = 8*(0-x) :=
  poly_eq_of_norm (values [x, y])
    ((2-var 0)*(2-var 0)+var 1*var 1-((2+var 0)*(2+var 0)+var 1*var 1))
    (8*(0-var 0)) rfl

theorem trapezoid_A_stable (x y : Int) :
    norm2 (2+x) y ≤ norm2 (2-x) y ↔ x ≤ 0 := by
  constructor
  · intro h
    have g := isub_nonneg_of_le h
    rw [trap_norm_gap] at g
    rcases ile_total x 0 with le|ge
    · exact le
    · have k := imul_le_left (by decide : (0:Int) ≤ 8) ge
      rw [imul_zero] at k
      rw [imul_sub, imul_zero] at g
      have e := ile_antisymm (ile_of_sub_nonneg g) k
      rw [← imul_zero 8] at e
      exact (imul_cancel_ne_zero_af (by decide : (8:Int) ≠ 0) e) ▸ ile_refl_af _
  · intro h
    apply ile_of_sub_nonneg
    rw [trap_norm_gap]
    exact imul_nonneg_af (by decide) (isub_nonneg_of_le h)

theorem trapezoid_boundary (y : Int) : norm2 (2+0) y = norm2 (2-0) y := rfl

theorem trapezoid_strict {x : Int} (h : x < 0) (y : Int) :
    norm2 (2+x) y < norm2 (2-x) y := by
  apply lt_of_gap
  rw [trap_norm_gap]
  exact imul_pos_af (by decide) (gap_pos h)

/-- Homogeneous evaluation at z = n/d, allowing d = 0. -/
def projectiveTrap (n d : Int) := (2*d+n, 2*d-n)

theorem trapezoid_infinity_error (n d : Int) :
    (projectiveTrap n d).1 + (projectiveTrap n d).2 = 4*d :=
  poly_eq_of_norm (values [n, d])
    ((2*var 1+var 0)+(2*var 1-var 0))
    (4*var 1) rfl

theorem trapezoid_infinity_gain (n : Int) :
    sq (projectiveTrap n 0).1 = sq (projectiveTrap n 0).2 :=
  poly_eq_of_norm (values [n])
    ((2*0+var 0)*(2*0+var 0))
    ((2*0-var 0)*(2*0-var 0)) rfl

theorem trapezoid_not_L_stable {n : Int} (h : n ≠ 0) :
    (projectiveTrap n 0).2 ≠ 0 ∧ (projectiveTrap n 0).1 ≠ 0 := by
  change 0-n ≠ 0 ∧ 0+n ≠ 0
  rw [izero_add]
  exact ⟨fun e => h (isub_eq_zero_iff.mp e).symm,h⟩

def projectiveBackward (n d : Int) := (d, d-n)

theorem backward_euler_stiff_limit {n : Int} (h : n ≠ 0) :
    (projectiveBackward n 0).1 = 0 ∧ (projectiveBackward n 0).2 ≠ 0 :=
  ⟨rfl,fun e => h (isub_eq_zero_iff.mp e).symm⟩

/-! ## Area and modified energy

For a linear two-coordinate update, area preservation is equivalent to
preservation of the alternating form on two arbitrary input vectors.
-/

def wedge (x y u v : Int) := x*v-y*u
def kick (h x y : Int) := y-h*x
def drift (h x y : Int) := x+h*y

theorem shear_kick_area (h x y u v : Int) :
    wedge x (kick h x y) u (kick h u v) = wedge x y u v :=
  poly_eq_of_norm (values [h, x, y, u, v])
    (var 1*(var 4-var 0*var 3)-(var 2-var 0*var 1)*var 3)
    (var 1*var 4-var 2*var 3) rfl

theorem shear_drift_area (h x y u v : Int) :
    wedge (drift h x y) y (drift h u v) v = wedge x y u v :=
  poly_eq_of_norm (values [h, x, y, u, v])
    ((var 1+var 0*var 2)*var 4-var 2*(var 3+var 0*var 4))
    (var 1*var 4-var 2*var 3) rfl

theorem symplectic_euler_area (h x y u v : Int) :
    wedge (drift h x (kick h x y)) (kick h x y)
      (drift h u (kick h u v)) (kick h u v) = wedge x y u v := by
  rw [shear_drift_area, shear_kick_area]

theorem verlet_area (h k x y u v : Int) :
    let a := kick k x y
    let b := kick k u v
    let c := drift h x a
    let d := drift h u b
    wedge c (kick k c a) d (kick k d b) = wedge x y u v := by
  dsimp only
  rw [shear_kick_area, shear_drift_area, shear_kick_area]

theorem euler_area_defect (h x y u v : Int) :
    wedge (drift h x y) (kick h x y) (drift h u v) (kick h u v) = (1+h*h)*wedge x y u v :=
  poly_eq_of_norm (values [h, x, y, u, v])
    ((var 1+var 0*var 2)*(var 4-var 0*var 3)-(var 2-var 0*var 1)*(var 3+var 0*var 4))
    ((1+var 0*var 0)*(var 1*var 4-var 2*var 3)) rfl

theorem euler_energy_defect (h x y : Int) :
    norm2 (drift h x y) (kick h x y) = (1+h*h)*norm2 x y :=
  poly_eq_of_norm (values [h, x, y])
    ((var 1+var 0*var 2)*(var 1+var 0*var 2)+(var 2-var 0*var 1)*(var 2-var 0*var 1))
    ((1+var 0*var 0)*(var 1*var 1+var 2*var 2)) rfl

theorem symplectic_modified_energy (h x y : Int) :
    let p := kick h x y
    let q := drift h x p
    norm2 q p-h*q*p = norm2 x y-h*x*y :=
  poly_eq_of_norm (values [h, x, y])
    ((var 1+var 0*(var 2-var 0*var 1))*(var 1+var 0*(var 2-var 0*var 1))+(var 2-var 0*var 1)*(var 2-var 0*
      var 1)-var 0*(var 1+var 0*(var 2-var 0*var 1))*(var 2-var 0*var 1))
    (var 1*var 1+var 2*var 2-var 0*var 1*var 2) rfl

theorem cayley_norm (a b x y : Int) :
    norm2 (a*x+b*y) (a*y-b*x) = norm2 a b*norm2 x y :=
  poly_eq_of_norm (values [a, b, x, y])
    ((var 0*var 2+var 1*var 3)*(var 0*var 2+var 1*var 3)+(var 0*var 3-var 1*var 2)*(var 0*var 3-var 1*var 2))
    ((var 0*var 0+var 1*var 1)*(var 2*var 2+var 3*var 3)) rfl

theorem cayley_area (a b x y u v : Int) :
    wedge (a*x+b*y) (a*y-b*x) (a*u+b*v) (a*v-b*u) = norm2 a b*wedge x y u v :=
  poly_eq_of_norm (values [a, b, x, y, u, v])
    ((var 0*var 2+var 1*var 3)*(var 0*var 5-var 1*var 4)-(var 0*var 3-var 1*var 2)*(var 0*var 4+var 1*var 5))
    ((var 0*var 0+var 1*var 1)*(var 2*var 5-var 3*var 4)) rfl

theorem midpoint_scale (h : Int) :
    norm2 (4-h*h) (4*h) = sq (4+h*h) :=
  poly_eq_of_norm (values [h])
    ((4-var 0*var 0)*(4-var 0*var 0)+(4*var 0)*(4*var 0))
    ((4+var 0*var 0)*(4+var 0*var 0)) rfl

theorem midpoint_area (h x y u v : Int) :
    let a := 4-h*h
    let b := 4*h
    wedge (a*x+b*y) (a*y-b*x) (a*u+b*v) (a*v-b*u) =
      sq (4+h*h)*wedge x y u v := by
  dsimp only
  rw [cayley_area, midpoint_scale]

theorem midpoint_energy (h x y : Int) :
    let a := 4-h*h
    let b := 4*h
    norm2 (a*x+b*y) (a*y-b*x) = sq (4+h*h)*norm2 x y := by
  dsimp only
  rw [cayley_norm, midpoint_scale]

/-! ## Finite Harris–FKG

The bits, in order, have closed and open masses q and p. No normalization
hypothesis is needed. The association argument works for signed observables,
including those taking values outside [0,1].
-/

abbrev Obs := List Bool → Int

def mass (p q : Int) : Nat → Int
  | 0 => 1
  | n+1 => (q+p)*mass p q n

def branch (f : Obs) (b : Bool) : Obs := fun s => f (b::s)

def average (p q : Int) : Nat → Obs → Int
  | 0, f => f []
  | n+1, f => q*average p q n (branch f false)+p*average p q n (branch f true)

def increasing : Nat → Obs → Prop
  | 0, _ => True
  | n+1, f =>
    (∀ s, branch f false s ≤ branch f true s) ∧
    increasing n (branch f false) ∧ increasing n (branch f true)

def joint (f g : Obs) : Obs := fun s => f s*g s

def covariance (p q : Int) (n : Nat) (f g : Obs) :=
  mass p q n*average p q n (joint f g)-average p q n f*average p q n g

theorem average_mono {p q : Int} (hp : 0 ≤ p) (hq : 0 ≤ q) (n : Nat)
    {f g : Obs} (h : ∀ s, f s ≤ g s) : average p q n f ≤ average p q n g := by
  induction n generalizing f g with
  | zero => exact h []
  | succ n ih =>
    exact iadd_le_iadd_af
      (imul_le_left hq (ih (f := branch f false) (g := branch g false) fun s => h (false::s)))
      (imul_le_left hp (ih (f := branch f true) (g := branch g true) fun s => h (true::s)))

theorem average_const (p q : Int) (n : Nat) (a : Int) :
    average p q n (fun _ => a) = mass p q n*a := by
  induction n with
  | zero => exact (ione_mul _).symm
  | succ n ih =>
    change q*average p q n (fun _ => a)+p*average p q n (fun _ => a) = (q+p)*mass p q n*a
    rw [ih, ← iadd_mul, imul_assoc]

theorem average_sum (p q : Int) (n : Nat) (f g : Obs) :
    average p q n (fun s => f s + g s) = average p q n f + average p q n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [average, average, average]
    rw [show branch (fun s => f s+g s) false = (fun s => branch f false s+branch g false s) from rfl,
        show branch (fun s => f s+g s) true = (fun s => branch f true s+branch g true s) from rfl]
    rw [ih, ih, imul_add, imul_add, iadd_four_swap]

theorem average_bound {p q : Int} (hp : 0 ≤ p) (hq : 0 ≤ q) (n : Nat)
    {f : Obs} {a b : Int} (h : ∀ s, a ≤ f s ∧ f s ≤ b) :
    mass p q n*a ≤ average p q n f ∧ average p q n f ≤ mass p q n*b := by
  rw [← average_const, ← average_const]
  exact ⟨average_mono hp hq n (fun s => (h s).1), average_mono hp hq n (fun s => (h s).2)⟩

theorem association_split (p q m a b c d u v : Int) :
    (q+p)*m*(q*u+p*v)-(q*a+p*b)*(q*c+p*d) =
      (q+p)*(q*(m*u-a*c)+p*(m*v-b*d))+q*p*((b-a)*(d-c)) :=
  poly_eq_of_norm (values [p, q, m, a, b, c, d, u, v])
    ((var 1+var 0)*var 2*(var 1*var 7+var 0*var 8)-(var 1*var 3+var 0*var 4)*(var 1*var 5+var 0*var 6))
    ((var 1+var 0)*(var 1*(var 2*var 7-var 3*var 5)+var 0*(var 2*var 8-var 4*var 6))+var 1*var 0*((var 4-
      var 3)*(var 6-var 5))) rfl

theorem harris_nonnegative {p q : Int} (hp : 0 ≤ p) (hq : 0 ≤ q) {n : Nat}
    {f g : Obs} (hf : increasing n f) (hg : increasing n g) :
    0 ≤ covariance p q n f g := by
  induction n generalizing f g with
  | zero =>
    change 0 ≤ 1*(f []*g [])-f []*g []
    rw [ione_mul,isub_self]
    exact ile_refl_af _
  | succ n ih =>
    have lo := ih hf.2.1 hg.2.1
    have hi := ih hf.2.2 hg.2.2
    have u := isub_nonneg_of_le (average_mono hp hq n hf.1)
    have v := isub_nonneg_of_le (average_mono hp hq n hg.1)
    unfold covariance
    rw [mass,average,average,average,association_split]
    exact ile_add_nonneg
      (imul_nonneg_af (ile_add_nonneg hq hp)
        (ile_add_nonneg (imul_nonneg_af hq lo) (imul_nonneg_af hp hi)))
      (imul_nonneg_af (imul_nonneg_af hq hp) (imul_nonneg_af u v))

theorem finite_harris_fkg {p q : Int} (hp : 0 ≤ p) (hq : 0 ≤ q) {n : Nat}
    {f g : Obs} (hf : increasing n f) (hg : increasing n g) :
    average p q n f * average p q n g ≤ mass p q n * average p q n (joint f g) :=
  ile_of_sub_nonneg (harris_nonnegative hp hq hf hg)

theorem increasing_sum {n : Nat} {f g : Obs} (hf : increasing n f) (hg : increasing n g) :
    increasing n (fun s => f s+g s) := by
  induction n generalizing f g with
  | zero => exact True.intro
  | succ n ih =>
    exact ⟨fun s => iadd_le_iadd_af (hf.1 s) (hg.1 s),
      ih hf.2.1 hg.2.1, ih hf.2.2 hg.2.2⟩

theorem increasing_joint {n : Nat} {f g : Obs} (hf : increasing n f) (hg : increasing n g)
    (a : ∀ s, 0 ≤ f s) (b : ∀ s, 0 ≤ g s) : increasing n (joint f g) := by
  induction n generalizing f g with
  | zero => exact True.intro
  | succ n ih =>
    exact ⟨fun s => ile_trans_af (imul_le_left (a (false::s)) (hg.1 s))
      (imul_le_right (b (true::s)) (hf.1 s)),
      ih hf.2.1 hg.2.1 (fun s => a (false::s)) (fun s => b (false::s)),
      ih hf.2.2 hg.2.2 (fun s => a (true::s)) (fun s => b (true::s))⟩

theorem average_nonnegative {p q : Int} (hp : 0 ≤ p) (hq : 0 ≤ q) (n : Nat)
    {f : Obs} (h : ∀ s, 0 ≤ f s) : 0 ≤ average p q n f := by
  have g := average_mono hp hq n (f := fun _ => 0) h
  rw [average_const, imul_zero] at g
  exact g

theorem mass_nonnegative {p q : Int} (hp : 0 ≤ p) (hq : 0 ≤ q) (n : Nat) :
    0 ≤ mass p q n := by
  induction n with
  | zero => exact (by decide : (0:Int) ≤ 1)
  | succ n ih => exact imul_nonneg_af (ile_add_nonneg hq hp) ih

theorem triple_intersection {p q : Int} (hp : 0 ≤ p) (hq : 0 ≤ q) {n : Nat}
    {f g k : Obs} (hf : increasing n f) (hg : increasing n g) (hk : increasing n k)
    (a : ∀ s, 0 ≤ f s) (b : ∀ s, 0 ≤ g s) (c : ∀ s, 0 ≤ k s) :
    average p q n f*average p q n g*average p q n k ≤
      sq (mass p q n)*average p q n (joint (joint f g) k) := by
  have u := imul_le_right (average_nonnegative hp hq n c) (finite_harris_fkg hp hq hf hg)
  have v := imul_le_left (mass_nonnegative hp hq n)
    (finite_harris_fkg hp hq (increasing_joint hf hg a b) hk)
  rw [imul_assoc (mass p q n)] at u
  unfold sq
  rw [imul_assoc (mass p q n)]
  exact ile_trans_af u v

theorem expectation_congr (p q : Int) (n : Nat) {f g : Obs} (h : ∀ s, f s = g s) :
    average p q n f = average p q n g := by
  induction n generalizing f g with
  | zero => exact h []
  | succ n ih =>
    rw [average,average,
      ih (f := branch f false) (g := branch g false) (fun s => h (false::s)),
      ih (f := branch f true) (g := branch g true) (fun s => h (true::s))]

theorem covariance_symmetric (p q : Int) (n : Nat) (f g : Obs) :
    covariance p q n f g = covariance p q n g f := by
  unfold covariance
  rw [expectation_congr p q n (f := joint f g) (g := joint g f) (fun s => imul_comm _ _),
      imul_comm (average p q n f)]

/-! ## Finite self-duality

A crossing certificate supplies a path or a dual cut for each assignment,
excludes their simultaneous occurrence and identifies the rotated dual
by permuting coordinates. The measure is preserved under adjacent
transpositions, so no equality of probabilities is assumed. We separate these combinatorial
inputs from the measure calculation. Two small boards below verify the
path and cut relation by exhaustive reduction.
-/

def invert : List Bool → List Bool
  | [] => []
  | b::s => (!b)::invert s

theorem invert_twice (s : List Bool) : invert (invert s) = s := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    change (!(!b))::invert (invert s) = b::s
    rw [ih]
    cases b <;> rfl

theorem complement_measure (p q : Int) (n : Nat) (f : Obs) :
    average p q n (fun s => f (invert s)) = average q p n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    change q*average p q n (fun s => branch f true (invert s))+
      p*average p q n (fun s => branch f false (invert s)) =
        p*average q p n (branch f false)+q*average q p n (branch f true)
    rw [ih, ih, iadd_comm]

def indicator (b : Bool) : Int := if b then 1 else 0

abbrev Event := List Bool → Bool
def hit (f : Event) : Obs := fun s => indicator (f s)

structure Crossing (n : Nat) (f g : Event) : Prop where
  pathOrCut : ∀ s : List Bool, s.length = n → f s = true ∨ g (invert s) = true
  separation : ∀ s : List Bool, s.length = n → f s = true → g (invert s) = true → False

theorem partition_crossings {f g : Event} {n : Nat} (h : Crossing n f g)
    (s : List Bool) (hs : s.length = n) :
    hit f s + hit g (invert s) = 1 := by
  unfold hit
  cases a : f s <;> cases b : g (invert s)
  · rcases h.pathOrCut s hs with u|v
    · rw [a] at u; exact False.elim (Bool.noConfusion u)
    · rw [b] at v; exact False.elim (Bool.noConfusion v)
  · rfl
  · rfl
  · exact False.elim (h.separation s hs a b)

theorem dual_crossing_sum {f g : Event} {n : Nat} (h : Crossing n f g) (p q : Int) :
    average p q n (hit f)+average q p n (hit g) = mass p q n := by
  rw [← complement_measure p q n (hit g), ← average_sum]
  have e (m : Nat) (u : Obs) (hu : ∀ s : List Bool, s.length = m → u s = 1) : average p q m u = mass p q m := by
    induction m generalizing u with
    | zero => exact hu [] rfl
    | succ m ih =>
      rw [average,mass,ih (branch u false) (fun s hs => hu (false::s) (congrArg Nat.succ hs)),
          ih (branch u true) (fun s hs => hu (true::s) (congrArg Nat.succ hs)), iadd_mul]
  exact e n _ (partition_crossings h)

def edges (n : Nat) := (n+1)*(n+1)+n*n
def sites (n : Nat) := n*n

/-- The generators act on bit positions. Lifting a permutation past a
fixed coordinate lets us compose swaps at arbitrary offsets. -/
inductive Rewire : Nat → Obs → Obs → Prop where
  | same {n : Nat} {f g : Obs} (h : ∀ s, f s = g s) : Rewire n f g
  | swap {n : Nat} {f g : Obs} (h : ∀ a b s, f (a::b::s) = g (b::a::s)) : Rewire (n+2) f g
  | liftBit {n : Nat} {f g : Obs} (h : ∀ b, Rewire n (branch f b) (branch g b)) :
    Rewire (n+1) f g
  | trans {n : Nat} {f g k : Obs} (u : Rewire n f g) (v : Rewire n g k) : Rewire n f k

theorem adjacent_swap (p q : Int) (n : Nat) {f g : Obs}
    (h : ∀ a b s, f (a::b::s) = g (b::a::s)) :
    average p q (n+2) f = average p q (n+2) g := by
  have u (a b : Bool) : average p q n (branch (branch f a) b) =
      average p q n (branch (branch g b) a) := expectation_congr p q n (h a b)
  rw [average,average,average,average,average,average,u false false,u true false,
      u false true,u true true]
  have interchange (a b c d : Int) :
      q*(q*a+p*b)+p*(q*c+p*d) = q*(q*a+p*c)+p*(q*b+p*d) :=
    poly_eq_of_norm (values [q,p,a,b,c,d])
      (var 0*(var 0*var 2+var 1*var 3)+var 1*(var 0*var 4+var 1*var 5))
      (var 0*(var 0*var 2+var 1*var 4)+var 1*(var 0*var 3+var 1*var 5)) rfl
  exact interchange _ _ _ _

theorem rotation_measure {n : Nat} {f g : Obs} (r : Rewire n f g) (p q : Int) :
    average p q n f = average p q n g := by
  induction r with
  | same h => exact expectation_congr p q _ h
  | swap h => exact adjacent_swap p q _ h
  | liftBit _ ih => rw [average,average,ih false,ih true]
  | trans _ _ iu iv => exact iu.trans iv

theorem self_dual_half {f g : Event} {n : Nat} (h : Crossing n f g)
    (r : Rewire n (hit g) (hit f)) :
    2*average 1 1 n (hit f) = mass 1 1 n := by
  have u := dual_crossing_sum h 1 1
  rw [rotation_measure r, ← itwo_mul] at u
  exact u

/-- For n+1 rows by n+2 columns the two wired sides leave n² interior
vertical bonds and (n+1)² horizontal bonds. -/
theorem rectangular_bond_symmetry {f g : Event} (n : Nat) (h : Crossing (edges n) f g)
    (rotate : Rewire (edges n) (hit g) (hit f)) :
    2*average 1 1 (edges n) (hit f) = mass 1 1 (edges n) ∧
    ∀ p q, average p q (edges n) (hit f)+average q p (edges n) (hit f) = mass p q (edges n) := by
  refine ⟨self_dual_half h rotate, fun p q => ?_⟩
  rw [← rotation_measure rotate q p]
  exact dual_crossing_sum h p q

theorem triangular_site_symmetry {f g : Event} (n : Nat) (h : Crossing (sites n) f g)
    (rotate : Rewire (sites n) (hit g) (hit f)) :
    2*average 1 1 (sites n) (hit g) = mass 1 1 (sites n) := by
  rw [rotation_measure rotate]
  exact self_dual_half h rotate

def bridge (a b c d e : Bool) :=
  (a && b) || (c && d) || (a && e && d) || (c && e && b)

def diamond (a b c d : Bool) := (a && b) || (c && d) || (c && b)

theorem bridge_duality (a b c d e : Bool) :
    bridge a b c d e = !(bridge (!a) (!c) (!b) (!d) (!e)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

theorem diamond_duality (a b c d : Bool) :
    diamond a b c d = !(diamond (!a) (!c) (!b) (!d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

def bitAt : List Bool → Nat → Bool
  | [], _ => false
  | b::_, 0 => b
  | _::bs, n+1 => bitAt bs n

def squareBoard (s : List Bool) :=
  bridge (bitAt s 0) (bitAt s 1) (bitAt s 2) (bitAt s 3) (bitAt s 4)

def triangleBoard (s : List Bool) :=
  diamond (bitAt s 0) (bitAt s 1) (bitAt s 2) (bitAt s 3)

def squareDual (s : List Bool) :=
  bridge (bitAt s 0) (bitAt s 2) (bitAt s 1) (bitAt s 3) (bitAt s 4)

def triangleDual (s : List Bool) :=
  diamond (bitAt s 0) (bitAt s 2) (bitAt s 1) (bitAt s 3)

theorem crossing_by_complement {n : Nat} {f g : Event}
    (h : ∀ s : List Bool, s.length = n → f s = !(g (invert s))) : Crossing n f g := by
  constructor
  · intro s hs
    rw [h s hs]
    cases g (invert s)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro s hs a b
    rw [h s hs,b] at a
    exact Bool.noConfusion a

theorem square_crossing : Crossing (edges 1) squareBoard squareDual := by
  apply crossing_by_complement
  intro s hs
  cases s with
  | nil => exact False.elim (Nat.noConfusion hs)
  | cons a s =>
    cases s with
    | nil => exact False.elim (Nat.noConfusion (Nat.succ.inj hs))
    | cons b s =>
      cases s with
      | nil => exact False.elim (Nat.noConfusion (Nat.succ.inj (Nat.succ.inj hs)))
      | cons c s =>
        cases s with
        | nil => exact False.elim (Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hs))))
        | cons d s =>
          cases s with
          | nil =>
            exact False.elim (Nat.noConfusion
              (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hs)))))
          | cons e _ => exact bridge_duality a b c d e

theorem triangle_crossing : Crossing (sites 2) triangleBoard triangleDual := by
  apply crossing_by_complement
  intro s hs
  cases s with
  | nil => exact False.elim (Nat.noConfusion hs)
  | cons a s =>
    cases s with
    | nil => exact False.elim (Nat.noConfusion (Nat.succ.inj hs))
    | cons b s =>
      cases s with
      | nil => exact False.elim (Nat.noConfusion (Nat.succ.inj (Nat.succ.inj hs)))
      | cons c s =>
        cases s with
        | nil => exact False.elim (Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hs))))
        | cons d _ => exact diamond_duality a b c d

theorem bridge_all_densities (p q : Int) :
    average p q (edges 1) (hit squareBoard)+average q p (edges 1) (hit squareBoard) =
    mass p q (edges 1) :=
  (rectangular_bond_symmetry 1 square_crossing
    (.liftBit fun _ => .swap fun _ _ _ => rfl)).2 p q

theorem diamond_all_densities (p q : Int) :
    average p q (sites 2) (hit triangleBoard)+average q p (sites 2) (hit triangleBoard) =
    mass p q (sites 2) := by
  have e : Rewire (sites 2) (hit triangleDual) (hit triangleBoard) :=
    .liftBit fun _ => .swap fun _ _ _ => rfl
  rw [← rotation_measure e q p]
  exact dual_crossing_sum triangle_crossing p q

theorem two_by_three_bond : average 1 1 (edges 1) (hit squareBoard) = 16 := rfl

theorem two_by_two_site : average 1 1 (sites 2) (hit triangleBoard) = 8 := rfl

theorem bond_pivot (a b c d : Bool) :
    (bridge a b c d true && !(bridge a b c d false)) =
      ((a && (!b) && (!c) && d) || ((!a) && b && c && (!d))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem diagonal_site_gain (a b c d : Bool) :
    (diamond a b c d && !(bridge a b c d false)) = ((!a) && b && c && (!d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-! ## Density monotonicity and branching

Raising the open mass while keeping total mass constant increases any
increasing observable. On a regular tree of degree k+1, every vertex after
the root has k forward choices. The critical point is defined by unit
mean offspring. A two-child calculation also gives the nonzero survival
fixed point explicitly.
-/

theorem one_bit_gain (p q r a b : Int) :
    (q-r)*a+(p+r)*b-(q*a+p*b) = r*(b-a) :=
  poly_eq_of_norm (values [p, q, r, a, b])
    ((var 1-var 2)*var 3+(var 0+var 2)*var 4-(var 1*var 3+var 0*var 4))
    (var 2*(var 4-var 3)) rfl

theorem open_density_mono {p q r : Int} (hp : 0 ≤ p) (hr : 0 ≤ r) (hq : r ≤ q)
    {n : Nat} {f : Obs} (hf : increasing n f) :
    average p q n f ≤ average (p+r) (q-r) n f := by
  induction n generalizing f with
  | zero => exact ile_refl_af _
  | succ n ih =>
    have comp := average_mono hp (ile_trans_af hr hq) n hf.1
    have lo := imul_le_left (isub_nonneg_of_le hq) (ih hf.2.1)
    have hi := imul_le_left (ile_add_nonneg hp hr) (ih hf.2.2)
    apply ile_trans_af _ (iadd_le_iadd_af lo hi)
    apply ile_of_sub_nonneg
    rw [average, one_bit_gain]
    exact imul_nonneg_af hr (isub_nonneg_of_le comp)

theorem half_to_supercritical {f g : Event} {n : Nat} (h : Crossing n f g)
    (r : Rewire n (hit g) (hit f))
    (hf : increasing n (hit f)) {d t : Int} (ht : 0 ≤ t) (hb : t ≤ d) :
    mass d d n ≤ 2*average (d+t) (d-t) n (hit f) := by
  have a := dual_crossing_sum h d d
  rw [rotation_measure r, ← itwo_mul] at a
  rw [← a]
  exact imul_le_left (by decide) (open_density_mono (ile_trans_af ht hb) ht hb hf)

def critical (k p d : Int) := k*p = d

def shell (k p : Int) : Nat → Int
  | 0 => 1
  | n+1 => k*p * shell k p n

theorem bethe_critical_ratio {z p d : Int} (hz : 1 < z) (hd : 0 < d) :
    critical (z-1) p d ↔ 0 < p ∧ p*(z-1) = 1*d := by
  unfold critical
  rw [ione_mul, imul_comm]
  refine ⟨fun h => ⟨?_,h⟩, fun h => h.2⟩
  apply unscale_lt (gap_pos hz)
  rw [imul_zero, imul_comm (z-1), h]
  exact hd

theorem bethe_threshold {z : Int} (h : 1 < z) :
    0 < z-1 ∧ critical (z-1) 1 (z-1) := ⟨gap_pos h,imul_one _⟩

theorem threshold_unique {k p q d e : Int} (hk : k ≠ 0)
    (a : critical k p d) (b : critical k q e) : p*e = q*d := by
  apply imul_cancel_ne_zero_af hk
  rw [← imul_assoc, ← imul_assoc, a, b, imul_comm]

theorem bethe_threshold_strict {j k p q d e : Int} (h : j < k)
    (hp : 0 < p) (hq : 0 < q) (a : critical j p d) (b : critical k q e) :
    q*d < p*e := by
  have g := scale_lt (imul_pos_af hp hq) h
  unfold critical at a b
  rw [← a,← b, imul_comm j, imul_comm k, ← imul_assoc q, ← imul_assoc p, imul_comm q p]
  exact g

theorem shell_positive {k p : Int} (h : 0 < k*p) (n : Nat) :
    0 < shell k p n := by
  induction n with
  | zero => exact (by decide : (0:Int) < 1)
  | succ n ih => exact imul_pos_af h ih

theorem generations_shrink {k p d : Int} (hp : 0 < k*p) (h : k*p < d) (n : Nat) :
    shell k p (n+1) < d*shell k p n := by
  rw [shell, imul_comm (k*p), imul_comm d]
  exact scale_lt (shell_positive hp n) h

theorem generations_grow {k p d : Int} (hd : 0 ≤ d) (h : d < k*p) (n : Nat) :
    d*shell k p n < shell k p (n+1) := by
  rw [shell, imul_comm d, imul_comm (k*p)]
  exact scale_lt (shell_positive (lt_after_le hd h) n) h

theorem critical_balance {k p d : Int} (h : critical k p d) (n : Nat) :
    shell k p n = shell 1 d n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [shell, shell, ih, h, ione_mul]

theorem branch_composition (k p : Int) (m n : Nat) :
    shell k p (m+n) = shell k p n*shell k p m := by
  induction n with
  | zero => exact (ione_mul _).symm
  | succ n ih =>
    change k*p*shell k p (m+n) = k*p*shell k p n * shell k p m
    rw [ih, imul_assoc (k*p)]

def cluster (r : Int) : Nat → Int
  | 0 => 0
  | n+1 => 1+r*cluster r n

theorem geometric_recursion (r a : Int) :
    (1-r)*(1+r*a) = (1-r)+r*((1-r)*a) :=
  poly_eq_of_norm (values [r, a])
    ((1-var 0)*(1+var 0*var 1))
    ((1-var 0)+var 0*((1-var 0)*var 1)) rfl

theorem geometric_cancellation (r a : Int) :
    (1-r)+r*(1-a) = 1-r*a :=
  poly_eq_of_norm (values [r, a])
    ((1-var 0)+var 0*(1-var 1))
    (1-var 0*var 1) rfl

theorem truncated_cluster (r : Int) (n : Nat) :
    (1-r)*cluster r n = 1-shell 1 r n := by
  induction n with
  | zero =>
    change (1-r)*0 = 1-1
    rw [imul_zero]
    rfl
  | succ n ih =>
    rw [cluster,geometric_recursion,ih,geometric_cancellation,shell,ione_mul]

/-- For open probability p/d and survival fraction s/t, the next
survival numerator over d²t² is d²t² - (dt - ps)². -/
def survive (p d s t : Int) := sq (d*t)-sq (d*t-p*s)

theorem binary_fixed_residual (p d s t : Int) :
    survive p d s t-d*d*t*s = s*(d*t*(2*p-d)-p*p*s) :=
  poly_eq_of_norm (values [p, d, s, t])
    (var 1*var 3*(var 1*var 3)-(var 1*var 3-var 0*var 2)*(var 1*var 3-var 0*var 2)-var 1*var 1*var 3*var 2)
    (var 2*(var 1*var 3*(2*var 0-var 1)-var 0*var 0*var 2)) rfl

theorem binary_survival_branch {p d s t : Int} (hs : s ≠ 0) :
    survive p d s t = d*d*t*s ↔ d*t*(2*p-d) = p*p*s := by
  constructor
  · intro e
    have r := binary_fixed_residual p d s t
    rw [e,isub_self] at r
    exact isub_eq_zero_iff.mp (imul_cancel_ne_zero_af hs (r.symm.trans (imul_zero _).symm))
  · intro e
    apply isub_eq_zero_iff.mp
    rw [binary_fixed_residual,e,isub_self,imul_zero]

theorem binary_survival_requires_supercritical {p d s t : Int} (hp : p ≠ 0)
    (hd : 0 < d*t) (hs : 0 < s) (h : survive p d s t = d*d*t*s) : d < 2*p := by
  apply lt_of_gap
  apply unscale_lt hd
  rw [imul_zero,(binary_survival_branch (pos_ne hs)).mp h]
  exact imul_pos_af (isq_pos_of_ne_zero_af hp) hs

theorem binary_positive_fixed_point {p d : Int} (hd : 0 < d) (h : d < 2*p) :
    let s := d*(2*p-d)
    let t := p*p
    0 < s ∧ survive p d s t = d*d*t*s := by
  have a := imul_pos_af hd (gap_pos h)
  refine ⟨a, (binary_survival_branch (pos_ne a)).mpr ?_⟩
  rw [imul_comm d (p*p), imul_assoc]

theorem binary_probability_bound (p d : Int) : d*(2*p-d) ≤ p*p := by
  apply ile_of_sub_nonneg
  have e : p*p-d*(2*p-d) = sq (p-d) :=
    poly_eq_of_norm (values [p,d]) (var 0*var 0-var 1*(2*var 0-var 1))
      ((var 0-var 1)*(var 0-var 1)) rfl
  rw [e]
  exact isq_nonneg_af _

/-! ## Paged allocation and address translation

The block table grows only when the next token would overflow the last
page. The least-capacity equivalence below is the ceiling specification
for every positive page size, including an empty sequence.
-/

def blocks (s : Nat) : Nat → Nat
  | 0 => 0
  | l+1 =>
    let b := blocks s l
    if s*b ≤ l then b+1 else b

def waste (s l : Nat) := s*blocks s l-l

private theorem restore_prefix {a b : Nat} (h : a ≤ b) : a+(b-a) = b := by
  induction a generalizing b with
  | zero => rw [Nat.sub_zero, Nat.zero_add]
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero a h)
    | succ b => rw [Nat.succ_sub_succ, Nat.succ_add, ih (Nat.le_of_succ_le_succ h)]

private theorem nat_cancel {a x y : Nat} (h : a+x = a+y) : x = y := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ a ih =>
    rw [Nat.succ_add, Nat.succ_add] at h
    exact ih (Nat.succ.inj h)

theorem capacity_covers {s : Nat} (hs : 0 < s) (l : Nat) : l ≤ s*blocks s l := by
  induction l with
  | zero => exact Nat.zero_le _
  | succ l ih =>
    rw [blocks]
    by_cases h : s*blocks s l ≤ l
    · rw [ite_eq_left h, Nat.mul_succ]
      exact Nat.add_le_add ih hs
    · rw [ite_eq_right h]
      exact Nat.lt_of_not_ge h

theorem fewest_pages {s b l : Nat} (h : l ≤ s*b) : blocks s l ≤ b := by
  induction l with
  | zero => exact Nat.zero_le _
  | succ l ih =>
    have g := ih (Nat.le_trans (Nat.le_succ _) h)
    rw [blocks]
    by_cases e : s*blocks s l ≤ l
    · rw [ite_eq_left e]
      exact Nat.lt_of_le_of_ne g (fun eq => Nat.not_lt_of_ge e (eq.symm ▸ h))
    · rw [ite_eq_right e]
      exact g

theorem allocation_ceiling {s : Nat} (hs : 0 < s) (l b : Nat) :
    blocks s l ≤ b ↔ l ≤ b*s := by
  rw [Nat.mul_comm b]
  exact ⟨fun h => Nat.le_trans (capacity_covers hs l) (Nat.mul_le_mul_left s h), fewest_pages⟩

theorem overflow_iff {s : Nat} (hs : 0 < s) (l b : Nat) :
    b < blocks s l ↔ s*b < l := by
  constructor
  · intro h
    exact Nat.lt_of_not_ge (fun e => Nat.not_lt_of_ge (fewest_pages e) h)
  · intro h
    exact Nat.lt_of_not_ge (fun e => Nat.not_lt_of_ge
      (Nat.le_trans (capacity_covers hs l) (Nat.mul_le_mul_left s e)) h)

theorem positive_allocation {s l : Nat} (h : 0 < l) : 0 < blocks s l := by
  cases l with
  | zero => exact False.elim (Nat.not_lt_of_ge (Nat.le_refl _) h)
  | succ l =>
    rw [blocks]
    by_cases e : s*blocks s l ≤ l
    · rw [ite_eq_left e]
      exact Nat.succ_pos _
    · rw [ite_eq_right e]
      apply Nat.pos_of_ne_zero
      intro g
      rw [g, Nat.mul_zero] at e
      exact e (Nat.zero_le _)

theorem page_interval {s l b : Nat} (hs : 0 < s) :
    blocks s l = b+1 ↔ s*b < l ∧ l ≤ s*(b+1) := by
  constructor
  · intro e
    refine ⟨(overflow_iff hs l b).mp (e.symm ▸ Nat.lt_succ_self b), ?_⟩
    rw [← e]
    exact capacity_covers hs l
  · rintro ⟨lo,hi⟩
    exact Nat.le_antisymm (fewest_pages hi) ((overflow_iff hs l b).mpr lo)

theorem one_page {s l : Nat} (hs : 0 < s) :
    blocks s l = 1 ↔ 0 < l ∧ l ≤ s := by
  have h := page_interval (l := l) (b := 0) hs
  rw [Nat.mul_zero,Nat.mul_one] at h
  exact h

theorem pages_mono {l m : Nat} (s : Nat) (hs : 0 < s) (h : l ≤ m) :
    blocks s l ≤ blocks s m :=
  fewest_pages (Nat.le_trans h (capacity_covers hs _))

theorem larger_pages {s t : Nat} (hs : 0 < s) (h : s ≤ t) (l : Nat) :
    blocks t l ≤ blocks s l :=
  fewest_pages (Nat.le_trans (capacity_covers hs _) (Nat.mul_le_mul_right _ h))

theorem aligned_pages {s : Nat} (hs : 0 < s) (b : Nat) : blocks s (s*b) = b :=
  Nat.le_antisymm (fewest_pages (Nat.le_refl _))
    (Nat.le_of_mul_le_mul_left (capacity_covers hs _) hs)

theorem append_on_boundary (s b : Nat) (hs : 0 < s) :
    blocks s (s*b+1) = b+1 := by
  apply (page_interval hs).mpr
  rw [Nat.mul_succ]
  exact ⟨Nat.lt_succ_self _,Nat.add_le_add_left hs _⟩

theorem concatenate_bound {s : Nat} (hs : 0 < s) (l m : Nat) :
    blocks s (l+m) ≤ blocks s l+blocks s m := by
  apply fewest_pages
  rw [Nat.mul_add]
  exact Nat.add_le_add (capacity_covers hs _) (capacity_covers hs _)

theorem waste_identity {s : Nat} (hs : 0 < s) (l : Nat) :
    l+waste s l = s*blocks s l := restore_prefix (capacity_covers hs _)

theorem capacity_slack {s : Nat} (hs : 0 < s) (l : Nat) : s*blocks s l < l+s := by
  cases e : blocks s l with
  | zero =>
    rw [Nat.mul_zero]
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_add_of_pos_right hs)
  | succ b =>
    rw [Nat.mul_succ]
    exact Nat.add_lt_add_right ((page_interval hs).mp e).1 _

theorem waste_lt_size {s : Nat} (hs : 0 < s) (l : Nat) : waste s l < s := by
  have h := capacity_slack hs l
  rw [← waste_identity hs] at h
  exact Nat.lt_of_add_lt_add_left h

theorem internal_fragmentation {s : Nat} (hs : 0 < s) (l : Nat) :
    0 ≤ blocks s l*s-l ∧ blocks s l*s-l ≤ s-1 := by
  rw [Nat.mul_comm]
  cases s with
  | zero => exact False.elim (Nat.not_lt_of_ge (Nat.le_refl _) hs)
  | succ s =>
    rw [Nat.succ_sub_succ,Nat.sub_zero]
    exact ⟨Nat.zero_le _,Nat.le_of_lt_succ (waste_lt_size hs _)⟩

theorem full_page_iff {s : Nat} (hs : 0 < s) (l : Nat) :
    waste s l = 0 ↔ ∃ b, l = s*b := by
  constructor
  · intro h
    refine ⟨blocks s l,?_⟩
    have e := waste_identity hs l
    rw [h,Nat.add_zero] at e
    exact e
  · rintro ⟨b,rfl⟩
    unfold waste
    rw [aligned_pages hs]
    exact Nat.sub_self _

theorem waste_peak {s : Nat} (hs : 0 < s) (b : Nat) :
    waste s (s*b+1) = s-1 := by
  have e := waste_identity hs (s*b+1)
  rw [append_on_boundary _ _ hs,Nat.mul_succ,Nat.add_assoc] at e
  exact nat_cancel ((nat_cancel e).trans (restore_prefix hs).symm)

theorem append_full {s : Nat} (hs : 0 < s) (b l : Nat) :
    blocks s (s*b+l) = b+blocks s l := by
  cases e : blocks s l with
  | zero =>
    have g := capacity_covers hs l
    rw [e,Nat.mul_zero] at g
    rw [Nat.eq_zero_of_le_zero g,Nat.add_zero,aligned_pages hs,Nat.add_zero]
  | succ k =>
    rw [← Nat.add_assoc]
    apply (page_interval hs).mpr
    rw [Nat.add_assoc,Nat.mul_add,Nat.mul_add]
    have g := (page_interval hs).mp e
    exact ⟨Nat.add_lt_add_left g.1 _,Nat.add_le_add_left g.2 _⟩

theorem waste_period {s : Nat} (hs : 0 < s) (b l : Nat) :
    waste s (s*b+l) = waste s l := by
  have e := waste_identity hs (s*b+l)
  rw [append_full hs,Nat.mul_add,Nat.add_assoc,← waste_identity hs l] at e
  exact nat_cancel (nat_cancel e)

theorem append_within_page {s l : Nat} (hs : 0 < s) (h : 0 < waste s l) :
    blocks s (l+1) = blocks s l := by
  have e := Nat.lt_add_of_pos_right (n := l) h
  rw [waste_identity hs] at e
  exact Nat.le_antisymm (fewest_pages e) (pages_mono s hs (Nat.le_succ _))

theorem append_consumes_slot {s l : Nat} (hs : 0 < s) (h : 0 < waste s l) :
    1+waste s (l+1) = waste s l := by
  have e := waste_identity hs (l+1)
  rw [append_within_page hs h,← waste_identity hs l,Nat.add_assoc] at e
  exact nat_cancel e

theorem allocation_growth {s : Nat} (hs : 0 < s) (l : Nat) :
    blocks s (l+1) = blocks s l+1 ↔ waste s l = 0 := by
  constructor
  · intro e
    cases h : waste s l with
    | zero => rfl
    | succ k =>
      have a := append_within_page hs (l := l) (by rw [h]; exact Nat.succ_pos k)
      exact False.elim (Nat.ne_of_lt (Nat.lt_succ_self _) (a.symm.trans e))
  · intro h
    rcases (full_page_iff hs l).mp h with ⟨b,rfl⟩
    rw [aligned_pages hs]
    exact append_on_boundary s b hs

def page (s i : Nat) := blocks s (i+1)-1
def slot (s i : Nat) := i-s*page s i

theorem token_page (s i : Nat) : page s i+1 = blocks s (i+1) := by
  rw [Nat.add_comm]
  exact restore_prefix (positive_allocation (Nat.succ_pos _))

theorem page_range {s : Nat} (hs : 0 < s) (i : Nat) :
    s*page s i ≤ i ∧ i < s*(page s i+1) := by
  have h := (page_interval hs).mp (token_page s i).symm
  exact ⟨Nat.le_of_lt_succ h.1,h.2⟩

theorem address_roundtrip {s : Nat} (hs : 0 < s) (i : Nat) :
    s*page s i+slot s i = i := restore_prefix (page_range hs i).1

theorem offset_range {s : Nat} (hs : 0 < s) (i : Nat) : slot s i < s := by
  have h := (page_range hs i).2
  rw [Nat.mul_succ] at h
  apply Nat.lt_of_add_lt_add_left (n := s*page s i)
  rw [address_roundtrip hs]
  exact h

theorem address_unique {s b o : Nat} (h : o < s) :
    page s (s*b+o) = b ∧ slot s (s*b+o) = o := by
  have hs := Nat.lt_of_le_of_lt (Nat.zero_le _) h
  have e : blocks s (s*b+o+1) = b+1 := by
    apply (page_interval hs).mpr
    rw [Nat.mul_succ]
    exact ⟨Nat.lt_succ_of_le (Nat.le_add_right _ _),Nat.add_lt_add_left h _⟩
  rw [← token_page] at e
  have k := Nat.succ.inj e
  unfold slot
  rw [k]
  exact ⟨rfl, nat_cancel (restore_prefix (Nat.le_add_right _ _))⟩

theorem live_page {s i l : Nat} (hs : 0 < s) (h : i < l) :
    page s i < blocks s l := by
  change page s i+1 ≤ blocks s l
  rw [token_page]
  exact pages_mono _ hs h

theorem address_injective {s i j : Nat} (hs : 0 < s)
    (p : page s i = page s j) (o : slot s i = slot s j) : i = j := by
  have e := address_roundtrip hs i
  rw [p,o,address_roundtrip hs] at e
  exact e.symm

theorem page_table_in_bounds {s i l : Nat} (hs : 0 < s) (h : i < l)
    (table : Nat → Nat) {pool : Nat} (valid : ∀ b, b < blocks s l → table b < pool) :
    s*table (page s i)+slot s i < s*pool := by
  have b := valid _ (live_page hs h)
  have e := Nat.mul_le_mul_left s b
  rw [Nat.mul_succ] at e
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (offset_range hs i) _) e

/-! ## Prefix sharing and copy-on-write

One physical page with k+2 owners loses one owner and the new page
begins with one. An exclusive page is written in place. A batch
transaction records the remaining shared pages and the number of
newly private pages. Logical reference totals count *both* copies.
-/

def cow : Nat → Nat × Nat
  | 0 => (0,0)
  | 1 => (1,0)
  | n+2 => (n+1,1)

theorem cow_conservation (n : Nat) : (cow n).1+(cow n).2 = n := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

theorem cow_copies_iff (n : Nat) : (cow n).2 = 1 ↔ 1 < n := by
  cases n with
  | zero => decide
  | succ n =>
    cases n with
    | zero => decide
    | succ k => exact ⟨fun _ => Nat.succ_lt_succ (Nat.succ_pos k), fun _ => rfl⟩

theorem writer_isolated (n : Nat) (h : 0 < n) :
    (cow n).1 = 1 ∨ (cow n).2 = 1 := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_of_ge (Nat.le_refl _) h)
  | succ n =>
    cases n with
    | zero => exact Or.inl rfl
    | succ k => exact Or.inr rfl

theorem preserves_other_owners {n : Nat} (h : 1 < n) :
    (cow n).1 = n-1 ∧ 0 < (cow n).1 := by
  have e := cow_conservation n
  rw [(cow_copies_iff n).mpr h] at e
  have g : 0 < (cow n).1 := Nat.lt_of_add_lt_add_right (n := 1) (by rw [e]; exact h)
  have a : (cow n).1 = n-1 := by
    have k := congrArg (· - 1) e
    rw [Nat.succ_sub_succ,Nat.sub_zero] at k
    exact k
  exact ⟨a,g⟩

theorem two_writers_detach {n : Nat} (h : 2 < n) :
    (cow (cow n).1).2 = 1 := by
  have e := cow_conservation n
  rw [(cow_copies_iff n).mpr (Nat.lt_trans (by decide) h)] at e
  apply (cow_copies_iff _).mpr
  exact Nat.lt_of_add_lt_add_right (n := 1) (by rw [e]; exact h)

def refsum : List Nat → Nat
  | [] => 0
  | n::ns => n+refsum ns

theorem reference_append (a b : List Nat) :
    refsum (a++b) = refsum a+refsum b := by
  induction a with
  | nil => exact (Nat.zero_add _).symm
  | cons n ns ih =>
    change n+refsum (ns++b) = n+refsum ns+refsum b
    rw [ih,Nat.add_assoc]

theorem cow_anywhere (a b : List Nat) (n : Nat) :
    refsum (a++(cow n).1::(cow n).2::b) = refsum (a++n::b) := by
  rw [reference_append,reference_append]
  change refsum a+((cow n).1+((cow n).2+refsum b)) = refsum a+(n+refsum b)
  rw [← Nat.add_assoc (cow n).1,cow_conservation]

def retain : List Nat → List Nat
  | [] => []
  | n::ns => (n+1)::retain ns

def release : List Nat → List Nat
  | [] => []
  | n::ns => (n-1)::release ns

theorem fork_references (ns : List Nat) :
    refsum (retain ns) = refsum ns+ns.length := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    change n+1+refsum (retain ns) = (n+refsum ns)+(ns.length+1)
    rw [ih,nat_four_swap,Nat.add_comm 1]

theorem release_after_fork (ns : List Nat) : release (retain ns) = ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    change (n+1-1)::release (retain ns) = n::ns
    rw [Nat.succ_sub_succ,Nat.sub_zero,ih]

theorem fork_any_prefix (a b : List Nat) :
    refsum (retain a++b) = refsum (a++b)+a.length := by
  rw [reference_append,reference_append,fork_references,Nat.add_assoc,Nat.add_comm a.length,
      ← Nat.add_assoc]

theorem fork_then_write (n : Nat) (ns : List Nat) :
    refsum ((cow (n+1)).1::(cow (n+1)).2::retain ns) = refsum (n::ns)+(n::ns).length := by
  exact (cow_anywhere [] (retain ns) (n+1)).trans (fork_references (n::ns))

def physical (shares tail : Nat) := shares+tail
def logical (owners shares tail : Nat) := owners*shares+tail

theorem shared_savings (k p t : Nat) :
    physical p t+k*p = logical (k+1) p t := by
  unfold physical logical
  rw [Nat.succ_mul,Nat.add_comm (p+t),Nat.add_assoc]

theorem aligned_prefix_savings {s : Nat} (hs : 0 < s) (p l r : Nat) :
    p+blocks s l+blocks s r+p = blocks s (s*p+l)+blocks s (s*p+r) := by
  rw [append_full hs,append_full hs,Nat.add_assoc (p+blocks s l),Nat.add_comm (blocks s r)]

theorem shared_page_batch (k a b : Nat) :
    (k+1)*a+k*b+b = (k+1)*(a+b) := by
  rw [Nat.add_assoc,← Nat.succ_mul k b, Nat.mul_add]

theorem detached_storage {a b t : Nat} (h : 0 < b) :
    physical (a+b) t < physical (a+b) (t+b) ∧
    physical (a+b) (t+b)-physical (a+b) t = b := by
  unfold physical
  rw [← Nat.add_assoc (a+b) t b]
  exact ⟨Nat.lt_add_of_pos_right h, nat_cancel (restore_prefix (Nat.le_add_right _ _))⟩

theorem detach_keeps_references (k a b t : Nat) :
    logical (k+1) a (logical k b (t+b)) = logical (k+1) (a+b) t := by
  unfold logical
  rw [← shared_page_batch,Nat.add_assoc, Nat.add_assoc, Nat.add_comm b t]

theorem physical_le_logical (k p t : Nat) :
    physical p t ≤ logical (k+1) p t := by
  rw [← shared_savings]
  exact Nat.le_add_right _ _

theorem strict_savings {k p : Nat} (hk : 0 < k) (hp : 0 < p) (t : Nat) :
    physical p t < logical (k+1) p t := by
  rw [← shared_savings]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos hk hp)

/-! ## Finite FP8 dyadics

A format with base B = 2^m has integer magnitude measured in units of
its least positive subnormal. At exponent code e+1 the implicit leading
bit returns and the spacing is 2^e. E4M3 uses the finite-only encoding
with a reserved top fraction. E5M2 reserves the whole top exponent.
The sign bit is kept separate.
-/

def magnitude (b : Nat) : Nat → Nat → Nat
  | 0, f => f
  | e+1, f => 2^e*(b+f)

def code (b e f : Nat) := b*e+f

def valid43 (e f : Nat) : Prop := f < 8 ∧ code 8 e f ≤ 126
def valid52 (e f : Nat) : Prop := f < 4 ∧ code 4 e f ≤ 123

theorem normal_step (b e f : Nat) :
    magnitude b (e+1) (f+1) = magnitude b (e+1) f+2^e := by
  change 2^e*(b+f+1) = 2^e*(b+f)+2^e
  rw [Nat.mul_succ]

theorem subnormal_to_normal (b : Nat) (h : 0 < b) :
    magnitude b 0 (b-1)+1 = magnitude b 1 0 := by
  change b-1+1 = 1*(b+0)
  rw [Nat.add_comm,restore_prefix h,Nat.one_mul,Nat.add_zero]

theorem subnormal_unit_spacing (b f : Nat) :
    magnitude b 0 (f+1)-magnitude b 0 f = 1 :=
  nat_cancel (restore_prefix (Nat.le_add_right f 1))

theorem normal_stride (b e f k : Nat) :
    magnitude b (e+1) (f+k) = magnitude b (e+1) f+2^e*k := by
  change 2^e*(b+(f+k)) = 2^e*(b+f)+2^e*k
  rw [← Nat.add_assoc,Nat.mul_add]

theorem exponent_step (b e f : Nat) :
    magnitude b (e+2) f = 2*magnitude b (e+1) f := by
  change 2^(e+1)*(b+f) = 2*(2^e*(b+f))
  rw [Nat.pow_succ,Nat.mul_comm (2^e)]
  exact Int.ofNat.inj (imul_assoc 2 (.ofNat (2^e)) (.ofNat (b+f)))

theorem carry_to_next (b e : Nat) :
    magnitude b e b = magnitude b (e+1) 0 := by
  cases e with
  | zero =>
    change b = 1*(b+0)
    rw [Nat.one_mul,Nat.add_zero]
  | succ e =>
    rw [exponent_step]
    change 2^e*(b+b) = 2*(2^e*(b+0))
    rw [Nat.add_zero, Nat.mul_add, Nat.succ_mul 1, Nat.one_mul]

theorem binade_boundary_spacing {b : Nat} (h : 0 < b) (e : Nat) :
    magnitude b (e+1) (b-1)+2^e = magnitude b (e+2) 0 := by
  rw [← normal_step, Nat.add_comm (b-1), restore_prefix h,carry_to_next]

theorem fraction_strict (b e : Nat) {f g : Nat} (h : f < g) :
    magnitude b e f < magnitude b e g := by
  cases e with
  | zero => exact h
  | succ e =>
    exact Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left h b) (Nat.pow_pos (by decide))

theorem fraction_mono (b e : Nat) {f g : Nat} (h : f ≤ g) :
    magnitude b e f ≤ magnitude b e g := by
  rcases Nat.eq_or_lt_of_le h with eq|lt
  · rw [eq]; exact Nat.le_refl _
  · exact Nat.le_of_lt (fraction_strict b e lt)

theorem below_next_exponent {b f : Nat} (hf : f < b) (e : Nat) :
    magnitude b e f < magnitude b (e+1) 0 := by
  rw [← carry_to_next]
  exact fraction_strict _ _ hf

theorem exponent_floor (b : Nat) {e d : Nat} (h : e ≤ d) :
    magnitude b e 0 ≤ magnitude b d 0 := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    apply Nat.le_trans ih
    rw [← carry_to_next]
    exact fraction_mono _ _ (Nat.zero_le _)

theorem exponent_strict {b e d f : Nat} (h : e < d) (hf : f < b) (g : Nat) :
    magnitude b e f < magnitude b d g :=
  Nat.lt_of_lt_of_le (below_next_exponent hf _)
    (Nat.le_trans (exponent_floor b h) (fraction_mono _ _ (Nat.zero_le g)))

theorem raw_bin_order {b e d f : Nat} (h : e < d) (hf : f < b) (g : Nat) :
    code b e f < code b d g := by
  have k := Nat.mul_le_mul_left b h
  rw [Nat.mul_succ] at k
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hf _) (Nat.le_trans k (Nat.le_add_right _ _))

theorem encoding_order {b e d f g : Nat} (hf : f < b) (hg : g < b) :
    code b e f < code b d g ↔ magnitude b e f < magnitude b d g := by
  rcases Nat.lt_or_ge e d with a|a
  · exact ⟨fun _ => exponent_strict a hf _,fun _ => raw_bin_order a hf _⟩
  rcases Nat.eq_or_lt_of_le a with v|v
  · rw [v]
    constructor
    · exact fun h => fraction_strict b _ (Nat.lt_of_add_lt_add_left h)
    · intro h
      apply Nat.add_lt_add_left
      exact Nat.lt_of_not_ge (fun k => Nat.not_lt_of_ge (fraction_mono _ _ k) h)
  · exact ⟨fun h => False.elim (Nat.not_lt_of_ge
        (Nat.le_of_lt (raw_bin_order v hg f)) h),
      fun h => False.elim (Nat.not_lt_of_ge (Nat.le_of_lt (exponent_strict v hg f)) h)⟩

theorem encoding_injective {b e d f g : Nat} (hf : f < b) (hg : g < b)
    (h : magnitude b e f = magnitude b d g) : e = d ∧ f = g := by
  have e1 := Nat.le_of_not_gt (fun a : d > e => Nat.ne_of_lt (exponent_strict a hf g) h)
  have e2 := Nat.le_of_not_gt (fun a : e > d => Nat.ne_of_lt (exponent_strict a hg f) h.symm)
  have ed := Nat.le_antisymm e2 e1
  rw [ed] at h
  exact ⟨ed,Nat.le_antisymm
    (Nat.le_of_not_gt (fun a => Nat.ne_of_lt (fraction_strict b d a) h.symm))
    (Nat.le_of_not_gt (fun a => Nat.ne_of_lt (fraction_strict b d a) h))⟩

theorem finite_e4m3_order {e d f g : Nat} (a : valid43 e f) (c : valid43 d g) :
    code 8 e f < code 8 d g ↔ magnitude 8 e f < magnitude 8 d g :=
  encoding_order a.1 c.1

theorem finite_e5m2_order {e d f g : Nat} (a : valid52 e f) (c : valid52 d g) :
    code 4 e f < code 4 d g ↔ magnitude 4 e f < magnitude 4 d g :=
  encoding_order a.1 c.1

theorem normal_positive {b : Nat} (h : 0 < b) (e f : Nat) :
    0 < magnitude b (e+1) f :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))

theorem unique_zero {b : Nat} (h : 0 < b) (e f : Nat) :
    magnitude b e f = 0 ↔ e = 0 ∧ f = 0 := by
  cases e with
  | zero => exact ⟨fun a => ⟨rfl,a⟩, fun a => a.2⟩
  | succ e =>
    exact ⟨fun a => False.elim (Nat.ne_of_lt (normal_positive h e f) a.symm),
      fun a => False.elim (Nat.noConfusion a.1)⟩

theorem exponent_upper_bin {b e f : Nat} (hf : f < b) :
    magnitude b (e+1) f < 2*magnitude b (e+1) 0 := by
  rw [← exponent_step]
  exact below_next_exponent hf _

theorem relative_ulp_bound (b e f : Nat) :
    b*2^e ≤ magnitude b (e+1) f := by
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.le_add_right b f)

theorem e4m3_denominator : magnitude 8 7 0 = 512 := rfl

theorem e5m2_denominator : magnitude 4 15 0 = 65536 := rfl

theorem e4m3_smallest_normal : 64*magnitude 8 1 0 = 512 := rfl

theorem e5m2_smallest_normal : 16384*magnitude 4 1 0 = 65536 := rfl

theorem e4m3_subnormal_range {f : Nat} (h : 0 < f) (k : f < 8) :
    1 ≤ magnitude 8 0 f ∧ magnitude 8 0 f < magnitude 8 1 0 :=
  ⟨h,below_next_exponent k _⟩

theorem e5m2_subnormal_range {f : Nat} (h : 0 < f) (k : f < 4) :
    1 ≤ magnitude 4 0 f ∧ magnitude 4 0 f < magnitude 4 1 0 :=
  ⟨h,below_next_exponent k _⟩

theorem e4m3_top_bin (f : Nat) : valid43 15 f ↔ f ≤ 6 := by
  constructor
  · intro h
    exact Nat.le_of_lt_succ (Nat.lt_of_add_lt_add_left (n := 120) (Nat.lt_succ_of_le h.2))
  · intro h
    exact ⟨Nat.lt_of_le_of_lt h (by decide), Nat.add_le_add_left h 120⟩

theorem e5m2_special (f : Nat) : ¬ valid52 31 f := by
  intro h
  exact Nat.not_lt_of_ge h.2 (Nat.lt_of_lt_of_le (by decide : 123 < 124) (Nat.le_add_right _ f))

theorem e4m3_maximum : magnitude 8 15 6 = 448*512 := rfl

theorem e5m2_maximum : magnitude 4 30 3 = 57344*65536 := rfl

theorem e4m3_range {e f : Nat} (h : valid43 e f) : magnitude 8 e f ≤ 448*512 := by
  rw [← e4m3_maximum]
  exact Nat.le_of_not_gt (fun a => Nat.not_lt_of_ge h.2
    ((encoding_order (by decide : 6 < 8) h.1).mpr a))

theorem e5m2_range {e f : Nat} (h : valid52 e f) : magnitude 4 e f ≤ 57344*65536 := by
  rw [← e5m2_maximum]
  exact Nat.le_of_not_gt (fun a => Nat.not_lt_of_ge h.2
    ((encoding_order (by decide : 3 < 4) h.1).mpr a))

theorem precision_at_one :
    (magnitude 8 7 1-magnitude 8 7 0)*256 =
      magnitude 4 15 1-magnitude 4 15 0 := rfl

theorem subnormal_resolution_ratio : 128*magnitude 8 7 0 = magnitude 4 15 0 := rfl

theorem normal_resolution_ratio (e : Nat) :
    2^(e+8) = 256*2^e := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [Nat.succ_add,Nat.pow_succ,ih,Nat.pow_succ]
    exact Int.ofNat.inj (imul_assoc 256 (.ofNat (2^e)) 2)

theorem common_normal_exact (e f : Nat) :
    128*magnitude 8 (e+1) (2*f) = magnitude 4 (e+8+1) f := by
  change 128*(2^e*(8+2*f)) = 2^(e+8)*(4+f)
  rw [normal_resolution_ratio]
  exact Int.ofNat.inj (poly_eq_of_norm (values [.ofNat (2^e), .ofNat f])
    (128*(var 0*(8+2*var 1))) (256*var 0*(4+var 1)) rfl)

theorem common_subnormal_exact (f : Nat) :
    128*magnitude 8 0 (4+f) = magnitude 4 8 f := rfl

theorem precision_midpoint (e f : Nat) :
    2*magnitude 8 (e+1) (2*f+1) =
      magnitude 8 (e+1) (2*f)+magnitude 8 (e+1) (2*f+2) := by
  rw [normal_step,normal_step,normal_step]
  rw [Nat.succ_mul,Nat.one_mul,nat_four_swap,Nat.add_assoc,Nat.add_assoc]

end ExactCert8.Stability
