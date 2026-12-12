-- SPDX-License-Identifier: Apache-2.0
import QuantizationAttentionRingCore

/-!
# Lorentz kinematics, quantum occupations and radiation

Use c = 1. Every fraction is represented by a numerator and a stated
denominator. Polynomial identities also hold at zero scale, where they
carry no assertion about a quotient.
-/

namespace ExactCert8.Physics

open PExpr

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

/-! ## Boosts in light-cone coordinates

For a positive rational Doppler factor p/q the boost has rows (g,b)
and (b,g) over d. The sign convention is an active boost to the right. -/

def g (p q : Int) := p*p + q*q

def b (p q : Int) := p*p - q*q

def d (p q : Int) := 2*p*q

def energy (p q e x : Int) := (g p q)*e + (b p q)*x

def momentum (p q e x : Int) := (b p q)*e + (g p q)*x

def mass2 (e x : Int) := e*e - x*x

def pairing (e x f y : Int) := e*f - x*y

theorem rapidity_unit (p q : Int) :
    mass2 (g p q) (b p q) = sq (d p q) :=
  poly_eq_of_norm (values [p, q])
    (((var 0*var 0 + var 1*var 1)*(var 0*var 0 + var 1*var 1) - (var 0*var 0 - var 1*var 1)*(var 0*var 0 -
    var 1*var 1)))
    (((2*var 0*var 1)*(2*var 0*var 1))) rfl

theorem rapidity_reversal (p q : Int) :
    b q p = -(b p q) :=
  poly_eq_of_norm (values [p, q])
    ((var 1*var 1 - var 0*var 0))
    (-(var 0*var 0 - var 1*var 1)) rfl

theorem kinetic_numerator (p q : Int) :
    (g p q) - (d p q) = sq (p-q) :=
  poly_eq_of_norm (values [p, q])
    ((var 0*var 0 + var 1*var 1) - (2*var 0*var 1))
    (((var 0-var 1)*(var 0-var 1))) rfl

theorem half_rapidity (p q : Int) :
    (p+q)*(b p q) = (p-q)*((g p q)+(d p q)) :=
  poly_eq_of_norm (values [p, q])
    ((var 0+var 1)*(var 0*var 0 - var 1*var 1))
    ((var 0-var 1)*((var 0*var 0 + var 1*var 1)+(2*var 0*var 1))) rfl

theorem forward_eigenvalue (p q : Int) :
    (g p q)+(b p q) = 2*p*p :=
  poly_eq_of_norm (values [p, q])
    ((var 0*var 0 + var 1*var 1)+(var 0*var 0 - var 1*var 1))
    (2*var 0*var 0) rfl

theorem backward_eigenvalue (p q : Int) :
    (g p q)-(b p q) = 2*q*q :=
  poly_eq_of_norm (values [p, q])
    ((var 0*var 0 + var 1*var 1)-(var 0*var 0 - var 1*var 1))
    (2*var 1*var 1) rfl

theorem light_plus (p q e x : Int) :
    (energy p q e x)+(momentum p q e x) = 2*p*p*(e+x) :=
  poly_eq_of_norm (values [p, q, e, x])
    (((var 0*var 0 + var 1*var 1)*var 2 + (var 0*var 0 - var 1*var 1)*var 3)+((var 0*var 0 - var 1*var
    1)*var 2 + (var 0*var 0 + var 1*var 1)*var 3))
    (2*var 0*var 0*(var 2+var 3)) rfl

theorem light_minus (p q e x : Int) :
    (energy p q e x)-(momentum p q e x) = 2*q*q*(e-x) :=
  poly_eq_of_norm (values [p, q, e, x])
    (((var 0*var 0 + var 1*var 1)*var 2 + (var 0*var 0 - var 1*var 1)*var 3)-((var 0*var 0 - var 1*var
    1)*var 2 + (var 0*var 0 + var 1*var 1)*var 3))
    (2*var 1*var 1*(var 2-var 3)) rfl

theorem minkowski_invariance (p q e x : Int) :
    mass2 (energy p q e x) (momentum p q e x) = (sq (d p q))*(mass2 e x) :=
  poly_eq_of_norm (values [p, q, e, x])
    ((((var 0*var 0 + var 1*var 1)*var 2 + (var 0*var 0 - var 1*var 1)*var 3)*((var 0*var 0 + var 1*var
    1)*var 2 + (var 0*var 0 - var 1*var 1)*var 3) - ((var 0*var 0 - var 1*var 1)*var 2 + (var 0*var 0 +
    var 1*var 1)*var 3)*((var 0*var 0 - var 1*var 1)*var 2 + (var 0*var 0 + var 1*var 1)*var 3)))
    (((2*var 0*var 1)*(2*var 0*var 1))*(var 2*var 2 - var 3*var 3)) rfl

theorem bilinear_invariance (p q e x f y : Int) :
    pairing (energy p q e x) (momentum p q e x) (energy p q f y) (momentum p q f y) =
      (sq (d p q))*(pairing e x f y) :=
  poly_eq_of_norm (values [p, q, e, x, f, y])
    ((((var 0*var 0 + var 1*var 1)*var 2 + (var 0*var 0 - var 1*var 1)*var 3)*((var 0*var 0 + var 1*var
    1)*var 4 + (var 0*var 0 - var 1*var 1)*var 5) - ((var 0*var 0 - var 1*var 1)*var 2 + (var 0*var 0 +
    var 1*var 1)*var 3)*((var 0*var 0 - var 1*var 1)*var 4 + (var 0*var 0 + var 1*var 1)*var 5)))
    (((2*var 0*var 1)*(2*var 0*var 1))*(var 2*var 4 - var 3*var 5)) rfl

theorem oriented_area (p q e x f y : Int) :
    (energy p q e x)*(momentum p q f y)-(momentum p q e x)*(energy p q f y) = (sq (d p q))*(e*y-x*f) :=
  poly_eq_of_norm (values [p, q, e, x, f, y])
    (((var 0*var 0 + var 1*var 1)*var 2 + (var 0*var 0 - var 1*var 1)*var 3)*((var 0*var 0 - var 1*var
    1)*var 4 + (var 0*var 0 + var 1*var 1)*var 5)-((var 0*var 0 - var 1*var 1)*var 2 + (var 0*var 0 + var
    1*var 1)*var 3)*((var 0*var 0 + var 1*var 1)*var 4 + (var 0*var 0 - var 1*var 1)*var 5))
    (((2*var 0*var 1)*(2*var 0*var 1))*(var 2*var 5-var 3*var 4)) rfl

theorem energy_inverse (p q e x : Int) :
    energy q p (energy p q e x) (momentum p q e x) = (sq (d p q))*e :=
  poly_eq_of_norm (values [p, q, e, x])
    (((var 1*var 1 + var 0*var 0)*((var 0*var 0 + var 1*var 1)*var 2 + (var 0*var 0 - var 1*var 1)*var 3) +
    (var 1*var 1 - var 0*var 0)*((var 0*var 0 - var 1*var 1)*var 2 + (var 0*var 0 + var 1*var 1)*var 3)))
    (((2*var 0*var 1)*(2*var 0*var 1))*var 2) rfl

theorem momentum_inverse (p q e x : Int) :
    momentum q p (energy p q e x) (momentum p q e x) = (sq (d p q))*x :=
  poly_eq_of_norm (values [p, q, e, x])
    (((var 1*var 1 - var 0*var 0)*((var 0*var 0 + var 1*var 1)*var 2 + (var 0*var 0 - var 1*var 1)*var 3) +
    (var 1*var 1 + var 0*var 0)*((var 0*var 0 - var 1*var 1)*var 2 + (var 0*var 0 + var 1*var 1)*var 3)))
    (((2*var 0*var 1)*(2*var 0*var 1))*var 3) rfl

theorem rest_energy_gain (p q m : Int) :
    (energy p q m 0)-(d p q)*m = m*(sq (p-q)) :=
  poly_eq_of_norm (values [p, q, m])
    (((var 0*var 0 + var 1*var 1)*var 2 + (var 0*var 0 - var 1*var 1)*0)-(2*var 0*var 1)*var 2)
    (var 2*((var 0-var 1)*(var 0-var 1))) rfl

theorem rest_mass_shell (p q m : Int) :
    mass2 (energy p q m 0) (momentum p q m 0) = sq ((d p q)*m) :=
  poly_eq_of_norm (values [p, q, m])
    ((((var 0*var 0 + var 1*var 1)*var 2 + (var 0*var 0 - var 1*var 1)*0)*((var 0*var 0 + var 1*var 1)*var 2
    + (var 0*var 0 - var 1*var 1)*0) - ((var 0*var 0 - var 1*var 1)*var 2 + (var 0*var 0 + var 1*var
    1)*0)*((var 0*var 0 - var 1*var 1)*var 2 + (var 0*var 0 + var 1*var 1)*0)))
    ((((2*var 0*var 1)*var 2)*((2*var 0*var 1)*var 2))) rfl

theorem energy_superposition (p q e x f y : Int) :
    energy p q (e+f) (x+y) = (energy p q e x)+(energy p q f y) :=
  poly_eq_of_norm (values [p, q, e, x, f, y])
    (((var 0*var 0 + var 1*var 1)*(var 2+var 4) + (var 0*var 0 - var 1*var 1)*(var 3+var 5)))
    (((var 0*var 0 + var 1*var 1)*var 2 + (var 0*var 0 - var 1*var 1)*var 3)+((var 0*var 0 + var 1*var
    1)*var 4 + (var 0*var 0 - var 1*var 1)*var 5)) rfl

theorem momentum_superposition (p q e x f y : Int) :
    momentum p q (e+f) (x+y) = (momentum p q e x)+(momentum p q f y) :=
  poly_eq_of_norm (values [p, q, e, x, f, y])
    (((var 0*var 0 - var 1*var 1)*(var 2+var 4) + (var 0*var 0 + var 1*var 1)*(var 3+var 5)))
    (((var 0*var 0 - var 1*var 1)*var 2 + (var 0*var 0 + var 1*var 1)*var 3)+((var 0*var 0 - var 1*var
    1)*var 4 + (var 0*var 0 + var 1*var 1)*var 5)) rfl

theorem mass_polarization (e x f y : Int) :
    (mass2 (e+f) (x+y))-(mass2 e x)-(mass2 f y) = 2*(pairing e x f y) :=
  poly_eq_of_norm (values [e, x, f, y])
    (((var 0+var 2)*(var 0+var 2) - (var 1+var 3)*(var 1+var 3))-(var 0*var 0 - var 1*var 1)-(var 2*var 2 -
    var 3*var 3))
    (2*(var 0*var 2 - var 1*var 3)) rfl

theorem gram_determinant (e x f y : Int) :
    (sq (pairing e x f y))-(mass2 e x)*(mass2 f y) = sq (e*y-x*f) :=
  poly_eq_of_norm (values [e, x, f, y])
    (((var 0*var 2 - var 1*var 3)*(var 0*var 2 - var 1*var 3))-(var 0*var 0 - var 1*var 1)*(var 2*var 2 -
    var 3*var 3))
    (((var 0*var 3-var 1*var 2)*(var 0*var 3-var 1*var 2))) rfl

theorem comoving_mass (e x f y : Int) :
    mass2 (e*f-x*y) (x*f-e*y) = (mass2 e x)*(mass2 f y) :=
  poly_eq_of_norm (values [e, x, f, y])
    (((var 0*var 2-var 1*var 3)*(var 0*var 2-var 1*var 3) - (var 1*var 2-var 0*var 3)*(var 1*var 2-var 0*var
    3)))
    ((var 0*var 0 - var 1*var 1)*(var 2*var 2 - var 3*var 3)) rfl

theorem mass_lightcone (e x : Int) :
    mass2 e x = (e-x)*(e+x) :=
  poly_eq_of_norm (values [e, x])
    ((var 0*var 0 - var 1*var 1))
    ((var 0-var 1)*(var 0+var 1)) rfl

theorem two_photon_mass (a b : Int) :
    mass2 (a+b) (a-b) = 4*a*b :=
  poly_eq_of_norm (values [a, b])
    (((var 0+var 1)*(var 0+var 1) - (var 0-var 1)*(var 0-var 1)))
    (4*var 0*var 1) rfl

theorem collinear_light_mass {a b : Int} (ha : 0 < a) (hb : 0 < b) :
    mass2 (a+b) (a+b) = 0 ∧ 0 < mass2 (a+b) (a-b) := by
  rw [two_photon_mass]
  exact ⟨isub_self _, imul_pos_af (imul_pos_af (by decide) ha) hb⟩

theorem transverse_shell (p q e x y z : Int) :
    (mass2 (energy p q e x) (momentum p q e x))-(sq ((d p q)*y))-(sq ((d p q)*z)) =
      (sq (d p q))*((mass2 e x)-y*y-z*z) :=
  poly_eq_of_norm (values [p, q, e, x, y, z])
    ((((var 0*var 0 + var 1*var 1)*var 2 + (var 0*var 0 - var 1*var 1)*var 3)*((var 0*var 0 + var 1*var
    1)*var 2 + (var 0*var 0 - var 1*var 1)*var 3) - ((var 0*var 0 - var 1*var 1)*var 2 + (var 0*var 0 +
    var 1*var 1)*var 3)*((var 0*var 0 - var 1*var 1)*var 2 + (var 0*var 0 + var 1*var 1)*var 3))-(((2*var
    0*var 1)*var 4)*((2*var 0*var 1)*var 4))-(((2*var 0*var 1)*var 5)*((2*var 0*var 1)*var 5)))
    (((2*var 0*var 1)*(2*var 0*var 1))*((var 2*var 2 - var 3*var 3)-var 4*var 4-var 5*var 5)) rfl

theorem boost_homogeneity (p q k e x : Int) :
    (energy (k*p) (k*q) e x)*(d p q) = (energy p q e x)*(d (k*p) (k*q)) :=
  poly_eq_of_norm (values [p, q, k, e, x])
    ((((var 2*var 0)*(var 2*var 0) + (var 2*var 1)*(var 2*var 1))*var 3 + ((var 2*var 0)*(var 2*var 0) -
    (var 2*var 1)*(var 2*var 1))*var 4)*(2*var 0*var 1))
    (((var 0*var 0 + var 1*var 1)*var 3 + (var 0*var 0 - var 1*var 1)*var 4)*(2*(var 2*var 0)*(var 2*var
    1))) rfl

theorem scale_positive {p q : Int} (hp : 0 < p) (hq : 0 < q) : 0 < d p q :=
  imul_pos_af (imul_pos_af (by decide) hp) hq

theorem gamma_ge_one (p q : Int) : d p q ≤ g p q := by
  apply ile_of_sub_nonneg
  rw [kinetic_numerator]
  exact isq_nonneg_af _

theorem gamma_gt_one {p q : Int} (h : p ≠ q) : d p q < g p q := by
  apply lt_of_gap
  rw [kinetic_numerator]
  exact isq_pos_of_ne_zero_af (fun he => h (isub_eq_zero_iff.mp he))

theorem gamma_one_iff (p q : Int) : g p q = d p q ↔ p = q := by
  constructor
  · intro h
    by_cases he : p = q
    · exact he
    · exact False.elim (exclude_le (gamma_gt_one he) (h ▸ ile_refl_af _))
  · intro h
    apply isub_eq_zero_iff.mp
    rw [kinetic_numerator, h, isub_self]
    rfl

theorem boost_on_shell {e x m : Int} (h : mass2 e x = sq m) (p q : Int) :
    mass2 (energy p q e x) (momentum p q e x) = sq (d p q*m) := by
  rw [minkowski_invariance, h]
  exact imul_four_swap _ _ _ _

theorem future_lightcone {e x p : Int} (hp : p ≠ 0) (hx : 0 < e+x) (q : Int) :
    0 < energy p q e x + momentum p q e x := by
  rw [light_plus, imul_assoc 2 p p]
  exact imul_pos_af (imul_pos_af (by decide) (isq_pos_of_ne_zero_af hp)) hx

theorem timelike_preserved {p q e x : Int} (hp : 0 < p) (hq : 0 < q)
    (h : 0 < mass2 e x) : 0 < mass2 (energy p q e x) (momentum p q e x) := by
  rw [minkowski_invariance]
  exact imul_pos_af (isq_pos_of_ne_zero_af (pos_ne (scale_positive hp hq))) h

/-! ## Composition and velocity addition

A speed a/b is subluminal when both b+a and b-a are positive.
A product of rapidity factors multiplies the two light-cone eigenvalues. -/

def vel (a u c v : Int) := a*v + u*c

def base (a u c v : Int) := u*v + a*c

def Slow (a u : Int) := 0 < u+a ∧ 0 < u-a

theorem add_plus (a u c v : Int) :
    (base a u c v)+(vel a u c v) = (u+a)*(v+c) :=
  poly_eq_of_norm (values [a, u, c, v])
    ((var 1*var 3 + var 0*var 2)+(var 0*var 3 + var 1*var 2))
    ((var 1+var 0)*(var 3+var 2)) rfl

theorem add_minus (a u c v : Int) :
    (base a u c v)-(vel a u c v) = (u-a)*(v-c) :=
  poly_eq_of_norm (values [a, u, c, v])
    ((var 1*var 3 + var 0*var 2)-(var 0*var 3 + var 1*var 2))
    ((var 1-var 0)*(var 3-var 2)) rfl

theorem add_mass (a u c v : Int) :
    mass2 (base a u c v) (vel a u c v) = (mass2 u a)*(mass2 v c) :=
  poly_eq_of_norm (values [a, u, c, v])
    (((var 1*var 3 + var 0*var 2)*(var 1*var 3 + var 0*var 2) - (var 0*var 3 + var 1*var 2)*(var 0*var 3 +
    var 1*var 2)))
    ((var 1*var 1 - var 0*var 0)*(var 3*var 3 - var 2*var 2)) rfl

theorem add_comm (a u c v : Int) :
    vel a u c v = vel c v a u :=
  poly_eq_of_norm (values [a, u, c, v])
    ((var 0*var 3 + var 1*var 2))
    ((var 2*var 1 + var 3*var 0)) rfl

theorem den_comm (a u c v : Int) :
    base a u c v = base c v a u :=
  poly_eq_of_norm (values [a, u, c, v])
    ((var 1*var 3 + var 0*var 2))
    ((var 3*var 1 + var 2*var 0)) rfl

theorem add_assoc (a u c v f w : Int) :
    vel (vel a u c v) (base a u c v) f w = vel a u (vel c v f w) (base c v f w) :=
  poly_eq_of_norm (values [a, u, c, v, f, w])
    (((var 0*var 3 + var 1*var 2)*var 5 + (var 1*var 3 + var 0*var 2)*var 4))
    ((var 0*(var 3*var 5 + var 2*var 4) + var 1*(var 2*var 5 + var 3*var 4))) rfl

theorem den_assoc (a u c v f w : Int) :
    base (vel a u c v) (base a u c v) f w = base a u (vel c v f w) (base c v f w) :=
  poly_eq_of_norm (values [a, u, c, v, f, w])
    (((var 1*var 3 + var 0*var 2)*var 5 + (var 0*var 3 + var 1*var 2)*var 4))
    ((var 1*(var 3*var 5 + var 2*var 4) + var 0*(var 2*var 5 + var 3*var 4))) rfl

theorem velocity_inverse (a u : Int) :
    vel a u (-a) u = 0 :=
  poly_eq_of_norm (values [a, u])
    ((var 0*var 1 + var 1*(-var 0)))
    (0) rfl

theorem inverse_scale (a u : Int) :
    base a u (-a) u = mass2 u a :=
  poly_eq_of_norm (values [a, u])
    ((var 1*var 1 + var 0*(-var 0)))
    ((var 1*var 1 - var 0*var 0)) rfl

theorem undo_velocity (a u c v : Int) :
    vel (vel a u c v) (base a u c v) (-c) v = a*(mass2 v c) :=
  poly_eq_of_norm (values [a, u, c, v])
    (((var 0*var 3 + var 1*var 2)*var 3 + (var 1*var 3 + var 0*var 2)*(-var 2)))
    (var 0*(var 3*var 3 - var 2*var 2)) rfl

theorem undo_denominator (a u c v : Int) :
    base (vel a u c v) (base a u c v) (-c) v = u*(mass2 v c) :=
  poly_eq_of_norm (values [a, u, c, v])
    (((var 1*var 3 + var 0*var 2)*var 3 + (var 0*var 3 + var 1*var 2)*(-var 2)))
    (var 1*(var 3*var 3 - var 2*var 2)) rfl

theorem speed_increase (a u c v : Int) :
    u*(vel a u c v)-a*(base a u c v) = c*(mass2 u a) :=
  poly_eq_of_norm (values [a, u, c, v])
    (var 1*(var 0*var 3 + var 1*var 2)-var 0*(var 1*var 3 + var 0*var 2))
    (var 2*(var 1*var 1 - var 0*var 0)) rfl

theorem velocity_secant (a u c v f w : Int) :
    (vel a u c v)*(base f w c v)-(vel f w c v)*(base a u c v) = (a*w-f*u)*(mass2 v c) :=
  poly_eq_of_norm (values [a, u, c, v, f, w])
    ((var 0*var 3 + var 1*var 2)*(var 5*var 3 + var 4*var 2)-(var 4*var 3 + var 5*var 2)*(var 1*var 3 + var
    0*var 2))
    ((var 0*var 5-var 4*var 1)*(var 3*var 3 - var 2*var 2)) rfl

theorem velocity_double (a u : Int) :
    vel a u a u = 2*a*u :=
  poly_eq_of_norm (values [a, u])
    ((var 0*var 1 + var 1*var 0))
    (2*var 0*var 1) rfl

theorem velocity_triple (a u : Int) :
    vel (vel a u a u) (base a u a u) a u = a*(3*u*u+a*a) :=
  poly_eq_of_norm (values [a, u])
    (((var 0*var 1 + var 1*var 0)*var 1 + (var 1*var 1 + var 0*var 0)*var 0))
    (var 0*(3*var 1*var 1+var 0*var 0)) rfl

theorem velocity_triple_scale (a u : Int) :
    base (vel a u a u) (base a u a u) a u = u*(u*u+3*a*a) :=
  poly_eq_of_norm (values [a, u])
    (((var 1*var 1 + var 0*var 0)*var 1 + (var 0*var 1 + var 1*var 0)*var 0))
    (var 1*(var 1*var 1+3*var 0*var 0)) rfl

theorem coflow_light (a u v : Int) :
    vel a u v v = base a u v v :=
  poly_eq_of_norm (values [a, u, v])
    ((var 0*var 2 + var 1*var 2))
    ((var 1*var 2 + var 0*var 2)) rfl

theorem counterflow_light (a u v : Int) :
    vel a u (-v) v = -(base a u (-v) v) :=
  poly_eq_of_norm (values [a, u, v])
    ((var 0*var 2 + var 1*(-var 2)))
    (-(var 1*var 2 + var 0*(-var 2))) rfl

theorem galilean_correction (a u c v : Int) :
    u*v*(vel a u c v)-(a*v+u*c)*(base a u c v) = -a*c*(a*v+u*c) :=
  poly_eq_of_norm (values [a, u, c, v])
    (var 1*var 3*(var 0*var 3 + var 1*var 2)-(var 0*var 3+var 1*var 2)*(var 1*var 3 + var 0*var 2))
    (-var 0*var 2*(var 0*var 3+var 1*var 2)) rfl

theorem velocity_rescale (k l a u c v : Int) :
    vel (k*a) (k*u) (l*c) (l*v) = k*l*(vel a u c v) :=
  poly_eq_of_norm (values [k, l, a, u, c, v])
    (((var 0*var 2)*(var 1*var 5) + (var 0*var 3)*(var 1*var 4)))
    (var 0*var 1*(var 2*var 5 + var 3*var 4)) rfl

theorem base_rescale (k l a u c v : Int) :
    base (k*a) (k*u) (l*c) (l*v) = k*l*(base a u c v) :=
  poly_eq_of_norm (values [k, l, a, u, c, v])
    (((var 0*var 3)*(var 1*var 5) + (var 0*var 2)*(var 1*var 4)))
    (var 0*var 1*(var 3*var 5 + var 2*var 4)) rfl

theorem boost_compose_cos (p q r s : Int) :
    base (b p q) (g p q) (b r s) (g r s) = 2*(g (p*r) (q*s)) :=
  poly_eq_of_norm (values [p, q, r, s])
    (((var 0*var 0 + var 1*var 1)*(var 2*var 2 + var 3*var 3) + (var 0*var 0 - var 1*var 1)*(var 2*var 2 -
    var 3*var 3)))
    (2*((var 0*var 2)*(var 0*var 2) + (var 1*var 3)*(var 1*var 3))) rfl

theorem boost_compose_sin (p q r s : Int) :
    vel (b p q) (g p q) (b r s) (g r s) = 2*(b (p*r) (q*s)) :=
  poly_eq_of_norm (values [p, q, r, s])
    (((var 0*var 0 - var 1*var 1)*(var 2*var 2 + var 3*var 3) + (var 0*var 0 + var 1*var 1)*(var 2*var 2 -
    var 3*var 3)))
    (2*((var 0*var 2)*(var 0*var 2) - (var 1*var 3)*(var 1*var 3))) rfl

theorem boost_compose_scale (p q r s : Int) :
    (d p q)*(d r s) = 2*(d (p*r) (q*s)) :=
  poly_eq_of_norm (values [p, q, r, s])
    ((2*var 0*var 1)*(2*var 2*var 3))
    (2*(2*(var 0*var 2)*(var 1*var 3))) rfl

theorem boost_compose_energy (p q r s e x : Int) :
    energy p q (energy r s e x) (momentum r s e x) = 2*(energy (p*r) (q*s) e x) :=
  poly_eq_of_norm (values [p, q, r, s, e, x])
    (((var 0*var 0 + var 1*var 1)*((var 2*var 2 + var 3*var 3)*var 4 + (var 2*var 2 - var 3*var 3)*var 5) +
    (var 0*var 0 - var 1*var 1)*((var 2*var 2 - var 3*var 3)*var 4 + (var 2*var 2 + var 3*var 3)*var 5)))
    (2*(((var 0*var 2)*(var 0*var 2) + (var 1*var 3)*(var 1*var 3))*var 4 + ((var 0*var 2)*(var 0*var 2) -
    (var 1*var 3)*(var 1*var 3))*var 5)) rfl

theorem boost_compose_momentum (p q r s e x : Int) :
    momentum p q (energy r s e x) (momentum r s e x) = 2*(momentum (p*r) (q*s) e x) :=
  poly_eq_of_norm (values [p, q, r, s, e, x])
    (((var 0*var 0 - var 1*var 1)*((var 2*var 2 + var 3*var 3)*var 4 + (var 2*var 2 - var 3*var 3)*var 5) +
    (var 0*var 0 + var 1*var 1)*((var 2*var 2 - var 3*var 3)*var 4 + (var 2*var 2 + var 3*var 3)*var 5)))
    (2*(((var 0*var 2)*(var 0*var 2) - (var 1*var 3)*(var 1*var 3))*var 4 + ((var 0*var 2)*(var 0*var 2) +
    (var 1*var 3)*(var 1*var 3))*var 5)) rfl

theorem doppler_forward (p q e : Int) :
    q*(energy p q e e) = p*(d p q)*e :=
  poly_eq_of_norm (values [p, q, e])
    (var 1*((var 0*var 0 + var 1*var 1)*var 2 + (var 0*var 0 - var 1*var 1)*var 2))
    (var 0*(2*var 0*var 1)*var 2) rfl

theorem doppler_backward (p q e : Int) :
    p*(energy p q e (-e)) = q*(d p q)*e :=
  poly_eq_of_norm (values [p, q, e])
    (var 0*((var 0*var 0 + var 1*var 1)*var 2 + (var 0*var 0 - var 1*var 1)*(-var 2)))
    (var 1*(2*var 0*var 1)*var 2) rfl

theorem doppler_product (p q e : Int) :
    (energy p q e e)*(energy p q e (-e)) = sq ((d p q)*e) :=
  poly_eq_of_norm (values [p, q, e])
    (((var 0*var 0 + var 1*var 1)*var 2 + (var 0*var 0 - var 1*var 1)*var 2)*((var 0*var 0 + var 1*var
    1)*var 2 + (var 0*var 0 - var 1*var 1)*(-var 2)))
    ((((2*var 0*var 1)*var 2)*((2*var 0*var 1)*var 2))) rfl

theorem doppler_multiplicative (p q r s e : Int) :
    q*s*(energy p q (energy r s e e) (momentum r s e e)) = p*r*(d p q)*(d r s)*e :=
  poly_eq_of_norm (values [p, q, r, s, e])
    (var 1*var 3*((var 0*var 0 + var 1*var 1)*((var 2*var 2 + var 3*var 3)*var 4 + (var 2*var 2 - var 3*var
    3)*var 4) + (var 0*var 0 - var 1*var 1)*((var 2*var 2 - var 3*var 3)*var 4 + (var 2*var 2 + var 3*var
    3)*var 4)))
    (var 0*var 2*(2*var 0*var 1)*(2*var 2*var 3)*var 4) rfl

theorem doppler_square (p q : Int) :
    q*q*((g p q)+(b p q)) = p*p*((g p q)-(b p q)) :=
  poly_eq_of_norm (values [p, q])
    (var 1*var 1*((var 0*var 0 + var 1*var 1)+(var 0*var 0 - var 1*var 1)))
    (var 0*var 0*((var 0*var 0 + var 1*var 1)-(var 0*var 0 - var 1*var 1))) rfl

theorem doppler_difference (p q r s : Int) :
    (b p q)*(g r s)-(b r s)*(g p q) = 2*(p*s-q*r)*(p*s+q*r) :=
  poly_eq_of_norm (values [p, q, r, s])
    ((var 0*var 0 - var 1*var 1)*(var 2*var 2 + var 3*var 3)-(var 2*var 2 - var 3*var 3)*(var 0*var 0 + var
    1*var 1))
    (2*(var 0*var 3-var 1*var 2)*(var 0*var 3+var 1*var 2)) rfl

theorem doppler_cancel (p q e : Int) :
    energy (p*q) (q*p) e e = (d (p*q) (q*p))*e :=
  poly_eq_of_norm (values [p, q, e])
    ((((var 0*var 1)*(var 0*var 1) + (var 1*var 0)*(var 1*var 0))*var 2 + ((var 0*var 1)*(var 0*var 1) -
    (var 1*var 0)*(var 1*var 0))*var 2))
    ((2*(var 0*var 1)*(var 1*var 0))*var 2) rfl

theorem redshift_compound (p q r s : Int) :
    p*r-q*s = (p-q)*s + q*(r-s) + (p-q)*(r-s) :=
  poly_eq_of_norm (values [p, q, r, s])
    (var 0*var 2-var 1*var 3)
    ((var 0-var 1)*var 3 + var 1*(var 2-var 3) + (var 0-var 1)*(var 2-var 3)) rfl

theorem velocity_closure {a u c v : Int} (h : Slow a u) (k : Slow c v) :
    Slow (vel a u c v) (base a u c v) := by
  unfold Slow
  rw [add_plus, add_minus]
  exact ⟨imul_pos_af h.1 k.1, imul_pos_af h.2 k.2⟩

theorem slow_mass {a u : Int} (h : Slow a u) : 0 < mass2 u a := by
  rw [mass_lightcone]
  exact imul_pos_af h.2 h.1

theorem velocity_monotone {a u c v f w : Int} (k : Slow c v) (h : f*u < a*w) :
    vel f w c v * base a u c v < vel a u c v * base f w c v := by
  apply lt_of_gap
  rw [velocity_secant]
  exact imul_pos_af (gap_pos h) (slow_mass k)

theorem velocity_accelerate {a u c : Int} (h : Slow a u) (hc : 0 < c) (v : Int) :
    a * base a u c v < u * vel a u c v := by
  apply lt_of_gap
  rw [speed_increase]
  exact imul_pos_af hc (slow_mass h)

theorem boost_is_slow {p q : Int} (hp : 0 < p) (hq : 0 < q) : Slow (b p q) (g p q) := by
  unfold Slow
  rw [forward_eigenvalue, backward_eigenvalue]
  exact ⟨imul_pos_af (imul_pos_af (by decide) hp) hp, imul_pos_af (imul_pos_af (by decide) hq) hq⟩

theorem slow_den_positive {a u : Int} (h : Slow a u) : 0 < u := by
  apply unscale_lt (a := 2) (by decide)
  rw [imul_zero, itwo_mul]
  have hp := ilt_add_pos_nonneg h.1 (pos_nonneg h.2)
  rw [Int.sub_eq_add_neg, iadd_four_swap, iadd_neg_right, iadd_zero] at hp
  exact hp

theorem composed_den_positive {a u c v : Int} (h : Slow a u) (k : Slow c v) :
    0 < base a u c v := slow_den_positive (velocity_closure h k)

/-! ## Compton scattering from a particle initially at rest

The outgoing photon direction is (a/c,t/c), with a²+t²=c². The
incident and outgoing photon energies e and f share the mass unit m.
The recoil has energy r and spatial numerators x and y over c. -/

def r (m e f : Int) := m + e - f

def x (c a e f : Int) := c*e - a*f

def y (t f : Int) := -t*f

def scatter (m c a e f : Int) := m*c*(e-f) - e*f*(c-a)

def scDen (m c a e : Int) := m*c + e*(c-a)

theorem compton_energy (m e f : Int) :
    (r m e f)+f = m+e :=
  poly_eq_of_norm (values [m, e, f])
    ((var 0 + var 1 - var 2)+var 2)
    (var 0+var 1) rfl

theorem compton_longitudinal (c a e f : Int) :
    (x c a e f)+a*f = c*e :=
  poly_eq_of_norm (values [c, a, e, f])
    ((var 0*var 2 - var 1*var 3)+var 1*var 3)
    (var 0*var 2) rfl

theorem compton_transverse (t f : Int) :
    (y t f)+t*f = 0 :=
  poly_eq_of_norm (values [t, f])
    ((-var 0*var 1)+var 0*var 1)
    (0) rfl

theorem outgoing_null_defect (a t c f : Int) :
    (sq (c*f))-(sq (a*f))-(sq (t*f)) = (sq f)*((sq c)-(sq a)-(sq t)) :=
  poly_eq_of_norm (values [a, t, c, f])
    (((var 2*var 3)*(var 2*var 3))-((var 0*var 3)*(var 0*var 3))-((var 1*var 3)*(var 1*var 3)))
    ((var 3*var 3)*((var 2*var 2)-(var 0*var 0)-(var 1*var 1))) rfl

theorem recoil_square (c a t e f : Int) :
    (sq (x c a e f))+(sq (y t f)) = (sq (c*(e-f)))+2*c*e*f*(c-a)+(a*a+t*t-c*c)*f*f :=
  poly_eq_of_norm (values [c, a, t, e, f])
    (((var 0*var 3 - var 1*var 4)*(var 0*var 3 - var 1*var 4))+((-var 2*var 4)*(-var 2*var 4)))
    (((var 0*(var 3-var 4))*(var 0*(var 3-var 4)))+2*var 0*var 3*var 4*(var 0-var 1)+(var 1*var 1+var 2*var
    2-var 0*var 0)*var 4*var 4) rfl

theorem compton_shell_defect (m c a t e f : Int) :
    (sq (c*(r m e f)))-(sq (x c a e f))-(sq (y t f))-(sq (c*m)) =
      2*c*(scatter m c a e f)-(a*a+t*t-c*c)*f*f :=
  poly_eq_of_norm (values [m, c, a, t, e, f])
    (((var 1*(var 0 + var 4 - var 5))*(var 1*(var 0 + var 4 - var 5)))-((var 1*var 4 - var 2*var 5)*(var
    1*var 4 - var 2*var 5))-((-var 3*var 5)*(-var 3*var 5))-((var 1*var 0)*(var 1*var 0)))
    (2*var 1*(var 0*var 1*(var 4-var 5) - var 4*var 5*(var 1-var 2))-(var 2*var 2+var 3*var 3-var 1*var
    1)*var 5*var 5) rfl

theorem compton_elimination (m c a e f : Int) :
    scatter m c a e f = m*c*e-(scDen m c a e)*f :=
  poly_eq_of_norm (values [m, c, a, e, f])
    ((var 0*var 1*(var 3-var 4) - var 3*var 4*(var 1-var 2)))
    (var 0*var 1*var 3-(var 0*var 1 + var 3*(var 1-var 2))*var 4) rfl

/-! With incident and outgoing wavelengths l and u in units where
the photon energy times wavelength is h, clear both energy factors
from the scattering equation. -/

theorem wavelength_shift {m c a e f h l u : Int} (he : e ≠ 0) (hf : f ≠ 0)
    (hl : e*l = h) (hu : f*u = h) (hs : scatter m c a e f = 0) :
    m*c*(u-l) = h*(c-a) := by
  have g : e*(f*(m*c*(u-l))) = m*c*(e*(f*u)-f*(e*l)) :=
    poly_eq_of_norm (values [e,f,m,c,u,l])
      (var 0*(var 1*(var 2*var 3*(var 4-var 5))))
      (var 2*var 3*(var 0*(var 1*var 4)-var 1*(var 0*var 5))) rfl
  apply imul_cancel_ne_zero_af hf
  apply imul_cancel_ne_zero_af he
  rw [g, hl, hu, ← isub_mul, ← imul_assoc, isub_eq_zero_iff.mp hs]
  rw [imul_assoc, imul_assoc, imul_comm (c-a) h]

theorem compton_forward (m c e f : Int) :
    scatter m c c e f = m*c*(e-f) :=
  poly_eq_of_norm (values [m, c, e, f])
    ((var 0*var 1*(var 2-var 3) - var 2*var 3*(var 1-var 1)))
    (var 0*var 1*(var 2-var 3)) rfl

theorem compton_back (m c e f : Int) :
    scatter m c (-c) e f = c*(m*e-(m+2*e)*f) :=
  poly_eq_of_norm (values [m, c, e, f])
    ((var 0*var 1*(var 2-var 3) - var 2*var 3*(var 1-(-var 1))))
    (var 1*(var 0*var 2-(var 0+2*var 2)*var 3)) rfl

theorem compton_right_angle (m c e f : Int) :
    scatter m c 0 e f = c*(m*e-(m+e)*f) :=
  poly_eq_of_norm (values [m, c, e, f])
    ((var 0*var 1*(var 2-var 3) - var 2*var 3*(var 1-0)))
    (var 1*(var 0*var 2-(var 0+var 2)*var 3)) rfl

theorem compton_angle_gap (m c a u e : Int) :
    m*c*e*(scDen m c a e)-m*c*e*(scDen m c u e) = m*c*e*e*(u-a) :=
  poly_eq_of_norm (values [m, c, a, u, e])
    (var 0*var 1*var 4*(var 0*var 1 + var 4*(var 1-var 2))-var 0*var 1*var 4*(var 0*var 1 + var 4*(var 1-var
    3)))
    (var 0*var 1*var 4*var 4*(var 3-var 2)) rfl

theorem compton_loss (m c a e : Int) :
    e*(scDen m c a e)-m*c*e = (sq e)*(c-a) :=
  poly_eq_of_norm (values [m, c, a, e])
    (var 3*(var 0*var 1 + var 3*(var 1-var 2))-var 0*var 1*var 3)
    ((var 3*var 3)*(var 1-var 2)) rfl

theorem backscatter_ceiling {m c e f : Int} (hm : 0 < m) (he : 0 ≤ e) (hc : c ≠ 0)
    (hs : scatter m c (-c) e f = 0) : 2*f < m := by
  rw [compton_back] at hs
  have h := isub_eq_zero_iff.mp (imul_cancel_ne_zero_af hc (hs.trans (imul_zero _).symm))
  apply unscale_lt (ilt_add_pos_nonneg hm (imul_nonneg_af (by decide : (0:Int) ≤ 2) he))
  apply lt_of_gap
  have g : (m+2*e)*m - (m+2*e)*(2*f) = sq m + 2*(m*e-(m+2*e)*f) :=
    poly_eq_of_norm (values [m,e,f])
      ((var 0+2*var 1)*var 0 - (var 0+2*var 1)*(2*var 2))
      (var 0*var 0 + 2*(var 0*var 1-(var 0+2*var 1)*var 2)) rfl
  rw [g, h, isub_self, imul_zero, iadd_zero]
  exact isq_pos_of_ne_zero_af (pos_ne hm)

theorem recoil_kinetic (m e f : Int) :
    (sq (r m e f))-(sq m) = (e-f)*(2*m+e-f) :=
  poly_eq_of_norm (values [m, e, f])
    (((var 0 + var 1 - var 2)*(var 0 + var 1 - var 2))-(var 0*var 0))
    ((var 1-var 2)*(2*var 0+var 1-var 2)) rfl

theorem photon_pair_angle (c a t e f : Int) :
    (sq (c*(e+f)))-(sq (c*e+a*f))-(sq (t*f)) = 2*c*e*f*(c-a)+(c*c-a*a-t*t)*f*f :=
  poly_eq_of_norm (values [c, a, t, e, f])
    (((var 0*(var 3+var 4))*(var 0*(var 3+var 4)))-((var 0*var 3+var 1*var 4)*(var 0*var 3+var 1*var
    4))-((var 2*var 4)*(var 2*var 4)))
    (2*var 0*var 3*var 4*(var 0-var 1)+(var 0*var 0-var 1*var 1-var 2*var 2)*var 4*var 4) rfl

theorem compton_on_shell {m c a t e f : Int}
    (h : a*a+t*t = c*c) (k : scatter m c a e f = 0) :
    sq (c*r m e f)-sq (x c a e f)-sq (y t f) = sq (c*m) := by
  apply isub_eq_zero_iff.mp
  rw [compton_shell_defect, k, imul_zero, h, isub_self, izero_mul, izero_mul, isub_self]

theorem compton_converse {m c a t e f : Int}
    (hc : 0 < c) (h : a*a+t*t = c*c)
    (k : sq (c*r m e f)-sq (x c a e f)-sq (y t f) = sq (c*m)) :
    scatter m c a e f = 0 := by
  apply imul_cancel_ne_zero_af (pos_ne (imul_pos_af (by decide : (0 : Int) < 2) hc))
  have hs := compton_shell_defect m c a t e f
  rw [k, isub_self, h, isub_self, izero_mul, izero_mul, Int.sub_eq_add_neg,
      show -(0 : Int) = 0 from rfl, iadd_zero] at hs
  rw [imul_zero]
  exact hs.symm

theorem scattered_frequency {m c a e f : Int} :
    scatter m c a e f = 0 ↔ m*c*e = scDen m c a e*f := by
  rw [compton_elimination]
  exact isub_eq_zero_iff

theorem scatter_den_positive {m c a e : Int} (hm : 0 < m) (hc : 0 < c) (he : 0 ≤ e)
    (ha : a ≤ c) : 0 < scDen m c a e :=
  ilt_add_pos_nonneg (imul_pos_af hm hc) (imul_nonneg_af he (isub_nonneg_of_le ha))

theorem nonforward_redshift {m c a e f : Int} (hm : 0 < m) (hc : 0 < c)
    (ha : a < c) (he : 0 < e) (hf : 0 < f) (h : scatter m c a e f = 0) : f < e := by
  apply unscale_lt (imul_pos_af hm hc)
  apply lt_of_gap
  rw [← imul_sub, isub_eq_zero_iff.mp h]
  exact imul_pos_af (imul_pos_af he hf) (gap_pos ha)

theorem elastic_forward {m c e f : Int} (hm : 0 < m) (hc : 0 < c)
    (h : scatter m c c e f = 0) : e = f := by
  rw [compton_forward] at h
  exact isub_eq_zero_iff.mp (imul_cancel_ne_zero_af (pos_ne (imul_pos_af hm hc))
    (h.trans (imul_zero _).symm))

theorem compton_right_angle_event :
    scatter 6 1 0 3 2 = 0 ∧ sq (r 6 3 2) - sq (x 1 0 3 2) - sq (y 1 2) = sq 6 :=
  ⟨rfl, rfl⟩

/-! ## Pair production and forbidden single-photon processes

At the four-mass threshold the square of the total four-momentum
equals 16 m². In the fixed-target calculation one incident proton
is stationary. In the collider the beams have opposite momenta. -/

def fixed (m e : Int) := 2*m*m + 2*m*e

def collider (e : Int) := 4*e*e

def need (m : Int) := (sq (4*m))

theorem collider_invariant (e x : Int) :
    mass2 (e+e) (x+(-x)) = collider e :=
  poly_eq_of_norm (values [e, x])
    (((var 0+var 0)*(var 0+var 0) - (var 1+(-var 1))*(var 1+(-var 1))))
    ((4*var 0*var 0)) rfl

theorem fixed_target_reduction (m e x : Int) :
    (mass2 (e+m) x)-(fixed m e) = (mass2 e x)-m*m :=
  poly_eq_of_norm (values [m, e, x])
    (((var 1+var 0)*(var 1+var 0) - var 2*var 2)-(2*var 0*var 0 + 2*var 0*var 1))
    ((var 1*var 1 - var 2*var 2)-var 0*var 0) rfl

theorem collider_gap (m e : Int) :
    (collider e)-(need m) = 4*(e-2*m)*(e+2*m) :=
  poly_eq_of_norm (values [m, e])
    ((4*var 1*var 1)-(((4*var 0)*(4*var 0))))
    (4*(var 1-2*var 0)*(var 1+2*var 0)) rfl

theorem fixed_target_gap (m e : Int) :
    (fixed m e)-(need m) = 2*m*(e-7*m) :=
  poly_eq_of_norm (values [m, e])
    ((2*var 0*var 0 + 2*var 0*var 1)-(((4*var 0)*(4*var 0))))
    (2*var 0*(var 1-7*var 0)) rfl

theorem threshold_collider (m : Int) :
    collider (2*m) = need m :=
  poly_eq_of_norm (values [m])
    ((4*(2*var 0)*(2*var 0)))
    ((((4*var 0)*(4*var 0)))) rfl

theorem threshold_fixed (m : Int) :
    fixed m (7*m) = need m :=
  poly_eq_of_norm (values [m])
    ((2*var 0*var 0 + 2*var 0*(7*var 0)))
    ((((4*var 0)*(4*var 0)))) rfl

theorem collider_kinetic_gap (m k : Int) :
    collider (m+k) - need m = 4*(k+3*m)*(k-m) :=
  poly_eq_of_norm (values [m,k])
    (4*(var 0+var 1)*(var 0+var 1)-(4*var 0)*(4*var 0))
    (4*(var 1+3*var 0)*(var 1-var 0)) rfl

theorem fixed_target_kinetic_gap (m k : Int) :
    fixed m (m+k) - need m = 2*m*(k-6*m) :=
  poly_eq_of_norm (values [m,k])
    (2*var 0*var 0+2*var 0*(var 0+var 1)-(4*var 0)*(4*var 0))
    (2*var 0*(var 1-6*var 0)) rfl

theorem collider_kinetic {m k : Int} (hm : 0 < m) (hk : 0 ≤ k) :
    collider (m+k) = need m ↔ k = m := by
  have h : 0 < 4*(k+3*m) :=
    imul_pos_af (by decide) (ilt_add_nonneg_pos hk (imul_pos_af (by decide) hm))
  constructor
  · intro e
    have u := isub_eq_zero_iff.mpr e
    rw [collider_kinetic_gap] at u
    exact isub_eq_zero_iff.mp (imul_cancel_ne_zero_af (pos_ne h) (u.trans (imul_zero _).symm))
  · intro e
    rw [e, ← itwo_mul, threshold_collider]

theorem fixed_target_kinetic {m k : Int} (hm : 0 < m) :
    fixed m (m+k) = need m ↔ k = 6*m := by
  constructor
  · intro e
    have u := isub_eq_zero_iff.mpr e
    rw [fixed_target_kinetic_gap] at u
    exact isub_eq_zero_iff.mp (imul_cancel_ne_zero_af
      (pos_ne (imul_pos_af (by decide : (0:Int) < 2) hm)) (u.trans (imul_zero _).symm))
  · intro e
    apply isub_eq_zero_iff.mp
    rw [fixed_target_kinetic_gap, e, isub_self, imul_zero]

theorem collider_beam_momentum (m : Int) :
    (sq (2*m))-(sq m) = 3*m*m :=
  poly_eq_of_norm (values [m])
    (((2*var 0)*(2*var 0))-(var 0*var 0))
    (3*var 0*var 0) rfl

theorem fixed_target_momentum (m : Int) :
    (sq (7*m))-(sq m) = 48*m*m :=
  poly_eq_of_norm (values [m])
    (((7*var 0)*(7*var 0))-(var 0*var 0))
    (48*var 0*var 0) rfl

/-! At equal total kinetic energy 2k, the collider turns an additional
4k(m+k) into squared invariant mass. To match its invariant with a
stationary target, the kinetic energy a must compensate that gap. -/

theorem equal_budget_advantage (m k : Int) :
    collider (m+k) - fixed m (m+2*k) = 4*k*(m+k) :=
  poly_eq_of_norm (values [m,k])
    (4*(var 0+var 1)*(var 0+var 1)-(2*var 0*var 0+2*var 0*(var 0+2*var 1)))
    (4*var 1*(var 0+var 1)) rfl

theorem matched_invariant_cost {m k a : Int} :
    fixed m (m+a) = collider (m+k) ↔ m*(a-2*k) = 2*k*(m+k) := by
  have h : fixed m (m+a) - collider (m+k) = 2*(m*(a-2*k)-2*k*(m+k)) :=
    poly_eq_of_norm (values [m,k,a])
      (2*var 0*var 0 + 2*var 0*(var 0+var 2) - 4*(var 0+var 1)*(var 0+var 1))
      (2*(var 0*(var 2-2*var 1)-2*var 1*(var 0+var 1))) rfl
  constructor
  · intro e
    rw [e, isub_self] at h
    exact isub_eq_zero_iff.mp (imul_cancel_ne_zero_af
      (by decide : (2:Int) ≠ 0) (h.symm.trans (imul_zero _).symm))
  · intro e
    apply isub_eq_zero_iff.mp
    rw [h, e, isub_self, imul_zero]

theorem fixed_pair_threshold (a m : Int) :
    (fixed m (m+a))-(sq (2*m)) = 2*m*a :=
  poly_eq_of_norm (values [a, m])
    ((2*var 1*var 1 + 2*var 1*(var 1+var 0))-((2*var 1)*(2*var 1)))
    (2*var 1*var 0) rfl

theorem invariant_advantage (e m : Int) :
    (collider e)-(fixed m e) = 2*(e-m)*(2*e+m) :=
  poly_eq_of_norm (values [e, m])
    ((4*var 0*var 0)-(2*var 1*var 1 + 2*var 1*var 0))
    (2*(var 0-var 1)*(2*var 0+var 1)) rfl

theorem asymmetric_collider (m e f x y : Int) :
    (mass2 (e+f) (x-y))-2*(m*m+e*f+x*y) = (mass2 e x)-m*m+((mass2 f y)-m*m) :=
  poly_eq_of_norm (values [m, e, f, x, y])
    (((var 1+var 2)*(var 1+var 2) - (var 3-var 4)*(var 3-var 4))-2*(var 0*var 0+var 1*var 2+var 3*var 4))
    ((var 1*var 1 - var 3*var 3)-var 0*var 0+((var 2*var 2 - var 4*var 4)-var 0*var 0)) rfl

theorem annihilation_gap (e x m : Int) :
    (collider e)-4*m*m = 4*(sq x)+4*((mass2 e x)-(sq m)) :=
  poly_eq_of_norm (values [e, x, m])
    ((4*var 0*var 0)-4*var 2*var 2)
    (4*(var 1*var 1)+4*((var 0*var 0 - var 1*var 1)-(var 2*var 2))) rfl

theorem absorption_forward (e x k : Int) :
    (mass2 (e+k) (x+k))-(mass2 e x) = 2*k*(e-x) :=
  poly_eq_of_norm (values [e, x, k])
    (((var 0+var 2)*(var 0+var 2) - (var 1+var 2)*(var 1+var 2))-(var 0*var 0 - var 1*var 1))
    (2*var 2*(var 0-var 1)) rfl

theorem absorption_backward (e x k : Int) :
    (mass2 (e+k) (x-k))-(mass2 e x) = 2*k*(e+x) :=
  poly_eq_of_norm (values [e, x, k])
    (((var 0+var 2)*(var 0+var 2) - (var 1-var 2)*(var 1-var 2))-(var 0*var 0 - var 1*var 1))
    (2*var 2*(var 0+var 1)) rfl

theorem absorption_rest (m k : Int) :
    (mass2 (m+k) k)-m*m = 2*m*k :=
  poly_eq_of_norm (values [m, k])
    (((var 0+var 1)*(var 0+var 1) - var 1*var 1)-var 0*var 0)
    (2*var 0*var 1) rfl

theorem absorption_oblique (e x y k a t : Int) :
    (sq (e+k))-(sq (x+a))-(sq (y+t))-((mass2 e x)-(sq y)) = 2*(e*k-x*a-y*t)+(sq k)-(sq a)-(sq t) :=
  poly_eq_of_norm (values [e, x, y, k, a, t])
    (((var 0+var 3)*(var 0+var 3))-((var 1+var 4)*(var 1+var 4))-((var 2+var 5)*(var 2+var 5))-((var 0*var 0
    - var 1*var 1)-(var 2*var 2)))
    (2*(var 0*var 3-var 1*var 4-var 2*var 5)+(var 3*var 3)-(var 4*var 4)-(var 5*var 5)) rfl

theorem light_dot_product (e x y k a t : Int) :
    (sq (e*k))-(sq (x*a+y*t)) =
      ((mass2 e x)-(sq y))*(sq k)+(sq (x*t-y*a))+((sq x)+(sq y))*((sq k)-(sq a)-(sq t)) :=
  poly_eq_of_norm (values [e, x, y, k, a, t])
    (((var 0*var 3)*(var 0*var 3))-((var 1*var 4+var 2*var 5)*(var 1*var 4+var 2*var 5)))
    (((var 0*var 0 - var 1*var 1)-(var 2*var 2))*(var 3*var 3)+((var 1*var 5-var 2*var 4)*(var 1*var 5-var
    2*var 4))+((var 1*var 1)+(var 2*var 2))*((var 3*var 3)-(var 4*var 4)-(var 5*var 5))) rfl

theorem collider_below {e m : Int} (he : 0 ≤ e) (hm : 0 < m)
    (h : e < 2*m) : collider e < need m := by
  apply lt_of_gap
  have hh : need m - collider e = 4*((2*m-e)*(e+2*m)) :=
    poly_eq_of_norm (values [e,m])
      ((4*var 1)*(4*var 1)-4*var 0*var 0)
      (4*((2*var 1-var 0)*(var 0+2*var 1))) rfl
  rw [hh]
  exact imul_pos_af (by decide) (imul_pos_af (gap_pos h)
    (ilt_add_nonneg_pos he (imul_pos_af (by decide) hm)))

theorem collider_sufficient {e m : Int} (hm : 0 ≤ m) (h : 2*m ≤ e) :
    need m ≤ collider e := by
  have h2 := imul_nonneg_af (by decide : (0 : Int) ≤ 2) hm
  apply ile_of_sub_nonneg
  rw [collider_gap]
  exact imul_nonneg_af (imul_nonneg_af (by decide) (isub_nonneg_of_le h))
    (ile_add_nonneg (ile_trans_af h2 h) h2)

theorem fixed_below {e m : Int} (hm : 0 < m) (h : e < 7*m) : fixed m e < need m := by
  rw [← threshold_fixed]
  apply lt_of_gap
  have hh : fixed m (7*m)-fixed m e = 2*m*(7*m-e) := by
    unfold fixed
    rw [Int.sub_eq_add_neg, ineg_add, iadd_four_swap, iadd_neg_right, izero_add, imul_sub]
    rfl
  rw [hh]
  exact imul_pos_af (imul_pos_af (by decide) hm) (gap_pos h)

theorem fixed_sufficient {e m : Int} (hm : 0 ≤ m) (h : 7*m ≤ e) :
    need m ≤ fixed m e := by
  apply ile_of_sub_nonneg
  rw [fixed_target_gap]
  exact imul_nonneg_af (imul_nonneg_af (by decide) hm) (isub_nonneg_of_le h)

theorem annihilation_lower {e x m : Int} (h : mass2 e x = sq m) :
    4*m*m ≤ collider e := by
  apply ile_of_sub_nonneg
  rw [annihilation_gap e x m, h, isub_self, imul_zero, iadd_zero]
  exact imul_nonneg_af (by decide) (isq_nonneg_af _)

theorem no_one_photon {e x m : Int} (hm : 0 < m) (h : mass2 e x = sq m) :
    collider e ≠ 0 := by
  intro hz
  have hp := annihilation_lower h
  rw [hz] at hp
  exact exclude_le (imul_pos_af (imul_pos_af (by decide) hm) hm) hp

theorem no_free_absorption {e x k : Int} (h : Slow x e) (hk : 0 < k) :
    mass2 (e+k) (x+k) ≠ mass2 e x := by
  intro eq
  have hp := absorption_forward e x k
  rw [eq, isub_self] at hp
  exact pos_ne (imul_pos_af (imul_pos_af (by decide) hk) h.2) hp.symm

theorem no_oblique_absorption {e x y k a t : Int} (h : 0 < mass2 e x - sq y)
    (hk : k ≠ 0) (hn : sq k = sq a + sq t) :
    sq (e+k)-sq (x+a)-sq (y+t) ≠ mass2 e x - sq y := by
  intro he
  have hn' : sq k - sq a - sq t = 0 := by
    rw [hn]
    exact poly_eq_of_norm (values [sq a, sq t]) (var 0+var 1-var 0-var 1) 0 rfl
  have hs := absorption_oblique e x y k a t
  rw [he, isub_self, Int.sub_eq_add_neg, Int.sub_eq_add_neg, iadd_assoc, iadd_assoc] at hs
  have hz : e*k = x*a+y*t := by
    apply isub_eq_zero_iff.mp
    apply imul_cancel_ne_zero_af (by decide : (2 : Int) ≠ 0)
    rw [imul_zero, Int.sub_eq_add_neg, ineg_add, ← iadd_assoc]
    change 2*(e*k-x*a-y*t) = 0
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, iadd_assoc] at hn'
    rw [hn', iadd_zero] at hs
    exact hs.symm
  have hgap := light_dot_product e x y k a t
  rw [hz, isub_self, hn', imul_zero, iadd_zero] at hgap
  exact pos_ne (ilt_add_pos_nonneg (imul_pos_af h (isq_pos_of_ne_zero_af hk))
    (isq_nonneg_af _)) hgap.symm

/-! ## Quantum statistics

Use a/b for the positive exponential exp(x). In the Bose regime x>0
the input certificate is a>b>0. All occupations have numerator b.
Comparisons cross multiply with positive denominators. -/

def fermi (a b : Int) := a+b

def bose (a b : Int) := a-b

structure Fraction where
  num : Int
  den : Int

def Less (u v : Fraction) :=
  0 < u.den ∧ 0 < v.den ∧ u.num*v.den < v.num*u.den

def UnitBand (u : Fraction) := 0 < u.num ∧ u.num < u.den
def fd (a b : Int) : Fraction := ⟨b, fermi a b⟩
def mb (a b : Int) : Fraction := ⟨b, a⟩
def be (a b : Int) : Fraction := ⟨b, bose a b⟩

theorem fd_gap (a b : Int) :
    b*(fermi a b)-b*a = sq b :=
  poly_eq_of_norm (values [a, b])
    (var 1*(var 0+var 1)-var 1*var 0)
    ((var 1*var 1)) rfl

theorem be_gap (a b : Int) :
    b*a-b*(bose a b) = sq b :=
  poly_eq_of_norm (values [a, b])
    (var 1*var 0-var 1*(var 0-var 1))
    ((var 1*var 1)) rfl

theorem statistics_spread (a b : Int) :
    b*(fermi a b)-b*(bose a b) = 2*(sq b) :=
  poly_eq_of_norm (values [a, b])
    (var 1*(var 0+var 1)-var 1*(var 0-var 1))
    (2*(var 1*var 1)) rfl

theorem pauli_hole (a b : Int) :
    (fermi a b)-b = a :=
  poly_eq_of_norm (values [a, b])
    ((var 0+var 1)-var 1)
    (var 0) rfl

theorem fd_odd_part (a b : Int) :
    (fermi a b)-2*b = bose a b :=
  poly_eq_of_norm (values [a, b])
    ((var 0+var 1)-2*var 1)
    ((var 0-var 1)) rfl

theorem bose_stimulation (a b : Int) :
    (bose a b)+b = a :=
  poly_eq_of_norm (values [a, b])
    ((var 0-var 1)+var 1)
    (var 0) rfl

theorem particle_hole (a b : Int) :
    b*(fermi b a)+a*(fermi a b) = (fermi a b)*(fermi b a) :=
  poly_eq_of_norm (values [a, b])
    (var 1*(var 1+var 0)+var 0*(var 0+var 1))
    ((var 0+var 1)*(var 1+var 0)) rfl

theorem bose_reversal (a b : Int) :
    b*(bose b a)+a*(bose a b) = -(bose a b)*(bose b a) :=
  poly_eq_of_norm (values [a, b])
    (var 1*(var 1-var 0)+var 0*(var 0-var 1))
    (-(var 0-var 1)*(var 1-var 0)) rfl

theorem bose_fermi_difference (a b : Int) :
    (b*(fermi a b)-b*(bose a b))*(bose (a*a) (b*b)) = 2*b*b*(bose a b)*(fermi a b) :=
  poly_eq_of_norm (values [a, b])
    ((var 1*(var 0+var 1)-var 1*(var 0-var 1))*((var 0*var 0)-(var 1*var 1)))
    (2*var 1*var 1*(var 0-var 1)*(var 0+var 1)) rfl

theorem bose_fermi_sum (a b : Int) :
    b*(fermi a b)+b*(bose a b) = 2*a*b :=
  poly_eq_of_norm (values [a, b])
    (var 1*(var 0+var 1)+var 1*(var 0-var 1))
    (2*var 0*var 1) rfl

theorem inverse_mean (a b : Int) :
    (bose a b)+(fermi a b) = 2*a :=
  poly_eq_of_norm (values [a, b])
    ((var 0-var 1)+(var 0+var 1))
    (2*var 0) rfl

theorem occupation_product (a b : Int) :
    (bose a b)*(fermi a b) = bose (a*a) (b*b) :=
  poly_eq_of_norm (values [a, b])
    ((var 0-var 1)*(var 0+var 1))
    (((var 0*var 0)-(var 1*var 1))) rfl

theorem fd_variance (a b : Int) :
    b*(fermi a b)-b*b = a*b :=
  poly_eq_of_norm (values [a, b])
    (var 1*(var 0+var 1)-var 1*var 1)
    (var 0*var 1) rfl

theorem be_variance (a b : Int) :
    b*(bose a b)+b*b = a*b :=
  poly_eq_of_norm (values [a, b])
    (var 1*(var 0-var 1)+var 1*var 1)
    (var 0*var 1) rfl

theorem pauli_variance_defect (a b : Int) :
    (sq (fermi a b))-4*a*b = sq (a-b) :=
  poly_eq_of_norm (values [a, b])
    (((var 0+var 1)*(var 0+var 1))-4*var 0*var 1)
    (((var 0-var 1)*(var 0-var 1))) rfl

theorem stimulation_surplus (a b : Int) :
    (sq a)-(sq (bose a b)) = b*(2*a-b) :=
  poly_eq_of_norm (values [a, b])
    ((var 0*var 0)-((var 0-var 1)*(var 0-var 1)))
    (var 1*(2*var 0-var 1)) rfl

theorem fermi_secant (a b c t : Int) :
    b*(fermi c t)-t*(fermi a b) = b*c-t*a :=
  poly_eq_of_norm (values [a, b, c, t])
    (var 1*(var 2+var 3)-var 3*(var 0+var 1))
    (var 1*var 2-var 3*var 0) rfl

theorem bose_secant (a b c t : Int) :
    b*(bose c t)-t*(bose a b) = b*c-t*a :=
  poly_eq_of_norm (values [a, b, c, t])
    (var 1*(var 2-var 3)-var 3*(var 0-var 1))
    (var 1*var 2-var 3*var 0) rfl

theorem particle_exchange (a b c t : Int) :
    b*((fermi c t)-t)-t*((fermi a b)-b) = b*c-t*a :=
  poly_eq_of_norm (values [a, b, c, t])
    (var 1*((var 2+var 3)-var 3)-var 3*((var 0+var 1)-var 1))
    (var 1*var 2-var 3*var 0) rfl

theorem stimulated_exchange (a b c t : Int) :
    b*((bose c t)+t)-t*((bose a b)+b) = b*c-t*a :=
  poly_eq_of_norm (values [a, b, c, t])
    (var 1*((var 2-var 3)+var 3)-var 3*((var 0-var 1)+var 1))
    (var 1*var 2-var 3*var 0) rfl

theorem fd_fugacity_product (a b c t : Int) :
    fermi (a*c) (b*t) = ((fermi a b)-b)*((fermi c t)-t)+b*t :=
  poly_eq_of_norm (values [a, b, c, t])
    (((var 0*var 2)+(var 1*var 3)))
    (((var 0+var 1)-var 1)*((var 2+var 3)-var 3)+var 1*var 3) rfl

theorem be_fugacity_product (a b c t : Int) :
    bose (a*c) (b*t) = (bose a b)*(bose c t)+b*(bose c t)+t*(bose a b) :=
  poly_eq_of_norm (values [a, b, c, t])
    (((var 0*var 2)-(var 1*var 3)))
    ((var 0-var 1)*(var 2-var 3)+var 1*(var 2-var 3)+var 3*(var 0-var 1)) rfl

theorem bose_double_angle (a b : Int) :
    bose (a*a) (b*b) = (bose a b)*((bose a b)+2*b) :=
  poly_eq_of_norm (values [a, b])
    (((var 0*var 0)-(var 1*var 1)))
    ((var 0-var 1)*((var 0-var 1)+2*var 1)) rfl

theorem fd_half_filling (b : Int) :
    fermi b b = 2*b :=
  poly_eq_of_norm (values [b])
    ((var 0+var 0))
    (2*var 0) rfl

theorem bose_pole (b : Int) :
    bose b b = 0 :=
  poly_eq_of_norm (values [b])
    ((var 0-var 0))
    (0) rfl

theorem fd_dilute_remainder (a b : Int) :
    b*a*a-(b*a-b*b)*(fermi a b) = b*b*b :=
  poly_eq_of_norm (values [a, b])
    (var 1*var 0*var 0-(var 1*var 0-var 1*var 1)*(var 0+var 1))
    (var 1*var 1*var 1) rfl

theorem be_dilute_remainder (a b : Int) :
    b*a*a-(b*a+b*b)*(bose a b) = b*b*b :=
  poly_eq_of_norm (values [a, b])
    (var 1*var 0*var 0-(var 1*var 0+var 1*var 1)*(var 0-var 1))
    (var 1*var 1*var 1) rfl

theorem fd_third_remainder (a b : Int) :
    b*a*a*a-(b*a*a-b*b*a+b*b*b)*(fermi a b) = -(sq (sq b)) :=
  poly_eq_of_norm (values [a, b])
    (var 1*var 0*var 0*var 0-(var 1*var 0*var 0-var 1*var 1*var 0+var 1*var 1*var 1)*(var 0+var 1))
    (-((var 1*var 1)*(var 1*var 1))) rfl

theorem be_third_remainder (a b : Int) :
    b*a*a*a-(b*a*a+b*b*a+b*b*b)*(bose a b) = sq (sq b) :=
  poly_eq_of_norm (values [a, b])
    (var 1*var 0*var 0*var 0-(var 1*var 0*var 0+var 1*var 1*var 0+var 1*var 1*var 1)*(var 0-var 1))
    (((var 1*var 1)*(var 1*var 1))) rfl

theorem pauli_ceiling {a b : Int} (ha : 0 < a) (hb : 0 < b) : UnitBand (fd a b) :=
  ⟨hb, lt_of_gap (by change 0 < fermi a b - b; rw [pauli_hole]; exact ha)⟩

theorem fermi_below_classical {a b : Int} (ha : 0 < a) (hb : 0 < b) :
    Less (fd a b) (mb a b) := by
  refine ⟨ilt_add_pos_nonneg ha (pos_nonneg hb), ha, ?_⟩
  change b*a < b*fermi a b
  apply lt_of_gap
  rw [fd_gap]
  exact isq_pos_of_ne_zero_af (pos_ne hb)

theorem classical_below_bose {a b : Int} (hab : b < a) (hb : 0 < b) :
    Less (mb a b) (be a b) := by
  have ha := ilt_add_pos_nonneg (gap_pos hab) (pos_nonneg hb)
  rw [Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero] at ha
  refine ⟨ha, gap_pos hab, ?_⟩
  change b*bose a b < b*a
  apply lt_of_gap
  rw [be_gap]
  exact isq_pos_of_ne_zero_af (pos_ne hb)

theorem occupation_order {a b : Int} (hab : b < a) (hb : 0 < b) :
    UnitBand (fd a b) ∧ UnitBand (mb a b) ∧ Less (fd a b) (mb a b) ∧ Less (mb a b) (be a b) := by
  have h := classical_below_bose hab hb
  exact ⟨pauli_ceiling h.1 hb, ⟨hb, hab⟩, fermi_below_classical h.1 hb, h⟩

theorem above_chemical_potential {a b : Int} (hab : b < a) : 2*b < fermi a b := by
  apply lt_of_gap
  rw [fd_odd_part]
  exact gap_pos hab

theorem bose_over_one {a b : Int} (hab : b < a) (h : a < 2*b) :
    0 < (be a b).den ∧ (be a b).den < (be a b).num := by
  refine ⟨gap_pos hab, ?_⟩
  change a-b < b
  apply lt_of_gap
  have e : b-(a-b) = 2*b-a := poly_eq_of_norm (values [a,b])
    (var 1-(var 0-var 1)) (2*var 1-var 0) rfl
  rw [e]
  exact gap_pos h

theorem fermi_decreasing {a b c t : Int} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (ht : 0 < t) (h : t*a < b*c) : Less (fd c t) (fd a b) := by
  refine ⟨ilt_add_pos_nonneg hc (pos_nonneg ht), ilt_add_pos_nonneg ha (pos_nonneg hb), ?_⟩
  change t*fermi a b < b*fermi c t
  apply lt_of_gap
  rw [fermi_secant]
  exact gap_pos h

theorem bose_decreasing {a b c t : Int} (hab : b < a) (hct : t < c)
    (h : t*a < b*c) : Less (be c t) (be a b) := by
  refine ⟨gap_pos hct, gap_pos hab, ?_⟩
  change t*bose a b < b*bose c t
  apply lt_of_gap
  rw [bose_secant]
  exact gap_pos h

theorem pauli_variance_bound (a b : Int) : 4*a*b ≤ sq (fermi a b) := by
  apply ile_of_sub_nonneg
  rw [pauli_variance_defect]
  exact isq_nonneg_af _

theorem pauli_variance_max {a b : Int} (h : a ≠ b) : 4*a*b < sq (fermi a b) := by
  apply lt_of_gap
  rw [pauli_variance_defect]
  exact isq_pos_of_ne_zero_af (fun hz => h (isub_eq_zero_iff.mp hz))

theorem bose_unbounded (n : Int) (hn : 0 ≤ n) :
    0 < n+1 ∧ Less ⟨n,1⟩ (be (n+2) (n+1)) := by
  have g : n+2-(n+1) = 1 :=
    poly_eq_of_norm (values [n]) (var 0+2-(var 0+1)) 1 rfl
  refine ⟨ilt_add_nonneg_pos hn (by decide), (by decide : (0:Int) < 1), ?_, ?_⟩
  · change 0 < n+2-(n+1)
    rw [g]
    decide
  change n*((n+2)-(n+1)) < (n+1)*1
  rw [imul_one]
  apply lt_of_gap
  have e : (n+1)-n*((n+2)-(n+1)) = 1 :=
    poly_eq_of_norm (values [n]) (var 0+1-var 0*((var 0+2)-(var 0+1))) 1 rfl
  change 0 < (n+1)-n*((n+2)-(n+1))
  rw [e]
  decide

/-! ## Blackbody similarity and spectral bounds

At fixed frequency over temperature, a/b is exp(hν/kT). Planck
spectral radiance has numerator Cν³b and denominator a-b. The Wien
approximation replaces that denominator by a. A frequency bin of
width proportional to temperature contributes one further power. -/

def cube (u : Int) := u*u*u

def fourth (u : Int) := (sq u)*(sq u)

def planck (c n b : Int) := c*(cube n)*b

def binFlux (c n b w : Int) := (planck c n b)*w

def quanta (c n b w : Int) := c*n*n*b*w

def density (c t : Int) := c*(fourth t)

def photons (k t v : Int) := k*(cube t)*v

def radiant (c t v : Int) := (density c t)*v

def net (c h t : Int) := (density c h)-(density c t)

theorem spectral_dilation (c n b s : Int) :
    planck c (s*n) b = (cube s)*(planck c n b) :=
  poly_eq_of_norm (values [c, n, b, s])
    ((var 0*((var 3*var 1)*(var 3*var 1)*(var 3*var 1))*var 2))
    ((var 3*var 3*var 3)*(var 0*(var 1*var 1*var 1)*var 2)) rfl

theorem bin_dilation (c n b s w : Int) :
    binFlux c (s*n) b (s*w) = (fourth s)*(binFlux c n b w) :=
  poly_eq_of_norm (values [c, n, b, s, w])
    (((var 0*((var 3*var 1)*(var 3*var 1)*(var 3*var 1))*var 2)*(var 3*var 4)))
    (((var 3*var 3)*(var 3*var 3))*((var 0*(var 1*var 1*var 1)*var 2)*var 4)) rfl

theorem number_dilation (c n b s w : Int) :
    quanta c (s*n) b (s*w) = (cube s)*(quanta c n b w) :=
  poly_eq_of_norm (values [c, n, b, s, w])
    ((var 0*(var 3*var 1)*(var 3*var 1)*var 2*(var 3*var 4)))
    ((var 3*var 3*var 3)*(var 0*var 1*var 1*var 2*var 4)) rfl

theorem photon_energy_weight (c n b w : Int) :
    n*(quanta c n b w) = binFlux c n b w :=
  poly_eq_of_norm (values [c, n, b, w])
    (var 1*(var 0*var 1*var 1*var 2*var 3))
    (((var 0*(var 1*var 1*var 1)*var 2)*var 3)) rfl

theorem spectral_frame (c n b a s : Int) :
    (planck c n (s*b))*(bose a b) = (planck c n b)*(bose (s*a) (s*b)) :=
  poly_eq_of_norm (values [c, n, b, a, s])
    ((var 0*(var 1*var 1*var 1)*(var 4*var 2))*(var 3-var 2))
    ((var 0*(var 1*var 1*var 1)*var 2)*((var 4*var 3)-(var 4*var 2))) rfl

theorem wien_deficit (c n b a : Int) :
    (planck c n b)*a-(planck c n b)*(bose a b) = (planck c n b)*b :=
  poly_eq_of_norm (values [c, n, b, a])
    ((var 0*(var 1*var 1*var 1)*var 2)*var 3-(var 0*(var 1*var 1*var 1)*var 2)*(var 3-var 2))
    ((var 0*(var 1*var 1*var 1)*var 2)*var 2) rfl

theorem wien_second_term (c n b a : Int) :
    (planck c n b)*a*a-(planck c n b)*(a+b)*(bose a b) = (planck c n b)*b*b :=
  poly_eq_of_norm (values [c, n, b, a])
    ((var 0*(var 1*var 1*var 1)*var 2)*var 3*var 3-(var 0*(var 1*var 1*var 1)*var 2)*(var 3+var 2)*(var
    3-var 2))
    ((var 0*(var 1*var 1*var 1)*var 2)*var 2*var 2) rfl

def radiance (c n a b : Int) : Fraction := ⟨planck c n b, bose a b⟩

/-! A common positive frequency and temperature dilation preserves the
ordering of any two bins, even with different occupation factors. -/

theorem peak_order_dilation (c n a b m j k : Int) {s : Int} (hs : 0 < s) :
    Less (radiance c (s*n) a b) (radiance c (s*m) j k) ↔
    Less (radiance c n a b) (radiance c m j k) := by
  have hs3 : 0 < cube s := imul_pos_af (imul_pos_af hs hs) hs
  unfold Less radiance
  dsimp only
  rw [spectral_dilation, spectral_dilation, imul_assoc, imul_assoc (cube s) (planck c m k)]
  exact ⟨fun h => ⟨h.1, h.2.1, unscale_lt hs3 h.2.2⟩,
         fun h => ⟨h.1, h.2.1, scale_lt hs3 h.2.2⟩⟩

theorem rayleigh_jeans_scale (c n t s : Int) :
    c*(sq (s*n))*(s*t) = (cube s)*(c*(sq n)*t) :=
  poly_eq_of_norm (values [c, n, t, s])
    (var 0*((var 3*var 1)*(var 3*var 1))*(var 3*var 2))
    ((var 3*var 3*var 3)*(var 0*(var 1*var 1)*var 2)) rfl

theorem rayleigh_jeans_error (c n t a b : Int) :
    c*(sq n)*t*(bose a b)-(planck c n b) = c*(sq n)*(t*(a-b)-n*b) :=
  poly_eq_of_norm (values [c, n, t, a, b])
    (var 0*(var 1*var 1)*var 2*(var 3-var 4)-(var 0*(var 1*var 1*var 1)*var 4))
    (var 0*(var 1*var 1)*(var 2*(var 3-var 4)-var 1*var 4)) rfl

theorem stefan_scale (c t s : Int) :
    density c (s*t) = (fourth s)*(density c t) :=
  poly_eq_of_norm (values [c, t, s])
    ((var 0*(((var 2*var 1)*(var 2*var 1))*((var 2*var 1)*(var 2*var 1)))))
    (((var 2*var 2)*(var 2*var 2))*(var 0*((var 1*var 1)*(var 1*var 1)))) rfl

theorem stefan_doubling (c t : Int) :
    density c (2*t) = 16*(density c t) :=
  poly_eq_of_norm (values [c, t])
    ((var 0*(((2*var 1)*(2*var 1))*((2*var 1)*(2*var 1)))))
    (16*(var 0*((var 1*var 1)*(var 1*var 1)))) rfl

theorem fourth_secant (h t : Int) :
    (fourth h)-(fourth t) = (h-t)*(h+t)*(h*h+t*t) :=
  poly_eq_of_norm (values [h, t])
    (((var 0*var 0)*(var 0*var 0))-((var 1*var 1)*(var 1*var 1)))
    ((var 0-var 1)*(var 0+var 1)*(var 0*var 0+var 1*var 1)) rfl

theorem cubic_secant (h t : Int) :
    (cube h)-(cube t) = (h-t)*(h*h+h*t+t*t) :=
  poly_eq_of_norm (values [h, t])
    ((var 0*var 0*var 0)-(var 1*var 1*var 1))
    ((var 0-var 1)*(var 0*var 0+var 0*var 1+var 1*var 1)) rfl

theorem radiative_conductance (c h t : Int) :
    net c h t = c*(h-t)*(h+t)*((sq h)+(sq t)) :=
  poly_eq_of_norm (values [c, h, t])
    (((var 0*((var 1*var 1)*(var 1*var 1)))-(var 0*((var 2*var 2)*(var 2*var 2)))))
    (var 0*(var 1-var 2)*(var 1+var 2)*((var 1*var 1)+(var 2*var 2))) rfl

theorem radiative_series (c h t u : Int) :
    (net c h t)+(net c t u) = net c h u :=
  poly_eq_of_norm (values [c, h, t, u])
    (((var 0*((var 1*var 1)*(var 1*var 1)))-(var 0*((var 2*var 2)*(var 2*var 2))))+((var 0*((var 2*var
    2)*(var 2*var 2)))-(var 0*((var 3*var 3)*(var 3*var 3)))))
    (((var 0*((var 1*var 1)*(var 1*var 1)))-(var 0*((var 3*var 3)*(var 3*var 3))))) rfl

theorem radiative_reversal (c h t : Int) :
    net c h t = -(net c t h) :=
  poly_eq_of_norm (values [c, h, t])
    (((var 0*((var 1*var 1)*(var 1*var 1)))-(var 0*((var 2*var 2)*(var 2*var 2)))))
    (-((var 0*((var 2*var 2)*(var 2*var 2)))-(var 0*((var 1*var 1)*(var 1*var 1))))) rfl

theorem stefan_linearization (c t u : Int) :
    (net c (t+u) t)-4*c*(cube t)*u = c*u*u*(6*t*t+4*t*u+u*u) :=
  poly_eq_of_norm (values [c, t, u])
    (((var 0*(((var 1+var 2)*(var 1+var 2))*((var 1+var 2)*(var 1+var 2))))-(var 0*((var 1*var 1)*(var 1*var
    1))))-4*var 0*(var 1*var 1*var 1)*var 2)
    (var 0*var 2*var 2*(6*var 1*var 1+4*var 1*var 2+var 2*var 2)) rfl

theorem stefan_midpoint (c t u : Int) :
    (density c (t+u))+(density c (t-u))-2*(density c t) = 2*c*(sq u)*(6*t*t+u*u) :=
  poly_eq_of_norm (values [c, t, u])
    ((var 0*(((var 1+var 2)*(var 1+var 2))*((var 1+var 2)*(var 1+var 2))))+(var 0*(((var 1-var 2)*(var 1-var
    2))*((var 1-var 2)*(var 1-var 2))))-2*(var 0*((var 1*var 1)*(var 1*var 1))))
    (2*var 0*(var 2*var 2)*(6*var 1*var 1+var 2*var 2)) rfl

theorem peak_displacement {l u t v : Int} (h : l*t = u*v) (s : Int)
    (hv : v = s*t) (ht : t ≠ 0) : l = s*u := by
  rw [hv, ← imul_assoc, imul_comm u s, imul_comm _ t, imul_comm (s*u) t] at h
  exact imul_cancel_ne_zero_af ht h

theorem planck_exceeds_wien {c n a b : Int} (hc : 0 < c) (hn : 0 < n) (hb : 0 < b)
    (hab : b < a) : Less ⟨planck c n b, a⟩ (radiance c n a b) := by
  refine ⟨(classical_below_bose hab hb).1, gap_pos hab, ?_⟩
  change planck c n b * bose a b < planck c n b * a
  apply lt_of_gap
  rw [wien_deficit]
  exact imul_pos_af (imul_pos_af (imul_pos_af hc (imul_pos_af (imul_pos_af hn hn) hn)) hb) hb

theorem hot_to_cold {c h t : Int} (hc : 0 < c) (hh : 0 < h) (ht : 0 ≤ t) (hk : t < h) :
    0 < net c h t := by
  rw [radiative_conductance]
  exact imul_pos_af (imul_pos_af (imul_pos_af hc (gap_pos hk)) (ilt_add_pos_nonneg hh ht))
    (ilt_add_pos_nonneg (isq_pos_of_ne_zero_af (pos_ne hh)) (isq_nonneg_af _))

/-! Each bin has its own rational exponential a/b. The frequency and
width are specified per unit temperature. Fraction addition retains
the product denominator, so no common input denominator is required. -/

structure Bin where
  mode : Int
  width : Int
  a : Int
  b : Int
  physical : b < a

def addFlux (u v : Fraction) : Fraction :=
  ⟨u.num*v.den + v.num*u.den, u.den*v.den⟩

def scaleFlux (k : Int) (u : Fraction) : Fraction := ⟨k*u.num, u.den⟩

def flux (c t : Int) (i : Bin) : Fraction :=
  ⟨binFlux c (t*i.mode) i.b (t*i.width), bose i.a i.b⟩

def spectrum (c t : Int) : List Bin → Fraction
  | [] => ⟨0,1⟩
  | i :: ns => addFlux (flux c t i) (spectrum c t ns)

theorem spectrum_den_positive (c t : Int) (ns : List Bin) : 0 < (spectrum c t ns).den := by
  induction ns with
  | nil => exact (by decide : (0:Int) < 1)
  | cons i ns ih => exact imul_pos_af (gap_pos i.physical) ih

theorem flux_dilation (c t s : Int) (i : Bin) :
    flux c (s*t) i = scaleFlux (fourth s) (flux c t i) := by
  unfold flux scaleFlux
  rw [imul_assoc s t i.mode, imul_assoc s t i.width, bin_dilation]

theorem integrated_stefan (c t s : Int) (ns : List Bin) :
    spectrum c (s*t) ns = scaleFlux (fourth s) (spectrum c t ns) := by
  induction ns with
  | nil =>
    change Fraction.mk 0 1 = Fraction.mk (fourth s*0) 1
    rw [imul_zero]
  | cons i ns ih =>
    rw [spectrum, spectrum, flux_dilation, ih]
    unfold scaleFlux addFlux
    dsimp only
    rw [imul_assoc, imul_assoc (fourth s) (spectrum c t ns).num, imul_add]

/-! ## Isotropic radiation and reversible adiabats

The three diagonal stresses sum to the energy density. The adiabatic
entropy parameter is T³V and extensive energy is cT⁴V. -/

def adiabat (t v : Int) := (cube t)*v

theorem photon_count_scaling (k t v s : Int) :
    photons k (s*t) v = (cube s)*(photons k t v) :=
  poly_eq_of_norm (values [k, t, v, s])
    ((var 0*((var 3*var 1)*(var 3*var 1)*(var 3*var 1))*var 2))
    ((var 3*var 3*var 3)*(var 0*(var 1*var 1*var 1)*var 2)) rfl

theorem mean_photon_energy (k t v c : Int) :
    k*(radiant c t v) = c*t*(photons k t v) :=
  poly_eq_of_norm (values [k, t, v, c])
    (var 0*((var 3*((var 1*var 1)*(var 1*var 1)))*var 2))
    (var 3*var 1*(var 0*(var 1*var 1*var 1)*var 2)) rfl

theorem adiabatic_energy (c t v : Int) :
    radiant c t v = c*t*(adiabat t v) :=
  poly_eq_of_norm (values [c, t, v])
    (((var 0*((var 1*var 1)*(var 1*var 1)))*var 2))
    (var 0*var 1*((var 1*var 1*var 1)*var 2)) rfl

theorem adiabatic_compression (s t v : Int) :
    adiabat (s*t) v = adiabat t ((cube s)*v) :=
  poly_eq_of_norm (values [s, t, v])
    ((((var 0*var 1)*(var 0*var 1)*(var 0*var 1))*var 2))
    (((var 1*var 1*var 1)*((var 0*var 0*var 0)*var 2))) rfl

theorem radiant_compression (c s t v : Int) :
    radiant c (s*t) v = s*(radiant c t ((cube s)*v)) :=
  poly_eq_of_norm (values [c, s, t, v])
    (((var 0*(((var 1*var 2)*(var 1*var 2))*((var 1*var 2)*(var 1*var 2))))*var 3))
    (var 1*((var 0*((var 2*var 2)*(var 2*var 2)))*((var 1*var 1*var 1)*var 3))) rfl

theorem adiabatic_pressure (c t v : Int) :
    (cube (density c t))*(fourth v) = (cube c)*(fourth (adiabat t v)) :=
  poly_eq_of_norm (values [c, t, v])
    (((var 0*((var 1*var 1)*(var 1*var 1)))*(var 0*((var 1*var 1)*(var 1*var 1)))*(var 0*((var 1*var 1)*(var
    1*var 1))))*((var 2*var 2)*(var 2*var 2)))
    ((var 0*var 0*var 0)*((((var 1*var 1*var 1)*var 2)*((var 1*var 1*var 1)*var 2))*(((var 1*var 1*var
    1)*var 2)*((var 1*var 1*var 1)*var 2)))) rfl

theorem adiabatic_work (c t v u w : Int) :
    (radiant c t v)-(radiant c u w) = c*(t-u)*(adiabat t v)+c*u*((adiabat t v)-(adiabat u w)) :=
  poly_eq_of_norm (values [c, t, v, u, w])
    (((var 0*((var 1*var 1)*(var 1*var 1)))*var 2)-((var 0*((var 3*var 3)*(var 3*var 3)))*var 4))
    (var 0*(var 1-var 3)*((var 1*var 1*var 1)*var 2)+var 0*var 3*(((var 1*var 1*var 1)*var 2)-((var 3*var
    3*var 3)*var 4))) rfl

theorem volume_extensivity (c t v w : Int) :
    radiant c t (v+w) = (radiant c t v)+(radiant c t w) :=
  poly_eq_of_norm (values [c, t, v, w])
    (((var 0*((var 1*var 1)*(var 1*var 1)))*(var 2+var 3)))
    (((var 0*((var 1*var 1)*(var 1*var 1)))*var 2)+((var 0*((var 1*var 1)*(var 1*var 1)))*var 3)) rfl

/-! A null beam contributes w times the outer product of its
four-momentum. The temporal diagonal is its energy density and the
spatial diagonals are its normal stresses, all at a common scale. -/

structure Beam where
  e : Int
  px : Int
  py : Int
  pz : Int
  weight : Int
  nullShell : sq px + sq py + sq pz = sq e

def stress (bs : List Beam) (component : Beam → Int) :=
  Finite.total bs (fun b => b.weight * sq (component b))

theorem radiation_trace (bs : List Beam) :
    stress bs Beam.px + stress bs Beam.py + stress bs Beam.pz = stress bs Beam.e := by
  unfold stress
  rw [← Finite.total_add, ← Finite.total_add]
  apply Finite.total_congr
  intro i
  rw [← imul_add, ← imul_add, i.nullShell]

theorem pressure_third (bs : List Beam)
    (hy : stress bs Beam.py = stress bs Beam.px) (hz : stress bs Beam.pz = stress bs Beam.px) :
    3 * stress bs Beam.px = stress bs Beam.e := by
  have g := radiation_trace bs
  rw [hy, hz] at g
  have triple (p : Int) : 3*p = p+p+p :=
    poly_eq_of_norm (values [p]) (3*var 0) (var 0+var 0+var 0) rfl
  rw [triple]
  exact g

theorem radiation_enthalpy_defect (p c t v : Int) :
    3*(radiant c t v + p*v) - 4*radiant c t v = (3*p - density c t)*v := by
  change 3*(density c t*v + p*v) - 4*(density c t*v) = (3*p - density c t)*v
  exact poly_eq_of_norm (values [density c t, p, v])
    (3*(var 0*var 2 + var 1*var 2) - 4*(var 0*var 2)) ((3*var 1-var 0)*var 2) rfl

theorem photon_gas_first_law (c t v u w : Int) :
    3*(4*c*(cube t)*v*u+(density c t)*w)+(density c t)*w = 4*c*t*(3*t*t*v*u+(cube t)*w) :=
  poly_eq_of_norm (values [c, t, v, u, w])
    (3*(4*var 0*(var 1*var 1*var 1)*var 2*var 3+(var 0*((var 1*var 1)*(var 1*var 1)))*var 4)+(var 0*((var
    1*var 1)*(var 1*var 1)))*var 4)
    (4*var 0*var 1*(3*var 1*var 1*var 2*var 3+(var 1*var 1*var 1)*var 4)) rfl

theorem radiation_enthalpy_law {p c t : Int} (h : 3*p = density c t) (v : Int) :
    3*(radiant c t v + p*v) = 4*radiant c t v := by
  apply isub_eq_zero_iff.mp
  rw [radiation_enthalpy_defect, h, isub_self, izero_mul]

/-! With temperature and volume rates u and w, the first law for a
reversible adiabat forces the derivative of T³V to vanish. -/

theorem adiabatic_entropy_rate {c t v u w : Int} (hc : 0 < c) (ht : 0 < t)
    (h : 3*(4*c*cube t*v*u + density c t*w) + density c t*w = 0) :
    3*t*t*v*u + cube t*w = 0 := by
  rw [photon_gas_first_law] at h
  have hf : 0 < 4*c*t := imul_pos_af (imul_pos_af (by decide) hc) ht
  exact imul_cancel_ne_zero_af (pos_ne hf) (h.trans (imul_zero _).symm)

theorem entropy_conserves_photons {t v u w : Int} (h : adiabat t v = adiabat u w)
    (k : Int) : photons k t v = photons k u w := by
  unfold photons
  rw [imul_assoc, imul_assoc]
  exact congrArg (k*·) h

theorem photons_conserve_entropy {k t v u w : Int} (hk : k ≠ 0)
    (h : photons k t v = photons k u w) : adiabat t v = adiabat u w := by
  unfold photons at h
  rw [imul_assoc, imul_assoc] at h
  exact imul_cancel_ne_zero_af hk h

theorem adiabatic_invariant {t v u w : Int} (h : adiabat t v = adiabat u w) (c : Int) :
    cube (density c t)*fourth v = cube (density c u)*fourth w := by
  rw [adiabatic_pressure, adiabatic_pressure, h]

theorem cooling_work {t v u w : Int} (h : adiabat t v = adiabat u w) (c : Int) :
    radiant c t v - radiant c u w = c*(t-u)*adiabat t v := by
  rw [adiabatic_work, h, isub_self, imul_zero, iadd_zero]

/-! ## Heat engines and spectral balance

A reversible engine transfers entropy s from h to t. For two gray
surfaces the same spectral coefficient governs absorption and emission. -/

def work (h t s : Int) := h*s-t*s

def transfer (a e u v : Int) := e*u-a*v

theorem carnot_work (h t s : Int) :
    work h t s = (h-t)*s :=
  poly_eq_of_norm (values [h, t, s])
    ((var 0*var 2-var 1*var 2))
    ((var 0-var 1)*var 2) rfl

theorem carnot_efficiency (h t s : Int) :
    h*(work h t s) = (h-t)*(h*s) :=
  poly_eq_of_norm (values [h, t, s])
    (var 0*(var 0*var 2-var 1*var 2))
    ((var 0-var 1)*(var 0*var 2)) rfl

theorem carnot_cascade (h t u s : Int) :
    (work h u s)+(work u t s) = work h t s :=
  poly_eq_of_norm (values [h, t, u, s])
    ((var 0*var 3-var 2*var 3)+(var 2*var 3-var 1*var 3))
    ((var 0*var 3-var 1*var 3)) rfl

theorem carnot_ratio_product (h t u : Int) :
    (h-u)*u+(u-t)*h-(h-u)*(u-t) = (h-t)*u :=
  poly_eq_of_norm (values [h, t, u])
    ((var 0-var 2)*var 2+(var 2-var 1)*var 0-(var 0-var 2)*(var 2-var 1))
    ((var 0-var 1)*var 2) rfl

theorem entropy_penalty (h t a b : Int) :
    (h-t)*a-h*(a-b) = h*b-t*a :=
  poly_eq_of_norm (values [h, t, a, b])
    ((var 0-var 1)*var 2-var 0*(var 2-var 3))
    (var 0*var 3-var 1*var 2) rfl

theorem engine_reversal (h t s : Int) :
    work t h s = -(work h t s) :=
  poly_eq_of_norm (values [h, t, s])
    ((var 1*var 2-var 0*var 2))
    (-(var 0*var 2-var 1*var 2)) rfl

theorem refrigerator_performance (h t s : Int) :
    (h-t)*(t*s) = t*(work h t s) :=
  poly_eq_of_norm (values [h, t, s])
    ((var 0-var 1)*(var 1*var 2))
    (var 1*(var 0*var 2-var 1*var 2)) rfl

theorem heat_pump_gap (h t s : Int) :
    h*s-(work h t s) = t*s :=
  poly_eq_of_norm (values [h, t, s])
    (var 0*var 2-(var 0*var 2-var 1*var 2))
    (var 1*var 2) rfl

theorem kirchhoff_residual (a e u : Int) :
    transfer a e u u = (e-a)*u :=
  poly_eq_of_norm (values [a, e, u])
    ((var 1*var 2-var 0*var 2))
    ((var 1-var 0)*var 2) rfl

theorem gray_body_exchange (a u v : Int) :
    transfer a a u v = a*(u-v) :=
  poly_eq_of_norm (values [a, u, v])
    ((var 0*var 1-var 0*var 2))
    (var 0*(var 1-var 2)) rfl

theorem emission_balance (a b u v : Int) :
    (transfer a a u v)*b+(transfer b b v u)*a = 0 :=
  poly_eq_of_norm (values [a, b, u, v])
    ((var 0*var 2-var 0*var 3)*var 1+(var 1*var 3-var 1*var 2)*var 0)
    (0) rfl

theorem gray_layer_series (a b u v : Int) :
    (transfer a a u v)+(1-a)*(transfer b b u v) = transfer (a+b-a*b) (a+b-a*b) u v :=
  poly_eq_of_norm (values [a, b, u, v])
    ((var 0*var 2-var 0*var 3)+(1-var 0)*(var 1*var 2-var 1*var 3))
    (((var 0+var 1-var 0*var 1)*var 2-(var 0+var 1-var 0*var 1)*var 3)) rfl

theorem layer_transmission (a b : Int) :
    (1-a)*(1-b) = 1-(a+b-a*b) :=
  poly_eq_of_norm (values [a, b])
    ((1-var 0)*(1-var 1))
    (1-(var 0+var 1-var 0*var 1)) rfl

theorem black_cavity_filter (a u : Int) :
    a*u+(1-a)*u = u :=
  poly_eq_of_norm (values [a, u])
    (var 0*var 1+(1-var 0)*var 1)
    (var 1) rfl

theorem carnot_bound {h t a b : Int} (hs : t*a ≤ h*b) : h*(a-b) ≤ (h-t)*a := by
  apply ile_of_sub_nonneg
  rw [entropy_penalty]
  exact isub_nonneg_of_le hs

theorem carnot_equality {h t a b : Int} : (h-t)*a = h*(a-b) ↔ h*b = t*a := by
  constructor
  · intro e
    apply isub_eq_zero_iff.mp
    rw [← entropy_penalty, e, isub_self]
  · intro e
    apply isub_eq_zero_iff.mp
    rw [entropy_penalty, e, isub_self]

theorem carnot_positive {h t s : Int} (hh : t < h) (hs : 0 < s) : 0 < work h t s := by
  rw [carnot_work]
  exact imul_pos_af (gap_pos hh) hs

theorem carnot_below_unity (h : Int) {t s : Int} (ht : 0 < t) (hs : 0 < s) :
    work h t s < h*s := by
  apply lt_of_gap
  rw [heat_pump_gap]
  exact imul_pos_af ht hs

theorem kirchhoff_law {a e u : Int} (hu : u ≠ 0) : transfer a e u u = 0 ↔ e = a := by
  rw [kirchhoff_residual, imul_comm]
  constructor
  · intro h
    exact isub_eq_zero_iff.mp (imul_cancel_ne_zero_af hu (h.trans (imul_zero _).symm))
  · intro h
    rw [h, isub_self, imul_zero]

theorem gray_heat_flow {a u v : Int} (ha : 0 < a) (h : v < u) : 0 < transfer a a u v := by
  rw [gray_body_exchange]
  exact imul_pos_af ha (gap_pos h)

end ExactCert8.Physics
