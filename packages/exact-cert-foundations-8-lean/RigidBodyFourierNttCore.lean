-- SPDX-License-Identifier: Apache-2.0
import QuantizationAttentionRingCore

/-!
# Rigid rotors and discrete transforms

Use body coordinates with diagonal inertia (a,b,c). The right sides of
Euler's equations give the rates of the components of angular momentum
in this frame. Energy always denotes twice the kinetic energy.

Forward and inverse transforms use unnormalized matrices. The
four-point NTT also gives the modular inverse of the scale factor.
Modular equalities have explicit witnesses in the integers.
-/

namespace ExactCert8.Rotor

open PExpr

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-! ## Euler equations and first integrals -/

def energy (a b c x y z : Int) := a*x*x + b*y*y + c*z*z

def moment (a b c x y z : Int) := a*a*x*x + b*b*y*y + c*c*z*z

def speed (x y z : Int) := x*x + y*y + z*z

def roll (b c y z : Int) := (b - c)*y*z

def pitch (c a z x : Int) := (c - a)*z*x

def yaw (a b x y : Int) := (a - b)*x*y

theorem moment_is_squared_norm (a b c x y z : Int) :
    moment a b c x y z = speed (a*x) (b*y) (c*z) :=
  poly_eq_of_norm (values [a, b, c, x, y, z])
    (var 0*var 0*var 3*var 3 + var 1*var 1*var 4*var 4 + var 2*var 2*var 5*var 5)
    (var 0*var 3*(var 0*var 3) + var 1*var 4*(var 1*var 4) + var 2*var 5*(var 2*var 5)) rfl

theorem energy_momentum_pairing (a b c x y z : Int) :
    energy a b c x y z = x*(a*x) + y*(b*y) + z*(c*z) :=
  poly_eq_of_norm (values [a, b, c, x, y, z])
    (var 0*var 3*var 3 + var 1*var 4*var 4 + var 2*var 5*var 5)
    (var 3*(var 0*var 3) + var 4*(var 1*var 4) + var 5*(var 2*var 5)) rfl

theorem euler_cross_first (b c y z : Int) :
    roll b c y z = b*y*z - c*z*y :=
  poly_eq_of_norm (values [b, c, y, z])
    ((var 0 - var 1)*var 2*var 3)
    (var 0*var 2*var 3 - var 1*var 3*var 2) rfl

theorem euler_cross_second (c a z x : Int) :
    pitch c a z x = c*z*x - a*x*z :=
  poly_eq_of_norm (values [c, a, z, x])
    ((var 0 - var 1)*var 2*var 3)
    (var 0*var 2*var 3 - var 1*var 3*var 2) rfl

theorem euler_cross_third (a b x y : Int) :
    yaw a b x y = a*x*y - b*y*x :=
  poly_eq_of_norm (values [a, b, x, y])
    ((var 0 - var 1)*var 2*var 3)
    (var 0*var 2*var 3 - var 1*var 3*var 2) rfl

theorem torque_free_power (a b c x y z : Int) :
    x*roll b c y z + y*pitch c a z x + z*yaw a b x y = 0 :=
  poly_eq_of_norm (values [a, b, c, x, y, z])
    (var 3*((var 1 - var 2)*var 4*var 5) + var 4*((var 2 - var 0)*var 5*var 3) + var 5*((var 0 -
      var 1)*var 3*var 4))
    0 rfl

theorem moment_tangent (a b c x y z : Int) :
    a*x*roll b c y z + b*y*pitch c a z x + c*z*yaw a b x y = 0 :=
  poly_eq_of_norm (values [a, b, c, x, y, z])
    (var 0*var 3*((var 1 - var 2)*var 4*var 5) + var 1*var 4*((var 2 - var 0)*var 5*var 3) +
      var 2*var 5*((var 0 - var 1)*var 3*var 4))
    0 rfl

theorem poinsot_cross_norm (a b c x y z : Int) :
    speed x y z*moment a b c x y z - energy a b c x y z*energy a b c x y z = speed (roll b c y z)
      (pitch c a z x) (yaw a b x y) :=
  poly_eq_of_norm (values [a, b, c, x, y, z])
    ((var 3*var 3 + var 4*var 4 + var 5*var 5)*(var 0*var 0*var 3*var 3 + var 1*var 1*var 4*var 4
      + var 2*var 2*var 5*var 5) - (var 0*var 3*var 3 + var 1*var 4*var 4 +
      var 2*var 5*var 5)*(var 0*var 3*var 3 + var 1*var 4*var 4 + var 2*var 5*var 5))
    ((var 1 - var 2)*var 4*var 5*((var 1 - var 2)*var 4*var 5) + (var 2 -
      var 0)*var 5*var 3*((var 2 - var 0)*var 5*var 3) + (var 0 - var 1)*var 3*var 4*((var 0 -
      var 1)*var 3*var 4)) rfl

def Euler (a b c x y z u v w : Int) :=
  a*u = roll b c y z ∧ b*v = pitch c a z x ∧ c*w = yaw a b x y

theorem energy_rate {a b c x y z u v w : Int} (h : Euler a b c x y z u v w) :
    x*(a*u) + y*(b*v) + z*(c*w) = 0 := by
  rw [h.1, h.2.1, h.2.2]
  exact torque_free_power a b c x y z

theorem angular_momentum_rate {a b c x y z u v w : Int} (h : Euler a b c x y z u v w) :
    a*x*(a*u) + b*y*(b*v) + c*z*(c*w) = 0 := by
  rw [h.1, h.2.1, h.2.2]
  exact moment_tangent a b c x y z

theorem energy_forward_expansion (a b c x y z u v w t : Int) :
    energy a b c (x + t*u) (y + t*v) (z + t*w) - energy a b c x y z = 2*t*(x*(a*u) + y*(b*v) +
      z*(c*w)) + t*t*energy a b c u v w :=
  poly_eq_of_norm (values [a, b, c, x, y, z, u, v, w, t])
    (var 0*(var 3 + var 9*var 6)*(var 3 + var 9*var 6) + var 1*(var 4 + var 9*var 7)*(var 4 +
      var 9*var 7) + var 2*(var 5 + var 9*var 8)*(var 5 + var 9*var 8) - (var 0*var 3*var 3 +
      var 1*var 4*var 4 + var 2*var 5*var 5))
    (2*var 9*(var 3*(var 0*var 6) + var 4*(var 1*var 7) + var 5*(var 2*var 8)) +
      var 9*var 9*(var 0*var 6*var 6 + var 1*var 7*var 7 + var 2*var 8*var 8)) rfl

theorem energy_centered_difference (a b c x y z u v w t : Int) :
    energy a b c (x + t*u) (y + t*v) (z + t*w) - energy a b c (x - t*u) (y - t*v) (z - t*w) =
      4*t*(x*(a*u) + y*(b*v) + z*(c*w)) :=
  poly_eq_of_norm (values [a, b, c, x, y, z, u, v, w, t])
    (var 0*(var 3 + var 9*var 6)*(var 3 + var 9*var 6) + var 1*(var 4 + var 9*var 7)*(var 4 +
      var 9*var 7) + var 2*(var 5 + var 9*var 8)*(var 5 + var 9*var 8) - (var 0*(var 3 -
      var 9*var 6)*(var 3 - var 9*var 6) + var 1*(var 4 - var 9*var 7)*(var 4 - var 9*var 7) +
      var 2*(var 5 - var 9*var 8)*(var 5 - var 9*var 8)))
    (4*var 9*(var 3*(var 0*var 6) + var 4*(var 1*var 7) + var 5*(var 2*var 8))) rfl

theorem forward_energy_drift {a b c x y z u v w : Int}
    (h : Euler a b c x y z u v w) (t : Int) :
    energy a b c (x+t*u) (y+t*v) (z+t*w) - energy a b c x y z = t*t*energy a b c u v w := by
  rw [energy_forward_expansion, energy_rate h, imul_zero, izero_add]

theorem midpoint_energy_conservation {a b c x y z u v w : Int}
    (h : Euler a b c x y z u v w) (t : Int) :
    energy a b c (x+t*u) (y+t*v) (z+t*w) = energy a b c (x-t*u) (y-t*v) (z-t*w) := by
  apply isub_eq_zero_iff.mp
  rw [energy_centered_difference, energy_rate h, imul_zero]

theorem moment_forward_expansion (a b c x y z u v w t : Int) :
    moment a b c (x + t*u) (y + t*v) (z + t*w) - moment a b c x y z = 2*t*(a*x*(a*u) + b*y*(b*v) +
      c*z*(c*w)) + t*t*moment a b c u v w :=
  poly_eq_of_norm (values [a, b, c, x, y, z, u, v, w, t])
    (var 0*var 0*(var 3 + var 9*var 6)*(var 3 + var 9*var 6) + var 1*var 1*(var 4 +
      var 9*var 7)*(var 4 + var 9*var 7) + var 2*var 2*(var 5 + var 9*var 8)*(var 5 + var 9*var 8)
      - (var 0*var 0*var 3*var 3 + var 1*var 1*var 4*var 4 + var 2*var 2*var 5*var 5))
    (2*var 9*(var 0*var 3*(var 0*var 6) + var 1*var 4*(var 1*var 7) + var 2*var 5*(var 2*var 8)) +
      var 9*var 9*(var 0*var 0*var 6*var 6 + var 1*var 1*var 7*var 7 + var 2*var 2*var 8*var 8))
      rfl

theorem moment_centered_difference (a b c x y z u v w t : Int) :
    moment a b c (x + t*u) (y + t*v) (z + t*w) - moment a b c (x - t*u) (y - t*v) (z - t*w) =
      4*t*(a*x*(a*u) + b*y*(b*v) + c*z*(c*w)) :=
  poly_eq_of_norm (values [a, b, c, x, y, z, u, v, w, t])
    (var 0*var 0*(var 3 + var 9*var 6)*(var 3 + var 9*var 6) + var 1*var 1*(var 4 +
      var 9*var 7)*(var 4 + var 9*var 7) + var 2*var 2*(var 5 + var 9*var 8)*(var 5 + var 9*var 8)
      - (var 0*var 0*(var 3 - var 9*var 6)*(var 3 - var 9*var 6) + var 1*var 1*(var 4 -
      var 9*var 7)*(var 4 - var 9*var 7) + var 2*var 2*(var 5 - var 9*var 8)*(var 5 -
      var 9*var 8)))
    (4*var 9*(var 0*var 3*(var 0*var 6) + var 1*var 4*(var 1*var 7) + var 2*var 5*(var 2*var 8)))
      rfl

theorem forward_moment_drift {a b c x y z u v w : Int}
    (h : Euler a b c x y z u v w) (t : Int) :
    moment a b c (x+t*u) (y+t*v) (z+t*w) - moment a b c x y z = t*t*moment a b c u v w := by
  rw [moment_forward_expansion, angular_momentum_rate h, imul_zero, izero_add]

theorem midpoint_moment_conservation {a b c x y z u v w : Int}
    (h : Euler a b c x y z u v w) (t : Int) :
    moment a b c (x+t*u) (y+t*v) (z+t*w) = moment a b c (x-t*u) (y-t*v) (z-t*w) := by
  apply isub_eq_zero_iff.mp
  rw [moment_centered_difference, angular_momentum_rate h, imul_zero]

/-! ## Scaling, symmetries and Poinsot bounds -/

theorem energy_velocity_scale (a b c x y z t : Int) :
    energy a b c (t*x) (t*y) (t*z) = t*t*energy a b c x y z :=
  poly_eq_of_norm (values [a, b, c, x, y, z, t])
    (var 0*(var 6*var 3)*(var 6*var 3) + var 1*(var 6*var 4)*(var 6*var 4) +
      var 2*(var 6*var 5)*(var 6*var 5))
    (var 6*var 6*(var 0*var 3*var 3 + var 1*var 4*var 4 + var 2*var 5*var 5)) rfl

theorem energy_inertia_scale (a b c x y z d : Int) :
    energy (d*a) (d*b) (d*c) x y z = d*energy a b c x y z :=
  poly_eq_of_norm (values [a, b, c, x, y, z, d])
    (var 6*var 0*var 3*var 3 + var 6*var 1*var 4*var 4 + var 6*var 2*var 5*var 5)
    (var 6*(var 0*var 3*var 3 + var 1*var 4*var 4 + var 2*var 5*var 5)) rfl

theorem energy_isotropic_shift (a b c x y z d : Int) :
    energy (a + d) (b + d) (c + d) x y z = energy a b c x y z + d*speed x y z :=
  poly_eq_of_norm (values [a, b, c, x, y, z, d])
    ((var 0 + var 6)*var 3*var 3 + (var 1 + var 6)*var 4*var 4 + (var 2 + var 6)*var 5*var 5)
    (var 0*var 3*var 3 + var 1*var 4*var 4 + var 2*var 5*var 5 + var 6*(var 3*var 3 + var 4*var 4
      + var 5*var 5)) rfl

theorem energy_cyclic (a b c x y z : Int) :
    energy b c a y z x = energy a b c x y z :=
  poly_eq_of_norm (values [a, b, c, x, y, z])
    (var 1*var 4*var 4 + var 2*var 5*var 5 + var 0*var 3*var 3)
    (var 0*var 3*var 3 + var 1*var 4*var 4 + var 2*var 5*var 5) rfl

theorem energy_spherical (a x y z : Int) :
    energy a a a x y z = a*speed x y z :=
  poly_eq_of_norm (values [a, x, y, z])
    (var 0*var 1*var 1 + var 0*var 2*var 2 + var 0*var 3*var 3)
    (var 0*(var 1*var 1 + var 2*var 2 + var 3*var 3)) rfl

theorem energy_axial_split (a c x y z : Int) :
    energy a a c x y z = a*speed x y z + (c - a)*z*z :=
  poly_eq_of_norm (values [a, c, x, y, z])
    (var 0*var 2*var 2 + var 0*var 3*var 3 + var 1*var 4*var 4)
    (var 0*(var 2*var 2 + var 3*var 3 + var 4*var 4) + (var 1 - var 0)*var 4*var 4) rfl

theorem moment_velocity_scale (a b c x y z t : Int) :
    moment a b c (t*x) (t*y) (t*z) = t*t*moment a b c x y z :=
  poly_eq_of_norm (values [a, b, c, x, y, z, t])
    (var 0*var 0*(var 6*var 3)*(var 6*var 3) + var 1*var 1*(var 6*var 4)*(var 6*var 4) +
      var 2*var 2*(var 6*var 5)*(var 6*var 5))
    (var 6*var 6*(var 0*var 0*var 3*var 3 + var 1*var 1*var 4*var 4 + var 2*var 2*var 5*var 5))
      rfl

theorem moment_inertia_scale (a b c x y z d : Int) :
    moment (d*a) (d*b) (d*c) x y z = d*d*moment a b c x y z :=
  poly_eq_of_norm (values [a, b, c, x, y, z, d])
    (var 6*var 0*(var 6*var 0)*var 3*var 3 + var 6*var 1*(var 6*var 1)*var 4*var 4 +
      var 6*var 2*(var 6*var 2)*var 5*var 5)
    (var 6*var 6*(var 0*var 0*var 3*var 3 + var 1*var 1*var 4*var 4 + var 2*var 2*var 5*var 5))
      rfl

theorem moment_isotropic_shift (a b c x y z d : Int) :
    moment (a + d) (b + d) (c + d) x y z = moment a b c x y z + 2*d*energy a b c x y z + d*d*speed
      x y z :=
  poly_eq_of_norm (values [a, b, c, x, y, z, d])
    ((var 0 + var 6)*(var 0 + var 6)*var 3*var 3 + (var 1 + var 6)*(var 1 + var 6)*var 4*var 4 +
      (var 2 + var 6)*(var 2 + var 6)*var 5*var 5)
    (var 0*var 0*var 3*var 3 + var 1*var 1*var 4*var 4 + var 2*var 2*var 5*var 5 +
      2*var 6*(var 0*var 3*var 3 + var 1*var 4*var 4 + var 2*var 5*var 5) +
      var 6*var 6*(var 3*var 3 + var 4*var 4 + var 5*var 5)) rfl

theorem moment_cyclic (a b c x y z : Int) :
    moment b c a y z x = moment a b c x y z :=
  poly_eq_of_norm (values [a, b, c, x, y, z])
    (var 1*var 1*var 4*var 4 + var 2*var 2*var 5*var 5 + var 0*var 0*var 3*var 3)
    (var 0*var 0*var 3*var 3 + var 1*var 1*var 4*var 4 + var 2*var 2*var 5*var 5) rfl

theorem moment_spherical (a x y z : Int) :
    moment a a a x y z = a*a*speed x y z :=
  poly_eq_of_norm (values [a, x, y, z])
    (var 0*var 0*var 1*var 1 + var 0*var 0*var 2*var 2 + var 0*var 0*var 3*var 3)
    (var 0*var 0*(var 1*var 1 + var 2*var 2 + var 3*var 3)) rfl

theorem moment_axial_split (a c x y z : Int) :
    moment a a c x y z = a*a*speed x y z + (c - a)*(c + a)*z*z :=
  poly_eq_of_norm (values [a, c, x, y, z])
    (var 0*var 0*var 2*var 2 + var 0*var 0*var 3*var 3 + var 1*var 1*var 4*var 4)
    (var 0*var 0*(var 2*var 2 + var 3*var 3 + var 4*var 4) + (var 1 - var 0)*(var 1 +
      var 0)*var 4*var 4) rfl

theorem poinsot_lower_gap (a b c x y z : Int) :
    moment a b c x y z - a*energy a b c x y z = (b - a)*(b*(y*y)) + (c - a)*(c*(z*z)) :=
  poly_eq_of_norm (values [a, b, c, x, y, z])
    (var 0*var 0*var 3*var 3 + var 1*var 1*var 4*var 4 + var 2*var 2*var 5*var 5 -
      var 0*(var 0*var 3*var 3 + var 1*var 4*var 4 + var 2*var 5*var 5))
    ((var 1 - var 0)*(var 1*(var 4*var 4)) + (var 2 - var 0)*(var 2*(var 5*var 5))) rfl

theorem poinsot_upper_gap (a b c x y z : Int) :
    c*energy a b c x y z - moment a b c x y z = (c - a)*(a*(x*x)) + (c - b)*(b*(y*y)) :=
  poly_eq_of_norm (values [a, b, c, x, y, z])
    (var 2*(var 0*var 3*var 3 + var 1*var 4*var 4 + var 2*var 5*var 5) - (var 0*var 0*var 3*var 3
      + var 1*var 1*var 4*var 4 + var 2*var 2*var 5*var 5))
    ((var 2 - var 0)*(var 0*(var 3*var 3)) + (var 2 - var 1)*(var 1*(var 4*var 4))) rfl

theorem separatrix_gap (a b c x y z : Int) :
    moment a b c x y z - b*energy a b c x y z = (c - b)*c*z*z - (b - a)*a*x*x :=
  poly_eq_of_norm (values [a, b, c, x, y, z])
    (var 0*var 0*var 3*var 3 + var 1*var 1*var 4*var 4 + var 2*var 2*var 5*var 5 -
      var 1*(var 0*var 3*var 3 + var 1*var 4*var 4 + var 2*var 5*var 5))
    ((var 2 - var 1)*var 2*var 5*var 5 - (var 1 - var 0)*var 0*var 3*var 3) rfl

theorem energy_lower_gap (a b c x y z : Int) :
    energy a b c x y z - a*speed x y z = (b - a)*(y*y) + (c - a)*(z*z) :=
  poly_eq_of_norm (values [a, b, c, x, y, z])
    (var 0*var 3*var 3 + var 1*var 4*var 4 + var 2*var 5*var 5 - var 0*(var 3*var 3 + var 4*var 4
      + var 5*var 5))
    ((var 1 - var 0)*(var 4*var 4) + (var 2 - var 0)*(var 5*var 5)) rfl

theorem energy_upper_gap (a b c x y z : Int) :
    c*speed x y z - energy a b c x y z = (c - a)*(x*x) + (c - b)*(y*y) :=
  poly_eq_of_norm (values [a, b, c, x, y, z])
    (var 2*(var 3*var 3 + var 4*var 4 + var 5*var 5) - (var 0*var 3*var 3 + var 1*var 4*var 4 +
      var 2*var 5*var 5))
    ((var 2 - var 0)*(var 3*var 3) + (var 2 - var 1)*(var 4*var 4)) rfl

theorem poinsot_double_gap (a b c x y z : Int) :
    (a + c)*energy a b c x y z - moment a b c x y z - a*c*speed x y z = (b - a)*((c - b)*(y*y)) :=
  poly_eq_of_norm (values [a, b, c, x, y, z])
    ((var 0 + var 2)*(var 0*var 3*var 3 + var 1*var 4*var 4 + var 2*var 5*var 5) -
      (var 0*var 0*var 3*var 3 + var 1*var 1*var 4*var 4 + var 2*var 2*var 5*var 5) -
      var 0*var 2*(var 3*var 3 + var 4*var 4 + var 5*var 5))
    ((var 1 - var 0)*((var 2 - var 1)*(var 4*var 4))) rfl

theorem recover_roll (a b c x y z : Int) :
    moment a b c x y z - (b + c)*energy a b c x y z + b*c*speed x y z = (b - a)*(c - a)*x*x :=
  poly_eq_of_norm (values [a, b, c, x, y, z])
    (var 0*var 0*var 3*var 3 + var 1*var 1*var 4*var 4 + var 2*var 2*var 5*var 5 - (var 1 +
      var 2)*(var 0*var 3*var 3 + var 1*var 4*var 4 + var 2*var 5*var 5) +
      var 1*var 2*(var 3*var 3 + var 4*var 4 + var 5*var 5))
    ((var 1 - var 0)*(var 2 - var 0)*var 3*var 3) rfl

theorem recover_yaw (a b c x y z : Int) :
    moment a b c x y z - (a + b)*energy a b c x y z + a*b*speed x y z = (c - a)*(c - b)*z*z :=
  poly_eq_of_norm (values [a, b, c, x, y, z])
    (var 0*var 0*var 3*var 3 + var 1*var 1*var 4*var 4 + var 2*var 2*var 5*var 5 - (var 0 +
      var 1)*(var 0*var 3*var 3 + var 1*var 4*var 4 + var 2*var 5*var 5) +
      var 0*var 1*(var 3*var 3 + var 4*var 4 + var 5*var 5))
    ((var 2 - var 0)*(var 2 - var 1)*var 5*var 5) rfl

theorem speed_nonnegative (x y z : Int) : 0 ≤ speed x y z :=
  ile_add_nonneg (ile_add_nonneg (isq_nonneg_af x) (isq_nonneg_af y)) (isq_nonneg_af z)

theorem moment_nonnegative (a b c x y z : Int) : 0 ≤ moment a b c x y z := by
  rw [moment_is_squared_norm]
  exact speed_nonnegative _ _ _

theorem energy_nonnegative {a b c : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (x y z : Int) : 0 ≤ energy a b c x y z := by
  unfold energy
  rw [imul_assoc a, imul_assoc b, imul_assoc c]
  exact ile_add_nonneg (ile_add_nonneg (imul_nonneg_af ha (isq_nonneg_af x))
    (imul_nonneg_af hb (isq_nonneg_af y))) (imul_nonneg_af hc (isq_nonneg_af z))

theorem inertia_cauchy (a b c x y z : Int) :
    energy a b c x y z * energy a b c x y z ≤ speed x y z * moment a b c x y z := by
  apply ile_of_sub_nonneg
  rw [poinsot_cross_norm]
  exact speed_nonnegative _ _ _

theorem energy_min {a b c : Int} (ab : a ≤ b) (ac : a ≤ c) (x y z : Int) :
    a * speed x y z ≤ energy a b c x y z := by
  apply ile_of_sub_nonneg
  rw [energy_lower_gap]
  exact ile_add_nonneg (imul_nonneg_af (isub_nonneg_of_le ab) (isq_nonneg_af y))
    (imul_nonneg_af (isub_nonneg_of_le ac) (isq_nonneg_af z))

theorem energy_max {a b c : Int} (ac : a ≤ c) (bc : b ≤ c) (x y z : Int) :
    energy a b c x y z ≤ c * speed x y z := by
  apply ile_of_sub_nonneg
  rw [energy_upper_gap]
  exact ile_add_nonneg (imul_nonneg_af (isub_nonneg_of_le ac) (isq_nonneg_af x))
    (imul_nonneg_af (isub_nonneg_of_le bc) (isq_nonneg_af y))

theorem poinsot_min {a b c : Int} (hb : 0 ≤ b) (ab : a ≤ b) (bc : b ≤ c) (x y z : Int) :
    a * energy a b c x y z ≤ moment a b c x y z := by
  apply ile_of_sub_nonneg
  rw [poinsot_lower_gap]
  exact ile_add_nonneg
    (imul_nonneg_af (isub_nonneg_of_le ab) (imul_nonneg_af hb (isq_nonneg_af y)))
    (imul_nonneg_af (isub_nonneg_of_le (ile_trans_af ab bc))
      (imul_nonneg_af (ile_trans_af hb bc) (isq_nonneg_af z)))

theorem poinsot_max {a b c : Int} (ha : 0 ≤ a) (ab : a ≤ b) (bc : b ≤ c) (x y z : Int) :
    moment a b c x y z ≤ c * energy a b c x y z := by
  apply ile_of_sub_nonneg
  rw [poinsot_upper_gap]
  exact ile_add_nonneg
    (imul_nonneg_af (isub_nonneg_of_le (ile_trans_af ab bc)) (imul_nonneg_af ha (isq_nonneg_af x)))
    (imul_nonneg_af (isub_nonneg_of_le bc)
      (imul_nonneg_af (ile_trans_af ha ab) (isq_nonneg_af y)))

theorem poinsot_sandwich {a b c : Int} (ha : 0 < a) (ab : a < b) (bc : b < c)
    (x y z : Int) : a * energy a b c x y z ≤ moment a b c x y z ∧
      moment a b c x y z ≤ c * energy a b c x y z := by
  have h := pos_nonneg ha
  have u := ile_of_sub_nonneg (pos_nonneg (gap_pos ab))
  have v := ile_of_sub_nonneg (pos_nonneg (gap_pos bc))
  exact ⟨poinsot_min (ile_trans_af h u) u v x y z, poinsot_max h u v x y z⟩

theorem moment_secant {a b c : Int} (ab : a ≤ b) (bc : b ≤ c) (x y z : Int) :
    moment a b c x y z + a*c*speed x y z ≤ (a+c)*energy a b c x y z := by
  apply ile_of_sub_nonneg
  rw [Int.sub_eq_add_neg, ineg_add, ← iadd_assoc]
  change 0 ≤ (a+c)*energy a b c x y z - moment a b c x y z - a*c*speed x y z
  rw [poinsot_double_gap]
  exact imul_nonneg_af (isub_nonneg_of_le ab)
    (imul_nonneg_af (isub_nonneg_of_le bc) (isq_nonneg_af y))

theorem separatrix_criterion (a b c x y z : Int) :
    moment a b c x y z = b * energy a b c x y z ↔ (c-b)*c*z*z = (b-a)*a*x*x := by
  constructor
  · intro h
    apply isub_eq_zero_iff.mp
    rw [← separatrix_gap a b c x y z, h, isub_self]
  · intro h
    apply isub_eq_zero_iff.mp
    rw [separatrix_gap, h, isub_self]

/-! ## Principal axes and the linearized Euler equations -/

def AtRestInBody (a b c x y z : Int) := Euler a b c x y z 0 0 0

theorem fixed_spin_criterion (a b c x y z : Int) :
    AtRestInBody a b c x y z ↔
      roll b c y z = 0 ∧ pitch c a z x = 0 ∧ yaw a b x y = 0 := by
  unfold AtRestInBody Euler
  rw [imul_zero, imul_zero, imul_zero]
  exact ⟨fun h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩,
    fun h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩

theorem principal_roll (a b c x : Int) : AtRestInBody a b c x 0 0 := by
  apply (fixed_spin_criterion ..).mpr
  unfold roll pitch yaw
  rw [imul_zero, imul_zero, imul_zero, izero_mul]
  exact ⟨rfl, rfl, rfl⟩

theorem principal_pitch (a b c y : Int) : AtRestInBody a b c 0 y 0 := by
  apply (fixed_spin_criterion ..).mpr
  unfold roll pitch yaw
  rw [imul_zero, imul_zero, imul_zero, izero_mul]
  exact ⟨rfl, rfl, rfl⟩

theorem principal_yaw (a b c z : Int) : AtRestInBody a b c 0 0 z := by
  apply (fixed_spin_criterion ..).mpr
  unfold roll pitch yaw
  rw [imul_zero, izero_mul, imul_zero, imul_zero]
  exact ⟨rfl, rfl, rfl⟩

theorem spherical_equilibrium (a x y z : Int) : AtRestInBody a a a x y z := by
  apply (fixed_spin_criterion ..).mpr
  unfold roll pitch yaw
  rw [isub_self, izero_mul, izero_mul, izero_mul, izero_mul]
  exact ⟨rfl, rfl, rfl⟩

theorem symmetric_equator (a c x y : Int) : AtRestInBody a a c x y 0 := by
  apply (fixed_spin_criterion ..).mpr
  unfold roll pitch yaw
  rw [imul_zero, imul_zero, izero_mul, isub_self, izero_mul, izero_mul]
  exact ⟨rfl, rfl, rfl⟩

theorem symmetric_axial_rate {a c x y z u v w : Int} (hc : c ≠ 0)
    (h : Euler a a c x y z u v w) : w = 0 := by
  apply imul_cancel_ne_zero_af hc
  rw [h.2.2, yaw, isub_self, izero_mul, izero_mul, imul_zero]

theorem symmetric_transverse_rate {a c x y z u v w : Int} (ha : a ≠ 0)
    (h : Euler a a c x y z u v w) : x*u + y*v = 0 := by
  have g := energy_rate h
  rw [h.2.2, yaw, isub_self, izero_mul, izero_mul, imul_zero, iadd_zero] at g
  apply imul_cancel_ne_zero_af ha
  rw [imul_add, ← imul_assoc, imul_comm a x, imul_assoc, ← imul_assoc a y,
      imul_comm a y, imul_assoc y, imul_zero]
  exact g

theorem zero_product_of_fixed {a b x y : Int} (hab : a ≠ b)
    (h : (a-b)*x*y = 0) : x*y = 0 := by
  have hab' : a-b ≠ 0 := fun e => hab (isub_eq_zero_iff.mp e)
  apply imul_cancel_ne_zero_af hab'
  rw [← imul_assoc, imul_zero, h]

theorem triaxial_fixed {a b c x y z : Int} (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (h : AtRestInBody a b c x y z) : x*y = 0 ∧ y*z = 0 ∧ z*x = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := (fixed_spin_criterion ..).mp h
  exact ⟨zero_product_of_fixed ab h₃, zero_product_of_fixed bc h₁, zero_product_of_fixed ca h₂⟩

theorem fixed_collinear {a b c x y z : Int} (h : AtRestInBody a b c x y z) :
    speed x y z * moment a b c x y z = energy a b c x y z * energy a b c x y z := by
  obtain ⟨h₁, h₂, h₃⟩ := (fixed_spin_criterion ..).mp h
  apply isub_eq_zero_iff.mp
  rw [poinsot_cross_norm, h₁, h₂, h₃]
  rfl

/-! Each two by two transverse linearization has zero trace. Squaring it
gives a scalar matrix. The sign of that scalar distinguishes growth
from oscillation after clearing the positive transverse inertias. -/

theorem linearized_roll_square (a b c x y : Int) :
    pitch c a (yaw a b x y) x = -((c - a)*(b - a)*(x*x))*y :=
  poly_eq_of_norm (values [a, b, c, x, y])
    ((var 2 - var 0)*((var 0 - var 1)*var 3*var 4)*var 3)
    (-((var 2 - var 0)*(var 1 - var 0)*(var 3*var 3))*var 4) rfl

theorem linearized_pitch_square (a b c x y : Int) :
    roll b c y (yaw a b x y) = (b - a)*(c - b)*(y*y)*x :=
  poly_eq_of_norm (values [a, b, c, x, y])
    ((var 1 - var 2)*var 4*((var 0 - var 1)*var 3*var 4))
    ((var 1 - var 0)*(var 2 - var 1)*(var 4*var 4)*var 3) rfl

theorem linearized_yaw_square (a b c x z : Int) :
    roll b c (pitch c a z x) z = -((c - b)*(c - a)*(z*z))*x :=
  poly_eq_of_norm (values [a, b, c, x, z])
    ((var 1 - var 2)*((var 2 - var 0)*var 4*var 3)*var 4)
    (-((var 2 - var 1)*(var 2 - var 0)*(var 4*var 4))*var 3) rfl

/-! For the transverse system u' = av and v' = bu, a centered step
preserves the quadratic invariant even when it is indefinite. -/

theorem linearized_invariant (a b u v t : Int) :
    b*(u + t*a*v)*(u + t*a*v) - a*(v + t*b*u)*(v + t*b*u) = b*(u - t*a*v)*(u - t*a*v) - a*(v -
      t*b*u)*(v - t*b*u) :=
  poly_eq_of_norm (values [a, b, u, v, t])
    (var 1*(var 2 + var 4*var 0*var 3)*(var 2 + var 4*var 0*var 3) - var 0*(var 3 +
      var 4*var 1*var 2)*(var 3 + var 4*var 1*var 2))
    (var 1*(var 2 - var 4*var 0*var 3)*(var 2 - var 4*var 0*var 3) - var 0*(var 3 -
      var 4*var 1*var 2)*(var 3 - var 4*var 1*var 2)) rfl

theorem pitch_growth_factor (a b c : Int) :
    (b - c)*(a - b) = (b - a)*(c - b) :=
  poly_eq_of_norm (values [a, b, c])
    ((var 1 - var 2)*(var 0 - var 1))
    ((var 1 - var 0)*(var 2 - var 1)) rfl

theorem roll_growth_factor (a b c : Int) :
    (c - a)*(a - b) = -((c - a)*(b - a)) :=
  poly_eq_of_norm (values [a, b, c])
    ((var 2 - var 0)*(var 0 - var 1))
    (-((var 2 - var 0)*(var 1 - var 0))) rfl

theorem yaw_growth_factor (a b c : Int) :
    (b - c)*(c - a) = -((c - b)*(c - a)) :=
  poly_eq_of_norm (values [a, b, c])
    ((var 1 - var 2)*(var 2 - var 0))
    (-((var 2 - var 1)*(var 2 - var 0))) rfl

theorem intermediate_growth_max (a b c : Int) :
    (c - a)*(c - a) - 4*((b - a)*(c - b)) = (2*b - a - c)*(2*b - a - c) :=
  poly_eq_of_norm (values [a, b, c])
    ((var 2 - var 0)*(var 2 - var 0) - 4*((var 1 - var 0)*(var 2 - var 1)))
    ((2*var 1 - var 0 - var 2)*(2*var 1 - var 0 - var 2)) rfl

theorem growth_upper_bound (a b c : Int) : 4*((b-a)*(c-b)) ≤ (c-a)*(c-a) := by
  apply ile_of_sub_nonneg
  rw [intermediate_growth_max]
  exact isq_nonneg_af _

theorem intermediate_unstable {a b c : Int} (ab : a < b) (bc : b < c) :
    0 < (b-a)*(c-b) := imul_pos_af (gap_pos ab) (gap_pos bc)

theorem pitch_exponential {a b c y : Int} (ab : a < b) (bc : b < c) (hy : y ≠ 0) :
    0 < (b-c)*(a-b)*(y*y) := by
  rw [pitch_growth_factor]
  exact imul_pos_af (intermediate_unstable ab bc) (isq_pos_of_ne_zero_af hy)

private theorem negative_of_positive {x : Int} (h : 0 < x) : -x < 0 := by
  apply lt_of_gap
  rw [Int.sub_eq_add_neg, ineg_neg, izero_add]
  exact h

theorem roll_oscillatory {a b c x : Int} (ab : a < b) (ac : a < c) (hx : x ≠ 0) :
    (c-a)*(a-b)*(x*x) < 0 := by
  rw [roll_growth_factor, ineg_mul]
  exact negative_of_positive (imul_pos_af (imul_pos_af (gap_pos ac) (gap_pos ab))
    (isq_pos_of_ne_zero_af hx))

theorem yaw_oscillatory {a b c z : Int} (ac : a < c) (bc : b < c) (hz : z ≠ 0) :
    (b-c)*(c-a)*(z*z) < 0 := by
  rw [yaw_growth_factor, ineg_mul]
  exact negative_of_positive (imul_pos_af (imul_pos_af (gap_pos bc) (gap_pos ac))
    (isq_pos_of_ne_zero_af hz))

/-! ## Cooley–Tukey butterflies

The second input is multiplied by the twiddle u+iv. The squared
norm multiplier is exactly two when u²+v² = 1.
-/

theorem butterfly_energy (x y : Int) :
    (x + y)*(x + y) + (x - y)*(x - y) = 2*(x*x + y*y) :=
  poly_eq_of_norm (values [x, y])
    ((var 0 + var 1)*(var 0 + var 1) + (var 0 - var 1)*(var 0 - var 1))
    (2*(var 0*var 0 + var 1*var 1)) rfl

theorem butterfly_inner (x y a b : Int) :
    (x + y)*(a + b) + (x - y)*(a - b) = 2*(x*a + y*b) :=
  poly_eq_of_norm (values [x, y, a, b])
    ((var 0 + var 1)*(var 2 + var 3) + (var 0 - var 1)*(var 2 - var 3))
    (2*(var 0*var 2 + var 1*var 3)) rfl

theorem butterfly_adjoint (x y a b : Int) :
    (x + y)*a + (x - y)*b = x*(a + b) + y*(a - b) :=
  poly_eq_of_norm (values [x, y, a, b])
    ((var 0 + var 1)*var 2 + (var 0 - var 1)*var 3)
    (var 0*(var 2 + var 3) + var 1*(var 2 - var 3)) rfl

theorem butterfly_inverse_sum (x y : Int) :
    x + y + (x - y) = 2*x :=
  poly_eq_of_norm (values [x, y])
    (var 0 + var 1 + (var 0 - var 1))
    (2*var 0) rfl

theorem butterfly_inverse_diff (x y : Int) :
    x + y - (x - y) = 2*y :=
  poly_eq_of_norm (values [x, y])
    (var 0 + var 1 - (var 0 - var 1))
    (2*var 1) rfl

theorem butterfly_hyperbolic (x y : Int) :
    (x + y)*(x + y) - (x - y)*(x - y) = 4*x*y :=
  poly_eq_of_norm (values [x, y])
    ((var 0 + var 1)*(var 0 + var 1) - (var 0 - var 1)*(var 0 - var 1))
    (4*var 0*var 1) rfl

theorem butterfly_area (x y a b : Int) :
    (x + y)*(a - b) - (x - y)*(a + b) = -2*(x*b - y*a) :=
  poly_eq_of_norm (values [x, y, a, b])
    ((var 0 + var 1)*(var 2 - var 3) - (var 0 - var 1)*(var 2 + var 3))
    (-2*(var 0*var 3 - var 1*var 2)) rfl

theorem butterfly_odd_product (x y a b : Int) :
    (x + y)*(a + b) - (x - y)*(a - b) = 2*(x*b + y*a) :=
  poly_eq_of_norm (values [x, y, a, b])
    ((var 0 + var 1)*(var 2 + var 3) - (var 0 - var 1)*(var 2 - var 3))
    (2*(var 0*var 3 + var 1*var 2)) rfl

theorem butterfly_dc_product (x y a b : Int) :
    x*a + y*b + (x*b + y*a) = (x + y)*(a + b) :=
  poly_eq_of_norm (values [x, y, a, b])
    (var 0*var 2 + var 1*var 3 + (var 0*var 3 + var 1*var 2))
    ((var 0 + var 1)*(var 2 + var 3)) rfl

theorem butterfly_nyquist_product (x y a b : Int) :
    x*a + y*b - (x*b + y*a) = (x - y)*(a - b) :=
  poly_eq_of_norm (values [x, y, a, b])
    (var 0*var 2 + var 1*var 3 - (var 0*var 3 + var 1*var 2))
    ((var 0 - var 1)*(var 2 - var 3)) rfl

def realMul (a b c d : Int) := a*c - b*d

def imagMul (a b c d : Int) := a*d + b*c

def normSq (a b : Int) := a*a + b*b

theorem twiddle_norm (u v c d : Int) :
    normSq (realMul u v c d) (imagMul u v c d) = normSq u v*normSq c d :=
  poly_eq_of_norm (values [u, v, c, d])
    ((var 0*var 2 - var 1*var 3)*(var 0*var 2 - var 1*var 3) + (var 0*var 3 +
      var 1*var 2)*(var 0*var 3 + var 1*var 2))
    ((var 0*var 0 + var 1*var 1)*(var 2*var 2 + var 3*var 3)) rfl

theorem twiddle_conjugate_real (u v c d : Int) :
    u*realMul u v c d + v*imagMul u v c d = normSq u v*c :=
  poly_eq_of_norm (values [u, v, c, d])
    (var 0*(var 0*var 2 - var 1*var 3) + var 1*(var 0*var 3 + var 1*var 2))
    ((var 0*var 0 + var 1*var 1)*var 2) rfl

theorem twiddle_conjugate_imag (u v c d : Int) :
    u*imagMul u v c d - v*realMul u v c d = normSq u v*d :=
  poly_eq_of_norm (values [u, v, c, d])
    (var 0*(var 0*var 3 + var 1*var 2) - var 1*(var 0*var 2 - var 1*var 3))
    ((var 0*var 0 + var 1*var 1)*var 3) rfl

theorem twiddle_area (u v a b c d : Int) :
    realMul u v a b*imagMul u v c d - imagMul u v a b*realMul u v c d = normSq u v*(a*d - b*c) :=
  poly_eq_of_norm (values [u, v, a, b, c, d])
    ((var 0*var 2 - var 1*var 3)*(var 0*var 5 + var 1*var 4) - (var 0*var 3 +
      var 1*var 2)*(var 0*var 4 - var 1*var 5))
    ((var 0*var 0 + var 1*var 1)*(var 2*var 5 - var 3*var 4)) rfl

theorem twiddle_inner (u v a b c d : Int) :
    realMul u v a b*realMul u v c d + imagMul u v a b*imagMul u v c d = normSq u v*(a*c + b*d) :=
  poly_eq_of_norm (values [u, v, a, b, c, d])
    ((var 0*var 2 - var 1*var 3)*(var 0*var 4 - var 1*var 5) + (var 0*var 3 +
      var 1*var 2)*(var 0*var 5 + var 1*var 4))
    ((var 0*var 0 + var 1*var 1)*(var 2*var 4 + var 3*var 5)) rfl

theorem complex_butterfly_energy (a b c d : Int) :
    normSq (a + c) (b + d) + normSq (a - c) (b - d) = 2*(normSq a b + normSq c d) :=
  poly_eq_of_norm (values [a, b, c, d])
    ((var 0 + var 2)*(var 0 + var 2) + (var 1 + var 3)*(var 1 + var 3) + ((var 0 - var 2)*(var 0 -
      var 2) + (var 1 - var 3)*(var 1 - var 3)))
    (2*(var 0*var 0 + var 1*var 1 + (var 2*var 2 + var 3*var 3))) rfl

theorem complex_butterfly_interference (a b c d : Int) :
    normSq (a + c) (b + d) - normSq (a - c) (b - d) = 4*(a*c + b*d) :=
  poly_eq_of_norm (values [a, b, c, d])
    ((var 0 + var 2)*(var 0 + var 2) + (var 1 + var 3)*(var 1 + var 3) - ((var 0 - var 2)*(var 0 -
      var 2) + (var 1 - var 3)*(var 1 - var 3)))
    (4*(var 0*var 2 + var 1*var 3)) rfl

theorem twiddled_butterfly (a b c d u v : Int) (h : normSq u v = 1) :
    normSq (a + realMul u v c d) (b + imagMul u v c d) +
    normSq (a - realMul u v c d) (b - imagMul u v c d) =
      2*(normSq a b + normSq c d) := by
  rw [complex_butterfly_energy, twiddle_norm, h, ione_mul]

/-! ## Walsh transform on the Boolean cube

A vector of length 2^n is stored as a balanced tree of depth n. Splitting
by the top bit makes the two convolution branches implement XOR. -/

def Band : Nat → Type
  | 0 => Int
  | n+1 => Band n × Band n

def plus : (n : Nat) → Band n → Band n → Band n
  | 0, x, y => Int.add x y
  | n+1, x, y => (plus n x.1 y.1, plus n x.2 y.2)

def minus : (n : Nat) → Band n → Band n → Band n
  | 0, x, y => Int.sub x y
  | n+1, x, y => (minus n x.1 y.1, minus n x.2 y.2)

def times : (n : Nat) → Band n → Band n → Band n
  | 0, x, y => Int.mul x y
  | n+1, x, y => (times n x.1 y.1, times n x.2 y.2)

def amplify : (n : Nat) → Int → Band n → Band n
  | 0, a, x => Int.mul a x
  | n+1, a, x => (amplify n a x.1, amplify n a x.2)

def inner : (n : Nat) → Band n → Band n → Int
  | 0, x, y => Int.mul x y
  | n+1, x, y => inner n x.1 y.1 + inner n x.2 y.2

def width : Nat → Int
  | 0 => 1
  | n+1 => 2 * width n

def walsh : (n : Nat) → Band n → Band n
  | 0, x => x
  | n+1, x =>
    (plus n (walsh n x.1) (walsh n x.2), minus n (walsh n x.1) (walsh n x.2))

def xorConv : (n : Nat) → Band n → Band n → Band n
  | 0, x, y => Int.mul x y
  | n+1, x, y =>
    (plus n (xorConv n x.1 y.1) (xorConv n x.2 y.2),
     plus n (xorConv n x.1 y.2) (xorConv n x.2 y.1))

theorem width_positive (n : Nat) : 0 < width n := by
  induction n with
  | zero => exact (show (0:Int) < 1 by decide)
  | succ n ih => exact imul_pos_af (show (0:Int) < 2 by decide) ih

private theorem pair_eq {A : Type} {x y z w : A} (hx : x = z) (hy : y = w) :
    (x,y) = (z,w) := by
  rw [hx, hy]

theorem amplitude_injective (n : Nat) {a : Int} (ha : a ≠ 0) (x y : Band n)
    (h : amplify n a x = amplify n a y) : x = y := by
  induction n with
  | zero => exact imul_cancel_ne_zero_af ha h
  | succ n ih =>
    exact pair_eq (ih x.1 y.1 (congrArg Prod.fst h))
      (ih x.2 y.2 (congrArg Prod.snd h))

theorem sum_of_differences (a b c d : Int) :
    a - b + (c - d) = a + c - (b + d) :=
  poly_eq_of_norm (values [a, b, c, d])
    (var 0 - var 1 + (var 2 - var 3))
    (var 0 + var 2 - (var 1 + var 3)) rfl

theorem difference_of_differences (a b c d : Int) :
    a - b - (c - d) = a - c - (b - d) :=
  poly_eq_of_norm (values [a, b, c, d])
    (var 0 - var 1 - (var 2 - var 3))
    (var 0 - var 2 - (var 1 - var 3)) rfl

theorem band_plus_plus (n : Nat) (a b c d : Band n) :
    plus n (plus n a b) (plus n c d) =
      plus n (plus n a c) (plus n b d) := by
  induction n with
  | zero => exact iadd_four_swap a b c d
  | succ n ih =>
    exact pair_eq (ih a.1 b.1 c.1 d.1) (ih a.2 b.2 c.2 d.2)

theorem band_plus_minus (n : Nat) (a b c d : Band n) :
    plus n (minus n a b) (minus n c d) =
      minus n (plus n a c) (plus n b d) := by
  induction n with
  | zero => exact sum_of_differences a b c d
  | succ n ih =>
    exact pair_eq (ih a.1 b.1 c.1 d.1) (ih a.2 b.2 c.2 d.2)

theorem band_minus_minus (n : Nat) (a b c d : Band n) :
    minus n (minus n a b) (minus n c d) =
      minus n (minus n a c) (minus n b d) := by
  induction n with
  | zero => exact difference_of_differences a b c d
  | succ n ih =>
    exact pair_eq (ih a.1 b.1 c.1 d.1) (ih a.2 b.2 c.2 d.2)

theorem band_double_sum (n : Nat) (a b : Band n) :
    plus n (plus n a b) (minus n a b) =
      amplify n 2 a := by
  induction n with
  | zero => exact butterfly_inverse_sum a b
  | succ n ih =>
    exact pair_eq (ih a.1 b.1) (ih a.2 b.2)

theorem band_double_difference (n : Nat) (a b : Band n) :
    minus n (plus n a b) (minus n a b) =
      amplify n 2 b := by
  induction n with
  | zero => exact butterfly_inverse_diff a b
  | succ n ih =>
    exact pair_eq (ih a.1 b.1) (ih a.2 b.2)

theorem band_convolution_sum (n : Nat) (a b c d : Band n) :
    plus n (plus n (times n a c) (times n b d)) (plus n (times n a d) (times n b c)) =
      times n (plus n a b) (plus n c d) := by
  induction n with
  | zero => exact butterfly_dc_product a b c d
  | succ n ih =>
    exact pair_eq (ih a.1 b.1 c.1 d.1) (ih a.2 b.2 c.2 d.2)

theorem band_convolution_difference (n : Nat) (a b c d : Band n) :
    minus n (plus n (times n a c) (times n b d)) (plus n (times n a d) (times n b c)) =
      times n (minus n a b) (minus n c d) := by
  induction n with
  | zero => exact butterfly_nyquist_product a b c d
  | succ n ih =>
    exact pair_eq (ih a.1 b.1 c.1 d.1) (ih a.2 b.2 c.2 d.2)

theorem amplify_twice (n : Nat) (a b : Int) (x : Band n) :
    amplify n a (amplify n b x) = amplify n (a*b) x := by
  induction n with
  | zero => exact (imul_assoc a b x).symm
  | succ n ih => exact pair_eq (ih x.1) (ih x.2)

theorem band_plancherel (n : Nat) (a b c d : Band n) :
    inner n (plus n a b) (plus n c d) + inner n (minus n a b) (minus n c d) =
      2*(inner n a c + inner n b d) := by
  induction n with
  | zero => exact butterfly_inner a b c d
  | succ n ih =>
    dsimp only [inner, plus, minus]
    rw [iadd_four_swap, ih, ih, ← imul_add, iadd_four_swap (inner n a.1 c.1)]

theorem walsh_plancherel (n : Nat) (x y : Band n) :
    inner n (walsh n x) (walsh n y) = width n * inner n x y := by
  induction n with
  | zero => exact (ione_mul _).symm
  | succ n ih =>
    dsimp only [walsh, inner, width]
    rw [band_plancherel, ih, ih, ← imul_add, imul_assoc]

theorem walsh_orthogonal (n : Nat) (x y : Band n) :
    inner n (walsh n x) (walsh n y) = 0 ↔ inner n x y = 0 := by
  rw [walsh_plancherel]
  constructor
  · intro h
    apply imul_cancel_ne_zero_af (pos_ne (width_positive n))
    rw [h, imul_zero]
  · intro h
    rw [h, imul_zero]

theorem walsh_add (n : Nat) (x y : Band n) :
    walsh n (plus n x y) = plus n (walsh n x) (walsh n y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [walsh, plus]
    rw [ih, ih]
    exact pair_eq (band_plus_plus n _ _ _ _) (band_plus_minus n _ _ _ _).symm

theorem walsh_sub (n : Nat) (x y : Band n) :
    walsh n (minus n x y) = minus n (walsh n x) (walsh n y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [walsh, minus]
    rw [ih, ih]
    exact pair_eq (band_plus_minus n _ _ _ _) (band_minus_minus n _ _ _ _)

theorem walsh_involution (n : Nat) (x : Band n) :
    walsh n (walsh n x) = amplify n (width n) x := by
  induction n with
  | zero => exact (ione_mul _).symm
  | succ n ih =>
    dsimp only [walsh, amplify, width]
    rw [walsh_add, walsh_sub, band_double_sum, band_double_difference, ih, ih,
        amplify_twice, amplify_twice]

theorem walsh_injective (n : Nat) (x y : Band n) (h : walsh n x = walsh n y) :
    x = y := by
  apply amplitude_injective n (pos_ne (width_positive n))
  rw [← walsh_involution, ← walsh_involution, h]

theorem walsh_convolution (n : Nat) (x y : Band n) :
    walsh n (xorConv n x y) = times n (walsh n x) (walsh n y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [walsh, xorConv, times]
    rw [walsh_add, walsh_add, ih, ih, ih, ih, band_convolution_sum, band_convolution_difference]

theorem xor_spectral_synthesis (n : Nat) (x y : Band n) :
    walsh n (times n (walsh n x) (walsh n y)) = amplify n (width n) (xorConv n x y) := by
  rw [← walsh_convolution, walsh_involution]

theorem band_product_comm (n : Nat) (a b : Band n) :
    times n a b =
      times n b a := by
  induction n with
  | zero => exact imul_comm a b
  | succ n ih =>
    exact pair_eq (ih a.1 b.1) (ih a.2 b.2)

theorem band_product_assoc (n : Nat) (a b c : Band n) :
    times n (times n a b) c =
      times n a (times n b c) := by
  induction n with
  | zero => exact imul_assoc a b c
  | succ n ih =>
    exact pair_eq (ih a.1 b.1 c.1) (ih a.2 b.2 c.2)

theorem band_product_add (n : Nat) (a b c : Band n) :
    times n a (plus n b c) =
      plus n (times n a b) (times n a c) := by
  induction n with
  | zero => exact imul_add a b c
  | succ n ih =>
    exact pair_eq (ih a.1 b.1 c.1) (ih a.2 b.2 c.2)

theorem xor_comm (n : Nat) (x y : Band n) : xorConv n x y = xorConv n y x := by
  apply walsh_injective
  rw [walsh_convolution, walsh_convolution, band_product_comm]

theorem xor_assoc (n : Nat) (x y z : Band n) :
    xorConv n (xorConv n x y) z = xorConv n x (xorConv n y z) := by
  apply walsh_injective
  rw [walsh_convolution, walsh_convolution, walsh_convolution, walsh_convolution,
      band_product_assoc]

theorem xor_distributes (n : Nat) (x y z : Band n) :
    xorConv n x (plus n y z) = plus n (xorConv n x y) (xorConv n x z) := by
  apply walsh_injective
  rw [walsh_convolution, walsh_add, walsh_add, walsh_convolution, walsh_convolution,
      band_product_add]

/-! ## Four-point DFT over the Gaussian integers

The transform of a real input is represented by the DC bin, Nyquist
bin and the real and imaginary parts of bin one. The last bin is its
complex conjugate. The chosen forward root is i. -/

def dc (a b c d : Int) := a + b + c + d

def nyquist (a b c d : Int) := a - b + c - d

def quadratic (a b c d : Int) := a*a + b*b + c*c + d*d

def inner4 (a b c d e f g h : Int) := a*e + b*f + c*g + d*h

def cyclic (a b c d e f g h : Int) := a*e + b*h + c*g + d*f

theorem radix_dc (a b c d : Int) :
    dc a b c d = a + c + (b + d) :=
  poly_eq_of_norm (values [a, b, c, d])
    (var 0 + var 1 + var 2 + var 3)
    (var 0 + var 2 + (var 1 + var 3)) rfl

theorem radix_nyquist (a b c d : Int) :
    nyquist a b c d = a + c - (b + d) :=
  poly_eq_of_norm (values [a, b, c, d])
    (var 0 - var 1 + var 2 - var 3)
    (var 0 + var 2 - (var 1 + var 3)) rfl

theorem dft_shift_nyquist (a b c d : Int) :
    nyquist d a b c = -nyquist a b c d :=
  poly_eq_of_norm (values [a, b, c, d])
    (var 3 - var 0 + var 1 - var 2)
    (-(var 0 - var 1 + var 2 - var 3)) rfl

theorem dft_modulate_dc (a b c d : Int) :
    dc a (-b) c (-d) = nyquist a b c d :=
  poly_eq_of_norm (values [a, b, c, d])
    (var 0 + -var 1 + var 2 + -var 3)
    (var 0 - var 1 + var 2 - var 3) rfl

theorem dft_modulate_nyquist (a b c d : Int) :
    nyquist a (-b) c (-d) = dc a b c d :=
  poly_eq_of_norm (values [a, b, c, d])
    (var 0 - -var 1 + var 2 - -var 3)
    (var 0 + var 1 + var 2 + var 3) rfl

theorem alternating_contrast (a b c d : Int) :
    dc a b c d*nyquist a b c d = (a + c)*(a + c) - (b + d)*(b + d) :=
  poly_eq_of_norm (values [a, b, c, d])
    ((var 0 + var 1 + var 2 + var 3)*(var 0 - var 1 + var 2 - var 3))
    ((var 0 + var 2)*(var 0 + var 2) - (var 1 + var 3)*(var 1 + var 3)) rfl

theorem dft_recover_origin (a b c d : Int) :
    dc a b c d + nyquist a b c d + 2*(a - c) = 4*a :=
  poly_eq_of_norm (values [a, b, c, d])
    (var 0 + var 1 + var 2 + var 3 + (var 0 - var 1 + var 2 - var 3) + 2*(var 0 - var 2))
    (4*var 0) rfl

theorem dft_recover_quarter (a b c d : Int) :
    dc a b c d - nyquist a b c d + 2*(b - d) = 4*b :=
  poly_eq_of_norm (values [a, b, c, d])
    (var 0 + var 1 + var 2 + var 3 - (var 0 - var 1 + var 2 - var 3) + 2*(var 1 - var 3))
    (4*var 1) rfl

theorem dft_recover_half (a b c d : Int) :
    dc a b c d + nyquist a b c d - 2*(a - c) = 4*c :=
  poly_eq_of_norm (values [a, b, c, d])
    (var 0 + var 1 + var 2 + var 3 + (var 0 - var 1 + var 2 - var 3) - 2*(var 0 - var 2))
    (4*var 2) rfl

theorem dft_recover_last (a b c d : Int) :
    dc a b c d - nyquist a b c d - 2*(b - d) = 4*d :=
  poly_eq_of_norm (values [a, b, c, d])
    (var 0 + var 1 + var 2 + var 3 - (var 0 - var 1 + var 2 - var 3) - 2*(var 1 - var 3))
    (4*var 3) rfl

theorem dft_parseval (a b c d : Int) :
    dc a b c d*dc a b c d + nyquist a b c d*nyquist a b c d + 2*normSq (a - c) (b - d) =
      4*quadratic a b c d :=
  poly_eq_of_norm (values [a, b, c, d])
    ((var 0 + var 1 + var 2 + var 3)*(var 0 + var 1 + var 2 + var 3) + (var 0 - var 1 + var 2 -
      var 3)*(var 0 - var 1 + var 2 - var 3) + 2*((var 0 - var 2)*(var 0 - var 2) + (var 1 -
      var 3)*(var 1 - var 3)))
    (4*(var 0*var 0 + var 1*var 1 + var 2*var 2 + var 3*var 3)) rfl

theorem dft_plancherel (a b c d e f g h : Int) :
    dc a b c d*dc e f g h + nyquist a b c d*nyquist e f g h + 2*((a - c)*(e - g) + (b - d)*(f -
      h)) = 4*inner4 a b c d e f g h :=
  poly_eq_of_norm (values [a, b, c, d, e, f, g, h])
    ((var 0 + var 1 + var 2 + var 3)*(var 4 + var 5 + var 6 + var 7) + (var 0 - var 1 + var 2 -
      var 3)*(var 4 - var 5 + var 6 - var 7) + 2*((var 0 - var 2)*(var 4 - var 6) + (var 1 -
      var 3)*(var 5 - var 7)))
    (4*(var 0*var 4 + var 1*var 5 + var 2*var 6 + var 3*var 7)) rfl

theorem dft_centered_energy (a b c d : Int) :
    4*quadratic a b c d - dc a b c d*dc a b c d = nyquist a b c d*nyquist a b c d + 2*normSq (a -
      c) (b - d) :=
  poly_eq_of_norm (values [a, b, c, d])
    (4*(var 0*var 0 + var 1*var 1 + var 2*var 2 + var 3*var 3) - (var 0 + var 1 + var 2 +
      var 3)*(var 0 + var 1 + var 2 + var 3))
    ((var 0 - var 1 + var 2 - var 3)*(var 0 - var 1 + var 2 - var 3) + 2*((var 0 - var 2)*(var 0 -
      var 2) + (var 1 - var 3)*(var 1 - var 3))) rfl

theorem dft_even_odd_energy (a b c d : Int) :
    dc a b c d*dc a b c d + nyquist a b c d*nyquist a b c d = 2*normSq (a + c) (b + d) :=
  poly_eq_of_norm (values [a, b, c, d])
    ((var 0 + var 1 + var 2 + var 3)*(var 0 + var 1 + var 2 + var 3) + (var 0 - var 1 + var 2 -
      var 3)*(var 0 - var 1 + var 2 - var 3))
    (2*((var 0 + var 2)*(var 0 + var 2) + (var 1 + var 3)*(var 1 + var 3))) rfl

theorem dft_cyclic_gradient (a b c d : Int) :
    quadratic (a - d) (b - a) (c - b) (d - c) = nyquist a b c d*nyquist a b c d + normSq (a - c)
      (b - d) :=
  poly_eq_of_norm (values [a, b, c, d])
    ((var 0 - var 3)*(var 0 - var 3) + (var 1 - var 0)*(var 1 - var 0) + (var 2 - var 1)*(var 2 -
      var 1) + (var 3 - var 2)*(var 3 - var 2))
    ((var 0 - var 1 + var 2 - var 3)*(var 0 - var 1 + var 2 - var 3) + ((var 0 - var 2)*(var 0 -
      var 2) + (var 1 - var 3)*(var 1 - var 3))) rfl

theorem dft_cyclic_laplacian (a b c d : Int) :
    quadratic (2*a - b - d) (2*b - c - a) (2*c - d - b) (2*d - a - c) = 4*nyquist a b c d*nyquist
      a b c d + 2*normSq (a - c) (b - d) :=
  poly_eq_of_norm (values [a, b, c, d])
    ((2*var 0 - var 1 - var 3)*(2*var 0 - var 1 - var 3) + (2*var 1 - var 2 - var 0)*(2*var 1 -
      var 2 - var 0) + (2*var 2 - var 3 - var 1)*(2*var 2 - var 3 - var 1) + (2*var 3 - var 0 -
      var 2)*(2*var 3 - var 0 - var 2))
    (4*(var 0 - var 1 + var 2 - var 3)*(var 0 - var 1 + var 2 - var 3) + 2*((var 0 - var 2)*(var 0
      - var 2) + (var 1 - var 3)*(var 1 - var 3))) rfl

theorem dft_smooth (a b c d : Int) :
    quadratic (a + d) (b + a) (c + b) (d + c) = dc a b c d*dc a b c d + normSq (a - c) (b - d) :=
  poly_eq_of_norm (values [a, b, c, d])
    ((var 0 + var 3)*(var 0 + var 3) + (var 1 + var 0)*(var 1 + var 0) + (var 2 + var 1)*(var 2 +
      var 1) + (var 3 + var 2)*(var 3 + var 2))
    ((var 0 + var 1 + var 2 + var 3)*(var 0 + var 1 + var 2 + var 3) + ((var 0 - var 2)*(var 0 -
      var 2) + (var 1 - var 3)*(var 1 - var 3))) rfl

theorem dft_phase_inner (a b c d e f g h : Int) :
    inner4 a b c d h e f g - inner4 a b c d f g h e = (b - d)*(e - g) - (a - c)*(f - h) :=
  poly_eq_of_norm (values [a, b, c, d, e, f, g, h])
    (var 0*var 7 + var 1*var 4 + var 2*var 5 + var 3*var 6 - (var 0*var 5 + var 1*var 6 +
      var 2*var 7 + var 3*var 4))
    ((var 1 - var 3)*(var 4 - var 6) - (var 0 - var 2)*(var 5 - var 7)) rfl

theorem dft_cycle_lag_one (a b c d : Int) :
    4*inner4 a b c d d a b c = dc a b c d*dc a b c d - nyquist a b c d*nyquist a b c d :=
  poly_eq_of_norm (values [a, b, c, d])
    (4*(var 0*var 3 + var 1*var 0 + var 2*var 1 + var 3*var 2))
    ((var 0 + var 1 + var 2 + var 3)*(var 0 + var 1 + var 2 + var 3) - (var 0 - var 1 + var 2 -
      var 3)*(var 0 - var 1 + var 2 - var 3)) rfl

theorem dft_cycle_lag_two (a b c d : Int) :
    4*inner4 a b c d c d a b = dc a b c d*dc a b c d + nyquist a b c d*nyquist a b c d - 2*normSq
      (a - c) (b - d) :=
  poly_eq_of_norm (values [a, b, c, d])
    (4*(var 0*var 2 + var 1*var 3 + var 2*var 0 + var 3*var 1))
    ((var 0 + var 1 + var 2 + var 3)*(var 0 + var 1 + var 2 + var 3) + (var 0 - var 1 + var 2 -
      var 3)*(var 0 - var 1 + var 2 - var 3) - 2*((var 0 - var 2)*(var 0 - var 2) + (var 1 -
      var 3)*(var 1 - var 3))) rfl

theorem dft_dc_bound (a b c d : Int) :
    dc a b c d * dc a b c d ≤ 4 * quadratic a b c d := by
  apply ile_of_sub_nonneg
  rw [dft_centered_energy]
  exact ile_add_nonneg (isq_nonneg_af _) (imul_nonneg_af (ile_nonneg_ofNat 2)
    (ile_add_nonneg (isq_nonneg_af _) (isq_nonneg_af _)))

theorem dft_alternating_bound (a b c d : Int) :
    nyquist a b c d * nyquist a b c d ≤ 4 * quadratic a b c d := by
  have h := dft_dc_bound a (-b) c (-d)
  rw [dft_modulate_dc] at h
  unfold quadratic at h
  rw [ineg_mul, imul_neg, ineg_neg, ineg_mul, imul_neg, ineg_neg] at h
  exact h

/-! Cyclic convolution at all four bins, followed by correlation
and two short filters. Each row rotates the second argument. -/

theorem cyclic_transpose (a b c d e f g h : Int) :
    cyclic a b c d e f g h = cyclic e f g h a b c d :=
  poly_eq_of_norm (values [a, b, c, d, e, f, g, h])
    (var 0*var 4 + var 1*var 7 + var 2*var 6 + var 3*var 5)
    (var 4*var 0 + var 5*var 3 + var 6*var 2 + var 7*var 1) rfl

theorem cyclic_shift (a b c d e f g h : Int) :
    cyclic d a b c e f g h = cyclic a b c d h e f g :=
  poly_eq_of_norm (values [a, b, c, d, e, f, g, h])
    (var 3*var 4 + var 0*var 7 + var 1*var 6 + var 2*var 5)
    (var 0*var 7 + var 1*var 6 + var 2*var 5 + var 3*var 4) rfl

theorem cyclic_correlation (a b c d e f g h : Int) :
    cyclic a b c d e h g f = inner4 a b c d e f g h :=
  poly_eq_of_norm (values [a, b, c, d, e, f, g, h])
    (var 0*var 4 + var 1*var 5 + var 2*var 6 + var 3*var 7)
    (var 0*var 4 + var 1*var 5 + var 2*var 6 + var 3*var 7) rfl

theorem cyclic_impulse (a b c d : Int) :
    cyclic a b c d 1 0 0 0 = a :=
  poly_eq_of_norm (values [a, b, c, d])
    (var 0*1 + var 1*0 + var 2*0 + var 3*0)
    (var 0) rfl

theorem cyclic_constant (a b c d k : Int) :
    cyclic a b c d k k k k = k*dc a b c d :=
  poly_eq_of_norm (values [a, b, c, d, k])
    (var 0*var 4 + var 1*var 4 + var 2*var 4 + var 3*var 4)
    (var 4*(var 0 + var 1 + var 2 + var 3)) rfl

theorem cyclic_halfband (a b c d k : Int) :
    cyclic a b c d k (-k) k (-k) = k*nyquist a b c d :=
  poly_eq_of_norm (values [a, b, c, d, k])
    (var 0*var 4 + var 1*-var 4 + var 2*var 4 + var 3*-var 4)
    (var 4*(var 0 - var 1 + var 2 - var 3)) rfl

theorem cyclic_gradient (a b c d : Int) :
    cyclic a b c d 1 (-1) 0 0 = a - d :=
  poly_eq_of_norm (values [a, b, c, d])
    (var 0*1 + var 1*0 + var 2*0 + var 3*-1)
    (var 0 - var 3) rfl

theorem cyclic_laplacian (a b c d : Int) :
    cyclic a b c d 2 (-1) 0 (-1) = 2*a - b - d :=
  poly_eq_of_norm (values [a, b, c, d])
    (var 0*2 + var 1*-1 + var 2*0 + var 3*-1)
    (2*var 0 - var 1 - var 3) rfl

theorem cyclic_dc_product (a b c d e f g h : Int) :
    dc (cyclic a b c d e f g h) (cyclic a b c d f g h e) (cyclic a b c d g h e f) (cyclic a b c d
      h e f g) = dc a b c d*dc e f g h :=
  poly_eq_of_norm (values [a, b, c, d, e, f, g, h])
    (var 0*var 4 + var 1*var 7 + var 2*var 6 + var 3*var 5 + (var 0*var 5 + var 1*var 4 +
      var 2*var 7 + var 3*var 6) + (var 0*var 6 + var 1*var 5 + var 2*var 4 + var 3*var 7) +
      (var 0*var 7 + var 1*var 6 + var 2*var 5 + var 3*var 4))
    ((var 0 + var 1 + var 2 + var 3)*(var 4 + var 5 + var 6 + var 7)) rfl

theorem cyclic_nyquist_product (a b c d e f g h : Int) :
    nyquist (cyclic a b c d e f g h) (cyclic a b c d f g h e) (cyclic a b c d g h e f) (cyclic a b
      c d h e f g) = nyquist a b c d*nyquist e f g h :=
  poly_eq_of_norm (values [a, b, c, d, e, f, g, h])
    (var 0*var 4 + var 1*var 7 + var 2*var 6 + var 3*var 5 - (var 0*var 5 + var 1*var 4 +
      var 2*var 7 + var 3*var 6) + (var 0*var 6 + var 1*var 5 + var 2*var 4 + var 3*var 7) -
      (var 0*var 7 + var 1*var 6 + var 2*var 5 + var 3*var 4))
    ((var 0 - var 1 + var 2 - var 3)*(var 4 - var 5 + var 6 - var 7)) rfl

theorem cyclic_real_product (a b c d e f g h : Int) :
    cyclic a b c d e f g h - cyclic a b c d g h e f = realMul (a - c) (b - d) (e - g) (f - h) :=
  poly_eq_of_norm (values [a, b, c, d, e, f, g, h])
    (var 0*var 4 + var 1*var 7 + var 2*var 6 + var 3*var 5 - (var 0*var 6 + var 1*var 5 +
      var 2*var 4 + var 3*var 7))
    ((var 0 - var 2)*(var 4 - var 6) - (var 1 - var 3)*(var 5 - var 7)) rfl

theorem cyclic_imag_product (a b c d e f g h : Int) :
    cyclic a b c d f g h e - cyclic a b c d h e f g = imagMul (a - c) (b - d) (e - g) (f - h) :=
  poly_eq_of_norm (values [a, b, c, d, e, f, g, h])
    (var 0*var 5 + var 1*var 4 + var 2*var 7 + var 3*var 6 - (var 0*var 7 + var 1*var 6 +
      var 2*var 5 + var 3*var 4))
    ((var 0 - var 2)*(var 5 - var 7) + (var 1 - var 3)*(var 4 - var 6)) rfl

theorem cyclic_power_spectrum (a b c d e f g h : Int) :
    normSq (cyclic a b c d e f g h - cyclic a b c d g h e f)
      (cyclic a b c d f g h e - cyclic a b c d h e f g) =
    normSq (a-c) (b-d) * normSq (e-g) (f-h) := by
  rw [cyclic_real_product, cyclic_imag_product, twiddle_norm]

theorem cyclic_parseval (a b c d e f g h : Int) :
    4 * quadratic (cyclic a b c d e f g h) (cyclic a b c d f g h e)
      (cyclic a b c d g h e f) (cyclic a b c d h e f g) =
    (dc a b c d * dc e f g h) * (dc a b c d * dc e f g h) +
    (nyquist a b c d * nyquist e f g h) * (nyquist a b c d * nyquist e f g h) +
    2 * (normSq (a-c) (b-d) * normSq (e-g) (f-h)) := by
  rw [← dft_parseval, cyclic_dc_product, cyclic_nyquist_product, cyclic_power_spectrum]

/-! ## Modular arithmetic and root orthogonality at arbitrary length

PrimeMod gives the zero product property of residues. Order specifies
the exact period of a primitive root, including all multiples. -/

def Cong (p x y : Int) := ∃ k : Int, x = y + p*k

def PrimeMod (p : Int) := ∀ x y : Int, Cong p (x*y) 0 → Cong p x 0 ∨ Cong p y 0

theorem congr_refl (p x : Int) : Cong p x x :=
  ⟨0, by rw [imul_zero, iadd_zero]⟩

theorem congr_symm {p x y : Int} (h : Cong p x y) : Cong p y x := by
  obtain ⟨k, e⟩ := h
  exact ⟨-k, by rw [e, imul_neg, iadd_assoc, iadd_neg_right, iadd_zero]⟩

theorem congr_trans {p x y z : Int} (h : Cong p x y) (g : Cong p y z) : Cong p x z := by
  obtain ⟨k, e⟩ := h
  obtain ⟨l, f⟩ := g
  exact ⟨l+k, by rw [e, f, imul_add, iadd_assoc]⟩

theorem congr_add {p x y a b : Int} (h : Cong p x y) (g : Cong p a b) :
    Cong p (x+a) (y+b) := by
  obtain ⟨k, e⟩ := h
  obtain ⟨l, f⟩ := g
  exact ⟨k+l, by rw [e, f, imul_add, iadd_four_swap]⟩

theorem congr_sub {p x y a b : Int} (h : Cong p x y) (g : Cong p a b) :
    Cong p (x-a) (y-b) := by
  obtain ⟨k, e⟩ := h
  obtain ⟨l, f⟩ := g
  exact ⟨k-l, by rw [e, f, imul_sub, ← sum_of_differences]⟩

theorem congr_scale {p x y : Int} (a : Int) (h : Cong p x y) :
    Cong p (a*x) (a*y) := by
  obtain ⟨k, e⟩ := h
  exact ⟨a*k, by rw [e, imul_add, ← imul_assoc, imul_comm a p, imul_assoc]⟩

theorem congr_mul {p x y a b : Int} (h : Cong p x y) (g : Cong p a b) :
    Cong p (x*a) (y*b) := by
  apply congr_trans (congr_scale x g)
  rw [imul_comm x, imul_comm y]
  exact congr_scale b h

theorem congr_diff_zero {p x y : Int} : Cong p (x-y) 0 ↔ Cong p x y := by
  constructor
  · rintro ⟨k, h⟩
    rw [izero_add] at h
    refine ⟨k, ?_⟩
    rw [← h, Int.sub_eq_add_neg, iadd_comm x, ← iadd_assoc, iadd_neg_right, izero_add]
  · intro h
    have g := congr_sub h (congr_refl p y)
    rw [isub_self] at g
    exact g

theorem prime_cancel {p u x y : Int} (hp : PrimeMod p) (hu : ¬ Cong p u 0)
    (h : Cong p (u*x) (u*y)) : Cong p x y := by
  have g := congr_diff_zero.mpr h
  rw [← imul_sub] at g
  exact congr_diff_zero.mp ((hp _ _ g).resolve_left hu)

theorem bezout_cancel {p u v x y : Int} (hv : Cong p (v*u) 1)
    (h : Cong p (u*x) (u*y)) : Cong p x y := by
  have a := congr_mul hv (congr_refl p x)
  have b := congr_mul hv (congr_refl p y)
  rw [imul_assoc, ione_mul] at a b
  exact congr_trans (congr_symm a) (congr_trans (congr_scale v h) b)

def power (w : Int) : Nat → Int
  | 0 => 1
  | k+1 => power w k * w

def geom (w : Int) : Nat → Int
  | 0 => 0
  | k+1 => geom w k + power w k

def Order (p w : Int) (n : Nat) := ∀ j : Nat, Cong p (power w j) 1 ↔ n ∣ j

theorem power_add (w : Int) (n k : Nat) :
    power w (n+k) = power w n * power w k := by
  induction k with
  | zero => exact (imul_one _).symm
  | succ k ih =>
    change power w (n+k) * w = power w n * (power w k * w)
    rw [ih, imul_assoc]

theorem power_mul (w : Int) (n k : Nat) :
    power w (n*k) = power (power w n) k := by
  induction k with
  | zero => rw [Nat.mul_zero]; rfl
  | succ k ih => rw [Nat.mul_succ, power_add, ih]; rfl

theorem power_unit (n : Nat) : power 1 n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (imul_one _).trans ih

theorem congr_power {p x y : Int} (h : Cong p x y) (n : Nat) :
    Cong p (power x n) (power y n) := by
  induction n with
  | zero => exact congr_refl p 1
  | succ n ih => exact congr_mul ih h

theorem congr_geom {p x y : Int} (h : Cong p x y) (n : Nat) :
    Cong p (geom x n) (geom y n) := by
  induction n with
  | zero => exact congr_refl p 0
  | succ n ih => exact congr_add ih (congr_power h n)

theorem geom_unit (n : Nat) : geom 1 n = Int.ofNat n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [geom, ih, power_unit]; rfl

theorem geom_append (w : Int) (n k : Nat) :
    geom w (n+k) = geom w n + power w n * geom w k := by
  induction k with
  | zero => rw [Nat.add_zero, geom, imul_zero, iadd_zero]
  | succ k ih =>
    change geom w (n+k) + power w (n+k) = geom w n + power w n * (geom w k + power w k)
    rw [ih, power_add, imul_add, iadd_assoc]

theorem geom_radix (w : Int) (n k : Nat) :
    geom w (n*k) = geom w n * geom (power w n) k := by
  induction k with
  | zero => rw [Nat.mul_zero, geom, geom, imul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, geom_append, ih, power_mul, geom,
        imul_add, imul_comm (power (power w n) k)]

theorem geom_telescope (w : Int) (n : Nat) :
    (w-1)*geom w n = power w n - 1 := by
  induction n with
  | zero => rw [geom, imul_zero, power, isub_self]
  | succ n ih =>
    rw [geom, imul_add, ih, isub_mul, ione_mul, imul_comm w, power]
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, iadd_four_swap,
        iadd_comm (power w n), iadd_assoc, iadd_comm (-1), ← iadd_assoc (power w n),
        iadd_neg_right, izero_add]

theorem root_periodic {p w : Int} {n : Nat} (h : Cong p (power w n) 1) (k : Nat) :
    Cong p (power w (n+k)) (power w k) := by
  rw [power_add]
  have g := congr_mul h (congr_refl p (power w k))
  rw [ione_mul] at g
  exact g

theorem harmonic_cycle {p w : Int} {n : Nat} (h : Cong p (power w n) 1) (j : Nat) :
    Cong p (power (power w j) n) 1 := by
  rw [← power_mul, Nat.mul_comm, power_mul]
  have g := congr_power h j
  rw [power_unit] at g
  exact g

theorem geometric_orthogonality {p w : Int} {n : Nat} (hp : PrimeMod p)
    (h : Cong p (power w n) 1) (hw : ¬ Cong p w 1) : Cong p (geom w n) 0 := by
  have g := congr_diff_zero.mpr h
  rw [← geom_telescope] at g
  exact (hp _ _ g).resolve_left (fun e => hw (congr_diff_zero.mp e))

theorem orthogonality_with_inverse {p w v : Int} {n : Nat}
    (h : Cong p (power w n) 1) (hv : Cong p (v*(w-1)) 1) :
    Cong p (geom w n) 0 := by
  apply bezout_cancel hv
  rw [geom_telescope, imul_zero]
  exact congr_diff_zero.mpr h

theorem primitive_cycle {p w : Int} {n : Nat} (h : Order p w n) :
    Cong p (power w n) 1 :=
  (h n).mpr ⟨1, (Nat.mul_one n).symm⟩

theorem ntt_root_orthogonality {p w : Int} {n j : Nat} (hp : PrimeMod p)
    (h : Order p w n) (hj : ¬ n ∣ j) : Cong p (geom (power w j) n) 0 :=
  geometric_orthogonality hp (harmonic_cycle (primitive_cycle h) j)
    (fun e => hj ((h j).mp e))

theorem ntt_diagonal {p w : Int} {n j : Nat} (h : Order p w n) (hj : n ∣ j) :
    Cong p (geom (power w j) n) (Int.ofNat n) := by
  have g := congr_geom ((h j).mpr hj) n
  rw [geom_unit] at g
  exact g

theorem ntt_detect_period {p w : Int} {n j : Nat} (hp : PrimeMod p)
    (h : Order p w n) (hn : ¬ Cong p (Int.ofNat n) 0) :
    Cong p (geom (power w j) n) 0 ↔ ¬ n ∣ j := by
  constructor
  · intro g hj
    exact hn (congr_trans (congr_symm (ntt_diagonal h hj)) g)
  · exact ntt_root_orthogonality hp h

/-! ## Polynomial evaluation and the convolution theorem

The geometric sum at w^j has terms w^(jk) by power_mul.
Coefficient vectors start at degree zero. A product split after n
coefficients folds by adding its two halves. An exact split witness is
enough, so representations can include trailing zeros. -/

def sample (t : Int) : List Int → Int
  | [] => 0
  | a :: xs => a + t * sample t xs

def mix : List Int → List Int → List Int
  | [], ys => ys
  | a :: xs, [] => a :: xs
  | a :: xs, b :: ys => (a+b) :: mix xs ys

def conv (ys : List Int) : List Int → List Int
  | [] => []
  | a :: xs => mix (ys.map (a * ·)) (0 :: conv ys xs)

theorem sample_scale (t a : Int) (xs : List Int) :
    sample t (xs.map (a * ·)) = a * sample t xs := by
  induction xs with
  | nil => exact (imul_zero a).symm
  | cons x xs ih =>
    change a*x + t * sample t (xs.map (a * ·)) = a * (x + t * sample t xs)
    rw [ih, imul_add, ← imul_assoc, imul_comm t a, imul_assoc]

theorem sample_mix (t : Int) (xs ys : List Int) :
    sample t (mix xs ys) = sample t xs + sample t ys := by
  induction xs generalizing ys with
  | nil => exact (izero_add _).symm
  | cons x xs ih =>
    cases ys with
    | nil => exact (iadd_zero _).symm
    | cons y ys =>
      change x+y + t*sample t (mix xs ys) =
        (x + t*sample t xs) + (y + t*sample t ys)
      rw [ih, imul_add, iadd_four_swap]

theorem sample_delay (t : Int) (xs : List Int) :
    sample t (0 :: xs) = t * sample t xs := izero_add _

theorem sample_append (t : Int) (xs ys : List Int) :
    sample t (xs ++ ys) = sample t xs + power t xs.length * sample t ys := by
  induction xs with
  | nil =>
    change sample t ys = 0 + 1 * sample t ys
    rw [izero_add, ione_mul]
  | cons x xs ih =>
    change x + t*sample t (xs ++ ys) =
      x + t*sample t xs + power t xs.length * t * sample t ys
    rw [ih, imul_add, ← imul_assoc t (power t xs.length), imul_comm t (power t xs.length),
        iadd_assoc]

theorem sample_convolution (t : Int) (xs ys : List Int) :
    sample t (conv ys xs) = sample t xs * sample t ys := by
  induction xs with
  | nil => exact (izero_mul _).symm
  | cons x xs ih =>
    rw [conv, sample_mix, sample_scale, sample_delay, ih, sample, iadd_mul, imul_assoc]

theorem sample_congr {p s t : Int} (h : Cong p s t) (xs : List Int) :
    Cong p (sample s xs) (sample t xs) := by
  induction xs with
  | nil => exact congr_refl p 0
  | cons x xs ih => exact congr_add (congr_refl p x) (congr_mul h ih)

theorem sample_wrap {p t : Int} {lo : List Int} (hi : List Int)
    (cycle : Cong p (power t lo.length) 1) :
    Cong p (sample t (lo ++ hi)) (sample t (mix lo hi)) := by
  rw [sample_append, sample_mix]
  have g := congr_mul cycle (congr_refl p (sample t hi))
  rw [ione_mul] at g
  exact congr_add (congr_refl p _) g

def ntt (w : Int) (j : Nat) := sample (power w j)

theorem ntt_periodic {p w : Int} {n : Nat} (h : Cong p (power w n) 1)
    (xs : List Int) (j : Nat) : Cong p (ntt w (n+j) xs) (ntt w j xs) :=
  sample_congr (root_periodic h j) xs

theorem ntt_cyclic_convolution {p w : Int} {xs ys lo hi : List Int}
    (cycle : Cong p (power w lo.length) 1) (split : conv ys xs = lo ++ hi) (j : Nat) :
    Cong p (ntt w j (mix lo hi)) (ntt w j xs * ntt w j ys) := by
  unfold ntt
  rw [← sample_convolution, split]
  exact congr_symm (sample_wrap hi (harmonic_cycle cycle j))

theorem ntt_cyclic_shift {p w : Int} {xs lo hi : List Int}
    (cycle : Cong p (power w lo.length) 1) (split : 0 :: xs = lo ++ hi) (j : Nat) :
    Cong p (ntt w j (mix lo hi)) (power w j * ntt w j xs) := by
  unfold ntt
  rw [← sample_delay, split]
  exact congr_symm (sample_wrap hi (harmonic_cycle cycle j))

theorem ntt_shift_invariant_power {p w : Int} {xs lo hi : List Int}
    (cycle : Cong p (power w lo.length) 1) (split : 0 :: xs = lo ++ hi)
    (j k : Nat) (complement : j+k = lo.length) :
    Cong p (ntt w j (mix lo hi) * ntt w k (mix lo hi)) (ntt w j xs * ntt w k xs) := by
  have h := congr_mul (ntt_cyclic_shift cycle split j) (ntt_cyclic_shift cycle split k)
  rw [imul_four_swap, ← power_add, complement] at h
  have g := congr_mul cycle (congr_refl p (ntt w j xs * ntt w k xs))
  rw [ione_mul] at g
  exact congr_trans h g

theorem repeated_character {w : Int} (n : Nat) :
    sample w (List.replicate n 1) = geom w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, sample, ih]
    have g := geom_append w 1 n
    rw [Nat.add_comm 1, power, power, ione_mul, geom, geom, geom, power, izero_add] at g
    exact g.symm

theorem ntt_constant_off_dc {p w a : Int} {n j : Nat} (hp : PrimeMod p)
    (h : Order p w n) (hj : ¬ n ∣ j) :
    Cong p (ntt w j ((List.replicate n 1).map (a * ·))) 0 := by
  unfold ntt
  rw [sample_scale, repeated_character]
  have g := congr_scale a (ntt_root_orthogonality hp h hj)
  rw [imul_zero] at g
  exact g

/-! ## Four-point NTT with root 4 modulo 17

Representative frequencies are 1, 4, -1 and -4. Each residual below
is given as a multiple of 17, including both nonreal frequencies. -/

theorem order_four_root : Cong 17 (power 4 4) 1 := ⟨15, rfl⟩

theorem square_root_negative : Cong 17 (power 4 2) (-1) := ⟨1, rfl⟩

theorem inverse_root : Cong 17 (power 4 3) (-4) := ⟨4, rfl⟩

theorem fourth_character_sum :
    Cong 17 (geom 4 4) 0 ∧ Cong 17 (geom (-1) 4) 0 ∧ Cong 17 (geom (-4) 4) 0 :=
  ⟨⟨5, rfl⟩, ⟨0, rfl⟩, ⟨-3, rfl⟩⟩

def binOne (a b c d : Int) := a - c + 4*(b - d)

def binThree (a b c d : Int) := a - c - 4*(b - d)

theorem ntt_first_shift (a b c d : Int) :
    Cong 17 (binOne d a b c) (4*binOne a b c d) := by
  refine ⟨d - b, ?_⟩
  exact poly_eq_of_norm (values [a, b, c, d])
    (var 3 - var 1 + 4*(var 0 - var 2))
    (4*(var 0 - var 2 + 4*(var 1 - var 3)) + 17*(var 3 - var 1)) rfl

theorem ntt_last_shift (a b c d : Int) :
    Cong 17 (binThree d a b c) (-4*binThree a b c d) := by
  refine ⟨d - b, ?_⟩
  exact poly_eq_of_norm (values [a, b, c, d])
    (var 3 - var 1 - 4*(var 0 - var 2))
    (-4*(var 0 - var 2 - 4*(var 1 - var 3)) + 17*(var 3 - var 1)) rfl

theorem ntt_recover_quarter (a b c d : Int) :
    Cong 17 (dc a b c d - nyquist a b c d - 4*(binOne a b c d - binThree a b c d)) (4*b) := by
  refine ⟨-2*(b - d), ?_⟩
  exact poly_eq_of_norm (values [a, b, c, d])
    (var 0 + var 1 + var 2 + var 3 - (var 0 - var 1 + var 2 - var 3) - 4*(var 0 - var 2 + 4*(var 1
      - var 3) - (var 0 - var 2 - 4*(var 1 - var 3))))
    (4*var 1 + 17*(-2*(var 1 - var 3))) rfl

theorem ntt_recover_last (a b c d : Int) :
    Cong 17 (dc a b c d - nyquist a b c d + 4*(binOne a b c d - binThree a b c d)) (4*d) := by
  refine ⟨2*(b - d), ?_⟩
  exact poly_eq_of_norm (values [a, b, c, d])
    (var 0 + var 1 + var 2 + var 3 - (var 0 - var 1 + var 2 - var 3) + 4*(var 0 - var 2 + 4*(var 1
      - var 3) - (var 0 - var 2 - 4*(var 1 - var 3))))
    (4*var 3 + 17*(2*(var 1 - var 3))) rfl

theorem ntt_recover_origin (a b c d : Int) :
    dc a b c d + nyquist a b c d + binOne a b c d + binThree a b c d = 4*a :=
  poly_eq_of_norm (values [a, b, c, d])
    (var 0 + var 1 + var 2 + var 3 + (var 0 - var 1 + var 2 - var 3) + (var 0 - var 2 + 4*(var 1 -
      var 3)) + (var 0 - var 2 - 4*(var 1 - var 3)))
    (4*var 0) rfl

theorem ntt_recover_half (a b c d : Int) :
    dc a b c d + nyquist a b c d - binOne a b c d - binThree a b c d = 4*c :=
  poly_eq_of_norm (values [a, b, c, d])
    (var 0 + var 1 + var 2 + var 3 + (var 0 - var 1 + var 2 - var 3) - (var 0 - var 2 + 4*(var 1 -
      var 3)) - (var 0 - var 2 - 4*(var 1 - var 3)))
    (4*var 2) rfl

theorem ntt_norm_pair (a b c d : Int) :
    Cong 17 (binOne a b c d*binThree a b c d) (normSq (a - c) (b - d)) := by
  refine ⟨-(b - d)*(b - d), ?_⟩
  exact poly_eq_of_norm (values [a, b, c, d])
    ((var 0 - var 2 + 4*(var 1 - var 3))*(var 0 - var 2 - 4*(var 1 - var 3)))
    ((var 0 - var 2)*(var 0 - var 2) + (var 1 - var 3)*(var 1 - var 3) + 17*(-(var 1 -
      var 3)*(var 1 - var 3))) rfl

theorem ntt_parseval (a b c d : Int) :
    Cong 17 (dc a b c d*dc a b c d + nyquist a b c d*nyquist a b c d + 2*binOne a b c d*binThree a
      b c d) (4*quadratic a b c d) := by
  refine ⟨-2*(b - d)*(b - d), ?_⟩
  exact poly_eq_of_norm (values [a, b, c, d])
    ((var 0 + var 1 + var 2 + var 3)*(var 0 + var 1 + var 2 + var 3) + (var 0 - var 1 + var 2 -
      var 3)*(var 0 - var 1 + var 2 - var 3) + 2*(var 0 - var 2 + 4*(var 1 - var 3))*(var 0 -
      var 2 - 4*(var 1 - var 3)))
    (4*(var 0*var 0 + var 1*var 1 + var 2*var 2 + var 3*var 3) + 17*(-2*(var 1 - var 3)*(var 1 -
      var 3))) rfl

theorem ntt_plancherel (a b c d e f g h : Int) :
    Cong 17 (dc a b c d*dc e f g h + nyquist a b c d*nyquist e f g h + binOne a b c d*binThree e f
      g h + binThree a b c d*binOne e f g h) (4*inner4 a b c d e f g h) := by
  refine ⟨-2*(b - d)*(f - h), ?_⟩
  exact poly_eq_of_norm (values [a, b, c, d, e, f, g, h])
    ((var 0 + var 1 + var 2 + var 3)*(var 4 + var 5 + var 6 + var 7) + (var 0 - var 1 + var 2 -
      var 3)*(var 4 - var 5 + var 6 - var 7) + (var 0 - var 2 + 4*(var 1 - var 3))*(var 4 - var 6
      - 4*(var 5 - var 7)) + (var 0 - var 2 - 4*(var 1 - var 3))*(var 4 - var 6 + 4*(var 5 -
      var 7)))
    (4*(var 0*var 4 + var 1*var 5 + var 2*var 6 + var 3*var 7) + 17*(-2*(var 1 - var 3)*(var 5 -
      var 7))) rfl

theorem ntt_cyclic_first (a b c d e f g h : Int) :
    Cong 17 (binOne (cyclic a b c d e f g h) (cyclic a b c d f g h e) (cyclic a b c d g h e f)
      (cyclic a b c d h e f g)) (binOne a b c d*binOne e f g h) := by
  refine ⟨-(b - d)*(f - h), ?_⟩
  exact poly_eq_of_norm (values [a, b, c, d, e, f, g, h])
    (var 0*var 4 + var 1*var 7 + var 2*var 6 + var 3*var 5 - (var 0*var 6 + var 1*var 5 +
      var 2*var 4 + var 3*var 7) + 4*(var 0*var 5 + var 1*var 4 + var 2*var 7 + var 3*var 6 -
      (var 0*var 7 + var 1*var 6 + var 2*var 5 + var 3*var 4)))
    ((var 0 - var 2 + 4*(var 1 - var 3))*(var 4 - var 6 + 4*(var 5 - var 7)) + 17*(-(var 1 -
      var 3)*(var 5 - var 7))) rfl

theorem ntt_cyclic_last (a b c d e f g h : Int) :
    Cong 17 (binThree (cyclic a b c d e f g h) (cyclic a b c d f g h e) (cyclic a b c d g h e f)
      (cyclic a b c d h e f g)) (binThree a b c d*binThree e f g h) := by
  refine ⟨-(b - d)*(f - h), ?_⟩
  exact poly_eq_of_norm (values [a, b, c, d, e, f, g, h])
    (var 0*var 4 + var 1*var 7 + var 2*var 6 + var 3*var 5 - (var 0*var 6 + var 1*var 5 +
      var 2*var 4 + var 3*var 7) - 4*(var 0*var 5 + var 1*var 4 + var 2*var 7 + var 3*var 6 -
      (var 0*var 7 + var 1*var 6 + var 2*var 5 + var 3*var 4)))
    ((var 0 - var 2 - 4*(var 1 - var 3))*(var 4 - var 6 - 4*(var 5 - var 7)) + 17*(-(var 1 -
      var 3)*(var 5 - var 7))) rfl

theorem ntt_scale_inverse (x : Int) : Cong 17 (13*(4*x)) x := by
  refine ⟨3*x, ?_⟩
  exact poly_eq_of_norm (values [x]) (13*(4*var 0)) (var 0 + 17*(3*var 0)) rfl

theorem ntt_unscale {x y : Int} (h : Cong 17 (4*x) (4*y)) : Cong 17 x y :=
  bezout_cancel (v := 13) ⟨3, rfl⟩ h

theorem ntt_quarter_inverse (a b c d : Int) :
    Cong 17 (13*(dc a b c d - nyquist a b c d - 4*(binOne a b c d - binThree a b c d))) b :=
  congr_trans (congr_scale 13 (ntt_recover_quarter a b c d)) (ntt_scale_inverse b)

/-! ## Fourier minor certificates

Expand a determinant along its first row with alternating signs.
The generators enumerate increasing sublists of a given length. Thus
a successful check of order k covers every k by k minor, exactly once.
We evaluate the integer lift first and take the residue at the end. -/

def alternating : List Int → Int
  | [] => 0
  | a :: xs => a - alternating xs

def fourierDet (w : Int) : List Nat → List Nat → Int
  | [], _ => 1
  | i :: rows, cols =>
    alternating (cols.map fun j => power w (i*j) * fourierDet w rows (cols.erase j))

def selections : List Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | [], _+1 => []
  | i :: is, k+1 => (selections is k).map (i :: ·) ++ selections is (k+1)
termination_by structural rows => rows

def minorsPass (p w : Int) (n k : Nat) :=
  let subsets := selections (List.range n) k
  subsets.all fun rows => subsets.all fun cols => !(intIsZero (fourierDet w rows cols % p))

def allMinorsPass (p w : Int) (n : Nat) :=
  (List.range n).all fun k => minorsPass p w n (k+1)

theorem chebotarev_two : allMinorsPass 3 (-1) 2 = true := by rfl

theorem chebotarev_three : allMinorsPass 7 2 3 = true := by rfl

theorem chebotarev_five : allMinorsPass 11 3 5 = true := by rfl

theorem third_root_powers :
    power 2 1 % 7 = 2 ∧ power 2 2 % 7 = 4 ∧ power 2 3 % 7 = 1 :=
  ⟨rfl, rfl, rfl⟩

theorem fifth_root_powers :
    power 3 1 % 11 = 3 ∧ power 3 2 % 11 = 9 ∧ power 3 3 % 11 = 5 ∧
    power 3 4 % 11 = 4 ∧ power 3 5 % 11 = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem fourth_order_minor_obstruction :
    Cong 17 (fourierDet 4 [0,2] [0,2]) 0 := ⟨15, rfl⟩

theorem fourth_order_failure : minorsPass 17 4 4 2 = false := by rfl

theorem fourth_order_invertible : minorsPass 17 4 4 4 = true := by rfl

def minor (a b c d : Int) := a*d - b*c

theorem minor_vandermonde (x y : Int) :
    minor 1 1 x y = y - x :=
  poly_eq_of_norm (values [x, y])
    (1*var 1 - 1*var 0)
    (var 1 - var 0) rfl

theorem minor_shift_scale (a b c d u v : Int) :
    minor (a*u) (b*v) (c*u) (d*v) = u*v*minor a b c d :=
  poly_eq_of_norm (values [a, b, c, d, u, v])
    (var 0*var 4*(var 3*var 5) - var 1*var 5*(var 2*var 4))
    (var 4*var 5*(var 0*var 3 - var 1*var 2)) rfl

theorem minor_product (a b c d e f g h : Int) :
    minor (a*e + b*g) (a*f + b*h) (c*e + d*g) (c*f + d*h) = minor a b c d*minor e f g h :=
  poly_eq_of_norm (values [a, b, c, d, e, f, g, h])
    ((var 0*var 4 + var 1*var 6)*(var 2*var 5 + var 3*var 7) - (var 0*var 5 +
      var 1*var 7)*(var 2*var 4 + var 3*var 6))
    ((var 0*var 3 - var 1*var 2)*(var 4*var 7 - var 5*var 6)) rfl

theorem minor_null_first (a b c d x y : Int) :
    d*(a*x + b*y) - b*(c*x + d*y) = minor a b c d*x :=
  poly_eq_of_norm (values [a, b, c, d, x, y])
    (var 3*(var 0*var 4 + var 1*var 5) - var 1*(var 2*var 4 + var 3*var 5))
    ((var 0*var 3 - var 1*var 2)*var 4) rfl

theorem minor_null_second (a b c d x y : Int) :
    a*(c*x + d*y) - c*(a*x + b*y) = minor a b c d*y :=
  poly_eq_of_norm (values [a, b, c, d, x, y])
    (var 0*(var 2*var 4 + var 3*var 5) - var 2*(var 0*var 4 + var 1*var 5))
    ((var 0*var 3 - var 1*var 2)*var 5) rfl

theorem two_column_uniqueness {a b c d x y : Int}
    (det : minor a b c d ≠ 0) (h : a*x + b*y = 0) (g : c*x + d*y = 0) :
    x = 0 ∧ y = 0 := by
  constructor
  · apply imul_cancel_ne_zero_af det
    rw [← minor_null_first, h, g, imul_zero, imul_zero, isub_self, imul_zero]
  · apply imul_cancel_ne_zero_af det
    rw [← minor_null_second, h, g, imul_zero, imul_zero, isub_self, imul_zero]

theorem composite_row_collision {p w : Int} {a b : Nat}
    (cycle : Cong p (power w (a*b)) 1) :
    Cong p (minor 1 1 1 (power w (a*b))) 0 := by
  rw [minor_vandermonde]
  exact congr_diff_zero.mpr cycle

theorem half_period_alias (x : Int) :
    dc x 0 (-x) 0 = 0 ∧ nyquist x 0 (-x) 0 = 0 := by
  unfold dc nyquist
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  have z : -(0:Int) = 0 := rfl
  rw [z, iadd_zero, iadd_zero, iadd_neg_right]
  exact ⟨rfl, rfl⟩

end ExactCert8.Rotor
