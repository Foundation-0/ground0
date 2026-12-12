-- SPDX-License-Identifier: Apache-2.0
import LorentzSchwarzschildRelativityCore

/-!
# Screening, superconductivity, plasma waves and coupled spin
-/

namespace ExactCert6.Plasma
open PExpr

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

/-! ## Debye–Hückel and London screening on a uniform chain

The mesh factor is absorbed into a. The two rational scales p/q and u/v
encode the mode ratio and the screening coefficient respectively. -/

def stencil (a x y z : Int) := -(z - 2*y + x) + a*y

def screen (u v x y z : Int) := v*(2*y - x - z) + u*y

def mode (u v p q : Int) := (2*v + u)*p*q - v*(sq p + sq q)

theorem laplace_flux (a x y z : Int) :
    stencil a x y z = y - x - (z - y) + a*y :=
  poly_eq_of_norm (values [a, x, y, z])
    (-(var 3 - 2*var 2 + var 1) + var 0*var 2)
    (var 2 - var 1 - (var 3 - var 2) + var 0*var 2) rfl

theorem constant_mode (a x : Int) :
    stencil a x x x = a*x :=
  poly_eq_of_norm (values [a, x])
    (-(var 1 - 2*var 1 + var 1) + var 0*var 1)
    (var 0*var 1) rfl

theorem affine_mode (a x h : Int) :
    stencil a (x - h) x (x + h) = a*x :=
  poly_eq_of_norm (values [a, x, h])
    (-((var 1 + var 2) - 2*var 1 + (var 1 - var 2)) + var 0*var 1)
    (var 0*var 1) rfl

theorem nyquist_mode (a x : Int) :
    stencil a (-x) x (-x) = (a + 4)*x :=
  poly_eq_of_norm (values [a, x])
    (-(-var 1 - 2*var 1 + -var 1) + var 0*var 1)
    ((var 0 + 4)*var 1) rfl

theorem mesh_quadratic (a x h : Int) :
    stencil a (sq (x - h)) (sq x) (sq (x + h)) = a*sq x - 2*sq h :=
  poly_eq_of_norm (values [a, x, h])
    (-(((var 1 + var 2)*(var 1 + var 2)) - 2*(var 1*var 1) + ((var 1 - var 2)*(var 1 - var 2))) + var
      0*(var 1*var 1))
    (var 0*(var 1*var 1) - 2*(var 2*var 2)) rfl

theorem stencil_add (a x u y v z w : Int) :
    stencil a (x + u) (y + v) (z + w) = stencil a x y z + stencil a u v w :=
  poly_eq_of_norm (values [a, x, u, y, v, z, w])
    (-((var 5 + var 6) - 2*(var 3 + var 4) + (var 1 + var 2)) + var 0*(var 3 + var 4))
    (-(var 5 - 2*var 3 + var 1) + var 0*var 3 + (-(var 6 - 2*var 4 + var 2) + var 0*var 4)) rfl

theorem stencil_gauge (a x c y z : Int) :
    stencil a (x + c) (y + c) (z + c) = stencil a x y z + a*c :=
  poly_eq_of_norm (values [a, x, c, y, z])
    (-((var 4 + var 2) - 2*(var 3 + var 2) + (var 1 + var 2)) + var 0*(var 3 + var 2))
    (-(var 4 - 2*var 3 + var 1) + var 0*var 3 + var 0*var 2) rfl

theorem screen_scale (k u v x y z : Int) :
    screen (k*u) (k*v) x y z = k*screen u v x y z :=
  poly_eq_of_norm (values [k, u, v, x, y, z])
    ((var 0*var 2)*(2*var 4 - var 3 - var 5) + (var 0*var 1)*var 4)
    (var 0*(var 2*(2*var 4 - var 3 - var 5) + var 1*var 4)) rfl

theorem screen_integer (a x y z : Int) :
    screen a 1 x y z = stencil a x y z :=
  poly_eq_of_norm (values [a, x, y, z])
    (1*(2*var 2 - var 1 - var 3) + var 0*var 2)
    (-(var 3 - 2*var 2 + var 1) + var 0*var 2) rfl

theorem geometric_stencil (u v q b p : Int) :
    screen u v (sq q*b) (p*q*b) (sq p*b) = mode u v p q*b :=
  poly_eq_of_norm (values [u, v, q, b, p])
    (var 1*(2*(var 4*var 2*var 3) - (var 2*var 2*var 3) - (var 4*var 4*var 3)) + var 0*(var 4*var 2*var
      3))
    (((2*var 1 + var 0)*var 4*var 2 - var 1*(var 4*var 4 + var 2*var 2))*var 3) rfl

theorem screen_characteristic (u v p q : Int) :
    mode u v p q = u*p*q - v*sq (p - q) :=
  poly_eq_of_norm (values [u, v, p, q])
    ((2*var 1 + var 0)*var 2*var 3 - var 1*(var 2*var 2 + var 3*var 3))
    (var 0*var 2*var 3 - var 1*((var 2 - var 3)*(var 2 - var 3))) rfl

theorem reciprocal_characteristic (u v q p : Int) :
    mode u v q p = mode u v p q :=
  poly_eq_of_norm (values [u, v, q, p])
    ((2*var 1 + var 0)*var 2*var 3 - var 1*(var 2*var 2 + var 3*var 3))
    ((2*var 1 + var 0)*var 3*var 2 - var 1*(var 3*var 3 + var 2*var 2)) rfl

theorem ratio_rescale (u v k p q : Int) :
    mode u v (k*p) (k*q) = sq k*mode u v p q :=
  poly_eq_of_norm (values [u, v, k, p, q])
    ((2*var 1 + var 0)*(var 2*var 3)*(var 2*var 4) - var 1*((var 2*var 3)*(var 2*var 3) + (var 2*var
      4)*(var 2*var 4)))
    (var 2*var 2*((2*var 1 + var 0)*var 3*var 4 - var 1*(var 3*var 3 + var 4*var 4))) rfl

theorem mode_discriminant (v u : Int) :
    sq (2*v + u) - 4*sq v = u*(u + 4*v) :=
  poly_eq_of_norm (values [v, u])
    ((2*var 0 + var 1)*(2*var 0 + var 1) - 4*(var 0*var 0))
    (var 1*(var 1 + 4*var 0)) rfl

theorem mode_root_gap (v u q p : Int) :
    sq ((2*v + u)*q - 2*v*p) + 4*v*mode u v p q = u*(u + 4*v)*sq q :=
  poly_eq_of_norm (values [v, u, q, p])
    (((2*var 0 + var 1)*var 2 - 2*var 0*var 3)*((2*var 0 + var 1)*var 2 - 2*var 0*var 3) + 4*var
      0*((2*var 0 + var 1)*var 3*var 2 - var 0*(var 3*var 3 + var 2*var 2)))
    (var 1*(var 1 + 4*var 0)*(var 2*var 2)) rfl

theorem image_source (u v p q : Int) :
    screen u v p q p*p - mode u v p q = v*(sq q - sq p) :=
  poly_eq_of_norm (values [u, v, p, q])
    ((var 1*(2*var 3 - var 2 - var 2) + var 0*var 3)*var 2 - ((2*var 1 + var 0)*var 2*var 3 - var
      1*(var 2*var 2 + var 3*var 3)))
    (var 1*(var 3*var 3 - var 2*var 2)) rfl

theorem transfer_casoratian (v y w z t x s u : Int) :
    v*(y*w - z*t) - v*(x*t - y*s) = t*screen u v x y z - y*screen u v s t w :=
  poly_eq_of_norm (values [v, y, w, z, t, x, s, u])
    (var 0*(var 1*var 2 - var 3*var 4) - var 0*(var 5*var 4 - var 1*var 6))
    (var 4*(var 0*(2*var 1 - var 5 - var 3) + var 7*var 1) - var 1*(var 0*(2*var 4 - var 6 - var 2) +
      var 7*var 4)) rfl

theorem lattice_energy (z a y x : Int) :
    sq z - (2 + a)*y*z + sq y - (sq y - (2 + a)*x*y + sq x) = (x - z)*stencil a x y z :=
  poly_eq_of_norm (values [z, a, y, x])
    (var 0*var 0 - (2 + var 1)*var 2*var 0 + var 2*var 2 - (var 2*var 2 - (2 + var 1)*var 3*var 2 + var
      3*var 3))
    ((var 3 - var 0)*(-(var 0 - 2*var 2 + var 3) + var 1*var 2)) rfl

theorem local_green (y a x z : Int) :
    y*stencil a x y z = sq (y - x) + a*sq y + x*(y - x) - y*(z - y) :=
  poly_eq_of_norm (values [y, a, x, z])
    (var 0*(-(var 3 - 2*var 0 + var 2) + var 1*var 0))
    ((var 0 - var 2)*(var 0 - var 2) + var 1*(var 0*var 0) + var 2*(var 0 - var 2) - var 0*(var 3 - var
      0)) rfl

theorem london_mode {p q u v : Int} (h : (2*v+u)*p*q = v*(sq p+sq q)) (b : Int) :
    screen u v (sq q*b) (p*q*b) (sq p*b) = 0 := by
  rw [geometric_stencil, mode, h, isub_self, izero_mul]

theorem debye_coefficient {p q u v : Int} (h : mode u v p q = 0) :
    u*p*q = v*sq (p-q) := by
  rw [screen_characteristic] at h
  exact isub_eq_zero_iff.mp h

theorem screening_strict {p q u v : Int} (hp : 0 < p) (hq : 0 < q) (hv : 0 < v)
    (hne : p ≠ q) (h : mode u v p q = 0) : 0 < u := by
  apply unscale_lt (imul_pos_af hp hq)
  rw [imul_zero, imul_comm (p*q), ← imul_assoc, debye_coefficient h]
  exact imul_pos_af hv (isq_pos_of_ne_zero_af (fun e => hne (isub_eq_zero_iff.mp e)))

theorem unscreened_ratio {p q v : Int} (hv : v ≠ 0) (h : mode 0 v p q = 0) :
    p = q := by
  have e := debye_coefficient h
  rw [izero_mul, izero_mul] at e
  have t := imul_cancel_ne_zero_af hv (e.symm.trans (imul_zero _).symm)
  match decEq (p-q) 0 with
  | isTrue e => exact isub_eq_zero_iff.mp e
  | isFalse e => exact False.elim (pos_ne (isq_pos_of_ne_zero_af e) t)

theorem first_integral {a x y z : Int} (h : stencil a x y z = 0) :
    sq z - (2+a)*y*z + sq y = sq y - (2+a)*x*y + sq x := by
  apply isub_eq_zero_iff.mp
  rw [lattice_energy, h, imul_zero]

theorem wronskian {u v x y z s t w : Int} (hv : v ≠ 0)
    (h : screen u v x y z = 0) (k : screen u v s t w = 0) : y*w-z*t = x*t-y*s := by
  apply imul_cancel_ne_zero_af hv
  apply isub_eq_zero_iff.mp
  rw [transfer_casoratian, h, k, imul_zero, imul_zero, isub_self]

/-! ## Periodic Gauss law

Summing from the first site to the last retains precisely the incoming and
outgoing edge fluxes. A ring identifies these edges. -/

def mass : List Int → Int
  | [] => 0
  | x :: xs => x + mass xs

def headOr (r : Int) : List Int → Int
  | [] => r
  | x :: _ => x

def tailSite (l : Int) : List Int → Int
  | [] => l
  | x :: xs => tailSite x xs

def charge (a r : Int) : Int → List Int → List Int
  | _, [] => []
  | l, x :: xs => stencil a l x (headOr r xs) :: charge a r x xs

def ringCharge (a : Int) (xs : List Int) :=
  charge a (headOr 0 xs) (tailSite 0 xs) xs

theorem flux_join (a l x y t w : Int) :
    stencil a l x y + (a*t + (y - x) - w) = a*(x + t) + (x - l) - w :=
  poly_eq_of_norm (values [a, l, x, y, t, w])
    (-(var 3 - 2*var 2 + var 1) + var 0*var 2 + (var 0*var 4 + (var 3 - var 2) - var 5))
    (var 0*(var 2 + var 4) + (var 2 - var 1) - var 5) rfl

theorem flux_empty (a r l : Int) :
    a*0 + (r - l) - (r - l) = 0 :=
  poly_eq_of_norm (values [a, r, l])
    (var 0*0 + (var 1 - var 2) - (var 1 - var 2))
    (0) rfl

theorem flux_close (a t r l : Int) :
    a*t + (r - l) - (r - l) = a*t :=
  poly_eq_of_norm (values [a, t, r, l])
    (var 0*var 1 + (var 2 - var 3) - (var 2 - var 3))
    (var 0*var 1) rfl

theorem gauss_chain (a l r : Int) (xs : List Int) :
    mass (charge a r l xs) = a*mass xs + (headOr r xs-l) - (r-tailSite l xs) := by
  induction xs generalizing l with
  | nil => exact (flux_empty a r l).symm
  | cons x xs ih =>
    change stencil a l x (headOr r xs) + mass (charge a r x xs) =
      a*(x+mass xs) + (x-l) - (r-tailSite x xs)
    rw [ih, flux_join]

theorem periodic_charge (a : Int) (xs : List Int) :
    mass (ringCharge a xs) = a*mass xs := by
  cases xs with
  | nil => exact (imul_zero _).symm
  | cons x xs =>
    unfold ringCharge
    rw [gauss_chain]
    exact flux_close _ _ _ _

theorem periodic_neutral (xs : List Int) : mass (ringCharge 0 xs) = 0 := by
  rw [periodic_charge, izero_mul]

theorem poisson_obstruction {rho : List Int} (h : mass rho ≠ 0) :
    ¬ ∃ phi, ringCharge 0 phi = rho := by
  rintro ⟨phi, rfl⟩
  exact h (periodic_neutral phi)

theorem screened_mean {a : Int} (ha : a ≠ 0) {xs ys : List Int}
    (h : mass (ringCharge a xs) = mass (ringCharge a ys)) : mass xs = mass ys := by
  rw [periodic_charge, periodic_charge] at h
  exact imul_cancel_ne_zero_af ha h

theorem screened_neutral_iff {a : Int} (ha : a ≠ 0) (xs : List Int) :
    mass (ringCharge a xs) = 0 ↔ mass xs = 0 := by
  rw [periodic_charge]
  exact ⟨fun e => imul_cancel_ne_zero_af ha (e.trans (imul_zero _).symm),
    fun e => by rw [e, imul_zero]⟩

theorem screened_obstruction {a : Int} {rho : List Int} (h : ¬ ∃ q, mass rho = a*q) :
    ¬ ∃ phi, ringCharge a phi = rho := by
  rintro ⟨phi, rfl⟩
  exact h ⟨mass phi, periodic_charge a phi⟩

theorem ring_green (x a z y : Int) :
    x*stencil a z x y + y*stencil a x y z + z*stencil a y z x = sq (x - y) + sq (y - z) + sq (z - x) +
      a*(sq x + sq y + sq z) :=
  poly_eq_of_norm (values [x, a, z, y])
    (var 0*(-(var 3 - 2*var 0 + var 2) + var 1*var 0) + var 3*(-(var 2 - 2*var 3 + var 0) + var 1*var
      3) + var 2*(-(var 0 - 2*var 2 + var 3) + var 1*var 2))
    ((var 0 - var 3)*(var 0 - var 3) + (var 3 - var 2)*(var 3 - var 2) + (var 2 - var 0)*(var 2 - var
      0) + var 1*(var 0*var 0 + var 3*var 3 + var 2*var 2)) rfl

theorem triangle_spectrum (a z x y : Int) :
    stencil a z x y - stencil a x y z = (a + 3)*(x - y) :=
  poly_eq_of_norm (values [a, z, x, y])
    (-(var 3 - 2*var 2 + var 1) + var 0*var 2 - (-(var 1 - 2*var 3 + var 2) + var 0*var 3))
    ((var 0 + 3)*(var 2 - var 3)) rfl

theorem triangle_inverse (a z x y : Int) :
    a*stencil a z x y + stencil a y z x + stencil a x y z + stencil a z x y = a*(a + 3)*x :=
  poly_eq_of_norm (values [a, z, x, y])
    (var 0*(-(var 3 - 2*var 2 + var 1) + var 0*var 2) + (-(var 2 - 2*var 1 + var 3) + var 0*var 1) +
      (-(var 1 - 2*var 3 + var 2) + var 0*var 3) + (-(var 3 - 2*var 2 + var 1) + var 0*var 2))
    (var 0*(var 0 + 3)*var 2) rfl

theorem four_staggered (a w x y z : Int) :
    stencil a w x y - stencil a x y z + stencil a y z w - stencil a z w x = (a + 4)*(x - y + z - w) :=
  poly_eq_of_norm (values [a, w, x, y, z])
    (-(var 3 - 2*var 2 + var 1) + var 0*var 2 - (-(var 4 - 2*var 3 + var 2) + var 0*var 3) + (-(var 1 -
      2*var 4 + var 3) + var 0*var 4) - (-(var 2 - 2*var 1 + var 4) + var 0*var 1))
    ((var 0 + 4)*(var 2 - var 3 + var 4 - var 1)) rfl

theorem four_opposite (a w x y z : Int) :
    stencil a w x y - stencil a y z w = (a + 2)*(x - z) :=
  poly_eq_of_norm (values [a, w, x, y, z])
    (-(var 3 - 2*var 2 + var 1) + var 0*var 2 - (-(var 1 - 2*var 4 + var 3) + var 0*var 4))
    ((var 0 + 2)*(var 2 - var 4)) rfl

/-! ## Ginzburg–Landau boundary

k = p/q is the penetration depth divided by the coherence length.
The field certificates U, H are squares. The field relation is q² U = 2p² H. -/

def gl (p q : Int) := 2*sq p - sq q

def well (a b x : Int) := 2*a*x + b*sq x

theorem field_cross (q u h p : Int) :
    sq q*(u - h) - gl p q*h = sq q*u - 2*sq p*h :=
  poly_eq_of_norm (values [q, u, h, p])
    (var 0*var 0*(var 1 - var 2) - (2*(var 3*var 3) - var 0*var 0)*var 2)
    (var 0*var 0*var 1 - 2*(var 3*var 3)*var 2) rfl

theorem type_scale (k p q : Int) :
    gl (k*p) (k*q) = sq k*gl p q :=
  poly_eq_of_norm (values [k, p, q])
    (2*((var 0*var 1)*(var 0*var 1)) - (var 0*var 2)*(var 0*var 2))
    (var 0*var 0*(2*(var 1*var 1) - var 2*var 2)) rfl

theorem type_secant (p q t : Int) :
    gl p q - gl t q = 2*(p - t)*(p + t) :=
  poly_eq_of_norm (values [p, q, t])
    (2*(var 0*var 0) - var 1*var 1 - (2*(var 2*var 2) - var 1*var 1))
    (2*(var 0 - var 2)*(var 0 + var 2)) rfl

theorem type_mobius (p q : Int) :
    gl (p + q) (2*p + q) = -gl p q :=
  poly_eq_of_norm (values [p, q])
    (2*((var 0 + var 1)*(var 0 + var 1)) - (2*var 0 + var 1)*(2*var 0 + var 1))
    (-(2*(var 0*var 0) - var 1*var 1)) rfl

theorem type_pell (p q : Int) :
    gl (3*p + 2*q) (4*p + 3*q) = gl p q :=
  poly_eq_of_norm (values [p, q])
    (2*((3*var 0 + 2*var 1)*(3*var 0 + 2*var 1)) - (4*var 0 + 3*var 1)*(4*var 0 + 3*var 1))
    (2*(var 0*var 0) - var 1*var 1) rfl

theorem gl_square (b a x : Int) :
    b*well a b x + sq a = sq (a + b*x) :=
  poly_eq_of_norm (values [b, a, x])
    (var 0*(2*var 1*var 2 + var 0*(var 2*var 2)) + var 1*var 1)
    ((var 1 + var 0*var 2)*(var 1 + var 0*var 2)) rfl

theorem gl_tangent (a b x y : Int) :
    well a b x - well a b y - 2*(a + b*y)*(x - y) = b*sq (x - y) :=
  poly_eq_of_norm (values [a, b, x, y])
    (2*var 0*var 2 + var 1*(var 2*var 2) - (2*var 0*var 3 + var 1*(var 3*var 3)) - 2*(var 0 + var 1*var
      3)*(var 2 - var 3))
    (var 1*((var 2 - var 3)*(var 2 - var 3))) rfl

theorem gl_midpoint (a b x y : Int) :
    2*(well a b x + well a b y) - 2*a*2*(x + y) - b*sq (x + y) = b*sq (x - y) :=
  poly_eq_of_norm (values [a, b, x, y])
    (2*(2*var 0*var 2 + var 1*(var 2*var 2) + (2*var 0*var 3 + var 1*(var 3*var 3))) - 2*var 0*2*(var 2
      + var 3) - var 1*((var 2 + var 3)*(var 2 + var 3)))
    (var 1*((var 2 - var 3)*(var 2 - var 3))) rfl

theorem gl_condensed (b y : Int) :
    well (-b*y) b y = -b*sq y :=
  poly_eq_of_norm (values [b, y])
    (2*(-var 0*var 1)*var 1 + var 0*(var 1*var 1))
    (-var 0*(var 1*var 1)) rfl

theorem type_II {q h u p : Int} (hq : q ≠ 0) (hh : 0 < h)
    (law : sq q*u = 2*sq p*h) : sq q < 2*sq p ↔ h < u := by
  have t : 0 < sq q := isq_pos_of_ne_zero_af hq
  constructor
  · intro e
    apply unscale_lt t
    rw [law, imul_comm _ h, imul_comm _ h]
    exact scale_lt hh e
  · intro e
    apply unscale_lt hh
    rw [imul_comm h, imul_comm h, ← law]
    exact scale_lt t e

theorem type_I {q h u p : Int} (hq : q ≠ 0) (hh : 0 < h)
    (law : sq q*u = 2*sq p*h) : 2*sq p < sq q ↔ u < h := by
  have t : 0 < sq q := isq_pos_of_ne_zero_af hq
  constructor
  · intro e
    apply unscale_lt t
    rw [law, imul_comm _ h, imul_comm _ h]
    exact scale_lt hh e
  · intro e
    apply unscale_lt hh
    rw [imul_comm h, imul_comm h, ← law]
    exact scale_lt t e

theorem critical_field {q h u p : Int} (hq : q ≠ 0) (hh : h ≠ 0)
    (law : sq q*u = 2*sq p*h) : 2*sq p = sq q ↔ u = h := by
  constructor
  · intro e
    rw [e] at law
    exact imul_cancel_ne_zero_af (pos_ne (isq_pos_of_ne_zero_af hq)) law
  · intro e
    rw [e, imul_comm _ h, imul_comm _ h] at law
    exact imul_cancel_ne_zero_af hh law.symm

theorem gl_minimum {a b y : Int} (hb : 0 ≤ b) (hy : a+b*y = 0) (x : Int) :
    well a b y ≤ well a b x := by
  have e := gl_tangent a b x y
  rw [hy, imul_zero, izero_mul, Int.sub_eq_add_neg, show -(0:Int) = 0 from rfl, iadd_zero] at e
  apply ile_of_sub_nonneg
  rw [e]
  exact imul_nonneg_af hb (isq_nonneg_af _)

theorem gl_unique {a b x y : Int} (hb : 0 < b) (hy : a+b*y = 0)
    (h : well a b x = well a b y) : x = y := by
  have e := gl_tangent a b x y
  rw [h, hy, imul_zero, izero_mul, isub_self, isub_self] at e
  have t := imul_cancel_ne_zero_af (pos_ne hb) (e.symm.trans (imul_zero _).symm)
  match decEq (x-y) 0 with
  | isTrue z => exact isub_eq_zero_iff.mp z
  | isFalse z => exact False.elim (pos_ne (isq_pos_of_ne_zero_af z) t)

/-! ## Josephson junctions and SQUIDs

The phase vector is represented by its cosine z and sine s, with common
denominator d. Power is the squared modulus of the summed phasors. -/

def power (a b z : Int) := sq a + sq b + 2*a*b*z

def phasor (a b d z s : Int) := sq (a*d + b*z) + sq (b*s)

theorem squid_contrast (a b : Int) :
    sq (a + b) - sq (a - b) = 4*a*b :=
  poly_eq_of_norm (values [a, b])
    ((var 0 + var 1)*(var 0 + var 1) - (var 0 - var 1)*(var 0 - var 1))
    (4*var 0*var 1) rfl

theorem squid_rms (a b : Int) :
    sq (a + b) + sq (a - b) = 2*(sq a + sq b) :=
  poly_eq_of_norm (values [a, b])
    ((var 0 + var 1)*(var 0 + var 1) + (var 0 - var 1)*(var 0 - var 1))
    (2*(var 0*var 0 + var 1*var 1)) rfl

theorem squid_max (a b : Int) :
    power a b 1 = sq (a + b) :=
  poly_eq_of_norm (values [a, b])
    (var 0*var 0 + var 1*var 1 + 2*var 0*var 1*1)
    ((var 0 + var 1)*(var 0 + var 1)) rfl

theorem squid_min (a b : Int) :
    power a b (-1) = sq (a - b) :=
  poly_eq_of_norm (values [a, b])
    (var 0*var 0 + var 1*var 1 + 2*var 0*var 1* -1)
    ((var 0 - var 1)*(var 0 - var 1)) rfl

theorem squid_upper_gap (a b z : Int) :
    sq (a + b) - power a b z = 2*a*b*(1 - z) :=
  poly_eq_of_norm (values [a, b, z])
    ((var 0 + var 1)*(var 0 + var 1) - (var 0*var 0 + var 1*var 1 + 2*var 0*var 1*var 2))
    (2*var 0*var 1*(1 - var 2)) rfl

theorem squid_lower_gap (a b z : Int) :
    power a b z - sq (a - b) = 2*a*b*(1 + z) :=
  poly_eq_of_norm (values [a, b, z])
    (var 0*var 0 + var 1*var 1 + 2*var 0*var 1*var 2 - (var 0 - var 1)*(var 0 - var 1))
    (2*var 0*var 1*(1 + var 2)) rfl

theorem squid_complement (a b z : Int) :
    power a b z + power a b (-z) = 2*(sq a + sq b) :=
  poly_eq_of_norm (values [a, b, z])
    (var 0*var 0 + var 1*var 1 + 2*var 0*var 1*var 2 + (var 0*var 0 + var 1*var 1 + 2*var 0*var 1* -var
      2))
    (2*(var 0*var 0 + var 1*var 1)) rfl

theorem squid_symmetric (a z : Int) :
    power a a z = 2*sq a*(1 + z) :=
  poly_eq_of_norm (values [a, z])
    (var 0*var 0 + var 0*var 0 + 2*var 0*var 0*var 1)
    (2*(var 0*var 0)*(1 + var 1)) rfl

theorem squid_half_angle (a b x : Int) :
    power a b (2*sq x - 1) = sq (a - b) + 4*a*b*sq x :=
  poly_eq_of_norm (values [a, b, x])
    (var 0*var 0 + var 1*var 1 + 2*var 0*var 1*(2*(var 2*var 2) - 1))
    ((var 0 - var 1)*(var 0 - var 1) + 4*var 0*var 1*(var 2*var 2)) rfl

theorem squid_quadrature (a b z : Int) :
    sq (power a b z - sq a - sq b) = 4*sq a*sq b*sq z :=
  poly_eq_of_norm (values [a, b, z])
    ((var 0*var 0 + var 1*var 1 + 2*var 0*var 1*var 2 - var 0*var 0 - var 1*var 1)*(var 0*var 0 + var
      1*var 1 + 2*var 0*var 1*var 2 - var 0*var 0 - var 1*var 1))
    (4*(var 0*var 0)*(var 1*var 1)*(var 2*var 2)) rfl

theorem squid_monotone (a b z w : Int) :
    power a b z - power a b w = 2*a*b*(z - w) :=
  poly_eq_of_norm (values [a, b, z, w])
    (var 0*var 0 + var 1*var 1 + 2*var 0*var 1*var 2 - (var 0*var 0 + var 1*var 1 + 2*var 0*var 1*var
      3))
    (2*var 0*var 1*(var 2 - var 3)) rfl

theorem squid_phasor (a b d z s : Int) :
    phasor a b d z s = sq d*(sq a + sq b) + 2*a*b*d*z + sq b*(sq z + sq s - sq d) :=
  poly_eq_of_norm (values [a, b, d, z, s])
    ((var 0*var 2 + var 1*var 3)*(var 0*var 2 + var 1*var 3) + (var 1*var 4)*(var 1*var 4))
    (var 2*var 2*(var 0*var 0 + var 1*var 1) + 2*var 0*var 1*var 2*var 3 + var 1*var 1*(var 3*var 3 +
      var 4*var 4 - var 2*var 2)) rfl

theorem squid_parity (a b d z s : Int) :
    phasor a b d z s - phasor a b d (-z) s = 4*a*b*d*z :=
  poly_eq_of_norm (values [a, b, d, z, s])
    ((var 0*var 2 + var 1*var 3)*(var 0*var 2 + var 1*var 3) + (var 1*var 4)*(var 1*var 4) - ((var
      0*var 2 + var 1* -var 3)*(var 0*var 2 + var 1* -var 3) + (var 1*var 4)*(var 1*var 4)))
    (4*var 0*var 1*var 2*var 3) rfl

theorem squid_tangent (a b t : Int) :
    phasor a b (1 + sq t) (1 - sq t) (2*t) = (1 + sq t)*(sq (a + b) + sq (a - b)*sq t) :=
  poly_eq_of_norm (values [a, b, t])
    ((var 0*(1 + var 2*var 2) + var 1*(1 - var 2*var 2))*(var 0*(1 + var 2*var 2) + var 1*(1 - var
      2*var 2)) + (var 1*(2*var 2))*(var 1*(2*var 2)))
    ((1 + var 2*var 2)*((var 0 + var 1)*(var 0 + var 1) + (var 0 - var 1)*(var 0 - var 1)*(var 2*var
      2))) rfl

theorem squid_phase_stationary (i x j y : Int) :
    sq (i*x + j*y) + sq (i*y - j*x) = (sq i + sq j)*(sq x + sq y) :=
  poly_eq_of_norm (values [i, x, j, y])
    ((var 0*var 1 + var 2*var 3)*(var 0*var 1 + var 2*var 3) + (var 0*var 3 - var 2*var 1)*(var 0*var 3
      - var 2*var 1))
    ((var 0*var 0 + var 2*var 2)*(var 1*var 1 + var 3*var 3)) rfl

theorem josephson_bias (i s c : Int) :
    sq (i*s) + sq (i*c) = sq i*(sq s + sq c) :=
  poly_eq_of_norm (values [i, s, c])
    ((var 0*var 1)*(var 0*var 1) + (var 0*var 2)*(var 0*var 2))
    (var 0*var 0*(var 1*var 1 + var 2*var 2)) rfl

theorem josephson_energy (i c b : Int) :
    sq (i - c) + sq b - 2*i*(i - c) = sq b + sq c - sq i :=
  poly_eq_of_norm (values [i, c, b])
    ((var 0 - var 1)*(var 0 - var 1) + var 2*var 2 - 2*var 0*(var 0 - var 1))
    (var 2*var 2 + var 1*var 1 - var 0*var 0) rfl

theorem josephson_half_angle (t : Int) :
    sq (2*t) + sq (1 - sq t) = sq (1 + sq t) :=
  poly_eq_of_norm (values [t])
    ((2*var 0)*(2*var 0) + (1 - var 0*var 0)*(1 - var 0*var 0))
    ((1 + var 0*var 0)*(1 + var 0*var 0)) rfl

theorem josephson_double_angle (s c : Int) :
    sq (2*s*c) + sq (sq c - sq s) = sq (sq c + sq s) :=
  poly_eq_of_norm (values [s, c])
    ((2*var 0*var 1)*(2*var 0*var 1) + (var 1*var 1 - var 0*var 0)*(var 1*var 1 - var 0*var 0))
    ((var 1*var 1 + var 0*var 0)*(var 1*var 1 + var 0*var 0)) rfl

theorem phase_interference {d z s : Int} (e : sq z + sq s = sq d) (a b : Int) :
    phasor a b d z s = sq d*(sq a+sq b)+2*a*b*d*z := by
  rw [squid_phasor, e, isub_self, imul_zero, iadd_zero]

theorem squid_envelope {a b z : Int} (h : 0 ≤ 2*a*b) (lo : 0 ≤ 1+z) (hi : z ≤ 1) :
    sq (a-b) ≤ power a b z ∧ power a b z ≤ sq (a+b) := by
  constructor
  · apply ile_of_sub_nonneg
    rw [squid_lower_gap]
    exact imul_nonneg_af h lo
  · apply ile_of_sub_nonneg
    rw [squid_upper_gap]
    exact imul_nonneg_af h (isub_nonneg_of_le hi)

theorem squid_strict {a b z w : Int} (h : 0 < 2*a*b) (e : w < z) :
    power a b w < power a b z := by
  apply lt_of_gap
  rw [squid_monotone]
  exact imul_pos_af h (gap_pos e)

theorem bias_bound {i b c : Int} (e : sq b + sq c = sq i) : sq b ≤ sq i := by
  have g := iadd_le_iadd_af (ile_refl_af (sq b)) (isq_nonneg_af c)
  rw [iadd_zero] at g
  rw [← e]
  exact g

theorem bias_obstruction {i b : Int} (h : sq i < sq b) : ¬ ∃ c, sq b + sq c = sq i := by
  rintro ⟨c, e⟩
  exact exclude_le h (bias_bound e)

theorem bias_saturation {i b c : Int} (h : sq b = sq i) (e : sq b + sq c = sq i) : c = 0 := by
  rw [h] at e
  have t := iadd_left_cancel (e.trans (iadd_zero _).symm)
  match decEq c 0 with
  | isTrue z => exact z
  | isFalse z => exact False.elim (pos_ne (isq_pos_of_ne_zero_af z) t)

/-! ## Longitudinal waves, cold transverse waves and waveguide cutoff

The symbol D is the squared propagation speed in a quadratic dispersion
law. D = 3v² for Bohm–Gross and D = c² for the transverse branches. -/

def wave (p D k : Int) := sq p + D*sq k

def bg (p v k : Int) := sq p + 3*sq k*sq v

def em (p c k : Int) := sq p + sq (c*k)

def guide (c x y k : Int) := sq c*(sq x + sq y + sq k)

theorem bohm_gross (p v k : Int) :
    bg p v k = wave p (3*sq v) k :=
  poly_eq_of_norm (values [p, v, k])
    (var 0*var 0 + 3*(var 2*var 2)*(var 1*var 1))
    (var 0*var 0 + (3*(var 1*var 1))*(var 2*var 2)) rfl

theorem cold_em (p c k : Int) :
    em p c k = wave p (sq c) k :=
  poly_eq_of_norm (values [p, c, k])
    (var 0*var 0 + (var 1*var 2)*(var 1*var 2))
    (var 0*var 0 + (var 1*var 1)*(var 2*var 2)) rfl

theorem bg_debye (p d k : Int) :
    bg p (p*d) k = sq p*(1 + 3*sq (k*d)) :=
  poly_eq_of_norm (values [p, d, k])
    (var 0*var 0 + 3*(var 2*var 2)*((var 0*var 1)*(var 0*var 1)))
    (var 0*var 0*(1 + 3*((var 2*var 1)*(var 2*var 1)))) rfl

theorem bg_doppler (w k u p v : Int) :
    sq (w - k*u) - bg p v k = sq w - sq p - 2*k*u*w + sq k*(sq u - 3*sq v) :=
  poly_eq_of_norm (values [w, k, u, p, v])
    ((var 0 - var 1*var 2)*(var 0 - var 1*var 2) - (var 3*var 3 + 3*(var 1*var 1)*(var 4*var 4)))
    (var 0*var 0 - var 3*var 3 - 2*var 1*var 2*var 0 + var 1*var 1*(var 2*var 2 - 3*(var 4*var 4))) rfl

theorem bg_thermal_shift (p v k t : Int) :
    bg p v k - bg p t k = 3*sq k*(v - t)*(v + t) :=
  poly_eq_of_norm (values [p, v, k, t])
    (var 0*var 0 + 3*(var 2*var 2)*(var 1*var 1) - (var 0*var 0 + 3*(var 2*var 2)*(var 3*var 3)))
    (3*(var 2*var 2)*(var 1 - var 3)*(var 1 + var 3)) rfl

theorem wave_secant (p D k j : Int) :
    wave p D k - wave p D j = D*(k - j)*(k + j) :=
  poly_eq_of_norm (values [p, D, k, j])
    (var 0*var 0 + var 1*(var 2*var 2) - (var 0*var 0 + var 1*(var 3*var 3)))
    (var 1*(var 2 - var 3)*(var 2 + var 3)) rfl

theorem wave_tangent (p D k h : Int) :
    wave p D (k + h) - wave p D k - 2*D*k*h = D*sq h :=
  poly_eq_of_norm (values [p, D, k, h])
    (var 0*var 0 + var 1*((var 2 + var 3)*(var 2 + var 3)) - (var 0*var 0 + var 1*(var 2*var 2)) -
      2*var 1*var 2*var 3)
    (var 1*(var 3*var 3)) rfl

theorem wave_curvature (D p k : Int) :
    D*wave p D k - sq (D*k) = D*sq p :=
  poly_eq_of_norm (values [D, p, k])
    (var 0*(var 1*var 1 + var 0*(var 2*var 2)) - (var 0*var 2)*(var 0*var 2))
    (var 0*(var 1*var 1)) rfl

theorem wave_midpoint (p D k h : Int) :
    wave p D (k + h) + wave p D (k - h) - 2*wave p D k = 2*D*sq h :=
  poly_eq_of_norm (values [p, D, k, h])
    (var 0*var 0 + var 1*((var 2 + var 3)*(var 2 + var 3)) + (var 0*var 0 + var 1*((var 2 - var 3)*(var
      2 - var 3))) - 2*(var 0*var 0 + var 1*(var 2*var 2)))
    (2*var 1*(var 3*var 3)) rfl

theorem group_speed_defect (c p k : Int) :
    sq c*em p c k - sq (sq c*k) = sq (c*p) :=
  poly_eq_of_norm (values [c, p, k])
    (var 0*var 0*(var 1*var 1 + (var 0*var 2)*(var 0*var 2)) - (var 0*var 0*var 2)*(var 0*var 0*var 2))
    ((var 0*var 1)*(var 0*var 1)) rfl

theorem phase_speed_secant (j p c k : Int) :
    sq j*em p c k - sq k*em p c j = sq p*(j - k)*(j + k) :=
  poly_eq_of_norm (values [j, p, c, k])
    (var 0*var 0*(var 1*var 1 + (var 2*var 3)*(var 2*var 3)) - var 3*var 3*(var 1*var 1 + (var 2*var
      0)*(var 2*var 0)))
    (var 1*var 1*(var 0 - var 3)*(var 0 + var 3)) rfl

theorem em_mass_shell (p c k : Int) :
    em p c k - sq (c*k) = sq p :=
  poly_eq_of_norm (values [p, c, k])
    (var 0*var 0 + (var 1*var 2)*(var 1*var 2) - (var 1*var 2)*(var 1*var 2))
    (var 0*var 0) rfl

theorem guide_cutoff (c x y k : Int) :
    guide c x y k - guide c x y 0 = sq (c*k) :=
  poly_eq_of_norm (values [c, x, y, k])
    (var 0*var 0*(var 1*var 1 + var 2*var 2 + var 3*var 3) - var 0*var 0*(var 1*var 1 + var 2*var 2 +
      0*0))
    ((var 0*var 3)*(var 0*var 3)) rfl

theorem guide_swapped (c x y k : Int) :
    guide c x y k = guide c y x k :=
  poly_eq_of_norm (values [c, x, y, k])
    (var 0*var 0*(var 1*var 1 + var 2*var 2 + var 3*var 3))
    (var 0*var 0*(var 2*var 2 + var 1*var 1 + var 3*var 3)) rfl

theorem guide_mode_spacing (c x h y k : Int) :
    guide c (x + h) y k - guide c x y k = sq c*h*(2*x + h) :=
  poly_eq_of_norm (values [c, x, h, y, k])
    (var 0*var 0*((var 1 + var 2)*(var 1 + var 2) + var 3*var 3 + var 4*var 4) - var 0*var 0*(var 1*var
      1 + var 3*var 3 + var 4*var 4))
    (var 0*var 0*var 2*(2*var 1 + var 2)) rfl

theorem guide_plasma (c x y k : Int) :
    guide c x y k = em (c*x) c k + sq (c*y) :=
  poly_eq_of_norm (values [c, x, y, k])
    (var 0*var 0*(var 1*var 1 + var 2*var 2 + var 3*var 3))
    ((var 0*var 1)*(var 0*var 1) + (var 0*var 3)*(var 0*var 3) + (var 0*var 2)*(var 0*var 2)) rfl

theorem guide_decay (c x y a : Int) :
    sq c*(sq x + sq y - sq a) + sq (c*a) = guide c x y 0 :=
  poly_eq_of_norm (values [c, x, y, a])
    (var 0*var 0*(var 1*var 1 + var 2*var 2 - var 3*var 3) + (var 0*var 3)*(var 0*var 3))
    (var 0*var 0*(var 1*var 1 + var 2*var 2 + 0*0)) rfl

theorem guide_square_split (c x y k : Int) :
    guide c (x + y) (x - y) k = 2*guide c x y k - sq (c*k) :=
  poly_eq_of_norm (values [c, x, y, k])
    (var 0*var 0*((var 1 + var 2)*(var 1 + var 2) + (var 1 - var 2)*(var 1 - var 2) + var 3*var 3))
    (2*(var 0*var 0*(var 1*var 1 + var 2*var 2 + var 3*var 3)) - (var 0*var 3)*(var 0*var 3)) rfl

theorem frequency_floor (p c k : Int) : sq p ≤ em p c k := by
  have h := iadd_le_iadd_af (ile_refl_af (sq p)) (isq_nonneg_af (c*k))
  rw [iadd_zero] at h
  exact h

theorem plasma_cutoff {w p : Int} (h : sq w < sq p) (c : Int) :
    ¬ ∃ k, sq w = em p c k := by
  rintro ⟨k, e⟩
  rw [e] at h
  exact exclude_le h (frequency_floor p c k)

theorem guide_obstruction {w c x y : Int} (h : sq w < guide c x y 0) :
    ¬ ∃ k, sq w = guide c x y k := by
  rintro ⟨k, e⟩
  rw [e] at h
  apply exclude_le h
  apply ile_of_sub_nonneg
  rw [guide_cutoff]
  exact isq_nonneg_af _

/-- Cleared phase and group velocities have the product D even before division. -/
theorem phase_group {k w D v g : Int} (hk : k ≠ 0) (h : k*v = w) (t : w*g = D*k) :
    v*g = D := by
  apply imul_cancel_ne_zero_af hk
  rw [← imul_assoc, h, t, imul_comm]

/-- For the EM mode take the pairs (ω,k) and (c²k,ω) as rational
    velocities. The tangent coefficient follows from the dispersion polynomial. -/
theorem em_tangent (p c k h : Int) :
    em p c (k+h) - em p c k - 2*sq c*k*h = sq c*sq h := by
  rw [cold_em, cold_em, wave_tangent]

theorem em_velocity_product {k w c v g : Int} (hk : k ≠ 0)
    {d e : Int} (phase : k*v = d*w) (group : w*g = e*(sq c*k)) :
    v*g = d*e*sq c := by
  apply imul_cancel_ne_zero_af hk
  rw [← imul_assoc k, phase, imul_assoc d, group]
  rw [← imul_assoc d, ← imul_assoc, imul_comm k]

theorem group_subluminal {w p c k : Int} (hc : c ≠ 0) (hp : p ≠ 0)
    (hw : sq w = em p c k) : sq (sq c*k) < sq c*sq w := by
  apply lt_of_gap
  rw [hw, group_speed_defect]
  apply isq_pos_of_ne_zero_af
  intro z
  exact hp (imul_cancel_ne_zero_af hc (z.trans (imul_zero _).symm))

theorem phase_superluminal {w p c k : Int} (hp : p ≠ 0) (hw : sq w = em p c k) :
    sq (c*k) < sq w := by
  apply lt_of_gap
  rw [hw, em_mass_shell]
  exact isq_pos_of_ne_zero_af hp

/-! ## Circular polarisations in a magnetised plasma

R and L are positive-frequency cutoffs. The half-sum construction uses
an integer witness d for the square root of c² + 4p². -/

def upper (p c : Int) := sq p + sq c

def rightCut (w p c : Int) := w*(w - c) - sq p

def leftCut (w p c : Int) := w*(w + c) - sq p

theorem cutoff_discriminant (d c p : Int) :
    (d + c)*(d - c) - 4*sq p = sq d - (sq c + 4*sq p) :=
  poly_eq_of_norm (values [d, c, p])
    ((var 0 + var 1)*(var 0 - var 1) - 4*(var 2*var 2))
    (var 0*var 0 - (var 1*var 1 + 4*(var 2*var 2))) rfl

theorem cutoff_split (d c : Int) :
    d + c - (d - c) = 2*c :=
  poly_eq_of_norm (values [d, c])
    (var 0 + var 1 - (var 0 - var 1))
    (2*var 1) rfl

theorem cutoff_pythagoras (r l : Int) :
    sq (r + l) = sq (r - l) + 4*r*l :=
  poly_eq_of_norm (values [r, l])
    ((var 0 + var 1)*(var 0 + var 1))
    ((var 0 - var 1)*(var 0 - var 1) + 4*var 0*var 1) rfl

theorem right_residual (r p l : Int) :
    rightCut r p (r - l) = r*l - sq p :=
  poly_eq_of_norm (values [r, p, l])
    (var 0*(var 0 - (var 0 - var 2)) - var 1*var 1)
    (var 0*var 2 - var 1*var 1) rfl

theorem left_residual (l p r : Int) :
    leftCut l p (r - l) = r*l - sq p :=
  poly_eq_of_norm (values [l, p, r])
    (var 0*(var 0 + (var 2 - var 0)) - var 1*var 1)
    (var 2*var 0 - var 1*var 1) rfl

theorem hybrid_trace (r l : Int) :
    sq r + sq l = sq (r - l) + 2*r*l :=
  poly_eq_of_norm (values [r, l])
    (var 0*var 0 + var 1*var 1)
    ((var 0 - var 1)*(var 0 - var 1) + 2*var 0*var 1) rfl

theorem hybrid_gap_r (r l : Int) :
    sq r - (r*l + sq (r - l)) = l*(r - l) :=
  poly_eq_of_norm (values [r, l])
    (var 0*var 0 - (var 0*var 1 + (var 0 - var 1)*(var 0 - var 1)))
    (var 1*(var 0 - var 1)) rfl

theorem hybrid_gap_l (r l : Int) :
    r*l + sq (r - l) - sq l = r*(r - l) :=
  poly_eq_of_norm (values [r, l])
    (var 0*var 1 + (var 0 - var 1)*(var 0 - var 1) - var 1*var 1)
    (var 0*(var 0 - var 1)) rfl

theorem hybrid_cyclotron (p c : Int) :
    upper p c - sq c = sq p :=
  poly_eq_of_norm (values [p, c])
    (var 0*var 0 + var 1*var 1 - var 1*var 1)
    (var 0*var 0) rfl

theorem hybrid_product (r l : Int) :
    (r*l + sq (r - l))*(r + l) = sq r*r + sq l*l :=
  poly_eq_of_norm (values [r, l])
    ((var 0*var 1 + (var 0 - var 1)*(var 0 - var 1))*(var 0 + var 1))
    (var 0*var 0*var 0 + var 1*var 1*var 1) rfl

theorem circular_exchange (w p c : Int) :
    rightCut w p (-c) = leftCut w p c :=
  poly_eq_of_norm (values [w, p, c])
    (var 0*(var 0 - -var 2) - var 1*var 1)
    (var 0*(var 0 + var 2) - var 1*var 1) rfl

theorem circular_product (w p c : Int) :
    rightCut w p c*leftCut w p c = sq (sq w - sq p) - sq (w*c) :=
  poly_eq_of_norm (values [w, p, c])
    ((var 0*(var 0 - var 2) - var 1*var 1)*(var 0*(var 0 + var 2) - var 1*var 1))
    ((var 0*var 0 - var 1*var 1)*(var 0*var 0 - var 1*var 1) - (var 0*var 2)*(var 0*var 2)) rfl

theorem circular_shift (w c p : Int) :
    leftCut (w - c) p c = rightCut w p c :=
  poly_eq_of_norm (values [w, c, p])
    ((var 0 - var 1)*((var 0 - var 1) + var 1) - var 2*var 2)
    (var 0*(var 0 - var 1) - var 2*var 2) rfl

theorem circular_difference (w p c : Int) :
    leftCut w p c - rightCut w p c = 2*w*c :=
  poly_eq_of_norm (values [w, p, c])
    (var 0*(var 0 + var 2) - var 1*var 1 - (var 0*(var 0 - var 2) - var 1*var 1))
    (2*var 0*var 2) rfl

theorem extraordinary_residual (w p c : Int) :
    rightCut w p c*leftCut w p c - sq w*(sq w - upper p c) = sq p*(sq p - sq w) :=
  poly_eq_of_norm (values [w, p, c])
    ((var 0*(var 0 - var 2) - var 1*var 1)*(var 0*(var 0 + var 2) - var 1*var 1) - var 0*var 0*(var
      0*var 0 - (var 1*var 1 + var 2*var 2)))
    (var 1*var 1*(var 1*var 1 - var 0*var 0)) rfl

theorem cutoff_roots (w r l : Int) :
    (sq w - sq r)*(sq w - sq l) = sq (sq w - r*l) - sq (w*(r - l)) :=
  poly_eq_of_norm (values [w, r, l])
    ((var 0*var 0 - var 1*var 1)*(var 0*var 0 - var 2*var 2))
    ((var 0*var 0 - var 1*var 2)*(var 0*var 0 - var 1*var 2) - (var 0*(var 1 - var 2))*(var 0*(var 1 -
      var 2))) rfl

theorem cutoff_pair {r l d p c : Int} (hr : 2*r = d+c) (hl : 2*l = d-c)
    (hd : sq d = sq c+4*sq p) : r*l = sq p ∧ r-l = c := by
  constructor
  · apply imul_cancel_ne_zero_af (k := 4) (by decide)
    change 2*2*(r*l) = 4*sq p
    rw [imul_four_swap, hr, hl]
    apply isub_eq_zero_iff.mp
    rw [cutoff_discriminant, hd, isub_self]
  · apply imul_cancel_ne_zero_af (k := 2) (by decide)
    rw [imul_sub, hr, hl, cutoff_split]

theorem dispersion_zeros {r l p c : Int} (h : r*l = sq p) (s : r-l = c) :
    rightCut r p c = 0 ∧ leftCut l p c = 0 := by
  rw [← s, right_residual, left_residual, h, isub_self]
  exact ⟨rfl, rfl⟩

theorem upper_hybrid {r l p c : Int} (h : r*l = sq p) (s : r-l = c) :
    sq r + sq l - sq p = upper p c := by
  rw [hybrid_trace, imul_assoc, h, s, itwo_mul (sq p), ← iadd_assoc, Int.sub_eq_add_neg,
      iadd_assoc, iadd_neg_right, iadd_zero, iadd_comm]
  rfl

theorem hybrid_between {r l p c : Int} (h : r*l = sq p) (s : r-l = c)
    (hr : 0 < r) (hl : 0 < l) (hc : 0 < c) : sq l < upper p c ∧ upper p c < sq r := by
  unfold upper
  rw [← h, ← s]
  constructor
  · apply lt_of_gap
    rw [hybrid_gap_l, s]
    exact imul_pos_af hr hc
  · apply lt_of_gap
    rw [hybrid_gap_r, s]
    exact imul_pos_af hl hc

/-! ## Symmetric two-stream dispersion

Write b = ω_b² per beam, a = k² v₀² and g = γ². Completing the
square at fixed b gives a global maximum over the unstable branch. -/

def streams (a b x : Int) := sq (x - a) - 2*b*(x + a)

def growth (a b g : Int) := sq (g + a) + 2*b*(g - a)

theorem dispersion_poles (t b w : Int) :
    streams (sq t) b (sq w) = sq (w - t)*sq (w + t) - b*(sq (w - t) + sq (w + t)) :=
  poly_eq_of_norm (values [t, b, w])
    (((var 2*var 2) - (var 0*var 0))*((var 2*var 2) - (var 0*var 0)) - 2*var 1*((var 2*var 2) + (var
      0*var 0)))
    ((var 2 - var 0)*(var 2 - var 0)*((var 2 + var 0)*(var 2 + var 0)) - var 1*((var 2 - var 0)*(var 2
      - var 0) + (var 2 + var 0)*(var 2 + var 0))) rfl

theorem unstable_branch (a b g : Int) :
    streams a b (-g) = growth a b g :=
  poly_eq_of_norm (values [a, b, g])
    ((-var 2 - var 0)*(-var 2 - var 0) - 2*var 1*(-var 2 + var 0))
    ((var 2 + var 0)*(var 2 + var 0) + 2*var 1*(var 2 - var 0)) rfl

theorem stream_discriminant (a b x : Int) :
    streams a b x = sq (x - a - b) - b*(b + 4*a) :=
  poly_eq_of_norm (values [a, b, x])
    ((var 2 - var 0)*(var 2 - var 0) - 2*var 1*(var 2 + var 0))
    ((var 2 - var 0 - var 1)*(var 2 - var 0 - var 1) - var 1*(var 1 + 4*var 0)) rfl

theorem instability_band (a b : Int) :
    growth a b 0 = a*(a - 2*b) :=
  poly_eq_of_norm (values [a, b])
    ((0 + var 0)*(0 + var 0) + 2*var 1*(0 - var 0))
    (var 0*(var 0 - 2*var 1)) rfl

theorem growth_defect (a b g : Int) :
    growth a b g = sq (g + a - b) + b*(4*g - b) :=
  poly_eq_of_norm (values [a, b, g])
    ((var 2 + var 0)*(var 2 + var 0) + 2*var 1*(var 2 - var 0))
    ((var 2 + var 0 - var 1)*(var 2 + var 0 - var 1) + var 1*(4*var 2 - var 1)) rfl

theorem growth_stationary (a h b g : Int) :
    growth (a + h) b g - growth a b g = h*(2*(g + a - b) + h) :=
  poly_eq_of_norm (values [a, h, b, g])
    ((var 3 + (var 0 + var 1))*(var 3 + (var 0 + var 1)) + 2*var 2*(var 3 - (var 0 + var 1)) - ((var 3
      + var 0)*(var 3 + var 0) + 2*var 2*(var 3 - var 0)))
    (var 1*(2*(var 3 + var 0 - var 2) + var 1)) rfl

theorem growth_symmetric (b g a : Int) :
    growth (2*(b - g) - a) b g = growth a b g :=
  poly_eq_of_norm (values [b, g, a])
    ((var 1 + (2*(var 0 - var 1) - var 2))*(var 1 + (2*(var 0 - var 1) - var 2)) + 2*var 0*(var 1 -
      (2*(var 0 - var 1) - var 2)))
    ((var 1 + var 2)*(var 1 + var 2) + 2*var 0*(var 1 - var 2)) rfl

theorem growth_secant (a b g h : Int) :
    growth a b g - growth a b h = (g - h)*(g + h + 2*(a + b)) :=
  poly_eq_of_norm (values [a, b, g, h])
    ((var 2 + var 0)*(var 2 + var 0) + 2*var 1*(var 2 - var 0) - ((var 3 + var 0)*(var 3 + var 0) +
      2*var 1*(var 3 - var 0)))
    ((var 2 - var 3)*(var 2 + var 3 + 2*(var 0 + var 1))) rfl

theorem peak_witness (t : Int) :
    growth (3*t) (4*t) t = 0 :=
  poly_eq_of_norm (values [t])
    ((var 0 + (3*var 0))*(var 0 + (3*var 0)) + 2*(4*var 0)*(var 0 - (3*var 0)))
    (0) rfl

theorem peak_factor (a b g : Int) :
    16*growth a b g - (4*g - b)*(4*g + 15*b) = (4*a - 3*b)*(4*a - b*5 + 8*g) :=
  poly_eq_of_norm (values [a, b, g])
    (16*((var 2 + var 0)*(var 2 + var 0) + 2*var 1*(var 2 - var 0)) - (4*var 2 - var 1)*(4*var 2 +
      15*var 1))
    ((4*var 0 - 3*var 1)*(4*var 0 - var 1*5 + 8*var 2)) rfl

theorem stream_companion (a b g : Int) :
    streams a b (2*(a + b) + g) = growth a b g :=
  poly_eq_of_norm (values [a, b, g])
    (((2*(var 0 + var 1) + var 2) - var 0)*((2*(var 0 + var 1) + var 2) - var 0) - 2*var 1*((2*(var 0 +
      var 1) + var 2) + var 0))
    ((var 2 + var 0)*(var 2 + var 0) + 2*var 1*(var 2 - var 0)) rfl

theorem peak_bound {a b g : Int} (hb : 0 < b) (h : growth a b g = 0) : 4*g ≤ b := by
  have e : b*(4*g) ≤ b*b := by
    apply ile_of_sub_nonneg
    have t : b*b-b*(4*g) = sq (g+a-b)-growth a b g :=
      poly_eq_of_norm (values [a,b,g]) (var 1*var 1-var 1*(4*var 2))
        ((var 2+var 0-var 1)*(var 2+var 0-var 1)-
          ((var 2+var 0)*(var 2+var 0)+2*var 1*(var 2-var 0))) rfl
    rw [t, h, Int.sub_eq_add_neg, show -(0:Int) = 0 from rfl, iadd_zero]
    exact isq_nonneg_af _
  rcases ile_total (4*g) b with k|k
  · exact k
  · rw [imul_cancel_ne_zero_af (pos_ne hb) (ile_antisymm e (imul_le_left (pos_nonneg hb) k))]
    exact ile_refl_af _

theorem peak_location {a b g : Int} (h : growth a b g = 0) (e : 4*g = b) :
    4*a = 3*b := by
  rw [growth_defect, e, isub_self, imul_zero, iadd_zero] at h
  have q : g+a = b := by
    match decEq (g+a-b) 0 with
    | isTrue z => exact isub_eq_zero_iff.mp z
    | isFalse z => exact False.elim (pos_ne (isq_pos_of_ne_zero_af z) h)
  have t : 4*a-3*b = 4*(g+a-b)-(4*g-b) :=
    poly_eq_of_norm (values [a,b,g]) (4*var 0-3*var 1) (4*(var 2+var 0-var 1)-(4*var 2-var 1)) rfl
  apply isub_eq_zero_iff.mp
  rw [t, q, e, isub_self, imul_zero, isub_self]

theorem peak_growth {a b g : Int} (hb : 0 < b) (hg : 0 ≤ g) (h : growth a b g = 0)
    (e : 4*a = 3*b) : 4*g = b := by
  have t := peak_factor a b g
  rw [h, imul_zero, e, isub_self, izero_mul] at t
  have r := (isub_eq_zero_iff.mp t).symm
  rw [imul_comm] at r
  have p := ilt_add_nonneg_pos (imul_nonneg_af (a := 4) (by decide) hg)
    (imul_pos_af (a := 15) (by decide) hb)
  exact isub_eq_zero_iff.mp (imul_cancel_ne_zero_af (pos_ne p) (r.trans (imul_zero _).symm))

/-! ## SU(2) irreducibles

n = 2j and m = 2m_z. The Casimir and squared ladder amplitudes below
are in units of ℏ²/4. A coupling has nonnegative integer edge labels
x, y, z with doubled spins x+z, y+z, x+y. -/

def cas (n : Int) := n*(n + 2)

def up (n m : Int) := (n - m)*(n + m + 2)

def down (n m : Int) := (n + m)*(n - m + 2)

def cross (a b j : Int) := cas j - cas a - cas b

theorem casimir_integer (j : Int) :
    cas (2*j) = 4*j*(j + 1) :=
  poly_eq_of_norm (values [j])
    ((2*var 0)*((2*var 0) + 2))
    (4*var 0*(var 0 + 1)) rfl

theorem casimir_half (j : Int) :
    cas (2*j + 1) = 4*j*(j + 2) + 3 :=
  poly_eq_of_norm (values [j])
    ((2*var 0 + 1)*((2*var 0 + 1) + 2))
    (4*var 0*(var 0 + 2) + 3) rfl

theorem weyl_shift (n : Int) :
    cas n + 1 = sq (n + 1) :=
  poly_eq_of_norm (values [n])
    (var 0*(var 0 + 2) + 1)
    ((var 0 + 1)*(var 0 + 1)) rfl

theorem weyl_reflection (n : Int) :
    cas (-n - 2) = cas n :=
  poly_eq_of_norm (values [n])
    ((-var 0 - 2)*((-var 0 - 2) + 2))
    (var 0*(var 0 + 2)) rfl

theorem casimir_spacing (n : Int) :
    cas (n + 2) - cas n = 4*(n + 2) :=
  poly_eq_of_norm (values [n])
    ((var 0 + 2)*((var 0 + 2) + 2) - var 0*(var 0 + 2))
    (4*(var 0 + 2)) rfl

theorem casimir_secant (n m : Int) :
    cas n - cas m = (n - m)*(n + m + 2) :=
  poly_eq_of_norm (values [n, m])
    (var 0*(var 0 + 2) - var 1*(var 1 + 2))
    ((var 0 - var 1)*(var 0 + var 1 + 2)) rfl

theorem raising_norm (n m : Int) :
    up n m = cas n - m*(m + 2) :=
  poly_eq_of_norm (values [n, m])
    ((var 0 - var 1)*(var 0 + var 1 + 2))
    (var 0*(var 0 + 2) - var 1*(var 1 + 2)) rfl

theorem lowering_norm (n m : Int) :
    down n m = cas n - m*(m - 2) :=
  poly_eq_of_norm (values [n, m])
    ((var 0 + var 1)*(var 0 - var 1 + 2))
    (var 0*(var 0 + 2) - var 1*(var 1 - 2)) rfl

theorem spin_commutator (n m : Int) :
    down n m - up n m = 4*m :=
  poly_eq_of_norm (values [n, m])
    ((var 0 + var 1)*(var 0 - var 1 + 2) - (var 0 - var 1)*(var 0 + var 1 + 2))
    (4*var 1) rfl

theorem casimir_split (n m : Int) :
    up n m + down n m + 2*sq m = 2*cas n :=
  poly_eq_of_norm (values [n, m])
    ((var 0 - var 1)*(var 0 + var 1 + 2) + (var 0 + var 1)*(var 0 - var 1 + 2) + 2*(var 1*var 1))
    (2*(var 0*(var 0 + 2))) rfl

theorem highest_weight (n : Int) :
    up n n = 0 :=
  poly_eq_of_norm (values [n])
    ((var 0 - var 0)*(var 0 + var 0 + 2))
    (0) rfl

theorem lowest_weight (n : Int) :
    down n (-n) = 0 :=
  poly_eq_of_norm (values [n])
    ((var 0 + -var 0)*(var 0 - -var 0 + 2))
    (0) rfl

theorem ladder_adjoint (n m : Int) :
    up n m = down n (m + 2) :=
  poly_eq_of_norm (values [n, m])
    ((var 0 - var 1)*(var 0 + var 1 + 2))
    ((var 0 + (var 1 + 2))*(var 0 - (var 1 + 2) + 2)) rfl

theorem time_reversal (n m : Int) :
    up n (-m) = down n m :=
  poly_eq_of_norm (values [n, m])
    ((var 0 - -var 1)*(var 0 + -var 1 + 2))
    ((var 0 + var 1)*(var 0 - var 1 + 2)) rfl

theorem ladder_depth (n k : Int) :
    down n (n - 2*k) = 4*(n - k)*(k + 1) :=
  poly_eq_of_norm (values [n, k])
    ((var 0 + (var 0 - 2*var 1))*(var 0 - (var 0 - 2*var 1) + 2))
    (4*(var 0 - var 1)*(var 1 + 1)) rfl

theorem two_step_up (n m : Int) :
    up n m*up n (m + 2) = (n - m)*(n - m - 2)*(n + m + 2)*(n + m + 4) :=
  poly_eq_of_norm (values [n, m])
    ((var 0 - var 1)*(var 0 + var 1 + 2)*((var 0 - (var 1 + 2))*(var 0 + (var 1 + 2) + 2)))
    ((var 0 - var 1)*(var 0 - var 1 - 2)*(var 0 + var 1 + 2)*(var 0 + var 1 + 4)) rfl

theorem transverse_uncertainty (n m : Int) :
    sq (cas n - sq m) - 4*sq m = up n m*down n m :=
  poly_eq_of_norm (values [n, m])
    ((var 0*(var 0 + 2) - var 1*var 1)*(var 0*(var 0 + 2) - var 1*var 1) - 4*(var 1*var 1))
    ((var 0 - var 1)*(var 0 + var 1 + 2)*((var 0 + var 1)*(var 0 - var 1 + 2))) rfl

theorem aligned_exchange (a b : Int) :
    cross a b (a + b) = 2*a*b :=
  poly_eq_of_norm (values [a, b])
    ((var 0 + var 1)*((var 0 + var 1) + 2) - var 0*(var 0 + 2) - var 1*(var 1 + 2))
    (2*var 0*var 1) rfl

theorem antialigned_exchange (a b : Int) :
    cross a b (a - b) = -2*b*(a + 2) :=
  poly_eq_of_norm (values [a, b])
    ((var 0 - var 1)*((var 0 - var 1) + 2) - var 0*(var 0 + 2) - var 1*(var 1 + 2))
    (-2*var 1*(var 0 + 2)) rfl

theorem singlet_exchange (a : Int) :
    cross a a 0 = -2*cas a :=
  poly_eq_of_norm (values [a])
    (0*(0 + 2) - var 0*(var 0 + 2) - var 0*(var 0 + 2))
    (-2*(var 0*(var 0 + 2))) rfl

theorem spin_half_parallel (a : Int) :
    cross a 1 (a + 1) = 2*a :=
  poly_eq_of_norm (values [a])
    ((var 0 + 1)*((var 0 + 1) + 2) - var 0*(var 0 + 2) - 1*(1 + 2))
    (2*var 0) rfl

theorem spin_half_opposed (a : Int) :
    cross a 1 (a - 1) = -2*(a + 2) :=
  poly_eq_of_norm (values [a])
    ((var 0 - 1)*((var 0 - 1) + 2) - var 0*(var 0 + 2) - 1*(1 + 2))
    (-2*(var 0 + 2)) rfl

theorem multiplet_splitting (a b j : Int) :
    cross a b (j + 2) - cross a b j = 4*(j + 2) :=
  poly_eq_of_norm (values [a, b, j])
    ((var 2 + 2)*((var 2 + 2) + 2) - var 0*(var 0 + 2) - var 1*(var 1 + 2) - (var 2*(var 2 + 2) - var
      0*(var 0 + 2) - var 1*(var 1 + 2)))
    (4*(var 2 + 2)) rfl

theorem exchange_deficit (a b k : Int) :
    cross a b (a + b - 2*k) = 2*a*b - 4*k*(a + b - k + 1) :=
  poly_eq_of_norm (values [a, b, k])
    ((var 0 + var 1 - 2*var 2)*((var 0 + var 1 - 2*var 2) + 2) - var 0*(var 0 + 2) - var 1*(var 1 + 2))
    (2*var 0*var 1 - 4*var 2*(var 0 + var 1 - var 2 + 1)) rfl

theorem spin_orbit_trace (a : Int) :
    (a + 2)*cross a 1 (a + 1) + a*cross a 1 (a - 1) = 0 :=
  poly_eq_of_norm (values [a])
    ((var 0 + 2)*((var 0 + 1)*((var 0 + 1) + 2) - var 0*(var 0 + 2) - 1*(1 + 2)) + var 0*((var 0 -
      1)*((var 0 - 1) + 2) - var 0*(var 0 + 2) - 1*(1 + 2)))
    (0) rfl

theorem coupled_parity (x z y : Int) :
    x + z + (y + z) + (x + y) = 2*(x + y + z) :=
  poly_eq_of_norm (values [x, z, y])
    (var 0 + var 1 + (var 2 + var 1) + (var 0 + var 2))
    (2*(var 0 + var 2 + var 1)) rfl

theorem coupled_gap (x z y : Int) :
    x + z + (y + z) - (x + y) = 2*z :=
  poly_eq_of_norm (values [x, z, y])
    (var 0 + var 1 + (var 2 + var 1) - (var 0 + var 2))
    (2*var 1) rfl

theorem recover_spin (q b j a : Int) :
    q - b + (q - j) - a = 2*q - (a + b + j) :=
  poly_eq_of_norm (values [q, b, j, a])
    (var 0 - var 1 + (var 0 - var 2) - var 3)
    (2*var 0 - (var 3 + var 1 + var 2)) rfl

theorem recover_gap (q j a b : Int) :
    2*(q - j) - (a + b - j) = 2*q - (a + b + j) :=
  poly_eq_of_norm (values [q, j, a, b])
    (2*(var 0 - var 1) - (var 2 + var 3 - var 1))
    (2*var 0 - (var 2 + var 3 + var 1)) rfl

theorem magnetic_selection (a r b s k : Int) :
    a - 2*r + (b - 2*s) = a + b - 2*k - 2*(r + s - k) :=
  poly_eq_of_norm (values [a, r, b, s, k])
    (var 0 - 2*var 1 + (var 2 - 2*var 3))
    (var 0 + var 2 - 2*var 4 - 2*(var 1 + var 3 - var 4)) rfl

theorem magnetic_reflection (n k : Int) :
    n - 2*(n - k) = -(n - 2*k) :=
  poly_eq_of_norm (values [n, k])
    (var 0 - 2*(var 0 - var 1))
    (-(var 0 - 2*var 1)) rfl

def Couples (a b j : Int) : Prop :=
  ∃ x y z : Int, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ a = x+z ∧ b = y+z ∧ j = x+y

theorem parity_rule {a b j : Int} (h : Couples a b j) : ∃ n : Int, a+b+j = 2*n := by
  rcases h with ⟨x, y, z, _, _, _, rfl, rfl, rfl⟩
  exact ⟨x+y+z, coupled_parity _ _ _⟩

theorem exchange_symmetry {a b j : Int} (h : Couples a b j) : Couples b a j := by
  rcases h with ⟨x, y, z, hx, hy, hz, rfl, rfl, rfl⟩
  exact ⟨y, x, z, hy, hx, hz, rfl, rfl, iadd_comm x y⟩

theorem recoupling {a b j : Int} (h : Couples a b j) : Couples b j a := by
  rcases h with ⟨x, y, z, hx, hy, hz, rfl, rfl, rfl⟩
  exact ⟨z, x, y, hz, hx, hy, iadd_comm y z, rfl, iadd_comm x z⟩

theorem triangle_upper {a b j : Int} (h : Couples a b j) : j ≤ a+b := by
  rcases h with ⟨x, y, z, _, _, hz, rfl, rfl, rfl⟩
  apply ile_of_sub_nonneg
  rw [coupled_gap, itwo_mul]
  exact ile_add_nonneg hz hz

theorem triangle_rule {a b j : Int} (h : Couples a b j) :
    j ≤ a+b ∧ a ≤ b+j ∧ b ≤ j+a :=
  ⟨triangle_upper h, triangle_upper (recoupling h), triangle_upper (recoupling (recoupling h))⟩

theorem forbidden_parity {a b j : Int} (h : ¬ ∃ q : Int, a+b+j = 2*q) : ¬ Couples a b j :=
  fun c => h (parity_rule c)

theorem top_coupling {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : Couples a b (a+b) :=
  ⟨a, b, 0, ha, hb, ile_refl_af _, (iadd_zero _).symm, (iadd_zero _).symm, rfl⟩

theorem singlet_exists {a : Int} (ha : 0 ≤ a) : Couples a a 0 := by
  have h := recoupling (top_coupling (ile_refl_af 0) ha)
  rw [izero_add] at h
  exact h

theorem singlet_match {a b : Int} (h : Couples a b 0) : a = b := by
  obtain ⟨_, x, y⟩ := triangle_rule h
  rw [iadd_zero] at x
  rw [izero_add] at y
  exact ile_antisymm x y

theorem irrep_range {a b j : Int} (h : Couples a b j) :
    ∃ k : Int, 0 ≤ k ∧ k ≤ a ∧ k ≤ b ∧ j = a+b-2*k := by
  rcases h with ⟨x, y, z, hx, hy, hz, rfl, rfl, rfl⟩
  have f : ∀ u : Int, 0 ≤ u → z ≤ u+z := by
    intro u hu
    have t := iadd_le_iadd_af hu (ile_refl_af z)
    rw [izero_add] at t
    exact t
  refine ⟨z, hz, f x hx, f y hy, ?_⟩
  exact poly_eq_of_norm (values [x,y,z]) (var 0+var 1)
    (var 0+var 2+(var 1+var 2)-2*var 2) rfl

theorem irrep_construct {a b k : Int} (hk : 0 ≤ k) (ha : k ≤ a) (hb : k ≤ b) :
    Couples a b (a+b-2*k) := by
  refine ⟨a-k, b-k, k, isub_nonneg_of_le ha, isub_nonneg_of_le hb, hk, ?_, ?_, ?_⟩
  · rw [Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero]
  · rw [Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero]
  · exact poly_eq_of_norm (values [a,b,k]) (var 0+var 1-2*var 2) (var 0-var 2+(var 1-var 2)) rfl

theorem ladder_nonnegative {n m : Int} (lo : 0 ≤ n+m) (hi : m ≤ n) :
    0 ≤ up n m ∧ 0 ≤ down n m := by
  have h := isub_nonneg_of_le hi
  exact ⟨imul_nonneg_af h (ile_add_nonneg lo (by decide)), imul_nonneg_af lo (ile_add_nonneg h (by decide))⟩

theorem selection_iff (a b j : Int) :
    Couples a b j ↔ (j ≤ a+b ∧ a ≤ b+j ∧ b ≤ j+a) ∧ ∃ q : Int, a+b+j = 2*q := by
  constructor
  · exact fun h => ⟨triangle_rule h, parity_rule h⟩
  · rintro ⟨⟨hj, ha, hb⟩, q, e⟩
    have rotate : ∀ u v w : Int, u+v+w = 2*q → v+w+u = 2*q := by
      intro u v w h
      rw [iadd_comm _ u, ← iadd_assoc, h]
    have f := rotate _ _ _ e
    have g := rotate _ _ _ f
    have gap : ∀ u v w : Int, u+v+w = 2*q → w ≤ u+v → 0 ≤ q-w := by
      intro u v w h t
      have r := recover_gap q w u v
      rw [h, isub_self] at r
      have s := isub_eq_zero_iff.mp r
      rcases ile_total 0 (q-w) with z | z
      · exact z
      · have l := imul_le_left (c := 2) (by decide) z
        rw [s, imul_zero] at l
        have p := ile_antisymm l (isub_nonneg_of_le t)
        rw [imul_cancel_ne_zero_af (k := 2) (by decide) ((s.trans p).trans (imul_zero _).symm)]
        exact ile_refl_af _
    have side : ∀ u v w : Int, u+v+w = 2*q → u = q-v+(q-w) := by
      intro u v w h
      have r := recover_spin q v w u
      rw [h, isub_self] at r
      exact (isub_eq_zero_iff.mp r).symm
    refine ⟨q-b, q-a, q-j, gap _ _ _ g hb, gap _ _ _ f ha, gap _ _ _ e hj, side _ _ _ e, ?_, ?_⟩
    · rw [iadd_comm (q-a)]
      exact side _ _ _ f
    · rw [iadd_comm (q-b)]
      exact side _ _ _ g

/-! ## Clebsch–Gordan sums over n, n−2, …, n−2b

The two telescoping primitives give the total number of states and the
trace of the coupled Casimir, including multiplicity 2j+1. -/

def ladderSum (f : Int → Int) (n : Int) : Nat → Int
  | 0 => 0
  | k+1 => ladderSum f n k + f (n-2*Int.ofNat k)

def primitive (n : Int) := sq (sq (n + 2)) - 4*sq (n + 2)

theorem dimension_step (k n : Int) :
    k*(n - k + 2) + (n - 2*k + 1) = (k + 1)*(n - (k + 1) + 2) :=
  poly_eq_of_norm (values [k, n])
    (var 0*(var 1 - var 0 + 2) + (var 1 - 2*var 0 + 1))
    ((var 0 + 1)*(var 1 - (var 0 + 1) + 2)) rfl

theorem dimension_product (b a : Int) :
    (b + 1)*(a + b - (b + 1) + 2) = (a + 1)*(b + 1) :=
  poly_eq_of_norm (values [b, a])
    ((var 0 + 1)*(var 1 + var 0 - (var 0 + 1) + 2))
    ((var 1 + 1)*(var 0 + 1)) rfl

theorem casimir_step (n : Int) :
    primitive n - primitive (n - 2) = 8*((n + 1)*cas n) :=
  poly_eq_of_norm (values [n])
    (((var 0 + 2)*(var 0 + 2))*((var 0 + 2)*(var 0 + 2)) - 4*((var 0 + 2)*(var 0 + 2)) - ((((var 0 - 2)
      + 2)*((var 0 - 2) + 2))*(((var 0 - 2) + 2)*((var 0 - 2) + 2)) - 4*(((var 0 - 2) + 2)*((var 0 - 2)
      + 2))))
    (8*((var 0 + 1)*(var 0*(var 0 + 2)))) rfl

theorem trace_product (a b : Int) :
    primitive (a + b) - primitive (a - b - 2) = 8*((a + 1)*(b + 1)*(cas a + cas b)) :=
  poly_eq_of_norm (values [a, b])
    ((((var 0 + var 1) + 2)*((var 0 + var 1) + 2))*(((var 0 + var 1) + 2)*((var 0 + var 1) + 2)) -
      4*(((var 0 + var 1) + 2)*((var 0 + var 1) + 2)) - ((((var 0 - var 1 - 2) + 2)*((var 0 - var 1 -
      2) + 2))*(((var 0 - var 1 - 2) + 2)*((var 0 - var 1 - 2) + 2)) - 4*(((var 0 - var 1 - 2) +
      2)*((var 0 - var 1 - 2) + 2))))
    (8*((var 0 + 1)*(var 1 + 1)*(var 0*(var 0 + 2) + var 1*(var 1 + 2)))) rfl

theorem dimension_sum (n : Int) (k : Nat) :
    ladderSum (fun j => j+1) n k = Int.ofNat k*(n-Int.ofNat k+2) := by
  induction k with
  | zero => exact (izero_mul _).symm
  | succ k ih =>
    unfold ladderSum
    rw [ih]
    exact dimension_step _ _

theorem tensor_dimension (a : Int) (b : Nat) :
    ladderSum (fun j => j+1) (a+Int.ofNat b) (b+1) = (a+1)*(Int.ofNat b+1) := by
  rw [dimension_sum]
  exact dimension_product (Int.ofNat b) a

theorem casimir_telescope (n : Int) (k : Nat) :
    8*ladderSum (fun j => (j+1)*cas j) n k = primitive n - primitive (n-2*Int.ofNat k) := by
  induction k with
  | zero =>
    change 8*(0:Int) = primitive n - primitive (n-2*0)
    rw [imul_zero, imul_zero, Int.sub_eq_add_neg, Int.sub_eq_add_neg, show -(0:Int) = 0 from rfl,
        iadd_zero, iadd_neg_right]
  | succ k ih =>
    have d : n-2*(Int.ofNat k+1) = n-2*Int.ofNat k-2 :=
      poly_eq_of_norm (values [n, Int.ofNat k]) (var 0-2*(var 1+1)) (var 0-2*var 1-2) rfl
    change 8*(ladderSum (fun j => (j+1)*cas j) n k +
      (n-2*Int.ofNat k+1)*cas (n-2*Int.ofNat k)) = primitive n - primitive (n-2*(Int.ofNat k+1))
    rw [imul_add, ih, ← casimir_step, d]
    exact poly_eq_of_norm (values [primitive n, primitive (n-2*Int.ofNat k), primitive (n-2*Int.ofNat k-2)])
      (var 0-var 1+(var 1-var 2)) (var 0-var 2) rfl

theorem casimir_trace (a : Int) (b : Nat) :
    ladderSum (fun j => (j+1)*cas j) (a+Int.ofNat b) (b+1) =
      (a+1)*(Int.ofNat b+1)*(cas a+cas (Int.ofNat b)) := by
  apply imul_cancel_ne_zero_af (k := 8) (by decide)
  rw [casimir_telescope, ← trace_product]
  have e : a+Int.ofNat b-2*Int.ofNat (b+1) = a-Int.ofNat b-2 :=
    poly_eq_of_norm (values [a, Int.ofNat b]) (var 0+var 1-2*(var 1+1)) (var 0-var 1-2) rfl
  rw [e]

end ExactCert6.Plasma
