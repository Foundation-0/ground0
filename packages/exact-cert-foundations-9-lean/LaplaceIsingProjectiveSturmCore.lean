-- SPDX-License-Identifier: Apache-2.0
import MixedPrecisionBitnetQloraCore

/-!
# Projective incidence, spin transfer, Jacobi chains and causal transforms

Coordinates, weights and transform variables are integers. Homogeneous coordinates
allow rational input without division. Incidence identities continue to hold at
degeneracies, where a zero triple need not represent a projective point.
-/

namespace ExactCert9.Projective

open PExpr

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-! ## Joins, meets and perspective triangles -/

structure Triple where
  x : Int
  y : Int
  z : Int

private theorem Triple.equal {p q : Triple}
    (hx : p.x = q.x) (hy : p.y = q.y) (hz : p.z = q.z) : p = q := by
  cases p
  cases q
  cases hx
  cases hy
  cases hz
  rfl

def pair (u v : Triple) := u.x*v.x + u.y*v.y + u.z*v.z

def meet (u v : Triple) :=
  Triple.mk (u.y*v.z - u.z*v.y) (u.z*v.x - u.x*v.z) (u.x*v.y - u.y*v.x)

def det (u v w : Triple) := pair u (meet v w)

def scaled (a : Int) (u : Triple) := Triple.mk (a*u.x) (a*u.y) (a*u.z)

def linear (a : Int) (u : Triple) (b : Int) (v : Triple) :=
  Triple.mk (a*u.x + b*v.x) (a*u.y + b*v.y) (a*u.z + b*v.z)

theorem pair_duality (u v : Triple) :
    pair u v = pair v u :=
  poly_eq_of_norm (values [u.x, u.y, u.z, v.x, v.y, v.z])
    (var 0*var 3 + var 1*var 4 + var 2*var 5)
    (var 3*var 0 + var 4*var 1 + var 5*var 2) rfl

theorem incidence_left (u v : Triple) :
    pair u (meet u v) = 0 :=
  poly_eq_of_norm (values [u.x, u.y, u.z, v.x, v.y, v.z])
    (var 0*(var 1*var 5 - var 2*var 4) + var 1*(var 2*var 3 - var 0*var 5) + var 2*(var 0*var 4 - var
      1*var 3))
    0 rfl

theorem incidence_right (u v : Triple) :
    pair v (meet u v) = 0 :=
  poly_eq_of_norm (values [u.x, u.y, u.z, v.x, v.y, v.z])
    (var 3*(var 1*var 5 - var 2*var 4) + var 4*(var 2*var 3 - var 0*var 5) + var 5*(var 0*var 4 - var
      1*var 3))
    0 rfl

theorem meet_reversed (u v : Triple) :
    meet v u = Triple.mk (-(meet u v).x) (-(meet u v).y) (-(meet u v).z) := by
  apply Triple.equal
  · exact
      poly_eq_of_norm (values [u.x, u.y, u.z, v.x, v.y, v.z])
        (var 4*var 2 - var 5*var 1)
        (-(var 1*var 5 - var 2*var 4)) rfl
  · exact
      poly_eq_of_norm (values [u.x, u.y, u.z, v.x, v.y, v.z])
        (var 5*var 0 - var 3*var 2)
        (-(var 2*var 3 - var 0*var 5)) rfl
  · exact
      poly_eq_of_norm (values [u.x, u.y, u.z, v.x, v.y, v.z])
        (var 3*var 1 - var 4*var 0)
        (-(var 0*var 4 - var 1*var 3)) rfl

theorem det_cyclic (u v w : Triple) :
    det u v w = det v w u :=
  poly_eq_of_norm (values [u.x, u.y, u.z, v.x, v.y, v.z, w.x, w.y, w.z])
    (var 0*(var 4*var 8 - var 5*var 7) + var 1*(var 5*var 6 - var 3*var 8) + var 2*(var 3*var 7 - var
      4*var 6))
    (var 3*(var 7*var 2 - var 8*var 1) + var 4*(var 8*var 0 - var 6*var 2) + var 5*(var 6*var 1 - var
      7*var 0)) rfl

theorem det_swap (u v w : Triple) :
    det u v w = -det v u w :=
  poly_eq_of_norm (values [u.x, u.y, u.z, v.x, v.y, v.z, w.x, w.y, w.z])
    (var 0*(var 4*var 8 - var 5*var 7) + var 1*(var 5*var 6 - var 3*var 8) + var 2*(var 3*var 7 - var
      4*var 6))
    (-(var 3*(var 1*var 8 - var 2*var 7) + var 4*(var 2*var 6 - var 0*var 8) + var 5*(var 0*var 7 - var
      1*var 6))) rfl

theorem det_linear (a b : Int) (u v w t : Triple) :
    det (linear a u b v) w t = a*det u w t + b*det v w t :=
  poly_eq_of_norm (values [a, b, u.x, u.y, u.z, v.x, v.y, v.z, w.x, w.y, w.z, t.x, t.y, t.z])
    ((var 0*var 2 + var 1*var 5)*(var 9*var 13 - var 10*var 12) + (var 0*var 3 + var 1*var 6)*(var
      10*var 11 - var 8*var 13) + (var 0*var 4 + var 1*var 7)*(var 8*var 12 - var 9*var 11))
    (var 0*(var 2*(var 9*var 13 - var 10*var 12) + var 3*(var 10*var 11 - var 8*var 13) + var 4*(var
      8*var 12 - var 9*var 11)) + var 1*(var 5*(var 9*var 13 - var 10*var 12) + var 6*(var 10*var 11 -
      var 8*var 13) + var 7*(var 8*var 12 - var 9*var 11))) rfl

theorem join_member (a b : Int) (u v : Triple) :
    det (linear a u b v) u v = 0 :=
  poly_eq_of_norm (values [a, b, u.x, u.y, u.z, v.x, v.y, v.z])
    ((var 0*var 2 + var 1*var 5)*(var 3*var 7 - var 4*var 6) + (var 0*var 3 + var 1*var 6)*(var 4*var 5
      - var 2*var 7) + (var 0*var 4 + var 1*var 7)*(var 2*var 6 - var 3*var 5))
    0 rfl

theorem join_replacement (a b : Int) (u v w : Triple) :
    det (linear a u b v) v w = a*det u v w :=
  poly_eq_of_norm (values [a, b, u.x, u.y, u.z, v.x, v.y, v.z, w.x, w.y, w.z])
    ((var 0*var 2 + var 1*var 5)*(var 6*var 10 - var 7*var 9) + (var 0*var 3 + var 1*var 6)*(var 7*var 8
      - var 5*var 10) + (var 0*var 4 + var 1*var 7)*(var 5*var 9 - var 6*var 8))
    (var 0*(var 2*(var 6*var 10 - var 7*var 9) + var 3*(var 7*var 8 - var 5*var 10) + var 4*(var 5*var 9
      - var 6*var 8))) rfl

theorem meet_join (u v w : Triple) :
    meet u (meet v w) = linear (pair u w) v (-pair u v) w := by
  apply Triple.equal
  · exact
      poly_eq_of_norm (values [u.x, u.y, u.z, v.x, v.y, v.z, w.x, w.y, w.z])
        (var 1*(var 3*var 7 - var 4*var 6) - var 2*(var 5*var 6 - var 3*var 8))
        ((var 0*var 6 + var 1*var 7 + var 2*var 8)*var 3 + -(var 0*var 3 + var 1*var 4 + var 2*var
          5)*var 6) rfl
  · exact
      poly_eq_of_norm (values [u.x, u.y, u.z, v.x, v.y, v.z, w.x, w.y, w.z])
        (var 2*(var 4*var 8 - var 5*var 7) - var 0*(var 3*var 7 - var 4*var 6))
        ((var 0*var 6 + var 1*var 7 + var 2*var 8)*var 4 + -(var 0*var 3 + var 1*var 4 + var 2*var
          5)*var 7) rfl
  · exact
      poly_eq_of_norm (values [u.x, u.y, u.z, v.x, v.y, v.z, w.x, w.y, w.z])
        (var 0*(var 5*var 6 - var 3*var 8) - var 1*(var 4*var 8 - var 5*var 7))
        ((var 0*var 6 + var 1*var 7 + var 2*var 8)*var 5 + -(var 0*var 3 + var 1*var 4 + var 2*var
          5)*var 8) rfl

theorem meet_pencil (u v w : Triple) :
    meet (meet u v) (meet u w) = scaled (det u v w) u := by
  apply Triple.equal
  · exact
      poly_eq_of_norm (values [u.x, u.y, u.z, v.x, v.y, v.z, w.x, w.y, w.z])
        ((var 2*var 3 - var 0*var 5)*(var 0*var 7 - var 1*var 6) - (var 0*var 4 - var 1*var 3)*(var
          2*var 6 - var 0*var 8))
        ((var 0*(var 4*var 8 - var 5*var 7) + var 1*(var 5*var 6 - var 3*var 8) + var 2*(var 3*var 7 -
          var 4*var 6))*var 0) rfl
  · exact
      poly_eq_of_norm (values [u.x, u.y, u.z, v.x, v.y, v.z, w.x, w.y, w.z])
        ((var 0*var 4 - var 1*var 3)*(var 1*var 8 - var 2*var 7) - (var 1*var 5 - var 2*var 4)*(var
          0*var 7 - var 1*var 6))
        ((var 0*(var 4*var 8 - var 5*var 7) + var 1*(var 5*var 6 - var 3*var 8) + var 2*(var 3*var 7 -
          var 4*var 6))*var 1) rfl
  · exact
      poly_eq_of_norm (values [u.x, u.y, u.z, v.x, v.y, v.z, w.x, w.y, w.z])
        ((var 1*var 5 - var 2*var 4)*(var 2*var 6 - var 0*var 8) - (var 2*var 3 - var 0*var 5)*(var
          1*var 8 - var 2*var 7))
        ((var 0*(var 4*var 8 - var 5*var 7) + var 1*(var 5*var 6 - var 3*var 8) + var 2*(var 3*var 7 -
          var 4*var 6))*var 2) rfl

theorem lagrange (u v w t : Triple) :
    pair (meet u v) (meet w t) = pair u w*pair v t - pair u t*pair v w :=
  poly_eq_of_norm (values [u.x, u.y, u.z, v.x, v.y, v.z, w.x, w.y, w.z, t.x, t.y, t.z])
    ((var 1*var 5 - var 2*var 4)*(var 7*var 11 - var 8*var 10) + (var 2*var 3 - var 0*var 5)*(var 8*var
      9 - var 6*var 11) + (var 0*var 4 - var 1*var 3)*(var 6*var 10 - var 7*var 9))
    ((var 0*var 6 + var 1*var 7 + var 2*var 8)*(var 3*var 9 + var 4*var 10 + var 5*var 11) - (var 0*var
      9 + var 1*var 10 + var 2*var 11)*(var 3*var 6 + var 4*var 7 + var 5*var 8)) rfl

theorem adjugate_coordinates (u v w t : Triple) :
    pair t (meet v w)*u.x + pair t (meet w u)*v.x + pair t (meet u v)*w.x = det u v w*t.x :=
  poly_eq_of_norm (values [u.x, u.y, u.z, v.x, v.y, v.z, w.x, w.y, w.z, t.x, t.y, t.z])
    ((var 9*(var 4*var 8 - var 5*var 7) + var 10*(var 5*var 6 - var 3*var 8) + var 11*(var 3*var 7 - var
      4*var 6))*var 0 + (var 9*(var 7*var 2 - var 8*var 1) + var 10*(var 8*var 0 - var 6*var 2) + var
      11*(var 6*var 1 - var 7*var 0))*var 3 + (var 9*(var 1*var 5 - var 2*var 4) + var 10*(var 2*var 3 -
      var 0*var 5) + var 11*(var 0*var 4 - var 1*var 3))*var 6)
    ((var 0*(var 4*var 8 - var 5*var 7) + var 1*(var 5*var 6 - var 3*var 8) + var 2*(var 3*var 7 - var
      4*var 6))*var 9) rfl

theorem affine_det (a b c d e f : Int) :
    det (Triple.mk a b 1) (Triple.mk c d 1) (Triple.mk e f 1) = (c - a)*(f - b) - (d - b)*(e - a) :=
  poly_eq_of_norm (values [a, b, c, d, e, f])
    (var 0*(var 3*1 - 1*var 5) + var 1*(1*var 4 - var 2*1) + 1*(var 2*var 5 - var 3*var 4))
    ((var 2 - var 0)*(var 5 - var 1) - (var 3 - var 1)*(var 4 - var 0)) rfl

/-!
For vertices U,V on one triangle and aU+pO,bV+qO on the other,
the corresponding side intersection is q(aU)−p(bV).
-/

def side (p q : Int) (u v : Triple) := linear q u (-p) v

theorem perspective_ray (a p : Int) (u o : Triple) :
    det o u (linear a u p o) = 0 :=
  poly_eq_of_norm (values [a, p, u.x, u.y, u.z, o.x, o.y, o.z])
    (var 5*(var 3*(var 0*var 4 + var 1*var 7) - var 4*(var 0*var 3 + var 1*var 6)) + var 6*(var 4*(var
      0*var 2 + var 1*var 5) - var 2*(var 0*var 4 + var 1*var 7)) + var 7*(var 2*(var 0*var 3 + var
      1*var 6) - var 3*(var 0*var 2 + var 1*var 5)))
    0 rfl

theorem side_base (p q : Int) (u v : Triple) :
    det (side p q u v) u v = 0 :=
  poly_eq_of_norm (values [p, q, u.x, u.y, u.z, v.x, v.y, v.z])
    ((var 1*var 2 + -var 0*var 5)*(var 3*var 7 - var 4*var 6) + (var 1*var 3 + -var 0*var 6)*(var 4*var
      5 - var 2*var 7) + (var 1*var 4 + -var 0*var 7)*(var 2*var 6 - var 3*var 5))
    0 rfl

theorem side_perspective (p q : Int) (u v o : Triple) :
    side p q (linear 1 u p o) (linear 1 v q o) = side p q u v := by
  apply Triple.equal
  · exact
      poly_eq_of_norm (values [p, q, u.x, u.y, u.z, v.x, v.y, v.z, o.x, o.y, o.z])
        (var 1*(1*var 2 + var 0*var 8) + -var 0*(1*var 5 + var 1*var 8))
        (var 1*var 2 + -var 0*var 5) rfl
  · exact
      poly_eq_of_norm (values [p, q, u.x, u.y, u.z, v.x, v.y, v.z, o.x, o.y, o.z])
        (var 1*(1*var 3 + var 0*var 9) + -var 0*(1*var 6 + var 1*var 9))
        (var 1*var 3 + -var 0*var 6) rfl
  · exact
      poly_eq_of_norm (values [p, q, u.x, u.y, u.z, v.x, v.y, v.z, o.x, o.y, o.z])
        (var 1*(1*var 4 + var 0*var 10) + -var 0*(1*var 7 + var 1*var 10))
        (var 1*var 4 + -var 0*var 7) rfl

theorem side_incidence (p q : Int) (u v o : Triple) :
    det (side p q u v) (linear 1 u p o) (linear 1 v q o) = 0 :=
  poly_eq_of_norm (values [p, q, u.x, u.y, u.z, v.x, v.y, v.z, o.x, o.y, o.z])
    ((var 1*var 2 + -var 0*var 5)*((1*var 3 + var 0*var 9)*(1*var 7 + var 1*var 10) - (1*var 4 + var
      0*var 10)*(1*var 6 + var 1*var 9)) + (var 1*var 3 + -var 0*var 6)*((1*var 4 + var 0*var 10)*(1*var
      5 + var 1*var 8) - (1*var 2 + var 0*var 8)*(1*var 7 + var 1*var 10)) + (var 1*var 4 + -var 0*var
      7)*((1*var 2 + var 0*var 8)*(1*var 6 + var 1*var 9) - (1*var 3 + var 0*var 9)*(1*var 5 + var 1*var
      8)))
    0 rfl

theorem axis_dependence (p q r : Int) (u v w : Triple) :
    linear r (side p q u v) p (side q r v w) = scaled (-q) (side r p w u) := by
  apply Triple.equal
  · exact
      poly_eq_of_norm (values [p, q, r, u.x, u.y, u.z, v.x, v.y, v.z, w.x, w.y, w.z])
        (var 2*(var 1*var 3 + -var 0*var 6) + var 0*(var 2*var 6 + -var 1*var 9))
        (-var 1*(var 0*var 9 + -var 2*var 3)) rfl
  · exact
      poly_eq_of_norm (values [p, q, r, u.x, u.y, u.z, v.x, v.y, v.z, w.x, w.y, w.z])
        (var 2*(var 1*var 4 + -var 0*var 7) + var 0*(var 2*var 7 + -var 1*var 10))
        (-var 1*(var 0*var 10 + -var 2*var 4)) rfl
  · exact
      poly_eq_of_norm (values [p, q, r, u.x, u.y, u.z, v.x, v.y, v.z, w.x, w.y, w.z])
        (var 2*(var 1*var 5 + -var 0*var 8) + var 0*(var 2*var 8 + -var 1*var 11))
        (-var 1*(var 0*var 11 + -var 2*var 5)) rfl

theorem desargues (p q r : Int) (u v w : Triple) :
    det (side p q u v) (side q r v w) (side r p w u) = 0 :=
  poly_eq_of_norm (values [p, q, r, u.x, u.y, u.z, v.x, v.y, v.z, w.x, w.y, w.z])
    ((var 1*var 3 + -var 0*var 6)*((var 2*var 7 + -var 1*var 10)*(var 0*var 11 + -var 2*var 5) - (var
      2*var 8 + -var 1*var 11)*(var 0*var 10 + -var 2*var 4)) + (var 1*var 4 + -var 0*var 7)*((var 2*var
      8 + -var 1*var 11)*(var 0*var 9 + -var 2*var 3) - (var 2*var 6 + -var 1*var 9)*(var 0*var 11 +
      -var 2*var 5)) + (var 1*var 5 + -var 0*var 8)*((var 2*var 6 + -var 1*var 9)*(var 0*var 10 + -var
      2*var 4) - (var 2*var 7 + -var 1*var 10)*(var 0*var 9 + -var 2*var 3)))
    0 rfl

/-! ## Binary brackets and projective transformations

A point of the line has homogeneous coordinates (n,d). A matrix acts on these
columns. The two components of a cross ratio pick up the same square factor.
-/

structure Ray where
  n : Int
  d : Int

private theorem Ray.equal {p q : Ray}
    (hn : p.n = q.n) (hd : p.d = q.d) : p = q := by
  cases p
  cases q
  cases hn
  cases hd
  rfl

def br (p q : Ray) := p.n*q.d - p.d*q.n

def dilate (a : Int) (p : Ray) := Ray.mk (a*p.n) (a*p.d)

def mob (a b c d : Int) (p : Ray) := Ray.mk (a*p.n + b*p.d) (c*p.n + d*p.d)

def delta (a b c d : Int) := a*d - b*c

def ratio (p q r s : Ray) := Ray.mk (br p r*br q s) (br p s*br q r)

theorem br_skew (p q : Ray) :
    br p q = -br q p :=
  poly_eq_of_norm (values [p.n, p.d, q.n, q.d])
    (var 0*var 3 - var 1*var 2)
    (-(var 2*var 1 - var 3*var 0)) rfl

theorem br_affine (a b : Int) :
    br (Ray.mk a 1) (Ray.mk b 1) = a - b :=
  poly_eq_of_norm (values [a, b])
    (var 0*1 - 1*var 1)
    (var 0 - var 1) rfl

theorem br_scale (a b : Int) (p q : Ray) :
    br (dilate a p) (dilate b q) = a*b*br p q :=
  poly_eq_of_norm (values [a, b, p.n, p.d, q.n, q.d])
    (var 0*var 2*(var 1*var 5) - var 0*var 3*(var 1*var 4))
    (var 0*var 1*(var 2*var 5 - var 3*var 4)) rfl

theorem br_pencil (p q r : Ray) :
    br p q*r.n + br q r*p.n + br r p*q.n = 0 :=
  poly_eq_of_norm (values [p.n, p.d, q.n, q.d, r.n, r.d])
    ((var 0*var 3 - var 1*var 2)*var 4 + (var 2*var 5 - var 3*var 4)*var 0 + (var 4*var 1 - var 5*var
      0)*var 2)
    0 rfl

theorem plucker (p q r s : Ray) :
    br p q*br r s - br p r*br q s + br p s*br q r = 0 :=
  poly_eq_of_norm (values [p.n, p.d, q.n, q.d, r.n, r.d, s.n, s.d])
    ((var 0*var 3 - var 1*var 2)*(var 4*var 7 - var 5*var 6) - (var 0*var 5 - var 1*var 4)*(var 2*var 7
      - var 3*var 6) + (var 0*var 7 - var 1*var 6)*(var 2*var 5 - var 3*var 4))
    0 rfl

theorem mob_br (a b c d : Int) (p q : Ray) :
    br (mob a b c d p) (mob a b c d q) = delta a b c d*br p q :=
  poly_eq_of_norm (values [a, b, c, d, p.n, p.d, q.n, q.d])
    ((var 0*var 4 + var 1*var 5)*(var 2*var 6 + var 3*var 7) - (var 2*var 4 + var 3*var 5)*(var 0*var 6
      + var 1*var 7))
    ((var 0*var 3 - var 1*var 2)*(var 4*var 7 - var 5*var 6)) rfl

theorem mob_composition (a b c d e f g h : Int) (p : Ray) :
    mob a b c d (mob e f g h p) = mob (a*e + b*g) (a*f + b*h) (c*e + d*g) (c*f + d*h) p := by
  apply Ray.equal
  · exact
      poly_eq_of_norm (values [a, b, c, d, e, f, g, h, p.n, p.d])
        (var 0*(var 4*var 8 + var 5*var 9) + var 1*(var 6*var 8 + var 7*var 9))
        ((var 0*var 4 + var 1*var 6)*var 8 + (var 0*var 5 + var 1*var 7)*var 9) rfl
  · exact
      poly_eq_of_norm (values [a, b, c, d, e, f, g, h, p.n, p.d])
        (var 2*(var 4*var 8 + var 5*var 9) + var 3*(var 6*var 8 + var 7*var 9))
        ((var 2*var 4 + var 3*var 6)*var 8 + (var 2*var 5 + var 3*var 7)*var 9) rfl

theorem mob_det_product (a b c d e f g h : Int) :
    delta (a*e + b*g) (a*f + b*h) (c*e + d*g) (c*f + d*h) = delta a b c d*delta e f g h :=
  poly_eq_of_norm (values [a, b, c, d, e, f, g, h])
    ((var 0*var 4 + var 1*var 6)*(var 2*var 5 + var 3*var 7) - (var 0*var 5 + var 1*var 7)*(var 2*var 4
      + var 3*var 6))
    ((var 0*var 3 - var 1*var 2)*(var 4*var 7 - var 5*var 6)) rfl

theorem mob_inverse (a b c d : Int) (p : Ray) :
    mob d (-b) (-c) a (mob a b c d p) = dilate (delta a b c d) p := by
  apply Ray.equal
  · exact
      poly_eq_of_norm (values [a, b, c, d, p.n, p.d])
        (var 3*(var 0*var 4 + var 1*var 5) + -var 1*(var 2*var 4 + var 3*var 5))
        ((var 0*var 3 - var 1*var 2)*var 4) rfl
  · exact
      poly_eq_of_norm (values [a, b, c, d, p.n, p.d])
        (-var 2*(var 0*var 4 + var 1*var 5) + var 0*(var 2*var 4 + var 3*var 5))
        ((var 0*var 3 - var 1*var 2)*var 5) rfl

theorem mob_identity (p : Ray) :
    mob 1 0 0 1 p = p := by
  apply Ray.equal
  · exact
      poly_eq_of_norm (values [p.n, p.d])
        (1*var 0 + 0*var 1)
        (var 0) rfl
  · exact
      poly_eq_of_norm (values [p.n, p.d])
        (0*var 0 + 1*var 1)
        (var 1) rfl

theorem mob_scalars (k a b c d : Int) (p : Ray) :
    mob (k*a) (k*b) (k*c) (k*d) p = dilate k (mob a b c d p) := by
  apply Ray.equal
  · exact
      poly_eq_of_norm (values [k, a, b, c, d, p.n, p.d])
        (var 0*var 1*var 5 + var 0*var 2*var 6)
        (var 0*(var 1*var 5 + var 2*var 6)) rfl
  · exact
      poly_eq_of_norm (values [k, a, b, c, d, p.n, p.d])
        (var 0*var 3*var 5 + var 0*var 4*var 6)
        (var 0*(var 3*var 5 + var 4*var 6)) rfl

theorem mob_affine_difference (a b c d x y : Int) :
    (a*x + b)*(c*y + d) - (a*y + b)*(c*x + d) = delta a b c d*(x - y) :=
  poly_eq_of_norm (values [a, b, c, d, x, y])
    ((var 0*var 4 + var 1)*(var 2*var 5 + var 3) - (var 0*var 5 + var 1)*(var 2*var 4 + var 3))
    ((var 0*var 3 - var 1*var 2)*(var 4 - var 5)) rfl

theorem ratio_affine (a b c d : Int) :
    ratio (Ray.mk a 1) (Ray.mk b 1) (Ray.mk c 1) (Ray.mk d 1) = Ray.mk ((a - c)*(b - d)) ((a - d)*(b -
      c)) := by
  apply Ray.equal
  · exact
      poly_eq_of_norm (values [a, b, c, d])
        ((var 0*1 - 1*var 2)*(var 1*1 - 1*var 3))
        ((var 0 - var 2)*(var 1 - var 3)) rfl
  · exact
      poly_eq_of_norm (values [a, b, c, d])
        ((var 0*1 - 1*var 3)*(var 1*1 - 1*var 2))
        ((var 0 - var 3)*(var 1 - var 2)) rfl

theorem ratio_origin_unit (x y : Int) :
    ratio (Ray.mk 1 0) (Ray.mk 0 1) (Ray.mk 1 1) (Ray.mk x y) = Ray.mk (-x) (-y) := by
  apply Ray.equal
  · exact
      poly_eq_of_norm (values [x, y])
        ((1*1 - 0*1)*(0*var 1 - 1*var 0))
        (-var 0) rfl
  · exact
      poly_eq_of_norm (values [x, y])
        ((1*var 1 - 0*var 0)*(0*1 - 1*1))
        (-var 1) rfl

theorem ratio_swap (p q r s : Ray) :
    ratio q p r s = Ray.mk (ratio p q r s).d (ratio p q r s).n := by
  apply Ray.equal
  · exact
      poly_eq_of_norm (values [p.n, p.d, q.n, q.d, r.n, r.d, s.n, s.d])
        ((var 2*var 5 - var 3*var 4)*(var 0*var 7 - var 1*var 6))
        ((var 0*var 7 - var 1*var 6)*(var 2*var 5 - var 3*var 4)) rfl
  · exact
      poly_eq_of_norm (values [p.n, p.d, q.n, q.d, r.n, r.d, s.n, s.d])
        ((var 2*var 7 - var 3*var 6)*(var 0*var 5 - var 1*var 4))
        ((var 0*var 5 - var 1*var 4)*(var 2*var 7 - var 3*var 6)) rfl

theorem ratio_exchange_pairs (p q r s : Ray) :
    ratio r s p q = ratio p q r s := by
  apply Ray.equal
  · exact
      poly_eq_of_norm (values [p.n, p.d, q.n, q.d, r.n, r.d, s.n, s.d])
        ((var 4*var 1 - var 5*var 0)*(var 6*var 3 - var 7*var 2))
        ((var 0*var 5 - var 1*var 4)*(var 2*var 7 - var 3*var 6)) rfl
  · exact
      poly_eq_of_norm (values [p.n, p.d, q.n, q.d, r.n, r.d, s.n, s.d])
        ((var 4*var 3 - var 5*var 2)*(var 6*var 1 - var 7*var 0))
        ((var 0*var 7 - var 1*var 6)*(var 2*var 5 - var 3*var 4)) rfl

theorem ratio_complement (p q r s : Ray) :
    ratio p r q s = Ray.mk ((ratio p q r s).n - (ratio p q r s).d) (-(ratio p q r s).d) := by
  apply Ray.equal
  · exact
      poly_eq_of_norm (values [p.n, p.d, q.n, q.d, r.n, r.d, s.n, s.d])
        ((var 0*var 3 - var 1*var 2)*(var 4*var 7 - var 5*var 6))
        ((var 0*var 5 - var 1*var 4)*(var 2*var 7 - var 3*var 6) - (var 0*var 7 - var 1*var 6)*(var
          2*var 5 - var 3*var 4)) rfl
  · exact
      poly_eq_of_norm (values [p.n, p.d, q.n, q.d, r.n, r.d, s.n, s.d])
        ((var 0*var 7 - var 1*var 6)*(var 4*var 3 - var 5*var 2))
        (-((var 0*var 7 - var 1*var 6)*(var 2*var 5 - var 3*var 4))) rfl

theorem ratio_difference (p q r s : Ray) :
    (ratio p q r s).n - (ratio p q r s).d = br p q*br r s :=
  poly_eq_of_norm (values [p.n, p.d, q.n, q.d, r.n, r.d, s.n, s.d])
    ((var 0*var 5 - var 1*var 4)*(var 2*var 7 - var 3*var 6) - (var 0*var 7 - var 1*var 6)*(var 2*var 5
      - var 3*var 4))
    ((var 0*var 3 - var 1*var 2)*(var 4*var 7 - var 5*var 6)) rfl

theorem ratio_rescale (a b c d : Int) (p q r s : Ray) :
    ratio (dilate a p) (dilate b q) (dilate c r) (dilate d s) = dilate (a*b*c*d) (ratio p q r s) := by
  apply Ray.equal
  · exact
      poly_eq_of_norm (values [a, b, c, d, p.n, p.d, q.n, q.d, r.n, r.d, s.n, s.d])
        ((var 0*var 4*(var 2*var 9) - var 0*var 5*(var 2*var 8))*(var 1*var 6*(var 3*var 11) - var 1*var
          7*(var 3*var 10)))
        (var 0*var 1*var 2*var 3*((var 4*var 9 - var 5*var 8)*(var 6*var 11 - var 7*var 10))) rfl
  · exact
      poly_eq_of_norm (values [a, b, c, d, p.n, p.d, q.n, q.d, r.n, r.d, s.n, s.d])
        ((var 0*var 4*(var 3*var 11) - var 0*var 5*(var 3*var 10))*(var 1*var 6*(var 2*var 9) - var
          1*var 7*(var 2*var 8)))
        (var 0*var 1*var 2*var 3*((var 4*var 11 - var 5*var 10)*(var 6*var 9 - var 7*var 8))) rfl

theorem mob_separation {a b c d : Int} (h : delta a b c d ≠ 0) (p q : Ray) :
    br (mob a b c d p) (mob a b c d q) = 0 ↔ br p q = 0 := by
  rw [mob_br]
  constructor
  · intro e
    exact imul_cancel_ne_zero_af h (e.trans (imul_zero _).symm)
  · intro e
    rw [e, imul_zero]

theorem ratio_covariant (a b c d : Int) (p q r s : Ray) :
    ratio (mob a b c d p) (mob a b c d q) (mob a b c d r) (mob a b c d s) =
    dilate (delta a b c d * delta a b c d) (ratio p q r s) := by
  unfold ratio dilate
  rw [mob_br, mob_br, mob_br, mob_br, imul_four_swap (delta a b c d) (br p r),
    imul_four_swap (delta a b c d) (br p s)]

theorem cross_ratio_invariant (a b c d : Int) (p q r s : Ray) :
    br (ratio (mob a b c d p) (mob a b c d q) (mob a b c d r) (mob a b c d s))
      (ratio p q r s) = 0 := by
  rw [ratio_covariant]
  generalize ratio p q r s = t
  unfold br dilate
  change _ * t.n * t.d - _ * t.d * t.n = 0
  rw [imul_assoc _ t.n, imul_assoc _ t.d, imul_comm t.n, isub_self]

theorem ratio_denominator {a b c d : Int} (h : delta a b c d ≠ 0) (p q r s : Ray)
    (hd : (ratio p q r s).d ≠ 0) :
    (ratio (mob a b c d p) (mob a b c d q) (mob a b c d r) (mob a b c d s)).d ≠ 0 := by
  rw [ratio_covariant]
  intro e
  exact hd (imul_cancel_ne_zero_af (pos_ne (isq_pos_of_ne_zero_af h)) (e.trans (imul_zero _).symm))

/-! ## Pappus on two projective coordinate lines

p,q are points on y = 0 and r,s on x = 0. Crossing p with s and q with r
gives the following homogeneous triple, allowing points at infinity.
-/

def axisX (p : Ray) := Triple.mk p.n 0 p.d

def axisY (r : Ray) := Triple.mk 0 r.n r.d

def crossing (p q r s : Ray) :=
  Triple.mk (p.n*q.n*br s r) (r.n*s.n*br q p) (q.n*s.n*p.d*r.d - p.n*r.n*q.d*s.d)

theorem crossing_construction (p q r s : Ray) :
    crossing p q r s = meet (meet (axisX p) (axisY s)) (meet (axisX q) (axisY r)) := by
  apply Triple.equal
  · exact
      poly_eq_of_norm (values [p.n, p.d, q.n, q.d, r.n, r.d, s.n, s.d])
        (var 0*var 2*(var 6*var 5 - var 7*var 4))
        ((var 1*0 - var 0*var 7)*(var 2*var 4 - 0*0) - (var 0*var 6 - 0*0)*(var 3*0 - var 2*var 5)) rfl
  · exact
      poly_eq_of_norm (values [p.n, p.d, q.n, q.d, r.n, r.d, s.n, s.d])
        (var 4*var 6*(var 2*var 1 - var 3*var 0))
        ((var 0*var 6 - 0*0)*(0*var 5 - var 3*var 4) - (0*var 7 - var 1*var 6)*(var 2*var 4 - 0*0)) rfl
  · exact
      poly_eq_of_norm (values [p.n, p.d, q.n, q.d, r.n, r.d, s.n, s.d])
        (var 2*var 6*var 1*var 5 - var 0*var 4*var 3*var 7)
        ((0*var 7 - var 1*var 6)*(var 3*0 - var 2*var 5) - (var 1*0 - var 0*var 7)*(0*var 5 - var 3*var
          4)) rfl

theorem crossing_first (p q r s : Ray) :
    det (crossing p q r s) (axisX p) (axisY s) = 0 :=
  poly_eq_of_norm (values [p.n, p.d, q.n, q.d, r.n, r.d, s.n, s.d])
    (var 0*var 2*(var 6*var 5 - var 7*var 4)*(0*var 7 - var 1*var 6) + var 4*var 6*(var 2*var 1 - var
      3*var 0)*(var 1*0 - var 0*var 7) + (var 2*var 6*var 1*var 5 - var 0*var 4*var 3*var 7)*(var 0*var
      6 - 0*0))
    0 rfl

theorem crossing_second (p q r s : Ray) :
    det (crossing p q r s) (axisX q) (axisY r) = 0 :=
  poly_eq_of_norm (values [p.n, p.d, q.n, q.d, r.n, r.d, s.n, s.d])
    (var 0*var 2*(var 6*var 5 - var 7*var 4)*(0*var 5 - var 3*var 4) + var 4*var 6*(var 2*var 1 - var
      3*var 0)*(var 3*0 - var 2*var 5) + (var 2*var 6*var 1*var 5 - var 0*var 4*var 3*var 7)*(var 2*var
      4 - 0*0))
    0 rfl

theorem pappus (a b c p q r : Ray) :
    det (crossing a b p q) (crossing b c q r) (crossing c a r p) = 0 :=
  poly_eq_of_norm (values [a.n, a.d, b.n, b.d, c.n, c.d, p.n, p.d, q.n, q.d, r.n, r.d])
    (var 0*var 2*(var 8*var 7 - var 9*var 6)*(var 8*var 10*(var 4*var 3 - var 5*var 2)*(var 0*var 6*var
      5*var 11 - var 4*var 10*var 1*var 7) - (var 4*var 10*var 3*var 9 - var 2*var 8*var 5*var 11)*(var
      10*var 6*(var 0*var 5 - var 1*var 4))) + var 6*var 8*(var 2*var 1 - var 3*var 0)*((var 4*var
      10*var 3*var 9 - var 2*var 8*var 5*var 11)*(var 4*var 0*(var 6*var 11 - var 7*var 10)) - var 2*var
      4*(var 10*var 9 - var 11*var 8)*(var 0*var 6*var 5*var 11 - var 4*var 10*var 1*var 7)) + (var
      2*var 8*var 1*var 7 - var 0*var 6*var 3*var 9)*(var 2*var 4*(var 10*var 9 - var 11*var 8)*(var
      10*var 6*(var 0*var 5 - var 1*var 4)) - var 8*var 10*(var 4*var 3 - var 5*var 2)*(var 4*var 0*(var
      6*var 11 - var 7*var 10))))
    0 rfl

theorem crossing_at_infinity (b q : Int) :
    crossing (Ray.mk 1 0) (Ray.mk b 1) (Ray.mk 1 0) (Ray.mk q 1) = Triple.mk (-b) (-q) (-1) := by
  apply Triple.equal
  · exact
      poly_eq_of_norm (values [b, q])
        (1*var 0*(var 1*0 - 1*1))
        (-var 0) rfl
  · exact
      poly_eq_of_norm (values [b, q])
        (1*var 1*(var 0*0 - 1*1))
        (-var 1) rfl
  · exact
      poly_eq_of_norm (values [b, q])
        (var 0*var 1*0*0 - 1*1*1*1)
        (-1) rfl

theorem crossing_finite (a b p q : Int) :
    crossing (Ray.mk a 1) (Ray.mk b 1) (Ray.mk p 1) (Ray.mk q 1) = Triple.mk (a*b*(q - p)) (p*q*(b - a))
      (b*q - a*p) := by
  apply Triple.equal
  · exact
      poly_eq_of_norm (values [a, b, p, q])
        (var 0*var 1*(var 3*1 - 1*var 2))
        (var 0*var 1*(var 3 - var 2)) rfl
  · exact
      poly_eq_of_norm (values [a, b, p, q])
        (var 2*var 3*(var 1*1 - 1*var 0))
        (var 2*var 3*(var 1 - var 0)) rfl
  · exact
      poly_eq_of_norm (values [a, b, p, q])
        (var 1*var 3*1*1 - var 0*var 2*1*1)
        (var 1*var 3 - var 0*var 2) rfl

def project (u v w p : Triple) := Triple.mk (pair u p) (pair v p) (pair w p)

theorem det_project (u v w p q r : Triple) :
    det (project u v w p) (project u v w q) (project u v w r) = det u v w*det p q r :=
  poly_eq_of_norm (values [u.x, u.y, u.z, v.x, v.y, v.z, w.x, w.y, w.z, p.x, p.y, p.z, q.x, q.y, q.z,
    r.x, r.y, r.z])
    ((var 0*var 9 + var 1*var 10 + var 2*var 11)*((var 3*var 12 + var 4*var 13 + var 5*var 14)*(var
      6*var 15 + var 7*var 16 + var 8*var 17) - (var 6*var 12 + var 7*var 13 + var 8*var 14)*(var 3*var
      15 + var 4*var 16 + var 5*var 17)) + (var 3*var 9 + var 4*var 10 + var 5*var 11)*((var 6*var 12 +
      var 7*var 13 + var 8*var 14)*(var 0*var 15 + var 1*var 16 + var 2*var 17) - (var 0*var 12 + var
      1*var 13 + var 2*var 14)*(var 6*var 15 + var 7*var 16 + var 8*var 17)) + (var 6*var 9 + var 7*var
      10 + var 8*var 11)*((var 0*var 12 + var 1*var 13 + var 2*var 14)*(var 3*var 15 + var 4*var 16 +
      var 5*var 17) - (var 3*var 12 + var 4*var 13 + var 5*var 14)*(var 0*var 15 + var 1*var 16 + var
      2*var 17)))
    ((var 0*(var 4*var 8 - var 5*var 7) + var 1*(var 5*var 6 - var 3*var 8) + var 2*(var 3*var 7 - var
      4*var 6))*(var 9*(var 13*var 17 - var 14*var 16) + var 10*(var 14*var 15 - var 12*var 17) + var
      11*(var 12*var 16 - var 13*var 15))) rfl

theorem collinearity_invariant {u v w : Triple} (hu : det u v w ≠ 0) (p q r : Triple) :
    det (project u v w p) (project u v w q) (project u v w r) = 0 ↔ det p q r = 0 := by
  rw [det_project]
  constructor
  · intro e
    exact imul_cancel_ne_zero_af hu (e.trans (imul_zero _).symm)
  · intro e
    rw [e, imul_zero]

theorem projective_pappus (u v w : Triple) (a b c p q r : Ray) :
    det (project u v w (crossing a b p q)) (project u v w (crossing b c q r))
      (project u v w (crossing c a r p)) = 0 := by
  rw [det_project, pappus, imul_zero]

/-! ## Why Pappus forces commutativity

Work in the units of a coordinate skew field. A chord joining the axis
intercepts (x,0) and (0,y) has slope −y x⁻¹ in right coordinates.
Parallelism equates unsigned slopes. With the two first intercepts equal
to 1 the first two crosses lie at infinity. Pappus requires the third
cross to lie there as well.
-/

structure UnitsChart (U : Type) where
  one : U
  times : U → U → U
  inv : U → U
  left : ∀ a, times one a = a
  right : ∀ a, times a one = a
  invOne : inv one = one
  invInv : ∀ a, inv (inv a) = a

variable {U : Type}

def Parallel (g : UnitsChart U) (x y u v : U) :=
  g.times y (g.inv x) = g.times v (g.inv u)

def InfinityPappus (g : UnitsChart U) :=
  ∀ b c d e, Parallel g g.one d b g.one → Parallel g g.one e c g.one → Parallel g b e c d

theorem reciprocal_chord (g : UnitsChart U) (b d : U) :
    Parallel g g.one d b g.one ↔ d = g.inv b := by
  unfold Parallel
  rw [g.invOne, g.right, g.left]

theorem pappus_forces_commutation (g : UnitsChart U) (hp : InfinityPappus g) (a b : U) :
    g.times a b = g.times b a := by
  have h := hp (g.inv b) (g.inv a) b a
    ((reciprocal_chord g _ _).mpr (g.invInv b).symm)
    ((reciprocal_chord g _ _).mpr (g.invInv a).symm)
  unfold Parallel at h
  rw [g.invInv, g.invInv] at h
  exact h

theorem commutation_gives_parallel_cross (g : UnitsChart U)
    (hc : ∀ a b, g.times a b = g.times b a) : InfinityPappus g := by
  intro b c d e hd he
  unfold Parallel
  rw [(reciprocal_chord g _ _).mp hd, (reciprocal_chord g _ _).mp he, hc]

/-! ## Integer quaternion obstruction

Rows act on the left. The first two crosses X and Y are finite.
The third, Z, misses their line. We also invert the three row evaluations
over the integers up to scale, excluding *every* nonzero common row.
-/

structure Quaternion (R : Type) where
  r : R
  i : R
  j : R
  k : R

abbrev Quat := Quaternion Int

private theorem Quat.equal {p q : Quat}
    (hr : p.r = q.r) (hi : p.i = q.i) (hj : p.j = q.j) (hk : p.k = q.k) : p = q := by
  cases p
  cases q
  cases hr
  cases hi
  cases hj
  cases hk
  rfl

def times {R : Type} [Mul R] [Sub R] [Add R] (a b : Quaternion R) :=
  Quaternion.mk
    (a.r*b.r - a.i*b.i - a.j*b.j - a.k*b.k)
    (a.r*b.i + a.i*b.r + a.j*b.k - a.k*b.j)
    (a.r*b.j - a.i*b.k + a.j*b.r + a.k*b.i)
    (a.r*b.k + a.i*b.j - a.j*b.i + a.k*b.r)

def plus {R : Type} [Add R] (a b : Quaternion R) :=
  Quaternion.mk (a.r + b.r) (a.i + b.i) (a.j + b.j) (a.k + b.k)

def magnify (n : Int) (a : Quat) := Quaternion.mk (n*a.r) (n*a.i) (n*a.j) (n*a.k)

def conjugate (a : Quat) := Quaternion.mk a.r (-a.i) (-a.j) (-a.k)

def norm (a : Quat) := a.r*a.r + a.i*a.i + a.j*a.j + a.k*a.k

theorem norm_product (a b : Quat) :
    norm (times a b) = norm a*norm b :=
  poly_eq_of_norm (values [a.r, a.i, a.j, a.k, b.r, b.i, b.j, b.k])
    ((var 0*var 4 - var 1*var 5 - var 2*var 6 - var 3*var 7)*(var 0*var 4 - var 1*var 5 - var 2*var 6 -
      var 3*var 7) + (var 0*var 5 + var 1*var 4 + var 2*var 7 - var 3*var 6)*(var 0*var 5 + var 1*var 4
      + var 2*var 7 - var 3*var 6) + (var 0*var 6 - var 1*var 7 + var 2*var 4 + var 3*var 5)*(var 0*var
      6 - var 1*var 7 + var 2*var 4 + var 3*var 5) + (var 0*var 7 + var 1*var 6 - var 2*var 5 + var
      3*var 4)*(var 0*var 7 + var 1*var 6 - var 2*var 5 + var 3*var 4))
    ((var 0*var 0 + var 1*var 1 + var 2*var 2 + var 3*var 3)*(var 4*var 4 + var 5*var 5 + var 6*var 6 +
      var 7*var 7)) rfl

theorem conjugate_product (a b : Quat) :
    conjugate (times a b) = times (conjugate b) (conjugate a) := by
  apply Quat.equal
  · exact
      poly_eq_of_norm (values [a.r, a.i, a.j, a.k, b.r, b.i, b.j, b.k])
        (var 0*var 4 - var 1*var 5 - var 2*var 6 - var 3*var 7)
        (var 4*var 0 - -var 5*-var 1 - -var 6*-var 2 - -var 7*-var 3) rfl
  · exact
      poly_eq_of_norm (values [a.r, a.i, a.j, a.k, b.r, b.i, b.j, b.k])
        (-(var 0*var 5 + var 1*var 4 + var 2*var 7 - var 3*var 6))
        (var 4*-var 1 + -var 5*var 0 + -var 6*-var 3 - -var 7*-var 2) rfl
  · exact
      poly_eq_of_norm (values [a.r, a.i, a.j, a.k, b.r, b.i, b.j, b.k])
        (-(var 0*var 6 - var 1*var 7 + var 2*var 4 + var 3*var 5))
        (var 4*-var 2 - -var 5*-var 3 + -var 6*var 0 + -var 7*-var 1) rfl
  · exact
      poly_eq_of_norm (values [a.r, a.i, a.j, a.k, b.r, b.i, b.j, b.k])
        (-(var 0*var 7 + var 1*var 6 - var 2*var 5 + var 3*var 4))
        (var 4*-var 3 + -var 5*-var 2 - -var 6*-var 1 + -var 7*var 0) rfl

theorem conjugate_inverse (a : Quat) :
    times (conjugate a) a = Quaternion.mk (norm a) 0 0 0 := by
  apply Quat.equal
  · exact
      poly_eq_of_norm (values [a.r, a.i, a.j, a.k])
        (var 0*var 0 - -var 1*var 1 - -var 2*var 2 - -var 3*var 3)
        (var 0*var 0 + var 1*var 1 + var 2*var 2 + var 3*var 3) rfl
  · exact
      poly_eq_of_norm (values [a.r, a.i, a.j, a.k])
        (var 0*var 1 + -var 1*var 0 + -var 2*var 3 - -var 3*var 2)
        0 rfl
  · exact
      poly_eq_of_norm (values [a.r, a.i, a.j, a.k])
        (var 0*var 2 - -var 1*var 3 + -var 2*var 0 + -var 3*var 1)
        0 rfl
  · exact
      poly_eq_of_norm (values [a.r, a.i, a.j, a.k])
        (var 0*var 3 + -var 1*var 2 - -var 2*var 1 + -var 3*var 0)
        0 rfl

theorem commutator_scalar (a b : Quat) :
    (times a b).r = (times b a).r :=
  poly_eq_of_norm (values [a.r, a.i, a.j, a.k, b.r, b.i, b.j, b.k])
    (var 0*var 4 - var 1*var 5 - var 2*var 6 - var 3*var 7)
    (var 4*var 0 - var 5*var 1 - var 6*var 2 - var 7*var 3) rfl

def zero : Quat := Quaternion.mk 0 0 0 0
def unit : Quat := Quaternion.mk 1 0 0 0
def qi : Quat := Quaternion.mk 0 1 0 0
def qj : Quat := Quaternion.mk 0 0 1 0

theorem imaginary_skew : times qi qj = magnify (-1) (times qj qi) := rfl

theorem imaginary_noncommutation : times qi qj ≠ times qj qi := by
  intro h
  exact (show (1 : Int) ≠ -1 by decide) (congrArg Quaternion.k h)

abbrev H := Quat × Quat × Quat

def row (l x : H) :=
  plus (plus (times l.1 x.1) (times l.2.1 x.2.1)) (times l.2.2 x.2.2)

def through (l a b c : H) := row l a = zero ∧ row l b = zero ∧ row l c = zero

def ax : H := (unit, zero, zero)
def bx : H := (unit, zero, unit)
def cx : H := (qi, zero, unit)
def ay : H := (zero, unit, zero)
def byPoint : H := (zero, unit, unit)
def cy : H := (zero, qj, unit)
def xCross : H := (unit, unit, unit)
def yCross : H := (qi, qj, unit)
def zCross : H := (⟨1,-1,0,0⟩, ⟨1,0,-1,0⟩, ⟨0,-1,-1,0⟩)

theorem baseline_x : through (zero, unit, zero) ax bx cx := ⟨rfl, rfl, rfl⟩

theorem baseline_y : through (unit, zero, zero) ay byPoint cy := ⟨rfl, rfl, rfl⟩

theorem cross_x_horizontal :
    through (zero, unit, magnify (-1) unit) ax byPoint xCross := ⟨rfl, rfl, rfl⟩

theorem cross_x_vertical :
    through (unit, zero, magnify (-1) unit) bx ay xCross := ⟨rfl, rfl, rfl⟩

theorem cross_y_horizontal :
    through (zero, unit, magnify (-1) qj) ax cy yCross := ⟨rfl, rfl, rfl⟩

theorem cross_y_vertical :
    through (unit, zero, magnify (-1) qi) cx ay yCross := ⟨rfl, rfl, rfl⟩

theorem cross_z_first :
    through (unit, conjugate qj, magnify (-1) unit) bx cy zCross := ⟨rfl, rfl, rfl⟩

theorem cross_z_second :
    through (conjugate qi, unit, magnify (-1) unit) cx byPoint zCross := ⟨rfl, rfl, rfl⟩

def axisTwice : H := (⟨-1,1,-1,-1⟩, ⟨0,-2,0,0⟩, ⟨1,1,1,1⟩)
def residual := plus unit (magnify (-1) qj)

theorem axis_members : row axisTwice xCross = zero ∧ row axisTwice yCross = zero :=
  ⟨rfl, rfl⟩

theorem pappus_residual : row axisTwice zCross = magnify 2 residual := rfl

theorem residual_nonzero : residual ≠ zero := by
  intro h
  exact (show (1 : Int) ≠ 0 by decide) (congrArg Quaternion.r h)

theorem residual_norm : norm (row axisTwice zCross) = 8 := rfl

/-! Multiply each row evaluation by a column of the doubled inverse.
The same quaternion arithmetic also constructs the polynomial certificates.
-/

def unpack {R : Type} [Mul R] [Sub R] [Add R] (u v w x y z : Quaternion R) :=
  plus (plus (times x u) (times y v)) (times z w)

private def evaluateCrosses (u v w : Quaternion PExpr) :=
  let a : Quaternion PExpr := ⟨var 0, var 1, var 2, var 3⟩
  let b : Quaternion PExpr := ⟨var 4, var 5, var 6, var 7⟩
  let c : Quaternion PExpr := ⟨var 8, var 9, var 10, var 11⟩
  let test := fun x y z => plus (plus (times a x) (times b y)) (times c z)
  let x := test ⟨1,0,0,0⟩ ⟨1,0,0,0⟩ ⟨1,0,0,0⟩
  let y := test ⟨0,1,0,0⟩ ⟨0,0,1,0⟩ ⟨1,0,0,0⟩
  let z := test ⟨1,-1,0,0⟩ ⟨1,0,-1,0⟩ ⟨0,-1,-1,0⟩
  unpack u v w x y z

private theorem recover_a (a b c : Quat) :
    unpack ⟨1,0,1,0⟩ ⟨0,-1,0,-1⟩ ⟨0,0,-1,-1⟩
      (row (a,b,c) xCross) (row (a,b,c) yCross) (row (a,b,c) zCross) = magnify 2 a := by
  let env := values [a.r, a.i, a.j, a.k, b.r, b.i, b.j, b.k, c.r, c.i, c.j, c.k]
  let q := evaluateCrosses ⟨1,0,1,0⟩ ⟨0,-1,0,-1⟩ ⟨0,0,-1,-1⟩
  apply Quat.equal
  · exact poly_eq_of_norm env q.r (2*var 0) rfl
  · exact poly_eq_of_norm env q.i (2*var 1) rfl
  · exact poly_eq_of_norm env q.j (2*var 2) rfl
  · exact poly_eq_of_norm env q.k (2*var 3) rfl

private theorem recover_b (a b c : Quat) :
    unpack ⟨1,1,0,0⟩ ⟨0,0,-1,1⟩ ⟨0,-1,0,1⟩
      (row (a,b,c) xCross) (row (a,b,c) yCross) (row (a,b,c) zCross) = magnify 2 b := by
  let env := values [a.r, a.i, a.j, a.k, b.r, b.i, b.j, b.k, c.r, c.i, c.j, c.k]
  let q := evaluateCrosses ⟨1,1,0,0⟩ ⟨0,0,-1,1⟩ ⟨0,-1,0,1⟩
  apply Quat.equal
  · exact poly_eq_of_norm env q.r (2*var 4) rfl
  · exact poly_eq_of_norm env q.i (2*var 5) rfl
  · exact poly_eq_of_norm env q.j (2*var 6) rfl
  · exact poly_eq_of_norm env q.k (2*var 7) rfl

private theorem recover_c (a b c : Quat) :
    unpack ⟨0,-1,-1,0⟩ ⟨0,1,1,0⟩ ⟨0,1,1,0⟩
      (row (a,b,c) xCross) (row (a,b,c) yCross) (row (a,b,c) zCross) = magnify 2 c := by
  let env := values [a.r, a.i, a.j, a.k, b.r, b.i, b.j, b.k, c.r, c.i, c.j, c.k]
  let q := evaluateCrosses ⟨0,-1,-1,0⟩ ⟨0,1,1,0⟩ ⟨0,1,1,0⟩
  apply Quat.equal
  · exact poly_eq_of_norm env q.r (2*var 8) rfl
  · exact poly_eq_of_norm env q.i (2*var 9) rfl
  · exact poly_eq_of_norm env q.j (2*var 10) rfl
  · exact poly_eq_of_norm env q.k (2*var 11) rfl

private theorem recover_zero {n : Int} {a : Quat} (hn : n ≠ 0) (h : zero = magnify n a) :
    a = zero := by
  apply Quat.equal
  · exact imul_cancel_ne_zero_af hn ((congrArg Quaternion.r h.symm).trans (imul_zero n).symm)
  · exact imul_cancel_ne_zero_af hn ((congrArg Quaternion.i h.symm).trans (imul_zero n).symm)
  · exact imul_cancel_ne_zero_af hn ((congrArg Quaternion.j h.symm).trans (imul_zero n).symm)
  · exact imul_cancel_ne_zero_af hn ((congrArg Quaternion.k h.symm).trans (imul_zero n).symm)

theorem quaternion_pappus_obstruction (l : H) (h : through l xCross yCross zCross) :
    l = (zero, zero, zero) := by
  rcases l with ⟨a,b,c⟩
  obtain ⟨hx,hy,hz⟩ := h
  have u := recover_a a b c
  have v := recover_b a b c
  have w := recover_c a b c
  rw [hx, hy, hz] at u v w
  have hn : (2 : Int) ≠ 0 := by decide
  rw [recover_zero hn (a := a) u, recover_zero hn (a := b) v, recover_zero hn (a := c) w]

end ExactCert9.Projective

namespace ExactCert9.Ising

open PExpr

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

/-! ## Zero-field transfer algebra

T(a,b) has diagonal weights a and off-diagonal weights b. Every product
has this form. The two evaluation maps on T are its parity channels.
-/

structure T where
  a : Int
  b : Int

private theorem T.equal {p q : T}
    (ha : p.a = q.a) (hb : p.b = q.b) : p = q := by
  cases p
  cases q
  cases ha
  cases hb
  rfl

def times (m n : T) := T.mk (m.a*n.a + m.b*n.b) (m.a*n.b + m.b*n.a)

def scale (k : Int) (m : T) := T.mk (k*m.a) (k*m.b)

def even (m : T) := m.a + m.b

def odd (m : T) := m.a - m.b

def trace (m : T) := 2*m.a

def twist (m : T) := 2*m.b

def delta (m : T) := m.a*m.a - m.b*m.b

def flip (m : T) := T.mk m.b m.a

def row (m : T) (x y : Int) := m.a*x + m.b*y

theorem row_action (m n : T) (x y : Int) :
    row (times m n) x y = row m (row n x y) (row n y x) :=
  poly_eq_of_norm (values [m.a, m.b, n.a, n.b, x, y])
    ((var 0*var 2 + var 1*var 3)*var 4 + (var 0*var 3 + var 1*var 2)*var 5)
    (var 0*(var 2*var 4 + var 3*var 5) + var 1*(var 2*var 5 + var 3*var 4)) rfl

theorem even_action (m : T) (x : Int) :
    row m x x = even m*x :=
  poly_eq_of_norm (values [m.a, m.b, x])
    (var 0*var 2 + var 1*var 2)
    ((var 0 + var 1)*var 2) rfl

theorem odd_action (m : T) (x : Int) :
    row m x (-x) = odd m*x :=
  poly_eq_of_norm (values [m.a, m.b, x])
    (var 0*var 2 + var 1*-var 2)
    ((var 0 - var 1)*var 2) rfl

theorem even_projection (m : T) (x y : Int) :
    row m x y + row m y x = even m*(x + y) :=
  poly_eq_of_norm (values [m.a, m.b, x, y])
    (var 0*var 2 + var 1*var 3 + (var 0*var 3 + var 1*var 2))
    ((var 0 + var 1)*(var 2 + var 3)) rfl

theorem odd_projection (m : T) (x y : Int) :
    row m x y - row m y x = odd m*(x - y) :=
  poly_eq_of_norm (values [m.a, m.b, x, y])
    (var 0*var 2 + var 1*var 3 - (var 0*var 3 + var 1*var 2))
    ((var 0 - var 1)*(var 2 - var 3)) rfl

theorem commute (m n : T) :
    times m n = times n m := by
  apply T.equal
  · exact
      poly_eq_of_norm (values [m.a, m.b, n.a, n.b])
        (var 0*var 2 + var 1*var 3)
        (var 2*var 0 + var 3*var 1) rfl
  · exact
      poly_eq_of_norm (values [m.a, m.b, n.a, n.b])
        (var 0*var 3 + var 1*var 2)
        (var 2*var 1 + var 3*var 0) rfl

theorem associate (m n p : T) :
    times (times m n) p = times m (times n p) := by
  apply T.equal
  · exact
      poly_eq_of_norm (values [m.a, m.b, n.a, n.b, p.a, p.b])
        ((var 0*var 2 + var 1*var 3)*var 4 + (var 0*var 3 + var 1*var 2)*var 5)
        (var 0*(var 2*var 4 + var 3*var 5) + var 1*(var 2*var 5 + var 3*var 4)) rfl
  · exact
      poly_eq_of_norm (values [m.a, m.b, n.a, n.b, p.a, p.b])
        ((var 0*var 2 + var 1*var 3)*var 5 + (var 0*var 3 + var 1*var 2)*var 4)
        (var 0*(var 2*var 5 + var 3*var 4) + var 1*(var 2*var 4 + var 3*var 5)) rfl

theorem identity (m : T) :
    times m (T.mk 1 0) = m := by
  apply T.equal
  · exact
      poly_eq_of_norm (values [m.a, m.b])
        (var 0*1 + var 1*0)
        (var 0) rfl
  · exact
      poly_eq_of_norm (values [m.a, m.b])
        (var 0*0 + var 1*1)
        (var 1) rfl

theorem spin_flip (m : T) :
    times m (T.mk 0 1) = flip m := by
  apply T.equal
  · exact
      poly_eq_of_norm (values [m.a, m.b])
        (var 0*0 + var 1*1)
        (var 1) rfl
  · exact
      poly_eq_of_norm (values [m.a, m.b])
        (var 0*1 + var 1*0)
        (var 0) rfl

theorem flip_pair (m n : T) :
    times (flip m) (flip n) = times m n := by
  apply T.equal
  · exact
      poly_eq_of_norm (values [m.a, m.b, n.a, n.b])
        (var 1*var 3 + var 0*var 2)
        (var 0*var 2 + var 1*var 3) rfl
  · exact
      poly_eq_of_norm (values [m.a, m.b, n.a, n.b])
        (var 1*var 2 + var 0*var 3)
        (var 0*var 3 + var 1*var 2) rfl

theorem scale_product (x y : Int) (m n : T) :
    times (scale x m) (scale y n) = scale (x*y) (times m n) := by
  apply T.equal
  · exact
      poly_eq_of_norm (values [x, y, m.a, m.b, n.a, n.b])
        (var 0*var 2*(var 1*var 4) + var 0*var 3*(var 1*var 5))
        (var 0*var 1*(var 2*var 4 + var 3*var 5)) rfl
  · exact
      poly_eq_of_norm (values [x, y, m.a, m.b, n.a, n.b])
        (var 0*var 2*(var 1*var 5) + var 0*var 3*(var 1*var 4))
        (var 0*var 1*(var 2*var 5 + var 3*var 4)) rfl

theorem even_product (m n : T) :
    even (times m n) = even m*even n :=
  poly_eq_of_norm (values [m.a, m.b, n.a, n.b])
    (var 0*var 2 + var 1*var 3 + (var 0*var 3 + var 1*var 2))
    ((var 0 + var 1)*(var 2 + var 3)) rfl

theorem odd_product (m n : T) :
    odd (times m n) = odd m*odd n :=
  poly_eq_of_norm (values [m.a, m.b, n.a, n.b])
    (var 0*var 2 + var 1*var 3 - (var 0*var 3 + var 1*var 2))
    ((var 0 - var 1)*(var 2 - var 3)) rfl

theorem trace_spectrum (m : T) :
    trace m = even m + odd m :=
  poly_eq_of_norm (values [m.a, m.b])
    (2*var 0)
    (var 0 + var 1 + (var 0 - var 1)) rfl

theorem twist_spectrum (m : T) :
    twist m = even m - odd m :=
  poly_eq_of_norm (values [m.a, m.b])
    (2*var 1)
    (var 0 + var 1 - (var 0 - var 1)) rfl

theorem det_spectrum (m : T) :
    delta m = even m*odd m :=
  poly_eq_of_norm (values [m.a, m.b])
    (var 0*var 0 - var 1*var 1)
    ((var 0 + var 1)*(var 0 - var 1)) rfl

theorem det_product (m n : T) :
    delta (times m n) = delta m*delta n :=
  poly_eq_of_norm (values [m.a, m.b, n.a, n.b])
    ((var 0*var 2 + var 1*var 3)*(var 0*var 2 + var 1*var 3) - (var 0*var 3 + var 1*var 2)*(var 0*var 3
      + var 1*var 2))
    ((var 0*var 0 - var 1*var 1)*(var 2*var 2 - var 3*var 3)) rfl

theorem inverse_pair (m : T) :
    times m (T.mk m.a (-m.b)) = T.mk (delta m) 0 := by
  apply T.equal
  · exact
      poly_eq_of_norm (values [m.a, m.b])
        (var 0*var 0 + var 1*-var 1)
        (var 0*var 0 - var 1*var 1) rfl
  · exact
      poly_eq_of_norm (values [m.a, m.b])
        (var 0*-var 1 + var 1*var 0)
        0 rfl

theorem trace_square (m : T) :
    trace (times m m) = trace m*trace m - 2*delta m :=
  poly_eq_of_norm (values [m.a, m.b])
    (2*(var 0*var 0 + var 1*var 1))
    (2*var 0*(2*var 0) - 2*(var 0*var 0 - var 1*var 1)) rfl

theorem trace_recurrence (m n : T) :
    trace (times m (times m n)) = trace m*trace (times m n) - delta m*trace n :=
  poly_eq_of_norm (values [m.a, m.b, n.a, n.b])
    (2*(var 0*(var 0*var 2 + var 1*var 3) + var 1*(var 0*var 3 + var 1*var 2)))
    (2*var 0*(2*(var 0*var 2 + var 1*var 3)) - (var 0*var 0 - var 1*var 1)*(2*var 2)) rfl

theorem twist_recurrence (m n : T) :
    twist (times m (times m n)) = trace m*twist (times m n) - delta m*twist n :=
  poly_eq_of_norm (values [m.a, m.b, n.a, n.b])
    (2*(var 0*(var 0*var 3 + var 1*var 2) + var 1*(var 0*var 2 + var 1*var 3)))
    (2*var 0*(2*(var 0*var 3 + var 1*var 2)) - (var 0*var 0 - var 1*var 1)*(2*var 3)) rfl

theorem periodic_splice (m n : T) :
    2*trace (times m n) = trace m*trace n + twist m*twist n :=
  poly_eq_of_norm (values [m.a, m.b, n.a, n.b])
    (2*(2*(var 0*var 2 + var 1*var 3)))
    (2*var 0*(2*var 2) + 2*var 1*(2*var 3)) rfl

theorem antiperiodic_splice (m n : T) :
    2*twist (times m n) = trace m*twist n + twist m*trace n :=
  poly_eq_of_norm (values [m.a, m.b, n.a, n.b])
    (2*(2*(var 0*var 3 + var 1*var 2)))
    (2*var 0*(2*var 3) + 2*var 1*(2*var 2)) rfl

theorem trace_difference (m : T) :
    trace m*trace m - twist m*twist m = 4*delta m :=
  poly_eq_of_norm (values [m.a, m.b])
    (2*var 0*(2*var 0) - 2*var 1*(2*var 1))
    (4*(var 0*var 0 - var 1*var 1)) rfl

theorem channel_gap (m : T) :
    even m - odd m = 2*m.b :=
  poly_eq_of_norm (values [m.a, m.b])
    (var 0 + var 1 - (var 0 - var 1))
    (2*var 1) rfl

theorem spectral_gap_square (m : T) :
    even m*even m - odd m*odd m = 4*m.a*m.b :=
  poly_eq_of_norm (values [m.a, m.b])
    ((var 0 + var 1)*(var 0 + var 1) - (var 0 - var 1)*(var 0 - var 1))
    (4*var 0*var 1) rfl

theorem even_positive {m : T} (ha : 0 < m.a) (hb : 0 < m.b) : 0 < even m :=
  ilt_add_pos_nonneg ha (pos_nonneg hb)

theorem odd_upper {m : T} (hb : 0 < m.b) : odd m < even m := by
  apply lt_of_gap
  rw [channel_gap]
  exact imul_pos_af (by decide) hb

theorem odd_lower {m : T} (ha : 0 < m.a) : -even m < odd m := by
  apply lt_of_gap
  rw [Int.sub_eq_add_neg, ineg_neg, iadd_comm, ← trace_spectrum]
  exact imul_pos_af (show (0 : Int) < 2 by decide) ha

theorem perron_strict {m : T} (ha : 0 < m.a) (hb : 0 < m.b) :
    odd m * odd m < even m * even m := by
  apply lt_of_gap
  rw [spectral_gap_square]
  exact imul_pos_af (imul_pos_af (by decide) ha) hb

theorem positive_transfer {m n : T} (ma : 0 < m.a) (mb : 0 < m.b)
    (na : 0 < n.a) (nb : 0 < n.b) :
    0 < (times m n).a ∧ 0 < (times m n).b :=
  ⟨ilt_add_pos_nonneg (imul_pos_af ma na) (pos_nonneg (imul_pos_af mb nb)),
   ilt_add_pos_nonneg (imul_pos_af ma nb) (pos_nonneg (imul_pos_af mb na))⟩

/-! ## Finite chains, periodic and twisted boundary conditions -/

def pow (x : Int) : Nat → Int
  | 0 => 1
  | n+1 => x * pow x n

def chain (m : T) : Nat → T
  | 0 => ⟨1,0⟩
  | n+1 => times m (chain m n)

def partition (m : T) (n : Nat) := trace (chain m n)
def twisted (m : T) (n : Nat) := twist (chain m n)

theorem chain_one (m : T) : chain m 1 = m := identity m

theorem chain_append (m : T) (r s : Nat) :
    chain m (r+s) = times (chain m r) (chain m s) := by
  induction r with
  | zero =>
    rw [Nat.zero_add, commute]
    exact (identity _).symm
  | succ r ih =>
    rw [Nat.succ_add]
    change times m (chain m (r+s)) = times (times m (chain m r)) (chain m s)
    rw [ih, associate]

theorem chain_scale (m : T) (k : Int) (n : Nat) :
    chain (scale k m) n = scale (pow k n) (chain m n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change times (scale k m) (chain (scale k m) n) = scale (k*pow k n) (times m (chain m n))
    rw [ih, scale_product]

theorem chain_even (m : T) (n : Nat) : even (chain m n) = pow (even m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change even (times m (chain m n)) = even m * pow (even m) n
    rw [even_product, ih]

theorem chain_odd (m : T) (n : Nat) : odd (chain m n) = pow (odd m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change odd (times m (chain m n)) = odd m * pow (odd m) n
    rw [odd_product, ih]

theorem chain_delta (m : T) (n : Nat) : delta (chain m n) = pow (delta m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change delta (times m (chain m n)) = delta m * pow (delta m) n
    rw [det_product, ih]

theorem periodic_partition (m : T) (n : Nat) :
    partition m n = pow (even m) n + pow (odd m) n := by
  unfold partition
  rw [trace_spectrum, chain_even, chain_odd]

theorem twisted_partition (m : T) (n : Nat) :
    twisted m n = pow (even m) n - pow (odd m) n := by
  unfold twisted
  rw [twist_spectrum, chain_even, chain_odd]

theorem boundary_discriminant (m : T) (n : Nat) :
    partition m n * partition m n - twisted m n * twisted m n = 4 * pow (delta m) n := by
  unfold partition twisted
  rw [trace_difference, chain_delta]

theorem partition_recurrence (m : T) (n : Nat) :
    partition m (n+2) = trace m * partition m (n+1) - delta m * partition m n :=
  trace_recurrence m (chain m n)

theorem twisted_recurrence (m : T) (n : Nat) :
    twisted m (n+2) = trace m * twisted m (n+1) - delta m * twisted m n :=
  twist_recurrence m (chain m n)

theorem chain_interior {m : T} (ha : 0 < m.a) (hb : 0 < m.b) (n : Nat) :
    0 < (chain m (n+1)).a ∧ 0 < (chain m (n+1)).b := by
  induction n with
  | zero =>
    rw [chain_one]
    exact ⟨ha, hb⟩
  | succ n ih => exact positive_transfer ha hb ih.1 ih.2

theorem chain_spectral_gap {m : T} (ha : 0 < m.a) (hb : 0 < m.b) (n : Nat) :
    pow (odd m) (n+1) * pow (odd m) (n+1) < pow (even m) (n+1) * pow (even m) (n+1) := by
  rw [← chain_odd, ← chain_even]
  have h := chain_interior ha hb n
  exact perron_strict h.1 h.2

theorem periodic_positive {m : T} (ha : 0 < m.a) (hb : 0 < m.b) (n : Nat) :
    0 < partition m (n+1) :=
  imul_pos_af (show (0 : Int) < 2 by decide) (chain_interior ha hb n).1

theorem twisted_positive {m : T} (ha : 0 < m.a) (hb : 0 < m.b) (n : Nat) :
    0 < twisted m (n+1) :=
  imul_pos_af (show (0 : Int) < 2 by decide) (chain_interior ha hb n).2

theorem periodic_doubling (m : T) (n : Nat) :
    partition m (n+n) = partition m n * partition m n - 2*pow (delta m) n := by
  unfold partition
  rw [chain_append, trace_square, chain_delta]

theorem chain_refinement (m : T) (r s : Nat) :
    chain m (r*s) = chain (chain m r) s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Nat.mul_succ, Nat.add_comm, chain_append, ih]
    rfl

theorem blocking (m : T) (n : Nat) :
    partition (times m m) n = partition m (2*n) := by
  unfold partition
  rw [chain_refinement]
  have h : chain m 2 = times m m := congrArg (times m) (chain_one m)
  rw [h]

theorem wall_suppression (a : Int) :
    even (T.mk a 0) = odd (T.mk a 0) :=
  poly_eq_of_norm (values [a])
    (var 0 + 0)
    (var 0 - 0) rfl

theorem alternate_degeneracy (b : Int) :
    even (T.mk 0 b) = -odd (T.mk 0 b) :=
  poly_eq_of_norm (values [b])
    (0 + var 0)
    (-(0 - var 0)) rfl

theorem infinite_temperature (a : Int) :
    times (T.mk a a) (T.mk a a) = scale (2*a) (T.mk a a) := by
  apply T.equal
  · exact
      poly_eq_of_norm (values [a])
        (var 0*var 0 + var 0*var 0)
        (2*var 0*var 0) rfl
  · exact
      poly_eq_of_norm (values [a])
        (var 0*var 0 + var 0*var 0)
        (2*var 0*var 0) rfl

/-! ## Finite-size error for the dominant channel

Write L = (a+b)² and R = (a−b)². The relative squared error of the
periodic partition approximation is Rⁿ/Lⁿ. A linear lower bound for
the reciprocal leads to an explicit integer threshold, without dividing
by R (which vanishes for equal weights).
-/

def remainder (m : T) (n : Nat) := partition m n - pow (even m) n

theorem periodic_remainder (m : T) (n : Nat) :
    remainder m n = pow (odd m) n := by
  unfold remainder
  rw [periodic_partition, Int.sub_eq_add_neg, iadd_comm (pow (even m) n), iadd_assoc,
    iadd_neg_right, iadd_zero]

private theorem ratio_step (l r k : Int) :
    l*(l+k*(l-r)) - (l+(k+1)*(l-r))*r = (k+1)*sq (l-r) :=
  poly_eq_of_norm (values [l,r,k])
    (var 0*(var 0+var 2*(var 0-var 1)) - (var 0+(var 2+1)*(var 0-var 1))*var 1)
    ((var 2+1)*((var 0-var 1)*(var 0-var 1))) rfl

theorem power_ratio (x y : Int) (n : Nat) :
    (sq x + Int.ofNat n * (sq x - sq y)) * sq (pow y n) ≤ sq x * sq (pow x n) := by
  induction n with
  | zero =>
    change (sq x + 0 * (sq x - sq y)) * sq 1 ≤ sq x * sq 1
    rw [izero_mul, iadd_zero]
    exact ile_refl_af _
  | succ n ih =>
    have h : (sq x + (Int.ofNat n + 1)*(sq x-sq y))*sq y ≤
        sq x * (sq x + Int.ofNat n * (sq x - sq y)) := by
      apply ile_of_sub_nonneg
      rw [ratio_step]
      exact imul_nonneg_af (ile_nonneg_ofNat (n+1)) (isq_nonneg_af _)
    have t := imul_le_right (isq_nonneg_af (pow y n)) h
    rw [imul_assoc (sq x)] at t
    have e := ile_trans_af t (imul_le_left (isq_nonneg_af x) ih)
    have step (z : Int) : sq (pow z (n+1)) = sq z * sq (pow z n) :=
      imul_four_swap z (pow z n) z (pow z n)
    rw [step, step, ← imul_assoc (sq x + _)]
    exact e

theorem normalized_error_bound (m : T) (n : Nat) :
    (sq (even m) + Int.ofNat n * (4*m.a*m.b)) * sq (remainder m n) ≤
      sq (even m) * sq (pow (even m) n) := by
  rw [periodic_remainder, ← spectral_gap_square]
  exact power_ratio _ _ _

theorem normalized_error_threshold {m : T} (ha : 0 < m.a) (hb : 0 < m.b) (k n : Nat)
    (hn : sq (even m) * Int.ofNat k ≤ Int.ofNat n * (4*m.a*m.b)) :
    Int.ofNat k * sq (remainder m n) ≤ sq (pow (even m) n) := by
  have h := iadd_le_iadd_af (isq_nonneg_af (even m)) hn
  rw [izero_add] at h
  have t := ile_trans_af (imul_le_right (isq_nonneg_af (remainder m n)) h)
    (normalized_error_bound m n)
  rw [imul_assoc] at t
  rcases ile_total (Int.ofNat k * sq (remainder m n)) (sq (pow (even m) n)) with e|e
  · exact e
  · have eq := ile_antisymm t (imul_le_left (isq_nonneg_af (even m)) e)
    have c : Int.ofNat k * sq (remainder m n) = sq (pow (even m) n) :=
      imul_cancel_ne_zero_af (pos_ne (isq_pos_of_ne_zero_af (pos_ne (even_positive ha hb)))) eq
    rw [c]
    exact ile_refl_af _

theorem normalized_error_tends_to_zero {m : T} (ha : 0 < m.a) (hb : 0 < m.b) (k : Nat) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      Int.ofNat k * sq (remainder m n) ≤ sq (pow (even m) n) := by
  obtain ⟨N,hN⟩ := (izdiff_le_iff_nonneg _ _).mp
    (imul_nonneg_af (isq_nonneg_af (even m)) (ile_nonneg_ofNat k))
  rw [izero_add] at hN
  change sq (even m) * Int.ofNat k = Int.ofNat N at hN
  refine ⟨N, ?_⟩
  intro n hn
  apply normalized_error_threshold ha hb
  have lift : Int.ofNat N ≤ Int.ofNat n := by
    induction hn with
    | refl => exact ile_refl_af _
    | step n ih =>
      exact ile_trans_af ih ((izdiff_le_iff_nonneg _ _).mpr ⟨1, rfl⟩)
  have gap : (1 : Int) ≤ 4*m.a*m.b :=
    imul_pos_af (imul_pos_af (show (0 : Int) < 4 by decide) ha) hb
  have z := imul_le_left (ile_nonneg_ofNat n) gap
  rw [imul_one] at z
  rw [hN]
  exact ile_trans_af lift z

/-! ## Square-lattice Kramers–Wannier relation

For t = exp(2K) = p/q the dual parameter is (p+q)/(p−q).
Then sinh(2K) is (p²−q²)/(2pq).
-/

def dual (m : T) := T.mk (even m) (odd m)

def sinhNum (m : T) := delta m

def sinhDen (m : T) := 2*m.a*m.b

def critical (m : T) := sinhNum m - sinhDen m

theorem duality_involution (m : T) :
    dual (dual m) = scale 2 m := by
  apply T.equal
  · exact
      poly_eq_of_norm (values [m.a, m.b])
        (var 0 + var 1 + (var 0 - var 1))
        (2*var 0) rfl
  · exact
      poly_eq_of_norm (values [m.a, m.b])
        (var 0 + var 1 - (var 0 - var 1))
        (2*var 1) rfl

theorem dual_scale (m : T) (x : Int) :
    dual (scale x m) = scale x (dual m) := by
  apply T.equal
  · exact
      poly_eq_of_norm (values [m.a, m.b, x])
        (var 2*var 0 + var 2*var 1)
        (var 2*(var 0 + var 1)) rfl
  · exact
      poly_eq_of_norm (values [m.a, m.b, x])
        (var 2*var 0 - var 2*var 1)
        (var 2*(var 0 - var 1)) rfl

theorem dual_sinh_num (m : T) :
    sinhNum (dual m) = 2*sinhDen m :=
  poly_eq_of_norm (values [m.a, m.b])
    ((var 0 + var 1)*(var 0 + var 1) - (var 0 - var 1)*(var 0 - var 1))
    (2*(2*var 0*var 1)) rfl

theorem dual_sinh_den (m : T) :
    sinhDen (dual m) = 2*sinhNum m :=
  poly_eq_of_norm (values [m.a, m.b])
    (2*(var 0 + var 1)*(var 0 - var 1))
    (2*(var 0*var 0 - var 1*var 1)) rfl

theorem dual_product (m : T) :
    sinhNum m*sinhNum (dual m) = sinhDen m*sinhDen (dual m) :=
  poly_eq_of_norm (values [m.a, m.b])
    ((var 0*var 0 - var 1*var 1)*((var 0 + var 1)*(var 0 + var 1) - (var 0 - var 1)*(var 0 - var 1)))
    (2*var 0*var 1*(2*(var 0 + var 1)*(var 0 - var 1))) rfl

theorem dual_fixed_gap (m : T) :
    m.a*(dual m).b - m.b*(dual m).a = critical m :=
  poly_eq_of_norm (values [m.a, m.b])
    (var 0*(var 0 - var 1) - var 1*(var 0 + var 1))
    (var 0*var 0 - var 1*var 1 - 2*var 0*var 1) rfl

theorem dual_deviation (m : T) :
    critical (dual m) = -2*critical m :=
  poly_eq_of_norm (values [m.a, m.b])
    ((var 0 + var 1)*(var 0 + var 1) - (var 0 - var 1)*(var 0 - var 1) - 2*(var 0 + var 1)*(var 0 - var
      1))
    (-2*(var 0*var 0 - var 1*var 1 - 2*var 0*var 1)) rfl

theorem pell_form (m : T) :
    critical m = (m.a - m.b)*(m.a - m.b) - 2*m.b*m.b :=
  poly_eq_of_norm (values [m.a, m.b])
    (var 0*var 0 - var 1*var 1 - 2*var 0*var 1)
    ((var 0 - var 1)*(var 0 - var 1) - 2*var 1*var 1) rfl

theorem dual_order (m n : T) :
    (dual m).a*(dual n).b - (dual n).a*(dual m).b = 2*(n.a*m.b - m.a*n.b) :=
  poly_eq_of_norm (values [m.a, m.b, n.a, n.b])
    ((var 0 + var 1)*(var 2 - var 3) - (var 2 + var 3)*(var 0 - var 1))
    (2*(var 2*var 1 - var 0*var 3)) rfl

theorem self_dual_iff (m : T) :
    m.a * (dual m).b = m.b * (dual m).a ↔ sinhNum m = sinhDen m := by
  constructor
  · intro h
    exact isub_eq_zero_iff.mp ((dual_fixed_gap m).symm.trans (isub_eq_zero_iff.mpr h))
  · intro h
    exact isub_eq_zero_iff.mp ((dual_fixed_gap m).trans (isub_eq_zero_iff.mpr h))

theorem dual_physical {m : T} (hb : 0 < m.b) (hab : m.b < m.a) :
    0 < (dual m).b ∧ (dual m).b < (dual m).a :=
  ⟨gap_pos hab, odd_upper hb⟩

theorem dual_nonsingular {m : T} (ha : 0 < m.a) (hb : 0 < m.b) (hab : m.b < m.a) :
    0 < sinhDen m ∧ 0 < sinhDen (dual m) := by
  rw [dual_sinh_den]
  unfold sinhNum
  rw [det_spectrum]
  exact ⟨imul_pos_af (imul_pos_af (show (0 : Int) < 2 by decide) ha) hb,
    imul_pos_af (by decide) (imul_pos_af (even_positive ha hb) (gap_pos hab))⟩

theorem critical_bracket : critical ⟨12,5⟩ = -1 ∧ critical ⟨29,12⟩ = 1 :=
  ⟨rfl,rfl⟩

end ExactCert9.Ising

namespace ExactCert9.Sturm

open PExpr

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-! ## A finite Jacobi section on sites 0 through n

The off-diagonal a i couples i to i+1. There is no incoming edge at 0.
A vector on the section may be extended arbitrarily. Its last outgoing
flux must vanish for a closed section. The identities before closure
retain the exact boundary term.
-/

abbrev Seq := Nat → Int

def sum : Nat → Seq → Int
  | 0, _ => 0
  | n+1, f => sum n f + f n

def add (u v : Seq) : Seq := fun i => u i + v i
def scale (t : Int) (u : Seq) : Seq := fun i => t * u i
def next (u : Seq) : Seq := fun i => u (i+1)

theorem sum_front (n : Nat) (f : Seq) : sum (n+1) f = f 0 + sum n (next f) := by
  induction n with
  | zero => exact (izero_add _).trans (iadd_zero _).symm
  | succ n ih =>
    change sum (n+1) f + f (n+1) = f 0 + (sum n (next f) + f (n+1))
    rw [ih, iadd_assoc]

theorem sum_add (n : Nat) (f g : Seq) :
    sum n (add f g) = sum n f + sum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sum n (add f g) + (f n + g n) = (sum n f + f n) + (sum n g + g n)
    rw [ih, iadd_four_swap]

theorem sum_scale (n : Nat) (t : Int) (f : Seq) :
    sum n (scale t f) = t * sum n f := by
  induction n with
  | zero => exact (imul_zero _).symm
  | succ n ih =>
    change sum n (scale t f) + t*f n = t * (sum n f + f n)
    rw [ih, imul_add]

theorem sum_congr (n : Nat) {f g : Seq} (h : ∀ i, i < n → f i = g i) :
    sum n f = sum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sum n f + f n = sum n g + g n
    rw [ih (fun i e => h i (Nat.lt_succ_of_lt e)), h n (Nat.lt_succ_self _)]

theorem sum_nonnegative (n : Nat) {f : Seq} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sum n f := by
  induction n with
  | zero => exact ile_refl_af _
  | succ n ih =>
    exact ile_add_nonneg (ih (fun i e => h i (Nat.lt_succ_of_lt e))) (h n (Nat.lt_succ_self _))

theorem sum_mono (n : Nat) {f g : Seq} (h : ∀ i, i < n → f i ≤ g i) :
    sum n f ≤ sum n g := by
  induction n with
  | zero => exact ile_refl_af _
  | succ n ih =>
    exact iadd_le_iadd_af (ih (fun i e => h i (Nat.lt_succ_of_lt e))) (h n (Nat.lt_succ_self _))

def inner (n : Nat) (u v : Seq) := sum (n+1) (fun i => u i*v i)
def norm (n : Nat) (u : Seq) := inner n u u

theorem inner_symm (n : Nat) (u v : Seq) : inner n u v = inner n v u :=
  sum_congr _ (fun _ _ => imul_comm _ _)

theorem inner_scale (n : Nat) (k : Int) (u v : Seq) :
    inner n (scale k u) v = k * inner n u v := by
  unfold inner
  rw [← sum_scale]
  exact sum_congr _ (fun _ _ => imul_assoc _ _ _)

theorem inner_add (n : Nat) (u v w : Seq) :
    inner n (add u v) w = inner n u w + inner n v w := by
  unfold inner
  rw [← sum_add]
  exact sum_congr _ (fun _ _ => iadd_mul _ _ _)

theorem norm_nonnegative (n : Nat) (u : Seq) : 0 ≤ norm n u :=
  sum_nonnegative _ (fun _ _ => isq_nonneg_af _)

theorem norm_positive (n : Nat) {u : Seq} (h : u 0 ≠ 0) : 0 < norm n u := by
  unfold norm inner
  rw [sum_front]
  exact ilt_add_pos_nonneg (isq_pos_of_ne_zero_af h)
    (sum_nonnegative _ (fun _ _ => isq_nonneg_af _))

theorem norm_scale (n : Nat) (k : Int) (u : Seq) :
    norm n (scale k u) = k*k*norm n u := by
  unfold norm
  rw [inner_scale, inner_symm, inner_scale, imul_assoc]

theorem norm_add (n : Nat) (u v : Seq) :
    norm n (add u v) = norm n u + norm n v + 2 * inner n u v := by
  unfold norm
  rw [inner_add, inner_symm n u, inner_symm n v, inner_add, inner_add, inner_symm n v u,
    iadd_comm (inner n u v) (inner n v v), iadd_four_swap, itwo_mul]

def left (a u : Seq) : Seq
  | 0 => 0
  | i+1 => a i * u i

def right (a u : Seq) : Seq := fun i => a i * u (i+1)
def diag (d u : Seq) : Seq := fun i => d i * u i
def jac (d a u : Seq) := add (diag d u) (add (left a u) (right a u))

def Closed (n : Nat) (a u : Seq) := right a u n = 0

def Eigen (n : Nat) (d a : Seq) (t : Int) (u : Seq) :=
  Closed n a u ∧ ∀ i, i ≤ n → jac d a u i = t*u i

theorem zero_endpoint (n : Nat) (a : Seq) {u : Seq} (h : u (n+1) = 0) :
    Closed n a u := by
  unfold Closed right
  rw [h, imul_zero]

theorem cut_edge (n : Nat) {a : Seq} (h : a n = 0) (u : Seq) : Closed n a u := by
  unfold Closed right
  rw [h, izero_mul]

theorem left_adjoint (n : Nat) (a u v : Seq) :
    inner n (left a u) v = sum n (fun i => right a v i * u i) := by
  unfold inner
  rw [sum_front, show left a u 0 = 0 from rfl, izero_mul, izero_add]
  apply sum_congr
  intro i _
  change a i * u i * v (i+1) = a i * v (i+1) * u i
  rw [imul_assoc, imul_comm (u i), ← imul_assoc]

theorem right_boundary (n : Nat) (a u v : Seq) :
    inner n (right a u) v = inner n (left a v) u + right a u n * v n := by
  rw [left_adjoint]
  rfl

theorem diagonal_symm (n : Nat) (d u v : Seq) :
    inner n (diag d u) v = inner n (diag d v) u := by
  apply sum_congr
  intro i _
  change d i*u i*v i = d i*v i*u i
  rw [imul_assoc, imul_comm (u i), ← imul_assoc]

theorem green (n : Nat) (d a u v : Seq) :
    inner n (jac d a u) v + right a v n*u n = inner n (jac d a v) u + right a u n*v n := by
  unfold jac
  rw [inner_add, inner_add, inner_add, inner_add, right_boundary, right_boundary,
    diagonal_symm, ← iadd_assoc (inner n (left a u) v), ← iadd_assoc (inner n (left a v) u),
    iadd_comm (inner n (left a u) v) (inner n (left a v) u)]
  repeat rw [iadd_assoc]
  rw [iadd_comm (right a u n * v n)]

variable {n : Nat} {d a u v : Seq} {t s : Int}

theorem jacobi_symmetry (d : Seq) (hu : Closed n a u) (hv : Closed n a v) :
    inner n (jac d a u) v = inner n u (jac d a v) := by
  have h := green n d a u v
  unfold Closed at hu hv
  rw [hu, hv, izero_mul, izero_mul, iadd_zero, iadd_zero, inner_symm n (jac d a v)] at h
  exact h

theorem eigen_pair (h : Eigen n d a t u) (v : Seq) :
    inner n (jac d a u) v = t * inner n u v := by
  rw [← inner_scale]
  apply sum_congr
  intro i hi
  exact congrArg (· * v i) (h.2 i (Nat.le_of_lt_succ hi))

theorem eigen_balance (hu : Eigen n d a t u) (hv : Eigen n d a s v) :
    t * inner n u v = s * inner n u v := by
  rw [← eigen_pair hu, jacobi_symmetry d hu.1 hv.1, inner_symm, eigen_pair hv, inner_symm]

theorem orthogonal (hu : Eigen n d a t u) (hv : Eigen n d a s v) (ne : t ≠ s) :
    inner n u v = 0 := by
  apply imul_cancel_ne_zero_af (k := t-s) (fun h => ne (isub_eq_zero_iff.mp h))
  rw [isub_mul, eigen_balance hu hv, isub_self, imul_zero]

theorem pythagoras (hu : Eigen n d a t u) (hv : Eigen n d a s v) (ne : t ≠ s) :
    norm n (add u v) = norm n u + norm n v := by
  rw [norm_add, orthogonal hu hv ne, imul_zero, iadd_zero]

theorem eigen_unique (ht : Eigen n d a t u) (hs : Eigen n d a s u) (hz : norm n u ≠ 0) :
    t = s := by
  apply imul_cancel_ne_zero_af hz
  unfold norm
  rw [imul_comm, imul_comm (inner n u u), eigen_balance ht hs]

theorem left_scale (a u : Seq) (k : Int) (i : Nat) :
    left a (scale k u) i = k * left a u i := by
  cases i with
  | zero => exact (imul_zero k).symm
  | succ i =>
    change a i*(k*u i) = k*(a i*u i)
    rw [← imul_assoc, imul_comm (a i), imul_assoc]

theorem jac_scale (d a u : Seq) (k : Int) (i : Nat) :
    jac d a (scale k u) i = k * jac d a u i := by
  change d i*(k*u i) + (left a (scale k u) i + a i*(k*u (i+1))) =
    k*(d i*u i + (left a u i + a i*u (i+1)))
  rw [left_scale, imul_add k, imul_add k, ← imul_assoc (d i), imul_comm (d i) k, imul_assoc k,
      ← imul_assoc (a i), imul_comm (a i) k, imul_assoc k (a i)]

theorem eigen_scale (h : Eigen n d a t u) (k : Int) :
    Eigen n d a t (scale k u) := by
  constructor
  · change a n * (k * u (n+1)) = 0
    rw [← imul_assoc, imul_comm (a n), imul_assoc, show a n * u (n+1) = 0 from h.1, imul_zero]
  · intro i hi
    rw [jac_scale, h.2 i hi, ← imul_assoc, imul_comm k, imul_assoc]
    rfl

theorem jac_shift (d a u : Seq) (k : Int) (i : Nat) :
    jac (fun j => d j + k) a u i = jac d a u i + k*u i := by
  change (d i + k)*u i + _ = d i*u i + (left a u i + right a u i) + k*u i
  rw [iadd_mul, iadd_assoc, iadd_comm (k*u i), ← iadd_assoc]
  rfl

theorem eigen_shift (h : Eigen n d a t u) (k : Int) :
    Eigen n (fun j => d j + k) a (t+k) u := by
  refine ⟨h.1, ?_⟩
  intro i hi
  rw [jac_shift, h.2 i hi, iadd_mul]

/-! ## Rayleigh bounds from edge energies

A radius sequence r bounds the magnitude of each off-diagonal entry a.
Its outgoing weight at site n is zero. The usual row radii add the incoming
and outgoing weights at each site. All quotients use cleared denominators.
-/

def coupling (a x y : Int) := 2*(a*y*x)

def cost (r x y : Int) := r*x*x + r*y*y

theorem aligned_gap (a r x y : Int) :
    2*(cost r x y + coupling a x y) = (r + a)*((x + y)*(x + y)) + (r - a)*((x - y)*(x - y)) :=
  poly_eq_of_norm (values [a, r, x, y])
    (2*(var 1*var 2*var 2 + var 1*var 3*var 3 + 2*(var 0*var 3*var 2)))
    ((var 1 + var 0)*((var 2 + var 3)*(var 2 + var 3)) + (var 1 - var 0)*((var 2 - var 3)*(var 2 - var
      3))) rfl

theorem opposed_gap (a r x y : Int) :
    2*(cost r x y - coupling a x y) = (r - a)*((x + y)*(x + y)) + (r + a)*((x - y)*(x - y)) :=
  poly_eq_of_norm (values [a, r, x, y])
    (2*(var 1*var 2*var 2 + var 1*var 3*var 3 - 2*(var 0*var 3*var 2)))
    ((var 1 - var 0)*((var 2 + var 3)*(var 2 + var 3)) + (var 1 + var 0)*((var 2 - var 3)*(var 2 - var
      3))) rfl

private theorem half_nonnegative {x : Int} (h : 0 ≤ 2*x) : 0 ≤ x := by
  rcases ile_total 0 x with le|le
  · exact le
  · have e := iadd_le_iadd_af (ile_refl_af x) le
    rw [iadd_zero, ← itwo_mul] at e
    exact ile_trans_af h e

theorem edge_lower {a r : Int} (hp : 0 ≤ r+a) (hm : a ≤ r) (x y : Int) :
    0 ≤ cost r x y + coupling a x y := by
  apply half_nonnegative
  rw [aligned_gap]
  exact ile_add_nonneg (imul_nonneg_af hp (isq_nonneg_af _))
    (imul_nonneg_af (isub_nonneg_of_le hm) (isq_nonneg_af _))

theorem edge_upper {a r : Int} (hp : 0 ≤ r+a) (hm : a ≤ r) (x y : Int) :
    coupling a x y ≤ cost r x y := by
  apply ile_of_sub_nonneg
  apply half_nonnegative
  rw [opposed_gap]
  exact ile_add_nonneg (imul_nonneg_af (isub_nonneg_of_le hm) (isq_nonneg_af _))
    (imul_nonneg_af hp (isq_nonneg_af _))

def energy (n : Nat) (d a u : Seq) := inner n (jac d a u) u
def potential (n : Nat) (d u : Seq) := inner n (diag d u) u
def exchange (n : Nat) (a u : Seq) := sum n (fun i => coupling (a i) (u i) (u (i+1)))
def ledger (n : Nat) (r u : Seq) := sum n (fun i => cost (r i) (u i) (u (i+1)))

def prev (r : Seq) : Seq
  | 0 => 0
  | i+1 => r i

def radius (r : Seq) := add r (prev r)

def Majorant (n : Nat) (a r : Seq) :=
  r n = 0 ∧ ∀ i, i < n → 0 ≤ r i + a i ∧ a i ≤ r i

theorem energy_split (d : Seq) (h : Closed n a u) :
    energy n d a u = potential n d u + exchange n a u := by
  unfold energy jac potential
  unfold Closed at h
  rw [inner_add, inner_add, right_boundary, h, izero_mul, iadd_zero, ← itwo_mul, left_adjoint]
  unfold exchange
  rw [← sum_scale]
  rfl

theorem potential_add (n : Nat) (d f u : Seq) :
    potential n (add d f) u = potential n d u + potential n f u := by
  unfold potential inner
  rw [← sum_add]
  apply sum_congr
  intro i _
  change (d i + f i)*u i*u i = d i*u i*u i + f i*u i*u i
  rw [iadd_mul, iadd_mul]

theorem constant_potential (n : Nat) (x : Int) (u : Seq) :
    potential n (fun _ => x) u = x*norm n u :=
  inner_scale n x u u

theorem potential_mono (u : Seq) {f g : Seq} (h : ∀ i, i ≤ n → f i ≤ g i) :
    potential n f u ≤ potential n g u := by
  apply sum_mono
  intro i hi
  change f i*u i*u i ≤ g i*u i*u i
  rw [imul_assoc, imul_assoc]
  exact imul_le_right (isq_nonneg_af _) (h i (Nat.le_of_lt_succ hi))

variable {r : Seq}

theorem radius_incoming (n : Nat) (r u : Seq) :
    potential n (prev r) u = sum n (fun i => r i*u (i+1)*u (i+1)) := by
  unfold potential inner
  rw [sum_front, show diag (prev r) u 0 = 0 from izero_mul _, izero_mul, izero_add]
  rfl

theorem radius_outgoing (u : Seq) (h : r n = 0) :
    potential n r u = sum n (fun i => r i*u i*u i) := by
  change sum n (fun i => r i*u i*u i) + r n*u n*u n = _
  rw [h, izero_mul, izero_mul, iadd_zero]

theorem radius_energy (u : Seq) (h : r n = 0) :
    potential n (radius r) u = ledger n r u := by
  unfold radius
  rw [potential_add, radius_incoming, radius_outgoing u h, ← sum_add]
  rfl

theorem exchange_lower (u : Seq) (h : Majorant n a r) :
    0 ≤ ledger n r u + exchange n a u := by
  unfold ledger exchange
  rw [← sum_add]
  apply sum_nonnegative
  intro i hi
  exact edge_lower (h.2 i hi).1 (h.2 i hi).2 _ _

theorem exchange_upper (u : Seq) (h : Majorant n a r) :
    exchange n a u ≤ ledger n r u := by
  apply sum_mono
  intro i hi
  exact edge_upper (h.2 i hi).1 (h.2 i hi).2 _ _

theorem rayleigh_lower {lo : Int} (hc : Closed n a u) (h : Majorant n a r)
    (hl : ∀ i, i ≤ n → lo + radius r i ≤ d i) :
    lo * norm n u ≤ energy n d a u := by
  have e := potential_mono (n := n) u (f := add (fun _ => lo) (radius r)) (g := d) hl
  rw [potential_add, constant_potential, radius_energy u h.1] at e
  have z := iadd_le_iadd_af (ile_refl_af (lo*norm n u)) (exchange_lower u h)
  rw [iadd_zero, ← iadd_assoc] at z
  rw [energy_split d hc]
  exact ile_trans_af z (iadd_le_iadd_af e (ile_refl_af _))

theorem rayleigh_upper {hi : Int} (hc : Closed n a u) (h : Majorant n a r)
    (hh : ∀ i, i ≤ n → d i + radius r i ≤ hi) :
    energy n d a u ≤ hi * norm n u := by
  have e := potential_mono (n := n) u (f := add d (radius r)) (g := fun _ => hi) hh
  rw [potential_add, constant_potential, radius_energy u h.1] at e
  rw [energy_split d hc]
  exact ile_trans_af (iadd_le_iadd_af (ile_refl_af _) (exchange_upper u h)) e

theorem rayleigh_sandwich {lo hi : Int} (hc : Closed n a u) (h : Majorant n a r)
    (hl : ∀ i, i ≤ n → lo + radius r i ≤ d i)
    (hh : ∀ i, i ≤ n → d i + radius r i ≤ hi) :
    lo * norm n u ≤ energy n d a u ∧ energy n d a u ≤ hi * norm n u :=
  ⟨rayleigh_lower hc h hl, rayleigh_upper hc h hh⟩

theorem eigen_rayleigh (h : Eigen n d a t u) : energy n d a u = t * norm n u :=
  eigen_pair h u

private theorem divide_bound {x y k : Int} (hk : 0 < k) (h : x*k ≤ y*k) : x ≤ y := by
  rcases ile_total x y with e|e
  · exact e
  · have z := ile_antisymm h (imul_le_right (pos_nonneg hk) e)
    rw [imul_comm x, imul_comm y] at z
    exact ile_of_sub_nonneg (by rw [imul_cancel_ne_zero_af (pos_ne hk) z, isub_self]; exact ile_refl_af _)

theorem gershgorin {lo hi : Int} (he : Eigen n d a t u) (hu : 0 < norm n u) (h : Majorant n a r)
    (hl : ∀ i, i ≤ n → lo + radius r i ≤ d i)
    (hh : ∀ i, i ≤ n → d i + radius r i ≤ hi) :
    lo ≤ t ∧ t ≤ hi := by
  have b := rayleigh_sandwich he.1 h hl hh
  rw [eigen_rayleigh he] at b
  exact ⟨divide_bound hu b.1, divide_bound hu b.2⟩

end ExactCert9.Sturm

namespace ExactCert9.Laplace

open PExpr Sturm Ising

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-! ## Causal sequences and finite Laplace polynomials

The indeterminate z stands for exp(−sΔt). Windows contain n samples
beginning at time 0. All general sequences have a first sample and
are implicitly zero before it.
-/

def zero : Seq := fun _ => 0
def ones : Seq := fun _ => 1

def prepend (x : Int) (f : Seq) : Seq
  | 0 => x
  | i+1 => f i

def delay : Nat → Seq → Seq
  | 0, f => f
  | k+1, f => prepend 0 (delay k f)

def pulse (k : Nat) := delay k (prepend 1 zero)
def step (k : Nat) := delay k ones
def diff (f : Seq) : Seq := fun i => f i - delay 1 f i
def accumulate (f : Seq) : Seq := fun i => sum (i+1) f

def transform (z : Int) : Nat → Seq → Int
  | 0, _ => 0
  | n+1, f => f 0 + z * transform z n (next f)

def Ends (n : Nat) (f : Seq) := ∀ i, f (n+i) = 0

variable (z : Int) (n : Nat) (f g : Seq)

theorem transform_congr {u v : Seq} (h : ∀ i, u i = v i) :
    transform z n u = transform z n v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih =>
    change u 0 + z * transform z n (next u) = v 0 + z * transform z n (next v)
    rw [h 0, ih (u := next u) (v := next v) (fun i => h (i+1))]

theorem transform_zero : transform z n zero = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 0 + z * transform z n zero = 0
    rw [ih, imul_zero, iadd_zero]

theorem transform_first : transform 0 (n+1) f = f 0 := by
  change f 0 + 0 * transform 0 n (next f) = f 0
  rw [izero_mul, iadd_zero]

theorem transform_sum : transform 1 n f = sum n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    change f 0 + 1 * transform 1 n (next f) = sum (n+1) f
    rw [ione_mul, ih, sum_front]

theorem transform_add :
    transform z n (add f g) = transform z n f + transform z n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    change f 0 + g 0 + z * transform z n (add (next f) (next g)) =
      f 0 + z * transform z n (next f) + (g 0 + z * transform z n (next g))
    rw [ih, imul_add, iadd_four_swap]

theorem transform_scale (c : Int) :
    transform z n (scale c f) = c * transform z n f := by
  induction n generalizing f with
  | zero => exact (imul_zero _).symm
  | succ n ih =>
    change c*f 0 + z * transform z n (scale c (next f)) = c*(f 0 + z*transform z n (next f))
    rw [ih, ← imul_assoc z, imul_comm z c, imul_assoc, imul_add]

theorem transform_sub :
    transform z n (fun i => f i - g i) = transform z n f - transform z n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    change f 0 - g 0 + z * transform z n (fun i => next f i - next g i) =
      f 0 + z * transform z n (next f) - (g 0 + z * transform z n (next g))
    rw [ih (next f) (next g), imul_sub, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      ineg_add, iadd_four_swap]

theorem transform_last :
    transform z (n+1) f = transform z n f + pow z n * f n := by
  induction n generalizing f with
  | zero =>
    change f 0 + z * 0 = 0 + 1 * f 0
    rw [imul_zero, iadd_zero, izero_add, ione_mul]
  | succ n ih =>
    change f 0 + z * transform z (n+1) (next f) =
      f 0 + z * transform z n (next f) + z*pow z n * f (n+1)
    rw [ih, imul_add, imul_assoc, iadd_assoc]
    rfl

theorem transform_extend {m : Nat} {u : Seq} (h : Ends m u) :
    transform z (n+m) u = transform z m u := by
  induction n with
  | zero => rw [Nat.zero_add]
  | succ n ih =>
    rw [Nat.succ_add, transform_last, ih, Nat.add_comm n m, h, imul_zero, iadd_zero]

theorem tail_ends {u : Seq} (h : Ends (n+1) u) : Ends n (next u) := by
  intro i
  have e := h i
  rw [Nat.succ_add] at e
  exact e

theorem delay_one : transform z (n+1) (delay 1 f) = z * transform z n f :=
  izero_add _

theorem transform_delay (k : Nat) :
    transform z (k+n) (delay k f) = pow z k * transform z n f := by
  induction k with
  | zero =>
    rw [Nat.zero_add]
    exact (ione_mul _).symm
  | succ k ih =>
    rw [Nat.succ_add]
    change 0 + z * transform z (k+n) (delay k f) = z*pow z k * transform z n f
    rw [izero_add, ih, imul_assoc]

theorem delay_compose (k : Nat) (i : Nat) :
    delay (k+n) f i = delay k (delay n f) i := by
  induction k generalizing i with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih =>
    rw [Nat.succ_add]
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem delay_sample (i : Nat) : delay n f (n+i) = f i := by
  induction n with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih =>
    rw [Nat.succ_add]
    exact ih

theorem delay_before {i : Nat} (h : i < n) : delay n f i = 0 := by
  induction n generalizing i with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (Nat.lt_of_succ_lt_succ h)

theorem delay_ends {m : Nat} {u : Seq} (h : Ends m u) :
    Ends (n+m) (delay n u) := by
  intro i
  rw [Nat.add_assoc, delay_sample, h]

theorem pulse_transform (k : Nat) : transform z (k+(n+1)) (pulse k) = pow z k := by
  unfold pulse
  rw [transform_delay]
  change pow z k * (1 + z * transform z n zero) = pow z k
  rw [transform_zero, imul_zero, iadd_zero, imul_one]

theorem step_plateau (i : Nat) : step n (n+i) = 1 := delay_sample _ _ _

theorem step_jump (i : Nat) : diff (step n) i = pulse n i := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => rfl
    | succ i => rfl
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem diff_transform :
    transform z (n+1) (diff f) = transform z (n+1) f - z * transform z n f := by
  unfold diff
  rw [transform_sub, delay_one]

theorem diff_integral (i : Nat) : diff (accumulate f) i = f i := by
  cases i with
  | zero =>
    change (0 + f 0) - 0 = f 0
    rw [izero_add, Int.sub_eq_add_neg]
    exact iadd_zero _
  | succ i =>
    change sum (i+1) f + f (i+1) - sum (i+1) f = f (i+1)
    rw [Int.sub_eq_add_neg, iadd_comm, ← iadd_assoc, iadd_neg_left, izero_add]

theorem integral_diff (i : Nat) : accumulate (diff f) i = f i := by
  induction i with
  | zero =>
    change 0 + (f 0 - 0) = f 0
    rw [izero_add, Int.sub_eq_add_neg]
    exact iadd_zero _
  | succ i ih =>
    change accumulate (diff f) i + (f (i+1) - f i) = f (i+1)
    rw [ih, Int.sub_eq_add_neg, iadd_comm, iadd_assoc, iadd_neg_left, iadd_zero]

theorem geometric_step :
    (1-z) * transform z n ones = 1 - pow z n := by
  induction n with
  | zero => exact imul_zero _
  | succ n ih =>
    change (1-z) * (1 + z * transform z n ones) = 1 - z * pow z n
    rw [imul_add, imul_one, ← imul_assoc, imul_comm (1-z) z, imul_assoc z, ih, imul_sub, imul_one]
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, iadd_assoc, ← iadd_assoc (-z), iadd_neg_left, izero_add]
    rfl

theorem heaviside_transform (k : Nat) :
    (1-z) * transform z (k+n) (step k) = pow z k * (1 - pow z n) := by
  unfold step
  rw [transform_delay, ← imul_assoc, imul_comm (1-z), imul_assoc, geometric_step]

/-! ## Causal convolution and the exact finite-support product law -/

def conv (u v : Seq) : Nat → Int
  | 0 => u 0 * v 0
  | i+1 => u 0 * v (i+1) + conv (next u) v i

theorem conv_tail :
    conv f g (n+1) = f (n+1) * g 0 + conv f (next g) n := by
  induction n generalizing f with
  | zero => exact iadd_comm _ _
  | succ n ih =>
    change f 0 * g (n+2) + conv (next f) g (n+1) =
      f (n+2) * g 0 + (f 0 * g (n+2) + conv (next f) (next g) n)
    rw [ih, ← iadd_assoc, iadd_comm (f 0 * g (n+2)), iadd_assoc]
    rfl

theorem conv_comm : conv f g n = conv g f n := by
  induction n generalizing f g with
  | zero => exact imul_comm _ _
  | succ n ih =>
    rw [conv_tail n g f]
    change f 0 * g (n+1) + conv (next f) g n = _
    rw [imul_comm (f 0), ih]

theorem conv_zero : conv zero f n = 0 := by
  induction n with
  | zero => exact izero_mul _
  | succ n ih =>
    change 0 * f (n+1) + conv zero f n = 0
    rw [izero_mul, izero_add, ih]

theorem conv_congr {u v : Seq} (h : ∀ i, u i = v i) : conv u f n = conv v f n := by
  induction n generalizing u v with
  | zero => exact congrArg (· * f 0) (h 0)
  | succ n ih =>
    change u 0 * f (n+1) + conv (next u) f n = v 0 * f (n+1) + conv (next v) f n
    rw [h, ih (u := next u) (v := next v) (fun i => h (i+1))]

theorem conv_add (u : Seq) : conv (add f g) u n = conv f u n + conv g u n := by
  induction n generalizing f g with
  | zero => exact iadd_mul _ _ _
  | succ n ih =>
    change (f 0 + g 0)*u (n+1) + conv (add (next f) (next g)) u n =
      f 0*u (n+1) + conv (next f) u n + (g 0*u (n+1) + conv (next g) u n)
    rw [ih, iadd_mul, iadd_four_swap]

theorem conv_scale (c : Int) : conv (scale c f) g n = c * conv f g n := by
  induction n generalizing f with
  | zero => exact imul_assoc _ _ _
  | succ n ih =>
    change c*f 0*g (n+1) + conv (scale c (next f)) g n =
      c*(f 0*g (n+1) + conv (next f) g n)
    rw [ih, imul_assoc, imul_add]

theorem conv_impulse : conv (pulse 0) f n = f n := by
  cases n with
  | zero => exact ione_mul _
  | succ n =>
    change 1*f (n+1) + conv zero f n = _
    rw [ione_mul, conv_zero, iadd_zero]

theorem conv_delay (k : Nat) : conv (delay k f) g n = delay k (conv f g) n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    cases n with
    | zero => exact izero_mul _
    | succ n =>
      change 0*g (n+1) + conv (delay k f) g n = delay k (conv f g) n
      rw [izero_mul, izero_add, ih]

theorem delay_congr {u v : Seq} (h : ∀ i, u i = v i) (k : Nat) :
    delay k u n = delay k v n := by
  induction k generalizing n with
  | zero => exact h n
  | succ k ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih n

theorem impulse_response (k : Nat) : conv (pulse k) f n = delay k f n := by
  unfold pulse
  rw [conv_delay]
  exact delay_congr _ (fun i => conv_impulse i f) _

theorem impulse_composition (k m : Nat) : conv (pulse k) (pulse m) n = pulse (k+m) n := by
  rw [impulse_response]
  exact (delay_compose m _ k n).symm

theorem conv_integral : conv ones f n = accumulate f n := by
  induction n with
  | zero => exact (ione_mul _).trans (izero_add _).symm
  | succ n ih =>
    change 1*f (n+1) + conv ones f n = accumulate f n + f (n+1)
    rw [ione_mul, ih, iadd_comm]

theorem step_response (k : Nat) : conv (step k) f n = delay k (accumulate f) n := by
  unfold step
  rw [conv_delay]
  exact delay_congr _ (fun i => conv_integral i f) _

theorem conv_difference : conv (diff f) g n = diff (conv f g) n := by
  have e : ∀ i, diff f i = add f (scale (-1) (delay 1 f)) i := by
    intro i
    unfold diff Sturm.add Sturm.scale
    rw [ineg_mul, ione_mul, Int.sub_eq_add_neg]
  rw [conv_congr n g e, conv_add, conv_scale, conv_delay, ineg_mul, ione_mul]
  rfl

theorem conv_associative (u : Seq) : conv (conv f g) u n = conv f (conv g u) n := by
  induction n generalizing f with
  | zero => exact imul_assoc _ _ _
  | succ n ih =>
    have e : ∀ i, next (conv f g) i = add (scale (f 0) (next g)) (conv (next f) g) i := fun _ => rfl
    change f 0*g 0*u (n+1) + conv (next (conv f g)) u n =
      f 0 * (g 0*u (n+1) + conv (next g) u n) + conv (next f) (conv g u) n
    rw [conv_congr n u e, conv_add, conv_scale, ih, imul_add, imul_assoc, iadd_assoc]

theorem conv_support {m : Nat} {u v : Seq} (hu : Ends m u) (hv : Ends n v) :
    Ends (m+n) (conv u v) := by
  induction m generalizing u with
  | zero =>
    intro i
    have hz : ∀ j, u j = zero j := by
      intro j
      have e := hu j
      rw [Nat.zero_add] at e
      exact e
    rw [conv_congr _ v hz, conv_zero]
  | succ m ih =>
    intro i
    have h := ih (tail_ends m hu) i
    rw [Nat.succ_add, Nat.succ_add]
    change u 0*v ((m+n+i)+1) + conv (next u) v (m+n+i) = 0
    rw [h, Nat.add_comm m n, Nat.add_assoc, Nat.add_assoc, hv, imul_zero, iadd_zero]

theorem product_step (x y z a b c : Int) :
    x*y + z*(x*b + a*c) = (x + z*a)*(y + z*b) + z*a*(c - (y + z*b)) :=
  poly_eq_of_norm (values [x, y, z, a, b, c])
    (var 0*var 1 + var 2*(var 0*var 4 + var 3*var 5))
    ((var 0 + var 2*var 3)*(var 1 + var 2*var 4) + var 2*var 3*(var 5 - (var 1 + var 2*var 4))) rfl

theorem convolution_transform {m : Nat} {u v : Seq} (hu : Ends m u) (hv : Ends n v) :
    transform z (m+n) (conv u v) = transform z m u * transform z n v := by
  induction m generalizing u with
  | zero =>
    have hz : ∀ j, u j = zero j := by
      intro j
      have e := hu j
      rw [Nat.zero_add] at e
      exact e
    rw [transform_congr z (0+n) (v := zero) (fun i => (conv_congr i v hz).trans (conv_zero i v)),
      transform_zero]
    exact (izero_mul _).symm
  | succ m ih =>
    have e : ∀ i, next (conv u v) i = add (scale (u 0) (next v)) (conv (next u) v) i :=
      fun _ => rfl
    have w := transform_extend z (m+1) hv
    rw [Nat.succ_add] at w
    change v 0 + z * transform z (m+n) (next v) = transform z n v at w
    rw [Nat.succ_add]
    change u 0*v 0 + z * transform z (m+n) (next (conv u v)) =
      (u 0 + z * transform z m (next u)) * transform z n v
    rw [transform_congr z (m+n) e, transform_add, transform_scale, ih (tail_ends _ hu),
        product_step, w, isub_self, imul_zero, iadd_zero]

theorem convolution_mass {m : Nat} {u v : Seq} (hu : Ends m u) (hv : Ends n v) :
    sum (m+n) (conv u v) = sum m u * sum n v := by
  rw [← transform_sum, ← transform_sum, ← transform_sum, convolution_transform 1 n hu hv]


/-! ## A first-order causal filter and its step response -/

def mode (a : Int) : Seq := fun i => pow a i

def filterOut (a : Int) (u : Seq) := conv u (mode a)

theorem mode_transform (a : Int) :
    transform z n (mode a) = transform (z*a) n ones := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 1 + z * transform z n (scale a (mode a)) = 1 + z*a*transform (z*a) n ones
    rw [transform_scale, ih, imul_assoc]

theorem geometric_transform (a : Int) :
    (1-z*a)*transform z n (mode a) = 1 - pow (z*a) n := by
  rw [mode_transform, geometric_step]

theorem filter_step (a : Int) :
    filterOut a f (n+1) = f (n+1) + a * filterOut a f n := by
  unfold filterOut
  rw [conv_tail, show mode a 0 = 1 from rfl, imul_one, conv_comm n f]
  change f (n+1) + conv (scale a (mode a)) f n = _
  rw [conv_scale, conv_comm]

theorem filter_delay (a : Int) (k : Nat) :
    filterOut a (delay k f) n = delay k (filterOut a f) n :=
  conv_delay n f (mode a) k

theorem filter_initial (a : Int) :
    filterOut a f 0 = f 0 :=
  imul_one _

theorem filter_impulse (a : Int) (k : Nat) :
    filterOut a (pulse k) (k+n) = pow a n := by
  unfold filterOut
  rw [impulse_response, delay_sample]
  rfl

theorem filter_heaviside (a : Int) (k : Nat) :
    (1-a)*filterOut a (step k) (k+n) = 1 - pow a (n+1) := by
  unfold filterOut
  rw [step_response, delay_sample]
  unfold accumulate
  rw [← transform_sum, mode_transform, ione_mul, geometric_step]

theorem filter_boundary (a : Int) :
    transform z (n+1) (filterOut a f) =
      transform z (n+1) f + z*a*transform z n (filterOut a f) := by
  have e : ∀ i, next (filterOut a f) i = add (next f) (scale a (filterOut a f)) i :=
    fun i => filter_step i f a
  change filterOut a f 0 + z * transform z n (next (filterOut a f)) =
    f 0 + z * transform z n (next f) + z*a * transform z n (filterOut a f)
  rw [filter_initial, transform_congr z n e, transform_add, transform_scale, imul_add,
    imul_assoc z a, iadd_assoc]

end ExactCert9.Laplace
