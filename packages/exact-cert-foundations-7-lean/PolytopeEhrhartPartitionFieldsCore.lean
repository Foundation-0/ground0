-- SPDX-License-Identifier: Apache-2.0
import NetworkFlowMatchingOrderCore

/-!
# Lattice enumeration, partition diagrams and modular certificates

Normalized area and volume are determinants. Closed and interior counts
are kept at the same factorial scale. All coefficient comparisons below
are comparisons of integers, including at the threshold where the linear
coefficient of a Reeve tetrahedron changes sign.
-/

namespace ExactCert7.Ehrhart

open PExpr
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-! ## Unimodular triangulations

Write i, b, e and f for interior vertices, boundary vertices, interior
edges and triangles. A primitive triangulation gives one unit of doubled
area per triangle. The two input identities count Euler characteristic
and triangle sides respectively.
-/

def wedge (x y u v : Int) := x*v-y*u
def tri (x y u v s t : Int) := wedge (u-x) (v-y) (s-x) (t-y)
def pick (i b : Int) := 2*i+b-2
def euler (i b e f : Int) := (i+b)-(e+b)+f

theorem shoelace_triangle (x y u v s t : Int) :
    tri x y u v s t = wedge x y u v + wedge u v s t + wedge s t x y :=
  poly_eq_of_norm (values [x, y, u, v, s, t])
    ((((var 2 - var 0)*(var 5 - var 1) - (var 3 - var 1)*(var 4 - var 0))))
    ((var 0*var 3 - var 1*var 2) + (var 2*var 5 - var 3*var 4) + (var 4*var 1 - var 5*var 0)) rfl

theorem orientation_reversal (x y u v s t : Int) :
    tri x y u v s t = -tri u v x y s t :=
  poly_eq_of_norm (values [x, y, u, v, s, t])
    ((((var 2 - var 0)*(var 5 - var 1) - (var 3 - var 1)*(var 4 - var 0))))
    (-(((var 0 - var 2)*(var 5 - var 3) - (var 1 - var 3)*(var 4 - var 2)))) rfl

theorem cyclic_orientation (x y u v s t : Int) :
    tri x y u v s t = tri u v s t x y :=
  poly_eq_of_norm (values [x, y, u, v, s, t])
    ((((var 2 - var 0)*(var 5 - var 1) - (var 3 - var 1)*(var 4 - var 0))))
    ((((var 4 - var 2)*(var 1 - var 3) - (var 5 - var 3)*(var 0 - var 2)))) rfl

theorem area_translation (x a y b u v s t : Int) :
    tri (x+a) (y+b) (u+a) (v+b) (s+a) (t+b) = tri x y u v s t :=
  poly_eq_of_norm (values [x, a, y, b, u, v, s, t])
    (((((var 4 + var 1) - (var 0 + var 1))*((var 7 + var 3) - (var 2 + var 3)) - ((var 5 + var 3) -
      (var 2 + var 3))*((var 6 + var 1) - (var 0 + var 1)))))
    ((((var 4 - var 0)*(var 7 - var 2) - (var 5 - var 2)*(var 6 - var 0)))) rfl

theorem area_shear (x k y u v : Int) :
    wedge (x+k*y) y (u+k*v) v = wedge x y u v :=
  poly_eq_of_norm (values [x, k, y, u, v])
    (((var 0 + var 1*var 2)*var 4 - var 2*(var 3 + var 1*var 4)))
    ((var 0*var 4 - var 2*var 3)) rfl

theorem area_dilation (k x y u v : Int) :
    wedge (k*x) (k*y) (k*u) (k*v) = sq k * wedge x y u v :=
  poly_eq_of_norm (values [k, x, y, u, v])
    (((var 0*var 1)*(var 0*var 4) - (var 0*var 2)*(var 0*var 3)))
    ((var 0*var 0)*(var 1*var 4 - var 2*var 3)) rfl

theorem lattice_map (a x b y c d u v : Int) :
    wedge (a*x+b*y) (c*x+d*y) (a*u+b*v) (c*u+d*v) = wedge a b c d * wedge x y u v :=
  poly_eq_of_norm (values [a, x, b, y, c, d, u, v])
    (((var 0*var 1 + var 2*var 3)*(var 4*var 6 + var 5*var 7) - (var 4*var 1 + var 5*var 3)*(var
      0*var 6 + var 2*var 7)))
    ((var 0*var 5 - var 2*var 4)*(var 1*var 7 - var 3*var 6)) rfl

theorem diagonal_flip (x y u v s t p q : Int) :
    tri x y u v s t + tri x y s t p q = tri u v s t p q + tri u v p q x y :=
  poly_eq_of_norm (values [x, y, u, v, s, t, p, q])
    ((((var 2 - var 0)*(var 5 - var 1) - (var 3 - var 1)*(var 4 - var 0))) + (((var 4 - var 0)*(var
      7 - var 1) - (var 5 - var 1)*(var 6 - var 0))))
    ((((var 4 - var 2)*(var 7 - var 3) - (var 5 - var 3)*(var 6 - var 2))) + (((var 6 - var 2)*(var
      1 - var 3) - (var 7 - var 3)*(var 0 - var 2)))) rfl

theorem star_subdivision (x y u v p q s t : Int) :
    tri x y u v p q + tri u v s t p q + tri s t x y p q = tri x y u v s t :=
  poly_eq_of_norm (values [x, y, u, v, p, q, s, t])
    ((((var 2 - var 0)*(var 5 - var 1) - (var 3 - var 1)*(var 4 - var 0))) + (((var 6 - var 2)*(var
      5 - var 3) - (var 7 - var 3)*(var 4 - var 2))) + (((var 0 - var 6)*(var 5 - var 7) - (var 1 -
      var 7)*(var 4 - var 6))))
    ((((var 2 - var 0)*(var 7 - var 1) - (var 3 - var 1)*(var 6 - var 0)))) rfl

theorem face_elimination (f i b e : Int) :
    f - pick i b = (3*f - (2*e+b)) - 2*(euler i b e f - 1) :=
  poly_eq_of_norm (values [f, i, b, e])
    (var 0 - (2*var 1 + var 2 - 2))
    ((3*var 0 - (2*var 3 + var 2)) - 2*(((var 1 + var 2) - (var 3 + var 2) + var 0) - 1)) rfl

theorem pick_identity {i b e f : Int} (disk : euler i b e f = 1)
    (sides : 3*f = 2*e+b) : f = 2*i+b-2 := by
  apply isub_eq_zero_iff.mp
  change f - pick i b = 0
  rw [face_elimination f i b e, disk, sides, isub_self, isub_self, imul_zero, isub_self]

theorem pick_with_holes {i b e f h : Int} (region : euler i b e f = 1-h)
    (sides : 3*f = 2*e+b) : f = pick i b + 2*h := by
  have p := face_elimination f i b e
  rw [region, sides, isub_self] at p
  have k : 0-2*(1-h-1) = 2*h :=
    poly_eq_of_norm (values [h])
      (0 - 2*(1 - var 0 - 1))
      (2*var 0) rfl
  rw [k] at p
  rw [← p, Int.sub_eq_add_neg, iadd_comm (pick i b), iadd_assoc, iadd_neg_left, iadd_zero]

theorem edge_elimination (e i b f : Int) :
    e - (3*i+b-3) = 3*(1-euler i b e f) + (3*f-(2*e+b)) :=
  poly_eq_of_norm (values [e, i, b, f])
    (var 0 - (3*var 1 + var 2 - 3))
    (3*(1 - ((var 1 + var 2) - (var 0 + var 2) + var 3)) + (3*var 3 - (2*var 0 + var 2))) rfl

theorem interior_edges {i b e f : Int} (disk : euler i b e f = 1)
    (sides : 3*f = 2*e+b) : e = 3*i+b-3 := by
  apply isub_eq_zero_iff.mp
  rw [edge_elimination e i b f, disk, sides, isub_self, isub_self]
  rfl

theorem glue_edge (i j k b c : Int) :
    pick (i+j+k) (b+c-2*k-2) = pick i b + pick j c :=
  poly_eq_of_norm (values [i, j, k, b, c])
    ((2*(var 0 + var 1 + var 2) + (var 3 + var 4 - 2*var 2 - 2) - 2))
    ((2*var 0 + var 3 - 2) + (2*var 1 + var 4 - 2)) rfl

theorem star_move (i b : Int) :
    pick (i+1) b - pick i b = 2 :=
  poly_eq_of_norm (values [i, b])
    ((2*(var 0 + 1) + var 1 - 2) - (2*var 0 + var 1 - 2))
    (2) rfl

theorem boundary_split (i b : Int) :
    pick i (b+1) - pick i b = 1 :=
  poly_eq_of_norm (values [i, b])
    ((2*var 0 + (var 1 + 1) - 2) - (2*var 0 + var 1 - 2))
    (1) rfl

theorem rectangle_pick (m n : Int) :
    pick ((m-1)*(n-1)) (2*m+2*n) = 2*m*n :=
  poly_eq_of_norm (values [m, n])
    ((2*((var 0 - 1)*(var 1 - 1)) + (2*var 0 + 2*var 1) - 2))
    (2*var 0*var 1) rfl

theorem primitive_triangle (n : Int) :
    pick 0 (n+2) = n :=
  poly_eq_of_norm (values [n])
    ((2*0 + (var 0 + 2) - 2))
    (var 0) rfl

/-! ## Ehrhart coefficients

The arguments a and b in dimension two are normalized area and
lattice perimeter. In dimension three r, s, u are six times the
cubic, quadratic and linear coefficients, respectively. -/

def plane (a b t : Int) := a*t*t+b*t+2
def openPlane (a b t : Int) := a*t*t-b*t+2
def solid (r s u t : Int) := r*t*t*t+s*t*t+u*t+6
def openSolid (r s u t : Int) := r*t*t*t-s*t*t+u*t-6

theorem plane_reciprocity (a b t : Int) :
    plane a b (-t) = openPlane a b t :=
  poly_eq_of_norm (values [a, b, t])
    ((var 0*(-var 2)*(-var 2) + var 1*(-var 2) + 2))
    ((var 0*var 2*var 2 - var 1*var 2 + 2)) rfl

theorem lattice_perimeter (a b t : Int) :
    plane a b t - openPlane a b t = 2*b*t :=
  poly_eq_of_norm (values [a, b, t])
    ((var 0*var 2*var 2 + var 1*var 2 + 2) - (var 0*var 2*var 2 - var 1*var 2 + 2))
    (2*var 1*var 2) rfl

theorem plane_mean (a b t : Int) :
    plane a b t + openPlane a b t = 2*(a*t*t+2) :=
  poly_eq_of_norm (values [a, b, t])
    ((var 0*var 2*var 2 + var 1*var 2 + 2) + (var 0*var 2*var 2 - var 1*var 2 + 2))
    (2*(var 0*var 2*var 2 + 2)) rfl

theorem plane_at_one (i b : Int) :
    plane (pick i b) b 1 = 2*(i+b) :=
  poly_eq_of_norm (values [i, b])
    ((((2*var 0 + var 1 - 2))*1*1 + var 1*1 + 2))
    (2*(var 0 + var 1)) rfl

theorem interior_at_one (i b : Int) :
    openPlane (pick i b) b 1 = 2*i :=
  poly_eq_of_norm (values [i, b])
    ((((2*var 0 + var 1 - 2))*1*1 - var 1*1 + 2))
    (2*var 0) rfl

theorem rectangle_counts (m n t : Int) :
    plane (2*m*n) (2*m+2*n) t = 2*(m*t+1)*(n*t+1) :=
  poly_eq_of_norm (values [m, n, t])
    (((2*var 0*var 1)*var 2*var 2 + (2*var 0 + 2*var 1)*var 2 + 2))
    (2*(var 0*var 2 + 1)*(var 1*var 2 + 1)) rfl

theorem plane_dilate (a b k t : Int) :
    plane a b (k*t) = plane (a*k*k) (b*k) t :=
  poly_eq_of_norm (values [a, b, k, t])
    ((var 0*(var 2*var 3)*(var 2*var 3) + var 1*(var 2*var 3) + 2))
    (((var 0*var 2*var 2)*var 3*var 3 + (var 1*var 2)*var 3 + 2)) rfl

theorem recover_area (a b : Int) :
    plane a b 2 - 2*plane a b 1 + plane a b 0 = 2*a :=
  poly_eq_of_norm (values [a, b])
    ((var 0*2*2 + var 1*2 + 2) - 2*(var 0*1*1 + var 1*1 + 2) + (var 0*0*0 + var 1*0 + 2))
    (2*var 0) rfl

theorem recover_perimeter (a b : Int) :
    4*plane a b 1 - plane a b 2 - 3*plane a b 0 = 2*b :=
  poly_eq_of_norm (values [a, b])
    (4*(var 0*1*1 + var 1*1 + 2) - (var 0*2*2 + var 1*2 + 2) - 3*(var 0*0*0 + var 1*0 + 2))
    (2*var 1) rfl

theorem solid_reciprocity (r s u t : Int) :
    solid r s u (-t) = -openSolid r s u t :=
  poly_eq_of_norm (values [r, s, u, t])
    ((var 0*(-var 3)*(-var 3)*(-var 3) + var 1*(-var 3)*(-var 3) + var 2*(-var 3) + 6))
    (-(var 0*var 3*var 3*var 3 - var 1*var 3*var 3 + var 2*var 3 - 6)) rfl

theorem even_part (r c u t : Int) :
    solid r (6*c) u t - openSolid r (6*c) u t = 12*(c*t*t+1) :=
  poly_eq_of_norm (values [r, c, u, t])
    ((var 0*var 3*var 3*var 3 + (6*var 1)*var 3*var 3 + var 2*var 3 + 6) - (var 0*var 3*var 3*var 3
      - (6*var 1)*var 3*var 3 + var 2*var 3 - 6))
    (12*(var 1*var 3*var 3 + 1)) rfl

theorem odd_part (r s u t : Int) :
    solid r s u t + openSolid r s u t = 2*t*(r*t*t+u) :=
  poly_eq_of_norm (values [r, s, u, t])
    ((var 0*var 3*var 3*var 3 + var 1*var 3*var 3 + var 2*var 3 + 6) + (var 0*var 3*var 3*var 3 -
      var 1*var 3*var 3 + var 2*var 3 - 6))
    (2*var 3*(var 0*var 3*var 3 + var 2)) rfl

theorem solid_shell (r s u t : Int) :
    solid r s u t - openSolid r s u t = 2*s*t*t+12 :=
  poly_eq_of_norm (values [r, s, u, t])
    ((var 0*var 3*var 3*var 3 + var 1*var 3*var 3 + var 2*var 3 + 6) - (var 0*var 3*var 3*var 3 -
      var 1*var 3*var 3 + var 2*var 3 - 6))
    (2*var 1*var 3*var 3 + 12) rfl

theorem solid_dilate (r s u k t : Int) :
    solid r s u (k*t) = solid (r*k*k*k) (s*k*k) (u*k) t :=
  poly_eq_of_norm (values [r, s, u, k, t])
    ((var 0*(var 3*var 4)*(var 3*var 4)*(var 3*var 4) + var 1*(var 3*var 4)*(var 3*var 4) + var
      2*(var 3*var 4) + 6))
    (((var 0*var 3*var 3*var 3)*var 4*var 4*var 4 + (var 1*var 3*var 3)*var 4*var 4 + (var 2*var
      3)*var 4 + 6)) rfl

theorem prism_count (a h b t : Int) :
    solid (3*a*h) (3*a+3*b*h) (3*b+6*h) t = 3*plane a b t*(h*t+1) :=
  poly_eq_of_norm (values [a, h, b, t])
    (((3*var 0*var 1)*var 3*var 3*var 3 + (3*var 0 + 3*var 2*var 1)*var 3*var 3 + (3*var 2 + 6*var
      1)*var 3 + 6))
    (3*(var 0*var 3*var 3 + var 2*var 3 + 2)*(var 1*var 3 + 1)) rfl

theorem box_count (a b c t : Int) :
    solid (6*a*b*c) (6*(a*b+b*c+c*a)) (6*(a+b+c)) t = 6*(a*t+1)*(b*t+1)*(c*t+1) :=
  poly_eq_of_norm (values [a, b, c, t])
    (((6*var 0*var 1*var 2)*var 3*var 3*var 3 + (6*(var 0*var 1 + var 1*var 2 + var 2*var 0))*var
      3*var 3 + (6*(var 0 + var 1 + var 2))*var 3 + 6))
    (6*(var 0*var 3 + 1)*(var 1*var 3 + 1)*(var 2*var 3 + 1)) rfl

theorem layer_increment (r s u t : Int) :
    solid r s u (t+1) - solid r s u t = 3*r*t*t+(3*r+2*s)*t+r+s+u :=
  poly_eq_of_norm (values [r, s, u, t])
    ((var 0*(var 3 + 1)*(var 3 + 1)*(var 3 + 1) + var 1*(var 3 + 1)*(var 3 + 1) + var 2*(var 3 + 1)
      + 6) - (var 0*var 3*var 3*var 3 + var 1*var 3*var 3 + var 2*var 3 + 6))
    (3*var 0*var 3*var 3 + (3*var 0 + 2*var 1)*var 3 + var 0 + var 1 + var 2) rfl

theorem second_difference (r s u t : Int) :
    solid r s u (t+1) + solid r s u (t-1) - 2*solid r s u t = 6*r*t+2*s :=
  poly_eq_of_norm (values [r, s, u, t])
    ((var 0*(var 3 + 1)*(var 3 + 1)*(var 3 + 1) + var 1*(var 3 + 1)*(var 3 + 1) + var 2*(var 3 + 1)
      + 6) + (var 0*(var 3 - 1)*(var 3 - 1)*(var 3 - 1) + var 1*(var 3 - 1)*(var 3 - 1) + var 2*(var
      3 - 1) + 6) - 2*(var 0*var 3*var 3*var 3 + var 1*var 3*var 3 + var 2*var 3 + 6))
    (6*var 0*var 3 + 2*var 1) rfl

theorem third_difference (r s u : Int) :
    solid r s u 3 - 3*solid r s u 2 + 3*solid r s u 1 - solid r s u 0 = 6*r :=
  poly_eq_of_norm (values [r, s, u])
    ((var 0*3*3*3 + var 1*3*3 + var 2*3 + 6) - 3*(var 0*2*2*2 + var 1*2*2 + var 2*2 + 6) + 3*(var
      0*1*1*1 + var 1*1*1 + var 2*1 + 6) - (var 0*0*0*0 + var 1*0*0 + var 2*0 + 6))
    (6*var 0) rfl

theorem recover_linear (r s u : Int) :
    8*(solid r s u 1 - solid r s u (-1)) - (solid r s u 2 - solid r s u (-2)) = 12*u :=
  poly_eq_of_norm (values [r, s, u])
    (8*((var 0*1*1*1 + var 1*1*1 + var 2*1 + 6) - (var 0*(-1)*(-1)*(-1) + var 1*(-1)*(-1) + var
      2*(-1) + 6)) - ((var 0*2*2*2 + var 1*2*2 + var 2*2 + 6) - (var 0*(-2)*(-2)*(-2) + var
      1*(-2)*(-2) + var 2*(-2) + 6)))
    (12*var 2) rfl

/-! ## Simplex basis and Reeve tetrahedra

The basis polynomials are six times shifted binomial coefficients.
A lattice point in the half-open fundamental parallelepiped at height
j, with 0 < j < r, has barycentric numerators (j,r-j,r-j,j).
Their sum puts every such point at degree two. -/

def simplex (t : Int) := (t+1)*(t+2)*(t+3)
def numerator (a b c d t : Int) := a*simplex t + b*simplex (t-1) + c*simplex (t-2) + d*simplex (t-3)
def det (a b c d e f g h i : Int) := a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
def reeve (r t : Int) := solid r 6 (12-r) t
def inside (r t : Int) := openSolid r 6 (12-r) t

theorem simplex_reciprocal (t : Int) :
    simplex (-t) = -simplex (t-4) :=
  poly_eq_of_norm (values [t])
    ((((-var 0) + 1)*((-var 0) + 2)*((-var 0) + 3)))
    (-(((var 0 - 4) + 1)*((var 0 - 4) + 2)*((var 0 - 4) + 3))) rfl

theorem simplex_triangle (t : Int) :
    simplex t - simplex (t-1) = 3*(t+1)*(t+2) :=
  poly_eq_of_norm (values [t])
    (((var 0 + 1)*(var 0 + 2)*(var 0 + 3)) - (((var 0 - 1) + 1)*((var 0 - 1) + 2)*((var 0 - 1) +
      3)))
    (3*(var 0 + 1)*(var 0 + 2)) rfl

theorem simplex_roots (t : Int) :
    simplex (t-2) = t*(sq t-1) :=
  poly_eq_of_norm (values [t])
    ((((var 0 - 2) + 1)*((var 0 - 2) + 2)*((var 0 - 2) + 3)))
    (var 0*((var 0*var 0) - 1)) rfl

theorem h_reciprocal (a b c d t : Int) :
    numerator a b c d (-t) = -numerator d c b a (t-1) :=
  poly_eq_of_norm (values [a, b, c, d, t])
    ((var 0*(((-var 4) + 1)*((-var 4) + 2)*((-var 4) + 3)) + var 1*((((-var 4) - 1) + 1)*(((-var 4)
      - 1) + 2)*(((-var 4) - 1) + 3)) + var 2*((((-var 4) - 2) + 1)*(((-var 4) - 2) + 2)*(((-var 4)
      - 2) + 3)) + var 3*((((-var 4) - 3) + 1)*(((-var 4) - 3) + 2)*(((-var 4) - 3) + 3))))
    (-(var 3*(((var 4 - 1) + 1)*((var 4 - 1) + 2)*((var 4 - 1) + 3)) + var 2*((((var 4 - 1) - 1) +
      1)*(((var 4 - 1) - 1) + 2)*(((var 4 - 1) - 1) + 3)) + var 1*((((var 4 - 1) - 2) + 1)*(((var 4
      - 1) - 2) + 2)*(((var 4 - 1) - 2) + 3)) + var 0*((((var 4 - 1) - 3) + 1)*(((var 4 - 1) - 3) +
      2)*(((var 4 - 1) - 3) + 3)))) rfl

theorem h_volume (a b c d : Int) :
    numerator a b c d 3 - 3*numerator a b c d 2 + 3*numerator a b c d 1 - numerator a b c d 0 = 6*(a+b+c+d) :=
  poly_eq_of_norm (values [a, b, c, d])
    ((var 0*((3 + 1)*(3 + 2)*(3 + 3)) + var 1*(((3 - 1) + 1)*((3 - 1) + 2)*((3 - 1) + 3)) + var
      2*(((3 - 2) + 1)*((3 - 2) + 2)*((3 - 2) + 3)) + var 3*(((3 - 3) + 1)*((3 - 3) + 2)*((3 - 3) +
      3))) - 3*(var 0*((2 + 1)*(2 + 2)*(2 + 3)) + var 1*(((2 - 1) + 1)*((2 - 1) + 2)*((2 - 1) + 3))
      + var 2*(((2 - 2) + 1)*((2 - 2) + 2)*((2 - 2) + 3)) + var 3*(((2 - 3) + 1)*((2 - 3) + 2)*((2 -
      3) + 3))) + 3*(var 0*((1 + 1)*(1 + 2)*(1 + 3)) + var 1*(((1 - 1) + 1)*((1 - 1) + 2)*((1 - 1) +
      3)) + var 2*(((1 - 2) + 1)*((1 - 2) + 2)*((1 - 2) + 3)) + var 3*(((1 - 3) + 1)*((1 - 3) +
      2)*((1 - 3) + 3))) - (var 0*((0 + 1)*(0 + 2)*(0 + 3)) + var 1*(((0 - 1) + 1)*((0 - 1) + 2)*((0
      - 1) + 3)) + var 2*(((0 - 2) + 1)*((0 - 2) + 2)*((0 - 2) + 3)) + var 3*(((0 - 3) + 1)*((0 - 3)
      + 2)*((0 - 3) + 3))))
    (6*(var 0 + var 1 + var 2 + var 3)) rfl

theorem h_initial (a b c d : Int) :
    numerator a b c d 0 = 6*a :=
  poly_eq_of_norm (values [a, b, c, d])
    ((var 0*((0 + 1)*(0 + 2)*(0 + 3)) + var 1*(((0 - 1) + 1)*((0 - 1) + 2)*((0 - 1) + 3)) + var
      2*(((0 - 2) + 1)*((0 - 2) + 2)*((0 - 2) + 3)) + var 3*(((0 - 3) + 1)*((0 - 3) + 2)*((0 - 3) +
      3))))
    (6*var 0) rfl

theorem h_first (a b c d : Int) :
    numerator a b c d 1 - 4*numerator a b c d 0 = 6*b :=
  poly_eq_of_norm (values [a, b, c, d])
    ((var 0*((1 + 1)*(1 + 2)*(1 + 3)) + var 1*(((1 - 1) + 1)*((1 - 1) + 2)*((1 - 1) + 3)) + var
      2*(((1 - 2) + 1)*((1 - 2) + 2)*((1 - 2) + 3)) + var 3*(((1 - 3) + 1)*((1 - 3) + 2)*((1 - 3) +
      3))) - 4*(var 0*((0 + 1)*(0 + 2)*(0 + 3)) + var 1*(((0 - 1) + 1)*((0 - 1) + 2)*((0 - 1) + 3))
      + var 2*(((0 - 2) + 1)*((0 - 2) + 2)*((0 - 2) + 3)) + var 3*(((0 - 3) + 1)*((0 - 3) + 2)*((0 -
      3) + 3))))
    (6*var 1) rfl

theorem h_second (a b c d : Int) :
    numerator a b c d 2 - 4*numerator a b c d 1 + 6*numerator a b c d 0 = 6*c :=
  poly_eq_of_norm (values [a, b, c, d])
    ((var 0*((2 + 1)*(2 + 2)*(2 + 3)) + var 1*(((2 - 1) + 1)*((2 - 1) + 2)*((2 - 1) + 3)) + var
      2*(((2 - 2) + 1)*((2 - 2) + 2)*((2 - 2) + 3)) + var 3*(((2 - 3) + 1)*((2 - 3) + 2)*((2 - 3) +
      3))) - 4*(var 0*((1 + 1)*(1 + 2)*(1 + 3)) + var 1*(((1 - 1) + 1)*((1 - 1) + 2)*((1 - 1) + 3))
      + var 2*(((1 - 2) + 1)*((1 - 2) + 2)*((1 - 2) + 3)) + var 3*(((1 - 3) + 1)*((1 - 3) + 2)*((1 -
      3) + 3))) + 6*(var 0*((0 + 1)*(0 + 2)*(0 + 3)) + var 1*(((0 - 1) + 1)*((0 - 1) + 2)*((0 - 1) +
      3)) + var 2*(((0 - 2) + 1)*((0 - 2) + 2)*((0 - 2) + 3)) + var 3*(((0 - 3) + 1)*((0 - 3) +
      2)*((0 - 3) + 3))))
    (6*var 2) rfl

theorem h_last (a b c d : Int) :
    numerator a b c d (-1) = -6*d :=
  poly_eq_of_norm (values [a, b, c, d])
    ((var 0*(((-1) + 1)*((-1) + 2)*((-1) + 3)) + var 1*((((-1) - 1) + 1)*(((-1) - 1) + 2)*(((-1) -
      1) + 3)) + var 2*((((-1) - 2) + 1)*(((-1) - 2) + 2)*(((-1) - 2) + 3)) + var 3*((((-1) - 3) +
      1)*(((-1) - 3) + 2)*(((-1) - 3) + 3))))
    (-6*var 3) rfl

theorem reeve_volume (r : Int) :
    det 1 0 1 0 1 1 0 0 r = r :=
  poly_eq_of_norm (values [r])
    ((1*(1*var 0 - 1*0) - 0*(0*var 0 - 1*0) + 1*(0*0 - 1*0)))
    (var 0) rfl

theorem reeve_shear_volume (x r y : Int) :
    det 1 0 (1+x*r) 0 1 (1+y*r) 0 0 r = r :=
  poly_eq_of_norm (values [x, r, y])
    ((1*(1*var 1 - (1 + var 2*var 1)*0) - 0*(0*var 1 - (1 + var 2*var 1)*0) + (1 + var 0*var 1)*(0*0
      - 1*0)))
    (var 1) rfl

theorem box_degree (j r : Int) :
    j+(r-j)+(r-j)+j = 2*r :=
  poly_eq_of_norm (values [j, r])
    (var 0 + (var 1 - var 0) + (var 1 - var 0) + var 0)
    (2*var 1) rfl

theorem box_height {j r : Int} (p : 0 < j) (h : j < r) :
    0 < r-j ∧ r-j < r := by
  refine ⟨gap_pos h,lt_of_gap ?_⟩
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, ineg_add, ineg_neg, ← iadd_assoc,
    iadd_neg_right, izero_add]
  exact p

/-! At height z the three nonvertical face inequalities in the
unit Reeve tetrahedron are rx ≥ z, ry ≥ z and r(x+y) ≤ r+z. -/

def Slice (r z x y : Int) := z ≤ r*x ∧ z ≤ r*y ∧ r*(x+y) ≤ r+z

theorem slice_coordinate {r z x : Int} (hr : 0 < r) (hz : 0 < z) (h : z ≤ r*x) :
    1 ≤ x := by
  have e : 0 < r*x := by
    have k := ilt_add_pos_nonneg hz (isub_nonneg_of_le h)
    rw [Int.sub_eq_add_neg, iadd_comm (r*x), ← iadd_assoc, iadd_neg_right, izero_add] at k
    exact k
  exact show 0 < x from unscale_lt hr (by rw [imul_zero]; exact e)

theorem no_middle_layer {r z x y : Int} (hz : 0 < z) (hr : z < r) :
    ¬ Slice r z x y := by
  intro h
  have pos := ilt_add_pos_nonneg hz (pos_nonneg (gap_pos hr))
  rw [Int.sub_eq_add_neg, iadd_comm r, ← iadd_assoc, iadd_neg_right, izero_add] at pos
  have k := imul_le_left (pos_nonneg pos)
    (iadd_le_iadd_af (slice_coordinate pos hz h.1) (slice_coordinate pos hz h.2.1))
  rw [imul_add, imul_one] at k
  have t := isub_nonneg_of_le (ile_trans_af k h.2.2)
  rw [show r+z-(r+r) = z-r from
    poly_eq_of_norm (values [r, z])
      (var 0 + var 1 - (var 0 + var 0))
      (var 1 - var 0) rfl
    ] at t
  exact exclude_le hr (ile_of_sub_nonneg t)

theorem top_vertex {r x y : Int} (hr : 0 < r) (h : Slice r r x y) :
    x = 1 ∧ y = 1 := by
  have k : r*x+r*y ≤ r+r := by rw [← imul_add]; exact h.2.2
  have e := ile_antisymm k (iadd_le_iadd_af h.1 h.2.1)
  have contact (a b : Int) (hb : r ≤ r*b) (s : r*a+r*b = r+r) (ha : r ≤ r*a) :
      a = 1 := by
    have u := iadd_le_iadd_af (ile_refl_af (r*a)) hb
    rw [s] at u
    have v := ile_antisymm u (iadd_le_iadd_af ha (ile_refl_af r))
    exact imul_cancel_ne_zero_af (pos_ne hr) ((iadd_right_cancel v).trans (imul_one _).symm)
  exact ⟨contact x y h.2.1 e h.1, contact y x h.1 ((iadd_comm _ _).trans e) h.2.1⟩

theorem reeve_hstar (r t : Int) :
    reeve r t = numerator 1 0 (r-1) 0 t :=
  poly_eq_of_norm (values [r, t])
    (((var 0*var 1*var 1*var 1 + 6*var 1*var 1 + (12 - var 0)*var 1 + 6)))
    ((1*((var 1 + 1)*(var 1 + 2)*(var 1 + 3)) + 0*(((var 1 - 1) + 1)*((var 1 - 1) + 2)*((var 1 - 1)
      + 3)) + (var 0 - 1)*(((var 1 - 2) + 1)*((var 1 - 2) + 2)*((var 1 - 2) + 3)) + 0*(((var 1 - 3)
      + 1)*((var 1 - 3) + 2)*((var 1 - 3) + 3)))) rfl

theorem reeve_split (r t : Int) :
    reeve r t = simplex t + (r-1)*simplex (t-2) :=
  poly_eq_of_norm (values [r, t])
    (((var 0*var 1*var 1*var 1 + 6*var 1*var 1 + (12 - var 0)*var 1 + 6)))
    (((var 1 + 1)*(var 1 + 2)*(var 1 + 3)) + (var 0 - 1)*(((var 1 - 2) + 1)*((var 1 - 2) + 2)*((var
      1 - 2) + 3))) rfl

theorem reeve_empty (r : Int) :
    reeve r 1 = 24 :=
  poly_eq_of_norm (values [r])
    (((var 0*1*1*1 + 6*1*1 + (12 - var 0)*1 + 6)))
    (24) rfl

theorem reeve_no_interior (r : Int) :
    inside r 1 = 0 :=
  poly_eq_of_norm (values [r])
    (((var 0*1*1*1 - 6*1*1 + (12 - var 0)*1 - 6)))
    (0) rfl

theorem reeve_codegree_two (r : Int) :
    inside r 2 = 6*(r-1) :=
  poly_eq_of_norm (values [r])
    (((var 0*2*2*2 - 6*2*2 + (12 - var 0)*2 - 6)))
    (6*(var 0 - 1)) rfl

theorem reeve_double (r : Int) :
    reeve r 2 = 6*(r+9) :=
  poly_eq_of_norm (values [r])
    (((var 0*2*2*2 + 6*2*2 + (12 - var 0)*2 + 6)))
    (6*(var 0 + 9)) rfl

theorem reeve_boundary (r t : Int) :
    reeve r t - inside r t = 12*(t*t+1) :=
  poly_eq_of_norm (values [r, t])
    (((var 0*var 1*var 1*var 1 + 6*var 1*var 1 + (12 - var 0)*var 1 + 6)) - ((var 0*var 1*var 1*var
      1 - 6*var 1*var 1 + (12 - var 0)*var 1 - 6)))
    (12*(var 1*var 1 + 1)) rfl

theorem reeve_interior (r t : Int) :
    inside r t = simplex (t-4)+(r-1)*simplex (t-2) :=
  poly_eq_of_norm (values [r, t])
    (((var 0*var 1*var 1*var 1 - 6*var 1*var 1 + (12 - var 0)*var 1 - 6)))
    ((((var 1 - 4) + 1)*((var 1 - 4) + 2)*((var 1 - 4) + 3)) + (var 0 - 1)*(((var 1 - 2) + 1)*((var
      1 - 2) + 2)*((var 1 - 2) + 3))) rfl

theorem reeve_height_gain (r k t : Int) :
    reeve (r+k) t - reeve r t = k*(t-1)*t*(t+1) :=
  poly_eq_of_norm (values [r, k, t])
    ((((var 0 + var 1)*var 2*var 2*var 2 + 6*var 2*var 2 + (12 - (var 0 + var 1))*var 2 + 6)) -
      ((var 0*var 2*var 2*var 2 + 6*var 2*var 2 + (12 - var 0)*var 2 + 6)))
    (var 1*(var 2 - 1)*var 2*(var 2 + 1)) rfl

theorem reeve_linear_from_counts (r : Int) :
    12*(12-r) = 8*(reeve r 1 + inside r 1) - (reeve r 2 + inside r 2) :=
  poly_eq_of_norm (values [r])
    (12*(12 - var 0))
    (8*(((var 0*1*1*1 + 6*1*1 + (12 - var 0)*1 + 6)) + ((var 0*1*1*1 - 6*1*1 + (12 - var 0)*1 - 6)))
      - (((var 0*2*2*2 + 6*2*2 + (12 - var 0)*2 + 6)) + ((var 0*2*2*2 - 6*2*2 + (12 - var 0)*2 -
      6)))) rfl

theorem height_recovery {r s : Int} (h : reeve r 2 = reeve s 2) : r = s := by
  rw [reeve_double, reeve_double] at h
  exact iadd_right_cancel (imul_cancel_ne_zero_af (by decide : (6 : Int) ≠ 0) h)

theorem negative_linear_iff (r : Int) : 12-r < 0 ↔ 12 < r := by
  have e : 0-(12-r) = r-12 :=
    poly_eq_of_norm (values [r])
      (0 - (12 - var 0))
      (var 0 - 12) rfl
  constructor
  · intro h
    have k := gap_pos h
    rw [e] at k
    exact lt_of_gap k
  · intro h
    apply lt_of_gap
    rw [e]
    exact gap_pos h

theorem negative_linear {r : Int} (h : 13 ≤ r) : 12-r < 0 := by
  apply (negative_linear_iff r).mpr
  exact h

theorem positive_codegree {r : Int} (h : 1 < r) : 0 < inside r 2 := by
  rw [reeve_codegree_two]
  exact imul_pos_af (by decide) (gap_pos h)

theorem reeve_hstar_unique {r a b c d : Int}
    (h : ∀ t, numerator a b c d t = reeve r t) :
    a = 1 ∧ b = 0 ∧ c = r-1 ∧ d = 0 := by
  have k (t : Int) := (h t).trans (reeve_hstar r t)
  have ha := k 0
  rw [h_initial, h_initial] at ha
  have hb := h_first a b c d
  rw [k, k, h_first] at hb
  have hc := h_second a b c d
  rw [k, k, k, h_second] at hc
  have hd := k (-1)
  rw [h_last, h_last] at hd
  have p : (6 : Int) ≠ 0 := by decide
  exact ⟨imul_cancel_ne_zero_af p ha, imul_cancel_ne_zero_af p hb.symm,
    imul_cancel_ne_zero_af p hc.symm, imul_cancel_ne_zero_af (by decide : (-6 : Int) ≠ 0) hd⟩

end ExactCert7.Ehrhart

namespace ExactCert7.Partitions

open PExpr Finite

/-! ## Euler's paired pentagonal exponents

pent k is twice the exponent at signed index k. The recurrence below
constructs the half in integers before any use of parity. -/

def pent (k : Int) := k*(3*k-1)
def omega : Nat → Int
  | 0 => 0
  | n+1 => omega n + (3*Int.ofNat n+1)

theorem pent_forward (k : Int) :
    pent (k+1) - pent k = 2*(3*k+1) :=
  poly_eq_of_norm (values [k])
    (((var 0 + 1)*(3*(var 0 + 1) - 1)) - (var 0*(3*var 0 - 1)))
    (2*(3*var 0 + 1)) rfl

theorem pent_backward (k : Int) :
    pent (-k-1) - pent (-k) = 2*(3*k+2) :=
  poly_eq_of_norm (values [k])
    (((-var 0 - 1)*(3*(-var 0 - 1) - 1)) - ((-var 0)*(3*(-var 0) - 1)))
    (2*(3*var 0 + 2)) rfl

theorem pent_pair (k : Int) :
    pent (-k) - pent k = 2*k :=
  poly_eq_of_norm (values [k])
    (((-var 0)*(3*(-var 0) - 1)) - (var 0*(3*var 0 - 1)))
    (2*var 0) rfl

theorem pent_pair_sum (k : Int) :
    pent (-k) + pent k = 6*k*k :=
  poly_eq_of_norm (values [k])
    (((-var 0)*(3*(-var 0) - 1)) + (var 0*(3*var 0 - 1)))
    (6*var 0*var 0) rfl

theorem pent_interlace (k : Int) :
    pent (k+1) - pent (-k) = 2*(2*k+1) :=
  poly_eq_of_norm (values [k])
    (((var 0 + 1)*(3*(var 0 + 1) - 1)) - ((-var 0)*(3*(-var 0) - 1)))
    (2*(2*var 0 + 1)) rfl

theorem pent_discriminant (k : Int) :
    12*pent k + 1 = sq (6*k-1) :=
  poly_eq_of_norm (values [k])
    (12*(var 0*(3*var 0 - 1)) + 1)
    (((6*var 0 - 1)*(6*var 0 - 1))) rfl

theorem pent_secant (x y : Int) :
    pent x - pent y = (x-y)*(3*(x+y)-1) :=
  poly_eq_of_norm (values [x, y])
    ((var 0*(3*var 0 - 1)) - (var 1*(3*var 1 - 1)))
    ((var 0 - var 1)*(3*(var 0 + var 1) - 1)) rfl

theorem pent_add (x y : Int) :
    pent (x+y) = pent x + pent y + 6*x*y :=
  poly_eq_of_norm (values [x, y])
    (((var 0 + var 1)*(3*(var 0 + var 1) - 1)))
    ((var 0*(3*var 0 - 1)) + (var 1*(3*var 1 - 1)) + 6*var 0*var 1) rfl

theorem pent_parallelogram (x y : Int) :
    pent (x+y) + pent (x-y) = 2*pent x + 6*y*y :=
  poly_eq_of_norm (values [x, y])
    (((var 0 + var 1)*(3*(var 0 + var 1) - 1)) + ((var 0 - var 1)*(3*(var 0 - var 1) - 1)))
    (2*(var 0*(3*var 0 - 1)) + 6*var 1*var 1) rfl

theorem pent_even (k : Int) :
    pent (2*k) = 2*k + 4*pent k :=
  poly_eq_of_norm (values [k])
    (((2*var 0)*(3*(2*var 0) - 1)))
    (2*var 0 + 4*(var 0*(3*var 0 - 1))) rfl

theorem pent_odd (k : Int) :
    pent (2*k+1) = 4*pent k + 14*k+2 :=
  poly_eq_of_norm (values [k])
    (((2*var 0 + 1)*(3*(2*var 0 + 1) - 1)))
    (4*(var 0*(3*var 0 - 1)) + 14*var 0 + 2) rfl

theorem pent_step (k : Int) :
    pent (k+1) = pent k + 2*(3*k+1) :=
  poly_eq_of_norm (values [k])
    (((var 0 + 1)*(3*(var 0 + 1) - 1)))
    ((var 0*(3*var 0 - 1)) + 2*(3*var 0 + 1)) rfl

theorem generalized_pentagonal (n : Nat) :
    2*omega n = Int.ofNat n*(3*Int.ofNat n-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 2*(omega n+(3*Int.ofNat n+1)) = pent (Int.ofNat n+1)
    rw [imul_add, ih, pent_step]
    rfl

theorem negative_index (n : Nat) : 2*(omega n+Int.ofNat n) = pent (-Int.ofNat n) := by
  rw [imul_add, generalized_pentagonal]
  have h := pent_pair (Int.ofNat n)
  change pent (Int.ofNat n) + 2*Int.ofNat n = _
  rw [← h, Int.sub_eq_add_neg, iadd_comm (pent (Int.ofNat n)), iadd_assoc, iadd_neg_left, iadd_zero]

theorem exponent_test (n : Nat) : 24*omega n+1 = sq (6*Int.ofNat n-1) := by
  rw [← pent_discriminant, ← show 2*omega n = pent (Int.ofNat n) from generalized_pentagonal n,
    ← imul_assoc]
  rfl

theorem pair_order {k : Int} (h : 0 < k) : pent k < pent (-k) := by
  apply lt_of_gap
  rw [pent_pair]
  exact imul_pos_af (by decide) h

theorem interlace {k : Int} (h : 0 ≤ k) : pent (-k) < pent (k+1) := by
  apply lt_of_gap
  rw [pent_interlace]
  exact imul_pos_af (by decide) (ilt_add_nonneg_pos (imul_nonneg_af (by decide) h) (by decide))

theorem exponent_increasing (n : Nat) : omega n < omega (n+1) := by
  apply lt_of_gap
  change 0 < omega n + (3*Int.ofNat n+1) - omega n
  rw [Int.sub_eq_add_neg, iadd_comm (omega n), iadd_assoc, iadd_neg_right, iadd_zero]
  exact ilt_add_nonneg_pos (imul_nonneg_af (by decide) (ile_nonneg_ofNat _)) (by decide)

/-! ## Ferrers diagrams

Use zero-based cells. A pair of profiles is conjugate when a cell
is present exactly when its transpose is present. The equivalence
forces both profiles to be weakly decreasing. -/

abbrev Profile := Nat → Nat
def Conjugate (r c : Profile) := ∀ i j, j < r i ↔ i < c j
def Fits (r : Profile) (h w : Nat) := (∀ i, r i ≤ w) ∧ (∀ i, h ≤ i → r i = 0)
def Durfee (r : Profile) (k : Nat) := ∀ i, i < k → k ≤ r i
def Shape := Nat → Nat → Prop
def transpose (s : Shape) (i j : Nat) := s j i
def Lower (s : Shape) := ∀ i j a b, a ≤ i → b ≤ j → s i j → s a b

theorem transpose_involution (s : Shape) (i j : Nat) :
    transpose (transpose s) i j ↔ s i j := Iff.rfl

theorem transpose_lower {s : Shape} (h : Lower s) : Lower (transpose s) :=
  fun i j a b p q => h j i b a q p

theorem conjugate_symm {r c : Profile} (h : Conjugate r c) : Conjugate c r :=
  fun i j => (h j i).symm

private theorem profile_le {u v : Nat} (h : ∀ j, j < u → j < v) : u ≤ v :=
  Nat.le_of_not_lt fun p => Nat.ne_of_lt (h v p) rfl

theorem row_decreasing {r c : Profile} (h : Conjugate r c) {i j : Nat} (k : i ≤ j) :
    r j ≤ r i :=
  profile_le fun t ht => (h i t).mpr (Nat.lt_of_le_of_lt k ((h j t).mp ht))

theorem column_decreasing {r c : Profile} (h : Conjugate r c) {i j : Nat} (k : i ≤ j) :
    c j ≤ c i := row_decreasing (conjugate_symm h) k

theorem diagram_lower {r c : Profile} (h : Conjugate r c) :
    Lower (fun i j => j < r i) :=
  fun _ _ _ _ hi hj cell => Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hj cell)
    (row_decreasing h hi)

theorem conjugate_unique {r c d : Profile} (h : Conjugate r c) (k : Conjugate r d)
    (j : Nat) : c j = d j :=
  Nat.le_antisymm (profile_le fun i e => (k i j).mp ((h i j).mpr e))
    (profile_le fun i e => (h i j).mp ((k i j).mpr e))

theorem ferrers_involution {r c s : Profile} (h : Conjugate r c) (k : Conjugate c s)
    (i : Nat) : s i = r i := conjugate_unique k (conjugate_symm h) i

theorem transpose_inclusion {r c s d : Profile} (h : Conjugate r c) (k : Conjugate s d)
    (inc : ∀ i, r i ≤ s i) (j : Nat) : c j ≤ d j :=
  profile_le fun i e => (k i j).mp (Nat.lt_of_lt_of_le ((h i j).mpr e) (inc i))

theorem column_bound {r c : Profile} (h : Conjugate r c) {n : Nat}
    (stop : ∀ i, n ≤ i → r i = 0) (j : Nat) : c j ≤ n := by
  apply Nat.le_of_not_lt
  intro p
  have k := (h n j).mpr p
  rw [stop n (Nat.le_refl n)] at k
  exact Nat.not_lt_zero j k

theorem column_stop {r c : Profile} (h : Conjugate r c) {n : Nat}
    (bound : ∀ i, r i ≤ n) (j : Nat) (k : n ≤ j) : c j = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact profile_le fun i p => False.elim (Nat.not_le_of_lt ((h i j).mpr p)
    (Nat.le_trans (bound i) k))

theorem fits_transpose {r c : Profile} (h : Conjugate r c) (m n : Nat) :
    Fits r m n ↔ Fits c n m :=
  ⟨fun p => ⟨column_bound h p.2,column_stop h p.1⟩,
    fun p => ⟨column_bound (conjugate_symm h) p.2,column_stop (conjugate_symm h) p.1⟩⟩

theorem first_column {r c : Profile} (h : Conjugate r c) (i : Nat) :
    r i = 0 ↔ c 0 ≤ i := by
  constructor
  · intro e
    apply Nat.le_of_not_lt
    intro k
    have p := (h i 0).mpr k
    rw [e] at p
    exact Nat.not_lt_zero _ p
  · intro e
    exact Nat.eq_zero_of_le_zero (Nat.le_of_not_lt fun k => Nat.not_le_of_lt ((h i 0).mp k) e)

theorem durfee_transpose {r c : Profile} (h : Conjugate r c) {k : Nat}
    (d : Durfee r k) : Durfee c k :=
  fun i e => profile_le fun j p => (h j i).mp (Nat.lt_of_lt_of_le e (d j p))

theorem durfee_criterion {r c : Profile} (h : Conjugate r c) (k : Nat) :
    Durfee r (k+1) ↔ k < r k :=
  ⟨fun d => d k (Nat.lt_succ_self k),
    fun p _ e => Nat.le_trans p (row_decreasing h (Nat.le_of_lt_succ e))⟩

theorem diagonal_invariant {r c : Profile} (h : Conjugate r c) (k : Nat) :
    k < r k ↔ k < c k := h k k

def cell (r : Profile) (i j : Nat) : Int := if j < r i then 1 else 0

theorem cell_swap {r c : Profile} (h : Conjugate r c) (i j : Nat) :
    cell r i j = cell c j i := by
  unfold cell
  by_cases e : j < r i
  · rw [ite_eq_left e, ite_eq_left ((h i j).mp e)]
  · rw [ite_eq_right e, ite_eq_right (fun a => e ((h i j).mpr a))]

theorem ferrers_size {r c : Profile} (h : Conjugate r c) (is js : List Nat) :
    total is (fun i => total js (cell r i)) = total js (fun j => total is (cell c j)) := by
  induction is with
  | nil => exact (total_zero js).symm
  | cons i is ih =>
    change total js (cell r i) + total is (fun a => total js (cell r a)) =
      total js (fun j => cell c j i + total is (cell c j))
    rw [total_add, ih, total_congr js (cell_swap h i)]

/-! The column algorithm scans rows until the first missing cell.
A bound on the number of rows supplies an exact stopping time. -/

def columns (r : Profile) : Nat → Profile
  | 0 => fun _ => 0
  | n+1 => fun j => if j < r 0 then columns (fun k => r (k+1)) n j + 1 else 0

theorem construct_conjugate (r : Profile) (n : Nat)
    (dec : ∀ i j, i ≤ j → r j ≤ r i)
    (stop : ∀ i, n ≤ i → r i = 0) : Conjugate r (columns r n) := by
  induction n generalizing r with
  | zero =>
    intro i j
    rw [stop i (Nat.zero_le _)]
    exact ⟨fun a => False.elim (Nat.not_lt_zero _ a),
      fun a => False.elim (Nat.not_lt_zero _ a)⟩
  | succ n ih =>
    have h := ih (fun k => r (k+1)) (fun i j e => dec _ _ (Nat.succ_le_succ e))
      (fun i e => stop _ (Nat.succ_le_succ e))
    intro i j
    change j < r i ↔ i < (if j < r 0 then columns (fun k => r (k+1)) n j + 1 else 0)
    by_cases e : j < r 0
    · rw [ite_eq_left e]
      cases i with
      | zero => exact ⟨fun _ => Nat.succ_pos _,fun _ => e⟩
      | succ i =>
        exact ⟨fun a => Nat.succ_lt_succ ((h i j).mp a),
          fun a => (h i j).mpr (Nat.lt_of_succ_lt_succ a)⟩
    · rw [ite_eq_right e]
      exact ⟨fun a => False.elim (e (Nat.lt_of_lt_of_le a (dec 0 i (Nat.zero_le i)))),
        fun a => False.elim (Nat.not_lt_zero _ a)⟩

theorem columns_involutive {r : Profile} {m n : Nat}
    (dec : ∀ i j, i ≤ j → r j ≤ r i) (fit : Fits r m n) (i : Nat) :
    columns (columns r m) n i = r i := by
  have h := construct_conjugate r m dec fit.2
  exact ferrers_involution h (construct_conjugate _ n (fun _ _ => column_decreasing h)
    (column_stop h fit.1)) i

theorem columns_stable {r : Profile} {m n : Nat}
    (dec : ∀ i j, i ≤ j → r j ≤ r i) (stop : ∀ i, m ≤ i → r i = 0)
    (bound : m ≤ n) (j : Nat) : columns r m j = columns r n j :=
  conjugate_unique (construct_conjugate r m dec stop)
    (construct_conjugate r n dec (fun i h => stop i (Nat.le_trans bound h))) j

end ExactCert7.Partitions

namespace ExactCert7.Fields

open PExpr
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-! ## A binomial proof in prime characteristic

Represent residue classes by integers and state equality as existence
of an integer multiple of the modulus. Primality is the prime-element
condition in the integers. No quotient construction is needed. -/

def Divides (p a : Int) := ∃ z : Int, a = p*z
def ModEq (p a b : Int) := Divides p (a-b)
def Prime (p : Int) := 1 < p ∧ ∀ a b, Divides p (a*b) → Divides p a ∨ Divides p b

theorem factor_sum {p a b : Int} (h : Divides p a) (k : Divides p b) : Divides p (a+b) := by
  rcases h with ⟨s,rfl⟩
  rcases k with ⟨t,rfl⟩
  exact ⟨s+t,(imul_add _ _ _).symm⟩

theorem factor_scale {p a : Int} (h : Divides p a) (b : Int) : Divides p (b*a) := by
  rcases h with ⟨s,rfl⟩
  exact ⟨b*s, by rw [← imul_assoc, imul_comm b p, imul_assoc]⟩

theorem factor_chain {p a b : Int} (h : Divides p a) (k : Divides a b) : Divides p b := by
  rcases k with ⟨s,rfl⟩
  rw [imul_comm]
  exact factor_scale h s

theorem prime_cancel {p a b : Int} (hp : Prime p) (ha : ¬ Divides p a)
    (h : Divides p (a*b)) : Divides p b :=
  Or.elim (hp.2 _ _ h) (fun e => False.elim (ha e)) id

theorem positive_multiple {p a : Int} (hp : 0 < p) (ha : 0 < a) (h : Divides p a) :
    p ≤ a := by
  rcases h with ⟨z,e⟩
  rw [e] at ha ⊢
  have hz : 0 < z := unscale_lt hp (by rw [imul_zero]; exact ha)
  have k := imul_le_left (pos_nonneg hp) (show 1 ≤ z from hz)
  rw [imul_one] at k
  exact k

theorem short_nonmultiple {p a : Int} (ha : 0 < a) (h : a < p) : ¬ Divides p a := by
  intro e
  have k := ilt_add_pos_nonneg ha (pos_nonneg (gap_pos h))
  rw [Int.sub_eq_add_neg, iadd_comm p, ← iadd_assoc, iadd_neg_right, izero_add] at k
  exact exclude_le h (positive_multiple k ha e)

theorem residue_refl (p x : Int) : ModEq p x x := ⟨0,(isub_self x).trans (imul_zero p).symm⟩

theorem residue_symm {p a b : Int} (h : ModEq p a b) : ModEq p b a := by
  rcases h with ⟨s,e⟩
  exact ⟨-s, by rw [imul_neg, ← e, Int.sub_eq_add_neg, Int.sub_eq_add_neg, ineg_add,
    ineg_neg, iadd_comm]⟩

theorem residue_trans {p a b c : Int} (h : ModEq p a b) (k : ModEq p b c) :
    ModEq p a c := by
  have e : a-b+(b-c) = a-c :=
    poly_eq_of_norm (values [a, b, c])
      (var 0 - var 1 + (var 1 - var 2))
      (var 0 - var 2) rfl
  unfold ModEq
  rw [← e]
  exact factor_sum h k

theorem residue_sum {p a b c d : Int} (h : ModEq p a b) (k : ModEq p c d) :
    ModEq p (a+c) (b+d) := by
  unfold ModEq
  rw [Int.sub_eq_add_neg, ineg_add, iadd_four_swap]
  exact factor_sum h k

theorem residue_product {p a b c d : Int} (h : ModEq p a b) (k : ModEq p c d) :
    ModEq p (a*c) (b*d) := by
  have e : a*c-b*d = c*(a-b)+b*(c-d) :=
    poly_eq_of_norm (values [a, c, b, d])
      (var 0*var 1 - var 2*var 3)
      (var 1*(var 0 - var 2) + var 2*(var 1 - var 3)) rfl
  unfold ModEq
  rw [e]
  exact factor_sum (factor_scale h c) (factor_scale k b)

theorem residue_cancel {p a b c : Int} (hp : Prime p) (hc : ¬ Divides p c)
    (h : ModEq p (c*a) (c*b)) : ModEq p a b := by
  unfold ModEq at h
  rw [← imul_sub] at h
  exact prime_cancel hp hc h

theorem inverse_unique {p a x y : Int} (h : ModEq p (a*x) 1)
    (k : ModEq p (a*y) 1) : ModEq p x y := by
  have u := residue_product (residue_refl p x) (residue_symm k)
  have v := residue_product h (residue_refl p y)
  rw [imul_one, ← imul_assoc, imul_comm x a] at u
  rw [ione_mul] at v
  exact residue_trans u v

def power (x : Int) : Nat → Int
  | 0 => 1
  | n+1 => x*power x n

theorem power_product (x y : Int) (n : Nat) :
    power (x*y) n = power x n * power y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change x*y*power (x*y) n = x*power x n*(y*power y n)
    rw [ih, imul_four_swap]

theorem power_sum (x : Int) (m n : Nat) : power x (m+n) = power x m * power x n := by
  induction n with
  | zero => exact (imul_one _).symm
  | succ n ih =>
    change x*power x (m+n) = power x m*(x*power x n)
    rw [ih, ← imul_assoc, imul_comm x, imul_assoc]

theorem power_compose (x : Int) (m n : Nat) : power x (m*n) = power (power x m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, power_sum, ih, imul_comm]
    rfl

theorem residue_power {p x y : Int} (h : ModEq p x y) (n : Nat) :
    ModEq p (power x n) (power y n) := by
  induction n with
  | zero => exact residue_refl _ _
  | succ n ih => exact residue_product h ih

theorem prime_no_nilpotent {p x : Int} (hp : Prime p) (hx : ¬ Divides p x)
    (n : Nat) : ¬ Divides p (power x n) := by
  induction n with
  | zero => exact short_nonmultiple (by decide : (0 : Int) < 1) hp.1
  | succ n ih => exact fun h => ih (prime_cancel hp hx h)

/-! Pascal rows extended by zero. The identity for marking a chosen
element gives divisibility of every inner coefficient in a prime row. -/

def rise (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | k+1 => f k + f (k+1)

def unitRow : Nat → Int
  | 0 => 1
  | _+1 => 0

def bin : Nat → Nat → Int
  | 0 => unitRow
  | n+1 => rise (bin n)

theorem row_left (n : Nat) : bin n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

theorem row_outside (n j : Nat) : bin n (n+1+j) = 0 := by
  induction n generalizing j with
  | zero => rw [Nat.succ_add]; rfl
  | succ n ih =>
    rw [Nat.succ_add]
    change bin n (n+1+j) + bin n (n+1+(j+1)) = 0
    rw [ih, ih]
    rfl

theorem row_right (n : Nat) : bin n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change bin n n + bin n (n+1+0) = 1
    rw [ih, row_outside]
    rfl

theorem marked (n k : Nat) :
    Int.ofNat (k+1)*bin (n+1) (k+1) = Int.ofNat (n+1)*bin n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => exact imul_zero _
  | succ n ih =>
    cases k with
    | zero =>
      change 1*(bin (n+1) 0 + bin (n+1) 1) = (Int.ofNat (n+1)+1)*bin (n+1) 0
      have e := ih 0
      rw [row_left, imul_one, show Int.ofNat (0+1) = (1 : Int) from rfl, ione_mul] at e
      rw [row_left, e, ione_mul, imul_one, iadd_comm]
    | succ k =>
      change (Int.ofNat (k+1)+1)*(bin (n+1) (k+1) + bin (n+1) (k+2)) =
        (Int.ofNat (n+1)+1)*(bin n k + bin n (k+1))
      rw [imul_add, iadd_mul _ _ (bin (n+1) (k+1)), ione_mul, ih k,
        show Int.ofNat (k+1)+1 = Int.ofNat (k+2) from rfl, ih (k+1),
        iadd_mul, ione_mul, imul_add, iadd_assoc, iadd_assoc,
        iadd_comm (bin (n+1) (k+1))]
      rfl

theorem inner_coefficient {n k : Nat} (hp : Prime (Int.ofNat (n+1))) (h : k < n) :
    Divides (Int.ofNat (n+1)) (bin (n+1) (k+1)) := by
  have pos : 0 < Int.ofNat (k+1) := (ilt_iff_exists_succ _ _).mpr ⟨k,(izero_add _).symm⟩
  have lt : Int.ofNat (k+1) < Int.ofNat (n+1) := by
    have lift (a b : Nat) (u : a ≤ b) : ∃ m, a+m = b := by
      induction u with
      | refl => exact ⟨0,rfl⟩
      | step _ ih =>
        rcases ih with ⟨m,hm⟩
        exact ⟨m+1, by rw [← Nat.add_assoc, hm]⟩
    rcases lift (k+2) (n+1) (Nat.succ_le_succ h) with ⟨m,e⟩
    apply (ilt_iff_exists_succ _ _).mpr
    exact ⟨m, by rw [← e, Nat.succ_add (k+1)]; rfl⟩
  exact prime_cancel hp (short_nonmultiple pos lt) ⟨bin n k,marked n k⟩

/-- Homogeneous evaluation through degree n, using Horner's rule in y. -/
def value (x y : Int) (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | n+1 => y*value x y f n + power x (n+1)*f (n+1)

theorem rise_eval (x y : Int) (f : Nat → Int) (n : Nat) :
    value x y (rise f) (n+1) = (x+y)*value x y f n + power x (n+1)*f (n+1) := by
  induction n with
  | zero =>
    change y*f 0 + x*1*(f 0 + f 1) = (x+y)*f 0 + x*1*f 1
    rw [imul_one, imul_add, iadd_mul, iadd_comm (x*f 0) (y*f 0), iadd_assoc]
  | succ n ih =>
    change y*value x y (rise f) (n+1) + x*power x (n+1)*(f (n+1)+f (n+2)) =
      (x+y)*(y*value x y f n + power x (n+1)*f (n+1)) + x*power x (n+1)*f (n+2)
    rw [ih]
    have h (a b c d : Int) :
        y*((x+y)*a+b*c)+x*b*(c+d) = (x+y)*(y*a+b*c)+x*b*d :=
      poly_eq_of_norm (values [y, x, a, b, c, d])
        (var 0*((var 1 + var 0)*var 2 + var 3*var 4) + var 1*var 3*(var 4 + var 5))
        ((var 1 + var 0)*(var 0*var 2 + var 3*var 4) + var 1*var 3*var 5) rfl
    exact h _ _ _ _

theorem binomial (x y : Int) (n : Nat) : value x y (bin n) n = power (x+y) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change value x y (rise (bin n)) (n+1) = (x+y)*power (x+y) n
    rw [rise_eval, ih, row_outside n 0, imul_zero, iadd_zero]

theorem mixed_vanish {p : Int} (x y : Int) (f : Nat → Int) (n : Nat)
    (h : ∀ k, k < n → Divides p (f (k+1))) :
    ModEq p (value x y f n) (power y n * f 0) := by
  induction n with
  | zero =>
    change ModEq p (f 0) (1*f 0)
    rw [ione_mul]
    exact residue_refl _ _
  | succ n ih =>
    have k := residue_product (residue_refl p y) (ih (fun j hj =>
      h j (Nat.lt_trans hj (Nat.lt_succ_self n))))
    have t : ModEq p (power x (n+1)*f (n+1)) 0 := by
      unfold ModEq
      rw [show ∀ a : Int, a-0 = a from fun _ => iadd_zero _]
      exact factor_scale (h n (Nat.lt_succ_self n)) _
    have e := residue_sum k t
    rw [iadd_zero, ← imul_assoc] at e
    exact e

theorem freshmans_dream {n : Nat} (hp : Prime (Int.ofNat (n+1))) (x y : Int) :
    ModEq (Int.ofNat (n+1)) (power (x+y) (n+1)) (power x (n+1)+power y (n+1)) := by
  have h := mixed_vanish x y (bin (n+1)) n (fun _ e => inner_coefficient hp e)
  rw [row_left, imul_one] at h
  rw [← binomial]
  change ModEq _ (y*value x y (bin (n+1)) n + power x (n+1)*bin (n+1) (n+1)) _
  rw [row_right, imul_one, iadd_comm]
  exact residue_sum (residue_refl _ _) (residue_product (residue_refl _ _) h)

theorem frobenius_twice {n : Nat} (hp : Prime (Int.ofNat (n+1))) (x y : Int) :
    ModEq (Int.ofNat (n+1)) (power (x+y) ((n+1)*(n+1)))
      (power x ((n+1)*(n+1)) + power y ((n+1)*(n+1))) := by
  rw [power_compose, power_compose x, power_compose y]
  exact residue_trans (residue_power (freshmans_dream hp x y) _) (freshmans_dream hp _ _)

/-! Small characteristics as explicit quotient witnesses and the
obstructions in the composite rings of residues modulo four and six. -/

theorem characteristic_two (x y : Int) : ModEq 2 (sq (x+y)) (sq x + sq y) := by
  refine ⟨x*y,?_⟩
  exact
    poly_eq_of_norm (values [x, y])
      (((var 0 + var 1)*(var 0 + var 1)) - ((var 0*var 0) + (var 1*var 1)))
      (2*(var 0*var 1)) rfl

def cube (x : Int) := x*x*x
def fifth (x : Int) := sq x*cube x

theorem characteristic_three (x y : Int) : ModEq 3 (cube (x+y)) (cube x + cube y) := by
  refine ⟨x*y*(x+y),?_⟩
  exact
    poly_eq_of_norm (values [x, y])
      (((var 0 + var 1)*(var 0 + var 1)*(var 0 + var 1)) - ((var 0*var 0*var 0) + (var 1*var 1*var
        1)))
      (3*(var 0*var 1*(var 0 + var 1))) rfl

theorem characteristic_five (x y : Int) : ModEq 5 (fifth (x+y)) (fifth x + fifth y) := by
  refine ⟨x*y*(x+y)*(sq x+x*y+sq y),?_⟩
  exact
    poly_eq_of_norm (values [x, y])
      ((((var 0 + var 1)*(var 0 + var 1))*((var 0 + var 1)*(var 0 + var 1)*(var 0 + var 1))) -
        (((var 0*var 0)*(var 0*var 0*var 0)) + ((var 1*var 1)*(var 1*var 1*var 1))))
      (5*(var 0*var 1*(var 0 + var 1)*((var 0*var 0) + var 0*var 1 + (var 1*var 1)))) rfl

theorem fourth_defect (x y : Int) :
    sq (sq (x+y)) - (sq (sq x) + sq (sq y)) = 4*(cube x*y+x*cube y+sq x*sq y)+2*sq x*sq y :=
  poly_eq_of_norm (values [x, y])
    (((((var 0 + var 1)*(var 0 + var 1)))*(((var 0 + var 1)*(var 0 + var 1)))) - ((((var 0*var
      0))*((var 0*var 0))) + (((var 1*var 1))*((var 1*var 1)))))
    (4*((var 0*var 0*var 0)*var 1 + var 0*(var 1*var 1*var 1) + (var 0*var 0)*(var 1*var 1)) +
      2*(var 0*var 0)*(var 1*var 1)) rfl

theorem composite_middle : ¬ Divides 4 (bin 4 2) := by
  rintro ⟨z,h⟩
  apply short_nonmultiple (p := 4) (by decide : (0 : Int) < 2) (by decide)
  refine ⟨z-1,?_⟩
  rw [imul_sub, ← h]
  rfl

theorem fourth_power_zero : ModEq 4 (power (1+1) 4) 0 := ⟨4,rfl⟩

theorem characteristic_four_failure :
    ¬ ModEq 4 (power (1+1) 4) (power 1 4 + power 1 4) := by
  intro h
  have k := residue_trans (residue_symm h) fourth_power_zero
  exact short_nonmultiple (p := 4) (by decide : (0 : Int) < 2) (by decide) k

theorem zero_divisor_six : ¬ ModEq 6 2 0 ∧ ¬ ModEq 6 3 0 ∧ ModEq 6 (2*3) 0 :=
  ⟨short_nonmultiple (p := 6) (by decide : (0 : Int) < 2) (by decide),
   short_nonmultiple (p := 6) (by decide : (0 : Int) < 3) (by decide), ⟨1,rfl⟩⟩

theorem nonunit_of_annihilator {p a b : Int} (nz : ¬ ModEq p b 0)
    (h : ModEq p (a*b) 0) : ¬ ∃ c, ModEq p (a*c) 1 := by
  rintro ⟨c,k⟩
  have u := residue_product (residue_symm k) (residue_refl p b)
  have v := residue_product h (residue_refl p c)
  rw [ione_mul, imul_assoc, imul_comm c b, ← imul_assoc] at u
  rw [izero_mul] at v
  exact nz (residue_trans u v)

theorem no_inverse_two_mod_six : ¬ ∃ x, ModEq 6 (2*x) 1 :=
  nonunit_of_annihilator zero_divisor_six.2.1 zero_divisor_six.2.2

theorem crt_idempotents : ModEq 6 (sq 3) 3 ∧ ModEq 6 (sq 4) 4 ∧
    ModEq 6 (3*4) 0 ∧ ModEq 6 (3+4) 1 :=
  ⟨⟨1,rfl⟩,⟨2,rfl⟩,⟨2,rfl⟩,⟨1,rfl⟩⟩

def combine (a b : Int) := 3*a+4*b

theorem crt_recovery (a b : Int) : ModEq 2 (combine a b) a ∧ ModEq 3 (combine a b) b := by
  refine ⟨⟨a+2*b,?_⟩,⟨a+b,?_⟩⟩
  · exact
      poly_eq_of_norm (values [a, b])
        ((3*var 0 + 4*var 1) - var 0)
        (2*(var 0 + 2*var 1)) rfl
  · exact
      poly_eq_of_norm (values [a, b])
        ((3*var 0 + 4*var 1) - var 1)
        (3*(var 0 + var 1)) rfl

theorem crt_product (a b c d : Int) :
    ModEq 6 (combine a b * combine c d) (combine (a*c) (b*d)) := by
  refine ⟨a*c+2*a*d+2*b*c+2*b*d,?_⟩
  exact
    poly_eq_of_norm (values [a, b, c, d])
      ((3*var 0 + 4*var 1)*(3*var 2 + 4*var 3) - (3*(var 0*var 2) + 4*(var 1*var 3)))
      (6*(var 0*var 2 + 2*var 0*var 3 + 2*var 1*var 2 + 2*var 1*var 3)) rfl

end ExactCert7.Fields

namespace ExactCert7.Ramanujan
open PExpr
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-! ## The partition product

The coefficient of degree n in f(q)/(1−qᵏ) only needs the first n+1
terms of the geometric series for k ≥ 1. The extra index in extend
bounds this finite sum. Stabilization yields the usual recurrence
distinguishing partitions with and without a largest part k.
-/

def extend (k : Nat) (f : Nat → Nat) : Nat → Nat → Nat
  | 0, n => f n
  | fuel+1, n =>
    if Nat.ble k n then f n + extend k f fuel (n-k) else f n

def parts : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | k+1, n => extend (k+1) (parts k) n n

def p (n : Nat) := parts n n

theorem geometric_stable (k : Nat) (f : Nat → Nat) {n t : Nat} (h : n ≤ t) :
    extend (k+1) f (t+1) n = extend (k+1) f t n := by
  induction t generalizing n with
  | zero =>
    rw [Nat.eq_zero_of_le_zero h]
    rfl
  | succ t ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have le := Nat.le_trans (Nat.sub_le n k) (Nat.le_of_succ_le_succ h)
      conv => lhs; rw [extend]
      conv => rhs; rw [extend]
      rw [Nat.succ_sub_succ, ih le]

theorem geometric_truncation (k : Nat) (f : Nat → Nat) (n t : Nat) :
    extend (k+1) f (n+t) n = extend (k+1) f n n := by
  induction t with
  | zero => rfl
  | succ t ih => exact (geometric_stable k f (Nat.le_add_right n t)).trans ih

private theorem remove_part (n k : Nat) : n+k-k = n := by
  induction k with
  | zero => rfl
  | succ k ih => exact (Nat.succ_sub_succ (n+k) k).trans ih

theorem largest_part_recurrence (k n : Nat) :
    parts (k+1) (n+(k+1)) = parts k (n+(k+1)) + parts (k+1) n := by
  change extend (k+1) (parts k) (n+k+1) (n+(k+1)) = _
  rw [extend, Nat.ble_eq_true_of_le (Nat.le_add_left (k+1) n), ite_eq_left rfl,
      remove_part, geometric_truncation]
  rfl

theorem empty_partition (k : Nat) : parts k 0 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem single_row (n : Nat) : p (n+1) = parts n (n+1)+1 := by
  have h := largest_part_recurrence n 0
  rw [Nat.zero_add, empty_partition] at h
  exact h

theorem coin_monotone (k n : Nat) :
    parts k (n+(k+1)) ≤ parts (k+1) (n+(k+1)) := by
  rw [largest_part_recurrence]
  exact Nat.le_add_right _ _

theorem append_largest_part (k n : Nat) :
    parts (k+1) n ≤ parts (k+1) (n+(k+1)) := by
  rw [largest_part_recurrence]
  exact Nat.le_add_left _ _

/-! ## Arithmetic of the dissection classes

The residue r in each progression mn+r solves 24r ≡ 1 modulo m.
The multiplication witnesses are signed so that reverse implications
and intersections need no truncated subtraction.
-/

abbrev Multiple := Fields.Divides
abbrev InClass (m r n : Int) := Fields.ModEq m n r

theorem residue_elimination (n r : Int) :
    n-r = r*(24*n-1) - n*(24*r-1) :=
  poly_eq_of_norm (values [n,r]) (var 0-var 1)
    (var 1*(24*var 0-1)-var 0*(24*var 1-1)) rfl

theorem shifting_residue (n r : Int) :
    24*n-1 = 24*(n-r)+(24*r-1) :=
  poly_eq_of_norm (values [n,r]) (24*var 0-1)
    (24*(var 0-var 1)+(24*var 1-1)) rfl

theorem progression_iff {m r s : Int} (h : 24*r-1 = m*s) (n : Int) :
    Multiple m (24*n-1) ↔ InClass m r n := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨r*u-n*s, ?_⟩
    rw [residue_elimination, hu, h, imul_sub, ← imul_assoc, ← imul_assoc n,
        imul_comm r m, imul_comm n m, imul_assoc, imul_assoc m n]
  · rintro ⟨u, hu⟩
    refine ⟨24*u+s, ?_⟩
    rw [shifting_residue n r, hu, h, imul_add, ← imul_assoc, imul_comm 24 m, imul_assoc]

theorem five_class (n : Int) : Multiple 5 (24*n-1) ↔ InClass 5 4 n :=
  progression_iff (s := 19) rfl n

theorem seven_class (n : Int) : Multiple 7 (24*n-1) ↔ InClass 7 5 n :=
  progression_iff (s := 17) rfl n

theorem eleven_class (n : Int) : Multiple 11 (24*n-1) ↔ InClass 11 6 n :=
  progression_iff (s := 13) rfl n

theorem square_classes (n : Int) :
    (Multiple 25 (24*n-1) ↔ InClass 25 24 n) ∧
    (Multiple 49 (24*n-1) ↔ InClass 49 47 n) ∧
    (Multiple 121 (24*n-1) ↔ InClass 121 116 n) :=
  ⟨progression_iff (s := 23) rfl n, progression_iff (s := 23) rfl n,
    progression_iff (s := 23) rfl n⟩

theorem combine_disjoint {m p a b x : Int} (h : a*m+b*p = 1)
    (hm : Multiple m x) (hp : Multiple p x) : Multiple (m*p) x := by
  obtain ⟨u, hu⟩ := hm
  obtain ⟨v, hv⟩ := hp
  refine ⟨a*v+b*u, ?_⟩
  calc
    x = (a*m+b*p)*x := by rw [h, ione_mul]
    _ = a*m*(p*v)+b*p*(m*u) := by rw [← hv, ← hu, iadd_mul]
    _ = m*p*(a*v+b*u) :=
      poly_eq_of_norm (values [m,p,a,b,u,v])
        (var 2*var 0*(var 1*var 5)+var 3*var 1*(var 0*var 4))
        (var 0*var 1*(var 2*var 5+var 3*var 4)) rfl

theorem simultaneous_class {n : Int} (h5 : InClass 5 4 n)
    (h7 : InClass 7 5 n) (h11 : InClass 11 6 n) : InClass 385 369 n := by
  have h35 : Multiple 35 (24*n-1) :=
    combine_disjoint (a := 3) (b := -2) rfl ((five_class n).mpr h5) ((seven_class n).mpr h7)
  have h385 : Multiple 385 (24*n-1) :=
    combine_disjoint (a := -5) (b := 16) rfl h35 ((eleven_class n).mpr h11)
  exact (progression_iff (m := 385) (r := 369) (s := 23) rfl n).mp h385

/-! ## Triangular coefficient certificates

After restricting a product to mn+r, multiplication by a series
supported on multiples of m, with constant coefficient 1, has a
unit lower triangular matrix. Its off-diagonal entries are w n i.
Cancelling this factor preserves divisibility coefficient by coefficient.
-/

def lower (w f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => lower w f n + w n*f n

def divisiblePrefix (m : Int) (f : Nat → Int) : Nat → Prop
  | 0 => True
  | n+1 => divisiblePrefix m f n ∧ Multiple m (f n)

theorem lower_divisible {m : Int} {f : Nat → Int} {n : Nat}
    (h : divisiblePrefix m f n) (w : Nat → Int) : Multiple m (lower w f n) := by
  induction n with
  | zero => exact ⟨0, (imul_zero _).symm⟩
  | succ n ih =>
    obtain ⟨u, hu⟩ := ih h.1
    obtain ⟨v, hv⟩ := h.2
    refine ⟨u+w n*v, ?_⟩
    rw [lower, hu, hv, imul_add, ← imul_assoc (w n), imul_comm (w n), imul_assoc]

theorem cancel_lower {m : Int} {f : Nat → Int} {n : Nat} (w : Nat → Int)
    (h : divisiblePrefix m f n) (hg : Multiple m (f n + lower w f n)) :
    Multiple m (f n) := by
  obtain ⟨u, hu⟩ := lower_divisible h w
  obtain ⟨v, hv⟩ := hg
  refine ⟨v-u, ?_⟩
  rw [imul_sub, ← hv, ← hu, Int.sub_eq_add_neg, iadd_assoc, iadd_neg_right, iadd_zero]

theorem cancel_dissection {m : Int} {f : Nat → Int} (w : Nat → Nat → Int)
    (hg : ∀ n, Multiple m (f n + lower (w n) f n)) (n : Nat) :
    Multiple m (f n) := by
  have h : ∀ k, divisiblePrefix m f k := by
    intro k
    induction k with
    | zero => exact True.intro
    | succ k ih => exact ⟨ih, cancel_lower (w k) ih (hg k)⟩
  exact (h (n+1)).2

def progression (m r n : Nat) := Int.ofNat (p (m*n+r))

/-! Write E(q) = ∏(1−qᵏ). For each coefficient only finitely many
factors contribute. timesBinomial multiplies by (1−qᵏ)ᵉ. In euler e n,
all factors of degree greater than n are omitted. -/

def timesBinomial (k : Nat) (f : Nat → Int) : Nat → Nat → Int
  | 0, n => f n
  | e+1, n =>
    if Nat.ble k n then timesBinomial k f e n - timesBinomial k f e (n-k)
    else timesBinomial k f e n

def factors (e : Nat) : Nat → Nat → Int
  | 0, 0 => 1
  | 0, _+1 => 0
  | k+1, n => timesBinomial (k+1) (factors e k) e n

def euler (e n : Nat) := factors e n n
def row (e n i : Nat) := euler e (n-i)
def sparse (m e n : Nat) := if n % m == 0 then euler e (n/m) else 0

theorem constant_factor (k e : Nat) (f : Nat → Int) :
    timesBinomial (k+1) f e 0 = f 0 := by
  induction e with
  | zero => rfl
  | succ e ih => exact ih

theorem unit_product (e k : Nat) : factors e k 0 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => exact (constant_factor k e (factors e k)).trans ih

private def relationFive (f : Nat → Int) (n : Nat) :=
  f n + lower (row 6 n) f n = 5*sparse 5 5 n

/-- Coefficient form of E(q)^6 ∑ p(5n+4)qⁿ = 5 E(q^5)^5. -/
def FiveIdentity (n : Nat) := relationFive (progression 5 4) n

theorem five_dissection (h : ∀ n, FiveIdentity n) (n : Nat) :
    Multiple 5 (progression 5 4 n) := by
  apply cancel_dissection (row 6) _ n
  intro k
  exact ⟨sparse 5 5 k, h k⟩

def shift (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => f n

private def relationSeven (f : Nat → Int) (n : Nat) :=
  f n + lower (row 8 n) f n =
    7*(sparse 7 3 n + lower (row 4 n) (sparse 7 3) n) + 49*shift (sparse 7 7) n

/-- After clearing E(q)^8 the numerator is
7 E(q)^4 E(q^7)^3 + 49 q E(q^7)^7. -/
def SevenIdentity (n : Nat) := relationSeven (progression 7 5) n

theorem seven_dissection (h : ∀ n, SevenIdentity n) (n : Nat) :
    Multiple 7 (progression 7 5 n) := by
  apply cancel_dissection (row 8) _ n
  intro k
  refine ⟨sparse 7 3 k + lower (row 4 k) (sparse 7 3) k + 7*shift (sparse 7 7) k, ?_⟩
  rw [imul_add, ← imul_assoc]
  exact h k

/-- Two coefficient certificates suffice at eleven. The first is the
Frobenius reduction of E(q)^11 to E(q^11), multiplied by the partition
series. The second controls the 11n+6 coefficients of E(q)^10. -/
theorem eleven_dissection
    (hf : ∀ n, Multiple 11 (progression 11 6 n + lower (row 1 n) (progression 11 6) n
      - euler 10 (11*n+6)))
    (he : ∀ n, Multiple 11 (euler 10 (11*n+6))) (n : Nat) :
    Multiple 11 (progression 11 6 n) := by
  apply cancel_dissection (row 1) _ n
  intro k
  obtain ⟨u, hu⟩ := hf k
  obtain ⟨v, hv⟩ := he k
  refine ⟨u+v, ?_⟩
  rw [imul_add, ← hu, ← hv, Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero]

/-! ## Computed coefficients

These checks use the partition product itself. The all-index
dissection theorems above state their coefficient hypotheses explicitly.
-/

theorem five_window :
    p 4 = 5 ∧ p 9 = 30 ∧ p 14 = 135 ∧ p 19 = 490 ∧ p 24 = 1575 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem five_residues (f : Nat → Nat)
    (t : f 4 = 5 ∧ f 9 = 30 ∧ f 14 = 135 ∧ f 19 = 490 ∧ f 24 = 1575)
    (n : Nat) (h : n < 5) : f (5*n+4) % 5 = 0 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := t
  cases n with
  | zero =>
    change f 4 % 5 = 0
    rw [h0]
  | succ n =>
    replace h := Nat.lt_of_succ_lt_succ h
    cases n with
    | zero =>
      change f 9 % 5 = 0
      rw [h1]
    | succ n =>
      replace h := Nat.lt_of_succ_lt_succ h
      cases n with
      | zero =>
        change f 14 % 5 = 0
        rw [h2]
      | succ n =>
        replace h := Nat.lt_of_succ_lt_succ h
        cases n with
        | zero =>
          change f 19 % 5 = 0
          rw [h3]
        | succ n =>
          replace h := Nat.lt_of_succ_lt_succ h
          cases n with
          | zero =>
            change f 24 % 5 = 0
            rw [h4]
          | succ n => exact False.elim (Nat.not_lt_zero n (Nat.lt_of_succ_lt_succ h))

theorem ramanujan_five (n : Nat) (h : n < 5) : p (5*n+4) % 5 = 0 :=
  five_residues p five_window n h

theorem seven_window :
    p 5 = 7 ∧ p 12 = 77 ∧ p 19 = 490 ∧ p 26 = 2436 :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem seven_residues (f : Nat → Nat)
    (t : f 5 = 7 ∧ f 12 = 77 ∧ f 19 = 490 ∧ f 26 = 2436)
    (n : Nat) (h : n < 4) : f (7*n+5) % 7 = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := t
  cases n with
  | zero =>
    change f 5 % 7 = 0
    rw [h0]
  | succ n =>
    replace h := Nat.lt_of_succ_lt_succ h
    cases n with
    | zero =>
      change f 12 % 7 = 0
      rw [h1]
    | succ n =>
      replace h := Nat.lt_of_succ_lt_succ h
      cases n with
      | zero =>
        change f 19 % 7 = 0
        rw [h2]
      | succ n =>
        replace h := Nat.lt_of_succ_lt_succ h
        cases n with
        | zero =>
          change f 26 % 7 = 0
          rw [h3]
        | succ n => exact False.elim (Nat.not_lt_zero n (Nat.lt_of_succ_lt_succ h))

theorem ramanujan_seven (n : Nat) (h : n < 4) : p (7*n+5) % 7 = 0 :=
  seven_residues p seven_window n h

theorem eleven_window :
    p 6 = 11 ∧ p 17 = 297 ∧ p 28 = 3718 :=
  ⟨rfl, rfl, rfl⟩

private theorem eleven_residues (f : Nat → Nat)
    (t : f 6 = 11 ∧ f 17 = 297 ∧ f 28 = 3718)
    (n : Nat) (h : n < 3) : f (11*n+6) % 11 = 0 := by
  obtain ⟨h0, h1, h2⟩ := t
  cases n with
  | zero =>
    change f 6 % 11 = 0
    rw [h0]
  | succ n =>
    replace h := Nat.lt_of_succ_lt_succ h
    cases n with
    | zero =>
      change f 17 % 11 = 0
      rw [h1]
    | succ n =>
      replace h := Nat.lt_of_succ_lt_succ h
      cases n with
      | zero =>
        change f 28 % 11 = 0
        rw [h2]
      | succ n => exact False.elim (Nat.not_lt_zero n (Nat.lt_of_succ_lt_succ h))

theorem ramanujan_eleven (n : Nat) (h : n < 3) : p (11*n+6) % 11 = 0 :=
  eleven_residues p eleven_window n h

private theorem five_relation (f : Nat → Int)
    (t : f 0 = 5 ∧ f 1 = 30 ∧ f 2 = 135 ∧ f 3 = 490 ∧ f 4 = 1575) :
    relationFive f 0 ∧ relationFive f 1 ∧ relationFive f 2 ∧ relationFive f 3 ∧ relationFive f 4 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := t
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold relationFive
    rw [h0]
    rfl
  · unfold relationFive
    rw [lower]
    rw [h0, h1]
    rfl
  · unfold relationFive
    rw [lower, lower]
    rw [h0, h1, h2]
    rfl
  · unfold relationFive
    rw [lower, lower, lower]
    rw [h0, h1, h2, h3]
    rfl
  · unfold relationFive
    rw [lower, lower, lower, lower]
    rw [h0, h1, h2, h3, h4]
    rfl

theorem five_dissection_window :
    FiveIdentity 0 ∧ FiveIdentity 1 ∧ FiveIdentity 2 ∧ FiveIdentity 3 ∧ FiveIdentity 4 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := five_window
  apply five_relation (progression 5 4)
  exact ⟨congrArg Int.ofNat h0,
    congrArg Int.ofNat h1,
    congrArg Int.ofNat h2,
    congrArg Int.ofNat h3,
    congrArg Int.ofNat h4⟩

private theorem seven_relation (f : Nat → Int)
    (t : f 0 = 7 ∧ f 1 = 77 ∧ f 2 = 490 ∧ f 3 = 2436) :
    relationSeven f 0 ∧ relationSeven f 1 ∧ relationSeven f 2 ∧ relationSeven f 3 := by
  obtain ⟨h0, h1, h2, h3⟩ := t
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold relationSeven
    rw [h0]
    rfl
  · unfold relationSeven
    rw [lower]
    rw [h0, h1]
    rfl
  · unfold relationSeven
    rw [lower, lower]
    rw [h0, h1, h2]
    rfl
  · unfold relationSeven
    rw [lower, lower, lower]
    rw [h0, h1, h2, h3]
    rfl

theorem seven_dissection_window :
    SevenIdentity 0 ∧ SevenIdentity 1 ∧ SevenIdentity 2 ∧ SevenIdentity 3 := by
  obtain ⟨h0, h1, h2, h3⟩ := seven_window
  apply seven_relation (progression 7 5)
  exact ⟨congrArg Int.ofNat h0,
    congrArg Int.ofNat h1,
    congrArg Int.ofNat h2,
    congrArg Int.ofNat h3⟩

end ExactCert7.Ramanujan

namespace ExactCert7.Primality

open PExpr

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

/-! ## Prime factors and constructive cancellation

Primality here excludes every factorization with both factors exceeding
one. Strong induction on a proposed divisor avoids any choice of a least
prime factor. Divisibility uses natural multipliers throughout.
-/

def Prime (n : Nat) : Prop :=
  1 < n ∧ ∀ a b : Nat, n = a*b → 1 < a → 1 < b → False

def Coprime (a b : Nat) : Prop :=
  ∀ p, Prime p → p ∣ a → p ∣ b → False

private theorem assoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

private theorem dist (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem gap {a b : Nat} (h : a ≤ b) : ∃ k, a+k = b := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | step _ ih =>
    obtain ⟨k,e⟩ := ih
    exact ⟨k+1,by rw [← Nat.add_assoc,e]⟩

private theorem cancelAdd {a b c : Nat} (h : a+b = a+c) : b = c := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ a ih =>
    rw [Nat.succ_add,Nat.succ_add] at h
    exact ih (Nat.succ.inj h)

private theorem chain {a b c : Nat} (h : a ∣ b) (g : b ∣ c) : a ∣ c := by
  obtain ⟨u,r⟩ := h
  obtain ⟨v,s⟩ := g
  exact ⟨u*v,by rw [s,r,assoc]⟩

private theorem divides_sum {p a b : Nat} (h : p ∣ a) (g : p ∣ b) : p ∣ a+b := by
  obtain ⟨u,r⟩ := h
  obtain ⟨v,s⟩ := g
  exact ⟨u+v,by rw [r,s,Nat.mul_add]⟩

private theorem divides_tail {p a b : Nat} (hp : 0 < p)
    (h : p ∣ a) (g : p ∣ a+b) : p ∣ b := by
  obtain ⟨u,r⟩ := h
  obtain ⟨v,s⟩ := g
  have le : p*u ≤ p*v := by rw [← r, ← s]; exact Nat.le_add_right a b
  obtain ⟨w,e⟩ := gap (Nat.le_of_mul_le_mul_left le hp)
  rw [← e, Nat.mul_add, ← r] at s
  exact ⟨w,cancelAdd s⟩

theorem proper_factor_smaller {a b : Nat} (ha : 0 < a) (hb : 1 < b) : a < a*b := by
  have h := Nat.mul_lt_mul_of_pos_left hb ha
  rw [Nat.mul_one] at h
  exact h

theorem prime_factor_induction {P : Nat → Prop} (seed : ∀ p, Prime p → P p)
    (inheritance : ∀ a b, 1 < a → 1 < b → P a → P (a*b))
    (n : Nat) (hn : 1 < n) (deny : P n → False) : False := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    apply deny
    apply seed
    refine ⟨hn, ?_⟩
    intro a b h ha hb
    have smaller : a < n := by rw [h]; exact proper_factor_smaller (Nat.zero_lt_of_lt ha) hb
    exact ih a smaller ha (fun pa => deny (by rw [h]; exact inheritance a b ha hb pa))

theorem coprime_excludes_common {a b d : Nat} (cop : Coprime a b)
    (ha : d ∣ a) (hb : d ∣ b) : d ≤ 1 := by
  apply Nat.le_of_not_gt
  intro hd
  induction d using Nat.strongRecOn with
  | ind d ih =>
    apply cop d _ ha hb
    refine ⟨hd, ?_⟩
    intro u v h hu hv
    have du : u ∣ d := ⟨v,h⟩
    have lt : u < d := by rw [h]; exact proper_factor_smaller (Nat.zero_lt_of_lt hu) hv
    exact ih u lt (chain du ha) (chain du hb) hu

theorem coprime_swap {a b : Nat} (h : Coprime a b) : Coprime b a :=
  fun p hp pb pa => h p hp pa pb

theorem coprime_remainder {a b : Nat} (h : Coprime a (a+b)) : Coprime a b :=
  fun p hp pa pb => h p hp pa (divides_sum pa pb)

/-- Simultaneous reduction of a product equation a s = b t.
Removing a from b shortens the Euclidean descent. To exchange the
roles of a and b, recover the new cofactor by cancelling b. -/
theorem coprime_product_cancel {a b t : Nat} (ha : 0 < a)
    (cop : Coprime a b) (div : a ∣ b*t) : a ∣ t := by
  have descent (n : Nat) : ∀ x y z : Nat, x+y = n → 0 < x → Coprime x y → x ∣ y*z → x ∣ z := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x y z sum hx c h
      rcases Nat.eq_zero_or_pos y with zero|hy
      · rw [zero] at c
        have le := coprime_excludes_common c (show x ∣ x from ⟨1,(Nat.mul_one x).symm⟩)
          (show x ∣ 0 from ⟨0,rfl⟩)
        have eq := Nat.le_antisymm le hx
        exact ⟨z,by rw [eq,Nat.one_mul]⟩
      rcases Nat.le_total x y with xy|yx
      · obtain ⟨k,e⟩ := gap xy
        rw [← e] at c h
        rw [dist] at h
        have small : x+k < n := by rw [e,← sum]; exact Nat.lt_add_of_pos_left hx
        exact ih (x+k) small x k z rfl hx (coprime_remainder c)
          (divides_tail hx (Nat.dvd_mul_right x z) h)
      · obtain ⟨k,e⟩ := gap yx
        obtain ⟨w,hw⟩ := h
        have f : y ∣ x*w := ⟨z,hw.symm⟩
        have small : y+k < n := by rw [e,← sum]; exact Nat.lt_add_of_pos_right hy
        rw [← e] at c f
        rw [dist] at f
        obtain ⟨u,hu⟩ := ih (y+k) small y k w rfl hy (coprime_remainder (coprime_swap c))
          (divides_tail hy (Nat.dvd_mul_right y w) f)
        refine ⟨u,Nat.eq_of_mul_eq_mul_left hy ?_⟩
        rw [hw,hu,← assoc,← assoc,Nat.mul_comm x y]
  exact descent (a+b) a b t rfl ha cop div

theorem prime_divisor_unique {p q : Nat} (hp : Prime p) (hq : Prime q) (div : p ∣ q) :
    p = q := by
  obtain ⟨k,hk⟩ := div
  rcases Nat.lt_or_ge 1 k with gt|le
  · exact False.elim (hq.2 p k hk hp.1 gt)
  rcases Nat.eq_zero_or_pos k with z|pos
  · have h := hq.1
    rw [hk,z,Nat.mul_zero] at h
    exact False.elim (Nat.not_lt_zero _ h)
  rw [hk,Nat.le_antisymm le pos,Nat.mul_one]

theorem prime_avoided {p x : Nat} (hp : Prime p) (h : ¬ p ∣ x) : Coprime p x := by
  intro q hq div qx
  exact h (prime_divisor_unique hq hp div ▸ qx)

theorem prime_divides_other {p x y : Nat} (hp : Prime p) (h : ¬ p ∣ x)
    (div : p ∣ x*y) : p ∣ y :=
  coprime_product_cancel (Nat.zero_lt_of_lt hp.1) (prime_avoided hp h) div

/-! ## Pocklington–Lehmer certificates

For a prime factor p of N let t be a period of a modulo p dividing
both p−1 and N−1. If q divides F and the exponent (N−1)/q does
not return one modulo p, then q cannot divide (N−1)/t. Hence F
divides t. Only the period data and failed power tests are inputs.
-/

def OneMod (x p : Nat) : Prop := ∃ k, x = 1+p*k

theorem one_mod_product {x y p : Nat} (hx : OneMod x p) (hy : OneMod y p) :
    OneMod (x*y) p := by
  obtain ⟨r,e⟩ := hx
  obtain ⟨s,f⟩ := hy
  refine ⟨s+r*y,?_⟩
  rw [e,dist,Nat.one_mul,assoc,Nat.mul_add,← Nat.add_assoc,← f]

theorem period_multiples {a p t : Nat} (cycle : OneMod (a^t) p) (k : Nat) :
    OneMod (a^(t*k)) p := by
  have plus (x y : Nat) : a^(x+y) = a^x * a^y := by
    induction y with
    | zero => rw [Nat.pow_zero,Nat.mul_one,Nat.add_zero]
    | succ y ih => rw [← Nat.add_assoc,Nat.pow_succ,ih,Nat.pow_succ,assoc]
  induction k with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    rw [Nat.mul_succ,plus]
    exact one_mod_product ih cycle

def Exclusion (a E p q : Nat) : Prop :=
  ∀ j, E = q*j → ¬ OneMod (a^j) p

theorem test_excludes_cofactor {a E p q t v : Nat}
    (cycle : OneMod (a^t) p) (factor : E = t*v) (test : Exclusion a E p q) :
    ¬ q ∣ v := by
  rintro ⟨k,hk⟩
  exact test (t*k) (by rw [factor,hk,← assoc,Nat.mul_comm t q,assoc]) (period_multiples cycle k)

theorem period_coprime {a E p t v F : Nat} (cycle : OneMod (a^t) p) (factor : E = t*v)
    (tests : ∀ q, Prime q → q ∣ F → Exclusion a E p q) : Coprime F v :=
  fun q hq qF => test_excludes_cofactor cycle factor (tests q hq qF)

theorem factored_part_in_period {a E p t v F : Nat} (positive : 0 < F)
    (known : F ∣ E) (cycle : OneMod (a^t) p) (factor : E = t*v)
    (tests : ∀ q, Prime q → q ∣ F → Exclusion a E p q) : F ∣ t := by
  apply coprime_product_cancel positive (period_coprime cycle factor tests)
  rw [Nat.mul_comm,← factor]
  exact known

theorem period_forces_residue {a E p t v F : Nat} (positive : 0 < F)
    (known : F ∣ E) (cycle : OneMod (a^t) p) (factor : E = t*v)
    (field : OneMod p t) (tests : ∀ q, Prime q → q ∣ F → Exclusion a E p q) :
    OneMod p F := by
  obtain ⟨u,e⟩ := factored_part_in_period positive known cycle factor tests
  obtain ⟨w,f⟩ := field
  exact ⟨u*w,by rw [f,e,assoc]⟩

theorem residue_lower_bound {p F : Nat} (hp : 1 < p) (h : OneMod p F) : F < p := by
  obtain ⟨k,e⟩ := h
  rcases Nat.eq_zero_or_pos k with zero|pos
  · rw [e,zero,Nat.mul_zero] at hp
    exact False.elim (Nat.lt_irrefl 1 hp)
  have le := Nat.mul_le_mul_left F (show 1 ≤ k from pos)
  rw [Nat.mul_one] at le
  rw [e]
  exact Nat.lt_of_le_of_lt le (Nat.lt_add_of_pos_left Nat.zero_lt_one)

theorem all_factors_large {N F : Nat}
    (congruence : ∀ p, Prime p → p ∣ N → OneMod p F) {d : Nat}
    (hd : 1 < d) (div : d ∣ N) : F < d := by
  apply Nat.lt_of_not_ge
  intro le
  apply prime_factor_induction (P := fun p => p ∣ N → F < p) _ _ d hd
    (fun g => Nat.not_lt_of_ge le (g div))
  · exact fun p hp pd => residue_lower_bound hp.1 (congruence p hp pd)
  · intro a b ha hb lower ab
    have ad := chain (Nat.dvd_mul_right a b) ab
    exact Nat.lt_trans (lower ad) (proper_factor_smaller (Nat.zero_lt_of_lt ha) hb)

theorem composite_product_floor {N F : Nat}
    (congruence : ∀ p, Prime p → p ∣ N → OneMod p F) {a b : Nat}
    (split : N = a*b) (ha : 1 < a) (hb : 1 < b) : (F+1)*(F+1) ≤ N := by
  have left := all_factors_large congruence ha (show a ∣ N from ⟨b,split⟩)
  have right := all_factors_large congruence hb (show b ∣ N from ⟨a,by rw [split,Nat.mul_comm]⟩)
  rw [split]
  exact Nat.mul_le_mul left right

theorem pocklington_threshold {N F : Nat} (hn : 1 < N) (size : N < (F+1)*(F+1))
    (congruence : ∀ p, Prime p → p ∣ N → OneMod p F) : Prime N :=
  ⟨hn, fun _ _ split ha hb =>
    Nat.not_lt_of_ge (composite_product_floor congruence split ha hb) size⟩

theorem pocklington_lehmer {E F : Nat} (nontrivial : 0 < E)
    (known : F ∣ E) (size : 1+E < F*F)
    (data : ∀ p, Prime p → p ∣ 1+E → ∃ a t v,
      OneMod (a^t) p ∧ E = t*v ∧ OneMod p t ∧
      ∀ q, Prime q → q ∣ F → Exclusion a E p q) : Prime (1+E) := by
  have positive : 0 < F := by
    rcases Nat.eq_zero_or_pos F with z|h
    · rw [z,Nat.zero_mul] at size
      exact False.elim (Nat.not_lt_zero _ size)
    · exact h
  apply pocklington_threshold (F := F) (Nat.lt_add_of_pos_right nontrivial)
    (Nat.lt_of_lt_of_le size (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)))
  intro p hp div
  obtain ⟨a,t,v,cycle,factor,field,tests⟩ := data p hp div
  exact period_forces_residue positive known cycle factor field tests

theorem threshold_boundary_composite {F : Nat} (h : 0 < F) :
    ¬ Prime ((F+1)*(F+1)) := by
  intro hp
  exact hp.2 _ _ rfl (Nat.succ_lt_succ h) (Nat.succ_lt_succ h)

/-! ## Korselt divisibility

A Carmichael certificate supplies a composite squarefree number and
a predecessor divisibility for every prime factor. The lifting argument
turns local Fermat congruences into a congruence modulo the full product.
-/

def Squarefree (N : Nat) : Prop := ∀ p, Prime p → ¬ p*p ∣ N

def Korselt (N : Nat) : Prop :=
  1 < N ∧ (¬ Prime N) ∧ Squarefree N ∧
  ∀ p, Prime p → p ∣ N → ∀ r, p = 1+r → OneMod N r

private theorem decides_divisor {a : Nat} (ha : 0 < a) (b : Nat) : a ∣ b ∨ ¬ a ∣ b := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    rcases Nat.lt_or_ge b a with lt|le
    · rcases Nat.eq_zero_or_pos b with z|pos
      · exact Or.inl ⟨0,z⟩
      right
      rintro ⟨k,e⟩
      rcases Nat.eq_zero_or_pos k with z|nz
      · rw [e,z,Nat.mul_zero] at pos
        exact Nat.lt_irrefl _ pos
      · have m := Nat.mul_le_mul_left a (show 1 ≤ k from nz)
        rw [Nat.mul_one,← e] at m
        exact Nat.not_lt_of_ge m lt
    obtain ⟨k,e⟩ := gap le
    have small : k < b := by rw [← e]; exact Nat.lt_add_of_pos_left ha
    rcases ih k small with yes|no
    · left
      rw [← e]
      exact divides_sum ⟨1,(Nat.mul_one _).symm⟩ yes
    · right
      intro ab
      rw [← e] at ab
      exact no (divides_tail ha ⟨1,(Nat.mul_one _).symm⟩ ab)

theorem euclid_prime_product {p x y : Nat} (hp : Prime p) (h : p ∣ x*y) :
    p ∣ x ∨ p ∣ y := by
  rcases decides_divisor (Nat.zero_lt_of_lt hp.1) x with yes|no
  · exact Or.inl yes
  · exact Or.inr (prime_divides_other hp no h)

theorem coprime_product_lift {a b d : Nat} (ha : 0 < a) (free : Coprime a b)
    (ad : a ∣ d) (bd : b ∣ d) : a*b ∣ d := by
  obtain ⟨k,e⟩ := bd
  rw [e] at ad
  obtain ⟨u,f⟩ := coprime_product_cancel ha free ad
  exact ⟨u,by rw [e,f,← assoc,Nat.mul_comm b a]⟩

theorem squarefree_factor {a b : Nat} (h : Squarefree (a*b)) : Squarefree a :=
  fun _ hp div => h _ hp (chain div (Nat.dvd_mul_right a b))

theorem squarefree_coprime {a b : Nat} (h : Squarefree (a*b)) : Coprime a b := by
  rintro p hp ⟨x,e⟩ ⟨y,f⟩
  apply h _ hp
  refine ⟨x*y,?_⟩
  rw [e,f,assoc,← assoc x,Nat.mul_comm x p,assoc,assoc]

theorem squarefree_lift {N d : Nat} (hn : 1 < N) (sf : Squarefree N)
    (localDiv : ∀ p, Prime p → p ∣ N → p ∣ d) : N ∣ d := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    rcases decides_divisor (Nat.zero_lt_of_lt hn) d with yes|no
    · exact yes
    apply localDiv N _ ⟨1,(Nat.mul_one N).symm⟩
    refine ⟨hn, ?_⟩
    intro a b split ha hb
    have la : a < N := by rw [split]; exact proper_factor_smaller (Nat.zero_lt_of_lt ha) hb
    have lb : b < N := by rw [split,Nat.mul_comm]; exact proper_factor_smaller (Nat.zero_lt_of_lt hb) ha
    have an : a ∣ N := ⟨b,split⟩
    have bn : b ∣ N := ⟨a,by rw [split,Nat.mul_comm]⟩
    rw [split] at sf no
    have ad := ih a la ha (squarefree_factor sf) (fun p hp div => localDiv p hp (chain div an))
    have bd := ih b lb hb (squarefree_factor (by rw [Nat.mul_comm]; exact sf))
      (fun p hp div => localDiv p hp (chain div bn))
    exact no (coprime_product_lift (Nat.zero_lt_of_lt ha) (squarefree_coprime sf) ad bd)

def Fermat (p a : Nat) : Prop := ∀ r, p = 1+r → p ∣ a ∨ OneMod (a^r) p

theorem korselt_local {N p a : Nat} (h : Korselt N) (hp : Prime p) (pd : p ∣ N)
    (field : Fermat p a) : ∃ k, a^N = a+p*k := by
  obtain ⟨r,hr⟩ := gap (Nat.le_of_lt hp.1)
  obtain ⟨u,hu⟩ := h.2.2.2 p hp pd r hr.symm
  rw [hu,Nat.add_comm 1,Nat.pow_succ]
  rcases field r hr.symm with div|cycle
  · have ap : 0 < a ∨ a = 0 := (Nat.eq_zero_or_pos a).symm
    rcases ap with nonzero|zero
    · have pow : 0 < a^(r*u) := by
        induction r*u with
        | zero => exact Nat.zero_lt_one
        | succ j ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih nonzero
      obtain ⟨w,hw⟩ := gap pow
      obtain ⟨z,hz⟩ := div
      refine ⟨z*w,?_⟩
      rw [← hw,dist,Nat.one_mul,Nat.mul_comm w a,hz,assoc]
    · exact ⟨0,by rw [zero,Nat.mul_zero,Nat.mul_zero]⟩
  · obtain ⟨w,hw⟩ := period_multiples cycle u
    exact ⟨w*a,by rw [hw,dist,Nat.one_mul,assoc]⟩

theorem korselt_suffices {N a : Nat} (h : Korselt N)
    (fields : ∀ p, Prime p → p ∣ N → Fermat p a) : ∃ k, a^N = a + N*k := by
  rcases Nat.eq_zero_or_pos a with z|nz
  · obtain ⟨j,hj⟩ := gap (Nat.le_of_lt h.1)
    exact ⟨0,by rw [← hj,Nat.add_comm 1,Nat.pow_succ,z,Nat.mul_zero,Nat.mul_zero]⟩
  have le : ∀ n, 1 ≤ n → a ≤ a^n := by
    intro n hn
    induction hn with
    | refl => rw [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]; exact Nat.le_refl _
    | @step m _ ih =>
      rw [Nat.pow_succ]
      have e := Nat.mul_le_mul_left (a^m) nz
      rw [Nat.mul_one] at e
      exact Nat.le_trans ih e
  obtain ⟨d,hd⟩ := gap (le N (Nat.le_of_lt h.1))
  have nd : N ∣ d := by
    apply squarefree_lift h.1 h.2.2.1
    intro p hp pd
    obtain ⟨z,hz⟩ := korselt_local h hp pd (fields p hp pd)
    exact ⟨z,cancelAdd (hd.trans hz)⟩
  obtain ⟨k,e⟩ := nd
  exact ⟨k,by rw [← e,hd]⟩

theorem prime_squarefree {p : Nat} (hp : Prime p) : Squarefree p := by
  rintro q hq ⟨k,e⟩
  have qp := prime_divisor_unique hq hp (show q ∣ p from ⟨q*k,by rw [e,assoc]⟩)
  rw [qp,assoc] at e
  have eq := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt hp.1) ((Nat.mul_one p).trans e)
  rcases Nat.eq_zero_or_pos k with z|pos
  · rw [z,Nat.mul_zero] at eq
    exact (by decide : (1 : Nat) ≠ 0) eq
  · have le := Nat.mul_le_mul_left p pos
    rw [Nat.mul_one, ← eq] at le
    exact Nat.not_lt_of_ge le hp.1

theorem squarefree_extend {p m : Nat} (hp : Prime p) (sf : Squarefree m)
    (new : ¬ p ∣ m) : Squarefree (p*m) := by
  intro q hq div
  have qm := chain (Nat.dvd_mul_right q q) div
  rcases euclid_prime_product hq qm with qp|qm
  · have eq := prime_divisor_unique hq hp qp
    rw [eq] at div
    obtain ⟨k,e⟩ := div
    rw [assoc] at e
    exact new ⟨k,Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt hp.1) e⟩
  · obtain ⟨k,e⟩ := qm
    obtain ⟨w,f⟩ := div
    rw [e,← assoc,Nat.mul_comm p q,assoc,assoc] at f
    have g := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt hq.1) f
    have qk := prime_divides_other hq (fun qp => new (prime_divisor_unique hq hp qp ▸ (show q ∣ m from ⟨k,e⟩)))
      (show q ∣ p*k from ⟨w,g⟩)
    apply sf q hq
    obtain ⟨l,h⟩ := qk
    exact ⟨l,by rw [e,h,assoc]⟩

theorem prime_triple_squarefree {p q r : Nat} (hp : Prime p) (hq : Prime q)
    (hr : Prime r) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) : Squarefree (p*(q*r)) := by
  apply squarefree_extend hp (squarefree_extend hq (prime_squarefree hr)
    (fun h => qr (prime_divisor_unique hq hr h)))
  intro h
  rcases euclid_prime_product hp h with x|x
  · exact pq (prime_divisor_unique hp hq x)
  · exact pr (prime_divisor_unique hp hr x)

theorem triple_prime_support {p q r u : Nat} (hp : Prime p) (hq : Prime q)
    (hr : Prime r) (hu : Prime u) (div : u ∣ p*(q*r)) : u = p ∨ u = q ∨ u = r := by
  rcases euclid_prime_product hu div with a|a
  · exact Or.inl (prime_divisor_unique hu hp a)
  rcases euclid_prime_product hu a with b|b
  · exact Or.inr (Or.inl (prime_divisor_unique hu hq b))
  · exact Or.inr (Or.inr (prime_divisor_unique hu hr b))

theorem prime_triple_korselt {x y z : Nat} (hp : Prime (1+x)) (hq : Prime (1+y))
    (hr : Prime (1+z)) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (dx : OneMod ((1+x)*((1+y)*(1+z))) x)
    (dy : OneMod ((1+x)*((1+y)*(1+z))) y)
    (dz : OneMod ((1+x)*((1+y)*(1+z))) z) :
    Korselt ((1+x)*((1+y)*(1+z))) := by
  have qr := Nat.lt_trans hq.1 (proper_factor_smaller (Nat.zero_lt_of_lt hq.1) hr.1)
  refine ⟨Nat.lt_trans hp.1 (proper_factor_smaller (Nat.zero_lt_of_lt hp.1) qr),
    fun prime => prime.2 _ _ rfl hp.1 qr,
    prime_triple_squarefree hp hq hr (fun h => xy (cancelAdd h))
      (fun h => xz (cancelAdd h)) (fun h => yz (cancelAdd h)), ?_⟩
  intro p prime div r e
  rcases triple_prime_support hp hq hr prime div with h|h|h
  · rw [cancelAdd (e.symm.trans h)]
    exact dx
  · rw [cancelAdd (e.symm.trans h)]
    exact dy
  · rw [cancelAdd (e.symm.trans h)]
    exact dz

theorem predecessor_complement {x m : Nat} : OneMod ((1+x)*m) x ↔ OneMod m x := by
  constructor
  · rintro ⟨k,h⟩
    rw [dist,Nat.one_mul,Nat.add_comm m] at h
    rcases Nat.eq_zero_or_pos m with z|pos
    · rw [z,Nat.mul_zero] at h
      exact False.elim (Nat.not_lt_of_ge (show 1+x*k ≤ 0 from Nat.le_of_eq h.symm)
        (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_add_right 1 _)))
    obtain ⟨d,e⟩ := gap pos
    rw [← e] at h
    rw [Nat.add_comm _ (1+d),Nat.add_assoc] at h
    have div : x ∣ d+x*(1+d) := ⟨k,cancelAdd h⟩
    rcases Nat.eq_zero_or_pos x with zero|positive
    · rw [zero,Nat.zero_mul,Nat.zero_mul,Nat.add_zero] at h
      exact ⟨0,by rw [← e,zero,Nat.zero_mul]; exact h⟩
    rw [Nat.add_comm] at div
    obtain ⟨u,hu⟩ := divides_tail positive (Nat.dvd_mul_right x _) div
    exact ⟨u,by rw [← e,hu]⟩
  · intro h
    exact one_mod_product ⟨1, by rw [Nat.mul_one]⟩ h

/-! ## Finite certificates

Bracketing a candidate between consecutive multiples eliminates a
trial divisor using only order. For 561 and 1729 the required trial
divisors for their prime factors are at most four.
-/

theorem between_multiples {n d k : Nat} (lo : d*k < n) (hi : n < d*(k+1)) : ¬ d ∣ n := by
  rintro ⟨u,e⟩
  rcases Nat.lt_or_ge k u with gt|le
  · rw [e] at hi
    exact Nat.not_lt_of_ge (Nat.mul_le_mul_left d gt) hi
  · rw [e] at lo
    exact Nat.not_lt_of_ge (Nat.mul_le_mul_left d le) lo

theorem trial_prime {n m : Nat} (hn : 1 < n) (bound : n < (m+1)*(m+1))
    (steps : ∀ d, 1 < d → d ≤ m → ¬ d ∣ n) : Prime n := by
  refine ⟨hn,?_⟩
  intro a b split ha hb
  have ma := Nat.lt_of_not_ge (fun h => steps a ha h ⟨b,split⟩)
  have mb := Nat.lt_of_not_ge (fun h => steps b hb h ⟨a,by rw [split,Nat.mul_comm]⟩)
  rw [split] at bound
  exact Nat.not_lt_of_ge (Nat.mul_le_mul ma mb) bound

theorem prime_below_twenty_five {n : Nat} (hn : 1 < n) (bound : n < 25)
    (odd : ¬ 2 ∣ n) (triple : ¬ 3 ∣ n) : Prime n := by
  apply trial_prime (m := 4) hn bound
  intro d hd le
  rcases Nat.lt_or_eq_of_le le with small|four
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ small) with two|three
    · rw [Nat.le_antisymm (Nat.le_of_lt_succ two) hd]
      exact odd
    · rw [three]
      exact triple
  · rw [four]
    exact fun h => odd (chain (show 2 ∣ 4 from ⟨2,rfl⟩) h)

private theorem p3 : Prime 3 := by
  apply trial_prime (m := 1) (by decide) (by decide)
  intro d gt le
  exact False.elim (Nat.not_lt_of_ge le gt)

private theorem p7 : Prime 7 :=
  prime_below_twenty_five (by decide) (by decide)
    (between_multiples (k := 3) (by decide) (by decide))
    (between_multiples (k := 2) (by decide) (by decide))

private theorem p11 : Prime 11 :=
  prime_below_twenty_five (by decide) (by decide)
    (between_multiples (k := 5) (by decide) (by decide))
    (between_multiples (k := 3) (by decide) (by decide))

private theorem p13 : Prime 13 :=
  prime_below_twenty_five (by decide) (by decide)
    (between_multiples (k := 6) (by decide) (by decide))
    (between_multiples (k := 4) (by decide) (by decide))

private theorem p17 : Prime 17 :=
  prime_below_twenty_five (by decide) (by decide)
    (between_multiples (k := 8) (by decide) (by decide))
    (between_multiples (k := 5) (by decide) (by decide))

private theorem p19 : Prime 19 :=
  prime_below_twenty_five (by decide) (by decide)
    (between_multiples (k := 9) (by decide) (by decide))
    (between_multiples (k := 6) (by decide) (by decide))

theorem korselt_561 : Korselt 561 :=
  prime_triple_korselt (x := 2) (y := 10) (z := 16)
    p3 p11 p17 (by decide) (by decide) (by decide) ⟨280,rfl⟩ ⟨56,rfl⟩ ⟨35,rfl⟩

theorem korselt_1729 : Korselt 1729 :=
  prime_triple_korselt (x := 6) (y := 12) (z := 18)
    p7 p13 p19 (by decide) (by decide) (by decide) ⟨288,rfl⟩ ⟨144,rfl⟩ ⟨96,rfl⟩

theorem fermat_pseudoprime_not_korselt : ¬ Korselt 341 := by
  intro h
  obtain ⟨k,hk⟩ := h.2.2.2 31
    (trial_prime (m := 5) (by decide) (by decide) (by
      intro d hd le
      rcases Nat.lt_or_eq_of_le le with l|f
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with l|f
        · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with l|f
          · rw [Nat.le_antisymm (Nat.le_of_lt_succ l) hd]
            exact between_multiples (k := 15) (by decide) (by decide)
          · rw [f]
            exact between_multiples (k := 10) (by decide) (by decide)
        · rw [f]
          exact between_multiples (k := 7) (by decide) (by decide)
      · rw [f]
        exact between_multiples (k := 6) (by decide) (by decide)))
    ⟨11,rfl⟩ 30 rfl
  exact between_multiples (n := 340) (d := 30) (k := 11) (by decide) (by decide)
    ⟨k,cancelAdd (show 1+340 = 1+30*k from hk)⟩

theorem fermat_341 : OneMod (2^(10*34)) 341 :=
  period_multiples (a := 2) (t := 10) (p := 341) ⟨3,rfl⟩ 34

theorem base_two_false_positive :
    ∃ n : Nat, OneMod (2^n) (1+n) ∧ ¬ Korselt (1+n) :=
  ⟨10*34,fermat_341,fermat_pseudoprime_not_korselt⟩

/-! ## Chernick's three factors

The modular certificates hold for all m. Only the final step uses
primality, to check squarefreeness and identify the prime divisors.
-/

def chernick (m : Nat) := (1+6*m)*((1+12*m)*(1+18*m))

theorem chernick_first (m : Nat) : OneMod (chernick m) (6*m) := by
  refine ⟨216*m*m+66*m+6, Int.ofNat.inj ?_⟩
  exact
    poly_eq_of_norm (values [Int.ofNat m])
      ((1 + 6*var 0)*((1 + 12*var 0)*(1 + 18*var 0)))
      (1 + 6*var 0*(216*var 0*var 0 + 66*var 0 + 6)) rfl

theorem chernick_second (m : Nat) : OneMod (chernick m) (12*m) := by
  refine ⟨108*m*m+33*m+3, Int.ofNat.inj ?_⟩
  exact
    poly_eq_of_norm (values [Int.ofNat m])
      ((1 + 6*var 0)*((1 + 12*var 0)*(1 + 18*var 0)))
      (1 + 12*var 0*(108*var 0*var 0 + 33*var 0 + 3)) rfl

theorem chernick_third (m : Nat) : OneMod (chernick m) (18*m) := by
  refine ⟨72*m*m+22*m+2, Int.ofNat.inj ?_⟩
  exact
    poly_eq_of_norm (values [Int.ofNat m])
      ((1 + 6*var 0)*((1 + 12*var 0)*(1 + 18*var 0)))
      (1 + 18*var 0*(72*var 0*var 0 + 22*var 0 + 2)) rfl

theorem chernick_korselt {m : Nat} (hm : 0 < m)
    (p : Prime (1+6*m)) (q : Prime (1+12*m)) (r : Prime (1+18*m)) :
    Korselt (chernick m) := by
  have a := Nat.mul_lt_mul_of_pos_right (show 6 < 12 by decide) hm
  have b := Nat.mul_lt_mul_of_pos_right (show 12 < 18 by decide) hm
  exact prime_triple_korselt p q r (Nat.ne_of_lt a) (Nat.ne_of_lt (Nat.lt_trans a b))
    (Nat.ne_of_lt b) (chernick_first m) (chernick_second m) (chernick_third m)

end ExactCert7.Primality
