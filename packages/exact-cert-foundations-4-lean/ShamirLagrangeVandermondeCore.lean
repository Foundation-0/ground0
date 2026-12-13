-- SPDX-License-Identifier: Apache-2.0
import KalmanJosephSchurCore

/-!
# Interpolation and secret sharing over the integers

Use one common denominator, the determinant of the evaluation matrix
with ascending powers in its columns. All reproduction identities still
hold when nodes collide. We need distinctness only for cancellation.

The arithmetic with shares and responses describes polynomial identities.
It makes no distributional or computational security assumptions.
-/

namespace ExactCert4.Shamir

open PExpr

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

/-! ## Expansion down the first column -/

section Matrices

variable {A : Type} [Mul A] [Add A] [Sub A] [OfNat A 1]

def det2 (a b c d : A) := a*d - b*c

def det3 (a b c d e f g h i : A) :=
  a * det2 e f h i - d * det2 b c h i + g * det2 b c e f

def det4 (a b c d e f g h i j k l m n o p : A) :=
  a * det3 f g h j k l n o p - e * det3 b c d j k l n o p +
  i * det3 b c d f g h n o p - m * det3 b c d f g h j k l

def vd2 (a b : A) := det2 1 a 1 b

def vd3 (a b c : A) := det3 1 a (a*a) 1 b (b*b) 1 c (c*c)

def vd4 (a b c d : A) := det4
  1 a (a*a) (a*a*a) 1 b (b*b) (b*b*b)
  1 c (c*c) (c*c*c) 1 d (d*d) (d*d*d)

end Matrices

theorem vd2_product (a b : Int) :
    vd2 a b = b-a :=
  poly_eq_of_norm (values [a,b])
    (vd2 (var 0) (var 1))
    (var 1-var 0) rfl

theorem vd3_product (a b c : Int) :
    vd3 a b c = (b-a)*(c-a)*(c-b) :=
  poly_eq_of_norm (values [a,b,c])
    (vd3 (var 0) (var 1) (var 2))
    ((var 1-var 0)*(var 2-var 0)*(var 2-var 1)) rfl

theorem vd4_product (a b c d : Int) :
    vd4 a b c d = (b-a)*(c-a)*(c-b)*(d-a)*(d-b)*(d-c) :=
  poly_eq_of_norm (values [a,b,c,d])
    (vd4 (var 0) (var 1) (var 2) (var 3))
    ((var 1-var 0)*(var 2-var 0)*(var 2-var 1)*(var 3-var 0)*(var 3-var 1)*(var 3-var 2)) rfl

theorem vd3_strip (a b c : Int) :
    vd3 a b c = (b-a)*(c-a)*vd2 b c := by
  rw [vd3_product, vd2_product]

theorem vd4_strip (a b c d : Int) :
    vd4 a b c d = (b-a)*(c-a)*(d-a)*vd3 b c d := by
  rw [vd4_product, vd3_product]
  exact poly_eq_of_norm (values [(b-a)*(c-a),c-b,d-a,d-b,d-c])
    (var 0*var 1*var 2*var 3*var 4) (var 0*var 2*(var 1*var 3*var 4)) rfl

private theorem product_ne {x y : Int} : x*y ≠ 0 ↔ x ≠ 0 ∧ y ≠ 0 := by
  constructor
  · intro h
    exact ⟨fun e => h (e ▸ izero_mul y), fun e => h (e ▸ imul_zero x)⟩
  · rintro ⟨hx,hy⟩ e
    exact hy (imul_cancel_ne_zero_af hx (e.trans (imul_zero x).symm))

private theorem difference_ne {x y : Int} : y-x ≠ 0 ↔ x ≠ y :=
  ⟨fun h e => h (isub_eq_zero_iff.mpr e.symm), fun h e => h (isub_eq_zero_iff.mp e).symm⟩

theorem vd2_nonzero {a b : Int} : vd2 a b ≠ 0 ↔ a ≠ b := by
  rw [vd2_product]
  exact difference_ne

theorem vd3_nonzero {a b c : Int} :
    vd3 a b c ≠ 0 ↔ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  rw [vd3_strip]
  constructor
  · intro h
    obtain ⟨h1,h2⟩ := product_ne.mp h
    obtain ⟨h3,h4⟩ := product_ne.mp h1
    exact ⟨difference_ne.mp h3, difference_ne.mp h4, vd2_nonzero.mp h2⟩
  · rintro ⟨hab,hac,hbc⟩
    exact product_ne.mpr ⟨product_ne.mpr ⟨difference_ne.mpr hab, difference_ne.mpr hac⟩,
      vd2_nonzero.mpr hbc⟩

theorem vd4_nonzero {a b c d : Int} :
    vd4 a b c d ≠ 0 ↔ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  rw [vd4_strip]
  constructor
  · intro h
    obtain ⟨h1,h2⟩ := product_ne.mp h
    obtain ⟨h3,h4⟩ := product_ne.mp h1
    obtain ⟨h5,h6⟩ := product_ne.mp h3
    exact ⟨difference_ne.mp h5, difference_ne.mp h6, difference_ne.mp h4, vd3_nonzero.mp h2⟩
  · rintro ⟨hab,hac,had,hbc,hbd,hcd⟩
    exact product_ne.mpr ⟨product_ne.mpr ⟨product_ne.mpr ⟨difference_ne.mpr hab,
      difference_ne.mpr hac⟩, difference_ne.mpr had⟩, vd3_nonzero.mpr ⟨hbc,hbd,hcd⟩⟩

private theorem gap_pos {a b : Int} (h : a < b) : 0 < b-a := by
  obtain ⟨k,hk⟩ := (ilt_iff_exists_succ a b).mp h
  apply (ilt_iff_exists_succ _ _).mpr
  refine ⟨k, ?_⟩
  rw [hk, Int.sub_eq_add_neg, iadd_comm a, iadd_assoc, iadd_neg_right, iadd_zero, izero_add]

private theorem gap_trans {a b c : Int} (h : a < b) (g : b < c) : a < c := by
  obtain ⟨k,hk⟩ := (ilt_iff_exists_succ b c).mp g
  have hle : b ≤ c := (izdiff_le_iff_nonneg _ _).mpr ⟨k+1, hk⟩
  exact ile_trans_af h hle

theorem vd2_positive {a b : Int} (h : a < b) : 0 < vd2 a b := by
  rw [vd2_product]
  exact gap_pos h

theorem vd3_positive {a b c : Int} (h : a < b) (g : b < c) : 0 < vd3 a b c := by
  rw [vd3_strip]
  exact imul_pos_af (imul_pos_af (gap_pos h) (gap_pos (gap_trans h g))) (vd2_positive g)

theorem vd4_positive {a b c d : Int} (h : a < b) (g : b < c) (f : c < d) :
    0 < vd4 a b c d := by
  rw [vd4_strip]
  have ac := gap_trans h g
  exact imul_pos_af (imul_pos_af (imul_pos_af (gap_pos h) (gap_pos ac))
    (gap_pos (gap_trans ac f))) (vd3_positive g f)

theorem affine_gap (a b s k : Int) :
    (s+k*b)-(s+k*a) = k*(b-a) :=
  poly_eq_of_norm (values [a,b,s,k])
    ((var 2+var 3*var 1)-(var 2+var 3*var 0))
    (var 3*(var 1-var 0)) rfl

theorem vd2_affine (a b s k : Int) :
    vd2 (s+k*a) (s+k*b) = k * vd2 a b := by
  rw [vd2_product, vd2_product, affine_gap]

theorem vd3_affine (a b c s k : Int) :
    vd3 (s+k*a) (s+k*b) (s+k*c) = k*k*k * vd3 a b c := by
  rw [vd3_product, vd3_product, affine_gap, affine_gap, affine_gap]
  exact poly_eq_of_norm (values [k,b-a,c-a,c-b])
    ((var 0*var 1)*(var 0*var 2)*(var 0*var 3))
    (var 0*var 0*var 0*(var 1*var 2*var 3)) rfl

theorem vd4_affine (a b c d s k : Int) :
    vd4 (s+k*a) (s+k*b) (s+k*c) (s+k*d) = k*k*k*k*k*k * vd4 a b c d := by
  rw [vd4_product, vd4_product, affine_gap, affine_gap, affine_gap, affine_gap, affine_gap, affine_gap]
  exact poly_eq_of_norm (values [k,b-a,c-a,c-b,d-a,d-b,d-c])
    ((var 0*var 1)*(var 0*var 2)*(var 0*var 3)*(var 0*var 4)*(var 0*var 5)*(var 0*var 6))
    (var 0*var 0*var 0*var 0*var 0*var 0*(var 1*var 2*var 3*var 4*var 5*var 6)) rfl

theorem vd2_swap (a b : Int) : vd2 b a = -vd2 a b := by
  rw [vd2_product, vd2_product]
  exact poly_eq_of_norm (values [a,b]) (var 0 - var 1) (-(var 1 - var 0)) rfl

theorem vd3_swap (a b c : Int) : vd3 a c b = -vd3 a b c := by
  rw [vd3_strip, vd3_strip, vd2_swap, imul_neg, imul_comm (c-a) (b-a)]

theorem vd4_swap (a b c d : Int) : vd4 a b d c = -vd4 a b c d := by
  rw [vd4_strip, vd4_strip, vd3_swap, imul_neg, imul_assoc (b-a), imul_comm (d-a) (c-a),
    ← imul_assoc (b-a)]

/-! ## Lagrange interpolation with a common determinant

The first weight is the product of the distances from the other
nodes to the target times their smaller determinant. Factoring
`t-a` out of the other weights leaves a smaller interpolation
whose input values have acquired the complementary gaps.
-/

section Polynomials

variable {A : Type} [Mul A] [Add A] [Sub A]

def line (s m t : A) := s + t*m

def quad (s m q t : A) := s + t*(m + t*q)

def cubic (s m q r t : A) := s + t*(m + t*(q + t*r))

def lag2 (a b t u v : A) := (b-t)*u + (t-a)*v

def lag3 (a b c t u v w : A) :=
  (b-t)*(c-t)*(c-b)*u + (t-a)*lag2 b c t ((c-a)*v) ((b-a)*w)

def lag4 (a b c d t u v w z : A) :=
  (b-t)*(c-t)*(d-t)*((c-b)*(d-b)*(d-c))*u +
  (t-a)*lag3 b c d t ((c-a)*(d-a)*v) ((b-a)*(d-a)*w) ((b-a)*(c-a)*z)

end Polynomials

theorem lag3_weights (a b c t u v w : Int) :
    lag3 a b c t u v w = (b-t)*(c-t)*(c-b)*u + (t-a)*(c-t)*(c-a)*v + (t-a)*(t-b)*(b-a)*w :=
  poly_eq_of_norm (values [a,b,c,t,u,v,w])
    (lag3 (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6))
    ((var 1-var 3)*(var 2-var 3)*(var 2-var 1)*var 4 +
      (var 3-var 0)*(var 2-var 3)*(var 2-var 0)*var 5 +
      (var 3-var 0)*(var 3-var 1)*(var 1-var 0)*var 6) rfl

theorem lag4_weights (a b c d t u v w z : Int) :
    lag4 a b c d t u v w z =
      (b-t)*(c-t)*(d-t)*vd3 b c d*u + (t-a)*(c-t)*(d-t)*vd3 a c d*v +
      (t-a)*(t-b)*(d-t)*vd3 a b d*w + (t-a)*(t-b)*(t-c)*vd3 a b c*z := by
  unfold lag4
  rw [lag3_weights, vd3_product, vd3_product, vd3_product, vd3_product]
  exact poly_eq_of_norm (values [t-a,b-t,c-t,d-t,t-b,t-c,b-a,c-a,d-a,c-b,d-b,d-c,u,v,w,z])
    (var 1*var 2*var 3*(var 9*var 10*var 11)*var 12 +
      var 0*(var 2*var 3*var 11*(var 7*var 8*var 13) +
        var 4*var 3*var 10*(var 6*var 8*var 14) + var 4*var 5*var 9*(var 6*var 7*var 15)))
    (var 1*var 2*var 3*(var 9*var 10*var 11)*var 12 +
      var 0*var 2*var 3*(var 7*var 8*var 11)*var 13 +
      var 0*var 4*var 3*(var 6*var 8*var 10)*var 14 +
      var 0*var 4*var 5*(var 6*var 7*var 9)*var 15) rfl

theorem lag2_partition (a b t : Int) :
    lag2 a b t 1 1 = vd2 a b := by
  rw [vd2_product]
  exact poly_eq_of_norm (values [a,b,t])
    (lag2 (var 0) (var 1) (var 2) 1 1)
    (var 1-var 0) rfl

theorem lag2_add (a b t u v i j : Int) :
    lag2 a b t (u+i) (v+j) = lag2 a b t u v + lag2 a b t i j :=
  poly_eq_of_norm (values [a,b,t,u,v,i,j])
    (lag2 (var 0) (var 1) (var 2) (var 3+var 5) (var 4+var 6))
    (lag2 (var 0) (var 1) (var 2) (var 3) (var 4) + lag2 (var 0) (var 1) (var 2) (var 5) (var 6)) rfl

theorem lag2_scale (a b t k u v : Int) :
    lag2 a b t (k*u) (k*v) = k*lag2 a b t u v :=
  poly_eq_of_norm (values [a,b,t,k,u,v])
    (lag2 (var 0) (var 1) (var 2) (var 3*var 4) (var 3*var 5))
    (var 3*lag2 (var 0) (var 1) (var 2) (var 4) (var 5)) rfl

theorem lag2_constant (a b t s : Int) :
    lag2 a b t s s = vd2 a b * s := by
  have h := lag2_scale a b t s 1 1
  rw [imul_one, lag2_partition, imul_comm s] at h
  exact h

theorem lag3_partition (a b c t : Int) :
    lag3 a b c t 1 1 1 = vd3 a b c := by
  rw [vd3_product]
  exact poly_eq_of_norm (values [a,b,c,t])
    (lag3 (var 0) (var 1) (var 2) (var 3) 1 1 1)
    ((var 1-var 0)*(var 2-var 0)*(var 2-var 1)) rfl

theorem lag3_add (a b c t u v w i j k : Int) :
    lag3 a b c t (u+i) (v+j) (w+k) =
      lag3 a b c t u v w + lag3 a b c t i j k := by
  unfold lag3
  rw [imul_add (c-a), imul_add (b-a), lag2_add, imul_add, imul_add (t-a), iadd_four_swap]

theorem lag3_scale (a b c t k u v w : Int) :
    lag3 a b c t (k*u) (k*v) (k*w) = k*lag3 a b c t u v w := by
  unfold lag3
  rw [← imul_assoc (c-a) k, imul_comm (c-a) k, imul_assoc k (c-a),
    ← imul_assoc (b-a) k, imul_comm (b-a) k, imul_assoc k (b-a),
    lag2_scale, imul_add k, ← imul_assoc _ k u, imul_comm _ k, imul_assoc k,
    ← imul_assoc (t-a) k, imul_comm (t-a) k, imul_assoc k]

theorem lag3_constant (a b c t s : Int) :
    lag3 a b c t s s s = vd3 a b c * s := by
  have h := lag3_scale a b c t s 1 1 1
  rw [imul_one, lag3_partition, imul_comm s] at h
  exact h

theorem lag4_partition (a b c d t : Int) :
    lag4 a b c d t 1 1 1 1 = vd4 a b c d := by
  rw [vd4_product]
  exact poly_eq_of_norm (values [a,b,c,d,t])
    (lag4 (var 0) (var 1) (var 2) (var 3) (var 4) 1 1 1 1)
    ((var 1-var 0)*(var 2-var 0)*(var 2-var 1)*(var 3-var 0)*(var 3-var 1)*(var 3-var 2)) rfl

theorem lag4_add (a b c d t u v w z i j k p : Int) :
    lag4 a b c d t (u+i) (v+j) (w+k) (z+p) =
      lag4 a b c d t u v w z + lag4 a b c d t i j k p := by
  unfold lag4
  rw [imul_add ((c-a)*(d-a)), imul_add ((b-a)*(d-a)), imul_add ((b-a)*(c-a)),
    lag3_add, imul_add, imul_add (t-a), iadd_four_swap]

theorem lag4_scale (a b c d t k u v w z : Int) :
    lag4 a b c d t (k*u) (k*v) (k*w) (k*z) = k*lag4 a b c d t u v w z := by
  unfold lag4
  rw [← imul_assoc ((c-a)*(d-a)) k, imul_comm ((c-a)*(d-a)) k, imul_assoc k ((c-a)*(d-a)),
    ← imul_assoc ((b-a)*(d-a)) k, imul_comm ((b-a)*(d-a)) k, imul_assoc k ((b-a)*(d-a)),
    ← imul_assoc ((b-a)*(c-a)) k, imul_comm ((b-a)*(c-a)) k, imul_assoc k ((b-a)*(c-a)),
    lag3_scale, imul_add k, ← imul_assoc _ k u, imul_comm _ k, imul_assoc k,
    ← imul_assoc (t-a) k, imul_comm (t-a) k, imul_assoc k]

theorem lag4_constant (a b c d t s : Int) :
    lag4 a b c d t s s s s = vd4 a b c d * s := by
  have h := lag4_scale a b c d t s 1 1 1 1
  rw [imul_one, lag4_partition, imul_comm s] at h
  exact h

/-! The cardinal equations use arbitrary data at every node.
Taking the data to be coordinate vectors gives the Kronecker deltas. -/

theorem lag2_at_a (a b u v : Int) :
    lag2 a b a u v = vd2 a b * u := by
  rw [lag2, isub_self, izero_mul, iadd_zero, vd2_product]

theorem lag2_at_b (a b u v : Int) :
    lag2 a b b u v = vd2 a b * v := by
  rw [lag2, isub_self, izero_mul, izero_add, vd2_product]

theorem lag3_at_a (a b c u v w : Int) :
    lag3 a b c a u v w = vd3 a b c * u := by
  rw [lag3, isub_self, izero_mul, iadd_zero, vd3_strip, vd2_product]

theorem lag3_at_b (a b c u v w : Int) :
    lag3 a b c b u v w = vd3 a b c * v := by
  rw [lag3, isub_self, izero_mul, izero_mul, izero_mul, izero_add, lag2_at_a, vd3_strip]
  exact poly_eq_of_norm (values [b-a,c-a,vd2 b c,v])
    (var 0*(var 2*(var 1*var 3))) (var 0*var 1*var 2*var 3) rfl

theorem lag3_at_c (a b c u v w : Int) :
    lag3 a b c c u v w = vd3 a b c * w := by
  rw [lag3, isub_self, imul_zero, izero_mul, izero_mul, izero_add, lag2_at_b, vd3_strip]
  exact poly_eq_of_norm (values [b-a,c-a,vd2 b c,w])
    (var 1*(var 2*(var 0*var 3))) (var 0*var 1*var 2*var 3) rfl

theorem lag4_at_a (a b c d u v w z : Int) :
    lag4 a b c d a u v w z = vd4 a b c d * u := by
  rw [lag4, isub_self, izero_mul, iadd_zero, vd4_strip, vd3_product]

theorem lag4_at_b (a b c d u v w z : Int) :
    lag4 a b c d b u v w z = vd4 a b c d * v := by
  rw [lag4, isub_self, izero_mul, izero_mul, izero_mul, izero_mul, izero_add, lag3_at_a, vd4_strip]
  exact poly_eq_of_norm (values [b-a,c-a,d-a,vd3 b c d,v])
    (var 0*(var 3*(var 1*var 2*var 4))) (var 0*var 1*var 2*var 3*var 4) rfl

theorem lag4_at_c (a b c d u v w z : Int) :
    lag4 a b c d c u v w z = vd4 a b c d * w := by
  rw [lag4, isub_self, imul_zero, izero_mul, izero_mul, izero_mul, izero_add, lag3_at_b, vd4_strip]
  exact poly_eq_of_norm (values [b-a,c-a,d-a,vd3 b c d,w])
    (var 1*(var 3*(var 0*var 2*var 4))) (var 0*var 1*var 2*var 3*var 4) rfl

theorem lag4_at_d (a b c d u v w z : Int) :
    lag4 a b c d d u v w z = vd4 a b c d * z := by
  rw [lag4, isub_self, imul_zero, izero_mul, izero_mul, izero_add, lag3_at_c, vd4_strip]
  exact poly_eq_of_norm (values [b-a,c-a,d-a,vd3 b c d,z])
    (var 2*(var 3*(var 0*var 1*var 4))) (var 0*var 1*var 2*var 3*var 4) rfl

/-! ## Synthetic division at one node -/

theorem line_anchored (s m a t : Int) :
    line s m t = line s m a + (t-a)*m :=
  poly_eq_of_norm (values [s,m,a,t])
    (line (var 0) (var 1) (var 3))
    (line (var 0) (var 1) (var 2) + (var 3-var 2)*var 1) rfl

theorem quad_anchored (s m q a t : Int) :
    quad s m q t = quad s m q a + (t-a)*line (m+a*q) q t :=
  poly_eq_of_norm (values [s,m,q,a,t])
    (quad (var 0) (var 1) (var 2) (var 4))
    (quad (var 0) (var 1) (var 2) (var 3) +
      (var 4-var 3)*line (var 1+var 3*var 2) (var 2) (var 4)) rfl

theorem cubic_anchored (s m q r a t : Int) :
    cubic s m q r t = cubic s m q r a + (t-a)*quad (m+a*(q+a*r)) (q+a*r) r t :=
  poly_eq_of_norm (values [s,m,q,r,a,t])
    (cubic (var 0) (var 1) (var 2) (var 3) (var 5))
    (cubic (var 0) (var 1) (var 2) (var 3) (var 4) +
      (var 5-var 4)*quad (var 1+var 4*(var 2+var 4*var 3)) (var 2+var 4*var 3) (var 3) (var 5)) rfl

theorem lag2_root (a b t v : Int) :
    lag2 a b t 0 ((b-a)*v) = (t-a)*((b-a)*v) :=
  poly_eq_of_norm (values [a,b,t,v])
    (lag2 (var 0) (var 1) (var 2) 0 ((var 1-var 0)*var 3))
    ((var 2-var 0)*((var 1-var 0)*var 3)) rfl

theorem lag3_root (a b c t v w : Int) :
    lag3 a b c t 0 ((b-a)*v) ((c-a)*w) =
      (t-a)*((b-a)*(c-a)*lag2 b c t v w) := by
  rw [lag3, imul_zero, izero_add, ← imul_assoc (c-a) (b-a), imul_comm (c-a) (b-a),
    ← imul_assoc (b-a) (c-a), lag2_scale]

theorem lag4_root (a b c d t v w z : Int) :
    lag4 a b c d t 0 ((b-a)*v) ((c-a)*w) ((d-a)*z) =
      (t-a)*((b-a)*(c-a)*(d-a)*lag3 b c d t v w z) := by
  rw [lag4, imul_zero, izero_add, ← imul_assoc _ (b-a) v, imul_comm _ (b-a),
    ← imul_assoc (b-a) (c-a), ← imul_assoc _ (c-a) w, imul_assoc (b-a) (d-a),
    imul_comm (d-a) (c-a), ← imul_assoc (b-a) (c-a), ← imul_assoc _ (d-a) z, lag3_scale]

theorem lag2_anchored (a b t u v : Int) :
    lag2 a b t u (u+(b-a)*v) =
      vd2 a b * u + (t-a)*((b-a)*v) := by
  have h := lag2_add a b t u u 0 ((b-a)*v)
  rw [iadd_zero, lag2_constant, lag2_root] at h
  exact h

theorem lag3_anchored (a b c t u v w : Int) :
    lag3 a b c t u (u+(b-a)*v) (u+(c-a)*w) =
      vd3 a b c * u + (t-a)*((b-a)*(c-a)*lag2 b c t v w) := by
  have h := lag3_add a b c t u u u 0 ((b-a)*v) ((c-a)*w)
  rw [iadd_zero, lag3_constant, lag3_root] at h
  exact h

theorem lag4_anchored (a b c d t u v w z : Int) :
    lag4 a b c d t u (u+(b-a)*v) (u+(c-a)*w) (u+(d-a)*z) =
      vd4 a b c d * u + (t-a)*((b-a)*(c-a)*(d-a)*lag3 b c d t v w z) := by
  have h := lag4_add a b c d t u u u u 0 ((b-a)*v) ((c-a)*w) ((d-a)*z)
  rw [iadd_zero, lag4_constant, lag4_root] at h
  exact h

private theorem combine (D E s h u : Int) :
    D*E*s + h*(D*(E*u)) = D*E*(s+h*u) :=
  poly_eq_of_norm (values [D,E,s,h,u])
    (var 0*var 1*var 2 + var 3*(var 0*(var 1*var 4)))
    (var 0*var 1*(var 2+var 3*var 4)) rfl

theorem lag2_reproduce (a b t s m : Int) :
    lag2 a b t (line s m a) (line s m b) =
      vd2 a b * line s m t := by
  rw [line_anchored s m a b,
    line_anchored s m a t,
    lag2_anchored, vd2_product, imul_add (b-a),
    ← imul_assoc (b-a) (t-a), imul_comm (b-a) (t-a), imul_assoc (t-a)]

theorem lag2_secret (a b s m : Int) :
    lag2 a b 0 (line s m a) (line s m b) = vd2 a b * s := by
  rw [lag2_reproduce, line, izero_mul, iadd_zero]

theorem line_unique {a b s m u v : Int} (h : vd2 a b ≠ 0)
    (ha : line s m a = line u v a)
    (hb : line s m b = line u v b) (t : Int) :
    line s m t = line u v t := by
  apply imul_cancel_ne_zero_af h
  rw [← lag2_reproduce, ← lag2_reproduce, ha, hb]

theorem lag3_reproduce (a b c t s m q : Int) :
    lag3 a b c t (quad s m q a) (quad s m q b) (quad s m q c) =
      vd3 a b c * quad s m q t := by
  rw [quad_anchored s m q a b,
    quad_anchored s m q a c,
    quad_anchored s m q a t,
    lag3_anchored, lag2_reproduce, vd3_strip, combine]

theorem lag3_secret (a b c s m q : Int) :
    lag3 a b c 0 (quad s m q a) (quad s m q b) (quad s m q c) = vd3 a b c * s := by
  rw [lag3_reproduce, quad, izero_mul, iadd_zero]

theorem quad_unique {a b c s m q u v w : Int} (h : vd3 a b c ≠ 0)
    (ha : quad s m q a = quad u v w a)
    (hb : quad s m q b = quad u v w b)
    (hc : quad s m q c = quad u v w c) (t : Int) :
    quad s m q t = quad u v w t := by
  apply imul_cancel_ne_zero_af h
  rw [← lag3_reproduce, ← lag3_reproduce, ha, hb, hc]

theorem lag4_reproduce (a b c d t s m q r : Int) :
    lag4 a b c d t (cubic s m q r a) (cubic s m q r b) (cubic s m q r c) (cubic s m q r d) =
      vd4 a b c d * cubic s m q r t := by
  rw [cubic_anchored s m q r a b,
    cubic_anchored s m q r a c,
    cubic_anchored s m q r a d,
    cubic_anchored s m q r a t,
    lag4_anchored, lag3_reproduce, vd4_strip, combine]

theorem lag4_secret (a b c d s m q r : Int) :
    lag4 a b c d 0 (cubic s m q r a) (cubic s m q r b) (cubic s m q r c) (cubic s m q r d) =
      vd4 a b c d * s := by
  rw [lag4_reproduce, cubic, izero_mul, iadd_zero]

theorem cubic_unique {a b c d s m q r u v w z : Int} (h : vd4 a b c d ≠ 0)
    (ha : cubic s m q r a = cubic u v w z a)
    (hb : cubic s m q r b = cubic u v w z b)
    (hc : cubic s m q r c = cubic u v w z c)
    (hd : cubic s m q r d = cubic u v w z d) (t : Int) :
    cubic s m q r t = cubic u v w z t := by
  apply imul_cancel_ne_zero_af h
  rw [← lag4_reproduce, ← lag4_reproduce, ha, hb, hc, hd]

/-! ## Divided differences and the Newton basis

Each slope is a polynomial quotient, evaluated without division even
at repeated nodes. Successive secant differences remove one degree.
-/

section Differences

variable {A : Type} [Add A] [Sub A] [Mul A]

def slope2 (m q a b : A) := m + (a+b)*q

def slope3 (m q r a b : A) := m + (a+b)*q + (a*a + a*b + b*b)*r

def bend (q r a b c : A) := q + (a+b+c)*r

def top3 (a b c u v w : A) := (b-a)*(w-v) - (c-b)*(v-u)

def top4 (a b c d u v w z : A) :=
  (b-a)*(c-a)*top3 b c d v w z - (d-b)*(d-c)*top3 a b c u v w

end Differences

theorem line_secant (s m a b : Int) :
    line s m b - line s m a = (b-a)*m :=
  poly_eq_of_norm (values [s,m,a,b])
    (line (var 0) (var 1) (var 3) - line (var 0) (var 1) (var 2))
    ((var 3-var 2)*var 1) rfl

theorem quad_secant (s m q a b : Int) :
    quad s m q b - quad s m q a = (b-a)*slope2 m q a b :=
  poly_eq_of_norm (values [s,m,q,a,b])
    (quad (var 0) (var 1) (var 2) (var 4) - quad (var 0) (var 1) (var 2) (var 3))
    ((var 4-var 3)*slope2 (var 1) (var 2) (var 3) (var 4)) rfl

theorem cubic_secant (s m q r a b : Int) :
    cubic s m q r b - cubic s m q r a = (b-a)*slope3 m q r a b :=
  poly_eq_of_norm (values [s,m,q,r,a,b])
    (cubic (var 0) (var 1) (var 2) (var 3) (var 5) - cubic (var 0) (var 1) (var 2) (var 3) (var 4))
    ((var 5-var 4)*slope3 (var 1) (var 2) (var 3) (var 4) (var 5)) rfl

theorem slope2_symmetric (m q a b : Int) :
    slope2 m q a b = slope2 m q b a :=
  poly_eq_of_norm (values [m,q,a,b])
    (slope2 (var 0) (var 1) (var 2) (var 3))
    (slope2 (var 0) (var 1) (var 3) (var 2)) rfl

theorem slope3_symmetric (m q r a b : Int) :
    slope3 m q r a b = slope3 m q r b a :=
  poly_eq_of_norm (values [m,q,r,a,b])
    (slope3 (var 0) (var 1) (var 2) (var 3) (var 4))
    (slope3 (var 0) (var 1) (var 2) (var 4) (var 3)) rfl

theorem quad_bend (m q a b c : Int) :
    slope2 m q b c - slope2 m q a b = (c-a)*q :=
  poly_eq_of_norm (values [m,q,a,b,c])
    (slope2 (var 0) (var 1) (var 3) (var 4) - slope2 (var 0) (var 1) (var 2) (var 3))
    ((var 4-var 2)*var 1) rfl

theorem cubic_bend (m q r a b c : Int) :
    slope3 m q r b c - slope3 m q r a b = (c-a)*bend q r a b c :=
  poly_eq_of_norm (values [m,q,r,a,b,c])
    (slope3 (var 0) (var 1) (var 2) (var 4) (var 5) - slope3 (var 0) (var 1) (var 2) (var 3) (var 4))
    ((var 5-var 3)*bend (var 1) (var 2) (var 3) (var 4) (var 5)) rfl

theorem cubic_third (q r a b c d : Int) :
    bend q r b c d - bend q r a b c = (d-a)*r :=
  poly_eq_of_norm (values [q,r,a,b,c,d])
    (bend (var 0) (var 1) (var 3) (var 4) (var 5) - bend (var 0) (var 1) (var 2) (var 3) (var 4))
    ((var 5-var 2)*var 1) rfl

theorem quad_newton (s m q a b t : Int) :
    quad s m q t = quad s m q a + (t-a)*(slope2 m q a b + (t-b)*q) :=
  poly_eq_of_norm (values [s,m,q,a,b,t])
    (quad (var 0) (var 1) (var 2) (var 5))
    (quad (var 0) (var 1) (var 2) (var 3) +
      (var 5-var 3)*(slope2 (var 1) (var 2) (var 3) (var 4) +
      (var 5-var 4)*var 2)) rfl

theorem cubic_newton (s m q r a b c t : Int) :
    cubic s m q r t = cubic s m q r a + (t-a)*(slope3 m q r a b + (t-b)*(bend q r a b c + (t-c)*r)) :=
  poly_eq_of_norm (values [s,m,q,r,a,b,c,t])
    (cubic (var 0) (var 1) (var 2) (var 3) (var 7))
    (cubic (var 0) (var 1) (var 2) (var 3) (var 4) +
      (var 7-var 4)*(slope3 (var 1) (var 2) (var 3) (var 4) (var 5) +
      (var 7-var 5)*(bend (var 2) (var 3) (var 4) (var 5) (var 6) +
      (var 7-var 6)*var 3))) rfl

theorem top3_line (s m a b c : Int) :
    top3 a b c (line s m a) (line s m b) (line s m c) = 0 := by
  rw [top3, line_secant, line_secant, ← imul_assoc, ← imul_assoc (c-b), imul_comm (b-a), isub_self]

private theorem cross_secants (a b c p q r : Int) (h : q-p = (c-a)*r) :
    (b-a)*((c-b)*q) - (c-b)*((b-a)*p) = vd3 a b c*r := by
  rw [← imul_assoc, ← imul_assoc (c-b), imul_comm (c-b) (b-a), ← imul_sub, h,
    vd3_product, ← imul_assoc, imul_assoc (b-a), imul_comm (c-b) (c-a), ← imul_assoc]

theorem top3_quad (s m q a b c : Int) :
    top3 a b c (quad s m q a) (quad s m q b) (quad s m q c) = vd3 a b c * q := by
  rw [top3, quad_secant, quad_secant]
  exact cross_secants _ _ _ _ _ _ (quad_bend m q a b c)

theorem top3_cubic (s m q r a b c : Int) :
    top3 a b c (cubic s m q r a) (cubic s m q r b) (cubic s m q r c) =
      vd3 a b c * bend q r a b c := by
  rw [top3, cubic_secant, cubic_secant]
  exact cross_secants _ _ _ _ _ _ (cubic_bend m q r a b c)

private theorem cross_bends (a b c d p q : Int) :
    (b-a)*(c-a)*(vd3 b c d*q) - (d-b)*(d-c)*(vd3 a b c*p) =
      (b-a)*(c-a)*vd3 b c d*(q-p) := by
  rw [vd3_product, vd3_product]
  exact poly_eq_of_norm (values [(b-a)*(c-a),c-b,d-b,d-c,p,q])
    (var 0*(var 1*var 2*var 3*var 5) - var 2*var 3*(var 0*var 1*var 4))
    (var 0*(var 1*var 2*var 3)*(var 5-var 4)) rfl

theorem top4_quad (s m q a b c d : Int) :
    top4 a b c d (quad s m q a) (quad s m q b) (quad s m q c) (quad s m q d) = 0 := by
  rw [top4, top3_quad, top3_quad, cross_bends, isub_self, imul_zero]

theorem top4_cubic (s m q r a b c d : Int) :
    top4 a b c d (cubic s m q r a) (cubic s m q r b) (cubic s m q r c) (cubic s m q r d) =
      vd4 a b c d * r := by
  rw [top4, top3_cubic, top3_cubic, cross_bends, cubic_third, vd4_strip]
  exact poly_eq_of_norm (values [(b-a)*(c-a),vd3 b c d,d-a,r])
    (var 0*var 1*(var 2*var 3)) (var 0*var 2*var 1*var 3) rfl

theorem cubic_fourth (s m q r a b c d e : Int) :
    vd4 a b c d *
        top4 b c d e (cubic s m q r b) (cubic s m q r c) (cubic s m q r d) (cubic s m q r e) -
      vd4 b c d e *
        top4 a b c d (cubic s m q r a) (cubic s m q r b) (cubic s m q r c) (cubic s m q r d) = 0 := by
  rw [top4_cubic, top4_cubic, ← imul_assoc, ← imul_assoc (vd4 b c d e),
    imul_comm (vd4 a b c d), isub_self]

/-! ## Forward differences

Steps may be zero, negative or unequal. The highest surviving
mixed difference is the leading coefficient times the factorial
and all the step sizes.
-/

def delta {A : Type} [Add A] [Sub A] (h : A) (f : A → A) (x : A) :=
  f (x+h) - f x

def forward (h : Int) (f : Int → Int) : Nat → Int → Int
  | 0 => f
  | n+1 => delta h (forward h f n)

theorem delta_add (h x : Int) (f g : Int → Int) :
    delta h (fun t => f t + g t) x = delta h f x + delta h g x :=
  poly_eq_of_norm (values [f (x+h), f x, g (x+h), g x])
    (var 0 + var 2 - (var 1 + var 3)) ((var 0 - var 1) + (var 2 - var 3)) rfl

theorem delta_scale (h x k : Int) (f : Int → Int) :
    delta h (fun t => k*f t) x = k*delta h f x :=
  (imul_sub k (f (x+h)) (f x)).symm

theorem delta_product (h x : Int) (f g : Int → Int) :
    delta h (fun t => f t * g t) x = delta h f x * g (x+h) + f x * delta h g x :=
  poly_eq_of_norm (values [f (x+h), f x, g (x+h), g x])
    (var 0 * var 2 - var 1 * var 3)
    ((var 0 - var 1)*var 2 + var 1*(var 2-var 3)) rfl

theorem delta_split (h k x : Int) (f : Int → Int) :
    delta (h+k) f x = delta h f x + delta k f (x+h) := by
  unfold delta
  rw [← iadd_assoc]
  exact poly_eq_of_norm (values [f (x+h+k),f (x+h),f x])
    (var 0-var 2) ((var 1-var 2)+(var 0-var 1)) rfl

theorem delta_commute (h k x : Int) (f : Int → Int) :
    delta h (delta k f) x = delta k (delta h f) x := by
  unfold delta
  rw [iadd_assoc x h, iadd_comm h k, ← iadd_assoc]
  exact poly_eq_of_norm (values [f (x+k+h),f (x+h),f (x+k),f x])
    ((var 0-var 1)-(var 2-var 3)) ((var 0-var 2)-(var 1-var 3)) rfl

theorem forward_add (h : Int) (f g : Int → Int) (n : Nat) (x : Int) :
    forward h (fun t => f t + g t) n x = forward h f n x + forward h g n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [forward, delta, ih, ih]
    exact delta_add h x (forward h f n) (forward h g n)

theorem forward_scale (h k : Int) (f : Int → Int) (n : Nat) (x : Int) :
    forward h (fun t => k*f t) n x = k*forward h f n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [forward, delta, ih, ih]
    exact delta_scale h x k (forward h f n)

theorem forward_persists {h : Int} {f : Int → Int} {n : Nat}
    (hz : ∀ t, forward h f n t = 0) (k : Nat) (x : Int) :
    forward h f (n+k) x = 0 := by
  induction k generalizing x with
  | zero => exact hz x
  | succ k ih =>
    rw [Nat.add_succ, forward, delta, ih, ih, isub_self]

theorem delta_constant (h s x : Int) : delta h (fun _ => s) x = 0 :=
  isub_self s

theorem delta_line (h s m x : Int) :
    delta h (line s m) x = h*m :=
  poly_eq_of_norm (values [h,s,m,x])
    (delta (var 0) (line (var 1) (var 2)) (var 3))
    (var 0*var 2) rfl

theorem delta_quad (h s m q x : Int) :
    delta h (quad s m q) x = line (h*(m+h*q)) (2*h*q) x :=
  poly_eq_of_norm (values [h,s,m,q,x])
    (delta (var 0) (quad (var 1) (var 2) (var 3)) (var 4))
    (line (var 0*(var 2+var 0*var 3)) (2*var 0*var 3) (var 4)) rfl

theorem delta_cubic (h s m q r x : Int) :
    delta h (cubic s m q r) x = quad (h*(m+h*(q+h*r))) (h*(2*q+3*h*r)) (3*h*r) x :=
  poly_eq_of_norm (values [h,s,m,q,r,x])
    (delta (var 0) (cubic (var 1) (var 2) (var 3) (var 4)) (var 5))
    (quad (var 0*(var 2+var 0*(var 3+var 0*var 4)))
      (var 0*(2*var 3+3*var 0*var 4)) (3*var 0*var 4) (var 5)) rfl

theorem line_second (h k s m x : Int) : delta k (delta h (line s m)) x = 0 := by
  rw [delta, delta_line, delta_line, isub_self]

theorem quad_second (h k s m q x : Int) :
    delta k (delta h (quad s m q)) x = 2*h*k*q := by
  rw [delta, delta_quad, delta_quad]
  have d := delta_line k (h*(m+h*q)) (2*h*q) x
  rw [delta] at d
  rw [d]
  exact poly_eq_of_norm (values [h,k,q]) (var 1*(2*var 0*var 2)) (2*var 0*var 1*var 2) rfl

theorem quad_third (h k l s m q x : Int) :
    delta l (delta k (delta h (quad s m q))) x = 0 := by
  rw [delta, quad_second, quad_second, isub_self]

theorem cubic_second (h k s m q r x : Int) :
    delta k (delta h (cubic s m q r)) x = h*k*(2*q + 3*(2*x+h+k)*r) := by
  rw [delta, delta_cubic, delta_cubic]
  have d := delta_quad k (h*(m+h*(q+h*r))) (h*(2*q+3*h*r)) (3*h*r) x
  rw [delta] at d
  rw [d]
  exact poly_eq_of_norm (values [h,k,q,r,x])
    (line (var 1*(var 0*(2*var 2+3*var 0*var 3)+var 1*(3*var 0*var 3)))
      (2*var 1*(3*var 0*var 3)) (var 4))
    (var 0*var 1*(2*var 2 + 3*(2*var 4+var 0+var 1)*var 3)) rfl

theorem cubic_third_mixed (h k l s m q r x : Int) :
    delta l (delta k (delta h (cubic s m q r))) x = 6*h*k*l*r := by
  rw [delta, cubic_second, cubic_second]
  exact poly_eq_of_norm (values [h,k,l,q,r,x])
    (var 0*var 1*(2*var 3 + 3*(2*(var 5+var 2)+var 0+var 1)*var 4) -
     var 0*var 1*(2*var 3 + 3*(2*var 5+var 0+var 1)*var 4))
    (6*var 0*var 1*var 2*var 4) rfl

theorem cubic_fourth_mixed (h k l j s m q r x : Int) :
    delta j (delta l (delta k (delta h (cubic s m q r)))) x = 0 := by
  rw [delta, cubic_third_mixed, cubic_third_mixed, isub_self]

theorem forward_constant_zero (h s x : Int) (n : Nat) :
    forward h (fun _ => s) (1+n) x = 0 :=
  forward_persists (n := 1) (delta_constant h s) n x

theorem forward_line_zero (h s m x : Int) (n : Nat) :
    forward h (line s m) (2+n) x = 0 :=
  forward_persists (n := 2) (line_second h h s m) n x

theorem forward_quad_zero (h s m q x : Int) (n : Nat) :
    forward h (quad s m q) (3+n) x = 0 :=
  forward_persists (n := 3) (quad_third h h h s m q) n x

theorem forward_cubic_zero (h s m q r x : Int) (n : Nat) :
    forward h (cubic s m q r) (4+n) x = 0 :=
  forward_persists (n := 4) (cubic_fourth_mixed h h h h s m q r) n x

/-! ## Homomorphisms, refresh and BGW degree reduction

The local product of two affine shares has degree two. To reduce
the degree, re-share each product as the constant term of a fresh
line, then interpolate those lines at the input nodes. The output
is a line in the new recipient coordinate.
-/

theorem line_add (s m u v t : Int) :
    line s m t + line u v t = line (s+u) (m+v) t :=
  poly_eq_of_norm (values [s,m,u,v,t])
    (line (var 0) (var 1) (var 4) + line (var 2) (var 3) (var 4))
    (line (var 0+var 2) (var 1+var 3) (var 4)) rfl

theorem line_scale (s m k t : Int) :
    k*line s m t = line (k*s) (k*m) t :=
  poly_eq_of_norm (values [s,m,k,t])
    (var 2*line (var 0) (var 1) (var 3))
    (line (var 2*var 0) (var 2*var 1) (var 3)) rfl

theorem line_refresh (s m v t : Int) :
    line s m t + line 0 v t = line s (m+v) t := by
  rw [line_add, iadd_zero]

theorem quad_add (s m q u v w t : Int) :
    quad s m q t + quad u v w t = quad (s+u) (m+v) (q+w) t :=
  poly_eq_of_norm (values [s,m,q,u,v,w,t])
    (quad (var 0) (var 1) (var 2) (var 6) + quad (var 3) (var 4) (var 5) (var 6))
    (quad (var 0+var 3) (var 1+var 4) (var 2+var 5) (var 6)) rfl

theorem quad_scale (s m q k t : Int) :
    k*quad s m q t = quad (k*s) (k*m) (k*q) t :=
  poly_eq_of_norm (values [s,m,q,k,t])
    (var 3*quad (var 0) (var 1) (var 2) (var 4))
    (quad (var 3*var 0) (var 3*var 1) (var 3*var 2) (var 4)) rfl

theorem quad_refresh (s m q v w t : Int) :
    quad s m q t + quad 0 v w t = quad s (m+v) (q+w) t := by
  rw [quad_add, iadd_zero]

theorem cubic_add (s m q r u v w z t : Int) :
    cubic s m q r t + cubic u v w z t = cubic (s+u) (m+v) (q+w) (r+z) t :=
  poly_eq_of_norm (values [s,m,q,r,u,v,w,z,t])
    (cubic (var 0) (var 1) (var 2) (var 3) (var 8) + cubic (var 4) (var 5) (var 6) (var 7) (var 8))
    (cubic (var 0+var 4) (var 1+var 5) (var 2+var 6) (var 3+var 7) (var 8)) rfl

theorem cubic_scale (s m q r k t : Int) :
    k*cubic s m q r t = cubic (k*s) (k*m) (k*q) (k*r) t :=
  poly_eq_of_norm (values [s,m,q,r,k,t])
    (var 4*cubic (var 0) (var 1) (var 2) (var 3) (var 5))
    (cubic (var 4*var 0) (var 4*var 1) (var 4*var 2) (var 4*var 3) (var 5)) rfl

theorem cubic_refresh (s m q r v w z t : Int) :
    cubic s m q r t + cubic 0 v w z t = cubic s (m+v) (q+w) (r+z) t := by
  rw [cubic_add, iadd_zero]

theorem line_product (s m u v t : Int) :
    line s m t * line u v t = quad (s*u) (s*v+m*u) (m*v) t :=
  poly_eq_of_norm (values [s,m,u,v,t])
    (line (var 0) (var 1) (var 4) * line (var 2) (var 3) (var 4))
    (quad (var 0*var 2) (var 0*var 3+var 1*var 2) (var 1*var 3) (var 4)) rfl

theorem line_quad_product (s m u v w t : Int) :
    line s m t * quad u v w t = cubic (s*u) (s*v+m*u) (s*w+m*v) (m*w) t :=
  poly_eq_of_norm (values [s,m,u,v,w,t])
    (line (var 0) (var 1) (var 5) * quad (var 2) (var 3) (var 4) (var 5))
    (cubic (var 0*var 2)
      (var 0*var 3+var 1*var 2)
      (var 0*var 4+var 1*var 3)
      (var 1*var 4) (var 5)) rfl

theorem triple_product (s m u v p q t : Int) :
    line s m t * line u v t * line p q t =
      cubic (s*u*p) (s*u*q+(s*v+m*u)*p) ((s*v+m*u)*q+m*v*p) (m*v*q) t :=
  poly_eq_of_norm (values [s,m,u,v,p,q,t])
    (line (var 0) (var 1) (var 6) * line (var 2) (var 3) (var 6) * line (var 4) (var 5) (var 6))
    (cubic (var 0*var 2*var 4)
      (var 0*var 2*var 5+(var 0*var 3+var 1*var 2)*var 4)
      ((var 0*var 3+var 1*var 2)*var 5+var 1*var 3*var 4)
      (var 1*var 3*var 5) (var 6)) rfl

theorem recover_product (a b c s m u v : Int) :
    lag3 a b c 0 (line s m a * line u v a) (line s m b * line u v b) (line s m c * line u v c) =
      vd3 a b c * (s*u) := by
  rw [line_product, line_product, line_product, lag3_secret]

theorem recover_mixed_product (a b c d s m u v w : Int) :
    lag4 a b c d 0
      (line s m a * quad u v w a) (line s m b * quad u v w b)
      (line s m c * quad u v w c) (line s m d * quad u v w d) = vd4 a b c d * (s*u) := by
  rw [line_quad_product, line_quad_product, line_quad_product, line_quad_product, lag4_secret]

theorem recover_triple_product (a b c d s m u v p q : Int) :
    lag4 a b c d 0
      (line s m a * line u v a * line p q a) (line s m b * line u v b * line p q b)
      (line s m c * line u v c * line p q c) (line s m d * line u v d * line p q d) =
      vd4 a b c d * (s*u*p) := by
  rw [triple_product, triple_product, triple_product, triple_product, lag4_secret]

theorem product_two_node_defect (a b s m u v : Int) :
    lag2 a b 0 (line s m a * line u v a) (line s m b * line u v b) - vd2 a b * (s*u) =
      -vd2 a b * a*b*m*v := by
  rw [vd2_product]
  exact poly_eq_of_norm (values [a,b,s,m,u,v])
    (lag2 (var 0) (var 1) 0
      (line (var 2) (var 3) (var 0) * line (var 4) (var 5) (var 0))
      (line (var 2) (var 3) (var 1) * line (var 4) (var 5) (var 1)) -
      (var 1-var 0)*(var 2*var 4))
    (-(var 1-var 0)*var 0*var 1*var 3*var 5) rfl

theorem interpolate_lines (a b c t x s u p m v q : Int) :
    lag3 a b c t (line s m x) (line u v x) (line p q x) =
      line (lag3 a b c t s u p) (lag3 a b c t m v q) x := by
  unfold line
  rw [lag3_add, lag3_scale]

def reduceDegree (a b c s m u v i j k x : Int) :=
  lag3 a b c 0
    (line (line s m a * line u v a) i x)
    (line (line s m b * line u v b) j x)
    (line (line s m c * line u v c) k x)

theorem reduce_degree_affine (a b c s m u v i j k x : Int) :
    reduceDegree a b c s m u v i j k x =
      line (vd3 a b c * (s*u)) (lag3 a b c 0 i j k) x := by
  rw [reduceDegree, interpolate_lines, recover_product]

theorem reduce_degree_secret (a b c s m u v i j k x y : Int) :
    lag2 x y 0 (reduceDegree a b c s m u v i j k x) (reduceDegree a b c s m u v i j k y) =
      vd2 x y * (vd3 a b c * (s*u)) := by
  rw [reduce_degree_affine, reduce_degree_affine, lag2_secret]

theorem reduce_degree_refresh (a b c s m u v i j k p q r x : Int) :
    reduceDegree a b c s m u v (i+p) (j+q) (k+r) x -
      reduceDegree a b c s m u v i j k x = x * lag3 a b c 0 p q r := by
  rw [reduce_degree_affine, reduce_degree_affine, lag3_add]
  exact poly_eq_of_norm (values [vd3 a b c*(s*u),lag3 a b c 0 i j k,lag3 a b c 0 p q r,x])
    (line (var 0) (var 1 + var 2) (var 3) - line (var 0) (var 1) (var 3)) (var 3*var 2) rfl

/-! ## Below threshold

Add a multiple of the monic polynomial with the observed roots.
If no observed node is zero, a unit multiple changes the constant.
-/

theorem line_mask (s m a k t : Int) :
    line (s-k*a) (m+k) t = line s m t + k*(t-a) :=
  poly_eq_of_norm (values [s,m,a,k,t])
    (line (var 0-var 3*var 2) (var 1+var 3) (var 4))
    (line (var 0) (var 1) (var 4) + (var 3)*(var 4-var 2)) rfl

theorem quad_mask (s m q a b k t : Int) :
    quad (s+k*a*b) (m-k*(a+b)) (q+k) t = quad s m q t + k*(t-a)*(t-b) :=
  poly_eq_of_norm (values [s,m,q,a,b,k,t])
    (quad (var 0+var 5*var 3*var 4) (var 1-var 5*(var 3+var 4)) (var 2+var 5) (var 6))
    (quad (var 0) (var 1) (var 2) (var 6) + (var 5)*(var 6-var 3)*(var 6-var 4)) rfl

theorem cubic_mask (s m q r a b c k t : Int) :
    cubic (s-k*a*b*c) (m+k*(a*b+a*c+b*c)) (q-k*(a+b+c)) (r+k) t =
      cubic s m q r t + k*(t-a)*(t-b)*(t-c) :=
  poly_eq_of_norm (values [s,m,q,r,a,b,c,k,t])
    (cubic (var 0-var 7*var 4*var 5*var 6)
      (var 1+var 7*(var 4*var 5+var 4*var 6+var 5*var 6))
      (var 2-var 7*(var 4+var 5+var 6))
      (var 3+var 7) (var 8))
    (cubic (var 0) (var 1) (var 2) (var 3) (var 8) +
      (var 7)*(var 8-var 4)*(var 8-var 5)*(var 8-var 6)) rfl

private theorem shift_changes {s z : Int} (h : z ≠ 0) : s+z ≠ s :=
  fun e => h (iadd_left_cancel (e.trans (iadd_zero s).symm))

private theorem subtract_changes {s z : Int} (h : z ≠ 0) : s-z ≠ s := by
  intro e
  have k : -z = 0 := iadd_left_cancel (k := s) (e.trans (iadd_zero s).symm)
  have u := iadd_neg_right z
  rw [k, iadd_zero] at u
  exact h u

theorem one_share_ambiguity (s m : Int) {a : Int} (ha : a ≠ 0) :
    ∃ u v, u ≠ s ∧ line u v a = line s m a := by
  refine ⟨s-1*a,m+1,?_,?_⟩
  · rw [ione_mul]
    exact subtract_changes ha
  · rw [line_mask, isub_self, imul_zero, iadd_zero]

theorem two_share_ambiguity (s m q : Int) {a b : Int} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ u v w, u ≠ s ∧ quad u v w a = quad s m q a ∧ quad u v w b = quad s m q b := by
  refine ⟨s+1*a*b,m-1*(a+b),q+1,?_,?_,?_⟩
  · rw [ione_mul]
    exact shift_changes (product_ne.mpr ⟨ha,hb⟩)
  · rw [quad_mask, isub_self, imul_zero, izero_mul, iadd_zero]
  · rw [quad_mask, isub_self, imul_zero, iadd_zero]

theorem three_share_ambiguity (s m q r : Int) {a b c : Int} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ∃ u v w z, u ≠ s ∧ cubic u v w z a = cubic s m q r a ∧
      cubic u v w z b = cubic s m q r b ∧ cubic u v w z c = cubic s m q r c := by
  refine ⟨s-1*a*b*c,m+1*(a*b+a*c+b*c),q-1*(a+b+c),r+1,?_,?_,?_,?_⟩
  · rw [ione_mul]
    exact subtract_changes (product_ne.mpr ⟨product_ne.mpr ⟨ha,hb⟩,hc⟩)
  · rw [cubic_mask, isub_self, imul_zero, izero_mul, izero_mul, iadd_zero]
  · rw [cubic_mask, isub_self, imul_zero, izero_mul, iadd_zero]
  · rw [cubic_mask, isub_self, imul_zero, iadd_zero]

/-! ## Schnorr transcripts

Write the verification equation additively with base `g`, public
value `y`, commitment `t`, challenge `e` and response `z`. Two
accepting transcripts may imply only a rational witness over the
integers. We retain the challenge difference as a denominator.
-/

def Accept (g y t e z : Int) : Prop := g*z = t + e*y

theorem schnorr_complete (g x r e : Int) : Accept g (g*x) (g*r) e (r+e*x) := by
  rw [Accept, imul_add, ← imul_assoc, imul_comm g e, imul_assoc]

theorem schnorr_simulate (g y e z : Int) : Accept g y (g*z-e*y) e z := by
  rw [Accept, Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero]

theorem schnorr_commitment {g y t e z : Int} (h : Accept g y t e z) :
    g*z-e*y = t := by
  rw [h, Int.sub_eq_add_neg, iadd_assoc, iadd_neg_right, iadd_zero]

theorem schnorr_aggregate {g y t e z v u w : Int}
    (h : Accept g y t e z) (k : Accept g v u e w) : Accept g (y+v) (t+u) e (z+w) := by
  rw [Accept, imul_add, h, k, imul_add, iadd_four_swap]

theorem schnorr_rerandomise {g y t e z : Int} (h : Accept g y t e z) (r : Int) :
    Accept g y (t+g*r) e (z+r) := by
  rw [Accept, imul_add, h, iadd_assoc, iadd_comm (e*y), ← iadd_assoc]

theorem schnorr_two_special {r e d x z w : Int} (h : z = r+e*x) (k : w = r+d*x) :
    z-w = (e-d)*x := by
  rw [h,k]
  exact line_secant r x d e

theorem schnorr_nonce {r e d x z w : Int} (h : z = r+e*x) (k : w = r+d*x) :
    e*w - d*z = (e-d)*r := by
  rw [h,k]
  exact poly_eq_of_norm (values [r,e,d,x])
    (var 1*(var 0+var 2*var 3) - var 2*(var 0+var 1*var 3)) ((var 1-var 2)*var 0) rfl

theorem schnorr_fork {g y t e d z w : Int} (h : Accept g y t e z) (k : Accept g y t d w) :
    g*(z-w) = (e-d)*y := by
  rw [imul_sub, h, k]
  exact line_secant t y d e

theorem schnorr_extract {g x t e d z w : Int} (hg : g ≠ 0)
    (h : Accept g (g*x) t e z) (k : Accept g (g*x) t d w) :
    z-w = (e-d)*x := by
  apply imul_cancel_ne_zero_af hg
  rw [schnorr_fork h k, ← imul_assoc, imul_comm (e-d), imul_assoc]

theorem schnorr_unique {e d z w x u : Int} (hne : d ≠ e)
    (h : z-w = (e-d)*x) (k : z-w = (e-d)*u) : x = u :=
  imul_cancel_ne_zero_af (difference_ne.mpr hne) (h.symm.trans k)

theorem schnorr_integral_witness {g y t e d z w x : Int} (hne : d ≠ e)
    (h : Accept g y t e z) (k : Accept g y t d w) (hx : z-w = (e-d)*x) :
    g*x = y := by
  have u := schnorr_fork h k
  rw [hx, ← imul_assoc, imul_comm g (e-d), imul_assoc] at u
  exact imul_cancel_ne_zero_af (difference_ne.mpr hne) u

theorem schnorr_adjacent {g y t d z w : Int}
    (h : Accept g y t (d+1) z) (k : Accept g y t d w) : g*(z-w) = y := by
  rw [schnorr_fork h k, Int.sub_eq_add_neg, iadd_comm d, iadd_assoc, iadd_neg_right,
    iadd_zero, ione_mul]

end ExactCert4.Shamir
