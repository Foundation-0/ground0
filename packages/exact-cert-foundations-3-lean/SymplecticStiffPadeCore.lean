-- SPDX-License-Identifier: Apache-2.0
import OnlineSoftmaxMonoidCore

/-!
Hamiltonian splittings and rational stability functions.

A nonlinear force is an arbitrary integer function. Its local slope in a
tangent step is an independent parameter. The two end slopes of a Verlet
step can therefore differ. The oscillator map uses the full step h and
returns four times the updated state, even for odd h.
-/

namespace ExactCert3.Symplectic
open PExpr

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

structure Phase where
  q : Int
  p : Int

def wedge (u v : Phase) := u.q*v.p - u.p*v.q
def dilate (s : Int) (u : Phase) : Phase := ⟨s*u.q,s*u.p⟩
def flipP (u : Phase) : Phase := ⟨u.q,-u.p⟩

/-- Determinant from the images of the two coordinate vectors. -/
def jac (J : Phase → Phase) := wedge (J ⟨1,0⟩) (J ⟨0,1⟩)

def Canonical (J : Phase → Phase) := ∀ u v, wedge (J u) (J v) = wedge u v

theorem phase_ext {u v : Phase} (hq : u.q = v.q) (hp : u.p = v.p) : u = v := by
  cases u; cases v; cases hq; cases hp; rfl

theorem wedge_antisymm (u v : Phase) : wedge u v = -wedge v u := by
  unfold wedge
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, ineg_add, ineg_neg, iadd_comm,
    imul_comm v.p, imul_comm v.q]

theorem dilation_area (a b : Int) (u v : Phase) :
    wedge (dilate a u) (dilate b v) = a*b*wedge u v := by
  unfold wedge dilate
  rw [imul_four_swap a u.q, imul_four_swap a u.p, imul_sub]

theorem momentum_reflection (u v : Phase) : wedge (flipP u) (flipP v) = -wedge u v := by
  unfold wedge flipP
  rw [imul_neg, ineg_mul, Int.sub_eq_add_neg, Int.sub_eq_add_neg, ineg_add]

theorem canonical_jac {J : Phase → Phase} (h : Canonical J) : jac J = 1 :=
  h ⟨1,0⟩ ⟨0,1⟩

theorem canonical_comp {A B : Phase → Phase} (ha : Canonical A) (hb : Canonical B) :
    Canonical (fun u => A (B u)) :=
  fun u v => (ha (B u) (B v)).trans (hb u v)

/-! ## Reversible shears and their tangent maps -/

def drift (h : Int) (u : Phase) : Phase := ⟨u.q + h*u.p,u.p⟩
def kick (h : Int) (f : Int → Int) (u : Phase) : Phase := ⟨u.q,u.p - h*f u.q⟩
def slope (k x : Int) := k*x

theorem drift_merge (a b : Int) (u : Phase) : drift a (drift b u) = drift (b+a) u := by
  apply phase_ext
  · change u.q + b*u.p + a*u.p = u.q + (b+a)*u.p
    rw [iadd_assoc, iadd_mul]
  · rfl

theorem kick_merge (a b : Int) (f : Int → Int) (u : Phase) :
    kick a f (kick b f u) = kick (b+a) f u := by
  apply phase_ext
  · rfl
  · change u.p - b*f u.q - a*f u.q = u.p - (b+a)*f u.q
    rw [iadd_mul, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, ineg_add, iadd_assoc]

theorem drift_reverse (h : Int) (u : Phase) : drift (-h) (drift h u) = u := by
  rw [drift_merge, iadd_neg_right]
  unfold drift; rw [izero_mul, iadd_zero]

theorem kick_reverse (h : Int) (f : Int → Int) (u : Phase) : kick (-h) f (kick h f u) = u := by
  rw [kick_merge, iadd_neg_right]
  unfold kick; rw [izero_mul, Int.sub_eq_add_neg, show -(0 : Int) = 0 from rfl, iadd_zero]

theorem drift_reflect (h : Int) (u : Phase) : flipP (drift h u) = drift (-h) (flipP u) := by
  apply phase_ext
  · change u.q + h*u.p = u.q + -h * -u.p
    rw [ineg_mul, imul_neg, ineg_neg]
  · rfl

theorem kick_reflect (h : Int) (f : Int → Int) (u : Phase) :
    flipP (kick h f u) = kick (-h) f (flipP u) := by
  apply phase_ext
  · rfl
  · change -(u.p - h*f u.q) = -u.p - -h*f u.q
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, ineg_add, ineg_mul]

theorem drift_wedge (h : Int) : Canonical (drift h) := by
  intro u v
  exact poly_eq_of_norm (values [h,u.q,u.p,v.q,v.p])
    ((var 1 + var 0*var 2)*var 4 - var 2*(var 3 + var 0*var 4))
    (var 1*var 4 - var 2*var 3) rfl

theorem kick_wedge (h k : Int) : Canonical (kick h (slope k)) := by
  intro u v
  exact poly_eq_of_norm (values [h,k,u.q,u.p,v.q,v.p])
    (var 2*(var 5 - var 0*(var 1*var 4)) - (var 3 - var 0*(var 1*var 2))*var 4)
    (var 2*var 5 - var 3*var 4) rfl

theorem drift_det (h : Int) : jac (drift h) = 1 := canonical_jac (drift_wedge h)

theorem kick_det (h k : Int) : jac (kick h (slope k)) = 1 := canonical_jac (kick_wedge h k)

def eulerA (h : Int) (f : Int → Int) (u : Phase) := drift h (kick h f u)
def eulerB (h : Int) (f : Int → Int) (u : Phase) := kick h f (drift h u)

theorem eulerA_wedge (h k : Int) : Canonical (eulerA h (slope k)) := by
  have hw := canonical_comp (drift_wedge h) (kick_wedge h k)
  exact hw

theorem eulerB_wedge (h k : Int) : Canonical (eulerB h (slope k)) := by
  have hw := canonical_comp (kick_wedge h k) (drift_wedge h)
  exact hw

theorem eulerA_det (h k : Int) : jac (eulerA h (slope k)) = 1 :=
  canonical_jac (eulerA_wedge h k)

theorem eulerB_det (h k : Int) : jac (eulerB h (slope k)) = 1 :=
  canonical_jac (eulerB_wedge h k)

theorem eulerA_adjoint (h : Int) (f : Int → Int) (u : Phase) :
    eulerB (-h) f (eulerA h f u) = u := by
  unfold eulerA eulerB; rw [drift_reverse, kick_reverse]

theorem eulerB_adjoint (h : Int) (f : Int → Int) (u : Phase) :
    eulerA (-h) f (eulerB h f u) = u := by
  unfold eulerA eulerB; rw [kick_reverse, drift_reverse]

theorem euler_not_symmetric :
    eulerA (-1) (slope 1) (eulerA 1 (slope 1) ⟨1,0⟩) ≠ ⟨1,0⟩ := by
  intro h
  have a : (-1 : Int) = 0 := congrArg Phase.p h
  exact (by decide : (-1 : Int) ≠ 0) a

/-- An unsplit explicit Euler tangent map exposes the missing correction. -/
def explicitStep (h k : Int) (u : Phase) : Phase := ⟨u.q+h*u.p,u.p-h*(k*u.q)⟩

theorem explicit_area_defect (h k : Int) : jac (explicitStep h k) = 1 + h*h*k :=
  poly_eq_of_norm (values [h,k])
    ((1+var 0*0)*(1-var 0*(var 1*0)) - (0-var 0*(var 1*1))*(0+var 0*1))
    (1+var 0*var 0*var 1) rfl

/-- At half step t the two endpoint forces need not be linear. -/
def kdk (t : Int) (f g : Int → Int) (u : Phase) := kick t g (drift (2*t) (kick t f u))
def dkd (t : Int) (f : Int → Int) (u : Phase) := drift t (kick (2*t) f (drift t u))

theorem kdk_split (t : Int) (f g : Int → Int) (u : Phase) :
    kdk t f g u = eulerB t g (eulerA t f u) := by
  unfold kdk eulerA eulerB; rw [drift_merge, itwo_mul]

theorem dkd_split (t : Int) (f : Int → Int) (u : Phase) :
    dkd t f u = eulerA t f (eulerB t f u) := by
  unfold dkd eulerA eulerB; rw [kick_merge, itwo_mul]

theorem velocity_verlet_reverse (t : Int) (f g : Int → Int) (u : Phase) :
    kdk (-t) g f (kdk t f g u) = u := by
  rw [kdk_split, kdk_split, eulerB_adjoint, eulerA_adjoint]

theorem stormer_verlet_reverse (t : Int) (f : Int → Int) (u : Phase) :
    dkd (-t) f (dkd t f u) = u := by
  rw [dkd_split, dkd_split, eulerA_adjoint, eulerB_adjoint]

theorem velocity_verlet_reflect (t : Int) (f g : Int → Int) (u : Phase) :
    flipP (kdk t f g u) = kdk (-t) f g (flipP u) := by
  unfold kdk; rw [kick_reflect, drift_reflect, kick_reflect, imul_neg]

theorem stormer_verlet_reflect (t : Int) (f : Int → Int) (u : Phase) :
    flipP (dkd t f u) = dkd (-t) f (flipP u) := by
  unfold dkd; rw [drift_reflect, kick_reflect, drift_reflect, imul_neg]

theorem velocity_verlet_wedge (t k l : Int) : Canonical (kdk t (slope k) (slope l)) := by
  have hw := canonical_comp (kick_wedge t l) (canonical_comp (drift_wedge (2*t)) (kick_wedge t k))
  exact hw

theorem stormer_verlet_wedge (t k : Int) : Canonical (dkd t (slope k)) := by
  have hw := canonical_comp (drift_wedge t) (canonical_comp (kick_wedge (2*t) k) (drift_wedge t))
  exact hw

theorem velocity_verlet_det (t k l : Int) : jac (kdk t (slope k) (slope l)) = 1 :=
  canonical_jac (velocity_verlet_wedge t k l)

theorem stormer_verlet_det (t k : Int) : jac (dkd t (slope k)) = 1 :=
  canonical_jac (stormer_verlet_wedge t k)

/-- A finite, variable-step composition. -/
def march : List (Phase → Phase) → Phase → Phase
  | [], z => z
  | J::Js, z => march Js (J z)

theorem march_append (xs ys : List (Phase → Phase)) (z : Phase) :
    march (xs ++ ys) z = march ys (march xs z) := by
  induction xs generalizing z with
  | nil => rfl
  | cons J xs ih => exact ih (J z)

theorem march_wedge (xs : List (Phase → Phase)) (h : ∀ J, J ∈ xs → Canonical J) :
    Canonical (march xs) := by
  induction xs with
  | nil => exact fun _ _ => rfl
  | cons J xs ih =>
    have a := ih (fun K hK => h K (.tail _ hK))
    have b := h J (.head _)
    intro u v
    exact (a (J u) (J v)).trans (b u v)

theorem march_det (xs : List (Phase → Phase)) (h : ∀ J, J ∈ xs → Canonical J) :
    jac (march xs) = 1 := canonical_jac (march_wedge xs h)

/-! ## Quadratic invariants -/

def springEnergy (k : Int) (z : Phase) := z.p*z.p + k*(z.q*z.q)
def eulerEnergy (h k : Int) (z : Phase) := springEnergy k z - h*k*z.q*z.p

theorem eulerA_shadow (h k : Int) (z : Phase) :
    eulerEnergy h k (eulerA h (slope k) z) = eulerEnergy h k z := by
  let q := z.q
  let p := z.p
  exact poly_eq_of_norm (values [h,k,q,p])
    ((var 3-var 0*(var 1*var 2))*(var 3-var 0*(var 1*var 2)) +
      var 1*((var 2+var 0*(var 3-var 0*(var 1*var 2))) *
      (var 2+var 0*(var 3-var 0*(var 1*var 2)))) -
      var 0*var 1*(var 2+var 0*(var 3-var 0*(var 1*var 2)))*(var 3-var 0*(var 1*var 2)))
    (var 3*var 3+var 1*(var 2*var 2)-var 0*var 1*var 2*var 3) rfl

theorem eulerB_shadow (h k : Int) (z : Phase) :
    eulerEnergy (-h) k (eulerB h (slope k) z) = eulerEnergy (-h) k z := by
  have a := eulerA_shadow (-h) k (eulerB h (slope k) z)
  rw [eulerB_adjoint] at a
  exact a.symm

theorem euler_completed_square (h k : Int) (z : Phase) :
    4 * eulerEnergy h k z =
      (2*z.p-h*k*z.q)*(2*z.p-h*k*z.q) + (4-h*h*k)*k*(z.q*z.q) := by
  let q := z.q
  let p := z.p
  exact poly_eq_of_norm (values [h,k,q,p])
    (4*(var 3*var 3+var 1*(var 2*var 2)-var 0*var 1*var 2*var 3))
    ((2*var 3-var 0*var 1*var 2)*(2*var 3-var 0*var 1*var 2) +
      (4-var 0*var 0*var 1)*var 1*(var 2*var 2)) rfl

/-- Common matrix form of the two oscillator splittings. -/
def plane (a t u v : Int) (z : Phase) : Phase := ⟨a*z.q+t*u*z.p, a*z.p-t*v*z.q⟩
def factor (a t u v : Int) := a*a + t*t*u*v
def quad (u v : Int) (z : Phase) := u*(z.p*z.p) + v*(z.q*z.q)

theorem plane_area (a t u v : Int) (z w : Phase) :
    wedge (plane a t u v z) (plane a t u v w) = factor a t u v * wedge z w :=
  poly_eq_of_norm (values [a,t,u,v,z.q,z.p,w.q,w.p])
    ((var 0*var 4+var 1*var 2*var 5)*(var 0*var 7-var 1*var 3*var 6) -
     (var 0*var 5-var 1*var 3*var 4)*(var 0*var 6+var 1*var 2*var 7))
    ((var 0*var 0+var 1*var 1*var 2*var 3)*(var 4*var 7-var 5*var 6)) rfl

theorem plane_inverse (a t u v : Int) (z : Phase) :
    plane a (-t) u v (plane a t u v z) = dilate (factor a t u v) z := by
  let q := z.q
  let p := z.p
  apply phase_ext
  · exact poly_eq_of_norm (values [a,t,u,v,q,p])
      (var 0*(var 0*var 4+var 1*var 2*var 5)+ -var 1*var 2*(var 0*var 5-var 1*var 3*var 4))
      ((var 0*var 0+var 1*var 1*var 2*var 3)*var 4) rfl
  · exact poly_eq_of_norm (values [a,t,u,v,q,p])
      (var 0*(var 0*var 5-var 1*var 3*var 4)- -var 1*var 3*(var 0*var 4+var 1*var 2*var 5))
      ((var 0*var 0+var 1*var 1*var 2*var 3)*var 5) rfl

theorem plane_quadratic (a t u v : Int) (z : Phase) :
    quad u v (plane a t u v z) = factor a t u v * quad u v z := by
  let q := z.q
  let p := z.p
  exact poly_eq_of_norm (values [a,t,u,v,q,p])
    (var 2*((var 0*var 5-var 1*var 3*var 4)*(var 0*var 5-var 1*var 3*var 4)) +
      var 3*((var 0*var 4+var 1*var 2*var 5)*(var 0*var 4+var 1*var 2*var 5)))
    ((var 0*var 0+var 1*var 1*var 2*var 3)*(var 2*(var 5*var 5)+var 3*(var 4*var 4))) rfl

theorem quadratic_dilate (u v s : Int) (z : Phase) :
    quad u v (dilate s z) = s*s*quad u v z := by
  let q := z.q
  let p := z.p
  exact poly_eq_of_norm (values [s,u,v,q,p])
    (var 1*((var 0*var 4)*(var 0*var 4))+var 2*((var 0*var 3)*(var 0*var 3)))
    (var 0*var 0*(var 1*(var 4*var 4)+var 2*(var 3*var 3))) rfl

def diag4 (h k : Int) := 4-2*h*h*k
def gap4 (h k : Int) := 4-h*h*k
def velocity4 (h k : Int) := plane (diag4 h k) h 4 (gap4 h k*k)
def position4 (h k : Int) := plane (diag4 h k) h (gap4 h k) (4*k)

theorem velocity4_formula (t k : Int) (z : Phase) :
    velocity4 (2*t) k z = dilate 4 (kdk t (slope k) (slope k) z) := by
  let q := z.q
  let p := z.p
  apply phase_ext
  · exact poly_eq_of_norm (values [t,k,q,p])
      ((4-2*(2*var 0)*(2*var 0)*var 1)*var 2+(2*var 0)*4*var 3)
      (4*(var 2+2*var 0*(var 3-var 0*(var 1*var 2)))) rfl
  · exact poly_eq_of_norm (values [t,k,q,p])
      ((4-2*(2*var 0)*(2*var 0)*var 1)*var 3-(2*var 0)*((4-(2*var 0)*(2*var 0)*var 1)*var 1)*var 2)
      (4*((var 3-var 0*(var 1*var 2))-var 0*(var 1*(var 2+2*var 0*(var 3-var 0*(var 1*var 2)))))) rfl

theorem position4_formula (t k : Int) (z : Phase) :
    position4 (2*t) k z = dilate 4 (dkd t (slope k) z) := by
  let q := z.q
  let p := z.p
  apply phase_ext
  · exact poly_eq_of_norm (values [t,k,q,p])
      ((4-2*(2*var 0)*(2*var 0)*var 1)*var 2+(2*var 0)*(4-(2*var 0)*(2*var 0)*var 1)*var 3)
      (4*((var 2+var 0*var 3)+var 0*(var 3-2*var 0*(var 1*(var 2+var 0*var 3))))) rfl
  · exact poly_eq_of_norm (values [t,k,q,p])
      ((4-2*(2*var 0)*(2*var 0)*var 1)*var 3-(2*var 0)*(4*var 1)*var 2)
      (4*(var 3-2*var 0*(var 1*(var 2+var 0*var 3)))) rfl

theorem velocity4_factor (h k : Int) : factor (diag4 h k) h 4 (gap4 h k*k) = 16 :=
  poly_eq_of_norm (values [h,k])
    ((4-2*var 0*var 0*var 1)*(4-2*var 0*var 0*var 1)+var 0*var 0*4*((4-var 0*var 0*var 1)*var 1))
    (16) rfl

theorem position4_factor (h k : Int) : factor (diag4 h k) h (gap4 h k) (4*k) = 16 :=
  poly_eq_of_norm (values [h,k])
    ((4-2*var 0*var 0*var 1)*(4-2*var 0*var 0*var 1)+var 0*var 0*(4-var 0*var 0*var 1)*(4*var 1))
    (16) rfl

theorem velocity4_wedge (h k : Int) (z w : Phase) :
    wedge (velocity4 h k z) (velocity4 h k w) = 16*wedge z w := by
  unfold velocity4; rw [plane_area, velocity4_factor]

theorem position4_wedge (h k : Int) (z w : Phase) :
    wedge (position4 h k z) (position4 h k w) = 16*wedge z w := by
  unfold position4; rw [plane_area, position4_factor]

private theorem diag4_even (h k : Int) : diag4 (-h) k = diag4 h k := by
  unfold diag4
  rw [imul_neg 2 h, ineg_mul (2*h) (-h), imul_neg (2*h), ineg_neg]

private theorem gap4_even (h k : Int) : gap4 (-h) k = gap4 h k := by
  unfold gap4; rw [ineg_mul, imul_neg, ineg_neg]

theorem velocity4_reverse (h k : Int) (z : Phase) :
    velocity4 (-h) k (velocity4 h k z) = dilate 16 z := by
  unfold velocity4
  rw [diag4_even, gap4_even, plane_inverse, velocity4_factor]

theorem position4_reverse (h k : Int) (z : Phase) :
    position4 (-h) k (position4 h k z) = dilate 16 z := by
  unfold position4
  rw [diag4_even, gap4_even, plane_inverse, position4_factor]

def shadow (h w : Int) := quad 4 (gap4 h (w*w)*(w*w))
def dualShadow (h w : Int) := quad (gap4 h (w*w)) (4*(w*w))

theorem leapfrog_shadow_cleared (h w : Int) (z : Phase) :
    shadow h w (velocity4 h (w*w) z) = 16 * shadow h w z := by
  unfold velocity4 shadow; rw [plane_quadratic, velocity4_factor]

theorem position_shadow_cleared (h w : Int) (z : Phase) :
    dualShadow h w (position4 h (w*w) z) = 16 * dualShadow h w z := by
  unfold position4 dualShadow; rw [plane_quadratic, position4_factor]

theorem leapfrog_shadow (t w : Int) (z : Phase) :
    shadow (2*t) w (kdk t (slope (w*w)) (slope (w*w)) z) = shadow (2*t) w z := by
  have a := leapfrog_shadow_cleared (2*t) w z
  rw [velocity4_formula, shadow, quadratic_dilate] at a
  exact imul_cancel_ne_zero_af (by decide : (16 : Int) ≠ 0) a

theorem position_shadow (t w : Int) (z : Phase) :
    dualShadow (2*t) w (dkd t (slope (w*w)) z) = dualShadow (2*t) w z := by
  have a := position_shadow_cleared (2*t) w z
  rw [position4_formula, dualShadow, quadratic_dilate] at a
  exact imul_cancel_ne_zero_af (by decide : (16 : Int) ≠ 0) a

private theorem diff_pos {a b : Int} (h : a < b) : 0 < b-a := by
  have s := isub_nonneg_of_le (a := a+1) h
  apply ile_of_sub_nonneg (a := 1)
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, iadd_assoc, ← ineg_add]
  exact s

private theorem lt_diff {a b : Int} (h : 0 < b-a) : a < b := by
  apply ile_of_sub_nonneg (a := a+1)
  rw [Int.sub_eq_add_neg, ineg_add, ← iadd_assoc]
  exact isub_nonneg_of_le (a := 1) h

private theorem positive_ne {x : Int} (h : 0 < x) : x ≠ 0 := by
  intro e
  rw [e] at h
  exact (by decide : ¬(0 : Int) < 0) h

private theorem pos_to_le {x : Int} (h : 0 < x) : 0 ≤ x :=
  ile_trans_af (y := 1) (by decide) h

private theorem neg_nn {x : Int} (h : x ≤ 0) : 0 ≤ -x := by
  have s := isub_nonneg_of_le h
  rw [Int.sub_eq_add_neg, izero_add] at s
  exact s

private theorem neg_pos {x : Int} (h : x < 0) : 0 < -x := by
  have s := diff_pos h
  rw [Int.sub_eq_add_neg, izero_add] at s
  exact s

private theorem le_neg_of_nn {x : Int} (h : 0 ≤ x) : -x ≤ 0 := by
  apply ile_of_sub_nonneg
  rw [Int.sub_eq_add_neg, izero_add, ineg_neg]
  exact h

private theorem signed_gap {n d c x : Int} (h : n - d = c*x) (hc : 0 < c) :
    n ≤ d ↔ x ≤ 0 := by
  have g : d - n = c*(-x) := by
    rw [imul_neg, ← h, Int.sub_eq_add_neg, Int.sub_eq_add_neg, ineg_add, ineg_neg, iadd_comm]
  constructor
  · intro hn
    rcases ile_total x 0 with h0 | h0
    · exact h0
    · have p := isub_nonneg_of_le hn
      rw [g, imul_neg] at p
      have a := le_neg_of_nn p
      rw [ineg_neg] at a
      have z := ile_antisymm a (imul_nonneg_af (pos_to_le hc) h0)
      have b := imul_cancel_ne_zero_af (positive_ne hc) (z.trans (imul_zero c).symm)
      rw [b]; exact ile_refl_af 0
  · intro hx
    apply ile_of_sub_nonneg
    rw [g]
    exact imul_nonneg_af (pos_to_le hc) (neg_nn hx)

private theorem strict_gap {n d c x : Int} (h : n - d = c*x) (hc : 0 < c) (hx : x < 0) :
    n < d := by
  apply lt_diff
  have g : d - n = -(n - d) := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, ineg_add, ineg_neg, iadd_comm]
  rw [g, h, ← imul_neg]
  exact imul_pos_af hc (neg_pos hx)

/-! ## Collision of the leapfrog multipliers at −1 -/

theorem shadow_defect (h w : Int) (z : Phase) :
    4*springEnergy (w*w) z - shadow h w z = (h*w*w*z.q)*(h*w*w*z.q) := by
  let q := z.q
  let p := z.p
  exact poly_eq_of_norm (values [h,w,q,p])
    (4*(var 3*var 3+var 1*var 1*(var 2*var 2)) -
      (4*(var 3*var 3)+(4-var 0*var 0*(var 1*var 1))*(var 1*var 1)*(var 2*var 2)))
    ((var 0*var 1*var 1*var 2)*(var 0*var 1*var 1*var 2)) rfl

theorem shadow_upper (h w : Int) (z : Phase) :
    shadow h w z ≤ 4*springEnergy (w*w) z := by
  apply ile_of_sub_nonneg; rw [shadow_defect]; exact isq_nonneg_af _

theorem gap_frequency (h w : Int) : gap4 h (w*w) = 4 - (h*w)*(h*w) := by
  unfold gap4; rw [imul_four_swap h h]

theorem shadow_lower {h w : Int} (bound : (h*w)*(h*w) ≤ 4) (z : Phase) :
    4*(z.p*z.p) ≤ shadow h w z := by
  have s : 0 ≤ gap4 h (w*w) := by rw [gap_frequency]; exact isub_nonneg_of_le bound
  have a := iadd_le_iadd_af (ile_refl_af (4*(z.p*z.p)))
    (imul_nonneg_af (imul_nonneg_af s (isq_nonneg_af w)) (isq_nonneg_af z.q))
  rw [iadd_zero] at a
  exact a

theorem shadow_interior {h w : Int} (bound : (h*w)*(h*w) < 4) (hw : w ≠ 0)
    {z : Phase} (hz : z.q ≠ 0 ∨ z.p ≠ 0) : 0 < shadow h w z := by
  have g : 0 < gap4 h (w*w)*(w*w) := by
    rw [gap_frequency]
    exact imul_pos_af (diff_pos bound) (isq_pos_of_ne_zero_af hw)
  cases hz with
  | inl hq => exact ilt_add_nonneg_pos (imul_nonneg_af (by decide : (0 : Int) ≤ 4)
      (isq_nonneg_af z.p)) (imul_pos_af g (isq_pos_of_ne_zero_af hq))
  | inr hp => exact ilt_add_pos_nonneg (imul_pos_af (by decide : (0 : Int) < 4)
      (isq_pos_of_ne_zero_af hp)) (imul_nonneg_af (pos_to_le g) (isq_nonneg_af z.q))

theorem shadow_exterior {h w : Int} (bound : 4 < (h*w)*(h*w)) :
    shadow h w ⟨1,0⟩ < 0 := by
  have hw : w ≠ 0 := by
    intro hz
    rw [hz, imul_zero] at bound
    exact (by decide : ¬(4 : Int) < 0*0) bound
  apply lt_diff
  change 0 - (0 + gap4 h (w*w)*(w*w)*1) > 0
  rw [imul_one, izero_add, Int.sub_eq_add_neg, izero_add, ← ineg_mul, gap_frequency,
    Int.sub_eq_add_neg, ineg_add, ineg_neg, iadd_comm]
  exact imul_pos_af (diff_pos bound) (isq_pos_of_ne_zero_af hw)

theorem shadow_boundary {h w : Int} (hw : h*w = 2) (z : Phase) :
    shadow h w z = 4*(z.p*z.p) := by
  unfold shadow quad
  rw [gap_frequency, hw, show (4 : Int)-2*2 = 0 by rfl, izero_mul, izero_mul, iadd_zero]

theorem boundary_step {h w : Int} (hw : h*w = 2) (z : Phase) :
    velocity4 h (w*w) z = dilate (-4) (drift (-h) z) := by
  have g : gap4 h (w*w) = 0 := by rw [gap_frequency, hw]; rfl
  have d : diag4 h (w*w) = -4 := by
    unfold diag4; rw [imul_assoc 2, imul_assoc 2, imul_four_swap h h, hw]; rfl
  unfold velocity4 plane
  rw [g, d, izero_mul, imul_zero, izero_mul, Int.sub_eq_add_neg,
    show -(0 : Int) = 0 by rfl, iadd_zero]
  apply phase_ext
  · exact poly_eq_of_norm (values [z.q,h,z.p])
      (-4*var 0+var 1*4*var 2) (-4*(var 0+ -var 1*var 2)) rfl
  · rfl

/-- Remove the known sign and denominator at each step. -/
def boundaryOrbit (h : Int) (z : Phase) : Nat → Phase
  | 0 => z
  | n+1 => drift (-h) (boundaryOrbit h z n)

theorem boundary_orbit_formula (h : Int) (z : Phase) (n : Nat) :
    boundaryOrbit h z n = ⟨z.q - Int.ofNat n*h*z.p,z.p⟩ := by
  induction n with
  | zero =>
    change z = ⟨z.q - 0*h*z.p,z.p⟩
    rw [izero_mul, izero_mul, Int.sub_eq_add_neg, show -(0 : Int) = 0 by rfl, iadd_zero]
  | succ n ih =>
    rw [boundaryOrbit, ih]
    apply phase_ext
    · exact poly_eq_of_norm (values [z.q,Int.ofNat n,h,z.p])
        (var 0-var 1*var 2*var 3+ -var 2*var 3)
        (var 0-(var 1+1)*var 2*var 3) rfl
    · rfl

theorem boundary_orbit_step {h w : Int} (hw : h*w = 2) (z : Phase) (n : Nat) :
    velocity4 h (w*w) (boundaryOrbit h z n) = dilate (-4) (boundaryOrbit h z (n+1)) :=
  boundary_step hw _

theorem boundary_unbounded (b : Nat) :
    ∃ n, Int.ofNat b < (boundaryOrbit 2 ⟨0,-1⟩ n).q := by
  refine ⟨b+1, ?_⟩
  rw [boundary_orbit_formula]
  apply lt_diff
  have a : 0 - Int.ofNat (b+1)*2*(-1) - Int.ofNat b = Int.ofNat b + 2 :=
    poly_eq_of_norm (values [Int.ofNat b]) (0-(var 0+1)*2*(-1)-var 0) (var 0+2) rfl
  change 0 < 0 - Int.ofNat (b+1)*2*(-1) - Int.ofNat b
  rw [a]
  exact ilt_add_nonneg_pos (ile_nonneg_ofNat b) (by decide)

/-! ## Diagonal Padé approximants

All comparisons concern the squared moduli of the numerator and denominator.
Positivity of the denominator on the closed left half-plane is proved separately.
-/

def mag (x y : Int) := x*x + y*y

theorem mag_nonnegative (x y : Int) : 0 ≤ mag x y :=
  ile_add_nonneg (isq_nonneg_af x) (isq_nonneg_af y)

theorem mag_product (x y a b : Int) :
    mag (x*a-y*b) (x*b+y*a) = mag x y * mag a b :=
  poly_eq_of_norm (values [x,y,a,b])
    ((var 0*var 2-var 1*var 3)*(var 0*var 2-var 1*var 3) +
      (var 0*var 3+var 1*var 2)*(var 0*var 3+var 1*var 2))
    ((var 0*var 0+var 1*var 1)*(var 2*var 2+var 3*var 3)) rfl

theorem mag_conjugate (x y : Int) : mag x (-y) = mag x y := by
  unfold mag; rw [ineg_mul, imul_neg, ineg_neg]

theorem mag_zero_iff (x y : Int) : mag x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    constructor
    · by_cases hx : x = 0
      · exact hx
      · exact False.elim (positive_ne (ilt_add_pos_nonneg (isq_pos_of_ne_zero_af hx)
          (isq_nonneg_af y)) h)
    · by_cases hy : y = 0
      · exact hy
      · exact False.elim (positive_ne (ilt_add_nonneg_pos (isq_nonneg_af x)
          (isq_pos_of_ne_zero_af hy)) h)
  · intro h
    rw [h.left,h.right]; rfl

def cnN (x y : Int) := mag (2+x) y
def cnD (x y : Int) := mag (2-x) (-y)

theorem cn_real_difference (z : Int) :
    (2+z)*(2+z) - (2-z)*(2-z) = 8*z :=
  poly_eq_of_norm (values [z])
    ((2+var 0)*(2+var 0)-(2-var 0)*(2-var 0))
    (8*var 0) rfl

theorem cn_complex_difference (x y : Int) : cnN x y - cnD x y = 8*x :=
  poly_eq_of_norm (values [x,y])
    (((2+var 0)*(2+var 0)+var 1*var 1)-((2-var 0)*(2-var 0)+ -var 1* -var 1))
    (8*var 0) rfl

theorem cn_A_stability (x y : Int) : cnN x y ≤ cnD x y ↔ x ≤ 0 :=
  signed_gap (cn_complex_difference x y) (by decide)

theorem cn_strict {x : Int} (hx : x < 0) (y : Int) : cnN x y < cnD x y :=
  strict_gap (cn_complex_difference x y) (by decide) hx

theorem cn_denominator {x : Int} (hx : x ≤ 0) (y : Int) : 0 < cnD x y := by
  have a : 0 < 2-x := ilt_add_pos_nonneg (by decide : (0 : Int) < 2) (neg_nn hx)
  exact ilt_add_pos_nonneg (imul_pos_af a a) (isq_nonneg_af (-y))

theorem cn_unit_iff (x y : Int) : cnN x y = cnD x y ↔ x = 0 := by
  refine isub_eq_zero_iff.symm.trans ?_
  rw [cn_complex_difference]
  constructor
  · intro h; exact imul_cancel_ne_zero_af (by decide : (8 : Int) ≠ 0) h
  · intro h; rw [h]; rfl

theorem cn_reciprocal (x y : Int) : cnN (-x) (-y) = cnD x y := rfl

theorem cn_numerator_zero (x y : Int) : cnN x y = 0 ↔ x = -2 ∧ y = 0 := by
  refine (mag_zero_iff (2+x) y).trans ?_
  constructor
  · intro h
    exact ⟨iadd_left_cancel (k := 2) h.left,h.right⟩
  · intro h
    rw [h.left,h.right]; exact ⟨rfl,rfl⟩

def p22N (x y : Int) := mag (12 + 6*x + x*x - y*y) (6*y + 2*x*y)
def p22D (x y : Int) := mag (12 - 6*x + x*x - y*y) (2*x*y - 6*y)

theorem pade22_reciprocal (x y : Int) : p22N (-x) (-y) = p22D x y := by
  unfold p22N p22D
  rw [imul_neg 6 x, ineg_mul x, imul_neg x, ineg_neg, ineg_mul y, imul_neg y, ineg_neg,
    imul_neg 6 y, imul_neg 2 x, ineg_mul (2*x), imul_neg (2*x), ineg_neg, iadd_comm (-(6*y))]
  rfl

theorem pade22_real_difference (z : Int) :
    (12+6*z+z*z)*(12+6*z+z*z) - (12-6*z+z*z)*(12-6*z+z*z) =
      24*z*(12+z*z) :=
  poly_eq_of_norm (values [z])
    ((12+6*var 0+var 0*var 0)*(12+6*var 0+var 0*var 0) -
      (12-6*var 0+var 0*var 0)*(12-6*var 0+var 0*var 0))
    (24*var 0*(12+var 0*var 0)) rfl

theorem pade22_complex_difference (x y : Int) :
    p22N x y - p22D x y = 24*x*(12+x*x+y*y) :=
  poly_eq_of_norm (values [x,y])
    (((12+6*var 0+var 0*var 0-var 1*var 1)*(12+6*var 0+var 0*var 0-var 1*var 1) +
      (6*var 1+2*var 0*var 1)*(6*var 1+2*var 0*var 1)) -
      ((12-6*var 0+var 0*var 0-var 1*var 1)*(12-6*var 0+var 0*var 0-var 1*var 1) +
      (2*var 0*var 1-6*var 1)*(2*var 0*var 1-6*var 1)))
    (24*var 0*(12+var 0*var 0+var 1*var 1)) rfl

private theorem pade22_sign_coeff (x y : Int) : 0 < 24*(12+x*x+y*y) :=
  imul_pos_af (by decide)
    (ilt_add_pos_nonneg (ilt_add_pos_nonneg (by decide) (isq_nonneg_af x)) (isq_nonneg_af y))

private theorem pade22_gap (x y : Int) : p22N x y - p22D x y = 24*(12+x*x+y*y)*x := by
  rw [pade22_complex_difference, imul_assoc, imul_comm x, ← imul_assoc]

theorem pade22_right_grow {x : Int} (hx : 0 ≤ x) (y : Int) : 0 ≤ p22N x y - p22D x y := by
  rw [pade22_gap]; exact imul_nonneg_af (pos_to_le (pade22_sign_coeff x y)) hx

theorem pade22_A_stability (x y : Int) : p22N x y ≤ p22D x y ↔ x ≤ 0 :=
  signed_gap (pade22_gap x y) (pade22_sign_coeff x y)

theorem pade22_strict {x : Int} (hx : x < 0) (y : Int) : p22N x y < p22D x y :=
  strict_gap (pade22_gap x y) (pade22_sign_coeff x y) hx

theorem pade22_unit_iff (x y : Int) : p22N x y = p22D x y ↔ x = 0 := by
  refine isub_eq_zero_iff.symm.trans ?_
  rw [pade22_gap]
  constructor
  · intro h
    exact imul_cancel_ne_zero_af (positive_ne (pade22_sign_coeff x y)) (h.trans (imul_zero _).symm)
  · intro h; rw [h, imul_zero]

theorem pade22_imaginary (y : Int) : p22D 0 y = 144 + 12*(y*y) + (y*y)*(y*y) :=
  poly_eq_of_norm (values [y])
    ((12-6*0+0*0-var 0*var 0)*(12-6*0+0*0-var 0*var 0)+(2*0*var 0-6*var 0)*(2*0*var 0-6*var 0))
    (144+12*(var 0*var 0)+(var 0*var 0)*(var 0*var 0)) rfl

theorem pade22_denominator {x : Int} (hx : x ≤ 0) (y : Int) : 0 < p22D x y := by
  obtain ⟨n,hn⟩ := (izdiff_le_iff_nonneg x 0).mp hx
  cases n with
  | zero =>
    change 0 = x + 0 at hn
    rw [iadd_zero] at hn
    rw [← hn, pade22_imaginary]
    exact ilt_add_pos_nonneg (ilt_add_pos_nonneg (by decide)
      (imul_nonneg_af (by decide) (isq_nonneg_af y))) (isq_nonneg_af _)
  | succ n =>
    have a := pade22_strict ((ilt_iff_exists_succ x 0).mpr ⟨n,hn⟩) y
    exact ile_trans_af (iadd_le_iadd_af (mag_nonnegative _ _) (ile_refl_af 1)) a

theorem pade22_real_positive (t : Int) : 0 < 12-6*t+t*t := by
  have e : 12-6*t+t*t = 3+(t-3)*(t-3) :=
    poly_eq_of_norm (values [t])
      (12-6*var 0+var 0*var 0)
      (3+(var 0-3)*(var 0-3)) rfl
  rw [e]; exact ilt_add_pos_nonneg (by decide) (isq_nonneg_af _)

/-! ## Nyquist mode on the negative real axis

Set z = −t. A ratio n/d with d positive is within 1/K of −1 precisely
when K times the magnitude of n+d does not exceed d.
-/

theorem cn_nyquist_sign {t : Int} (h : 2 < t) : 2-t < 0 := by
  apply lt_diff
  have e : 0-(2-t) = t-2 :=
    poly_eq_of_norm (values [t])
      (0-(2-var 0))
      (var 0-2) rfl
  rw [e]; exact diff_pos h

theorem cn_nyquist_residual (t : Int) : (2-t)+(2+t) = 4 :=
  poly_eq_of_norm (values [t])
    ((2-var 0)+(2+var 0))
    (4) rfl

theorem cn_nyquist_limit {t k : Int} (h : 4*k ≤ t) : k*((2-t)+(2+t)) ≤ 2+t := by
  rw [cn_nyquist_residual, imul_comm]
  have a := iadd_le_iadd_af (by decide : (0 : Int) ≤ 2) h
  rw [izero_add] at a
  exact a

theorem cn_stiff_obstruction {t : Int} (h : 4 ≤ t) : 2+t ≤ 3*(t-2) := by
  apply ile_of_sub_nonneg
  have e : 3*(t-2)-(2+t) = 2*(t-4) :=
    poly_eq_of_norm (values [t])
      (3*(var 0-2)-(2+var 0))
      (2*(var 0-4)) rfl
  rw [e]; exact imul_nonneg_af (by decide) (isub_nonneg_of_le h)

theorem cn_variation (s t : Int) :
    (2-s)*(2+t) - (2-t)*(2+s) = 4*(t-s) :=
  poly_eq_of_norm (values [s,t])
    ((2-var 0)*(2+var 1)-(2-var 1)*(2+var 0))
    (4*(var 1-var 0)) rfl

theorem pade22_stiff_residual (t : Int) :
    (12+6*t+t*t) - (12-6*t+t*t) = 12*t :=
  poly_eq_of_norm (values [t])
    ((12+6*var 0+var 0*var 0)-(12-6*var 0+var 0*var 0))
    (12*var 0) rfl

theorem pade22_stiff_limit {t k : Int} (ht : 0 ≤ t) (h : 12*k ≤ t) :
    k*((12+6*t+t*t)-(12-6*t+t*t)) ≤ 12+6*t+t*t := by
  rw [pade22_stiff_residual, ← imul_assoc, imul_comm k]
  have a := iadd_le_iadd_af (ile_add_nonneg (by decide : (0 : Int) ≤ 12)
    (imul_nonneg_af (by decide : (0 : Int) ≤ 6) ht)) (imul_le_right ht h)
  rw [izero_add] at a
  exact a

/-! ## Backward Euler and two-stage Radau IA

The far-field estimates are uniform in the closed left half-plane.
They control the squared gain by any prescribed reciprocal tolerance.
-/

def beD (x y : Int) := mag (1-x) (-y)

theorem backward_gap (x y : Int) : beD x y - 1 = mag x y + 2*(-x) :=
  poly_eq_of_norm (values [x,y])
    (((1-var 0)*(1-var 0)+(-var 1)*(-var 1))-1)
    ((var 0*var 0+var 1*var 1)+2*(-var 0)) rfl

theorem backward_A_stability {x : Int} (hx : x ≤ 0) (y : Int) : 1 ≤ beD x y := by
  apply ile_of_sub_nonneg
  rw [backward_gap]
  exact ile_add_nonneg (mag_nonnegative x y) (imul_nonneg_af (by decide) (neg_nn hx))

theorem backward_strict {x : Int} (hx : x < 0) (y : Int) : 1 < beD x y := by
  apply lt_diff
  rw [backward_gap]
  exact ilt_add_nonneg_pos (mag_nonnegative x y) (imul_pos_af (by decide) (neg_pos hx))

theorem backward_imaginary (y : Int) : beD 0 y = 1 + y*y := mag_conjugate 1 y

theorem backward_decay {x y k : Int} (hx : x ≤ 0) (far : k ≤ mag x y) :
    k < beD x y := by
  have a := iadd_le_iadd_af far (imul_nonneg_af (by decide : (0 : Int) ≤ 2) (neg_nn hx))
  rw [iadd_zero, ← backward_gap] at a
  have b := iadd_le_iadd_af a (ile_refl_af 1)
  rw [Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero] at b
  exact b

theorem backward_real_limit {k t : Int} (h : k ≤ t) : k < 1+t := by
  rw [iadd_comm]
  exact iadd_le_iadd_af h (ile_refl_af 1)

theorem backward_no_sign_change {t : Int} (h : 0 ≤ t) : 0 < 1+t :=
  ilt_add_pos_nonneg (by decide) h

/-- R(z) = (6 + 2z)/(6 − 4z + z²). -/
def radauN (x y : Int) := mag (6 + 2*x) (2*y)
def radauD (x y : Int) := mag (6 - 4*x + x*x - y*y) (2*x*y - 4*y)

theorem radau_gap (x y : Int) :
    radauD x y - radauN x y =
      mag x y * mag x y + 24*(x*x) + (-x)*(72 + 8*mag x y) :=
  poly_eq_of_norm (values [x,y])
    (((6-4*var 0+var 0*var 0-var 1*var 1)*(6-4*var 0+var 0*var 0-var 1*var 1) +
      (2*var 0*var 1-4*var 1)*(2*var 0*var 1-4*var 1)) -
      ((6+2*var 0)*(6+2*var 0)+(2*var 1)*(2*var 1)))
    ((var 0*var 0+var 1*var 1)*(var 0*var 0+var 1*var 1)+24*(var 0*var 0) +
      (-var 0)*(72+8*(var 0*var 0+var 1*var 1))) rfl

theorem radau_imaginary (y : Int) : radauD 0 y - radauN 0 y = (y*y)*(y*y) := by
  rw [radau_gap]
  unfold mag; rw [izero_mul, izero_add, imul_zero, iadd_zero, show -(0 : Int) = 0 by rfl,
    izero_mul, iadd_zero]

theorem radau_gap_lower {x : Int} (hx : x ≤ 0) (y : Int) :
    mag x y * mag x y ≤ radauD x y - radauN x y := by
  rw [radau_gap]
  have b := iadd_le_iadd_af (ile_refl_af (mag x y * mag x y))
    (imul_nonneg_af (by decide : (0 : Int) ≤ 24) (isq_nonneg_af x))
  have a := iadd_le_iadd_af b (imul_nonneg_af (neg_nn hx)
    (ile_add_nonneg (by decide : (0 : Int) ≤ 72)
      (imul_nonneg_af (by decide : (0 : Int) ≤ 8) (mag_nonnegative x y))))
  rw [iadd_zero, iadd_zero] at a
  exact a

theorem radau_A_stability {x : Int} (hx : x ≤ 0) (y : Int) : radauN x y ≤ radauD x y :=
  ile_of_sub_nonneg (ile_trans_af (isq_nonneg_af _) (radau_gap_lower hx y))

theorem radau_strict {x : Int} (hx : x < 0) (y : Int) : radauN x y < radauD x y := by
  apply lt_diff
  rw [radau_gap]
  exact ilt_add_nonneg_pos (ile_add_nonneg (isq_nonneg_af _)
    (imul_nonneg_af (by decide) (isq_nonneg_af x))) (imul_pos_af (neg_pos hx)
      (ilt_add_pos_nonneg (by decide) (imul_nonneg_af (by decide) (mag_nonnegative x y))))

theorem radau_denominator {x : Int} (hx : x ≤ 0) (y : Int) : 0 < radauD x y := by
  by_cases h : mag x y = 0
  · obtain ⟨a,b⟩ := (mag_zero_iff x y).mp h
    rw [a,b]; decide
  · have a := ile_trans_af (x := 1) (isq_pos_of_ne_zero_af h) (radau_gap_lower hx y)
    have b := iadd_le_iadd_af a (show 0 ≤ radauN x y from mag_nonnegative _ _)
    rw [iadd_zero, Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero] at b
    exact b

theorem radau_numerator_bound {x : Int} (hx : x ≤ 0) (y : Int) :
    radauN x y ≤ 36 + 4*mag x y := by
  have e : 36 + 4*mag x y - radauN x y = 24*(-x) :=
    poly_eq_of_norm (values [x,y])
      (36+4*(var 0*var 0+var 1*var 1)-((6+2*var 0)*(6+2*var 0)+(2*var 1)*(2*var 1)))
      (24*(-var 0)) rfl
  apply ile_of_sub_nonneg
  rw [e]; exact imul_nonneg_af (by decide) (neg_nn hx)

theorem radau_quartic_floor {x : Int} (hx : x ≤ 0) (y : Int) :
    mag x y * mag x y ≤ radauD x y := by
  have a := iadd_le_iadd_af (radau_gap_lower hx y)
    (show 0 ≤ radauN x y from mag_nonnegative _ _)
  rw [iadd_zero, Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero] at a
  exact a

theorem radau_decay {x y k : Int} (hx : x ≤ 0) (hk : 0 ≤ k)
    (far : 36 + 5*k ≤ mag x y) : k * radauN x y ≤ radauD x y := by
  have hk5 := imul_nonneg_af (by decide : (0 : Int) ≤ 5) hk
  have b := iadd_le_iadd_af (ile_refl_af 36) hk5
  rw [iadd_zero] at b
  have first := iadd_le_iadd_af (ile_trans_af b far) (ile_refl_af (4*mag x y))
  have e : mag x y + 4*mag x y = 5*mag x y := by
    rw [show (5 : Int) = 1+4 by rfl, iadd_mul, ione_mul]
  rw [e] at first
  have a := iadd_le_iadd_af (by decide : (0 : Int) ≤ 36) (ile_refl_af (5*k))
  rw [izero_add] at a
  have f := imul_le_right (mag_nonnegative x y) (ile_trans_af a far)
  rw [imul_comm 5 k, imul_assoc] at f
  exact ile_trans_af (imul_le_left hk (ile_trans_af (radau_numerator_bound hx y) first))
    (ile_trans_af f (radau_quartic_floor hx y))

theorem radau_uniform_limit (k : Nat) :
    ∃ r : Int, ∀ x y, x ≤ 0 → r ≤ mag x y → Int.ofNat k * radauN x y ≤ radauD x y :=
  ⟨36 + 5*Int.ofNat k, fun _ _ hx hr => radau_decay hx (ile_nonneg_ofNat k) hr⟩

theorem radau_nyquist_sign {t : Int} (ht : 3 < t) : 6-2*t < 0 := by
  apply lt_diff
  have e : 0-(6-2*t) = 2*(t-3) :=
    poly_eq_of_norm (values [t])
      (0-(6-2*var 0))
      (2*(var 0-3)) rfl
  rw [e]; exact imul_pos_af (by decide) (diff_pos ht)

/-- For t ≥ 3 the factor 2t − 6 is the absolute numerator. -/
theorem radau_real_limit {t k : Int} (hk : 0 ≤ k) (h : 2*k ≤ t) :
    k*(2*t-6) ≤ 6+4*t+t*t := by
  have ht := ile_trans_af (imul_nonneg_af (by decide : (0 : Int) ≤ 2) hk) h
  have e : 6+4*t+t*t-k*(2*t-6) = (6+4*t) + (t*(t-2*k)+6*k) :=
    poly_eq_of_norm (values [t,k])
      (6+4*var 0+var 0*var 0-var 1*(2*var 0-6))
      ((6+4*var 0)+(var 0*(var 0-2*var 1)+6*var 1)) rfl
  apply ile_of_sub_nonneg
  rw [e]
  exact ile_add_nonneg (ile_add_nonneg (by decide) (imul_nonneg_af (by decide) ht))
    (ile_add_nonneg (imul_nonneg_af ht (isub_nonneg_of_le h)) (imul_nonneg_af (by decide) hk))

/-! ## Consistency checks

The first three identities clear the factorials of the respective Taylor
polynomials. The stage equations below tie the rational functions to
actual implicit updates for the scalar linear test equation.
-/

theorem cn_order_two (z : Int) :
    (2-z)*(2+2*z+z*z) - 2*(2+z) = -(z*z*z) :=
  poly_eq_of_norm (values [z])
    ((2-var 0)*(2+2*var 0+var 0*var 0)-2*(2+var 0))
    (-(var 0*var 0*var 0)) rfl

theorem pade22_order_four (z : Int) :
    (12-6*z+z*z)*(24+24*z+12*z*z+4*z*z*z+z*z*z*z) - 24*(12+6*z+z*z) =
      (z-2)*z*z*z*z*z :=
  poly_eq_of_norm (values [z])
    ((12-6*var 0+var 0*var 0)*(24+24*var 0+12*var 0*var 0+4*var 0*var 0*var 0 +
      var 0*var 0*var 0*var 0)-24*(12+6*var 0+var 0*var 0))
    ((var 0-2)*var 0*var 0*var 0*var 0*var 0) rfl

theorem radau_order_three (z : Int) :
    (6-4*z+z*z)*(6+6*z+3*z*z+z*z*z) - 6*(6+2*z) = (z-1)*z*z*z*z :=
  poly_eq_of_norm (values [z])
    ((6-4*var 0+var 0*var 0)*(6+6*var 0+3*var 0*var 0+var 0*var 0*var 0)-6*(6+2*var 0))
    ((var 0-1)*var 0*var 0*var 0*var 0) rfl

theorem crank_nicolson_update {z a b : Int} (step : 2*(b-a) = z*(a+b)) :
    (2-z)*b = (2+z)*a := by
  have e : (2-z)*b - (2+z)*a = 2*(b-a)-z*(a+b) :=
    poly_eq_of_norm (values [z,a,b])
      ((2-var 0)*var 2-(2+var 0)*var 1)
      (2*(var 2-var 1)-var 0*(var 1+var 2)) rfl
  apply isub_eq_zero_iff.mp
  rw [e, step, isub_self]

theorem radau_ia_update {z a b u v : Int}
    (stage₁ : 12*u = 12*a + z*(3*u-3*v))
    (stage₂ : 12*v = 12*a + z*(3*u+5*v))
    (step : 4*b = 4*a + z*(u+3*v)) :
    (6-4*z+z*z)*b = (6+2*z)*a := by
  have e : 96*((6-4*z+z*z)*b-(6+2*z)*a) =
      z*(12+4*z)*(12*u-(12*a+z*(3*u-3*v))) +
      z*(36-12*z)*(12*v-(12*a+z*(3*u+5*v))) +
      24*(6-4*z+z*z)*(4*b-(4*a+z*(u+3*v))) :=
    poly_eq_of_norm (values [z,a,b,u,v])
      (96*((6-4*var 0+var 0*var 0)*var 2-(6+2*var 0)*var 1))
      (var 0*(12+4*var 0)*(12*var 3-(12*var 1+var 0*(3*var 3-3*var 4))) +
        var 0*(36-12*var 0)*(12*var 4-(12*var 1+var 0*(3*var 3+5*var 4))) +
        24*(6-4*var 0+var 0*var 0)*(4*var 2-(4*var 1+var 0*(var 3+3*var 4)))) rfl
  rw [stage₁, stage₂, step, isub_self, isub_self, isub_self, imul_zero, imul_zero,
    imul_zero] at e
  exact isub_eq_zero_iff.mp (imul_cancel_ne_zero_af (by decide : (96 : Int) ≠ 0) e)

end ExactCert3.Symplectic
