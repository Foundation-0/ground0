-- SPDX-License-Identifier: Apache-2.0
import KalmanJosephSchurCore

/-!
# Polarisation, the future cone and ideal magnetohydrodynamics

The spatial part of a Stokes vector and the fields in the MHD identities
share the same Euclidean three-space. Boost and rotation numerators carry
their common scale, as do the squared characteristic speeds in the last
section. This keeps the identities valid on the null cone and at repeated
roots of the dispersion polynomial.
-/

namespace ExactCert4.Stokes
open PExpr

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

/-! ## Three-space and the Gram determinant -/

structure Vec where
  x : Int
  y : Int
  z : Int

def zero : Vec := ⟨0,0,0⟩
def add (u v : Vec) : Vec := ⟨u.x+v.x,u.y+v.y,u.z+v.z⟩
def sub (u v : Vec) : Vec := ⟨u.x-v.x,u.y-v.y,u.z-v.z⟩
def scale (a : Int) (u : Vec) : Vec := ⟨a*u.x,a*u.y,a*u.z⟩
def dot (u v : Vec) := u.x*v.x + u.y*v.y + u.z*v.z
def norm (u : Vec) := dot u u
def cross (u v : Vec) : Vec :=
  ⟨u.y*v.z-u.z*v.y, u.z*v.x-u.x*v.z, u.x*v.y-u.y*v.x⟩

private theorem ext {u v : Vec} (hx : u.x = v.x) (hy : u.y = v.y) (hz : u.z = v.z) :
    u = v := by
  cases u; cases v; cases hx; cases hy; cases hz; rfl

theorem dot_comm (u v : Vec) : dot u v = dot v u := by
  unfold dot
  rw [imul_comm u.x, imul_comm u.y, imul_comm u.z]

theorem dot_add (u v w : Vec) : dot (add u v) w = dot u w + dot v w := by
  unfold add dot
  rw [iadd_mul, iadd_mul, iadd_mul, iadd_four_swap (u.x*w.x) _ (u.y*w.y), iadd_four_swap]

theorem dot_sub (u v w : Vec) : dot (sub u v) w = dot u w - dot v w := by
  unfold sub dot
  rw [isub_mul, isub_mul, isub_mul, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
    Int.sub_eq_add_neg, Int.sub_eq_add_neg, ineg_add, ineg_add,
    iadd_four_swap (u.x*w.x) _ (u.y*w.y), iadd_four_swap]

theorem dot_scale (a : Int) (u v : Vec) : dot (scale a u) v = a*dot u v := by
  unfold dot scale
  rw [imul_add, imul_add, imul_assoc, imul_assoc, imul_assoc]

theorem norm_scale (a : Int) (u : Vec) : norm (scale a u) = a*a*norm u := by
  unfold norm
  rw [dot_scale, dot_comm, dot_scale, imul_assoc]

theorem norm_nonneg (u : Vec) : 0 ≤ norm u :=
  ile_add_nonneg (ile_add_nonneg (isq_nonneg_af _) (isq_nonneg_af _)) (isq_nonneg_af _)

theorem norm_add (u v : Vec) : norm (add u v) = norm u + norm v + 2*dot u v := by
  unfold norm
  rw [dot_add, dot_comm u, dot_comm v, dot_add, dot_add, dot_comm v u]
  exact poly_eq_of_norm (values [dot u u, dot v v, dot u v])
    (var 0 + var 2 + (var 2 + var 1)) (var 0 + var 1 + 2*var 2) rfl

theorem norm_sub (u v : Vec) : norm (sub u v) = norm u + norm v - 2*dot u v := by
  unfold norm
  rw [dot_sub, dot_comm u, dot_comm v, dot_sub, dot_sub, dot_comm v u]
  exact poly_eq_of_norm (values [dot u u, dot v v, dot u v])
    (var 0 - var 2 - (var 2 - var 1)) (var 0 + var 1 - 2*var 2) rfl

theorem parallelogram (u v : Vec) :
    norm (add u v) + norm (sub u v) = 2*(norm u + norm v) := by
  rw [norm_add, norm_sub, Int.sub_eq_add_neg, iadd_four_swap, iadd_neg_right,
    iadd_zero, itwo_mul]

theorem polarisation (u v : Vec) : norm (add u v) - norm (sub u v) = 4*dot u v := by
  rw [norm_add, norm_sub]
  exact poly_eq_of_norm (values [norm u + norm v, dot u v])
    (var 0 + 2*var 1 - (var 0 - 2*var 1)) (4*var 1) rfl

theorem dot_energy_upper (u v : Vec) : 2*dot u v ≤ norm u + norm v := by
  apply ile_of_sub_nonneg
  rw [← norm_sub]
  exact norm_nonneg _

theorem dot_energy_lower (u v : Vec) : -(2*dot u v) ≤ norm u + norm v := by
  apply ile_of_sub_nonneg
  rw [Int.sub_eq_add_neg, ineg_neg, ← norm_add]
  exact norm_nonneg _

private theorem wedge_swap (a b c d : Int) : a*d-b*c = -(c*b-d*a) := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, ineg_add, ineg_neg,
    imul_comm c, imul_comm d, iadd_comm]

theorem cross_swap (u v : Vec) : cross u v = scale (-1) (cross v u) := by
  apply ext <;> dsimp only [scale, cross] <;> rw [ineg_mul, ione_mul] <;> exact wedge_swap _ _ _ _

theorem cross_self (u : Vec) : cross u u = zero := by
  apply ext <;> dsimp only [cross, zero] <;> rw [imul_comm, isub_self]

theorem cross_scale (a : Int) (u v : Vec) : cross (scale a u) v = scale a (cross u v) := by
  apply ext <;> dsimp only [scale, cross] <;> rw [imul_sub, imul_assoc, imul_assoc]

private theorem wedge_add (a b c d e f : Int) :
    (a+c)*f - (b+d)*e = (a*f-b*e) + (c*f-d*e) := by
  rw [iadd_mul, iadd_mul, Int.sub_eq_add_neg, ineg_add, iadd_four_swap]
  rfl

theorem cross_add (u v w : Vec) :
    cross (add u v) w = add (cross u w) (cross v w) := by
  apply ext <;> exact wedge_add _ _ _ _ _ _

theorem triple_antisymm (u v w : Vec) : dot (cross u v) w = -dot (cross v u) w := by
  rw [cross_swap, dot_scale, ineg_mul, ione_mul]

theorem triple_cyclic (u v w : Vec) : dot (cross u v) w = dot (cross v w) u :=
  poly_eq_of_norm (values [u.x,u.y,u.z,v.x,v.y,v.z,w.x,w.y,w.z])
    ((var 1*var 5-var 2*var 4)*var 6 + (var 2*var 3-var 0*var 5)*var 7 +
      (var 0*var 4-var 1*var 3)*var 8)
    ((var 4*var 8-var 5*var 7)*var 0 + (var 5*var 6-var 3*var 8)*var 1 +
      (var 3*var 7-var 4*var 6)*var 2) rfl

theorem lorentz_force_perpendicular (J B : Vec) : dot (cross J B) B = 0 := by
  rw [triple_cyclic, cross_self]
  unfold dot zero
  rw [izero_mul, izero_mul, izero_mul, iadd_zero, iadd_zero]

theorem lorentz_force_no_current_component (J B : Vec) : dot (cross J B) J = 0 := by
  rw [triple_antisymm, lorentz_force_perpendicular]
  rfl

private theorem bac_cab (x y z a b c d e f : Int) :
    y*(a*e-b*d) - z*(c*d-a*f) = (d*x+e*y+f*z)*a - (a*x+b*y+c*z)*d :=
  poly_eq_of_norm (values [x,y,z,a,b,c,d,e,f])
    (var 1*(var 3*var 7-var 4*var 6)-var 2*(var 5*var 6-var 3*var 8))
    ((var 6*var 0+var 7*var 1+var 8*var 2)*var 3 -
      (var 3*var 0+var 4*var 1+var 5*var 2)*var 6) rfl

def cycle (u : Vec) : Vec := ⟨u.y,u.z,u.x⟩

theorem cycle_dot (u v : Vec) : dot (cycle u) (cycle v) = dot u v := by
  unfold cycle dot
  rw [iadd_comm, ← iadd_assoc]

theorem double_cross (u v w : Vec) :
    cross u (cross v w) = sub (scale (dot w u) v) (scale (dot v u) w) := by
  apply ext
  · exact bac_cab u.x u.y u.z v.x v.y v.z w.x w.y w.z
  · rw [← cycle_dot w u, ← cycle_dot v u]
    exact bac_cab u.y u.z u.x v.y v.z v.x w.y w.z w.x
  · rw [← cycle_dot w u, ← cycle_dot v u, ← cycle_dot (cycle w), ← cycle_dot (cycle v)]
    exact bac_cab u.z u.x u.y v.z v.x v.y w.z w.x w.y

theorem cross_inner (u v w t : Vec) :
    dot (cross u v) (cross w t) = dot u w * dot v t - dot u t * dot v w := by
  rw [triple_cyclic, double_cross, dot_sub, dot_scale, dot_scale, dot_comm t,
    dot_comm w u, dot_comm w v, dot_comm t u, imul_comm, imul_comm (dot v w)]

theorem gram (u v : Vec) : norm (cross u v) = norm u * norm v - dot u v * dot u v := by
  unfold norm
  rw [cross_inner, dot_comm v u]

theorem cauchy_schwarz (u v : Vec) : dot u v * dot u v ≤ norm u * norm v := by
  apply ile_of_sub_nonneg
  rw [← gram]
  exact norm_nonneg _

theorem projection_gap (u v : Vec) :
    norm (sub (scale (norm u) v) (scale (dot u v) u)) = norm u * norm (cross u v) := by
  rw [norm_sub, norm_scale, norm_scale, dot_scale, dot_comm v, dot_scale, gram]
  exact poly_eq_of_norm (values [norm u, norm v, dot u v])
    (var 0*var 0*var 1 + var 2*var 2*var 0 - 2*(var 0*(var 2*var 2)))
    (var 0*(var 0*var 1-var 2*var 2)) rfl

theorem poynting_flux (v B : Vec) :
    cross (cross B v) B = sub (scale (norm B) v) (scale (dot v B) B) := by
  rw [norm, cross_swap B v, cross_scale, cross_swap (cross v B) B, double_cross]
  apply ext <;> dsimp only [scale] <;> rw [ineg_mul, ione_mul, ineg_mul, ione_mul, ineg_neg]

theorem flux_contraction (v B : Vec) : dot (cross (cross B v) B) v = norm (cross B v) :=
  triple_cyclic _ _ _

theorem flux_energy (v B : Vec) : norm (cross (cross B v) B) = norm B * norm (cross B v) := by
  rw [gram (cross B v), lorentz_force_no_current_component, izero_mul, imul_comm,
    Int.sub_eq_add_neg, show -(0 : Int) = 0 from rfl, iadd_zero]

/-- Magnetic part of the ideal stress, doubled to retain integer coefficients. -/
def stress (B u : Vec) := sub (scale (norm B) u) (scale (2*dot B u) B)

theorem stress_symmetric (B u v : Vec) : dot (stress B u) v = dot (stress B v) u := by
  unfold stress
  rw [dot_sub, dot_sub, dot_scale, dot_scale, dot_scale, dot_scale, dot_comm u,
    imul_assoc 2, imul_assoc 2, imul_comm (dot B u)]

theorem stress_pressure (B u : Vec) :
    dot (stress B u) u = norm (cross B u) - dot B u * dot B u := by
  rw [stress, dot_sub, dot_scale, dot_scale, gram, imul_assoc 2, itwo_mul,
    Int.sub_eq_add_neg, ineg_add, ← iadd_assoc]
  rfl

theorem stress_norm (B u : Vec) : norm (stress B u) = norm B * norm B * norm u := by
  rw [stress, norm_sub, norm_scale, norm_scale, dot_scale, dot_comm u, dot_scale]
  exact poly_eq_of_norm (values [norm B,norm u,dot B u])
    (var 0*var 0*var 1 + 2*var 2*(2*var 2)*var 0 - 2*(var 0*(2*var 2*var 2)))
    (var 0*var 0*var 1) rfl

/-! ## Stokes parameters and the forward cone -/

private theorem sum_upper (x : Int) {y : Int} (h : 0 ≤ y) : x ≤ x+y := by
  have t := iadd_le_iadd_af (ile_refl_af x) h
  rw [iadd_zero] at t
  exact t

theorem norm_zero {u : Vec} : norm u = 0 ↔ u = zero := by
  have coord (v : Vec) (h : norm v = 0) : v.x = 0 := by
    have t : v.x*v.x ≤ norm v :=
      ile_trans_af (sum_upper _ (isq_nonneg_af _)) (sum_upper _ (isq_nonneg_af _))
    rw [h] at t
    cases Int.decEq v.x 0 with
    | isTrue p => exact p
    | isFalse p =>
      exact imul_cancel_ne_zero_af p
        ((ile_antisymm t (isq_nonneg_af _)).trans (imul_zero _).symm)
  have rot (v : Vec) : norm (cycle v) = norm v := cycle_dot v v
  constructor
  · intro h
    have e := (rot u).trans h
    exact ext (coord u h) (coord (cycle u) e)
      (coord (cycle (cycle u)) ((rot (cycle u)).trans e))
  · intro h; rw [h]; rfl

theorem cauchy_equality {u v : Vec} :
    norm u * norm v = dot u v * dot u v ↔ cross u v = zero := by
  apply Iff.trans _ norm_zero
  rw [gram]
  exact isub_eq_zero_iff.symm

private theorem square_mono {x y : Int} (hx : 0 ≤ x) (h : x ≤ y) : x*x ≤ y*y :=
  ile_trans_af (imul_le_left hx h) (imul_le_right (ile_trans_af hx h) h)

private theorem cancel_nonneg {x y : Int} (hx : 0 ≤ x) (hn : x ≠ 0)
    (h : 0 ≤ x*y) : 0 ≤ y := by
  cases ile_total 0 y with
  | inl p => exact p
  | inr p =>
    have e := imul_le_left hx p
    rw [imul_zero] at e
    have t : y = 0 := imul_cancel_ne_zero_af hn ((ile_antisymm e h).trans (imul_zero x).symm)
    rw [t]
    exact ile_refl_af _

private theorem square_bound {x y : Int} (hy : 0 ≤ y) (h : x*x ≤ y*y) : x ≤ y := by
  cases ile_total x y with
  | inl p => exact p
  | inr p =>
    have h1 := ile_trans_af (imul_le_left hy p) (imul_le_right (ile_trans_af hy p) p)
    have e := ile_antisymm h h1
    cases Int.decEq y 0 with
    | isFalse hn =>
      have h2 := ile_trans_af (imul_le_right (ile_trans_af hy p) p) h
      have h3 := ile_antisymm h2 (imul_le_left hy p)
      rw [imul_cancel_ne_zero_af hn h3]
      exact ile_refl_af _
    | isTrue hz =>
      rw [hz, izero_mul] at e
      cases Int.decEq x 0 with
      | isTrue ex => rw [ex]; exact hy
      | isFalse hx =>
        have ex := imul_cancel_ne_zero_af hx (e.trans (imul_zero x).symm)
        exact False.elim (hx ex)

structure Ray where
  t : Int
  p : Vec

def mix (u v : Ray) : Ray := ⟨u.t+v.t,add u.p v.p⟩
def diff (u v : Ray) : Ray := ⟨u.t-v.t,sub u.p v.p⟩
def gain (k : Int) (u : Ray) : Ray := ⟨k*u.t,scale k u.p⟩
def mink (u v : Ray) := u.t*v.t - dot u.p v.p
def Q (u : Ray) := mink u u
def Future (u : Ray) := 0 ≤ u.t ∧ 0 ≤ Q u

theorem mink_comm (u v : Ray) : mink u v = mink v u := by
  unfold mink; rw [imul_comm, dot_comm]

theorem mink_mix (u v w : Ray) : mink (mix u v) w = mink u w + mink v w := by
  dsimp only [mink, mix]
  rw [iadd_mul, dot_add, Int.sub_eq_add_neg, ineg_add, iadd_four_swap]
  rfl

theorem mink_gain (k : Int) (u v : Ray) : mink (gain k u) v = k*mink u v := by
  dsimp only [mink, gain]
  rw [dot_scale, imul_sub, imul_assoc]

theorem q_gain (k : Int) (u : Ray) : Q (gain k u) = k*k*Q u := by
  unfold Q
  rw [mink_gain, mink_comm, mink_gain, imul_assoc]

theorem q_mix (u v : Ray) : Q (mix u v) = Q u + Q v + 2*mink u v := by
  unfold Q
  rw [mink_mix, mink_comm u, mink_comm v, mink_mix, mink_mix, mink_comm v u]
  exact poly_eq_of_norm (values [mink u u,mink v v,mink u v])
    (var 0+var 2+(var 2+var 1)) (var 0+var 1+2*var 2) rfl

theorem q_diff (u v : Ray) : Q (diff u v) = Q u + Q v - 2*mink u v := by
  change (u.t-v.t)*(u.t-v.t) - norm (sub u.p v.p) = _
  rw [norm_sub]
  exact poly_eq_of_norm (values [u.t,v.t,norm u.p,norm v.p,dot u.p v.p])
    ((var 0-var 1)*(var 0-var 1) - (var 2+var 3-2*var 4))
    (var 0*var 0-var 2+(var 1*var 1-var 3)-2*(var 0*var 1-var 4)) rfl

theorem mink_polarisation (u v : Ray) : Q (mix u v) - Q (diff u v) = 4*mink u v := by
  rw [q_mix, q_diff]
  exact poly_eq_of_norm (values [Q u+Q v,mink u v])
    (var 0 + 2*var 1 - (var 0 - 2*var 1)) (4*var 1) rfl

theorem polarisation_bound {u : Ray} (h : 0 ≤ Q u) : norm u.p ≤ u.t*u.t :=
  ile_of_sub_nonneg h

theorem intensity_bound {u : Ray} (h : Future u) : u.p.x ≤ u.t := by
  apply square_bound h.1
  apply ile_trans_af _ (polarisation_bound h.2)
  exact ile_trans_af (sum_upper _ (isq_nonneg_af _)) (sum_upper _ (isq_nonneg_af _))

theorem mixed_square_bound {u v : Ray} (hu : 0 ≤ Q u) (hv : 0 ≤ Q v) :
    dot u.p v.p * dot u.p v.p ≤ (u.t*v.t)*(u.t*v.t) := by
  rw [imul_four_swap]
  exact ile_trans_af (cauchy_schwarz _ _)
    (ile_trans_af (imul_le_right (norm_nonneg v.p) (polarisation_bound hu))
      (imul_le_left (isq_nonneg_af u.t) (polarisation_bound hv)))

theorem reverse_cauchy {u v : Ray} (hu : Future u) (hv : Future v) :
    dot u.p v.p ≤ u.t*v.t :=
  square_bound (imul_nonneg_af hu.1 hv.1) (mixed_square_bound hu.2 hv.2)

theorem mink_nonneg {u v : Ray} (hu : Future u) (hv : Future v) : 0 ≤ mink u v :=
  isub_nonneg_of_le (reverse_cauchy hu hv)

/-- The squared reverse inequality also holds when the second ray is spacelike. -/
theorem lorentz_gram_split (u v : Ray) :
    norm u.p * (mink u v * mink u v - Q u * Q v) =
      (norm u.p*v.t - u.t*dot u.p v.p)*(norm u.p*v.t - u.t*dot u.p v.p) +
      Q u * norm (cross u.p v.p) := by
  rw [gram]
  exact poly_eq_of_norm (values [u.t,v.t,norm u.p,norm v.p,dot u.p v.p])
    (var 2*((var 0*var 1-var 4)*(var 0*var 1-var 4) -
      (var 0*var 0-var 2)*(var 1*var 1-var 3)))
    ((var 2*var 1-var 0*var 4)*(var 2*var 1-var 0*var 4) +
      (var 0*var 0-var 2)*(var 2*var 3-var 4*var 4)) rfl

theorem lorentz_gram {u : Ray} (hu : 0 ≤ Q u) (v : Ray) :
    Q u * Q v ≤ mink u v * mink u v := by
  apply ile_of_sub_nonneg
  cases Int.decEq (norm u.p) 0 with
  | isFalse hn =>
    apply cancel_nonneg (norm_nonneg _) hn
    rw [lorentz_gram_split]
    exact ile_add_nonneg (isq_nonneg_af _) (imul_nonneg_af hu (norm_nonneg _))
  | isTrue hz =>
    have b := cauchy_schwarz u.p v.p
    rw [hz, izero_mul] at b
    have e : dot u.p v.p = 0 := by
      cases Int.decEq (dot u.p v.p) 0 with
      | isTrue h => exact h
      | isFalse h =>
        exact imul_cancel_ne_zero_af h
          ((ile_antisymm b (isq_nonneg_af _)).trans (imul_zero _).symm)
    change 0 ≤ (u.t*v.t-dot u.p v.p)*(u.t*v.t-dot u.p v.p) -
      (u.t*u.t-norm u.p)*(v.t*v.t-norm v.p)
    rw [hz, e]
    have t := poly_eq_of_norm (values [u.t,v.t,norm v.p])
      ((var 0*var 1-0)*(var 0*var 1-0)-(var 0*var 0-0)*(var 1*var 1-var 2))
      (var 0*var 0*var 2) rfl
    change (u.t*v.t-0)*(u.t*v.t-0) - (u.t*u.t-0)*(v.t*v.t-norm v.p) = u.t*u.t*norm v.p at t
    rw [t]
    exact imul_nonneg_af (isq_nonneg_af _) (norm_nonneg _)

theorem mix_monotone {u v : Ray} (hu : Future u) (hv : Future v) :
    Q u + Q v ≤ Q (mix u v) := by
  rw [q_mix, itwo_mul]
  exact sum_upper _ (ile_add_nonneg (mink_nonneg hu hv) (mink_nonneg hu hv))

theorem future_mix {u v : Ray} (hu : Future u) (hv : Future v) : Future (mix u v) :=
  ⟨ile_add_nonneg hu.1 hv.1, ile_trans_af (ile_add_nonneg hu.2 hv.2) (mix_monotone hu hv)⟩

theorem future_gain {u : Ray} {k : Int} (hu : Future u) (hk : 0 ≤ k) : Future (gain k u) := by
  refine ⟨imul_nonneg_af hk hu.1, ?_⟩
  rw [q_gain]
  exact imul_nonneg_af (isq_nonneg_af _) hu.2

theorem future_blend {u v : Ray} {k l : Int} (hu : Future u) (hv : Future v)
    (hk : 0 ≤ k) (hl : 0 ≤ l) : Future (mix (gain k u) (gain l v)) :=
  future_mix (future_gain hu hk) (future_gain hv hl)


/-! ## Jones amplitudes and the coherency determinant -/

structure Wave where
  re : Int
  im : Int

def power (z : Wave) := z.re*z.re + z.im*z.im
def product (u v : Wave) : Wave :=
  ⟨u.re*v.re-u.im*v.im, u.im*v.re+u.re*v.im⟩
def conj (u : Wave) : Wave := ⟨u.re,-u.im⟩

theorem power_nonneg (u : Wave) : 0 ≤ power u :=
  ile_add_nonneg (isq_nonneg_af _) (isq_nonneg_af _)

theorem power_conj (u : Wave) : power (conj u) = power u := by
  dsimp only [power, conj]
  rw [ineg_mul, imul_neg, ineg_neg]

theorem power_product (u v : Wave) : power (product u v) = power u * power v :=
  poly_eq_of_norm (values [u.re,u.im,v.re,v.im])
    ((var 0*var 2-var 1*var 3)*(var 0*var 2-var 1*var 3) +
      (var 1*var 2+var 0*var 3)*(var 1*var 2+var 0*var 3))
    ((var 0*var 0+var 1*var 1)*(var 2*var 2+var 3*var 3)) rfl

def jones (h v : Wave) : Ray :=
  let z := product h (conj v)
  ⟨power h + power v, ⟨power h - power v, 2*z.re, 2*z.im⟩⟩

theorem coherency_determinant (u : Ray) :
    Q u = (u.t+u.p.x)*(u.t-u.p.x) - power ⟨u.p.y,u.p.z⟩ :=
  poly_eq_of_norm (values [u.t,u.p.x,u.p.y,u.p.z])
    (var 0*var 0-(var 1*var 1+var 2*var 2+var 3*var 3))
    ((var 0+var 1)*(var 0-var 1)-(var 2*var 2+var 3*var 3)) rfl

theorem coherence_bound {u : Ray} (h : 0 ≤ Q u) :
    power ⟨u.p.y,u.p.z⟩ ≤ (u.t+u.p.x)*(u.t-u.p.x) := by
  rw [coherency_determinant] at h
  exact ile_of_sub_nonneg h

theorem jones_horizontal (h v : Wave) :
    (jones h v).t + (jones h v).p.x = 2*power h := by
  dsimp only [jones]
  rw [Int.sub_eq_add_neg, iadd_four_swap, iadd_neg_right, iadd_zero, itwo_mul]

theorem jones_vertical (h v : Wave) :
    (jones h v).t - (jones h v).p.x = 2*power v := by
  dsimp only [jones]
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, ineg_add, ineg_neg, iadd_four_swap,
    iadd_neg_right, izero_add, itwo_mul]

theorem jones_coherence (h v : Wave) :
    power ⟨(jones h v).p.y,(jones h v).p.z⟩ = 4*(power h*power v) := by
  have e (u : Wave) : power ⟨2*u.re,2*u.im⟩ = 4*power u :=
    poly_eq_of_norm (values [u.re,u.im])
      (2*var 0*(2*var 0)+2*var 1*(2*var 1)) (4*(var 0*var 0+var 1*var 1)) rfl
  dsimp only [jones]
  rw [e, power_product, power_conj]

theorem jones_null (h v : Wave) : Q (jones h v) = 0 := by
  rw [coherency_determinant, jones_horizontal, jones_vertical, jones_coherence,
    imul_four_swap, show (2 : Int)*2 = 4 from rfl, isub_self]

theorem jones_future (h v : Wave) : Future (jones h v) := by
  refine ⟨ile_add_nonneg (power_nonneg _) (power_nonneg _), ?_⟩
  rw [jones_null]
  exact ile_refl_af _

theorem incoherent_pair (h v g w : Wave) :
    Q (mix (jones h v) (jones g w)) = 2*mink (jones h v) (jones g w) := by
  rw [q_mix, jones_null, jones_null, iadd_zero, izero_add]

theorem phase_cancellation (u v f : Wave) :
    product (product u f) (conj (product v f)) =
      ⟨power f*(product u (conj v)).re, power f*(product u (conj v)).im⟩ := by
  have a (x y : Wave) (p : x.re = y.re) (q : x.im = y.im) : x = y := by
    cases x; cases y; cases p; cases q; rfl
  apply a
  · exact poly_eq_of_norm (values [u.re,u.im,v.re,v.im,f.re,f.im])
      ((var 0*var 4-var 1*var 5)*(var 2*var 4-var 3*var 5) -
        (var 1*var 4+var 0*var 5)* -(var 3*var 4+var 2*var 5))
      ((var 4*var 4+var 5*var 5)*(var 0*var 2-var 1* -var 3)) rfl
  · exact poly_eq_of_norm (values [u.re,u.im,v.re,v.im,f.re,f.im])
      ((var 1*var 4+var 0*var 5)*(var 2*var 4-var 3*var 5) +
        (var 0*var 4-var 1*var 5)* -(var 3*var 4+var 2*var 5))
      ((var 4*var 4+var 5*var 5)*(var 1*var 2+var 0* -var 3)) rfl

theorem jones_common_phase (h v f : Wave) :
    jones (product h f) (product v f) = gain (power f) (jones h v) := by
  dsimp only [jones, gain, scale]
  rw [phase_cancellation, power_product, power_product, imul_comm (power h),
    imul_comm (power v), imul_add, imul_sub]
  dsimp only
  rw [← imul_assoc 2, ← imul_assoc 2, imul_comm 2, imul_assoc, imul_assoc]

/-! ## Exact boosts along the first polarisation axis -/

def boost (g b d : Int) (u : Ray) : Ray :=
  ⟨g*u.t+b*u.p.x, ⟨b*u.t+g*u.p.x,d*u.p.y,d*u.p.z⟩⟩

theorem boost_plane (g b t x : Int) :
    (g*t+b*x)*(g*t+b*x) - (b*t+g*x)*(b*t+g*x) = (g*g-b*b)*(t*t-x*x) :=
  poly_eq_of_norm (values [g,b,t,x])
    ((var 0*var 2+var 1*var 3)*(var 0*var 2+var 1*var 3) -
      (var 1*var 2+var 0*var 3)*(var 1*var 2+var 0*var 3))
    ((var 0*var 0-var 1*var 1)*(var 2*var 2-var 3*var 3)) rfl

theorem boost_bilinear (g b t x u y : Int) :
    (g*t+b*x)*(g*u+b*y) - (b*t+g*x)*(b*u+g*y) = (g*g-b*b)*(t*u-x*y) :=
  poly_eq_of_norm (values [g,b,t,x,u,y])
    ((var 0*var 2+var 1*var 3)*(var 0*var 4+var 1*var 5) -
      (var 1*var 2+var 0*var 3)*(var 1*var 4+var 0*var 5))
    ((var 0*var 0-var 1*var 1)*(var 2*var 4-var 3*var 5)) rfl

theorem mink_axis (u v : Ray) :
    mink u v = (u.t*v.t - u.p.x*v.p.x) - (u.p.y*v.p.y + u.p.z*v.p.z) := by
  unfold mink dot
  rw [iadd_assoc, Int.sub_eq_add_neg, ineg_add, ← iadd_assoc]
  rfl

theorem boost_mink {g b d : Int} (h : g*g-b*b = d*d) (u v : Ray) :
    mink (boost g b d u) (boost g b d v) = d*d*mink u v := by
  rw [mink_axis, mink_axis u v]
  dsimp only [boost]
  rw [boost_bilinear, h, imul_four_swap d u.p.y, imul_four_swap d u.p.z, ← imul_add, ← imul_sub]

theorem boost_q {g b d : Int} (h : g*g-b*b = d*d) (u : Ray) :
    Q (boost g b d u) = d*d*Q u := boost_mink h u u

theorem boost_future {g b d : Int} (h : g*g-b*b = d*d) (hg : 0 ≤ g)
    {u : Ray} (hu : Future u) : Future (boost g b d u) := by
  have e : Future ⟨g,⟨-b,0,0⟩⟩ := by
    refine ⟨hg, ?_⟩
    dsimp only [Q,mink,dot]
    rw [ineg_mul, imul_neg, ineg_neg, izero_mul, iadd_zero, iadd_zero, h]
    exact isq_nonneg_af _
  constructor
  · have t := mink_nonneg e hu
    dsimp only [mink,dot] at t
    rw [izero_mul, izero_mul, iadd_zero, iadd_zero, ineg_mul,
      Int.sub_eq_add_neg, ineg_neg] at t
    exact t
  · rw [boost_q h]
    exact imul_nonneg_af (isq_nonneg_af _) hu.2

theorem boost_plus (g b d : Int) (u : Ray) :
    (boost g b d u).t + (boost g b d u).p.x = (g+b)*(u.t+u.p.x) := by
  dsimp only [boost]
  rw [iadd_four_swap, ← iadd_mul, ← iadd_mul, iadd_comm b g, ← imul_add]

theorem boost_minus (g b d : Int) (u : Ray) :
    (boost g b d u).t - (boost g b d u).p.x = (g-b)*(u.t-u.p.x) :=
  poly_eq_of_norm (values [g,b,u.t,u.p.x])
    (var 0*var 2+var 1*var 3-(var 1*var 2+var 0*var 3))
    ((var 0-var 1)*(var 2-var 3)) rfl

theorem boost_compose (g b d f a k : Int) (u : Ray) :
    boost g b d (boost f a k u) = boost (g*f+b*a) (g*a+b*f) (d*k) u := by
  have e (t x : Int) :
      g*(f*t+a*x)+b*(a*t+f*x) = (g*f+b*a)*t+(g*a+b*f)*x := by
    rw [imul_add, imul_add, iadd_four_swap, iadd_mul, iadd_mul,
      imul_assoc, imul_assoc, imul_assoc, imul_assoc]
  dsimp only [boost]
  rw [e, iadd_comm (b*_),
    iadd_comm (a*u.t), iadd_comm (f*u.t), e, iadd_comm ((g*f+b*a)*u.p.x),
    imul_assoc d, imul_assoc d]

theorem boost_inverse {g b d : Int} (h : g*g-b*b = d*d) (u : Ray) :
    boost g (-b) d (boost g b d u) = gain (d*d) u := by
  rw [boost_compose, ineg_mul, ineg_mul, imul_comm b g, iadd_neg_right,
    ← Int.sub_eq_add_neg, h]
  dsimp only [boost, gain, scale]
  rw [izero_mul, izero_mul, izero_add, iadd_zero]

theorem boost_compose_scale {g b d f a k : Int} (h : g*g-b*b = d*d)
    (j : f*f-a*a = k*k) :
    (g*f+b*a)*(g*f+b*a)-(g*a+b*f)*(g*a+b*f) = (d*k)*(d*k) := by
  rw [iadd_comm (g*a), boost_plane, h, j, imul_four_swap d d]

theorem boost_parametrisation (p q : Int) :
    (p*p+q*q)*(p*p+q*q) - (2*p*q)*(2*p*q) = (p*p-q*q)*(p*p-q*q) :=
  poly_eq_of_norm (values [p,q])
    ((var 0*var 0+var 1*var 1)*(var 0*var 0+var 1*var 1)-
      2*var 0*var 1*(2*var 0*var 1))
    ((var 0*var 0-var 1*var 1)*(var 0*var 0-var 1*var 1)) rfl


/-! ## Proper rotations of the Poincaré sphere

A map of scale d carries inner products to d² times their original
values and oriented volumes to d³ times their original values.
-/

def rotate (c s d : Int) (u : Vec) : Vec :=
  ⟨d*u.x,c*u.y-s*u.z,s*u.y+c*u.z⟩

def Proper (d : Int) (R : Vec → Vec) :=
  (∀ u v, dot (R u) (R v) = d*d*dot u v) ∧
  (∀ u v w, dot (cross (R u) (R v)) (R w) = d*d*d*dot (cross u v) w)

def turn (d : Int) (R : Vec → Vec) (u : Ray) : Ray := ⟨d*u.t,R u.p⟩

theorem pythagorean_parameters (m n : Int) :
    (m*m-n*n)*(m*m-n*n)+(2*m*n)*(2*m*n) = (m*m+n*n)*(m*m+n*n) := by
  rw [← boost_parametrisation, Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero]

theorem rotation_plane (c s y z : Int) :
    (c*y-s*z)*(c*y-s*z)+(s*y+c*z)*(s*y+c*z) = (c*c+s*s)*(y*y+z*z) :=
  power_product ⟨c,s⟩ ⟨y,z⟩

theorem rotation_area (c s y z v w : Int) :
    (c*y-s*z)*(s*v+c*w) - (s*y+c*z)*(c*v-s*w) = (c*c+s*s)*(y*w-z*v) :=
  poly_eq_of_norm (values [c,s,y,z,v,w])
    ((var 0*var 2-var 1*var 3)*(var 1*var 4+var 0*var 5) -
      (var 1*var 2+var 0*var 3)*(var 0*var 4-var 1*var 5))
    ((var 0*var 0+var 1*var 1)*(var 2*var 5-var 3*var 4)) rfl

theorem rotation_inner (c s y z v w : Int) :
    (c*y-s*z)*(c*v-s*w) + (s*y+c*z)*(s*v+c*w) = (c*c+s*s)*(y*v+z*w) :=
  poly_eq_of_norm (values [c,s,y,z,v,w])
    ((var 0*var 2-var 1*var 3)*(var 0*var 4-var 1*var 5) +
      (var 1*var 2+var 0*var 3)*(var 1*var 4+var 0*var 5))
    ((var 0*var 0+var 1*var 1)*(var 2*var 4+var 3*var 5)) rfl

theorem rotate_dot {c s d : Int} (h : c*c+s*s = d*d) (u v : Vec) :
    dot (rotate c s d u) (rotate c s d v) = d*d*dot u v := by
  dsimp only [dot,rotate]
  rw [iadd_assoc, rotation_inner, h, imul_four_swap d u.x, ← imul_add, iadd_assoc]

theorem rotate_cross {c s d : Int} (h : c*c+s*s = d*d) (u v : Vec) :
    cross (rotate c s d u) (rotate c s d v) = scale d (rotate c s d (cross u v)) := by
  apply ext
  · dsimp only [cross,rotate,scale]
    rw [rotation_area, h, imul_assoc]
  · exact poly_eq_of_norm (values [c,s,d,u.x,u.y,u.z,v.x,v.y,v.z])
      ((var 1*var 4+var 0*var 5)*(var 2*var 6)-var 2*var 3*(var 1*var 7+var 0*var 8))
      (var 2*(var 0*(var 5*var 6-var 3*var 8)-var 1*(var 3*var 7-var 4*var 6))) rfl
  · exact poly_eq_of_norm (values [c,s,d,u.x,u.y,u.z,v.x,v.y,v.z])
      (var 2*var 3*(var 0*var 7-var 1*var 8)-(var 0*var 4-var 1*var 5)*(var 2*var 6))
      (var 2*(var 1*(var 5*var 6-var 3*var 8)+var 0*(var 3*var 7-var 4*var 6))) rfl

theorem rotate_proper {c s d : Int} (h : c*c+s*s = d*d) : Proper d (rotate c s d) := by
  refine ⟨rotate_dot h, ?_⟩
  intro u v w
  rw [rotate_cross h, dot_scale, rotate_dot h, ← imul_assoc, ← imul_assoc]

theorem cycle_proper : Proper 1 cycle := by
  constructor
  · intro u v; rw [cycle_dot, ione_mul, ione_mul]
  · intro u v w
    rw [ione_mul, ione_mul, ione_mul]
    exact cycle_dot (cross u v) w

theorem proper_compose {R S : Vec → Vec} {d k : Int} (h : Proper d R) (j : Proper k S) :
    Proper (d*k) (fun u => R (S u)) := by
  constructor
  · intro u v
    rw [h.1, j.1, imul_four_swap d k, ← imul_assoc (d*d)]
  · intro u v w
    rw [h.2, j.2, imul_four_swap d k, imul_four_swap (d*d) (k*k) d k, ← imul_assoc (d*d*d)]

/-- Three axial rotations with successive cyclic choices of the coordinate frame. -/
def euler (c s d f t k g r l : Int) (v : Vec) :=
  rotate c s d (cycle (rotate f t k (cycle (rotate g r l (cycle v)))))

theorem euler_proper {c s d f t k g r l : Int} (ha : c*c+s*s = d*d)
    (hb : f*f+t*t = k*k) (hc : g*g+r*r = l*l) :
    Proper (d*(k*l)) (euler c s d f t k g r l) := by
  have h := proper_compose (rotate_proper ha) (proper_compose cycle_proper
    (proper_compose (rotate_proper hb) (proper_compose cycle_proper
      (proper_compose (rotate_proper hc) cycle_proper))))
  rw [imul_one, ione_mul, ione_mul] at h
  exact h

theorem rotate_inverse {c s d : Int} (h : c*c+s*s = d*d) (v : Vec) :
    rotate c (-s) d (rotate c s d v) = scale (d*d) v := by
  apply ext
  · exact (imul_assoc d d v.x).symm
  · rw [← h]
    exact poly_eq_of_norm (values [c,s,v.y,v.z])
      (var 0*(var 0*var 2-var 1*var 3)- -var 1*(var 1*var 2+var 0*var 3))
      ((var 0*var 0+var 1*var 1)*var 2) rfl
  · rw [← h]
    exact poly_eq_of_norm (values [c,s,v.y,v.z])
      (-var 1*(var 0*var 2-var 1*var 3)+var 0*(var 1*var 2+var 0*var 3))
      ((var 0*var 0+var 1*var 1)*var 3) rfl

theorem turn_mink {R : Vec → Vec} {d : Int} (h : Proper d R) (u v : Ray) :
    mink (turn d R u) (turn d R v) = d*d*mink u v := by
  dsimp only [mink,turn]
  rw [h.1, imul_four_swap d u.t, imul_sub]

theorem turn_q {R : Vec → Vec} {d : Int} (h : Proper d R) (u : Ray) :
    Q (turn d R u) = d*d*Q u := turn_mink h u u

theorem turn_future {R : Vec → Vec} {d : Int} (h : Proper d R) (hd : 0 ≤ d)
    {u : Ray} (hu : Future u) : Future (turn d R u) := by
  refine ⟨imul_nonneg_af hd hu.1, ?_⟩
  rw [turn_q h]
  exact imul_nonneg_af (isq_nonneg_af _) hu.2

theorem coaxial_commute (c s k g b d : Int) (u : Ray) :
    turn k (rotate c s k) (boost g b d u) = boost g b d (turn k (rotate c s k) u) := by
  have e (a r x : Int) : a*(r*x) = r*(a*x) := by
    rw [← imul_assoc, imul_comm a r, imul_assoc]
  dsimp only [turn,boost,rotate]
  rw [imul_add, imul_add k, imul_sub, imul_add d, e k g, e k b, e k b,
    e k g, e c d, e s d, e s d, e c d]


/-! ## Elsässer variables and cross helicity

Here m scales the velocity into the units of the magnetic field.
The sum and difference recover the scaled fields with a factor of two.
-/

def plus (m : Int) (v B : Vec) := add (scale m v) B
def minus (m : Int) (v B : Vec) := sub (scale m v) B
def energy (m : Int) (v B : Vec) := m*m*norm v + norm B
def helicity (m : Int) (v B : Vec) := m*dot v B

theorem recover_velocity (m : Int) (v B : Vec) :
    add (plus m v B) (minus m v B) = scale (2*m) v := by
  apply ext <;> dsimp only [plus, minus, add, sub, scale] <;>
    rw [Int.sub_eq_add_neg, iadd_four_swap, iadd_neg_right, iadd_zero, imul_assoc, itwo_mul]

theorem recover_field (m : Int) (v B : Vec) :
    sub (plus m v B) (minus m v B) = scale 2 B := by
  apply ext <;> dsimp only [plus, minus, add, sub, scale] <;>
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, ineg_add, ineg_neg, iadd_four_swap,
      iadd_neg_right, izero_add, itwo_mul]

theorem elsasser_plus (m : Int) (v B : Vec) :
    norm (plus m v B) = energy m v B + 2*helicity m v B := by
  rw [plus, norm_add, norm_scale, dot_scale]
  rfl

theorem elsasser_minus (m : Int) (v B : Vec) :
    norm (minus m v B) = energy m v B - 2*helicity m v B := by
  rw [minus, norm_sub, norm_scale, dot_scale]
  rfl

theorem elsasser_sum (m : Int) (v B : Vec) :
    norm (plus m v B) + norm (minus m v B) = 2*(m*m*norm v + norm B) := by
  rw [plus, minus, parallelogram, norm_scale]

theorem elsasser_difference (m : Int) (v B : Vec) :
    norm (plus m v B) - norm (minus m v B) = 4*m*dot v B := by
  rw [plus, minus, polarisation, dot_scale, imul_assoc]

theorem residual_energy (m : Int) (v B : Vec) :
    dot (plus m v B) (minus m v B) = m*m*norm v - norm B := by
  rw [plus, minus, dot_add, dot_comm, dot_comm B, dot_sub, dot_sub, dot_comm B (scale m v)]
  change norm (scale m v) - dot (scale m v) B + (dot (scale m v) B - norm B) = _
  rw [norm_scale, Int.sub_eq_add_neg, iadd_assoc, Int.sub_eq_add_neg, ← iadd_assoc (-_),
    iadd_neg_left, izero_add]
  rfl

theorem elsasser_product (m : Int) (v B : Vec) :
    norm (plus m v B) * norm (minus m v B) =
      energy m v B * energy m v B - 4*m*m*(dot v B*dot v B) := by
  rw [elsasser_plus, elsasser_minus]
  exact poly_eq_of_norm (values [energy m v B,m,dot v B])
    ((var 0+2*(var 1*var 2))*(var 0-2*(var 1*var 2)))
    (var 0*var 0-4*var 1*var 1*(var 2*var 2)) rfl

theorem alfvenic_bound (m : Int) (v B : Vec) :
    4*m*m*(dot v B*dot v B) ≤ energy m v B * energy m v B := by
  apply ile_of_sub_nonneg
  rw [← elsasser_product]
  exact imul_nonneg_af (norm_nonneg _) (norm_nonneg _)

theorem alfvenic_saturation {m : Int} {v B : Vec} :
    energy m v B * energy m v B = 4*m*m*(dot v B*dot v B) ↔
      plus m v B = zero ∨ minus m v B = zero := by
  apply Iff.trans isub_eq_zero_iff.symm
  rw [← elsasser_product]
  constructor
  · intro h
    cases Int.decEq (norm (plus m v B)) 0 with
    | isTrue p => exact Or.inl (norm_zero.mp p)
    | isFalse p =>
      exact Or.inr (norm_zero.mp (imul_cancel_ne_zero_af p (h.trans (imul_zero _).symm)))
  · intro h
    cases h with
    | inl hp => rw [norm_zero.mpr hp, izero_mul]
    | inr hm => rw [norm_zero.mpr hm, imul_zero]

theorem helicity_upper (m : Int) (v B : Vec) : 2*helicity m v B ≤ energy m v B := by
  apply ile_of_sub_nonneg
  rw [← elsasser_minus]
  exact norm_nonneg _

theorem helicity_lower (m : Int) (v B : Vec) : -(2*helicity m v B) ≤ energy m v B := by
  apply ile_of_sub_nonneg
  rw [Int.sub_eq_add_neg, ineg_neg, ← elsasser_plus]
  exact norm_nonneg _

theorem alfvenic_defect (m : Int) (v B : Vec) :
    norm (plus m v B) * norm (minus m v B) =
      (m*m*norm v-norm B)*(m*m*norm v-norm B) + 4*m*m*norm (cross v B) := by
  rw [elsasser_product, gram]
  exact poly_eq_of_norm (values [m,norm v,norm B,dot v B])
    ((var 0*var 0*var 1+var 2)*(var 0*var 0*var 1+var 2)-4*var 0*var 0*(var 3*var 3))
    ((var 0*var 0*var 1-var 2)*(var 0*var 0*var 1-var 2) +
      4*var 0*var 0*(var 1*var 2-var 3*var 3)) rfl

theorem elsasser_electric (m : Int) (v B : Vec) :
    cross (plus m v B) (minus m v B) = scale (2*m) (cross B v) := by
  have e (a b c d : Int) :
      (m*a+c)*(m*b-d) - (m*b+d)*(m*a-c) = 2*m*(c*b-d*a) :=
    poly_eq_of_norm (values [m,a,b,c,d])
      ((var 0*var 1+var 3)*(var 0*var 2-var 4)-(var 0*var 2+var 4)*(var 0*var 1-var 3))
      (2*var 0*(var 3*var 2-var 4*var 1)) rfl
  apply ext <;> exact e _ _ _ _

theorem balanced_counterpropagation {m : Int} {v B : Vec} :
    norm (plus m v B) = norm (minus m v B) ↔ helicity m v B = 0 := by
  constructor
  · intro h
    have e := elsasser_difference m v B
    rw [h, isub_self, imul_assoc] at e
    exact imul_cancel_ne_zero_af (k := 4) (by decide) (e.symm.trans (imul_zero _).symm)
  · intro h
    rw [elsasser_plus, elsasser_minus, h, imul_zero, Int.sub_eq_add_neg]
    rfl

theorem alfven_wave (m : Int) (v : Vec) :
    energy m v (scale m v) = 2*helicity m v (scale m v) := by
  rw [energy, helicity, norm_scale, dot_comm, dot_scale, ← imul_assoc m m, itwo_mul]
  rfl

theorem alfven_counterwave (m : Int) (v : Vec) :
    energy m v (scale (-m) v) = -(2*helicity m v (scale (-m) v)) := by
  rw [energy, helicity, norm_scale, dot_comm, dot_scale, ineg_mul, imul_neg, ineg_neg,
    ineg_mul, imul_neg, imul_neg, ineg_neg, ← imul_assoc m m, itwo_mul]
  rfl


/-! ## Magnetosonic ordering

C and S are the parallel and transverse squared direction weights.
For direction numerators c and s take C = c*c and S = s*s. Writing
k = C+S clears the angle denominator, so z represents k times a
squared speed. With a square-root witness D, the two root numerators
are trace-D and trace+D and have common denominator 2k.
-/

def trace (a b C S : Int) := (a+b)*(C+S)
def constant (a b C S : Int) := a*b*C*(C+S)
def P (a b C S z : Int) := z*z - trace a b C S*z + constant a b C S
def disc (a b C S : Int) := trace a b C S * trace a b C S - 4*constant a b C S
def slow (a b C S D : Int) := trace a b C S - D
def fast (a b C S D : Int) := trace a b C S + D

private theorem four_nonneg : (0 : Int) ≤ 4 := ile_nonneg_ofNat 4

private theorem neg_nonpos {x : Int} (h : 0 ≤ x) : -x ≤ 0 := by
  have t := iadd_le_iadd_af h (ile_refl_af (-x))
  rw [izero_add, iadd_neg_right] at t
  exact t

theorem speed_symmetry (a b C S z : Int) : P a b C S z = P b a C S z := by
  unfold P trace constant
  rw [iadd_comm a b, imul_comm a b]

theorem angular_rescaling (a b C S z k : Int) :
    P a b (k*C) (k*S) (k*z) = k*k*P a b C S z := by
  unfold P trace constant
  rw [← imul_add]
  exact poly_eq_of_norm (values [a+b,a*b,C,C+S,k,z])
    (var 4*var 5*(var 4*var 5)-var 0*(var 4*var 3)*(var 4*var 5)+
      var 1*(var 4*var 2)*(var 4*var 3))
    (var 4*var 4*(var 5*var 5-var 0*var 3*var 5+var 1*var 2*var 3)) rfl

theorem dispersion_reflection (a b C S z : Int) :
    P a b C S (trace a b C S - z) = P a b C S z :=
  poly_eq_of_norm (values [trace a b C S,constant a b C S,z])
    ((var 0-var 2)*(var 0-var 2)-var 0*(var 0-var 2)+var 1)
    (var 2*var 2-var 0*var 2+var 1) rfl

theorem discriminant_split (a b C S : Int) :
    disc a b C S = (a-b)*(a-b)*((C+S)*(C+S)) + 4*a*b*S*(C+S) :=
  poly_eq_of_norm (values [a,b,C,S])
    ((var 0+var 1)*(var 2+var 3)*((var 0+var 1)*(var 2+var 3))-
      4*(var 0*var 1*var 2*(var 2+var 3)))
    ((var 0-var 1)*(var 0-var 1)*((var 2+var 3)*(var 2+var 3))+
      4*var 0*var 1*var 3*(var 2+var 3)) rfl

theorem discriminant_unit {C S : Int} (h : C+S = 1) (a b : Int) :
    disc a b C S = (a-b)*(a-b)+4*a*b*S := by
  rw [discriminant_split, h, imul_one, imul_one, imul_one]

theorem discriminant_angle {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (s : Int) :
    0 ≤ (a-b)*(a-b)+4*a*b*(s*s) :=
  ile_add_nonneg (isq_nonneg_af _) (imul_nonneg_af
    (imul_nonneg_af (imul_nonneg_af four_nonneg ha) hb) (isq_nonneg_af _))

theorem discriminant_lower {a b C S : Int} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hS : 0 ≤ S) (hk : 0 ≤ C+S) :
    (a-b)*(a-b)*((C+S)*(C+S)) ≤ disc a b C S := by
  rw [discriminant_split]
  exact sum_upper _ (imul_nonneg_af
    (imul_nonneg_af (imul_nonneg_af (imul_nonneg_af four_nonneg ha) hb) hS) hk)

theorem discriminant_nonneg {a b C S : Int} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hS : 0 ≤ S) (hk : 0 ≤ C+S) : 0 ≤ disc a b C S :=
  ile_trans_af (imul_nonneg_af (isq_nonneg_af _) (isq_nonneg_af _))
    (discriminant_lower ha hb hS hk)

theorem discriminant_upper {a b C S : Int} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hC : 0 ≤ C) (hk : 0 ≤ C+S) :
    disc a b C S ≤ trace a b C S * trace a b C S := by
  have t : 0 ≤ 4*constant a b C S :=
    imul_nonneg_af four_nonneg (imul_nonneg_af (imul_nonneg_af (imul_nonneg_af ha hb) hC) hk)
  have e := iadd_le_iadd_af (ile_refl_af (trace a b C S * trace a b C S)) (neg_nonpos t)
  rw [iadd_zero] at e
  exact e

theorem completed_dispersion (a b C S z : Int) :
    4*P a b C S z = (2*z-trace a b C S)*(2*z-trace a b C S) - disc a b C S :=
  poly_eq_of_norm (values [trace a b C S,constant a b C S,z])
    (4*(var 2*var 2-var 0*var 2+var 1))
    ((2*var 2-var 0)*(2*var 2-var 0)-(var 0*var 0-4*var 1)) rfl

theorem alfven_point (a b C S : Int) : P a b C S (b*C) = -(b*b*C*S) :=
  poly_eq_of_norm (values [a,b,C,S])
    (var 1*var 2*(var 1*var 2)-(var 0+var 1)*(var 2+var 3)*(var 1*var 2)+
      var 0*var 1*var 2*(var 2+var 3))
    (-(var 1*var 1*var 2*var 3)) rfl

theorem alfven_nonpos (a b c s : Int) : P a b (c*c) (s*s) (b*(c*c)) ≤ 0 := by
  rw [alfven_point]
  exact neg_nonpos (imul_nonneg_af
    (imul_nonneg_af (isq_nonneg_af _) (isq_nonneg_af _)) (isq_nonneg_af _))

theorem sound_point (a b C S : Int) : P a b C S (a*(C+S)) = -(a*b*S*(C+S)) :=
  poly_eq_of_norm (values [a,b,C,S])
    (var 0*(var 2+var 3)*(var 0*(var 2+var 3)) -
      (var 0+var 1)*(var 2+var 3)*(var 0*(var 2+var 3))+
      var 0*var 1*var 2*(var 2+var 3))
    (-(var 0*var 1*var 3*(var 2+var 3))) rfl

theorem parallel_dispersion (a b C z : Int) : P a b C 0 z = (z-a*C)*(z-b*C) :=
  poly_eq_of_norm (values [a,b,C,z])
    (var 3*var 3-(var 0+var 1)*(var 2+0)*var 3+var 0*var 1*var 2*(var 2+0))
    ((var 3-var 0*var 2)*(var 3-var 1*var 2)) rfl

theorem perpendicular_dispersion (a b S z : Int) : P a b 0 S z = z*(z-(a+b)*S) :=
  poly_eq_of_norm (values [a,b,S,z])
    (var 3*var 3-(var 0+var 1)*(0+var 2)*var 3+var 0*var 1*0*(0+var 2))
    (var 3*(var 3-(var 0+var 1)*var 2)) rfl

theorem wave_sum (a b C S D : Int) : slow a b C S D + fast a b C S D = 2*trace a b C S := by
  rw [slow, fast, Int.sub_eq_add_neg, iadd_four_swap, iadd_neg_left, iadd_zero, itwo_mul]

theorem wave_separation (a b C S D : Int) : fast a b C S D - slow a b C S D = 2*D := by
  rw [slow, fast, Int.sub_eq_add_neg, Int.sub_eq_add_neg, ineg_add, ineg_neg,
    iadd_four_swap, iadd_neg_right, izero_add, itwo_mul]

theorem wave_product {a b C S D : Int} (h : D*D = disc a b C S) :
    slow a b C S D * fast a b C S D = 4*constant a b C S := by
  have e (x y : Int) : (x-y)*(x+y) = x*x-y*y :=
    poly_eq_of_norm (values [x,y]) ((var 0-var 1)*(var 0+var 1)) (var 0*var 0-var 1*var 1) rfl
  rw [slow, fast, e, h, disc, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
    ineg_add, ineg_neg, ← iadd_assoc, iadd_neg_right, izero_add]

theorem wave_factor {a b C S D : Int} (h : D*D = disc a b C S) (z : Int) :
    (2*z-slow a b C S D)*(2*z-fast a b C S D) = 4*P a b C S z := by
  rw [completed_dispersion, ← h]
  exact poly_eq_of_norm (values [2*z,trace a b C S,D])
    ((var 0-(var 1-var 2))*(var 0-(var 1+var 2)))
    ((var 0-var 1)*(var 0-var 1)-var 2*var 2) rfl

theorem wave_roots {a b C S D : Int} (h : D*D = disc a b C S) (z : Int) :
    P a b C S z = 0 ↔ 2*z = slow a b C S D ∨ 2*z = fast a b C S D := by
  constructor
  · intro e
    have t := wave_factor h z
    rw [e, imul_zero] at t
    cases Int.decEq (2*z-slow a b C S D) 0 with
    | isTrue p => exact Or.inl (isub_eq_zero_iff.mp p)
    | isFalse p =>
      exact Or.inr (isub_eq_zero_iff.mp (imul_cancel_ne_zero_af p (t.trans (imul_zero _).symm)))
  · intro e
    apply imul_cancel_ne_zero_af (k := 4) (by decide)
    rw [← wave_factor h, imul_zero]
    cases e with
    | inl p => rw [p, isub_self, izero_mul]
    | inr p => rw [p, isub_self, imul_zero]

theorem wave_bracket {a b C S D z : Int} (h : D*D = disc a b C S)
    (hd : 0 ≤ D) (hz : P a b C S z ≤ 0) :
    slow a b C S D ≤ 2*z ∧ 2*z ≤ fast a b C S D := by
  have e := imul_le_left four_nonneg hz
  rw [completed_dispersion, ← h, imul_zero] at e
  have u := iadd_le_iadd_af e (ile_refl_af (D*D))
  rw [Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero, izero_add] at u
  have r := square_bound hd u
  have l : -(2*z-trace a b C S) ≤ D := by
    apply square_bound hd
    rw [ineg_mul, imul_neg, ineg_neg]
    exact u
  constructor
  · apply ile_of_sub_nonneg
    have t := isub_nonneg_of_le l
    rw [Int.sub_eq_add_neg, ineg_neg] at t
    rw [slow, Int.sub_eq_add_neg, Int.sub_eq_add_neg, ineg_add, ineg_neg,
      ← iadd_assoc, iadd_comm]
    exact t
  · apply ile_of_sub_nonneg
    have t := isub_nonneg_of_le r
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, ineg_add, ineg_neg, iadd_comm (-_),
      ← iadd_assoc, iadd_comm D] at t
    exact t

theorem magnetosonic_order {a b c s D : Int}
    (h : D*D = disc a b (c*c) (s*s)) (hd : 0 ≤ D) :
    slow a b (c*c) (s*s) D ≤ 2*(b*(c*c)) ∧ 2*(b*(c*c)) ≤ fast a b (c*c) (s*s) D :=
  wave_bracket h hd (alfven_nonpos a b c s)

theorem sound_bracket {a b C S D : Int} (h : D*D = disc a b C S)
    (hd : 0 ≤ D) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ S) (hk : 0 ≤ C+S) :
    slow a b C S D ≤ 2*(a*(C+S)) ∧ 2*(a*(C+S)) ≤ fast a b C S D := by
  apply wave_bracket h hd
  rw [sound_point]
  exact neg_nonpos (imul_nonneg_af (imul_nonneg_af (imul_nonneg_af ha hb) hs) hk)

theorem slow_nonneg {a b C S D : Int} (h : D*D = disc a b C S) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ C) (hk : 0 ≤ C+S) : 0 ≤ slow a b C S D := by
  apply isub_nonneg_of_le
  apply square_bound (imul_nonneg_af (ile_add_nonneg ha hb) hk)
  rw [h]
  exact discriminant_upper ha hb hc hk

theorem fast_bound {a b C S D : Int} (h : D*D = disc a b C S) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ C) (hk : 0 ≤ C+S) : fast a b C S D ≤ 2*trace a b C S := by
  have t := iadd_le_iadd_af (slow_nonneg h ha hb hc hk) (ile_refl_af (fast a b C S D))
  rw [izero_add, wave_sum] at t
  exact t

theorem repeated_speed {a b C S D : Int} (h : D*D = disc a b C S) :
    fast a b C S D = slow a b C S D ↔ disc a b C S = 0 := by
  rw [← h]
  apply Iff.trans isub_eq_zero_iff.symm
  rw [wave_separation]
  constructor
  · intro e
    have p := imul_cancel_ne_zero_af (k := 2) (by decide) (e.trans (imul_zero _).symm)
    rw [p, imul_zero]
  · intro e
    cases Int.decEq D 0 with
    | isTrue p => rw [p, imul_zero]
    | isFalse p =>
      exact False.elim (p (imul_cancel_ne_zero_af p (e.trans (imul_zero _).symm)))

end ExactCert4.Stokes
