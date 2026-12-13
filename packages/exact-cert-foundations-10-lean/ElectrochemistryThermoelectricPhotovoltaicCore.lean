-- SPDX-License-Identifier: Apache-2.0
import QuantizationRotationCodebookCore

/-!
# Electrochemical currents, conversion efficiency and heat exchange

Each quotient is represented by its numerator and denominator. Comparisons
are cross products and require positive denominators for the ratio reading.
Exponential and logarithmic coordinates are specified at each use.
-/

namespace ExactCert10.Thermal

open PExpr Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure Fraction where
  num : Int
  den : Int

def Positive (w : Fraction) := 0 < w.num ∧ 0 < w.den

/-! ## Tafel branches and the mixed potential

Write u,v for logs of the exchange current magnitudes, x,y for the
equilibrium potentials and a,b for positive Tafel slopes. At common
log current j the two branch potentials are x+a(j−u) and y−b(j−v).
The solution for j and for the intersection voltage has denominator a+b.
-/

def anode (x a j u : Int) := x + (a*(j - u))

def cathode (y b j v : Int) := y - (b*(j - v))

def logCurrent (x y a b u v : Int) := y - x + (a*u) + (b*v)

def mixed (x y a b u v : Int) := b*x + (a*y) + (a*b*(v - u))

theorem tafel_separation (x a j u y b v : Int) :
    anode x a j u - cathode y b j v = (a + b)*j - logCurrent x y a b u v :=
  poly_eq_of_norm (values [x, a, j, u, y, b, v])
    (var 0 + (var 1*(var 2 - var 3)) - (var 4 - (var 5*(var 2 - var 6))))
    ((var 1 + var 5)*var 2 - (var 4 - var 0 + (var 1*var 3) + (var 5*var 6))) rfl

theorem tafel_intersection (b x a j u y v : Int) :
    b*anode x a j u + (a*cathode y b j v) = mixed x y a b u v :=
  poly_eq_of_norm (values [b, x, a, j, u, y, v])
    (var 0*(var 1 + (var 2*(var 3 - var 4))) + (var 2*(var 5 - (var 0*(var 3 - var 6)))))
    (var 0*var 1 + (var 2*var 5) + (var 2*var 0*(var 6 - var 4))) rfl

theorem tafel_anodic_overpotential (x y a b u v : Int) :
    mixed x y a b u v - ((a + b)*x) = a*(y - x + (b*(v - u))) :=
  poly_eq_of_norm (values [x, y, a, b, u, v])
    (var 3*var 0 + (var 2*var 1) + (var 2*var 3*(var 5 - var 4)) - ((var 2 + var 3)*var 0))
    (var 2*(var 1 - var 0 + (var 3*(var 5 - var 4)))) rfl

theorem tafel_cathodic_overpotential (a b y x u v : Int) :
    (a + b)*y - mixed x y a b u v = b*(y - x + (a*(u - v))) :=
  poly_eq_of_norm (values [a, b, y, x, u, v])
    ((var 0 + var 1)*var 2 - (var 1*var 3 + (var 0*var 2) + (var 0*var 1*(var 5 - var 4))))
    (var 1*(var 2 - var 3 + (var 0*(var 4 - var 5)))) rfl

theorem log_reference_change (x y a b u t v : Int) :
    logCurrent x y a b (u + t) (v + t) = logCurrent x y a b u v + ((a + b)*t) :=
  poly_eq_of_norm (values [x, y, a, b, u, t, v])
    (var 1 - var 0 + (var 2*(var 4 + var 5)) + (var 3*(var 6 + var 5)))
    (var 1 - var 0 + (var 2*var 4) + (var 3*var 6) + ((var 2 + var 3)*var 5)) rfl

theorem voltage_reference_change (x t y a b u v : Int) :
    mixed (x + t) (y + t) a b u v = mixed x y a b u v + ((a + b)*t) :=
  poly_eq_of_norm (values [x, t, y, a, b, u, v])
    (var 4*(var 0 + var 1) + (var 3*(var 2 + var 1)) + (var 3*var 4*(var 6 - var 5)))
    (var 4*var 0 + (var 3*var 2) + (var 3*var 4*(var 6 - var 5)) + ((var 3 + var 4)*var 1)) rfl

theorem tafel_area_tradeoff (x y a b u v t : Int) :
    mixed x y a b u (v + t) = mixed x y a b (u - t) v :=
  poly_eq_of_norm (values [x, y, a, b, u, v, t])
    (var 3*var 0 + (var 2*var 1) + (var 2*var 3*(var 5 + var 6 - var 4)))
    (var 3*var 0 + (var 2*var 1) + (var 2*var 3*(var 5 - (var 4 - var 6)))) rfl

theorem balanced_exchange (x y a b u : Int) :
    mixed x y a b u u = b*x + (a*y) :=
  poly_eq_of_norm (values [x, y, a, b, u])
    (var 3*var 0 + (var 2*var 1) + (var 2*var 3*(var 4 - var 4)))
    (var 3*var 0 + (var 2*var 1)) rfl

theorem tafel_current_iff (x y a b j u v : Int) :
    anode x a j u = cathode y b j v ↔ (a+b)*j = logCurrent x y a b u v := by
  constructor
  · intro h
    apply isub_eq_zero_iff.mp
    rw [← tafel_separation, h, isub_self]
  · intro h
    apply isub_eq_zero_iff.mp
    rw [tafel_separation, h, isub_self]

theorem mixed_voltage {x y a b j u v : Int}
    (h : anode x a j u = cathode y b j v) :
    (a+b)*anode x a j u = mixed x y a b u v := by
  rw [← tafel_intersection b x a j u y v, ← h, iadd_comm a, iadd_mul]

theorem tafel_unique {x y a b j k u v : Int} (ha : 0 < a) (hb : 0 < b)
    (hj : anode x a j u = cathode y b j v) (hk : anode x a k u = cathode y b k v) :
    j = k :=
  imul_cancel_ne_zero_af (pos_ne (ilt_add_pos_nonneg ha (pos_nonneg hb)))
    (((tafel_current_iff _ _ _ _ _ _ _).mp hj).trans
      ((tafel_current_iff _ _ _ _ _ _ _).mp hk).symm)

theorem mixed_above_anode {a b x y u v : Int} (h1 : u ≤ v) (h2 : 0 ≤ b) (ha : 0 < a) (h4 : x < y)
    :
    (a + b)*x < mixed x y a b u v := by
  apply lt_of_gap
  rw [tafel_anodic_overpotential]
  exact imul_pos_af ha (ilt_add_pos_nonneg (gap_pos h4) (imul_nonneg_af h2 (isub_nonneg_of_le h1)))

theorem mixed_below_cathode {x y a b u v : Int} (h1 : v ≤ u) (h2 : 0 ≤ a) (hb : 0 < b)
    (h4 : x < y) :
    mixed x y a b u v < (a + b)*y := by
  apply lt_of_gap
  rw [tafel_cathodic_overpotential]
  exact imul_pos_af hb (ilt_add_pos_nonneg (gap_pos h4) (imul_nonneg_af h2 (isub_nonneg_of_le h1)))

theorem nobler_cathode_current {x y a b u v z : Int} (h1 : y < z) :
    logCurrent x y a b u v < logCurrent x z a b u v := by
  apply lt_of_gap
  have identity : logCurrent x z a b u v - logCurrent x y a b u v = z - y :=
    poly_eq_of_norm (values [x, z, a, b, u, v, y])
      (var 1 - var 0 + (var 2*var 4) + (var 3*var 5) - (var 6 - var 0 + (var 2*var 4) + (var 3*var 5)))
      (var 1 - var 6) rfl
  rw [identity]
  exact gap_pos h1

theorem cathode_activation {x y a b u v w : Int} (ha : 0 < a) (hb : 0 < b) (h3 : v < w) :
    mixed x y a b u v < mixed x y a b u w := by
  apply lt_of_gap
  have identity : mixed x y a b u w - mixed x y a b u v = a*b*(w - v) :=
    poly_eq_of_norm (values [x, y, a, b, u, w, v])
      (var 3*var 0 + (var 2*var 1) + (var 2*var 3*(var 5 - var 4)) - (var 3*var 0 + (var 2*var 1) +
        (var 2*var 3*(var 6 - var 4))))
      (var 2*var 3*(var 5 - var 6)) rfl
  rw [identity]
  exact imul_pos_af (imul_pos_af ha hb) (gap_pos h3)

theorem anode_activation {x y a b w v u : Int} (ha : 0 < a) (hb : 0 < b) (h3 : u < w) :
    mixed x y a b w v < mixed x y a b u v := by
  apply lt_of_gap
  have identity : mixed x y a b u v - mixed x y a b w v = a*b*(w - u) :=
    poly_eq_of_norm (values [x, y, a, b, u, v, w])
      (var 3*var 0 + (var 2*var 1) + (var 2*var 3*(var 5 - var 4)) - (var 3*var 0 + (var 2*var 1) +
        (var 2*var 3*(var 5 - var 6))))
      (var 2*var 3*(var 6 - var 4)) rfl
  rw [identity]
  exact imul_pos_af (imul_pos_af ha hb) (gap_pos h3)

/-! ## Butler–Volmer and linear polarization

At equal transfer coefficients the forward and backward exponential
factors are u/v and v/u. The net current below has denominator uv.
For differential polarization, the two Tafel slopes need not agree.
The slope in current per volt is i q (a+b)/(ab), where q converts
the base of the logs.
-/

def forward (i u : Int) := i*u*u

def backward (i v : Int) := -i*v*v

def net (i u v : Int) := forward i u + backward i v

def slope (i q a b : Int) := i*q*(a + b)

theorem mixed_current_balance (i t : Int) :
    forward i t + backward i t = 0 :=
  poly_eq_of_norm (values [i, t])
    (var 0*var 1*var 1 + (-var 0*var 1*var 1))
    0 rfl

theorem bv_reversal (i u v : Int) :
    net i u v = -(net i v u) :=
  poly_eq_of_norm (values [i, u, v])
    (var 0*var 1*var 1 + (-var 0*var 2*var 2))
    (-(var 0*var 2*var 2 + (-var 0*var 1*var 1))) rfl

theorem bv_difference (i u v : Int) :
    net i u v = i*(u - v)*(u + v) :=
  poly_eq_of_norm (values [i, u, v])
    (var 0*var 1*var 1 + (-var 0*var 2*var 2))
    (var 0*(var 1 - var 2)*(var 1 + var 2)) rfl

theorem bv_small_signal (i v h : Int) :
    net i (v + h) v = 2*i*v*h + (i*h*h) :=
  poly_eq_of_norm (values [i, v, h])
    (var 0*(var 1 + var 2)*(var 1 + var 2) + (-var 0*var 1*var 1))
    (2*var 0*var 1*var 2 + (var 0*var 2*var 2)) rfl

theorem bv_exchange_superposition (i j u v : Int) :
    net (i + j) u v = net i u v + net j u v :=
  poly_eq_of_norm (values [i, j, u, v])
    ((var 0 + var 1)*var 2*var 2 + (-(var 0 + var 1)*var 3*var 3))
    (var 0*var 2*var 2 + (-var 0*var 3*var 3) + (var 1*var 2*var 2 + (-var 1*var 3*var 3))) rfl

theorem bv_gross_net_square (i u v : Int) :
    sq (forward i u - backward i v) - sq (net i u v) = 4*sq (i*u*v) :=
  poly_eq_of_norm (values [i, u, v])
    ((var 0*var 1*var 1 - (-var 0*var 2*var 2))*(var 0*var 1*var 1 - (-var 0*var 2*var 2)) -
      ((var 0*var 1*var 1 + (-var 0*var 2*var 2))*(var 0*var 1*var 1 + (-var 0*var 2*var 2))))
    (4*(var 0*var 1*var 2*(var 0*var 1*var 2))) rfl

theorem bv_forward_reverse_product (i u v : Int) :
    forward i u*backward i v = -(sq (i*u*v)) :=
  poly_eq_of_norm (values [i, u, v])
    (var 0*var 1*var 1*(-var 0*var 2*var 2))
    (-(var 0*var 1*var 2*(var 0*var 1*var 2))) rfl

theorem bv_two_steps (i u s v t : Int) :
    net i (u*s) (v*t) = sq s*net i u v + (sq v*net i s t) :=
  poly_eq_of_norm (values [i, u, s, v, t])
    (var 0*(var 1*var 2)*(var 1*var 2) + (-var 0*(var 3*var 4)*(var 3*var 4)))
    (var 2*var 2*(var 0*var 1*var 1 + (-var 0*var 3*var 3)) + (var 3*var 3*(var 0*var 2*var 2 +
      (-var 0*var 4*var 4)))) rfl

theorem bv_voltage_double (i u v : Int) :
    net i (u*u) (v*v) = net i u v*(u*u + (v*v)) :=
  poly_eq_of_norm (values [i, u, v])
    (var 0*(var 1*var 1)*(var 1*var 1) + (-var 0*(var 2*var 2)*(var 2*var 2)))
    ((var 0*var 1*var 1 + (-var 0*var 2*var 2))*(var 1*var 1 + (var 2*var 2))) rfl

theorem polarization_parallel_branches (i q a b : Int) :
    slope i q a b = i*q*b + (i*q*a) :=
  poly_eq_of_norm (values [i, q, a, b])
    (var 0*var 1*(var 2 + var 3))
    (var 0*var 1*var 3 + (var 0*var 1*var 2)) rfl

theorem stern_geary_symmetric (i q a : Int) :
    slope i q a a = 2*i*q*a :=
  poly_eq_of_norm (values [i, q, a])
    (var 0*var 1*(var 2 + var 2))
    (2*var 0*var 1*var 2) rfl

theorem bv_forward_positive {i u : Int} (h1 : u ≠ 0) (hi : 0 < i) :
    0 < forward i u := by
  have identity : forward i u = i*sq u :=
    poly_eq_of_norm (values [i, u])
      (var 0*var 1*var 1)
      (var 0*(var 1*var 1)) rfl
  rw [identity]
  exact imul_pos_af hi (isq_pos_of_ne_zero_af h1)

theorem bv_backward_negative {i v : Int} (h1 : v ≠ 0) (hi : 0 < i) :
    backward i v < 0 := by
  apply lt_of_gap
  have identity : 0 - backward i v = i*sq v :=
    poly_eq_of_norm (values [i, v])
      (0 - (-var 0*var 1*var 1))
      (var 0*(var 1*var 1)) rfl
  rw [identity]
  exact imul_pos_af hi (isq_pos_of_ne_zero_af h1)

theorem bv_anodic {i u v : Int} (h1 : 0 ≤ v) (hi : 0 < i) (h3 : v < u) :
    0 < net i u v := by
  have identity : net i u v = i*(u - v)*(u - v + (2*v)) :=
    poly_eq_of_norm (values [i, u, v])
      (var 0*var 1*var 1 + (-var 0*var 2*var 2))
      (var 0*(var 1 - var 2)*(var 1 - var 2 + (2*var 2))) rfl
  rw [identity]
  exact imul_pos_af (imul_pos_af hi (gap_pos h3)) (ilt_add_pos_nonneg (gap_pos h3) (imul_nonneg_af
    (pos_nonneg (by decide)) h1))

theorem bv_cathodic {i u v : Int} (h1 : 0 ≤ u) (hi : 0 < i) (h3 : u < v) :
    net i u v < 0 := by
  apply lt_of_gap
  have identity : 0 - net i u v = i*(v - u)*(v - u + (2*u)) :=
    poly_eq_of_norm (values [i, u, v])
      (0 - (var 0*var 1*var 1 + (-var 0*var 2*var 2)))
      (var 0*(var 2 - var 1)*(var 2 - var 1 + (2*var 1))) rfl
  rw [identity]
  exact imul_pos_af (imul_pos_af hi (gap_pos h3)) (ilt_add_pos_nonneg (gap_pos h3) (imul_nonneg_af
    (pos_nonneg (by decide)) h1))

theorem bv_current_strict {i u v s t : Int} (hi : 0 < i) (h2 : u*t < s*v) (hs : 0 < s)
    (hu : 0 < u) (hv : 0 < v) (ht : 0 < t) :
    net i u v*(s*t) < net i s t*(u*v) := by
  apply lt_of_gap
  have identity : net i s t*(u*v) - (net i u v*(s*t)) = i*(s*v - (u*t))*(s*u + (v*t)) :=
    poly_eq_of_norm (values [i, s, t, u, v])
      ((var 0*var 1*var 1 + (-var 0*var 2*var 2))*(var 3*var 4) - ((var 0*var 3*var 3 +
        (-var 0*var 4*var 4))*(var 1*var 2)))
      (var 0*(var 1*var 4 - (var 3*var 2))*(var 1*var 3 + (var 4*var 2))) rfl
  rw [identity]
  exact imul_pos_af (imul_pos_af hi (gap_pos h2)) (ilt_add_pos_nonneg (imul_pos_af hs hu)
    (pos_nonneg (imul_pos_af hv ht)))

theorem stern_geary_positive {i q a b : Int} (hi : 0 < i) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) :
    0 < slope i q a b := by
  exact imul_pos_af (imul_pos_af hi hq) (ilt_add_pos_nonneg ha (pos_nonneg hb))

theorem slope_grows_with_corrosion {i q a b j : Int} (h1 : i < j) (hq : 0 < q) (ha : 0 < a)
    (hb : 0 < b) :
    slope i q a b < slope j q a b := by
  apply lt_of_gap
  have identity : slope j q a b - slope i q a b = (j - i)*q*(a + b) :=
    poly_eq_of_norm (values [j, q, a, b, i])
      (var 0*var 1*(var 2 + var 3) - (var 4*var 1*(var 2 + var 3)))
      ((var 0 - var 4)*var 1*(var 2 + var 3)) rfl
  rw [identity]
  exact imul_pos_af (imul_pos_af (gap_pos h1) hq) (ilt_add_pos_nonneg ha (pos_nonneg hb))

theorem polarization_below_anodic {a b i q : Int} (h1 : a ≠ 0) (hi : 0 < i) (hq : 0 < q) :
    a*b*i*q < a*slope i q a b := by
  apply lt_of_gap
  have identity : a*slope i q a b - (a*b*i*q) = sq a*i*q :=
    poly_eq_of_norm (values [a, i, q, b])
      (var 0*(var 1*var 2*(var 0 + var 3)) - (var 0*var 3*var 1*var 2))
      (var 0*var 0*var 1*var 2) rfl
  rw [identity]
  exact imul_pos_af (imul_pos_af (isq_pos_of_ne_zero_af h1) hi) hq

theorem polarization_below_cathodic {a b i q : Int} (h1 : b ≠ 0) (hi : 0 < i) (hq : 0 < q) :
    a*b*i*q < b*slope i q a b := by
  apply lt_of_gap
  have identity : b*slope i q a b - (a*b*i*q) = sq b*i*q :=
    poly_eq_of_norm (values [b, i, q, a])
      (var 0*(var 1*var 2*(var 3 + var 0)) - (var 3*var 0*var 1*var 2))
      (var 0*var 0*var 1*var 2) rfl
  rw [identity]
  exact imul_pos_af (imul_pos_af (isq_pos_of_ne_zero_af h1) hi) hq

theorem stern_geary_anodic_sensitivity {a b i q c : Int} (h1 : b ≠ 0) (hi : 0 < i) (hq : 0 < q)
    (h4 : a < c) :
    a*b*slope i q c b < c*b*slope i q a b := by
  apply lt_of_gap
  have identity : c*b*slope i q a b - (a*b*slope i q c b) = i*q*sq b*(c - a) :=
    poly_eq_of_norm (values [c, b, i, q, a])
      (var 0*var 1*(var 2*var 3*(var 4 + var 1)) - (var 4*var 1*(var 2*var 3*(var 0 + var 1))))
      (var 2*var 3*(var 1*var 1)*(var 0 - var 4)) rfl
  rw [identity]
  exact imul_pos_af (imul_pos_af (imul_pos_af hi hq) (isq_pos_of_ne_zero_af h1)) (gap_pos h4)

theorem stern_geary_max_fixed_sum (a b : Int) :
    4*a*b ≤ sq (a + b) := by
  apply ile_of_sub_nonneg
  have identity : sq (a + b) - (4*a*b) = sq (a - b) :=
    poly_eq_of_norm (values [a, b])
      ((var 0 + var 1)*(var 0 + var 1) - (4*var 0*var 1))
      ((var 0 - var 1)*(var 0 - var 1)) rfl
  rw [identity]
  exact isq_nonneg_af (a - b)

theorem balance_forces_equal_factors {i u v : Int} (hi : 0 < i) (hu : 0 < u)
    (hv : 0 < v) (h : forward i u + backward i v = 0) : u = v := by
  change net i u v = 0 at h
  rw [bv_difference, imul_comm] at h
  have k := pos_ne (ilt_add_pos_nonneg hu (pos_nonneg hv))
  have m := imul_cancel_ne_zero_af k (h.trans (imul_zero _).symm)
  exact isub_eq_zero_iff.mp (imul_cancel_ne_zero_af (pos_ne hi) (m.trans (imul_zero _).symm))

def resistance (i q a b : Int) : Fraction := ⟨a*b, slope i q a b⟩

theorem stern_geary_resistance {i q a b : Int}
    (hi : 0 < i) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) :
    Positive (resistance i q a b) :=
  ⟨imul_pos_af ha hb, stern_geary_positive hi hq ha hb⟩

theorem corrosion_from_slope {i j q a b : Int}
    (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (e : slope i q a b = slope j q a b) : i = j := by
  unfold slope at e
  rw [imul_assoc, imul_assoc, imul_comm i, imul_comm j] at e
  exact imul_cancel_ne_zero_af
    (pos_ne (imul_pos_af hq (ilt_add_pos_nonneg ha (pos_nonneg hb)))) e

/-! ## Faraday mass balance and galvanic coupling

Q is integrated current. The dissolved mass M Q/(n F) uses molar
mass M and electron number n. In an area balance the cathodic density
is a positive magnitude.
-/

def charge (i t : Int) := i*t

def loss (m i t : Int) := m*charge i t

def coupled (a c u v : Int) := a*u - (c*v)

theorem faraday_exposure (m i t s : Int) :
    loss m i (t + s) = loss m i t + loss m i s :=
  poly_eq_of_norm (values [m, i, t, s])
    (var 0*(var 1*(var 2 + var 3)))
    (var 0*(var 1*var 2) + (var 0*(var 1*var 3))) rfl

theorem faraday_pulses (m i j t : Int) :
    loss m (i + j) t = loss m i t + loss m j t :=
  poly_eq_of_norm (values [m, i, j, t])
    (var 0*((var 1 + var 2)*var 3))
    (var 0*(var 1*var 3) + (var 0*(var 2*var 3))) rfl

theorem faraday_reverse_pulse (m i t j s : Int) :
    loss m i t + loss m (-j) s = m*(charge i t - charge j s) :=
  poly_eq_of_norm (values [m, i, t, j, s])
    (var 0*(var 1*var 2) + (var 0*(-var 3*var 4)))
    (var 0*(var 1*var 2 - (var 3*var 4))) rfl

theorem faraday_duty_cycle (m i t k : Int) :
    loss m i t*k = loss m (k*i) t :=
  poly_eq_of_norm (values [m, i, t, k])
    (var 0*(var 1*var 2)*var 3)
    (var 0*(var 3*var 1*var 2)) rfl

theorem faraday_parasitic (m i t j : Int) :
    loss m i t - loss m j t = loss m (i - j) t :=
  poly_eq_of_norm (values [m, i, t, j])
    (var 0*(var 1*var 2) - (var 0*(var 3*var 2)))
    (var 0*((var 1 - var 3)*var 2)) rfl

theorem faraday_alloy_partition (m i t n j : Int) :
    loss m i t + loss n j t = loss m (i + j) t + ((n - m)*charge j t) :=
  poly_eq_of_norm (values [m, i, t, n, j])
    (var 0*(var 1*var 2) + (var 3*(var 4*var 2)))
    (var 0*((var 1 + var 4)*var 2) + ((var 3 - var 0)*(var 4*var 2))) rfl

theorem electron_balance (m n f i t : Int) :
    loss m (n*f*i) t = m*(n*f)*charge i t :=
  poly_eq_of_norm (values [m, n, f, i, t])
    (var 0*(var 1*var 2*var 3*var 4))
    (var 0*(var 1*var 2)*(var 3*var 4)) rfl

theorem galvanic_residual (a c u v : Int) :
    coupled a c u v = coupled a a u v - ((c - a)*v) :=
  poly_eq_of_norm (values [a, c, u, v])
    (var 0*var 2 - (var 1*var 3))
    (var 0*var 2 - (var 0*var 3) - ((var 1 - var 0)*var 3)) rfl

theorem galvanic_divider (a c j : Int) :
    coupled a c (c*j) (a*j) = 0 :=
  poly_eq_of_norm (values [a, c, j])
    (var 0*(var 1*var 2) - (var 1*(var 0*var 2)))
    0 rfl

theorem galvanic_parallel_cathodes (a c d u v : Int) :
    coupled a (c + d) u v = coupled a c u v - (d*v) :=
  poly_eq_of_norm (values [a, c, d, u, v])
    (var 0*var 3 - ((var 1 + var 2)*var 4))
    (var 0*var 3 - (var 1*var 4) - (var 2*var 4)) rfl

theorem galvanic_common_area (k a c u v : Int) :
    coupled (k*a) (k*c) u v = k*coupled a c u v :=
  poly_eq_of_norm (values [k, a, c, u, v])
    (var 0*var 1*var 3 - (var 0*var 2*var 4))
    (var 0*(var 1*var 3 - (var 2*var 4))) rfl

theorem galvanic_rate_difference (a u v c : Int) :
    a*(u - v) = coupled a c u v + ((c - a)*v) :=
  poly_eq_of_norm (values [a, u, v, c])
    (var 0*(var 1 - var 2))
    (var 0*var 1 - (var 3*var 2) + ((var 3 - var 0)*var 2)) rfl

theorem faraday_mass_positive {m i t : Int} (hm : 0 < m) (hi : 0 < i) (ht : 0 < t) :
    0 < loss m i t := by
  have identity : loss m i t = m*i*t :=
    poly_eq_of_norm (values [m, i, t])
      (var 0*(var 1*var 2))
      (var 0*var 1*var 2) rfl
  rw [identity]
  exact imul_pos_af (imul_pos_af hm hi) ht

theorem faraday_time_order {m i s t : Int} (hm : 0 < m) (hi : 0 < i) (h3 : s < t) :
    loss m i s < loss m i t := by
  apply lt_of_gap
  have identity : loss m i t - loss m i s = m*i*(t - s) :=
    poly_eq_of_norm (values [m, i, t, s])
      (var 0*(var 1*var 2) - (var 0*(var 1*var 3)))
      (var 0*var 1*(var 2 - var 3)) rfl
  rw [identity]
  exact imul_pos_af (imul_pos_af hm hi) (gap_pos h3)

theorem faraday_current_order {m i t j : Int} (hm : 0 < m) (h2 : i < j) (ht : 0 < t) :
    loss m i t < loss m j t := by
  apply lt_of_gap
  have identity : loss m j t - loss m i t = m*(j - i)*t :=
    poly_eq_of_norm (values [m, j, t, i])
      (var 0*(var 1*var 2) - (var 0*(var 3*var 2)))
      (var 0*(var 1 - var 3)*var 2) rfl
  rw [identity]
  exact imul_pos_af (imul_pos_af hm (gap_pos h2)) ht

theorem faraday_valence_order {m i t n f k : Int} (hm : 0 < m) (hi : 0 < i) (ht : 0 < t)
    (h4 : n < k) (hf : 0 < f) :
    loss m i t*(n*f) < loss m i t*(k*f) := by
  apply lt_of_gap
  have identity : loss m i t*(k*f) - (loss m i t*(n*f)) = m*i*t*(k - n)*f :=
    poly_eq_of_norm (values [m, i, t, k, f, n])
      (var 0*(var 1*var 2)*(var 3*var 4) - (var 0*(var 1*var 2)*(var 5*var 4)))
      (var 0*var 1*var 2*(var 3 - var 5)*var 4) rfl
  rw [identity]
  exact imul_pos_af (imul_pos_af (imul_pos_af (imul_pos_af hm hi) ht) (gap_pos h4)) hf

theorem galvanic_area_order {c v b a : Int} (hc : 0 < c) (hv : 0 < v) (h3 : b < a) :
    c*v*b < c*v*a := by
  apply lt_of_gap
  have identity : c*v*a - (c*v*b) = c*v*(a - b) :=
    poly_eq_of_norm (values [c, v, a, b])
      (var 0*var 1*var 2 - (var 0*var 1*var 3))
      (var 0*var 1*(var 2 - var 3)) rfl
  rw [identity]
  exact imul_pos_af (imul_pos_af hc hv) (gap_pos h3)

theorem galvanic_dissolution_gain {m a v t c : Int} (hm : 0 < m) (h2 : a < c) (hv : 0 < v)
    (ht : 0 < t) :
    loss m (a*v) t < loss m (c*v) t := by
  apply lt_of_gap
  have identity : loss m (c*v) t - loss m (a*v) t = m*(c - a)*v*t :=
    poly_eq_of_norm (values [m, c, v, t, a])
      (var 0*(var 1*var 2*var 3) - (var 0*(var 4*var 2*var 3)))
      (var 0*(var 1 - var 4)*var 2*var 3) rfl
  rw [identity]
  exact imul_pos_af (imul_pos_af (imul_pos_af hm (gap_pos h2)) hv) ht

def dissolved (m q n f : Int) : Fraction := ⟨m*q, n*f⟩

theorem faraday_mass_ratio {m q n f : Int} (hm : 0 < m) (hq : 0 < q)
    (hn : 0 < n) (hf : 0 < f) : Positive (dissolved m q n f) :=
  ⟨imul_pos_af hm hq, imul_pos_af hn hf⟩

theorem faraday_proportional {m n f x y u v : Int} (hn : 0 < n) (hf : 0 < f)
    (hx : (n*f)*x = m*u) (hy : (n*f)*y = m*v) : x*v = y*u := by
  apply imul_cancel_ne_zero_af (pos_ne (imul_pos_af hn hf))
  rw [← imul_assoc, ← imul_assoc (n*f) y, hx, hy]
  exact poly_eq_of_norm (values [m, u, v])
    (var 0*var 1*var 2)
    (var 0*var 2*var 1) rfl

theorem faraday_equal_charge {m i t j s : Int} (hm : m ≠ 0) :
    loss m i t = loss m j s ↔ charge i t = charge j s :=
  ⟨imul_cancel_ne_zero_af hm, congrArg (m * ·)⟩

theorem galvanic_balance {a c u v : Int} (h : coupled a c u v = 0) : a*u = c*v :=
  isub_eq_zero_iff.mp h

theorem anodic_amplification {a c u v : Int} (ha : 0 < a) (hv : 0 < v)
    (h : a < c) (e : coupled a c u v = 0) : v < u := by
  apply unscale_lt ha
  rw [galvanic_balance e, imul_comm a, imul_comm c]
  exact scale_lt hv h

theorem anodic_density_unique {a c u v w : Int} (ha : 0 < a)
    (h : coupled a c u v = 0) (k : coupled a c w v = 0) : u = w :=
  imul_cancel_ne_zero_af (pos_ne ha) ((galvanic_balance h).trans (galvanic_balance k).symm)

theorem coupled_mass {a c u v : Int} (h : coupled a c u v = 0) (m t : Int) :
    a*loss m u t = c*loss m v t := by
  have g : a*loss m u t = m*(a*u)*t := poly_eq_of_norm (values [a, m, u, t])
    (var 0*(var 1*(var 2*var 3)))
    (var 1*(var 0*var 2)*var 3) rfl
  have f : c*loss m v t = m*(c*v)*t := poly_eq_of_norm (values [c, m, v, t])
    (var 0*(var 1*(var 2*var 3)))
    (var 1*(var 0*var 2)*var 3) rfl
  rw [g, f, galvanic_balance h]

/-! ## Diffusion-limited interphase

The integrated law for a film initially of thickness l is
L² = l² + k t. The secant growth rate is k/(L+l).
-/

def film (l k t : Int) := sq l + (k*t)

theorem film_increment (l k t : Int) :
    film l k t - sq l = k*t :=
  poly_eq_of_norm (values [l, k, t])
    (var 0*var 0 + (var 1*var 2) - (var 0*var 0))
    (var 1*var 2) rfl

theorem film_secant (u l k t : Int) :
    (u - l)*(u + l) - (k*t) = sq u - film l k t :=
  poly_eq_of_norm (values [u, l, k, t])
    ((var 0 - var 1)*(var 0 + var 1) - (var 2*var 3))
    (var 0*var 0 - (var 1*var 1 + (var 2*var 3))) rfl

theorem film_intervals (l k t s : Int) :
    film l k (t + s) = film l k t + (k*s) :=
  poly_eq_of_norm (values [l, k, t, s])
    (var 0*var 0 + (var 1*(var 2 + var 3)))
    (var 0*var 0 + (var 1*var 2) + (var 1*var 3)) rfl

theorem film_age_shift (l k t s : Int) :
    film l k t - film l k s = k*(t - s) :=
  poly_eq_of_norm (values [l, k, t, s])
    (var 0*var 0 + (var 1*var 2) - (var 0*var 0 + (var 1*var 3)))
    (var 1*(var 2 - var 3)) rfl

theorem film_initial_bias (l k t m : Int) :
    film l k t - film m k t = (l - m)*(l + m) :=
  poly_eq_of_norm (values [l, k, t, m])
    (var 0*var 0 + (var 1*var 2) - (var 3*var 3 + (var 1*var 2)))
    ((var 0 - var 3)*(var 0 + var 3)) rfl

theorem film_process_shift (l k t h : Int) :
    film l k t - film l h t = (k - h)*t :=
  poly_eq_of_norm (values [l, k, t, h])
    (var 0*var 0 + (var 1*var 2) - (var 0*var 0 + (var 3*var 2)))
    ((var 1 - var 3)*var 2) rfl

theorem film_scale (c l k t : Int) :
    film (c*l) k (c*c*t) = c*c*film l k t :=
  poly_eq_of_norm (values [c, l, k, t])
    (var 0*var 1*(var 0*var 1) + (var 2*(var 0*var 0*var 3)))
    (var 0*var 0*(var 1*var 1 + (var 2*var 3))) rfl

theorem film_two_rates (l k t h s : Int) :
    film l k t + (h*s) = film l h (t + s) + ((k - h)*t) :=
  poly_eq_of_norm (values [l, k, t, h, s])
    (var 0*var 0 + (var 1*var 2) + (var 3*var 4))
    (var 0*var 0 + (var 3*(var 2 + var 4)) + ((var 1 - var 3)*var 2)) rfl

theorem film_positive {l k t : Int} (hk : 0 < k) (ht : 0 < t) :
    0 < film l k t := by
  exact ilt_add_nonneg_pos (isq_nonneg_af l) (imul_pos_af hk ht)

theorem film_time_strict {l k s t : Int} (hk : 0 < k) (h2 : s < t) :
    film l k s < film l k t := by
  apply lt_of_gap
  rw [film_age_shift]
  exact imul_pos_af hk (gap_pos h2)

theorem film_temperature_response {l h t k : Int} (h1 : h < k) (ht : 0 < t) :
    film l h t < film l k t := by
  apply lt_of_gap
  rw [film_process_shift]
  exact imul_pos_af (gap_pos h1) ht

theorem film_rate_decay {k l u v : Int} (hk : 0 < k) (h2 : l < v) :
    k*(l + u) < k*(u + v) := by
  apply lt_of_gap
  have identity : k*(u + v) - (k*(l + u)) = k*(v - l) :=
    poly_eq_of_norm (values [k, u, v, l])
      (var 0*(var 1 + var 2) - (var 0*(var 3 + var 1)))
      (var 0*(var 2 - var 3)) rfl
  rw [identity]
  exact imul_pos_af hk (gap_pos h2)

theorem film_sublinear (l k t : Int) :
    film l k (t + t) ≤ 2*film l k t := by
  apply ile_of_sub_nonneg
  have identity : 2*film l k t - film l k (t + t) = sq l :=
    poly_eq_of_norm (values [l, k, t])
      (2*(var 0*var 0 + (var 1*var 2)) - (var 0*var 0 + (var 1*(var 2 + var 2))))
      (var 0*var 0) rfl
  rw [identity]
  exact isq_nonneg_af l

private theorem root_order {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : sq x < sq y) : x < y := by
  rcases ile_total y x with g|g
  · exact False.elim (exclude_le h (ile_trans_af (imul_le_left hy g) (imul_le_right hx g)))
  · apply lt_of_gap
    rcases (izdiff_le_iff_nonneg _ _).mp g with ⟨n, hn⟩
    cases n with
    | zero =>
      rw [hn, show Int.ofNat 0 = 0 from rfl, iadd_zero] at h
      exact False.elim (exclude_le h (ile_refl_af _))
    | succ n => exact gap_pos ((ilt_iff_exists_succ _ _).mpr ⟨n, hn⟩)

theorem film_thickens {x y l k s t : Int} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hk : 0 < k) (hst : s < t) (e : sq x = film l k s) (f : sq y = film l k t) :
    x < y :=
  root_order hx hy (by rw [e, f]; exact film_time_strict hk hst)

theorem film_quadratic_time {x y l k t : Int}
    (h : sq x = film l k t) (e : sq y = film l k (4*t)) :
    sq y + 3*sq l = sq (2*x) := by
  have g : film l k (4*t) + 3*sq l = 4*film l k t :=
    poly_eq_of_norm (values [l, k, t])
    (var 0*var 0 + (var 1*(4*var 2)) + (3*(var 0*var 0)))
    (4*(var 0*var 0 + (var 1*var 2))) rfl
  rw [e, g, ← h]
  exact poly_eq_of_norm (values [x])
    (4*(var 0*var 0))
    (2*var 0*(2*var 0)) rfl

theorem film_secant_law {x l k t : Int} (e : sq x = film l k t) :
    (x-l)*(x+l) = k*t :=
  isub_eq_zero_iff.mp ((film_secant x l k t).trans (isub_eq_zero_iff.mpr e))

theorem film_restarts {x l k t : Int} (e : sq x = film l k t) (s : Int) :
    film x k s = film l k (t+s) := by
  rw [film_intervals, ← e]
  rfl

/-! ## Thermoelectric transport and the efficiency ceiling

zPower is the numerator of ZT with denominator k, the thermal
conductivity. The ideal efficiency has the form
(h−c)(r−d)/(hr+cd) with r/d = √(1+ZT), hot side h and cold side c.
The root certificate clears both denominators.
-/

def zPower (s g t : Int) := sq s*g*t

def eta (h c r d : Int) := (h - c)*(r - d)

def heatScale (h c r d : Int) := h*r + (c*d)

theorem zt_polarity (s g t : Int) :
    zPower (-s) g t = zPower s g t :=
  poly_eq_of_norm (values [s, g, t])
    (-var 0*(-var 0)*var 1*var 2)
    (var 0*var 0*var 1*var 2) rfl

theorem zt_parallel_conductivity (s g j t : Int) :
    zPower s (g + j) t = zPower s g t + zPower s j t :=
  poly_eq_of_norm (values [s, g, j, t])
    (var 0*var 0*(var 1 + var 2)*var 3)
    (var 0*var 0*var 1*var 3 + (var 0*var 0*var 2*var 3)) rfl

theorem zt_mean_temperature (s g h c : Int) :
    zPower s g (h + c) = zPower s g h + zPower s g c :=
  poly_eq_of_norm (values [s, g, h, c])
    (var 0*var 0*var 1*(var 2 + var 3))
    (var 0*var 0*var 1*var 2 + (var 0*var 0*var 1*var 3)) rfl

theorem zt_compensation (s m g t k : Int) :
    zPower s (m*g) t*k = zPower s g t*(m*k) :=
  poly_eq_of_norm (values [s, m, g, t, k])
    (var 0*var 0*(var 1*var 2)*var 3*var 4)
    (var 0*var 0*var 2*var 3*(var 1*var 4)) rfl

theorem zt_doping_step (s w g t : Int) :
    zPower (s + w) g t - zPower s g t = w*(2*s + w)*g*t :=
  poly_eq_of_norm (values [s, w, g, t])
    ((var 0 + var 1)*(var 0 + var 1)*var 2*var 3 - (var 0*var 0*var 2*var 3))
    (var 1*(2*var 0 + var 1)*var 2*var 3) rfl

theorem zt_root_factor (k r s g t d : Int) :
    k*sq r - ((k + zPower s g t)*sq d) = k*(r - d)*(r + d) - (zPower s g t*sq d) :=
  poly_eq_of_norm (values [k, r, s, g, t, d])
    (var 0*(var 1*var 1) - ((var 0 + (var 2*var 2*var 3*var 4))*(var 5*var 5)))
    (var 0*(var 1 - var 5)*(var 1 + var 5) - (var 2*var 2*var 3*var 4*(var 5*var 5))) rfl

theorem efficiency_defect (h c r d : Int) :
    (h - c)*heatScale h c r d - (h*eta h c r d) = (h - c)*(h + c)*d :=
  poly_eq_of_norm (values [h, c, r, d])
    ((var 0 - var 1)*(var 0*var 2 + (var 1*var 3)) - (var 0*((var 0 - var 1)*(var 2 - var 3))))
    ((var 0 - var 1)*(var 0 + var 1)*var 3) rfl

theorem rejected_heat_ratio (h c r d : Int) :
    heatScale h c r d - eta h c r d = h*d + (c*r) :=
  poly_eq_of_norm (values [h, c, r, d])
    (var 0*var 2 + (var 1*var 3) - ((var 0 - var 1)*(var 2 - var 3)))
    (var 0*var 3 + (var 1*var 2)) rfl

theorem efficiency_temperature_scaling (x h c r d : Int) :
    eta (x*h) (x*c) r d*heatScale h c r d = eta h c r d*heatScale (x*h) (x*c) r d :=
  poly_eq_of_norm (values [x, h, c, r, d])
    ((var 0*var 1 - (var 0*var 2))*(var 3 - var 4)*(var 1*var 3 + (var 2*var 4)))
    ((var 1 - var 2)*(var 3 - var 4)*(var 0*var 1*var 3 + (var 0*var 2*var 4))) rfl

theorem carnot_asymptote (h c r : Int) :
    eta h c r 0*h = heatScale h c r 0*(h - c) :=
  poly_eq_of_norm (values [h, c, r])
    ((var 0 - var 1)*(var 2 - 0)*var 0)
    ((var 0*var 2 + (var 1*0))*(var 0 - var 1)) rfl

theorem zt_positive {s g t : Int} (h1 : s ≠ 0) (hg : 0 < g) (ht : 0 < t) :
    0 < zPower s g t := by
  exact imul_pos_af (imul_pos_af (isq_pos_of_ne_zero_af h1) hg) ht

theorem zt_nonnegative {s g t : Int} (h1 : 0 ≤ g) (h2 : 0 ≤ t) :
    0 ≤ zPower s g t := by
  exact imul_nonneg_af (imul_nonneg_af (isq_nonneg_af s) h1) h2

theorem zt_coefficient_gain {s g t u : Int} (h1 : 0 ≤ s) (h2 : s < u) (hg : 0 < g) (ht : 0 < t) :
    zPower s g t < zPower u g t := by
  apply lt_of_gap
  have identity : zPower u g t - zPower s g t = (u - s)*(u - s + (2*s))*g*t :=
    poly_eq_of_norm (values [u, g, t, s])
      (var 0*var 0*var 1*var 2 - (var 3*var 3*var 1*var 2))
      ((var 0 - var 3)*(var 0 - var 3 + (2*var 3))*var 1*var 2) rfl
  rw [identity]
  exact imul_pos_af (imul_pos_af (imul_pos_af (gap_pos h2) (ilt_add_pos_nonneg (gap_pos h2)
    (imul_nonneg_af (pos_nonneg (by decide)) h1))) hg) ht

theorem zt_conductivity_gain {s g t j : Int} (h1 : s ≠ 0) (h2 : g < j) (ht : 0 < t) :
    zPower s g t < zPower s j t := by
  apply lt_of_gap
  have identity : zPower s j t - zPower s g t = sq s*(j - g)*t :=
    poly_eq_of_norm (values [s, j, t, g])
      (var 0*var 0*var 1*var 2 - (var 0*var 0*var 3*var 2))
      (var 0*var 0*(var 1 - var 3)*var 2) rfl
  rw [identity]
  exact imul_pos_af (imul_pos_af (isq_pos_of_ne_zero_af h1) (gap_pos h2)) ht

theorem zt_temperature_gain {s g t u : Int} (h1 : s ≠ 0) (hg : 0 < g) (h3 : t < u) :
    zPower s g t < zPower s g u := by
  apply lt_of_gap
  have identity : zPower s g u - zPower s g t = sq s*g*(u - t) :=
    poly_eq_of_norm (values [s, g, u, t])
      (var 0*var 0*var 1*var 2 - (var 0*var 0*var 1*var 3))
      (var 0*var 0*var 1*(var 2 - var 3)) rfl
  rw [identity]
  exact imul_pos_af (imul_pos_af (isq_pos_of_ne_zero_af h1) hg) (gap_pos h3)

theorem zt_thermal_penalty {s g t k l : Int} (h1 : s ≠ 0) (hg : 0 < g) (ht : 0 < t) (h4 : k < l) :
    zPower s g t*k < zPower s g t*l := by
  apply lt_of_gap
  have identity : zPower s g t*l - (zPower s g t*k) = sq s*g*t*(l - k) :=
    poly_eq_of_norm (values [s, g, t, l, k])
      (var 0*var 0*var 1*var 2*var 3 - (var 0*var 0*var 1*var 2*var 4))
      (var 0*var 0*var 1*var 2*(var 3 - var 4)) rfl
  rw [identity]
  exact imul_pos_af (imul_pos_af (imul_pos_af (isq_pos_of_ne_zero_af h1) hg) ht) (gap_pos h4)

theorem engine_root_growth {k d s g t : Int} (h1 : s ≠ 0) (h2 : d ≠ 0) (hg : 0 < g) (ht : 0 < t) :
    k*sq d < (k + zPower s g t)*sq d := by
  apply lt_of_gap
  have identity : (k + zPower s g t)*sq d - (k*sq d) = sq s*g*t*sq d :=
    poly_eq_of_norm (values [k, s, g, t, d])
      ((var 0 + (var 1*var 1*var 2*var 3))*(var 4*var 4) - (var 0*(var 4*var 4)))
      (var 1*var 1*var 2*var 3*(var 4*var 4)) rfl
  rw [identity]
  exact imul_pos_af (imul_pos_af (imul_pos_af (isq_pos_of_ne_zero_af h1) hg) ht)
    (isq_pos_of_ne_zero_af h2)

theorem hot_scale_positive {h c r d : Int} (h1 : 0 ≤ c) (h2 : 0 ≤ d) (hh : 0 < h) (hr : 0 < r) :
    0 < heatScale h c r d := by
  exact ilt_add_pos_nonneg (imul_pos_af hh hr) (imul_nonneg_af h1 h2)

theorem useful_conversion {h c r d : Int} (h1 : c < h) (h2 : d < r) :
    0 < eta h c r d := by
  exact imul_pos_af (gap_pos h1) (gap_pos h2)

theorem thermoelectric_carnot {h c r d : Int} (h1 : 0 ≤ c) (h2 : c < h) (hd : 0 < d) :
    h*eta h c r d < (h - c)*heatScale h c r d := by
  apply lt_of_gap
  have identity : (h - c)*heatScale h c r d - (h*eta h c r d) = (h - c)*(h - c + (2*c))*d :=
    poly_eq_of_norm (values [h, c, r, d])
      ((var 0 - var 1)*(var 0*var 2 + (var 1*var 3)) - (var 0*((var 0 - var 1)*(var 2 - var 3))))
      ((var 0 - var 1)*(var 0 - var 1 + (2*var 1))*var 3) rfl
  rw [identity]
  exact imul_pos_af (imul_pos_af (gap_pos h2) (ilt_add_pos_nonneg (gap_pos h2) (imul_nonneg_af
    (pos_nonneg (by decide)) h1))) hd

theorem converter_below_unity {h c r d : Int} (h1 : 0 ≤ c) (h2 : 0 ≤ r) (hh : 0 < h) (hd : 0 < d)
    :
    eta h c r d < heatScale h c r d := by
  apply lt_of_gap
  rw [rejected_heat_ratio]
  exact ilt_add_pos_nonneg (imul_pos_af hh hd) (imul_nonneg_af h1 h2)

theorem efficiency_increases_with_zt {h c r d u v : Int} (h1 : 0 ≤ c) (h2 : c < h)
    (h3 : r*v < u*d) :
    eta h c r d*heatScale h c u v < eta h c u v*heatScale h c r d := by
  apply lt_of_gap
  have identity : eta h c u v*heatScale h c r d - (eta h c r d*heatScale h c u v) = (h - c)*(h - c + (2*c))*(u*d -
      (r*v)) :=
    poly_eq_of_norm (values [h, c, u, v, r, d])
      ((var 0 - var 1)*(var 2 - var 3)*(var 0*var 4 + (var 1*var 5)) - ((var 0 - var 1)*(var 4 -
        var 5)*(var 0*var 2 + (var 1*var 3))))
      ((var 0 - var 1)*(var 0 - var 1 + (2*var 1))*(var 2*var 5 - (var 4*var 3))) rfl
  rw [identity]
  exact imul_pos_af (imul_pos_af (gap_pos h2) (ilt_add_pos_nonneg (gap_pos h2) (imul_nonneg_af
    (pos_nonneg (by decide)) h1))) (gap_pos h3)

theorem cold_side_penalty {h b r d c : Int} (h1 : 0 ≤ d) (h2 : c < b) (hh : 0 < h) (h4 : d < r) :
    eta h b r d*heatScale h c r d < eta h c r d*heatScale h b r d := by
  apply lt_of_gap
  have identity : eta h c r d*heatScale h b r d - (eta h b r d*heatScale h c r d) = (b - c)*h*(r - d)*(r - d +
      (2*d)) :=
    poly_eq_of_norm (values [h, c, r, d, b])
      ((var 0 - var 1)*(var 2 - var 3)*(var 0*var 2 + (var 4*var 3)) - ((var 0 - var 4)*(var 2 -
        var 3)*(var 0*var 2 + (var 1*var 3))))
      ((var 4 - var 1)*var 0*(var 2 - var 3)*(var 2 - var 3 + (2*var 3))) rfl
  rw [identity]
  exact imul_pos_af (imul_pos_af (imul_pos_af (gap_pos h2) hh) (gap_pos h4)) (ilt_add_pos_nonneg
    (gap_pos h4) (imul_nonneg_af (pos_nonneg (by decide)) h1))

theorem thermoelectric_operating_range {s g t k r d h c : Int}
    (hs : s ≠ 0) (hg : 0 < g) (ht : 0 < t) (hk : 0 < k)
    (hr : 0 ≤ r) (hd : 0 < d) (hc : 0 ≤ c) (hh : c < h)
    (root : k*sq r = (k+zPower s g t)*sq d) :
    0 < eta h c r d ∧ h*eta h c r d < (h-c)*heatScale h c r d := by
  have inc := engine_root_growth (k := k) hs (pos_ne hd) hg ht
  rw [← root] at inc
  exact ⟨useful_conversion hh (root_order (pos_nonneg hd) hr (unscale_lt hk inc)),
    thermoelectric_carnot hc hh hd⟩

/-! ## Kelvin relations and a generator under load

The Peltier coefficient is S T. For a finite temperature step h−c,
the Thomson numerator is T (Sₕ−S꜀). The symmetric product rule sums
the two endpoint values. Thermal powers are doubled to distribute
the Joule heat equally between the faces.
-/

def peltier (s t : Int) := s*t

def thomson (t u v : Int) := t*(u - v)

def emf (s h c : Int) := s*(h - c)

def hot (s h c i r k : Int) := 2*(peltier s h*i + (k*(h - c))) - (r*sq i)

def cold (s h c i r k : Int) := 2*(peltier s c*i + (k*(h - c))) + (r*sq i)

def output (e i r : Int) := i*(e - (i*r))

theorem kelvin_constant_seebeck (s h c : Int) :
    peltier s h - peltier s c = emf s h c :=
  poly_eq_of_norm (values [s, h, c])
    (var 0*var 1 - (var 0*var 2))
    (var 0*(var 1 - var 2)) rfl

theorem kelvin_discrete (u h v c : Int) :
    peltier u h - peltier v c = emf v h c + thomson h u v :=
  poly_eq_of_norm (values [u, h, v, c])
    (var 0*var 1 - (var 2*var 3))
    (var 2*(var 1 - var 3) + (var 1*(var 0 - var 2))) rfl

theorem kelvin_centered (u h v c : Int) :
    2*(peltier u h - peltier v c) = emf (u + v) h c + thomson h u v + thomson c u v :=
  poly_eq_of_norm (values [u, h, v, c])
    (2*(var 0*var 1 - (var 2*var 3)))
    ((var 0 + var 2)*(var 1 - var 3) + (var 1*(var 0 - var 2)) + (var 3*(var 0 - var 2))) rfl

theorem thomson_series (t u w v : Int) :
    thomson t u w = thomson t u v + thomson t v w :=
  poly_eq_of_norm (values [t, u, w, v])
    (var 0*(var 1 - var 2))
    (var 0*(var 1 - var 3) + (var 0*(var 3 - var 2))) rfl

theorem thomson_curvature (h u v c : Int) :
    thomson h u v - thomson c u v = emf (u - v) h c :=
  poly_eq_of_norm (values [h, u, v, c])
    (var 0*(var 1 - var 2) - (var 3*(var 1 - var 2)))
    ((var 1 - var 2)*(var 0 - var 3)) rfl

theorem thomson_affine (t a h b c : Int) :
    thomson t (a*h + b) (a*c + b) = a*t*(h - c) :=
  poly_eq_of_norm (values [t, a, h, b, c])
    (var 0*(var 1*var 2 + var 3 - (var 1*var 4 + var 3)))
    (var 1*var 0*(var 2 - var 4)) rfl

theorem junction_heat (u t i v : Int) :
    peltier u t*i - (peltier v t*i) = peltier (u - v) t*i :=
  poly_eq_of_norm (values [u, t, i, v])
    (var 0*var 1*var 2 - (var 3*var 1*var 2))
    ((var 0 - var 3)*var 1*var 2) rfl

theorem reference_junction (s h m c : Int) :
    emf s h m + emf s m c = emf s h c :=
  poly_eq_of_norm (values [s, h, m, c])
    (var 0*(var 1 - var 2) + (var 0*(var 2 - var 3)))
    (var 0*(var 1 - var 3)) rfl

theorem generator_first_law (s h c i r k : Int) :
    hot s h c i r k - cold s h c i r k = 2*output (emf s h c) i r :=
  poly_eq_of_norm (values [s, h, c, i, r, k])
    (2*(var 0*var 1*var 3 + (var 5*(var 1 - var 2))) - (var 4*(var 3*var 3)) - (2*(var 0*var 2*var 3 +
      (var 5*(var 1 - var 2))) + (var 4*(var 3*var 3))))
    (2*(var 3*(var 0*(var 1 - var 2) - (var 3*var 4)))) rfl

theorem zero_current_leak (s h c r k : Int) :
    hot s h c 0 r k = 2*k*(h - c) :=
  poly_eq_of_norm (values [s, h, c, r, k])
    (2*(var 0*var 1*0 + (var 4*(var 1 - var 2))) - (var 3*(0*0)))
    (2*var 4*(var 1 - var 2)) rfl

theorem generator_no_load (e r : Int) :
    output e 0 r = 0 :=
  poly_eq_of_norm (values [e, r])
    (0*(var 0 - (0*var 1)))
    0 rfl

theorem generator_short (i r : Int) :
    output (i*r) i r = 0 :=
  poly_eq_of_norm (values [i, r])
    (var 0*(var 0*var 1 - (var 0*var 1)))
    0 rfl

theorem hot_face_reversal (s h c i r k : Int) :
    hot s h c i r k - hot s h c (-i) r k = 4*peltier s h*i :=
  poly_eq_of_norm (values [s, h, c, i, r, k])
    (2*(var 0*var 1*var 3 + (var 5*(var 1 - var 2))) - (var 4*(var 3*var 3)) -
      (2*(var 0*var 1*(-var 3) + (var 5*(var 1 - var 2))) - (var 4*(-var 3*(-var 3)))))
    (4*(var 0*var 1)*var 3) rfl

theorem cold_face_reversal (s h c i r k : Int) :
    cold s h c i r k + cold s h c (-i) r k = 4*k*(h - c) + (2*r*sq i) :=
  poly_eq_of_norm (values [s, h, c, i, r, k])
    (2*(var 0*var 2*var 3 + (var 5*(var 1 - var 2))) + (var 4*(var 3*var 3)) +
      (2*(var 0*var 2*(-var 3) + (var 5*(var 1 - var 2))) + (var 4*(-var 3*(-var 3)))))
    (4*var 5*(var 1 - var 2) + (2*var 4*(var 3*var 3))) rfl

theorem resistive_load (i r l : Int) :
    output (i*(r + l)) i r = sq i*l :=
  poly_eq_of_norm (values [i, r, l])
    (var 0*(var 0*(var 1 + var 2) - (var 0*var 1)))
    (var 0*var 0*var 2) rfl

theorem matched_load_gap (e r i : Int) :
    sq e - (4*r*output e i r) = sq (e - (2*r*i)) :=
  poly_eq_of_norm (values [e, r, i])
    (var 0*var 0 - (4*var 1*(var 2*(var 0 - (var 2*var 1)))))
    ((var 0 - (2*var 1*var 2))*(var 0 - (2*var 1*var 2))) rfl

theorem matched_load_power (r i : Int) :
    4*r*output (2*r*i) i r = sq (2*r*i) :=
  poly_eq_of_norm (values [r, i])
    (4*var 0*(var 1*(2*var 0*var 1 - (var 1*var 0))))
    (2*var 0*var 1*(2*var 0*var 1)) rfl

theorem load_complements (r i j : Int) :
    output (r*(i + j)) i r = output (r*(i + j)) j r :=
  poly_eq_of_norm (values [r, i, j])
    (var 1*(var 0*(var 1 + var 2) - (var 1*var 0)))
    (var 2*(var 0*(var 1 + var 2) - (var 2*var 0))) rfl

theorem entropy_budget (h s c i r k : Int) :
    h*cold s h c i r k - (c*hot s h c i r k) = 2*k*sq (h - c) + ((h + c)*r*sq i) :=
  poly_eq_of_norm (values [h, s, c, i, r, k])
    (var 0*(2*(var 1*var 2*var 3 + (var 5*(var 0 - var 2))) + (var 4*(var 3*var 3))) -
      (var 2*(2*(var 1*var 0*var 3 + (var 5*(var 0 - var 2))) - (var 4*(var 3*var 3)))))
    (2*var 5*((var 0 - var 2)*(var 0 - var 2)) + ((var 0 + var 2)*var 4*(var 3*var 3))) rfl

theorem peltier_increases {s c h : Int} (hs : 0 < s) (h2 : c < h) :
    peltier s c < peltier s h := by
  apply lt_of_gap
  rw [kelvin_constant_seebeck]
  exact imul_pos_af hs (gap_pos h2)

theorem thomson_positive {t u v : Int} (ht : 0 < t) (h2 : v < u) :
    0 < thomson t u v := by
  exact imul_pos_af ht (gap_pos h2)

theorem generating_regime {e i r : Int} (hi : 0 < i) (h2 : i*r < e) :
    0 < output e i r := by
  exact imul_pos_af hi (gap_pos h2)

theorem overdrive_absorbs {e i r : Int} (hi : 0 < i) (h2 : e < i*r) :
    output e i r < 0 := by
  apply lt_of_gap
  have identity : 0 - output e i r = i*(i*r - e) :=
    poly_eq_of_norm (values [e, i, r])
      (0 - (var 1*(var 0 - (var 1*var 2))))
      (var 1*(var 1*var 2 - var 0)) rfl
  rw [identity]
  exact imul_pos_af hi (gap_pos h2)

theorem joule_penalty {e i r q : Int} (h1 : i ≠ 0) (h2 : q < r) :
    output e i r < output e i q := by
  apply lt_of_gap
  have identity : output e i q - output e i r = sq i*(r - q) :=
    poly_eq_of_norm (values [e, i, q, r])
      (var 1*(var 0 - (var 1*var 2)) - (var 1*(var 0 - (var 1*var 3))))
      (var 1*var 1*(var 3 - var 2)) rfl
  rw [identity]
  exact imul_pos_af (isq_pos_of_ne_zero_af h1) (gap_pos h2)

theorem maximum_load_power (r e i : Int) :
    4*r*output e i r ≤ sq e := by
  apply ile_of_sub_nonneg
  rw [matched_load_gap]
  exact isq_nonneg_af (e - (2*r*i))

theorem positive_entropy {c s h i r k : Int} (h1 : h - c ≠ 0) (h2 : 0 ≤ r) (hk : 0 < k)
    (hh : 0 < h) (hc : 0 < c) :
    c*hot s h c i r k < h*cold s h c i r k := by
  apply lt_of_gap
  rw [entropy_budget]
  exact ilt_add_pos_nonneg (imul_pos_af (imul_pos_af (by decide) hk) (isq_pos_of_ne_zero_af h1))
    (imul_nonneg_af (imul_nonneg_af (pos_nonneg (ilt_add_pos_nonneg hh (pos_nonneg hc))) h2)
    (isq_nonneg_af i))

/-! ## Photovoltaic conversion

In a one-diode balance the coordinates x,y stand for exponential
factors at operating and open circuit voltage. Their dark-current
term is j(x−1). The power limit compares any interior point V,I
with the open-circuit and short-circuit intercepts. At the maximizing
point their ratio is the fill factor.
-/

def diode (l j x : Int) := l - (j*(x - 1))

def power (v i : Int) := v*i

def parasitic (r g v i : Int) := r*sq i + (g*sq v)

def delivered (r g v i : Int) := power v i - parasitic r g v i

theorem short_circuit_current (l j : Int) :
    diode l j 1 = l :=
  poly_eq_of_norm (values [l, j])
    (var 0 - (var 1*(1 - 1)))
    (var 0) rfl

theorem open_circuit_current (j y : Int) :
    diode (j*(y - 1)) j y = 0 :=
  poly_eq_of_norm (values [j, y])
    (var 0*(var 1 - 1) - (var 0*(var 1 - 1)))
    0 rfl

theorem diode_headroom (l j x y : Int) :
    diode l j x - diode l j y = j*(y - x) :=
  poly_eq_of_norm (values [l, j, x, y])
    (var 0 - (var 1*(var 2 - 1)) - (var 0 - (var 1*(var 3 - 1))))
    (var 1*(var 3 - var 2)) rfl

theorem diode_junction_stack (l j x y : Int) :
    diode l j (x*y) = diode l j x - (j*x*(y - 1)) :=
  poly_eq_of_norm (values [l, j, x, y])
    (var 0 - (var 1*(var 2*var 3 - 1)))
    (var 0 - (var 1*(var 2 - 1)) - (var 1*var 2*(var 3 - 1))) rfl

theorem diode_superposition (l m j k x : Int) :
    diode (l + m) (j + k) x = diode l j x + diode m k x :=
  poly_eq_of_norm (values [l, m, j, k, x])
    (var 0 + var 1 - ((var 2 + var 3)*(var 4 - 1)))
    (var 0 - (var 2*(var 4 - 1)) + (var 1 - (var 3*(var 4 - 1)))) rfl

theorem fill_defect (w l v i : Int) :
    power w l - power v i = (w - v)*l + (v*(l - i)) :=
  poly_eq_of_norm (values [w, l, v, i])
    (var 0*var 1 - (var 2*var 3))
    ((var 0 - var 2)*var 1 + (var 2*(var 1 - var 3))) rfl

theorem diode_fill_defect (w l v j x : Int) :
    power w l - power v (diode l j x) = (w - v)*l + (v*j*(x - 1)) :=
  poly_eq_of_norm (values [w, l, v, j, x])
    (var 0*var 1 - (var 2*(var 1 - (var 3*(var 4 - 1)))))
    ((var 0 - var 2)*var 1 + (var 2*var 3*(var 4 - 1))) rfl

theorem array_power (n v m i : Int) :
    power (n*v) (m*i) = n*m*power v i :=
  poly_eq_of_norm (values [n, v, m, i])
    (var 0*var 1*(var 2*var 3))
    (var 0*var 2*(var 1*var 3)) rfl

theorem array_fill_invariance (n v m i w l : Int) :
    power (n*v) (m*i)*power w l = power v i*power (n*w) (m*l) :=
  poly_eq_of_norm (values [n, v, m, i, w, l])
    (var 0*var 1*(var 2*var 3)*(var 4*var 5))
    (var 1*var 3*(var 0*var 4*(var 2*var 5))) rfl

theorem mpp_secant (v h i k : Int) :
    power (v + h) (i - k) - power (v - h) (i + k) = 2*(h*i - (v*k)) :=
  poly_eq_of_norm (values [v, h, i, k])
    ((var 0 + var 1)*(var 2 - var 3) - ((var 0 - var 1)*(var 2 + var 3)))
    (2*(var 1*var 2 - (var 0*var 3))) rfl

theorem mpp_curvature (v i h k : Int) :
    2*power v i - power (v + h) (i - k) - power (v - h) (i + k) = 2*h*k :=
  poly_eq_of_norm (values [v, i, h, k])
    (2*(var 0*var 1) - ((var 0 + var 2)*(var 1 - var 3)) - ((var 0 - var 2)*(var 1 + var 3)))
    (2*var 2*var 3) rfl

theorem linear_characteristic (l d v : Int) :
    sq l - (4*d*power v (l - (d*v))) = sq (l - (2*d*v)) :=
  poly_eq_of_norm (values [l, d, v])
    (var 0*var 0 - (4*var 1*(var 2*(var 0 - (var 1*var 2)))))
    ((var 0 - (2*var 1*var 2))*(var 0 - (2*var 1*var 2))) rfl

theorem parasitic_power_balance (r g v i : Int) :
    delivered r g v i + (r*sq i) + (g*sq v) = power v i :=
  poly_eq_of_norm (values [r, g, v, i])
    (var 2*var 3 - (var 0*(var 3*var 3) + (var 1*(var 2*var 2))) + (var 0*(var 3*var 3)) +
      (var 1*(var 2*var 2)))
    (var 2*var 3) rfl

theorem terminal_drop (v r i g : Int) :
    power (v - (r*i)) (i - (g*v)) = delivered r g v i + (r*g*power v i) :=
  poly_eq_of_norm (values [v, r, i, g])
    ((var 0 - (var 1*var 2))*(var 2 - (var 3*var 0)))
    (var 0*var 2 - (var 1*(var 2*var 2) + (var 3*(var 0*var 0))) + (var 1*var 3*(var 0*var 2))) rfl

theorem shunt_load_loss (g v i : Int) :
    delivered 0 g v i = power v (i - (g*v)) :=
  poly_eq_of_norm (values [g, v, i])
    (var 1*var 2 - (0*(var 2*var 2) + (var 0*(var 1*var 1))))
    (var 1*(var 2 - (var 0*var 1))) rfl

theorem series_voltage_loss (r v i : Int) :
    delivered r 0 v i = power (v - (r*i)) i :=
  poly_eq_of_norm (values [r, v, i])
    (var 1*var 2 - (var 0*(var 2*var 2) + (0*(var 1*var 1))))
    ((var 1 - (var 0*var 2))*var 2) rfl

theorem load_line_loss (r g l i : Int) :
    parasitic r g (l*i) i = (r + (g*sq l))*sq i :=
  poly_eq_of_norm (values [r, g, l, i])
    (var 0*(var 3*var 3) + (var 1*(var 2*var 3*(var 2*var 3))))
    ((var 0 + (var 1*(var 2*var 2)))*(var 3*var 3)) rfl

theorem parasitic_matching (r g v i : Int) :
    sq (parasitic r g v i) - (4*r*g*sq (power v i)) = sq (r*sq i - (g*sq v)) :=
  poly_eq_of_norm (values [r, g, v, i])
    ((var 0*(var 3*var 3) + (var 1*(var 2*var 2)))*(var 0*(var 3*var 3) + (var 1*(var 2*var 2))) -
      (4*var 0*var 1*(var 2*var 3*(var 2*var 3))))
    ((var 0*(var 3*var 3) - (var 1*(var 2*var 2)))*(var 0*(var 3*var 3) - (var 1*(var 2*var 2)))) rfl

theorem parasitic_scale (r g n v i : Int) :
    parasitic r g (n*v) (n*i) = sq n*parasitic r g v i :=
  poly_eq_of_norm (values [r, g, n, v, i])
    (var 0*(var 2*var 4*(var 2*var 4)) + (var 1*(var 2*var 3*(var 2*var 3))))
    (var 2*var 2*(var 0*(var 4*var 4) + (var 1*(var 3*var 3)))) rfl

theorem diode_current_falls {l j y x : Int} (hj : 0 < j) (h2 : x < y) :
    diode l j y < diode l j x := by
  apply lt_of_gap
  rw [diode_headroom]
  exact imul_pos_af hj (gap_pos h2)

theorem diode_lit {j y x : Int} (hj : 0 < j) (h2 : x < y) :
    0 < diode (j*(y - 1)) j x := by
  have identity : diode (j*(y - 1)) j x = j*(y - x) :=
    poly_eq_of_norm (values [j, y, x])
      (var 0*(var 1 - 1) - (var 0*(var 2 - 1)))
      (var 0*(var 1 - var 2)) rfl
  rw [identity]
  exact imul_pos_af hj (gap_pos h2)

theorem fill_positive {v i : Int} (hv : 0 < v) (hi : 0 < i) :
    0 < power v i := by
  exact imul_pos_af hv hi

theorem fill_strict {v i w l : Int} (h1 : 0 ≤ v) (h2 : i ≤ l) (h3 : v < w) (hl : 0 < l) :
    power v i < power w l := by
  apply lt_of_gap
  rw [fill_defect]
  exact ilt_add_pos_nonneg (imul_pos_af (gap_pos h3) hl) (imul_nonneg_af h1 (isub_nonneg_of_le h2))

theorem diode_fill_strict {v l j x w : Int} (h1 : 1 ≤ x) (h2 : 0 ≤ j) (h3 : 0 ≤ v) (h4 : v < w)
    (hl : 0 < l) :
    power v (diode l j x) < power w l := by
  apply lt_of_gap
  rw [diode_fill_defect]
  exact ilt_add_pos_nonneg (imul_pos_af (gap_pos h4) hl) (imul_nonneg_af (imul_nonneg_af h3 h2)
    (isub_nonneg_of_le h1))

theorem linear_cell_power_bound (d v l : Int) :
    4*d*power v (l - (d*v)) ≤ sq l := by
  apply ile_of_sub_nonneg
  rw [linear_characteristic]
  exact isq_nonneg_af (l - (2*d*v))

theorem series_loss_strict {r g v i s : Int} (h1 : i ≠ 0) (h2 : r < s) :
    parasitic r g v i < parasitic s g v i := by
  apply lt_of_gap
  have identity : parasitic s g v i - parasitic r g v i = (s - r)*sq i :=
    poly_eq_of_norm (values [s, g, v, i, r])
      (var 0*(var 3*var 3) + (var 1*(var 2*var 2)) - (var 4*(var 3*var 3) + (var 1*(var 2*var 2))))
      ((var 0 - var 4)*(var 3*var 3)) rfl
  rw [identity]
  exact imul_pos_af (gap_pos h2) (isq_pos_of_ne_zero_af h1)

theorem shunt_conductance_strict {r g v i j : Int} (h1 : v ≠ 0) (h2 : g < j) :
    parasitic r g v i < parasitic r j v i := by
  apply lt_of_gap
  have identity : parasitic r j v i - parasitic r g v i = (j - g)*sq v :=
    poly_eq_of_norm (values [r, j, v, i, g])
      (var 0*(var 3*var 3) + (var 1*(var 2*var 2)) - (var 0*(var 3*var 3) + (var 4*(var 2*var 2))))
      ((var 1 - var 4)*(var 2*var 2)) rfl
  rw [identity]
  exact imul_pos_af (gap_pos h2) (isq_pos_of_ne_zero_af h1)

theorem shunt_resistance_improves {r i t v s : Int} (h1 : v ≠ 0) (h2 : s < t) :
    (r*sq i*t + sq v)*s < (r*sq i*s + sq v)*t := by
  apply lt_of_gap
  have identity : (r*sq i*s + sq v)*t - ((r*sq i*t + sq v)*s) = (t - s)*sq v :=
    poly_eq_of_norm (values [r, i, s, v, t])
      ((var 0*(var 1*var 1)*var 2 + (var 3*var 3))*var 4 - ((var 0*(var 1*var 1)*var 4 +
        (var 3*var 3))*var 2))
      ((var 4 - var 2)*(var 3*var 3)) rfl
  rw [identity]
  exact imul_pos_af (gap_pos h2) (isq_pos_of_ne_zero_af h1)

theorem shunt_and_series {s j v i r g : Int} (h1 : r ≤ s) (h2 : g ≤ j) :
    delivered s j v i ≤ delivered r g v i := by
  apply ile_of_sub_nonneg
  have identity : delivered r g v i - delivered s j v i = (s - r)*sq i + ((j - g)*sq v) :=
    poly_eq_of_norm (values [r, g, v, i, s, j])
      (var 2*var 3 - (var 0*(var 3*var 3) + (var 1*(var 2*var 2))) - (var 2*var 3 - (var 4*(var 3*var 3)
        + (var 5*(var 2*var 2)))))
      ((var 4 - var 0)*(var 3*var 3) + ((var 5 - var 1)*(var 2*var 2))) rfl
  rw [identity]
  exact ile_add_nonneg (imul_nonneg_af (isub_nonneg_of_le h1) (isq_nonneg_af i)) (imul_nonneg_af
    (isub_nonneg_of_le h2) (isq_nonneg_af v))

theorem parasitic_nonnegative {r g v i : Int} (h1 : 0 ≤ r) (h2 : 0 ≤ g) :
    0 ≤ parasitic r g v i := by
  exact ile_add_nonneg (imul_nonneg_af h1 (isq_nonneg_af i)) (imul_nonneg_af h2 (isq_nonneg_af
    (v)))

theorem parasitic_penalty {r g v i : Int} (h1 : i ≠ 0) (h2 : 0 ≤ g) (hr : 0 < r) :
    delivered r g v i < power v i := by
  apply lt_of_gap
  have identity : power v i - delivered r g v i = r*sq i + (g*sq v) :=
    poly_eq_of_norm (values [v, i, r, g])
      (var 0*var 1 - (var 0*var 1 - (var 2*(var 1*var 1) + (var 3*(var 0*var 0)))))
      (var 2*(var 1*var 1) + (var 3*(var 0*var 0))) rfl
  rw [identity]
  exact ilt_add_pos_nonneg (imul_pos_af hr (isq_pos_of_ne_zero_af h1)) (imul_nonneg_af h2
    (isq_nonneg_af v))

theorem fill_factor_range {w l v i : Int} (hv : 0 < v) (hi : 0 < i) (hw : v < w)
    (hl : i ≤ l) : 0 < power v i ∧ power v i < power w l := by
  have hlp : 0 < l := by
    have h := ilt_add_pos_nonneg hi (isub_nonneg_of_le hl)
    rw [show i+(l-i) = l from poly_eq_of_norm (values [i, l])
    (var 0 + (var 1 - var 0))
    (var 1) rfl] at h
    exact h
  exact ⟨fill_positive hv hi, fill_strict (pos_nonneg hv) hl hw hlp⟩

/-- A finite load sweep with one known interior power as incumbent. -/
def peak (s : Int) : List (Int × Int) → Int
  | [] => s
  | (v,i) :: ps =>
    let t := peak s ps
    if power v i ≤ t then t else power v i

def Admissible (w l : Int) (p : Int × Int) : Prop :=
  p = (w,0) ∨ p = (0,l) ∨ (0 < p.1 ∧ 0 < p.2 ∧ p.1 < w ∧ p.2 ≤ l)

theorem peak_seed (s : Int) (ps : List (Int × Int)) : s ≤ peak s ps := by
  induction ps with
  | nil => exact ile_refl_af _
  | cons p ps ih =>
    change s ≤ if power p.1 p.2 ≤ peak s ps then peak s ps else power p.1 p.2
    split
    · exact ih
    · rename_i h
      rcases ile_total (power p.1 p.2) (peak s ps) with g|g
      · exact False.elim (h g)
      · exact ile_trans_af ih g

theorem peak_dominates {p : Int × Int} {ps : List (Int × Int)}
    (s : Int) (h : p ∈ ps) : power p.1 p.2 ≤ peak s ps := by
  induction h with
  | head ps =>
    change power p.1 p.2 ≤ if power p.1 p.2 ≤ peak s ps then peak s ps else power p.1 p.2
    split
    · assumption
    · exact ile_refl_af _
  | @tail a ps _ ih =>
    change power p.1 p.2 ≤ if power a.1 a.2 ≤ peak s ps then peak s ps else power a.1 a.2
    split
    · exact ih
    · rename_i h
      rcases ile_total (power a.1 a.2) (peak s ps) with g|g
      · exact False.elim (h g)
      · exact ile_trans_af ih g

theorem peak_attained (s : Int) (ps : List (Int × Int)) :
    peak s ps = s ∨ ∃ p ∈ ps, peak s ps = power p.1 p.2 := by
  induction ps with
  | nil => exact Or.inl rfl
  | cons p ps ih =>
    by_cases h : power p.1 p.2 ≤ peak s ps
    · have k : peak s (p :: ps) = peak s ps := ite_eq_left h
      rcases ih with g|⟨q, g, t⟩
      · exact Or.inl (k.trans g)
      · exact Or.inr ⟨q, .tail p g, k.trans t⟩
    · exact Or.inr ⟨p, .head _, ite_eq_right h⟩

theorem peak_fill_factor {w l v i : Int} (hv : 0 < v) (hi : 0 < i)
    (hw : v < w) (hl : i ≤ l) (ps : List (Int × Int)) (hs : ∀ p ∈ ps, Admissible w l p) :
    0 < peak (power v i) ps ∧ peak (power v i) ps < power w l := by
  have e := fill_factor_range hv hi hw hl
  have g := peak_seed (power v i) ps
  have a : 0 < peak (power v i) ps := by
    have h := ilt_add_pos_nonneg e.1 (isub_nonneg_of_le g)
    have r (x y : Int) : x+(y-x) = y := poly_eq_of_norm (values [x, y])
      (var 0 + (var 1 - var 0))
      (var 1) rfl
    rw [r] at h
    exact h
  refine ⟨a, ?_⟩
  rcases peak_attained (power v i) ps with k|⟨p,h,k⟩
  · rw [k]
    exact e.2
  · rw [k] at a ⊢
    rcases hs p h with t|t|⟨h1,h2,h3,h4⟩
    · rw [t] at a
      exact False.elim (pos_ne a (imul_zero w))
    · rw [t] at a
      exact False.elim (pos_ne a (izero_mul l))
    · exact (fill_factor_range h1 h2 h3 h4).2

/-! ## Single-junction photon budget

Each absorbed above-gap photon makes at most one carrier pair.
A photon of energy e≥b thermalizes to band gap b. Of n absorbed
photons, m reach the load at energy v per pair. The subgap energy
u is transmitted. Recombination includes radiative losses.
-/

def incident (e n u : Int) := e*n + u

def waste (e b n m v u : Int) := (e - b)*n + (b*(n - m)) + ((b - v)*m) + u

theorem photon_accounting (e n u v m b : Int) :
    incident e n u - power v m = waste e b n m v u :=
  poly_eq_of_norm (values [e, n, u, v, m, b])
    (var 0*var 1 + var 2 - (var 3*var 4))
    ((var 0 - var 5)*var 1 + (var 5*(var 1 - var 4)) + ((var 5 - var 3)*var 4) + var 2) rfl

theorem band_gap_tradeoff (e c n m v u b : Int) :
    waste e c n m v u - waste e b n m v u = 0 :=
  poly_eq_of_norm (values [e, c, n, m, v, u, b])
    ((var 0 - var 1)*var 2 + (var 1*(var 2 - var 3)) + ((var 1 - var 4)*var 3) + var 5 - ((var 0 -
      var 6)*var 2 + (var 6*(var 2 - var 3)) + ((var 6 - var 4)*var 3) + var 5))
    0 rfl

theorem ideal_collection (e b n u : Int) :
    waste e b n n b u = (e - b)*n + u :=
  poly_eq_of_norm (values [e, b, n, u])
    ((var 0 - var 1)*var 2 + (var 1*(var 2 - var 2)) + ((var 1 - var 1)*var 2) + var 3)
    ((var 0 - var 1)*var 2 + var 3) rfl

theorem spectral_mixture (e n u f m t b : Int) :
    incident e n u + incident f m t - (b*(n + m)) = (e - b)*n + ((f - b)*m) + (u + t) :=
  poly_eq_of_norm (values [e, n, u, f, m, t, b])
    (var 0*var 1 + var 2 + (var 3*var 4 + var 5) - (var 6*(var 1 + var 4)))
    ((var 0 - var 6)*var 1 + ((var 3 - var 6)*var 4) + (var 2 + var 5)) rfl

theorem single_junction_ceiling {v m e n u b : Int} (hbe : b ≤ e) (hb : 0 ≤ b)
    (hmn : m ≤ n) (hvb : v ≤ b) (hm : 0 ≤ m) (hu : 0 ≤ u) :
    power v m ≤ incident e n u := by
  apply ile_of_sub_nonneg
  rw [photon_accounting e n u v m b]
  exact ile_add_nonneg (ile_add_nonneg (ile_add_nonneg
    (imul_nonneg_af (isub_nonneg_of_le hbe) (ile_trans_af hm hmn))
    (imul_nonneg_af hb (isub_nonneg_of_le hmn)))
    (imul_nonneg_af (isub_nonneg_of_le hvb) hm)) hu

theorem radiative_loss_strict {b m e n u : Int} (h1 : b ≤ e) (h2 : 0 ≤ n) (h3 : 0 ≤ u)
    (hb : 0 < b) (h5 : m < n) :
    power b m < incident e n u := by
  apply lt_of_gap
  have identity : incident e n u - power b m = (e - b)*n + (b*(n - m)) + u :=
    poly_eq_of_norm (values [e, n, u, b, m])
      (var 0*var 1 + var 2 - (var 3*var 4))
      ((var 0 - var 3)*var 1 + (var 3*(var 1 - var 4)) + var 2) rfl
  rw [identity]
  exact ilt_add_pos_nonneg (ilt_add_nonneg_pos (imul_nonneg_af (isub_nonneg_of_le h1) h2)
    (imul_pos_af hb (gap_pos h5))) h3

theorem thermalization_strict {b n e u : Int} (h1 : 0 ≤ u) (h2 : b < e) (hn : 0 < n) :
    power b n < incident e n u := by
  apply lt_of_gap
  have identity : incident e n u - power b n = (e - b)*n + u :=
    poly_eq_of_norm (values [e, n, u, b])
      (var 0*var 1 + var 2 - (var 3*var 1))
      ((var 0 - var 3)*var 1 + var 2) rfl
  rw [identity]
  exact ilt_add_pos_nonneg (imul_pos_af (gap_pos h2) hn) h1

/-! ## Exchanger enthalpy and terminal gaps

Let a,b denote hot and cold heat capacity rates. For positive
throughput Q the outlet numerators are ah−Q and bc+Q. An adiabatic
parallel-flow exchanger also has positive terminal approach for
finite conductance. We derive that condition from its effectiveness
below.
-/

def release (a h x : Int) := a*(h - x)

def uptake (b c y : Int) := b*(y - c)

def hExit (a h t : Int) := a*h - t

def cExit (b c t : Int) := b*c + t

def approach (a b h c t : Int) := b*hExit a h t - (a*cExit b c t)

theorem enthalpy_deficit (a h x b c y : Int) :
    release a h x - uptake b c y = a*h + (b*c) - (a*x + (b*y)) :=
  poly_eq_of_norm (values [a, h, x, b, c, y])
    (var 0*(var 1 - var 2) - (var 3*(var 5 - var 4)))
    (var 0*var 1 + (var 3*var 4) - (var 0*var 2 + (var 3*var 5))) rfl

theorem hot_duty (a h t : Int) :
    a*h - hExit a h t = t :=
  poly_eq_of_norm (values [a, h, t])
    (var 0*var 1 - (var 0*var 1 - var 2))
    (var 2) rfl

theorem cold_duty (b c t : Int) :
    cExit b c t - (b*c) = t :=
  poly_eq_of_norm (values [b, c, t])
    (var 0*var 1 + var 2 - (var 0*var 1))
    (var 2) rfl

theorem outlet_enthalpy (a h t b c : Int) :
    hExit a h t + cExit b c t = a*h + (b*c) :=
  poly_eq_of_norm (values [a, h, t, b, c])
    (var 0*var 1 - var 2 + (var 3*var 4 + var 2))
    (var 0*var 1 + (var 3*var 4)) rfl

theorem parallel_pinch (a b h c t : Int) :
    approach a b h c t = a*b*(h - c) - ((a + b)*t) :=
  poly_eq_of_norm (values [a, b, h, c, t])
    (var 1*(var 0*var 2 - var 4) - (var 0*(var 1*var 3 + var 4)))
    (var 0*var 1*(var 2 - var 3) - ((var 0 + var 1)*var 4)) rfl

theorem equilibration (a b h c : Int) :
    approach a b ((a + b)*h) ((a + b)*c) (a*b*(h - c)) = 0 :=
  poly_eq_of_norm (values [a, b, h, c])
    (var 1*(var 0*((var 0 + var 1)*var 2) - (var 0*var 1*(var 2 - var 3))) - (var 0*(var 1*((var 0 +
      var 1)*var 3) + (var 0*var 1*(var 2 - var 3)))))
    0 rfl

theorem pinch_temperature (a b h c : Int) :
    hExit a ((a + b)*h) (a*b*(h - c)) = a*(a*h + (b*c)) :=
  poly_eq_of_norm (values [a, b, h, c])
    (var 0*((var 0 + var 1)*var 2) - (var 0*var 1*(var 2 - var 3)))
    (var 0*(var 0*var 2 + (var 1*var 3))) rfl

theorem counter_hot_gap (b h c t : Int) :
    b*h - cExit b c t = b*(h - c) - t :=
  poly_eq_of_norm (values [b, h, c, t])
    (var 0*var 1 - (var 0*var 2 + var 3))
    (var 0*(var 1 - var 2) - var 3) rfl

theorem counter_cold_gap (a h t c : Int) :
    hExit a h t - (a*c) = a*(h - c) - t :=
  poly_eq_of_norm (values [a, h, t, c])
    (var 0*var 1 - var 2 - (var 0*var 3))
    (var 0*(var 1 - var 3) - var 2) rfl

theorem counter_end_asymmetry (a b h c t : Int) :
    a*(b*h - cExit b c t) - (b*(hExit a h t - (a*c))) = (b - a)*t :=
  poly_eq_of_norm (values [a, b, h, c, t])
    (var 0*(var 1*var 2 - (var 1*var 3 + var 4)) - (var 1*(var 0*var 2 - var 4 - (var 0*var 3))))
    ((var 1 - var 0)*var 4) rfl

theorem exchanger_series (a h x z : Int) :
    release a h x + release a x z = release a h z :=
  poly_eq_of_norm (values [a, h, x, z])
    (var 0*(var 1 - var 2) + (var 0*(var 2 - var 3)))
    (var 0*(var 1 - var 3)) rfl

theorem exchanger_recovery (b c y z : Int) :
    uptake b c y + uptake b y z = uptake b c z :=
  poly_eq_of_norm (values [b, c, y, z])
    (var 0*(var 2 - var 1) + (var 0*(var 3 - var 2)))
    (var 0*(var 3 - var 1)) rfl

theorem exchanger_first_law {a b h c x y : Int} (e : a*h+b*c = a*x+b*y) :
    a*(h-x) = b*(y-c) :=
  isub_eq_zero_iff.mp ((enthalpy_deficit a h x b c y).trans (isub_eq_zero_iff.mpr e))

theorem outlet_from_duty {a h x t : Int} (e : release a h x = t) :
    a*x = hExit a h t := by
  rw [← e]
  exact poly_eq_of_norm (values [a, x, h])
    (var 0*var 1)
    (var 0*var 2 - (var 0*(var 2 - var 1))) rfl

theorem cold_outlet_from_duty {b c y t : Int} (e : uptake b c y = t) :
    b*y = cExit b c t := by
  rw [← e]
  exact poly_eq_of_norm (values [b, y, c])
    (var 0*var 1)
    (var 0*var 2 + (var 0*(var 1 - var 2))) rfl

theorem positive_duty_orders_outlets {a b h c x y t : Int} (ha : 0 < a) (hb : 0 < b)
    (hotDuty : release a h x = t) (coldDuty : uptake b c y = t) (ht : 0 < t) :
    x < h ∧ c < y := by
  rw [← hotDuty] at ht
  have g : 0 < uptake b c y := coldDuty.symm ▸ (show 0 < t from hotDuty ▸ ht)
  unfold release at ht
  unfold uptake at g
  rw [imul_sub] at ht g
  exact ⟨unscale_lt ha (lt_of_gap ht), unscale_lt hb (lt_of_gap g)⟩

theorem outlet_order {a b h c x y t : Int} (ha : 0 < a) (hb : 0 < b)
    (hotDuty : release a h x = t) (coldDuty : uptake b c y = t)
    (pinch : 0 < approach a b h c t) : y < x := by
  unfold approach at pinch
  rw [← outlet_from_duty hotDuty, ← cold_outlet_from_duty coldDuty,
    ← imul_assoc, ← imul_assoc, imul_comm b a] at pinch
  exact unscale_lt (imul_pos_af ha hb) (lt_of_gap pinch)

theorem finite_parallel_gap {a b h c t : Int} (h1 : (a + b)*t < a*b*(h - c)) :
    0 < approach a b h c t := by
  rw [parallel_pinch]
  exact gap_pos h1

theorem hot_terminal_bound {a c h t : Int} (h1 : t < a*(h - c)) :
    a*c < hExit a h t := by
  apply lt_of_gap
  rw [counter_cold_gap]
  exact gap_pos h1

theorem cold_terminal_bound {b c t h : Int} (h1 : t < b*(h - c)) :
    cExit b c t < b*h := by
  apply lt_of_gap
  rw [counter_hot_gap]
  exact gap_pos h1

theorem counterflow_cross {b a h t c : Int} (h1 : a*b*(h - c) < (a + b)*t) :
    b*hExit a h t < a*cExit b c t := by
  apply lt_of_gap
  have identity : a*cExit b c t - (b*hExit a h t) = (a + b)*t - (a*b*(h - c)) :=
    poly_eq_of_norm (values [a, b, c, t, h])
      (var 0*(var 1*var 2 + var 3) - (var 1*(var 0*var 4 - var 3)))
      ((var 0 + var 1)*var 3 - (var 0*var 1*(var 4 - var 2))) rfl
  rw [identity]
  exact gap_pos h1

/-! ## Effectiveness by successive doubling

Normalize the smaller capacity rate to a fraction r/q of the larger.
Two identical exchangers with effectiveness n/d in parallel flow
give a combined effectiveness (2qnd−(q+r)n²)/(qd²). Reversing the
second stream introduces feedback, reducing the denominator by rn².
We prove both the closed residual powers and the comparison by
induction. No logarithm or real division enters these calculations.
-/

def pairHeat (q r n d : Int) := 2*q*n*d - ((q + r)*n*n)

def feedback (q r n d : Int) := q*d*d - (r*n*n)

def residual (q r n d : Int) := q*d - ((q + r)*n)

def divider (q r n d : Int) := q*d - (r*n)

def parallel (q r : Int) (p : Fraction) : Fraction :=
  ⟨pairHeat q r p.num p.den, q*p.den*p.den⟩

def counter (q r : Int) (p : Fraction) : Fraction :=
  ⟨pairHeat q r p.num p.den, feedback q r p.num p.den⟩

def iterate (f : Fraction → Fraction) (base : Fraction) : Nat → Fraction
  | 0 => base
  | n+1 => f (iterate f base n)

def dyadic (x : Int) : Nat → Int
  | 0 => x
  | n+1 => sq (dyadic x n)

theorem parallel_first_stage (q r n d : Int) :
    pairHeat q r n d = q*n*d + (n*residual q r n d) :=
  poly_eq_of_norm (values [q, r, n, d])
    (2*var 0*var 2*var 3 - ((var 0 + var 1)*var 2*var 2))
    (var 0*var 2*var 3 + (var 2*(var 0*var 3 - ((var 0 + var 1)*var 2)))) rfl

theorem counter_second_stage (q r n d : Int) :
    pairHeat q r n d = n*divider q r n d + (q*n*(d - n)) :=
  poly_eq_of_norm (values [q, r, n, d])
    (2*var 0*var 2*var 3 - ((var 0 + var 1)*var 2*var 2))
    (var 2*(var 0*var 3 - (var 1*var 2)) + (var 0*var 2*(var 3 - var 2))) rfl

theorem counter_gain (d q r n : Int) :
    d*pairHeat q r n d - (n*feedback q r n d) = n*(d - n)*divider q r n d :=
  poly_eq_of_norm (values [d, q, r, n])
    (var 0*(2*var 1*var 3*var 0 - ((var 1 + var 2)*var 3*var 3)) - (var 3*(var 1*var 0*var 0 -
      (var 2*var 3*var 3))))
    (var 3*(var 0 - var 3)*(var 1*var 0 - (var 2*var 3))) rfl

theorem parallel_residual_square (q r n d : Int) :
    residual q r (pairHeat q r n d) (q*d*d) = sq (residual q r n d) :=
  poly_eq_of_norm (values [q, r, n, d])
    (var 0*(var 0*var 3*var 3) - ((var 0 + var 1)*(2*var 0*var 2*var 3 - ((var 0 +
      var 1)*var 2*var 2))))
    ((var 0*var 3 - ((var 0 + var 1)*var 2))*(var 0*var 3 - ((var 0 + var 1)*var 2))) rfl

theorem parallel_divisor_square (q d : Int) :
    q*(q*d*d) = sq (q*d) :=
  poly_eq_of_norm (values [q, d])
    (var 0*(var 0*var 1*var 1))
    (var 0*var 1*(var 0*var 1)) rfl

theorem counter_gap_square (q r n d : Int) :
    feedback q r n d - pairHeat q r n d = q*sq (d - n) :=
  poly_eq_of_norm (values [q, r, n, d])
    (var 0*var 3*var 3 - (var 1*var 2*var 2) - (2*var 0*var 2*var 3 - ((var 0 + var 1)*var 2*var 2)))
    (var 0*((var 3 - var 2)*(var 3 - var 2))) rfl

theorem counter_divisor_square (q r n d : Int) :
    divider q r (pairHeat q r n d) (feedback q r n d) = sq (divider q r n d) :=
  poly_eq_of_norm (values [q, r, n, d])
    (var 0*(var 0*var 3*var 3 - (var 1*var 2*var 2)) - (var 1*(2*var 0*var 2*var 3 - ((var 0 +
      var 1)*var 2*var 2))))
    ((var 0*var 3 - (var 1*var 2))*(var 0*var 3 - (var 1*var 2))) rfl

theorem counter_residual_square (q r n d : Int) :
    q*(feedback q r n d - pairHeat q r n d) = sq (q*(d - n)) :=
  poly_eq_of_norm (values [q, r, n, d])
    (var 0*(var 0*var 3*var 3 - (var 1*var 2*var 2) - (2*var 0*var 2*var 3 - ((var 0 +
      var 1)*var 2*var 2))))
    (var 0*(var 3 - var 2)*(var 0*(var 3 - var 2))) rfl

theorem counter_equal_capacity (q n d : Int) :
    pairHeat q q n d*(d - n) = 2*n*(feedback q q n d - pairHeat q q n d) :=
  poly_eq_of_norm (values [q, n, d])
    ((2*var 0*var 1*var 2 - ((var 0 + var 0)*var 1*var 1))*(var 2 - var 1))
    (2*var 1*(var 0*var 2*var 2 - (var 0*var 1*var 1) - (2*var 0*var 1*var 2 - ((var 0 +
      var 0)*var 1*var 1)))) rfl

theorem feedback_defect (q r n d : Int) :
    pairHeat q r n d*(q*d*d) - (pairHeat q r n d*feedback q r n d) = r*n*n*pairHeat q r n d :=
  poly_eq_of_norm (values [q, r, n, d])
    ((2*var 0*var 2*var 3 - ((var 0 + var 1)*var 2*var 2))*(var 0*var 3*var 3) - ((2*var 0*var 2*var 3
      - ((var 0 + var 1)*var 2*var 2))*(var 0*var 3*var 3 - (var 1*var 2*var 2))))
    (var 1*var 2*var 2*(2*var 0*var 2*var 3 - ((var 0 + var 1)*var 2*var 2))) rfl

theorem parallel_closed_form (q r : Int) (p : Fraction) (k : Nat) :
    let z := iterate (parallel q r) p k
    residual q r z.num z.den = dyadic (residual q r p.num p.den) k ∧
    q*z.den = dyadic (q*p.den) k := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    exact ⟨(parallel_residual_square _ _ _ _).trans (congrArg sq ih.1),
      (parallel_divisor_square _ _).trans (congrArg sq ih.2)⟩

theorem counter_closed_form (q r : Int) (p : Fraction) (k : Nat) :
    let z := iterate (counter q r) p k
    q*(z.den-z.num) = dyadic (q*(p.den-p.num)) k ∧
    divider q r z.num z.den = dyadic (divider q r p.num p.den) k := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    exact ⟨(counter_residual_square _ _ _ _).trans (congrArg sq ih.1),
      (counter_divisor_square _ _ _ _).trans (congrArg sq ih.2)⟩

def Physical (p : Fraction) : Prop := 0 ≤ p.num ∧ p.num < p.den

def Separated (q r : Int) (p : Fraction) : Prop :=
  0 ≤ p.num ∧ 0 < residual q r p.num p.den

def Below (p c : Fraction) : Prop := p.num*c.den ≤ c.num*p.den

theorem separated_physical {q r : Int} {p : Fraction} (hq : 0 < q) (hr : 0 ≤ r)
    (hp : Separated q r p) : Physical p := by
  refine ⟨hp.1, unscale_lt hq (lt_of_gap ?_)⟩
  have e (n d : Int) : q*d-q*n = residual q r n d + r*n :=
    poly_eq_of_norm (values [q, d, n, r])
    (var 0*var 1 - (var 0*var 2))
    (var 0*var 1 - ((var 0 + var 3)*var 2) + (var 3*var 2)) rfl
  rw [e]
  exact ilt_add_pos_nonneg hp.2 (imul_nonneg_af hr hp.1)

theorem physical_denominator {p : Fraction} (hp : Physical p) : 0 < p.den := by
  have e (n d : Int) : d-n+n = d := poly_eq_of_norm (values [d, n])
    (var 0 - var 1 + var 1)
    (var 0) rfl
  have h := ilt_add_pos_nonneg (gap_pos hp.2) hp.1
  rw [e] at h
  exact h

theorem paired_heat_nonnegative {q r n d : Int} (h1 : r ≤ q) (h2 : 0 ≤ n) (h3 : 0 ≤ q)
    (h4 : n ≤ d) :
    0 ≤ pairHeat q r n d := by
  have identity : pairHeat q r n d = (q - r)*sq n + (2*q*n*(d - n)) :=
    poly_eq_of_norm (values [q, r, n, d])
      (2*var 0*var 2*var 3 - ((var 0 + var 1)*var 2*var 2))
      ((var 0 - var 1)*(var 2*var 2) + (2*var 0*var 2*(var 3 - var 2))) rfl
  rw [identity]
  exact ile_add_nonneg (imul_nonneg_af (isub_nonneg_of_le h1) (isq_nonneg_af n)) (imul_nonneg_af
    (imul_nonneg_af (imul_nonneg_af (pos_nonneg (by decide)) h3) h2) (isub_nonneg_of_le h4))

theorem paired_heat_positive {q r n d : Int} (h1 : r ≤ q) (hq : 0 < q) (hn : 0 < n) (h4 : n < d) :
    0 < pairHeat q r n d := by
  have identity : pairHeat q r n d = (q - r)*sq n + (2*q*n*(d - n)) :=
    poly_eq_of_norm (values [q, r, n, d])
      (2*var 0*var 2*var 3 - ((var 0 + var 1)*var 2*var 2))
      ((var 0 - var 1)*(var 2*var 2) + (2*var 0*var 2*(var 3 - var 2))) rfl
  rw [identity]
  exact ilt_add_nonneg_pos (imul_nonneg_af (isub_nonneg_of_le h1) (isq_nonneg_af n)) (imul_pos_af
    (imul_pos_af (imul_pos_af (by decide) hq) hn) (gap_pos h4))

theorem counter_gap_strict {q r n d : Int} (h1 : d - n ≠ 0) (hq : 0 < q) :
    pairHeat q r n d < feedback q r n d := by
  apply lt_of_gap
  rw [counter_gap_square]
  exact imul_pos_af hq (isq_pos_of_ne_zero_af h1)

theorem parallel_preserves_gap {q r : Int} {p : Fraction} (hq : 0 < q)
    (hr : 0 ≤ r) (hrq : r ≤ q) (hp : Separated q r p) :
    Separated q r (parallel q r p) := by
  have g := (separated_physical hq hr hp).2
  refine ⟨paired_heat_nonnegative hrq hp.1 (pos_nonneg hq)
    (ile_of_sub_nonneg (pos_nonneg (gap_pos g))), ?_⟩
  change 0 < residual q r (pairHeat q r p.num p.den) (q*p.den*p.den)
  rw [parallel_residual_square]
  exact isq_pos_of_ne_zero_af (pos_ne hp.2)

theorem counter_preserves_gap {q r : Int} {p : Fraction} (hq : 0 < q)
    (hrq : r ≤ q) (hp : Physical p) : Physical (counter q r p) :=
  ⟨paired_heat_nonnegative hrq hp.1 (pos_nonneg hq)
    (ile_of_sub_nonneg (pos_nonneg (gap_pos hp.2))),
    counter_gap_strict (pos_ne (gap_pos hp.2)) hq⟩

theorem parallel_finite_gap {q r : Int} {p : Fraction} (hq : 0 < q)
    (hr : 0 ≤ r) (hrq : r ≤ q) (hp : Separated q r p) (k : Nat) :
    Separated q r (iterate (parallel q r) p k) := by
  induction k with
  | zero => exact hp
  | succ _ ih => exact parallel_preserves_gap hq hr hrq ih

theorem counter_finite_gap {q r : Int} {p : Fraction} (hq : 0 < q)
    (hrq : r ≤ q) (hp : Physical p) (k : Nat) :
    Physical (iterate (counter q r) p k) := by
  induction k with
  | zero => exact hp
  | succ _ ih => exact counter_preserves_gap hq hrq ih

/- The factor multiplying the previous effectiveness gap is nonnegative
on the full physical interval, including equal capacity rates. -/

def sensitivity (q r c f p d : Int) := (q - r)*(c*(d - p) + (p*(f - c))) + (2*q*(f - c)*(d - p))

theorem counter_order_factor (q r c f p d : Int) :
    pairHeat q r c f*feedback q r p d - (pairHeat q r p d*feedback q r c f) = q*(c*d -
      (p*f))*sensitivity q r c f p d :=
  poly_eq_of_norm (values [q, r, c, f, p, d])
    ((2*var 0*var 2*var 3 - ((var 0 + var 1)*var 2*var 2))*(var 0*var 5*var 5 - (var 1*var 4*var 4)) -
      ((2*var 0*var 4*var 5 - ((var 0 + var 1)*var 4*var 4))*(var 0*var 3*var 3 -
      (var 1*var 2*var 2))))
    (var 0*(var 2*var 5 - (var 4*var 3))*((var 0 - var 1)*(var 2*(var 5 - var 4) + (var 4*(var 3 -
      var 2))) + (2*var 0*(var 3 - var 2)*(var 5 - var 4)))) rfl

theorem flow_order_factor (q r c f d p : Int) :
    pairHeat q r c f*(q*d*d) - (pairHeat q r p d*feedback q r c f) = q*(c*d - (p*f))*sensitivity q r c
      f p d + (r*p*p*pairHeat q r c f) :=
  poly_eq_of_norm (values [q, r, c, f, d, p])
    ((2*var 0*var 2*var 3 - ((var 0 + var 1)*var 2*var 2))*(var 0*var 4*var 4) - ((2*var 0*var 5*var 4
      - ((var 0 + var 1)*var 5*var 5))*(var 0*var 3*var 3 - (var 1*var 2*var 2))))
    (var 0*(var 2*var 4 - (var 5*var 3))*((var 0 - var 1)*(var 2*(var 4 - var 5) + (var 5*(var 3 -
      var 2))) + (2*var 0*(var 3 - var 2)*(var 4 - var 5))) +
      (var 1*var 5*var 5*(2*var 0*var 2*var 3 - ((var 0 + var 1)*var 2*var 2)))) rfl

theorem sensitivity_positive {q r c f p d : Int} (h1 : r ≤ q) (h2 : 0 ≤ c) (h3 : 0 ≤ p)
    (h4 : p < d) (h5 : c < f) (hq : 0 < q) :
    0 < sensitivity q r c f p d := by
  exact ilt_add_nonneg_pos (imul_nonneg_af (isub_nonneg_of_le h1) (ile_add_nonneg (imul_nonneg_af h2
    (pos_nonneg (gap_pos h4))) (imul_nonneg_af h3 (pos_nonneg (gap_pos h5))))) (imul_pos_af
    (imul_pos_af (imul_pos_af (by decide) hq) (gap_pos h5)) (gap_pos h4))

theorem counter_monotone {q r : Int} {p c : Fraction} (hq : 0 < q)
    (hrq : r ≤ q) (hp : Physical p) (hc : Physical c) (h : Below p c) :
    Below (counter q r p) (counter q r c) := by
  apply ile_of_sub_nonneg
  change 0 ≤ pairHeat q r c.num c.den * feedback q r p.num p.den -
    pairHeat q r p.num p.den * feedback q r c.num c.den
  rw [counter_order_factor]
  exact imul_nonneg_af (imul_nonneg_af (pos_nonneg hq) (isub_nonneg_of_le h))
    (pos_nonneg (sensitivity_positive hrq hc.1 hp.1 hp.2 hc.2 hq))

theorem flow_comparison_step {q r : Int} {p c : Fraction} (hq : 0 < q)
    (hr : 0 ≤ r) (hrq : r ≤ q) (hp : Physical p) (hc : Physical c) (h : Below p c) :
    Below (parallel q r p) (counter q r c) := by
  apply ile_of_sub_nonneg
  change 0 ≤ pairHeat q r c.num c.den * (q*p.den*p.den) -
    pairHeat q r p.num p.den * feedback q r c.num c.den
  rw [flow_order_factor]
  exact ile_add_nonneg (imul_nonneg_af (imul_nonneg_af (pos_nonneg hq) (isub_nonneg_of_le h))
    (pos_nonneg (sensitivity_positive hrq hc.1 hp.1 hp.2 hc.2 hq)))
    (imul_nonneg_af (imul_nonneg_af (imul_nonneg_af hr hp.1) hp.1)
      (counter_preserves_gap hq hrq hc).1)

theorem counterflow_dominates {q r : Int} {p : Fraction} (hq : 0 < q)
    (hr : 0 ≤ r) (hrq : r ≤ q) (hp : Separated q r p) (k : Nat) :
    Below (iterate (parallel q r) p k) (iterate (counter q r) p k) := by
  induction k with
  | zero => exact ile_refl_af _
  | succ k ih =>
    exact flow_comparison_step hq hr hrq
      (separated_physical hq hr (parallel_finite_gap hq hr hrq hp k))
      (counter_finite_gap hq hrq (separated_physical hq hr hp) k) ih

theorem strict_counterflow_gain {q r : Int} {p : Fraction}
    (hq : 0 < q) (hr : 0 < r) (hrq : r ≤ q) (hp : Separated q r p)
    (hn : 0 < p.num) (k : Nat) :
    let a := iterate (parallel q r) p (k+1)
    let b := iterate (counter q r) p (k+1)
    a.num*b.den < b.num*a.den := by
  let x := iterate (parallel q r) p k
  let y := iterate (counter q r) p k
  have px (m : Nat) : Physical (iterate (parallel q r) p m) :=
    separated_physical hq (pos_nonneg hr) (parallel_finite_gap hq (pos_nonneg hr) hrq hp m)
  have py := counter_finite_gap hq hrq (separated_physical hq (pos_nonneg hr) hp)
  have hx : 0 < x.num := by
    unfold x
    induction k with
    | zero => exact hn
    | succ m ih => exact paired_heat_positive hrq hq ih (px m).2
  have hy : 0 < y.num := by
    unfold y
    clear hx
    induction k with
    | zero => exact hn
    | succ m ih => exact paired_heat_positive hrq hq ih (py m).2
  have g := counterflow_dominates hq (pos_nonneg hr) hrq hp k
  apply lt_of_gap
  change 0 < pairHeat q r y.num y.den * (q*x.den*x.den) -
    pairHeat q r x.num x.den * feedback q r y.num y.den
  rw [flow_order_factor]
  exact ilt_add_nonneg_pos
    (imul_nonneg_af (imul_nonneg_af (pos_nonneg hq) (isub_nonneg_of_le g))
      (pos_nonneg (sensitivity_positive hrq (py k).1 (px k).1 (px k).2 (py k).2 hq)))
    (imul_pos_af (imul_pos_af (imul_pos_af hr hx) hx)
      (paired_heat_positive hrq hq hy (py k).2))

/-! ## From local heat balances to global temperature order

Normalize the inlet temperature difference to z. If x and y
are the drops of the smaller-capacity stream across the two cells,
then counterflow gives d x = n(z−r y/q) and d y = n(z−x).
Eliminating the internal temperatures yields the feedback term.
-/

theorem feedback_elimination (q r n d x y z : Int) :
    feedback q r n d*(x + y) - (z*pairHeat q r n d) = (d - n)*(q*d*x - (n*(q*z - (r*y)))) + ((q*d -
      (r*n))*(d*y - (n*(z - x)))) :=
  poly_eq_of_norm (values [q, r, n, d, x, y, z])
    ((var 0*var 3*var 3 - (var 1*var 2*var 2))*(var 4 + var 5) - (var 6*(2*var 0*var 2*var 3 - ((var 0
      + var 1)*var 2*var 2))))
    ((var 3 - var 2)*(var 0*var 3*var 4 - (var 2*(var 0*var 6 - (var 1*var 5)))) + ((var 0*var 3 -
      (var 1*var 2))*(var 3*var 5 - (var 2*(var 6 - var 4))))) rfl

theorem pinch_factor (d r q h c t n : Int) :
    d*approach r q h c t = r*(h - c)*residual q r n d + ((r + q)*(r*(h - c)*n - (d*t))) :=
  poly_eq_of_norm (values [d, r, q, h, c, t, n])
    (var 0*(var 2*(var 1*var 3 - var 5) - (var 1*(var 2*var 4 + var 5))))
    (var 1*(var 3 - var 4)*(var 2*var 0 - ((var 2 + var 1)*var 6)) + ((var 1 + var 2)*(var 1*(var 3 -
      var 4)*var 6 - (var 0*var 5)))) rfl

theorem parallel_balance {q r n d x y z : Int}
    (h : d*x = n*z) (k : q*d*y = n*(q*z-(q+r)*x)) :
    q*d*d*(x+y) = z*pairHeat q r n d := by
  apply isub_eq_zero_iff.mp
  have e : q*d*d*(x+y)-z*pairHeat q r n d =
      residual q r n d*(d*x-n*z)+d*(q*d*y-n*(q*z-(q+r)*x)) :=
    poly_eq_of_norm (values [q, d, x, y, z, r, n])
    (var 0*var 1*var 1*(var 2 + var 3) - (var 4*(2*var 0*var 6*var 1 - ((var 0 +
      var 5)*var 6*var 6))))
    ((var 0*var 1 - ((var 0 + var 5)*var 6))*(var 1*var 2 - (var 6*var 4)) + (var 1*(var 0*var 1*var 3
      - (var 6*(var 0*var 4 - ((var 0 + var 5)*var 2)))))) rfl
  rw [e, h, k, isub_self, isub_self, imul_zero, imul_zero, iadd_zero]

theorem counterflow_balance {q r n d x y z : Int}
    (h : q*d*x = n*(q*z-r*y)) (k : d*y = n*(z-x)) :
    feedback q r n d * (x+y) = z*pairHeat q r n d := by
  apply isub_eq_zero_iff.mp
  rw [feedback_elimination, h, k, isub_self, isub_self, imul_zero, imul_zero, iadd_zero]

theorem separated_pinch {q r h c t : Int} {p : Fraction} (hr : 0 < r)
    (hh : c < h) (hp : Separated q r p) (hd : 0 < p.den)
    (duty : p.den*t = r*(h-c)*p.num) : 0 < approach r q h c t := by
  apply unscale_lt hd
  rw [imul_zero, pinch_factor p.den r q h c t p.num, duty, isub_self, imul_zero, iadd_zero]
  exact imul_pos_af (imul_pos_af hr (gap_pos hh)) hp.2

theorem parallel_no_cross {q r h c t x y : Int} {p : Fraction}
    (hq : 0 < q) (hr : 0 < r) (hrq : r ≤ q) (hh : c < h)
    (hp : Separated q r p) (k : Nat)
    (hotDuty : release r h x = t) (coldDuty : uptake q c y = t)
    (duty : (iterate (parallel q r) p k).den*t =
      r*(h-c)*(iterate (parallel q r) p k).num) : y < x := by
  have g := parallel_finite_gap hq (pos_nonneg hr) hrq hp k
  exact outlet_order hr hq hotDuty coldDuty
    (separated_pinch hr hh g (physical_denominator (separated_physical hq (pos_nonneg hr) g)) duty)

/-! ## Rational NTU cells

For a cell with NTU x/y, use effectiveness 2qx/(2qy+(q+r)x).
Substitution in the two residuals gives the [1/1] Padé factors
for arguments (1+r/q)x/y and (1−r/q)x/y. The powers above then
describe 2ᵏ cells with total NTU 2ᵏ x/y.
-/

def cellHeat (q x : Int) := 2*q*x

def cellScale (q r x y : Int) := 2*q*y + ((q + r)*x)

def cell (q r x y : Int) : Fraction :=
  ⟨cellHeat q x, cellScale q r x y⟩

theorem parallel_pade (q r x y : Int) :
    residual q r (cellHeat q x) (cellScale q r x y) = q*(2*q*y - ((q + r)*x)) :=
  poly_eq_of_norm (values [q, r, x, y])
    (var 0*(2*var 0*var 3 + ((var 0 + var 1)*var 2)) - ((var 0 + var 1)*(2*var 0*var 2)))
    (var 0*(2*var 0*var 3 - ((var 0 + var 1)*var 2))) rfl

theorem counter_pade (q r x y : Int) :
    cellScale q r x y - cellHeat q x = 2*q*y - ((q - r)*x) :=
  poly_eq_of_norm (values [q, r, x, y])
    (2*var 0*var 3 + ((var 0 + var 1)*var 2) - (2*var 0*var 2))
    (2*var 0*var 3 - ((var 0 - var 1)*var 2)) rfl

theorem counter_pade_divisor (q r x y : Int) :
    divider q r (cellHeat q x) (cellScale q r x y) = q*(2*q*y + ((q - r)*x)) :=
  poly_eq_of_norm (values [q, r, x, y])
    (var 0*(2*var 0*var 3 + ((var 0 + var 1)*var 2)) - (var 1*(2*var 0*var 2)))
    (var 0*(2*var 0*var 3 + ((var 0 - var 1)*var 2))) rfl

theorem balanced_ntu (q x y : Int) :
    cellHeat q x*(y + x) = cellScale q q x y*x :=
  poly_eq_of_norm (values [q, x, y])
    (2*var 0*var 1*(var 2 + var 1))
    ((2*var 0*var 2 + ((var 0 + var 0)*var 1))*var 1) rfl

theorem cell_separated {q r x y : Int} (hq : 0 < q) (hx : 0 ≤ x)
    (h : (q+r)*x < 2*q*y) : Separated q r (cell q r x y) := by
  refine ⟨imul_nonneg_af (pos_nonneg (imul_pos_af (by decide) hq)) hx, ?_⟩
  change 0 < residual q r (cellHeat q x) (cellScale q r x y)
  rw [parallel_pade]
  exact imul_pos_af hq (gap_pos h)

theorem ntu_comparison {q r x y : Int} (hq : 0 < q) (hr : 0 ≤ r)
    (hrq : r ≤ q) (hx : 0 ≤ x) (h : (q+r)*x < 2*q*y) (k : Nat) :
    Below (iterate (parallel q r) (cell q r x y) k)
      (iterate (counter q r) (cell q r x y) k) :=
  counterflow_dominates hq hr hrq (cell_separated hq hx h) k

theorem equal_capacity_step {q n d x y : Int} (h : n*(y+x) = d*x) :
    pairHeat q q n d * (y+2*x) = feedback q q n d * (2*x) := by
  apply isub_eq_zero_iff.mp
  have e : pairHeat q q n d * (y+2*x) - feedback q q n d * (2*x) =
      2*q*(d-n)*(n*(y+x)-d*x) :=
    poly_eq_of_norm (values [q, n, d, y, x])
    ((2*var 0*var 1*var 2 - ((var 0 + var 0)*var 1*var 1))*(var 3 + (2*var 4)) - ((var 0*var 2*var 2 -
      (var 0*var 1*var 1))*(2*var 4)))
    (2*var 0*(var 2 - var 1)*(var 1*(var 3 + var 4) - (var 2*var 4))) rfl
  rw [e, h, isub_self, imul_zero]

def doubleNtu (x : Int) : Nat → Int
  | 0 => x
  | n+1 => 2*doubleNtu x n

theorem equal_capacity_counterflow (q x y : Int) (k : Nat) :
    let z := iterate (counter q q) (cell q q x y) k
    z.num * (y+doubleNtu x k) = z.den * doubleNtu x k := by
  induction k with
  | zero => exact balanced_ntu q x y
  | succ _ ih => exact equal_capacity_step ih

/-! ## Phase-change limit

At zero capacity ratio both flows coincide. For U = 2ᵏ x/y,
the exponential decay is enclosed by the dyadic Padé powers
((2y−x)/(2y+x))^(2ᵏ) and (y/(y+x))^(2ᵏ). We prove the exact
complement law at the lower decay endpoint, nesting at fixed U,
and a quantitative bound on the width.
-/

theorem phase_pair (q : Int) (p : Fraction) : counter q 0 p = parallel q 0 p := by
  unfold counter parallel feedback
  rw [izero_mul, izero_mul, Int.sub_eq_add_neg, show -(0 : Int) = 0 from rfl, iadd_zero]

theorem phase_flow_equality (q : Int) (p : Fraction) (k : Nat) :
    iterate (counter q 0) p k = iterate (parallel q 0) p k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change counter q 0 (iterate (counter q 0) p k) = parallel q 0 (iterate (parallel q 0) p k)
    rw [ih, phase_pair]

def lowerDecay (x y : Int) (k : Nat) : Fraction :=
  ⟨dyadic (2*y-x) k, dyadic (2*y+x) k⟩

def upperDecay (x y : Int) (k : Nat) : Fraction :=
  ⟨dyadic y k, dyadic (y+x) k⟩

theorem phase_complement (x y : Int) (k : Nat) :
    let z := iterate (parallel 1 0) (cell 1 0 x y) k
    z.den = (lowerDecay x y k).den ∧ z.num = z.den - (lowerDecay x y k).num := by
  obtain ⟨e, f⟩ := parallel_closed_form 1 0 (cell 1 0 x y) k
  have d : (1 : Int)*cellScale 1 0 x y = 2*y+x :=
    poly_eq_of_norm (values [x, y])
    (1*(2*1*var 1 + ((1 + 0)*var 0)))
    (2*var 1 + var 0) rfl
  have n : residual 1 0 (cellHeat 1 x) (cellScale 1 0 x y) = 2*y-x :=
    poly_eq_of_norm (values [x, y])
    (1*(2*1*var 1 + ((1 + 0)*var 0)) - ((1 + 0)*(2*1*var 0)))
    (2*var 1 - var 0) rfl
  unfold cell at e f
  dsimp only at e f
  rw [d, ione_mul] at f
  rw [n] at e
  refine ⟨f, ?_⟩
  have g (u v : Int) : u = v - residual 1 0 u v :=
    poly_eq_of_norm (values [u, v])
    (var 0)
    (var 1 - (1*var 1 - ((1 + 0)*var 0))) rfl
  exact (g _ _).trans (congrArg (_ - ·) e)

theorem dyadic_product (x y : Int) (k : Nat) :
    dyadic (x*y) k = dyadic x k * dyadic y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change sq (dyadic (x*y) k) = sq (dyadic x k) * sq (dyadic y k)
    rw [ih]
    exact imul_four_swap _ _ _ _

theorem dyadic_nonnegative {x : Int} (h : 0 ≤ x) (k : Nat) : 0 ≤ dyadic x k := by
  cases k with
  | zero => exact h
  | succ _ => exact isq_nonneg_af _

theorem dyadic_positive {x : Int} (h : 0 < x) (k : Nat) : 0 < dyadic x k := by
  induction k with
  | zero => exact h
  | succ _ ih => exact imul_pos_af ih ih

theorem dyadic_monotone {x y : Int} (hx : 0 ≤ x) (h : x ≤ y) (k : Nat) :
    dyadic x k ≤ dyadic y k := by
  induction k with
  | zero => exact h
  | succ k ih =>
    exact ile_trans_af (imul_le_left (dyadic_nonnegative hx k) ih)
      (imul_le_right (dyadic_nonnegative (ile_trans_af hx h) k) ih)

theorem dyadic_cross {a b c d : Int} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (h : a*d ≤ c*b) (k : Nat) : dyadic a k*dyadic d k ≤ dyadic c k*dyadic b k := by
  rw [← dyadic_product, ← dyadic_product]
  exact dyadic_monotone (imul_nonneg_af ha hd) h k

theorem pade_width (y x : Int) :
    y*(2*y + x) - ((2*y - x)*(y + x)) = sq x :=
  poly_eq_of_norm (values [y, x])
    (var 0*(2*var 0 + var 1) - ((2*var 0 - var 1)*(var 0 + var 1)))
    (var 1*var 1) rfl

theorem pade_refine_lower (y x : Int) :
    sq (4*y - x)*(2*y + x) - ((2*y - x)*sq (4*y + x)) = 2*x*x*x :=
  poly_eq_of_norm (values [y, x])
    ((4*var 0 - var 1)*(4*var 0 - var 1)*(2*var 0 + var 1) - ((2*var 0 - var 1)*((4*var 0 +
      var 1)*(4*var 0 + var 1))))
    (2*var 1*var 1*var 1) rfl

theorem pade_refine_upper (y x : Int) :
    y*sq (2*y + x) - (sq (2*y)*(y + x)) = y*sq x :=
  poly_eq_of_norm (values [y, x])
    (var 0*((2*var 0 + var 1)*(2*var 0 + var 1)) - (2*var 0*(2*var 0)*(var 0 + var 1)))
    (var 0*(var 1*var 1)) rfl

theorem decay_order {x y : Int} (h : x ≤ 2*y) (g : 0 ≤ y+x) (k : Nat) :
    Below (lowerDecay x y k) (upperDecay x y k) :=
  dyadic_cross (isub_nonneg_of_le h) g
    (ile_of_sub_nonneg (by rw [pade_width]; exact isq_nonneg_af x)) k

theorem dyadic_square (x : Int) (k : Nat) :
    dyadic (sq x) k = dyadic x (k+1) := dyadic_product x x k

theorem decay_lower_nested {x y : Int} (hx : 0 ≤ x) (h : x ≤ 2*y) (k : Nat) :
    Below (lowerDecay x y k) (lowerDecay x (2*y) (k+1)) := by
  change dyadic (2*y-x) k * dyadic (2*(2*y)+x) (k+1) ≤
    dyadic (2*(2*y)-x) (k+1) * dyadic (2*y+x) k
  rw [← dyadic_square, ← dyadic_square, show 2*(2*y) = 4*y from poly_eq_of_norm (values [y])
    (2*(2*var 0))
    (4*var 0) rfl]
  apply dyadic_cross (d := sq (4*y+x)) (isub_nonneg_of_le h) (isq_nonneg_af _)
  apply ile_of_sub_nonneg
  rw [pade_refine_lower]
  exact imul_nonneg_af (imul_nonneg_af (imul_nonneg_af (by decide) hx) hx) hx

theorem decay_upper_nested {x y : Int} (hy : 0 ≤ y) (h : 0 ≤ y+x) (k : Nat) :
    Below (upperDecay x (2*y) (k+1)) (upperDecay x y k) := by
  change dyadic (2*y) (k+1) * dyadic (y+x) k ≤
    dyadic y k * dyadic (2*y+x) (k+1)
  rw [← dyadic_square, ← dyadic_square]
  apply dyadic_cross (a := sq (2*y)) (isq_nonneg_af _) h
  apply ile_of_sub_nonneg
  rw [pade_refine_upper]
  exact imul_nonneg_af hy (isq_nonneg_af _)

private theorem square_error_step {a b d u v : Int} (hd : 0 ≤ d) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ v) (ih : d*(b-a) ≤ u*v) :
    d*(sq b-sq a) ≤ (2*u)*sq v := by
  have g : b+a ≤ 2*v := by
    rw [itwo_mul]
    exact iadd_le_iadd_af hb (ile_trans_af hab hb)
  have h := imul_le_right (imul_nonneg_af hd (isub_nonneg_of_le hab)) g
  have hv := ile_trans_af ha (ile_trans_af hab hb)
  have l : d*(sq b-sq a) = (b+a)*(d*(b-a)) :=
    poly_eq_of_norm (values [d, b, a])
    (var 0*(var 1*var 1 - (var 2*var 2)))
    ((var 1 + var 2)*(var 0*(var 1 - var 2))) rfl
  have r : (2*u)*sq v = 2*v*(u*v) := poly_eq_of_norm (values [u, v])
    (2*var 0*(var 1*var 1))
    (2*var 1*(var 0*var 1)) rfl
  rw [l, r]
  exact ile_trans_af h (imul_le_left (imul_nonneg_af (by decide) hv) ih)

theorem dyadic_error {a b d : Int} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ d) (k : Nat) :
    d*(dyadic b k - dyadic a k) ≤ doubleNtu 1 k*(b-a)*dyadic d k := by
  induction k with
  | zero =>
    change d*(b-a) ≤ 1*(b-a)*d
    rw [ione_mul, imul_comm]
    exact ile_refl_af _
  | succ k ih =>
    have h := square_error_step (ile_trans_af ha (ile_trans_af hab hb))
      (dyadic_nonnegative ha k) (dyadic_monotone ha hab k)
      (dyadic_monotone (ile_trans_af ha hab) hb k) ih
    rw [← imul_assoc] at h
    exact h

/-- At fixed total NTU U the width is at most U²/(2·2ᵏ). -/
theorem phase_width {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ 2*y) (k : Nat) :
    let l := lowerDecay x y k
    let u := upperDecay x y k
    2*sq y * (u.num*l.den - l.num*u.den) ≤ doubleNtu 1 k*sq x*(l.den*u.den) := by
  have v := ile_add_nonneg hy hx
  have w := ile_add_nonneg (imul_nonneg_af (show (0 : Int) ≤ 2 from by decide) hy) hx
  have g : (2*y-x)*(y+x) ≤ y*(2*y+x) :=
    ile_of_sub_nonneg (by rw [pade_width]; exact isq_nonneg_af _)
  have j : y*(2*y+x) ≤ (2*y+x)*(y+x) := by
    rw [imul_comm y]
    apply imul_le_left w
    have e := iadd_le_iadd_af (ile_refl_af y) hx
    rw [iadd_zero] at e
    exact e
  have b := dyadic_error (imul_nonneg_af (isub_nonneg_of_le h) v) g j k
  rw [pade_width, dyadic_product, dyadic_product, dyadic_product] at b
  have i : 2*sq y ≤ (2*y+x)*(y+x) := by
    apply ile_of_sub_nonneg
    rw [show (2*y+x)*(y+x)-2*sq y = (3*y+x)*x from
      poly_eq_of_norm (values [y, x])
    ((2*var 0 + var 1)*(var 0 + var 1) - (2*(var 0*var 0)))
    ((3*var 0 + var 1)*var 1) rfl]
    exact imul_nonneg_af (ile_add_nonneg (imul_nonneg_af (by decide) hy) hx) hx
  exact ile_trans_af (imul_le_right (isub_nonneg_of_le (decay_order h v k)) i) b

/-! ## Logarithmic mean temperature difference

Let s=a+b, u=(a−b)² and v=s². For positive gaps a,b the
logarithmic mean is s/(2S), where S is the odd logarithm series
1 + (u/v)/3 + (u/v)²/5 + ... . The exact rational bounds truncate
at exponent k. The lower tail takes its first term 1/j and the
upper tail sums the geometric majorant v/(j(v−u)). Each extra
level contracts the interval. As reciprocation reverses order,
the smaller series endpoint gives the larger temperature bound.
-/

def extendLog (u v j : Int) (w : Fraction) : Fraction :=
  ⟨v*w.den+j*u*w.num, j*v*w.den⟩

def logBound (u v : Int) (high : Bool) (j : Int) : Nat → Fraction
  | 0 => if high then ⟨v, j*(v-u)⟩ else ⟨1, j⟩
  | k+1 => extendLog u v j (logBound u v high (j+2) k)

def lmtd (a b : Int) (high : Bool) (k : Nat) : Fraction :=
  let w := logBound (sq (a-b)) (sq (a+b)) high 1 k
  ⟨(a+b)*w.den, 2*w.num⟩

theorem log_radius (a b : Int) :
    sq (a + b) - sq (a - b) = 4*a*b :=
  poly_eq_of_norm (values [a, b])
    ((var 0 + var 1)*(var 0 + var 1) - ((var 0 - var 1)*(var 0 - var 1)))
    (4*var 0*var 1) rfl

theorem log_cross (v d j u n f c : Int) :
    (v*d + (j*u*n))*(j*v*f) - ((v*f + (j*u*c))*(j*v*d)) = j*j*u*v*(n*f - (c*d)) :=
  poly_eq_of_norm (values [v, d, j, u, n, f, c])
    ((var 0*var 1 + (var 2*var 3*var 4))*(var 2*var 0*var 5) - ((var 0*var 5 +
      (var 2*var 3*var 6))*(var 2*var 0*var 1)))
    (var 2*var 2*var 3*var 0*(var 4*var 5 - (var 6*var 1))) rfl

theorem log_geometric_step (v j u : Int) :
    v*(j*v*((j + 2)*(v - u))) - ((v*((j + 2)*(v - u)) + (j*u*v))*(j*(v - u))) = 2*j*v*u*(v - u) :=
  poly_eq_of_norm (values [v, j, u])
    (var 0*(var 1*var 0*((var 1 + 2)*(var 0 - var 2))) - ((var 0*((var 1 + 2)*(var 0 - var 2)) +
      (var 1*var 2*var 0))*(var 1*(var 0 - var 2))))
    (2*var 1*var 0*var 2*(var 0 - var 2)) rfl

theorem log_first_correction (a b : Int) :
    (a + b)*(3*sq (a + b) + sq (a - b)) - (3*(a + b)*sq (a + b)) = (a + b)*sq (a - b) :=
  poly_eq_of_norm (values [a, b])
    ((var 0 + var 1)*(3*((var 0 + var 1)*(var 0 + var 1)) + ((var 0 - var 1)*(var 0 - var 1))) -
      (3*(var 0 + var 1)*((var 0 + var 1)*(var 0 + var 1))))
    ((var 0 + var 1)*((var 0 - var 1)*(var 0 - var 1))) rfl

theorem log_contraction {a b : Int} (ha : 0 < a) (hb : 0 < b) :
    sq (a-b) < sq (a+b) := by
  apply lt_of_gap
  rw [log_radius]
  exact imul_pos_af (imul_pos_af (by decide) ha) hb

theorem log_extend_positive {u v j : Int} {w : Fraction}
    (hu : 0 ≤ u) (hv : 0 < v) (hj : 0 < j) (hw : Positive w) :
    Positive (extendLog u v j w) :=
  ⟨ilt_add_pos_nonneg (imul_pos_af hv hw.2)
    (imul_nonneg_af (imul_nonneg_af (pos_nonneg hj) hu) (pos_nonneg hw.1)),
    imul_pos_af (imul_pos_af hj hv) hw.2⟩

private theorem radius_positive {u v : Int} (hu : 0 ≤ u) (h : u < v) : 0 < v := by
  have g := ilt_add_nonneg_pos hu (gap_pos h)
  rw [show u+(v-u) = v from poly_eq_of_norm (values [u, v])
    (var 0 + (var 1 - var 0))
    (var 1) rfl] at g
  exact g

theorem log_positive {u v j : Int} (hu : 0 ≤ u) (h : u < v) (hj : 0 < j)
    (high : Bool) (k : Nat) : Positive (logBound u v high j k) := by
  induction k generalizing j with
  | zero =>
    cases high with
    | false => exact ⟨show (0 : Int) < 1 from by decide, hj⟩
    | true => exact ⟨radius_positive hu h, imul_pos_af hj (gap_pos h)⟩
  | succ _ ih =>
    exact log_extend_positive hu (radius_positive hu h) hj
      (ih (ilt_add_pos_nonneg hj (by decide)))

theorem log_extend_mono {u v j : Int} {x y : Fraction}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h : Below x y) :
    Below (extendLog u v j x) (extendLog u v j y) := by
  apply ile_of_sub_nonneg
  change 0 ≤ (v*y.den+j*u*y.num)*(j*v*x.den)-(v*x.den+j*u*x.num)*(j*v*y.den)
  rw [log_cross]
  exact imul_nonneg_af (imul_nonneg_af (imul_nonneg_af (isq_nonneg_af _) hu) hv)
    (isub_nonneg_of_le h)

theorem log_enclosure {u v j : Int} (hu : 0 ≤ u) (h : u < v) (hj : 0 < j)
    (k : Nat) : Below (logBound u v false j k) (logBound u v true j k) := by
  induction k generalizing j with
  | zero =>
    change 1*(j*(v-u)) ≤ v*j
    rw [ione_mul, imul_comm v]
    apply imul_le_left (pos_nonneg hj)
    apply ile_of_sub_nonneg
    rw [show v-(v-u) = u from poly_eq_of_norm (values [v, u])
    (var 0 - (var 0 - var 1))
    (var 1) rfl]
    exact hu
  | succ _ ih =>
    exact log_extend_mono hu (pos_nonneg (radius_positive hu h))
      (ih (ilt_add_pos_nonneg hj (by decide)))

theorem log_lower_nested {u v j : Int} (hu : 0 ≤ u) (hv : 0 ≤ v) (k : Nat) :
    Below (logBound u v false j k) (logBound u v false j (k+1)) := by
  induction k generalizing j with
  | zero =>
    change 1*(j*v*(j+2)) ≤ (v*(j+2)+j*u*1)*j
    apply ile_of_sub_nonneg
    rw [show (v*(j+2)+j*u*1)*j-1*(j*v*(j+2)) = sq j*u from
      poly_eq_of_norm (values [v, j, u])
    ((var 0*(var 1 + 2) + (var 1*var 2*1))*var 1 - (1*(var 1*var 0*(var 1 + 2))))
    (var 1*var 1*var 2) rfl]
    exact imul_nonneg_af (isq_nonneg_af _) hu
  | succ _ ih => exact log_extend_mono hu hv ih

theorem log_upper_nested {u v j : Int} (hu : 0 ≤ u) (h : u < v) (hj : 0 < j)
    (k : Nat) : Below (logBound u v true j (k+1)) (logBound u v true j k) := by
  have hv := pos_nonneg (radius_positive hu h)
  induction k generalizing j with
  | zero =>
    change (v*((j+2)*(v-u))+j*u*v)*(j*(v-u)) ≤ v*(j*v*((j+2)*(v-u)))
    apply ile_of_sub_nonneg
    rw [log_geometric_step]
    exact imul_nonneg_af (imul_nonneg_af (imul_nonneg_af
      (imul_nonneg_af (by decide) (pos_nonneg hj)) hv) hu) (pos_nonneg (gap_pos h))
  | succ _ ih =>
    exact log_extend_mono hu hv (ih (ilt_add_pos_nonneg hj (by decide)))

theorem lmtd_positive {a b : Int} (ha : 0 < a) (hb : 0 < b) (high : Bool) (k : Nat) :
    Positive (lmtd a b high k) := by
  have p := log_positive (isq_nonneg_af _) (log_contraction ha hb)
    (show (0 : Int) < 1 from by decide) high k
  exact ⟨imul_pos_af (ilt_add_pos_nonneg ha (pos_nonneg hb)) p.2,
    imul_pos_af (by decide) p.1⟩

theorem lmtd_bounds {a b : Int} (ha : 0 < a) (hb : 0 < b) (k : Nat) :
    Below (lmtd a b true k) (lmtd a b false k) := by
  have h := log_enclosure (isq_nonneg_af _) (log_contraction ha hb)
    (show (0 : Int) < 1 from by decide) k
  have g : 0 ≤ (a+b)*2 :=
    imul_nonneg_af (ile_add_nonneg (pos_nonneg ha) (pos_nonneg hb)) (by decide)
  have e (d u : Int) : (a+b)*d*(2*u) = (a+b)*2*(u*d) :=
    poly_eq_of_norm (values [a, b, d, u])
    ((var 0 + var 1)*var 2*(2*var 3))
    ((var 0 + var 1)*2*(var 3*var 2)) rfl
  unfold Below lmtd
  dsimp only
  rw [e, e]
  exact imul_le_left g h

theorem log_strict_correction {u v : Int} (hu : 0 < u) (h : u < v)
    (high : Bool) (k : Nat) :
    (logBound u v high 1 (k+1)).den < (logBound u v high 1 (k+1)).num := by
  let t := logBound u v high (1+2) k
  have ht : Positive t := log_positive (pos_nonneg hu) h (by decide) high k
  change 1*v*t.den < v*t.den + 1*u*t.num
  apply lt_of_gap
  rw [ione_mul, ione_mul, iadd_comm, Int.sub_eq_add_neg, iadd_assoc, iadd_neg_right, iadd_zero]
  exact imul_pos_af hu ht.1

theorem lmtd_strict_arithmetic {a b : Int} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b)
    (high : Bool) (k : Nat) :
    let l := lmtd a b high (k+1)
    2*l.num < (a+b)*l.den := by
  have hu := isq_pos_of_ne_zero_af (fun e => hne (isub_eq_zero_iff.mp e))
  have g := log_strict_correction hu (log_contraction ha hb) high k
  have r := scale_lt (ilt_add_pos_nonneg ha (pos_nonneg hb))
    (scale_lt (show (0 : Int) < 2 from by decide) g)
  rw [← imul_assoc, imul_comm (a+b) 2, imul_assoc] at r
  exact r

theorem lmtd_equal_ends (a : Int) (high : Bool) (k : Nat) :
    let l := lmtd a a high (k+1)
    l.num = a*l.den := by
  have e (d n v : Int) :
      (a+a)*(1*v*d) = a*(2*(v*d+1*sq (a-a)*n)) :=
    poly_eq_of_norm (values [a, v, d, n])
    ((var 0 + var 0)*(1*var 1*var 2))
    (var 0*(2*(var 1*var 2 + (1*((var 0 - var 0)*(var 0 - var 0))*var 3)))) rfl
  exact e _ _ _

/-! ## A cleared power inequality for the logarithmic mean

At endpoints xᵐ and yᵐ with x>y>0 the log step admits the lower
estimate 2m(x−y)/(x+y). For m≥2 even the corresponding upper bound
on the mean lies strictly below the arithmetic mean. The recurrence
uses the sum and difference of two successive powers.
-/

def ipower (x : Int) : Nat → Int
  | 0 => 1
  | n+1 => x * ipower x n

def logGap (x y m u v : Int) := m*(u + v)*(x - y) - ((u - v)*(x + y))

theorem lmtd_power_step (x y m u v : Int) :
    2*logGap x y (m + 1) (x*u) (y*v) = (x + y)*logGap x y m u v + ((m + 1)*sq (x - y)*(u - v)) :=
  poly_eq_of_norm (values [x, y, m, u, v])
    (2*((var 2 + 1)*(var 0*var 3 + (var 1*var 4))*(var 0 - var 1) - ((var 0*var 3 -
      (var 1*var 4))*(var 0 + var 1))))
    ((var 0 + var 1)*(var 2*(var 3 + var 4)*(var 0 - var 1) - ((var 3 - var 4)*(var 0 + var 1))) +
      ((var 2 + 1)*((var 0 - var 1)*(var 0 - var 1))*(var 3 - var 4))) rfl

theorem lmtd_first_gap (x y : Int) :
    logGap x y 1 x y = 0 :=
  poly_eq_of_norm (values [x, y])
    (1*(var 0 + var 1)*(var 0 - var 1) - ((var 0 - var 1)*(var 0 + var 1)))
    0 rfl

theorem lmtd_quadratic_gap (x y : Int) :
    logGap x y 2 (sq x) (sq y) = (x - y)*sq (x - y) :=
  poly_eq_of_norm (values [x, y])
    (2*(var 0*var 0 + (var 1*var 1))*(var 0 - var 1) - ((var 0*var 0 - (var 1*var 1))*(var 0 +
      var 1)))
    ((var 0 - var 1)*((var 0 - var 1)*(var 0 - var 1))) rfl

private theorem successor_power {x y u v : Int} (hy : 0 < y) (h : y < x)
    (hv : 0 < v) (hu : v < u) : y*v < x*u := by
  apply lt_of_gap
  rw [show x*u-y*v = x*(u-v)+(x-y)*v from poly_eq_of_norm (values [x, u, y, v])
    (var 0*var 1 - (var 2*var 3))
    (var 0*(var 1 - var 3) + ((var 0 - var 2)*var 3)) rfl]
  exact ilt_add_pos_nonneg (imul_pos_af (radius_positive (pos_nonneg hy) h) (gap_pos hu))
    (pos_nonneg (imul_pos_af (gap_pos h) hv))

theorem power_gap_strict {x y : Int} (hy : 0 < y) (h : y < x) (n : Nat) :
    0 < ipower y (n+1) ∧ ipower y (n+1) < ipower x (n+1) := by
  induction n with
  | zero =>
    change 0 < y*1 ∧ y*1 < x*1
    rw [imul_one, imul_one]
    exact ⟨hy, h⟩
  | succ _ ih =>
    exact ⟨imul_pos_af hy ih.1, successor_power hy h ih.1 ih.2⟩

theorem lmtd_gap_growth {x y m u v : Int} (hy : 0 < y) (h : y < x) (hm : 0 ≤ m)
    (g : v < u) (e : 0 ≤ logGap x y m u v) :
    0 < logGap x y (m+1) (x*u) (y*v) := by
  apply unscale_lt (show (0 : Int) < 2 from by decide)
  rw [imul_zero, lmtd_power_step]
  have hx := radius_positive (pos_nonneg hy) h
  exact ilt_add_nonneg_pos
    (imul_nonneg_af (ile_add_nonneg (pos_nonneg hx) (pos_nonneg hy)) e)
    (imul_pos_af (imul_pos_af (ilt_add_nonneg_pos hm (by decide))
      (isq_pos_of_ne_zero_af (pos_ne (gap_pos h)))) (gap_pos g))

theorem lmtd_cleared_power {x y : Int} (hy : 0 < y) (h : y < x) (n : Nat) :
    (ipower x (n+2)-ipower y (n+2))*(x+y) <
      Int.ofNat (n+2)*(ipower x (n+2)+ipower y (n+2))*(x-y) := by
  induction n with
  | zero =>
    apply lt_of_gap
    change 0 < logGap x y (1+1) (x*(x*1)) (y*(y*1))
    rw [imul_one, imul_one]
    exact lmtd_gap_growth hy h (by decide) h
      (by rw [lmtd_first_gap]; exact ile_refl_af _)
  | succ n ih =>
    exact lt_of_gap (lmtd_gap_growth hy h (ile_nonneg_ofNat (n+2))
      (power_gap_strict hy h (n+1)).2 (pos_nonneg (gap_pos ih)))

end ExactCert10.Thermal
