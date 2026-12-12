-- SPDX-License-Identifier: Apache-2.0
import QuantizationRotationCodebookCore

/-!
# Crack growth, machining, thermal cycles and mechanical response

Positive lengths, temperature differences and magnitudes are measured
in fixed units. Ratios are compared by clearing positive denominators.
The statements with no sign conditions are polynomial identities.
-/

namespace ExactCert10.Mechanics

open PExpr Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-! ## Griffith energy balance and Irwin intensity

Write p for the circle constant in the chosen units, e for effective
modulus and g for surface energy per face. The energy release rate
is intensity squared divided by e. Geometry enters as a factor y².
-/

def load (s a : Int) := sq s*a

def intensitySq (y s p a : Int) := sq y*p*load s a

def toughnessSq (e g : Int) := 2*e*g

def reserve (e g y s p a : Int) := toughnessSq e g - intensitySq y s p a

def Critical (e g y s p a : Int) := reserve e g y s p a = 0

theorem griffith_irwin {e g y s p a : Int} :
    Critical e g y s p a ↔ toughnessSq e g = intensitySq y s p a :=
  isub_eq_zero_iff

theorem griffith_constant {e g y s p a t b : Int}
    (h : Critical e g y s p a) (k : Critical e g y t p b)
    (hy : y ≠ 0) (hp : p ≠ 0) : sq s*a = sq t*b := by
    have t0 := (griffith_irwin.mp h).symm.trans (griffith_irwin.mp k)
    unfold intensitySq at t0
    rw [imul_assoc, imul_assoc (sq y) p] at t0
    exact imul_cancel_ne_zero_af hp
      (imul_cancel_ne_zero_af (pos_ne (isq_pos_of_ne_zero_af hy)) t0)

theorem load_inverse_square (c s a : Int) :
    load (c*s) a = load s (sq c*a) :=
  poly_eq_of_norm (values [c, s, a])
    (var 0*var 1*(var 0*var 1)*var 2)
    (var 1*var 1*(var 0*var 0*var 2)) rfl

theorem stress_crack_exchange (y c s p a : Int) :
    intensitySq y (c*s) p a = intensitySq y s p (sq c*a) :=
  poly_eq_of_norm (values [y, c, s, p, a])
    (var 0*var 0*var 3*(var 1*var 2*(var 1*var 2)*var 4))
    (var 0*var 0*var 3*(var 2*var 2*(var 1*var 1*var 4))) rfl

theorem shape_stress_duality (c y s p a : Int) :
    intensitySq (c*y) s p a = intensitySq y (c*s) p a :=
  poly_eq_of_norm (values [c, y, s, p, a])
    (var 0*var 1*(var 0*var 1)*var 3*(var 2*var 2*var 4))
    (var 1*var 1*var 3*(var 0*var 2*(var 0*var 2)*var 4)) rfl

theorem mode_reversal (y s p a : Int) :
    intensitySq y (-s) p a = intensitySq y s p a :=
  poly_eq_of_norm (values [y, s, p, a])
    (var 0*var 0*var 2*(-var 1*(-var 1)*var 3))
    (var 0*var 0*var 2*(var 1*var 1*var 3)) rfl

theorem irwin_root (y s r : Int) :
    intensitySq y s (r*r) 1 = sq (y*s*r) :=
  poly_eq_of_norm (values [y, s, r])
    (var 0*var 0*(var 2*var 2)*(var 1*var 1*1))
    (var 0*var 1*var 2*(var 0*var 1*var 2)) rfl

theorem irwin_root_scaled (y s p a : Int) :
    intensitySq y s p a = sq (y*s)*(p*a) :=
  poly_eq_of_norm (values [y, s, p, a])
    (var 0*var 0*var 2*(var 1*var 1*var 3))
    (var 0*var 1*(var 0*var 1)*(var 2*var 3)) rfl

theorem crack_increment (y s p a h : Int) :
    intensitySq y s p (a + h) - intensitySq y s p a = sq (y*s)*p*h :=
  poly_eq_of_norm (values [y, s, p, a, h])
    (var 0*var 0*var 2*(var 1*var 1*(var 3 + var 4)) - (var 0*var 0*var 2*(var 1*var 1*var 3)))
    (var 0*var 1*(var 0*var 1)*var 2*var 4) rfl

theorem intensity_interaction (y s t p a : Int) :
    intensitySq y (s + t) p a - intensitySq y s p a - intensitySq y t p a = 2*sq y*p*a*s*t :=
  poly_eq_of_norm (values [y, s, t, p, a])
    (var 0*var 0*var 3*((var 1 + var 2)*(var 1 + var 2)*var 4) - (var 0*var 0*var 3*(var 1*var 1*var 4))
      - (var 0*var 0*var 3*(var 2*var 2*var 4)))
    (2*(var 0*var 0)*var 3*var 4*var 1*var 2) rfl

theorem fully_reversed_range (y s p a : Int) :
    intensitySq y (s - (-s)) p a = 4*intensitySq y s p a :=
  poly_eq_of_norm (values [y, s, p, a])
    (var 0*var 0*var 2*((var 1 - (-var 1))*(var 1 - (-var 1))*var 3))
    (4*(var 0*var 0*var 2*(var 1*var 1*var 3))) rfl

theorem residual_load_shift (e g y s t p a : Int) :
    reserve e g y (s + t) p a - reserve e g y s p a = -(sq y)*p*a*t*(2*s + t) :=
  poly_eq_of_norm (values [e, g, y, s, t, p, a])
    (2*var 0*var 1 - (var 2*var 2*var 5*((var 3 + var 4)*(var 3 + var 4)*var 6)) - (2*var 0*var 1 - (var
      2*var 2*var 5*(var 3*var 3*var 6))))
    (-(var 2*var 2)*var 5*var 6*var 4*(2*var 3 + var 4)) rfl

theorem reserve_split (e g y s p a b : Int) :
    reserve e g y s p (a + b) = reserve e g y s p a - intensitySq y s p b :=
  poly_eq_of_norm (values [e, g, y, s, p, a, b])
    (2*var 0*var 1 - (var 2*var 2*var 4*(var 3*var 3*(var 5 + var 6))))
    (2*var 0*var 1 - (var 2*var 2*var 4*(var 3*var 3*var 5)) - (var 2*var 2*var 4*(var 3*var 3*var 6))) rfl

theorem critical_scale (e c g y s p a : Int) :
    reserve e (sq c*g) y (c*s) p a = sq c*reserve e g y s p a :=
  poly_eq_of_norm (values [e, c, g, y, s, p, a])
    (2*var 0*(var 1*var 1*var 2) - (var 3*var 3*var 5*(var 1*var 4*(var 1*var 4)*var 6)))
    (var 1*var 1*(2*var 0*var 2 - (var 3*var 3*var 5*(var 4*var 4*var 6)))) rfl

theorem plane_strain_correction (e g y s p a v : Int) :
    reserve e g y s p a - reserve e g y s ((1 - sq v)*p) a = -(sq v)*intensitySq y s p a :=
  poly_eq_of_norm (values [e, g, y, s, p, a, v])
    (2*var 0*var 1 - (var 2*var 2*var 4*(var 3*var 3*var 5)) - (2*var 0*var 1 - (var 2*var 2*((1 - (var
      6*var 6))*var 4)*(var 3*var 3*var 5))))
    (-(var 6*var 6)*(var 2*var 2*var 4*(var 3*var 3*var 5))) rfl

theorem mixed_mode_energy (u v : Int) :
    sq (u + v) + sq (u - v) = 2*(sq u + sq v) :=
  poly_eq_of_norm (values [u, v])
    ((var 0 + var 1)*(var 0 + var 1) + ((var 0 - var 1)*(var 0 - var 1)))
    (2*(var 0*var 0 + (var 1*var 1))) rfl

theorem mode_rotation (c u d v : Int) :
    sq (c*u - (d*v)) + sq (d*u + (c*v)) = (sq c + sq d)*(sq u + sq v) :=
  poly_eq_of_norm (values [c, u, d, v])
    ((var 0*var 1 - (var 2*var 3))*(var 0*var 1 - (var 2*var 3)) + ((var 2*var 1 + (var 0*var 3))*(var
      2*var 1 + (var 0*var 3))))
    ((var 0*var 0 + (var 2*var 2))*(var 1*var 1 + (var 3*var 3))) rfl

theorem energy_window (e g h y s p a b : Int) :
    reserve e (g + h) y s p (a + b) - reserve e g y s p a = 2*e*h - intensitySq y s p b :=
  poly_eq_of_norm (values [e, g, h, y, s, p, a, b])
    (2*var 0*(var 1 + var 2) - (var 3*var 3*var 5*(var 4*var 4*(var 6 + var 7))) - (2*var 0*var 1 - (var
      3*var 3*var 5*(var 4*var 4*var 6))))
    (2*var 0*var 2 - (var 3*var 3*var 5*(var 4*var 4*var 7))) rfl

theorem energy_threshold {e g : Int} (he : 0 < e) (hg : 0 < g) :
    0 < toughnessSq e g := by
  exact imul_pos_af (imul_pos_af (by decide) he) hg

theorem irwin_positive {y s p a : Int} (hy : 0 < y) (hp : 0 < p) (hs : 0 < s) (ha : 0 < a) :
    0 < intensitySq y s p a := by
  exact imul_pos_af (imul_pos_af (imul_pos_af hy hy) hp) (imul_pos_af (imul_pos_af hs hs) ha)

theorem irwin_crack_strict {y s p a b : Int} (hy : 0 < y) (hp : 0 < p) (hs : 0 < s) (hab : a < b) :
    intensitySq y s p a < intensitySq y s p b := by
  apply lt_of_gap
  have e : intensitySq y s p b - intensitySq y s p a = sq y*p*sq s*(b - a) :=
    poly_eq_of_norm (values [y, s, p, b, a])
      (var 0*var 0*var 2*(var 1*var 1*var 3) - (var 0*var 0*var 2*(var 1*var 1*var 4)))
      (var 0*var 0*var 2*(var 1*var 1)*(var 3 - var 4)) rfl
  rw [e]
  exact imul_pos_af (imul_pos_af (imul_pos_af (imul_pos_af hy hy) hp) (imul_pos_af hs hs)) (gap_pos hab)

theorem irwin_stress_strict {y s p a t : Int} (hy : 0 < y) (hp : 0 < p) (ha : 0 < a) (hst : s < t)
    (ht : 0 < t) (hs : 0 < s) :
    intensitySq y s p a < intensitySq y t p a := by
  apply lt_of_gap
  have e : intensitySq y t p a - intensitySq y s p a = sq y*p*a*(t - s)*(t + s) :=
    poly_eq_of_norm (values [y, t, p, a, s])
      (var 0*var 0*var 2*(var 1*var 1*var 3) - (var 0*var 0*var 2*(var 4*var 4*var 3)))
      (var 0*var 0*var 2*var 3*(var 1 - var 4)*(var 1 + var 4)) rfl
  rw [e]
  exact imul_pos_af (imul_pos_af (imul_pos_af (imul_pos_af (imul_pos_af hy hy) hp) ha) (gap_pos hst))
    (ilt_add_pos_nonneg ht (pos_nonneg hs))

theorem irwin_shape_strict {y s p a z : Int} (hyz : y < z) (hz : 0 < z) (hy : 0 < y) (hp : 0 < p)
    (hs : 0 < s) (ha : 0 < a) :
    intensitySq y s p a < intensitySq z s p a := by
  apply lt_of_gap
  have e : intensitySq z s p a - intensitySq y s p a = (z - y)*(z + y)*p*sq s*a :=
    poly_eq_of_norm (values [z, s, p, a, y])
      (var 0*var 0*var 2*(var 1*var 1*var 3) - (var 4*var 4*var 2*(var 1*var 1*var 3)))
      ((var 0 - var 4)*(var 0 + var 4)*var 2*(var 1*var 1)*var 3) rfl
  rw [e]
  exact imul_pos_af (imul_pos_af (imul_pos_af (imul_pos_af (gap_pos hyz) (ilt_add_pos_nonneg hz (pos_nonneg
    hy))) hp) (imul_pos_af hs hs)) ha

theorem toughening_gain {e g y s p a h : Int} (he : 0 < e) (hgh : g < h) :
    reserve e g y s p a < reserve e h y s p a := by
  apply lt_of_gap
  have e : reserve e h y s p a - reserve e g y s p a = 2*e*(h - g) :=
    poly_eq_of_norm (values [e, h, y, s, p, a, g])
      (2*var 0*var 1 - (var 2*var 2*var 4*(var 3*var 3*var 5)) - (2*var 0*var 6 - (var 2*var 2*var 4*(var
        3*var 3*var 5))))
      (2*var 0*(var 1 - var 6)) rfl
  rw [e]
  exact imul_pos_af (imul_pos_af (by decide) he) (gap_pos hgh)

theorem stiffness_gain {e g y s p a f : Int} (hef : e < f) (hg : 0 < g) :
    reserve e g y s p a < reserve f g y s p a := by
  apply lt_of_gap
  have e : reserve f g y s p a - reserve e g y s p a = 2*(f - e)*g :=
    poly_eq_of_norm (values [f, g, y, s, p, a, e])
      (2*var 0*var 1 - (var 2*var 2*var 4*(var 3*var 3*var 5)) - (2*var 6*var 1 - (var 2*var 2*var 4*(var
        3*var 3*var 5))))
      (2*(var 0 - var 6)*var 1) rfl
  rw [e]
  exact imul_pos_af (imul_pos_af (by decide) (gap_pos hef)) hg

theorem critical_transfer {e g y s p a t b : Int} (h : Critical e g y s p a)
    (k : load s a = load t b) : Critical e g y t p b := by
  apply griffith_irwin.mpr
  rw [griffith_irwin.mp h]
  unfold intensitySq
  rw [k]

theorem critical_rescale {e g y s p a : Int} (c : Int) :
    Critical e g y (c*s) p a ↔ Critical e g y s p (sq c*a) := by
  unfold Critical reserve
  rw [stress_crack_exchange]

theorem critical_unique_length {e g y s p a b : Int}
    (h : Critical e g y s p a) (k : Critical e g y s p b)
    (hy : y ≠ 0) (hp : p ≠ 0) (hs : s ≠ 0) : a = b :=
  imul_cancel_ne_zero_af (pos_ne (isq_pos_of_ne_zero_af hs)) (griffith_constant h k hy hp)

theorem subcritical_shorter {e g y s p a b : Int}
    (h : Critical e g y s p b) (hy : 0 < y) (hp : 0 < p)
    (hs : 0 < s) (hab : a < b) : 0 < reserve e g y s p a := by
  unfold reserve
  rw [griffith_irwin.mp h]
  exact gap_pos (irwin_crack_strict hy hp hs hab)

theorem longer_exceeds_threshold {e g y s p a b : Int}
    (h : Critical e g y s p a) (hy : 0 < y) (hp : 0 < p)
    (hs : 0 < s) (hab : a < b) : toughnessSq e g < intensitySq y s p b := by
  rw [griffith_irwin.mp h]
  exact irwin_crack_strict hy hp hs hab

/-! ## Paris law under a prescribed intensity range

A block of cycles holds the range fixed. The stress ratio has numerator
l and denominator h. The power is defined recursively for any natural
Paris exponent, including the constant-rate case.
-/

def power (x : Int) : Nat → Int
  | 0 => 1
  | n+1 => x * power x n

def paris (c l h : Int) (n : Nat) := c * power (h-l) n

def block (a cycles c l h : Int) (n : Nat) := a + cycles * paris c l h n

theorem power_product (x y : Int) (n : Nat) :
    power (x*y) n = power x n * power y n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [power, ih, power.eq_2 x, power.eq_2 y, imul_four_swap]

theorem power_positive {x : Int} (hx : 0 < x) (n : Nat) : 0 < power x n := by
  induction n with
  | zero => exact (by decide : (0 : Int) < 1)
  | succ n ih => exact imul_pos_af hx ih

theorem power_rises {x y : Int} (hx : 0 < x) (h : x < y) (n : Nat) :
    power x (n+1) < power y (n+1) := by
  induction n with
  | zero =>
    rw [power, power, power, power, imul_one, imul_one]
    exact h
  | succ n ih =>
    have hy : 0 < y := by
      have e : x + (y-x) = y := poly_eq_of_norm (values [x, y])
          (var 0 + (var 1 - var 0))
          (var 1) rfl
      exact e ▸ ilt_add_pos_nonneg hx (pos_nonneg (gap_pos h))
    apply lt_of_gap
    rw [power.eq_2 x (n+1), power.eq_2 y (n+1)]
    have split (u v : Int) : y*v - x*u = y*(v-u)+(y-x)*u :=
      poly_eq_of_norm (values [y, v, x, u])
          (var 0*var 1 - (var 2*var 3))
          (var 0*(var 1 - var 3) + ((var 0 - var 2)*var 3)) rfl
    rw [split]
    exact ilt_add_pos_nonneg (imul_pos_af hy (gap_pos ih))
      (pos_nonneg (imul_pos_af (gap_pos h) (power_positive hx _)))

theorem stress_ratio_bounds {l h : Int} (hl : 0 ≤ l) (hr : l < h) :
    0 < h ∧ 0 ≤ l ∧ 0 < h-l := by
  have e : l+(h-l) = h := poly_eq_of_norm (values [l, h])
    (var 0 + (var 1 - var 0))
    (var 1) rfl
  exact ⟨e ▸ ilt_add_nonneg_pos hl (gap_pos hr), hl, gap_pos hr⟩

theorem stress_ratio_fraction {l h r d : Int} (hh : 0 < h) (hd : 0 < d)
    (hl : 0 ≤ l) (hr : l < h) (eq : h*r = d*l) : 0 ≤ r ∧ r < d := by
  have hu := scale_lt hd hr
  rw [← eq, imul_comm d h] at hu
  have e : 0 ≤ h*r := eq.symm ▸ imul_nonneg_af (pos_nonneg hd) hl
  refine ⟨?_, unscale_lt hh hu⟩
  rcases ile_total 0 r with g|g
  · exact g
  · have v := imul_le_left (pos_nonneg hh) g
    rw [imul_zero] at v
    have k := imul_cancel_ne_zero_af (pos_ne hh)
      ((ile_antisymm v e).trans (imul_zero h).symm)
    rw [k]
    exact ile_refl_af _

theorem paris_growth {c l h : Int} (hc : 0 < c) (hr : l < h) (n : Nat) :
    0 < paris c l h n := imul_pos_af hc (power_positive (gap_pos hr) n)

theorem paris_closure (c k : Int) (n : Nat) : paris c k k (n+1) = 0 := by
  unfold paris
  rw [isub_self, power, izero_mul, imul_zero]

theorem paris_peak_monotone {c l h k : Int} (hc : 0 < c) (hl : l < h) (hk : h < k)
    (n : Nat) : paris c l h (n+1) < paris c l k (n+1) := by
  apply scale_lt hc
  apply power_rises (gap_pos hl)
  apply lt_of_gap
  rw [show k-l-(h-l) = k-h from poly_eq_of_norm (values [k, l, h])
    (var 0 - var 1 - (var 2 - var 1))
    (var 0 - var 2) rfl]
  exact gap_pos hk

theorem paris_offset (c l h t : Int) (n : Nat) :
    paris c (l+t) (h+t) n = paris c l h n := by
  unfold paris
  rw [show h+t-(l+t) = h-l from poly_eq_of_norm (values [h, t, l])
    (var 0 + var 1 - (var 2 + var 1))
    (var 0 - var 2) rfl]

theorem paris_homogeneous (c l h s : Int) (n : Nat) :
    paris c (s*l) (s*h) n = power s n * paris c l h n := by
  unfold paris
  rw [← imul_sub, power_product, ← imul_assoc, imul_comm c, imul_assoc]

theorem paris_ratio_cleared {l h r d : Int} (he : d*l = r*h) (c : Int) (n : Nat) :
    power d n * paris c l h n = c * power ((d-r)*h) n := by
  have hr : d*(h-l) = (d-r)*h := by rw [imul_sub, he, isub_mul]
  rw [← paris_homogeneous]
  unfold paris
  rw [← imul_sub, hr]

theorem paris_square (c l h : Int) : paris c l h 2 = c*sq (h-l) := by
  unfold paris sq
  rw [power, power, power, imul_one]

theorem paris_cubic (c l h : Int) : paris c l h 3 = paris c l h 2*(h-l) := by
  unfold paris
  rw [power.eq_2 _ 2, imul_comm (h-l), imul_assoc]

theorem block_add (a u v c l h : Int) (n : Nat) :
    block a (u+v) c l h n = block (block a u c l h n) v c l h n := by
  unfold block
  rw [iadd_mul, iadd_assoc]

theorem block_growth {u c l h : Int} (hu : 0 < u) (hc : 0 < c)
    (hr : l < h) (a : Int) (n : Nat) : a < block a u c l h n := by
  apply lt_of_gap
  unfold block
  rw [show ∀ x : Int, a+x-a = x from fun x => poly_eq_of_norm (values [a, x])
    (var 0 + var 1 - var 0)
    (var 1) rfl]
  exact imul_pos_af hu (paris_growth hc hr _)

theorem spectrum_order (a u v c l h i j : Int) (n m : Nat) :
    block (block a u c l h n) v c i j m = block (block a v c i j m) u c l h n := by
  unfold block
  rw [iadd_assoc, iadd_assoc, iadd_comm (u * paris c l h n)]

theorem range_fraction (h l k i : Int) :
    (h - l)*k - ((k - i)*h) = i*h - (l*k) :=
  poly_eq_of_norm (values [h, l, k, i])
    ((var 0 - var 1)*var 2 - ((var 2 - var 3)*var 0))
    (var 3*var 0 - (var 1*var 2)) rfl

theorem range_square (h l : Int) :
    sq (h - l) = sq h + sq l - (2*h*l) :=
  poly_eq_of_norm (values [h, l])
    ((var 0 - var 1)*(var 0 - var 1))
    (var 0*var 0 + (var 1*var 1) - (2*var 0*var 1)) rfl

theorem paris_cycle_interaction (c h l : Int) :
    c*sq (h - l) + (c*sq (h + l)) = 2*c*(sq h + sq l) :=
  poly_eq_of_norm (values [c, h, l])
    (var 0*((var 1 - var 2)*(var 1 - var 2)) + (var 0*((var 1 + var 2)*(var 1 + var 2))))
    (2*var 0*(var 1*var 1 + (var 2*var 2))) rfl

theorem range_cubic_deviation (c h l : Int) :
    c*sq (h - l)*(h - l) - (c*sq h*h) = -c*l*(3*sq h - (3*h*l) + sq l) :=
  poly_eq_of_norm (values [c, h, l])
    (var 0*((var 1 - var 2)*(var 1 - var 2))*(var 1 - var 2) - (var 0*(var 1*var 1)*var 1))
    (-var 0*var 2*(3*(var 1*var 1) - (3*var 1*var 2) + (var 2*var 2))) rfl

theorem two_level_spectrum (c x y : Int) :
    2*(c*sq x + (c*sq y)) - (c*sq (x + y)) = c*sq (x - y) :=
  poly_eq_of_norm (values [c, x, y])
    (2*(var 0*(var 1*var 1) + (var 0*(var 2*var 2))) - (var 0*((var 1 + var 2)*(var 1 + var 2))))
    (var 0*((var 1 - var 2)*(var 1 - var 2))) rfl

theorem spectrum_convexity (x y : Int) :
    sq (x + y) ≤ 2*(sq x + sq y) := by
  apply ile_of_sub_nonneg
  have e : 2*(sq x + sq y) - sq (x + y) = sq (x - y) :=
    poly_eq_of_norm (values [x, y])
      (2*(var 0*var 0 + (var 1*var 1)) - ((var 0 + var 1)*(var 0 + var 1)))
      ((var 0 - var 1)*(var 0 - var 1)) rfl
  rw [e]
  exact isq_nonneg_af _

theorem ratio_effect {c h i l : Int} (hc : 0 < c) (hli : l < i) (hlh : l < h) (hih : i < h) :
    c*sq (h - i) < c*sq (h - l) := by
  apply lt_of_gap
  have e : c*sq (h - l) - (c*sq (h - i)) = c*(i - l)*(h - l + (h - i)) :=
    poly_eq_of_norm (values [c, h, l, i])
      (var 0*((var 1 - var 2)*(var 1 - var 2)) - (var 0*((var 1 - var 3)*(var 1 - var 3))))
      (var 0*(var 3 - var 2)*(var 1 - var 2 + (var 1 - var 3))) rfl
  rw [e]
  exact imul_pos_af (imul_pos_af hc (gap_pos hli)) (ilt_add_pos_nonneg (gap_pos hlh) (pos_nonneg (gap_pos
    hih)))

/-! ## Regenerative cutting

For real receptance g/d the neutral depth has numerator d and
denominator −2kg. The signed margin is d times the real characteristic
factor. The last results specialize it to a damped single mode.
-/

def limitDen (k g : Int) := -(2*k*g)

def margin (d k g b : Int) := d + (2*k*g*b)

def dynamic (s m w : Int) := s - (m*sq w)

def receptanceDen (s m w c : Int) := sq (dynamic s m w) + sq (c*w)

theorem depth_intercept (d k g : Int) :
    margin d k g 0 = d :=
  poly_eq_of_norm (values [d, k, g])
    (var 0 + (2*var 1*var 2*0))
    (var 0) rfl

theorem phase_quadrature (d k b : Int) :
    margin d k 0 b = d :=
  poly_eq_of_norm (values [d, k, b])
    (var 0 + (2*var 1*0*var 2))
    (var 0) rfl

theorem margin_affine (d k g b : Int) :
    margin d k g b = d - (limitDen k g*b) :=
  poly_eq_of_norm (values [d, k, g, b])
    (var 0 + (2*var 1*var 2*var 3))
    (var 0 - (-(2*var 1*var 2)*var 3)) rfl

theorem depth_secant (d k g u v : Int) :
    margin d k g u - margin d k g v = limitDen k g*(v - u) :=
  poly_eq_of_norm (values [d, k, g, u, v])
    (var 0 + (2*var 1*var 2*var 3) - (var 0 + (2*var 1*var 2*var 4)))
    (-(2*var 1*var 2)*(var 4 - var 3)) rfl

theorem cut_specific_force (d k g b j : Int) :
    margin d k g b - margin d j g b = 2*g*b*(k - j) :=
  poly_eq_of_norm (values [d, k, g, b, j])
    (var 0 + (2*var 1*var 2*var 3) - (var 0 + (2*var 4*var 2*var 3)))
    (2*var 2*var 3*(var 1 - var 4)) rfl

theorem receptance_feedback (d k g h b : Int) :
    margin d k (g + h) b = margin d k g b + (2*k*h*b) :=
  poly_eq_of_norm (values [d, k, g, h, b])
    (var 0 + (2*var 1*(var 2 + var 3)*var 4))
    (var 0 + (2*var 1*var 2*var 4) + (2*var 1*var 3*var 4)) rfl

theorem dual_engagement (d k g b u : Int) :
    margin d k g (b + u) = margin (margin d k g b) k g u :=
  poly_eq_of_norm (values [d, k, g, b, u])
    (var 0 + (2*var 1*var 2*(var 3 + var 4)))
    (var 0 + (2*var 1*var 2*var 3) + (2*var 1*var 2*var 4)) rfl

theorem gain_compensation (d r k g b : Int) :
    margin d (r*k) g b = margin d k g (r*b) :=
  poly_eq_of_norm (values [d, r, k, g, b])
    (var 0 + (2*(var 1*var 2)*var 3*var 4))
    (var 0 + (2*var 2*var 3*(var 1*var 4))) rfl

theorem clear_receptance (r d k g b : Int) :
    margin (r*d) k (r*g) b = r*margin d k g b :=
  poly_eq_of_norm (values [r, d, k, g, b])
    (var 0*var 1 + (2*var 2*(var 0*var 3)*var 4))
    (var 0*(var 1 + (2*var 2*var 3*var 4))) rfl

theorem depth_envelope (d k h e g : Int) :
    d*limitDen k h - (e*limitDen k g) = 2*k*(e*g - (d*h)) :=
  poly_eq_of_norm (values [d, k, h, e, g])
    (var 0*(-(2*var 1*var 2)) - (var 3*(-(2*var 1*var 4))))
    (2*var 1*(var 3*var 4 - (var 0*var 2))) rfl

theorem forced_mode_detuning (s m w v : Int) :
    dynamic s m w - dynamic s m v = m*(v - w)*(v + w) :=
  poly_eq_of_norm (values [s, m, w, v])
    (var 0 - (var 1*(var 2*var 2)) - (var 0 - (var 1*(var 3*var 3))))
    (var 1*(var 3 - var 2)*(var 3 + var 2)) rfl

theorem mode_sign_flip (m w s : Int) :
    dynamic (2*m*sq w - s) m w = -(dynamic s m w) :=
  poly_eq_of_norm (values [m, w, s])
    (2*var 0*(var 1*var 1) - var 2 - (var 0*(var 1*var 1)))
    (-(var 2 - (var 0*(var 1*var 1)))) rfl

theorem receptance_even (s m w c : Int) :
    receptanceDen s m (-w) c = receptanceDen s m w c :=
  poly_eq_of_norm (values [s, m, w, c])
    ((var 0 - (var 1*(-var 2*(-var 2))))*(var 0 - (var 1*(-var 2*(-var 2)))) + (var 3*(-var 2)*(var
      3*(-var 2))))
    ((var 0 - (var 1*(var 2*var 2)))*(var 0 - (var 1*(var 2*var 2))) + (var 3*var 2*(var 3*var 2))) rfl

theorem inverse_complex_norm (s m w c : Int) :
    sq (dynamic s m w) + sq (-(c*w)) = receptanceDen s m w c :=
  poly_eq_of_norm (values [s, m, w, c])
    ((var 0 - (var 1*(var 2*var 2)))*(var 0 - (var 1*(var 2*var 2))) + (-(var 3*var 2)*(-(var 3*var
      2))))
    ((var 0 - (var 1*(var 2*var 2)))*(var 0 - (var 1*(var 2*var 2))) + (var 3*var 2*(var 3*var 2))) rfl

theorem damping_shift (s m w c t : Int) :
    receptanceDen s m w (c + t) - receptanceDen s m w c = sq w*t*(2*c + t) :=
  poly_eq_of_norm (values [s, m, w, c, t])
    ((var 0 - (var 1*(var 2*var 2)))*(var 0 - (var 1*(var 2*var 2))) + ((var 3 + var 4)*var 2*((var 3 +
      var 4)*var 2)) - ((var 0 - (var 1*(var 2*var 2)))*(var 0 - (var 1*(var 2*var 2))) + (var 3*var
      2*(var 3*var 2))))
    (var 2*var 2*var 4*(2*var 3 + var 4)) rfl

theorem chatter_complete_square (s m w c k b : Int) :
    margin (receptanceDen s m w c) k (dynamic s m w) b = sq (dynamic s m w + (k*b)) + sq (c*w) - sq
      (k*b) :=
  poly_eq_of_norm (values [s, m, w, c, k, b])
    ((var 0 - (var 1*(var 2*var 2)))*(var 0 - (var 1*(var 2*var 2))) + (var 3*var 2*(var 3*var 2)) +
      (2*var 4*(var 0 - (var 1*(var 2*var 2)))*var 5))
    ((var 0 - (var 1*(var 2*var 2)) + (var 4*var 5))*(var 0 - (var 1*(var 2*var 2)) + (var 4*var 5)) +
      (var 3*var 2*(var 3*var 2)) - (var 4*var 5*(var 4*var 5))) rfl

theorem lobe_reflection (g z k b : Int) :
    sq g + sq z + (2*k*g*b) = sq (-2*k*b - g) + sq z + (2*k*(-2*k*b - g)*b) :=
  poly_eq_of_norm (values [g, z, k, b])
    (var 0*var 0 + (var 1*var 1) + (2*var 2*var 0*var 3))
    ((-2*var 2*var 3 - var 0)*(-2*var 2*var 3 - var 0) + (var 1*var 1) + (2*var 2*(-2*var 2*var 3 - var
      0)*var 3)) rfl

theorem negative_real_limit {k g : Int} (hk : 0 < k) (hg : g < 0) :
    0 < limitDen k g := by
  apply lt_of_gap
  have e : limitDen k g - 0 = 2*k*(0 - g) :=
    poly_eq_of_norm (values [k, g])
      (-(2*var 0*var 1) - 0)
      (2*var 0*(0 - var 1)) rfl
  rw [e]
  exact imul_pos_af (imul_pos_af (by decide) hk) (gap_pos hg)

theorem compliance_above_resonance {s m w : Int} (hsmw : s < m*sq w) :
    dynamic s m w < 0 := by
  apply lt_of_gap
  have e : 0 - dynamic s m w = m*sq w - s :=
    poly_eq_of_norm (values [s, m, w])
      (0 - (var 0 - (var 1*(var 2*var 2))))
      (var 1*(var 2*var 2) - var 0) rfl
  rw [e]
  exact gap_pos hsmw

theorem depth_penalty {d k g v u : Int} (hk : 0 < k) (hg : g < 0) (huv : u < v) :
    margin d k g v < margin d k g u := by
  apply lt_of_gap
  have e : margin d k g u - margin d k g v = 2*k*(0 - g)*(v - u) :=
    poly_eq_of_norm (values [d, k, g, u, v])
      (var 0 + (2*var 1*var 2*var 3) - (var 0 + (2*var 1*var 2*var 4)))
      (2*var 1*(0 - var 2)*(var 4 - var 3)) rfl
  rw [e]
  exact imul_pos_af (imul_pos_af (imul_pos_af (by decide) hk) (gap_pos hg)) (gap_pos huv)

theorem damping_improves_margin {s m w c k b t : Int} (hw : 0 < w) (hct : c < t) (ht : 0 < t) (hc :
    0 < c) :
    margin (receptanceDen s m w c) k (dynamic s m w) b < margin (receptanceDen s m w t) k (dynamic s m
      w) b := by
  apply lt_of_gap
  have e : margin (receptanceDen s m w t) k (dynamic s m w) b - margin (receptanceDen s m w c) k (dynamic s m
      w) b = sq w*(t - c)*(t + c) :=
    poly_eq_of_norm (values [s, m, w, t, k, b, c])
      ((var 0 - (var 1*(var 2*var 2)))*(var 0 - (var 1*(var 2*var 2))) + (var 3*var 2*(var 3*var 2)) +
        (2*var 4*(var 0 - (var 1*(var 2*var 2)))*var 5) - ((var 0 - (var 1*(var 2*var 2)))*(var 0 -
        (var 1*(var 2*var 2))) + (var 6*var 2*(var 6*var 2)) + (2*var 4*(var 0 - (var 1*(var 2*var
        2)))*var 5)))
      (var 2*var 2*(var 3 - var 6)*(var 3 + var 6)) rfl
  rw [e]
  exact imul_pos_af (imul_pos_af (imul_pos_af hw hw) (gap_pos hct)) (ilt_add_pos_nonneg ht (pos_nonneg hc))

theorem deeper_lobe {d k h g : Int} (hd : 0 < d) (hk : 0 < k) (hgh : g < h) :
    d*limitDen k h < d*limitDen k g := by
  apply lt_of_gap
  have e : d*limitDen k g - (d*limitDen k h) = 2*d*k*(h - g) :=
    poly_eq_of_norm (values [d, k, g, h])
      (var 0*(-(2*var 1*var 2)) - (var 0*(-(2*var 1*var 3))))
      (2*var 0*var 1*(var 3 - var 2)) rfl
  rw [e]
  exact imul_pos_af (imul_pos_af (imul_pos_af (by decide) hd) hk) (gap_pos hgh)

theorem harder_cut {d j g k : Int} (hd : 0 < d) (hjk : j < k) (hg : g < 0) :
    d*limitDen j g < d*limitDen k g := by
  apply lt_of_gap
  have e : d*limitDen k g - (d*limitDen j g) = 2*d*(k - j)*(0 - g) :=
    poly_eq_of_norm (values [d, k, g, j])
      (var 0*(-(2*var 1*var 2)) - (var 0*(-(2*var 3*var 2))))
      (2*var 0*(var 1 - var 3)*(0 - var 2)) rfl
  rw [e]
  exact imul_pos_af (imul_pos_af (imul_pos_af (by decide) hd) (gap_pos hjk)) (gap_pos hg)

theorem receptance_floor (c w s m : Int) :
    sq (c*w) ≤ receptanceDen s m w c := by
  apply ile_of_sub_nonneg
  have e : receptanceDen s m w c - sq (c*w) = sq (dynamic s m w) :=
    poly_eq_of_norm (values [s, m, w, c])
      ((var 0 - (var 1*(var 2*var 2)))*(var 0 - (var 1*(var 2*var 2))) + (var 3*var 2*(var 3*var 2)) -
        (var 3*var 2*(var 3*var 2)))
      ((var 0 - (var 1*(var 2*var 2)))*(var 0 - (var 1*(var 2*var 2)))) rfl
  rw [e]
  exact isq_nonneg_af _

theorem absolute_lobe_floor (z g : Int) :
    2*z*g ≤ sq g + sq z := by
  apply ile_of_sub_nonneg
  have e : sq g + sq z - (2*z*g) = sq (g - z) :=
    poly_eq_of_norm (values [g, z])
      (var 0*var 0 + (var 1*var 1) - (2*var 1*var 0))
      ((var 0 - var 1)*(var 0 - var 1)) rfl
  rw [e]
  exact isq_nonneg_af _

theorem neutral_depth {d k g b : Int} :
    margin d k g b = 0 ↔ d = limitDen k g*b := by
  rw [margin_affine]
  exact isub_eq_zero_iff

theorem nonnegative_real_safe {d k g b : Int} (hd : 0 < d) (hk : 0 ≤ k)
    (hg : 0 ≤ g) (hb : 0 ≤ b) : 0 < margin d k g b :=
  ilt_add_pos_nonneg hd (imul_nonneg_af (imul_nonneg_af (imul_nonneg_af (by decide) hk) hg) hb)

theorem chatter_requires_negative {d k g b : Int} (hd : 0 < d) (hk : 0 ≤ k)
    (hb : 0 ≤ b) (hm : margin d k g b ≤ 0) : g < 0 := by
  have h : ¬ 0 ≤ g := fun hg => exclude_le (nonnegative_real_safe hd hk hg hb) hm
  rcases ile_total g 0 with he|he
  · rcases (izdiff_le_iff_nonneg g 0).mp he with ⟨n, e⟩
    cases n with
    | zero =>
      rw [show Int.ofNat 0 = 0 from rfl, iadd_zero] at e
      exact False.elim (h (e.symm ▸ ile_refl_af 0))
    | succ n => exact (ilt_iff_exists_succ _ _).mpr ⟨n, e⟩
  · exact False.elim (h he)

/-- A positive rational neutral depth exists exactly on a negative
real branch. Its numerator and denominator need no common factors
removed. -/
theorem rational_boundary {d k g : Int} (hd : 0 < d) (hk : 0 < k) :
    (∃ n q : Int, 0 < n ∧ 0 < q ∧ margin (q*d) k g n = 0) ↔ g < 0 := by
  constructor
  · rintro ⟨n, q, hn, hq, he⟩
    exact chatter_requires_negative (imul_pos_af hq hd) (pos_nonneg hk)
      (pos_nonneg hn) (show margin (q*d) k g n ≤ 0 by rw [he]; exact ile_refl_af _)
  · intro hg
    exact ⟨d, limitDen k g, hd, negative_real_limit hk hg, neutral_depth.mpr rfl⟩

theorem unique_neutral_depth {d k g b a : Int} (hk : 0 < k) (hg : g < 0)
    (ha : margin d k g a = 0) (hb : margin d k g b = 0) : a = b :=
  imul_cancel_ne_zero_af (pos_ne (negative_real_limit hk hg))
    ((neutral_depth.mp ha).symm.trans (neutral_depth.mp hb))

theorem below_limit {d k g b a : Int} (hk : 0 < k) (hg : g < 0)
    (hb : margin d k g b = 0) (ha : a < b) : 0 < margin d k g a := by
  rw [← hb]
  exact depth_penalty hk hg ha

theorem above_limit {d k g b a : Int} (hk : 0 < k) (hg : g < 0)
    (hb : margin d k g b = 0) (ha : b < a) : margin d k g a < 0 := by
  rw [← hb]
  exact depth_penalty hk hg ha

theorem damped_den_positive {c w : Int} (hc : 0 < c) (hw : 0 < w) (s m : Int) :
    0 < receptanceDen s m w c :=
  ilt_add_nonneg_pos (isq_nonneg_af _) (isq_pos_of_ne_zero_af (pos_ne (imul_pos_af hc hw)))

theorem resonance_safe {c w : Int} (hc : 0 < c) (hw : 0 < w) (m k b : Int) :
    0 < margin (receptanceDen (m*sq w) m w c) k (dynamic (m*sq w) m w) b := by
  rw [show dynamic (m*sq w) m w = 0 from isub_self _, phase_quadrature]
  exact damped_den_positive hc hw _ _

/-! ## Thick-plate thermal cycle

Line input H = ηVI/v. In the fast-source peak law A = 2α and
B = eπκ, so that rise times B times squared radius equals A H.
The cooling magnitude is 2πκ times squared rise divided by H.
Constants such as π occur as parameters. No real exponentiation is
needed to check the algebra once the peak and cooling laws are given.
-/

def net (u v i : Int) := u*v*i

def radiusSq (y z : Int) := sq y + sq z

def peakDen (b y z : Int) := b*radiusSq y z

def isotherm (a b h t r : Int) := a*h - (b*t*sq r)

def coolNum (p k t : Int) := 2*p*k*sq t

def dwellNum (h l t : Int) := h*(t - l)

def dwellDen (p k l t : Int) := 2*p*k*l*t

theorem parallel_passes (u v i j : Int) :
    net u v i + net u v j = net u v (i + j) :=
  poly_eq_of_norm (values [u, v, i, j])
    (var 0*var 1*var 2 + (var 0*var 1*var 3))
    (var 0*var 1*(var 2 + var 3)) rfl

theorem power_speed_exchange (u v c i s : Int) :
    net u v (c*i)*s = net u v i*(c*s) :=
  poly_eq_of_norm (values [u, v, c, i, s])
    (var 0*var 1*(var 2*var 3)*var 4)
    (var 0*var 1*var 3*(var 2*var 4)) rfl

theorem voltage_current_compensation (u q v i : Int) :
    net u (q*v) i = net u v (q*i) :=
  poly_eq_of_norm (values [u, q, v, i])
    (var 0*(var 1*var 2)*var 3)
    (var 0*var 2*(var 1*var 3)) rfl

theorem preheat_shift (a b h t t0 d r : Int) :
    isotherm a b h (t - (t0 + d)) r = isotherm a b h (t - t0) r + (b*d*sq r) :=
  poly_eq_of_norm (values [a, b, h, t, t0, d, r])
    (var 0*var 2 - (var 1*(var 3 - (var 4 + var 5))*(var 6*var 6)))
    (var 0*var 2 - (var 1*(var 3 - var 4)*(var 6*var 6)) + (var 1*var 5*(var 6*var 6))) rfl

theorem isotherm_similarity (a b c h t r : Int) :
    isotherm a b (sq c*h) t (c*r) = sq c*isotherm a b h t r :=
  poly_eq_of_norm (values [a, b, c, h, t, r])
    (var 0*(var 2*var 2*var 3) - (var 1*var 4*(var 2*var 5*(var 2*var 5))))
    (var 2*var 2*(var 0*var 3 - (var 1*var 4*(var 5*var 5)))) rfl

theorem peak_inverse_square (b c y z : Int) :
    peakDen b (c*y) (c*z) = sq c*peakDen b y z :=
  poly_eq_of_norm (values [b, c, y, z])
    (var 0*(var 1*var 2*(var 1*var 2) + (var 1*var 3*(var 1*var 3))))
    (var 1*var 1*(var 0*(var 2*var 2 + (var 3*var 3)))) rfl

theorem peak_cross_section (b y z u : Int) :
    peakDen b y z - peakDen b u z = b*(y - u)*(y + u) :=
  poly_eq_of_norm (values [b, y, z, u])
    (var 0*(var 1*var 1 + (var 2*var 2)) - (var 0*(var 3*var 3 + (var 2*var 2))))
    (var 0*(var 1 - var 3)*(var 1 + var 3)) rfl

theorem radial_invariance (c y s z : Int) :
    radiusSq (c*y - (s*z)) (s*y + (c*z)) = (sq c + sq s)*radiusSq y z :=
  poly_eq_of_norm (values [c, y, s, z])
    ((var 0*var 1 - (var 2*var 3))*(var 0*var 1 - (var 2*var 3)) + ((var 2*var 1 + (var 0*var 3))*(var
      2*var 1 + (var 0*var 3))))
    ((var 0*var 0 + (var 2*var 2))*(var 1*var 1 + (var 3*var 3))) rfl

theorem fusion_offset (a b h t r w : Int) :
    isotherm a b h t (r + w) = isotherm a b h t r - (b*t*w*(2*r + w)) :=
  poly_eq_of_norm (values [a, b, h, t, r, w])
    (var 0*var 2 - (var 1*var 3*((var 4 + var 5)*(var 4 + var 5))))
    (var 0*var 2 - (var 1*var 3*(var 4*var 4)) - (var 1*var 3*var 5*(2*var 4 + var 5))) rfl

theorem annulus_balance (a b h t r u q : Int) :
    isotherm a b h t r - isotherm a b h u q = b*(u*sq q - (t*sq r)) :=
  poly_eq_of_norm (values [a, b, h, t, r, u, q])
    (var 0*var 2 - (var 1*var 3*(var 4*var 4)) - (var 0*var 2 - (var 1*var 5*(var 6*var 6))))
    (var 1*(var 5*(var 6*var 6) - (var 3*(var 4*var 4)))) rfl

theorem equal_peak_shift (a b h q t r : Int) :
    isotherm a b (h + q) t r - isotherm a b h t r = a*q :=
  poly_eq_of_norm (values [a, b, h, q, t, r])
    (var 0*(var 2 + var 3) - (var 1*var 4*(var 5*var 5)) - (var 0*var 2 - (var 1*var 4*(var 5*var 5))))
    (var 0*var 3) rfl

theorem heat_capacity_exchange (a c b h t r : Int) :
    isotherm a (c*b) (c*h) t r = c*isotherm a b h t r :=
  poly_eq_of_norm (values [a, c, b, h, t, r])
    (var 0*(var 1*var 3) - (var 1*var 2*var 4*(var 5*var 5)))
    (var 1*(var 0*var 3 - (var 2*var 4*(var 5*var 5)))) rfl

/-- If the thermal-cycle derivative has its stationary point at t,
the radial peak formula loses its diffusivity factor. -/
theorem peak_time_stationarity {y z x t : Int} (e : radiusSq y z = 4*x*t)
    (b : Int) : peakDen b y z = 2*x*(2*b*t) := by
  unfold peakDen
  rw [e]
  exact poly_eq_of_norm (values [b, x, t])
    (var 0*(4*var 1*var 2))
    (2*var 1*(2*var 0*var 2)) rfl

theorem cooling_quadratic (p k s t : Int) :
    coolNum p k (s*t) = sq s*coolNum p k t :=
  poly_eq_of_norm (values [p, k, s, t])
    (2*var 0*var 1*(var 2*var 3*(var 2*var 3)))
    (var 2*var 2*(2*var 0*var 1*(var 3*var 3))) rfl

theorem cooling_preheat_drop (p k t t0 d : Int) :
    coolNum p k (t - t0) - coolNum p k (t - (t0 + d)) = 2*p*k*d*(2*(t - t0) - d) :=
  poly_eq_of_norm (values [p, k, t, t0, d])
    (2*var 0*var 1*((var 2 - var 3)*(var 2 - var 3)) - (2*var 0*var 1*((var 2 - (var 3 + var 4))*(var 2
      - (var 3 + var 4)))))
    (2*var 0*var 1*var 4*(2*(var 2 - var 3) - var 4)) rfl

/-- Rate r at line input h and rate s at input qh are compared
at the same temperature rise and conductivity. -/
theorem cooling_inverse_input {p k t q h r s : Int} (hh : h ≠ 0)
    (hr : h*r = coolNum p k t) (hs : q*h*s = coolNum p k t) : r = q*s := by
  apply imul_cancel_ne_zero_af hh
  rw [← imul_assoc, imul_comm h q, hr, hs]

theorem cooling_speed {p k t h v u w i r : Int} (hr : h*r = coolNum p k t)
    (he : h*v = net u w i) : net u w i*r = v*coolNum p k t := by
  rw [← he, imul_comm h, imul_assoc, hr]

theorem cooling_peak_elimination (p k t b y z : Int) :
    coolNum p k t*sq (peakDen b y z) = 2*p*k*sq (t*peakDen b y z) :=
  poly_eq_of_norm (values [p, k, t, b, y, z])
    (2*var 0*var 1*(var 2*var 2)*(var 3*(var 4*var 4 + (var 5*var 5))*(var 3*(var 4*var 4 + (var 5*var
      5)))))
    (2*var 0*var 1*(var 2*(var 3*(var 4*var 4 + (var 5*var 5)))*(var 2*(var 3*(var 4*var 4 + (var 5*var
      5)))))) rfl

theorem dwell_add (h l m t : Int) :
    dwellNum h l m*t + (dwellNum h m t*l) = dwellNum h l t*m :=
  poly_eq_of_norm (values [h, l, m, t])
    (var 0*(var 2 - var 1)*var 3 + (var 0*(var 3 - var 2)*var 1))
    (var 0*(var 3 - var 1)*var 2) rfl

theorem dwell_from_rates {p k l t h r s : Int}
    (hr : h*r = coolNum p k l) (hs : h*s = coolNum p k t) :
    sq h*r*s = sq (dwellDen p k l t) := by
  change h*h*r*s = sq (2*p*k*l*t)
  rw [imul_assoc h h r, hr, imul_comm h, imul_assoc, hs]
  unfold coolNum
  exact poly_eq_of_norm (values [p, k, l, t])
    (2*var 0*var 1*(var 2*var 2)*(2*var 0*var 1*(var 3*var 3)))
    (2*var 0*var 1*var 2*var 3*(2*var 0*var 1*var 2*var 3)) rfl

theorem dwell_scale (h q l t p k : Int) :
    dwellNum h (q*l) (q*t)*q*dwellDen p k l t = dwellNum h l t*dwellDen p k (q*l) (q*t) :=
  poly_eq_of_norm (values [h, q, l, t, p, k])
    (var 0*(var 1*var 3 - (var 1*var 2))*var 1*(2*var 4*var 5*var 2*var 3))
    (var 0*(var 3 - var 2)*(2*var 4*var 5*(var 1*var 2)*(var 1*var 3))) rfl

theorem dwell_vs_hot_rate (h l t p k : Int) :
    dwellNum h l t*coolNum p k t - (h*(t - l)*dwellDen p k l t) = 2*p*k*t*h*sq (t - l) :=
  poly_eq_of_norm (values [h, l, t, p, k])
    (var 0*(var 2 - var 1)*(2*var 3*var 4*(var 2*var 2)) - (var 0*(var 2 - var 1)*(2*var 3*var 4*var
      1*var 2)))
    (2*var 3*var 4*var 2*var 0*((var 2 - var 1)*(var 2 - var 1))) rfl

theorem dwell_vs_cold_rate (h t l p k : Int) :
    h*(t - l)*dwellDen p k l t - (dwellNum h l t*coolNum p k l) = 2*p*k*l*h*sq (t - l) :=
  poly_eq_of_norm (values [h, t, l, p, k])
    (var 0*(var 1 - var 2)*(2*var 3*var 4*var 2*var 1) - (var 0*(var 1 - var 2)*(2*var 3*var 4*(var
      2*var 2))))
    (2*var 3*var 4*var 2*var 0*((var 1 - var 2)*(var 1 - var 2))) rfl

theorem arc_power {u v i : Int} (hu : 0 < u) (hv : 0 < v) (hi : 0 < i) :
    0 < net u v i := by
  exact imul_pos_af (imul_pos_af hu hv) hi

theorem slower_hotter {u v i s q : Int} (hu : 0 < u) (hv : 0 < v) (hi : 0 < i) (hsq : s < q) :
    net u v i*s < net u v i*q := by
  apply lt_of_gap
  have e : net u v i*q - (net u v i*s) = u*v*i*(q - s) :=
    poly_eq_of_norm (values [u, v, i, q, s])
      (var 0*var 1*var 2*var 3 - (var 0*var 1*var 2*var 4))
      (var 0*var 1*var 2*(var 3 - var 4)) rfl
  rw [e]
  exact imul_pos_af (imul_pos_af (imul_pos_af hu hv) hi) (gap_pos hsq)

theorem peak_radius_penalty {a h b y z u : Int} (ha : 0 < a) (hh : 0 < h) (hb : 0 < b) (hyu : y < u)
    (hu : 0 < u) (hy : 0 < y) :
    a*h*peakDen b y z < a*h*peakDen b u z := by
  apply lt_of_gap
  have e : a*h*peakDen b u z - (a*h*peakDen b y z) = a*h*b*(u - y)*(u + y) :=
    poly_eq_of_norm (values [a, h, b, u, z, y])
      (var 0*var 1*(var 2*(var 3*var 3 + (var 4*var 4))) - (var 0*var 1*(var 2*(var 5*var 5 + (var 4*var
        4)))))
      (var 0*var 1*var 2*(var 3 - var 5)*(var 3 + var 5)) rfl
  rw [e]
  exact imul_pos_af (imul_pos_af (imul_pos_af (imul_pos_af ha hh) hb) (gap_pos hyu)) (ilt_add_pos_nonneg hu
    (pos_nonneg hy))

theorem hotter_wider {a b h t r q : Int} (ha : 0 < a) (hhq : h < q) :
    isotherm a b h t r < isotherm a b q t r := by
  apply lt_of_gap
  have e : isotherm a b q t r - isotherm a b h t r = a*(q - h) :=
    poly_eq_of_norm (values [a, b, q, t, r, h])
      (var 0*var 2 - (var 1*var 3*(var 4*var 4)) - (var 0*var 5 - (var 1*var 3*(var 4*var 4))))
      (var 0*(var 2 - var 5)) rfl
  rw [e]
  exact imul_pos_af ha (gap_pos hhq)

theorem narrower_threshold {a b h u r t : Int} (hb : 0 < b) (htu : t < u) (hr : 0 < r) :
    isotherm a b h u r < isotherm a b h t r := by
  apply lt_of_gap
  have e : isotherm a b h t r - isotherm a b h u r = b*(u - t)*sq r :=
    poly_eq_of_norm (values [a, b, h, t, r, u])
      (var 0*var 2 - (var 1*var 3*(var 4*var 4)) - (var 0*var 2 - (var 1*var 5*(var 4*var 4))))
      (var 1*(var 5 - var 3)*(var 4*var 4)) rfl
  rw [e]
  exact imul_pos_af (imul_pos_af hb (gap_pos htu)) (imul_pos_af hr hr)

theorem outer_attenuation {a b h t q r : Int} (hb : 0 < b) (ht : 0 < t) (hrq : r < q) (hq : 0 < q)
    (hr : 0 < r) :
    isotherm a b h t q < isotherm a b h t r := by
  apply lt_of_gap
  have e : isotherm a b h t r - isotherm a b h t q = b*t*(q - r)*(q + r) :=
    poly_eq_of_norm (values [a, b, h, t, r, q])
      (var 0*var 2 - (var 1*var 3*(var 4*var 4)) - (var 0*var 2 - (var 1*var 3*(var 5*var 5))))
      (var 1*var 3*(var 5 - var 4)*(var 5 + var 4)) rfl
  rw [e]
  exact imul_pos_af (imul_pos_af (imul_pos_af hb ht) (gap_pos hrq)) (ilt_add_pos_nonneg hq (pos_nonneg hr))

theorem cooling_positive {p k t : Int} (hp : 0 < p) (hk : 0 < k) (ht : 0 < t) :
    0 < coolNum p k t := by
  exact imul_pos_af (imul_pos_af (imul_pos_af (by decide) hp) hk) (imul_pos_af ht ht)

theorem slower_cooling {p k t h q : Int} (hp : 0 < p) (hk : 0 < k) (ht : 0 < t) (hhq : h < q) :
    coolNum p k t*h < coolNum p k t*q := by
  apply lt_of_gap
  have e : coolNum p k t*q - (coolNum p k t*h) = 2*p*k*sq t*(q - h) :=
    poly_eq_of_norm (values [p, k, t, q, h])
      (2*var 0*var 1*(var 2*var 2)*var 3 - (2*var 0*var 1*(var 2*var 2)*var 4))
      (2*var 0*var 1*(var 2*var 2)*(var 3 - var 4)) rfl
  rw [e]
  exact imul_pos_af (imul_pos_af (imul_pos_af (imul_pos_af (by decide) hp) hk) (imul_pos_af ht ht)) (gap_pos
    hhq)

theorem cooling_rises {p k l t : Int} (hp : 0 < p) (hk : 0 < k) (hlt : l < t) (ht : 0 < t) (hl : 0 <
    l) :
    coolNum p k l < coolNum p k t := by
  apply lt_of_gap
  have e : coolNum p k t - coolNum p k l = 2*p*k*(t - l)*(t + l) :=
    poly_eq_of_norm (values [p, k, t, l])
      (2*var 0*var 1*(var 2*var 2) - (2*var 0*var 1*(var 3*var 3)))
      (2*var 0*var 1*(var 2 - var 3)*(var 2 + var 3)) rfl
  rw [e]
  exact imul_pos_af (imul_pos_af (imul_pos_af (imul_pos_af (by decide) hp) hk) (gap_pos hlt))
    (ilt_add_pos_nonneg ht (pos_nonneg hl))

theorem dwell_positive {h l t : Int} (hh : 0 < h) (hlt : l < t) :
    0 < dwellNum h l t := by
  exact imul_pos_af hh (gap_pos hlt)

theorem dwell_heat_order {h l t q : Int} (hhq : h < q) (hlt : l < t) :
    dwellNum h l t < dwellNum q l t := by
  apply lt_of_gap
  have e : dwellNum q l t - dwellNum h l t = (q - h)*(t - l) :=
    poly_eq_of_norm (values [q, l, t, h])
      (var 0*(var 2 - var 1) - (var 3*(var 2 - var 1)))
      ((var 0 - var 3)*(var 2 - var 1)) rfl
  rw [e]
  exact imul_pos_af (gap_pos hhq) (gap_pos hlt)

theorem dwell_lower {p k l t h : Int} (hp : 0 < p) (hk : 0 < k) (ht : 0 < t) (hh : 0 < h) (hlt : l <
    t) :
    dwellDen p k l t*dwellNum h l t < coolNum p k t*dwellNum h l t := by
  apply lt_of_gap
  have e : coolNum p k t*dwellNum h l t - (dwellDen p k l t*dwellNum h l t) = 2*p*k*t*h*sq (t - l) :=
    poly_eq_of_norm (values [p, k, t, h, l])
      (2*var 0*var 1*(var 2*var 2)*(var 3*(var 2 - var 4)) - (2*var 0*var 1*var 4*var 2*(var 3*(var 2 -
        var 4))))
      (2*var 0*var 1*var 2*var 3*((var 2 - var 4)*(var 2 - var 4))) rfl
  rw [e]
  exact imul_pos_af (imul_pos_af (imul_pos_af (imul_pos_af (imul_pos_af (by decide) hp) hk) ht) hh)
    (imul_pos_af (gap_pos hlt) (gap_pos hlt))

theorem dwell_upper {p k l h t : Int} (hp : 0 < p) (hk : 0 < k) (hl : 0 < l) (hh : 0 < h) (hlt : l <
    t) :
    coolNum p k l*dwellNum h l t < dwellDen p k l t*dwellNum h l t := by
  apply lt_of_gap
  have e : dwellDen p k l t*dwellNum h l t - (coolNum p k l*dwellNum h l t) = 2*p*k*l*h*sq (t - l) :=
    poly_eq_of_norm (values [p, k, l, t, h])
      (2*var 0*var 1*var 2*var 3*(var 4*(var 3 - var 2)) - (2*var 0*var 1*(var 2*var 2)*(var 4*(var 3 -
        var 2))))
      (2*var 0*var 1*var 2*var 4*((var 3 - var 2)*(var 3 - var 2))) rfl
  rw [e]
  exact imul_pos_af (imul_pos_af (imul_pos_af (imul_pos_af (imul_pos_af (by decide) hp) hk) hl) hh)
    (imul_pos_af (gap_pos hlt) (gap_pos hlt))

theorem radius_scaling {a b h q t r s : Int} (hb : 0 < b) (ht : 0 < t)
    (hr : isotherm a b h t r = 0) (hs : isotherm a b q t s = 0) :
    h*sq s = q*sq r := by
  have x : a*h = b*t*sq r := isub_eq_zero_iff.mp hr
  have y : a*q = b*t*sq s := isub_eq_zero_iff.mp hs
  apply imul_cancel_ne_zero_af (pos_ne (imul_pos_af hb ht))
  rw [imul_comm h, imul_comm q, ← imul_assoc, ← imul_assoc (b*t), ← x, ← y,
    imul_assoc, imul_assoc, imul_comm q]

theorem radius_rescale {a b h t r : Int} (hr : isotherm a b h t r = 0) (c : Int) :
    isotherm a b (sq c*h) t (c*r) = 0 := by
  rw [isotherm_similarity, hr, imul_zero]

theorem threshold_radius {a b h t u r q : Int} (hb : b ≠ 0)
    (hr : isotherm a b h t r = 0) (hq : isotherm a b h u q = 0) :
    t*sq r = u*sq q := by
  have he := (isub_eq_zero_iff.mp hr).symm.trans (isub_eq_zero_iff.mp hq)
  rw [imul_assoc, imul_assoc b u] at he
  exact imul_cancel_ne_zero_af hb he

theorem cooling_time_800_500 (p k h : Int) :
    dwellNum h 500 800 * (8000*p*k) = 3*h*dwellDen p k 500 800 := by
  exact poly_eq_of_norm (values [h, p, k])
    (var 0*(800 - 500)*(8000*var 1*var 2))
    (3*var 0*(2*var 1*var 2*500*800)) rfl

/-! ## Butterworth–Van Dyke resonator

l, m, c are motional inductance, motional capacitance and static
capacitance. At squared frequency x = n/d the lossless admittance
divided by angular frequency and by the imaginary unit is
parallelResidual / seriesResidual. The pole and zero determine
series and parallel resonance. Resistance enters the final block.
-/

def seriesDen (l m : Int) := l*m

def parallelNum (m c : Int) := c + m

def parallelDen (l m c : Int) := l*m*c

def seriesResidual (l m n d : Int) := d - (seriesDen l m*n)

def parallelResidual (l m c n d : Int) := c*seriesResidual l m n d + (m*d)

def splitNum (l m c : Int) := parallelNum m c*seriesDen l m - parallelDen l m c

theorem series_pole (l m : Int) :
    seriesResidual l m 1 (seriesDen l m) = 0 :=
  poly_eq_of_norm (values [l, m])
    (var 0*var 1 - (var 0*var 1*1))
    0 rfl

theorem parallel_zero (l m c : Int) :
    parallelResidual l m c (parallelNum m c) (parallelDen l m c) = 0 :=
  poly_eq_of_norm (values [l, m, c])
    (var 2*(var 0*var 1*var 2 - (var 0*var 1*(var 2 + var 1))) + (var 1*(var 0*var 1*var 2)))
    0 rfl

theorem pole_residue (l m c : Int) :
    parallelResidual l m c 1 (seriesDen l m) = l*sq m :=
  poly_eq_of_norm (values [l, m, c])
    (var 2*(var 0*var 1 - (var 0*var 1*1)) + (var 1*(var 0*var 1)))
    (var 0*(var 1*var 1)) rfl

theorem zero_reactance (l m c : Int) :
    seriesResidual l m (parallelNum m c) (parallelDen l m c) = -l*sq m :=
  poly_eq_of_norm (values [l, m, c])
    (var 0*var 1*var 2 - (var 0*var 1*(var 2 + var 1)))
    (-var 0*(var 1*var 1)) rfl

theorem parallel_to_series (m c l : Int) :
    parallelNum m c*seriesDen l m*c = parallelDen l m c*(c + m) :=
  poly_eq_of_norm (values [m, c, l])
    ((var 1 + var 0)*(var 2*var 0)*var 1)
    (var 2*var 0*var 1*(var 1 + var 0)) rfl

theorem parallel_split (l m c : Int) :
    splitNum l m c = l*sq m :=
  poly_eq_of_norm (values [l, m, c])
    ((var 2 + var 1)*(var 0*var 1) - (var 0*var 1*var 2))
    (var 0*(var 1*var 1)) rfl

theorem coupling_fraction (l m c : Int) :
    splitNum l m c*(c + m) = m*(parallelNum m c*seriesDen l m) :=
  poly_eq_of_norm (values [l, m, c])
    (((var 2 + var 1)*(var 0*var 1) - (var 0*var 1*var 2))*(var 2 + var 1))
    (var 1*((var 2 + var 1)*(var 0*var 1))) rfl

theorem uncoupled_fraction (m c l : Int) :
    parallelNum m c*seriesDen l m - splitNum l m c = c*seriesDen l m :=
  poly_eq_of_norm (values [m, c, l])
    ((var 1 + var 0)*(var 2*var 0) - ((var 1 + var 0)*(var 2*var 0) - (var 2*var 0*var 1)))
    (var 1*(var 2*var 0)) rfl

theorem coupling_complement (m c : Int) :
    m*parallelNum m c + (c*parallelNum m c) = sq (parallelNum m c) :=
  poly_eq_of_norm (values [m, c])
    (var 0*(var 1 + var 0) + (var 1*(var 1 + var 0)))
    ((var 1 + var 0)*(var 1 + var 0)) rfl

theorem capacitance_ratio {m c u v : Int} (h : u*parallelNum m c = v*m) :
    u*c = (v-u)*m := by
  unfold parallelNum at h
  rw [imul_add] at h
  apply iadd_right_cancel (k := u*m)
  rw [h, isub_mul, Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero]

theorem inductance_similarity (q l m c : Int) :
    parallelDen (q*l) m c = q*parallelDen l m c :=
  poly_eq_of_norm (values [q, l, m, c])
    (var 0*var 1*var 2*var 3)
    (var 0*(var 1*var 2*var 3)) rfl

theorem capacitance_similarity (s m c l : Int) :
    parallelNum (s*m) (s*c)*parallelDen l m c*s = parallelDen l (s*m) (s*c)*parallelNum m c :=
  poly_eq_of_norm (values [s, m, c, l])
    ((var 0*var 2 + (var 0*var 1))*(var 3*var 1*var 2)*var 0)
    (var 3*(var 0*var 1)*(var 0*var 2)*(var 2 + var 1)) rfl

theorem series_stiffness (l m h : Int) :
    seriesDen l (m + h) - seriesDen l m = l*h :=
  poly_eq_of_norm (values [l, m, h])
    (var 0*(var 1 + var 2) - (var 0*var 1))
    (var 0*var 2) rfl

theorem fixed_product (l s m : Int) :
    seriesDen (l*s) m = seriesDen l (m*s) :=
  poly_eq_of_norm (values [l, s, m])
    (var 0*var 1*var 2)
    (var 0*(var 2*var 1)) rfl

theorem load_capacitance (m c l t : Int) :
    parallelNum m c*parallelDen l m (c + t) - (parallelNum m (c + t)*parallelDen l m c) = l*sq m*t :=
  poly_eq_of_norm (values [m, c, l, t])
    ((var 1 + var 0)*(var 2*var 0*(var 1 + var 3)) - ((var 1 + var 3 + var 0)*(var 2*var 0*var 1)))
    (var 2*(var 0*var 0)*var 3) rfl

theorem motional_retune (m c l t : Int) :
    parallelNum m c*parallelDen l (m + t) c - (parallelNum (m + t) c*parallelDen l m c) = l*sq c*t :=
  poly_eq_of_norm (values [m, c, l, t])
    ((var 1 + var 0)*(var 2*(var 0 + var 3)*var 1) - ((var 1 + (var 0 + var 3))*(var 2*var 0*var 1)))
    (var 2*(var 1*var 1)*var 3) rfl

theorem shunt_translate (l m c t n d : Int) :
    parallelResidual l m (c + t) n d = parallelResidual l m c n d + (t*seriesResidual l m n d) :=
  poly_eq_of_norm (values [l, m, c, t, n, d])
    ((var 2 + var 3)*(var 5 - (var 0*var 1*var 4)) + (var 1*var 5))
    (var 2*(var 5 - (var 0*var 1*var 4)) + (var 1*var 5) + (var 3*(var 5 - (var 0*var 1*var 4)))) rfl

theorem shunt_elimination (l m c n d : Int) :
    parallelResidual l m c n d - (c*seriesResidual l m n d) = m*d :=
  poly_eq_of_norm (values [l, m, c, n, d])
    (var 2*(var 4 - (var 0*var 1*var 3)) + (var 1*var 4) - (var 2*(var 4 - (var 0*var 1*var 3))))
    (var 1*var 4) rfl

theorem detuning_shift (l m n t d : Int) :
    seriesResidual l m (n + t) d = seriesResidual l m n d - (seriesDen l m*t) :=
  poly_eq_of_norm (values [l, m, n, t, d])
    (var 4 - (var 0*var 1*(var 2 + var 3)))
    (var 4 - (var 0*var 1*var 2) - (var 0*var 1*var 3)) rfl

theorem parallel_slope (l m c n t d : Int) :
    parallelResidual l m c (n + t) d - parallelResidual l m c n d = -(parallelDen l m c)*t :=
  poly_eq_of_norm (values [l, m, c, n, t, d])
    (var 2*(var 5 - (var 0*var 1*(var 3 + var 4))) + (var 1*var 5) - (var 2*(var 5 - (var 0*var 1*var
      3)) + (var 1*var 5)))
    (-(var 0*var 1*var 2)*var 4) rfl

theorem coupling_scale (s m c : Int) :
    s*m*parallelNum m c = m*parallelNum (s*m) (s*c) :=
  poly_eq_of_norm (values [s, m, c])
    (var 0*var 1*(var 2 + var 1))
    (var 1*(var 0*var 2 + (var 0*var 1))) rfl

theorem coupling_half (m c : Int) :
    2*m - parallelNum m c = m - c :=
  poly_eq_of_norm (values [m, c])
    (2*var 0 - (var 1 + var 0))
    (var 0 - var 1) rfl

theorem series_positive {l m : Int} (hl : 0 < l) (hm : 0 < m) :
    0 < seriesDen l m := by
  exact imul_pos_af hl hm

theorem parallel_positive {l m c : Int} (hl : 0 < l) (hm : 0 < m) (hc : 0 < c) :
    0 < parallelDen l m c := by
  exact imul_pos_af (imul_pos_af hl hm) hc

theorem resonance_order {l m c : Int} (hl : 0 < l) (hm : 0 < m) :
    parallelDen l m c < parallelNum m c*seriesDen l m := by
  apply lt_of_gap
  have e : parallelNum m c*seriesDen l m - parallelDen l m c = l*sq m :=
    poly_eq_of_norm (values [m, c, l])
      ((var 1 + var 0)*(var 2*var 0) - (var 2*var 0*var 1))
      (var 2*(var 0*var 0)) rfl
  rw [e]
  exact imul_pos_af hl (imul_pos_af hm hm)

theorem coupling_positive {l m c : Int} (hl : 0 < l) (hm : 0 < m) :
    0 < splitNum l m c := by
  apply lt_of_gap
  have e : splitNum l m c - 0 = l*sq m :=
    poly_eq_of_norm (values [l, m, c])
      ((var 2 + var 1)*(var 0*var 1) - (var 0*var 1*var 2) - 0)
      (var 0*(var 1*var 1)) rfl
  rw [e]
  exact imul_pos_af hl (imul_pos_af hm hm)

theorem coupling_less_one {l m c : Int} (hl : 0 < l) (hm : 0 < m) (hc : 0 < c) :
    splitNum l m c < parallelNum m c*seriesDen l m := by
  apply lt_of_gap
  have e : parallelNum m c*seriesDen l m - splitNum l m c = l*m*c :=
    poly_eq_of_norm (values [m, c, l])
      ((var 1 + var 0)*(var 2*var 0) - ((var 1 + var 0)*(var 2*var 0) - (var 2*var 0*var 1)))
      (var 2*var 0*var 1) rfl
  rw [e]
  exact imul_pos_af (imul_pos_af hl hm) hc

theorem coupling_fraction_bound {m c : Int} (hc : 0 < c) :
    m < parallelNum m c := by
  apply lt_of_gap
  have e : parallelNum m c - m = c :=
    poly_eq_of_norm (values [m, c])
      (var 1 + var 0 - var 0)
      (var 1) rfl
  rw [e]
  exact hc

theorem coupling_below_half {m c : Int} (hmc : m < c) :
    2*m < parallelNum m c := by
  apply lt_of_gap
  have e : parallelNum m c - (2*m) = c - m :=
    poly_eq_of_norm (values [m, c])
      (var 1 + var 0 - (2*var 0))
      (var 1 - var 0) rfl
  rw [e]
  exact gap_pos hmc

theorem coupling_shunt_order {m c q : Int} (hm : 0 < m) (hcq : c < q) :
    m*parallelNum m c < m*parallelNum m q := by
  apply lt_of_gap
  have e : m*parallelNum m q - (m*parallelNum m c) = m*(q - c) :=
    poly_eq_of_norm (values [m, q, c])
      (var 0*(var 1 + var 0) - (var 0*(var 2 + var 0)))
      (var 0*(var 1 - var 2)) rfl
  rw [e]
  exact imul_pos_af hm (gap_pos hcq)

theorem coupling_motional_order {m t c : Int} (hc : 0 < c) (hmt : m < t) :
    m*parallelNum t c < t*parallelNum m c := by
  apply lt_of_gap
  have e : t*parallelNum m c - (m*parallelNum t c) = c*(t - m) :=
    poly_eq_of_norm (values [t, m, c])
      (var 0*(var 2 + var 1) - (var 1*(var 2 + var 0)))
      (var 2*(var 0 - var 1)) rfl
  rw [e]
  exact imul_pos_af hc (gap_pos hmt)

theorem shunt_frequency_order {m q l c : Int} (hl : 0 < l) (hm : 0 < m) (hcq : c < q) :
    parallelNum m q*parallelDen l m c < parallelNum m c*parallelDen l m q := by
  apply lt_of_gap
  have e : parallelNum m c*parallelDen l m q - (parallelNum m q*parallelDen l m c) = l*sq m*(q - c) :=
    poly_eq_of_norm (values [m, c, l, q])
      ((var 1 + var 0)*(var 2*var 0*var 3) - ((var 3 + var 0)*(var 2*var 0*var 1)))
      (var 2*(var 0*var 0)*(var 3 - var 1)) rfl
  rw [e]
  exact imul_pos_af (imul_pos_af hl (imul_pos_af hm hm)) (gap_pos hcq)

theorem motional_frequency_order {t c l m : Int} (hl : 0 < l) (hc : 0 < c) (hmt : m < t) :
    parallelNum t c*parallelDen l m c < parallelNum m c*parallelDen l t c := by
  apply lt_of_gap
  have e : parallelNum m c*parallelDen l t c - (parallelNum t c*parallelDen l m c) = l*sq c*(t - m) :=
    poly_eq_of_norm (values [m, c, l, t])
      ((var 1 + var 0)*(var 2*var 3*var 1) - ((var 1 + var 3)*(var 2*var 0*var 1)))
      (var 2*(var 1*var 1)*(var 3 - var 0)) rfl
  rw [e]
  exact imul_pos_af (imul_pos_af hl (imul_pos_af hc hc)) (gap_pos hmt)

theorem no_pole_zero_collision {l m c n d : Int}
    (hm : 0 < m) (hd : 0 < d) (hs : seriesResidual l m n d = 0) :
    0 < parallelResidual l m c n d := by
  unfold parallelResidual
  rw [hs, imul_zero, izero_add]
  exact imul_pos_af hm hd

theorem series_identification {l m n d : Int}
    (h : seriesResidual l m n d = 0) : d = seriesDen l m*n :=
  isub_eq_zero_iff.mp h

theorem parallel_identification {l m c n d : Int}
    (h : parallelResidual l m c n d = 0) :
    parallelNum m c*d = parallelDen l m c*n := by
  apply isub_eq_zero_iff.mp
  have e : parallelNum m c*d - parallelDen l m c*n = parallelResidual l m c n d :=
    poly_eq_of_norm (values [m, c, d, l, n])
    ((var 1 + var 0)*var 2 - (var 3*var 0*var 1*var 4))
    (var 1*(var 2 - (var 3*var 0*var 4)) + (var 0*var 2)) rfl
  exact e.trans h

theorem measured_coupling {l m c n d : Int}
    (h : parallelResidual l m c n d = 0) :
    (seriesDen l m*n-d)*(c+m) = m*(seriesDen l m*n) := by
  apply isub_eq_zero_iff.mp
  rw [show (seriesDen l m*n-d)*(c+m)-m*(seriesDen l m*n) =
          -(parallelResidual l m c n d) from
        poly_eq_of_norm (values [l, m, n, d, c])
          ((var 0*var 1*var 2 - var 3)*(var 4 + var 1) - (var 1*(var 0*var 1*var 2)))
          (-(var 4*(var 3 - (var 0*var 1*var 2)) + (var 1*var 3))) rfl, h]
  rfl

/-! Multiplication by ωm clears the series impedance. Its real
component is rωm and its imaginary component is lmω²−1. -/

def impedance (l m r w : Int) := sq (r*w*m) + sq (l*m*sq w - 1)

def conductance (m r w : Int) := r*sq (w*m)

theorem impedance_even (l m r w : Int) :
    impedance l m r (-w) = impedance l m r w :=
  poly_eq_of_norm (values [l, m, r, w])
    (var 2*(-var 3)*var 1*(var 2*(-var 3)*var 1) + ((var 0*var 1*(-var 3*(-var 3)) - 1)*(var 0*var
      1*(-var 3*(-var 3)) - 1)))
    (var 2*var 3*var 1*(var 2*var 3*var 1) + ((var 0*var 1*(var 3*var 3) - 1)*(var 0*var 1*(var 3*var 3)
      - 1))) rfl

theorem resistive_loading (l m t w r : Int) :
    impedance l m t w - impedance l m r w = (t - r)*(t + r)*sq (w*m) :=
  poly_eq_of_norm (values [l, m, t, w, r])
    (var 2*var 3*var 1*(var 2*var 3*var 1) + ((var 0*var 1*(var 3*var 3) - 1)*(var 0*var 1*(var 3*var 3)
      - 1)) - (var 4*var 3*var 1*(var 4*var 3*var 1) + ((var 0*var 1*(var 3*var 3) - 1)*(var 0*var
      1*(var 3*var 3) - 1))))
    ((var 2 - var 4)*(var 2 + var 4)*(var 3*var 1*(var 3*var 1))) rfl

theorem peak_gap (l m r w : Int) :
    impedance l m r w - (r*conductance m r w) = sq (seriesResidual l m (sq w) 1) :=
  poly_eq_of_norm (values [l, m, r, w])
    (var 2*var 3*var 1*(var 2*var 3*var 1) + ((var 0*var 1*(var 3*var 3) - 1)*(var 0*var 1*(var 3*var 3)
      - 1)) - (var 2*(var 2*(var 3*var 1*(var 3*var 1)))))
    ((1 - (var 0*var 1*(var 3*var 3)))*(1 - (var 0*var 1*(var 3*var 3)))) rfl

theorem quality_detuning (l w m : Int) :
    sq (l*w)*sq (w*m) = sq (1 - seriesResidual l m (sq w) 1) :=
  poly_eq_of_norm (values [l, w, m])
    (var 0*var 1*(var 0*var 1)*(var 1*var 2*(var 1*var 2)))
    ((1 - (1 - (var 0*var 2*(var 1*var 1))))*(1 - (1 - (var 0*var 2*(var 1*var 1))))) rfl

theorem conductance_ceiling (r m w l : Int) :
    r*conductance m r w ≤ impedance l m r w := by
  apply ile_of_sub_nonneg
  have e : impedance l m r w - (r*conductance m r w) = sq (l*m*sq w - 1) :=
    poly_eq_of_norm (values [l, m, r, w])
      (var 2*var 3*var 1*(var 2*var 3*var 1) + ((var 0*var 1*(var 3*var 3) - 1)*(var 0*var 1*(var 3*var 3)
        - 1)) - (var 2*(var 2*(var 3*var 1*(var 3*var 1)))))
      ((var 0*var 1*(var 3*var 3) - 1)*(var 0*var 1*(var 3*var 3) - 1)) rfl
  rw [e]
  exact isq_nonneg_af _

theorem dissipative_branch {m r w : Int} (hr : 0 < r) (hw : 0 < w) (hm : 0 < m) :
    0 < conductance m r w := by
  exact imul_pos_af hr (imul_pos_af (imul_pos_af hw hm) (imul_pos_af hw hm))

theorem peak_attainment {l m w : Int} (r : Int)
    (h : seriesResidual l m (sq w) 1 = 0) :
    impedance l m r w = r*conductance m r w := by
  apply isub_eq_zero_iff.mp
  rw [peak_gap, h]
  rfl

/-! ## Relaxation, creep and recovery

Let q/d be the remaining fraction after one interval, with 0 < q < d.
For an exponential law this is exp(−Δt/τ). The proofs hold for every
such fraction. Retention after n equal intervals has numerator qⁿ
and denominator dⁿ. The Maxwell arm has modulus g and its parallel
spring has modulus e. Compliance below is for a Kelvin–Voigt element.
-/

def maxwell (g q : Int) (n : Nat) := g*power q n

def sls (e g q d : Int) (n : Nat) := e*power d n + maxwell g q n

def creep (q d : Int) (n : Nat) := power d n - power q n

def complianceDen (e d : Int) (n : Nat) := e*power d n

theorem retention_add (q : Int) (n m : Nat) :
    power q (n+m) = power q n * power q m := by
  induction m with
  | zero => rw [Nat.add_zero, power, imul_one]
  | succ m ih =>
    rw [Nat.add_succ, power, ih, power.eq_2 q m, ← imul_assoc (power q n),
      imul_comm (power q n) q, imul_assoc]

theorem maxwell_initial (g q : Int) : maxwell g q 0 = g := by
  rw [maxwell, power, imul_one]

theorem maxwell_interval (g q : Int) (n m : Nat) :
    maxwell g q (n+m) = maxwell g q n * power q m := by
  unfold maxwell
  rw [retention_add, imul_assoc]

theorem maxwell_positive {g q : Int} (hg : 0 < g) (hq : 0 < q) (n : Nat) :
    0 < maxwell g q n := imul_pos_af hg (power_positive hq n)

theorem maxwell_below_initial {g q d : Int} (hg : 0 < g) (hq : 0 < q)
    (hd : q < d) (n : Nat) : maxwell g q (n+1) < g*power d (n+1) :=
  scale_lt hg (power_rises hq hd n)

theorem maxwell_strict {g q d : Int} (hg : 0 < g) (hq : 0 < q) (hd : q < d)
    (n k : Nat) : maxwell g q (n+(k+1)) < maxwell g q n * power d (k+1) := by
  rw [maxwell_interval]
  exact scale_lt (maxwell_positive hg hq n) (power_rises hq hd k)

theorem maxwell_slow_arm {g q r : Int} (hg : 0 < g) (hq : 0 < q) (hr : q < r)
    (n : Nat) : maxwell g q (n+1) < maxwell g r (n+1) :=
  scale_lt hg (power_rises hq hr n)

theorem creep_initial (q d : Int) : creep q d 0 = 0 := by
  rw [creep, power, power, isub_self]

theorem creep_positive {q d : Int} (hq : 0 < q) (hd : q < d) (n : Nat) :
    0 < creep q d (n+1) := gap_pos (power_rises hq hd n)

theorem creep_remaining (q d : Int) (n : Nat) :
    power d n - creep q d n = power q n := by
  have h (x y : Int) : x-(x-y) = y := poly_eq_of_norm (values [x, y])
      (var 0 - (var 0 - var 1))
      (var 1) rfl
  exact h _ _

theorem creep_bounded {q : Int} (hq : 0 < q) (d : Int) (n : Nat) :
    creep q d n < power d n := by
  apply lt_of_gap
  rw [creep_remaining]
  exact power_positive hq n

theorem kelvin_strict_ceiling {q e : Int} (he : 0 < e) (hq : 0 < q)
    (d : Int) (n : Nat) : e*creep q d n < complianceDen e d n :=
  scale_lt he (creep_bounded hq d n)

theorem creep_increment (q d : Int) (n k : Nat) :
    creep q d (n+k) - creep q d n * power d k = power q n * creep q d k := by
  unfold creep
  rw [retention_add, retention_add q, isub_mul, imul_sub]
  exact (show ∀ a b c : Int, a-c-(a-b) = b-c from fun a b c =>
    poly_eq_of_norm (values [a, c, b])
      (var 0 - var 1 - (var 0 - var 2))
      (var 2 - var 1) rfl) _ _ _

theorem creep_strict {q d : Int} (hq : 0 < q) (hd : q < d) (n k : Nat) :
    creep q d n * power d (k+1) < creep q d (n+(k+1)) := by
  apply lt_of_gap
  rw [creep_increment]
  exact imul_pos_af (power_positive hq _) (creep_positive hq hd _)

theorem relaxation_creep_sum (g q d : Int) (n : Nat) :
    maxwell g q n + g*creep q d n = g*power d n := by
  unfold maxwell creep
  rw [← imul_add, show ∀ x y : Int, x+(y-x)=y from fun x y => poly_eq_of_norm (values [x, y])
        (var 0 + (var 1 - var 0))
        (var 1) rfl]

theorem sls_initial (e g q d : Int) : sls e g q d 0 = e+g := by
  unfold sls
  rw [maxwell_initial, power, imul_one]

theorem sls_equilibrium_gap (e g q d : Int) (n : Nat) :
    sls e g q d n - e*power d n = maxwell g q n := by
  exact (show ∀ x y : Int, x+y-x=y from fun x y => poly_eq_of_norm (values [x, y])
        (var 0 + var 1 - var 0)
        (var 1) rfl) _ _

theorem sls_instantaneous_strict {g : Int} (hg : 0 < g) (e q d : Int) :
    e < sls e g q d 0 := by
  apply lt_of_gap
  rw [sls_initial, show e+g-e=g from poly_eq_of_norm (values [e, g])
      (var 0 + var 1 - var 0)
      (var 1) rfl]
  exact hg

theorem sls_above_equilibrium {g q : Int} (hg : 0 < g) (hq : 0 < q)
    (e d : Int) (n : Nat) : e*power d n < sls e g q d n := by
  apply lt_of_gap
  rw [sls_equilibrium_gap]
  exact maxwell_positive hg hq _

theorem sls_drop (e g q d : Int) (n : Nat) :
    (e+g)*power d n - sls e g q d n = g*creep q d n := by
  unfold sls maxwell creep
  rw [iadd_mul, imul_sub]
  exact (show ∀ x y z : Int, x+y-(x+z)=y-z from fun x y z => poly_eq_of_norm (values [x, y, z])
        (var 0 + var 1 - (var 0 + var 2))
        (var 1 - var 2) rfl) _ _ _

theorem sls_below_initial {g q d : Int} (hg : 0 < g) (hq : 0 < q) (hd : q < d)
    (e : Int) (n : Nat) : sls e g q d (n+1) < (e+g)*power d (n+1) := by
  apply lt_of_gap
  rw [sls_drop]
  exact imul_pos_af hg (creep_positive hq hd _)

theorem sls_decay (e g q d : Int) (n k : Nat) :
    sls e g q d n * power d k - sls e g q d (n+k) = maxwell g q n * creep q d k := by
  unfold sls
  rw [iadd_mul, imul_assoc, retention_add, maxwell_interval, show ∀ x y z : Int,
    x+y-(x+z)=y-z from fun x y z => poly_eq_of_norm (values [x, y, z])
        (var 0 + var 1 - (var 0 + var 2))
        (var 1 - var 2) rfl, ← imul_sub]
  rfl

theorem sls_monotone {g q d : Int} (hg : 0 < g) (hq : 0 < q) (hd : q < d)
    (e : Int) (n k : Nat) :
    sls e g q d (n+(k+1)) < sls e g q d n * power d (k+1) := by
  apply lt_of_gap
  rw [sls_decay]
  exact imul_pos_af (maxwell_positive hg hq _) (creep_positive hq hd _)

/-! ## Dynamic moduli and cycle losses

For frequency ratio ωτ = x/y the common denominator is x²+y².
Storage and loss are the real and imaginary numerators. Setting e=0
removes the equilibrium spring. A Kelvin element instead has complex
modulus e + i ωη. Loss per cycle is π times squared strain amplitude
times the loss modulus.
-/

def response (x y : Int) := sq x + sq y

def storage (e g x y : Int) := e*response x y + (g*sq x)

def loss (g x y : Int) := g*x*y

def cycleLoss (p a g x y : Int) := p*sq a*loss g x y

def kelvinLoss (v w : Int) := v*w

def loopWork (p a v w : Int) := p*sq a*kelvinLoss v w

theorem relaxed_storage (e g y : Int) :
    storage e g 0 y = e*sq y :=
  poly_eq_of_norm (values [e, g, y])
    (var 0*(0*0 + (var 2*var 2)) + (var 1*(0*0)))
    (var 0*(var 2*var 2)) rfl

theorem instant_storage (e g x : Int) :
    storage e g x 0 = (e + g)*sq x :=
  poly_eq_of_norm (values [e, g, x])
    (var 0*(var 2*var 2 + (0*0)) + (var 1*(var 2*var 2)))
    ((var 0 + var 1)*(var 2*var 2)) rfl

theorem storage_even (e g x y : Int) :
    storage e g (-x) y = storage e g x y :=
  poly_eq_of_norm (values [e, g, x, y])
    (var 0*(-var 2*(-var 2) + (var 3*var 3)) + (var 1*(-var 2*(-var 2))))
    (var 0*(var 2*var 2 + (var 3*var 3)) + (var 1*(var 2*var 2))) rfl

theorem loss_odd (g x y : Int) :
    loss g (-x) y = -(loss g x y) :=
  poly_eq_of_norm (values [g, x, y])
    (var 0*(-var 1)*var 2)
    (-(var 0*var 1*var 2)) rfl

theorem storage_excess (e g x y : Int) :
    storage e g x y - (e*response x y) = g*sq x :=
  poly_eq_of_norm (values [e, g, x, y])
    (var 0*(var 2*var 2 + (var 3*var 3)) + (var 1*(var 2*var 2)) - (var 0*(var 2*var 2 + (var 3*var
      3))))
    (var 1*(var 2*var 2)) rfl

theorem storage_deficit (e g x y : Int) :
    (e + g)*response x y - storage e g x y = g*sq y :=
  poly_eq_of_norm (values [e, g, x, y])
    ((var 0 + var 1)*(var 2*var 2 + (var 3*var 3)) - (var 0*(var 2*var 2 + (var 3*var 3)) + (var 1*(var
      2*var 2))))
    (var 1*(var 3*var 3)) rfl

theorem reciprocal_moduli (e g x y : Int) :
    storage e g x y + storage e g y x = (2*e + g)*response x y :=
  poly_eq_of_norm (values [e, g, x, y])
    (var 0*(var 2*var 2 + (var 3*var 3)) + (var 1*(var 2*var 2)) + (var 0*(var 3*var 3 + (var 2*var 2))
      + (var 1*(var 3*var 3))))
    ((2*var 0 + var 1)*(var 2*var 2 + (var 3*var 3))) rfl

theorem reciprocal_losses (g x y : Int) :
    loss g x y = loss g y x :=
  poly_eq_of_norm (values [g, x, y])
    (var 0*var 1*var 2)
    (var 0*var 2*var 1) rfl

theorem lossless_equilibrium (e x y : Int) :
    storage e 0 x y = e*response x y :=
  poly_eq_of_norm (values [e, x, y])
    (var 0*(var 1*var 1 + (var 2*var 2)) + (0*(var 1*var 1)))
    (var 0*(var 1*var 1 + (var 2*var 2))) rfl

theorem loss_at_crossover (g x : Int) :
    2*loss g x x = g*response x x :=
  poly_eq_of_norm (values [g, x])
    (2*(var 0*var 1*var 1))
    (var 0*(var 1*var 1 + (var 1*var 1))) rfl

theorem storage_at_crossover (e g x : Int) :
    2*storage e g x x = (2*e + g)*response x x :=
  poly_eq_of_norm (values [e, g, x])
    (2*(var 0*(var 2*var 2 + (var 2*var 2)) + (var 1*(var 2*var 2))))
    ((2*var 0 + var 1)*(var 2*var 2 + (var 2*var 2))) rfl

theorem maxwell_tangent (g x y : Int) :
    loss g x y*x = storage 0 g x y*y :=
  poly_eq_of_norm (values [g, x, y])
    (var 0*var 1*var 2*var 1)
    ((0*(var 1*var 1 + (var 2*var 2)) + (var 0*(var 1*var 1)))*var 2) rfl

theorem maxwell_inverse (g x y : Int) :
    sq (storage 0 g x y) + sq (loss g x y) = g*response x y*storage 0 g x y :=
  poly_eq_of_norm (values [g, x, y])
    ((0*(var 1*var 1 + (var 2*var 2)) + (var 0*(var 1*var 1)))*(0*(var 1*var 1 + (var 2*var 2)) + (var
      0*(var 1*var 1))) + (var 0*var 1*var 2*(var 0*var 1*var 2)))
    (var 0*(var 1*var 1 + (var 2*var 2))*(0*(var 1*var 1 + (var 2*var 2)) + (var 0*(var 1*var 1)))) rfl

theorem frequency_rescale (e g c x y : Int) :
    storage e g (c*x) (c*y) = sq c*storage e g x y :=
  poly_eq_of_norm (values [e, g, c, x, y])
    (var 0*(var 2*var 3*(var 2*var 3) + (var 2*var 4*(var 2*var 4))) + (var 1*(var 2*var 3*(var 2*var
      3))))
    (var 2*var 2*(var 0*(var 3*var 3 + (var 4*var 4)) + (var 1*(var 3*var 3)))) rfl

theorem tangent_units (g c x y e : Int) :
    loss g (c*x) (c*y)*storage e g x y = loss g x y*storage e g (c*x) (c*y) :=
  poly_eq_of_norm (values [g, c, x, y, e])
    (var 0*(var 1*var 2)*(var 1*var 3)*(var 4*(var 2*var 2 + (var 3*var 3)) + (var 0*(var 2*var 2))))
    (var 0*var 2*var 3*(var 4*(var 1*var 2*(var 1*var 2) + (var 1*var 3*(var 1*var 3))) + (var 0*(var
      1*var 2*(var 1*var 2))))) rfl

theorem cole_cole_product (e g x y : Int) :
    (storage e g x y - (e*response x y))*((e + g)*response x y - storage e g x y) = sq (loss g x y) :=
  poly_eq_of_norm (values [e, g, x, y])
    ((var 0*(var 2*var 2 + (var 3*var 3)) + (var 1*(var 2*var 2)) - (var 0*(var 2*var 2 + (var 3*var
      3))))*((var 0 + var 1)*(var 2*var 2 + (var 3*var 3)) - (var 0*(var 2*var 2 + (var 3*var 3)) +
      (var 1*(var 2*var 2)))))
    (var 1*var 2*var 3*(var 1*var 2*var 3)) rfl

theorem cole_cole_circle (e g x y : Int) :
    sq (2*storage e g x y - ((2*e + g)*response x y)) + sq (2*loss g x y) = sq (g*response x y) :=
  poly_eq_of_norm (values [e, g, x, y])
    ((2*(var 0*(var 2*var 2 + (var 3*var 3)) + (var 1*(var 2*var 2))) - ((2*var 0 + var 1)*(var 2*var 2
      + (var 3*var 3))))*(2*(var 0*(var 2*var 2 + (var 3*var 3)) + (var 1*(var 2*var 2))) - ((2*var
      0 + var 1)*(var 2*var 2 + (var 3*var 3)))) + (2*(var 1*var 2*var 3)*(2*(var 1*var 2*var 3))))
    (var 1*(var 2*var 2 + (var 3*var 3))*(var 1*(var 2*var 2 + (var 3*var 3)))) rfl

theorem real_constitutive (y e g x : Int) :
    y*storage e g x y - (x*loss g x y) = e*y*response x y :=
  poly_eq_of_norm (values [y, e, g, x])
    (var 0*(var 1*(var 3*var 3 + (var 0*var 0)) + (var 2*(var 3*var 3))) - (var 3*(var 2*var 3*var 0)))
    (var 1*var 0*(var 3*var 3 + (var 0*var 0))) rfl

theorem imaginary_constitutive (x e g y : Int) :
    x*storage e g x y + (y*loss g x y) = (e + g)*x*response x y :=
  poly_eq_of_norm (values [x, e, g, y])
    (var 0*(var 1*(var 0*var 0 + (var 3*var 3)) + (var 2*(var 0*var 0))) + (var 3*(var 2*var 0*var 3)))
    ((var 1 + var 2)*var 0*(var 0*var 0 + (var 3*var 3))) rfl

theorem complex_norm (e g x y : Int) :
    sq (storage e g x y) + sq (loss g x y) = response x y*(sq e*sq y + (sq (e + g)*sq x)) :=
  poly_eq_of_norm (values [e, g, x, y])
    ((var 0*(var 2*var 2 + (var 3*var 3)) + (var 1*(var 2*var 2)))*(var 0*(var 2*var 2 + (var 3*var 3))
      + (var 1*(var 2*var 2))) + (var 1*var 2*var 3*(var 1*var 2*var 3)))
    ((var 2*var 2 + (var 3*var 3))*(var 0*var 0*(var 3*var 3) + ((var 0 + var 1)*(var 0 + var 1)*(var
      2*var 2)))) rfl

theorem tangent_difference (g x y e u : Int) :
    loss g x y*storage e g u y - (loss g u y*storage e g x y) = g*y*(x - u)*(e*sq y - ((e + g)*x*u)) :=
  poly_eq_of_norm (values [g, x, y, e, u])
    (var 0*var 1*var 2*(var 3*(var 4*var 4 + (var 2*var 2)) + (var 0*(var 4*var 4))) - (var 0*var 4*var
      2*(var 3*(var 1*var 1 + (var 2*var 2)) + (var 0*(var 1*var 1)))))
    (var 0*var 2*(var 1 - var 4)*(var 3*(var 2*var 2) - ((var 3 + var 0)*var 1*var 4))) rfl

theorem tangent_peak (g e x y : Int) :
    sq (g*storage e g x y) - (4*e*(e + g)*sq (loss g x y)) = sq (g*(e*sq y - ((e + g)*sq x))) :=
  poly_eq_of_norm (values [g, e, x, y])
    (var 0*(var 1*(var 2*var 2 + (var 3*var 3)) + (var 0*(var 2*var 2)))*(var 0*(var 1*(var 2*var 2 +
      (var 3*var 3)) + (var 0*(var 2*var 2)))) - (4*var 1*(var 1 + var 0)*(var 0*var 2*var 3*(var
      0*var 2*var 3))))
    (var 0*(var 1*(var 3*var 3) - ((var 1 + var 0)*(var 2*var 2)))*(var 0*(var 1*(var 3*var 3) - ((var 1
      + var 0)*(var 2*var 2))))) rfl

theorem frequency_difference (g x y u : Int) :
    loss g x y*response u y - (loss g u y*response x y) = g*y*(x - u)*(sq y - (x*u)) :=
  poly_eq_of_norm (values [g, x, y, u])
    (var 0*var 1*var 2*(var 3*var 3 + (var 2*var 2)) - (var 0*var 3*var 2*(var 1*var 1 + (var 2*var
      2))))
    (var 0*var 2*(var 1 - var 3)*(var 2*var 2 - (var 1*var 3))) rfl

theorem off_peak_gap (g x y : Int) :
    g*response x y - (2*loss g x y) = g*sq (x - y) :=
  poly_eq_of_norm (values [g, x, y])
    (var 0*(var 1*var 1 + (var 2*var 2)) - (2*(var 0*var 1*var 2)))
    (var 0*((var 1 - var 2)*(var 1 - var 2))) rfl

theorem parallel_storage (e g h x y : Int) :
    storage e (g + h) x y = storage e g x y + storage 0 h x y :=
  poly_eq_of_norm (values [e, g, h, x, y])
    (var 0*(var 3*var 3 + (var 4*var 4)) + ((var 1 + var 2)*(var 3*var 3)))
    (var 0*(var 3*var 3 + (var 4*var 4)) + (var 1*(var 3*var 3)) + (0*(var 3*var 3 + (var 4*var 4)) +
      (var 2*(var 3*var 3)))) rfl

theorem parallel_loss (g h x y : Int) :
    loss (g + h) x y = loss g x y + loss h x y :=
  poly_eq_of_norm (values [g, h, x, y])
    ((var 0 + var 1)*var 2*var 3)
    (var 0*var 2*var 3 + (var 1*var 2*var 3)) rfl

theorem parallel_spring_shift (e h g x y : Int) :
    storage (e + h) g x y - storage e g x y = h*response x y :=
  poly_eq_of_norm (values [e, h, g, x, y])
    ((var 0 + var 1)*(var 3*var 3 + (var 4*var 4)) + (var 2*(var 3*var 3)) - (var 0*(var 3*var 3 + (var
      4*var 4)) + (var 2*(var 3*var 3))))
    (var 1*(var 3*var 3 + (var 4*var 4))) rfl

theorem strain_scaling (p t a g x y : Int) :
    cycleLoss p (t*a) g x y = sq t*cycleLoss p a g x y :=
  poly_eq_of_norm (values [p, t, a, g, x, y])
    (var 0*(var 1*var 2*(var 1*var 2))*(var 3*var 4*var 5))
    (var 1*var 1*(var 0*(var 2*var 2)*(var 3*var 4*var 5))) rfl

/-- In-phase and quadrature stresses lie on the constitutive ellipse.
The parameters u,v describe a point on the driving circle. -/
theorem hysteresis_ellipse (a u v s l : Int) :
    sq (a*(s*u+l*v)-s*(a*u)) + sq (l*(a*u)) = sq (l*a)*(sq u+sq v) :=
  poly_eq_of_norm (values [a, s, u, l, v])
    ((var 0*(var 1*var 2 + (var 3*var 4)) - (var 1*(var 0*var 2)))*(var 0*(var 1*var 2 + (var 3*var 4))
      - (var 1*(var 0*var 2))) + (var 3*(var 0*var 2)*(var 3*(var 0*var 2))))
    (var 3*var 0*(var 3*var 0)*(var 2*var 2 + (var 4*var 4))) rfl

theorem kelvin_loop (p a v w : Int) :
    loopWork p a v w = p*v*w*sq a :=
  poly_eq_of_norm (values [p, a, v, w])
    (var 0*(var 1*var 1)*(var 2*var 3))
    (var 0*var 2*var 3*(var 1*var 1)) rfl

theorem viscous_heat (p a v w : Int) :
    loopWork p a v w*w = p*v*sq (a*w) :=
  poly_eq_of_norm (values [p, a, v, w])
    (var 0*(var 1*var 1)*(var 2*var 3)*var 3)
    (var 0*var 2*(var 1*var 3*(var 1*var 3))) rfl

theorem kelvin_tangent_product (v w g : Int) :
    kelvinLoss v w*loss g (w*v) g = g*storage 0 g (w*v) g :=
  poly_eq_of_norm (values [v, w, g])
    (var 0*var 1*(var 2*(var 1*var 0)*var 2))
    (var 2*(0*(var 1*var 0*(var 1*var 0) + (var 2*var 2)) + (var 2*(var 1*var 0*(var 1*var 0))))) rfl

theorem kelvin_compliance_norm (e v w : Int) :
    sq e + sq (kelvinLoss v w) = response e (w*v) :=
  poly_eq_of_norm (values [e, v, w])
    (var 0*var 0 + (var 1*var 2*(var 1*var 2)))
    (var 0*var 0 + (var 2*var 1*(var 2*var 1))) rfl

theorem complementary_moduli (e w v : Int) :
    storage 0 e (w*v) e + (e*sq e) = e*response e (w*v) :=
  poly_eq_of_norm (values [e, w, v])
    (0*(var 1*var 2*(var 1*var 2) + (var 0*var 0)) + (var 0*(var 1*var 2*(var 1*var 2))) + (var 0*(var
      0*var 0)))
    (var 0*(var 0*var 0 + (var 1*var 2*(var 1*var 2)))) rfl

theorem series_parallel_loss (e w v : Int) :
    loss e (w*v) e = sq e*kelvinLoss v w :=
  poly_eq_of_norm (values [e, w, v])
    (var 0*(var 1*var 2)*var 0)
    (var 0*var 0*(var 2*var 1)) rfl

theorem dashpot_power_split (v u w : Int) :
    kelvinLoss v (u + w)*(u + w) + (kelvinLoss v (u - w)*(u - w)) = 2*v*response u w :=
  poly_eq_of_norm (values [v, u, w])
    (var 0*(var 1 + var 2)*(var 1 + var 2) + (var 0*(var 1 - var 2)*(var 1 - var 2)))
    (2*var 0*(var 1*var 1 + (var 2*var 2))) rfl

theorem spectral_denominator {x y : Int} (hx : 0 < x) (hy : 0 < y) :
    0 < response x y := by
  exact ilt_add_pos_nonneg (imul_pos_af hx hx) (pos_nonneg (imul_pos_af hy hy))

theorem storage_positive {e g x y : Int} (he : 0 < e) (hx : 0 < x) (hy : 0 < y) (hg : 0 < g) :
    0 < storage e g x y := by
  exact ilt_add_pos_nonneg (imul_pos_af he (ilt_add_pos_nonneg (imul_pos_af hx hx) (pos_nonneg (imul_pos_af
    hy hy)))) (pos_nonneg (imul_pos_af hg (imul_pos_af hx hx)))

theorem loss_positive {g x y : Int} (hg : 0 < g) (hx : 0 < x) (hy : 0 < y) :
    0 < loss g x y := by
  exact imul_pos_af (imul_pos_af hg hx) hy

theorem storage_floor {e x y g : Int} (hg : 0 < g) (hx : 0 < x) :
    e*response x y < storage e g x y := by
  apply lt_of_gap
  have e : storage e g x y - (e*response x y) = g*sq x :=
    poly_eq_of_norm (values [e, g, x, y])
      (var 0*(var 2*var 2 + (var 3*var 3)) + (var 1*(var 2*var 2)) - (var 0*(var 2*var 2 + (var 3*var
        3))))
      (var 1*(var 2*var 2)) rfl
  rw [e]
  exact imul_pos_af hg (imul_pos_af hx hx)

theorem storage_ceiling {e g x y : Int} (hg : 0 < g) (hy : 0 < y) :
    storage e g x y < (e + g)*response x y := by
  apply lt_of_gap
  have e : (e + g)*response x y - storage e g x y = g*sq y :=
    poly_eq_of_norm (values [e, g, x, y])
      ((var 0 + var 1)*(var 2*var 2 + (var 3*var 3)) - (var 0*(var 2*var 2 + (var 3*var 3)) + (var 1*(var
        2*var 2))))
      (var 1*(var 3*var 3)) rfl
  rw [e]
  exact imul_pos_af hg (imul_pos_af hy hy)

theorem storage_order {e g x y u : Int} (hg : 0 < g) (hy : 0 < y) (hxu : x < u) (hu : 0 < u) (hx : 0
    < x) :
    storage e g x y*response u y < storage e g u y*response x y := by
  apply lt_of_gap
  have e : storage e g u y*response x y - (storage e g x y*response u y) = g*sq y*(u - x)*(u + x) :=
    poly_eq_of_norm (values [e, g, u, y, x])
      ((var 0*(var 2*var 2 + (var 3*var 3)) + (var 1*(var 2*var 2)))*(var 4*var 4 + (var 3*var 3)) - ((var
        0*(var 4*var 4 + (var 3*var 3)) + (var 1*(var 4*var 4)))*(var 2*var 2 + (var 3*var 3))))
      (var 1*(var 3*var 3)*(var 2 - var 4)*(var 2 + var 4)) rfl
  rw [e]
  exact imul_pos_af (imul_pos_af (imul_pos_af hg (imul_pos_af hy hy)) (gap_pos hxu)) (ilt_add_pos_nonneg hu
    (pos_nonneg hx))

theorem loss_rising {g x y u : Int} (hg : 0 < g) (hy : 0 < y) (hxu : x < u) (hxuy : x*u < sq y) :
    loss g x y*response u y < loss g u y*response x y := by
  apply lt_of_gap
  have e : loss g u y*response x y - (loss g x y*response u y) = g*y*(u - x)*(sq y - (x*u)) :=
    poly_eq_of_norm (values [g, u, y, x])
      (var 0*var 1*var 2*(var 3*var 3 + (var 2*var 2)) - (var 0*var 3*var 2*(var 1*var 1 + (var 2*var
        2))))
      (var 0*var 2*(var 1 - var 3)*(var 2*var 2 - (var 3*var 1))) rfl
  rw [e]
  exact imul_pos_af (imul_pos_af (imul_pos_af hg hy) (gap_pos hxu)) (gap_pos hxuy)

theorem loss_falling {g u y x : Int} (hg : 0 < g) (hy : 0 < y) (hxu : x < u) (hyxu : sq y < x*u) :
    loss g u y*response x y < loss g x y*response u y := by
  apply lt_of_gap
  have e : loss g x y*response u y - (loss g u y*response x y) = g*y*(u - x)*(x*u - sq y) :=
    poly_eq_of_norm (values [g, x, y, u])
      (var 0*var 1*var 2*(var 3*var 3 + (var 2*var 2)) - (var 0*var 3*var 2*(var 1*var 1 + (var 2*var
        2))))
      (var 0*var 2*(var 3 - var 1)*(var 1*var 3 - (var 2*var 2))) rfl
  rw [e]
  exact imul_pos_af (imul_pos_af (imul_pos_af hg hy) (gap_pos hxu)) (gap_pos hyxu)

theorem tangent_rise {g x y e u : Int} (hg : 0 < g) (hy : 0 < y) (hxu : x < u) (hegxuey : (e +
    g)*x*u < e*sq y) :
    loss g x y*storage e g u y < loss g u y*storage e g x y := by
  apply lt_of_gap
  have e : loss g u y*storage e g x y - (loss g x y*storage e g u y) = g*y*(u - x)*(e*sq y - ((e + g)*x*u)) :=
    poly_eq_of_norm (values [g, u, y, e, x])
      (var 0*var 1*var 2*(var 3*(var 4*var 4 + (var 2*var 2)) + (var 0*(var 4*var 4))) - (var 0*var 4*var
        2*(var 3*(var 1*var 1 + (var 2*var 2)) + (var 0*(var 1*var 1)))))
      (var 0*var 2*(var 1 - var 4)*(var 3*(var 2*var 2) - ((var 3 + var 0)*var 4*var 1))) rfl
  rw [e]
  exact imul_pos_af (imul_pos_af (imul_pos_af hg hy) (gap_pos hxu)) (gap_pos hegxuey)

theorem tangent_fall {g u y e x : Int} (hg : 0 < g) (hy : 0 < y) (hxu : x < u) (heyegxu : e*sq y <
    (e + g)*x*u) :
    loss g u y*storage e g x y < loss g x y*storage e g u y := by
  apply lt_of_gap
  have e : loss g x y*storage e g u y - (loss g u y*storage e g x y) = g*y*(u - x)*((e + g)*x*u - (e*sq y)) :=
    poly_eq_of_norm (values [g, x, y, e, u])
      (var 0*var 1*var 2*(var 3*(var 4*var 4 + (var 2*var 2)) + (var 0*(var 4*var 4))) - (var 0*var 4*var
        2*(var 3*(var 1*var 1 + (var 2*var 2)) + (var 0*(var 1*var 1)))))
      (var 0*var 2*(var 4 - var 1)*((var 3 + var 0)*var 1*var 4 - (var 3*(var 2*var 2)))) rfl
  rw [e]
  exact imul_pos_af (imul_pos_af (imul_pos_af hg hy) (gap_pos hxu)) (gap_pos heyegxu)

theorem spring_dilution {g x y e f : Int} (hg : 0 < g) (hx : 0 < x) (hy : 0 < y) (hef : e < f) :
    loss g x y*storage e g x y < loss g x y*storage f g x y := by
  apply lt_of_gap
  have e : loss g x y*storage f g x y - (loss g x y*storage e g x y) = g*x*y*(f - e)*(sq x + sq y) :=
    poly_eq_of_norm (values [g, x, y, f, e])
      (var 0*var 1*var 2*(var 3*(var 1*var 1 + (var 2*var 2)) + (var 0*(var 1*var 1))) - (var 0*var 1*var
        2*(var 4*(var 1*var 1 + (var 2*var 2)) + (var 0*(var 1*var 1)))))
      (var 0*var 1*var 2*(var 3 - var 4)*(var 1*var 1 + (var 2*var 2))) rfl
  rw [e]
  exact imul_pos_af (imul_pos_af (imul_pos_af (imul_pos_af hg hx) hy) (gap_pos hef)) (ilt_add_pos_nonneg
    (imul_pos_af hx hx) (pos_nonneg (imul_pos_af hy hy)))

theorem cycle_dissipation {p a g x y : Int} (hp : 0 < p) (ha : 0 < a) (hg : 0 < g) (hx : 0 < x) (hy
    : 0 < y) :
    0 < cycleLoss p a g x y := by
  exact imul_pos_af (imul_pos_af hp (imul_pos_af ha ha)) (loss_positive hg hx hy)

theorem kelvin_dissipation {p a v w : Int} (hp : 0 < p) (ha : 0 < a) (hv : 0 < v) (hw : 0 < w) :
    0 < loopWork p a v w := by
  exact imul_pos_af (imul_pos_af hp (imul_pos_af ha ha)) (imul_pos_af hv hw)

theorem kelvin_loss_order {v w u : Int} (hv : 0 < v) (hwu : w < u) :
    kelvinLoss v w < kelvinLoss v u := by
  apply lt_of_gap
  have e : kelvinLoss v u - kelvinLoss v w = v*(u - w) :=
    poly_eq_of_norm (values [v, u, w])
      (var 0*var 1 - (var 0*var 2))
      (var 0*(var 1 - var 2)) rfl
  rw [e]
  exact imul_pos_af hv (gap_pos hwu)

theorem tangent_ceiling (e g x y : Int) :
    4*e*(e + g)*sq (loss g x y) ≤ sq (g*storage e g x y) := by
  apply ile_of_sub_nonneg
  have e : sq (g*storage e g x y) - (4*e*(e + g)*sq (loss g x y)) = sq (g*(e*sq y - ((e + g)*sq x))) :=
    poly_eq_of_norm (values [g, e, x, y])
      (var 0*(var 1*(var 2*var 2 + (var 3*var 3)) + (var 0*(var 2*var 2)))*(var 0*(var 1*(var 2*var 2 +
        (var 3*var 3)) + (var 0*(var 2*var 2)))) - (4*var 1*(var 1 + var 0)*(var 0*var 2*var 3*(var
        0*var 2*var 3))))
      (var 0*(var 1*(var 3*var 3) - ((var 1 + var 0)*(var 2*var 2)))*(var 0*(var 1*(var 3*var 3) - ((var 1
        + var 0)*(var 2*var 2))))) rfl
  rw [e]
  exact isq_nonneg_af _

theorem loss_tangent_positive {e g x y : Int} (he : 0 ≤ e)
    (hg : 0 < g) (hx : 0 < x) (hy : 0 < y) :
    0 < loss g x y ∧ 0 < storage e g x y :=
  ⟨loss_positive hg hx hy,
    ilt_add_nonneg_pos (imul_nonneg_af he (pos_nonneg (spectral_denominator hx hy)))
      (imul_pos_af hg (imul_pos_af hx hx))⟩

theorem loss_peak_bound {g : Int} (hg : 0 ≤ g) (x y : Int) :
    2*loss g x y ≤ g*response x y := by
  apply ile_of_sub_nonneg
  rw [off_peak_gap]
  exact imul_nonneg_af hg (isq_nonneg_af _)

theorem loss_peak_unique {g x y : Int} (hg : 0 < g) (h : x ≠ y) :
    2*loss g x y < g*response x y := by
  apply lt_of_gap
  rw [off_peak_gap]
  exact imul_pos_af hg (isq_pos_of_ne_zero_af (fun k => h (isub_eq_zero_iff.mp k)))

theorem passive_spectrum {I : Type} (arms : List I) (g x y : I → Int)
    (hg : ∀ i, 0 ≤ g i) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    0 ≤ total arms (fun i => loss (g i) (x i) (y i)) := by
  rw [← total_zero arms]
  exact total_mono arms fun i => imul_nonneg_af (imul_nonneg_af (hg i) (hx i)) (hy i)

end ExactCert10.Mechanics
