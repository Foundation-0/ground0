-- SPDX-License-Identifier: Apache-2.0
import MixedPrecisionBitnetQloraCore

/-!
# Lithography, laminates, alloy mixtures and contact mechanics

Quantities are represented by integer numerators. The ratio laws below
use cross products, with order comparisons on positive denominators.
-/

namespace ExactCert9.Materials

open PExpr Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-! ## Rayleigh optics

An aperture n/d gives a feature width k λ d/n and a focus budget
h λ d²/n². The two numerators retain the same aperture units.
-/

def width (k w d : Int) := k*w*d

def depth (h w d : Int) := h*w*d*d

def area (n : Int) := n*n

theorem rayleigh_tradeoff (h w d k : Int) :
    depth h w d*k = width k w d*h*d :=
  poly_eq_of_norm (values [h, w, d, k])
    (var 0*var 1*var 2*var 2*var 3)
    (var 3*var 1*var 2*var 0*var 2) rfl

theorem depth_width_square (k w d h : Int) :
    width k w d*width k w d*h = depth h w d*k*k*w :=
  poly_eq_of_norm (values [k, w, d, h])
    (var 0*var 1*var 2*(var 0*var 1*var 2)*var 3)
    (var 3*var 1*var 2*var 2*var 0*var 0*var 1) rfl

theorem width_units (k w s d n : Int) :
    width k w (s*d)*n = width k w d*(s*n) :=
  poly_eq_of_norm (values [k, w, s, d, n])
    (var 0*var 1*(var 2*var 3)*var 4)
    (var 0*var 1*var 3*(var 2*var 4)) rfl

theorem depth_units (h w s d n : Int) :
    depth h w (s*d)*area n = depth h w d*area (s*n) :=
  poly_eq_of_norm (values [h, w, s, d, n])
    (var 0*var 1*(var 2*var 3)*(var 2*var 3)*(var 4*var 4))
    (var 0*var 1*var 3*var 3*(var 2*var 4*(var 2*var 4))) rfl

theorem feature_ratio (k w d s n : Int) :
    width k w d*(s*n) = s*(width k w d*n) :=
  poly_eq_of_norm (values [k, w, d, s, n])
    (var 0*var 1*var 2*(var 3*var 4))
    (var 3*(var 0*var 1*var 2*var 4)) rfl

theorem focus_ratio (h w d s n : Int) :
    depth h w d*area (s*n) = s*s*(depth h w d*area n) :=
  poly_eq_of_norm (values [h, w, d, s, n])
    (var 0*var 1*var 2*var 2*(var 3*var 4*(var 3*var 4)))
    (var 3*var 3*(var 0*var 1*var 2*var 2*(var 4*var 4))) rfl

theorem immersion_balance (k s w d n : Int) :
    width k (s*w) d*n = width k w d*(s*n) :=
  poly_eq_of_norm (values [k, s, w, d, n])
    (var 0*(var 1*var 2)*var 3*var 4)
    (var 0*var 2*var 3*(var 1*var 4)) rfl

theorem immersion_focus (s h w d n : Int) :
    s*depth h (s*w) d*area n = depth h w d*area (s*n) :=
  poly_eq_of_norm (values [s, h, w, d, n])
    (var 0*(var 1*(var 0*var 2)*var 3*var 3)*(var 4*var 4))
    (var 1*var 2*var 3*var 3*(var 0*var 4*(var 0*var 4))) rfl

theorem focus_compensation (h s w d n : Int) :
    depth h (s*s*w) d*area n = depth h w d*area (s*n) :=
  poly_eq_of_norm (values [h, s, w, d, n])
    (var 0*(var 1*var 1*var 2)*var 3*var 3*(var 4*var 4))
    (var 0*var 2*var 3*var 3*(var 1*var 4*(var 1*var 4))) rfl

theorem fixed_focus_width (k s w d n : Int) :
    width k (s*s*w) d*n = s*width k w d*(s*n) :=
  poly_eq_of_norm (values [k, s, w, d, n])
    (var 0*(var 1*var 1*var 2)*var 3*var 4)
    (var 1*(var 0*var 2*var 3)*(var 1*var 4)) rfl

theorem spectral_width_shift (k w t d : Int) :
    width k (w + t) d - width k w d = k*d*t :=
  poly_eq_of_norm (values [k, w, t, d])
    (var 0*(var 1 + var 2)*var 3 - (var 0*var 1*var 3))
    (var 0*var 3*var 2) rfl

theorem spectral_depth_shift (h w t d : Int) :
    depth h (w + t) d - depth h w d = h*d*d*t :=
  poly_eq_of_norm (values [h, w, t, d])
    (var 0*(var 1 + var 2)*var 3*var 3 - (var 0*var 1*var 3*var 3))
    (var 0*var 3*var 3*var 2) rfl

theorem width_process_window (k t w d : Int) :
    width (k + t) w d - width k w d = t*w*d :=
  poly_eq_of_norm (values [k, t, w, d])
    ((var 0 + var 1)*var 2*var 3 - (var 0*var 2*var 3))
    (var 1*var 2*var 3) rfl

theorem focus_process_window (h t w d : Int) :
    depth (h + t) w d - depth h w d = t*w*d*d :=
  poly_eq_of_norm (values [h, t, w, d])
    ((var 0 + var 1)*var 2*var 3*var 3 - (var 0*var 2*var 3*var 3))
    (var 1*var 2*var 3*var 3) rfl

theorem aperture_square_growth (n t : Int) :
    area (n + t) - area n = t*(2*n + t) :=
  poly_eq_of_norm (values [n, t])
    ((var 0 + var 1)*(var 0 + var 1) - (var 0*var 0))
    (var 1*(2*var 0 + var 1)) rfl

theorem width_gap (k w d m n : Int) :
    width k w d*m - (width k w d*n) = width k w d*(m - n) :=
  poly_eq_of_norm (values [k, w, d, m, n])
    (var 0*var 1*var 2*var 3 - (var 0*var 1*var 2*var 4))
    (var 0*var 1*var 2*(var 3 - var 4)) rfl

theorem focus_gap (h w d m n : Int) :
    depth h w d*area m - (depth h w d*area n) = depth h w d*(m - n)*(m + n) :=
  poly_eq_of_norm (values [h, w, d, m, n])
    (var 0*var 1*var 2*var 2*(var 3*var 3) - (var 0*var 1*var 2*var 2*(var 4*var 4)))
    (var 0*var 1*var 2*var 2*(var 3 - var 4)*(var 3 + var 4)) rfl

theorem double_aperture (k h w d n : Int) :
    width k w d*(2*n) = 2*(width k w d*n) ∧
    depth h w d*area (2*n) = 4*(depth h w d*area n) :=
  ⟨feature_ratio k w d 2 n, focus_ratio h w d 2 n⟩

theorem width_positive {k w d : Int} (hk : 0 < k) (hw : 0 < w) (hd : 0 < d) :
    0 < width k w d := imul_pos_af (imul_pos_af hk hw) hd

theorem depth_positive {h w d : Int} (hh : 0 < h) (hw : 0 < w) (hd : 0 < d) :
    0 < depth h w d := imul_pos_af (width_positive hh hw hd) hd

theorem square_rises {n m : Int} (hn : 0 < n) (h : n < m) : area n < area m := by
  apply lt_of_gap
  have e : m*m - n*n = (m-n)*((m-n)+2*n) :=
    poly_eq_of_norm (values [m, n])
    (var 0*var 0 - (var 1*var 1))
    ((var 0 - var 1)*(var 0 - var 1 + (2*var 1))) rfl
  unfold area
  rw [e]
  exact imul_pos_af (gap_pos h)
    (ilt_add_pos_nonneg (gap_pos h) (pos_nonneg (imul_pos_af (by decide) hn)))

theorem finer_features {k w d n m : Int} (hk : 0 < k) (hw : 0 < w) (hd : 0 < d)
    (hm : n < m) : width k w d*n < width k w d*m :=
  scale_lt (width_positive hk hw hd) hm

theorem focus_loss {h w d n m : Int} (hh : 0 < h) (hw : 0 < w) (hd : 0 < d)
    (hn : 0 < n) (hm : n < m) : depth h w d*area n < depth h w d*area m :=
  scale_lt (depth_positive hh hw hd) (square_rises hn hm)

theorem no_free_doubling {h w d n : Int} (hh : 0 < h) (hw : 0 < w) (hd : 0 < d)
    (hn : 0 < n) : ¬ depth h w d*area (2*n) ≤ depth h w d*area n := by
  apply exclude_le
  apply focus_loss hh hw hd hn
  apply lt_of_gap
  rw [show 2*n-n = n from poly_eq_of_norm (values [n])
    (2*var 0 - var 0)
    (var 0) rfl]
  exact hn

theorem aperture_from_width {k w d n m : Int} (hk : 0 < k) (hw : 0 < w) (hd : 0 < d)
    (e : width k w d*m = width k w d*n) : m = n :=
  imul_cancel_ne_zero_af (pos_ne (width_positive hk hw hd)) e

/-! ## Coherent fields and mask corrections

Real and imaginary components allow phase reversal and quadrature
without trigonometric approximations.
-/

def power (x y : Int) := x*x + (y*y)

def fringe (x y u v : Int) := (x + u)*(x + u) + ((y + v)*(y + v))

def overlap (x y u v : Int) := x*u + (y*v)

def phaseSkew (x y u v : Int) := x*v - (y*u)

def mask (t e g c : Int) := t + e + (g*c)

theorem fringe_decompose (x y u v : Int) :
    fringe x y u v = power x y + power u v + (2*overlap x y u v) :=
  poly_eq_of_norm (values [x, y, u, v])
    ((var 0 + var 2)*(var 0 + var 2) + ((var 1 + var 3)*(var 1 + var 3)))
    (var 0*var 0 + (var 1*var 1) + (var 2*var 2 + (var 3*var 3)) + (2*(var 0*var 2 + (var 1*var 3)))) rfl

theorem opposite_masks (x y : Int) :
    fringe x y (-x) (-y) = 0 :=
  poly_eq_of_norm (values [x, y])
    ((var 0 + (-var 0))*(var 0 + (-var 0)) + ((var 1 + (-var 1))*(var 1 + (-var 1))))
    0 rfl

theorem in_phase_gain (x y : Int) :
    fringe x y x y = 4*power x y :=
  poly_eq_of_norm (values [x, y])
    ((var 0 + var 0)*(var 0 + var 0) + ((var 1 + var 1)*(var 1 + var 1)))
    (4*(var 0*var 0 + (var 1*var 1))) rfl

theorem quarter_turn (x y : Int) :
    fringe x y (-y) x = 2*power x y :=
  poly_eq_of_norm (values [x, y])
    ((var 0 + (-var 1))*(var 0 + (-var 1)) + ((var 1 + var 0)*(var 1 + var 0)))
    (2*(var 0*var 0 + (var 1*var 1))) rfl

theorem phase_error_floor (x y u v : Int) :
    fringe x y (u - x) (v - y) = power u v :=
  poly_eq_of_norm (values [x, y, u, v])
    ((var 0 + (var 2 - var 0))*(var 0 + (var 2 - var 0)) + ((var 1 + (var 3 - var 1))*(var 1 + (var 3 -
      var 1))))
    (var 2*var 2 + (var 3*var 3)) rfl

theorem amplitude_mismatch (a x y b : Int) :
    fringe (a*x) (a*y) (-b*x) (-b*y) = (a - b)*(a - b)*power x y :=
  poly_eq_of_norm (values [a, x, y, b])
    ((var 0*var 1 + (-var 3*var 1))*(var 0*var 1 + (-var 3*var 1)) + ((var 0*var 2 + (-var 3*var
      2))*(var 0*var 2 + (-var 3*var 2))))
    ((var 0 - var 3)*(var 0 - var 3)*(var 1*var 1 + (var 2*var 2))) rfl

theorem fringe_contrast (x y u v : Int) :
    fringe x y u v - fringe x y (-u) (-v) = 4*overlap x y u v :=
  poly_eq_of_norm (values [x, y, u, v])
    ((var 0 + var 2)*(var 0 + var 2) + ((var 1 + var 3)*(var 1 + var 3)) - ((var 0 + (-var 2))*(var 0 +
      (-var 2)) + ((var 1 + (-var 3))*(var 1 + (-var 3)))))
    (4*(var 0*var 2 + (var 1*var 3))) rfl

theorem balanced_ports (x y u v : Int) :
    fringe x y u v + fringe x y (-u) (-v) = 2*(power x y + power u v) :=
  poly_eq_of_norm (values [x, y, u, v])
    ((var 0 + var 2)*(var 0 + var 2) + ((var 1 + var 3)*(var 1 + var 3)) + ((var 0 + (-var 2))*(var 0 +
      (-var 2)) + ((var 1 + (-var 3))*(var 1 + (-var 3)))))
    (2*(var 0*var 0 + (var 1*var 1) + (var 2*var 2 + (var 3*var 3)))) rfl

theorem fringe_scale (t x y u v : Int) :
    fringe (t*x) (t*y) (t*u) (t*v) = t*t*fringe x y u v :=
  poly_eq_of_norm (values [t, x, y, u, v])
    ((var 0*var 1 + (var 0*var 3))*(var 0*var 1 + (var 0*var 3)) + ((var 0*var 2 + (var 0*var 4))*(var
      0*var 2 + (var 0*var 4))))
    (var 0*var 0*((var 1 + var 3)*(var 1 + var 3) + ((var 2 + var 4)*(var 2 + var 4)))) rfl

theorem fringe_rotation (y x v u : Int) :
    fringe (-y) x (-v) u = fringe x y u v :=
  poly_eq_of_norm (values [y, x, v, u])
    ((-var 0 + (-var 2))*(-var 0 + (-var 2)) + ((var 1 + var 3)*(var 1 + var 3)))
    ((var 1 + var 3)*(var 1 + var 3) + ((var 0 + var 2)*(var 0 + var 2))) rfl

theorem overlap_phase (x y v u : Int) :
    overlap x y (-v) u = -(phaseSkew x y u v) :=
  poly_eq_of_norm (values [x, y, v, u])
    (var 0*(-var 2) + (var 1*var 3))
    (-(var 0*var 2 - (var 1*var 3))) rfl

theorem coherence_identity (x y u v : Int) :
    power x y*power u v - sq (overlap x y u v) = sq (phaseSkew x y u v) :=
  poly_eq_of_norm (values [x, y, u, v])
    ((var 0*var 0 + (var 1*var 1))*(var 2*var 2 + (var 3*var 3)) - ((var 0*var 2 + (var 1*var 3))*(var
      0*var 2 + (var 1*var 3))))
    ((var 0*var 3 - (var 1*var 2))*(var 0*var 3 - (var 1*var 2))) rfl

theorem field_product (x u y v : Int) :
    power (x*u - (y*v)) (x*v + (y*u)) = power x y*power u v :=
  poly_eq_of_norm (values [x, u, y, v])
    ((var 0*var 1 - (var 2*var 3))*(var 0*var 1 - (var 2*var 3)) + ((var 0*var 3 + (var 2*var 1))*(var
      0*var 3 + (var 2*var 1))))
    ((var 0*var 0 + (var 2*var 2))*(var 1*var 1 + (var 3*var 3))) rfl

theorem three_beam (x u y v a b : Int) :
    fringe (x + u) (y + v) a b = fringe x y u v + fringe x y a b + fringe u v a b - power x y - power u
      v - power a b :=
  poly_eq_of_norm (values [x, u, y, v, a, b])
    ((var 0 + var 1 + var 4)*(var 0 + var 1 + var 4) + ((var 2 + var 3 + var 5)*(var 2 + var 3 + var
      5)))
    ((var 0 + var 1)*(var 0 + var 1) + ((var 2 + var 3)*(var 2 + var 3)) + ((var 0 + var 4)*(var 0 + var
      4) + ((var 2 + var 5)*(var 2 + var 5))) + ((var 1 + var 4)*(var 1 + var 4) + ((var 3 + var
      5)*(var 3 + var 5))) - (var 0*var 0 + (var 2*var 2)) - (var 1*var 1 + (var 3*var 3)) - (var
      4*var 4 + (var 5*var 5))) rfl

theorem mask_exact (t g c : Int) :
    mask t (g*c) g (-c) = t :=
  poly_eq_of_norm (values [t, g, c])
    (var 0 + (var 1*var 2) + (var 1*(-var 2)))
    (var 0) rfl

theorem mask_bias (t e g c : Int) :
    mask t e g c - t = e + (g*c) :=
  poly_eq_of_norm (values [t, e, g, c])
    (var 0 + var 1 + (var 2*var 3) - var 0)
    (var 1 + (var 2*var 3)) rfl

theorem mask_tolerance (t e g c r : Int) :
    mask t e g (c + r) - mask t e g c = g*r :=
  poly_eq_of_norm (values [t, e, g, c, r])
    (var 0 + var 1 + (var 2*(var 3 + var 4)) - (var 0 + var 1 + (var 2*var 3)))
    (var 2*var 4) rfl

theorem mask_gain_error (t g c r : Int) :
    mask t (g*c) (g + r) (-c) - t = -r*c :=
  poly_eq_of_norm (values [t, g, c, r])
    (var 0 + (var 1*var 2) + ((var 1 + var 3)*(-var 2)) - var 0)
    (-var 3*var 2) rfl

theorem mask_residual (t e g : Int) :
    mask t e g (-e) - t = (1 - g)*e :=
  poly_eq_of_norm (values [t, e, g])
    (var 0 + var 1 + (var 2*(-var 1)) - var 0)
    ((1 - var 2)*var 1) rfl

theorem mask_second_pass (t e g : Int) :
    mask t (mask t e g (-e) - t) g (-((1 - g)*e)) - t = (1 - g)*(1 - g)*e :=
  poly_eq_of_norm (values [t, e, g])
    (var 0 + (var 0 + var 1 + (var 2*(-var 1)) - var 0) + (var 2*(-((1 - var 2)*var 1))) - var 0)
    ((1 - var 2)*(1 - var 2)*var 1) rfl

theorem overlap_bound (x y u v : Int) :
    sq (overlap x y u v) ≤ power x y*power u v := by
  apply ile_of_sub_nonneg
  rw [coherence_identity]
  exact isq_nonneg_af _

theorem power_nonneg (x y : Int) : 0 ≤ power x y :=
  ile_add_nonneg (isq_nonneg_af _) (isq_nonneg_af _)

theorem dark_requires_balance {x y u v : Int} (h : fringe x y u v = 0) :
    2*overlap x y u v = -(power x y + power u v) := by
  rw [fringe_decompose] at h
  exact iadd_left_cancel (h.trans (iadd_neg_right _).symm)

theorem correction_unique {t e g c b : Int} (hg : g ≠ 0)
    (h : mask t e g c = mask t e g b) : c = b :=
  imul_cancel_ne_zero_af hg (iadd_left_cancel h)

/-! ## Through-thickness moments of a ply

The three moment functions integrate a constant reduced stiffness q
on [l,u]. Multipliers 1, 2 and 3 clear the integration denominators.
-/

def ext (q l u : Int) := q*(u - l)

def couple (q l u : Int) := q*(u*u - (l*l))

def bend (q l u : Int) := q*(u*u*u - (l*l*l))

theorem membrane_split (q l m u : Int) :
    ext q l m + ext q m u = ext q l u :=
  poly_eq_of_norm (values [q, l, m, u])
    (var 0*(var 2 - var 1) + (var 0*(var 3 - var 2)))
    (var 0*(var 3 - var 1)) rfl

theorem membrane_mirror (q u l : Int) :
    ext q (-u) (-l) = ext q l u :=
  poly_eq_of_norm (values [q, u, l])
    (var 0*(-var 2 - (-var 1)))
    (var 0*(var 1 - var 2)) rfl

theorem membrane_dilation (q t l u : Int) :
    ext q (t*l) (t*u) = t*ext q l u :=
  poly_eq_of_norm (values [q, t, l, u])
    (var 0*(var 1*var 3 - (var 1*var 2)))
    (var 1*(var 0*(var 3 - var 2))) rfl

theorem membrane_contrast (q l u r : Int) :
    ext q l u - ext r l u = ext (q - r) l u :=
  poly_eq_of_norm (values [q, l, u, r])
    (var 0*(var 2 - var 1) - (var 3*(var 2 - var 1)))
    ((var 0 - var 3)*(var 2 - var 1)) rfl

theorem coupling_split (q l m u : Int) :
    couple q l m + couple q m u = couple q l u :=
  poly_eq_of_norm (values [q, l, m, u])
    (var 0*(var 2*var 2 - (var 1*var 1)) + (var 0*(var 3*var 3 - (var 2*var 2))))
    (var 0*(var 3*var 3 - (var 1*var 1))) rfl

theorem coupling_mirror (q u l : Int) :
    couple q (-u) (-l) = -(couple q l u) :=
  poly_eq_of_norm (values [q, u, l])
    (var 0*(-var 2*(-var 2) - (-var 1*(-var 1))))
    (-(var 0*(var 1*var 1 - (var 2*var 2)))) rfl

theorem coupling_dilation (q t l u : Int) :
    couple q (t*l) (t*u) = t*t*couple q l u :=
  poly_eq_of_norm (values [q, t, l, u])
    (var 0*(var 1*var 3*(var 1*var 3) - (var 1*var 2*(var 1*var 2))))
    (var 1*var 1*(var 0*(var 3*var 3 - (var 2*var 2)))) rfl

theorem coupling_contrast (q l u r : Int) :
    couple q l u - couple r l u = couple (q - r) l u :=
  poly_eq_of_norm (values [q, l, u, r])
    (var 0*(var 2*var 2 - (var 1*var 1)) - (var 3*(var 2*var 2 - (var 1*var 1))))
    ((var 0 - var 3)*(var 2*var 2 - (var 1*var 1))) rfl

theorem bending_split (q l m u : Int) :
    bend q l m + bend q m u = bend q l u :=
  poly_eq_of_norm (values [q, l, m, u])
    (var 0*(var 2*var 2*var 2 - (var 1*var 1*var 1)) + (var 0*(var 3*var 3*var 3 - (var 2*var 2*var
      2))))
    (var 0*(var 3*var 3*var 3 - (var 1*var 1*var 1))) rfl

theorem bending_mirror (q u l : Int) :
    bend q (-u) (-l) = bend q l u :=
  poly_eq_of_norm (values [q, u, l])
    (var 0*(-var 2*(-var 2)*(-var 2) - (-var 1*(-var 1)*(-var 1))))
    (var 0*(var 1*var 1*var 1 - (var 2*var 2*var 2))) rfl

theorem bending_dilation (q t l u : Int) :
    bend q (t*l) (t*u) = t*t*t*bend q l u :=
  poly_eq_of_norm (values [q, t, l, u])
    (var 0*(var 1*var 3*(var 1*var 3)*(var 1*var 3) - (var 1*var 2*(var 1*var 2)*(var 1*var 2))))
    (var 1*var 1*var 1*(var 0*(var 3*var 3*var 3 - (var 2*var 2*var 2)))) rfl

theorem bending_contrast (q l u r : Int) :
    bend q l u - bend r l u = bend (q - r) l u :=
  poly_eq_of_norm (values [q, l, u, r])
    (var 0*(var 2*var 2*var 2 - (var 1*var 1*var 1)) - (var 3*(var 2*var 2*var 2 - (var 1*var 1*var
      1))))
    ((var 0 - var 3)*(var 2*var 2*var 2 - (var 1*var 1*var 1))) rfl

theorem first_centroid (q l u : Int) :
    couple q l u = (l + u)*ext q l u :=
  poly_eq_of_norm (values [q, l, u])
    (var 0*(var 2*var 2 - (var 1*var 1)))
    ((var 1 + var 2)*(var 0*(var 2 - var 1))) rfl

theorem second_centroid (q l u : Int) :
    bend q l u = (l*l + (l*u) + (u*u))*ext q l u :=
  poly_eq_of_norm (values [q, l, u])
    (var 0*(var 2*var 2*var 2 - (var 1*var 1*var 1)))
    ((var 1*var 1 + (var 1*var 2) + (var 2*var 2))*(var 0*(var 2 - var 1))) rfl

theorem neutral_ply (q t : Int) :
    couple q (-t) t = 0 :=
  poly_eq_of_norm (values [q, t])
    (var 0*(var 1*var 1 - (-var 1*(-var 1))))
    0 rfl

theorem parallel_axis (q l u : Int) :
    4*bend q l u = ext q l u*((u - l)*(u - l) + (3*(u + l)*(u + l))) :=
  poly_eq_of_norm (values [q, l, u])
    (4*(var 0*(var 2*var 2*var 2 - (var 1*var 1*var 1))))
    (var 0*(var 2 - var 1)*((var 2 - var 1)*(var 2 - var 1) + (3*(var 2 + var 1)*(var 2 + var 1)))) rfl

theorem membrane_translation (q l c u : Int) :
    ext q (l + c) (u + c) = ext q l u :=
  poly_eq_of_norm (values [q, l, c, u])
    (var 0*(var 3 + var 2 - (var 1 + var 2)))
    (var 0*(var 3 - var 1)) rfl

theorem coupling_translation (q l c u : Int) :
    couple q (l + c) (u + c) = couple q l u + (2*c*ext q l u) :=
  poly_eq_of_norm (values [q, l, c, u])
    (var 0*((var 3 + var 2)*(var 3 + var 2) - ((var 1 + var 2)*(var 1 + var 2))))
    (var 0*(var 3*var 3 - (var 1*var 1)) + (2*var 2*(var 0*(var 3 - var 1)))) rfl

theorem bending_translation (q l c u : Int) :
    bend q (l + c) (u + c) = bend q l u + (3*c*couple q l u) + (3*c*c*ext q l u) :=
  poly_eq_of_norm (values [q, l, c, u])
    (var 0*((var 3 + var 2)*(var 3 + var 2)*(var 3 + var 2) - ((var 1 + var 2)*(var 1 + var 2)*(var 1 +
      var 2))))
    (var 0*(var 3*var 3*var 3 - (var 1*var 1*var 1)) + (3*var 2*(var 0*(var 3*var 3 - (var 1*var 1)))) +
      (3*var 2*var 2*(var 0*(var 3 - var 1)))) rfl

theorem symmetric_ext (q t : Int) :
    ext q (-t) t = 2*q*t :=
  poly_eq_of_norm (values [q, t])
    (var 0*(var 1 - (-var 1)))
    (2*var 0*var 1) rfl

theorem symmetric_bend (q t : Int) :
    bend q (-t) t = 2*q*t*t*t :=
  poly_eq_of_norm (values [q, t])
    (var 0*(var 1*var 1*var 1 - (-var 1*(-var 1)*(-var 1))))
    (2*var 0*var 1*var 1*var 1) rfl

theorem cross_ply_ext (q t r : Int) :
    ext q (-t) 0 + ext r 0 t = (q + r)*t :=
  poly_eq_of_norm (values [q, t, r])
    (var 0*(0 - (-var 1)) + (var 2*(var 1 - 0)))
    ((var 0 + var 2)*var 1) rfl

theorem cross_ply_couple (q t r : Int) :
    couple q (-t) 0 + couple r 0 t = (r - q)*t*t :=
  poly_eq_of_norm (values [q, t, r])
    (var 0*(0*0 - (-var 1*(-var 1))) + (var 2*(var 1*var 1 - (0*0))))
    ((var 2 - var 0)*var 1*var 1) rfl

theorem cross_ply_bend (q t r : Int) :
    bend q (-t) 0 + bend r 0 t = (q + r)*t*t*t :=
  poly_eq_of_norm (values [q, t, r])
    (var 0*(0*0*0 - (-var 1*(-var 1)*(-var 1))) + (var 2*(var 1*var 1*var 1 - (0*0*0))))
    ((var 0 + var 2)*var 1*var 1*var 1) rfl

theorem core_skins_ext (r t q u : Int) :
    ext r (-t) t + ext q (-u) (-t) + ext q t u = 2*(q*u + ((r - q)*t)) :=
  poly_eq_of_norm (values [r, t, q, u])
    (var 0*(var 1 - (-var 1)) + (var 2*(-var 1 - (-var 3))) + (var 2*(var 3 - var 1)))
    (2*(var 2*var 3 + ((var 0 - var 2)*var 1))) rfl

theorem core_skins_bend (r t q u : Int) :
    bend r (-t) t + bend q (-u) (-t) + bend q t u = 2*(q*u*u*u + ((r - q)*t*t*t)) :=
  poly_eq_of_norm (values [r, t, q, u])
    (var 0*(var 1*var 1*var 1 - (-var 1*(-var 1)*(-var 1))) + (var 2*(-var 1*(-var 1)*(-var 1) - (-var
      3*(-var 3)*(-var 3)))) + (var 2*(var 3*var 3*var 3 - (var 1*var 1*var 1))))
    (2*(var 2*var 3*var 3*var 3 + ((var 0 - var 2)*var 1*var 1*var 1))) rfl

theorem membrane_strict {q l u : Int} (hq : 0 < q) (h : l < u) : 0 < ext q l u :=
  imul_pos_af hq (gap_pos h)

theorem cross_ply_senses_contrast {r q t : Int} (h : q < r) (ht : t ≠ 0) :
    0 < couple q (-t) 0 + couple r 0 t := by
  rw [cross_ply_couple, imul_assoc]
  exact imul_pos_af (gap_pos h) (isq_pos_of_ne_zero_af ht)

/-- Each ply carries a symmetric matrix on any index type. -/
structure Ply (I : Type) where
  q : I → I → Int
  symm : ∀ i j, q i j = q j i
  lo : Int
  hi : Int

variable {I : Type}

def mirror (p : Ply I) : Ply I := { p with lo := -p.hi, hi := -p.lo }

def reflect : List (Ply I) → List (Ply I)
  | [] => []
  | p::ps => reflect ps ++ [mirror p]

def block (f : Int → Int → Int → Int) (ps : List (Ply I)) (i j : I) :=
  total ps (fun p => f (p.q i j) p.lo p.hi)

def A (ps : List (Ply I)) := block ext ps
def B2 (ps : List (Ply I)) := block couple ps
def D3 (ps : List (Ply I)) := block bend ps

theorem block_symmetric (f : Int → Int → Int → Int) (ps : List (Ply I)) (i j : I) :
    block f ps i j = block f ps j i :=
  total_congr ps (fun p => congrArg (fun q => f q p.lo p.hi) (p.symm i j))

theorem abd_symmetry (ps : List (Ply I)) (i j : I) :
    A ps i j = A ps j i ∧ B2 ps i j = B2 ps j i ∧ D3 ps i j = D3 ps j i :=
  ⟨block_symmetric _ ps _ _, block_symmetric _ ps _ _, block_symmetric _ ps _ _⟩

theorem block_append (f : Int → Int → Int → Int) (ps qs : List (Ply I)) (i j : I) :
    block f (ps ++ qs) i j = block f ps i j + block f qs i j := by
  induction ps with
  | nil => exact (izero_add _).symm
  | cons p ps ih =>
    exact (congrArg (f (p.q i j) p.lo p.hi + ·) ih).trans (iadd_assoc _ _ _).symm

theorem mirror_twice (p : Ply I) : mirror (mirror p) = p := by
  unfold mirror
  rw [ineg_neg, ineg_neg]

theorem add_skin (f : Int → Int → Int → Int) (ps : List (Ply I)) (p : Ply I) (i j : I) :
    block f (ps ++ [p]) i j = f (p.q i j) p.lo p.hi + block f ps i j := by
  rw [block_append, iadd_comm]
  exact congrArg (· + block f ps i j) (iadd_zero _)

theorem reflect_membrane (ps : List (Ply I)) (i j : I) :
    A (reflect ps) i j = A ps i j := by
  unfold A
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [reflect, add_skin, ih]
    change ext (p.q i j) (-p.hi) (-p.lo) + block ext ps i j =
      (ext (p.q i j) p.lo p.hi + block ext ps i j)
    rw [membrane_mirror]

theorem reflect_coupling (ps : List (Ply I)) (i j : I) :
    B2 (reflect ps) i j = -B2 ps i j := by
  unfold B2
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [reflect, add_skin, ih]
    change couple (p.q i j) (-p.hi) (-p.lo) + -block couple ps i j =
      -(couple (p.q i j) p.lo p.hi + block couple ps i j)
    rw [coupling_mirror, ineg_add]

theorem reflect_bending (ps : List (Ply I)) (i j : I) :
    D3 (reflect ps) i j = D3 ps i j := by
  unfold D3
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [reflect, add_skin, ih]
    change bend (p.q i j) (-p.hi) (-p.lo) + block bend ps i j =
      (bend (p.q i j) p.lo p.hi + block bend ps i j)
    rw [bending_mirror]

/-- Reflection reverses the order and maps [l,u] to [−u,−l].
Equality includes equality of the reduced stiffnesses on opposite plies. -/
theorem symmetric_layup {ps : List (Ply I)} (h : reflect ps = ps) (i j : I) :
    B2 ps i j = 0 := by
  have e := reflect_coupling ps i j
  rw [h] at e
  apply imul_cancel_ne_zero_af (k := 2) (by decide)
  rw [imul_zero, itwo_mul]
  exact (congrArg (B2 ps i j + ·) e).trans (iadd_neg_right _)

theorem paired_stack (ps : List (Ply I)) (i j : I) :
    B2 (ps ++ reflect ps) i j = 0 := by
  rw [B2, block_append]
  exact (congrArg (B2 ps i j + ·) (reflect_coupling ps i j)).trans (iadd_neg_right _)

theorem paired_rigidity (ps : List (Ply I)) (i j : I) :
    D3 (ps ++ reflect ps) i j = 2*D3 ps i j := by
  rw [D3, block_append, itwo_mul]
  exact congrArg (D3 ps i j + ·) (reflect_bending ps i j)

def orthotropic (q r : Int) (i j : Bool) : Int :=
  cond i (cond j r 0) (cond j 0 q)

theorem orthotropic_symm (q r : Int) (i j : Bool) :
    orthotropic q r i j = orthotropic q r j i := by cases i <;> cases j <;> rfl

def crossPly (q r t : Int) : List (Ply Bool) :=
  [⟨orthotropic q r, orthotropic_symm q r, -t, 0⟩,
   ⟨orthotropic r q, orthotropic_symm r q, 0, t⟩]

theorem cross_ply_B11 (q r t : Int) :
    B2 (crossPly q r t) false false = (r-q)*t*t := by
  change couple q (-t) 0 + (couple r 0 t + 0) = _
  rw [iadd_zero, cross_ply_couple]

theorem cross_ply_trace (q r t : Int) :
    B2 (crossPly q r t) false false + B2 (crossPly q r t) true true = 0 := by
  rw [cross_ply_B11]
  change (r-q)*t*t + (couple r (-t) 0 + (couple q 0 t + 0)) = 0
  rw [iadd_zero, cross_ply_couple]
  exact poly_eq_of_norm (values [r, q, t])
    ((var 0 - var 1)*var 2*var 2 + ((var 1 - var 0)*var 2*var 2))
    0 rfl

theorem antisymmetric_witness :
    B2 (crossPly 11 3 2) false false = -32 ∧ B2 (crossPly 11 3 2) false false ≠ 0 := by
  rw [cross_ply_B11]
  decide

/-! ## Generalized force, moment and elastic energy in a strain mode

Here a,b,d stand for the unscaled stiffness entries. -/

def force (a b e k : Int) := a*e + (b*k)

def moment (b d e k : Int) := b*e + (d*k)

def work (a b d e k : Int) := e*force a b e k + (k*moment b d e k)

def stiffDet (a b d : Int) := a*d - (b*b)

theorem work_decomposition (a b d e k : Int) :
    work a b d e k = a*e*e + (2*b*e*k) + (d*k*k) :=
  poly_eq_of_norm (values [a, b, d, e, k])
    (var 3*(var 0*var 3 + (var 1*var 4)) + (var 4*(var 1*var 3 + (var 2*var 4))))
    (var 0*var 3*var 3 + (2*var 1*var 3*var 4) + (var 2*var 4*var 4)) rfl

theorem betti_reciprocity (u a b e k v d : Int) :
    u*force a b e k + (v*moment b d e k) = e*force a b u v + (k*moment b d u v) :=
  poly_eq_of_norm (values [u, a, b, e, k, v, d])
    (var 0*(var 1*var 3 + (var 2*var 4)) + (var 5*(var 2*var 3 + (var 6*var 4))))
    (var 3*(var 1*var 0 + (var 2*var 5)) + (var 4*(var 2*var 0 + (var 6*var 5)))) rfl

theorem strain_superposition (a b e u k v : Int) :
    force a b (e + u) (k + v) = force a b e k + force a b u v :=
  poly_eq_of_norm (values [a, b, e, u, k, v])
    (var 0*(var 2 + var 3) + (var 1*(var 4 + var 5)))
    (var 0*var 2 + (var 1*var 4) + (var 0*var 3 + (var 1*var 5))) rfl

theorem curvature_superposition (b d e u k v : Int) :
    moment b d (e + u) (k + v) = moment b d e k + moment b d u v :=
  poly_eq_of_norm (values [b, d, e, u, k, v])
    (var 0*(var 2 + var 3) + (var 1*(var 4 + var 5)))
    (var 0*var 2 + (var 1*var 4) + (var 0*var 3 + (var 1*var 5))) rfl

theorem work_parallelogram (a b d e u k v : Int) :
    work a b d (e + u) (k + v) + work a b d (e - u) (k - v) = 2*(work a b d e k + work a b d u v) :=
  poly_eq_of_norm (values [a, b, d, e, u, k, v])
    ((var 3 + var 4)*(var 0*(var 3 + var 4) + (var 1*(var 5 + var 6))) + ((var 5 + var 6)*(var 1*(var 3
      + var 4) + (var 2*(var 5 + var 6)))) + ((var 3 - var 4)*(var 0*(var 3 - var 4) + (var 1*(var 5
      - var 6))) + ((var 5 - var 6)*(var 1*(var 3 - var 4) + (var 2*(var 5 - var 6))))))
    (2*(var 3*(var 0*var 3 + (var 1*var 5)) + (var 5*(var 1*var 3 + (var 2*var 5))) + (var 4*(var 0*var
      4 + (var 1*var 6)) + (var 6*(var 1*var 4 + (var 2*var 6)))))) rfl

theorem work_polarization (a b d e u k v : Int) :
    work a b d (e + u) (k + v) - work a b d (e - u) (k - v) = 4*(u*force a b e k + (v*moment b d e k))
      :=
  poly_eq_of_norm (values [a, b, d, e, u, k, v])
    ((var 3 + var 4)*(var 0*(var 3 + var 4) + (var 1*(var 5 + var 6))) + ((var 5 + var 6)*(var 1*(var 3
      + var 4) + (var 2*(var 5 + var 6)))) - ((var 3 - var 4)*(var 0*(var 3 - var 4) + (var 1*(var 5
      - var 6))) + ((var 5 - var 6)*(var 1*(var 3 - var 4) + (var 2*(var 5 - var 6))))))
    (4*(var 4*(var 0*var 3 + (var 1*var 5)) + (var 6*(var 1*var 3 + (var 2*var 5))))) rfl

theorem membrane_schur (a b d e k : Int) :
    a*work a b d e k = sq (force a b e k) + (stiffDet a b d*sq k) :=
  poly_eq_of_norm (values [a, b, d, e, k])
    (var 0*(var 3*(var 0*var 3 + (var 1*var 4)) + (var 4*(var 1*var 3 + (var 2*var 4)))))
    ((var 0*var 3 + (var 1*var 4))*(var 0*var 3 + (var 1*var 4)) + ((var 0*var 2 - (var 1*var 1))*(var
      4*var 4))) rfl

theorem bending_schur (d a b e k : Int) :
    d*work a b d e k = sq (moment b d e k) + (stiffDet a b d*sq e) :=
  poly_eq_of_norm (values [d, a, b, e, k])
    (var 0*(var 3*(var 1*var 3 + (var 2*var 4)) + (var 4*(var 2*var 3 + (var 0*var 4)))))
    ((var 2*var 3 + (var 0*var 4))*(var 2*var 3 + (var 0*var 4)) + ((var 1*var 0 - (var 2*var 2))*(var
      3*var 3))) rfl

theorem invert_strain (d a b e k : Int) :
    d*force a b e k - (b*moment b d e k) = stiffDet a b d*e :=
  poly_eq_of_norm (values [d, a, b, e, k])
    (var 0*(var 1*var 3 + (var 2*var 4)) - (var 2*(var 2*var 3 + (var 0*var 4))))
    ((var 1*var 0 - (var 2*var 2))*var 3) rfl

theorem invert_curvature (a b d e k : Int) :
    a*moment b d e k - (b*force a b e k) = stiffDet a b d*k :=
  poly_eq_of_norm (values [a, b, d, e, k])
    (var 0*(var 1*var 3 + (var 2*var 4)) - (var 1*(var 0*var 3 + (var 1*var 4))))
    ((var 0*var 2 - (var 1*var 1))*var 4) rfl

theorem neutral_axis (a b t : Int) :
    force a b (-b*t) (a*t) = 0 :=
  poly_eq_of_norm (values [a, b, t])
    (var 0*(-var 1*var 2) + (var 1*(var 0*var 2)))
    0 rfl

theorem neutral_axis_moment (b d t a : Int) :
    moment b d (-b*t) (a*t) = stiffDet a b d*t :=
  poly_eq_of_norm (values [b, d, t, a])
    (var 0*(-var 0*var 2) + (var 1*(var 3*var 2)))
    ((var 3*var 1 - (var 0*var 0))*var 2) rfl

theorem compliance_energy (d b a e k : Int) :
    work d (-b) a (force a b e k) (moment b d e k) = stiffDet a b d*work a b d e k :=
  poly_eq_of_norm (values [d, b, a, e, k])
    ((var 2*var 3 + (var 1*var 4))*(var 0*(var 2*var 3 + (var 1*var 4)) + (-var 1*(var 1*var 3 + (var
      0*var 4)))) + ((var 1*var 3 + (var 0*var 4))*(-var 1*(var 2*var 3 + (var 1*var 4)) + (var
      2*(var 1*var 3 + (var 0*var 4))))))
    ((var 2*var 0 - (var 1*var 1))*(var 3*(var 2*var 3 + (var 1*var 4)) + (var 4*(var 1*var 3 + (var
      0*var 4))))) rfl

theorem origin_invariance (a b c d : Int) :
    stiffDet a (b + (c*a)) (d + (2*c*b) + (c*c*a)) = stiffDet a b d :=
  poly_eq_of_norm (values [a, b, c, d])
    (var 0*(var 3 + (2*var 2*var 1) + (var 2*var 2*var 0)) - ((var 1 + (var 2*var 0))*(var 1 + (var
      2*var 0))))
    (var 0*var 3 - (var 1*var 1)) rfl

theorem translated_work (a b c d e k : Int) :
    work a (b + (c*a)) (d + (2*c*b) + (c*c*a)) (e - (c*k)) k = work a b d e k :=
  poly_eq_of_norm (values [a, b, c, d, e, k])
    ((var 4 - (var 2*var 5))*(var 0*(var 4 - (var 2*var 5)) + ((var 1 + (var 2*var 0))*var 5)) + (var
      5*((var 1 + (var 2*var 0))*(var 4 - (var 2*var 5)) + ((var 3 + (2*var 2*var 1) + (var 2*var
      2*var 0))*var 5))))
    (var 4*(var 0*var 4 + (var 1*var 5)) + (var 5*(var 1*var 4 + (var 3*var 5)))) rfl

theorem reflection_work (a b d e k : Int) :
    work a (-b) d e (-k) = work a b d e k :=
  poly_eq_of_norm (values [a, b, d, e, k])
    (var 3*(var 0*var 3 + (-var 1*(-var 4))) + (-var 4*(-var 1*var 3 + (var 2*(-var 4)))))
    (var 3*(var 0*var 3 + (var 1*var 4)) + (var 4*(var 1*var 3 + (var 2*var 4)))) rfl

/-! ## Tsai–Wu in plane stress

The linear terms distinguish tension from compression. Positivity of the
quadratic part alone does not imply positivity of the entire index.
-/

def quad (a b d c x y z : Int) := a*x*x + (2*b*x*y) + (d*y*y) + (c*z*z)

def bias (f g x y : Int) := f*x + (g*y)

def indexTW (f g a b d c x y z : Int) := bias f g x y + quad a b d c x y z

theorem quadratic_square (a b d c x y z : Int) :
    a*quad a b d c x y z = sq (a*x + (b*y)) + (stiffDet a b d*sq y) + (a*c*sq z) :=
  poly_eq_of_norm (values [a, b, d, c, x, y, z])
    (var 0*(var 0*var 4*var 4 + (2*var 1*var 4*var 5) + (var 2*var 5*var 5) + (var 3*var 6*var 6)))
    ((var 0*var 4 + (var 1*var 5))*(var 0*var 4 + (var 1*var 5)) + ((var 0*var 2 - (var 1*var 1))*(var
      5*var 5)) + (var 0*var 3*(var 6*var 6))) rfl

theorem quadratic_dilation (a b d c t x y z : Int) :
    quad a b d c (t*x) (t*y) (t*z) = sq t*quad a b d c x y z :=
  poly_eq_of_norm (values [a, b, d, c, t, x, y, z])
    (var 0*(var 4*var 5)*(var 4*var 5) + (2*var 1*(var 4*var 5)*(var 4*var 6)) + (var 2*(var 4*var
      6)*(var 4*var 6)) + (var 3*(var 4*var 7)*(var 4*var 7)))
    (var 4*var 4*(var 0*var 5*var 5 + (2*var 1*var 5*var 6) + (var 2*var 6*var 6) + (var 3*var 7*var
      7))) rfl

theorem quadratic_exchange (a b d c y x z : Int) :
    quad a b d c y x z = quad d b a c x y z :=
  poly_eq_of_norm (values [a, b, d, c, y, x, z])
    (var 0*var 4*var 4 + (2*var 1*var 4*var 5) + (var 2*var 5*var 5) + (var 3*var 6*var 6))
    (var 2*var 5*var 5 + (2*var 1*var 5*var 4) + (var 0*var 4*var 4) + (var 3*var 6*var 6)) rfl

theorem quadratic_interaction (a b d c x y z : Int) :
    quad a b d c x y z - quad a (-b) d c x y z = 4*b*x*y :=
  poly_eq_of_norm (values [a, b, d, c, x, y, z])
    (var 0*var 4*var 4 + (2*var 1*var 4*var 5) + (var 2*var 5*var 5) + (var 3*var 6*var 6) - (var 0*var
      4*var 4 + (2*(-var 1)*var 4*var 5) + (var 2*var 5*var 5) + (var 3*var 6*var 6)))
    (4*var 1*var 4*var 5) rfl

theorem tw_scale (f g a b d c t x y z : Int) :
    indexTW f g a b d c (t*x) (t*y) (t*z) = t*bias f g x y + (sq t*quad a b d c x y z) :=
  poly_eq_of_norm (values [f, g, a, b, d, c, t, x, y, z])
    (var 0*(var 6*var 7) + (var 1*(var 6*var 8)) + (var 2*(var 6*var 7)*(var 6*var 7) + (2*var 3*(var
      6*var 7)*(var 6*var 8)) + (var 4*(var 6*var 8)*(var 6*var 8)) + (var 5*(var 6*var 9)*(var
      6*var 9))))
    (var 6*(var 0*var 7 + (var 1*var 8)) + (var 6*var 6*(var 2*var 7*var 7 + (2*var 3*var 7*var 8) +
      (var 4*var 8*var 8) + (var 5*var 9*var 9)))) rfl

theorem tw_scale_margin (f g a b d c t x y z : Int) :
    indexTW f g a b d c (t*x) (t*y) (t*z) - (t*indexTW f g a b d c x y z) = t*(t - 1)*quad a b d c x y z
      :=
  poly_eq_of_norm (values [f, g, a, b, d, c, t, x, y, z])
    (var 0*(var 6*var 7) + (var 1*(var 6*var 8)) + (var 2*(var 6*var 7)*(var 6*var 7) + (2*var 3*(var
      6*var 7)*(var 6*var 8)) + (var 4*(var 6*var 8)*(var 6*var 8)) + (var 5*(var 6*var 9)*(var
      6*var 9))) - (var 6*(var 0*var 7 + (var 1*var 8) + (var 2*var 7*var 7 + (2*var 3*var 7*var 8)
      + (var 4*var 8*var 8) + (var 5*var 9*var 9)))))
    (var 6*(var 6 - 1)*(var 2*var 7*var 7 + (2*var 3*var 7*var 8) + (var 4*var 8*var 8) + (var 5*var
      9*var 9))) rfl

theorem tw_shear_reversal (f g a b d c x y z : Int) :
    indexTW f g a b d c x y (-z) = indexTW f g a b d c x y z :=
  poly_eq_of_norm (values [f, g, a, b, d, c, x, y, z])
    (var 0*var 6 + (var 1*var 7) + (var 2*var 6*var 6 + (2*var 3*var 6*var 7) + (var 4*var 7*var 7) +
      (var 5*(-var 8)*(-var 8))))
    (var 0*var 6 + (var 1*var 7) + (var 2*var 6*var 6 + (2*var 3*var 6*var 7) + (var 4*var 7*var 7) +
      (var 5*var 8*var 8))) rfl

theorem tw_load_reversal (f g a b d c x y z : Int) :
    indexTW f g a b d c (-x) (-y) (-z) = indexTW (-f) (-g) a b d c x y z :=
  poly_eq_of_norm (values [f, g, a, b, d, c, x, y, z])
    (var 0*(-var 6) + (var 1*(-var 7)) + (var 2*(-var 6)*(-var 6) + (2*var 3*(-var 6)*(-var 7)) + (var
      4*(-var 7)*(-var 7)) + (var 5*(-var 8)*(-var 8))))
    (-var 0*var 6 + (-var 1*var 7) + (var 2*var 6*var 6 + (2*var 3*var 6*var 7) + (var 4*var 7*var 7) +
      (var 5*var 8*var 8))) rfl

theorem tw_even (f g a b d c x y z : Int) :
    indexTW f g a b d c x y z + indexTW f g a b d c (-x) (-y) (-z) = 2*quad a b d c x y z :=
  poly_eq_of_norm (values [f, g, a, b, d, c, x, y, z])
    (var 0*var 6 + (var 1*var 7) + (var 2*var 6*var 6 + (2*var 3*var 6*var 7) + (var 4*var 7*var 7) +
      (var 5*var 8*var 8)) + (var 0*(-var 6) + (var 1*(-var 7)) + (var 2*(-var 6)*(-var 6) + (2*var
      3*(-var 6)*(-var 7)) + (var 4*(-var 7)*(-var 7)) + (var 5*(-var 8)*(-var 8)))))
    (2*(var 2*var 6*var 6 + (2*var 3*var 6*var 7) + (var 4*var 7*var 7) + (var 5*var 8*var 8))) rfl

theorem tw_odd (f g a b d c x y z : Int) :
    indexTW f g a b d c x y z - indexTW f g a b d c (-x) (-y) (-z) = 2*bias f g x y :=
  poly_eq_of_norm (values [f, g, a, b, d, c, x, y, z])
    (var 0*var 6 + (var 1*var 7) + (var 2*var 6*var 6 + (2*var 3*var 6*var 7) + (var 4*var 7*var 7) +
      (var 5*var 8*var 8)) - (var 0*(-var 6) + (var 1*(-var 7)) + (var 2*(-var 6)*(-var 6) + (2*var
      3*(-var 6)*(-var 7)) + (var 4*(-var 7)*(-var 7)) + (var 5*(-var 8)*(-var 8)))))
    (2*(var 0*var 6 + (var 1*var 7))) rfl

theorem tw_origin (f g a b d c : Int) :
    indexTW f g a b d c 0 0 0 = 0 :=
  poly_eq_of_norm (values [f, g, a, b, d, c])
    (var 0*0 + (var 1*0) + (var 2*0*0 + (2*var 3*0*0) + (var 4*0*0) + (var 5*0*0)))
    0 rfl

theorem tw_shear (f g a b d c z : Int) :
    indexTW f g a b d c 0 0 z = c*z*z :=
  poly_eq_of_norm (values [f, g, a, b, d, c, z])
    (var 0*0 + (var 1*0) + (var 2*0*0 + (2*var 3*0*0) + (var 4*0*0) + (var 5*var 6*var 6)))
    (var 5*var 6*var 6) rfl

theorem tw_axial (f g a b d c x : Int) :
    indexTW f g a b d c x 0 0 = x*(f + (a*x)) :=
  poly_eq_of_norm (values [f, g, a, b, d, c, x])
    (var 0*var 6 + (var 1*0) + (var 2*var 6*var 6 + (2*var 3*var 6*0) + (var 4*0*0) + (var 5*0*0)))
    (var 6*(var 0 + (var 2*var 6))) rfl

theorem tw_biaxial (f g a b d c x : Int) :
    indexTW f g a b d c x x 0 = x*(f + g + ((a + (2*b) + d)*x)) :=
  poly_eq_of_norm (values [f, g, a, b, d, c, x])
    (var 0*var 6 + (var 1*var 6) + (var 2*var 6*var 6 + (2*var 3*var 6*var 6) + (var 4*var 6*var 6) +
      (var 5*0*0)))
    (var 6*(var 0 + var 1 + ((var 2 + (2*var 3) + var 4)*var 6))) rfl

theorem tw_deviatoric (f g a b d c x : Int) :
    indexTW f g a b d c x (-x) 0 = x*(f - g + ((a - (2*b) + d)*x)) :=
  poly_eq_of_norm (values [f, g, a, b, d, c, x])
    (var 0*var 6 + (var 1*(-var 6)) + (var 2*var 6*var 6 + (2*var 3*var 6*(-var 6)) + (var 4*(-var
      6)*(-var 6)) + (var 5*0*0)))
    (var 6*(var 0 - var 1 + ((var 2 - (2*var 3) + var 4)*var 6))) rfl

theorem tw_strength_factor (r t x : Int) :
    indexTW (r - t) 0 1 0 0 0 x 0 0 - (r*t) = (x - t)*(x + r) :=
  poly_eq_of_norm (values [r, t, x])
    ((var 0 - var 1)*var 2 + (0*0) + (1*var 2*var 2 + (2*0*var 2*0) + (0*0*0) + (0*0*0)) - (var 0*var
      1))
    ((var 2 - var 1)*(var 2 + var 0)) rfl

theorem tw_uniaxial_tension (r t : Int) :
    indexTW (r - t) 0 1 0 0 0 t 0 0 = r*t :=
  poly_eq_of_norm (values [r, t])
    ((var 0 - var 1)*var 1 + (0*0) + (1*var 1*var 1 + (2*0*var 1*0) + (0*0*0) + (0*0*0)))
    (var 0*var 1) rfl

theorem tw_uniaxial_compression (r t : Int) :
    indexTW (r - t) 0 1 0 0 0 (-r) 0 0 = r*t :=
  poly_eq_of_norm (values [r, t])
    ((var 0 - var 1)*(-var 0) + (0*0) + (1*(-var 0)*(-var 0) + (2*0*(-var 0)*0) + (0*0*0) + (0*0*0)))
    (var 0*var 1) rfl

theorem tw_tangent_x (f g a b d c x h y z : Int) :
    indexTW f g a b d c (x + h) y z - indexTW f g a b d c (x - h) y z = 2*h*(f + (2*a*x) + (2*b*y)) :=
  poly_eq_of_norm (values [f, g, a, b, d, c, x, h, y, z])
    (var 0*(var 6 + var 7) + (var 1*var 8) + (var 2*(var 6 + var 7)*(var 6 + var 7) + (2*var 3*(var 6 +
      var 7)*var 8) + (var 4*var 8*var 8) + (var 5*var 9*var 9)) - (var 0*(var 6 - var 7) + (var
      1*var 8) + (var 2*(var 6 - var 7)*(var 6 - var 7) + (2*var 3*(var 6 - var 7)*var 8) + (var
      4*var 8*var 8) + (var 5*var 9*var 9))))
    (2*var 7*(var 0 + (2*var 2*var 6) + (2*var 3*var 8))) rfl

theorem tw_tangent_y (f g a b d c x y h z : Int) :
    indexTW f g a b d c x (y + h) z - indexTW f g a b d c x (y - h) z = 2*h*(g + (2*b*x) + (2*d*y)) :=
  poly_eq_of_norm (values [f, g, a, b, d, c, x, y, h, z])
    (var 0*var 6 + (var 1*(var 7 + var 8)) + (var 2*var 6*var 6 + (2*var 3*var 6*(var 7 + var 8)) + (var
      4*(var 7 + var 8)*(var 7 + var 8)) + (var 5*var 9*var 9)) - (var 0*var 6 + (var 1*(var 7 - var
      8)) + (var 2*var 6*var 6 + (2*var 3*var 6*(var 7 - var 8)) + (var 4*(var 7 - var 8)*(var 7 -
      var 8)) + (var 5*var 9*var 9))))
    (2*var 8*(var 1 + (2*var 3*var 6) + (2*var 4*var 7))) rfl

theorem tw_shear_increment (f g a b d c x y z h : Int) :
    indexTW f g a b d c x y (z + h) - indexTW f g a b d c x y z = c*h*(2*z + h) :=
  poly_eq_of_norm (values [f, g, a, b, d, c, x, y, z, h])
    (var 0*var 6 + (var 1*var 7) + (var 2*var 6*var 6 + (2*var 3*var 6*var 7) + (var 4*var 7*var 7) +
      (var 5*(var 8 + var 9)*(var 8 + var 9))) - (var 0*var 6 + (var 1*var 7) + (var 2*var 6*var 6 +
      (2*var 3*var 6*var 7) + (var 4*var 7*var 7) + (var 5*var 8*var 8))))
    (var 5*var 9*(2*var 8 + var 9)) rfl

theorem tw_load_secant (f g a b d c t x y z s : Int) :
    indexTW f g a b d c (t*x) (t*y) (t*z) - indexTW f g a b d c (s*x) (s*y) (s*z) = (t - s)*(bias f g x
      y + ((t + s)*quad a b d c x y z)) :=
  poly_eq_of_norm (values [f, g, a, b, d, c, t, x, y, z, s])
    (var 0*(var 6*var 7) + (var 1*(var 6*var 8)) + (var 2*(var 6*var 7)*(var 6*var 7) + (2*var 3*(var
      6*var 7)*(var 6*var 8)) + (var 4*(var 6*var 8)*(var 6*var 8)) + (var 5*(var 6*var 9)*(var
      6*var 9))) - (var 0*(var 10*var 7) + (var 1*(var 10*var 8)) + (var 2*(var 10*var 7)*(var
      10*var 7) + (2*var 3*(var 10*var 7)*(var 10*var 8)) + (var 4*(var 10*var 8)*(var 10*var 8)) +
      (var 5*(var 10*var 9)*(var 10*var 9)))))
    ((var 6 - var 10)*(var 0*var 7 + (var 1*var 8) + ((var 6 + var 10)*(var 2*var 7*var 7 + (2*var 3*var
      7*var 8) + (var 4*var 8*var 8) + (var 5*var 9*var 9))))) rfl

theorem tw_midpoint_gap (f g a b d c x u y v z w : Int) :
    indexTW f g a b d c (x + u) (y + v) (z + w) + indexTW f g a b d c (x - u) (y - v) (z - w) -
      (2*indexTW f g a b d c x y z) = 2*quad a b d c u v w :=
  poly_eq_of_norm (values [f, g, a, b, d, c, x, u, y, v, z, w])
    (var 0*(var 6 + var 7) + (var 1*(var 8 + var 9)) + (var 2*(var 6 + var 7)*(var 6 + var 7) + (2*var
      3*(var 6 + var 7)*(var 8 + var 9)) + (var 4*(var 8 + var 9)*(var 8 + var 9)) + (var 5*(var 10
      + var 11)*(var 10 + var 11))) + (var 0*(var 6 - var 7) + (var 1*(var 8 - var 9)) + (var 2*(var
      6 - var 7)*(var 6 - var 7) + (2*var 3*(var 6 - var 7)*(var 8 - var 9)) + (var 4*(var 8 - var
      9)*(var 8 - var 9)) + (var 5*(var 10 - var 11)*(var 10 - var 11)))) - (2*(var 0*var 6 + (var
      1*var 8) + (var 2*var 6*var 6 + (2*var 3*var 6*var 8) + (var 4*var 8*var 8) + (var 5*var
      10*var 10)))))
    (2*(var 2*var 7*var 7 + (2*var 3*var 7*var 9) + (var 4*var 9*var 9) + (var 5*var 11*var 11))) rfl

theorem quad_nonnegative {a b d c : Int} (ha : 0 < a)
    (hd : 0 ≤ stiffDet a b d) (hc : 0 ≤ c) (x y z : Int) :
    0 ≤ quad a b d c x y z := by
  have e : 0 ≤ a * quad a b d c x y z := by
    rw [quadratic_square]
    exact ile_add_nonneg
      (ile_add_nonneg (isq_nonneg_af _) (imul_nonneg_af hd (isq_nonneg_af _)))
      (imul_nonneg_af (imul_nonneg_af (pos_nonneg ha) hc) (isq_nonneg_af _))
  rcases ile_total (quad a b d c x y z) 0 with h|h
  · have v := imul_le_left (pos_nonneg ha) h
    rw [imul_zero] at v
    have eq := ile_antisymm v e
    rw [imul_cancel_ne_zero_af (pos_ne ha) (eq.trans (imul_zero a).symm)]
    exact ile_refl_af _
  · exact h

theorem shear_strict {a b d c z : Int} (ha : 0 < a)
    (hd : 0 ≤ stiffDet a b d) (hc : 0 < c) (hz : z ≠ 0) (x y : Int) :
    0 < quad a b d c x y z := by
  apply unscale_lt ha
  rw [imul_zero, quadratic_square]
  exact ilt_add_nonneg_pos
    (ile_add_nonneg (isq_nonneg_af _) (imul_nonneg_af hd (isq_nonneg_af _)))
    (imul_pos_af (imul_pos_af ha hc) (isq_pos_of_ne_zero_af hz))

theorem tw_nonnegative {f g a b d c x y : Int} (ha : 0 < a)
    (hd : 0 ≤ stiffDet a b d) (hc : 0 ≤ c) (hb : 0 ≤ bias f g x y) (z : Int) :
    0 ≤ indexTW f g a b d c x y z :=
  ile_add_nonneg hb (quad_nonnegative ha hd hc _ _ _)

theorem tw_strict {f g a b d c x y z : Int} (hb : 0 ≤ bias f g x y)
    (hq : 0 < quad a b d c x y z) : 0 < indexTW f g a b d c x y z :=
  ilt_add_nonneg_pos hb hq

theorem tw_monotone {f g a b d c x y z t s : Int} (hb : 0 ≤ bias f g x y)
    (hq : 0 < quad a b d c x y z) (hs : 0 ≤ s) (ht : s < t) :
    indexTW f g a b d c (s*x) (s*y) (s*z) < indexTW f g a b d c (t*x) (t*y) (t*z) := by
  apply lt_of_gap
  rw [tw_load_secant]
  have ep : 0 < t+s := by
    rw [show t+s = (t-s)+2*s from poly_eq_of_norm (values [t, s])
    (var 0 + var 1)
    (var 0 - var 1 + (2*var 1)) rfl]
    exact ilt_add_pos_nonneg (gap_pos ht) (imul_nonneg_af (by decide) hs)
  exact imul_pos_af (gap_pos ht) (ilt_add_nonneg_pos hb (imul_pos_af ep hq))

theorem tw_convex {a b d c : Int} (ha : 0 < a) (hd : 0 ≤ stiffDet a b d) (hc : 0 ≤ c)
    (f g x y z u v w : Int) :
    2*indexTW f g a b d c x y z ≤
      indexTW f g a b d c (x+u) (y+v) (z+w) + indexTW f g a b d c (x-u) (y-v) (z-w) := by
  apply ile_of_sub_nonneg
  rw [tw_midpoint_gap]
  exact imul_nonneg_af (by decide) (quad_nonnegative ha hd hc _ _ _)

theorem tw_negative_bias_witness :
    0 < quad 1 0 1 1 1 0 0 ∧ indexTW (-2) 0 1 0 1 1 1 0 0 < 0 := by decide

theorem tw_indefinite_witness :
    stiffDet 1 2 1 < 0 ∧ quad 1 2 1 1 1 (-1) 0 < 0 := by decide

/-! ## Tie lines

l and u denote the endpoint concentrations. The two phase amounts
are numerators over a common span. Only a positive span describes
an ordered two-phase interval.
-/

def span (l u : Int) := u - l

def alpha (u x : Int) := u - x

def beta (l x : Int) := x - l

def mixture (p q l u : Int) := p*l + (q*u)

theorem lever_mass (u x l : Int) :
    alpha u x + beta l x = span l u :=
  poly_eq_of_norm (values [u, x, l])
    (var 0 - var 1 + (var 1 - var 2))
    (var 0 - var 2) rfl

theorem lever_solute (u x l : Int) :
    mixture (alpha u x) (beta l x) l u = span l u*x :=
  poly_eq_of_norm (values [u, x, l])
    ((var 0 - var 1)*var 2 + ((var 1 - var 2)*var 0))
    ((var 0 - var 2)*var 1) rfl

theorem lever_solvent (u x l d : Int) :
    mixture (alpha u x) (beta l x) (d - l) (d - u) = span l u*(d - x) :=
  poly_eq_of_norm (values [u, x, l, d])
    ((var 0 - var 1)*(var 3 - var 2) + ((var 1 - var 2)*(var 3 - var 0)))
    ((var 0 - var 2)*(var 3 - var 1)) rfl

theorem lever_balance (u x l : Int) :
    alpha u x*(x - l) = beta l x*(u - x) :=
  poly_eq_of_norm (values [u, x, l])
    ((var 0 - var 1)*(var 1 - var 2))
    ((var 1 - var 2)*(var 0 - var 1)) rfl

theorem lever_center (u x l : Int) :
    alpha u x - beta l x = l + u - (2*x) :=
  poly_eq_of_norm (values [u, x, l])
    (var 0 - var 1 - (var 1 - var 2))
    (var 2 + var 0 - (2*var 1)) rfl

theorem alpha_change (u x y : Int) :
    alpha u x - alpha u y = y - x :=
  poly_eq_of_norm (values [u, x, y])
    (var 0 - var 1 - (var 0 - var 2))
    (var 2 - var 1) rfl

theorem beta_change (l y x : Int) :
    beta l y - beta l x = y - x :=
  poly_eq_of_norm (values [l, y, x])
    (var 1 - var 0 - (var 2 - var 0))
    (var 1 - var 2) rfl

theorem phase_exchange (u x t : Int) :
    alpha u (x + t) = alpha u x - t :=
  poly_eq_of_norm (values [u, x, t])
    (var 0 - (var 1 + var 2))
    (var 0 - var 1 - var 2) rfl

theorem solution_increment (p t q l u : Int) :
    mixture (p - t) (q + t) l u - mixture p q l u = t*span l u :=
  poly_eq_of_norm (values [p, t, q, l, u])
    ((var 0 - var 1)*var 3 + ((var 2 + var 1)*var 4) - (var 0*var 3 + (var 2*var 4)))
    (var 1*(var 4 - var 3)) rfl

theorem unmix_alpha (p q u l : Int) :
    (p + q)*u - mixture p q l u = p*span l u :=
  poly_eq_of_norm (values [p, q, u, l])
    ((var 0 + var 1)*var 2 - (var 0*var 3 + (var 1*var 2)))
    (var 0*(var 2 - var 3)) rfl

theorem unmix_beta (p q l u : Int) :
    mixture p q l u - ((p + q)*l) = q*span l u :=
  poly_eq_of_norm (values [p, q, l, u])
    (var 0*var 2 + (var 1*var 3) - ((var 0 + var 1)*var 2))
    (var 1*(var 3 - var 2)) rfl

theorem tie_translation (p q l t u : Int) :
    mixture p q (l + t) (u + t) = mixture p q l u + ((p + q)*t) :=
  poly_eq_of_norm (values [p, q, l, t, u])
    (var 0*(var 2 + var 3) + (var 1*(var 4 + var 3)))
    (var 0*var 2 + (var 1*var 4) + ((var 0 + var 1)*var 3)) rfl

theorem tie_scale (p q s l u : Int) :
    mixture p q (s*l) (s*u) = s*mixture p q l u :=
  poly_eq_of_norm (values [p, q, s, l, u])
    (var 0*(var 2*var 3) + (var 1*(var 2*var 4)))
    (var 2*(var 0*var 3 + (var 1*var 4))) rfl

theorem lever_unit_change (s u t x l : Int) :
    alpha (s*u + t) (s*x + t)*span l u = alpha u x*span (s*l + t) (s*u + t) :=
  poly_eq_of_norm (values [s, u, t, x, l])
    ((var 0*var 1 + var 2 - (var 0*var 3 + var 2))*(var 1 - var 4))
    ((var 1 - var 3)*(var 0*var 1 + var 2 - (var 0*var 4 + var 2))) rfl

theorem tie_adjust_upper (v x l u : Int) :
    alpha v x*span l u - (alpha u x*span l v) = (v - u)*beta l x :=
  poly_eq_of_norm (values [v, x, l, u])
    ((var 0 - var 1)*(var 3 - var 2) - ((var 3 - var 1)*(var 0 - var 2)))
    ((var 0 - var 3)*(var 1 - var 2)) rfl

theorem tie_adjust_lower (l x m u : Int) :
    beta l x*span m u - (beta m x*span l u) = (m - l)*alpha u x :=
  poly_eq_of_norm (values [l, x, m, u])
    ((var 1 - var 0)*(var 3 - var 2) - ((var 1 - var 2)*(var 3 - var 0)))
    ((var 2 - var 0)*(var 3 - var 1)) rfl

theorem two_batches (p r q s l u : Int) :
    mixture (p + r) (q + s) l u = mixture p q l u + mixture r s l u :=
  poly_eq_of_norm (values [p, r, q, s, l, u])
    ((var 0 + var 1)*var 4 + ((var 2 + var 3)*var 5))
    (var 0*var 4 + (var 2*var 5) + (var 1*var 4 + (var 3*var 5))) rfl

theorem solute_imbalance (p q l u x : Int) :
    mixture p q l u - ((p + q)*x) = q*alpha u x - (p*beta l x) :=
  poly_eq_of_norm (values [p, q, l, u, x])
    (var 0*var 2 + (var 1*var 3) - ((var 0 + var 1)*var 4))
    (var 1*(var 3 - var 4) - (var 0*(var 4 - var 2))) rfl

theorem phase_variance (u x l : Int) :
    mixture (alpha u x) (beta l x) (sq (l - x)) (sq (u - x)) = span l u*alpha u x*beta l x :=
  poly_eq_of_norm (values [u, x, l])
    ((var 0 - var 1)*((var 2 - var 1)*(var 2 - var 1)) + ((var 1 - var 2)*((var 0 - var 1)*(var 0 - var
      1))))
    ((var 0 - var 2)*(var 0 - var 1)*(var 1 - var 2)) rfl

theorem phase_second_moment (u x l : Int) :
    mixture (alpha u x) (beta l x) (sq l) (sq u) = span l u*(sq x + (alpha u x*beta l x)) :=
  poly_eq_of_norm (values [u, x, l])
    ((var 0 - var 1)*(var 2*var 2) + ((var 1 - var 2)*(var 0*var 0)))
    ((var 0 - var 2)*(var 1*var 1 + ((var 0 - var 1)*(var 1 - var 2)))) rfl

theorem mix_variance (p q l u : Int) :
    (p + q)*mixture p q (sq l) (sq u) - sq (mixture p q l u) = p*q*sq (span l u) :=
  poly_eq_of_norm (values [p, q, l, u])
    ((var 0 + var 1)*(var 0*(var 2*var 2) + (var 1*(var 3*var 3))) - ((var 0*var 2 + (var 1*var 3))*(var
      0*var 2 + (var 1*var 3))))
    (var 0*var 1*((var 3 - var 2)*(var 3 - var 2))) rfl

theorem batch_beta (p q l x y : Int) :
    beta ((p + q)*l) (mixture p q x y) = mixture p q (beta l x) (beta l y) :=
  poly_eq_of_norm (values [p, q, l, x, y])
    (var 0*var 3 + (var 1*var 4) - ((var 0 + var 1)*var 2))
    (var 0*(var 3 - var 2) + (var 1*(var 4 - var 2))) rfl

theorem ordered_span {l u : Int} (h : l < u) : 0 < span l u := gap_pos h

theorem alpha_decreases {x y : Int} (h : x < y) (u : Int) :
    alpha u y < alpha u x := by
  apply lt_of_gap
  rw [alpha_change]
  exact gap_pos h

theorem beta_increases {x y : Int} (h : x < y) (l : Int) : beta l x < beta l y := by
  apply lt_of_gap
  rw [beta_change]
  exact gap_pos h

theorem tie_line_iff (l x u : Int) :
    0 ≤ alpha u x ∧ 0 ≤ beta l x ↔ l ≤ x ∧ x ≤ u :=
  ⟨fun h => ⟨ile_of_sub_nonneg h.2, ile_of_sub_nonneg h.1⟩,
   fun h => ⟨isub_nonneg_of_le h.2, isub_nonneg_of_le h.1⟩⟩

theorem interior_iff (l x u : Int) :
    0 < alpha u x ∧ 0 < beta l x ↔ l < x ∧ x < u :=
  ⟨fun h => ⟨lt_of_gap h.2, lt_of_gap h.1⟩,
   fun h => ⟨gap_pos h.2, gap_pos h.1⟩⟩

theorem alpha_below_one {l x : Int} (h : l < x) (u : Int) :
    alpha u x < span l u := alpha_decreases h u

theorem beta_below_one {x u : Int} (h : x < u) (l : Int) :
    beta l x < span l u := beta_increases h l

theorem lower_endpoint (l u : Int) : alpha u l = span l u ∧ beta l l = 0 :=
  ⟨rfl, isub_self _⟩

theorem upper_endpoint (l u : Int) : alpha u u = 0 ∧ beta l u = span l u :=
  ⟨isub_self _, rfl⟩

theorem above_tie_line {u x : Int} (h : u < x) : alpha u x < 0 := by
  have e := alpha_decreases h u
  rw [(upper_endpoint u u).1] at e
  exact e

theorem below_tie_line {l x : Int} (h : x < l) : beta l x < 0 := by
  have e := beta_increases h l
  rw [(lower_endpoint l l).2] at e
  exact e

theorem extrapolation_witness :
    alpha 70 80 < 0 ∧ span 20 70 < beta 20 80 ∧
    mixture (alpha 70 80) (beta 20 80) 20 70 = 4000 := by decide

theorem lever_unique {p q l u x : Int} (h : l < u)
    (hm : p+q = span l u) (hs : mixture p q l u = span l u*x) :
    p = alpha u x ∧ q = beta l x := by
  have nonzero := pos_ne (ordered_span h)
  have a := unmix_alpha p q u l
  have b := unmix_beta p q l u
  rw [hm, hs, ← imul_sub, imul_comm p] at a
  rw [hm, hs, ← imul_sub, imul_comm q] at b
  exact ⟨imul_cancel_ne_zero_af nonzero a.symm, imul_cancel_ne_zero_af nonzero b.symm⟩

theorem positive_variance {l x u : Int} (hl : l < x) (hu : x < u) :
    0 < mixture (alpha u x) (beta l x) (sq (l-x)) (sq (u-x)) := by
  rw [phase_variance, ← lever_mass u x l]
  exact imul_pos_af (imul_pos_af (ilt_add_pos_nonneg (gap_pos hu) (pos_nonneg (gap_pos hl)))
    (gap_pos hu)) (gap_pos hl)

/-! ## Hertz contact

The mean load is area times mean pressure. The spherical profile
integrates to 2/3 of peak times footprint area, the cylindrical
profile to π/4. These are input laws. p/q represents the circle
constant in the algebra, with explicit rational enclosure hypotheses.
-/

def disk (p r : Int) := p*r*r

def strip (b l : Int) := 2*b*l

def profile (k r x : Int) := k*k*(r*r - (x*x))

theorem disk_dilation (p t r : Int) :
    disk p (t*r) = sq t*disk p r :=
  poly_eq_of_norm (values [p, t, r])
    (var 0*(var 1*var 2)*(var 1*var 2))
    (var 1*var 1*(var 0*var 2*var 2)) rfl

theorem annular_area (p r h : Int) :
    disk p (r + h) - disk p r = p*h*(2*r + h) :=
  poly_eq_of_norm (values [p, r, h])
    (var 0*(var 1 + var 2)*(var 1 + var 2) - (var 0*var 1*var 1))
    (var 0*var 2*(2*var 1 + var 2)) rfl

theorem strip_widen (t b l : Int) :
    strip (t*b) l = t*strip b l :=
  poly_eq_of_norm (values [t, b, l])
    (2*(var 0*var 1)*var 2)
    (var 0*(2*var 1*var 2)) rfl

theorem strip_extend (b l h : Int) :
    strip b (l + h) - strip b l = 2*b*h :=
  poly_eq_of_norm (values [b, l, h])
    (2*var 0*(var 1 + var 2) - (2*var 0*var 1))
    (2*var 0*var 2) rfl

theorem contact_aspect (t b l : Int) :
    strip (t*b) l = strip b (t*l) :=
  poly_eq_of_norm (values [t, b, l])
    (2*(var 0*var 1)*var 2)
    (2*var 1*(var 0*var 2)) rfl

theorem sphere_similarity (t f p r : Int) :
    t*f*disk p (t*r) = t*t*t*f*disk p r :=
  poly_eq_of_norm (values [t, f, p, r])
    (var 0*var 1*(var 2*(var 0*var 3)*(var 0*var 3)))
    (var 0*var 0*var 0*var 1*(var 2*var 3*var 3)) rfl

theorem line_similarity (t f b l : Int) :
    t*f*strip (t*b) l = t*t*f*strip b l :=
  poly_eq_of_norm (values [t, f, b, l])
    (var 0*var 1*(2*(var 0*var 2)*var 3))
    (var 0*var 0*var 1*(2*var 2*var 3)) rfl

theorem disk_pressure_gap (f p s r : Int) :
    f*disk p s - (f*disk p r) = f*p*(s - r)*(s + r) :=
  poly_eq_of_norm (values [f, p, s, r])
    (var 0*(var 1*var 2*var 2) - (var 0*(var 1*var 3*var 3)))
    (var 0*var 1*(var 2 - var 3)*(var 2 + var 3)) rfl

theorem profile_center (k r : Int) :
    profile k r 0 = sq (k*r) :=
  poly_eq_of_norm (values [k, r])
    (var 0*var 0*(var 1*var 1 - (0*0)))
    (var 0*var 1*(var 0*var 1)) rfl

theorem profile_edge (k r : Int) :
    profile k r r = 0 :=
  poly_eq_of_norm (values [k, r])
    (var 0*var 0*(var 1*var 1 - (var 1*var 1)))
    0 rfl

theorem profile_symmetry (k r x : Int) :
    profile k r (-x) = profile k r x :=
  poly_eq_of_norm (values [k, r, x])
    (var 0*var 0*(var 1*var 1 - (-var 2*(-var 2))))
    (var 0*var 0*(var 1*var 1 - (var 2*var 2))) rfl

theorem profile_drop (k r x y : Int) :
    profile k r x - profile k r y = sq k*(y - x)*(y + x) :=
  poly_eq_of_norm (values [k, r, x, y])
    (var 0*var 0*(var 1*var 1 - (var 2*var 2)) - (var 0*var 0*(var 1*var 1 - (var 3*var 3))))
    (var 0*var 0*(var 3 - var 2)*(var 3 + var 2)) rfl

theorem profile_scale (k t r x : Int) :
    profile k (t*r) (t*x) = sq t*profile k r x :=
  poly_eq_of_norm (values [k, t, r, x])
    (var 0*var 0*(var 1*var 2*(var 1*var 2) - (var 1*var 3*(var 1*var 3))))
    (var 1*var 1*(var 0*var 0*(var 2*var 2 - (var 3*var 3)))) rfl

theorem profile_load (t k r x : Int) :
    profile (t*k) r x = sq t*profile k r x :=
  poly_eq_of_norm (values [t, k, r, x])
    (var 0*var 1*(var 0*var 1)*(var 2*var 2 - (var 3*var 3)))
    (var 0*var 0*(var 1*var 1*(var 2*var 2 - (var 3*var 3)))) rfl

theorem profile_half_radius (k r : Int) :
    4*profile k (2*r) r = 3*profile k (2*r) 0 :=
  poly_eq_of_norm (values [k, r])
    (4*(var 0*var 0*(2*var 1*(2*var 1) - (var 1*var 1))))
    (3*(var 0*var 0*(2*var 1*(2*var 1) - (0*0)))) rfl

theorem disk_strict {p r s : Int} (hp : 0 < p) (hr : 0 < r) (h : r < s) :
    disk p r < disk p s := by
  unfold disk
  rw [imul_assoc, imul_assoc]
  exact scale_lt hp (square_rises hr h)

theorem profile_peak (k r x : Int) : profile k r x ≤ profile k r 0 := by
  apply ile_of_sub_nonneg
  rw [show profile k r 0 - profile k r x = sq (k*x) from
    poly_eq_of_norm (values [k, r, x])
    (var 0*var 0*(var 1*var 1 - (0*0)) - (var 0*var 0*(var 1*var 1 - (var 2*var 2))))
    (var 0*var 2*(var 0*var 2)) rfl]
  exact isq_nonneg_af _

theorem profile_positive {k r x : Int} (hk : k ≠ 0) (h : x*x < r*r) :
    0 < profile k r x := imul_pos_af (isq_pos_of_ne_zero_af hk) (gap_pos h)

def spherical (a f k : Int) := a*(2*k) = 3*f
def cylindrical (p q a f k : Int) := a*(p*k) = 4*q*f

theorem spherical_peak {a f k m : Int} (ha : 0 < a) (e : a*m = f)
    (h : spherical a f k) : 2*k = 3*m := by
  apply imul_cancel_ne_zero_af (pos_ne ha)
  rw [show a*(3*m) = 3*(a*m) from poly_eq_of_norm (values [a, m])
    (var 0*(3*var 1))
    (3*(var 0*var 1)) rfl, e]
  exact h

theorem spherical_recover {a f k m : Int} (e : a*m = f) (h : 2*k = 3*m) :
    spherical a f k := by
  unfold spherical
  rw [h, ← e]
  exact poly_eq_of_norm (values [a, m])
    (var 0*(3*var 1))
    (3*(var 0*var 1)) rfl

theorem sphere_exceeds_mean {k m : Int} (hm : 0 < m) (e : 2*k = 3*m) : m < k := by
  apply unscale_lt (a := 2) (by decide)
  rw [e]
  apply lt_of_gap
  rw [show 3*m-2*m = m from poly_eq_of_norm (values [m])
    (3*var 0 - (2*var 0))
    (var 0) rfl]
  exact hm

theorem cylindrical_peak {p q a f k m : Int} (ha : 0 < a) (e : a*m = f)
    (h : cylindrical p q a f k) : p*k = 4*q*m := by
  apply imul_cancel_ne_zero_af (pos_ne ha)
  rw [show a*(4*q*m) = 4*q*(a*m) from poly_eq_of_norm (values [a, q, m])
    (var 0*(4*var 1*var 2))
    (4*var 1*(var 0*var 2)) rfl, e]
  exact h

theorem cylindrical_recover {p q a f k m : Int} (e : a*m = f) (h : p*k = 4*q*m) :
    cylindrical p q a f k := by
  unfold cylindrical
  rw [h, ← e]
  exact poly_eq_of_norm (values [a, q, m])
    (var 0*(4*var 1*var 2))
    (4*var 1*(var 0*var 2)) rfl

theorem cylinder_lower {p q k m : Int} (hp : 0 < p) (hm : 0 < m)
    (hi : 7*p < 22*q) (e : p*k = 4*q*m) : 14*m < 11*k := by
  apply unscale_lt hp
  apply lt_of_gap
  rw [show p*(11*k)-p*(14*m) = 11*(p*k)-14*p*m from poly_eq_of_norm (values [p, k, m])
    (var 0*(11*var 1) - (var 0*(14*var 2)))
    (11*(var 0*var 1) - (14*var 0*var 2)) rfl,
      e, show 11*(4*q*m)-14*p*m = 2*m*(22*q-7*p) from poly_eq_of_norm (values [q, m, p])
    (11*(4*var 0*var 1) - (14*var 2*var 1))
    (2*var 1*(22*var 0 - (7*var 2))) rfl]
  exact imul_pos_af (imul_pos_af (by decide) hm) (gap_pos hi)

theorem cylinder_upper {p q k m : Int} (hp : 0 < p) (hm : 0 < m)
    (lo : 3*q < p) (e : p*k = 4*q*m) : 3*k < 4*m := by
  apply unscale_lt hp
  apply lt_of_gap
  rw [show p*(4*m)-p*(3*k) = 4*p*m-3*(p*k) from poly_eq_of_norm (values [p, m, k])
    (var 0*(4*var 1) - (var 0*(3*var 2)))
    (4*var 0*var 1 - (3*(var 0*var 2))) rfl,
      e, show 4*p*m-3*(4*q*m) = 4*m*(p-3*q) from poly_eq_of_norm (values [p, m, q])
    (4*var 0*var 1 - (3*(4*var 2*var 1)))
    (4*var 1*(var 0 - (3*var 2))) rfl]
  exact imul_pos_af (imul_pos_af (by decide) hm) (gap_pos lo)

theorem cylinder_exceeds_mean {k m : Int} (hm : 0 < m) (e : 14*m < 11*k) : m < k := by
  apply unscale_lt (a := 11) (by decide)
  apply lt_of_gap
  rw [show 11*k-11*m = (11*k-14*m)+3*m from poly_eq_of_norm (values [k, m])
    (11*var 0 - (11*var 1))
    (11*var 0 - (14*var 1) + (3*var 1)) rfl]
  exact ilt_add_pos_nonneg (gap_pos e) (pos_nonneg (imul_pos_af (by decide) hm))

theorem shape_order {s k m : Int} (hm : 0 < m) (es : 2*s = 3*m) (ek : 3*k < 4*m) :
    k < s := by
  apply unscale_lt (a := 6) (by decide)
  apply lt_of_gap
  rw [show 6*s-6*k = 3*(2*s)-6*k from poly_eq_of_norm (values [s, k])
    (6*var 0 - (6*var 1))
    (3*(2*var 0) - (6*var 1)) rfl, es,
    show 3*(3*m)-6*k = m+2*(4*m-3*k) from poly_eq_of_norm (values [m, k])
    (3*(3*var 0) - (6*var 1))
    (var 0 + (2*(4*var 0 - (3*var 1)))) rfl]
  exact ilt_add_pos_nonneg hm (pos_nonneg (imul_pos_af (by decide) (gap_pos ek)))

theorem cylinder_enclosure_witness :
    3*113 < (355 : Int) ∧ 7*355 < (22 : Int)*113 ∧
    cylindrical 355 113 2 710 452 ∧ 14*355 < (11 : Int)*452 ∧ 3*452 < (4 : Int)*355 := by
  unfold cylindrical
  decide

/-! ## Archard wear

The numerator K F s also serves as a cumulative exposure at fixed
hardness. A segment is a (force, travel) pair.
-/

def loss (k f s : Int) := k*f*s

theorem wear_load (k f g s : Int) :
    loss k (f + g) s = loss k f s + loss k g s :=
  poly_eq_of_norm (values [k, f, g, s])
    (var 0*(var 1 + var 2)*var 3)
    (var 0*var 1*var 3 + (var 0*var 2*var 3)) rfl

theorem wear_distance (k f s t : Int) :
    loss k f (s + t) = loss k f s + loss k f t :=
  poly_eq_of_norm (values [k, f, s, t])
    (var 0*var 1*(var 2 + var 3))
    (var 0*var 1*var 2 + (var 0*var 1*var 3)) rfl

theorem wear_mechanisms (k b f s : Int) :
    loss (k + b) f s = loss k f s + loss b f s :=
  poly_eq_of_norm (values [k, b, f, s])
    ((var 0 + var 1)*var 2*var 3)
    (var 0*var 2*var 3 + (var 1*var 2*var 3)) rfl

theorem wear_travel_scale (k f t s : Int) :
    loss k f (t*s) = t*loss k f s :=
  poly_eq_of_norm (values [k, f, t, s])
    (var 0*var 1*(var 2*var 3))
    (var 2*(var 0*var 1*var 3)) rfl

theorem wear_load_scale (k t f s : Int) :
    loss k (t*f) s = t*loss k f s :=
  poly_eq_of_norm (values [k, t, f, s])
    (var 0*(var 1*var 2)*var 3)
    (var 1*(var 0*var 2*var 3)) rfl

theorem wear_coefficient_scale (t k f s : Int) :
    loss (t*k) f s = t*loss k f s :=
  poly_eq_of_norm (values [t, k, f, s])
    (var 0*var 1*var 2*var 3)
    (var 0*(var 1*var 2*var 3)) rfl

theorem wear_rescale_hardness (k t f s h : Int) :
    loss k (t*f) s*h = loss k f s*(t*h) :=
  poly_eq_of_norm (values [k, t, f, s, h])
    (var 0*(var 1*var 2)*var 3*var 4)
    (var 0*var 2*var 3*(var 1*var 4)) rfl

theorem wear_coupled_change (k f g s t : Int) :
    loss k (f + g) (s + t) - loss k f s = k*(f*t + (g*s) + (g*t)) :=
  poly_eq_of_norm (values [k, f, g, s, t])
    (var 0*(var 1 + var 2)*(var 3 + var 4) - (var 0*var 1*var 3))
    (var 0*(var 1*var 4 + (var 2*var 3) + (var 2*var 4))) rfl

theorem wear_path_contrast (k f s g t : Int) :
    loss k f s + loss k g t - loss k f t - loss k g s = k*(f - g)*(s - t) :=
  poly_eq_of_norm (values [k, f, s, g, t])
    (var 0*var 1*var 2 + (var 0*var 3*var 4) - (var 0*var 1*var 4) - (var 0*var 3*var 2))
    (var 0*(var 1 - var 3)*(var 2 - var 4)) rfl

theorem wear_average_gap (k f s g t : Int) :
    2*(loss k f s + loss k g t) - loss k (f + g) (s + t) = k*(f - g)*(s - t) :=
  poly_eq_of_norm (values [k, f, s, g, t])
    (2*(var 0*var 1*var 2 + (var 0*var 3*var 4)) - (var 0*(var 1 + var 3)*(var 2 + var 4)))
    (var 0*(var 1 - var 3)*(var 2 - var 4)) rfl

theorem wear_rate (k f v t : Int) :
    loss k f (v*t) = loss k f v*t :=
  poly_eq_of_norm (values [k, f, v, t])
    (var 0*var 1*(var 2*var 3))
    (var 0*var 1*var 2*var 3) rfl

theorem wear_cycles (k f n s : Int) :
    loss k f (n*(s + s)) = 2*n*loss k f s :=
  poly_eq_of_norm (values [k, f, n, s])
    (var 0*var 1*(var 2*(var 3 + var 3)))
    (2*var 2*(var 0*var 1*var 3)) rfl

theorem wear_pressure (k a m s : Int) :
    loss k (a*m) s = a*loss k m s :=
  poly_eq_of_norm (values [k, a, m, s])
    (var 0*(var 1*var 2)*var 3)
    (var 1*(var 0*var 2*var 3)) rfl

theorem wear_pressure_ratio (k a m s b : Int) :
    loss k (a*m) s*b = loss k (b*m) s*a :=
  poly_eq_of_norm (values [k, a, m, s, b])
    (var 0*(var 1*var 2)*var 3*var 4)
    (var 0*(var 4*var 2)*var 3*var 1) rfl

theorem wear_load_delta (k g s f : Int) :
    loss k g s - loss k f s = k*s*(g - f) :=
  poly_eq_of_norm (values [k, g, s, f])
    (var 0*var 1*var 2 - (var 0*var 3*var 2))
    (var 0*var 2*(var 1 - var 3)) rfl

theorem wear_slide_delta (k f t s : Int) :
    loss k f t - loss k f s = k*f*(t - s) :=
  poly_eq_of_norm (values [k, f, t, s])
    (var 0*var 1*var 2 - (var 0*var 1*var 3))
    (var 0*var 1*(var 2 - var 3)) rfl

theorem wear_hardness_gap (k f s j h : Int) :
    loss k f s*j - (loss k f s*h) = loss k f s*(j - h) :=
  poly_eq_of_norm (values [k, f, s, j, h])
    (var 0*var 1*var 2*var 3 - (var 0*var 1*var 2*var 4))
    (var 0*var 1*var 2*(var 3 - var 4)) rfl

theorem wear_idle (k f : Int) :
    loss k f 0 = 0 :=
  poly_eq_of_norm (values [k, f])
    (var 0*var 1*0)
    0 rfl

theorem wear_lifted (k s : Int) :
    loss k 0 s = 0 :=
  poly_eq_of_norm (values [k, s])
    (var 0*0*var 1)
    0 rfl

def Archard (k f s h v : Int) := h*v = loss k f s

theorem wear_unique {k f s h v w : Int} (hh : 0 < h)
    (a : Archard k f s h v) (b : Archard k f s h w) : v = w :=
  imul_cancel_ne_zero_af (pos_ne hh) (a.trans b.symm)

theorem wear_segments {k f s t h v w : Int}
    (a : Archard k f s h v) (b : Archard k f t h w) : Archard k f (s+t) h (v+w) := by
  unfold Archard at *
  rw [imul_add, a, b, wear_distance]

theorem wear_double_hardness {k f s h v w : Int} (hh : 0 < h)
    (a : Archard k f s h v) (b : Archard k f s (2*h) w) : 2*w = v := by
  apply imul_cancel_ne_zero_af (pos_ne hh)
  rw [show h*(2*w) = 2*h*w from poly_eq_of_norm (values [h, w])
    (var 0*(2*var 1))
    (2*var 0*var 1) rfl]
  exact b.trans a.symm

theorem wear_positive {k f s : Int} (hk : 0 < k) (hf : 0 < f) (hs : 0 < s) :
    0 < loss k f s := imul_pos_af (imul_pos_af hk hf) hs

theorem wear_force_strict {k f g s : Int} (hk : 0 < k) (hs : 0 < s) (h : f < g) :
    loss k f s < loss k g s := by
  apply lt_of_gap
  rw [wear_load_delta]
  exact imul_pos_af (imul_pos_af hk hs) (gap_pos h)

theorem wear_distance_strict {k f s t : Int} (hk : 0 < k) (hf : 0 < f) (h : s < t) :
    loss k f s < loss k f t := scale_lt (imul_pos_af hk hf) h

theorem wear_harder_reduces {k f s h j : Int} (hk : 0 < k) (hf : 0 < f)
    (hs : 0 < s) (harden : h < j) : loss k f s*h < loss k f s*j :=
  scale_lt (wear_positive hk hf hs) harden

def exposure (ps : List (Int × Int)) (k : Int) :=
  total ps (fun p => loss k p.1 p.2)

theorem wear_history (ps : List (Int × Int)) (k : Int) :
    exposure ps k = k*dot ps Prod.fst Prod.snd := by
  unfold exposure dot
  rw [← total_scale]
  exact total_congr ps (fun p => imul_assoc k p.1 p.2)

theorem wear_history_add (ps : List (Int × Int)) (k b : Int) :
    exposure ps (k+b) = exposure ps k + exposure ps b := by
  rw [wear_history, wear_history, wear_history, iadd_mul]

theorem wear_coating_layers (ps qs : List (Int × Int)) (k : Int) :
    exposure (ps ++ qs) k = exposure ps k + exposure qs k := by
  induction ps with
  | nil => exact (izero_add _).symm
  | cons p ps ih => exact (congrArg (loss k p.1 p.2 + ·) ih).trans (iadd_assoc _ _ _).symm

theorem wear_equal_exposure {ps qs : List (Int × Int)} {k : Int} (hk : 0 < k) :
    exposure ps k = exposure qs k ↔ dot ps Prod.fst Prod.snd = dot qs Prod.fst Prod.snd := by
  rw [wear_history, wear_history]
  exact ⟨imul_cancel_ne_zero_af (pos_ne hk), congrArg (k * ·)⟩

end ExactCert9.Materials
