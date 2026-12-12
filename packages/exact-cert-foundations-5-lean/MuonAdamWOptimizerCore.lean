-- SPDX-License-Identifier: Apache-2.0
import ArakawaCoriolisFluidCore

/-!
# Integer certificates for polar updates, diffusion and training

A numerator and its scale are separate integers. The polynomial identities
therefore continue to hold when a scale is zero. Inequalities on ratios
are written with their denominators cleared.
-/

namespace ExactCert5.Optimizer
open Finite PExpr

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

private theorem positiveGap {a b : Int} (h : a < b) : 0 < b-a := by
  rcases (ilt_iff_exists_succ a b).mp h with ⟨n,e⟩
  apply (ilt_iff_exists_succ _ _).mpr
  exact ⟨n, by rw [e, Int.sub_eq_add_neg, iadd_comm a, iadd_assoc, iadd_neg_right, iadd_zero, izero_add]⟩

private theorem negPos {a : Int} (h : 0 < a) : -a < 0 := by
  rcases (ilt_iff_exists_succ _ _).mp h with ⟨n,e⟩
  rw [izero_add] at e
  exact (ilt_iff_exists_succ _ _).mpr ⟨n, by rw [e, iadd_neg_left]⟩

private theorem addSlack {a b : Int} (h : 0 ≤ b) : a ≤ a+b := by
  have t := iadd_le_iadd_af (ile_refl_af a) h
  rw [iadd_zero] at t
  exact t

private theorem revGap (a b : Int) : -(a-b) = b-a := by
  rw [Int.sub_eq_add_neg, ineg_add, ineg_neg, iadd_comm]; rfl

private theorem cancelNonneg {k z : Int} (h : 0 ≤ k) (e : k ≠ 0) (b : 0 ≤ k*z) : 0 ≤ z := by
  cases ile_total 0 z with
  | inl hz => exact hz
  | inr hz =>
    have t := imul_le_left h hz
    rw [imul_zero] at t
    rw [imul_cancel_ne_zero_af e ((ile_antisymm t b).trans (imul_zero k).symm)]
    exact ile_refl_af _

/-! ## Newton–Schulz on a singular value p/q

The unit defect changes sign at |p| = 2|q|. The sign of the iterate
and growth relative to the input have different thresholds.
-/

def cube (p q : Int) := 3*q*q*p-p*p*p
def cd (q : Int) := 2*q*q*q

theorem cubic_factor (p q : Int) :
    cube p q = p*(3*q*q-p*p) :=
  poly_eq_of_norm (values [p,q])
    ((3*var 1*var 1*var 0-var 0*var 0*var 0))
    (var 0*(3*var 1*var 1-var 0*var 0)) rfl
theorem cubic_residual (p q : Int) :
    cd q - cube p q = (q-p)*(q-p)*(2*q+p) :=
  poly_eq_of_norm (values [p,q])
    ((2*var 1*var 1*var 1) - (3*var 1*var 1*var 0-var 0*var 0*var 0))
    ((var 1-var 0)*(var 1-var 0)*(2*var 1+var 0)) rfl
theorem cubic_opposite (p q : Int) :
    cd q + cube p q = (q+p)*(q+p)*(2*q-p) :=
  poly_eq_of_norm (values [p,q])
    ((2*var 1*var 1*var 1) + (3*var 1*var 1*var 0-var 0*var 0*var 0))
    ((var 1+var 0)*(var 1+var 0)*(2*var 1-var 0)) rfl
theorem cubic_unit_defect (p q : Int) :
    cd q * cd q - cube p q * cube p q = (q*q-p*p)*(q*q-p*p)*(4*q*q-p*p) :=
  poly_eq_of_norm (values [p,q])
    ((2*var 1*var 1*var 1) * (2*var 1*var 1*var 1) - (3*var 1*var 1*var 0-var 0*var 0*var 0) *
      (3*var 1*var 1*var 0-var 0*var 0*var 0))
    ((var 1*var 1-var 0*var 0)*(var 1*var 1-var 0*var 0)*(4*var 1*var 1-var 0*var 0)) rfl
theorem cubic_step (p q : Int) :
    cube p q - 2*q*q*p = p*(q*q-p*p) :=
  poly_eq_of_norm (values [p,q])
    ((3*var 1*var 1*var 0-var 0*var 0*var 0) - 2*var 1*var 1*var 0)
    (var 0*(var 1*var 1-var 0*var 0)) rfl
theorem cubic_flip (p q : Int) :
    cube p q + 2*q*q*p = p*(5*q*q-p*p) :=
  poly_eq_of_norm (values [p,q])
    ((3*var 1*var 1*var 0-var 0*var 0*var 0) + 2*var 1*var 1*var 0)
    (var 0*(5*var 1*var 1-var 0*var 0)) rfl
theorem cubic_growth (p q : Int) :
    cube p q * cube p q - (2*q*q*p)*(2*q*q*p) = p*p*(p*p-q*q)*(p*p-5*q*q) :=
  poly_eq_of_norm (values [p,q])
    ((3*var 1*var 1*var 0-var 0*var 0*var 0) * (3*var 1*var 1*var 0-var 0*var 0*var 0) -
      (2*var 1*var 1*var 0)*(2*var 1*var 1*var 0))
    (var 0*var 0*(var 0*var 0-var 1*var 1)*(var 0*var 0-5*var 1*var 1)) rfl
theorem cubic_secant (x y q : Int) :
    (3*q*q*x-x*x*x)-(3*q*q*y-y*y*y) = (x-y)*(3*q*q-(x*x+x*y+y*y)) :=
  poly_eq_of_norm (values [x,y,q])
    ((3*var 2*var 2*var 0-var 0*var 0*var 0)-(3*var 2*var 2*var 1-var 1*var 1*var 1))
    ((var 0-var 1)*(3*var 2*var 2-(var 0*var 0+var 0*var 1+var 1*var 1))) rfl
theorem cubic_scale (p q a : Int) :
    3*(a*q)*(a*q)*(a*p)-(a*p)*(a*p)*(a*p) = a*a*a*cube p q :=
  poly_eq_of_norm (values [p,q,a])
    (3*(var 2*var 1)*(var 2*var 1)*(var 2*var 0)-(var 2*var 0)*(var 2*var 0)*(var 2*var 0))
    (var 2*var 2*var 2*(3*var 1*var 1*var 0-var 0*var 0*var 0)) rfl

variable (p q : Int)

theorem cubic_odd : cube (-p) q = -cube p q := by
  rw [cubic_factor, cubic_factor, ineg_mul p (-p), imul_neg, ineg_neg, ineg_mul]

theorem cubic_fixed : cube q q = cd q := by
  apply isub_eq_zero_iff.mp
  rw [← revGap, cubic_residual, isub_self, izero_mul, izero_mul]; rfl

theorem cubic_reflection : cube (2*q) q = -(cd q) := by
  have h := cubic_opposite (2*q) q
  rw [isub_self, imul_zero] at h
  exact iadd_left_cancel (h.trans (iadd_neg_right (cd q)).symm)

theorem cubic_ball (h : p*p ≤ 4*q*q) : cube p q * cube p q ≤ cd q * cd q := by
  apply ile_of_sub_nonneg
  rw [cubic_unit_defect]
  exact imul_nonneg_af (isq_nonneg_af _) (isub_nonneg_of_le h)

theorem cubic_outside (h : 4*q*q ≤ p*p) : cd q * cd q ≤ cube p q * cube p q := by
  apply ile_of_sub_nonneg
  rw [← revGap, cubic_unit_defect, ← imul_neg, revGap]
  exact imul_nonneg_af (isq_nonneg_af _) (isub_nonneg_of_le h)

theorem cubic_sign (a : 0 < p) (b : p*p < 3*q*q) : 0 < cube p q := by
  rw [cubic_factor]
  exact imul_pos_af a (positiveGap b)

theorem cubic_reverses (a : 0 < p) (b : 3*q*q < p*p) : cube p q < 0 := by
  rw [cubic_factor, ← revGap, imul_neg]
  exact negPos (imul_pos_af a (positiveGap b))

theorem cubic_annihilates (b : p*p = 3*q*q) : cube p q = 0 := by
  rw [cubic_factor, b, isub_self, imul_zero]

theorem cubic_increases (a : 0 ≤ p) (b : p*p ≤ q*q) : 2*q*q*p ≤ cube p q := by
  apply ile_of_sub_nonneg
  rw [cubic_step]
  exact imul_nonneg_af a (isub_nonneg_of_le b)

theorem cubic_no_overshoot (a : 0 ≤ p) (b : 0 ≤ q) : cube p q ≤ cd q := by
  apply ile_of_sub_nonneg
  rw [cubic_residual]
  exact imul_nonneg_af (isq_nonneg_af _) (ile_add_nonneg (imul_nonneg_af (by decide) b) a)

theorem cubic_stable (a : q*q ≤ p*p) (b : p*p ≤ 5*q*q) :
    cube p q * cube p q ≤ (2*q*q*p)*(2*q*q*p) := by
  apply ile_of_sub_nonneg
  rw [← revGap, cubic_growth, ← imul_neg, revGap]
  exact imul_nonneg_af (imul_nonneg_af (isq_nonneg_af _) (isub_nonneg_of_le a))
    (isub_nonneg_of_le b)

theorem cubic_blowup (a : 0 < p) (b : 5*q*q < p*p) : cube p q + 2*q*q*p < 0 := by
  rw [cubic_flip, ← revGap, imul_neg]
  exact negPos (imul_pos_af a (positiveGap b))

theorem cubic_cycle (a : p*p = 5*q*q) : cube p q = -(2*q*q*p) := by
  have e := cubic_flip p q
  rw [a, isub_self, imul_zero] at e
  exact iadd_right_cancel (e.trans (iadd_neg_left _).symm)

theorem cubic_quadratic (h : p ≤ q) :
    cd q - cube p q ≤ (q-p)*(q-p)*(3*q) := by
  rw [cubic_residual]
  have e : 3*q = 2*q+q := by rw [show (3 : Int) = 2+1 from rfl, iadd_mul, ione_mul]
  rw [e]
  exact imul_le_left (isq_nonneg_af _) (iadd_le_iadd_af (ile_refl_af _) h)

theorem cubic_relative_growth (hp : p ≠ 0) (h : 5*q*q < p*p) :
    0 < cube p q * cube p q - (2*q*q*p)*(2*q*q*p) := by
  rw [cubic_growth]
  have e : p*p-q*q = (p*p-5*q*q)+4*(q*q) :=
    poly_eq_of_norm (values [p,q])
        (var 0*var 0-var 1*var 1)
        ((var 0*var 0-5*var 1*var 1)+4*(var 1*var 1)) rfl
  rw [e]
  have t := positiveGap h
  exact imul_pos_af (imul_pos_af (isq_pos_of_ne_zero_af hp)
    (ilt_add_pos_nonneg t (imul_nonneg_af (by decide) (isq_nonneg_af _)))) t

theorem cubic_plus_counterexample :
    cd 1 * cd 1 - cube 2 1 * cube 2 1 ≠ (1-2*2)*(1-2*2)*(4+2*2) := by decide

theorem cubic_escape : cd 1 * cd 1 - cube 3 1 * cube 3 1 < 0 := by decide

/-! ## Higher orders

Halley and the fifth-order rational iteration contract the Cayley
coordinate (q−p)/(q+p) by exact odd powers. The polynomial iteration
instead truncates the inverse square root at quadratic order.
-/

def hn (p q : Int) := p*(3*q*q+p*p)
def hd (p q : Int) := q*(q*q+3*p*p)
def pn (p q : Int) := p*(5*q*q*q*q+10*q*q*p*p+p*p*p*p)
def pd (p q : Int) := q*(q*q*q*q+10*q*q*p*p+5*p*p*p*p)
def quint (p q : Int) := 15*q*q*q*q*p-10*q*q*p*p*p+3*p*p*p*p*p
def qd (q : Int) := 8*q*q*q*q*q

theorem halley_error (p q : Int) :
    hd p q - hn p q = (q-p)*(q-p)*(q-p) :=
  poly_eq_of_norm (values [p,q])
    ((var 1*(var 1*var 1+3*var 0*var 0)) - (var 0*(3*var 1*var 1+var 0*var 0)))
    ((var 1-var 0)*(var 1-var 0)*(var 1-var 0)) rfl
theorem halley_sum (p q : Int) :
    hd p q + hn p q = (q+p)*(q+p)*(q+p) :=
  poly_eq_of_norm (values [p,q])
    ((var 1*(var 1*var 1+3*var 0*var 0)) + (var 0*(3*var 1*var 1+var 0*var 0)))
    ((var 1+var 0)*(var 1+var 0)*(var 1+var 0)) rfl
theorem halley_defect (p q : Int) :
    hd p q * hd p q - hn p q * hn p q = (q*q-p*p)*(q*q-p*p)*(q*q-p*p) :=
  poly_eq_of_norm (values [p,q])
    ((var 1*(var 1*var 1+3*var 0*var 0)) * (var 1*(var 1*var 1+3*var 0*var 0)) -
      (var 0*(3*var 1*var 1+var 0*var 0)) * (var 0*(3*var 1*var 1+var 0*var 0)))
    ((var 1*var 1-var 0*var 0)*(var 1*var 1-var 0*var 0)*(var 1*var 1-var 0*var 0)) rfl
theorem halley_step (p q : Int) :
    q*hn p q - p*hd p q = 2*p*q*(q*q-p*p) :=
  poly_eq_of_norm (values [p,q])
    (var 1*(var 0*(3*var 1*var 1+var 0*var 0)) - var 0*(var 1*(var 1*var 1+3*var 0*var 0)))
    (2*var 0*var 1*(var 1*var 1-var 0*var 0)) rfl
theorem halley_reciprocal (x y : Int) : hn x y = hd y x := by
  unfold hn hd
  rw [iadd_comm]

theorem pade_error (p q : Int) :
    pd p q - pn p q = (q-p)*(q-p)*(q-p)*(q-p)*(q-p) :=
  poly_eq_of_norm (values [p,q])
    ((var 1*(var 1*var 1*var 1*var 1+10*var 1*var 1*var 0*var 0+5*var 0*var 0*var 0*var 0)) -
      (var 0*(5*var 1*var 1*var 1*var 1+10*var 1*var 1*var 0*var 0+var 0*var 0*var 0*var 0)))
    ((var 1-var 0)*(var 1-var 0)*(var 1-var 0)*(var 1-var 0)*(var 1-var 0)) rfl
theorem pade_sum (p q : Int) :
    pd p q + pn p q = (q+p)*(q+p)*(q+p)*(q+p)*(q+p) :=
  poly_eq_of_norm (values [p,q])
    ((var 1*(var 1*var 1*var 1*var 1+10*var 1*var 1*var 0*var 0+5*var 0*var 0*var 0*var 0)) +
      (var 0*(5*var 1*var 1*var 1*var 1+10*var 1*var 1*var 0*var 0+var 0*var 0*var 0*var 0)))
    ((var 1+var 0)*(var 1+var 0)*(var 1+var 0)*(var 1+var 0)*(var 1+var 0)) rfl
theorem pade_step (p q : Int) :
    q*pn p q - p*pd p q = 4*p*q*(q*q-p*p)*(q*q+p*p) :=
  poly_eq_of_norm (values [p,q])
    (var 1*(var 0*(5*var 1*var 1*var 1*var 1+10*var 1*var 1*var 0*var 0+var 0*var 0*var 0*var 0)) -
      var 0*(var 1*(var 1*var 1*var 1*var 1+10*var 1*var 1*var 0*var 0+5*var 0*var 0*var 0*var 0)))
    (4*var 0*var 1*(var 1*var 1-var 0*var 0)*(var 1*var 1+var 0*var 0)) rfl
theorem quint_error (p q : Int) :
    qd q - quint p q = (q-p)*(q-p)*(q-p)*(8*q*q+9*q*p+3*p*p) :=
  poly_eq_of_norm (values [p,q])
    ((8*var 1*var 1*var 1*var 1*var 1) - (15*var 1*var 1*var 1*var 1*var 0-10*var 1*var 1*var 0*var 0*
      var 0+3*var 0*var 0*var 0*var 0*var 0))
    ((var 1-var 0)*(var 1-var 0)*(var 1-var 0)*(8*var 1*var 1+9*var 1*var 0+3*var 0*var 0)) rfl
theorem quint_sum (p q : Int) :
    qd q + quint p q = (q+p)*(q+p)*(q+p)*(8*q*q-9*q*p+3*p*p) :=
  poly_eq_of_norm (values [p,q])
    ((8*var 1*var 1*var 1*var 1*var 1) + (15*var 1*var 1*var 1*var 1*var 0-10*var 1*var 1*var 0*var 0*
      var 0+3*var 0*var 0*var 0*var 0*var 0))
    ((var 1+var 0)*(var 1+var 0)*(var 1+var 0)*(8*var 1*var 1-9*var 1*var 0+3*var 0*var 0)) rfl
theorem quint_step (p q : Int) :
    quint p q - 8*q*q*q*q*p = p*(q*q-p*p)*(7*q*q-3*p*p) :=
  poly_eq_of_norm (values [p,q])
    ((15*var 1*var 1*var 1*var 1*var 0-10*var 1*var 1*var 0*var 0*var 0+3*var 0*var 0*var 0*var 0*var 0) -
      8*var 1*var 1*var 1*var 1*var 0)
    (var 0*(var 1*var 1-var 0*var 0)*(7*var 1*var 1-3*var 0*var 0)) rfl
theorem quint_correction (p q : Int) :
    quint p q - 4*q*q*cube p q = 3*p*(q*q-p*p)*(q*q-p*p) :=
  poly_eq_of_norm (values [p,q])
    ((15*var 1*var 1*var 1*var 1*var 0-10*var 1*var 1*var 0*var 0*var 0+3*var 0*var 0*var 0*var 0*var 0) -
      4*var 1*var 1*(3*var 1*var 1*var 0-var 0*var 0*var 0))
    (3*var 0*(var 1*var 1-var 0*var 0)*(var 1*var 1-var 0*var 0)) rfl
theorem quint_taylor (p q : Int) :
    quint p q = p*(8*q*q*q*q+4*q*q*(q*q-p*p)+3*(q*q-p*p)*(q*q-p*p)) :=
  poly_eq_of_norm (values [p,q])
    ((15*var 1*var 1*var 1*var 1*var 0-10*var 1*var 1*var 0*var 0*var 0+3*var 0*var 0*var 0*var 0*var 0))
    (var 0*(8*var 1*var 1*var 1*var 1+4*var 1*var 1*(var 1*var 1-var 0*var 0)+3*(var 1*var 1-var 0*var 0)*
      (var 1*var 1-var 0*var 0))) rfl
theorem quint_positive_form (p q : Int) :
    3*quint p q = p*((3*p*p-5*q*q)*(3*p*p-5*q*q)+20*(q*q)*(q*q)) :=
  poly_eq_of_norm (values [p,q])
    (3*(15*var 1*var 1*var 1*var 1*var 0-10*var 1*var 1*var 0*var 0*var 0+3*var 0*var 0*var 0*var 0*var 0))
    (var 0*((3*var 0*var 0-5*var 1*var 1)*(3*var 0*var 0-5*var 1*var 1)+20*(var 1*var 1)*(var 1*var 1))) rfl

theorem halley_scale_pos (h : 0 < q) : 0 < hd p q := by
  have e : 0 < q*q := imul_pos_af h h
  unfold hd
  rw [imul_assoc 3]
  exact imul_pos_af h (ilt_add_pos_nonneg e (imul_nonneg_af (by decide) (isq_nonneg_af _)))

theorem halley_below (h : p ≤ q) : hn p q ≤ hd p q := by
  apply ile_of_sub_nonneg
  rw [halley_error]
  exact imul_nonneg_af (isq_nonneg_af _) (isub_nonneg_of_le h)

theorem halley_above (h : q ≤ p) : hd p q ≤ hn p q := by
  apply ile_of_sub_nonneg
  rw [← revGap, halley_error, ← imul_neg, revGap]
  exact imul_nonneg_af (isq_nonneg_af _) (isub_nonneg_of_le h)

theorem pade_below (h : p ≤ q) : pn p q ≤ pd p q := by
  apply ile_of_sub_nonneg
  rw [pade_error, imul_assoc ((q-p)*(q-p)) (q-p)]
  exact imul_nonneg_af (isq_nonneg_af _) (isub_nonneg_of_le h)

theorem quint_dominates (a : 0 ≤ p) : 4*q*q*cube p q ≤ quint p q := by
  apply ile_of_sub_nonneg
  rw [quint_correction, imul_assoc (3*p)]
  exact imul_nonneg_af (imul_nonneg_af (by decide) a) (isq_nonneg_af _)

theorem quint_below (a : 0 ≤ p) (b : p ≤ q) : quint p q ≤ qd q := by
  apply ile_of_sub_nonneg
  rw [quint_error, imul_assoc 8, imul_assoc 3]
  have h := ile_trans_af a b
  exact imul_nonneg_af (imul_nonneg_af (isq_nonneg_af _) (isub_nonneg_of_le b))
    (ile_add_nonneg (ile_add_nonneg (imul_nonneg_af (by decide) (isq_nonneg_af _))
      (imul_nonneg_af (imul_nonneg_af (by decide) h) a))
      (imul_nonneg_af (by decide) (isq_nonneg_af _)))

/-- Gain of the odd polynomial p(aq⁴ + bp²q² + cp⁴). -/
def gain (a b c p q : Int) := a*q*q*q*q+b*p*p*q*q+c*p*p*p*p
def muon (x y : Int) := x*gain 34445 (-47750) 20315 x y

theorem gain_discriminant (a b c p q : Int) :
    4*c*gain a b c p q = (2*c*p*p+b*q*q)*(2*c*p*p+b*q*q)+(4*a*c-b*b)*(q*q)*(q*q) :=
  poly_eq_of_norm (values [a,b,c,p,q])
    (4*var 2*(var 0*var 4*var 4*var 4*var 4+var 1*var 3*var 3*var 4*var 4+var 2*var 3*var 3*var 3*var 3))
    ((2*var 2*var 3*var 3+var 1*var 4*var 4)*(2*var 2*var 3*var 3+var 1*var 4*var 4)+(4*var 0*var 2-var 1*
      var 1)*(var 4*var 4)*(var 4*var 4)) rfl
theorem gain_unit (a b c q : Int) :
    a*q*q*q*q+b*q*q*q*q+c*q*q*q*q = (a+b+c)*q*q*q*q :=
  poly_eq_of_norm (values [a,b,c,q])
    (var 0*var 3*var 3*var 3*var 3+var 1*var 3*var 3*var 3*var 3+var 2*var 3*var 3*var 3*var 3)
    ((var 0+var 1+var 2)*var 3*var 3*var 3*var 3) rfl
theorem gain_slope (a b c p q : Int) :
    p*gain a b c p q - (a+b+c)*p*q*q*q*q = p*(p*p-q*q)*(b*q*q+c*(p*p+q*q)) :=
  poly_eq_of_norm (values [a,b,c,p,q])
    (var 3*(var 0*var 4*var 4*var 4*var 4+var 1*var 3*var 3*var 4*var 4+var 2*var 3*var 3*var 3*var 3) -
      (var 0+var 1+var 2)*var 3*var 4*var 4*var 4*var 4)
    (var 3*(var 3*var 3-var 4*var 4)*(var 1*var 4*var 4+var 2*(var 3*var 3+var 4*var 4))) rfl

theorem gain_nonnegative (a b c : Int) (h : b*b ≤ 4*a*c) : 0 ≤ 4*c*gain a b c p q := by
  rw [gain_discriminant, imul_assoc (4*a*c-b*b)]
  exact ile_add_nonneg (isq_nonneg_af _) (imul_nonneg_af (isub_nonneg_of_le h) (isq_nonneg_af _))

theorem muon_sign (hp : 0 ≤ p) : 0 ≤ muon p q := by
  apply cancelNonneg (k := 81260) (by decide) (by decide)
  unfold muon
  rw [← imul_assoc, imul_comm _ p, imul_assoc]
  exact imul_nonneg_af hp (gain_nonnegative p q 34445 (-47750) 20315 (by decide))

theorem muon_unit : muon q q = 7010*q*q*q*q*q := by
  unfold muon gain
  rw [gain_unit, imul_comm]
  rfl

theorem muon_odd : muon (-p) q = -muon p q := by
  unfold muon gain
  repeat rw [imul_neg]
  repeat rw [ineg_mul]
  repeat rw [ineg_neg]

/-! ## Singular values and dual pairing

The list may include zero singular values. Its length is then a rank
budget. Pairing against a diagonal of the transformed test matrix needs
only a componentwise spectral bound.
-/

variable {I : Type} (is : List I) (σ τ : I → Int)

def rankBudget := Int.ofNat is.length
def nuclear := total is σ
def frobSq := dot is σ σ
def offDiag : List I → (I → Int) → Int
  | [], _ => 0
  | i :: js, s => s i*total js s + offDiag js s

theorem sum_nonneg (h : ∀ i, 0 ≤ σ i) : 0 ≤ total is σ := by
  rw [← total_zero is]
  exact total_mono is h

theorem constant_trace (a : Int) : total is (fun _ => a) = rankBudget is*a := by
  induction is with
  | nil => exact (izero_mul _).symm
  | cons i js ih =>
    change a + total js (fun _ => a) = (rankBudget js + 1)*a
    rw [ih, iadd_mul, ione_mul, iadd_comm]

theorem trace_sub : total is (fun i => σ i - τ i) = total is σ - total is τ := by
  induction is with
  | nil => rfl
  | cons i js ih =>
    change σ i - τ i + total js (fun j => σ j - τ j) =
      (σ i + total js σ) - (τ i + total js τ)
    rw [ih, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, ineg_add, iadd_four_swap]

theorem frobenius_nonneg : 0 ≤ frobSq is σ :=
  sum_nonneg is _ fun _ => isq_nonneg_af _

theorem offdiag_nonneg (h : ∀ i, 0 ≤ σ i) : 0 ≤ offDiag is σ := by
  induction is with
  | nil => exact ile_refl_af _
  | cons i js ih => exact ile_add_nonneg (imul_nonneg_af (h i) (sum_nonneg js σ h)) ih

theorem nuclear_expansion :
    nuclear is σ * nuclear is σ = frobSq is σ + 2*offDiag is σ := by
  unfold nuclear frobSq dot
  induction is with
  | nil => rfl
  | cons i js ih =>
    dsimp only [total, offDiag]
    have e (x y z : Int) : (x+y)*(x+y) = x*x+(y*y-2*z)+2*(x*y+z) :=
      poly_eq_of_norm (values [x,y,z])
        ((var 0+var 1)*(var 0+var 1))
        (var 0*var 0+(var 1*var 1-2*var 2)+2*(var 0*var 1+var 2)) rfl
    rw [e (σ i) (total js σ) (offDiag js σ), ih, Int.sub_eq_add_neg,
      iadd_assoc (total js _), iadd_neg_right, iadd_zero]

theorem nuclear_lower (h : ∀ i, 0 ≤ σ i) : frobSq is σ ≤ nuclear is σ * nuclear is σ := by
  rw [nuclear_expansion]
  exact addSlack (imul_nonneg_af (by decide) (offdiag_nonneg is σ h))

theorem trace_dual (h : ∀ i, 0 ≤ σ i) (s : Int) (b : ∀ i, τ i ≤ s) :
    dot is σ τ ≤ s*nuclear is σ := by
  unfold dot nuclear
  rw [← total_scale]
  apply total_mono
  intro i
  rw [imul_comm s]
  exact imul_le_left (h i) (b i)

theorem trace_attained (s : Int) : dot is σ (fun _ => s) = s*nuclear is σ := by
  rw [dot_comm]
  exact total_scale is s σ

theorem spectral_upper (h : ∀ i, 0 ≤ σ i) (s : Int) (b : ∀ i, σ i ≤ s) :
    frobSq is σ ≤ s*nuclear is σ := trace_dual is σ σ h s b

theorem nuclear_budget (s : Int) (b : ∀ i, σ i ≤ s) :
    nuclear is σ ≤ rankBudget is * s := by
  rw [← constant_trace]
  exact total_mono is b

theorem spectral_budget (h : ∀ i, 0 ≤ σ i) (s : Int) (a : 0 ≤ s) (b : ∀ i, σ i ≤ s) :
    frobSq is σ ≤ rankBudget is * (s*s) := by
  have e := imul_le_left a (nuclear_budget is σ s b)
  rw [← imul_assoc, imul_comm s (rankBudget is), imul_assoc] at e
  exact ile_trans_af (spectral_upper is σ h s b) e

theorem trace_scatter (a : Int) :
    frobSq is (fun i => σ i - a) = frobSq is σ + rankBudget is*(a*a) - (2*a)*nuclear is σ := by
  have e (x : Int) : (x-a)*(x-a) = x*x+a*a-(2*a)*x :=
    poly_eq_of_norm (values [x,a])
        ((var 0-var 1)*(var 0-var 1))
        (var 0*var 0+var 1*var 1-(2*var 1)*var 0) rfl
  unfold frobSq dot nuclear
  rw [total_congr is (fun i => e (σ i)), trace_sub, total_add, constant_trace, total_scale]

theorem nuclear_slack :
    total is (fun i => frobSq is (fun j => σ j - σ i)) =
      2*(rankBudget is*frobSq is σ - nuclear is σ*nuclear is σ) := by
  have e (i : I) :
      frobSq is (fun j => σ j - σ i) =
        frobSq is σ + rankBudget is*(σ i*σ i) - (2*nuclear is σ)*σ i := by
    rw [trace_scatter, imul_assoc (2 : Int), imul_comm (σ i) (nuclear is σ), imul_assoc (2 : Int)]
  rw [total_congr is e, trace_sub, total_add, constant_trace, total_scale, total_scale]
  change rankBudget is*frobSq is σ + rankBudget is*frobSq is σ -
    (2*nuclear is σ)*nuclear is σ = _
  rw [← itwo_mul, imul_assoc 2, imul_sub]

theorem nuclear_upper : nuclear is σ * nuclear is σ ≤ rankBudget is * frobSq is σ := by
  have h := sum_nonneg is (fun i => frobSq is (fun j => σ j - σ i))
    (fun _ => frobenius_nonneg _ _)
  rw [nuclear_slack] at h
  apply ile_of_sub_nonneg
  exact cancelNonneg (k := 2) (by decide) (by decide) h

theorem uniform_frobenius (s : Int) : frobSq is (fun _ => s) = rankBudget is*(s*s) :=
  constant_trace _ _

theorem nuclear_saturation (s : Int) :
    nuclear is (fun _ => s)*nuclear is (fun _ => s) = rankBudget is*frobSq is (fun _ => s) := by
  unfold nuclear
  rw [constant_trace, uniform_frobenius, imul_four_swap, imul_assoc]

theorem rank_one (i : I) : frobSq [i] σ = nuclear [i] σ * nuclear [i] σ := by
  dsimp only [nuclear, frobSq, dot, total]
  rw [iadd_zero, iadd_zero]

theorem frobenius_scale (a : Int) :
    frobSq is (fun i => a*σ i) = (a*a)*frobSq is σ := by
  unfold frobSq dot
  rw [← total_scale]
  exact total_congr is fun i => imul_four_swap a (σ i) a (σ i)

theorem polar_error : frobSq is (fun i => σ i - 1) =
    frobSq is σ + rankBudget is - 2*nuclear is σ := by
  rw [trace_scatter, imul_one, imul_one, imul_one]

/-! ## Velocity prediction and deterministic diffusion

The forward matrix has rows (a,b) and (−b,a). Reversing a step
uses its transpose. The determinant stays d² at zero signal.
-/

def noisy (a b x y : Int) := a*x+b*y
def vel (a b x y : Int) := a*y-b*x

theorem rotation_energy (a b x y : Int) :
    noisy a b x y * noisy a b x y + vel a b x y * vel a b x y = (a*a+b*b)*(x*x+y*y) :=
  poly_eq_of_norm (values [a,b,x,y])
    ((var 0*var 2+var 1*var 3) * (var 0*var 2+var 1*var 3) + (var 0*var 3-var 1*var 2) *
      (var 0*var 3-var 1*var 2))
    ((var 0*var 0+var 1*var 1)*(var 2*var 2+var 3*var 3)) rfl
theorem rotation_x (a b x y : Int) :
    a*noisy a b x y - b*vel a b x y = (a*a+b*b)*x :=
  poly_eq_of_norm (values [a,b,x,y])
    (var 0*(var 0*var 2+var 1*var 3) - var 1*(var 0*var 3-var 1*var 2))
    ((var 0*var 0+var 1*var 1)*var 2) rfl
theorem rotation_y (a b x y : Int) :
    b*noisy a b x y + a*vel a b x y = (a*a+b*b)*y :=
  poly_eq_of_norm (values [a,b,x,y])
    (var 1*(var 0*var 2+var 1*var 3) + var 0*(var 0*var 3-var 1*var 2))
    ((var 0*var 0+var 1*var 1)*var 3) rfl
theorem rotation_det (a b : Int) :
    a*a-b*(-b) = a*a+b*b :=
  poly_eq_of_norm (values [a,b])
    (var 0*var 0-var 1*(-var 1))
    (var 0*var 0+var 1*var 1) rfl
theorem rotation_rows (a b : Int) :
    a*(-b)+b*a = 0 :=
  poly_eq_of_norm (values [a,b])
    (var 0*(-var 1)+var 1*var 0)
    (0) rfl
theorem rotation_gram (a b x y u v : Int) :
    noisy a b x y*(a*u+b*v)+vel a b x y*(a*v-b*u) = (a*a+b*b)*(x*u+y*v) :=
  poly_eq_of_norm (values [a,b,x,y,u,v])
    ((var 0*var 2+var 1*var 3)*(var 0*var 4+var 1*var 5)+(var 0*var 3-var 1*var 2)*(var 0*var 5-var 1*var 4))
    ((var 0*var 0+var 1*var 1)*(var 2*var 4+var 3*var 5)) rfl
theorem rotation_area (a b x y u v : Int) :
    noisy a b x y*(a*v-b*u)-vel a b x y*(a*u+b*v) = (a*a+b*b)*(x*v-y*u) :=
  poly_eq_of_norm (values [a,b,x,y,u,v])
    ((var 0*var 2+var 1*var 3)*(var 0*var 5-var 1*var 4)-(var 0*var 3-var 1*var 2)*(var 0*var 4+var 1*var 5))
    ((var 0*var 0+var 1*var 1)*(var 2*var 5-var 3*var 4)) rfl
theorem rotation_composition (a b c d x y : Int) :
    c*noisy a b x y+d*vel a b x y = (c*a-d*b)*x+(c*b+d*a)*y :=
  poly_eq_of_norm (values [a,b,c,d,x,y])
    (var 2*(var 0*var 4+var 1*var 5)+var 3*(var 0*var 5-var 1*var 4))
    ((var 2*var 0-var 3*var 1)*var 4+(var 2*var 1+var 3*var 0)*var 5) rfl
theorem ddim_transport (a b c d x y : Int) :
    (c*a+d*b)*noisy a b x y+(d*a-c*b)*vel a b x y = (a*a+b*b)*(c*x+d*y) :=
  poly_eq_of_norm (values [a,b,c,d,x,y])
    ((var 2*var 0+var 3*var 1)*(var 0*var 4+var 1*var 5)+(var 3*var 0-var 2*var 1)*(var 0*var 5-var 1*var 4))
    ((var 0*var 0+var 1*var 1)*(var 2*var 4+var 3*var 5)) rfl
theorem ddim_coefficients (a b c d : Int) :
    (c*a+d*b)*(c*a+d*b)+(d*a-c*b)*(d*a-c*b) = (a*a+b*b)*(c*c+d*d) :=
  poly_eq_of_norm (values [a,b,c,d])
    ((var 2*var 0+var 3*var 1)*(var 2*var 0+var 3*var 1)+(var 3*var 0-var 2*var 1)*(var 3*var 0-var 2*var 1))
    ((var 0*var 0+var 1*var 1)*(var 2*var 2+var 3*var 3)) rfl
theorem noise_only_residual (a b x y : Int) :
    noisy a b x y - b*y = a*x :=
  poly_eq_of_norm (values [a,b,x,y])
    ((var 0*var 2+var 1*var 3) - var 1*var 3)
    (var 0*var 2) rfl

variable (a b d x y : Int)

theorem rotation_unit (h : a*a+b*b = d*d) : a*a-b*(-b) = d*d := (rotation_det a b).trans h

theorem rotation_isometry (h : a*a+b*b = d*d) :
    noisy a b x y*noisy a b x y + vel a b x y*vel a b x y = d*d*(x*x+y*y) := by
  rw [rotation_energy, h]

theorem clean_inverse (h : a*a+b*b = d*d) :
    a*noisy a b x y - b*vel a b x y = d*d*x := by rw [rotation_x, h]

theorem noise_inverse (h : a*a+b*b = d*d) :
    b*noisy a b x y + a*vel a b x y = d*d*y := by rw [rotation_y, h]

theorem rotation_injective (u v : Int) (h : a*a+b*b = d*d) (hdn : d ≠ 0)
    (hz : noisy a b x y = noisy a b u v) (hv : vel a b x y = vel a b u v) : x = u ∧ y = v := by
  have cancel {s t : Int} (e : d*d*s = d*d*t) : s = t := by
    rw [imul_assoc, imul_assoc] at e
    exact imul_cancel_ne_zero_af hdn (imul_cancel_ne_zero_af hdn e)
  constructor
  · apply cancel
    rw [← clean_inverse a b d x y h, ← clean_inverse a b d u v h, hz, hv]
  · apply cancel
    rw [← noise_inverse a b d x y h, ← noise_inverse a b d u v h, hz, hv]

theorem terminal_signal : noisy 0 b x y = b*y := by unfold noisy; rw [izero_mul, izero_add]

theorem terminal_velocity : vel 0 b x y = -(b*x) := by
  unfold vel
  rw [izero_mul, Int.sub_eq_add_neg, izero_add]

theorem terminal_recovery (u : Int) (hb : b ≠ 0) (hv : vel 0 b x y = -(b*u)) : x = u := by
  rw [terminal_velocity] at hv
  have e := congrArg Neg.neg hv
  rw [ineg_neg, ineg_neg] at e
  exact imul_cancel_ne_zero_af hb e

theorem terminal_invertible (hb : b ≠ 0) : 0 < 0*0-b*(-b) := by
  rw [rotation_det, izero_mul, izero_add]
  exact isq_pos_of_ne_zero_af hb

theorem terminal_noise_ambiguity (u : Int) : noisy 0 b x y = noisy 0 b u y := by
  rw [terminal_signal, terminal_signal]

theorem ddim_step (c s : Int) (h : a*a+b*b = d*d) :
    (c*a+s*b)*noisy a b x y+(s*a-c*b)*vel a b x y = d*d*noisy c s x y := by
  rw [ddim_transport, h]
  rfl

theorem clean_endpoint : vel a 0 x y = a*y := by
  unfold vel
  rw [izero_mul, Int.sub_eq_add_neg]
  exact iadd_zero _

/-! ## Decay and preconditioning

d is the preconditioner denominator, r the step and l the decay rate.
The two updates use the same incoming direction m. Coupling changes
the moments too when the gradient is regularised before accumulation.
-/

def adamW (d r l w m : Int) := d*(1-r*l)*w-r*m
def coupled (d r l w m : Int) := d*w-r*(m+l*w)

theorem decay_gap (d r l w m : Int) :
    coupled d r l w m - adamW d r l w m = r*l*w*(d-1) :=
  poly_eq_of_norm (values [d,r,l,w,m])
    ((var 0*var 3-var 1*(var 4+var 2*var 3)) - (var 0*(1-var 1*var 2)*var 3-var 1*var 4))
    (var 1*var 2*var 3*(var 0-1)) rfl
theorem decoupled_displacement (d r l w m : Int) :
    d*w-adamW d r l w m = r*(m+d*l*w) :=
  poly_eq_of_norm (values [d,r,l,w,m])
    (var 0*var 3-(var 0*(1-var 1*var 2)*var 3-var 1*var 4))
    (var 1*(var 4+var 0*var 2*var 3)) rfl
theorem coupled_displacement (d r l w m : Int) :
    d*w-coupled d r l w m = r*(m+l*w) :=
  poly_eq_of_norm (values [d,r,l,w,m])
    (var 0*var 3-(var 0*var 3-var 1*(var 4+var 2*var 3)))
    (var 1*(var 4+var 2*var 3)) rfl
theorem adam_gain (d r l w m v : Int) :
    adamW d r l w m - (d*(1-r*l)*v-r*m) = d*(1-r*l)*(w-v) :=
  poly_eq_of_norm (values [d,r,l,w,m,v])
    ((var 0*(1-var 1*var 2)*var 3-var 1*var 4) - (var 0*(1-var 1*var 2)*var 5-var 1*var 4))
    (var 0*(1-var 1*var 2)*(var 3-var 5)) rfl
theorem adam_response (d r l w m n : Int) :
    adamW d r l w m - (d*(1-r*l)*w-r*n) = r*(n-m) :=
  poly_eq_of_norm (values [d,r,l,w,m,n])
    ((var 0*(1-var 1*var 2)*var 3-var 1*var 4) - (var 0*(1-var 1*var 2)*var 3-var 1*var 5))
    (var 1*(var 5-var 4)) rfl
theorem adam_two_steps (d r l w m n : Int) :
    d*(1-r*l)*adamW d r l w m-r*d*n = d*d*(1-r*l)*(1-r*l)*w-r*d*((1-r*l)*m+n) :=
  poly_eq_of_norm (values [d,r,l,w,m,n])
    (var 0*(1-var 1*var 2)*(var 0*(1-var 1*var 2)*var 3-var 1*var 4)-var 1*var 0*var 5)
    (var 0*var 0*(1-var 1*var 2)*(1-var 1*var 2)*var 3-var 1*var 0*((1-var 1*var 2)*var 4+var 5)) rfl
theorem adam_order (d r l w m n : Int) :
    (d*(1-r*l)*adamW d r l w m-r*d*n)-(d*(1-r*l)*(d*(1-r*l)*w-r*n)-r*d*m) = d*r*r*l*(m-n) :=
  poly_eq_of_norm (values [d,r,l,w,m,n])
    ((var 0*(1-var 1*var 2)*(var 0*(1-var 1*var 2)*var 3-var 1*var 4)-var 1*var 0*var 5)-(var 0*(1-var 1*
      var 2)*(var 0*(1-var 1*var 2)*var 3-var 1*var 5)-var 1*var 0*var 4))
    (var 0*var 1*var 1*var 2*(var 4-var 5)) rfl
theorem decay_surplus (r l w : Int) :
    w*w-((1-r*l)*w)*((1-r*l)*w) = r*l*(2-r*l)*(w*w) :=
  poly_eq_of_norm (values [r,l,w])
    (var 2*var 2-((1-var 0*var 1)*var 2)*((1-var 0*var 1)*var 2))
    (var 0*var 1*(2-var 0*var 1)*(var 2*var 2)) rfl
theorem coupled_variance (l w m : Int) :
    (m+l*w)*(m+l*w)-m*m = l*w*(2*m+l*w) :=
  poly_eq_of_norm (values [l,w,m])
    ((var 2+var 0*var 1)*(var 2+var 0*var 1)-var 2*var 2)
    (var 0*var 1*(2*var 2+var 0*var 1)) rfl
theorem coupled_even_variance (l w m : Int) :
    (m+l*w)*(m+l*w)+(-m+l*w)*(-m+l*w) = 2*(m*m+l*l*w*w) :=
  poly_eq_of_norm (values [l,w,m])
    ((var 2+var 0*var 1)*(var 2+var 0*var 1)+(-var 2+var 0*var 1)*(-var 2+var 0*var 1))
    (2*(var 2*var 2+var 0*var 0*var 1*var 1)) rfl

variable (r l w m : Int)

theorem decay_equal : coupled d r l w m = adamW d r l w m ↔ r*l*w*(d-1) = 0 := by
  constructor
  · intro e
    rw [← decay_gap d r l w m, e, isub_self]
  · intro e
    exact isub_eq_zero_iff.mp ((decay_gap d r l w m).trans e)

theorem decay_separation (a : r*l*w ≠ 0) (b : d ≠ 1) :
    coupled d r l w m ≠ adamW d r l w m := by
  intro e
  exact b (isub_eq_zero_iff.mp (imul_cancel_ne_zero_af a
    (((decay_equal d r l w m).mp e).trans (imul_zero _).symm)))

theorem decay_order (a : 0 ≤ r*l*w) (b : 1 ≤ d) : adamW d r l w m ≤ coupled d r l w m := by
  apply ile_of_sub_nonneg
  rw [decay_gap]
  exact imul_nonneg_af a (isub_nonneg_of_le b)

theorem adam_fixed (a : r ≠ 0) : adamW d r l w m = d*w ↔ m+d*l*w = 0 := by
  constructor
  · intro e
    have t := decoupled_displacement d r l w m
    rw [e, isub_self] at t
    exact imul_cancel_ne_zero_af a (t.symm.trans (imul_zero _).symm)
  · intro e
    apply Eq.symm
    apply isub_eq_zero_iff.mp
    rw [decoupled_displacement, e, imul_zero]

theorem decay_contraction (a : 0 ≤ r*l) (b : r*l ≤ 2) :
    ((1-r*l)*w)*((1-r*l)*w) ≤ w*w := by
  apply ile_of_sub_nonneg
  rw [decay_surplus]
  exact imul_nonneg_af (imul_nonneg_af a (isub_nonneg_of_le b)) (isq_nonneg_af _)

/-! ## Geometric bias correction with retention a/b

After n steps the common denominator is bⁿ. The newest sample has
numerator weight (b−a)bⁿ when extending a history of length n.
-/

def ema (a b x y : Int) := a*x+(b-a)*y
def pow (z : Int) : Nat → Int
  | 0 => 1
  | n+1 => z*pow z n

def series (a b : Int) : Nat → Int
  | 0 => 0
  | n+1 => a*series a b n + pow b n

def acc (a b : Int) (sample : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => ema a b (acc a b sample n) (pow b n * sample n)

def bias (a b : Int) (n : Nat) := pow b n - pow a n

theorem ema_innovation (a b x y : Int) :
    ema a b x y - b*x = (b-a)*(y-x) :=
  poly_eq_of_norm (values [a,b,x,y])
    ((var 0*var 2+(var 1-var 0)*var 3) - var 1*var 2)
    ((var 1-var 0)*(var 3-var 2)) rfl
theorem ema_lag (a b x y : Int) :
    b*y - ema a b x y = a*(y-x) :=
  poly_eq_of_norm (values [a,b,x,y])
    (var 1*var 3 - (var 0*var 2+(var 1-var 0)*var 3))
    (var 0*(var 3-var 2)) rfl
theorem ema_energy (a b x y : Int) :
    b*(a*(x*x)+(b-a)*(y*y))-ema a b x y*ema a b x y = a*(b-a)*((x-y)*(x-y)) :=
  poly_eq_of_norm (values [a,b,x,y])
    (var 1*(var 0*(var 2*var 2)+(var 1-var 0)*(var 3*var 3))-(var 0*var 2+(var 1-var 0)*var 3)*(var 0*
      var 2+(var 1-var 0)*var 3))
    (var 0*(var 1-var 0)*((var 2-var 3)*(var 2-var 3))) rfl
theorem ema_two_samples (a b x y z : Int) :
    a*ema a b x y+(b-a)*b*z = a*a*x+(b-a)*(a*y+b*z) :=
  poly_eq_of_norm (values [a,b,x,y,z])
    (var 0*(var 0*var 2+(var 1-var 0)*var 3)+(var 1-var 0)*var 1*var 4)
    (var 0*var 0*var 2+(var 1-var 0)*(var 0*var 3+var 1*var 4)) rfl
theorem coupled_mean (a b x y l w : Int) :
    (a*x+(b-a)*(y+l*w))-ema a b x y = (b-a)*l*w :=
  poly_eq_of_norm (values [a,b,x,y,l,w])
    ((var 0*var 2+(var 1-var 0)*(var 3+var 4*var 5))-(var 0*var 2+(var 1-var 0)*var 3))
    ((var 1-var 0)*var 4*var 5) rfl

variable (n : Nat) (sample : Nat → Int)

theorem ema_sandwich (h : 0 ≤ a) (k : a ≤ b) (e : x ≤ y) :
    b*x ≤ ema a b x y ∧ ema a b x y ≤ b*y := by
  constructor <;> apply ile_of_sub_nonneg
  · rw [ema_innovation]
    exact imul_nonneg_af (isub_nonneg_of_le k) (isub_nonneg_of_le e)
  · rw [ema_lag]
    exact imul_nonneg_af h (isub_nonneg_of_le e)

theorem ema_jensen (h : 0 ≤ a) (k : a ≤ b) :
    ema a b x y*ema a b x y ≤ b*ema a b (x*x) (y*y) := by
  apply ile_of_sub_nonneg
  rw [show ema a b (x*x) (y*y) = a*(x*x)+(b-a)*(y*y) from rfl, ema_energy]
  exact imul_nonneg_af (imul_nonneg_af h (isub_nonneg_of_le k)) (isq_nonneg_af _)

theorem ema_const : ema a b x x = b*x := by
  unfold ema
  rw [isub_mul, Int.sub_eq_add_neg, iadd_comm (b*x), ← iadd_assoc, iadd_neg_right, izero_add]

theorem power_append (k : Nat) : pow a (n+k) = pow a n * pow a k := by
  induction k with
  | zero => exact (imul_one _).symm
  | succ k ih => rw [Nat.add_succ, pow, ih, pow, ← imul_assoc, imul_comm a, imul_assoc]

theorem power_nonneg (h : 0 ≤ a) : 0 ≤ pow a n := by
  induction n with
  | zero => exact (ile_nonneg_ofNat 1)
  | succ n ih => exact imul_nonneg_af h ih

theorem power_pos (h : 0 < a) : 0 < pow a n := by
  induction n with
  | zero => exact (ilt_iff_exists_succ _ _).mpr ⟨0,rfl⟩
  | succ n ih => exact imul_pos_af h ih

theorem bias_step : bias a b (n+1) = a*bias a b n + (b-a)*pow b n := by
  unfold bias
  rw [pow, pow]
  have e (u v : Int) : b*u-a*v = a*(u-v)+(b-a)*u :=
    poly_eq_of_norm (values [a,b,u,v])
        (var 1*var 2-var 0*var 3)
        (var 0*(var 2-var 3)+(var 1-var 0)*var 2) rfl
  exact e _ _

theorem geometric_bias : (b-a)*series a b n = pow b n - pow a n := by
  induction n with
  | zero => exact (imul_zero _).trans (isub_self _).symm
  | succ n ih =>
    rw [series, imul_add, ← imul_assoc, imul_comm _ a, imul_assoc, ih]
    exact (bias_step a b n).symm

theorem bias_cocycle (k : Nat) : bias a b (n+k) = pow b n*bias a b k + pow a k*bias a b n := by
  unfold bias
  rw [power_append, power_append]
  have e (u v s t : Int) : u*s-v*t = u*(s-t)+t*(u-v) :=
    poly_eq_of_norm (values [u,v,s,t])
        (var 0*var 2-var 1*var 3)
        (var 0*(var 2-var 3)+var 3*(var 0-var 1)) rfl
  exact e _ _ _ _

theorem series_nonneg (h : 0 ≤ a) (k : 0 ≤ b) : 0 ≤ series a b n := by
  induction n with
  | zero => exact ile_refl_af _
  | succ n ih => exact ile_add_nonneg (imul_nonneg_af h ih) (power_nonneg b n k)

theorem bias_nonneg (h : 0 ≤ a) (k : a ≤ b) : 0 ≤ bias a b n := by
  unfold bias
  rw [← geometric_bias]
  exact imul_nonneg_af (isub_nonneg_of_le k) (series_nonneg a b n h (ile_trans_af h k))

theorem bias_positive (h : 0 ≤ a) (k : a < b) : 0 < bias a b (n+1) := by
  have e : b = a+(b-a) := by
    rw [Int.sub_eq_add_neg, iadd_comm b, ← iadd_assoc, iadd_neg_right, izero_add]
  have hb : 0 < b := e.symm ▸ ilt_add_nonneg_pos h (positiveGap k)
  have hab : a ≤ b := by
    rcases (ilt_iff_exists_succ _ _).mp k with ⟨i,hi⟩
    exact (izdiff_le_iff_nonneg _ _).mpr ⟨i+1, hi⟩
  rw [bias_step]
  exact ilt_add_nonneg_pos (imul_nonneg_af h (bias_nonneg a b n h hab))
    (imul_pos_af (positiveGap k) (power_pos b n hb))

theorem acc_constant : acc a b (fun _ => x) n = bias a b n*x := by
  induction n with
  | zero => exact (izero_mul x).symm
  | succ n ih => rw [acc, ema, ih, bias_step, iadd_mul, imul_assoc, imul_assoc (b-a)]

theorem acc_linear (f : Nat → Int) :
    acc a b (fun i => sample i + f i) n = acc a b sample n + acc a b f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [acc, acc, acc, ih, ema, ema, ema, imul_add a, imul_add (pow b n), imul_add (b-a),
      iadd_four_swap]

theorem acc_scale : acc a b (fun i => x*sample i) n = x*acc a b sample n := by
  induction n with
  | zero => exact (imul_zero _).symm
  | succ n ih =>
    rw [acc, acc, ih, ema, ema, imul_add x, ← imul_assoc a, imul_comm a x, imul_assoc,
      ← imul_assoc (pow b n), imul_comm (pow b n) x, imul_assoc,
      ← imul_assoc (b-a), imul_comm (b-a) x, imul_assoc]

theorem acc_offset : acc a b (fun i => sample i + x) n = acc a b sample n + bias a b n*x := by
  rw [acc_linear a b n sample (fun _ => x), acc_constant]

theorem acc_mono (f : Nat → Int) (h : 0 ≤ a) (k : a ≤ b) (e : ∀ i, sample i ≤ f i) :
    acc a b sample n ≤ acc a b f n := by
  induction n with
  | zero => exact ile_refl_af _
  | succ n ih =>
    exact iadd_le_iadd_af (imul_le_left h ih)
      (imul_le_left (isub_nonneg_of_le k) (imul_le_left (power_nonneg b n (ile_trans_af h k)) (e n)))

theorem corrected_bound (h : 0 ≤ a) (k : a ≤ b) (e : ∀ i, sample i ≤ x) :
    acc a b sample n ≤ bias a b n*x := by
  rw [← acc_constant]
  exact acc_mono a b n sample _ h k e

theorem moment_nonneg (h : 0 ≤ a) (k : a ≤ b) :
    0 ≤ acc a b (fun i => sample i * sample i) n := by
  have t := acc_mono a b n (fun _ => 0) (fun i => sample i * sample i) h k (fun _ => isq_nonneg_af _)
  rw [acc_constant, imul_zero] at t
  exact t

/-! ## AMSGrad

The running upper envelope starts at zero. Inputs must already be
in common units when being compared across time.
-/

def higher (z t : Int) := if z ≤ t then t else z

def ams (v : Nat → Int) : Nat → Int
  | 0 => 0
  | k+1 => higher (ams v k) (v k)

theorem higher_left (h : y ≤ x) : higher x y = x := by
  unfold higher
  by_cases e : x ≤ y
  · rw [ite_eq_left e, ile_antisymm e h]
  · rw [ite_eq_right e]

theorem higher_right (h : x ≤ y) : higher x y = y := ite_eq_left h

theorem ams_step : ams sample n ≤ ams sample (n+1) := by
  rw [ams]
  cases ile_total (ams sample n) (sample n) with
  | inl h => rw [higher_right _ _ h]; exact h
  | inr h => rw [higher_left _ _ h]; exact ile_refl_af _

theorem ams_current : sample n ≤ ams sample (n+1) := by
  rw [ams]
  cases ile_total (ams sample n) (sample n) with
  | inl h => rw [higher_right _ _ h]; exact ile_refl_af _
  | inr h => rw [higher_left _ _ h]; exact h

theorem ams_monotone {i j : Nat} (e : i ≤ j) : ams sample i ≤ ams sample j := by
  induction e with
  | refl => exact ile_refl_af _
  | step h ih => exact ile_trans_af ih (ams_step _ _)

theorem ams_nonneg : 0 ≤ ams sample n := ams_monotone sample (Nat.zero_le n)

theorem ams_history {i : Nat} (h : i < n) : sample i ≤ ams sample n :=
  ile_trans_af (ams_current i sample) (ams_monotone sample h)

theorem ams_cap (c : 0 ≤ x) (e : ∀ i, i < n → sample i ≤ x) : ams sample n ≤ x := by
  induction n with
  | zero => exact c
  | succ n ih =>
    rw [ams]
    cases ile_total (ams sample n) (sample n) with
    | inl h => rw [higher_right _ _ h]; exact e _ (Nat.lt_succ_self _)
    | inr h => rw [higher_left _ _ h]; exact ih fun i hi => e i (Nat.lt_succ_of_lt hi)

theorem ams_freeze (h : sample n ≤ ams sample n) :
    ams sample (n+1) = ams sample n := higher_left _ _ h

theorem ams_record (h : ams sample n ≤ sample n) :
    ams sample (n+1) = sample n := higher_right _ _ h

theorem ams_variance (h : 0 ≤ a) (k : a ≤ b) :
    acc a b (fun i => sample i * sample i) n ≤
      bias a b n * ams (fun i => sample i * sample i) n := by
  let f := fun i => sample i * sample i
  have e (j : Nat) (c : ∀ i, i < j → f i ≤ ams f n) :
      acc a b f j ≤ acc a b (fun _ => ams f n) j := by
    induction j with
    | zero => exact ile_refl_af _
    | succ j ih =>
      exact iadd_le_iadd_af (imul_le_left h (ih fun i hi => c i (Nat.lt_succ_of_lt hi)))
        (imul_le_left (isub_nonneg_of_le k)
          (imul_le_left (power_nonneg b j (ile_trans_af h k)) (c _ (Nat.lt_succ_self _))))
  have t := e n (fun _ hi => ams_history n f hi)
  rw [acc_constant] at t
  exact t

theorem ams_rate {i : Nat} (h : i ≤ n) (s : 0 ≤ r) :
    r * ams sample i ≤ r * ams sample n :=
  imul_le_left s (ams_monotone sample h)

/-! ## Balanced pipelines

One slot is a matched forward/backward pair. GPipe and noninterleaved
1F1B have m useful slots and p−1 fill/drain slots. The ideal zero-bubble
model hides all of the latter by moving independent work. Stage numbering
starts at zero. Each live microbatch occupies one activation unit.
-/

def idle (p : Int) := p-1
def slots (p m : Int) := m+idle p
def gpipePeak (m width : Int) := m*width
def live (p m stage : Int) := min m (p-stage)
def peak (p m stage width : Int) := live p m stage*width
def exposed (p moved : Int) := higher 0 (idle p-moved)

theorem pipeline_balance (p m : Int) :
    2*slots p m - 2*m = 2*idle p :=
  poly_eq_of_norm (values [p,m])
    (2*(var 1+(var 0-1)) - 2*var 1)
    (2*(var 0-1)) rfl
theorem pipeline_cluster (p m : Int) :
    p*slots p m - p*m = p*(p-1) :=
  poly_eq_of_norm (values [p,m])
    (var 0*(var 1+(var 0-1)) - var 0*var 1)
    (var 0*(var 0-1)) rfl
theorem pipeline_efficiency (p m k : Int) :
    (m+k)*slots p m-m*(m+k+idle p) = k*idle p :=
  poly_eq_of_norm (values [p,m,k])
    ((var 1+var 2)*(var 1+(var 0-1))-var 1*(var 1+var 2+(var 0-1)))
    (var 2*(var 0-1)) rfl
theorem pipeline_depth (p m k : Int) :
    (p+k-1)*slots p m-idle p*(m+(p+k-1)) = k*m :=
  poly_eq_of_norm (values [p,m,k])
    ((var 0+var 2-1)*(var 1+(var 0-1))-(var 0-1)*(var 1+(var 0+var 2-1)))
    (var 2*var 1) rfl
theorem bubble_half (p m : Int) :
    slots p m-2*idle p = m-idle p :=
  poly_eq_of_norm (values [p,m])
    ((var 1+(var 0-1))-2*(var 0-1))
    (var 1-(var 0-1)) rfl
theorem bubble_target (p m a b : Int) :
    a*slots p m-b*idle p = a*m-(b-a)*idle p :=
  poly_eq_of_norm (values [p,m,a,b])
    (var 2*(var 1+(var 0-1))-var 3*(var 0-1))
    (var 2*var 1-(var 3-var 2)*(var 0-1)) rfl
theorem pipeline_split (p m k : Int) :
    k*slots p m-(k*m+idle p) = (k-1)*idle p :=
  poly_eq_of_norm (values [p,m,k])
    (var 2*(var 1+(var 0-1))-(var 2*var 1+(var 0-1)))
    ((var 2-1)*(var 0-1)) rfl

variable (s z : Int)

theorem idle_nonneg (h : 1 ≤ p) : 0 ≤ idle p := isub_nonneg_of_le h

theorem pipe_slots_pos (h : 1 ≤ p) (e : 0 < m) : 0 < slots p m :=
  ilt_add_pos_nonneg e (idle_nonneg p h)

theorem bubble_fraction_le_one (h : 0 ≤ m) : idle p ≤ slots p m := by
  unfold slots
  rw [iadd_comm]
  exact addSlack h

theorem bubble_monotone_batch (k : Int) (h : 1 ≤ p) (e : 0 ≤ k) :
    idle p * slots p m ≤ idle p * slots p (m+k) := by
  exact imul_le_left (idle_nonneg p h) (iadd_le_iadd_af (addSlack e) (ile_refl_af _))

theorem bubble_monotone_depth (k : Int) (h : 0 ≤ m) (e : 0 ≤ k) :
    idle p * slots (p+k) m ≤ idle (p+k) * slots p m := by
  apply ile_of_sub_nonneg
  exact (pipeline_depth p m k).symm ▸ imul_nonneg_af e h

theorem bubble_at_most_half (h : idle p ≤ m) : 2*idle p ≤ slots p m := by
  apply ile_of_sub_nonneg
  rw [bubble_half]
  exact isub_nonneg_of_le h

theorem bubble_budget (h : (b-a)*idle p ≤ a*m) : b*idle p ≤ a*slots p m := by
  apply ile_of_sub_nonneg
  rw [bubble_target]
  exact isub_nonneg_of_le h

theorem oneF_oneB_bound : live p m s ≤ m := by
  unfold live
  cases ile_total m (p-s) with
  | inl h => rw [min_left h]; exact ile_refl_af _
  | inr h => rw [min_right h]; exact h

theorem oneF_oneB_depth : live p m s ≤ p-s := by
  unfold live
  rw [shared_swap]
  cases ile_total (p-s) m with
  | inl h => rw [min_left h]; exact ile_refl_af _
  | inr h => rw [min_right h]; exact h

theorem live_nonneg (h : 0 ≤ m) (e : s ≤ p) : 0 ≤ live p m s :=
  shared_glb h (isub_nonneg_of_le e)

theorem stage_order (e : s ≤ z) : live p m z ≤ live p m s := by
  apply shared_glb (oneF_oneB_bound _ _ _)
  apply ile_trans_af (oneF_oneB_depth _ _ _)
  apply ile_of_sub_nonneg
  have t : p-s-(p-z) = z-s := poly_eq_of_norm (values [p,s,z])
        (var 0-var 1-(var 0-var 2))
        (var 2-var 1) rfl
  rw [t]
  exact isub_nonneg_of_le e

theorem oneF_oneB_peak (hw : 0 ≤ w) : peak p m s w ≤ gpipePeak m w :=
  imul_le_right hw (oneF_oneB_bound _ _ _)

theorem peak_first_stage (hw : 0 ≤ w) (hs : 0 ≤ s) : peak p m s w ≤ peak p m 0 w :=
  imul_le_right hw (stage_order _ _ _ _ hs)

theorem peak_saturated (h : p-s ≤ m) :
    gpipePeak m w - peak p m s w = (m-(p-s))*w := by
  unfold gpipePeak peak live
  rw [min_right h, isub_mul m]

theorem peak_batch_limited (h : m ≤ p-s) : peak p m s w = gpipePeak m w := by
  unfold peak live gpipePeak
  rw [min_left h]

theorem last_stage (h : 1 ≤ m) : peak p m (p-1) w = w := by
  have t : p-(p-1) = 1 := poly_eq_of_norm (values [p])
        (var 0-(var 0-1))
        (1) rfl
  unfold peak live
  rw [t, min_right h, ione_mul]

theorem zero_bubble (h : idle p ≤ z) : exposed p z = 0 := by
  apply higher_left
  apply ile_of_sub_nonneg
  rw [Int.sub_eq_add_neg, izero_add, revGap]
  exact isub_nonneg_of_le h

theorem uncovered (h : z ≤ idle p) : exposed p z = idle p - z :=
  higher_right _ _ (isub_nonneg_of_le h)

theorem no_movement (h : 1 ≤ p) : exposed p 0 = idle p := by
  rw [uncovered p 0 (idle_nonneg p h), Int.sub_eq_add_neg]
  exact iadd_zero _

theorem zero_bubble_speedup (h : idle p ≤ z) :
    slots p m - (m + exposed p z) = idle p := by
  rw [zero_bubble p z h, iadd_zero]
  unfold slots
  rw [iadd_comm, Int.sub_eq_add_neg, iadd_assoc, iadd_neg_right, iadd_zero]

theorem zero_bubble_fraction (h : idle p ≤ z) (hp : 1 ≤ p) (hm : 0 ≤ m) :
    exposed p z * slots p m ≤ idle p * (m + exposed p z) := by
  rw [zero_bubble p z h, izero_mul, iadd_zero]
  exact imul_nonneg_af (idle_nonneg p hp) hm

/-- A delayed weight gradient can keep its microbatch resident beyond
the ordinary 1F1B lifetime. Count only the additional live microbatches. -/
def delayedPeak (p m stage width extra : Int) := (live p m stage + extra)*width

theorem delayed_overhead (extra : Int) :
    delayedPeak p m s w extra - peak p m s w = extra*w := by
  unfold delayedPeak peak
  rw [iadd_mul, iadd_comm, Int.sub_eq_add_neg, iadd_assoc, iadd_neg_right, iadd_zero]

theorem delayed_lower (extra : Int) (he : 0 ≤ extra) (hw : 0 ≤ w) :
    peak p m s w ≤ delayedPeak p m s w extra := by
  apply ile_of_sub_nonneg
  rw [delayed_overhead]
  exact imul_nonneg_af he hw

theorem delayed_upper (extra : Int) (he : extra ≤ m - live p m s) (hw : 0 ≤ w) :
    delayedPeak p m s w extra ≤ gpipePeak m w := by
  have t := iadd_le_iadd_af (ile_refl_af (live p m s)) he
  rw [Int.sub_eq_add_neg, iadd_comm m, ← iadd_assoc, iadd_neg_right, izero_add] at t
  exact imul_le_right hw t

theorem zero_bubble_tradeoff (extra : Int) (hz : idle p ≤ z) (he : extra ≤ m - live p m s)
    (hw : 0 ≤ w) :
    m + exposed p z = m ∧ delayedPeak p m s w extra ≤ gpipePeak m w :=
  ⟨by rw [zero_bubble p z hz, iadd_zero], delayed_upper p w m s extra he hw⟩

end ExactCert5.Optimizer
