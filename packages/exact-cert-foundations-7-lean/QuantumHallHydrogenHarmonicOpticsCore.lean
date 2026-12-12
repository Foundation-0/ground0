-- SPDX-License-Identifier: Apache-2.0
import NetworkFlowMatchingOrderCore

/-!
# Hall transport, bound states, oscillators and radiation

Use signed numerators throughout. For a tensor or vector identity the
common scale is retained on both sides. Frequency and intensity ratios
have their denominators cleared. Shell and matrix sizes are natural.
-/

namespace ExactCert7.Quantum

open PExpr Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-! ## Planar Hall tensors

The first row of an isotropic tensor is (a,b) and the second is (-b,a).
A resistivity pair (c,d) at scale z is inverse when the product is z I.
-/

def longitudinal (a b x y : Int) := a*x + b*y

def transverse (a b x y : Int) := a*y - b*x

def hallDet (a b : Int) := sq a + sq b

def seriesXX (a b c d : Int) := a*c - b*d

def seriesXY (a b c d : Int) := a*d + b*c

theorem hall_dissipation (x a b y : Int) :
    x*longitudinal a b x y + y*transverse a b x y = a*hallDet x y :=
  poly_eq_of_norm (values [x, a, b, y])
    (var 0*(var 1*var 0 + var 2*var 3) + var 3*(var 1*var 3 - var 2*var 0))
    (var 1*(var 0*var 0 + var 3*var 3)) rfl

theorem hall_deflection (y a b x : Int) :
    y*longitudinal a b x y - x*transverse a b x y = b*hallDet x y :=
  poly_eq_of_norm (values [y, a, b, x])
    (var 0*(var 1*var 3 + var 2*var 0) - var 3*(var 1*var 0 - var 2*var 3))
    (var 2*(var 3*var 3 + var 0*var 0)) rfl

theorem hall_current_norm (a b x y : Int) :
    hallDet (longitudinal a b x y) (transverse a b x y) = hallDet a b*hallDet x y :=
  poly_eq_of_norm (values [a, b, x, y])
    ((var 0*var 2 + var 1*var 3)*(var 0*var 2 + var 1*var 3) + (var 0*var 3 - var 1*var 2)*(var 0*var 3 -
      var 1*var 2))
    ((var 0*var 0 + var 1*var 1)*(var 2*var 2 + var 3*var 3)) rfl

theorem onsager_transport (u a b x y v : Int) :
    u*longitudinal a b x y + v*transverse a b x y = x*longitudinal a (-b) u v + y*transverse a (-b) u v
      :=
  poly_eq_of_norm (values [u, a, b, x, y, v])
    (var 0*(var 1*var 3 + var 2*var 4) + var 5*(var 1*var 4 - var 2*var 3))
    (var 3*(var 1*var 0 + (-var 2)*var 5) + var 4*(var 1*var 5 - (-var 2)*var 0)) rfl

theorem composition_x (a b c d x y : Int) :
    longitudinal a b (longitudinal c d x y) (transverse c d x y) = longitudinal (seriesXX a b c d)
      (seriesXY a b c d) x y :=
  poly_eq_of_norm (values [a, b, c, d, x, y])
    (var 0*(var 2*var 4 + var 3*var 5) + var 1*(var 2*var 5 - var 3*var 4))
    ((var 0*var 2 - var 1*var 3)*var 4 + (var 0*var 3 + var 1*var 2)*var 5) rfl

theorem composition_y (a b c d x y : Int) :
    transverse a b (longitudinal c d x y) (transverse c d x y) = transverse (seriesXX a b c d) (seriesXY
      a b c d) x y :=
  poly_eq_of_norm (values [a, b, c, d, x, y])
    (var 0*(var 2*var 5 - var 3*var 4) - var 1*(var 2*var 4 + var 3*var 5))
    ((var 0*var 2 - var 1*var 3)*var 5 - (var 0*var 3 + var 1*var 2)*var 4) rfl

theorem hall_determinant_product (a b c d : Int) :
    hallDet (seriesXX a b c d) (seriesXY a b c d) = hallDet a b*hallDet c d :=
  poly_eq_of_norm (values [a, b, c, d])
    ((var 0*var 2 - var 1*var 3)*(var 0*var 2 - var 1*var 3) + (var 0*var 3 + var 1*var 2)*(var 0*var 3 +
      var 1*var 2))
    ((var 0*var 0 + var 1*var 1)*(var 2*var 2 + var 3*var 3)) rfl

theorem adjugate_reconstruct_x (a b x y : Int) :
    longitudinal a (-b) (longitudinal a b x y) (transverse a b x y) = hallDet a b*x :=
  poly_eq_of_norm (values [a, b, x, y])
    (var 0*(var 0*var 2 + var 1*var 3) + (-var 1)*(var 0*var 3 - var 1*var 2))
    ((var 0*var 0 + var 1*var 1)*var 2) rfl

theorem adjugate_reconstruct_y (a b x y : Int) :
    transverse a (-b) (longitudinal a b x y) (transverse a b x y) = hallDet a b*y :=
  poly_eq_of_norm (values [a, b, x, y])
    (var 0*(var 0*var 3 - var 1*var 2) - (-var 1)*(var 0*var 2 + var 1*var 3))
    ((var 0*var 0 + var 1*var 1)*var 3) rfl

theorem hall_longitudinal_minor (a b c d : Int) :
    a*seriesXX a b c d + b*seriesXY a b c d = hallDet a b*c :=
  poly_eq_of_norm (values [a, b, c, d])
    (var 0*(var 0*var 2 - var 1*var 3) + var 1*(var 0*var 3 + var 1*var 2))
    ((var 0*var 0 + var 1*var 1)*var 2) rfl

theorem hall_transverse_minor (a b c d : Int) :
    a*seriesXY a b c d - b*seriesXX a b c d = hallDet a b*d :=
  poly_eq_of_norm (values [a, b, c, d])
    (var 0*(var 0*var 3 + var 1*var 2) - var 1*(var 0*var 2 - var 1*var 3))
    ((var 0*var 0 + var 1*var 1)*var 3) rfl

theorem hall_det_even (a b : Int) :
    hallDet a (-b) = hallDet a b :=
  poly_eq_of_norm (values [a, b])
    (var 0*var 0 + (-var 1)*(-var 1))
    (var 0*var 0 + var 1*var 1) rfl

theorem hall_det_dissipation_error (a b : Int) :
    hallDet a b - sq b = sq a :=
  poly_eq_of_norm (values [a, b])
    (var 0*var 0 + var 1*var 1 - var 1*var 1)
    (var 0*var 0) rfl

def Inverse (a b c d z : Int) : Prop :=
  seriesXX a b c d = z ∧ seriesXY a b c d = 0

theorem hall_adjugate (a b : Int) : Inverse a b a (-b) (hallDet a b) := by
  constructor
  · exact
      poly_eq_of_norm (values [a,b]) (var 0*var 0 - var 1*(-var 1)) (var 0*var 0 + var 1*var 1) rfl
  · rw [seriesXY, imul_neg, imul_comm b, iadd_neg_left]

theorem hall_inverse_tensor {a b c d z : Int} (h : Inverse a b c d z) (x y : Int) :
    longitudinal a b (longitudinal c d x y) (transverse c d x y) = z*x ∧
    transverse a b (longitudinal c d x y) (transverse c d x y) = z*y := by
  rw [composition_x, composition_y, h.1, h.2, longitudinal, transverse, izero_mul, izero_mul,
    iadd_zero, Int.sub_eq_add_neg, show -(0 : Int) = 0 from rfl, iadd_zero]
  exact ⟨rfl, rfl⟩

theorem hall_inverse_reverse {a b c d z : Int} (h : Inverse a b c d z) :
    Inverse c d a b z := by
  unfold Inverse seriesXX seriesXY at *
  rw [imul_comm c a, imul_comm d b, imul_comm c b, imul_comm d a, iadd_comm]
  exact h

theorem hall_inverse_determinants {a b c d z : Int} (h : Inverse a b c d z) :
    hallDet a b * hallDet c d = sq z := by
  rw [← hall_determinant_product, h.1, h.2, hallDet, show sq 0 = 0 from rfl, iadd_zero]

theorem hall_inverse_entries {a b c d z : Int} (h : Inverse a b c d z) :
    hallDet a b * c = a*z ∧ hallDet a b * d = -(b*z) := by
  rw [← hall_longitudinal_minor, ← hall_transverse_minor, h.1, h.2, imul_zero, imul_zero,
    iadd_zero, Int.sub_eq_add_neg, izero_add]
  exact ⟨rfl, rfl⟩

theorem hall_invertible {a b : Int} (hb : b ≠ 0) : 0 < hallDet a b :=
  ilt_add_nonneg_pos (isq_nonneg_af a) (isq_pos_of_ne_zero_af hb)

theorem hall_unique {a b c d u v z : Int} (hb : b ≠ 0)
    (h : Inverse a b c d z) (g : Inverse a b u v z) : c = u ∧ d = v := by
  have ne := pos_ne (hall_invertible (a := a) hb)
  obtain ⟨r,s⟩ := hall_inverse_entries h
  obtain ⟨t,w⟩ := hall_inverse_entries g
  exact ⟨imul_cancel_ne_zero_af ne (r.trans t.symm), imul_cancel_ne_zero_af ne (s.trans w.symm)⟩

theorem hall_zero_longitudinal {a b c d z : Int} (hb : b ≠ 0) (hz : z ≠ 0)
    (h : Inverse a b c d z) : a = 0 ↔ c = 0 := by
  have e := (hall_inverse_entries h).1
  constructor
  · intro ha
    rw [ha, izero_mul] at e
    exact imul_cancel_ne_zero_af (pos_ne (hall_invertible hb)) (e.trans (imul_zero _).symm)
  · intro hc
    rw [hc, imul_zero, imul_comm a] at e
    exact imul_cancel_ne_zero_af hz (e.symm.trans (imul_zero _).symm)

theorem dissipationless_plateau {b : Int} (hb : b ≠ 0) :
    ∃ a c d z, Inverse a b c d z ∧ 0 < z ∧ a = 0 ∧ c = 0 ∧ b*d = -z := by
  refine ⟨0,0,-b,hallDet 0 b,hall_adjugate _ _,hall_invertible hb,rfl,rfl,?_⟩
  rw [hallDet, show sq 0 = 0 from rfl, izero_add, imul_neg]
  rfl

theorem hall_zero_tensor_no_inverse {c d z : Int} (hz : z ≠ 0) :
    ¬ Inverse 0 0 c d z := by
  intro h
  have e := h.1
  rw [seriesXX, izero_mul, izero_mul, isub_self] at e
  exact hz e.symm

theorem hall_positive_resistance {a b c d z : Int} (h : Inverse a b c d z)
    (ha : 0 < a) (hz : 0 < z) : 0 < c := by
  have hd : 0 < hallDet a b := ilt_add_pos_nonneg
    (isq_pos_of_ne_zero_af (pos_ne ha)) (isq_nonneg_af b)
  apply unscale_lt hd
  rw [imul_zero, (hall_inverse_entries h).1]
  exact imul_pos_af ha hz

/-! ## Integer gap labels

For flux p/q, a gap labelled (s,t) has index sq + tp.
The Hall integer t has a canonical representative in the open
window -q < 2t < q. No representative is selected at an endpoint.
-/

def gapIndex (p q s t : Int) := s*q + t*p

theorem gap_lift (p q s k t : Int) :
    gapIndex p q (s - k*p) (t + k*q) = gapIndex p q s t :=
  poly_eq_of_norm (values [p, q, s, k, t])
    ((var 2 - var 3*var 0)*var 1 + (var 4 + var 3*var 1)*var 0)
    (var 2*var 1 + var 4*var 0) rfl

theorem flux_period (p k q s t : Int) :
    gapIndex (p + k*q) q (s - k*t) t = gapIndex p q s t :=
  poly_eq_of_norm (values [p, k, q, s, t])
    ((var 3 - var 1*var 4)*var 2 + var 4*(var 0 + var 1*var 2))
    (var 3*var 2 + var 4*var 0) rfl

theorem flux_reversal (p q s t : Int) :
    gapIndex (-p) q s (-t) = gapIndex p q s t :=
  poly_eq_of_norm (values [p, q, s, t])
    (var 2*var 1 + (-var 3)*(-var 0))
    (var 2*var 1 + var 3*var 0) rfl

theorem complement_index (p q s t : Int) :
    gapIndex p q (1 - s) (-t) = q - gapIndex p q s t :=
  poly_eq_of_norm (values [p, q, s, t])
    ((1 - var 2)*var 1 + (-var 3)*var 0)
    (var 1 - (var 2*var 1 + var 3*var 0)) rfl

theorem dual_flux (q p t s : Int) :
    gapIndex q p t s = gapIndex p q s t :=
  poly_eq_of_norm (values [q, p, t, s])
    (var 2*var 1 + var 3*var 0)
    (var 3*var 0 + var 2*var 1) rfl

theorem whole_band_shift (p q s t : Int) :
    gapIndex p q (s + 1) t = gapIndex p q s t + q :=
  poly_eq_of_norm (values [p, q, s, t])
    ((var 2 + 1)*var 1 + var 3*var 0)
    (var 2*var 1 + var 3*var 0 + var 1) rfl

theorem gap_spacing (p q u v s t : Int) :
    gapIndex p q u v - gapIndex p q s t = gapIndex p q (u - s) (v - t) :=
  poly_eq_of_norm (values [p, q, u, v, s, t])
    (var 2*var 1 + var 3*var 0 - (var 4*var 1 + var 5*var 0))
    ((var 2 - var 4)*var 1 + (var 3 - var 5)*var 0) rfl

theorem gap_linear_response (p h q s t : Int) :
    gapIndex (p + h) q s t - gapIndex p q s t = t*h :=
  poly_eq_of_norm (values [p, h, q, s, t])
    (var 3*var 2 + var 4*(var 0 + var 1) - (var 3*var 2 + var 4*var 0))
    (var 4*var 1) rfl

theorem bezout_label (p q r b a : Int) :
    gapIndex p q (r*b) (r*a) = r*(a*p + b*q) :=
  poly_eq_of_norm (values [p, q, r, b, a])
    ((var 2*var 3)*var 1 + (var 2*var 4)*var 0)
    (var 2*(var 4*var 0 + var 3*var 1)) rfl

theorem chern_modulus (a p b q t v s u : Int) :
    (a*p + b*q)*(t - v) = a*(gapIndex p q s t - gapIndex p q u v) + q*(a*(u - s) + b*(t - v)) :=
  poly_eq_of_norm (values [a, p, b, q, t, v, s, u])
    ((var 0*var 1 + var 2*var 3)*(var 4 - var 5))
    (var 0*(var 6*var 3 + var 4*var 1 - (var 7*var 3 + var 5*var 1)) + var 3*(var 0*(var 7 - var 6) + var
      2*(var 4 - var 5))) rfl

theorem half_filling_left (k m : Int) :
    gapIndex (2*k + 1) (2*m) (-k) m = m :=
  poly_eq_of_norm (values [k, m])
    ((-var 0)*(2*var 1) + var 1*(2*var 0 + 1))
    (var 1) rfl

theorem half_filling_right (k m : Int) :
    gapIndex (2*k + 1) (2*m) (k + 1) (-m) = m :=
  poly_eq_of_norm (values [k, m])
    ((var 0 + 1)*(2*var 1) + (-var 1)*(2*var 0 + 1))
    (var 1) rfl

theorem tknn_solve {p q a b : Int} (coprime : a*p+b*q = 1) (r : Int) :
    ∃ s t, r = gapIndex p q s t :=
  ⟨r*b,r*a,by rw [bezout_label, coprime, imul_one]⟩

theorem equal_gap_congruence {p q a b s t u v : Int} (coprime : a*p+b*q = 1)
    (same : gapIndex p q s t = gapIndex p q u v) : ∃ k, t-v = q*k := by
  have h := chern_modulus a p b q t v s u
  rw [coprime, ione_mul, same, isub_self, imul_zero, izero_add] at h
  exact ⟨_,h⟩

def Centered (q t : Int) : Prop := -q < 2*t ∧ 2*t < q

private theorem next_integer {x : Int} (h : 0 < x) : 1 ≤ x := by
  obtain ⟨n, hn⟩ := (ilt_iff_exists_succ _ _).mp h
  rw [hn, izero_add]
  apply (izdiff_le_iff_nonneg _ _).mpr
  refine ⟨n, ?_⟩
  change Int.ofNat (n+1) = Int.ofNat (1+n)
  rw [Nat.add_comm]

private theorem neg_positive {x : Int} (h : x < 0) : 0 < -x := by
  have e := gap_pos h
  rw [Int.sub_eq_add_neg, izero_add] at e
  exact e

private theorem integer_unit (x : Int) : x = 0 ∨ 1 ≤ x ∨ 1 ≤ -x := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => exact Or.inl rfl
    | succ n => exact Or.inr (Or.inl (next_integer ((ilt_iff_exists_succ _ _).mpr ⟨n,by rw [izero_add] <;> rfl⟩)))
  | negSucc n => exact Or.inr (Or.inr (next_integer ((ilt_iff_exists_succ _ _).mpr ⟨n,by rw [izero_add] <;> rfl⟩)))

theorem window_diameter {q t v : Int} (ht : Centered q t) (hv : Centered q v) :
    t-v < q := by
  apply unscale_lt (show (0 : Int) < 2 by decide)
  apply lt_of_gap
  have h : 2*q - 2*(t-v) = q-2*t + (2*v - -q) :=
    poly_eq_of_norm (values [q, t, v])
      (2*var 0 - 2*(var 1 - var 2))
      (var 0 - 2*var 1 + (2*var 2 - -var 0)) rfl
  rw [h]
  exact ilt_add_pos_nonneg (gap_pos ht.2) (pos_nonneg (gap_pos hv.1))

theorem chern_unique {p q a b s t u v : Int} (hq : 0 < q)
    (coprime : a*p+b*q = 1) (same : gapIndex p q s t = gapIndex p q u v)
    (ht : Centered q t) (hv : Centered q v) : t = v := by
  obtain ⟨k,hk⟩ := equal_gap_congruence coprime same
  rcases integer_unit k with h|h|h
  · apply isub_eq_zero_iff.mp
    rw [hk,h,imul_zero]
  · have g := imul_le_left (pos_nonneg hq) h
    rw [imul_one, ← hk] at g
    exact False.elim (exclude_le (window_diameter ht hv) g)
  · have g := imul_le_left (pos_nonneg hq) h
    have e : -(t-v) = v-t :=
      poly_eq_of_norm (values [t, v])
        (-(var 0 - var 1))
        (var 1 - var 0) rfl
    rw [imul_one, imul_neg, ← hk, e] at g
    exact False.elim (exclude_le (window_diameter hv ht) g)

theorem centered_negate {q t : Int} (ht : Centered q t) : Centered q (-t) := by
  constructor
  · apply lt_of_gap
    rw [show 2*(-t) - -q = q-2*t by rw [imul_neg, Int.sub_eq_add_neg, ineg_neg, iadd_comm]; rfl]
    exact gap_pos ht.2
  · apply lt_of_gap
    rw [show q-2*(-t) = 2*t - -q by rw [imul_neg, Int.sub_eq_add_neg, iadd_comm, ineg_neg, Int.sub_eq_add_neg, ineg_neg]]
    exact gap_pos ht.1

theorem particle_hole_antisymmetry {p q a b r s t u v : Int} (hq : 0 < q)
    (coprime : a*p+b*q = 1) (occupied : r = gapIndex p q s t)
    (empty : q-r = gapIndex p q u v) (ht : Centered q t) (hv : Centered q v) :
    v = -t := by
  have e : gapIndex p q u v = gapIndex p q (1-s) (-t) := by
    rw [complement_index, ← occupied, empty]
  exact chern_unique hq coprime e hv (centered_negate ht)

theorem half_filling_ambiguity {m : Int} (hm : 0 < m) (k : Int) :
    gapIndex (2*k+1) (2*m) (-k) m = m ∧
    gapIndex (2*k+1) (2*m) (k+1) (-m) = m ∧ m ≠ -m := by
  refine ⟨half_filling_left _ _, half_filling_right _ _, ?_⟩
  intro e
  have h := imul_pos_af (show (0 : Int) < 2 by decide) hm
  apply pos_ne h
  rw [itwo_mul]
  exact (congrArg (m + ·) e).trans (iadd_neg_right _)

theorem half_filling_fixed_point {p q a b r s t : Int} (hq : 0 < q)
    (coprime : a*p+b*q = 1) (half : q-r = r) (gap : r = gapIndex p q s t)
    (ht : Centered q t) : t = 0 := by
  have eq := particle_hole_antisymmetry hq coprime gap (half.trans gap) ht ht
  apply imul_cancel_ne_zero_af (k := 2) (by decide)
  rw [imul_zero, itwo_mul]
  exact (congrArg (t + ·) eq).trans (iadd_neg_right _)

def chern (label : Nat → Int) (j : Nat) := label (j+1) - label j

def prefixSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => prefixSum f n + f n

theorem chern_telescope (label : Nat → Int) (n : Nat) :
    prefixSum (chern label) n = label n - label 0 := by
  induction n with
  | zero => exact (isub_self _).symm
  | succ n ih =>
    rw [prefixSum, ih, chern, iadd_comm, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      iadd_assoc, ← iadd_assoc (-(label n)), iadd_neg_left, izero_add]
    rfl

theorem total_chern_zero {label : Nat → Int} {n : Nat}
    (bottom : label 0 = 0) (top : label n = 0) : prefixSum (chern label) n = 0 := by
  rw [chern_telescope, top, bottom, isub_self]

theorem band_quantization {p q s t u v r : Int} (lo : gapIndex p q s t = r)
    (hi : gapIndex p q u v = r+1) : gapIndex p q (u-s) (v-t) = 1 := by
  rw [← gap_spacing, lo, hi, iadd_comm, Int.sub_eq_add_neg, iadd_assoc, iadd_neg_right, iadd_zero]

theorem gap_bands_add (label : Nat → Int) (i j k : Nat) :
    (label k - label j) + (label j - label i) = label k - label i := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, iadd_assoc,
    ← iadd_assoc (-(label j)), iadd_neg_left, izero_add]
  rfl

theorem dirac_gap_obstruction {p q a b r s t : Int} (hq : 0 < q)
    (coprime : a*p+b*q = 1) (half : q-r = r) (gap : r = gapIndex p q s t) :
    ¬ Centered q t := by
  intro ht
  have ht0 := half_filling_fixed_point hq coprime half gap ht
  rw [ht0,gapIndex,izero_mul,iadd_zero] at gap
  have doubled : 2*s = 1 := by
    apply imul_cancel_ne_zero_af (pos_ne hq)
    rw [imul_one, imul_comm q, imul_assoc, ← gap, itwo_mul]
    have e := congrArg (· + r) half
    rw [Int.sub_eq_add_neg,iadd_assoc,iadd_neg_left,iadd_zero] at e
    exact e.symm
  rcases integer_unit s with h|h|h
  · rw [h, imul_zero] at doubled
    exact (by decide : (0 : Int) ≠ 1) doubled
  · have g := imul_le_left (show (0 : Int) ≤ 2 by decide) h
    rw [doubled, imul_one] at g
    exact exclude_le (show (1 : Int) < 2 by decide) g
  · have g := imul_le_left (show (0 : Int) ≤ 2 by decide) h
    rw [imul_neg, doubled, imul_one] at g
    exact exclude_le (show (-1 : Int) < 2 by decide) g

/-! ## Kepler geometry

Let R be the radius, r the position and p the momentum. For a cleared
Runge–Lenz vector use R A = R (p × L) - mk r. The physical A itself can
be supplied with a certificate that multiplying by R gives this vector.
-/

structure V where
  x : Int
  y : Int
  z : Int

def inner (u v : V) := u.x*v.x + u.y*v.y + u.z*v.z

def norm2 (u : V) := inner u u

def cross (u v : V) : V :=
  ⟨u.y*v.z - u.z*v.y, u.z*v.x - u.x*v.z, u.x*v.y - u.y*v.x⟩

def times (s : Int) (u : V) : V := ⟨s*u.x, s*u.y, s*u.z⟩

def diff (u v : V) : V := ⟨u.x-v.x, u.y-v.y, u.z-v.z⟩

theorem inner_comm (u v : V) : inner u v = inner v u := by
  rw [inner, inner, imul_comm u.x, imul_comm u.y, imul_comm u.z]

theorem inner_scale (a : Int) (u v : V) : inner (times a u) v = a*inner u v := by
  unfold inner times
  rw [imul_add, imul_add, ← imul_assoc, ← imul_assoc, ← imul_assoc]

theorem inner_diff (u v w : V) : inner (diff u v) w = inner u w - inner v w :=
  poly_eq_of_norm (values [u.x, v.x, w.x, u.y, v.y, w.y, u.z, v.z, w.z])
    ((var 0 - var 1)*var 2 + (var 3 - var 4)*var 5 + (var 6 - var 7)*var 8)
    (var 0*var 2 + var 3*var 5 + var 6*var 8 - (var 1*var 2 + var 4*var 5 + var 7*var 8)) rfl

theorem norm_scale (a : Int) (u : V) : norm2 (times a u) = sq a*norm2 u := by
  rw [norm2, inner_scale, inner_comm, inner_scale, ← imul_assoc]
  rfl

theorem norm_diff (u v : V) :
    norm2 (diff u v) = norm2 u - 2*inner u v + norm2 v := by
  rw [norm2, inner_diff, inner_comm u, inner_diff, inner_comm v (diff u v), inner_diff,
    inner_comm v u, itwo_mul, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
    Int.sub_eq_add_neg, Int.sub_eq_add_neg, ineg_add, ineg_neg, iadd_assoc, iadd_assoc,
    ineg_add, iadd_assoc]
  rfl

theorem norm_nonnegative (u : V) : 0 ≤ norm2 u :=
  ile_add_nonneg (ile_add_nonneg (isq_nonneg_af u.x) (isq_nonneg_af u.y)) (isq_nonneg_af u.z)

theorem cross_orthogonal (u v : V) : inner (cross u v) u = 0 :=
  poly_eq_of_norm (values [u.y, v.z, u.z, v.y, u.x, v.x])
    ((var 0*var 1 - var 2*var 3)*var 4 + (var 2*var 5 - var 4*var 1)*var 0 + (var 4*var 3 - var 0*var
      5)*var 2)
    (0) rfl

theorem cross_skew (u v : V) : cross u v = times (-1) (cross v u) := by
  have swap (x y a b : Int) : x*y-a*b = (-1)*(b*a-y*x) :=
    poly_eq_of_norm (values [x, y, a, b])
      (var 0*var 1 - var 2*var 3)
      (-1*(var 3*var 2 - var 1*var 0)) rfl
  unfold cross times
  exact congrArg (fun z => V.mk _ _ z) (swap _ _ _ _) |>.trans (by rw [swap u.y, swap u.z v.x])

theorem cross_orthogonal_right (u v : V) : inner (cross u v) v = 0 := by
  rw [cross_skew,inner_scale,cross_orthogonal,imul_zero]

theorem triple_cycle (u v w : V) : inner (cross u v) w = inner (cross w u) v :=
  poly_eq_of_norm (values [u.y, v.z, u.z, v.y, w.x, v.x, u.x, w.y, w.z])
    ((var 0*var 1 - var 2*var 3)*var 4 + (var 2*var 5 - var 6*var 1)*var 7 + (var 6*var 3 - var 0*var
      5)*var 8)
    ((var 7*var 2 - var 8*var 0)*var 5 + (var 8*var 6 - var 4*var 2)*var 3 + (var 4*var 0 - var 7*var
      6)*var 1) rfl

theorem lagrange_identity (u v : V) :
    norm2 (cross u v) = norm2 u*norm2 v - sq (inner u v) :=
  poly_eq_of_norm (values [u.y, v.z, u.z, v.y, v.x, u.x])
    ((var 0*var 1 - var 2*var 3)*(var 0*var 1 - var 2*var 3) + (var 2*var 4 - var 5*var 1)*(var 2*var 4 -
      var 5*var 1) + (var 5*var 3 - var 0*var 4)*(var 5*var 3 - var 0*var 4))
    ((var 5*var 5 + var 0*var 0 + var 2*var 2)*(var 4*var 4 + var 3*var 3 + var 1*var 1) - (var 5*var 4 +
      var 0*var 3 + var 2*var 1)*(var 5*var 4 + var 0*var 3 + var 2*var 1)) rfl

theorem schwarz_vectors (u v : V) : sq (inner u v) ≤ norm2 u * norm2 v := by
  apply ile_of_sub_nonneg
  rw [← lagrange_identity]
  exact norm_nonnegative _

theorem transverse_momentum (r p : V) :
    norm2 (cross p (cross r p)) = norm2 p * norm2 (cross r p) := by
  rw [lagrange_identity, inner_comm, cross_orthogonal_right, show sq 0 = 0 from rfl,
    Int.sub_eq_add_neg, show -(0 : Int) = 0 from rfl, iadd_zero]

theorem kepler_radial_product (r p : V) :
    inner (cross p (cross r p)) r = norm2 (cross r p) :=
  triple_cycle p (cross r p) r

def lrl (r p : V) (R m k : Int) := diff (times R (cross p (cross r p))) (times (m*k) r)

theorem lrl_orthogonal (r p : V) (R m k : Int) :
    inner (lrl r p R m k) (cross r p) = 0 := by
  rw [lrl, inner_diff, inner_scale, inner_scale, cross_orthogonal_right, inner_comm r,
    cross_orthogonal, imul_zero, imul_zero, isub_self]

theorem runge_lenz_orthogonal {r p A : V} {R m k : Int} (radius : R ≠ 0)
    (defining : times R A = lrl r p R m k) : inner A (cross r p) = 0 := by
  apply imul_cancel_ne_zero_af radius
  rw [← inner_scale, defining, lrl_orthogonal, imul_zero]

theorem lrl_conic {r : V} (p : V) {R : Int} (m k : Int) (radius : norm2 r = sq R) :
    inner (lrl r p R m k) r = R*norm2 (cross r p) - (m*k)*sq R := by
  rw [lrl, inner_diff, inner_scale, inner_scale, kepler_radial_product]
  exact congrArg (fun z => R*norm2 (cross r p) - m*k*z) radius

theorem conic_orbit {r p A : V} {R m k : Int} (positive : R ≠ 0)
    (radius : norm2 r = sq R) (defining : times R A = lrl r p R m k) :
    inner A r + m*k*R = norm2 (cross r p) := by
  apply imul_cancel_ne_zero_af positive
  rw [imul_add, ← inner_scale, defining, lrl_conic p m k radius, imul_comm R (m*k*R),
    imul_assoc (m*k), sq, Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero]

theorem lrl_momentum (r p : V) (R m k : Int) :
    inner (lrl r p R m k) p = -(m*k*inner r p) := by
  rw [lrl, inner_diff, inner_scale, inner_scale, cross_orthogonal, imul_zero, Int.sub_eq_add_neg,
    izero_add]

theorem lrl_norm {r : V} (p : V) {R : Int} (m k : Int) (radius : norm2 r = sq R) :
    norm2 (lrl r p R m k) =
    sq R*sq (m*k) + R*(R*norm2 p - 2*m*k)*norm2 (cross r p) := by
  rw [lrl, norm_diff, norm_scale, norm_scale, radius, transverse_momentum, inner_scale,
    inner_comm, inner_scale, inner_comm r, kepler_radial_product]
  generalize norm2 (cross r p) = l
  generalize norm2 p = w
  exact
    poly_eq_of_norm (values [R, w, l, m, k])
      (var 0*var 0*(var 1*var 2) - 2*(var 0*(var 3*var 4*var 2)) + (var 3*var 4)*(var 3*var 4)*(var 0*var
        0))
      (var 0*var 0*((var 3*var 4)*(var 3*var 4)) + var 0*(var 0*var 1 - 2*var 3*var 4)*var 2) rfl

theorem eccentricity_energy {r p A : V} {R m k E : Int} (positive : R ≠ 0)
    (radius : norm2 r = sq R) (defining : times R A = lrl r p R m k)
    (energy : R*norm2 p - 2*m*k = R*(2*m*E)) :
    norm2 A = sq m * sq k + 2*m*E*norm2 (cross r p) := by
  apply imul_cancel_ne_zero_af (k := sq R) (pos_ne (isq_pos_of_ne_zero_af positive))
  rw [← norm_scale, defining, lrl_norm p m k radius, energy, ← imul_assoc R R, imul_add (sq R),
    imul_assoc (R*R), sq, sq, imul_four_swap m k m k]
  rfl

theorem circular_orbit {r p : V} {R m k : Int} (positive : R ≠ 0)
    (radius : norm2 r = sq R) (circle : lrl r p R m k = ⟨0,0,0⟩) :
    norm2 (cross r p) = m*k*R := by
  have e := lrl_conic p m k radius
  rw [circle, show inner ⟨0,0,0⟩ r = 0 by
    unfold inner
    change 0*r.x+0*r.y+0*r.z = 0
    rw [izero_mul, izero_mul, izero_mul, iadd_zero, iadd_zero]] at e
  apply imul_cancel_ne_zero_af positive
  rw [isub_eq_zero_iff.mp e.symm, imul_comm R, sq, imul_assoc (m*k) R R]

theorem apsidal_momentum {r p : V} (R m k : Int) (turn : inner r p = 0) :
    inner (lrl r p R m k) p = 0 := by
  rw [lrl_momentum, turn, imul_zero]
  rfl

theorem eccentricity_excess (m k E l : Int) :
    sq m*sq k + 2*m*E*l - sq (m*k) = 2*m*l*E :=
  poly_eq_of_norm (values [m, k, E, l])
    (var 0*var 0*(var 1*var 1) + 2*var 0*var 2*var 3 - (var 0*var 1)*(var 0*var 1))
    (2*var 0*var 3*var 2) rfl

theorem kepler_radial_balance (R p2 l2 m E k : Int) :
    sq R*p2 - l2 + R*(2*m*E*R + 2*m*k - R*p2) = 2*m*E*sq R + 2*m*k*R - l2 :=
  poly_eq_of_norm (values [R, p2, l2, m, E, k])
    (var 0*var 0*var 1 - var 2 + var 0*(2*var 3*var 4*var 0 + 2*var 3*var 5 - var 0*var 1))
    (2*var 3*var 4*(var 0*var 0) + 2*var 3*var 5*var 0 - var 2) rfl

theorem apsidal_discriminant (m k E l2 : Int) :
    sq (2*m*k) - 4*(2*m*E)*-l2 = 4*(sq (m*k) + 2*m*E*l2) :=
  poly_eq_of_norm (values [m, k, E, l2])
    ((2*var 0*var 1)*(2*var 0*var 1) - 4*(2*var 0*var 2)*-var 3)
    (4*((var 0*var 1)*(var 0*var 1) + 2*var 0*var 2*var 3)) rfl

theorem kepler_focus_identity (l2 m k R E : Int) :
    sq (l2 - m*k*R) - sq R*(sq (m*k) + 2*m*E*l2) = l2*(l2 - 2*m*k*R - 2*m*E*sq R) :=
  poly_eq_of_norm (values [l2, m, k, R, E])
    ((var 0 - var 1*var 2*var 3)*(var 0 - var 1*var 2*var 3) - var 3*var 3*((var 1*var 2)*(var 1*var 2) +
      2*var 1*var 4*var 0))
    (var 0*(var 0 - 2*var 1*var 2*var 3 - 2*var 1*var 4*(var 3*var 3))) rfl

theorem hyperbolic_energy {a m E l : Int} (k : Int) (hm : 0 < m) (hl : 0 < l)
    (norm : a = sq m*sq k + 2*m*E*l) : sq (m*k) < a ↔ 0 < E := by
  have h := imul_pos_af (imul_pos_af (show (0 : Int) < 2 by decide) hm) hl
  constructor
  · intro hgt
    have e := gap_pos hgt
    rw [norm, eccentricity_excess] at e
    apply unscale_lt h
    rw [imul_zero]
    exact e
  · intro hE
    apply lt_of_gap
    rw [norm, eccentricity_excess]
    exact imul_pos_af h hE

theorem parabolic_energy {a m E l : Int} (k : Int) (hm : 0 < m) (hl : 0 < l)
    (norm : a = sq m*sq k + 2*m*E*l) : a = sq (m*k) ↔ E = 0 := by
  have h := imul_pos_af (imul_pos_af (show (0 : Int) < 2 by decide) hm) hl
  constructor
  · intro eq
    have e := isub_eq_zero_iff.mpr eq
    rw [norm, eccentricity_excess] at e
    exact imul_cancel_ne_zero_af (pos_ne h) (e.trans (imul_zero _).symm)
  · intro hE
    apply isub_eq_zero_iff.mp
    rw [norm, eccentricity_excess, hE, imul_zero]

theorem elliptic_energy {a m E l : Int} (k : Int) (hm : 0 < m) (hl : 0 < l)
    (norm : a = sq m*sq k + 2*m*E*l) : a < sq (m*k) ↔ E < 0 := by
  have h := imul_pos_af (imul_pos_af (show (0 : Int) < 2 by decide) hm) hl
  have e : sq (m*k) - a = (2*m*l)*0 - (2*m*l)*E := by
    rw [norm]
    exact
      poly_eq_of_norm (values [m, k, E, l])
        ((var 0*var 1)*(var 0*var 1) - (var 0*var 0*(var 1*var 1) + 2*var 0*var 2*var 3))
        (2*var 0*var 3*0 - 2*var 0*var 3*var 2) rfl
  constructor
  · intro hlt
    have p := gap_pos hlt
    rw [e] at p
    exact unscale_lt h (lt_of_gap p)
  · intro hE
    apply lt_of_gap
    rw [e]
    exact gap_pos (scale_lt h hE)

/-! ## Pauli shells and the oscillator simplex

With M the scaled Runge–Lenz vector the two angular momenta have
numerators L ± M over 2. Their equal Casimirs imply a square
representation dimension. Count the diagonal rotation multiplets
independently by summing all 2ℓ+1 magnetic states in a shell.
-/

def plusSpin (L M : V) := diff L (times (-1) M)

def minusSpin (L M : V) := diff L M

theorem pauli_casimir_split (L M : V) :
    norm2 (plusSpin L M) + norm2 (minusSpin L M) = 2*(norm2 L + norm2 M) := by
  rw [plusSpin, minusSpin, norm_diff, norm_diff L M, norm_scale, inner_comm L (times _ _),
    inner_scale, inner_comm M L]
  generalize norm2 L = a
  generalize norm2 M = b
  generalize inner L M = c
  exact
    poly_eq_of_norm (values [a, c, b])
      (var 0 - 2*(-1*var 1) + (-1)*(-1)*var 2 + (var 0 - 2*var 1 + var 2))
      (2*(var 0 + var 2)) rfl

theorem pauli_casimir_gap (L M : V) :
    norm2 (plusSpin L M) - norm2 (minusSpin L M) = 4*inner L M := by
  rw [plusSpin, minusSpin, norm_diff, norm_diff L M, norm_scale, inner_comm L (times _ _),
    inner_scale, inner_comm M L]
  generalize norm2 L = a
  generalize norm2 M = b
  generalize inner L M = c
  exact
    poly_eq_of_norm (values [a, c, b])
      (var 0 - 2*(-1*var 1) + (-1)*(-1)*var 2 - (var 0 - 2*var 1 + var 2))
      (4*var 1) rfl

theorem pauli_equal_spins {L M : V} (h : inner L M = 0) :
    norm2 (plusSpin L M) = norm2 (minusSpin L M) := by
  apply isub_eq_zero_iff.mp
  rw [pauli_casimir_gap, h, imul_zero]

theorem pauli_total {L M : V} (h : inner L M = 0) :
    norm2 (plusSpin L M) = norm2 L + norm2 M := by
  apply imul_cancel_ne_zero_af (k := 2) (by decide)
  rw [← pauli_casimir_split, itwo_mul, pauli_equal_spins h]

def multiplet (l : Nat) := 2*Int.ofNat l+1

def hydrogen (n : Nat) := prefixSum multiplet n

def oscillator (N : Nat) := prefixSum (fun j => Int.ofNat j + 1) (N+1)

theorem pauli_shell_shift (j : Int) :
    j*(j + 2) + 1 = sq (j + 1) :=
  poly_eq_of_norm (values [j])
    (var 0*(var 0 + 2) + 1)
    ((var 0 + 1)*(var 0 + 1)) rfl

theorem magnetic_multiplicity (l : Int) :
    sq (l + 1) - sq l = 2*l + 1 :=
  poly_eq_of_norm (values [l])
    ((var 0 + 1)*(var 0 + 1) - var 0*var 0)
    (2*var 0 + 1) rfl

theorem spin_coupling_count (a b : Int) :
    sq (a + b + 1) - sq (a - b) = (2*a + 1)*(2*b + 1) :=
  poly_eq_of_norm (values [a, b])
    ((var 0 + var 1 + 1)*(var 0 + var 1 + 1) - (var 0 - var 1)*(var 0 - var 1))
    ((2*var 0 + 1)*(2*var 1 + 1)) rfl

theorem angular_moment_step (n : Int) :
    sq (n + 1)*(sq (n + 1) - 1) - sq n*(sq n - 1) = 2*(2*n + 1)*n*(n + 1) :=
  poly_eq_of_norm (values [n])
    ((var 0 + 1)*(var 0 + 1)*((var 0 + 1)*(var 0 + 1) - 1) - var 0*var 0*(var 0*var 0 - 1))
    (2*(2*var 0 + 1)*var 0*(var 0 + 1)) rfl

theorem oscillator_increment (n : Int) :
    (n + 2)*(n + 3) - (n + 1)*(n + 2) = 2*(n + 2) :=
  poly_eq_of_norm (values [n])
    ((var 0 + 2)*(var 0 + 3) - (var 0 + 1)*(var 0 + 2))
    (2*(var 0 + 2)) rfl

theorem hydrogen_cumulative_increment (n : Int) :
    (n + 1)*(n + 2)*(2*(n + 1) + 1) - n*(n + 1)*(2*n + 1) = 6*sq (n + 1) :=
  poly_eq_of_norm (values [n])
    ((var 0 + 1)*(var 0 + 2)*(2*(var 0 + 1) + 1) - var 0*(var 0 + 1)*(2*var 0 + 1))
    (6*((var 0 + 1)*(var 0 + 1))) rfl

theorem oscillator_cumulative_increment (n : Int) :
    (n + 1)*(n + 2)*(n + 3) - n*(n + 1)*(n + 2) = 3*((n + 1)*(n + 2)) :=
  poly_eq_of_norm (values [n])
    ((var 0 + 1)*(var 0 + 2)*(var 0 + 3) - var 0*(var 0 + 1)*(var 0 + 2))
    (3*((var 0 + 1)*(var 0 + 2))) rfl

theorem shell_parity_decomposition (n : Int) :
    (n + 3)*(n + 4) - (n + 1)*(n + 2) = 2*(2*(n + 2) + 1) :=
  poly_eq_of_norm (values [n])
    ((var 0 + 3)*(var 0 + 4) - (var 0 + 1)*(var 0 + 2))
    (2*(2*(var 0 + 2) + 1)) rfl

private theorem cast_succ (n : Nat) : Int.ofNat (n+1) = Int.ofNat n + 1 := rfl

theorem hydrogen_degeneracy (n : Nat) : hydrogen n = sq (Int.ofNat n) := by
  unfold hydrogen
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefixSum, ih, multiplet, cast_succ, ← magnetic_multiplicity, iadd_comm,
      Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero]

theorem so4_dimension (j : Nat) :
    hydrogen (j+1) = Int.ofNat j*(Int.ofNat j + 2) + 1 := by
  rw [hydrogen_degeneracy, cast_succ, pauli_shell_shift]

theorem shell_angular_moment (n : Nat) :
    2*prefixSum (fun l => multiplet l * Int.ofNat l * (Int.ofNat l+1)) n =
    sq (Int.ofNat n)*(sq (Int.ofNat n)-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefixSum, imul_add, ih, multiplet, cast_succ, ← imul_assoc, ← imul_assoc,
      ← angular_moment_step, iadd_comm, Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero]

theorem oscillator_degeneracy (n : Nat) :
    2*oscillator n = (Int.ofNat n + 1)*(Int.ofNat n + 2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : oscillator (n+1) = oscillator n + (Int.ofNat (n+1)+1) := rfl
    rw [e,imul_add,ih,cast_succ,iadd_assoc,iadd_assoc,show (1 : Int)+1 = 2 from rfl,
      show (1 : Int)+2 = 3 from rfl, ← oscillator_increment, iadd_comm,
      Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero]

theorem oscillator_even_odd_step (n : Nat) :
    oscillator (n+2) = oscillator n + multiplet (n+2) := by
  apply imul_cancel_ne_zero_af (k := 2) (by decide)
  rw [imul_add, oscillator_degeneracy, oscillator_degeneracy, multiplet,
    show Int.ofNat (n+2) = Int.ofNat n + 2 from rfl, iadd_assoc, iadd_assoc,
    show (2 : Int)+1 = 3 from rfl, show (2 : Int)+2 = 4 from rfl,
    ← shell_parity_decomposition, iadd_comm (_*_) (_-_), Int.sub_eq_add_neg, iadd_assoc,
    iadd_neg_left, iadd_zero]

theorem hydrogen_oscillator_gap (n : Nat) :
    2*(hydrogen (n+1) - oscillator n) = Int.ofNat n*(Int.ofNat n+1) := by
  rw [imul_sub, hydrogen_degeneracy, oscillator_degeneracy, cast_succ]
  generalize Int.ofNat n = x
  exact
    poly_eq_of_norm (values [x])
      (2*((var 0 + 1)*(var 0 + 1)) - (var 0 + 1)*(var 0 + 2))
      (var 0*(var 0 + 1)) rfl

theorem hydrogen_more_states {n : Nat} (h : 0 < Int.ofNat n) :
    oscillator n < hydrogen (n+1) := by
  apply unscale_lt (show (0 : Int) < 2 by decide)
  apply lt_of_gap
  rw [← imul_sub, hydrogen_oscillator_gap]
  exact imul_pos_af h (ilt_add_pos_nonneg h (by decide))

theorem hydrogen_closed_shell (n : Nat) :
    6*prefixSum (fun i => hydrogen (i+1)) n =
      Int.ofNat n * (Int.ofNat n + 1)*(2*Int.ofNat n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefixSum,imul_add,ih,hydrogen_degeneracy,cast_succ,
      show Int.ofNat n + 1 + 1 = Int.ofNat n + 2 by rw [iadd_assoc]; rfl,
      ← hydrogen_cumulative_increment,iadd_comm (_*_) (_-_),
      Int.sub_eq_add_neg,iadd_assoc,iadd_neg_left,iadd_zero]

theorem oscillator_closed_shell (n : Nat) :
    6*prefixSum oscillator n = Int.ofNat n * (Int.ofNat n + 1)*(Int.ofNat n+2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefixSum,imul_add,ih,show (6 : Int) = 3*2 from rfl,imul_assoc 3 2,
      oscillator_degeneracy,cast_succ,iadd_assoc,iadd_assoc,
      show (1 : Int)+1 = 2 from rfl, show (1 : Int)+2 = 3 from rfl,
      ← oscillator_cumulative_increment, iadd_comm (_*_) (_-_),
      Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero]

/-! ## Rydberg–Ritz combinations

A downward transition from level b to level a has frequency numerator
R(b²-a²) and denominator a²b². The intermediate square occurs only
once in the common denominator used for a three-level combination.
-/

def lineNum (R a b : Int) := R*(sq b - sq a)

def lineDen (a b : Int) := sq a*sq b

theorem ritz_sum (R a b c : Int) :
    lineNum R a b*sq c + lineNum R b c*sq a = lineNum R a c*sq b :=
  poly_eq_of_norm (values [R, a, b, c])
    (var 0*(var 2*var 2 - var 1*var 1)*(var 3*var 3) + var 0*(var 3*var 3 - var 2*var 2)*(var 1*var 1))
    (var 0*(var 3*var 3 - var 1*var 1)*(var 2*var 2)) rfl

theorem ritz_loop (R a b c : Int) :
    lineNum R a b*sq c + lineNum R b c*sq a + lineNum R c a*sq b = 0 :=
  poly_eq_of_norm (values [R, a, b, c])
    (var 0*(var 2*var 2 - var 1*var 1)*(var 3*var 3) + var 0*(var 3*var 3 - var 2*var 2)*(var 1*var 1) +
      var 0*(var 1*var 1 - var 3*var 3)*(var 2*var 2))
    (0) rfl

theorem line_reversal (R b a : Int) :
    lineNum R b a = -lineNum R a b :=
  poly_eq_of_norm (values [R, b, a])
    (var 0*(var 2*var 2 - var 1*var 1))
    (-(var 0*(var 1*var 1 - var 2*var 2))) rfl

theorem line_factorization (R a b : Int) :
    lineNum R a b = R*(b - a)*(b + a) :=
  poly_eq_of_norm (values [R, a, b])
    (var 0*(var 2*var 2 - var 1*var 1))
    (var 0*(var 2 - var 1)*(var 2 + var 1)) rfl

theorem line_redshift_scaling (R s a b : Int) :
    lineNum R (s*a) (s*b)*lineDen a b*sq s = lineNum R a b*lineDen (s*a) (s*b) :=
  poly_eq_of_norm (values [R, s, a, b])
    (var 0*((var 1*var 3)*(var 1*var 3) - (var 1*var 2)*(var 1*var 2))*(var 2*var 2*(var 3*var 3))*(var
      1*var 1))
    (var 0*(var 3*var 3 - var 2*var 2)*((var 1*var 2)*(var 1*var 2)*((var 1*var 3)*(var 1*var 3)))) rfl

theorem series_limit_defect (R b a : Int) :
    R*sq b - lineNum R a b = R*sq a :=
  poly_eq_of_norm (values [R, b, a])
    (var 0*(var 1*var 1) - var 0*(var 1*var 1 - var 2*var 2))
    (var 0*(var 2*var 2)) rfl

theorem neighboring_spacing (R n : Int) :
    lineNum R n (n + 1) = R*(2*n + 1) :=
  poly_eq_of_norm (values [R, n])
    (var 0*((var 1 + 1)*(var 1 + 1) - var 1*var 1))
    (var 0*(2*var 1 + 1)) rfl

theorem line_accumulation (R a b : Int) :
    lineNum R a (b + 1)*sq b - lineNum R a b*sq (b + 1) = R*sq a*(2*b + 1) :=
  poly_eq_of_norm (values [R, a, b])
    (var 0*((var 2 + 1)*(var 2 + 1) - var 1*var 1)*(var 2*var 2) - var 0*(var 2*var 2 - var 1*var 1)*((var
      2 + 1)*(var 2 + 1)))
    (var 0*(var 1*var 1)*(2*var 2 + 1)) rfl

theorem hydrogenic_charge (z R a b : Int) :
    lineNum (sq z*R) a b = sq z*lineNum R a b :=
  poly_eq_of_norm (values [z, R, a, b])
    ((var 0*var 0*var 1)*(var 3*var 3 - var 2*var 2))
    (var 0*var 0*(var 1*(var 3*var 3 - var 2*var 2))) rfl

theorem spectral_denominator {a b : Int} (ha : a ≠ 0) (hb : b ≠ 0) : 0 < lineDen a b :=
  imul_pos_af (isq_pos_of_ne_zero_af ha) (isq_pos_of_ne_zero_af hb)

theorem emission_positive {R a b : Int} (hr : 0 < R) (ha : 0 ≤ a) (hb : a < b) :
    0 < lineNum R a b := by
  rw [line_factorization]
  have hb0 : 0 < b := by
    have e := ilt_add_pos_nonneg (gap_pos hb) ha
    rw [Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero] at e
    exact e
  exact imul_pos_af (imul_pos_af hr (gap_pos hb)) (ilt_add_pos_nonneg hb0 ha)

theorem series_below_limit {R a : Int} (hr : 0 < R) (ha : a ≠ 0) (b : Int) :
    lineNum R a b < R*sq b := by
  apply lt_of_gap
  rw [series_limit_defect]
  exact imul_pos_af hr (isq_pos_of_ne_zero_af ha)

theorem series_strict_growth {R a b : Int} (hr : 0 < R) (ha : a ≠ 0) (hb : 0 ≤ b) :
    lineNum R a b*sq (b+1) < lineNum R a (b+1)*sq b := by
  apply lt_of_gap
  rw [line_accumulation]
  exact imul_pos_af (imul_pos_af hr (isq_pos_of_ne_zero_af ha))
    (ilt_add_nonneg_pos (imul_nonneg_af (by decide) hb) (by decide))

/-! ## Finite matrix traces

The index lists specify the row and column bases. The trace argument
only uses their lengths and permits rectangular factors. A central
commutator would have constant diagonal even before checking its
off-diagonal entries.
-/

variable {I J : Type}

theorem trace_sum_swap (is : List I) (js : List J) (f : I → J → Int) :
    total is (fun i => total js (f i)) = total js (fun j => total is (fun i => f i j)) := by
  induction is with
  | nil => exact (total_zero js).symm
  | cons i is ih =>
    change total js (f i) + total is (fun k => total js (f k)) =
      total js (fun j => f i j + total is (fun k => f k j))
    rw [ih, total_add]

def matrixProduct (js : List J) (a : I → J → Int) (b : J → I → Int) (i k : I) :=
  total js (fun j => a i j * b j k)

def tr (is : List I) (a : I → I → Int) := total is (fun i => a i i)

theorem trace_cyclic (is : List I) (js : List J) (a : I → J → Int) (b : J → I → Int) :
    tr is (matrixProduct js a b) = tr js (matrixProduct is b a) := by
  unfold tr matrixProduct
  rw [trace_sum_swap is js (fun i j => a i j * b j i)]
  exact total_congr js fun _ => total_congr is fun _ => imul_comm _ _

def bracket (is : List I) (a b : I → I → Int) (i j : I) :=
  matrixProduct is a b i j - matrixProduct is b a i j

theorem bracket_skew (is : List I) (a b : I → I → Int) (i j : I) :
    bracket is a b i j = -(bracket is b a i j) := by
  rw [bracket,bracket,Int.sub_eq_add_neg,Int.sub_eq_add_neg,ineg_add,ineg_neg,iadd_comm]

theorem trace_difference (is : List I) (a b : I → I → Int) :
    tr is (fun i j => a i j - b i j) = tr is a - tr is b := by
  have e (x y z w : Int) : (x-y) + (z-w) = x+z - (y+w) :=
    poly_eq_of_norm (values [x, y, z, w])
      (var 0 - var 1 + (var 2 - var 3))
      (var 0 + var 2 - (var 1 + var 3)) rfl
  induction is with
  | nil => rfl
  | cons i is ih =>
    change a i i - b i i + tr is (fun i j => a i j - b i j) =
      a i i + tr is a - (b i i + tr is b)
    rw [ih, e]

theorem trace_commutator (is : List I) (a b : I → I → Int) : tr is (bracket is a b) = 0 := by
  unfold bracket
  rw [trace_difference, trace_cyclic is is a b, isub_self]

theorem trace_central (is : List I) {a : I → I → Int} {c : Int}
    (diagonal : ∀ i, a i i = c) : tr is a = Int.ofNat is.length*c := by
  induction is with
  | nil => exact (izero_mul c).symm
  | cons i is ih =>
    change a i i + tr is a = (Int.ofNat is.length+1)*c
    rw [diagonal, ih, iadd_mul, ione_mul, iadd_comm]

theorem finite_heisenberg_obstruction {is : List I} {c : Int} (a b : I → I → Int)
    (dim : 0 < Int.ofNat is.length) (scalar : c ≠ 0) :
    ¬ ∀ i, bracket is a b i i = c := by
  intro diag
  have h := trace_central is diag
  rw [trace_commutator] at h
  exact scalar (imul_cancel_ne_zero_af (pos_ne dim) (h.symm.trans (imul_zero _).symm))

theorem wintner_wielandt {is : List I} (a b : I → I → Int) (dim : 0 < Int.ofNat is.length) :
    tr is (bracket is a b) = 0 ∧ tr is (bracket is a b) ≠ Int.ofNat is.length := by
  rw [trace_commutator]
  exact ⟨rfl,fun e => pos_ne dim e.symm⟩

theorem trace_diagonal_defect (is : List I) (a b : I → I → Int) (c : Int) :
    total is (fun i => c - bracket is a b i i) = Int.ofNat is.length*c := by
  change tr is (fun i j => (fun _ _ : I => c) i j - bracket is a b i j) = _
  rw [trace_difference, trace_commutator, Int.sub_eq_add_neg, show -(0 : Int) = 0 from rfl,
    iadd_zero]
  exact trace_central is (fun _ => rfl)

theorem diagonal_error_floor {is : List I} (a b : I → I → Int) {c e : Int}
    (dim : 0 < Int.ofNat is.length) (bound : ∀ i, c - bracket is a b i i ≤ e) :
    c ≤ e := by
  have h := total_mono is bound
  rw [trace_diagonal_defect, show total is (fun _ => e) = Int.ofNat is.length*e from
    trace_central (a := fun _ _ => e) is (fun _ => rfl)] at h
  rcases ile_total c e with g|g
  · exact g
  · have eq := ile_antisymm h (imul_le_left (pos_nonneg dim) g)
    have ce := imul_cancel_ne_zero_af (pos_ne dim) eq
    rw [ce]
    exact ile_refl_af _

/-- If the lower states all give unit commutator, the highest state
must carry a negative diagonal correction equal to their count. -/
theorem ladder_boundary (top : I) (rest : List I) (a b : I → I → Int)
    (lower : total rest (fun i => bracket (top::rest) a b i i) = Int.ofNat rest.length) :
    bracket (top::rest) a b top top = -Int.ofNat rest.length := by
  have h := trace_commutator (top::rest) a b
  change bracket (top::rest) a b top top + total rest (fun i => bracket (top::rest) a b i i) = 0 at h
  rw [lower] at h
  exact iadd_right_cancel (h.trans (iadd_neg_left _).symm)

/-! ## Number states and Bogoliubov transformations

In units of ℏ/2 the two quadrature variances are 2n+1.
For a real squeeze parameter s, use numerators s²+1 and s²-1,
both over 2s. The plus and minus quadratures diagonalize the map.
-/

def variance (n : Int) := 2*n + 1

def squeezeU (s : Int) := sq s + 1

def squeezeV (s : Int) := sq s - 1

def mixA (u v x y : Int) := u*x + v*y

def mixB (u v x y : Int) := v*x + u*y

theorem ladder_energy_gap (n : Int) :
    variance (n + 1) - variance n = 2 :=
  poly_eq_of_norm (values [n])
    (2*(var 0 + 1) + 1 - (2*var 0 + 1))
    (2) rfl

theorem ladder_anticommutator (n : Int) :
    n + (n + 1) = variance n :=
  poly_eq_of_norm (values [n])
    (var 0 + (var 0 + 1))
    (2*var 0 + 1) rfl

theorem ladder_fourth_moment (n : Int) :
    n*(n - 1) + sq (variance n) + (n + 1)*(n + 2) = 6*n*(n + 1) + 3 :=
  poly_eq_of_norm (values [n])
    (var 0*(var 0 - 1) + (2*var 0 + 1)*(2*var 0 + 1) + (var 0 + 1)*(var 0 + 2))
    (6*var 0*(var 0 + 1) + 3) rfl

theorem heisenberg_excess (n : Int) :
    sq (variance n) - 1 = 4*n*(n + 1) :=
  poly_eq_of_norm (values [n])
    ((2*var 0 + 1)*(2*var 0 + 1) - 1)
    (4*var 0*(var 0 + 1)) rfl

theorem number_state_kurtosis (n : Int) :
    6*n*(n + 1) + 3 - 3*sq (variance n) = -6*n*(n + 1) :=
  poly_eq_of_norm (values [n])
    (6*var 0*(var 0 + 1) + 3 - 3*((2*var 0 + 1)*(2*var 0 + 1)))
    (-6*var 0*(var 0 + 1)) rfl

theorem number_uncertainty_increment (n : Int) :
    sq (variance (n + 1)) - sq (variance n) = 8*(n + 1) :=
  poly_eq_of_norm (values [n])
    ((2*(var 0 + 1) + 1)*(2*(var 0 + 1) + 1) - (2*var 0 + 1)*(2*var 0 + 1))
    (8*(var 0 + 1)) rfl

theorem bogoliubov_hyperbola (s : Int) :
    sq (squeezeU s) - sq (squeezeV s) = 4*sq s :=
  poly_eq_of_norm (values [s])
    ((var 0*var 0 + 1)*(var 0*var 0 + 1) - (var 0*var 0 - 1)*(var 0*var 0 - 1))
    (4*(var 0*var 0)) rfl

theorem bogoliubov_inverse (u v x y : Int) :
    mixA u (-v) (mixA u v x y) (mixB u v x y) = (sq u - sq v)*x :=
  poly_eq_of_norm (values [u, v, x, y])
    (var 0*(var 0*var 2 + var 1*var 3) + (-var 1)*(var 1*var 2 + var 0*var 3))
    ((var 0*var 0 - var 1*var 1)*var 2) rfl

theorem bogoliubov_metric (u v x y : Int) :
    sq (mixA u v x y) - sq (mixB u v x y) = (sq u - sq v)*(sq x - sq y) :=
  poly_eq_of_norm (values [u, v, x, y])
    ((var 0*var 2 + var 1*var 3)*(var 0*var 2 + var 1*var 3) - (var 1*var 2 + var 0*var 3)*(var 1*var 2 +
      var 0*var 3))
    ((var 0*var 0 - var 1*var 1)*(var 2*var 2 - var 3*var 3)) rfl

theorem squeeze_position (s x y : Int) :
    mixA (squeezeU s) (squeezeV s) x y + mixB (squeezeU s) (squeezeV s) x y = 2*sq s*(x + y) :=
  poly_eq_of_norm (values [s, x, y])
    ((var 0*var 0 + 1)*var 1 + (var 0*var 0 - 1)*var 2 + ((var 0*var 0 - 1)*var 1 + (var 0*var 0 + 1)*var
      2))
    (2*(var 0*var 0)*(var 1 + var 2)) rfl

theorem squeeze_momentum (s x y : Int) :
    mixA (squeezeU s) (squeezeV s) x y - mixB (squeezeU s) (squeezeV s) x y = 2*(x - y) :=
  poly_eq_of_norm (values [s, x, y])
    ((var 0*var 0 + 1)*var 1 + (var 0*var 0 - 1)*var 2 - ((var 0*var 0 - 1)*var 1 + (var 0*var 0 + 1)*var
      2))
    (2*(var 1 - var 2)) rfl

theorem squeeze_composition_u (s t : Int) :
    mixA (squeezeU s) (squeezeV s) (squeezeU t) (squeezeV t) = 2*squeezeU (s*t) :=
  poly_eq_of_norm (values [s, t])
    ((var 0*var 0 + 1)*(var 1*var 1 + 1) + (var 0*var 0 - 1)*(var 1*var 1 - 1))
    (2*((var 0*var 1)*(var 0*var 1) + 1)) rfl

theorem squeeze_composition_v (s t : Int) :
    mixB (squeezeU s) (squeezeV s) (squeezeU t) (squeezeV t) = 2*squeezeV (s*t) :=
  poly_eq_of_norm (values [s, t])
    ((var 0*var 0 - 1)*(var 1*var 1 + 1) + (var 0*var 0 + 1)*(var 1*var 1 - 1))
    (2*((var 0*var 1)*(var 0*var 1) - 1)) rfl

theorem squeeze_area (s : Int) :
    sq (squeezeU s + squeezeV s)*sq (squeezeU s - squeezeV s) = sq (4*sq s) :=
  poly_eq_of_norm (values [s])
    ((var 0*var 0 + 1 + (var 0*var 0 - 1))*(var 0*var 0 + 1 + (var 0*var 0 - 1))*((var 0*var 0 + 1 - (var
      0*var 0 - 1))*(var 0*var 0 + 1 - (var 0*var 0 - 1))))
    ((4*(var 0*var 0))*(4*(var 0*var 0))) rfl

theorem squeezed_vacuum_energy (s : Int) :
    sq (squeezeU s) + sq (squeezeV s) - 4*sq s = 2*sq (squeezeV s) :=
  poly_eq_of_norm (values [s])
    ((var 0*var 0 + 1)*(var 0*var 0 + 1) + (var 0*var 0 - 1)*(var 0*var 0 - 1) - 4*(var 0*var 0))
    (2*((var 0*var 0 - 1)*(var 0*var 0 - 1))) rfl

theorem squeezed_pair_correlation (s : Int) :
    sq (squeezeU s*squeezeV s) = sq (squeezeV s)*(sq (squeezeV s) + 4*sq s) :=
  poly_eq_of_norm (values [s])
    (((var 0*var 0 + 1)*(var 0*var 0 - 1))*((var 0*var 0 + 1)*(var 0*var 0 - 1)))
    ((var 0*var 0 - 1)*(var 0*var 0 - 1)*((var 0*var 0 - 1)*(var 0*var 0 - 1) + 4*(var 0*var 0))) rfl

theorem squeezed_number_growth (s n : Int) :
    sq (squeezeU s)*n + sq (squeezeV s)*(n + 1) = 4*sq s*n + sq (squeezeV s)*variance n :=
  poly_eq_of_norm (values [s, n])
    ((var 0*var 0 + 1)*(var 0*var 0 + 1)*var 1 + (var 0*var 0 - 1)*(var 0*var 0 - 1)*(var 1 + 1))
    (4*(var 0*var 0)*var 1 + (var 0*var 0 - 1)*(var 0*var 0 - 1)*(2*var 1 + 1)) rfl

theorem quadrature_noise_balance (u v : Int) :
    sq (sq u + sq v) - sq (2*u*v) = sq (sq u - sq v) :=
  poly_eq_of_norm (values [u, v])
    ((var 0*var 0 + var 1*var 1)*(var 0*var 0 + var 1*var 1) - (2*var 0*var 1)*(2*var 0*var 1))
    ((var 0*var 0 - var 1*var 1)*(var 0*var 0 - var 1*var 1)) rfl

theorem squeeze_axis_difference (s : Int) :
    sq (squeezeU s + squeezeV s) - sq (squeezeU s - squeezeV s) = 4*(sq s - 1)*(sq s + 1) :=
  poly_eq_of_norm (values [s])
    ((var 0*var 0 + 1 + (var 0*var 0 - 1))*(var 0*var 0 + 1 + (var 0*var 0 - 1)) - (var 0*var 0 + 1 - (var
      0*var 0 - 1))*(var 0*var 0 + 1 - (var 0*var 0 - 1)))
    (4*(var 0*var 0 - 1)*(var 0*var 0 + 1)) rfl

theorem heisenberg_bound {n : Int} (hn : 0 ≤ n) : 1 ≤ sq (variance n) := by
  apply ile_of_sub_nonneg
  rw [heisenberg_excess]
  exact imul_nonneg_af (imul_nonneg_af (by decide) hn) (ile_add_nonneg hn (by decide))

theorem vacuum_saturation {n : Int} (hn : 0 ≤ n) : sq (variance n) = 1 ↔ n = 0 := by
  constructor
  · intro h
    have z := isub_eq_zero_iff.mpr h
    rw [heisenberg_excess, imul_comm (4*n)] at z
    have p := ilt_add_nonneg_pos hn (show (0 : Int) < 1 by decide)
    have e := imul_cancel_ne_zero_af (pos_ne p) (z.trans (imul_zero _).symm)
    exact imul_cancel_ne_zero_af (k := 4) (by decide) (e.trans (imul_zero _).symm)
  · intro h
    rw [h]
    rfl

theorem squeezed_energy_cost {s : Int} (squeezed : sq s ≠ 1) :
    4*sq s < sq (squeezeU s) + sq (squeezeV s) := by
  apply lt_of_gap
  rw [squeezed_vacuum_energy]
  exact imul_pos_af (by decide) (isq_pos_of_ne_zero_af fun e => squeezed (isub_eq_zero_iff.mp e))

theorem squeezed_axis_order {s : Int} (gain : 1 < sq s) :
    sq (squeezeU s - squeezeV s) < sq (squeezeU s + squeezeV s) := by
  apply lt_of_gap
  rw [squeeze_axis_difference]
  exact imul_pos_af (imul_pos_af (by decide) (gap_pos gain))
    (ilt_add_nonneg_pos (isq_nonneg_af s) (by decide))

/-! ## Traceless electric quadrupoles

Evaluate the moment tensor on arbitrary test vectors u and v. Under
a translation by a the change consists of two dipole terms, a trace
correction and a term proportional to total charge. Neutrality by
itself is insufficient for invariance.
-/

def kernelQ (r u v : V) := 3*inner r u*inner r v - norm2 r*inner u v

def ex : V := ⟨1,0,0⟩
def ey : V := ⟨0,1,0⟩
def ez : V := ⟨0,0,1⟩

theorem quadrupole_symmetric (r u v : V) : kernelQ r u v = kernelQ r v u := by
  rw [kernelQ,kernelQ,inner_comm u v, imul_assoc, imul_assoc 3, imul_comm (inner r u)]

theorem quadrupole_trace (r : V) :
    kernelQ r ex ex + kernelQ r ey ey + kernelQ r ez ez = 0 :=
  poly_eq_of_norm (values [r.x, r.y, r.z])
    (3*(var 0*1 + var 1*0 + var 2*0)*(var 0*1 + var 1*0 + var 2*0) - (var 0*var 0 + var 1*var 1 + var
      2*var 2)*1 + (3*(var 0*0 + var 1*1 + var 2*0)*(var 0*0 + var 1*1 + var 2*0) - (var 0*var 0 + var
      1*var 1 + var 2*var 2)*1) + (3*(var 0*0 + var 1*0 + var 2*1)*(var 0*0 + var 1*0 + var 2*1) - (var
      0*var 0 + var 1*var 1 + var 2*var 2)*1))
    (0) rfl

theorem quadrupole_axis (r : V) : kernelQ r r r = 2*sq (norm2 r) := by
  rw [kernelQ, norm2]
  generalize inner r r = a
  exact
    poly_eq_of_norm (values [a])
      (3*var 0*var 0 - var 0*var 0)
      (2*(var 0*var 0)) rfl

theorem quadrupole_transverse {r u : V} (orth : inner r u = 0) :
    kernelQ r u u = -(norm2 r*norm2 u) := by
  rw [kernelQ, orth, imul_zero, Int.sub_eq_add_neg, izero_add]
  rfl

theorem quadrupole_scale (s : Int) (r u v : V) :
    kernelQ (times s r) u v = sq s*kernelQ r u v := by
  rw [kernelQ,kernelQ,inner_scale,inner_scale,norm_scale]
  generalize inner r u = x
  generalize inner r v = y
  generalize norm2 r = a
  generalize inner u v = b
  exact
    poly_eq_of_norm (values [s, x, y, a, b])
      (3*(var 0*var 1)*(var 0*var 2) - var 0*var 0*var 3*var 4)
      (var 0*var 0*(3*var 1*var 2 - var 3*var 4)) rfl

theorem quadrupole_even (r u v : V) : kernelQ (times (-1) r) u v = kernelQ r u v := by
  rw [quadrupole_scale, show sq (-1) = 1 from rfl, ione_mul]

theorem quadrupole_upper (r u : V) : kernelQ r u u ≤ 2*(norm2 r*norm2 u) := by
  apply ile_of_sub_nonneg
  rw [kernelQ, show inner u u = norm2 u from rfl]
  have h := schwarz_vectors r u
  have e : 2*(norm2 r*norm2 u) - (3*inner r u*inner r u - norm2 r*norm2 u) =
      3*(norm2 r*norm2 u - sq (inner r u)) := by
    generalize inner r u = x
    generalize norm2 r*norm2 u = y
    exact
      poly_eq_of_norm (values [y, x])
        (2*var 0 - (3*var 1*var 1 - var 0))
        (3*(var 0 - var 1*var 1)) rfl
  rw [e]
  exact imul_nonneg_af (by decide) (isub_nonneg_of_le h)

def charge (is : List I) (q : I → Int) := total is q

def dipole (is : List I) (q : I → Int) (r : I → V) (u : V) :=
  total is (fun i => q i * inner (r i) u)

def quadrupole (is : List I) (q : I → Int) (r : I → V) (u v : V) :=
  total is (fun i => q i * kernelQ (r i) u v)

theorem quadrupole_total_trace (is : List I) (q : I → Int) (r : I → V) :
    quadrupole is q r ex ex + quadrupole is q r ey ey + quadrupole is q r ez ez = 0 := by
  rw [quadrupole,quadrupole,quadrupole, ← total_add, ← total_add, ← total_zero is]
  apply total_congr
  intro i
  rw [← imul_add, ← imul_add, quadrupole_trace, imul_zero]

theorem dipole_translate (is : List I) (q : I → Int) (r : I → V) (u a : V) :
    dipole is q (fun i => diff (r i) a) u =
    dipole is q r u + (-(inner a u))*charge is q := by
  rw [dipole,dipole,charge,← total_scale, ← total_add]
  apply total_congr
  intro i
  rw [inner_diff, imul_sub, imul_comm (-(inner a u)), imul_neg]
  rfl

theorem neutral_dipole {is : List I} {q : I → Int} (r : I → V) (u a : V)
    (neutral : charge is q = 0) :
    dipole is q (fun i => diff (r i) a) u = dipole is q r u := by
  rw [dipole_translate,neutral, imul_zero, iadd_zero]

theorem charged_kernel_shift (c : Int) (r u v a : V) :
    c*kernelQ (diff r a) u v =
    c*kernelQ r u v + (-3*inner a u)*(c*inner r v) +
    (-3*inner a v)*(c*inner r u) + (2*inner u v)*(c*inner r a) + kernelQ a u v*c := by
  unfold kernelQ
  rw [inner_diff, inner_diff, norm_diff]
  generalize inner r u = x
  generalize inner r v = y
  generalize inner a u = b
  generalize inner a v = d
  generalize inner u v = g
  generalize inner r a = f
  generalize norm2 r = l
  generalize norm2 a = n
  exact
    poly_eq_of_norm (values [c, x, b, y, d, l, f, n, g])
      (var 0*(3*(var 1 - var 2)*(var 3 - var 4) - (var 5 - 2*var 6 + var 7)*var 8))
      (var 0*(3*var 1*var 3 - var 5*var 8) + -3*var 2*(var 0*var 3) + -3*var 4*(var 0*var 1) + 2*var 8*(var
        0*var 6) + (3*var 2*var 4 - var 7*var 8)*var 0) rfl

theorem quadrupole_translate (is : List I) (q : I → Int) (r : I → V) (u v a : V) :
    quadrupole is q (fun i => diff (r i) a) u v =
    quadrupole is q r u v + (-3*inner a u)*dipole is q r v +
    (-3*inner a v)*dipole is q r u + (2*inner u v)*dipole is q r a + kernelQ a u v*charge is q := by
  unfold quadrupole dipole charge
  rw [← total_scale, ← total_scale, ← total_scale, ← total_scale, ← total_add,
    ← total_add, ← total_add, ← total_add]
  exact total_congr is fun i => charged_kernel_shift _ _ _ _ _

theorem quadrupole_origin_independent {is : List I} {q : I → Int} {r : I → V}
    (neutral : charge is q = 0) (centered : ∀ w, dipole is q r w = 0) (u v a : V) :
    quadrupole is q (fun i => diff (r i) a) u v = quadrupole is q r u v := by
  rw [quadrupole_translate, neutral, centered, centered, centered, imul_zero, imul_zero,
    imul_zero, imul_zero, iadd_zero, iadd_zero, iadd_zero, iadd_zero]

theorem neutral_translation_obstruction :
    ∃ (q : Bool → Int) (r : Bool → V), charge [true,false] q = 0 ∧
    quadrupole [true,false] q (fun i => diff (r i) ex) ex ex ≠
      quadrupole [true,false] q r ex ex :=
  ⟨(fun i => if i then 1 else -1), (fun i => if i then ex else ⟨0,0,0⟩),
    rfl, by decide⟩

theorem origin_charge_obstruction :
    kernelQ (diff ⟨0,0,0⟩ ex) ex ex ≠ kernelQ ⟨0,0,0⟩ ex ex := by decide

/-! ## Liénard radiation

Write β = b/d and γ² = g/h. The common scale of the power numerator
is h³ d², with the dimensionful prefactor suppressed. Parallel and
perpendicular accelerations then give different powers of γ.
-/

def LorentzFactor (b : V) (d g h : Int) : Prop :=
  g*(sq d - norm2 b) = h*sq d

def powerNum (b a : V) (d g : Int) :=
  sq g*g*(sq d*norm2 a - norm2 (cross b a))

theorem lienard_projection (b a : V) (d g : Int) :
    powerNum b a d g = sq g*(g*(sq d - norm2 b)*norm2 a + g*sq (inner b a)) := by
  rw [powerNum,lagrange_identity]
  generalize sq d = w
  generalize norm2 b = x
  generalize norm2 a = y
  generalize inner b a = z
  exact
    poly_eq_of_norm (values [g, w, y, x, z])
      (var 0*var 0*var 0*(var 1*var 2 - (var 3*var 2 - var 4*var 4)))
      (var 0*var 0*(var 0*(var 1 - var 3)*var 2 + var 0*(var 4*var 4))) rfl

theorem lienard_power {b : V} {d g h : Int} (lorentz : LorentzFactor b d g h) (a : V) :
    powerNum b a d g = sq g*(h*sq d*norm2 a + g*sq (inner b a)) := by
  rw [lienard_projection,lorentz]

theorem lienard_transverse {b a : V} {d g h : Int} (lorentz : LorentzFactor b d g h)
    (orth : inner b a = 0) : powerNum b a d g = sq g*h*sq d*norm2 a := by
  rw [lienard_power lorentz, orth, show sq 0 = 0 from rfl, imul_zero, iadd_zero,
    imul_assoc, imul_assoc, imul_assoc]

theorem lienard_parallel {b a : V} (d g : Int) (parallel : norm2 (cross b a) = 0) :
    powerNum b a d g = sq g*g*sq d*norm2 a := by
  rw [powerNum, parallel, Int.sub_eq_add_neg, show -(0 : Int) = 0 from rfl, iadd_zero,
    imul_assoc (sq g*g)]

theorem lienard_ratio {b a t : V} {d g h : Int} (lorentz : LorentzFactor b d g h)
    (parallel : norm2 (cross b a) = 0) (orth : inner b t = 0) (same : norm2 a = norm2 t) :
    h*powerNum b a d g = g*powerNum b t d g := by
  rw [lienard_parallel _ _ parallel, lienard_transverse lorentz orth, same]
  generalize norm2 t = x
  exact
    poly_eq_of_norm (values [h, g, d, x])
      (var 0*(var 1*var 1*var 1*(var 2*var 2)*var 3))
      (var 1*(var 1*var 1*var 0*(var 2*var 2)*var 3)) rfl

theorem radiation_axis_gap {b a t : V} {d g h : Int} (lorentz : LorentzFactor b d g h)
    (parallel : norm2 (cross b a) = 0) (orth : inner b t = 0) (same : norm2 a = norm2 t) :
    powerNum b a d g - powerNum b t d g = (g-h)*sq g * sq d * norm2 a := by
  rw [lienard_parallel _ _ parallel, lienard_transverse lorentz orth, ← same]
  generalize norm2 a = x
  exact
    poly_eq_of_norm (values [g, d, x, h])
      (var 0*var 0*var 0*(var 1*var 1)*var 2 - var 0*var 0*var 3*(var 1*var 1)*var 2)
      ((var 0 - var 3)*(var 0*var 0)*(var 1*var 1)*var 2) rfl

theorem parallel_brighter {b a t : V} {d g h : Int} (lorentz : LorentzFactor b d g h)
    (parallel : norm2 (cross b a) = 0) (orth : inner b t = 0) (same : norm2 a = norm2 t)
    (moving : h < g) (hg : g ≠ 0) (hd : d ≠ 0) (ha : 0 < norm2 a) :
    powerNum b t d g < powerNum b a d g := by
  apply lt_of_gap
  rw [radiation_axis_gap lorentz parallel orth same]
  exact imul_pos_af (imul_pos_af (imul_pos_af (gap_pos moving)
    (isq_pos_of_ne_zero_af hg)) (isq_pos_of_ne_zero_af hd)) ha

theorem radiation_lower {b : V} {d g h : Int} (lorentz : LorentzFactor b d g h)
    (hg : 0 ≤ g) (a : V) : sq g*(h*sq d*norm2 a) ≤ powerNum b a d g := by
  rw [lienard_power lorentz]
  apply imul_le_left (isq_nonneg_af _)
  have s := iadd_le_iadd_af (ile_refl_af (h*sq d*norm2 a))
    (imul_nonneg_af hg (isq_nonneg_af (inner b a)))
  rw [iadd_zero] at s
  exact s

theorem radiation_upper (b a : V) (d : Int) {g : Int} (hg : 0 ≤ g) :
    powerNum b a d g ≤ sq g*g*(sq d*norm2 a) := by
  apply imul_le_left (imul_nonneg_af (isq_nonneg_af _) hg)
  apply ile_of_sub_nonneg
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, ineg_add, ineg_neg,
    ← iadd_assoc, iadd_neg_right, izero_add]
  exact norm_nonnegative _

theorem radiation_nonnegative {b : V} {d g h : Int} (lorentz : LorentzFactor b d g h)
    (hg : 0 ≤ g) (hh : 0 ≤ h) (a : V) : 0 ≤ powerNum b a d g :=
  ile_trans_af (imul_nonneg_af (isq_nonneg_af _)
    (imul_nonneg_af (imul_nonneg_af hh (isq_nonneg_af _)) (norm_nonnegative a)))
    (radiation_lower lorentz hg a)

theorem radiation_homogeneous (b a : V) (d g s : Int) :
    powerNum b (times s a) d g = sq s*powerNum b a d g := by
  rw [lienard_projection, lienard_projection, norm_scale, inner_comm b (times _ _),
    inner_scale, inner_comm a b]
  generalize norm2 a = x
  generalize inner b a = y
  generalize sq d - norm2 b = z
  exact
    poly_eq_of_norm (values [g, z, s, x, y])
      (var 0*var 0*(var 0*var 1*(var 2*var 2*var 3) + var 0*((var 2*var 4)*(var 2*var 4))))
      (var 2*var 2*(var 0*var 0*(var 0*var 1*var 3 + var 0*(var 4*var 4)))) rfl

theorem radiation_reversal (b a : V) (d g : Int) :
    powerNum (times (-1) b) a d g = powerNum b a d g := by
  rw [lienard_projection, lienard_projection, norm_scale, inner_scale, show sq (-1) = 1 from rfl,
    ione_mul, ineg_mul, ione_mul]
  generalize inner b a = x
  rw [show sq (-x) = sq x by rw [sq,ineg_mul,imul_neg,ineg_neg]; rfl]

theorem rest_radiation (a : V) : powerNum ⟨0,0,0⟩ a 1 1 = norm2 a := by
  have h : inner ⟨0,0,0⟩ a = 0 := by
    change 0*a.x+0*a.y+0*a.z = 0
    rw [izero_mul, izero_mul, izero_mul, iadd_zero, iadd_zero]
  rw [lienard_transverse (b := ⟨0,0,0⟩) (d := 1) (g := 1) (h := 1) rfl h]
  exact ione_mul _

/-! ## Fraunhofer grating orders and missing lines

For a rational direction sine x/d and wavelength w, a grating of
pitch p has order m if p x = m w d. The single slit of width a
has a zero at a nonzero order n. The two conditions can coincide.
-/

def Order (p x d w m : Int) : Prop := p*x = m*w*d

def Extinct (a x d w : Int) : Prop := ∃ n, n ≠ 0 ∧ Order a x d w n

theorem reflected_order {p x d w m : Int} (h : Order p x d w m) :
    Order p (-x) d w (-m) := by
  unfold Order
  rw [imul_neg, h, ineg_mul, ineg_mul]

theorem order_unique {p x d w m n : Int} (scale : w*d ≠ 0)
    (hm : Order p x d w m) (hn : Order p x d w n) : m = n := by
  have h := Eq.trans hm.symm hn
  rw [imul_assoc, imul_assoc, imul_comm m, imul_comm n] at h
  exact imul_cancel_ne_zero_af scale h

theorem zero_order_normal {p x d w : Int} (pitch : p ≠ 0) (h : Order p x d w 0) :
    x = 0 := by
  unfold Order at h
  rw [izero_mul, izero_mul] at h
  exact imul_cancel_ne_zero_af pitch (h.trans (imul_zero _).symm)

theorem central_bright (a : Int) {w d : Int} (scale : w*d ≠ 0) : ¬ Extinct a 0 d w := by
  rintro ⟨n,nz,h⟩
  exact nz (order_unique scale h (by rw [Order, imul_zero, izero_mul, izero_mul]))

theorem order_cutoff {p x d w m : Int} (pitch : 0 ≤ p) (scale : 0 < d)
    (direction : x ≤ d) (h : Order p x d w m) : m*w ≤ p := by
  have e := imul_le_left pitch direction
  rw [h, imul_comm _ d, imul_comm p d] at e
  rcases ile_total (m*w) p with g|g
  · exact g
  · rw [imul_cancel_ne_zero_af (pos_ne scale) (ile_antisymm e (imul_le_left (pos_nonneg scale) g))]
    exact ile_refl_af _

theorem missing_order_condition {p a x d w m n : Int} (scale : w*d ≠ 0)
    (grating : Order p x d w m) (slit : Order a x d w n) : a*m = p*n := by
  apply imul_cancel_ne_zero_af scale
  rw [imul_comm (w*d), imul_comm (w*d), imul_assoc, imul_assoc p, ← imul_assoc m, ← imul_assoc n,
    ← grating, ← slit, ← imul_assoc, ← imul_assoc, imul_comm a p]

theorem missing_order_sufficient {p a x d w m n : Int} (pitch : p ≠ 0)
    (grating : Order p x d w m) (matchOrder : a*m = p*n) : Order a x d w n := by
  apply imul_cancel_ne_zero_af pitch
  rw [← imul_assoc, imul_comm p a, imul_assoc, grating, ← imul_assoc, ← imul_assoc, matchOrder,
    imul_assoc p, imul_assoc p]

theorem missing_order_iff {p a x d w m : Int} (pitch : p ≠ 0) (scale : w*d ≠ 0)
    (grating : Order p x d w m) :
    Extinct a x d w ↔ ∃ n, n ≠ 0 ∧ a*m = p*n := by
  constructor
  · rintro ⟨n,nz,h⟩
    exact ⟨n,nz,missing_order_condition scale grating h⟩
  · rintro ⟨n,nz,h⟩
    exact ⟨n,nz,missing_order_sufficient pitch grating h⟩

theorem missing_period {p a x d w m : Int} (pitch : p ≠ 0) (scale : w*d ≠ 0)
    (grating : Order p x d w m) {k : Int} (width : p = a*k) :
    Extinct a x d w ↔ ∃ n, n ≠ 0 ∧ m = k*n := by
  apply Iff.trans (missing_order_iff pitch scale grating)
  rw [width]
  have ha : a ≠ 0 := fun e => pitch (by rw [width,e,izero_mul])
  constructor
  · rintro ⟨n,nz,h⟩
    rw [imul_assoc] at h
    exact ⟨n,nz,imul_cancel_ne_zero_af ha h⟩
  · rintro ⟨n,nz,h⟩
    exact ⟨n,nz,by rw [h,imul_assoc]⟩

theorem order_rescaling {p x d w m : Int} (h : Order p x d w m) (k : Int) :
    Order p (k*x) d (k*w) m := by
  rw [Order, ← imul_assoc, imul_comm p, imul_assoc, h, ← imul_assoc, ← imul_assoc,
    imul_comm k m, imul_assoc m k]

theorem grating_angular_spacing (m w d : Int) :
    (m + 1)*w*d - m*w*d = w*d :=
  poly_eq_of_norm (values [m, w, d])
    ((var 0 + 1)*var 1*var 2 - var 0*var 1*var 2)
    (var 1*var 2) rfl

theorem line_dispersion (m w e d : Int) :
    m*(w + e)*d - m*w*d = m*e*d :=
  poly_eq_of_norm (values [m, w, e, d])
    (var 0*(var 1 + var 2)*var 3 - var 0*var 1*var 3)
    (var 0*var 2*var 3) rfl

theorem rayleigh_resolution (N m w e : Int) :
    N*(m*(w + e)) - (N*m + 1)*w = N*m*e - w :=
  poly_eq_of_norm (values [N, m, w, e])
    (var 0*(var 1*(var 2 + var 3)) - (var 0*var 1 + 1)*var 2)
    (var 0*var 1*var 3 - var 2) rfl

theorem resolving_power {N m w e : Int} (rayleigh : N*(m*(w+e)) = (N*m+1)*w) :
    N*m*e = w := by
  apply isub_eq_zero_iff.mp
  rw [← rayleigh_resolution, rayleigh, isub_self]

/-! ## Finite aperture sum

Each phasor (xⱼ,yⱼ) rotates by (c+i s)/d. The proofs only need
the recurrence on the finite prefix, so common integer denominators
are possible for every finite sequence of rational rotations.
-/

def Rotates (c s d : Int) (x y : Nat → Int) (n : Nat) : Prop :=
  ∀ j, j < n → d*x (j+1) = c*x j - s*y j ∧ d*y (j+1) = s*x j + c*y j

def intensity (x y : Nat → Int) (n : Nat) := hallDet (prefixSum x n) (prefixSum y n)

theorem phase_telescope (n : Nat) {d u v : Int} {x y : Nat → Int}
    (step : ∀ j, j < n → d*x (j+1) = u*x j + v*y j) :
    d*(x 0 - x n) = (d-u)*prefixSum x n - v*prefixSum y n := by
  induction n with
  | zero =>
    rw [isub_self, prefixSum, prefixSum, imul_zero, imul_zero, imul_zero, isub_self]
  | succ n ih =>
    have prev := ih (fun j h => step j (Nat.lt_succ_of_lt h))
    have add : d*(x 0 - x (n+1)) =
        d*(x 0 - x n) + (d*x n - d*x (n+1)) := by
      generalize x 0 = a
      generalize x n = b
      generalize x (n+1) = z
      exact
        poly_eq_of_norm (values [d, a, z, b])
          (var 0*(var 1 - var 2))
          (var 0*(var 1 - var 3) + (var 0*var 3 - var 0*var 2)) rfl
    rw [add, prev, step n (Nat.lt_succ_self n), prefixSum, prefixSum]
    generalize x n = a
    generalize y n = b
    generalize prefixSum x n = p
    generalize prefixSum y n = q
    exact
      poly_eq_of_norm (values [d, u, p, v, q, a, b])
        ((var 0 - var 1)*var 2 - var 3*var 4 + (var 0*var 5 - (var 1*var 5 + var 3*var 6)))
        ((var 0 - var 1)*(var 2 + var 5) - var 3*(var 4 + var 6)) rfl

theorem grating_amplitude {n : Nat} {c s d : Int} {x y : Nat → Int}
    (h : Rotates c s d x y n) :
    d*(x 0 - x n) = longitudinal (d-c) s (prefixSum x n) (prefixSum y n) ∧
    d*(y 0 - y n) = transverse (d-c) s (prefixSum x n) (prefixSum y n) := by
  have a := phase_telescope n (d := d) (u := c) (v := -s) (x := x) (y := y)
    (fun j hj => by rw [(h j hj).1, ineg_mul]; rfl)
  have b := phase_telescope n (d := d) (u := c) (v := s) (x := y) (y := x)
    (fun j hj => by rw [(h j hj).2, iadd_comm])
  rw [ineg_mul, Int.sub_eq_add_neg, Int.sub_eq_add_neg, ineg_neg] at a
  exact ⟨a,b⟩

theorem grating_intensity {n : Nat} {c s d : Int} {x y : Nat → Int}
    (h : Rotates c s d x y n) :
    hallDet (d-c) s * intensity x y n = sq d * hallDet (x 0-x n) (y 0-y n) := by
  obtain ⟨hx,hy⟩ := grating_amplitude h
  rw [intensity, ← hall_current_norm, ← hx, ← hy]
  generalize x 0 - x n = a
  generalize y 0 - y n = b
  exact
    poly_eq_of_norm (values [d, a, b])
      ((var 0*var 1)*(var 0*var 1) + (var 0*var 2)*(var 0*var 2))
      (var 0*var 0*(var 1*var 1 + var 2*var 2)) rfl

theorem grating_dark {n : Nat} {c s d : Int} {x y : Nat → Int}
    (h : Rotates c s d x y n) (nontrivial : hallDet (d-c) s ≠ 0)
    (closeX : x n = x 0) (closeY : y n = y 0) : intensity x y n = 0 := by
  apply imul_cancel_ne_zero_af nontrivial
  rw [grating_intensity h, closeX, closeY, isub_self, isub_self, show hallDet 0 0 = 0 from rfl,
    imul_zero, imul_zero]

theorem grating_converse {n : Nat} {c s d : Int} {x y : Nat → Int}
    (h : Rotates c s d x y n) (den : d ≠ 0) (dark : intensity x y n = 0) :
    x n = x 0 ∧ y n = y 0 := by
  have e := grating_intensity h
  rw [dark, imul_zero] at e
  have z := imul_cancel_ne_zero_af (pos_ne (isq_pos_of_ne_zero_af den))
    (e.symm.trans (imul_zero _).symm)
  have aux (a b : Int) (hz : hallDet a b = 0) : a = 0 := by
    rcases integer_unit a with ha|ha|ha
    · exact ha
    · have ne : a ≠ 0 := fun eq => exclude_le (by decide : (0 : Int) < 1) (eq ▸ ha)
      exact False.elim (pos_ne (ilt_add_pos_nonneg (isq_pos_of_ne_zero_af ne) (isq_nonneg_af b)) hz)
    · have ne : a ≠ 0 := by
        intro eq
        rw [eq] at ha
        exact exclude_le (by decide : (0 : Int) < 1) ha
      exact False.elim (pos_ne (ilt_add_pos_nonneg (isq_pos_of_ne_zero_af ne) (isq_nonneg_af b)) hz)
  have zx := aux _ _ z
  rw [hallDet,iadd_comm] at z
  have zy := aux (y 0-y n) (x 0-x n) z
  exact ⟨(isub_eq_zero_iff.mp zx).symm,(isub_eq_zero_iff.mp zy).symm⟩

theorem coherent_amplitude (x : Int) (n : Nat) :
    prefixSum (fun _ => x) n = Int.ofNat n*x := by
  induction n with
  | zero => exact (izero_mul _).symm
  | succ n ih => rw [prefixSum, ih, cast_succ, iadd_mul, ione_mul]

theorem principal_peak (x y : Int) (n : Nat) :
    intensity (fun _ => x) (fun _ => y) n = sq (Int.ofNat n)*hallDet x y := by
  rw [intensity, coherent_amplitude, coherent_amplitude]
  generalize Int.ofNat n = m
  exact
    poly_eq_of_norm (values [m, x, y])
      ((var 0*var 1)*(var 0*var 1) + (var 0*var 2)*(var 0*var 2))
      (var 0*var 0*(var 1*var 1 + var 2*var 2)) rfl

theorem phase_norm_preserved {n : Nat} {c s d : Int} {x y : Nat → Int}
    (h : Rotates c s d x y n) (unit : hallDet c s = sq d) (den : d ≠ 0) :
    hallDet (x n) (y n) = hallDet (x 0) (y 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]
    apply imul_cancel_ne_zero_af (k := sq d) (pos_ne (isq_pos_of_ne_zero_af den))
    have scale (a b : Int) : sq d*hallDet a b = hallDet (d*a) (d*b) :=
      poly_eq_of_norm (values [d, a, b])
        (var 0*var 0*(var 1*var 1 + var 2*var 2))
        ((var 0*var 1)*(var 0*var 1) + (var 0*var 2)*(var 0*var 2)) rfl
    rw [scale, (h n (Nat.lt_succ_self _)).1, (h n (Nat.lt_succ_self _)).2, ← unit]
    generalize x n = a
    generalize y n = b
    exact
      poly_eq_of_norm (values [c, a, s, b])
        ((var 0*var 1 - var 2*var 3)*(var 0*var 1 - var 2*var 3) + (var 2*var 1 + var 0*var 3)*(var 2*var 1 +
          var 0*var 3))
        ((var 0*var 0 + var 2*var 2)*(var 1*var 1 + var 3*var 3)) rfl

end ExactCert7.Quantum
