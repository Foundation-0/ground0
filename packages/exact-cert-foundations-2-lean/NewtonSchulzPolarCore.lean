-- SPDX-License-Identifier: Apache-2.0
import CayleyOrthogonalityCore
import MlaRopeAbsorptionCore

/-!
# Rational polar iteration

A step maps p/q to N p q / D q. The common denominator of squared
quantities grows by F q. The residual E is the numerator of 1 − s².
-/

open ExactCert2 ExactCert2.PExpr

namespace ExactCert2.Polar

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

/-! ## Strict comparisons by explicit positive differences -/

theorem positive_gap {a b : Int} : a < b ↔ 0 < b-a := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := (ilt_iff_exists_succ _ _).mp h
    apply (ilt_iff_exists_succ _ _).mpr
    refine ⟨n, ?_⟩
    rw [hn, Int.sub_eq_add_neg, iadd_comm a, iadd_assoc, iadd_neg_right, iadd_zero, izero_add]
  · intro h
    obtain ⟨n,hn⟩ := (ilt_iff_exists_succ _ _).mp h
    apply (ilt_iff_exists_succ _ _).mpr
    rw [izero_add] at hn
    refine ⟨n, ?_⟩
    rw [← hn, Int.sub_eq_add_neg, iadd_comm b, ← iadd_assoc, iadd_neg_right, izero_add]

theorem strict_ne {a b : Int} (h : a < b) : a ≠ b := by
  intro e
  have hz := positive_gap.mp h
  rw [e, isub_self] at hz
  exact (show ¬ (0 : Int) < 0 by decide) hz

theorem weaken {a b : Int} (h : a < b) : a ≤ b := by
  obtain ⟨n,hn⟩ := (ilt_iff_exists_succ a b).mp h
  exact (izdiff_le_iff_nonneg a b).mpr ⟨n+1,hn⟩

theorem strengthen {a b : Int} (h : a ≤ b) (hne : a ≠ b) : a < b := by
  obtain ⟨n,hn⟩ := (izdiff_le_iff_nonneg a b).mp h
  cases n with
  | zero => exact False.elim (hne (hn.trans (iadd_zero a)).symm)
  | succ k => exact (ilt_iff_exists_succ a b).mpr ⟨k,hn⟩

theorem strict_scale {a b k : Int} (hk : 0 < k) (h : a < b) : k*a < k*b := by
  apply positive_gap.mpr
  rw [← imul_sub]
  exact imul_pos_af hk (positive_gap.mp h)

theorem square_strict {a b : Int} (ha : 0 ≤ a) (h : a < b) : a*a < b*b := by
  have hb : 0 < b := ile_trans_af (show 0 + 1 ≤ a + 1 from
    iadd_le_iadd_af ha (ile_refl_af 1)) h
  apply positive_gap.mpr
  have f : b*b - a*a = (b-a)*(b+a) :=
    poly_eq_of_norm (values [a,b]) (var 1*var 1-var 0*var 0)
      ((var 1-var 0)*(var 1+var 0)) rfl
  rw [f]
  exact imul_pos_af (positive_gap.mp h) (ilt_add_pos_nonneg hb ha)

def N (p q : Int) := p*(3*(q*q)-p*p)
def D (q : Int) := 2*q*(q*q)
def F (q : Int) := 4*(q*q)*(q*q)
def E (p q : Int) := q*q-p*p

theorem denominator_square (q : Int) : D q * D q = F q * (q*q) :=
  poly_eq_of_norm (values [q])
    (2*var 0*(var 0*var 0)*(2*var 0*(var 0*var 0)))
    (4*(var 0*var 0)*(var 0*var 0)*(var 0*var 0)) rfl

theorem denominator_positive {q : Int} (h : 0 < q) : 0 < D q :=
  imul_pos_af (imul_pos_af (by decide) h) (imul_pos_af h h)

theorem factor_positive {q : Int} (h : q ≠ 0) : 0 < F q :=
  imul_pos_af (imul_pos_af (by decide) (isq_pos_of_ne_zero_af h)) (isq_pos_of_ne_zero_af h)

theorem numerator_odd (p q : Int) : N (-p) q = -N p q := by
  unfold N
  rw [ineg_mul p (-p), imul_neg, ineg_neg, ineg_mul]

theorem step_homogeneous (r p q : Int) :
    N (r*p) (r*q) = r*r*r * N p q ∧ D (r*q) = r*r*r * D q := by
  constructor
  · exact poly_eq_of_norm (values [r,p,q])
      (var 0*var 1*(3*(var 0*var 2*(var 0*var 2)) - var 0*var 1*(var 0*var 1)))
      (var 0*var 0*var 0*(var 1*(3*(var 2*var 2)-var 1*var 1))) rfl
  · exact poly_eq_of_norm (values [r,q])
      (2*(var 0*var 1)*(var 0*var 1*(var 0*var 1)))
      (var 0*var 0*var 0*(2*var 1*(var 1*var 1))) rfl

theorem fixed_zero (q : Int) : N 0 q = 0 := izero_mul _

theorem fixed_one (q : Int) : N q q = D q :=
  poly_eq_of_norm (values [q]) (var 0*(3*(var 0*var 0)-var 0*var 0))
    (2*var 0*(var 0*var 0)) rfl

theorem fixed_neg_one (q : Int) : N (-q) q = -D q := by rw [numerator_odd, fixed_one]

theorem increment (p q : Int) : N p q - 2*(q*q)*p = p*(q-p)*(q+p) :=
  poly_eq_of_norm (values [p,q])
    (var 0*(3*(var 1*var 1)-var 0*var 0)-2*(var 1*var 1)*var 0)
    (var 0*(var 1-var 0)*(var 1+var 0)) rfl

theorem fixed_classification {p q : Int} (h : N p q = 2*(q*q)*p) :
    p = 0 ∨ p = q ∨ p = -q := by
  have eq := increment p q
  rw [h, isub_self, imul_assoc] at eq
  by_cases hp : p = 0
  · exact Or.inl hp
  by_cases hq : q-p = 0
  · exact Or.inr (Or.inl (isub_eq_zero_iff.mp hq).symm)
  have hz := imul_cancel_ne_zero_af hp (eq.symm.trans (imul_zero p).symm)
  have hn := imul_cancel_ne_zero_af hq (hz.trans (imul_zero _).symm)
  exact Or.inr (Or.inr (iadd_left_cancel (hn.trans (iadd_neg_right q).symm)))

/-- Error about the positive fixed point, including the exact quadratic factor. -/
theorem error_step (p q : Int) : D q - N p q = (q-p)*(q-p)*(2*q+p) :=
  poly_eq_of_norm (values [p,q])
    (2*var 1*(var 1*var 1)-var 0*(3*(var 1*var 1)-var 0*var 0))
    ((var 1-var 0)*(var 1-var 0)*(2*var 1+var 0)) rfl

theorem negative_error_step (p q : Int) : D q + N p q = (q+p)*(q+p)*(2*q-p) := by
  have h := error_step (-p) q
  rw [numerator_odd, Int.sub_eq_add_neg, ineg_neg, Int.sub_eq_add_neg, ineg_neg] at h
  exact h

theorem cubic_identity (s : Int) :
    4 - (3*s-s*s*s)*(3*s-s*s*s) = (1-s*s)*(1-s*s)*(4-s*s) :=
  poly_eq_of_norm (values [s])
    (4-(3*var 0-var 0*var 0*var 0)*(3*var 0-var 0*var 0*var 0))
    ((1-var 0*var 0)*(1-var 0*var 0)*(4-var 0*var 0)) rfl

theorem residual_step (p q : Int) :
    E (N p q) (D q) = E p q * E p q * (4*(q*q)-p*p) :=
  poly_eq_of_norm (values [p,q])
    (2*var 1*(var 1*var 1)*(2*var 1*(var 1*var 1)) -
      var 0*(3*(var 1*var 1)-var 0*var 0)*(var 0*(3*(var 1*var 1)-var 0*var 0)))
    ((var 1*var 1-var 0*var 0)*(var 1*var 1-var 0*var 0)*(4*(var 1*var 1)-var 0*var 0)) rfl

/-! ## Basin and contraction

Below the positive fixed point the iterate increases. Above it the first
step can increase the distance to one. The squared orthogonality residual
decreases on both sides, with equality at the fixed point.
-/

theorem numerator_positive {p q : Int} (hp : 0 < p) (h : p*p < 3*(q*q)) :
    0 < N p q := imul_pos_af hp (positive_gap.mp h)

theorem upper_unit {p q : Int} (hp : 0 ≤ p) (hq : 0 ≤ q) : N p q ≤ D q := by
  apply ile_of_sub_nonneg
  rw [error_step]
  exact imul_nonneg_af (isq_nonneg_af _) (ile_add_nonneg (imul_nonneg_af (by decide) hq) hp)

theorem enters_unit {p q : Int} (hp : 0 < p) (hq : 0 < q) (h : p*p < 3*(q*q)) :
    0 < N p q ∧ N p q ≤ D q :=
  ⟨numerator_positive hp h, upper_unit (weaken hp) (weaken hq)⟩

theorem below_threshold {p q : Int} (hp : 0 ≤ p) (h : p ≤ q) (hq : 0 < q) :
    p*p < 3*(q*q) := by
  have hpp := ile_trans_af (imul_le_left hp h) (imul_le_right (weaken hq) h)
  apply positive_gap.mpr
  have f : 3*(q*q)-p*p = (q*q-p*p) + 2*(q*q) :=
    poly_eq_of_norm (values [p,q]) (3*(var 1*var 1)-var 0*var 0)
      ((var 1*var 1-var 0*var 0)+2*(var 1*var 1)) rfl
  rw [f]
  exact ilt_add_nonneg_pos (isub_nonneg_of_le hpp)
    (imul_pos_af (by decide) (imul_pos_af hq hq))

theorem increases_below {p q : Int} (hp : 0 < p) (h : p < q) :
    2*(q*q)*p < N p q := by
  apply positive_gap.mpr
  rw [increment]
  exact imul_pos_af (imul_pos_af hp (positive_gap.mp h))
    (ilt_add_nonneg_pos (ile_trans_af (weaken hp) (weaken h)) hp)

theorem distance_below {p q : Int} (hp : 0 < p) (h : p < q) :
    D q - N p q < 2*(q*q)*(q-p) := by
  apply positive_gap.mpr
  have f : 2*(q*q)*(q-p) - (D q-N p q) = N p q - 2*(q*q)*p := by
    unfold D
    exact poly_eq_of_norm (values [p,q,N p q])
      (2*(var 1*var 1)*(var 1-var 0)-(2*var 1*(var 1*var 1)-var 2))
      (var 2-2*(var 1*var 1)*var 0) rfl
  rw [f]
  exact positive_gap.mp (increases_below hp h)

theorem distance_above (p q : Int) :
    2*(q*q)*(p-q) - (D q-N p q) = (p-q)*(4*(q*q)-p*p-p*q) := by
  rw [error_step]
  exact poly_eq_of_norm (values [p,q])
    (2*(var 1*var 1)*(var 0-var 1)-(var 1-var 0)*(var 1-var 0)*(2*var 1+var 0))
    ((var 0-var 1)*(4*(var 1*var 1)-var 0*var 0-var 0*var 1)) rfl

theorem distance_improves_above {p q : Int} (h : q < p) (g : p*q < 4*(q*q)-p*p) :
    D q - N p q < 2*(q*q)*(p-q) := by
  apply positive_gap.mpr
  rw [distance_above]
  exact imul_pos_af (positive_gap.mp h) (positive_gap.mp g)

/-- At 5/3 the distance to one increases from 2/3 to 22/27. -/
theorem distance_counterexample :
    (5 : Int)*5 < 3*(3*3) ∧ 2*(3*3)*(5-3) < D 3 - N 5 3 ∧ N 5 3 = 10 := by decide

theorem residual_nonnegative {p q : Int} (h : p*p ≤ 4*(q*q)) :
    0 ≤ E (N p q) (D q) := by
  rw [residual_step]
  exact imul_nonneg_af (isq_nonneg_af _) (isub_nonneg_of_le h)

theorem quadratic_bound (p q : Int) :
    E (N p q) (D q) ≤ E p q * E p q * (4*(q*q)) := by
  rw [residual_step]
  apply imul_le_left (isq_nonneg_af _)
  apply ile_of_sub_nonneg
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, ineg_add, ineg_neg, ← iadd_assoc, iadd_neg_right, izero_add]
  exact isq_nonneg_af _

/-- Two complementary factorizations avoid an absolute-value case in the conclusion. -/
theorem gain_below (p q : Int) :
    F q - E p q*(4*(q*q)-p*p) = p*p*(5*(q*q)-p*p) :=
  poly_eq_of_norm (values [p,q])
    (4*(var 1*var 1)*(var 1*var 1)-(var 1*var 1-var 0*var 0)*(4*(var 1*var 1)-var 0*var 0))
    (var 0*var 0*(5*(var 1*var 1)-var 0*var 0)) rfl

theorem gain_above (p q : Int) :
    F q + E p q*(4*(q*q)-p*p) =
    (p*p-2*(q*q))*(p*p-2*(q*q)) + q*q*(4*(q*q)-p*p) :=
  poly_eq_of_norm (values [p,q])
    (4*(var 1*var 1)*(var 1*var 1)+(var 1*var 1-var 0*var 0)*(4*(var 1*var 1)-var 0*var 0))
    ((var 0*var 0-2*(var 1*var 1))*(var 0*var 0-2*(var 1*var 1))+
     var 1*var 1*(4*(var 1*var 1)-var 0*var 0)) rfl

theorem factor_bounds {p q : Int} (hp : 0 < p*p) (h : p*p < 3*(q*q)) :
    0 < F q - E p q*(4*(q*q)-p*p) ∧ 0 < F q + E p q*(4*(q*q)-p*p) := by
  have hq : q ≠ 0 := by
    intro e
    rw [e, imul_zero, imul_zero] at h
    exact strict_ne hp (ile_antisymm (weaken hp) (weaken h))
  have h4 : 0 < 4*(q*q)-p*p := by
    rw [show (4 : Int) = 1+3 from rfl, iadd_mul, ione_mul, Int.sub_eq_add_neg, iadd_assoc]
    exact ilt_add_nonneg_pos (isq_nonneg_af q) (positive_gap.mp h)
  rw [gain_below, gain_above]
  constructor
  · apply imul_pos_af hp
    rw [show (5 : Int) = 1+4 from rfl, iadd_mul, ione_mul, Int.sub_eq_add_neg, iadd_assoc]
    exact ilt_add_nonneg_pos (isq_nonneg_af q) h4
  · exact ilt_add_nonneg_pos (isq_nonneg_af _) (imul_pos_af (isq_pos_of_ne_zero_af hq) h4)

theorem residual_strict {p q : Int} (hp : 0 < p*p) (h : p*p < 3*(q*q)) (hne : p*p ≠ q*q) :
    E (N p q) (D q) * E (N p q) (D q) < (F q * E p q) * (F q * E p q) := by
  have he : E p q ≠ 0 := fun e => hne (isub_eq_zero_iff.mp e).symm
  obtain ⟨u,v⟩ := factor_bounds hp h
  apply positive_gap.mpr
  rw [residual_step]
  have f (e b c : Int) :
      b*e*(b*e) - e*e*c*(e*e*c) = e*e*((b-e*c)*(b+e*c)) :=
    poly_eq_of_norm (values [e,b,c])
      (var 1*var 0*(var 1*var 0)-var 0*var 0*var 2*(var 0*var 0*var 2))
      (var 0*var 0*((var 1-var 0*var 2)*(var 1+var 0*var 2))) rfl
  rw [f]
  exact imul_pos_af (isq_pos_of_ne_zero_af he) (imul_pos_af u v)

/-! ## Iteration, sign reversal and escape -/

def step (z : Int × Int) : Int × Int := (N z.1 z.2, D z.2)
def iterate (z : Int × Int) : Nat → Int × Int
  | 0 => z
  | n+1 => step (iterate z n)

theorem iterate_start (z : Int × Int) (n : Nat) :
    iterate z (n+1) = iterate (step z) n := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg step ih

theorem positive_denominators (z : Int × Int) (h : 0 < z.2) (n : Nat) :
    0 < (iterate z n).2 := by
  induction n with
  | zero => exact h
  | succ k ih => exact denominator_positive ih

def UnitInterval (z : Int × Int) := 0 < z.1 ∧ z.1 ≤ z.2

theorem unit_closed {z : Int × Int} (h : UnitInterval z) : UnitInterval (step z) := by
  have hq : 0 < z.2 := ile_trans_af h.1 h.2
  exact enters_unit h.1 hq (below_threshold (weaken h.1) h.2 hq)

theorem positive_orbit {z : Int × Int} (h : UnitInterval z) (n : Nat) :
    UnitInterval (iterate z n) := by
  induction n with
  | zero => exact h
  | succ k ih => exact unit_closed ih

theorem basin_orbit {p q : Int} (hp : 0 < p) (hq : 0 < q) (h : p*p < 3*(q*q)) (n : Nat) :
    UnitInterval (iterate (p,q) (n+1)) := by
  rw [iterate_start]
  exact positive_orbit (z := step (p,q)) (enters_unit hp hq h) n

def reflect (z : Int × Int) : Int × Int := (-z.1, z.2)

theorem odd_step (z : Int × Int) : step (reflect z) = reflect (step z) := by
  change (N (-z.1) z.2, D z.2) = (-N z.1 z.2, D z.2)
  rw [numerator_odd]

theorem odd_iterate (z : Int × Int) (n : Nat) :
    iterate (reflect z) n = reflect (iterate z n) := by
  induction n with
  | zero => rfl
  | succ k ih => rw [iterate, ih, odd_step]; rfl

theorem seven_fourths_exit :
    (7 : Int)*7 > 3*(4*4) ∧ N 7 4 < 0 ∧ step (7,4) = (-7,128) := by decide

theorem seven_fourths_orbit (n : Nat) :
    iterate (7,4) (n+1) = reflect (iterate (7,128) n) := by
  rw [iterate_start, seven_fourths_exit.2.2, ← odd_iterate]; rfl

/-- The first step lands in the negative unit interval. Every subsequent
iterate has magnitude at most one and still has negative sign. -/
theorem seven_fourths_bounded (n : Nat) :
    let z := iterate (7,4) (n+1)
    z.1 < 0 ∧ z.1*z.1 ≤ z.2*z.2 := by
  rw [seven_fourths_orbit]
  obtain ⟨hp,h⟩ := positive_orbit (z := (7,128)) (by constructor <;> decide) n
  let z := iterate (7,128) n
  change -z.1 < 0 ∧ -z.1 * -z.1 ≤ z.2*z.2
  constructor
  · apply positive_gap.mpr
    rw [Int.sub_eq_add_neg, ineg_neg, izero_add]
    exact hp
  · rw [ineg_mul, imul_neg, ineg_neg]
    exact ile_trans_af (imul_le_left (weaken hp) h)
      (imul_le_right (ile_trans_af (weaken hp) h) h)

/-- For P ≥ 9Q the square grows by at least one after rescaling. -/
theorem escape_factorization (p q : Int) :
    N p q * N p q - F q * (p*p+q*q) =
    (p*p-9*(q*q))*(p*p*(p*p)+3*(q*q)*(p*p)+32*(q*q)*(q*q)) + 284*(q*q)*(q*q)*(q*q) :=
  poly_eq_of_norm (values [p,q])
    (var 0*(3*(var 1*var 1)-var 0*var 0)*(var 0*(3*(var 1*var 1)-var 0*var 0)) -
     4*(var 1*var 1)*(var 1*var 1)*(var 0*var 0+var 1*var 1))
    ((var 0*var 0-9*(var 1*var 1))*(var 0*var 0*(var 0*var 0)+
      3*(var 1*var 1)*(var 0*var 0)+32*(var 1*var 1)*(var 1*var 1))+
      284*(var 1*var 1)*(var 1*var 1)*(var 1*var 1)) rfl

theorem escape_growth {p q : Int} (h : 9*(q*q) ≤ p*p) :
    F q * (p*p+q*q) ≤ N p q * N p q := by
  have a := isq_nonneg_af p
  have b := isq_nonneg_af q
  apply ile_of_sub_nonneg
  rw [escape_factorization]
  exact ile_add_nonneg (imul_nonneg_af (isub_nonneg_of_le h)
    (ile_add_nonneg (ile_add_nonneg (isq_nonneg_af _)
      (imul_nonneg_af (imul_nonneg_af (by decide) b) a))
      (imul_nonneg_af (imul_nonneg_af (by decide) b) b)))
    (imul_nonneg_af (imul_nonneg_af (imul_nonneg_af (by decide) b) b) b)

theorem escape_induction {z : Int × Int} {k : Int} (hk : 0 ≤ k)
    (h : (9+k)*(z.2*z.2) ≤ z.1*z.1) :
    (9+(k+1))*((step z).2*(step z).2) ≤ (step z).1*(step z).1 := by
  have b := isq_nonneg_af z.2
  have ht : 9 ≤ 9 + k := by
    have t := iadd_le_iadd_af (ile_refl_af 9) hk
    rw [iadd_zero] at t
    exact t
  have g := escape_growth (ile_trans_af (imul_le_right b ht) h)
  apply ile_trans_af _ g
  change (9+(k+1))*(D z.2 * D z.2) ≤ _
  rw [denominator_square, ← imul_assoc, imul_comm _ (F z.2), imul_assoc, ← iadd_assoc,
      iadd_mul (9+k), ione_mul]
  exact imul_le_left (imul_nonneg_af (imul_nonneg_af (by decide) b) b)
    (iadd_le_iadd_af h (ile_refl_af _))

theorem escape_from_three (n : Nat) :
    let z := iterate (3,1) n
    (9+Int.ofNat n)*(z.2*z.2) ≤ z.1*z.1 := by
  induction n with
  | zero => exact ile_refl_af 9
  | succ n ih => exact escape_induction (z := iterate (3,1) n) (ile_nonneg_ofNat n) ih

theorem unbounded_from_three (bound : Nat) :
    ∃ n : Nat, let z := iterate (3,1) n
               Int.ofNat bound * (z.2*z.2) < z.1*z.1 := by
  refine ⟨bound, ?_⟩
  have hd := positive_denominators (3,1) (by decide) bound
  have h : Int.ofNat bound < 9+Int.ofNat bound := by
    apply positive_gap.mpr
    rw [Int.sub_eq_add_neg, iadd_assoc, iadd_neg_right, iadd_zero]
    decide
  have s := strict_scale (imul_pos_af hd hd) h
  rw [imul_comm, imul_comm _ (9+Int.ofNat bound)] at s
  exact ile_trans_af s (escape_from_three bound)

/-! ## Quantitative convergence on the positive unit interval

The estimate (n+2)(qₙ − pₙ) ≤ m pₙ is preserved by a step.
It gives an explicit threshold for every reciprocal integer tolerance.
-/

theorem rate_gap (p q k m : Int) :
    m*N p q - (2+(k+1))*(D q-N p q) =
      (3*(q*q)-p*p)*(m*p - (2+k)*(q-p)) +
      (q-p)*(k*q*(q+p) + p*(3*q+p)) := by
  rw [error_step]
  exact poly_eq_of_norm (values [p,q,k,m])
    (var 3*(var 0*(3*(var 1*var 1)-var 0*var 0)) -
      (2+(var 2+1))*((var 1-var 0)*(var 1-var 0)*(2*var 1+var 0)))
    ((3*(var 1*var 1)-var 0*var 0)*(var 3*var 0-(2+var 2)*(var 1-var 0)) +
      (var 1-var 0)*(var 2*var 1*(var 1+var 0)+var 0*(3*var 1+var 0))) rfl

theorem rate_step {p q k m : Int} (hp : 0 < p) (hq : p ≤ q) (hk : 0 ≤ k)
    (h : (2+k)*(q-p) ≤ m*p) : (2+(k+1))*(D q-N p q) ≤ m*N p q := by
  apply ile_of_sub_nonneg
  rw [rate_gap]
  have a := weaken hp
  have b := ile_trans_af a hq
  have c := below_threshold a hq (ile_trans_af hp hq)
  exact ile_add_nonneg
    (imul_nonneg_af (weaken (positive_gap.mp c)) (isub_nonneg_of_le h))
    (imul_nonneg_af (isub_nonneg_of_le hq)
      (ile_add_nonneg (imul_nonneg_af (imul_nonneg_af hk b) (ile_add_nonneg b a))
        (imul_nonneg_af a (ile_add_nonneg (imul_nonneg_af (by decide) b) a))))

theorem orbit_rate {z : Int × Int} (h : UnitInterval z) (n : Nat) :
    let t := iterate z n
    (2+Int.ofNat n)*(t.2-t.1) ≤ (2*z.2)*t.1 := by
  induction n with
  | zero =>
    change (2+0)*(z.2-z.1) ≤ 2*z.2*z.1
    rw [iadd_zero, imul_assoc]
    apply imul_le_left (by decide)
    have hp := weaken h.1
    have a : z.2-z.1 ≤ z.2 := by
      have b := iadd_le_iadd_af (ile_refl_af (z.2-z.1)) hp
      rw [iadd_zero, Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero] at b
      exact b
    have b := imul_le_left (ile_trans_af hp h.2) (show 1 ≤ z.1 from h.1)
    rw [imul_one] at b
    exact ile_trans_af a b
  | succ n ih =>
    have hn := positive_orbit h n
    exact rate_step hn.1 hn.2 (ile_nonneg_ofNat n) ih

theorem cancel_pos {x y a : Int} (ha : 0 < a) (h : a*x < a*y) : x < y := by
  cases ile_total x y with
  | inl hle => exact strengthen hle (fun e => strict_ne h (congrArg (a * ·) e))
  | inr hge => exact False.elim (strict_ne h
      (ile_antisymm (weaken h) (imul_le_left (weaken ha) hge)))

theorem unit_convergence {z : Int × Int} (h : UnitInterval z) (k : Nat) :
    ∃ cutoff : Nat, ∀ n : Nat, cutoff ≤ n →
      let t := iterate z n
      Int.ofNat k * (t.2-t.1) < t.2 := by
  have hq : 0 ≤ z.2 := ile_trans_af (weaken h.1) h.2
  have hn := imul_nonneg_af (ile_nonneg_ofNat k) (imul_nonneg_af (a := 2) (by decide) hq)
  obtain ⟨m,hm⟩ := (izdiff_le_iff_nonneg _ _).mp hn
  rw [izero_add] at hm
  refine ⟨m, ?_⟩
  intro n hmn
  let t := iterate z n
  have ht : UnitInterval t := positive_orbit h n
  obtain ⟨r,hr⟩ := nat_exists_add_of_le hmn
  have lt : Int.ofNat k * (2*z.2) < 2+Int.ofNat n := by
    rw [hm, ← hr, show Int.ofNat (m+r) = Int.ofNat m + Int.ofNat r from rfl,
        ← iadd_assoc, iadd_comm 2, iadd_assoc]
    apply positive_gap.mpr
    rw [Int.sub_eq_add_neg, iadd_comm (Int.ofNat m), iadd_assoc, iadd_neg_right, iadd_zero]
    exact ilt_add_pos_nonneg (by decide) (ile_nonneg_ofNat r)
  have g := strict_scale ht.1 lt
  rw [imul_comm t.1, imul_comm t.1, imul_assoc] at g
  have b := imul_le_left (ile_nonneg_ofNat k) (orbit_rate h n)
  change Int.ofNat k * ((2+Int.ofNat n)*(t.2-t.1)) ≤ Int.ofNat k * (2*z.2*t.1) at b
  rw [← imul_assoc, imul_comm (Int.ofNat k) (2+Int.ofNat n), imul_assoc] at b
  have hd := ilt_add_pos_nonneg (by decide : (0 : Int) < 2) (ile_nonneg_ofNat n)
  have l := cancel_pos hd (ile_trans_af (iadd_le_iadd_af b (ile_refl_af 1)) g)
  exact ile_trans_af l ht.2

/-- Every positive start below √3 converges to one after the first step. -/
theorem basin_convergence {p q : Int} (hp : 0 < p) (hq : 0 < q) (h : p*p < 3*(q*q)) (k : Nat) :
    ∃ cutoff : Nat, ∀ n : Nat, cutoff ≤ n →
      let t := iterate (p,q) (n+1)
      0 ≤ t.2-t.1 ∧ Int.ofNat k * (t.2-t.1) < t.2 := by
  obtain ⟨m,hm⟩ := unit_convergence (z := step (p,q)) (enters_unit hp hq h) k
  refine ⟨m, ?_⟩
  intro n hn
  exact ⟨isub_nonneg_of_le (basin_orbit hp hq h n).2, by rw [iterate_start]; exact hm n hn⟩

theorem seven_fourths_limit (k : Nat) :
    ∃ cutoff : Nat, ∀ n : Nat, cutoff ≤ n →
      let t := iterate (7,4) (n+1)
      0 ≤ t.2+t.1 ∧ Int.ofNat k * (t.2+t.1) < t.2 := by
  have h : UnitInterval (7,128) := by constructor <;> decide
  obtain ⟨m,hm⟩ := unit_convergence h k
  refine ⟨m, ?_⟩
  intro n hn
  rw [seven_fourths_orbit]
  exact ⟨isub_nonneg_of_le (positive_orbit h n).2, hm n hn⟩

end ExactCert2.Polar

/-! ## Kronecker products in arbitrary finite dimensions

Axes are lists, and the Kronecker matrix is indexed by pairs. The two
indices need no numerical encoding. An inverse certificate records both
orders of multiplication, with a common scale for rational inverses.
-/

namespace ExactCert2.Kronecker

open ExactCert2.MLA

variable {I J K L M N : Type}

def cross (is : List I) (js : List J) : List (I × J) :=
  match is with
  | [] => []
  | i :: rest => js.map (fun j => (i,j)) ++ cross rest js

def tensor (a : I → J → Int) (b : K → L → Int) (x : I × K) (y : J × L) :=
  a x.1 y.1 * b x.2 y.2

def pureTensor (x : I → Int) (y : K → Int) (p : I × K) := x p.1 * y p.2

variable (is : List I) (js : List J) (ks : List K) (ls : List L)

theorem total_cross (f : I × J → Int) :
    total (cross is js) f = total is (fun i => total js (fun j => f (i,j))) := by
  induction is with
  | nil => rfl
  | cons i tail ih =>
    rw [cross, total_append, ih]
    have row : total (js.map (fun j => (i,j))) f = total js (fun j => f (i,j)) := by
      clear ih
      induction js with
      | nil => rfl
      | cons j rest hr =>
        rw [List.map_cons, total, total, hr]
    rw [row]
    rfl

theorem total_tensor (x : I → Int) (y : J → Int) :
    total (cross is js) (pureTensor x y) = total is x * total js y := by
  rw [total_cross, ← total_rmul]
  exact total_congr is (fun i => total_lmul js (x i) y)

theorem pair_tensor (x y : I → Int) (z w : K → Int) :
    pair (cross is ks) (pureTensor x z) (pureTensor y w) = pair is x y * pair ks z w := by
  unfold pair
  rw [← total_tensor]
  exact total_congr _ (fun p => imul_four_swap (x p.1) (z p.2) (y p.1) (w p.2))

theorem row_tensor (x : I → Int) (z : K → Int) (a : I → J → Int) (b : K → L → Int)
    (j : J) (l : L) :
    applyRow (cross is ks) (pureTensor x z) (tensor a b) (j,l) =
      applyRow is x a j * applyRow ks z b l :=
  pair_tensor is ks x (fun i => a i j) z (fun k => b k l)

theorem mixed_product (a : I → J → Int) (b : K → L → Int)
    (c : J → M → Int) (d : L → N → Int) (p : I × K) (q : M × N) :
    product (cross js ls) (tensor a b) (tensor c d) p q =
      tensor (product js a c) (product ls b d) p q :=
  row_tensor js ls (a p.1) (b p.2) c d q.1 q.2

theorem transpose_product (a : I → J → Int) (b : K → L → Int)
    (c : J → M → Int) (d : L → N → Int) (p : I × K) (q : M × N) :
    MLA.flip (product (cross js ls) (tensor a b) (tensor c d)) q p =
      tensor (product js (MLA.flip c) (MLA.flip a)) (product ls (MLA.flip d) (MLA.flip b)) q p := by
  rw [product_flip]
  exact mixed_product js ls (MLA.flip c) (MLA.flip d) (MLA.flip a) (MLA.flip b) q p

def trace (is : List I) (a : I → I → Int) := total is (fun i => a i i)

theorem trace_tensor (a : I → I → Int) (b : K → K → Int) :
    trace (cross is ks) (tensor a b) = trace is a * trace ks b :=
  total_tensor is ks (fun i => a i i) (fun k => b k k)

theorem trace_product (a : I → J → Int) (b : K → L → Int)
    (c : J → I → Int) (d : L → K → Int) :
    trace (cross is ks) (product (cross js ls) (tensor a b) (tensor c d)) =
      trace is (product js a c) * trace ks (product ls b d) := by
  rw [← trace_tensor]
  exact total_congr _ (fun p => mixed_product js ls a b c d p p)

def gram (is : List I) (a : I → J → Int) := product is (MLA.flip a) a

theorem gram_tensor (a : I → J → Int) (b : K → L → Int) (p q : J × L) :
    gram (cross is ks) (tensor a b) p q = tensor (gram is a) (gram ks b) p q :=
  mixed_product is ks (MLA.flip a) (MLA.flip b) a b p q

def frobeniusSq (is : List I) (js : List J) (a : I → J → Int) :=
  total js (fun j => energy is (fun i => a i j))

theorem frobenius_tensor (a : I → J → Int) (b : K → L → Int) :
    frobeniusSq (cross is ks) (cross js ls) (tensor a b) =
      frobeniusSq is js a * frobeniusSq ks ls b :=
  trace_product js is ls ks (MLA.flip a) (MLA.flip b) a b

def diag [DecidableEq I] (s : Int) (i j : I) : Int := if i = j then s else 0

theorem tensor_diag [DecidableEq I] [DecidableEq K] (s t : Int) (p q : I × K) :
    tensor (diag s) (diag t) p q = diag (s*t) p q := by
  unfold tensor diag
  cases decEq p.1 q.1 with
  | isFalse h =>
    rw [ite_eq_right h, izero_mul, ite_eq_right (fun e => h (congrArg Prod.fst e))]
  | isTrue h =>
    cases decEq p.2 q.2 with
    | isFalse g =>
      rw [ite_eq_right g, imul_zero, ite_eq_right (fun e => g (congrArg Prod.snd e))]
    | isTrue g =>
      rw [ite_eq_left h, ite_eq_left g, ite_eq_left (Prod.ext h g)]

theorem tensor_one_sided [DecidableEq I] [DecidableEq K]
    {a : I → J → Int} {b : K → L → Int} {c : J → I → Int} {d : L → K → Int}
    {s t : Int} (h : ∀ i j, product js a c i j = diag s i j)
    (g : ∀ k l, product ls b d k l = diag t k l) (p q : I × K) :
    product (cross js ls) (tensor a b) (tensor c d) p q = diag (s*t) p q := by
  rw [mixed_product, ← tensor_diag]
  unfold tensor
  rw [h, g]

def ScaledInverse [DecidableEq I] [DecidableEq J] (is : List I) (js : List J)
    (a : I → J → Int) (c : J → I → Int) (s : Int) : Prop :=
  (∀ i j, product js a c i j = diag s i j) ∧
  (∀ i j, product is c a i j = diag s i j)

theorem scaled_inverse_tensor [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
    {a : I → J → Int} {b : K → L → Int} {c : J → I → Int} {d : L → K → Int}
    {s t : Int} (h : ScaledInverse is js a c s) (g : ScaledInverse ks ls b d t) :
    ScaledInverse (cross is ks) (cross js ls) (tensor a b) (tensor c d) (s*t) :=
  ⟨tensor_one_sided js ls h.1 g.1, tensor_one_sided is ks h.2 g.2⟩

theorem inverse_tensor [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
    {a : I → J → Int} {b : K → L → Int} {c : J → I → Int} {d : L → K → Int}
    (h : ScaledInverse is js a c 1) (g : ScaledInverse ks ls b d 1) :
    (∀ p q, product (cross js ls) (tensor a b) (tensor c d) p q = diag 1 p q) ∧
    (∀ p q, product (cross is ks) (tensor c d) (tensor a b) p q = diag 1 p q) :=
  scaled_inverse_tensor is js ks ls h g

theorem orthogonal_tensor [DecidableEq J] [DecidableEq L]
    {a : I → J → Int} {b : K → L → Int} {s t : Int}
    (h : ∀ i j, gram is a i j = diag (s*s) i j)
    (g : ∀ k l, gram ks b k l = diag (t*t) k l) (p q : J × L) :
    gram (cross is ks) (tensor a b) p q = diag ((s*t)*(s*t)) p q := by
  rw [imul_four_swap]
  exact tensor_one_sided is ks h g p q

def defect [DecidableEq J] (is : List I) (a : I → J → Int) (i j : J) :=
  diag 1 i j - gram is a i j

theorem defect_tensor [DecidableEq J] [DecidableEq L]
    (a : I → J → Int) (b : K → L → Int) (p q : J × L) :
    defect (cross is ks) (tensor a b) p q =
      tensor (defect is a) (diag 1) p q + tensor (gram is a) (defect ks b) p q := by
  have one : (1 : Int) = 1*1 := rfl
  change diag 1 p q - gram (cross is ks) (tensor a b) p q = _
  rw [one, ← tensor_diag, gram_tensor]
  unfold tensor defect
  open PExpr in
    exact poly_eq_of_norm
      (values [diag 1 p.1 q.1, diag 1 p.2 q.2, gram is a p.1 q.1, gram ks b p.2 q.2])
      (var 0 * var 1 - var 2 * var 3)
      ((var 0 - var 2) * var 1 + var 2 * (var 1 - var 3)) rfl

def cubic (is : List I) (js : List J) (a : I → J → Int) := product js a (gram is a)

theorem cubic_tensor (a : I → J → Int) (b : K → L → Int) (p : I × K) (q : J × L) :
    cubic (cross is ks) (cross js ls) (tensor a b) p q =
      tensor (cubic is js a) (cubic ks ls b) p q := by
  unfold cubic
  rw [← mixed_product]
  apply total_congr
  intro z
  exact congrArg (fun v => tensor a b p z * v) (gram_tensor is ks a b z q)

/-- The numerator of one Newton–Schulz step, with denominator two. -/
def polarNum (is : List I) (js : List J) (a : I → J → Int) (i : I) (j : J) :=
  3 * a i j - cubic is js a i j

theorem polar_tensor (a : I → J → Int) (b : K → L → Int) (p : I × K) (q : J × L) :
    polarNum (cross is ks) (cross js ls) (tensor a b) p q =
      3 * tensor a b p q - tensor (cubic is js a) (cubic ks ls b) p q := by
  unfold polarNum
  rw [cubic_tensor]

/-- The two factor steps need not equal a step on the tensor. The correction
is the product of the deviations of each factor from its cubic. -/
theorem polar_tensor_correction (a : I → J → Int) (b : K → L → Int) (p : I × K) (q : J × L) :
    tensor (polarNum is js a) (polarNum ks ls b) p q -
      2 * polarNum (cross is ks) (cross js ls) (tensor a b) p q =
    3 * ((a p.1 q.1 - cubic is js a p.1 q.1) * (b p.2 q.2 - cubic ks ls b p.2 q.2)) := by
  rw [polar_tensor]
  unfold tensor polarNum
  open PExpr in
    exact poly_eq_of_norm
      (values [a p.1 q.1, b p.2 q.2, cubic is js a p.1 q.1, cubic ks ls b p.2 q.2])
      ((3 * var 0 - var 2) * (3 * var 1 - var 3) -
        2 * (3 * (var 0 * var 1) - var 2 * var 3))
      (3 * ((var 0 - var 2) * (var 1 - var 3))) rfl

/-- The scalar factors [2] and [2] already exhibit this discrepancy. -/
theorem polar_tensor_mismatch :
    let a : Unit → Unit → Int := fun _ _ => 2
    let t := [()]
    let p := ((),())
    tensor (polarNum t t a) (polarNum t t a) p p ≠
      2 * polarNum (cross t t) (cross t t) (tensor a a) p p := by
  intro a t p
  change (4 : Int) ≠ Int.negSucc 103
  exact fun h => Int.noConfusion h

end ExactCert2.Kronecker

/-! ## The Lessard–Recht–Packard heavy-ball cycle

The gradient has slopes 25, 1, 25 with breakpoints 1 and 2. A clipped
linear correction makes the bounds on every secant explicit. Numerators
for both the argument and the gradient share a positive denominator.
-/

namespace ExactCert2.HeavyBall

open ExactCert2
open ExactCert2.PExpr

private def lo (a x : Int) := if x ≤ a then a else x
private def hi (a x : Int) := if x ≤ a then x else a

private theorem lo_free {a x : Int} (h : a ≤ x) : lo a x = x := by
  unfold lo
  cases Int.decLe x a with
  | isTrue e => rw [ite_eq_left e]; exact ile_antisymm h e
  | isFalse e => rw [ite_eq_right e]

private theorem hi_capped {a x : Int} (h : a ≤ x) : hi a x = a := by
  unfold hi
  cases Int.decLe x a with
  | isTrue e => rw [ite_eq_left e]; exact ile_antisymm e h
  | isFalse e => rw [ite_eq_right e]

private theorem diff_order {a b c d : Int} (u : a ≤ b) (v : d ≤ c) : a-c ≤ b-d := by
  apply ile_of_sub_nonneg
  have h : (b-d) - (a-c) = (b-a) + (c-d) :=
    poly_eq_of_norm (values [a,b,c,d])
      ((var 1-var 3)-(var 0-var 2)) ((var 1-var 0)+(var 2-var 3)) rfl
  rw [h]
  exact ile_add_nonneg (isub_nonneg_of_le u) (isub_nonneg_of_le v)

private theorem lo_bounds (a : Int) {x y : Int} (h : x ≤ y) :
    lo a x ≤ lo a y ∧ lo a y - lo a x ≤ y-x := by
  cases ile_total y a with
  | inl g =>
    unfold lo
    rw [ite_eq_left g, ite_eq_left (ile_trans_af h g), isub_self]
    exact ⟨ile_refl_af _, isub_nonneg_of_le h⟩
  | inr g =>
    rw [lo_free g]
    cases ile_total x a with
    | inl f =>
      unfold lo
      rw [ite_eq_left f]
      exact ⟨g, diff_order (ile_refl_af _) f⟩
    | inr f =>
      rw [lo_free f]
      exact ⟨h, ile_refl_af _⟩

private theorem hi_bounds (a : Int) {x y : Int} (h : x ≤ y) :
    hi a x ≤ hi a y ∧ hi a y - hi a x ≤ y-x := by
  cases ile_total a x with
  | inl g =>
    rw [hi_capped g, hi_capped (ile_trans_af g h), isub_self]
    exact ⟨ile_refl_af _, isub_nonneg_of_le h⟩
  | inr g =>
    unfold hi
    rw [ite_eq_left g]
    cases ile_total y a with
    | inl f =>
      rw [ite_eq_left f]
      exact ⟨h, ile_refl_af _⟩
    | inr f =>
      change x ≤ hi a y ∧ hi a y - x ≤ y-x
      rw [hi_capped f]
      exact ⟨g, diff_order f (ile_refl_af _)⟩

def clip (q x : Int) := hi (2*q) (lo q x)
def gradient (q x : Int) := 25*x - 24*(clip q x - q)

theorem clip_increment (q : Int) {x y : Int} (h : x ≤ y) :
    clip q x ≤ clip q y ∧ clip q y - clip q x ≤ y-x := by
  obtain ⟨g, u⟩ := lo_bounds q h
  obtain ⟨f, v⟩ := hi_bounds (2*q) g
  exact ⟨f, ile_trans_af v u⟩

theorem gradient_left {q x : Int} (hq : 0 ≤ q) (hx : x ≤ q) :
    gradient q x = 25*x := by
  have h := iadd_le_iadd_af (ile_refl_af q) hq
  rw [iadd_zero, ← itwo_mul] at h
  unfold gradient clip hi lo
  rw [ite_eq_left hx, ite_eq_left h, isub_self, imul_zero, Int.sub_eq_add_neg, Int.neg_zero, iadd_zero]

theorem gradient_middle {q x : Int} (h : q ≤ x) (g : x ≤ 2*q) :
    gradient q x = x + 24*q := by
  unfold gradient clip hi
  rw [lo_free h, ite_eq_left g]
  exact poly_eq_of_norm (values [x,q]) (25*var 0-24*(var 0-var 1)) (var 0+24*var 1) rfl

theorem gradient_right {q x : Int} (hx : 2*q ≤ x) : gradient q x = 25*x - 24*q := by
  have h : x ≤ lo q x := by
    cases ile_total x q with
    | inl g => unfold lo; rw [ite_eq_left g]; exact g
    | inr g => rw [lo_free g]; exact ile_refl_af _
  unfold gradient clip
  rw [hi_capped (ile_trans_af hx h), itwo_mul, @Int.sub_eq_add_neg (q+q), iadd_assoc, iadd_neg_right, iadd_zero]

theorem gradient_sector (q : Int) {x y : Int} (h : x ≤ y) :
    y-x ≤ gradient q y - gradient q x ∧ gradient q y - gradient q x ≤ 25*(y-x) := by
  obtain ⟨a,b⟩ := clip_increment q h
  unfold gradient
  constructor
  · apply ile_of_sub_nonneg
    have g : 25*y - 24*(clip q y - q) - (25*x - 24*(clip q x - q)) - (y-x) =
        24*((y-x) - (clip q y - clip q x)) :=
      poly_eq_of_norm (values [y,x,clip q y,clip q x,q])
        (25*var 0-24*(var 2-var 4)-(25*var 1-24*(var 3-var 4))-(var 0-var 1))
        (24*((var 0-var 1)-(var 2-var 3))) rfl
    rw [g]
    exact imul_nonneg_af (by decide) (isub_nonneg_of_le b)
  · apply ile_of_sub_nonneg
    have g : 25*(y-x) - (25*y - 24*(clip q y - q) - (25*x - 24*(clip q x - q))) =
        24*(clip q y - clip q x) :=
      poly_eq_of_norm (values [y,x,clip q y,clip q x,q])
        (25*(var 0-var 1)-(25*var 0-24*(var 2-var 4)-(25*var 1-24*(var 3-var 4))))
        (24*(var 2-var 3)) rfl
    rw [g]
    exact imul_nonneg_af (by decide) (isub_nonneg_of_le a)

/-- The step size is 1/9 and the momentum is 4/9. -/
def Step (q prev now next : Int) : Prop :=
  9*next = 9*now - gradient q now + 4*(now-prev)

def Orbit (q : Int) (u : Nat → Int) : Prop :=
  ∀ n, Step q (u n) (u (n+1)) (u (n+2))

theorem step_unique {q a b c d : Int} (h : Step q a b c) (g : Step q a b d) : c = d :=
  imul_cancel_ne_zero_af (k := 9) (by decide) (h.trans g.symm)

theorem orbit_unique {q : Int} {u v : Nat → Int} (hu : Orbit q u) (hv : Orbit q v)
    (x : u 0 = v 0) (y : u 1 = v 1) (n : Nat) : u n = v n ∧ u (n+1) = v (n+1) := by
  induction n with
  | zero => exact ⟨x,y⟩
  | succ n ih =>
    have s := hu n
    rw [ih.1, ih.2] at s
    exact ⟨ih.2, step_unique s (hv n)⟩

inductive Phase where
  | first
  | second
  | third

def advance : Phase → Phase
  | .first => .second
  | .second => .third
  | .third => .first

def numerator : Phase → Int
  | .first => 792
  | .second => -2208
  | .third => 2592

def phase : Nat → Phase
  | 0 => .first
  | n+1 => advance (phase n)

def cycle (n : Nat) := numerator (phase n)

theorem cycle_gradient :
    gradient 1225 792 = 19800 ∧ gradient 1225 (-2208) = -55200 ∧
    gradient 1225 2592 = 35400 := by
  rw [gradient_left (by decide : (0 : Int) ≤ 1225) (by decide : (792 : Int) ≤ 1225),
      gradient_left (by decide : (0 : Int) ≤ 1225) (by decide : (-2208 : Int) ≤ 1225),
      gradient_right (by decide : 2 * (1225 : Int) ≤ 2592)]
  exact ⟨rfl, rfl, rfl⟩

theorem cycle_step (s : Phase) :
    Step 1225 (numerator s) (numerator (advance s)) (numerator (advance (advance s))) := by
  cases s <;> rfl

theorem cycle_orbit : Orbit 1225 cycle := fun n => cycle_step (phase n)

theorem cycle_period (n : Nat) : cycle (n+3) = cycle n := by
  change numerator (advance (advance (advance (phase n)))) = numerator (phase n)
  cases phase n <;> rfl

theorem cycle_separation (n : Nat) : 1800 ≤ (cycle (n+1) - cycle n).natAbs := by
  change 1800 ≤ (numerator (advance (phase n)) - numerator (phase n)).natAbs
  cases phase n <;> decide

/-- Cauchy at every tolerance 1/k for a fixed positive denominator q. -/
def Cauchy (q : Nat) (u : Nat → Int) : Prop :=
  ∀ k : Nat, 0 < k → ∃ N : Nat, ∀ i j : Nat, N ≤ i → N ≤ j →
    (u i - u j).natAbs * k < q

theorem cycle_not_cauchy : ¬ Cauchy 1225 cycle := by
  intro h
  obtain ⟨n,hn⟩ := h 1 (by decide)
  have g := hn (n+1) n (Nat.le_succ n) (Nat.le_refl n)
  rw [Nat.mul_one] at g
  exact Nat.not_lt_of_ge (Nat.le_trans (by decide : 1225 ≤ 1800) (cycle_separation n)) g

/-- Every orbit with these two initial values fails the Cauchy test. -/
theorem heavy_ball_nonconvergence {u : Nat → Int} (h : Orbit 1225 u)
    (x : u 0 = 792) (y : u 1 = -2208) : ¬ Cauchy 1225 u := by
  have g := orbit_unique h cycle_orbit x y
  intro hc
  apply cycle_not_cauchy
  intro k hk
  obtain ⟨n,hn⟩ := hc k hk
  refine ⟨n, ?_⟩
  intro i j hi hj
  rw [← (g i).1, ← (g j).1]
  exact hn i j hi hj

end ExactCert2.HeavyBall
