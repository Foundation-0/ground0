-- SPDX-License-Identifier: Apache-2.0
import CayleyOrthogonalityCore

/-!
# Sylvester transforms and exact fourth moments

The depth `k` of a perfect binary tree specifies the dimension `width k = 2^k`.
The two subtrees are the two halves of a column. The same splitting gives an
exhaustive sum over independent sign masks, including both signs at every leaf.
The moment calculation works at every depth, without expanding the sign cube.
-/

open ExactCert2
open ExactCert2.PExpr

namespace ExactCert2.Hadamard

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def Vec : Nat → Type
  | 0 => Int
  | k+1 => Vec k × Vec k

def Index : Nat → Type
  | 0 => Unit
  | k+1 => Bool × Index k

def width : Nat → Int
  | 0 => 1
  | k+1 => 2 * width k

def entry : (k : Nat) → Index k → Vec k → Int
  | 0, _, x => x
  | k+1, i, x => entry k i.2 (if i.1 then x.2 else x.1)

def constant : (k : Nat) → Int → Vec k
  | 0, a => a
  | k+1, a => (constant k a, constant k a)

def add : (k : Nat) → Vec k → Vec k → Vec k
  | 0, x, y => Int.add x y
  | k+1, x, y => (add k x.1 y.1, add k x.2 y.2)

def sub : (k : Nat) → Vec k → Vec k → Vec k
  | 0, x, y => Int.sub x y
  | k+1, x, y => (sub k x.1 y.1, sub k x.2 y.2)

def scale : (k : Nat) → Int → Vec k → Vec k
  | 0, c, x => Int.mul c x
  | k+1, c, x => (scale k c x.1, scale k c x.2)

def point : (k : Nat) → Vec k → Vec k → Vec k
  | 0, x, y => Int.mul x y
  | k+1, x, y => (point k x.1 y.1, point k x.2 y.2)

def dot : (k : Nat) → Vec k → Vec k → Int
  | 0, x, y => Int.mul x y
  | k+1, x, y => dot k x.1 y.1 + dot k x.2 y.2

def sq (a : Int) := a*a
def fourth (a : Int) := sq (sq a)
def energy (k : Nat) (x : Vec k) := dot k x x
def mass4 (k : Nat) (x : Vec k) := energy k (point k x x)

def H : (k : Nat) → Vec k → Vec k
  | 0, x => x
  | k+1, x => (add k (H k x.1) (H k x.2), sub k (H k x.1) (H k x.2))

theorem width_pos (k : Nat) : 0 < width k := by
  induction k with
  | zero => decide
  | succ k ih => exact imul_pos_af (by decide : (0 : Int) < 2) ih

theorem entry_constant (k : Nat) (i : Index k) (a : Int) :
    entry k i (constant k a) = a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold entry constant
    cases i.1 <;> exact ih i.2

theorem entry_add (k : Nat) (i : Index k) (x y : Vec k) :
    entry k i (add k x y) = entry k i x + entry k i y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold entry add
    cases i.1 <;> exact ih _ _ _

theorem dot_comm (k : Nat) (x y : Vec k) : dot k x y = dot k y x := by
  induction k with
  | zero => exact imul_comm _ _
  | succ k ih =>
    unfold dot
    rw [ih x.1, ih x.2]

theorem dot_add (k : Nat) (x y z : Vec k) :
    dot k (add k x y) z = dot k x z + dot k y z := by
  induction k with
  | zero => exact iadd_mul _ _ _
  | succ k ih =>
    unfold dot add
    rw [ih, ih, iadd_four_swap]

theorem energy_nonneg (k : Nat) (x : Vec k) : 0 ≤ energy k x := by
  induction k with
  | zero => exact isq_nonneg_af _
  | succ k ih => exact ile_add_nonneg (ih x.1) (ih x.2)

theorem entry_sub (k : Nat) (i : Index k) (x y : Vec k) :
    entry k i (sub k x y) = entry k i x - entry k i y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold entry sub
    cases i.1 <;> exact ih _ _ _

theorem entry_point (k : Nat) (i : Index k) (x y : Vec k) :
    entry k i (point k x y) = entry k i x * entry k i y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold entry point
    cases i.1 <;> exact ih _ _ _

theorem entry_scale (k : Nat) (i : Index k) (c : Int) (x : Vec k) :
    entry k i (scale k c x) = c * entry k i x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold entry scale
    cases i.1 <;> exact ih _ _

theorem vec_ext (k : Nat) {x y : Vec k}
    (h : ∀ i, entry k i x = entry k i y) : x = y := by
  induction k with
  | zero => exact h ()
  | succ k ih =>
    exact Prod.ext (ih fun i => h (false, i)) (ih fun i => h (true, i))

theorem dot_sub (k : Nat) (x y z : Vec k) :
    dot k (sub k x y) z = dot k x z - dot k y z := by
  induction k with
  | zero => exact isub_mul _ _ _
  | succ k ih =>
    unfold dot sub
    rw [ih, ih]
    exact poly_eq_of_norm (values [dot k x.1 z.1, dot k y.1 z.1, dot k x.2 z.2, dot k y.2 z.2])
      ((var 0 - var 1) + (var 2 - var 3)) ((var 0 + var 2) - (var 1 + var 3)) rfl

theorem dot_scale (k : Nat) (c : Int) (x y : Vec k) :
    dot k (scale k c x) y = c * dot k x y := by
  induction k with
  | zero => exact imul_assoc _ _ _
  | succ k ih =>
    unfold dot scale
    rw [ih, ih, imul_add]

theorem dot_point (k : Nat) (x y z : Vec k) :
    dot k (point k x y) z = dot k y (point k x z) := by
  induction k with
  | zero =>
    change Int.mul (Int.mul x y) z = Int.mul y (Int.mul x z)
    exact (congrArg (fun a : Int => Int.mul a z) (imul_comm x y)).trans (imul_assoc y x z)
  | succ k ih =>
    unfold dot point
    rw [ih, ih]

/-! ## Matrix identities as equalities of maps -/

theorem H_adjoint (k : Nat) (x y : Vec k) : dot k (H k x) y = dot k x (H k y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold dot H
    rw [dot_add, dot_sub, dot_comm k x.1, dot_comm k x.2, dot_add, dot_sub]
    rw [ih, ih, ih, ih, dot_comm k (H k y.1) x.1, dot_comm k (H k y.1) x.2,
        dot_comm k (H k y.2) x.1, dot_comm k (H k y.2) x.2]
    exact poly_eq_of_norm
      (values [dot k x.1 (H k y.1), dot k x.2 (H k y.1),
               dot k x.1 (H k y.2), dot k x.2 (H k y.2)])
      (var 0 + var 1 + (var 2 - var 3)) (var 0 + var 2 + (var 1 - var 3)) rfl

theorem H_add (k : Nat) (x y : Vec k) :
    H k (add k x y) = add k (H k x) (H k y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [H, add]
    rw [ih, ih]
    apply Prod.ext <;> apply vec_ext <;> intro i
    · simp only [entry_add]
      exact iadd_four_swap _ _ _ _
    · simp only [entry_add, entry_sub]
      exact poly_eq_of_norm
        (values [entry k i (H k x.1), entry k i (H k y.1),
                 entry k i (H k x.2), entry k i (H k y.2)])
        (var 0 + var 1 - (var 2 + var 3)) (var 0 - var 2 + (var 1 - var 3)) rfl

theorem H_sub (k : Nat) (x y : Vec k) :
    H k (sub k x y) = sub k (H k x) (H k y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [H, sub]
    rw [ih, ih]
    apply Prod.ext <;> apply vec_ext <;> intro i
    · simp only [entry_add, entry_sub]
      exact poly_eq_of_norm
        (values [entry k i (H k x.1), entry k i (H k y.1),
                 entry k i (H k x.2), entry k i (H k y.2)])
        (var 0 - var 1 + (var 2 - var 3)) (var 0 + var 2 - (var 1 + var 3)) rfl
    · simp only [entry_sub]
      exact poly_eq_of_norm
        (values [entry k i (H k x.1), entry k i (H k y.1),
                 entry k i (H k x.2), entry k i (H k y.2)])
        (var 0 - var 1 - (var 2 - var 3)) (var 0 - var 2 - (var 1 - var 3)) rfl

theorem H_scale (k : Nat) (c : Int) (x : Vec k) :
    H k (scale k c x) = scale k c (H k x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [H, scale]
    rw [ih, ih]
    apply Prod.ext <;> apply vec_ext <;> intro i
    · simp only [entry_scale, entry_add]
      exact (imul_add _ _ _).symm
    · simp only [entry_scale, entry_sub]
      exact (imul_sub _ _ _).symm

theorem H_involution (k : Nat) (x : Vec k) :
    H k (H k x) = scale k (width k) x := by
  induction k with
  | zero => exact (ione_mul _).symm
  | succ k ih =>
    simp only [H, width, scale]
    rw [H_add, H_sub, ih, ih]
    apply Prod.ext <;> apply vec_ext <;> intro i
    · simp only [entry_scale, entry_add, entry_sub]
      exact poly_eq_of_norm (values [width k, entry k i x.1, entry k i x.2])
        (var 0*var 1 + var 0*var 2 + (var 0*var 1 - var 0*var 2)) (2*var 0*var 1) rfl
    · simp only [entry_scale, entry_add, entry_sub]
      exact poly_eq_of_norm (values [width k, entry k i x.1, entry k i x.2])
        (var 0*var 1 + var 0*var 2 - (var 0*var 1 - var 0*var 2)) (2*var 0*var 2) rfl

theorem H_orthogonal (k : Nat) (x y : Vec k) :
    dot k (H k x) (H k y) = width k * dot k x y := by
  rw [← H_adjoint, H_involution, dot_scale]

theorem H_energy (k : Nat) (x : Vec k) : energy k (H k x) = width k * energy k x :=
  H_orthogonal k x x

theorem H2_involution (x : Vec 1) : H 1 (H 1 x) = scale 1 2 x := H_involution 1 x
theorem H4_involution (x : Vec 2) : H 2 (H 2 x) = scale 2 4 x := H_involution 2 x
theorem H8_involution (x : Vec 3) : H 3 (H 3 x) = scale 3 8 x := H_involution 3 x

theorem H2_orthogonal (x y : Vec 1) : dot 1 (H 1 x) (H 1 y) = 2 * dot 1 x y :=
  H_orthogonal 1 x y

theorem H4_orthogonal (x y : Vec 2) : dot 2 (H 2 x) (H 2 y) = 4 * dot 2 x y :=
  H_orthogonal 2 x y

theorem H8_orthogonal (x y : Vec 3) : dot 3 (H 3 x) (H 3 y) = 8 * dot 3 x y :=
  H_orthogonal 3 x y

theorem H2_energy (x : Vec 1) : energy 1 (H 1 x) = 2 * energy 1 x := H_energy 1 x
theorem H4_energy (x : Vec 2) : energy 2 (H 2 x) = 4 * energy 2 x := H_energy 2 x
theorem H8_energy (x : Vec 3) : energy 3 (H 3 x) = 8 * energy 3 x := H_energy 3 x

/-! ## Spikes and orthogonal sign rows -/

def spike : (k : Nat) → Index k → Int → Vec k
  | 0, _, a => a
  | k+1, i, a =>
    if i.1 then (constant k 0, spike k i.2 a) else (spike k i.2 a, constant k 0)

def row (k : Nat) (i : Index k) := H k (spike k i 1)
def Signs (k : Nat) (x : Vec k) := ∀ i, sq (entry k i x) = 1

theorem dot_zero (k : Nat) (x : Vec k) : dot k (constant k 0) x = 0 := by
  induction k with
  | zero => exact izero_mul _
  | succ k ih =>
    change dot k (constant k 0) x.1 + dot k (constant k 0) x.2 = 0
    rw [ih, ih, iadd_zero]

theorem H_zero (k : Nat) : H k (constant k 0) = constant k 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [H, constant, ih]
    apply Prod.ext <;> apply vec_ext <;> intro i
    · simp only [entry_add, entry_constant]
      rfl
    · simp only [entry_sub, entry_constant]
      rfl

theorem dot_spike (k : Nat) (i : Index k) (a : Int) (x : Vec k) :
    dot k (spike k i a) x = a * entry k i x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold dot spike entry
    cases i.1
    · change dot k (spike k i.2 a) x.1 + dot k (constant k 0) x.2 = a * entry k i.2 x.1
      rw [ih, dot_zero, iadd_zero]
    · change dot k (constant k 0) x.1 + dot k (spike k i.2 a) x.2 = a * entry k i.2 x.2
      rw [ih, dot_zero, izero_add]

theorem spike_self (k : Nat) (i : Index k) (a : Int) : entry k i (spike k i a) = a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold entry spike
    cases i.1 <;> exact ih i.2

theorem spike_other (k : Nat) {i j : Index k} (a : Int) (h : i ≠ j) :
    entry k i (spike k j a) = 0 := by
  induction k with
  | zero => cases h (by cases i; cases j; rfl)
  | succ k ih =>
    unfold entry spike
    cases hi : i.1 <;> cases hj : j.1
    · exact ih (fun e => h (Prod.ext (hi.trans hj.symm) e))
    · exact entry_constant k i.2 0
    · exact entry_constant k i.2 0
    · exact ih (fun e => h (Prod.ext (hi.trans hj.symm) e))

theorem spike_energy (k : Nat) (i : Index k) (a : Int) :
    energy k (spike k i a) = sq a := by
  unfold energy
  rw [dot_spike, spike_self]
  rfl

theorem row_dot (k : Nat) (i : Index k) (x : Vec k) :
    dot k (row k i) x = entry k i (H k x) := by
  unfold row
  rw [H_adjoint, dot_spike, ione_mul]

theorem row_energy (k : Nat) (i : Index k) : energy k (row k i) = width k := by
  unfold row
  rw [H_energy, spike_energy]
  exact imul_one _

theorem distinct_rows (k : Nat) {i j : Index k} (h : i ≠ j) :
    dot k (row k i) (row k j) = 0 := by
  unfold row
  rw [H_orthogonal, dot_spike, spike_other k 1 h, imul_zero, imul_zero]

theorem spike_flat (k : Nat) (i j : Index k) (a : Int) :
    sq (entry k i (H k (spike k j a))) = sq a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold entry H spike
    cases i.1 <;> cases j.1
    · change sq (entry k i.2 (add k (H k (spike k j.2 a)) (H k (constant k 0)))) = sq a
      rw [entry_add, H_zero, entry_constant, iadd_zero, ih]
    · change sq (entry k i.2 (add k (H k (constant k 0)) (H k (spike k j.2 a)))) = sq a
      rw [entry_add, H_zero, entry_constant, izero_add, ih]
    · change sq (entry k i.2 (sub k (H k (spike k j.2 a)) (H k (constant k 0)))) = sq a
      rw [entry_sub, H_zero, entry_constant, Int.sub_eq_add_neg, Int.neg_zero, iadd_zero, ih]
    · change sq (entry k i.2 (sub k (H k (constant k 0)) (H k (spike k j.2 a)))) = sq a
      rw [entry_sub, H_zero, entry_constant, Int.sub_eq_add_neg, izero_add]
      rw [← ih i.2 j.2]
      unfold sq
      rw [ineg_mul, imul_neg, ineg_neg]

theorem row_signs (k : Nat) (i : Index k) : Signs k (row k i) :=
  fun j => spike_flat k j i 1

theorem sign_unmask (k : Nat) {d : Vec k} (x : Vec k) (h : Signs k d) :
    point k d (point k d x) = x := by
  apply vec_ext
  intro i
  rw [entry_point, entry_point, ← imul_assoc, show entry k i d * entry k i d = 1 from h i, ione_mul]

theorem sign_orthogonal (k : Nat) {d : Vec k} (x y : Vec k) (h : Signs k d) :
    dot k (point k d x) (point k d y) = dot k x y := by
  rw [dot_point, sign_unmask k y h]

theorem sign_energy (k : Nat) {d : Vec k} (x : Vec k) (h : Signs k d) :
    energy k (point k d x) = energy k x := sign_orthogonal k x x h

theorem sign_mass4 (k : Nat) {d : Vec k} (x : Vec k) (h : Signs k d) :
    mass4 k (point k d x) = mass4 k x := by
  apply congrArg (energy k)
  apply vec_ext
  intro i
  rw [entry_point, entry_point, entry_point, imul_four_swap,
      show entry k i d * entry k i d = 1 from h i, ione_mul]

theorem masked_energy (k : Nat) {d : Vec k} (x : Vec k) (h : Signs k d) :
    energy k (H k (point k d x)) = width k * energy k x := by
  rw [H_energy, sign_energy k x h]

theorem flat_mass4 (k : Nat) (x : Vec k) (a : Int)
    (h : ∀ i, sq (entry k i x) = a) : mass4 k x = width k * sq a := by
  induction k with
  | zero =>
    rw [← h (), width, ione_mul]
    rfl
  | succ k ih =>
    change mass4 k x.1 + mass4 k x.2 = (2 * width k) * sq a
    rw [ih x.1 (fun i => h (false, i)), ih x.2 (fun i => h (true, i)), imul_assoc, itwo_mul]

theorem H_spike_mass4 (k : Nat) (i : Index k) (a : Int) :
    mass4 k (H k (spike k i a)) = width k * fourth a :=
  flat_mass4 k _ (sq a) (fun j => spike_flat k j i a)

/-! ## Extremal power means -/

theorem mass4_nonneg (k : Nat) (x : Vec k) : 0 ≤ mass4 k x :=
  energy_nonneg k _

theorem concentrated_bound (k : Nat) (x : Vec k) : mass4 k x ≤ sq (energy k x) := by
  induction k with
  | zero => exact ile_refl_af _
  | succ k ih =>
    change mass4 k x.1 + mass4 k x.2 ≤ sq (energy k x.1 + energy k x.2)
    apply ile_trans_af (iadd_le_iadd_af (ih x.1) (ih x.2))
    apply ile_of_sub_nonneg
    have g : ∀ a b : Int, sq (a+b) - (sq a + sq b) = 2 * (a*b) :=
      fun a b => poly_eq_of_norm (values [a,b])
        ((var 0 + var 1)*(var 0 + var 1) - (var 0*var 0 + var 1*var 1))
        (2*(var 0*var 1)) rfl
    rw [g]
    exact imul_nonneg_af (by decide) (imul_nonneg_af (energy_nonneg k _) (energy_nonneg k _))

theorem power_mean (k : Nat) (x : Vec k) : sq (energy k x) ≤ width k * mass4 k x := by
  induction k with
  | zero =>
    rw [width, ione_mul]
    exact ile_refl_af _
  | succ k ih =>
    change sq (energy k x.1 + energy k x.2) ≤ (2 * width k) * (mass4 k x.1 + mass4 k x.2)
    rw [imul_assoc, imul_add (width k)]
    refine ile_trans_af ?_ (imul_le_left (by decide : (0 : Int) ≤ 2)
      (iadd_le_iadd_af (ih x.1) (ih x.2)))
    apply ile_of_sub_nonneg
    have g : ∀ a b : Int, 2 * (sq a + sq b) - sq (a+b) = sq (a-b) :=
      fun a b => poly_eq_of_norm (values [a,b])
        (2*(var 0*var 0 + var 1*var 1) - (var 0 + var 1)*(var 0 + var 1))
        ((var 0 - var 1)*(var 0 - var 1)) rfl
    rw [g]
    exact isq_nonneg_af _

/-- Each half of a mask has its own independent signs. -/
def maskSum : (k : Nat) → (Vec k → Int) → Int
  | 0, f => f (1 : Int) + f (-1 : Int)
  | k+1, f => maskSum k (fun a => maskSum k (fun b => f (a,b)))

def maskCount : Nat → Int
  | 0 => 2
  | k+1 => maskCount k * maskCount k

theorem maskCount_pos (k : Nat) : 0 < maskCount k := by
  induction k with
  | zero => decide
  | succ k ih => exact imul_pos_af ih ih

private theorem maskCount_nonneg (k : Nat) : 0 ≤ maskCount k := by
  cases k with
  | zero => decide
  | succ j => exact isq_nonneg_af _

theorem signs_join (k : Nat) {a b : Vec k} (ha : Signs k a) (hb : Signs k b) :
    Signs (k+1) (a,b) := by
  intro i
  change sq (entry k i.2 (if i.1 then b else a)) = 1
  cases i.1
  · exact ha i.2
  · exact hb i.2

theorem mask_congr (k : Nat) {f g : Vec k → Int}
    (h : ∀ d, Signs k d → f d = g d) : maskSum k f = maskSum k g := by
  induction k with
  | zero =>
    unfold maskSum
    exact congr (congrArg Int.add (h (1 : Int) (fun _ => rfl))) (h (-1 : Int) (fun _ => rfl))
  | succ k ih =>
    unfold maskSum
    apply ih
    intro a ha
    apply ih
    intro b hb
    exact h (a,b) (signs_join k ha hb)

theorem mask_const (k : Nat) (a : Int) : maskSum k (fun _ => a) = maskCount k * a := by
  induction k generalizing a with
  | zero => exact (itwo_mul _).symm
  | succ k ih =>
    change maskSum k (fun _ => maskSum k (fun _ => a)) = maskCount k * maskCount k * a
    rw [ih, ih, imul_assoc]

theorem mask_add (k : Nat) (f g : Vec k → Int) :
    maskSum k (fun d => f d + g d) = maskSum k f + maskSum k g := by
  induction k with
  | zero => exact iadd_four_swap _ _ _ _
  | succ k ih =>
    unfold maskSum
    rw [← ih]
    exact mask_congr k fun a _ => ih (fun b => f (a,b)) (fun b => g (a,b))

theorem mask_scale (k : Nat) (c : Int) (f : Vec k → Int) :
    maskSum k (fun d => c * f d) = c * maskSum k f := by
  induction k with
  | zero => exact (imul_add _ _ _).symm
  | succ k ih =>
    unfold maskSum
    rw [← ih]
    exact mask_congr k fun a _ => ih (fun b => f (a,b))

/-!
The offset `z` records signs already chosen. The other arguments record
the second and fourth power sums of leaves already integrated out.
A scalar two-point identity then integrates a whole tree of signs.
-/

theorem mask_integrate (P : Int → Int → Int → Int)
    (step : ∀ z x e f : Int, P (z+x) e f + P (z-x) e f = 2 * P z (sq x + e) (fourth x + f))
    (k : Nat) (x : Vec k) (z e f : Int) :
    maskSum k (fun d => P (z + dot k d x) e f) =
      maskCount k * P z (energy k x + e) (mass4 k x + f) := by
  induction k generalizing z e f with
  | zero =>
    let t : Int := x
    change P (z + 1*t) e f + P (z + -1*t) e f = 2 * P z (sq t + e) (fourth t + f)
    rw [ineg_mul, ione_mul]
    exact step z t e f
  | succ k ih =>
    change maskSum k (fun a => maskSum k (fun b => P (z + (dot k a x.1 + dot k b x.2)) e f)) =
      maskCount k * maskCount k *
        P z (energy k x.1 + energy k x.2 + e) (mass4 k x.1 + mass4 k x.2 + f)
    rw [imul_assoc, iadd_assoc, iadd_assoc, ← ih, ← mask_scale]
    apply mask_congr
    intro a _
    rw [← ih]
    apply mask_congr
    intro b _
    rw [iadd_assoc]

theorem signed_first (k : Nat) (x : Vec k) :
    maskSum k (fun d => dot k d x) = 0 := by
  have h := mask_integrate (fun z _ _ => z)
    (fun z x _ _ => poly_eq_of_norm (values [z,x])
      (var 0 + var 1 + (var 0 - var 1)) (2*var 0) rfl) k x 0 0 0
  rw [imul_zero] at h
  exact (mask_congr k (f := fun d => dot k d x) (g := fun d => 0 + dot k d x)
    (fun d _ => (izero_add (dot k d x)).symm)).trans h

theorem signed_second (k : Nat) (x : Vec k) :
    maskSum k (fun d => sq (dot k d x)) = maskCount k * energy k x := by
  have h := mask_integrate (fun z e _ => sq z + e)
    (fun z x e _ => poly_eq_of_norm (values [z,x,e])
      ((var 0+var 1)*(var 0+var 1) + var 2 + ((var 0-var 1)*(var 0-var 1) + var 2))
      (2*(var 0*var 0 + (var 1*var 1 + var 2))) rfl) k x 0 0 0
  change maskSum k (fun d => sq (0 + dot k d x) + 0) =
    maskCount k * (0 + (energy k x + 0)) at h
  rw [izero_add, iadd_zero] at h
  refine Eq.trans ?_ h
  apply mask_congr
  intro d _
  rw [izero_add, iadd_zero]

def moment4 (z e f : Int) := fourth z + 6 * sq z * e + (3 * sq e - 2*f)

private def squareExpr (x : PExpr) := x*x
private def momentExpr (z e f : PExpr) :=
  squareExpr (squareExpr z) + 6 * squareExpr z * e + (3 * squareExpr e - 2*f)

theorem fourth_step (z x e f : Int) :
    moment4 (z+x) e f + moment4 (z-x) e f =
      2 * moment4 z (sq x + e) (fourth x + f) :=
  poly_eq_of_norm (values [z,x,e,f])
    (momentExpr (var 0+var 1) (var 2) (var 3) + momentExpr (var 0-var 1) (var 2) (var 3))
    (2*momentExpr (var 0) (squareExpr (var 1) + var 2)
      (squareExpr (squareExpr (var 1)) + var 3)) rfl

theorem signed_fourth (k : Nat) (x : Vec k) :
    maskSum k (fun d => fourth (dot k d x)) =
      maskCount k * (3 * sq (energy k x) - 2 * mass4 k x) := by
  have h := mask_integrate moment4 fourth_step k x 0 0 0
  rw [iadd_zero, iadd_zero] at h
  have g : ∀ e f : Int, moment4 0 e f = 3 * sq e - 2*f := by
    intro e f
    change 0 + 0 * e + (3 * sq e - 2*f) = 3 * sq e - 2*f
    rw [izero_mul, izero_add, izero_add]
  rw [g] at h
  refine Eq.trans ?_ h
  apply mask_congr
  intro d _
  rw [izero_add]
  change fourth (dot k d x) = fourth (dot k d x) + 6 * sq (dot k d x) * 0 + 0
  rw [imul_zero, iadd_zero, iadd_zero]

theorem signed_fourth_two (x : Vec 1) :
    maskSum 1 (fun d => fourth (dot 1 d x)) = 4 * (3 * sq (energy 1 x) - 2 * mass4 1 x) :=
  signed_fourth 1 x

theorem signed_fourth_four (x : Vec 2) :
    maskSum 2 (fun d => fourth (dot 2 d x)) = 16 * (3 * sq (energy 2 x) - 2 * mass4 2 x) :=
  signed_fourth 2 x

theorem signed_fourth_eight (x : Vec 3) :
    maskSum 3 (fun d => fourth (dot 3 d x)) = 256 * (3 * sq (energy 3 x) - 2 * mass4 3 x) :=
  signed_fourth 3 x

/-! ## Uniform randomized Hadamard transforms -/

theorem signed_row (k : Nat) (i : Index k) (x d : Vec k) :
    entry k i (H k (point k d x)) = dot k d (point k (row k i) x) := by
  rw [← row_dot, dot_comm k (row k i), dot_point, dot_comm k x, ← dot_point]
  apply congrArg (fun t => dot k t x)
  apply vec_ext
  intro j
  rw [entry_point, entry_point, imul_comm]

theorem masked_row_fourth (k : Nat) (i : Index k) (x : Vec k) :
    maskSum k (fun d => fourth (entry k i (H k (point k d x)))) =
      maskCount k * (3 * sq (energy k x) - 2 * mass4 k x) := by
  have h := signed_fourth k (point k (row k i) x)
  rw [sign_energy k x (row_signs k i), sign_mass4 k x (row_signs k i)] at h
  refine Eq.trans ?_ h
  apply mask_congr
  intro d _
  rw [signed_row]

theorem uniform_row_total (l k : Nat) (F : Vec l → Vec k) (c : Int)
    (h : ∀ i, maskSum l (fun d => fourth (entry k i (F d))) = c) :
    maskSum l (fun d => mass4 k (F d)) = width k * c := by
  induction k with
  | zero =>
    rw [width, ione_mul]
    exact h ()
  | succ k ih =>
    change maskSum l (fun d => mass4 k (F d).1 + mass4 k (F d).2) = 2 * width k * c
    rw [mask_add, ih _ (fun i => h (false, i)), ih _ (fun i => h (true, i)),
      imul_assoc, itwo_mul]

theorem masked_fourth_total (k : Nat) (x : Vec k) :
    maskSum k (fun d => mass4 k (H k (point k d x))) =
      width k * (maskCount k * (3 * sq (energy k x) - 2 * mass4 k x)) :=
  uniform_row_total k k _ _ (fun i => masked_row_fourth k i x)

/-- The ratio of these integers is the average of the standardized fourth
moments. The denominator is independent of the choice of signs. -/
def averageNum (k : Nat) (x : Vec k) :=
  maskSum k (fun d => width k * mass4 k (H k (point k d x)))

def averageDen (k : Nat) (x : Vec k) := maskCount k * sq (width k * energy k x)

theorem averageDen_eq (k : Nat) (x : Vec k) :
    maskSum k (fun d => sq (energy k (H k (point k d x)))) = averageDen k x := by
  unfold averageDen
  rw [← mask_const]
  apply mask_congr
  intro d h
  rw [masked_energy k x h]

theorem averageNum_eq (k : Nat) (x : Vec k) :
    averageNum k x = maskCount k * sq (width k) *
      (3 * sq (energy k x) - 2 * mass4 k x) := by
  unfold averageNum
  rw [mask_scale, masked_fourth_total]
  exact poly_eq_of_norm (values [width k, maskCount k, 3 * sq (energy k x) - 2 * mass4 k x])
    (var 0*(var 0*(var 1*var 2))) (var 1*(var 0*var 0)*var 2) rfl

/-- After clearing the positive denominators this is
`E[κ(H D x)] = 3 - 2 κ(x) / width`, with `κ(x) = width * mass4 x / energy x²`. -/
theorem kurtosis_identity (k : Nat) (x : Vec k) :
    width k * sq (energy k x) * averageNum k x =
      (3 * width k * sq (energy k x) - 2 * (width k * mass4 k x)) * averageDen k x := by
  rw [averageNum_eq]
  unfold averageDen
  exact poly_eq_of_norm (values [width k, energy k x, mass4 k x, maskCount k])
    (var 0*squareExpr (var 1)*(var 3*squareExpr (var 0)*(3*squareExpr (var 1)-2*var 2)))
    ((3*var 0*squareExpr (var 1)-2*(var 0*var 2))*(var 3*squareExpr (var 0*var 1))) rfl

theorem averageDen_positive (k : Nat) (x : Vec k) (h : energy k x ≠ 0) :
    0 < averageDen k x := by
  unfold averageDen sq
  rw [imul_four_swap]
  have w : 0 < width k * width k := imul_pos_af (width_pos k) (width_pos k)
  exact imul_pos_af (maskCount_pos k) (imul_pos_af w (isq_pos_of_ne_zero_af h))

theorem kurtosis_lower (k : Nat) (x : Vec k) : averageDen k x ≤ averageNum k x := by
  apply ile_of_sub_nonneg
  rw [averageNum_eq]
  unfold averageDen
  have g : ∀ m n e f : Int,
      m * sq n * (3 * sq e - 2*f) - m * sq (n*e) = m * sq n * 2 * (sq e - f) :=
    fun m n e f => poly_eq_of_norm (values [m,n,e,f])
      (var 0*squareExpr (var 1)*(3*squareExpr (var 2)-2*var 3)-var 0*squareExpr (var 1*var 2))
      (var 0*squareExpr (var 1)*2*(squareExpr (var 2)-var 3)) rfl
  rw [g]
  exact imul_nonneg_af (imul_nonneg_af (imul_nonneg_af (maskCount_nonneg k)
    (isq_nonneg_af _)) (by decide))
    (isub_nonneg_of_le (concentrated_bound k x))

theorem kurtosis_upper (k : Nat) (x : Vec k) :
    width k * averageNum k x ≤ (3 * width k - 2) * averageDen k x := by
  apply ile_of_sub_nonneg
  rw [averageNum_eq]
  unfold averageDen
  have g : ∀ m n e f : Int,
      (3*n-2) * (m * sq (n*e)) - n * (m * sq n * (3 * sq e - 2*f)) =
        m * sq n * 2 * (n*f - sq e) :=
    fun m n e f => poly_eq_of_norm (values [m,n,e,f])
      ((3*var 1-2)*(var 0*squareExpr (var 1*var 2)) -
        var 1*(var 0*squareExpr (var 1)*(3*squareExpr (var 2)-2*var 3)))
      (var 0*squareExpr (var 1)*2*(var 1*var 3-squareExpr (var 2))) rfl
  rw [g]
  exact imul_nonneg_af (imul_nonneg_af (imul_nonneg_af (maskCount_nonneg k)
    (isq_nonneg_af _)) (by decide))
    (isub_nonneg_of_le (power_mean k x))

theorem kurtosis_strict (k : Nat) (x : Vec k) (h : energy k x ≠ 0) :
    (3 * width k - 2) * averageDen k x < 3 * width k * averageDen k x := by
  have p := imul_pos_af (by decide : (0 : Int) < 2) (averageDen_positive k x h)
  obtain ⟨m,hm⟩ := (ilt_iff_exists_succ _ _).mp p
  rw [izero_add] at hm
  apply (ilt_iff_exists_succ _ _).mpr
  refine ⟨m, ?_⟩
  rw [← hm, isub_mul, Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero]

/-- A spike attains the lower endpoint of the randomized bound. -/
theorem kurtosis_spike (k : Nat) (i : Index k) (a : Int) :
    averageNum k (spike k i a) = averageDen k (spike k i a) := by
  have g : mass4 k (spike k i a) = fourth a := by
    unfold mass4 energy
    rw [dot_point, dot_spike, entry_point, entry_point, spike_self]
    exact poly_eq_of_norm (values [a]) (var 0*(var 0*(var 0*var 0)))
      (squareExpr (squareExpr (var 0))) rfl
  rw [averageNum_eq, g, spike_energy]
  unfold averageDen
  rw [spike_energy]
  exact poly_eq_of_norm (values [maskCount k, width k, sq a])
    (var 0*squareExpr (var 1)*(3*squareExpr (var 2)-2*squareExpr (var 2)))
    (var 0*squareExpr (var 1*var 2)) rfl

theorem flat_energy (k : Nat) (x : Vec k) (a : Int)
    (h : ∀ i, sq (entry k i x) = a) : energy k x = width k * a := by
  induction k with
  | zero =>
    rw [← h (), width, ione_mul]
    rfl
  | succ k ih =>
    change energy k x.1 + energy k x.2 = (2 * width k) * a
    rw [ih x.1 (fun i => h (false, i)), ih x.2 (fun i => h (true, i)), imul_assoc, itwo_mul]

/-- The upper endpoint is attained by every flat input. -/
theorem kurtosis_flat (k : Nat) (x : Vec k) (a : Int)
    (h : ∀ i, sq (entry k i x) = a) :
    width k * averageNum k x = (3 * width k - 2) * averageDen k x := by
  rw [averageNum_eq, flat_mass4 k x a h]
  unfold averageDen
  rw [flat_energy k x a h]
  exact poly_eq_of_norm (values [maskCount k, width k, a])
    (var 1*(var 0*squareExpr (var 1)*
      (3*squareExpr (var 1*var 2)-2*(var 1*squareExpr (var 2)))))
    ((3*var 1-2)*(var 0*squareExpr (var 1*(var 1*var 2)))) rfl

/-! ## The bordered Paley construction of order eight

The seven coordinates after the border have positive signs precisely at
the nonzero quadratic residues 1, 2, 4 modulo 7. Rotate this core to form
the remaining rows. The full integer Gram certificate checks every pair.
-/

def rotateCore (x : Vec 3) : Vec 3 :=
  (((x.1.1.1, x.2.2.2), (x.1.1.2, x.1.2.1)),
   ((x.1.2.2, x.2.1.1), (x.2.1.2, x.2.2.1)))

def paleyFirst : Vec 3 :=
  ((((1 : Int), (-1 : Int)), ((1 : Int), (1 : Int))),
   (((-1 : Int), (1 : Int)), ((-1 : Int), (-1 : Int))))

def paleyRows : List (Vec 3) :=
  let a := paleyFirst
  let b := rotateCore a
  let c := rotateCore b
  let d := rotateCore c
  let e := rotateCore d
  let f := rotateCore e
  [constant 3 1, a, b, c, d, e, f, rotateCore f]

theorem paley_signs :
    paleyRows.map (fun x => point 3 x x) = List.replicate 8 (constant 3 1) := rfl

theorem paley_gram :
    paleyRows.map (fun x => paleyRows.map (fun y => dot 3 x y)) =
      [[8,0,0,0,0,0,0,0], [0,8,0,0,0,0,0,0], [0,0,8,0,0,0,0,0], [0,0,0,8,0,0,0,0],
       [0,0,0,0,8,0,0,0], [0,0,0,0,0,8,0,0], [0,0,0,0,0,0,8,0], [0,0,0,0,0,0,0,8]] := rfl

end ExactCert2.Hadamard
