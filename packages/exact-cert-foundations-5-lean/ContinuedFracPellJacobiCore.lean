-- SPDX-License-Identifier: Apache-2.0
import ArakawaCoriolisFluidCore

/-!
# Continued fractions, Pell units and reciprocity

Column vectors encode fractions without division. The sign of the determinant
tracks the order of adjacent convergents. The same matrix action realises
multiplication in a quadratic order. The final sections count lattice points
and work with divisibility witnesses for modular arithmetic.
-/

namespace ExactCert5.Diophantine
open PExpr

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

/-! ## Integer powers and unimodular transformations -/

def power (x : Int) : Nat → Int
  | 0 => 1
  | n+1 => power x n * x

theorem power_add (x : Int) (m n : Nat) : power x (m+n) = power x m * power x n := by
  induction n with
  | zero => exact (imul_one _).symm
  | succ n ih =>
    change power x (m+n) * x = power x m * (power x n * x)
    rw [ih, imul_assoc]

theorem power_multi (x y : Int) (n : Nat) : power (x*y) n = power x n * power y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change power (x*y) n * (x*y) = power x n * x * (power y n * y)
    rw [ih, imul_four_swap]

theorem power_unit (n : Nat) : power 1 n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (imul_one _).trans ih

theorem power_double (x : Int) (n : Nat) : power x (n+n) = power (x*x) n := by
  rw [power_add, power_multi]

theorem sign_step (n : Nat) : power (-1) (n+1) = -power (-1) n := by
  change power (-1) n * (-1) = _
  rw [imul_neg, imul_one]

theorem sign_period (n : Nat) : power (-1) (n+2) = power (-1) n := by
  rw [sign_step, sign_step, ineg_neg]

theorem sign_even (n : Nat) : power (-1) (n+n) = 1 :=
  (power_double (-1) n).trans (power_unit n)

theorem sign_odd (n : Nat) : power (-1) (n+n+1) = -1 := by
  rw [sign_step, sign_even]

theorem sign_is_unit (n : Nat) : power (-1) n * power (-1) n = 1 := by
  rw [← power_add, sign_even]

structure Mat where
  a : Int
  b : Int
  c : Int
  d : Int

def eye : Mat := ⟨1,0,0,1⟩
def times (A B : Mat) : Mat :=
  ⟨A.a*B.a + A.b*B.c, A.a*B.b + A.b*B.d, A.c*B.a + A.d*B.c, A.c*B.b + A.d*B.d⟩
def det (A : Mat) := A.a*A.d - A.b*A.c
def adj (A : Mat) : Mat := ⟨A.d, -A.b, -A.c, A.a⟩
def dilate (s : Int) (A : Mat) : Mat := ⟨s*A.a, s*A.b, s*A.c, s*A.d⟩
def trans (A : Mat) : Mat := ⟨A.a,A.c,A.b,A.d⟩
def GL (A : Mat) := det A * det A = 1
def inverse (A : Mat) := dilate (det A) (adj A)

private theorem mat_ext {A B : Mat} (ha : A.a = B.a) (hb : A.b = B.b)
    (hc : A.c = B.c) (hd : A.d = B.d) : A = B := by
  cases A; cases B; cases ha; cases hb; cases hc; cases hd; rfl

private theorem entry_assoc (a b c d e f g h : Int) :
    (a*c+b*e)*g + (a*d+b*f)*h = a*(c*g+d*h) + b*(e*g+f*h) := by
  rw [iadd_mul, iadd_mul, imul_add, imul_add, imul_assoc, imul_assoc, imul_assoc,
    imul_assoc, iadd_four_swap]

theorem times_assoc (A B C : Mat) : times (times A B) C = times A (times B C) := by
  apply mat_ext <;> exact entry_assoc _ _ _ _ _ _ _ _

theorem times_eye (A : Mat) : times A eye = A := by
  unfold times eye
  rw [imul_one, imul_zero, imul_zero, imul_one, imul_one, imul_zero, imul_zero, imul_one,
    iadd_zero, izero_add, iadd_zero, izero_add]

theorem eye_times (A : Mat) : times eye A = A := by
  unfold times eye
  rw [ione_mul, izero_mul, ione_mul, izero_mul, izero_mul, ione_mul, izero_mul, ione_mul,
    iadd_zero, iadd_zero, izero_add, izero_add]

theorem det_trans (A : Mat) : det (trans A) = det A := by
  change A.a*A.d - A.c*A.b = _
  rw [imul_comm A.c]; rfl

theorem trans_times (A B : Mat) : trans (times A B) = times (trans B) (trans A) := by
  unfold times trans
  rw [imul_comm A.a, imul_comm A.b, imul_comm A.a, imul_comm A.b,
      imul_comm A.c, imul_comm A.d, imul_comm A.c, imul_comm A.d]

theorem det_times (A B : Mat) : det (times A B) = det A * det B := by
  exact poly_eq_of_norm (values [A.a,A.b,A.c,A.d,B.a,B.b,B.c,B.d])
    ((var 0*var 4+var 1*var 6)*(var 2*var 5+var 3*var 7)-(var 0*var 5+var 1*var 7)*(var 2*var 4+var 3*var 6))
    ((var 0*var 3-var 1*var 2)*(var 4*var 7-var 5*var 6)) rfl

theorem gl_compose {A B : Mat} (ha : GL A) (hb : GL B) : GL (times A B) := by
  unfold GL at *
  rw [det_times, imul_four_swap, ha, hb]; rfl

theorem times_dilate (A B : Mat) (s : Int) : times A (dilate s B) = dilate s (times A B) := by
  apply mat_ext <;> dsimp only [times, dilate] <;>
    rw [imul_add, ← imul_assoc, ← imul_assoc, imul_comm _ s, imul_comm _ s, imul_assoc, imul_assoc]

theorem dilate_times (s : Int) (A B : Mat) : times (dilate s A) B = dilate s (times A B) := by
  apply mat_ext <;> dsimp only [times, dilate] <;> rw [imul_add, imul_assoc, imul_assoc]

theorem times_adj (A : Mat) : times A (adj A) = dilate (det A) eye := by
  apply mat_ext
  · exact poly_eq_of_norm (values [A.a,A.b,A.c,A.d])
      (var 0*var 3+var 1*(-var 2))
      ((var 0*var 3-var 1*var 2)*1) rfl
  · exact poly_eq_of_norm (values [A.a,A.b,A.c,A.d])
      (var 0*(-var 1)+var 1*var 0)
      ((var 0*var 3-var 1*var 2)*0) rfl
  · exact poly_eq_of_norm (values [A.a,A.b,A.c,A.d])
      (var 2*var 3+var 3*(-var 2))
      ((var 0*var 3-var 1*var 2)*0) rfl
  · exact poly_eq_of_norm (values [A.a,A.b,A.c,A.d])
      (var 2*(-var 1)+var 3*var 0)
      ((var 0*var 3-var 1*var 2)*1) rfl

theorem adj_involutive (A : Mat) : adj (adj A) = A := by
  unfold adj
  rw [ineg_neg, ineg_neg]

theorem adj_det (A : Mat) : det (adj A) = det A := by
  exact poly_eq_of_norm (values [A.a,A.b,A.c,A.d])
    (var 3*var 0-(-var 1)*(-var 2))
    (var 0*var 3-var 1*var 2) rfl

theorem adj_times (A : Mat) : times (adj A) A = dilate (det A) eye := by
  have h := times_adj (adj A)
  rw [adj_det, adj_involutive] at h
  exact h

theorem dilate_twice (s t : Int) (A : Mat) : dilate s (dilate t A) = dilate (s*t) A := by
  apply mat_ext <;> exact (imul_assoc _ _ _).symm

theorem gl_inverse_right {A : Mat} (h : GL A) : times A (inverse A) = eye := by
  unfold inverse
  rw [times_dilate, times_adj, dilate_twice, show det A * det A = 1 from h]
  rfl

theorem gl_inverse_left {A : Mat} (h : GL A) : times (inverse A) A = eye := by
  unfold inverse
  rw [dilate_times, adj_times, dilate_twice, show det A * det A = 1 from h]
  rfl

theorem gl_cancel_left {A B C : Mat} (h : GL A) (e : times A B = times A C) : B = C := by
  have r := congrArg (times (inverse A)) e
  rw [← times_assoc, ← times_assoc, gl_inverse_left h, eye_times, eye_times] at r
  exact r

theorem gl_inverse_compose {A B : Mat} (ha : GL A) (hb : GL B) :
    inverse (times A B) = times (inverse B) (inverse A) := by
  apply gl_cancel_left (gl_compose ha hb)
  rw [gl_inverse_right (gl_compose ha hb), times_assoc, ← times_assoc B,
    gl_inverse_right hb, eye_times, gl_inverse_right ha]

/-! ## Products of continued-fraction steps

For a nonempty word the first and second columns encode its final
convergent and the preceding convergent. The empty word starts with
the columns (1,0) and (0,1).
-/

def step (x : Int) : Mat := ⟨x,1,1,0⟩
def word : List Int → Mat
  | [] => eye
  | x :: xs => times (step x) (word xs)

theorem step_det (x : Int) : det (step x) = -1 := by
  change x*0 - 1*1 = _
  rw [imul_zero]; rfl

theorem step_gl (x : Int) : GL (step x) := by
  unfold GL
  rw [step_det]; rfl

theorem step_inverse (x : Int) : inverse (step x) = ⟨0,1,1,-x⟩ := by
  unfold inverse
  rw [step_det]
  change Mat.mk 0 1 1 ((-1)*x) = _
  rw [ineg_mul, ione_mul]

theorem step_product (x y : Int) : times (step x) (step y) = ⟨x*y+1,x,y,1⟩ := by
  unfold times step
  change Mat.mk (x*y+1) (x*1+0) (1*y+0) 1 = _
  rw [imul_one x, ione_mul y, iadd_zero x, iadd_zero y]

theorem step_difference (x y : Int) : times (step x) (inverse (step y)) = ⟨1,x-y,0,1⟩ := by
  rw [step_inverse]
  unfold times step
  change Mat.mk (x*0+1) (x*1+1*(-y)) 0 (1+0*(-y)) = _
  rw [imul_zero, imul_one, ione_mul (-y), izero_mul]
  rfl

theorem append_step (A : Mat) (x : Int) :
    times A (step x) = ⟨A.a*x+A.b,A.a,A.c*x+A.d,A.c⟩ := by
  unfold times step
  rw [imul_one, imul_one, imul_zero, imul_one, imul_one, imul_zero, iadd_zero, iadd_zero]

theorem prepend_step (A : Mat) (x : Int) :
    times (step x) A = ⟨x*A.a+A.c,x*A.b+A.d,A.a,A.b⟩ := by
  unfold times step
  rw [ione_mul, ione_mul, ione_mul, izero_mul, ione_mul, izero_mul, iadd_zero, iadd_zero]

theorem word_single (x : Int) : word [x] = step x := times_eye _

theorem word_append (xs ys : List Int) : word (xs ++ ys) = times (word xs) (word ys) := by
  induction xs with
  | nil => exact (eye_times _).symm
  | cons x xs ih =>
    change times (step x) (word (xs ++ ys)) = times (times (step x) (word xs)) (word ys)
    rw [ih, times_assoc]

theorem word_snoc (xs : List Int) (x : Int) :
    word (xs ++ [x]) = ⟨(word xs).a*x+(word xs).b,(word xs).a,
      (word xs).c*x+(word xs).d,(word xs).c⟩ := by
  rw [word_append, word_single, append_step]

theorem word_det (xs : List Int) : det (word xs) = power (-1) xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change det (times (step x) (word xs)) = power (-1) (xs.length+1)
    rw [det_times, step_det, ih, imul_comm]; rfl

theorem word_gl (xs : List Int) : GL (word xs) := by
  unfold GL
  rw [word_det]
  exact sign_is_unit _

def backwards : List Int → List Int
  | [] => []
  | x :: xs => backwards xs ++ [x]

theorem word_reflection (xs : List Int) : word (backwards xs) = trans (word xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change word (backwards xs ++ [x]) = trans (times (step x) (word xs))
    rw [word_append, ih, word_single, trans_times]; rfl

theorem palindrome_denominator {xs : List Int} (h : backwards xs = xs) :
    (word xs).b = (word xs).c := by
  have e := word_reflection xs
  rw [h] at e
  exact congrArg Mat.b e

theorem palindrome_norm {xs : List Int} (h : backwards xs = xs) :
    (word xs).a * (word xs).d - (word xs).c * (word xs).c = power (-1) xs.length := by
  rw [← word_det]
  unfold det
  rw [palindrome_denominator h]

theorem interior_zero (x y : Int) : word [x,0,y] = step (x+y) := by
  change times (step x) (times (step 0) (word [y])) = _
  rw [word_single, step_product, izero_mul, prepend_step]
  change Mat.mk (x*1+y) (x*0+1) 1 0 = _
  rw [imul_one, imul_zero]; rfl

theorem trailing_one (xs : List Int) (x : Int) :
    (word (xs ++ [x,1])).a = (word (xs ++ [x+1])).a ∧
    (word (xs ++ [x,1])).c = (word (xs ++ [x+1])).c := by
  have h : word [x,1] = ⟨x+1,x,1,1⟩ := by
    change times (step x) (word [1]) = _
    rw [word_single, step_product, imul_one]
  rw [word_append, word_append, h, word_single]
  exact ⟨rfl,rfl⟩

def convergents (r : Nat → Int) : Nat → Mat
  | 0 => step (r 0)
  | n+1 => times (convergents r n) (step (r (n+1)))

def num (r : Nat → Int) (n : Nat) := (convergents r n).a
def den (r : Nat → Int) (n : Nat) := (convergents r n).c

theorem convergent_step (r : Nat → Int) (n : Nat) :
    convergents r (n+1) = ⟨num r n * r (n+1) + (convergents r n).b, num r n,
      den r n * r (n+1) + (convergents r n).d, den r n⟩ := append_step _ _

theorem num_recurrence (r : Nat → Int) (n : Nat) :
    num r (n+2) = num r (n+1) * r (n+2) + num r n := by
  change (convergents r (n+2)).a = _
  rw [convergent_step, convergent_step]

theorem den_recurrence (r : Nat → Int) (n : Nat) :
    den r (n+2) = den r (n+1) * r (n+2) + den r n := by
  change (convergents r (n+2)).c = _
  rw [convergent_step, convergent_step]

theorem convergent_det (r : Nat → Int) (n : Nat) :
    det (convergents r n) = power (-1) (n+1) := by
  induction n with
  | zero => exact step_det _
  | succ n ih =>
    change det (times (convergents r n) (step (r (n+1)))) = _
    rw [det_times, ih, step_det]; rfl

theorem adjacent_det (r : Nat → Int) (n : Nat) :
    num r (n+1) * den r n - num r n * den r (n+1) = power (-1) n := by
  have h := convergent_det r (n+1)
  rw [sign_period, convergent_step] at h
  unfold num den
  rw [convergent_step]
  exact h

theorem even_lower (r : Nat → Int) (k : Nat) :
    num r (k+k+1)*den r (k+k) - num r (k+k)*den r (k+k+1) = 1 := by
  rw [adjacent_det, sign_even]

theorem odd_upper (r : Nat → Int) (k : Nat) :
    num r (k+k+2)*den r (k+k+1) - num r (k+k+1)*den r (k+k+2) = -1 := by
  rw [adjacent_det, sign_odd]

theorem skipped_det (r : Nat → Int) (n : Nat) :
    num r (n+2)*den r n - num r n*den r (n+2) = r (n+2) * power (-1) n := by
  rw [num_recurrence, den_recurrence, ← adjacent_det r n]
  generalize num r (n+1) = a
  generalize den r (n+1) = b
  generalize num r n = c
  generalize den r n = d
  generalize r (n+2) = t
  exact poly_eq_of_norm (values [a,b,c,d,t])
    ((var 0*var 4+var 2)*var 3-var 2*(var 1*var 4+var 3))
    (var 4*(var 0*var 3-var 2*var 1)) rfl

theorem den_growth {r : Nat → Int} (h : ∀ i, 1 ≤ r (i+1)) (n : Nat) :
    1 ≤ den r n ∧ den r n ≤ den r (n+1) := by
  induction n with
  | zero =>
    have h1 : den r 1 = r 1 := by
      change (times (step (r 0)) (step (r 1))).c = _
      rw [step_product]
    rw [h1]
    exact ⟨ile_refl_af _,h 0⟩
  | succ n ih =>
    have hd := ile_trans_af ih.1 ih.2
    have e := imul_le_left (ile_trans_af (ile_nonneg_ofNat 1) hd) (h (n+1))
    rw [imul_one] at e
    have g := iadd_le_iadd_af e (ile_trans_af (ile_nonneg_ofNat 1) ih.1)
    rw [iadd_zero, ← den_recurrence] at g
    exact ⟨hd,g⟩

theorem den_fibonacci {r : Nat → Int} (h : ∀ i, 1 ≤ r (i+1)) (n : Nat) :
    den r (n+1) + den r n ≤ den r (n+2) := by
  rw [den_recurrence]
  have e := imul_le_left (ile_trans_af (ile_nonneg_ofNat 1) (den_growth h (n+1)).1) (h (n+1))
  rw [imul_one] at e
  exact iadd_le_iadd_af e (ile_refl_af _)

/-! ## Farey neighbours and best approximation

The gap between a/b and c/d is scaled by bd. Inside a unimodular
interval the two gaps are positive integral coordinates, which forces
the denominator to be at least b+d.
-/

def gap (a b c d : Int) := c*b - a*d

variable {a b c d x y u v : Int}

theorem gap_reverse (a b c d : Int) : gap c d a b = -gap a b c d := by
  exact poly_eq_of_norm (values [a,b,c,d])
    (var 0*var 3-var 2*var 1)
    (-(var 2*var 1-var 0*var 3)) rfl

theorem gap_chain (a b c d x y : Int) :
    gap a b x y*d + gap x y c d*b = gap a b c d*y := by
  exact poly_eq_of_norm (values [a,b,c,d,x,y])
    ((var 4*var 1-var 0*var 5)*var 3+(var 2*var 5-var 4*var 3)*var 1)
    ((var 2*var 1-var 0*var 3)*var 5) rfl

theorem gap_mediant_left (a b c d : Int) : gap a b (a+c) (b+d) = gap a b c d := by
  exact poly_eq_of_norm (values [a,b,c,d])
    ((var 0+var 2)*var 1-var 0*(var 1+var 3))
    (var 2*var 1-var 0*var 3) rfl

theorem gap_mediant_right (a b c d : Int) : gap (a+c) (b+d) c d = gap a b c d := by
  exact poly_eq_of_norm (values [a,b,c,d])
    (var 2*(var 1+var 3)-(var 0+var 2)*var 3)
    (var 2*var 1-var 0*var 3) rfl

theorem farey_mediant (h : b*c-a*d = 1) :
    (a+c)*b-a*(b+d) = 1 ∧ c*(b+d)-(a+c)*d = 1 := by
  rw [imul_comm b c] at h
  exact ⟨(gap_mediant_left a b c d).trans h, (gap_mediant_right a b c d).trans h⟩

theorem gap_shear (a b c d t : Int) : gap a b (c+t*a) (d+t*b) = gap a b c d := by
  exact poly_eq_of_norm (values [a,b,c,d,t])
    ((var 2+var 4*var 0)*var 1-var 0*(var 3+var 4*var 1))
    (var 2*var 1-var 0*var 3) rfl

theorem gap_linear (a b c d u v : Int) :
    gap a b (u*a+v*c) (u*b+v*d) = v * gap a b c d := by
  exact poly_eq_of_norm (values [a,b,c,d,u,v])
    ((var 4*var 0+var 5*var 2)*var 1-var 0*(var 4*var 1+var 5*var 3))
    (var 5*(var 2*var 1-var 0*var 3)) rfl

theorem gap_reciprocals (a b c d : Int) : gap d c b a = gap a b c d := by
  unfold gap
  rw [imul_comm b, imul_comm d]

theorem gap_transform (A : Mat) (a b c d : Int) :
    gap (A.a*a+A.b*b) (A.c*a+A.d*b) (A.a*c+A.b*d) (A.c*c+A.d*d) =
      det A * gap a b c d := by
  exact poly_eq_of_norm (values [A.a,A.b,A.c,A.d,a,b,c,d])
    ((var 0*var 6+var 1*var 7)*(var 2*var 4+var 3*var 5)-(var 0*var 4+var 1*var 5)*(var 2*var 6+var 3*var 7))
    ((var 0*var 3-var 1*var 2)*(var 6*var 5-var 4*var 7)) rfl

theorem word_order (xs : List Int) (a b c d : Int) :
    gap ((word xs).a*a+(word xs).b*b) ((word xs).c*a+(word xs).d*b)
      ((word xs).a*c+(word xs).b*d) ((word xs).c*c+(word xs).d*d) =
      power (-1) xs.length * gap a b c d := by
  rw [gap_transform, word_det]

theorem farey_coordinates (h : gap a b c d = 1) (x y : Int) :
    x = gap x y c d*a + gap a b x y*c ∧ y = gap x y c d*b + gap a b x y*d := by
  constructor
  · calc
      x = gap a b c d*x := by rw [h, ione_mul]
      _ = _ := by
        exact poly_eq_of_norm (values [a,b,c,d,x,y])
          ((var 2*var 1-var 0*var 3)*var 4)
          ((var 2*var 5-var 4*var 3)*var 0+(var 4*var 1-var 0*var 5)*var 2) rfl
  · rw [iadd_comm, gap_chain, h, ione_mul]

theorem farey_error (h : gap a b c d = 1) (x y u v : Int) :
    gap x y u v = gap x y c d * gap a b u v + gap a b x y * gap c d u v := by
  have e := farey_coordinates h x y
  calc
    gap x y u v = gap (gap x y c d*a + gap a b x y*c) (gap x y c d*b + gap a b x y*d) u v :=
      (congrArg (fun t => gap t y u v) e.1).trans (congrArg (fun t => gap _ t u v) e.2)
    _ = _ := by
      generalize gap x y c d = s
      generalize gap a b x y = t
      exact poly_eq_of_norm (values [a,b,c,d,u,v,s,t])
        (var 4*(var 6*var 1+var 7*var 3)-(var 6*var 0+var 7*var 2)*var 5)
        (var 6*(var 4*var 1-var 0*var 5)+var 7*(var 4*var 3-var 2*var 5)) rfl

private theorem one_mul_lower {m n : Int} (hm : 1 ≤ m) (hn : 0 ≤ n) : n ≤ m*n := by
  have e := imul_le_right hn hm
  rw [ione_mul] at e
  exact e

theorem farey_den_minimal (h : gap a b c d = 1) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hl : 0 < gap a b x y) (hr : 0 < gap x y c d) : b+d ≤ y := by
  exact (farey_coordinates h x y).2.symm ▸
    iadd_le_iadd_af (one_mul_lower hr hb) (one_mul_lower hl hd)

theorem farey_num_minimal (h : gap a b c d = 1) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hl : 0 < gap a b x y) (hr : 0 < gap x y c d) : a+c ≤ x := by
  exact (farey_coordinates h x y).1.symm ▸
    iadd_le_iadd_af (one_mul_lower hr ha) (one_mul_lower hl hc)

private theorem dichotomy (t : Int) : t ≤ 0 ∨ 0 < t := by
  cases t with
  | ofNat n =>
    cases n with
    | zero => exact Or.inl (ile_refl_af _)
    | succ k => exact Or.inr ((ilt_iff_exists_succ _ _).2 ⟨k,(izero_add _).symm⟩)
  | negSucc k =>
    apply Or.inl
    exact (izdiff_le_iff_nonneg _ _).2 ⟨k+1, (iadd_neg_left (Int.ofNat (k+1))).symm⟩

theorem farey_bracket (h : gap a b c d = 1) (hb : 0 ≤ b) (hd : 0 ≤ d) (hz : y < b+d) :
    gap a b x y ≤ 0 ∨ gap x y c d ≤ 0 := by
  cases dichotomy (gap a b x y) with
  | inl e => exact Or.inl e
  | inr hl =>
    cases dichotomy (gap x y c d) with
    | inl e => exact Or.inr e
    | inr hr =>
      have e := ile_trans_af hz (farey_den_minimal h hb hd hl hr)
      have f := isub_nonneg_of_le e
      have g : y - (y+1) = -1 := by
        exact poly_eq_of_norm (values [y])
          (var 0-(var 0+1))
          (-1) rfl
      rw [g] at f
      cases (show Int.NonNeg (-1) from f)

theorem convergent_bracket {r : Nat → Int} (h : ∀ i, 1 ≤ r (i+1)) (k : Nat)
    (hz : y < den r (k+k) + den r (k+k+1)) :
    gap (num r (k+k)) (den r (k+k)) x y ≤ 0 ∨ gap x y (num r (k+k+1)) (den r (k+k+1)) ≤ 0 :=
  farey_bracket (even_lower r k) (ile_trans_af (ile_nonneg_ofNat 1) (den_growth h _).1)
    (ile_trans_af (ile_nonneg_ofNat 1) (den_growth h _).1) hz

theorem farey_tight (h : gap a b c d = 1) (hl : gap a b x y = 1) (hr : gap x y c d = 1) :
    x = a+c ∧ y = b+d := by
  have e := farey_coordinates h x y
  rw [hr, hl, ione_mul, ione_mul, ione_mul, ione_mul] at e
  exact e

theorem farey_left_error (h : gap a b c d = 1) (hl : 0 ≤ gap a b u v)
    (hr : 0 ≤ gap u v c d) (hx : gap a b x y ≤ 0) (hy : 1 ≤ gap x y c d) :
    gap a b u v ≤ gap x y u v := by
  rw [farey_error h x y, gap_reverse u v c d, imul_neg, ← ineg_mul]
  have hn := isub_nonneg_of_le hx
  rw [Int.sub_eq_add_neg, izero_add] at hn
  have e := iadd_le_iadd_af (one_mul_lower hy hl) (imul_nonneg_af hn hr)
  rw [iadd_zero] at e
  exact e

theorem farey_right_error (h : gap a b c d = 1) (hl : 0 ≤ gap a b u v)
    (hr : 0 ≤ gap u v c d) (hx : gap x y c d ≤ 0) (hy : 1 ≤ gap a b x y) :
    gap u v c d ≤ gap u v x y := by
  rw [gap_reverse x y u v, farey_error h x y, gap_reverse u v c d, ineg_add, ← ineg_mul,
    imul_neg, ineg_neg]
  have hn := isub_nonneg_of_le hx
  rw [Int.sub_eq_add_neg, izero_add] at hn
  have e := iadd_le_iadd_af (imul_nonneg_af hn hl) (one_mul_lower hy hr)
  rw [izero_add] at e
  exact e

private theorem nonpos_product {m n : Int} (hm : m ≤ 0) (hn : 0 ≤ n) : m*n ≤ 0 := by
  have h := imul_le_right hn hm
  rw [izero_mul] at h
  exact h

theorem farey_positive_coordinate (h : gap a b c d = 1) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hy : 0 < y) : 1 ≤ gap a b x y ∨ 1 ≤ gap x y c d := by
  cases dichotomy (gap a b x y) with
  | inr g => exact Or.inl g
  | inl gl =>
    cases dichotomy (gap x y c d) with
    | inr g => exact Or.inr g
    | inl gr =>
      have t := iadd_le_iadd_af (nonpos_product gr hb) (nonpos_product gl hd)
      rw [← (farey_coordinates h x y).2, iadd_zero] at t
      have z : (1 : Int) ≤ 0 := ile_trans_af hy t
      cases (show Int.NonNeg (-1) from z)

theorem best_bracket (h : gap a b c d = 1) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hl : 0 ≤ gap a b u v) (hr : 0 ≤ gap u v c d) (hy : 0 < y) (hz : y < b+d) :
    gap a b u v ≤ gap x y u v ∨ gap u v c d ≤ gap u v x y := by
  have incompatible {s : Int} (hs : 1 ≤ s) (ht : s ≤ 0) : False := by
    cases (show Int.NonNeg (-1) from ile_trans_af hs ht)
  cases farey_bracket (x := x) h hb hd hz with
  | inl l =>
    cases farey_positive_coordinate (x := x) h hb hd hy with
    | inl g => exact False.elim (incompatible g l)
    | inr g => exact Or.inl (farey_left_error h hl hr l g)
  | inr r =>
    cases farey_positive_coordinate (x := x) h hb hd hy with
    | inl g => exact Or.inr (farey_right_error h hl hr r g)
    | inr g => exact False.elim (incompatible g r)

/-! ## The quadratic order with basis 1, √D

The construction is polynomial in D. It includes the split and ramified
cases and uses no operation on irrational numbers.
-/

structure Quad where
  re : Int
  rad : Int

def basis (D : Int) (p : Quad) : Mat := ⟨p.re, D*p.rad, p.rad, p.re⟩
def conjQ (p : Quad) : Quad := ⟨p.re, -p.rad⟩
def norm (D : Int) (p : Quad) := p.re*p.re - D*(p.rad*p.rad)
def compose (D : Int) (p q : Quad) : Quad :=
  ⟨p.re*q.re+D*(p.rad*q.rad), p.re*q.rad+p.rad*q.re⟩
def qpow (D : Int) (p : Quad) : Nat → Quad
  | 0 => ⟨1,0⟩
  | n+1 => compose D (qpow D p n) p

variable (D : Int)

theorem basis_det (p : Quad) : det (basis D p) = norm D p := by
  change p.re*p.re - D*p.rad*p.rad = _
  rw [imul_assoc]; rfl

theorem basis_injective {p q : Quad} (h : basis D p = basis D q) : p = q := by
  cases p; cases q
  have a := congrArg Mat.a h
  have b := congrArg Mat.c h
  dsimp only [basis] at a b
  cases a; cases b; rfl

theorem basis_adjugate (p : Quad) : basis D (conjQ p) = adj (basis D p) := by
  unfold basis conjQ adj
  rw [imul_neg]

theorem basis_compose (p q : Quad) : basis D (compose D p q) = times (basis D p) (basis D q) := by
  apply mat_ext
  · exact congrArg (p.re*q.re + ·) (imul_assoc D p.rad q.rad).symm
  · exact poly_eq_of_norm (values [D,p.re,p.rad,q.re,q.rad])
      (var 0*(var 1*var 4+var 2*var 3))
      (var 1*(var 0*var 4)+var 0*var 2*var 3) rfl
  · exact iadd_comm _ _
  · exact poly_eq_of_norm (values [D,p.re,p.rad,q.re,q.rad])
      (var 1*var 3+var 0*(var 2*var 4))
      (var 2*(var 0*var 4)+var 1*var 3) rfl

theorem norm_product (p q : Quad) : norm D (compose D p q) = norm D p * norm D q := by
  rw [← basis_det, basis_compose, det_times, basis_det, basis_det]

theorem brahmagupta_fibonacci (x y u v : Int) :
    (x*x-D*(y*y))*(u*u-D*(v*v)) =
      (x*u+D*(y*v))*(x*u+D*(y*v)) - D*((x*v+y*u)*(x*v+y*u)) :=
  (norm_product D ⟨x,y⟩ ⟨u,v⟩).symm

theorem sum_of_two_squares (x y u v : Int) :
    (x*x+y*y)*(u*u+v*v) = (x*u-y*v)*(x*u-y*v)+(x*v+y*u)*(x*v+y*u) := by
  have h := brahmagupta_fibonacci (-1) x y u v
  repeat rw [ineg_mul, ione_mul] at h
  repeat rw [Int.sub_eq_add_neg, ineg_neg] at h
  exact h

theorem compose_assoc (p q r : Quad) :
    compose D (compose D p q) r = compose D p (compose D q r) := by
  apply basis_injective D
  rw [basis_compose, basis_compose, times_assoc, basis_compose, basis_compose]

theorem compose_comm (p q : Quad) : compose D p q = compose D q p := by
  unfold compose
  rw [imul_comm p.re, imul_comm p.rad, imul_comm p.re, imul_comm p.rad,
    iadd_comm (q.rad*p.re)]

theorem compose_scalar (p : Quad) (t : Int) :
    compose D p ⟨t,0⟩ = ⟨p.re*t,p.rad*t⟩ := by
  change Quad.mk (p.re*t + D*(p.rad*0)) (p.re*0 + p.rad*t) = _
  rw [imul_zero, imul_zero, imul_zero, iadd_zero, izero_add]

theorem compose_identity (p : Quad) : compose D ⟨1,0⟩ p = p := by
  rw [compose_comm, compose_scalar, imul_one, imul_one]

theorem compose_radical (p : Quad) : compose D p ⟨0,1⟩ = ⟨D*p.rad,p.re⟩ := by
  change Quad.mk (p.re*0 + D*(p.rad*1)) (p.re*1 + p.rad*0) = _
  rw [imul_zero, imul_one, imul_one, imul_zero, izero_add, iadd_zero]

theorem conj_product (p q : Quad) :
    conjQ (compose D p q) = compose D (conjQ p) (conjQ q) := by
  unfold conjQ compose
  rw [ineg_mul, imul_neg p.rad, ineg_neg, ineg_add, imul_neg, ineg_mul]

theorem norm_conj (p : Quad) : norm D (conjQ p) = norm D p := by
  rw [← basis_det, basis_adjugate, adj_det, basis_det]

theorem compose_conj (p : Quad) : compose D p (conjQ p) = ⟨norm D p,0⟩ := by
  unfold conjQ compose
  rw [imul_neg, imul_neg, imul_neg, imul_comm p.rad p.re, iadd_neg_left]
  rfl

theorem pell_inverse {p : Quad} (h : norm D p = 1) : compose D p (conjQ p) = ⟨1,0⟩ := by
  rw [compose_conj, h]

theorem pell_ratio (p : Quad) {q : Quad} (h : norm D q = 1) :
    compose D (compose D p (conjQ q)) q = p := by
  rw [compose_assoc, compose_comm D (conjQ q), pell_inverse D h, compose_comm, compose_identity]

theorem compose_cancel {p q r : Quad} (h : norm D r ≠ 0)
    (e : compose D p r = compose D q r) : p = q := by
  have t := congrArg (fun t => compose D (conjQ r) t) e
  rw [compose_comm D p r, compose_comm D q r, ← compose_assoc, ← compose_assoc,
    compose_comm D (conjQ r), compose_conj, compose_comm, compose_scalar,
    compose_comm, compose_scalar] at t
  have u := congrArg Quad.re t
  have v := congrArg Quad.rad t
  dsimp only at u v
  rw [imul_comm, imul_comm q.re] at u
  rw [imul_comm, imul_comm q.rad] at v
  have a := imul_cancel_ne_zero_af h u
  have b := imul_cancel_ne_zero_af h v
  cases p; cases q; cases a; cases b; rfl

theorem pell_gl {p : Quad} (h : norm D p * norm D p = 1) : GL (basis D p) := by
  unfold GL
  rw [basis_det, h]

theorem pell_square (x y : Int) :
    compose D ⟨x,y⟩ ⟨x,y⟩ = ⟨x*x+D*(y*y),2*x*y⟩ := by
  change Quad.mk (x*x+D*(y*y)) (x*y+y*x) = _
  rw [imul_comm y x, itwo_mul, iadd_mul]

theorem negative_to_positive (h : x*x - D*(y*y) = -1) :
    (x*x+D*(y*y))*(x*x+D*(y*y)) - D*((2*x*y)*(2*x*y)) = 1 := by
  have hp : norm D ⟨x,y⟩ = -1 := h
  have e := norm_product D ⟨x,y⟩ ⟨x,y⟩
  rw [hp, pell_square] at e
  exact e

theorem pell_double_real (p : Quad) :
    (compose D p p).re = 2*(p.re*p.re)-norm D p := by
  exact poly_eq_of_norm (values [D,p.re,p.rad])
    (var 1*var 1+var 0*(var 2*var 2))
    (2*(var 1*var 1)-(var 1*var 1-var 0*(var 2*var 2))) rfl

theorem pell_double_radical (p : Quad) :
    (compose D p p).re = norm D p+2*D*(p.rad*p.rad) := by
  exact poly_eq_of_norm (values [D,p.re,p.rad])
    (var 1*var 1+var 0*(var 2*var 2))
    (var 1*var 1-var 0*(var 2*var 2)+2*var 0*(var 2*var 2)) rfl

theorem pell_positive_product {p q : Quad} (hp : norm D p = 1) (hq : norm D q = 1) :
    norm D (compose D p q) = 1 := by
  rw [norm_product, hp, hq]; rfl

theorem pell_negative_product {p q : Quad} (hp : norm D p = -1) (hq : norm D q = -1) :
    norm D (compose D p q) = 1 := by
  rw [norm_product, hp, hq]; rfl

theorem pell_mixed_product {p q : Quad} (hp : norm D p = 1) (hq : norm D q = -1) :
    norm D (compose D p q) = -1 := by
  rw [norm_product, hp, hq]; rfl

theorem norm_power (p : Quad) (n : Nat) : norm D (qpow D p n) = power (norm D p) n := by
  induction n with
  | zero =>
    change 1 - D*0 = _
    rw [imul_zero]; rfl
  | succ n ih =>
    change norm D (compose D (qpow D p n) p) = _
    rw [norm_product, ih]; rfl

theorem pell_orbit {p : Quad} (h : norm D p = 1) (n : Nat) : norm D (qpow D p n) = 1 := by
  rw [norm_power, h, power_unit]

theorem negative_even {p : Quad} (h : norm D p = -1) (n : Nat) :
    norm D (qpow D p (n+n)) = 1 := by
  rw [norm_power, h, sign_even]

theorem negative_odd {p : Quad} (h : norm D p = -1) (n : Nat) :
    norm D (qpow D p (n+n+1)) = -1 := by
  rw [norm_power, h, sign_odd]

theorem qpow_add (p : Quad) (m n : Nat) :
    qpow D p (m+n) = compose D (qpow D p m) (qpow D p n) := by
  induction n with
  | zero => exact ((compose_comm _ _ _).trans (compose_identity D _)).symm
  | succ n ih =>
    change compose D (qpow D p (m+n)) p = _
    rw [ih, compose_assoc]; rfl

theorem qpow_product (p q : Quad) (n : Nat) :
    qpow D (compose D p q) n = compose D (qpow D p n) (qpow D q n) := by
  induction n with
  | zero => exact (compose_identity D _).symm
  | succ n ih =>
    change compose D (qpow D (compose D p q) n) (compose D p q) =
      compose D (compose D (qpow D p n) p) (compose D (qpow D q n) q)
    rw [ih, compose_assoc, ← compose_assoc D (qpow D q n), compose_comm D (qpow D q n) p,
      compose_assoc, compose_assoc]

theorem qpow_conj (p : Quad) (n : Nat) : conjQ (qpow D p n) = qpow D (conjQ p) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change conjQ (compose D (qpow D p n) p) = _
    rw [conj_product, ih]; rfl

theorem pell_difference (p : Quad) (m n : Nat) :
    compose D (qpow D p (m+n)) (conjQ (qpow D p n)) =
      ⟨(qpow D p m).re * power (norm D p) n, (qpow D p m).rad * power (norm D p) n⟩ := by
  rw [qpow_add, compose_assoc, compose_conj, norm_power, compose_scalar]

theorem pell_cassini (p : Quad) (n : Nat) :
    (qpow D p (n+1)).rad * (qpow D p n).re -
      (qpow D p (n+1)).re * (qpow D p n).rad = p.rad * power (norm D p) n := by
  have h := pell_difference D p 1 n
  rw [Nat.add_comm 1 n, show qpow D p 1 = p from compose_identity D p] at h
  have e := congrArg Quad.rad h
  dsimp only [compose, conjQ] at e
  rw [imul_neg, iadd_comm] at e
  exact e

theorem pell_recurrence_re (p : Quad) (n : Nat) :
    (qpow D p (n+2)).re = 2*p.re*(qpow D p (n+1)).re - norm D p*(qpow D p n).re := by
  change (compose D (compose D (qpow D p n) p) p).re =
    2*p.re*(compose D (qpow D p n) p).re - norm D p*(qpow D p n).re
  generalize qpow D p n = q
  exact poly_eq_of_norm (values [D,p.re,p.rad,q.re,q.rad])
    ((var 3*var 1+var 0*(var 4*var 2))*var 1+var 0*((var 3*var 2+var 4*var 1)*var 2))
    (2*var 1*(var 3*var 1+var 0*(var 4*var 2))-(var 1*var 1-var 0*(var 2*var 2))*var 3) rfl

theorem pell_recurrence_rad (p : Quad) (n : Nat) :
    (qpow D p (n+2)).rad = 2*p.re*(qpow D p (n+1)).rad - norm D p*(qpow D p n).rad := by
  change (compose D (compose D (qpow D p n) p) p).rad =
    2*p.re*(compose D (qpow D p n) p).rad - norm D p*(qpow D p n).rad
  generalize qpow D p n = q
  exact poly_eq_of_norm (values [D,p.re,p.rad,q.re,q.rad])
    ((var 3*var 1+var 0*(var 4*var 2))*var 2+(var 3*var 2+var 4*var 1)*var 1)
    (2*var 1*(var 3*var 2+var 4*var 1)-(var 1*var 1-var 0*(var 2*var 2))*var 4) rfl

/-! ## Eisenstein's rectangle

`tally m f` sums f from 1 through m. A boundary point belongs to both
weak half-planes. We exclude such points first by a local hypothesis,
then by a Bézout certificate. A finite count implements the floor and
`floor_bounds` certifies the Euclidean inequalities.
-/

def tally : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => tally n f + f (n+1)

theorem tally_congr (n : Nat) {f g : Nat → Nat}
    (h : ∀ i, 0 < i → i ≤ n → f i = g i) : tally n f = tally n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change tally n f + f (n+1) = tally n g + g (n+1)
    rw [ih (fun i hi hi' => h i hi (Nat.le_trans hi' (Nat.le_succ _))),
      h _ (Nat.succ_pos _) (Nat.le_refl _)]

theorem tally_add (n : Nat) (f g : Nat → Nat) :
    tally n (fun i => f i + g i) = tally n f + tally n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change tally n (fun i => f i + g i) + (f (n+1) + g (n+1)) =
      (tally n f + f (n+1)) + (tally n g + g (n+1))
    rw [ih, nat_four_swap]

theorem tally_const (n c : Nat) : tally n (fun _ => c) = c*n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· + c) ih

theorem tally_empty (n : Nat) : tally n (fun _ => 0) = 0 :=
  (tally_const n 0).trans (Nat.zero_mul _)

theorem tally_exchange (m n : Nat) (f : Nat → Nat → Nat) :
    tally m (fun i => tally n (f i)) = tally n (fun j => tally m (fun i => f i j)) := by
  induction m with
  | zero => exact (tally_empty _).symm
  | succ m ih =>
    change tally m (fun i => tally n (f i)) + tally n (f (m+1)) =
      tally n (fun j => tally m (fun i => f i j) + f (m+1) j)
    rw [ih, tally_add]

def strip (p t n : Nat) := tally n (fun j => if p*j ≤ t then 1 else 0)
def floorQ (p t : Nat) := strip p t t

theorem strip_full {p t n : Nat} (h : p*n ≤ t) : strip p t n = n := by
  unfold strip
  calc
    _ = tally n (fun _ => 1) :=
      tally_congr n (fun i _ e => ite_eq_left (Nat.le_trans (Nat.mul_le_mul_left p e) h))
    _ = n := (tally_const _ _).trans (Nat.one_mul _)

theorem strip_bounds {p t n : Nat} (h : t < p*(n+1)) :
    p*strip p t n ≤ t ∧ t < p*(strip p t n + 1) := by
  induction n with
  | zero => exact ⟨Nat.zero_le _,h⟩
  | succ n ih =>
    cases Nat.lt_or_ge t (p*(n+1)) with
    | inl hlt =>
      have e : strip p t (n+1) = strip p t n := by
        change strip p t n + (if p*(n+1) ≤ t then 1 else 0) = _
        rw [ite_eq_right (Nat.not_le_of_gt hlt), Nat.add_zero]
      rw [e]
      exact ih hlt
    | inr hge =>
      rw [strip_full hge]
      exact ⟨hge,h⟩

theorem floor_bounds {p : Nat} (hp : 0 < p) (t : Nat) :
    p*floorQ p t ≤ t ∧ t < p*(floorQ p t + 1) := by
  apply strip_bounds
  have h := Nat.mul_le_mul_right (t+1) hp
  rw [Nat.one_mul] at h
  exact h

theorem floor_unique {p t k : Nat} (hp : 0 < p) (hl : p*k ≤ t) (hr : t < p*(k+1)) :
    floorQ p t = k := by
  have h := floor_bounds hp t
  apply Nat.le_antisymm
  · apply Nat.le_of_not_lt
    intro hg
    exact Nat.not_le_of_gt hr (Nat.le_trans (Nat.mul_le_mul_left p hg) h.1)
  · apply Nat.le_of_not_lt
    intro hg
    exact Nat.not_le_of_gt h.2 (Nat.le_trans (Nat.mul_le_mul_left p hg) hl)

theorem strip_complete {p t n : Nat} (hp : 0 < p) (h : t < p*(n+1)) : strip p t n = floorQ p t :=
  (floor_unique hp (strip_bounds h).1 (strip_bounds h).2).symm

theorem floor_translate {p : Nat} (hp : 0 < p) (t k : Nat) :
    floorQ p (t+p*k) = floorQ p t + k := by
  have h := floor_bounds hp t
  apply floor_unique hp
  · rw [Nat.mul_add]
    exact Nat.add_le_add_right h.1 _
  · rw [Nat.add_assoc, Nat.add_comm k 1, ← Nat.add_assoc, Nat.mul_add p (floorQ p t + 1)]
    exact Nat.add_lt_add_right h.2 _

def oddSide (m : Nat) := m+m+1
def below (m n : Nat) :=
  tally m (fun i => strip (oddSide m) (oddSide n*i) n)
def eisensteinSum (m n : Nat) :=
  tally m (fun i => floorQ (oddSide m) (oddSide n*i))
def noTie (m n : Nat) := ∀ i j, 0 < i → i ≤ m → 0 < j → j ≤ n →
  oddSide m*j ≠ oddSide n*i

theorem odd_rectangle_bound {i m : Nat} (hi : i ≤ m) (n : Nat) :
    oddSide n*i < oddSide m*(n+1) := by
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (oddSide n) hi)
  unfold oddSide
  rw [Nat.mul_comm (n+n+1), Nat.mul_add m (n+n), Nat.mul_add m n,
    Nat.mul_one, Nat.mul_succ (m+m+1), Nat.mul_comm (m+m+1), Nat.mul_add n (m+m),
    Nat.mul_add n m, Nat.mul_one, Nat.mul_comm n m, Nat.add_assoc (m*n+m*n)]
  exact Nat.add_lt_add_left
    (Nat.lt_of_lt_of_le (Nat.succ_le_succ (Nat.le_add_right m m)) (Nat.le_add_left _ _)) _

theorem eisenstein_rows (m n : Nat) : below m n = eisensteinSum m n :=
  tally_congr m (fun i _ hi => strip_complete (Nat.succ_pos _) (odd_rectangle_bound (i := i) hi n))

theorem noTie_swap {m n : Nat} (h : noTie m n) : noTie n m :=
  fun i j hi hm hj hn e => h j i hj hn hi hm e.symm

theorem complementary_indicators {s t : Nat} (h : s ≠ t) :
    (if s ≤ t then 1 else 0) + (if t ≤ s then 1 else 0) = 1 := by
  cases Nat.lt_or_gt_of_ne h with
  | inl l => rw [ite_eq_left (Nat.le_of_lt l), ite_eq_right (Nat.not_le_of_gt l)]
  | inr r => rw [ite_eq_right (Nat.not_le_of_gt r), ite_eq_left (Nat.le_of_lt r)]

theorem lattice_reciprocity {m n : Nat} (h : noTie m n) : below m n + below n m = m*n := by
  unfold below strip
  rw [tally_exchange n m (fun j i => if oddSide n*i ≤ oddSide m*j then 1 else 0), ← tally_add]
  calc
    _ = tally m (fun _ => n) := by
      apply tally_congr
      intro i hi hi'
      rw [← tally_add]
      calc
        _ = tally n (fun _ => 1) :=
          tally_congr n (fun j hj hj' => complementary_indicators (h i j hi hi' hj hj'))
        _ = n := (tally_const _ _).trans (Nat.one_mul _)
    _ = m*n := (tally_const _ _).trans (Nat.mul_comm _ _)

theorem eisenstein_reciprocity {m n : Nat} (h : noTie m n) :
    eisensteinSum m n + eisensteinSum n m = m*n := by
  rw [← eisenstein_rows, ← eisenstein_rows, lattice_reciprocity h]

def Bezout (s t : Int) := ∃ r w : Int, r*s+w*t = 1

theorem bezout_cancel {s t : Int} (h : Bezout s t) (e : s ∣ t*x) : s ∣ x := by
  rcases h with ⟨r,w,h⟩
  rcases e with ⟨k,hk⟩
  refine ⟨r*x+w*k, ?_⟩
  calc
    x = (r*s+w*t)*x := by rw [h, ione_mul]
    _ = r*s*x+w*(t*x) := by rw [iadd_mul, imul_assoc w]
    _ = _ := by
      rw [hk]
      exact poly_eq_of_norm (values [r,s,w,k,x])
        (var 0*var 1*var 4+var 2*(var 1*var 3))
        (var 1*(var 0*var 4+var 2*var 3)) rfl

theorem small_not_divisible {s t : Nat} (h : 0 < t) (hs : t < s) :
    ¬ Int.ofNat s ∣ Int.ofNat t := by
  rintro ⟨k,hk⟩
  have hp : 0 < Int.ofNat t := by
    cases t with
    | zero => exact False.elim (Nat.lt_irrefl _ h)
    | succ t => exact (ilt_iff_exists_succ _ _).2 ⟨t,(izero_add _).symm⟩
  cases dichotomy k with
  | inl e =>
    rw [hk, imul_comm] at hp
    have z : (1 : Int) ≤ 0 := ile_trans_af hp (nonpos_product e (ile_nonneg_ofNat s))
    cases (show Int.NonNeg (-1) from z)
  | inr e =>
    cases k with
    | ofNat m =>
      have hm : 0 < m := by
        cases m with
        | zero => cases (show Int.NonNeg (-1) from e)
        | succ m => exact Nat.succ_pos _
      have b := Nat.mul_le_mul_left s hm
      rw [Nat.mul_one, ← show t = s*m from Int.ofNat.inj hk] at b
      exact Nat.not_le_of_gt hs b
    | negSucc m =>
      have z := (ilt_iff_exists_succ _ _).1 e
      rcases z with ⟨j,hj⟩
      rw [izero_add] at hj
      cases hj

theorem bezout_mediant {s t : Int} (h : Bezout s t) : Bezout (s+t) t := by
  rcases h with ⟨u,v,h⟩
  refine ⟨u,v-u,?_⟩
  calc
    _ = u*s+v*t := by
      exact poly_eq_of_norm (values [s,t,u,v])
        (var 2*(var 0+var 1)+(var 3-var 2)*var 1)
        (var 2*var 0+var 3*var 1) rfl
    _ = _ := h

theorem primitive_ray {s t : Int} (h : Bezout s t) (e : s*y = t*x) : s+t ∣ x+y := by
  apply bezout_cancel (bezout_mediant h)
  refine ⟨y,?_⟩
  rw [imul_add, iadd_mul, e]

theorem coprime_noTie {m n : Nat}
    (h : Bezout (Int.ofNat (oddSide m)) (Int.ofNat (oddSide n))) : noTie m n := by
  intro i j hi hm hj hn he
  have e := primitive_ray (x := Int.ofNat i) (y := Int.ofNat j) h (congrArg Int.ofNat he)
  have hpos : 0 < i+j := Nat.le_trans (Nat.le_succ 1) (Nat.add_le_add hi hj)
  have hmn : m+n < oddSide m+oddSide n :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.lt_succ_of_le (Nat.le_add_right m m)) n)
      (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right n n) (Nat.le_succ _)) _)
  have hlt := Nat.lt_of_le_of_lt (Nat.add_le_add hm hn) hmn
  exact small_not_divisible hpos hlt e

theorem eisenstein_coprime {m n : Nat}
    (h : Bezout (Int.ofNat (oddSide m)) (Int.ofNat (oddSide n))) :
    tally m (fun i => floorQ (m+m+1) ((n+n+1)*i)) +
      tally n (fun j => floorQ (n+n+1) ((m+m+1)*j)) = m*n :=
  eisenstein_reciprocity (coprime_noTie h)

def eisensteinSign (m n : Nat) := power (-1) (eisensteinSum m n)

theorem eisenstein_sign_unit (m n : Nat) : eisensteinSign m n * eisensteinSign m n = 1 :=
  sign_is_unit _

theorem eisenstein_sign_reciprocity {m n : Nat}
    (h : Bezout (Int.ofNat (oddSide m)) (Int.ofNat (oddSide n))) :
    eisensteinSign m n * eisensteinSign n m = power (-1) (m*n) := by
  unfold eisensteinSign
  rw [← power_add, eisenstein_reciprocity (coprime_noTie h)]

/-! ## Divisibility and factor extraction

A greatest common divisor is given by two divisibility witnesses and
one integer linear combination. Subtractive Euclid constructs all three.
A proper factor d of n is expressed by d ∣ n, d ∤ 1 and n ∤ d,
independently of signs.
-/

theorem divides_sum (ha : a ∣ x) (hb : a ∣ y) : a ∣ x+y := by
  rcases ha with ⟨m,hm⟩
  rcases hb with ⟨n,hn⟩
  exact ⟨m+n, by rw [hm, hn, imul_add]⟩

theorem divides_diff (ha : a ∣ x) (hb : a ∣ y) : a ∣ x-y := by
  rcases ha with ⟨m,hm⟩
  rcases hb with ⟨n,hn⟩
  exact ⟨m-n, by rw [hm, hn, imul_sub]⟩

theorem divides_scale (h : a ∣ x) (k : Int) : a ∣ k*x := by
  rcases h with ⟨m,hm⟩
  exact ⟨k*m, by rw [hm, ← imul_assoc, imul_comm k a, imul_assoc]⟩

theorem divides_trans (h : a ∣ b) (e : b ∣ c) : a ∣ c := by
  rcases h with ⟨m,hm⟩
  rcases e with ⟨n,hn⟩
  exact ⟨m*n, by rw [hn, hm, imul_assoc]⟩

def gcdCert (a b d : Int) := d ∣ a ∧ d ∣ b ∧ ∃ u v : Int, u*a + v*b = d

theorem gcd_greatest (h : gcdCert a b d) (ha : c ∣ a) (hb : c ∣ b) : c ∣ d := by
  rcases h.2.2 with ⟨u,v,e⟩
  rw [← e]
  exact divides_sum (divides_scale ha u) (divides_scale hb v)

theorem gcd_swap (h : gcdCert a b d) : gcdCert b a d := by
  rcases h with ⟨ha,hb,u,v,e⟩
  exact ⟨hb,ha,v,u,(iadd_comm _ _).trans e⟩

theorem gcd_negate (h : gcdCert a b d) : gcdCert (-a) b d := by
  rcases h with ⟨⟨m,hm⟩,hb,u,v,e⟩
  exact ⟨⟨-m, by rw [hm, imul_neg]⟩,hb,-u,v,by rw [ineg_mul, imul_neg, ineg_neg, e]⟩

theorem gcd_shear (h : gcdCert a b d) (q : Int) : gcdCert (a+q*b) b d := by
  rcases h with ⟨ha,hb,u,v,e⟩
  refine ⟨divides_sum ha (divides_scale hb q),hb,u,v-u*q,?_⟩
  calc
    _ = u*a+v*b := by
      exact poly_eq_of_norm (values [a,b,u,v,q])
        (var 2*(var 0+var 4*var 1)+(var 3-var 2*var 4)*var 1)
        (var 2*var 0+var 3*var 1) rfl
    _ = d := e

theorem gcd_column (h : gcdCert a b d) : gcdCert (a+b) b d := by
  have e := gcd_shear h 1
  rw [ione_mul] at e
  exact e

theorem gcd_zero (a : Int) : gcdCert a 0 a := by
  exact ⟨⟨1,(imul_one a).symm⟩,⟨0,(imul_zero _).symm⟩,1,0,by rw [ione_mul, imul_zero, iadd_zero]⟩

private theorem nat_offset {m n : Nat} (h : m ≤ n) : ∃ k, n = m+k := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | step _ ih =>
    rcases ih with ⟨k,rfl⟩
    exact ⟨k+1,rfl⟩

private theorem euclid_sum (s : Nat) :
    ∀ m n : Nat, m+n = s → ∃ d, gcdCert (Int.ofNat m) (Int.ofNat n) d := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro m n e
    subst s
    cases m with
    | zero => exact ⟨_,gcd_swap (gcd_zero _)⟩
    | succ m =>
      cases n with
      | zero => exact ⟨_,gcd_zero _⟩
      | succ n =>
        cases Nat.le_total (m+1) (n+1) with
        | inl h =>
          rcases nat_offset h with ⟨k,hk⟩
          have lt : n+1 < m+1+(n+1) := Nat.lt_add_of_pos_left (Nat.succ_pos _)
          rcases ih (n+1) lt k (m+1) ((Nat.add_comm _ _).trans hk.symm) with ⟨d,hd⟩
          rw [hk, Nat.add_comm (m+1) k]
          exact ⟨d,gcd_swap (gcd_column hd)⟩
        | inr h =>
          rcases nat_offset h with ⟨k,hk⟩
          have lt : m+1 < m+1+(n+1) := Nat.lt_add_of_pos_right (Nat.succ_pos _)
          rcases ih (m+1) lt k (n+1) ((Nat.add_comm _ _).trans hk.symm) with ⟨d,hd⟩
          rw [hk, Nat.add_comm (n+1) k]
          exact ⟨d,gcd_column hd⟩

theorem euclid_certificate (a b : Int) : ∃ d, gcdCert a b d := by
  have right (m : Nat) (y : Int) : ∃ d, gcdCert (Int.ofNat m) y d := by
    cases y with
    | ofNat n => exact euclid_sum _ _ _ rfl
    | negSucc n =>
      rcases euclid_sum _ m (n+1) rfl with ⟨d,h⟩
      exact ⟨d,gcd_swap (gcd_negate (gcd_swap h))⟩
  cases a with
  | ofNat m => exact right m b
  | negSucc m =>
    rcases right (m+1) b with ⟨d,h⟩
    exact ⟨d,gcd_negate h⟩

theorem gcd_unit_bezout (h : gcdCert a b d) (hu : d ∣ 1) : Bezout a b := by
  rcases h.2.2 with ⟨u,v,e⟩
  rcases hu with ⟨k,hk⟩
  refine ⟨k*u,k*v,?_⟩
  rw [imul_assoc, imul_assoc, ← imul_add, e, imul_comm, ← hk]

theorem bezout_gcd_unit (h : Bezout a b) (ha : d ∣ a) (hb : d ∣ b) : d ∣ 1 := by
  rcases h with ⟨u,v,e⟩
  rw [← e]
  exact divides_sum (divides_scale ha u) (divides_scale hb v)

theorem convergent_coprime (r : Nat → Int) (n : Nat) : Bezout (num r n) (den r n) := by
  let s := power (-1) n
  refine ⟨-(s*den r (n+1)),s*num r (n+1),?_⟩
  calc
    _ = s*(num r (n+1)*den r n - num r n*den r (n+1)) := by
      generalize num r n = a
      generalize den r n = b
      generalize num r (n+1) = c
      generalize den r (n+1) = d
      exact poly_eq_of_norm (values [s,a,b,c,d])
        (-(var 0*var 4)*var 1+var 0*var 3*var 2)
        (var 0*(var 3*var 2-var 1*var 4)) rfl
    _ = 1 := by rw [adjacent_det]; exact sign_is_unit n

theorem mediant_coprime (h : gap a b c d = 1) : Bezout (a+c) (b+d) := by
  refine ⟨b,-a,?_⟩
  rw [imul_comm b, ineg_mul]
  exact (gap_mediant_left a b c d).trans h

theorem pell_coprime (h : x*x-D*(y*y) = 1) : Bezout x y := by
  refine ⟨x,-(D*y),?_⟩
  rw [ineg_mul, imul_assoc]
  exact h

def ProperFactor (n d : Int) := d ∣ n ∧ ¬d ∣ 1 ∧ ¬n ∣ d

theorem factor_product {n : Int} (h : n ∣ x*y) (hx : ¬ n ∣ x) (hy : ¬ n ∣ y) :
    ∃ d, ProperFactor n d ∧ gcdCert n x d := by
  rcases euclid_certificate n x with ⟨d,g⟩
  exact ⟨d,⟨g.1,fun hu => hy (bezout_cancel (gcd_unit_bezout g hu) h),
    fun hn => hx (divides_trans hn g.2.1)⟩,g⟩

/-! ## Euler–Jacobi and repeated squaring

Test residues use exact integer multiples. The Euler–Jacobi step needs
only the square of a sign. Nontrivial square roots of unity supply two
proper gcd certificates, even for a modulus with repeated prime factors.
-/

def congruent (n x y : Int) := n ∣ x-y
def eulerJacobi (n a s : Int) (k : Nat) := congruent n (power a k) s
def squareChain (x : Int) : Nat → Int
  | 0 => x
  | k+1 => squareChain x k * squareChain x k

variable {n s t : Int}

theorem congruent_symm (h : congruent n x y) : congruent n y x := by
  rcases h with ⟨k,hk⟩
  refine ⟨-k,?_⟩
  rw [imul_neg, ← hk]
  exact poly_eq_of_norm (values [x,y])
    (var 1-var 0)
    (-(var 0-var 1)) rfl

theorem congruent_trans (h : congruent n x y) (e : congruent n y a) : congruent n x a := by
  have g := divides_sum h e
  have p : x-y+(y-a) = x-a := by
    exact poly_eq_of_norm (values [x,y,a])
      (var 0-var 1+(var 1-var 2))
      (var 0-var 2) rfl
  rw [p] at g
  exact g

theorem congruent_product (h : congruent n x y) (e : congruent n a b) :
    congruent n (x*a) (y*b) := by
  have g := divides_sum (divides_scale h a) (divides_scale e y)
  have p : a*(x-y)+y*(a-b) = x*a-y*b := by
    exact poly_eq_of_norm (values [a,b,x,y])
      (var 0*(var 2-var 3)+var 3*(var 0-var 1))
      (var 2*var 0-var 3*var 1) rfl
  rw [p] at g
  exact g

theorem congruent_power (h : congruent n x y) (k : Nat) :
    congruent n (power x k) (power y k) := by
  induction k with
  | zero => exact ⟨0,(imul_zero n).symm⟩
  | succ k ih => exact congruent_product ih h

theorem euler_jacobi_product {k : Nat} (ha : eulerJacobi n a s k) (hb : eulerJacobi n b t k) :
    eulerJacobi n (a*b) (s*t) k := by
  unfold eulerJacobi
  rw [power_multi]
  exact congruent_product ha hb

theorem solovay_strassen_fermat {k : Nat} (h : eulerJacobi n a s k) (hs : s*s = 1) :
    congruent n (power a (k+k)) 1 := by
  rw [power_add, ← hs]
  exact congruent_product h h

theorem odd_euler_fermat {m k : Nat}
    (h : eulerJacobi (Int.ofNat (oddSide m)) a (eisensteinSign m k) m) :
    congruent (Int.ofNat (oddSide m)) (power a (m+m)) 1 :=
  solovay_strassen_fermat h (eisenstein_sign_unit _ _)

theorem fermat_witness {k : Nat} (h : ¬ congruent n (power a (k+k)) 1) (hs : s*s = 1) :
    ¬ eulerJacobi n a s k :=
  fun e => h (solovay_strassen_fermat e hs)

theorem square_difference (x y : Int) : x*x-y*y = (x-y)*(x+y) := by
  exact poly_eq_of_norm (values [x,y])
    (var 0*var 0-var 1*var 1)
    ((var 0-var 1)*(var 0+var 1)) rfl

theorem congruent_squares (n x y : Int) :
    congruent n (x*x) (y*y) ↔ n ∣ (x-y)*(x+y) := by
  unfold congruent
  rw [square_difference]

theorem square_root_factor (h : congruent n (x*x) 1) : n ∣ (x-1)*(x+1) :=
  (congruent_squares n x 1).1 h

theorem square_root_split (h : congruent n (x*x) 1) (hp : ¬ congruent n x 1)
    (hm : ¬ congruent n x (-1)) :
    ∃ d, ProperFactor n d ∧ gcdCert n (x-1) d :=
  factor_product (square_root_factor h) hp hm

theorem square_root_complement (h : congruent n (x*x) 1) (hp : ¬ congruent n x 1)
    (hm : ¬ congruent n x (-1)) :
    ∃ d, ProperFactor n d ∧ gcdCert n (x+1) d := by
  have e := square_root_factor h
  rw [imul_comm] at e
  exact factor_product e hm hp

theorem common_factor_two (hp : d ∣ x-1) (hm : d ∣ x+1) : d ∣ 2 := by
  have h := divides_diff hm hp
  have e : x+1-(x-1) = 2 := by
    exact poly_eq_of_norm (values [x])
      (var 0+1-(var 0-1))
      (2) rfl
  rw [e] at h
  exact h

theorem odd_split_coprime (hn : Bezout n 2) (hd : d ∣ n) (hp : d ∣ x-1) (hm : d ∣ x+1) :
    d ∣ 1 := bezout_gcd_unit hn hd (common_factor_two hp hm)

theorem fermat_factor {k : Nat} (h : congruent n (power a (k+k)) 1) :
    n ∣ (power a k-1)*(power a k+1) := by
  rw [power_add] at h
  exact square_root_factor h

theorem chain_exponent (a : Int) (m r : Nat) :
    squareChain (power a m) r = power a (m * 2^r) := by
  induction r with
  | zero => rw [Nat.pow_zero, Nat.mul_one]; rfl
  | succ r ih =>
    change squareChain (power a m) r * squareChain (power a m) r = _
    rw [ih, ← power_add, Nat.pow_succ, Nat.mul_succ (2^r) 1, Nat.mul_one, Nat.mul_add]

theorem chain_compose (x : Int) (r k : Nat) :
    squareChain x (r+k) = squareChain (squareChain x r) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change squareChain x (r+k) * squareChain x (r+k) = _
    rw [ih]; rfl

theorem chain_stable (h : congruent n x 1) (k : Nat) : congruent n (squareChain x k) 1 := by
  induction k with
  | zero => exact h
  | succ k ih => exact congruent_product ih ih

theorem chain_flip (h : congruent n x (-1)) (k : Nat) :
    congruent n (squareChain x (k+1)) 1 := by
  rw [Nat.add_comm, chain_compose]
  exact chain_stable (congruent_product h h) k

theorem miller_rabin_split {r : Nat} (h : congruent n (squareChain x (r+1)) 1)
    (hp : ¬ congruent n (squareChain x r) 1) (hm : ¬ congruent n (squareChain x r) (-1)) :
    ∃ d, ProperFactor n d ∧ gcdCert n (squareChain x r-1) d :=
  square_root_split h hp hm

/-! ## From the strong test to a factor

The base exponent m and number r of squarings are independent. For an
odd modulus N the usual instance takes m odd and m·2^r = N−1. The
argument needs only positivity of N and a Fermat equality at the end
of the chain.
-/

def strongPass (n a : Int) (m r : Nat) :=
  congruent n (power a m) 1 ∨
    ∃ i, i < r ∧ congruent n (squareChain (power a m) i) (-1)

theorem strong_implies_fermat {m r : Nat} (h : strongPass n a m r) :
    congruent n (power a (m*2^r)) 1 := by
  rw [← chain_exponent]
  cases h with
  | inl e => exact chain_stable e r
  | inr e =>
    rcases e with ⟨i,hi,he⟩
    rcases nat_offset hi with ⟨k,hk⟩
    change r = i+1+k at hk
    rw [hk, Nat.add_assoc, Nat.add_comm 1 k, chain_compose]
    exact chain_flip he k

theorem divides_floor_test {p : Nat} (hp : 0 < p) (z : Nat) :
    Int.ofNat p ∣ Int.ofNat z ↔ p * floorQ p z = z := by
  constructor
  · rintro ⟨k,hk⟩
    cases k with
    | ofNat k =>
      have e : z = p*k := Int.ofNat.inj hk
      have t := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self k) hp
      rw [e, floor_unique hp (Nat.le_refl _) t]
    | negSucc k =>
      change Int.ofNat z = Int.negOfNat (p*(k+1)) at hk
      have g := Nat.mul_pos hp (Nat.succ_pos k)
      generalize p*(k+1) = y at hk g
      cases y with
      | zero => exact False.elim (Nat.lt_irrefl _ g)
      | succ j => cases hk
  · exact fun h => ⟨Int.ofNat (floorQ p z),congrArg Int.ofNat h.symm⟩

theorem divides_negate (h : n ∣ x) : n ∣ -x := by
  rcases h with ⟨k,hk⟩
  exact ⟨-k,by rw [imul_neg, hk]⟩

theorem divisibility_cases {p : Nat} (hp : 0 < p) (z : Int) :
    Int.ofNat p ∣ z ∨ ¬ Int.ofNat p ∣ z := by
  have positive (k : Nat) : Int.ofNat p ∣ Int.ofNat k ∨ ¬ Int.ofNat p ∣ Int.ofNat k := by
    by_cases e : p * floorQ p k = k
    · exact Or.inl ((divides_floor_test hp k).2 e)
    · exact Or.inr (fun h => e ((divides_floor_test hp k).1 h))
  cases z with
  | ofNat k => exact positive k
  | negSucc k =>
    cases positive (k+1) with
    | inl h => exact Or.inl (divides_negate h)
    | inr h => exact Or.inr (fun e => h (divides_negate e))

theorem first_root {p r : Nat} (hp : 0 < p) (h0 : ¬ congruent (Int.ofNat p) x 1)
    (hr : congruent (Int.ofNat p) (squareChain x r) 1) :
    ∃ i, i < r ∧ ¬ congruent (Int.ofNat p) (squareChain x i) 1 ∧
      congruent (Int.ofNat p) (squareChain x (i+1)) 1 := by
  induction r with
  | zero => exact False.elim (h0 hr)
  | succ r ih =>
    cases divisibility_cases hp (squareChain x r - 1) with
    | inl h =>
      rcases ih h with ⟨i,hi,hn,he⟩
      exact ⟨i,Nat.lt_succ_of_lt hi,hn,he⟩
    | inr h => exact ⟨r,Nat.lt_succ_self _,h,hr⟩

theorem miller_rabin_factor {p m r : Nat} (hp : 0 < p)
    (hf : congruent (Int.ofNat p) (power a (m*2^r)) 1)
    (hw : ¬ strongPass (Int.ofNat p) a m r) :
    ∃ i d, i < r ∧ ProperFactor (Int.ofNat p) d ∧
      gcdCert (Int.ofNat p) (power a (m*2^i)-1) d := by
  rw [← chain_exponent] at hf
  rcases first_root hp (fun h => hw (Or.inl h)) hf with ⟨i,hi,hn,he⟩
  have hm : ¬ congruent (Int.ofNat p) (squareChain (power a m) i) (-1) :=
    fun h => hw (Or.inr ⟨i,hi,h⟩)
  rcases miller_rabin_split he hn hm with ⟨d,hd,hg⟩
  rw [chain_exponent] at hg
  exact ⟨i,d,hi,hd,hg⟩

end ExactCert5.Diophantine
