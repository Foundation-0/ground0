-- SPDX-License-Identifier: Apache-2.0
import KalmanJosephSchurCore

/-!
# Transfer matrices and Chebyshev polynomials

Matrices act on column vectors. The determinant is unrestricted until
a unit determinant is needed. In particular the power and trace recurrences
also apply to dissipative cells. We keep the half trace as an explicit
integer parameter and never divide by the discriminant at a band edge.
-/

namespace ExactCert4.Transfer
open PExpr

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

structure Mat where
  a : Int
  b : Int
  c : Int
  d : Int

def eye : Mat := ⟨1, 0, 0, 1⟩
def null : Mat := ⟨0, 0, 0, 0⟩
def scale (s : Int) (M : Mat) : Mat := ⟨s*M.a, s*M.b, s*M.c, s*M.d⟩
def plus (M N : Mat) : Mat := ⟨M.a+N.a, M.b+N.b, M.c+N.c, M.d+N.d⟩
def diff (M N : Mat) : Mat := ⟨M.a-N.a, M.b-N.b, M.c-N.c, M.d-N.d⟩
def mul (M N : Mat) : Mat :=
  ⟨M.a*N.a + M.b*N.c, M.a*N.b + M.b*N.d,
   M.c*N.a + M.d*N.c, M.c*N.b + M.d*N.d⟩

instance : Add Mat := ⟨plus⟩
instance : Sub Mat := ⟨diff⟩
instance : Mul Mat := ⟨mul⟩

def tr (M : Mat) := M.a + M.d
def det (M : Mat) := M.a*M.d - M.b*M.c
def adj (M : Mat) : Mat := ⟨M.d, -M.b, -M.c, M.a⟩
def transpose (M : Mat) : Mat := ⟨M.a, M.c, M.b, M.d⟩
def SL (M : Mat) := det M = 1

theorem mat_ext {M N : Mat} (ha : M.a = N.a) (hb : M.b = N.b)
    (hc : M.c = N.c) (hd : M.d = N.d) : M = N := by
  cases M; cases N; cases ha; cases hb; cases hc; cases hd; rfl

private theorem dot_assoc (a b c d e f g h : Int) :
    (a*c + b*e)*g + (a*d + b*f)*h = a*(c*g + d*h) + b*(e*g + f*h) := by
  rw [iadd_mul, iadd_mul, imul_add, imul_add, imul_assoc, imul_assoc, imul_assoc, imul_assoc,
    iadd_four_swap]

theorem mul_assoc (A B C : Mat) : A*B*C = A*(B*C) := by
  apply mat_ext <;> exact dot_assoc _ _ _ _ _ _ _ _

theorem mul_eye (M : Mat) : M*eye = M := by
  change mul M eye = M
  unfold mul eye
  rw [imul_one, imul_zero, imul_zero, imul_one, imul_one, imul_zero, imul_zero, imul_one,
    iadd_zero, izero_add, iadd_zero, izero_add]

theorem eye_mul (M : Mat) : eye*M = M := by
  change mul eye M = M
  unfold mul eye
  rw [ione_mul, izero_mul, ione_mul, izero_mul, izero_mul, ione_mul, izero_mul, ione_mul,
    iadd_zero, iadd_zero, izero_add, izero_add]

theorem mul_transpose (M N : Mat) : transpose (M*N) = transpose N * transpose M := by
  change transpose (mul M N) = mul (transpose N) (transpose M)
  unfold transpose mul
  rw [imul_comm M.a, imul_comm M.b, imul_comm M.c, imul_comm M.d,
    imul_comm M.a, imul_comm M.b, imul_comm M.c, imul_comm M.d]

theorem mul_scale (M N : Mat) (s : Int) : M * scale s N = scale s (M*N) := by
  change mul M (scale s N) = scale s (mul M N)
  apply mat_ext <;> dsimp only [mul, scale] <;>
    rw [imul_add, ← imul_assoc, ← imul_assoc, imul_comm _ s, imul_comm _ s,
      imul_assoc, imul_assoc]

theorem scale_mul (s : Int) (M N : Mat) : scale s M * N = scale s (M*N) := by
  change mul (scale s M) N = scale s (mul M N)
  apply mat_ext <;> dsimp only [mul, scale] <;> rw [imul_add, imul_assoc, imul_assoc]

theorem scale_scale (s t : Int) (M : Mat) : scale s (scale t M) = scale (s*t) M := by
  apply mat_ext <;> exact (imul_assoc _ _ _).symm

theorem scale_one (M : Mat) : scale 1 M = M := by
  apply mat_ext <;> exact ione_mul _

theorem scale_zero (M : Mat) : scale 0 M = null := by
  apply mat_ext <;> exact izero_mul _

theorem scale_add (s t : Int) (M : Mat) : scale (s+t) M = scale s M + scale t M := by
  apply mat_ext <;> exact iadd_mul _ _ _

theorem scale_sub (s t : Int) (M : Mat) : scale (s-t) M = scale s M - scale t M := by
  apply mat_ext <;> exact isub_mul _ _ _

theorem scale_diff (s : Int) (M N : Mat) : scale s (M-N) = scale s M - scale s N := by
  apply mat_ext <;> exact imul_sub _ _ _

theorem sub_mul (M N A : Mat) : (M-N)*A = M*A - N*A := by
  change mul (diff M N) A = diff (mul M A) (mul N A)
  apply mat_ext <;> dsimp only [diff, mul] <;>
    rw [isub_mul, isub_mul, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      ineg_add, iadd_four_swap]

theorem mul_sub (A M N : Mat) : A*(M-N) = A*M - A*N := by
  change mul A (diff M N) = diff (mul A M) (mul A N)
  apply mat_ext <;> dsimp only [diff, mul] <;>
    rw [imul_sub, imul_sub, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      ineg_add, iadd_four_swap]

theorem add_mul (M N A : Mat) : (M+N)*A = M*A + N*A := by
  change mul (plus M N) A = plus (mul M A) (mul N A)
  apply mat_ext <;> dsimp only [plus, mul] <;> rw [iadd_mul, iadd_mul, iadd_four_swap]

theorem tr_add (M N : Mat) : tr (M+N) = tr M + tr N :=
  iadd_four_swap _ _ _ _

theorem tr_sub (M N : Mat) : tr (M-N) = tr M - tr N := by
  change (M.a-N.a) + (M.d-N.d) = (M.a+M.d) - (N.a+N.d)
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, ineg_add, iadd_four_swap]

theorem tr_scale (s : Int) (M : Mat) : tr (scale s M) = s * tr M := (imul_add _ _ _).symm

theorem tr_cyclic (M N : Mat) : tr (M*N) = tr (N*M) := by
  change tr (mul M N) = tr (mul N M)
  dsimp only [tr, mul]
  rw [imul_comm M.a, imul_comm M.b, imul_comm M.c, imul_comm M.d, iadd_assoc,
    ← iadd_assoc (N.c*M.b), iadd_comm (N.c*M.b), iadd_assoc, iadd_assoc (N.a*M.a)]

theorem tr_cycle_three (A B C : Mat) : tr (A*B*C) = tr (B*C*A) := by
  rw [mul_assoc, tr_cyclic]

theorem det_transpose (M : Mat) : det (transpose M) = det M := by
  unfold det transpose
  rw [imul_comm M.c]

theorem det_scale (s : Int) (M : Mat) : det (scale s M) = s*s*det M := by
  unfold det scale
  rw [imul_four_swap, imul_four_swap s M.b, imul_sub]

theorem det_mul (M N : Mat) : det (M*N) = det M * det N :=
  poly_eq_of_norm (values [M.a,M.b,M.c,M.d,N.a,N.b,N.c,N.d])
    ((var 0*var 4 + var 1*var 6)*(var 2*var 5 + var 3*var 7) -
     (var 0*var 5 + var 1*var 7)*(var 2*var 4 + var 3*var 6))
    ((var 0*var 3 - var 1*var 2)*(var 4*var 7 - var 5*var 6)) rfl

theorem tr_adj (M : Mat) : tr (adj M) = tr M := iadd_comm _ _

theorem det_adj (M : Mat) : det (adj M) = det M := by
  unfold det adj
  rw [imul_comm M.d, ineg_mul, imul_neg, ineg_neg]

theorem adj_adj (M : Mat) : adj (adj M) = M := by
  unfold adj
  rw [ineg_neg, ineg_neg]

theorem adj_product (M N : Mat) : adj (M*N) = adj N * adj M := by
  change adj (mul M N) = mul (adj N) (adj M)
  apply mat_ext <;> dsimp only [mul, adj]
  · rw [ineg_mul, imul_neg, ineg_neg, imul_comm M.c, imul_comm M.d, iadd_comm]
  · rw [ineg_add, imul_neg, ineg_mul, imul_comm M.a, imul_comm M.b, iadd_comm]
  · rw [ineg_add, ineg_mul, imul_neg, imul_comm M.c, imul_comm M.d, iadd_comm]
  · rw [ineg_mul, imul_neg, ineg_neg, imul_comm M.a, imul_comm M.b, iadd_comm]

theorem mul_adj (M : Mat) : M * adj M = scale (det M) eye := by
  change mul M (adj M) = scale (det M) eye
  unfold mul adj scale det eye
  rw [imul_one, imul_zero, imul_neg, imul_neg, imul_neg, imul_neg, imul_comm M.b M.a,
    imul_comm M.d M.c, imul_comm M.d M.a, imul_comm M.c M.b, iadd_neg_left, iadd_neg_right,
    iadd_comm (-(M.b*M.c))]
  rfl

theorem adj_mul (M : Mat) : adj M * M = scale (det M) eye := by
  have h := mul_adj (adj M)
  rw [adj_adj, det_adj] at h
  exact h

theorem adj_trace (M : Mat) : adj M = scale (tr M) eye - M := by
  change adj M = diff (scale (tr M) eye) M
  apply mat_ext <;> dsimp only [adj, diff, scale, tr, eye]
  · rw [imul_one, Int.sub_eq_add_neg, iadd_comm M.a, iadd_assoc, iadd_neg_right, iadd_zero]
  · rw [imul_zero, Int.sub_eq_add_neg, izero_add]
  · rw [imul_zero, Int.sub_eq_add_neg, izero_add]
  · rw [imul_one, Int.sub_eq_add_neg, iadd_assoc, iadd_neg_right, iadd_zero]

theorem adj_add (A B : Mat) : adj (A+B) = adj A + adj B := by
  change adj (plus A B) = plus (adj A) (adj B)
  unfold adj plus
  rw [ineg_add, ineg_add]

theorem trace_polarisation (M N : Mat) : tr (M*N) + tr (M*adj N) = tr M * tr N := by
  rw [adj_trace, mul_sub, mul_scale, mul_eye, tr_sub, tr_scale, Int.sub_eq_add_neg,
    iadd_comm (tr N * tr M), ← iadd_assoc, iadd_neg_right, izero_add, imul_comm]

theorem det_add (M N : Mat) : det (M+N) = det M + det N + tr (M*adj N) :=
  poly_eq_of_norm (values [M.a,M.b,M.c,M.d,N.a,N.b,N.c,N.d])
    ((var 0+var 4)*(var 3+var 7) - (var 1+var 5)*(var 2+var 6))
    (var 0*var 3 - var 1*var 2 + (var 4*var 7 - var 5*var 6) +
      (var 0*var 7 + var 1*(-var 6) + (var 2*(-var 5) + var 3*var 4))) rfl

theorem characteristic (M : Mat) (s : Int) :
    det (scale s eye - M) = s*s - tr M*s + det M :=
  poly_eq_of_norm (values [s,M.a,M.b,M.c,M.d])
    ((var 0*1-var 1)*(var 0*1-var 4) - (var 0*0-var 2)*(var 0*0-var 3))
    (var 0*var 0 - (var 1+var 4)*var 0 + (var 1*var 4-var 2*var 3)) rfl

theorem square_reduce (M : Mat) : M*M = scale (tr M) M - scale (det M) eye := by
  have h := adj_mul M
  rw [adj_trace, sub_mul, scale_mul, eye_mul] at h
  rw [← h]
  change M*M = diff (scale (tr M) M) (diff (scale (tr M) M) (M*M))
  apply mat_ext <;> dsimp only [diff] <;>
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, ineg_add, ineg_neg, ← iadd_assoc,
      iadd_neg_right, izero_add]

theorem cayley_hamilton (M : Mat) :
    M*M - scale (tr M) M + scale (det M) eye = null := by
  rw [square_reduce]
  change plus (diff (diff _ _) _) _ = null
  apply mat_ext <;> dsimp only [plus, diff, null] <;>
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, iadd_comm _ (-_),
      ← iadd_assoc, iadd_neg_left, izero_add, iadd_neg_left]

theorem trace_square (M : Mat) : tr (M*M) = tr M * tr M - 2*det M := by
  rw [square_reduce, tr_sub, tr_scale, tr_scale, imul_comm (det M)]
  rfl

/-! ## Unimodular changes of basis and traces of words -/

variable {M N : Mat}

theorem sl_mul (h : SL M) (k : SL N) : SL (M*N) := by
  unfold SL at *
  rw [det_mul, h, k, imul_one]

theorem sl_adj (h : SL M) : SL (adj M) := (det_adj M).trans h

theorem sl_transpose (h : SL M) : SL (transpose M) := (det_transpose M).trans h

theorem sl_right_inverse (h : SL M) : M * adj M = eye := by
  unfold SL at h
  rw [mul_adj, h, scale_one]

theorem sl_left_inverse (h : SL M) : adj M * M = eye :=
  (adj_mul M).trans ((mul_adj M).symm.trans (sl_right_inverse h))

theorem sl_cancel_left (h : SL M) {A B : Mat} (e : M*A = M*B) : A = B := by
  have q := congrArg (fun X => adj M * X) e
  change adj M * (M*A) = adj M * (M*B) at q
  rw [← mul_assoc, ← mul_assoc, sl_left_inverse h, eye_mul, eye_mul] at q
  exact q

theorem sl_cancel_right (h : SL M) {A B : Mat} (e : A*M = B*M) : A = B := by
  have q := congrArg (fun X => X * adj M) e
  change A*M*adj M = B*M*adj M at q
  rw [mul_assoc, mul_assoc, sl_right_inverse h, mul_eye, mul_eye] at q
  exact q

def conjBy (S A : Mat) := S*A*adj S

theorem conjugate_product (h : SL M) (A B : Mat) :
    conjBy M (A*B) = conjBy M A * conjBy M B := by
  unfold conjBy
  rw [← mul_assoc (M*A*adj M), ← mul_assoc (M*A*adj M), mul_assoc (M*A) (adj M),
    sl_left_inverse h, mul_eye, mul_assoc M A]

theorem conjugate_reverse (h : SL M) (A : Mat) : conjBy (adj M) (conjBy M A) = A := by
  unfold conjBy
  rw [adj_adj, ← mul_assoc, ← mul_assoc, sl_left_inverse h, eye_mul, mul_assoc,
    sl_left_inverse h, mul_eye]

theorem conjugate_trace (h : SL M) (A : Mat) : tr (conjBy M A) = tr A := by
  unfold conjBy
  rw [tr_cyclic, ← mul_assoc, sl_left_inverse h, eye_mul]

theorem conjugate_det (h : SL M) (A : Mat) : det (conjBy M A) = det A := by
  unfold conjBy
  unfold SL at h
  rw [det_mul, det_mul, det_adj, h, imul_one, ione_mul]

theorem trace_sandwich (A B : Mat) :
    tr (A*B*A) = tr A * tr (A*B) - det A * tr B := by
  rw [tr_cyclic, ← mul_assoc, square_reduce, sub_mul, scale_mul, scale_mul,
    eye_mul, tr_sub, tr_scale, tr_scale]

theorem trace_two_squares (A B : Mat) :
    tr (A*A*(B*B)) =
      tr A * (tr B * tr (A*B) - det B * tr A) - det A * tr (B*B) := by
  rw [square_reduce A, sub_mul, scale_mul, scale_mul, eye_mul, tr_sub, tr_scale, tr_scale,
    ← mul_assoc A B, tr_cyclic (A*B), ← mul_assoc B A,
    trace_sandwich, tr_cyclic B]

def commutator (A B : Mat) := A*B*adj A*adj B

theorem sl_commutator (h : SL M) (k : SL N) : SL (commutator M N) :=
  sl_mul (sl_mul (sl_mul h k) (sl_adj h)) (sl_adj k)

/-- Fricke's trace polynomial for two unit-determinant cells. -/
theorem fricke (h : SL M) (k : SL N) :
    tr (commutator M N) =
      tr M * tr M + tr N * tr N + tr (M*N) * tr (M*N) - tr M * tr N * tr (M*N) - 2 := by
  have e := trace_polarisation (M*N) (N*M)
  rw [adj_product, tr_cyclic N M, ← mul_assoc, mul_assoc M N N,
    tr_cyclic _ M, ← mul_assoc, trace_two_squares, trace_square] at e
  unfold SL at h k
  rw [h, k] at e
  unfold commutator
  rw [mul_assoc (M*N)]
  apply iadd_left_cancel
    (k := tr M * (tr N * tr (M*N) - 1 * tr M) - 1 * (tr N * tr N - 2*1))
  rw [e]
  exact poly_eq_of_norm (values [tr M, tr N, tr (M*N)])
    (var 2*var 2)
    (var 0*(var 1*var 2 - 1*var 0) - 1*(var 1*var 1 - 2*1) +
      (var 0*var 0 + var 1*var 1 + var 2*var 2 - var 0*var 1*var 2 - 2)) rfl

/-! ## Powers of arbitrary cells -/

def power (A : Mat) : Nat → Mat
  | 0 => eye
  | n+1 => power A n * A

def scalarPow (x : Int) : Nat → Int
  | 0 => 1
  | n+1 => scalarPow x n * x

theorem power_one (A : Mat) : power A 1 = A := eye_mul A

theorem power_add (A : Mat) (m n : Nat) : power A (m+n) = power A m * power A n := by
  induction n with
  | zero => exact (mul_eye _).symm
  | succ n ih => rw [← Nat.add_assoc, power, ih, mul_assoc]; rfl

theorem power_succ_left (A : Mat) (n : Nat) : power A (n+1) = A * power A n := by
  rw [Nat.add_comm, power_add, power_one]

theorem powers_commute (A : Mat) (m n : Nat) : power A m * power A n = power A n * power A m := by
  rw [← power_add, ← power_add, Nat.add_comm]

theorem power_mul (A : Mat) (m n : Nat) : power A (m*n) = power (power A m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, power_add, ih]; rfl

theorem power_transpose (A : Mat) (n : Nat) : transpose (power A n) = power (transpose A) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [power, mul_transpose, ih, power_succ_left]

theorem power_adj (A : Mat) (n : Nat) : adj (power A n) = power (adj A) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [power, adj_product, ih, power_succ_left]

theorem power_conjugate (h : SL M) (A : Mat) (n : Nat) :
    conjBy M (power A n) = power (conjBy M A) n := by
  induction n with
  | zero => unfold conjBy; rw [power, power, mul_eye, sl_right_inverse h]
  | succ n ih => rw [power, conjugate_product h, ih]; rfl

theorem det_power (A : Mat) (n : Nat) : det (power A n) = scalarPow (det A) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [power, det_mul, ih, scalarPow]

theorem sl_power (h : SL M) (n : Nat) : SL (power M n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact sl_mul ih h

theorem power_opposite (h : SL M) (m n : Nat) :
    power M (m+n) * power (adj M) n = power M m := by
  rw [power_add, ← power_adj, mul_assoc, sl_right_inverse (sl_power h n), mul_eye]

theorem power_recurrence (A : Mat) (n : Nat) :
    power A (n+2) = scale (tr A) (power A (n+1)) - scale (det A) (power A n) := by
  rw [power, power, mul_assoc, square_reduce, mul_sub, mul_scale, mul_scale, mul_eye]

theorem trace_recurrence (A : Mat) (n : Nat) :
    tr (power A (n+2)) = tr A * tr (power A (n+1)) - det A * tr (power A n) := by
  rw [power_recurrence, tr_sub, tr_scale, tr_scale]

theorem trace_power_product (h : SL M) (m n : Nat) :
    tr (power M (m+n)) * tr (power M n) = tr (power M (m+n+n)) + tr (power M m) := by
  rw [← trace_polarisation, ← power_add, power_adj, power_opposite h]

theorem trace_power_adj (A : Mat) (n : Nat) :
    tr (power (adj A) n) = tr (power A n) := by
  rw [← power_adj, tr_adj]

theorem trace_power_conjugate (h : SL M) (A : Mat) (n : Nat) :
    tr (power (conjBy M A) n) = tr (power A n) := by
  rw [← power_conjugate h, conjugate_trace h]

/-! ## Chebyshev coordinates

The first and second components of a state are U(n) and U(n-1), with
U(-1) extended by zero so the state at zero is defined. The identity
T(n) = U(n) - x U(n-1) gives the first kind without halving a trace.
-/

def state (x : Int) : Nat → Int × Int
  | 0 => (1,0)
  | n+1 => let p := state x n; (2*x*p.1 - p.2, p.1)

def U (x : Int) (n : Nat) := (state x n).1
def F (x : Int) (n : Nat) := (state x n).2
def T (x : Int) (n : Nat) := U x n - x*F x n

private theorem U_next (x : Int) (n : Nat) : U x (n+1) = 2*x*U x n - F x n := rfl
private theorem F_next (x : Int) (n : Nat) : F x (n+1) = U x n := rfl

theorem U_one (x : Int) : U x 1 = 2*x := by
  change 2*x*1 - 0 = 2*x
  rw [imul_one, Int.sub_eq_add_neg]
  exact iadd_zero _

theorem T_zero (x : Int) : T x 0 = 1 := by
  change 1 - x*0 = 1
  rw [imul_zero]
  rfl

theorem T_next (x : Int) (n : Nat) : T x (n+1) = x*U x n - F x n := by
  unfold T
  rw [U_next, F_next]
  exact poly_eq_of_norm (values [x,U x n,F x n])
    (2*var 0*var 1 - var 2 - var 0*var 1) (var 0*var 1 - var 2) rfl

theorem T_one (x : Int) : T x 1 = x := by
  rw [T_next]
  change x*1 - 0 = x
  rw [imul_one, Int.sub_eq_add_neg]
  exact iadd_zero _

theorem U_recurrence (x : Int) (n : Nat) :
    U x (n+2) = 2*x*U x (n+1) - U x n := rfl

theorem T_recurrence (x : Int) (n : Nat) :
    T x (n+2) = 2*x*T x (n+1) - T x n := by
  rw [T_next, U_next, F_next, T_next]
  exact poly_eq_of_norm (values [x,U x n,F x n])
    (var 0*(2*var 0*var 1-var 2) - var 1)
    (2*var 0*(var 0*var 1-var 2) - (var 1-var 0*var 2)) rfl

theorem T_two (x : Int) : T x 2 = 2*x*x - 1 := by
  rw [T_recurrence, T_one, T_zero]

theorem U_two (x : Int) : U x 2 = 4*x*x - 1 := by
  rw [U_recurrence, U_one, imul_four_swap, ← imul_assoc]
  rfl

theorem T_difference (x : Int) (n : Nat) :
    2*T x (n+1) = U x (n+1) - F x n := by
  rw [T_next, U_next]
  exact poly_eq_of_norm (values [x,U x n,F x n])
    (2*(var 0*var 1-var 2)) (2*var 0*var 1-var 2-var 2) rfl

theorem T_gap (x : Int) (n : Nat) :
    T x (n+2) - T x n = 2*(x*x-1)*U x n := by
  rw [T_next, U_next, F_next]
  exact poly_eq_of_norm (values [x,U x n,F x n])
    (var 0*(2*var 0*var 1-var 2)-var 1-(var 1-var 0*var 2))
    (2*(var 0*var 0-1)*var 1) rfl

/-- The Cassini–Turán determinant with the zero index included. -/
theorem cassini (x : Int) (n : Nat) :
    U x n * U x n - F x n * U x (n+1) = 1 := by
  induction n with
  | zero =>
    change 1*1 - 0*U x 1 = 1
    rw [izero_mul]
    rfl
  | succ n ih =>
    rw [U_recurrence, F_next, U_next x n]
    rw [U_next] at ih
    refine Eq.trans ?_ ih
    exact poly_eq_of_norm (values [x,U x n,F x n])
      ((2*var 0*var 1-var 2)*(2*var 0*var 1-var 2) -
       var 1*(2*var 0*(2*var 0*var 1-var 2)-var 1))
      (var 1*var 1-var 2*(2*var 0*var 1-var 2)) rfl

theorem pell (x : Int) (n : Nat) :
    T x n * T x n - (x*x-1)*F x n*F x n = 1 := by
  have e := cassini x n
  rw [U_next] at e
  refine Eq.trans ?_ e
  exact poly_eq_of_norm (values [x,U x n,F x n])
    ((var 1-var 0*var 2)*(var 1-var 0*var 2) - (var 0*var 0-1)*var 2*var 2)
    (var 1*var 1-var 2*(2*var 0*var 1-var 2)) rfl

theorem cassini_first (x : Int) (n : Nat) :
    T x (n+1)*T x (n+1) - T x n*T x (n+2) = 1 - x*x := by
  rw [T_recurrence, T_next]
  have e := congrArg (fun t => (1-x*x)*t) (pell x n)
  rw [imul_one] at e
  refine Eq.trans ?_ e
  exact poly_eq_of_norm (values [x,U x n,F x n])
    ((var 0*var 1-var 2)*(var 0*var 1-var 2) -
      (var 1-var 0*var 2)*(2*var 0*(var 0*var 1-var 2)-(var 1-var 0*var 2)))
    ((1-var 0*var 0)*((var 1-var 0*var 2)*(var 1-var 0*var 2) -
      (var 0*var 0-1)*var 2*var 2)) rfl

theorem wronskian (x : Int) (n : Nat) :
    T x n * U x n - T x (n+1) * F x n = 1 := by
  rw [T_next]
  have e := cassini x n
  rw [U_next] at e
  refine Eq.trans ?_ e
  exact poly_eq_of_norm (values [x,U x n,F x n])
    ((var 1-var 0*var 2)*var 1 - (var 0*var 1-var 2)*var 2)
    (var 1*var 1-var 2*(2*var 0*var 1-var 2)) rfl

theorem T_lower_bound {x : Int} (h : 1 ≤ x*x) (n : Nat) : 1 ≤ T x n*T x n := by
  apply ile_of_sub_nonneg
  have e : T x n*T x n - 1 = (x*x-1)*(F x n*F x n) := by
    rw [← imul_assoc]
    have p := pell x n
    refine Eq.trans (congrArg (fun z => T x n*T x n - z) p.symm) ?_
    exact poly_eq_of_norm (values [T x n*T x n,(x*x-1)*F x n*F x n])
      (var 0-(var 0-var 1)) (var 1) rfl
  rw [e]
  exact imul_nonneg_af (isub_nonneg_of_le h) (isq_nonneg_af _)

/-! ## Floquet powers and polynomial composition -/

variable {x : Int}

theorem floquet (h : SL M) (t : tr M = 2*x) (n : Nat) :
    power M (n+1) = scale (U x n) M - scale (F x n) eye := by
  induction n with
  | zero =>
    rw [power_one]
    change M = scale 1 M - scale 0 eye
    rw [scale_one, scale_zero]
    change M = diff M null
    apply mat_ext <;> dsimp only [diff, null] <;> exact (iadd_zero _).symm
  | succ n ih =>
    unfold SL at h
    rw [power, ih, sub_mul, scale_mul, scale_mul, eye_mul, square_reduce,
      t, h, scale_one, scale_diff, scale_scale, U_next, F_next,
      imul_comm (U x n), scale_sub]
    change diff (diff _ _) _ = diff (diff _ _) _
    apply mat_ext <;> dsimp only [diff] <;>
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
        Int.sub_eq_add_neg, iadd_assoc, iadd_assoc, iadd_comm (-_)]

theorem floquet_trace (h : SL M) (t : tr M = 2*x) (n : Nat) :
    tr (power M n) = 2*T x n := by
  cases n with
  | zero => rw [T_zero]; rfl
  | succ n =>
    rw [floquet h t, tr_sub, tr_scale, tr_scale, t, T_next]
    exact poly_eq_of_norm (values [x,U x n,F x n])
      (var 1*(2*var 0)-var 2*2) (2*(var 0*var 1-var 2)) rfl

theorem floquet_discriminant (h : SL M) (t : tr M = 2*x) (n : Nat) :
    tr (power M n)*tr (power M n) - 4 = (tr M*tr M-4)*F x n*F x n := by
  rw [floquet_trace h t, t]
  have e := pell x n
  have q : T x n*T x n = 1 + (x*x-1)*F x n*F x n := by
    refine Eq.trans ?_ (congrArg (fun z => z + (x*x-1)*F x n*F x n) e)
    rw [Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero]
  rw [imul_four_swap 2, q]
  exact poly_eq_of_norm (values [x,F x n])
    (2*2*(1+(var 0*var 0-1)*var 1*var 1)-4)
    ((2*var 0*(2*var 0)-4)*var 1*var 1) rfl

def companion (x : Int) : Mat := ⟨2*x,-1,1,0⟩

theorem companion_sl (x : Int) : SL (companion x) := by
  unfold SL det companion
  rw [imul_zero]
  rfl

theorem companion_trace (x : Int) : tr (companion x) = 2*x := iadd_zero _

theorem companion_power (x : Int) (n : Nat) :
    power (companion x) n = ⟨U x n, -F x n, F x n, U x n-2*x*F x n⟩ := by
  cases n with
  | zero =>
    change eye = ⟨1,-0,0,1-2*x*0⟩
    rw [imul_zero]
    rfl
  | succ n =>
    rw [floquet (companion_sl x) (companion_trace x), F_next, U_next]
    change diff _ _ = _
    apply mat_ext <;> dsimp only [diff, scale, companion, eye]
    · rw [imul_comm (U x n), imul_one]
    · rw [imul_neg, imul_one, imul_zero, Int.sub_eq_add_neg]
      exact iadd_zero _
    · rw [imul_one, imul_zero, Int.sub_eq_add_neg]
      exact iadd_zero _
    · rw [imul_zero, imul_one]
      exact poly_eq_of_norm (values [2*x*U x n, F x n])
        (0-var 1) (var 0-var 1-var 0) rfl

theorem U_add (x : Int) (m n : Nat) :
    U x (m+n) = U x m * U x n - F x m * F x n := by
  have e := congrArg Mat.a (power_add (companion x) m n)
  rw [companion_power, companion_power, companion_power] at e
  change U x (m+n) = U x m * U x n + (-F x m)*F x n at e
  rw [ineg_mul] at e
  exact e

theorem F_add (x : Int) (m n : Nat) :
    F x (m+n) = F x m*T x n + T x m*F x n := by
  have e := congrArg Mat.c (power_add (companion x) m n)
  rw [companion_power, companion_power, companion_power] at e
  refine e.trans ?_
  exact poly_eq_of_norm (values [x,U x m,F x m,U x n,F x n])
    (var 2*var 3 + (var 1-2*var 0*var 2)*var 4)
    (var 2*(var 3-var 0*var 4) + (var 1-var 0*var 2)*var 4) rfl

theorem T_add (x : Int) (m n : Nat) :
    T x (m+n) = T x m*T x n + (x*x-1)*F x m*F x n := by
  unfold T
  rw [U_add, F_add]
  exact poly_eq_of_norm (values [x,U x m,F x m,U x n,F x n])
    (var 1*var 3 - var 2*var 4 -
      var 0*(var 2*(var 3-var 0*var 4) + (var 1-var 0*var 2)*var 4))
    ((var 1-var 0*var 2)*(var 3-var 0*var 4) + (var 0*var 0-1)*var 2*var 4) rfl

theorem T_product (x : Int) (m n : Nat) :
    2*T x (m+n)*T x n = T x (m+n+n) + T x m := by
  have h := companion_sl x
  have t := companion_trace x
  have e := trace_power_product h m n
  rw [floquet_trace h t, floquet_trace h t, floquet_trace h t, floquet_trace h t,
    ← imul_add, imul_comm _ (2*T x n), imul_assoc 2 (T x n), imul_comm (T x n)] at e
  exact imul_cancel_ne_zero_af (by decide : (2 : Int) ≠ 0) e

theorem T_comp (x : Int) (m n : Nat) :
    T x (m*n) = T (T x m) n := by
  have h := companion_sl x
  have t := companion_trace x
  apply imul_cancel_ne_zero_af (by decide : (2 : Int) ≠ 0)
  rw [← floquet_trace h t, power_mul, floquet_trace (sl_power h m) (floquet_trace h t m)]

theorem F_comp (x : Int) (m n : Nat) :
    F x (m*n) = F (T x m) n * F x m := by
  cases n with
  | zero => rw [Nat.mul_zero]; exact (izero_mul _).symm
  | succ n =>
    have h := companion_sl x
    have t := companion_trace x
    have e := power_mul (companion x) m (n+1)
    rw [floquet (sl_power h m) (floquet_trace h t m), companion_power, companion_power] at e
    have c := congrArg Mat.c e
    change F x (m*(n+1)) = U (T x m) n * F x m - F (T x m) n * 0 at c
    rw [imul_zero, Int.sub_eq_add_neg] at c
    exact c.trans (iadd_zero _)

theorem T_double (x : Int) (n : Nat) : T x (n+n) = 2*T x n*T x n - 1 := by
  rw [← Nat.mul_two, T_comp, T_two]

theorem U_double (x : Int) (n : Nat) : U x (n+n) = (U x n-F x n)*(U x n+F x n) := by
  rw [U_add]
  exact poly_eq_of_norm (values [U x n,F x n])
    (var 0*var 0-var 1*var 1) ((var 0-var 1)*(var 0+var 1)) rfl

theorem U_odd (x : Int) (n : Nat) : U x (n+n+1) = 2*T x (n+1)*U x n := by
  have e := F_add x (n+1) (n+1)
  rw [Nat.succ_add, F_next, F_next, imul_comm (U x n), ← itwo_mul, ← imul_assoc] at e
  exact e

theorem T_odd (x : Int) (n : Nat) : T x (n+n+1) = 2*T x (n+1)*T x n - x := by
  have e := T_product x 1 n
  rw [Nat.add_comm 1, Nat.succ_add, T_one] at e
  rw [e, Int.sub_eq_add_neg, iadd_assoc, iadd_neg_right, iadd_zero]

/-! ## Reflection, band edges and Jordan growth -/

theorem reflect_state (x : Int) (n : Nat) :
    U (-x) n = scalarPow (-1) n * U x n ∧ F (-x) n = -(scalarPow (-1) n * F x n) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [U_next, U_next, F_next, F_next, ih.1, ih.2, scalarPow]
    constructor
    · exact poly_eq_of_norm (values [x,U x n,F x n,scalarPow (-1) n])
        (2*(-var 0)*(var 3*var 1) - -(var 3*var 2))
        (var 3*(-1)*(2*var 0*var 1-var 2)) rfl
    · rw [imul_neg, imul_one, ineg_mul, ineg_neg]

theorem T_reflect (x : Int) (n : Nat) : T (-x) n = scalarPow (-1) n * T x n := by
  unfold T
  rw [(reflect_state x n).1, (reflect_state x n).2, imul_sub, ineg_mul, imul_neg, ineg_neg,
    ← imul_assoc x, imul_comm x (scalarPow _ _), imul_assoc]

theorem upper_edge_state (n : Nat) : U 1 n = Int.ofNat n + 1 ∧ F 1 n = Int.ofNat n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [U_next, F_next, ih.1, ih.2]
    refine ⟨?_,rfl⟩
    exact poly_eq_of_norm (values [Int.ofNat n])
      (2*1*(var 0+1)-var 0) (var 0+1+1) rfl

theorem T_upper (n : Nat) : T 1 n = 1 := by
  unfold T
  rw [(upper_edge_state n).1, (upper_edge_state n).2, ione_mul, iadd_comm,
    Int.sub_eq_add_neg, iadd_assoc, iadd_neg_right, iadd_zero]

theorem T_lower (n : Nat) : T (-1) n = scalarPow (-1) n := by
  rw [T_reflect, T_upper, imul_one]

theorem U_lower (n : Nat) : U (-1) n = scalarPow (-1) n * (Int.ofNat n+1) := by
  rw [(reflect_state 1 n).1, (upper_edge_state n).1]

theorem edge_nilpotent (h : SL M) (t : tr M = 2) : (M-eye)*(M-eye) = null := by
  unfold SL at h
  rw [sub_mul, mul_sub, eye_mul, mul_eye, square_reduce, h, t, scale_one]
  change diff (diff (diff _ _) _) _ = null
  have q (a b : Int) : 2*a-b-a-(a-b) = 0 :=
    poly_eq_of_norm (values [a,b]) (2*var 0-var 1-var 0-(var 0-var 1)) 0 rfl
  apply mat_ext <;> exact q _ _

theorem jordan_growth (h : SL M) (t : tr M = 2) (n : Nat) :
    power M n = eye + scale (Int.ofNat n) (M-eye) := by
  cases n with
  | zero =>
    change eye = plus eye (scale 0 _)
    rw [scale_zero]
    rfl
  | succ n =>
    rw [floquet h (x := 1) t, (upper_edge_state n).1, (upper_edge_state n).2]
    change diff _ _ = plus eye (scale (Int.ofNat n+1) (diff M eye))
    have q (a b k : Int) : (k+1)*a - k*b = b + (k+1)*(a-b) :=
      poly_eq_of_norm (values [a,b,k])
        ((var 2+1)*var 0-var 2*var 1) (var 1+(var 2+1)*(var 0-var 1)) rfl
    apply mat_ext <;> exact q _ _ _

theorem upper_edge_trace (h : SL M) (t : tr M = 2) (n : Nat) : tr (power M n) = 2 := by
  rw [floquet_trace h (x := 1) t, T_upper, imul_one]

theorem lower_edge_trace (h : SL M) (t : tr M = -2) (n : Nat) :
    tr (power M n) = 2 * scalarPow (-1) n := by
  have q : tr M = 2 * (-1) := by rw [imul_neg, imul_one, t]
  rw [floquet_trace h q, T_lower]

theorem lower_jordan (h : SL M) (t : tr M = -2) (n : Nat) :
    power M (n+1) = scale (scalarPow (-1) n)
      (scale (Int.ofNat n + 1) M + scale (Int.ofNat n) eye) := by
  have q : tr M = 2 * (-1) := by rw [imul_neg, imul_one, t]
  rw [floquet h q, U_lower, (reflect_state 1 n).2, (upper_edge_state n).2]
  change diff _ _ = scale _ (plus _ _)
  apply mat_ext <;> dsimp only [diff, plus, scale] <;>
    rw [ineg_mul, Int.sub_eq_add_neg, ineg_neg, imul_assoc, imul_assoc, ← imul_add]

theorem centre_square (h : SL M) (t : tr M = 0) : M*M = scale (-1) eye := by
  unfold SL at h
  rw [square_reduce, t, h, scale_zero, scale_one]
  change diff null eye = _
  rfl

theorem centre_period (h : SL M) (t : tr M = 0) (n : Nat) :
    power M (n+4) = power M n := by
  have e : power M 2 = M*M := by rw [power, power_one]
  rw [power_add, show power M 4 = power M 2 * power M 2 from power_add M 2 2, e,
    centre_square h t, scale_mul, eye_mul, scale_scale,
    show (-1 : Int)*(-1) = 1 from rfl, scale_one, mul_eye]

/-! ## Column transport, oriented area and the invariant quadratic form -/

structure Column where
  u : Int
  v : Int

def act (A : Mat) (p : Column) : Column :=
  ⟨A.a*p.u + A.b*p.v, A.c*p.u + A.d*p.v⟩

def wedge (p q : Column) := p.u*q.v - p.v*q.u
def invariantForm (A : Mat) (p : Column) := wedge p (act A p)

theorem act_eye (p : Column) : act eye p = p := by
  dsimp only [act, eye]
  rw [ione_mul, izero_mul, izero_mul, ione_mul, iadd_zero, izero_add]

theorem act_product (A B : Mat) (p : Column) : act (A*B) p = act A (act B p) := by
  change act (mul A B) p = _
  dsimp only [act, mul]
  rw [dot_assoc, dot_assoc]

theorem act_inverse (h : SL M) (p : Column) : act (adj M) (act M p) = p := by
  rw [← act_product, sl_left_inverse h, act_eye]

theorem act_injective (h : SL M) {p q : Column} (e : act M p = act M q) : p = q := by
  rw [← act_inverse h p, e, act_inverse h]

theorem wedge_transport (A : Mat) (p q : Column) :
    wedge (act A p) (act A q) = det A * wedge p q :=
  poly_eq_of_norm (values [A.a,A.b,A.c,A.d,p.u,p.v,q.u,q.v])
    ((var 0*var 4 + var 1*var 5)*(var 2*var 6 + var 3*var 7) -
     (var 2*var 4 + var 3*var 5)*(var 0*var 6 + var 1*var 7))
    ((var 0*var 3 - var 1*var 2)*(var 4*var 7 - var 5*var 6)) rfl

theorem wedge_adjoint (A : Mat) (p q : Column) :
    wedge (act A p) q = wedge p (act (adj A) q) :=
  poly_eq_of_norm (values [A.a,A.b,A.c,A.d,p.u,p.v,q.u,q.v])
    ((var 0*var 4 + var 1*var 5)*var 7 - (var 2*var 4 + var 3*var 5)*var 6)
    (var 4*((-var 2)*var 6 + var 0*var 7) - var 5*(var 3*var 6 + (-var 1)*var 7)) rfl

theorem wedge_power (h : SL M) (n : Nat) (p q : Column) :
    wedge (act (power M n) p) (act (power M n) q) = wedge p q := by
  rw [wedge_transport, show det (power M n) = 1 from sl_power h n, ione_mul]

theorem invariant_expansion (A : Mat) (p : Column) :
    invariantForm A p = A.c*p.u*p.u + (A.d-A.a)*p.u*p.v - A.b*p.v*p.v :=
  poly_eq_of_norm (values [A.a,A.b,A.c,A.d,p.u,p.v])
    (var 4*(var 2*var 4+var 3*var 5)-var 5*(var 0*var 4+var 1*var 5))
    (var 2*var 4*var 4 + (var 3-var 0)*var 4*var 5 - var 1*var 5*var 5) rfl

theorem invariant_discriminant (A : Mat) :
    (A.d-A.a)*(A.d-A.a) - 4*A.c*(-A.b) = tr A*tr A - 4*det A :=
  poly_eq_of_norm (values [A.a,A.b,A.c,A.d])
    ((var 3-var 0)*(var 3-var 0)-4*var 2*(-var 1))
    ((var 0+var 3)*(var 0+var 3)-4*(var 0*var 3-var 1*var 2)) rfl

theorem invariant_transport (A : Mat) (p : Column) :
    invariantForm A (act A p) = det A * invariantForm A p :=
  wedge_transport A p (act A p)

theorem invariant_power (h : SL M) (n : Nat) (p : Column) :
    invariantForm M (act (power M n) p) = invariantForm M p := by
  induction n with
  | zero => rw [power, act_eye]
  | succ n ih =>
    rw [power_succ_left, act_product, invariant_transport, show det M = 1 from h, ione_mul, ih]

theorem invariant_reverse (A : Mat) (p : Column) :
    invariantForm (adj A) p = -invariantForm A p := by
  unfold invariantForm
  rw [← wedge_adjoint]
  unfold wedge
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, ineg_add, ineg_neg, iadd_comm,
    imul_comm p.u, imul_comm p.v]

theorem invariant_conjugate (h : SL M) (A : Mat) (p : Column) :
    invariantForm (conjBy M A) (act M p) = invariantForm A p := by
  unfold invariantForm conjBy
  rw [act_product, act_inverse h, act_product, wedge_transport, show det M = 1 from h, ione_mul]

theorem invariant_floquet (h : SL M) (t : tr M = 2*x) (n : Nat) (p : Column) :
    invariantForm (power M n) p = F x n * invariantForm M p := by
  cases n with
  | zero =>
    rw [power, show F x 0 = 0 from rfl, izero_mul]
    unfold invariantForm
    rw [act_eye]
    unfold wedge
    rw [imul_comm, isub_self]
  | succ n =>
    rw [floquet h t, F_next, invariant_expansion, invariant_expansion M]
    exact poly_eq_of_norm (values [M.a,M.b,M.c,M.d,p.u,p.v,U x n,F x n])
      ((var 6*var 2-var 7*0)*var 4*var 4 +
       (var 6*var 3-var 7*1-(var 6*var 0-var 7*1))*var 4*var 5 -
       (var 6*var 1-var 7*0)*var 5*var 5)
      (var 6*(var 2*var 4*var 4 + (var 3-var 0)*var 4*var 5 - var 1*var 5*var 5)) rfl

theorem companion_invariant (x : Int) (p : Column) :
    invariantForm (companion x) p = p.u*p.u - 2*x*p.u*p.v + p.v*p.v :=
  poly_eq_of_norm (values [x,p.u,p.v])
    (var 1*(1*var 1+0*var 2)-var 2*(2*var 0*var 1+(-1)*var 2))
    (var 1*var 1-2*var 0*var 1*var 2+var 2*var 2) rfl

/-! ## Repeated cells and transmission

The two squares in the excess isolate the anisotropic part of a transfer
matrix. Subtracting any scalar matrix leaves both coordinates unchanged.
Consequently it is U(N-1)^2 that multiplies the excess of an N-cell stack.
-/

def excess (A : Mat) := (A.a-A.d)*(A.a-A.d) + (A.b+A.c)*(A.b+A.c)
def energy (A : Mat) := tr (transpose A * A)

theorem excess_nonneg (A : Mat) : 0 ≤ excess A :=
  ile_add_nonneg (isq_nonneg_af _) (isq_nonneg_af _)

theorem energy_decomposition (A : Mat) : energy A = 2*det A + excess A :=
  poly_eq_of_norm (values [A.a,A.b,A.c,A.d])
    (var 0*var 0+var 2*var 2+(var 1*var 1+var 3*var 3))
    (2*(var 0*var 3-var 1*var 2) +
      ((var 0-var 3)*(var 0-var 3)+(var 1+var 2)*(var 1+var 2))) rfl

theorem energy_bound (h : SL M) : 2 ≤ energy M := by
  have e := iadd_le_iadd_af (ile_refl_af 2) (excess_nonneg M)
  rw [iadd_zero] at e
  rw [energy_decomposition, show det M = 1 from h, imul_one]
  exact e

theorem energy_reverse (A : Mat) : energy (adj A) = energy A :=
  poly_eq_of_norm (values [A.a,A.b,A.c,A.d])
    (var 3*var 3 + (-var 2)*(-var 2) + ((-var 1)*(-var 1) + var 0*var 0))
    (var 0*var 0 + var 2*var 2 + (var 1*var 1 + var 3*var 3)) rfl

theorem excess_affine (A : Mat) (s t : Int) :
    excess (scale s A - scale t eye) = s*s*excess A := by
  change excess (diff _ _) = _
  dsimp only [excess, diff, scale, eye]
  have e (a b : Int) : s*a-t*1-(s*b-t*1) = s*(a-b) :=
    poly_eq_of_norm (values [a,b,s,t])
      (var 2*var 0-var 3*1-(var 2*var 1-var 3*1)) (var 2*(var 0-var 1)) rfl
  have f (a b : Int) : s*a-t*0+(s*b-t*0) = s*(a+b) :=
    poly_eq_of_norm (values [a,b,s,t])
      (var 2*var 0-var 3*0+(var 2*var 1-var 3*0)) (var 2*(var 0+var 1)) rfl
  rw [e, f, imul_four_swap, imul_four_swap s (A.b+A.c), ← imul_add]

theorem excess_floquet (h : SL M) (t : tr M = 2*x) (n : Nat) :
    excess (power M n) = F x n * F x n * excess M := by
  cases n with
  | zero => rw [show F x 0 = 0 from rfl, izero_mul, izero_mul]; rfl
  | succ n => rw [floquet h t, excess_affine, F_next]

theorem edge_energy (h : SL M) (t : tr M = 2) (n : Nat) :
    energy (power M n) = 2 + Int.ofNat n * Int.ofNat n * excess M := by
  rw [energy_decomposition, show det (power M n) = 1 from sl_power h n,
    imul_one, excess_floquet h (x := 1) t, (upper_edge_state n).2]

theorem transparent_stack (h : SL M) (t : tr M = 2*x) (n : Nat) (e : excess M = 0) :
    energy (power M n) = 2 := by
  rw [energy_decomposition, show det (power M n) = 1 from sl_power h n,
    imul_one, excess_floquet h t, e, imul_zero, iadd_zero]

/-- Drift and a point interaction. The product acts from right to left. -/
def gap (d : Int) : Mat := ⟨1,d,0,1⟩
def scatter (k : Int) : Mat := ⟨1,0,-k,1⟩
def cell (d k : Int) := gap d * scatter k

theorem gap_merge (d e : Int) : gap d * gap e = gap (d+e) := by
  change mul (gap d) (gap e) = _
  dsimp only [mul, gap]
  rw [imul_zero, iadd_zero, ione_mul e, imul_one d, iadd_comm e, izero_mul e, izero_add]
  rfl

theorem scatter_merge (k j : Int) : scatter k * scatter j = scatter (k+j) := by
  change mul (scatter k) (scatter j) = _
  dsimp only [mul, scatter]
  rw [izero_mul (-j), iadd_zero, imul_one (-k), ione_mul (-j), ineg_add,
    imul_zero (-k), izero_add]
  rfl

theorem gap_power (d : Int) (n : Nat) : power (gap d) n = gap (Int.ofNat n*d) := by
  induction n with
  | zero => rw [show Int.ofNat 0 = 0 from rfl, izero_mul]; rfl
  | succ n ih =>
    rw [power, ih, gap_merge, show Int.ofNat (n+1) = Int.ofNat n + 1 from rfl, iadd_mul,
      ione_mul]

theorem scatter_power (k : Int) (n : Nat) :
    power (scatter k) n = scatter (Int.ofNat n*k) := by
  induction n with
  | zero => rw [show Int.ofNat 0 = 0 from rfl, izero_mul]; rfl
  | succ n ih =>
    rw [power, ih, scatter_merge, show Int.ofNat (n+1) = Int.ofNat n + 1 from rfl, iadd_mul,
      ione_mul]

theorem cell_entries (d k : Int) : cell d k = ⟨1-d*k, d, -k, 1⟩ := by
  change mul (gap d) (scatter k) = _
  dsimp only [gap, scatter, mul]
  rw [imul_neg, imul_one d, ione_mul (-k)]
  change Mat.mk (1 + -(d*k)) (0+d) (0 + -k) 1 = _
  rw [izero_add, izero_add]
  rfl

theorem cell_sl (d k : Int) : SL (cell d k) := by
  unfold SL
  rw [cell_entries]
  exact poly_eq_of_norm (values [d,k])
    ((1-var 0*var 1)*1-var 0*(-var 1)) 1 rfl

theorem cell_trace (d k : Int) : tr (cell d k) = 2 - d*k := by
  rw [cell_entries]
  exact poly_eq_of_norm (values [d*k]) (1-var 0+1) (2-var 0) rfl

theorem cell_excess (d k : Int) : excess (cell d k) = d*d*(k*k) + (d-k)*(d-k) := by
  rw [cell_entries]
  exact poly_eq_of_norm (values [d,k])
    ((1-var 0*var 1-1)*(1-var 0*var 1-1) + (var 0+ -var 1)*(var 0+ -var 1))
    (var 0*var 0*(var 1*var 1)+(var 0-var 1)*(var 0-var 1)) rfl

theorem cell_discriminant (d k : Int) :
    tr (cell d k)*tr (cell d k) - 4 = d*k*(d*k-4) := by
  rw [cell_trace]
  exact poly_eq_of_norm (values [d*k]) ((2-var 0)*(2-var 0)-4) (var 0*(var 0-4)) rfl

theorem cell_reverse (d k : Int) : adj (cell d k) = scatter (-k) * gap (-d) := by
  unfold cell
  rw [adj_product]
  rfl

theorem cell_period_four {d k : Int} (e : d*k = 2) (n : Nat) :
    power (cell d k) (n+4) = power (cell d k) n := by
  apply centre_period (cell_sl d k)
  rw [cell_trace, e, isub_self]

theorem cell_stack_energy {d k : Int} (t : 2-d*k = 2*x) (n : Nat) :
    energy (power (cell d k) n) =
      2 + F x n * F x n * (d*d*(k*k) + (d-k)*(d-k)) := by
  have h := cell_sl d k
  rw [energy_decomposition, show det (power (cell d k) n) = 1 from sl_power h n,
    imul_one, excess_floquet h ((cell_trace d k).trans t), cell_excess]

end ExactCert4.Transfer
