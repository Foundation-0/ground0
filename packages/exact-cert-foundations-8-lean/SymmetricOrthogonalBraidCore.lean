-- SPDX-License-Identifier: Apache-2.0
import QuantizationAttentionRingCore

/-!
# Symmetric functions, orthogonal polynomials and braid actions

All polynomial arguments are over the integers. Newton's identities apply
to arbitrary lists with repetitions. The three families e, h and p count
respectively strict index tuples, weak index tuples and powers at one
index. Inserting x either skips it, uses it once or allows it to recur.
-/

namespace ExactCert8.Spectral

open PExpr Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

/-! ## Symmetric functions through degree six -/

def e1 : List Int → Int
  | [] => 0
  | x :: xs => e1 xs + x

def e2 : List Int → Int
  | [] => 0
  | x :: xs => e2 xs + x*e1 xs

def e3 : List Int → Int
  | [] => 0
  | x :: xs => e3 xs + x*e2 xs

def e4 : List Int → Int
  | [] => 0
  | x :: xs => e4 xs + x*e3 xs

def e5 : List Int → Int
  | [] => 0
  | x :: xs => e5 xs + x*e4 xs

def e6 : List Int → Int
  | [] => 0
  | x :: xs => e6 xs + x*e5 xs

def p1 : List Int → Int
  | [] => 0
  | x :: xs => p1 xs + x

def p2 : List Int → Int
  | [] => 0
  | x :: xs => p2 xs + x*x

def p3 : List Int → Int
  | [] => 0
  | x :: xs => p3 xs + x*x*x

def p4 : List Int → Int
  | [] => 0
  | x :: xs => p4 xs + x*x*x*x

def p5 : List Int → Int
  | [] => 0
  | x :: xs => p5 xs + x*x*x*x*x

def p6 : List Int → Int
  | [] => 0
  | x :: xs => p6 xs + x*x*x*x*x*x

def h1 : List Int → Int
  | [] => 0
  | x :: xs => h1 xs + x

def h2 : List Int → Int
  | [] => 0
  | x :: xs => h2 xs + x*h1 (x :: xs)

def h3 : List Int → Int
  | [] => 0
  | x :: xs => h3 xs + x*h2 (x :: xs)

def h4 : List Int → Int
  | [] => 0
  | x :: xs => h4 xs + x*h3 (x :: xs)

def h5 : List Int → Int
  | [] => 0
  | x :: xs => h5 xs + x*h4 (x :: xs)

def h6 : List Int → Int
  | [] => 0
  | x :: xs => h6 xs + x*h5 (x :: xs)

theorem newton_1 (xs : List Int) :
    e1 xs = p1 xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    apply isub_eq_zero_iff.mp
    calc
      _ = e1 xs-(p1 xs) := by
        exact poly_eq_of_norm (values [x, e1 xs, p1 xs])
          ((var 1+var 0)-((var 2+var 0)))
          (var 1-(var 2)) rfl
      _ = 0 := by
        exact isub_eq_zero_iff.mpr ih

theorem newton_2 (xs : List Int) :
    2*e2 xs = e1 xs*p1 xs-p2 xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    apply isub_eq_zero_iff.mp
    calc
      _ = 2*e2 xs-(e1 xs*p1 xs-p2 xs)+x*(e1 xs-(p1 xs)) := by
        exact poly_eq_of_norm (values [x, e1 xs, e2 xs, p1 xs, p2 xs])
          (2*(var 2+var 0*var 1)-((var 1+var 0)*(var 3+var 0)-(var 4+var 0*var 0)))
          (2*var 2-(var 1*var 3-var 4)+var 0*(var 1-(var 3))) rfl
      _ = 0 := by
        rw [isub_eq_zero_iff.mpr ih, isub_eq_zero_iff.mpr (newton_1 xs), imul_zero, iadd_zero]

theorem newton_3 (xs : List Int) :
    3*e3 xs = e2 xs*p1 xs-e1 xs*p2 xs+p3 xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    apply isub_eq_zero_iff.mp
    calc
      _ = 3*e3 xs-(e2 xs*p1 xs-e1 xs*p2 xs+p3 xs)+x*(2*e2 xs-(e1 xs*p1 xs-p2 xs)) := by
        exact poly_eq_of_norm (values [x, e1 xs, e2 xs, e3 xs, p1 xs, p2 xs, p3 xs])
          (3*(var 3+var 0*var 2)-((var 2+var 0*var 1)*(var 4+var 0)-(var 1+var 0)*(var 5+var 0*
           var 0)+(var 6+var 0*var 0*var 0)))
          (3*var 3-(var 2*var 4-var 1*var 5+var 6)+var 0*(2*var 2-(var 1*var 4-var 5))) rfl
      _ = 0 := by
        rw [isub_eq_zero_iff.mpr ih, isub_eq_zero_iff.mpr (newton_2 xs), imul_zero, iadd_zero]

theorem newton_4 (xs : List Int) :
    4*e4 xs = e3 xs*p1 xs-e2 xs*p2 xs+e1 xs*p3 xs-p4 xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    apply isub_eq_zero_iff.mp
    calc
      _ = 4*e4 xs-(e3 xs*p1 xs-e2 xs*p2 xs+e1 xs*p3 xs-p4 xs)+x*(3*e3 xs-(e2 xs*p1 xs-e1 xs*p2 xs+p3 xs)) := by
        exact poly_eq_of_norm (values [x, e1 xs, e2 xs, e3 xs, e4 xs, p1 xs, p2 xs, p3 xs, p4 xs])
          (4*(var 4+var 0*var 3)-((var 3+var 0*var 2)*(var 5+var 0)-(var 2+var 0*var 1)*(var 6+var 0*
           var 0)+(var 1+var 0)*(var 7+var 0*var 0*var 0)-(var 8+var 0*var 0*var 0*var 0)))
          (4*var 4-(var 3*var 5-var 2*var 6+var 1*var 7-var 8)+var 0*(3*var 3-(var 2*var 5-var 1*
           var 6+var 7))) rfl
      _ = 0 := by
        rw [isub_eq_zero_iff.mpr ih, isub_eq_zero_iff.mpr (newton_3 xs), imul_zero, iadd_zero]

theorem newton_5 (xs : List Int) :
    5*e5 xs = e4 xs*p1 xs-e3 xs*p2 xs+e2 xs*p3 xs-e1 xs*p4 xs+p5 xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    apply isub_eq_zero_iff.mp
    calc
      _ = 5*e5 xs-(e4 xs*p1 xs-e3 xs*p2 xs+e2 xs*p3 xs-e1 xs*p4 xs+p5 xs)+x*(4*e4 xs-(e3 xs*p1 xs-
          e2 xs*p2 xs+e1 xs*p3 xs-p4 xs)) := by
        exact poly_eq_of_norm (values [x, e1 xs, e2 xs, e3 xs, e4 xs, e5 xs, p1 xs, p2 xs, p3 xs, p4 xs, p5 xs])
          (5*(var 5+var 0*var 4)-((var 4+var 0*var 3)*(var 6+var 0)-(var 3+var 0*var 2)*(var 7+var 0*
           var 0)+(var 2+var 0*var 1)*(var 8+var 0*var 0*var 0)-(var 1+var 0)*(var 9+var 0*var 0*
           var 0*var 0)+(var 10+var 0*var 0*var 0*var 0*var 0)))
          (5*var 5-(var 4*var 6-var 3*var 7+var 2*var 8-var 1*var 9+var 10)+var 0*(4*var 4-(var 3*
           var 6-var 2*var 7+var 1*var 8-var 9))) rfl
      _ = 0 := by
        rw [isub_eq_zero_iff.mpr ih, isub_eq_zero_iff.mpr (newton_4 xs), imul_zero, iadd_zero]

theorem newton_6 (xs : List Int) :
    6*e6 xs = e5 xs*p1 xs-e4 xs*p2 xs+e3 xs*p3 xs-e2 xs*p4 xs+e1 xs*p5 xs-p6 xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    apply isub_eq_zero_iff.mp
    calc
      _ = 6*e6 xs-(e5 xs*p1 xs-e4 xs*p2 xs+e3 xs*p3 xs-e2 xs*p4 xs+e1 xs*p5 xs-p6 xs)+x*(5*e5 xs-
          (e4 xs*p1 xs-e3 xs*p2 xs+e2 xs*p3 xs-e1 xs*p4 xs+p5 xs)) := by
        exact poly_eq_of_norm (values [x, e1 xs, e2 xs, e3 xs, e4 xs, e5 xs, e6 xs, p1 xs, p2 xs,
            p3 xs, p4 xs, p5 xs, p6 xs])
          (6*(var 6+var 0*var 5)-((var 5+var 0*var 4)*(var 7+var 0)-(var 4+var 0*var 3)*(var 8+var 0*
           var 0)+(var 3+var 0*var 2)*(var 9+var 0*var 0*var 0)-(var 2+var 0*var 1)*(var 10+var 0*
           var 0*var 0*var 0)+(var 1+var 0)*(var 11+var 0*var 0*var 0*var 0*var 0)-(var 12+var 0*
           var 0*var 0*var 0*var 0*var 0)))
          (6*var 6-(var 5*var 7-var 4*var 8+var 3*var 9-var 2*var 10+var 1*var 11-var 12)+var 0*(5*
           var 5-(var 4*var 7-var 3*var 8+var 2*var 9-var 1*var 10+var 11))) rfl
      _ = 0 := by
        rw [isub_eq_zero_iff.mpr ih, isub_eq_zero_iff.mpr (newton_5 xs), imul_zero, iadd_zero]

theorem complete_1 (xs : List Int) :
    h1 xs = e1 xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    apply isub_eq_zero_iff.mp
    calc
      _ = h1 xs-(e1 xs) := by
        exact poly_eq_of_norm (values [x, e1 xs, h1 xs])
          ((var 2+var 0)-((var 1+var 0)))
          (var 2-(var 1)) rfl
      _ = 0 := by
        exact isub_eq_zero_iff.mpr ih

theorem complete_2 (xs : List Int) :
    h2 xs = e1 xs*h1 xs-e2 xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    apply isub_eq_zero_iff.mp
    calc
      _ = h2 xs-(e1 xs*h1 xs-e2 xs) := by
        exact poly_eq_of_norm (values [x, e1 xs, e2 xs, h1 xs, h2 xs])
          ((var 4+var 0*(var 3+var 0))-((var 1+var 0)*(var 3+var 0)-(var 2+var 0*var 1)))
          (var 4-(var 1*var 3-var 2)) rfl
      _ = 0 := by
        exact isub_eq_zero_iff.mpr ih

theorem complete_3 (xs : List Int) :
    h3 xs = e1 xs*h2 xs-e2 xs*h1 xs+e3 xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    apply isub_eq_zero_iff.mp
    calc
      _ = h3 xs-(e1 xs*h2 xs-e2 xs*h1 xs+e3 xs) := by
        exact poly_eq_of_norm (values [x, e1 xs, e2 xs, e3 xs, h1 xs, h2 xs, h3 xs])
          ((var 6+var 0*(var 5+var 0*(var 4+var 0)))-((var 1+var 0)*(var 5+var 0*(var 4+var 0))-
           (var 2+var 0*var 1)*(var 4+var 0)+(var 3+var 0*var 2)))
          (var 6-(var 1*var 5-var 2*var 4+var 3)) rfl
      _ = 0 := by
        exact isub_eq_zero_iff.mpr ih

theorem complete_4 (xs : List Int) :
    h4 xs = e1 xs*h3 xs-e2 xs*h2 xs+e3 xs*h1 xs-e4 xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    apply isub_eq_zero_iff.mp
    calc
      _ = h4 xs-(e1 xs*h3 xs-e2 xs*h2 xs+e3 xs*h1 xs-e4 xs) := by
        exact poly_eq_of_norm (values [x, e1 xs, e2 xs, e3 xs, e4 xs, h1 xs, h2 xs, h3 xs, h4 xs])
          ((var 8+var 0*(var 7+var 0*(var 6+var 0*(var 5+var 0))))-((var 1+var 0)*(var 7+var 0*
           (var 6+var 0*(var 5+var 0)))-(var 2+var 0*var 1)*(var 6+var 0*(var 5+var 0))+(var 3+var 0*
           var 2)*(var 5+var 0)-(var 4+var 0*var 3)))
          (var 8-(var 1*var 7-var 2*var 6+var 3*var 5-var 4)) rfl
      _ = 0 := by
        exact isub_eq_zero_iff.mpr ih

theorem complete_5 (xs : List Int) :
    h5 xs = e1 xs*h4 xs-e2 xs*h3 xs+e3 xs*h2 xs-e4 xs*h1 xs+e5 xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    apply isub_eq_zero_iff.mp
    calc
      _ = h5 xs-(e1 xs*h4 xs-e2 xs*h3 xs+e3 xs*h2 xs-e4 xs*h1 xs+e5 xs) := by
        exact poly_eq_of_norm (values [x, e1 xs, e2 xs, e3 xs, e4 xs, e5 xs, h1 xs, h2 xs, h3 xs, h4 xs, h5 xs])
          ((var 10+var 0*(var 9+var 0*(var 8+var 0*(var 7+var 0*(var 6+var 0)))))-((var 1+var 0)*
           (var 9+var 0*(var 8+var 0*(var 7+var 0*(var 6+var 0))))-(var 2+var 0*var 1)*(var 8+var 0*
           (var 7+var 0*(var 6+var 0)))+(var 3+var 0*var 2)*(var 7+var 0*(var 6+var 0))-(var 4+var 0*
           var 3)*(var 6+var 0)+(var 5+var 0*var 4)))
          (var 10-(var 1*var 9-var 2*var 8+var 3*var 7-var 4*var 6+var 5)) rfl
      _ = 0 := by
        exact isub_eq_zero_iff.mpr ih

theorem complete_6 (xs : List Int) :
    h6 xs = e1 xs*h5 xs-e2 xs*h4 xs+e3 xs*h3 xs-e4 xs*h2 xs+e5 xs*h1 xs-e6 xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    apply isub_eq_zero_iff.mp
    calc
      _ = h6 xs-(e1 xs*h5 xs-e2 xs*h4 xs+e3 xs*h3 xs-e4 xs*h2 xs+e5 xs*h1 xs-e6 xs) := by
        exact poly_eq_of_norm (values [x, e1 xs, e2 xs, e3 xs, e4 xs, e5 xs, e6 xs, h1 xs, h2 xs,
            h3 xs, h4 xs, h5 xs, h6 xs])
          ((var 12+var 0*(var 11+var 0*(var 10+var 0*(var 9+var 0*(var 8+var 0*(var 7+var 0))))))-
           ((var 1+var 0)*(var 11+var 0*(var 10+var 0*(var 9+var 0*(var 8+var 0*(var 7+var 0)))))-
           (var 2+var 0*var 1)*(var 10+var 0*(var 9+var 0*(var 8+var 0*(var 7+var 0))))+(var 3+var 0*
           var 2)*(var 9+var 0*(var 8+var 0*(var 7+var 0)))-(var 4+var 0*var 3)*(var 8+var 0*(var 7+
           var 0))+(var 5+var 0*var 4)*(var 7+var 0)-(var 6+var 0*var 5)))
          (var 12-(var 1*var 11-var 2*var 10+var 3*var 9-var 4*var 8+var 5*var 7-var 6)) rfl
      _ = 0 := by
        exact isub_eq_zero_iff.mpr ih

/-! ## Elimination of the lower moments -/

theorem power_2 (xs : List Int) :
    p2 xs = -2*e2 xs+e1 xs*e1 xs := by
  have h := newton_2 xs
  rw [← newton_1] at h
  apply isub_eq_zero_iff.mp
  calc
    _ = 2*e2 xs-(e1 xs*(e1 xs)-p2 xs) := by
      exact poly_eq_of_norm (values [e1 xs, e2 xs, p2 xs])
        (var 2-(-2*var 1+var 0*var 0))
        (2*var 1-(var 0*(var 0)-var 2)) rfl
    _ = 0 := isub_eq_zero_iff.mpr h

theorem power_3 (xs : List Int) :
    p3 xs = 3*e3 xs-3*e2 xs*e1 xs+e1 xs*e1 xs*e1 xs := by
  have h := newton_3 xs
  rw [power_2, ← newton_1] at h
  apply isub_eq_zero_iff.mp
  calc
    _ = (e2 xs*(e1 xs)-e1 xs*(-2*e2 xs+e1 xs*e1 xs)+p3 xs)-3*e3 xs := by
      exact poly_eq_of_norm (values [e1 xs, e2 xs, e3 xs, p3 xs])
        (var 3-(3*var 2-3*var 1*var 0+var 0*var 0*var 0))
        ((var 1*(var 0)-var 0*(-2*var 1+var 0*var 0)+var 3)-3*var 2) rfl
    _ = 0 := isub_eq_zero_iff.mpr h.symm

theorem power_4 (xs : List Int) :
    p4 xs = -4*e4 xs+4*e3 xs*e1 xs+2*e2 xs*e2 xs-4*e2 xs*e1 xs*e1 xs+e1 xs*e1 xs*e1 xs*e1 xs := by
  have h := newton_4 xs
  rw [power_3, power_2, ← newton_1] at h
  apply isub_eq_zero_iff.mp
  calc
    _ = 4*e4 xs-(e3 xs*(e1 xs)-e2 xs*(-2*e2 xs+e1 xs*e1 xs)+e1 xs*(3*e3 xs-3*e2 xs*e1 xs+
        e1 xs*e1 xs*e1 xs)-p4 xs) := by
      exact poly_eq_of_norm (values [e1 xs, e2 xs, e3 xs, e4 xs, p4 xs])
        (var 4-(-4*var 3+4*var 2*var 0+2*var 1*var 1-4*var 1*var 0*var 0+var 0*var 0*var 0*var 0))
        (4*var 3-(var 2*(var 0)-var 1*(-2*var 1+var 0*var 0)+var 0*(3*var 2-3*var 1*var 0+var 0*
         var 0*var 0)-var 4)) rfl
    _ = 0 := isub_eq_zero_iff.mpr h

theorem power_5 (xs : List Int) :
    p5 xs = 5*e5 xs-5*e4 xs*e1 xs-5*e3 xs*e2 xs+5*e3 xs*e1 xs*e1 xs+5*e2 xs*e2 xs*e1 xs-
        5*e2 xs*e1 xs*e1 xs*e1 xs+e1 xs*e1 xs*e1 xs*e1 xs*e1 xs := by
  have h := newton_5 xs
  rw [power_4, power_3, power_2, ← newton_1] at h
  apply isub_eq_zero_iff.mp
  calc
    _ = (e4 xs*(e1 xs)-e3 xs*(-2*e2 xs+e1 xs*e1 xs)+e2 xs*(3*e3 xs-3*e2 xs*e1 xs+e1 xs*e1 xs*e1 xs)-
        e1 xs*(-4*e4 xs+4*e3 xs*e1 xs+2*e2 xs*e2 xs-4*e2 xs*e1 xs*e1 xs+e1 xs*e1 xs*e1 xs*e1 xs)+p5 xs)-
        5*e5 xs := by
      exact poly_eq_of_norm (values [e1 xs, e2 xs, e3 xs, e4 xs, e5 xs, p5 xs])
        (var 5-(5*var 4-5*var 3*var 0-5*var 2*var 1+5*var 2*var 0*var 0+5*var 1*var 1*var 0-5*
         var 1*var 0*var 0*var 0+var 0*var 0*var 0*var 0*var 0))
        ((var 3*(var 0)-var 2*(-2*var 1+var 0*var 0)+var 1*(3*var 2-3*var 1*var 0+var 0*var 0*
         var 0)-var 0*(-4*var 3+4*var 2*var 0+2*var 1*var 1-4*var 1*var 0*var 0+var 0*var 0*var 0*
         var 0)+var 5)-5*var 4) rfl
    _ = 0 := isub_eq_zero_iff.mpr h.symm

theorem power_6 (xs : List Int) :
    p6 xs = -6*e6 xs+6*e5 xs*e1 xs+6*e4 xs*e2 xs-6*e4 xs*e1 xs*e1 xs+3*e3 xs*e3 xs-12*e3 xs*e2 xs*e1 xs+
        6*e3 xs*e1 xs*e1 xs*e1 xs-2*e2 xs*e2 xs*e2 xs+9*e2 xs*e2 xs*e1 xs*e1 xs-
        6*e2 xs*e1 xs*e1 xs*e1 xs*e1 xs+e1 xs*e1 xs*e1 xs*e1 xs*e1 xs*e1 xs := by
  have h := newton_6 xs
  rw [power_5, power_4, power_3, power_2, ← newton_1] at h
  apply isub_eq_zero_iff.mp
  calc
    _ = 6*e6 xs-(e5 xs*(e1 xs)-e4 xs*(-2*e2 xs+e1 xs*e1 xs)+e3 xs*(3*e3 xs-3*e2 xs*e1 xs+
        e1 xs*e1 xs*e1 xs)-e2 xs*(-4*e4 xs+4*e3 xs*e1 xs+2*e2 xs*e2 xs-4*e2 xs*e1 xs*e1 xs+
        e1 xs*e1 xs*e1 xs*e1 xs)+e1 xs*(5*e5 xs-5*e4 xs*e1 xs-5*e3 xs*e2 xs+5*e3 xs*e1 xs*e1 xs+
        5*e2 xs*e2 xs*e1 xs-5*e2 xs*e1 xs*e1 xs*e1 xs+e1 xs*e1 xs*e1 xs*e1 xs*e1 xs)-p6 xs) := by
      exact poly_eq_of_norm (values [e1 xs, e2 xs, e3 xs, e4 xs, e5 xs, e6 xs, p6 xs])
        (var 6-(-6*var 5+6*var 4*var 0+6*var 3*var 1-6*var 3*var 0*var 0+3*var 2*var 2-12*var 2*
         var 1*var 0+6*var 2*var 0*var 0*var 0-2*var 1*var 1*var 1+9*var 1*var 1*var 0*var 0-6*
         var 1*var 0*var 0*var 0*var 0+var 0*var 0*var 0*var 0*var 0*var 0))
        (6*var 5-(var 4*(var 0)-var 3*(-2*var 1+var 0*var 0)+var 2*(3*var 2-3*var 1*var 0+var 0*
         var 0*var 0)-var 1*(-4*var 3+4*var 2*var 0+2*var 1*var 1-4*var 1*var 0*var 0+var 0*var 0*
         var 0*var 0)+var 0*(5*var 4-5*var 3*var 0-5*var 2*var 1+5*var 2*var 0*var 0+5*var 1*var 1*
         var 0-5*var 1*var 0*var 0*var 0+var 0*var 0*var 0*var 0*var 0)-var 6)) rfl
    _ = 0 := isub_eq_zero_iff.mpr h

theorem homogeneous_2 (xs : List Int) :
    h2 xs = -e2 xs+e1 xs*e1 xs := by
  rw [complete_2, complete_1]
  exact poly_eq_of_norm (values [e1 xs, e2 xs])
    (var 0*(var 0)-var 1)
    (-var 1+var 0*var 0) rfl

theorem homogeneous_3 (xs : List Int) :
    h3 xs = e3 xs-2*e2 xs*e1 xs+e1 xs*e1 xs*e1 xs := by
  rw [complete_3, homogeneous_2, complete_1]
  exact poly_eq_of_norm (values [e1 xs, e2 xs, e3 xs])
    (var 0*(-var 1+var 0*var 0)-var 1*(var 0)+var 2)
    (var 2-2*var 1*var 0+var 0*var 0*var 0) rfl

theorem homogeneous_4 (xs : List Int) :
    h4 xs = -e4 xs+2*e3 xs*e1 xs+e2 xs*e2 xs-3*e2 xs*e1 xs*e1 xs+e1 xs*e1 xs*e1 xs*e1 xs := by
  rw [complete_4, homogeneous_3, homogeneous_2, complete_1]
  exact poly_eq_of_norm (values [e1 xs, e2 xs, e3 xs, e4 xs])
    (var 0*(var 2-2*var 1*var 0+var 0*var 0*var 0)-var 1*(-var 1+var 0*var 0)+var 2*(var 0)-var 3)
    (-var 3+2*var 2*var 0+var 1*var 1-3*var 1*var 0*var 0+var 0*var 0*var 0*var 0) rfl

theorem homogeneous_5 (xs : List Int) :
    h5 xs = e5 xs-2*e4 xs*e1 xs-2*e3 xs*e2 xs+3*e3 xs*e1 xs*e1 xs+3*e2 xs*e2 xs*e1 xs-
        4*e2 xs*e1 xs*e1 xs*e1 xs+e1 xs*e1 xs*e1 xs*e1 xs*e1 xs := by
  rw [complete_5, homogeneous_4, homogeneous_3, homogeneous_2, complete_1]
  exact poly_eq_of_norm (values [e1 xs, e2 xs, e3 xs, e4 xs, e5 xs])
    (var 0*(-var 3+2*var 2*var 0+var 1*var 1-3*var 1*var 0*var 0+var 0*var 0*var 0*var 0)-
     var 1*(var 2-2*var 1*var 0+var 0*var 0*var 0)+var 2*(-var 1+var 0*var 0)-var 3*(var 0)+
     var 4)
    (var 4-2*var 3*var 0-2*var 2*var 1+3*var 2*var 0*var 0+3*var 1*var 1*var 0-4*var 1*var 0*
     var 0*var 0+var 0*var 0*var 0*var 0*var 0) rfl

theorem homogeneous_6 (xs : List Int) :
    h6 xs = -e6 xs+2*e5 xs*e1 xs+2*e4 xs*e2 xs-3*e4 xs*e1 xs*e1 xs+e3 xs*e3 xs-6*e3 xs*e2 xs*e1 xs+
        4*e3 xs*e1 xs*e1 xs*e1 xs-e2 xs*e2 xs*e2 xs+6*e2 xs*e2 xs*e1 xs*e1 xs-
        5*e2 xs*e1 xs*e1 xs*e1 xs*e1 xs+e1 xs*e1 xs*e1 xs*e1 xs*e1 xs*e1 xs := by
  rw [complete_6, homogeneous_5, homogeneous_4, homogeneous_3, homogeneous_2, complete_1]
  exact poly_eq_of_norm (values [e1 xs, e2 xs, e3 xs, e4 xs, e5 xs, e6 xs])
    (var 0*(var 4-2*var 3*var 0-2*var 2*var 1+3*var 2*var 0*var 0+3*var 1*var 1*var 0-4*var 1*
     var 0*var 0*var 0+var 0*var 0*var 0*var 0*var 0)-var 1*(-var 3+2*var 2*var 0+var 1*var 1-
     3*var 1*var 0*var 0+var 0*var 0*var 0*var 0)+var 2*(var 2-2*var 1*var 0+var 0*var 0*
     var 0)-var 3*(-var 1+var 0*var 0)+var 4*(var 0)-var 5)
    (-var 5+2*var 4*var 0+2*var 3*var 1-3*var 3*var 0*var 0+var 2*var 2-6*var 2*var 1*var 0+4*
     var 2*var 0*var 0*var 0-var 1*var 1*var 1+6*var 1*var 1*var 0*var 0-5*var 1*var 0*var 0*
     var 0*var 0+var 0*var 0*var 0*var 0*var 0*var 0) rfl

/-! ## Vieta, resultants and discriminants -/

def quad (s p t : Int) := t*t-s*t+p

def cubic (s p r t : Int) := t*t*t-s*t*t+p*t-r

def disc2 (s p : Int) := s*s-4*p

def generalDisc (a b c d : Int) := b*b*c*c-4*a*c*c*c-4*b*b*b*d-27*a*a*d*d+18*a*b*c*d

def disc3 (s p r : Int) := s*s*p*p-4*p*p*p-4*s*s*s*r-27*r*r+18*s*p*r

theorem vieta_two_sum (x y : Int) :
    e1 [x,y] = x+y := by
  exact poly_eq_of_norm (values [x, y])
    (0+var 1+var 0)
    (var 0+var 1) rfl

theorem vieta_two_product (x y : Int) :
    e2 [x,y] = x*y := by
  exact poly_eq_of_norm (values [x, y])
    (0+var 1*0+var 0*(0+var 1))
    (var 0*var 1) rfl

theorem vieta_three_sum (x y z : Int) :
    e1 [x,y,z] = x+y+z := by
  exact poly_eq_of_norm (values [x, y, z])
    (0+var 2+var 1+var 0)
    (var 0+var 1+var 2) rfl

theorem vieta_three_pairs (x y z : Int) :
    e2 [x,y,z] = x*y+y*z+x*z := by
  exact poly_eq_of_norm (values [x, y, z])
    (0+var 2*0+var 1*(0+var 2)+var 0*(0+var 2+var 1))
    (var 0*var 1+var 1*var 2+var 0*var 2) rfl

theorem vieta_three_product (x y z : Int) :
    e3 [x,y,z] = x*y*z := by
  exact poly_eq_of_norm (values [x, y, z])
    (0+var 2*0+var 1*(0+var 2*0)+var 0*(0+var 2*0+var 1*(0+var 2)))
    (var 0*var 1*var 2) rfl

theorem quadratic_split (x y t : Int) :
    quad (x+y) (x*y) t = (t-x)*(t-y) := by
  exact poly_eq_of_norm (values [x, y, t])
    (var 2*var 2-(var 0+var 1)*var 2+var 0*var 1)
    ((var 2-var 0)*(var 2-var 1)) rfl

theorem cubic_split (x y z t : Int) :
    cubic (x+y+z) (x*y+y*z+x*z) (x*y*z) t = (t-x)*(t-y)*(t-z) := by
  exact poly_eq_of_norm (values [x, y, z, t])
    (var 3*var 3*var 3-(var 0+var 1+var 2)*var 3*var 3+(var 0*var 1+var 1*var 2+var 0*var 2)*
     var 3-var 0*var 1*var 2)
    ((var 3-var 0)*(var 3-var 1)*(var 3-var 2)) rfl

theorem quadratic_gap (s p x y : Int) :
    quad s p x-quad s p y = (x-y)*(x+y-s) := by
  exact poly_eq_of_norm (values [s, p, x, y])
    ((var 2*var 2-var 0*var 2+var 1)-(var 3*var 3-var 0*var 3+var 1))
    ((var 2-var 3)*(var 2+var 3-var 0)) rfl

theorem cubic_gap (s p r x y : Int) :
    cubic s p r x-cubic s p r y = (x-y)*(x*x+x*y+y*y-s*(x+y)+p) := by
  exact poly_eq_of_norm (values [s, p, r, x, y])
    ((var 3*var 3*var 3-var 0*var 3*var 3+var 1*var 3-var 2)-(var 4*var 4*var 4-var 0*var 4*
     var 4+var 1*var 4-var 2))
    ((var 3-var 4)*(var 3*var 3+var 3*var 4+var 4*var 4-var 0*(var 3+var 4)+var 1)) rfl

theorem quadratic_completion (s p x : Int) :
    4*quad s p x+disc2 s p = sq (2*x-s) := by
  exact poly_eq_of_norm (values [s, p, x])
    (4*(var 2*var 2-var 0*var 2+var 1)+(var 0*var 0-4*var 1))
    ((2*var 2-var 0)*(2*var 2-var 0)) rfl

theorem vieta_reflection (s p x : Int) :
    quad s p (s-x) = quad s p x := by
  exact poly_eq_of_norm (values [s, p, x])
    ((var 0-var 2)*(var 0-var 2)-var 0*(var 0-var 2)+var 1)
    (var 2*var 2-var 0*var 2+var 1) rfl

theorem discriminant_two (x y : Int) :
    disc2 (x+y) (x*y) = sq (x-y) := by
  exact poly_eq_of_norm (values [x, y])
    ((var 0+var 1)*(var 0+var 1)-4*(var 0*var 1))
    ((var 0-var 1)*(var 0-var 1)) rfl

theorem discriminant_two_scale (s p k : Int) :
    disc2 (k*s) (k*k*p) = k*k*disc2 s p := by
  exact poly_eq_of_norm (values [s, p, k])
    ((var 2*var 0)*(var 2*var 0)-4*(var 2*var 2*var 1))
    (var 2*var 2*(var 0*var 0-4*var 1)) rfl

theorem discriminant_two_shift (s p k : Int) :
    disc2 (s+2*k) (p+k*s+k*k) = disc2 s p := by
  exact poly_eq_of_norm (values [s, p, k])
    ((var 0+2*var 2)*(var 0+2*var 2)-4*(var 1+var 2*var 0+var 2*var 2))
    (var 0*var 0-4*var 1) rfl

theorem discriminant_three_factor (s p x : Int) :
    disc3 (s+x) (p+s*x) (p*x) = disc2 s p * sq (quad s p x) := by
  exact poly_eq_of_norm (values [s, p, x])
    ((var 0+var 2)*(var 0+var 2)*(var 1+var 0*var 2)*(var 1+var 0*var 2)-4*(var 1+var 0*var 2)*
     (var 1+var 0*var 2)*(var 1+var 0*var 2)-4*(var 0+var 2)*(var 0+var 2)*(var 0+var 2)*
     (var 1*var 2)-27*(var 1*var 2)*(var 1*var 2)+18*(var 0+var 2)*(var 1+var 0*var 2)*(var 1*
     var 2))
    ((var 0*var 0-4*var 1)*((var 2*var 2-var 0*var 2+var 1)*(var 2*var 2-var 0*var 2+var 1))) rfl

theorem cubic_depressed (s p r t : Int) :
    27*cubic s p r t = (3*t-s)*(3*t-s)*(3*t-s)+3*(3*p-s*s)*(3*t-s)-2*s*s*s+9*s*p-27*r := by
  exact poly_eq_of_norm (values [s, p, r, t])
    (27*(var 3*var 3*var 3-var 0*var 3*var 3+var 1*var 3-var 2))
    ((3*var 3-var 0)*(3*var 3-var 0)*(3*var 3-var 0)+3*(3*var 1-var 0*var 0)*(3*var 3-var 0)-2*
     var 0*var 0*var 0+9*var 0*var 1-27*var 2) rfl

theorem discriminant_depressed (s p r : Int) :
    27*disc3 s p r = 4*(s*s-3*p)*(s*s-3*p)*(s*s-3*p)-sq (2*s*s*s-9*s*p+27*r) := by
  exact poly_eq_of_norm (values [s, p, r])
    (27*(var 0*var 0*var 1*var 1-4*var 1*var 1*var 1-4*var 0*var 0*var 0*var 2-27*var 2*var 2+
     18*var 0*var 1*var 2))
    (4*(var 0*var 0-3*var 1)*(var 0*var 0-3*var 1)*(var 0*var 0-3*var 1)-(2*var 0*var 0*var 0-
     9*var 0*var 1+27*var 2)*(2*var 0*var 0*var 0-9*var 0*var 1+27*var 2)) rfl

theorem discriminant_reciprocal (a b c d : Int) :
    generalDisc a b c d = generalDisc d c b a := by
  exact poly_eq_of_norm (values [a, b, c, d])
    (var 1*var 1*var 2*var 2-4*var 0*var 2*var 2*var 2-4*var 1*var 1*var 1*var 3-27*var 0*
     var 0*var 3*var 3+18*var 0*var 1*var 2*var 3)
    (var 2*var 2*var 1*var 1-4*var 3*var 1*var 1*var 1-4*var 2*var 2*var 2*var 0-27*var 3*
     var 3*var 0*var 0+18*var 3*var 2*var 1*var 0) rfl

theorem discriminant_monic (s p r : Int) :
    generalDisc 1 (-s) p (-r) = disc3 s p r := by
  exact poly_eq_of_norm (values [s, p, r])
    ((-var 0)*(-var 0)*var 1*var 1-4*1*var 1*var 1*var 1-4*(-var 0)*(-var 0)*(-var 0)*(-var 2)-
     27*1*1*(-var 2)*(-var 2)+18*1*(-var 0)*var 1*(-var 2))
    (var 0*var 0*var 1*var 1-4*var 1*var 1*var 1-4*var 0*var 0*var 0*var 2-27*var 2*var 2+18*
     var 0*var 1*var 2) rfl

theorem resultant_quad_linear (a b x y : Int) :
    b*b+(x+y)*a*b+x*y*a*a = (a*x+b)*(a*y+b) := by
  exact poly_eq_of_norm (values [a, b, x, y])
    (var 1*var 1+(var 2+var 3)*var 0*var 1+var 2*var 3*var 0*var 0)
    ((var 0*var 2+var 1)*(var 0*var 3+var 1)) rfl

theorem resultant_quad_pair (a b x y : Int) :
    quad a b x * quad a b y = sq (x*y-b)+(x+y-a)*((x+y)*b-a*(x*y)) := by
  exact poly_eq_of_norm (values [a, b, x, y])
    ((var 2*var 2-var 0*var 2+var 1)*(var 3*var 3-var 0*var 3+var 1))
    ((var 2*var 3-var 1)*(var 2*var 3-var 1)+(var 2+var 3-var 0)*((var 2+var 3)*var 1-var 0*
     (var 2*var 3))) rfl

theorem vieta_recovery {s p x y : Int} (hx : quad s p x = 0)
    (hy : quad s p y = 0) (hne : x ≠ y) : s = x+y ∧ p = x*y := by
  have h := quadratic_gap s p x y
  rw [hx, hy, isub_self] at h
  have hd : x-y ≠ 0 := fun e => hne (isub_eq_zero_iff.mp e)
  have hs := (isub_eq_zero_iff.mp (imul_cancel_ne_zero_af hd
    (h.symm.trans (imul_zero (x-y)).symm))).symm
  refine ⟨hs, ?_⟩
  have hp : x*x-(x+y)*x+p = p-x*y := by
    exact poly_eq_of_norm (values [x,y,p])
      (var 0*var 0-(var 0+var 1)*var 0+var 2) (var 2-var 0*var 1) rfl
  unfold quad at hx
  rw [hs, hp] at hx
  exact isub_eq_zero_iff.mp hx

theorem quadratic_real_test {s p x : Int} (hx : quad s p x = 0) : 0 ≤ disc2 s p := by
  have h := quadratic_completion s p x
  rw [hx, imul_zero, izero_add] at h
  rw [h]
  exact isq_nonneg_af _

theorem discriminant_three (x y z : Int) :
    disc3 (x+y+z) (x*y+y*z+x*z) (x*y*z) = sq (x-y) * sq ((z-x)*(z-y)) := by
  have h : x*y+y*z+x*z = x*y+(x+y)*z := by
    rw [iadd_mul, iadd_comm (x*z), iadd_assoc]
  rw [h, discriminant_three_factor, discriminant_two, quadratic_split]

theorem cubic_real_test (x y z : Int) :
    0 ≤ disc3 (x+y+z) (x*y+y*z+x*z) (x*y*z) := by
  rw [discriminant_three]
  exact imul_nonneg_af (isq_nonneg_af _) (isq_nonneg_af _)

theorem cubic_separable {x y z : Int} (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) :
    0 < disc3 (x+y+z) (x*y+y*z+x*z) (x*y*z) := by
  rw [discriminant_three]
  apply imul_pos_af
  · exact isq_pos_of_ne_zero_af (fun e => hxy (isub_eq_zero_iff.mp e))
  · apply isq_pos_of_ne_zero_af
    intro h
    have h' : z-x ≠ 0 := fun e => hzx (isub_eq_zero_iff.mp e)
    exact hzy (isub_eq_zero_iff.mp (imul_cancel_ne_zero_af h' (h.trans (imul_zero _).symm)))

theorem cubic_repeated (x y : Int) : disc3 (x+x+y) (x*x+x*y+x*y) (x*x*y) = 0 := by
  rw [discriminant_three, isub_self, sq, izero_mul, izero_mul]

/-! ## Three-term recurrences and finite Christoffel–Darboux identities

The indices of a, b and c begin at the step producing degree two.
For Legendre and Laguerre, Fₙ = n! Pₙ and Fₙ = n! Lₙ respectively.
The physicists' normalization is used for Hermite.
-/

structure Family where
  slope : Int
  intercept : Int
  a : Nat → Int
  b : Nat → Int
  c : Nat → Int

def orth (f : Family) (x : Int) : Nat → Int
  | 0 => 1
  | 1 => f.slope*x + f.intercept
  | n+2 => (f.a n*x + f.b n)*orth f x (n+1) - f.c n*orth f x n

def cross (f : Family) (x y : Int) (n : Nat) :=
  orth f x (n+1)*orth f y n - orth f x n*orth f y (n+1)

-- Each lower term picks up the product of the intervening c coefficients.
def kernel (f : Family) (x y : Int) : Nat → Int
  | 0 => f.slope
  | n+1 => f.a n*orth f x (n+1)*orth f y (n+1) + f.c n*kernel f x y n

theorem cross_step (f : Family) (x y : Int) (n : Nat) :
    cross f x y (n+1) =
      (x-y)*(f.a n*orth f x (n+1)*orth f y (n+1)) + f.c n*cross f x y n := by
  exact poly_eq_of_norm (values [f.a n, f.b n, f.c n, x, y, orth f x (n+1), orth f y (n+1), orth f x n, orth f y n])
    (((var 0*var 3+var 1)*var 5-var 2*var 7)*var 6-var 5*((var 0*var 4+var 1)*var 6-var 2*var 8))
    ((var 3-var 4)*(var 0*var 5*var 6)+var 2*(var 5*var 8-var 7*var 6)) rfl

theorem christoffel_darboux (f : Family) (x y : Int) (n : Nat) :
    cross f x y n = (x-y)*kernel f x y n := by
  induction n with
  | zero =>
    exact poly_eq_of_norm (values [f.slope,x,y,f.intercept])
      ((var 0*var 1+var 3)*1-1*(var 0*var 2+var 3)) ((var 1-var 2)*var 0) rfl
  | succ n ih =>
    rw [cross_step, ih, kernel, imul_add, ← imul_assoc (f.c n), imul_comm (f.c n), imul_assoc (x-y)]

theorem kernel_symmetry (f : Family) (x y : Int) (n : Nat) :
    kernel f x y n = kernel f y x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [kernel, kernel, ih, imul_assoc, imul_comm (orth f x (n+1)), ← imul_assoc]

theorem cross_antisymmetric (f : Family) (x y : Int) (n : Nat) :
    cross f x y n = -cross f y x n := by
  rw [christoffel_darboux, christoffel_darboux, kernel_symmetry f y]
  exact poly_eq_of_norm (values [x,y,kernel f x y n])
    ((var 0-var 1)*var 2) (-((var 1-var 0)*var 2)) rfl

theorem cross_divides (f : Family) (x y : Int) (n : Nat) :
    ∃ d : Int, cross f x y n = (x-y)*d :=
  ⟨kernel f x y n, christoffel_darboux f x y n⟩

theorem boundary_orthogonality (f : Family) {x y : Int} {n : Nat}
    (hd : x ≠ y) (hb : cross f x y n = 0) : kernel f x y n = 0 := by
  rw [christoffel_darboux] at hb
  exact imul_cancel_ne_zero_af (fun e => hd (isub_eq_zero_iff.mp e))
    (hb.trans (imul_zero (x-y)).symm)

theorem root_orthogonality (f : Family) {x y : Int} {n : Nat} (hd : x ≠ y)
    (hx : orth f x (n+1) = 0) (hy : orth f y (n+1) = 0) : kernel f x y n = 0 := by
  apply boundary_orthogonality f hd
  rw [cross, hx, hy, izero_mul, imul_zero, isub_self]

theorem robin_orthogonality (f : Family) {x y t : Int} {n : Nat} (hd : x ≠ y)
    (hx : orth f x (n+1) = t*orth f x n)
    (hy : orth f y (n+1) = t*orth f y n) : kernel f x y n = 0 := by
  apply boundary_orthogonality f hd
  rw [cross, hx, hy, ← imul_assoc (orth f x n), imul_comm (orth f x n), isub_self]

theorem kernel_diagonal_positive (f : Family) (hf : 0 < f.slope)
    (ha : ∀ n, 0 ≤ f.a n) (hc : ∀ n, 0 < f.c n) (x : Int) (n : Nat) :
    0 < kernel f x x n := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [kernel, imul_assoc]
    exact ilt_add_nonneg_pos (imul_nonneg_af (ha n) (isq_nonneg_af _)) (imul_pos_af (hc n) ih)

theorem consecutive_coprime (f : Family) (hc : ∀ n, f.c n ≠ 0) (x : Int) (n : Nat) :
    orth f x n = 0 → orth f x (n+1) ≠ 0 := by
  induction n with
  | zero =>
    intro h
    exact False.elim ((by decide : (1 : Int) ≠ 0) h)
  | succ n ih =>
    intro h e
    rw [orth, h, imul_zero] at e
    have d := (isub_eq_zero_iff.mp e).symm
    exact ih (imul_cancel_ne_zero_af (hc n) (d.trans (imul_zero _).symm)) h

def index (n : Nat) := Int.ofNat (n+1)

def legendre : Family :=
  ⟨1,0,fun n => 2*index n+1,fun _ => 0,fun n => sq (index n)⟩

def chebT : Family := ⟨1,0,fun _ => 2,fun _ => 0,fun _ => 1⟩

def chebU : Family := ⟨2,0,fun _ => 2,fun _ => 0,fun _ => 1⟩

def hermite : Family := ⟨2,0,fun _ => 2,fun _ => 0,fun n => 2*index n⟩

def laguerre : Family :=
  ⟨-1,1,fun _ => -1,fun n => 2*index n+1,fun n => sq (index n)⟩

theorem legendre_recurrence (x : Int) (n : Nat) :
    orth legendre x (n+2)+index n*index n*orth legendre x n = ((2*index n+1)*x)*orth legendre x (n+1) := by
  exact poly_eq_of_norm (values [x, orth legendre x (n+1), orth legendre x n, index n])
    (((2*var 3+1)*var 0+(0))*var 1-(var 3*var 3)*var 2+var 3*var 3*var 2)
    (((2*var 3+1)*var 0)*var 1) rfl

theorem legendre_2 (x : Int) :
    orth legendre x 2 = 3*x*x-1 := by
  exact poly_eq_of_norm (values [x])
    ((3*var 0+(0))*(1*var 0+0)-1*(1))
    (3*var 0*var 0-1) rfl

theorem legendre_3 (x : Int) :
    orth legendre x 3 = 15*x*x*x-9*x := by
  rw [orth, legendre_2]
  exact poly_eq_of_norm (values [x])
    ((5*var 0+(0))*(3*var 0*var 0-1)-4*(1*var 0+0))
    (15*var 0*var 0*var 0-9*var 0) rfl

theorem legendre_4 (x : Int) :
    orth legendre x 4 = 105*x*x*x*x-90*x*x+9 := by
  rw [orth, legendre_3, legendre_2]
  exact poly_eq_of_norm (values [x])
    ((7*var 0+(0))*(15*var 0*var 0*var 0-9*var 0)-9*(3*var 0*var 0-1))
    (105*var 0*var 0*var 0*var 0-90*var 0*var 0+9) rfl

theorem legendre_5 (x : Int) :
    orth legendre x 5 = 945*x*x*x*x*x-1050*x*x*x+225*x := by
  rw [orth, legendre_4, legendre_3]
  exact poly_eq_of_norm (values [x])
    ((9*var 0+(0))*(105*var 0*var 0*var 0*var 0-90*var 0*var 0+9)-16*(15*var 0*var 0*var 0-9*
     var 0))
    (945*var 0*var 0*var 0*var 0*var 0-1050*var 0*var 0*var 0+225*var 0) rfl

theorem legendre_6 (x : Int) :
    orth legendre x 6 = 10395*x*x*x*x*x*x-14175*x*x*x*x+4725*x*x-225 := by
  rw [orth, legendre_5, legendre_4]
  exact poly_eq_of_norm (values [x])
    ((11*var 0+(0))*(945*var 0*var 0*var 0*var 0*var 0-1050*var 0*var 0*var 0+225*var 0)-25*
     (105*var 0*var 0*var 0*var 0-90*var 0*var 0+9))
    (10395*var 0*var 0*var 0*var 0*var 0*var 0-14175*var 0*var 0*var 0*var 0+4725*var 0*var 0-225) rfl

theorem chebT_recurrence (x : Int) (n : Nat) :
    orth chebT x (n+2)+orth chebT x n = (2*x)*orth chebT x (n+1) := by
  exact poly_eq_of_norm (values [x, orth chebT x (n+1), orth chebT x n])
    (((2)*var 0+(0))*var 1-(1)*var 2+var 2)
    ((2*var 0)*var 1) rfl

theorem chebT_2 (x : Int) :
    orth chebT x 2 = 2*x*x-1 := by
  exact poly_eq_of_norm (values [x])
    ((2*var 0+(0))*(1*var 0+0)-1*(1))
    (2*var 0*var 0-1) rfl

theorem chebT_3 (x : Int) :
    orth chebT x 3 = 4*x*x*x-3*x := by
  rw [orth, chebT_2]
  exact poly_eq_of_norm (values [x])
    ((2*var 0+(0))*(2*var 0*var 0-1)-1*(1*var 0+0))
    (4*var 0*var 0*var 0-3*var 0) rfl

theorem chebT_4 (x : Int) :
    orth chebT x 4 = 8*x*x*x*x-8*x*x+1 := by
  rw [orth, chebT_3, chebT_2]
  exact poly_eq_of_norm (values [x])
    ((2*var 0+(0))*(4*var 0*var 0*var 0-3*var 0)-1*(2*var 0*var 0-1))
    (8*var 0*var 0*var 0*var 0-8*var 0*var 0+1) rfl

theorem chebT_5 (x : Int) :
    orth chebT x 5 = 16*x*x*x*x*x-20*x*x*x+5*x := by
  rw [orth, chebT_4, chebT_3]
  exact poly_eq_of_norm (values [x])
    ((2*var 0+(0))*(8*var 0*var 0*var 0*var 0-8*var 0*var 0+1)-1*(4*var 0*var 0*var 0-3*var 0))
    (16*var 0*var 0*var 0*var 0*var 0-20*var 0*var 0*var 0+5*var 0) rfl

theorem chebT_6 (x : Int) :
    orth chebT x 6 = 32*x*x*x*x*x*x-48*x*x*x*x+18*x*x-1 := by
  rw [orth, chebT_5, chebT_4]
  exact poly_eq_of_norm (values [x])
    ((2*var 0+(0))*(16*var 0*var 0*var 0*var 0*var 0-20*var 0*var 0*var 0+5*var 0)-1*(8*var 0*
     var 0*var 0*var 0-8*var 0*var 0+1))
    (32*var 0*var 0*var 0*var 0*var 0*var 0-48*var 0*var 0*var 0*var 0+18*var 0*var 0-1) rfl

theorem chebU_recurrence (x : Int) (n : Nat) :
    orth chebU x (n+2)+orth chebU x n = (2*x)*orth chebU x (n+1) := by
  exact poly_eq_of_norm (values [x, orth chebU x (n+1), orth chebU x n])
    (((2)*var 0+(0))*var 1-(1)*var 2+var 2)
    ((2*var 0)*var 1) rfl

theorem chebU_2 (x : Int) :
    orth chebU x 2 = 4*x*x-1 := by
  exact poly_eq_of_norm (values [x])
    ((2*var 0+(0))*(2*var 0+0)-1*(1))
    (4*var 0*var 0-1) rfl

theorem chebU_3 (x : Int) :
    orth chebU x 3 = 8*x*x*x-4*x := by
  rw [orth, chebU_2]
  exact poly_eq_of_norm (values [x])
    ((2*var 0+(0))*(4*var 0*var 0-1)-1*(2*var 0+0))
    (8*var 0*var 0*var 0-4*var 0) rfl

theorem chebU_4 (x : Int) :
    orth chebU x 4 = 16*x*x*x*x-12*x*x+1 := by
  rw [orth, chebU_3, chebU_2]
  exact poly_eq_of_norm (values [x])
    ((2*var 0+(0))*(8*var 0*var 0*var 0-4*var 0)-1*(4*var 0*var 0-1))
    (16*var 0*var 0*var 0*var 0-12*var 0*var 0+1) rfl

theorem chebU_5 (x : Int) :
    orth chebU x 5 = 32*x*x*x*x*x-32*x*x*x+6*x := by
  rw [orth, chebU_4, chebU_3]
  exact poly_eq_of_norm (values [x])
    ((2*var 0+(0))*(16*var 0*var 0*var 0*var 0-12*var 0*var 0+1)-1*(8*var 0*var 0*var 0-4*var 0))
    (32*var 0*var 0*var 0*var 0*var 0-32*var 0*var 0*var 0+6*var 0) rfl

theorem chebU_6 (x : Int) :
    orth chebU x 6 = 64*x*x*x*x*x*x-80*x*x*x*x+24*x*x-1 := by
  rw [orth, chebU_5, chebU_4]
  exact poly_eq_of_norm (values [x])
    ((2*var 0+(0))*(32*var 0*var 0*var 0*var 0*var 0-32*var 0*var 0*var 0+6*var 0)-1*(16*var 0*
     var 0*var 0*var 0-12*var 0*var 0+1))
    (64*var 0*var 0*var 0*var 0*var 0*var 0-80*var 0*var 0*var 0*var 0+24*var 0*var 0-1) rfl

theorem hermite_recurrence (x : Int) (n : Nat) :
    orth hermite x (n+2)+2*index n*orth hermite x n = (2*x)*orth hermite x (n+1) := by
  exact poly_eq_of_norm (values [x, orth hermite x (n+1), orth hermite x n, index n])
    (((2)*var 0+(0))*var 1-(2*var 3)*var 2+2*var 3*var 2)
    ((2*var 0)*var 1) rfl

theorem hermite_2 (x : Int) :
    orth hermite x 2 = 4*x*x-2 := by
  exact poly_eq_of_norm (values [x])
    ((2*var 0+(0))*(2*var 0+0)-2*(1))
    (4*var 0*var 0-2) rfl

theorem hermite_3 (x : Int) :
    orth hermite x 3 = 8*x*x*x-12*x := by
  rw [orth, hermite_2]
  exact poly_eq_of_norm (values [x])
    ((2*var 0+(0))*(4*var 0*var 0-2)-4*(2*var 0+0))
    (8*var 0*var 0*var 0-12*var 0) rfl

theorem hermite_4 (x : Int) :
    orth hermite x 4 = 16*x*x*x*x-48*x*x+12 := by
  rw [orth, hermite_3, hermite_2]
  exact poly_eq_of_norm (values [x])
    ((2*var 0+(0))*(8*var 0*var 0*var 0-12*var 0)-6*(4*var 0*var 0-2))
    (16*var 0*var 0*var 0*var 0-48*var 0*var 0+12) rfl

theorem hermite_5 (x : Int) :
    orth hermite x 5 = 32*x*x*x*x*x-160*x*x*x+120*x := by
  rw [orth, hermite_4, hermite_3]
  exact poly_eq_of_norm (values [x])
    ((2*var 0+(0))*(16*var 0*var 0*var 0*var 0-48*var 0*var 0+12)-8*(8*var 0*var 0*var 0-12*
     var 0))
    (32*var 0*var 0*var 0*var 0*var 0-160*var 0*var 0*var 0+120*var 0) rfl

theorem hermite_6 (x : Int) :
    orth hermite x 6 = 64*x*x*x*x*x*x-480*x*x*x*x+720*x*x-120 := by
  rw [orth, hermite_5, hermite_4]
  exact poly_eq_of_norm (values [x])
    ((2*var 0+(0))*(32*var 0*var 0*var 0*var 0*var 0-160*var 0*var 0*var 0+120*var 0)-10*(16*
     var 0*var 0*var 0*var 0-48*var 0*var 0+12))
    (64*var 0*var 0*var 0*var 0*var 0*var 0-480*var 0*var 0*var 0*var 0+720*var 0*var 0-120) rfl

theorem laguerre_recurrence (x : Int) (n : Nat) :
    orth laguerre x (n+2)+index n*index n*orth laguerre x n = (2*index n+1-x)*orth laguerre x (n+1) := by
  exact poly_eq_of_norm (values [x, orth laguerre x (n+1), orth laguerre x n, index n])
    (((-1)*var 0+(2*var 3+1))*var 1-(var 3*var 3)*var 2+var 3*var 3*var 2)
    ((2*var 3+1-var 0)*var 1) rfl

theorem laguerre_2 (x : Int) :
    orth laguerre x 2 = x*x-4*x+2 := by
  exact poly_eq_of_norm (values [x])
    ((-1*var 0+(3))*(-1*var 0+1)-1*(1))
    (var 0*var 0-4*var 0+2) rfl

theorem laguerre_3 (x : Int) :
    orth laguerre x 3 = -x*x*x+9*x*x-18*x+6 := by
  rw [orth, laguerre_2]
  exact poly_eq_of_norm (values [x])
    ((-1*var 0+(5))*(var 0*var 0-4*var 0+2)-4*(-1*var 0+1))
    (-var 0*var 0*var 0+9*var 0*var 0-18*var 0+6) rfl

theorem laguerre_4 (x : Int) :
    orth laguerre x 4 = x*x*x*x-16*x*x*x+72*x*x-96*x+24 := by
  rw [orth, laguerre_3, laguerre_2]
  exact poly_eq_of_norm (values [x])
    ((-1*var 0+(7))*(-var 0*var 0*var 0+9*var 0*var 0-18*var 0+6)-9*(var 0*var 0-4*var 0+2))
    (var 0*var 0*var 0*var 0-16*var 0*var 0*var 0+72*var 0*var 0-96*var 0+24) rfl

theorem laguerre_5 (x : Int) :
    orth laguerre x 5 = -x*x*x*x*x+25*x*x*x*x-200*x*x*x+600*x*x-600*x+120 := by
  rw [orth, laguerre_4, laguerre_3]
  exact poly_eq_of_norm (values [x])
    ((-1*var 0+(9))*(var 0*var 0*var 0*var 0-16*var 0*var 0*var 0+72*var 0*var 0-96*var 0+24)-
     16*(-var 0*var 0*var 0+9*var 0*var 0-18*var 0+6))
    (-var 0*var 0*var 0*var 0*var 0+25*var 0*var 0*var 0*var 0-200*var 0*var 0*var 0+600*var 0*
     var 0-600*var 0+120) rfl

theorem laguerre_6 (x : Int) :
    orth laguerre x 6 = x*x*x*x*x*x-36*x*x*x*x*x+450*x*x*x*x-2400*x*x*x+5400*x*x-4320*x+720 := by
  rw [orth, laguerre_5, laguerre_4]
  exact poly_eq_of_norm (values [x])
    ((-1*var 0+(11))*(-var 0*var 0*var 0*var 0*var 0+25*var 0*var 0*var 0*var 0-200*var 0*
     var 0*var 0+600*var 0*var 0-600*var 0+120)-25*(var 0*var 0*var 0*var 0-16*var 0*var 0*
     var 0+72*var 0*var 0-96*var 0+24))
    (var 0*var 0*var 0*var 0*var 0*var 0-36*var 0*var 0*var 0*var 0*var 0+450*var 0*var 0*
     var 0*var 0-2400*var 0*var 0*var 0+5400*var 0*var 0-4320*var 0+720) rfl

/-! ## Chebyshev composition and Pell equations -/

def C (x : Int) (n : Nat) := orth chebT x (n+1)

def S (x : Int) (n : Nat) := orth chebU x n

theorem cheb_step (x : Int) (n : Nat) :
    C x (n+1) = x*C x n+(x*x-1)*S x n ∧ S x (n+1) = C x n+x*S x n := by
  induction n with
  | zero =>
    constructor
    · exact poly_eq_of_norm (values [x])
        ((2*var 0+0)*(1*var 0+0)-1*1)
        (var 0*(1*var 0+0)+(var 0*var 0-1)*1) rfl
    · exact poly_eq_of_norm (values [x])
        (2*var 0+0)
        ((1*var 0+0)+var 0*1) rfl
  | succ n ih =>
    have hC : C x (n+1+1) = (2*x+0)*C x (n+1)-1*C x n := rfl
    have hS : S x (n+1+1) = (2*x+0)*S x (n+1)-1*S x n := rfl
    rw [hC, hS, ih.1, ih.2]
    constructor
    · exact poly_eq_of_norm (values [x, C x n, S x n])
        ((2*var 0+0)*(var 0*var 1+(var 0*var 0-1)*var 2)-1*var 1)
        (var 0*(var 0*var 1+(var 0*var 0-1)*var 2)+(var 0*var 0-1)*(var 1+var 0*var 2)) rfl
    · exact poly_eq_of_norm (values [x, C x n, S x n])
        ((2*var 0+0)*(var 1+var 0*var 2)-1*var 2)
        ((var 0*var 1+(var 0*var 0-1)*var 2)+var 0*(var 1+var 0*var 2)) rfl

theorem cheb_pell (x : Int) (n : Nat) :
    sq (C x n) - (x*x-1)*sq (S x n) = 1 := by
  induction n with
  | zero =>
    exact poly_eq_of_norm (values [x])
      ((1*var 0+0)*(1*var 0+0)-(var 0*var 0-1)*(1*1)) 1 rfl
  | succ n ih =>
    rw [(cheb_step x n).1, (cheb_step x n).2]
    apply Eq.trans _ ih
    exact poly_eq_of_norm (values [x, C x n, S x n])
      ((var 0*var 1+(var 0*var 0-1)*var 2)*(var 0*var 1+(var 0*var 0-1)*var 2)-(var 0*var 0-1)*
       ((var 1+var 0*var 2)*(var 1+var 0*var 2)))
      (var 1*var 1-(var 0*var 0-1)*(var 2*var 2)) rfl

theorem cheb_addition (x : Int) (m n : Nat) :
    C x (m+n+1) = C x m*C x n+(x*x-1)*S x m*S x n ∧
    S x (m+n+1) = S x m*C x n+C x m*S x n := by
  induction n with
  | zero =>
    rw [(cheb_step x m).1, (cheb_step x m).2]
    constructor
    · exact poly_eq_of_norm (values [x, C x m, S x m])
        ((var 0*var 1+(var 0*var 0-1)*var 2))
        (var 1*(1*var 0+0)+(var 0*var 0-1)*var 2*1) rfl
    · exact poly_eq_of_norm (values [x, C x m, S x m])
        ((var 1+var 0*var 2))
        (var 2*(1*var 0+0)+var 1*1) rfl
  | succ n ih =>
    rw [← Nat.add_assoc m n 1, (cheb_step x (m+n+1)).1, (cheb_step x (m+n+1)).2, ih.1, ih.2,
      (cheb_step x n).1, (cheb_step x n).2]
    constructor
    · exact poly_eq_of_norm (values [x, C x m, S x m, C x n, S x n])
        (var 0*(var 1*var 3+(var 0*var 0-1)*var 2*var 4)+(var 0*var 0-1)*(var 2*var 3+var 1*var 4))
        (var 1*(var 0*var 3+(var 0*var 0-1)*var 4)+(var 0*var 0-1)*var 2*(var 3+var 0*var 4)) rfl
    · exact poly_eq_of_norm (values [x, C x m, S x m, C x n, S x n])
        ((var 1*var 3+(var 0*var 0-1)*var 2*var 4)+var 0*(var 2*var 3+var 1*var 4))
        (var 2*(var 0*var 3+(var 0*var 0-1)*var 4)+var 1*(var 3+var 0*var 4)) rfl

theorem cheb_double_T (x : Int) (n : Nat) : C x (n+n+1) = 2*sq (C x n)-1 := by
  rw [(cheb_addition x n n).1]
  have h : C x n*C x n+(x*x-1)*S x n*S x n =
      2*sq (C x n)-(sq (C x n)-(x*x-1)*sq (S x n)) := by
    exact poly_eq_of_norm (values [x, C x n, S x n])
      (var 1*var 1+(var 0*var 0-1)*var 2*var 2)
      (2*(var 1*var 1)-(var 1*var 1-(var 0*var 0-1)*(var 2*var 2))) rfl
  rw [h, cheb_pell]

theorem cheb_double_U (x : Int) (n : Nat) :
    S x (n+n+1) = 2*C x n*S x n := by
  rw [(cheb_addition x n n).2, itwo_mul, iadd_mul, imul_comm (S x n)]

theorem cheb_triple_T (x : Int) (n : Nat) :
    C x (n+n+1+n+1) = 4*C x n*C x n*C x n-3*C x n := by
  rw [(cheb_addition x (n+n+1) n).1, cheb_double_T, cheb_double_U]
  calc
    _ = 4*C x n*C x n*C x n-3*C x n -
        2*C x n*(sq (C x n)-(x*x-1)*sq (S x n)-1) := by
      exact poly_eq_of_norm (values [x, C x n, S x n])
        ((2*(var 1*var 1)-1)*var 1+(var 0*var 0-1)*(2*var 1*var 2)*var 2)
        (4*var 1*var 1*var 1-3*var 1-2*var 1*(var 1*var 1-(var 0*var 0-1)*(var 2*var 2)-1)) rfl
    _ = _ := by rw [cheb_pell, isub_self, imul_zero, Int.sub_eq_add_neg]; exact iadd_zero _

theorem cheb_triple_U (x : Int) (n : Nat) :
    S x (n+n+1+n+1) = (4*sq (C x n)-1)*S x n := by
  rw [(cheb_addition x (n+n+1) n).2, cheb_double_T, cheb_double_U]
  exact poly_eq_of_norm (values [C x n, S x n])
    ((2*var 0*var 1)*var 0+(2*(var 0*var 0)-1)*var 1)
    ((4*(var 0*var 0)-1)*var 1) rfl

theorem cassini_U (x : Int) (n : Nat) :
    sq (S x (n+1))-S x n*S x (n+2) = 1 := by
  rw [(cheb_step x (n+1)).2]
  rw [(cheb_step x n).1, (cheb_step x n).2]
  apply Eq.trans _ (cheb_pell x n)
  exact poly_eq_of_norm (values [x, C x n, S x n])
    ((var 1+var 0*var 2)*(var 1+var 0*var 2)-var 2*((var 0*var 1+(var 0*var 0-1)*var 2)+var 0*
     (var 1+var 0*var 2)))
    (var 1*var 1-(var 0*var 0-1)*(var 2*var 2)) rfl

theorem cassini_T (x : Int) (n : Nat) :
    sq (C x (n+1))-C x n*C x (n+2) = 1-x*x := by
  rw [(cheb_step x (n+1)).1]
  rw [(cheb_step x n).1, (cheb_step x n).2]
  apply Eq.trans _ ((congrArg ((1-x*x)*·) (cheb_pell x n)).trans (imul_one _))
  exact poly_eq_of_norm (values [x, C x n, S x n])
    ((var 0*var 1+(var 0*var 0-1)*var 2)*(var 0*var 1+(var 0*var 0-1)*var 2)-var 1*(var 0*
     (var 0*var 1+(var 0*var 0-1)*var 2)+(var 0*var 0-1)*(var 1+var 0*var 2)))
    ((1-var 0*var 0)*(var 1*var 1-(var 0*var 0-1)*(var 2*var 2))) rfl

theorem wronskian_TU (x : Int) (n : Nat) :
    C x n*S x (n+1)-S x n*C x (n+1) = 1 := by
  rw [(cheb_step x n).1, (cheb_step x n).2]
  apply Eq.trans _ (cheb_pell x n)
  exact poly_eq_of_norm (values [x, C x n, S x n])
    (var 1*(var 1+var 0*var 2)-var 2*(var 0*var 1+(var 0*var 0-1)*var 2))
    (var 1*var 1-(var 0*var 0-1)*(var 2*var 2)) rfl

theorem cheb_endpoint (n : Nat) : C 1 n = 1 ∧ S 1 n = index n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [(cheb_step 1 n).1, (cheb_step 1 n).2, ih.1, ih.2]
    constructor
    · rw [ione_mul, isub_self, izero_mul, iadd_zero]
    · rw [ione_mul, iadd_comm]; rfl

def sumU (x y : Int) : Nat → Int
  | 0 => 1
  | n+1 => sumU x y n + S x (n+1)*S y (n+1)

theorem kernel_U (x y : Int) (n : Nat) : kernel chebU x y n = 2*sumU x y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [kernel, sumU, ih, imul_add]
    change 2*S x (n+1)*S y (n+1) + 1*(2*sumU x y n) = _
    rw [ione_mul, iadd_comm, imul_assoc 2 (S x (n+1))]

theorem cd_chebyshev (x y : Int) (n : Nat) :
    S x (n+1)*S y n-S x n*S y (n+1) = 2*(x-y)*sumU x y n := by
  change cross chebU x y n = _
  rw [christoffel_darboux, kernel_U, ← imul_assoc, imul_comm (x-y)]

theorem discrete_chebyshev {x y : Int} {n : Nat} (hd : x ≠ y)
    (hx : S x (n+1) = 0) (hy : S y (n+1) = 0) : sumU x y n = 0 := by
  have h := root_orthogonality chebU hd hx hy
  rw [kernel_U] at h
  exact imul_cancel_ne_zero_af (by decide : (2 : Int) ≠ 0) (h.trans (imul_zero _).symm)

/-! ## Discrete orthogonality

At Hamming weight i on the four-cube, column j is the coefficient of
zʲ in (1-z)ⁱ (1+z)⁴⁻ⁱ. Shell sizes supply the inner product weights.
-/

structure Samples where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int

def weighted (u v : Samples) :=
  u.a*v.a + 4*u.b*v.b + 6*u.c*v.c + 4*u.d*v.d + u.e*v.e

def k0 : Samples := ⟨1,1,1,1,1⟩
def k1 : Samples := ⟨4,2,0,-2,-4⟩
def k2 : Samples := ⟨6,0,-2,0,6⟩
def k3 : Samples := ⟨4,-2,0,2,-4⟩
def k4 : Samples := ⟨1,-1,1,-1,1⟩

def projection (u : Samples) : Samples :=
  ⟨weighted u k0,weighted u k1,weighted u k2,weighted u k3,weighted u k4⟩

theorem krawtchouk_degree_0 : projection k0 = ⟨16,0,0,0,0⟩ := rfl

theorem krawtchouk_degree_1 : projection k1 = ⟨0,64,0,0,0⟩ := rfl

theorem krawtchouk_degree_2 : projection k2 = ⟨0,0,96,0,0⟩ := rfl

theorem krawtchouk_degree_3 : projection k3 = ⟨0,0,0,64,0⟩ := rfl

theorem krawtchouk_degree_4 : projection k4 = ⟨0,0,0,0,16⟩ := rfl

def synth (u : Samples) : Samples :=
  ⟨u.a+4*u.b+6*u.c+4*u.d+u.e, u.a+2*u.b-2*u.d-u.e,
   u.a-2*u.c+u.e, u.a-2*u.b+2*u.d-u.e, u.a-4*u.b+6*u.c-4*u.d+u.e⟩

def gain (s : Int) (u : Samples) : Samples :=
  ⟨s*u.a,s*u.b,s*u.c,s*u.d,s*u.e⟩

private theorem sample_ext {u v : Samples} (ha : u.a = v.a) (hb : u.b = v.b)
    (hc : u.c = v.c) (hd : u.d = v.d) (he : u.e = v.e) : u = v := by
  cases u
  cases v
  cases ha
  cases hb
  cases hc
  cases hd
  cases he
  rfl

theorem krawtchouk_inverse (u : Samples) : synth (synth u) = gain 16 u := by
  apply sample_ext
  · exact poly_eq_of_norm (values [u.a, u.b, u.c, u.d, u.e])
      ((var 0+4*var 1+6*var 2+4*var 3+var 4)+4*(var 0+2*var 1-2*var 3-var 4)+6*(var 0-2*var 2+
       var 4)+4*(var 0-2*var 1+2*var 3-var 4)+(var 0-4*var 1+6*var 2-4*var 3+var 4))
      (16*var 0) rfl
  · exact poly_eq_of_norm (values [u.a, u.b, u.c, u.d, u.e])
      ((var 0+4*var 1+6*var 2+4*var 3+var 4)+2*(var 0+2*var 1-2*var 3-var 4)-2*(var 0-2*var 1+2*
       var 3-var 4)-(var 0-4*var 1+6*var 2-4*var 3+var 4))
      (16*var 1) rfl
  · exact poly_eq_of_norm (values [u.a, u.b, u.c, u.d, u.e])
      ((var 0+4*var 1+6*var 2+4*var 3+var 4)-2*(var 0-2*var 2+var 4)+(var 0-4*var 1+6*var 2-4*
       var 3+var 4))
      (16*var 2) rfl
  · exact poly_eq_of_norm (values [u.a, u.b, u.c, u.d, u.e])
      ((var 0+4*var 1+6*var 2+4*var 3+var 4)-2*(var 0+2*var 1-2*var 3-var 4)+2*(var 0-2*var 1+2*
       var 3-var 4)-(var 0-4*var 1+6*var 2-4*var 3+var 4))
      (16*var 3) rfl
  · exact poly_eq_of_norm (values [u.a, u.b, u.c, u.d, u.e])
      ((var 0+4*var 1+6*var 2+4*var 3+var 4)-4*(var 0+2*var 1-2*var 3-var 4)+6*(var 0-2*var 2+
       var 4)-4*(var 0-2*var 1+2*var 3-var 4)+(var 0-4*var 1+6*var 2-4*var 3+var 4))
      (16*var 4) rfl

theorem krawtchouk_energy (u : Samples) :
    weighted (synth u) (synth u) = 16*weighted u u := by
  exact poly_eq_of_norm (values [u.a, u.b, u.c, u.d, u.e])
    ((var 0+4*var 1+6*var 2+4*var 3+var 4)*(var 0+4*var 1+6*var 2+4*var 3+var 4)+4*(var 0+2*
     var 1-2*var 3-var 4)*(var 0+2*var 1-2*var 3-var 4)+6*(var 0-2*var 2+var 4)*(var 0-2*var 2+
     var 4)+4*(var 0-2*var 1+2*var 3-var 4)*(var 0-2*var 1+2*var 3-var 4)+(var 0-4*var 1+6*
     var 2-4*var 3+var 4)*(var 0-4*var 1+6*var 2-4*var 3+var 4))
    (16*(var 0*var 0+4*var 1*var 1+6*var 2*var 2+4*var 3*var 3+var 4*var 4)) rfl

theorem weighted_nonnegative (u : Samples) : 0 ≤ weighted u u := by
  unfold weighted
  rw [imul_assoc 4, imul_assoc 6, imul_assoc 4 u.d]
  exact ile_add_nonneg (ile_add_nonneg (ile_add_nonneg (ile_add_nonneg (isq_nonneg_af _)
    (imul_nonneg_af (by decide) (isq_nonneg_af _)))
    (imul_nonneg_af (by decide) (isq_nonneg_af _)))
    (imul_nonneg_af (by decide) (isq_nonneg_af _))) (isq_nonneg_af _)

theorem krawtchouk_injective {u v : Samples} (h : synth u = synth v) : u = v := by
  have e := congrArg synth h
  rw [krawtchouk_inverse, krawtchouk_inverse] at e
  have d : (16 : Int) ≠ 0 := by decide
  exact sample_ext (imul_cancel_ne_zero_af d (congrArg Samples.a e))
    (imul_cancel_ne_zero_af d (congrArg Samples.b e))
    (imul_cancel_ne_zero_af d (congrArg Samples.c e))
    (imul_cancel_ne_zero_af d (congrArg Samples.d e))
    (imul_cancel_ne_zero_af d (congrArg Samples.e e))

/-! ## Closed Newton–Cotes quadrature

Both stencils are for the mean on the unit interval. Exactness at
degree k means (k+1) times the kth unscaled moment equals D nᵏ,
where D is the weight denominator and n the panel count.
-/

def w8 := values [989,5888,-928,10496,-4540,10496,-928,5888,989]

def w9 := values [2857,15741,1080,19344,5778,5778,19344,1080,15741,2857]

def ipow (x : Int) : Nat → Int
  | 0 => 1
  | n+1 => x*ipow x n

def stencil (w : Nat → Int) (n : Nat) (f : Nat → Int) :=
  total (List.range (n+1)) (fun i => w i*f i)

def residual (w : Nat → Int) (D : Int) (n k : Nat) :=
  index k*stencil w n (fun i => ipow (.ofNat i) k)-D*ipow (.ofNat n) k

theorem quadrature_degree_0 :
    residual w8 28350 8 0 = 0 ∧ residual w9 89600 9 0 = 0 := ⟨rfl,rfl⟩

theorem quadrature_degree_1 :
    residual w8 28350 8 1 = 0 ∧ residual w9 89600 9 1 = 0 := ⟨rfl,rfl⟩

theorem quadrature_degree_2 :
    residual w8 28350 8 2 = 0 ∧ residual w9 89600 9 2 = 0 := ⟨rfl,rfl⟩

theorem quadrature_degree_3 :
    residual w8 28350 8 3 = 0 ∧ residual w9 89600 9 3 = 0 := ⟨rfl,rfl⟩

theorem quadrature_degree_4 :
    residual w8 28350 8 4 = 0 ∧ residual w9 89600 9 4 = 0 := ⟨rfl,rfl⟩

theorem quadrature_degree_5 :
    residual w8 28350 8 5 = 0 ∧ residual w9 89600 9 5 = 0 := ⟨rfl,rfl⟩

theorem quadrature_degree_6 :
    residual w8 28350 8 6 = 0 ∧ residual w9 89600 9 6 = 0 := ⟨rfl,rfl⟩

theorem quadrature_degree_7 :
    residual w8 28350 8 7 = 0 ∧ residual w9 89600 9 7 = 0 := ⟨rfl,rfl⟩

theorem quadrature_degree_8 :
    residual w8 28350 8 8 = 0 ∧ residual w9 89600 9 8 = 0 := ⟨rfl,rfl⟩

theorem quadrature_degree_9 :
    residual w8 28350 8 9 = 0 ∧ residual w9 89600 9 9 = 0 := ⟨rfl,rfl⟩

theorem quadrature_first_failure :
    residual w8 28350 8 10 = 716083200 ∧ residual w9 89600 9 10 = 4708368000 :=
  ⟨rfl,rfl⟩

theorem eight_lateral_weights :
    14175*w8 2 = -464*28350 ∧ w8 6 = w8 2 ∧ w8 2 < 0 ∧ w8 6 < 0 := by decide

theorem eight_central_weight :
    2835*w8 4 = -454*28350 ∧ w8 4 < 0 := by decide

theorem eight_negative_mass : w8 2+w8 4+w8 6 = -6396 := rfl

theorem nine_positive :
    0 < w9 0 ∧ 0 < w9 1 ∧ 0 < w9 2 ∧ 0 < w9 3 ∧ 0 < w9 4 ∧
    0 < w9 5 ∧ 0 < w9 6 ∧ 0 < w9 7 ∧ 0 < w9 8 ∧ 0 < w9 9 := by decide

def noise := values [1,1,-1,1,-1,1,-1,1,1]

theorem eight_noise_amplification :
    stencil w8 8 noise = 41142 ∧ 28350 < stencil w8 8 noise := by decide

theorem eight_order_reversal :
    stencil w8 8 (values [0,0,1,0,1,0,1,0,0]) < stencil w8 8 (fun _ => 0) := by decide

theorem nine_monotone (f g : Nat → Int) (h : ∀ i, f i ≤ g i) :
    stencil w9 9 f ≤ stencil w9 9 g := by
  apply total_mono
  intro i
  apply imul_le_left _ (h i)
  cases i with
  | zero => decide
  | succ i =>
    cases i with
    | zero => decide
    | succ i =>
      cases i with
      | zero => decide
      | succ i =>
        cases i with
        | zero => decide
        | succ i =>
          cases i with
          | zero => decide
          | succ i =>
            cases i with
            | zero => decide
            | succ i =>
              cases i with
              | zero => decide
              | succ i =>
                cases i with
                | zero => decide
                | succ i =>
                  cases i with
                  | zero => decide
                  | succ i =>
                    cases i with
                    | zero => decide
                    | succ i => exact ile_refl_af 0

theorem nine_constant (a : Int) : stencil w9 9 (fun _ => a) = 89600*a := by
  have h : total (List.range 10) w9 = 89600 := rfl
  calc
    _ = total (List.range 10) (fun i => a*w9 i) := total_congr _ (fun _ => imul_comm _ _)
    _ = _ := by rw [total_scale, h, imul_comm]

theorem nine_no_overshoot (f : Nat → Int) (a : Int) (h : ∀ i, f i ≤ a) :
    stencil w9 9 f ≤ 89600*a := by
  rw [← nine_constant]
  exact nine_monotone _ _ h

theorem nine_no_undershoot (f : Nat → Int) (a : Int) (h : ∀ i, a ≤ f i) :
    89600*a ≤ stencil w9 9 f := by
  rw [← nine_constant]
  exact nine_monotone _ _ h

/-! ## Artin presentation

Word n has n generators, hence n+1 strands. Equality in the presented
group is the least congruence generated by cancellation, braid moves
and far commutations. We work directly with it on representatives.
-/

inductive Word (n : Nat) where
  | one : Word n
  | over : Fin n → Word n
  | under : Fin n → Word n
  | cat : Word n → Word n → Word n

open Word

local infixl:70 " ⋄ " => Word.cat

inductive Moves {n : Nat} : Word n → Word n → Prop where
  | refl (a) : Moves a a
  | symm {a b} : Moves a b → Moves b a
  | trans {a b c} : Moves a b → Moves b c → Moves a c
  | pair {a b c d} : Moves a b → Moves c d → Moves (a ⋄ c) (b ⋄ d)
  | assoc (a b c) : Moves ((a ⋄ b) ⋄ c) (a ⋄ (b ⋄ c))
  | left (a) : Moves (one ⋄ a) a
  | right (a) : Moves (a ⋄ one) a
  | up (i) : Moves (over i ⋄ under i) one
  | down (i) : Moves (under i ⋄ over i) one
  | braid {i j : Fin n} : i.val+1 = j.val →
      Moves (over i ⋄ over j ⋄ over i) (over j ⋄ over i ⋄ over j)
  | apart {i j : Fin n} : i.val+2 ≤ j.val → Moves (over i ⋄ over j) (over j ⋄ over i)

local infix:50 " ≈ᵦ " => Moves

variable {n : Nat} {a b c d : Word n}

instance : Trans (@Moves n) Moves Moves := ⟨Moves.trans⟩

def inverse : Word n → Word n
  | one => one
  | over i => under i
  | under i => over i
  | cat x y => inverse y ⋄ inverse x

theorem inverse_involutive (x : Word n) : inverse (inverse x) = x := by
  induction x with
  | one => rfl
  | over i => rfl
  | under i => rfl
  | cat x y hx hy => rw [inverse, inverse, hx, hy]

theorem splice_cancel (x y : Word n) (h : a ⋄ b ≈ᵦ one) :
    x ⋄ a ⋄ (b ⋄ y) ≈ᵦ x ⋄ y :=
  calc
    _ ≈ᵦ x ⋄ (a ⋄ (b ⋄ y)) := Moves.assoc _ _ _
    _ ≈ᵦ x ⋄ (a ⋄ b ⋄ y) := Moves.pair (.refl _) (.symm (.assoc _ _ _))
    _ ≈ᵦ x ⋄ (one ⋄ y) := Moves.pair (.refl _) (.pair h (.refl _))
    _ ≈ᵦ x ⋄ y := Moves.pair (.refl _) (.left _)

theorem inverse_right (x : Word n) : x ⋄ inverse x ≈ᵦ one := by
  induction x with
  | one => exact Moves.left _
  | over i => exact Moves.up _
  | under i => exact Moves.down _
  | cat x y hx hy => exact (splice_cancel x (inverse x) hy).trans hx

theorem inverse_left (x : Word n) : inverse x ⋄ x ≈ᵦ one := by
  have h := inverse_right (inverse x)
  rw [inverse_involutive] at h
  exact h

theorem erase_prefix (x y : Word n) : inverse x ⋄ (x ⋄ y) ≈ᵦ y :=
  calc
    _ ≈ᵦ inverse x ⋄ x ⋄ y := (Moves.assoc _ _ _).symm
    _ ≈ᵦ one ⋄ y := Moves.pair (inverse_left _) (.refl _)
    _ ≈ᵦ y := Moves.left _

theorem erase_suffix (x y : Word n) : x ⋄ y ⋄ inverse y ≈ᵦ x :=
  calc
    _ ≈ᵦ x ⋄ (y ⋄ inverse y) := Moves.assoc _ _ _
    _ ≈ᵦ x ⋄ one := Moves.pair (.refl _) (inverse_right _)
    _ ≈ᵦ x := Moves.right _

theorem cancel_prefix (h : a ⋄ b ≈ᵦ a ⋄ c) : b ≈ᵦ c :=
  (erase_prefix a b).symm.trans ((Moves.pair (.refl _) h).trans (erase_prefix a c))

theorem cancel_suffix (h : b ⋄ a ≈ᵦ c ⋄ a) : b ≈ᵦ c :=
  (erase_suffix b a).symm.trans ((Moves.pair h (.refl _)).trans (erase_suffix c a))

theorem unique_inverse (h : a ⋄ b ≈ᵦ one) : b ≈ᵦ inverse a :=
  cancel_prefix (h.trans (inverse_right a).symm)

theorem inverse_congr (h : a ≈ᵦ b) : inverse a ≈ᵦ inverse b :=
  unique_inverse ((Moves.pair h.symm (.refl _)).trans (inverse_right a))

theorem solve_right (h : a ⋄ b ≈ᵦ c) : a ≈ᵦ c ⋄ inverse b :=
  (erase_suffix a b).symm.trans (Moves.pair h (.refl _))

theorem solve_left (h : a ⋄ b ≈ᵦ c) : b ≈ᵦ inverse a ⋄ c :=
  (erase_prefix a b).symm.trans (Moves.pair (.refl _) h)

theorem interchange (h : a ⋄ b ≈ᵦ b ⋄ c) : inverse a ⋄ b ≈ᵦ b ⋄ inverse c :=
  calc
    _ ≈ᵦ inverse a ⋄ b ⋄ c ⋄ inverse c := (erase_suffix _ _).symm
    _ ≈ᵦ inverse a ⋄ (b ⋄ c) ⋄ inverse c := Moves.pair (.assoc _ _ _) (.refl _)
    _ ≈ᵦ inverse a ⋄ (a ⋄ b) ⋄ inverse c := Moves.pair (.pair (.refl _) h.symm) (.refl _)
    _ ≈ᵦ b ⋄ inverse c := Moves.pair (erase_prefix _ _) (.refl _)

theorem transport_product (x : Word n) (h : a ⋄ x ≈ᵦ x ⋄ b) (g : c ⋄ x ≈ᵦ x ⋄ d) :
    a ⋄ c ⋄ x ≈ᵦ x ⋄ (b ⋄ d) :=
  calc
    _ ≈ᵦ a ⋄ (c ⋄ x) := Moves.assoc _ _ _
    _ ≈ᵦ a ⋄ (x ⋄ d) := Moves.pair (.refl _) g
    _ ≈ᵦ a ⋄ x ⋄ d := (Moves.assoc _ _ _).symm
    _ ≈ᵦ x ⋄ b ⋄ d := Moves.pair h (.refl _)
    _ ≈ᵦ x ⋄ (b ⋄ d) := Moves.assoc _ _ _

theorem transport_twice (x y : Word n) (h : a ⋄ x ≈ᵦ x ⋄ b) (g : b ⋄ y ≈ᵦ y ⋄ c) :
    a ⋄ (x ⋄ y) ≈ᵦ x ⋄ y ⋄ c :=
  calc
    _ ≈ᵦ a ⋄ x ⋄ y := (Moves.assoc _ _ _).symm
    _ ≈ᵦ x ⋄ b ⋄ y := Moves.pair h (.refl _)
    _ ≈ᵦ x ⋄ (b ⋄ y) := Moves.assoc _ _ _
    _ ≈ᵦ x ⋄ (y ⋄ c) := Moves.pair (.refl _) g
    _ ≈ᵦ x ⋄ y ⋄ c := (Moves.assoc _ _ _).symm

theorem far_commutativity {i j : Fin n} (h : i.val+2 ≤ j.val ∨ j.val+2 ≤ i.val) :
    over i ⋄ over j ≈ᵦ over j ⋄ over i := by
  cases h with
  | inl h => exact Moves.apart h
  | inr h => exact (Moves.apart h).symm

theorem far_mixed {i j : Fin n} (h : i.val+2 ≤ j.val ∨ j.val+2 ≤ i.val) :
    under i ⋄ over j ≈ᵦ over j ⋄ under i := interchange (far_commutativity h)

theorem far_negative {i j : Fin n} (h : i.val+2 ≤ j.val ∨ j.val+2 ≤ i.val) :
    under i ⋄ under j ≈ᵦ under j ⋄ under i := (inverse_congr (far_commutativity h)).symm

theorem adjacent_braid {i j : Fin n} (h : i.val+1 = j.val ∨ j.val+1 = i.val) :
    over i ⋄ over j ⋄ over i ≈ᵦ over j ⋄ over i ⋄ over j := by
  cases h with
  | inl h => exact Moves.braid h
  | inr h => exact (Moves.braid h).symm

theorem negative_braid {i j : Fin n} (h : i.val+1 = j.val ∨ j.val+1 = i.val) :
    under i ⋄ under j ⋄ under i ≈ᵦ under j ⋄ under i ⋄ under j :=
  (Moves.assoc _ _ _).trans ((inverse_congr (adjacent_braid h)).trans (.symm (.assoc _ _ _)))

theorem conjugate_braid {i j : Fin n} (h : i.val+1 = j.val ∨ j.val+1 = i.val) :
    under i ⋄ (over j ⋄ over i) ≈ᵦ over j ⋄ over i ⋄ under j :=
  interchange ((Moves.assoc _ _ _).symm.trans (adjacent_braid h))

def conjugate (x y : Word n) := x ⋄ y ⋄ inverse x

theorem conjugate_adjacent {i j : Fin n} (h : i.val+1 = j.val ∨ j.val+1 = i.val) :
    conjugate (over i ⋄ over j) (over i) ≈ᵦ over j :=
  (solve_right ((Moves.assoc _ _ _).symm.trans (adjacent_braid h).symm)).symm

theorem conjugate_composition (x y z : Word n) :
    conjugate (x ⋄ y) z ≈ᵦ conjugate x (conjugate y z) :=
  calc
    _ ≈ᵦ x ⋄ (y ⋄ z) ⋄ (inverse y ⋄ inverse x) := Moves.pair (.assoc _ _ _) (.refl _)
    _ ≈ᵦ x ⋄ (y ⋄ z) ⋄ inverse y ⋄ inverse x := (Moves.assoc _ _ _).symm
    _ ≈ᵦ _ := Moves.pair (.assoc _ _ _) (.refl _)

theorem conjugate_product (x y z : Word n) :
    conjugate x y ⋄ conjugate x z ≈ᵦ conjugate x (y ⋄ z) :=
  calc
    _ ≈ᵦ x ⋄ y ⋄ inverse x ⋄ (x ⋄ z) ⋄ inverse x := (Moves.assoc _ _ _).symm
    _ ≈ᵦ x ⋄ y ⋄ z ⋄ inverse x := Moves.pair (splice_cancel _ _ (inverse_left _)) (.refl _)
    _ ≈ᵦ _ := Moves.pair (.assoc _ _ _) (.refl _)

/-! ## Writhe descends to the presentation -/

def wr : Word n → Int
  | one => 0
  | over _ => 1
  | under _ => -1
  | cat x y => wr x + wr y

theorem wr_invariant (h : a ≈ᵦ b) : wr a = wr b := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ig => exact ih.trans ig
  | pair _ _ ih ig => exact (congrArg (· + _) ih).trans (congrArg (_ + ·) ig)
  | assoc => exact iadd_assoc _ _ _
  | left => exact izero_add _
  | right => exact iadd_zero _
  | up | down | braid | apart => rfl

theorem writhe_hom (h : a ≈ᵦ b) (g : c ≈ᵦ d) : wr (a ⋄ c) = wr b + wr d :=
  wr_invariant (Moves.pair h g)

theorem wr_inverse (x : Word n) : wr (inverse x) = -wr x := by
  have h : wr x + wr (inverse x) = 0 := wr_invariant (inverse_right x)
  exact iadd_left_cancel (h.trans (iadd_neg_right _).symm)

theorem wr_conjugate (x y : Word n) : wr (conjugate x y) = wr y := by
  change wr x + wr y + wr (inverse x) = _
  rw [wr_inverse, iadd_comm (wr x), iadd_assoc, iadd_neg_right, iadd_zero]

theorem wr_commutator (x y : Word n) : wr (conjugate x y ⋄ inverse y) = 0 := by
  rw [wr, wr_conjugate, wr_inverse, iadd_neg_right]

theorem wr_obstruction (h : wr a ≠ wr b) : ¬ (a ≈ᵦ b) :=
  fun g => h (wr_invariant g)

def repeated (x : Word n) : Nat → Word n
  | 0 => one
  | m+1 => repeated x m ⋄ x

theorem wr_power (x : Word n) (m : Nat) : wr (repeated x m) = Int.ofNat m * wr x := by
  induction m with
  | zero => exact (izero_mul _).symm
  | succ m ih =>
    change wr (repeated x m)+wr x = (Int.ofNat m + 1)*wr x
    rw [ih, iadd_mul, ione_mul]

theorem wr_positive_twists (i : Fin n) (m : Nat) :
    wr (repeated (over i) m) = Int.ofNat m := (wr_power _ _).trans (imul_one _)

theorem wr_negative_twists (i : Fin n) (m : Nat) :
    wr (repeated (under i) m) = -Int.ofNat m := by
  rw [wr_power, wr, imul_neg, imul_one]

theorem generator_infinite_order (i : Fin n) {m k : Nat}
    (h : repeated (over i) m ≈ᵦ repeated (over i) k) : m = k := by
  have e := wr_invariant h
  rw [wr_positive_twists, wr_positive_twists] at e
  exact Int.ofNat.inj e

theorem wr_surjective (i : Fin n) (t : Int) : ∃ w : Word n, wr w = t := by
  cases t with
  | ofNat m => exact ⟨_,wr_positive_twists i m⟩
  | negSucc m => exact ⟨_,wr_negative_twists i (m+1)⟩

/-! ## The three-strand half twist -/

def fstGen : Fin 2 := ⟨0,by decide⟩

def sndGen : Fin 2 := ⟨1,by decide⟩

def A := over fstGen

def B := over sndGen

def delta := A ⋄ B ⋄ A

def twist := delta ⋄ delta

private theorem two_generators (i : Fin 2) : i = fstGen ∨ i = sndGen := by
  cases i with
  | mk i h =>
    cases i with
    | zero => exact .inl rfl
    | succ i =>
      cases i with
      | zero => exact .inr rfl
      | succ i =>
        have g : i+1 < 1 := Nat.lt_of_succ_lt_succ h
        have r : i < 0 := Nat.lt_of_succ_lt_succ g
        exact False.elim (Nat.not_lt_zero _ r)

theorem garside_alternate : delta ≈ᵦ B ⋄ A ⋄ B := Moves.braid (i := fstGen) (j := sndGen) rfl

theorem garside_first : A ⋄ delta ≈ᵦ delta ⋄ B :=
  calc
    _ ≈ᵦ A ⋄ (B ⋄ A ⋄ B) := Moves.pair (.refl _) garside_alternate
    _ ≈ᵦ A ⋄ (B ⋄ A) ⋄ B := (Moves.assoc _ _ _).symm
    _ ≈ᵦ delta ⋄ B := Moves.pair (.symm (.assoc _ _ _)) (.refl _)

theorem garside_second : B ⋄ delta ≈ᵦ delta ⋄ A :=
  calc
    _ ≈ᵦ B ⋄ (A ⋄ B) ⋄ A := (Moves.assoc _ _ _).symm
    _ ≈ᵦ B ⋄ A ⋄ B ⋄ A := Moves.pair (.symm (.assoc _ _ _)) (.refl _)
    _ ≈ᵦ delta ⋄ A := Moves.pair garside_alternate.symm (.refl _)

theorem garside_negative_first : inverse A ⋄ delta ≈ᵦ delta ⋄ inverse B :=
  interchange garside_first

theorem garside_negative_second : inverse B ⋄ delta ≈ᵦ delta ⋄ inverse A :=
  interchange garside_second

theorem half_twist_conjugate (x y : Word 2) (h : x ⋄ delta ≈ᵦ delta ⋄ y) :
    conjugate delta y ≈ᵦ x := (solve_right h).symm

theorem twist_first : A ⋄ twist ≈ᵦ twist ⋄ A :=
  transport_twice _ _ garside_first garside_second

theorem twist_second : B ⋄ twist ≈ᵦ twist ⋄ B :=
  transport_twice _ _ garside_second garside_first

theorem twist_central (x : Word 2) : x ⋄ twist ≈ᵦ twist ⋄ x := by
  induction x with
  | one => exact (Moves.left _).trans (.symm (.right _))
  | over i =>
    rcases two_generators i with rfl | rfl
    · exact twist_first
    · exact twist_second
  | under i =>
    rcases two_generators i with rfl | rfl
    · exact interchange twist_first
    · exact interchange twist_second
  | cat x y hx hy => exact transport_product _ hx hy

theorem twist_power_central (x : Word 2) (m : Nat) :
    x ⋄ repeated twist m ≈ᵦ repeated twist m ⋄ x := by
  induction m with
  | zero => exact (Moves.right _).trans (.symm (.left _))
  | succ m ih => exact transport_twice _ _ ih (twist_central x)

theorem twist_conjugacy (x : Word 2) : conjugate x twist ≈ᵦ twist :=
  (solve_right (twist_central x).symm).symm

theorem twist_rotation : twist ≈ᵦ A ⋄ B ⋄ (A ⋄ B) ⋄ (A ⋄ B) :=
  calc
    _ ≈ᵦ delta ⋄ (B ⋄ A ⋄ B) := Moves.pair (.refl _) garside_alternate
    _ ≈ᵦ delta ⋄ (B ⋄ (A ⋄ B)) := Moves.pair (.refl _) (.assoc _ _ _)
    _ ≈ᵦ delta ⋄ B ⋄ (A ⋄ B) := (Moves.assoc _ _ _).symm
    _ ≈ᵦ _ := Moves.pair (.assoc _ _ _) (.refl _)

theorem twist_writhe (m : Nat) : wr (repeated twist m) = 6 * Int.ofNat m :=
  (wr_power twist m).trans (imul_comm _ _)

theorem twist_powers_distinct {m k : Nat}
    (h : repeated twist m ≈ᵦ repeated twist k) : m = k := by
  have e := wr_invariant h
  rw [twist_writhe, twist_writhe] at e
  exact Int.ofNat.inj (imul_cancel_ne_zero_af (by decide : (6 : Int) ≠ 0) e)

theorem half_not_full_power (m : Nat) : ¬ (delta ≈ᵦ repeated twist m) := by
  intro h
  have e : 3 = 6*Int.ofNat m := (wr_invariant h).trans (twist_writhe _)
  cases m with
  | zero => exact (by decide : (3 : Int) ≠ 6*Int.ofNat 0) e
  | succ m =>
    have g : (1 : Int) ≤ Int.ofNat (m+1) :=
      (izdiff_le_iff_nonneg _ _).mpr ⟨m, by rw [iadd_comm]; rfl⟩
    have d := imul_le_left (by decide : (0 : Int) ≤ 6) g
    rw [← e, imul_one] at d
    exact exclude_le (by decide : (3 : Int) < 6) d

/-! ## Reduced and unreduced Burau matrices

With row differences (x-y,y-z) the induced action is on the right.
We use column vectors in dimension three. The checks are polynomial in t.
At t = -1 the matrices and their inverses have integer entries.
-/

structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int

def mul2 (x y : M2) : M2 :=
  ⟨x.a*y.a+x.b*y.c, x.a*y.b+x.b*y.d,
   x.c*y.a+x.d*y.c, x.c*y.b+x.d*y.d⟩

private theorem ext2 {x y : M2}
    (ha : x.a = y.a) (hb : x.b = y.b)
    (hc : x.c = y.c) (hd : x.d = y.d) : x = y := by
  cases x
  cases y
  cases ha
  cases hb
  cases hc
  cases hd
  rfl

def left2 (t : Int) : M2 := ⟨-t,1,0,1⟩

def right2 (t : Int) : M2 := ⟨1,0,t,-t⟩

def half2 (t : Int) : M2 := ⟨0,-t,-t*t,0⟩

def id2 : M2 := ⟨1,0,0,1⟩

def det2 (x : M2) := x.a*x.d-x.b*x.c

def tr2 (x : M2) := x.a+x.d

theorem matrix_product_assoc (x y z : M2) :
    mul2 (mul2 x y) z = mul2 x (mul2 y z) := by
  apply ext2
  · exact poly_eq_of_norm (values [x.a, x.b, x.c, x.d, y.a, y.b, y.c, y.d, z.a, z.b, z.c, z.d])
      ((var 0*var 4+var 1*var 6)*var 8+(var 0*var 5+var 1*var 7)*var 10)
      (var 0*(var 4*var 8+var 5*var 10)+var 1*(var 6*var 8+var 7*var 10)) rfl
  · exact poly_eq_of_norm (values [x.a, x.b, x.c, x.d, y.a, y.b, y.c, y.d, z.a, z.b, z.c, z.d])
      ((var 0*var 4+var 1*var 6)*var 9+(var 0*var 5+var 1*var 7)*var 11)
      (var 0*(var 4*var 9+var 5*var 11)+var 1*(var 6*var 9+var 7*var 11)) rfl
  · exact poly_eq_of_norm (values [x.a, x.b, x.c, x.d, y.a, y.b, y.c, y.d, z.a, z.b, z.c, z.d])
      ((var 2*var 4+var 3*var 6)*var 8+(var 2*var 5+var 3*var 7)*var 10)
      (var 2*(var 4*var 8+var 5*var 10)+var 3*(var 6*var 8+var 7*var 10)) rfl
  · exact poly_eq_of_norm (values [x.a, x.b, x.c, x.d, y.a, y.b, y.c, y.d, z.a, z.b, z.c, z.d])
      ((var 2*var 4+var 3*var 6)*var 9+(var 2*var 5+var 3*var 7)*var 11)
      (var 2*(var 4*var 9+var 5*var 11)+var 3*(var 6*var 9+var 7*var 11)) rfl

theorem matrix_left_unit (x : M2) : mul2 id2 x = x := by
  apply ext2
  · exact poly_eq_of_norm (values [x.a, x.b, x.c, x.d])
      (1*var 0+0*var 2)
      (var 0) rfl
  · exact poly_eq_of_norm (values [x.a, x.b, x.c, x.d])
      (1*var 1+0*var 3)
      (var 1) rfl
  · exact poly_eq_of_norm (values [x.a, x.b, x.c, x.d])
      (0*var 0+1*var 2)
      (var 2) rfl
  · exact poly_eq_of_norm (values [x.a, x.b, x.c, x.d])
      (0*var 1+1*var 3)
      (var 3) rfl

theorem matrix_right_unit (x : M2) : mul2 x id2 = x := by
  apply ext2
  · exact poly_eq_of_norm (values [x.a, x.b, x.c, x.d])
      (var 0*1+var 1*0)
      (var 0) rfl
  · exact poly_eq_of_norm (values [x.a, x.b, x.c, x.d])
      (var 0*0+var 1*1)
      (var 1) rfl
  · exact poly_eq_of_norm (values [x.a, x.b, x.c, x.d])
      (var 2*1+var 3*0)
      (var 2) rfl
  · exact poly_eq_of_norm (values [x.a, x.b, x.c, x.d])
      (var 2*0+var 3*1)
      (var 3) rfl

theorem matrix_determinant (x y : M2) :
    det2 (mul2 x y) = det2 x * det2 y := by
  exact poly_eq_of_norm (values [x.a, x.b, x.c, x.d, y.a, y.b, y.c, y.d])
    ((var 0*var 4+var 1*var 6)*(var 2*var 5+var 3*var 7)-(var 0*var 5+var 1*var 7)*(var 2*
     var 4+var 3*var 6))
    ((var 0*var 3-var 1*var 2)*(var 4*var 7-var 5*var 6)) rfl

theorem matrix_trace_cycle (x y : M2) :
    tr2 (mul2 x y) = tr2 (mul2 y x) := by
  exact poly_eq_of_norm (values [x.a, x.b, x.c, x.d, y.a, y.b, y.c, y.d])
    ((var 0*var 4+var 1*var 6)+(var 2*var 5+var 3*var 7))
    ((var 4*var 0+var 5*var 2)+(var 6*var 1+var 7*var 3)) rfl

theorem left_det2 (t : Int) :
    det2 (left2 t) = -t := by
  exact poly_eq_of_norm (values [t])
    ((-var 0)*1-1*0)
    (-var 0) rfl

theorem right_det2 (t : Int) :
    det2 (right2 t) = -t := by
  exact poly_eq_of_norm (values [t])
    (1*(-var 0)-0*var 0)
    (-var 0) rfl

theorem half_det2 (t : Int) :
    det2 (half2 t) = -t*t*t := by
  exact poly_eq_of_norm (values [t])
    (0*0-(-var 0)*(-var 0*var 0))
    (-var 0*var 0*var 0) rfl

theorem forward2 (t : Int) :
    mul2 (left2 t) (right2 t) = ⟨0,-t,t,-t⟩ := by
  apply ext2
  · exact poly_eq_of_norm (values [t])
      ((-var 0)*1+1*var 0)
      (0) rfl
  · exact poly_eq_of_norm (values [t])
      ((-var 0)*0+1*(-var 0))
      (-var 0) rfl
  · exact poly_eq_of_norm (values [t])
      (0*1+1*var 0)
      (var 0) rfl
  · exact poly_eq_of_norm (values [t])
      (0*0+1*(-var 0))
      (-var 0) rfl

theorem backward2 (t : Int) :
    mul2 (right2 t) (left2 t) = ⟨-t,1,-t*t,0⟩ := by
  apply ext2
  · exact poly_eq_of_norm (values [t])
      (1*(-var 0)+0*0)
      (-var 0) rfl
  · exact poly_eq_of_norm (values [t])
      (1*1+0*1)
      (1) rfl
  · exact poly_eq_of_norm (values [t])
      (var 0*(-var 0)+(-var 0)*0)
      (-var 0*var 0) rfl
  · exact poly_eq_of_norm (values [t])
      (var 0*1+(-var 0)*1)
      (0) rfl

theorem aba2 (t : Int) :
    mul2 (mul2 (left2 t) (right2 t)) (left2 t) = half2 t := by
  rw [forward2]
  apply ext2
  · exact poly_eq_of_norm (values [t])
      (0*(-var 0)+(-var 0)*0)
      (0) rfl
  · exact poly_eq_of_norm (values [t])
      (0*1+(-var 0)*1)
      (-var 0) rfl
  · exact poly_eq_of_norm (values [t])
      (var 0*(-var 0)+(-var 0)*0)
      (-var 0*var 0) rfl
  · exact poly_eq_of_norm (values [t])
      (var 0*1+(-var 0)*1)
      (0) rfl

theorem bab2 (t : Int) :
    mul2 (mul2 (right2 t) (left2 t)) (right2 t) = half2 t := by
  rw [backward2]
  apply ext2
  · exact poly_eq_of_norm (values [t])
      ((-var 0)*1+1*var 0)
      (0) rfl
  · exact poly_eq_of_norm (values [t])
      ((-var 0)*0+1*(-var 0))
      (-var 0) rfl
  · exact poly_eq_of_norm (values [t])
      ((-var 0*var 0)*1+0*var 0)
      (-var 0*var 0) rfl
  · exact poly_eq_of_norm (values [t])
      ((-var 0*var 0)*0+0*(-var 0))
      (0) rfl

theorem burau_braid2 (t : Int) :
    mul2 (mul2 (left2 t) (right2 t)) (left2 t) =
      mul2 (mul2 (right2 t) (left2 t)) (right2 t) :=
  (aba2 t).trans (bab2 t).symm

theorem full_twist_scalar (t : Int) :
    mul2 (half2 t) (half2 t) = ⟨t*t*t,0,0,t*t*t⟩ := by
  apply ext2
  · exact poly_eq_of_norm (values [t])
      (0*0+(-var 0)*(-var 0*var 0))
      (var 0*var 0*var 0) rfl
  · exact poly_eq_of_norm (values [t])
      (0*(-var 0)+(-var 0)*0)
      (0) rfl
  · exact poly_eq_of_norm (values [t])
      ((-var 0*var 0)*0+0*(-var 0*var 0))
      (0) rfl
  · exact poly_eq_of_norm (values [t])
      ((-var 0*var 0)*(-var 0)+0*0)
      (var 0*var 0*var 0) rfl

theorem reduced_noncommutative (t : Int) :
    mul2 (left2 t) (right2 t) ≠ mul2 (right2 t) (left2 t) := by
  rw [forward2, backward2]
  intro h
  have e : (0 : Int) = -t := congrArg M2.a h
  have g : -t = 1 := congrArg M2.b h
  exact (by decide : (0 : Int) ≠ 1) (e.trans g)

theorem reduced_collapse :
    mul2 (half2 (-1)) (half2 (-1)) = ⟨-1,0,0,-1⟩ ∧
    mul2 (half2 1) (half2 1) = id2 := ⟨rfl,rfl⟩

structure M3 where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int
  g : Int
  h : Int
  i : Int

def mul3 (x y : M3) : M3 :=
  ⟨x.a*y.a+x.b*y.d+x.c*y.g, x.a*y.b+x.b*y.e+x.c*y.h, x.a*y.c+x.b*y.f+x.c*y.i,
   x.d*y.a+x.e*y.d+x.f*y.g, x.d*y.b+x.e*y.e+x.f*y.h, x.d*y.c+x.e*y.f+x.f*y.i,
   x.g*y.a+x.h*y.d+x.i*y.g, x.g*y.b+x.h*y.e+x.i*y.h, x.g*y.c+x.h*y.f+x.i*y.i⟩

private theorem ext3 {x y : M3}
    (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c)
    (hd : x.d = y.d) (he : x.e = y.e) (hf : x.f = y.f)
    (hg : x.g = y.g) (hh : x.h = y.h) (hi : x.i = y.i) : x = y := by
  cases x
  cases y
  cases ha
  cases hb
  cases hc
  cases hd
  cases he
  cases hf
  cases hg
  cases hh
  cases hi
  rfl

def left3 (t : Int) : M3 := ⟨1-t,t,0,1,0,0,0,0,1⟩

def right3 (t : Int) : M3 := ⟨1,0,0,0,1-t,t,0,1,0⟩

def half3 (t : Int) : M3 := ⟨1-t,t*(1-t),t*t,1-t,t,0,1,0,0⟩

def id3 : M3 := ⟨1,0,0,0,1,0,0,0,1⟩

def det3 (x : M3) :=
  x.a*(x.e*x.i-x.f*x.h)-x.b*(x.d*x.i-x.f*x.g)+x.c*(x.d*x.h-x.e*x.g)

theorem left_det3 (t : Int) :
    det3 (left3 t) = -t := by
  exact poly_eq_of_norm (values [t])
    ((1-var 0)*(0*1-0*0)-var 0*(1*1-0*0)+0*(1*0-0*0))
    (-var 0) rfl

theorem right_det3 (t : Int) :
    det3 (right3 t) = -t := by
  exact poly_eq_of_norm (values [t])
    (1*((1-var 0)*0-var 0*1)-0*(0*0-var 0*0)+0*(0*1-(1-var 0)*0))
    (-var 0) rfl

theorem half_det3 (t : Int) :
    det3 (half3 t) = -t*t*t := by
  exact poly_eq_of_norm (values [t])
    ((1-var 0)*(var 0*0-0*0)-(var 0*(1-var 0))*((1-var 0)*0-0*1)+(var 0*var 0)*((1-var 0)*0-
     var 0*1))
    (-var 0*var 0*var 0) rfl

theorem forward3 (t : Int) :
    mul3 (left3 t) (right3 t) = ⟨1-t,t*(1-t),t*t,1,0,0,0,1,0⟩ := by
  apply ext3
  · exact poly_eq_of_norm (values [t])
      ((1-var 0)*1+var 0*0+0*0)
      (1-var 0) rfl
  · exact poly_eq_of_norm (values [t])
      ((1-var 0)*0+var 0*(1-var 0)+0*1)
      (var 0*(1-var 0)) rfl
  · exact poly_eq_of_norm (values [t])
      ((1-var 0)*0+var 0*var 0+0*0)
      (var 0*var 0) rfl
  · exact poly_eq_of_norm (values [t])
      (1*1+0*0+0*0)
      (1) rfl
  · exact poly_eq_of_norm (values [t])
      (1*0+0*(1-var 0)+0*1)
      (0) rfl
  · exact poly_eq_of_norm (values [t])
      (1*0+0*var 0+0*0)
      (0) rfl
  · exact poly_eq_of_norm (values [t])
      (0*1+0*0+1*0)
      (0) rfl
  · exact poly_eq_of_norm (values [t])
      (0*0+0*(1-var 0)+1*1)
      (1) rfl
  · exact poly_eq_of_norm (values [t])
      (0*0+0*var 0+1*0)
      (0) rfl

theorem backward3 (t : Int) :
    mul3 (right3 t) (left3 t) = ⟨1-t,t,0,1-t,0,t,1,0,0⟩ := by
  apply ext3
  · exact poly_eq_of_norm (values [t])
      (1*(1-var 0)+0*1+0*0)
      (1-var 0) rfl
  · exact poly_eq_of_norm (values [t])
      (1*var 0+0*0+0*0)
      (var 0) rfl
  · exact poly_eq_of_norm (values [t])
      (1*0+0*0+0*1)
      (0) rfl
  · exact poly_eq_of_norm (values [t])
      (0*(1-var 0)+(1-var 0)*1+var 0*0)
      (1-var 0) rfl
  · exact poly_eq_of_norm (values [t])
      (0*var 0+(1-var 0)*0+var 0*0)
      (0) rfl
  · exact poly_eq_of_norm (values [t])
      (0*0+(1-var 0)*0+var 0*1)
      (var 0) rfl
  · exact poly_eq_of_norm (values [t])
      (0*(1-var 0)+1*1+0*0)
      (1) rfl
  · exact poly_eq_of_norm (values [t])
      (0*var 0+1*0+0*0)
      (0) rfl
  · exact poly_eq_of_norm (values [t])
      (0*0+1*0+0*1)
      (0) rfl

theorem aba3 (t : Int) :
    mul3 (mul3 (left3 t) (right3 t)) (left3 t) = half3 t := by
  rw [forward3]
  apply ext3
  · exact poly_eq_of_norm (values [t])
      ((1-var 0)*(1-var 0)+(var 0*(1-var 0))*1+(var 0*var 0)*0)
      (1-var 0) rfl
  · exact poly_eq_of_norm (values [t])
      ((1-var 0)*var 0+(var 0*(1-var 0))*0+(var 0*var 0)*0)
      (var 0*(1-var 0)) rfl
  · exact poly_eq_of_norm (values [t])
      ((1-var 0)*0+(var 0*(1-var 0))*0+(var 0*var 0)*1)
      (var 0*var 0) rfl
  · exact poly_eq_of_norm (values [t])
      (1*(1-var 0)+0*1+0*0)
      (1-var 0) rfl
  · exact poly_eq_of_norm (values [t])
      (1*var 0+0*0+0*0)
      (var 0) rfl
  · exact poly_eq_of_norm (values [t])
      (1*0+0*0+0*1)
      (0) rfl
  · exact poly_eq_of_norm (values [t])
      (0*(1-var 0)+1*1+0*0)
      (1) rfl
  · exact poly_eq_of_norm (values [t])
      (0*var 0+1*0+0*0)
      (0) rfl
  · exact poly_eq_of_norm (values [t])
      (0*0+1*0+0*1)
      (0) rfl

theorem bab3 (t : Int) :
    mul3 (mul3 (right3 t) (left3 t)) (right3 t) = half3 t := by
  rw [backward3]
  apply ext3
  · exact poly_eq_of_norm (values [t])
      ((1-var 0)*1+var 0*0+0*0)
      (1-var 0) rfl
  · exact poly_eq_of_norm (values [t])
      ((1-var 0)*0+var 0*(1-var 0)+0*1)
      (var 0*(1-var 0)) rfl
  · exact poly_eq_of_norm (values [t])
      ((1-var 0)*0+var 0*var 0+0*0)
      (var 0*var 0) rfl
  · exact poly_eq_of_norm (values [t])
      ((1-var 0)*1+0*0+var 0*0)
      (1-var 0) rfl
  · exact poly_eq_of_norm (values [t])
      ((1-var 0)*0+0*(1-var 0)+var 0*1)
      (var 0) rfl
  · exact poly_eq_of_norm (values [t])
      ((1-var 0)*0+0*var 0+var 0*0)
      (0) rfl
  · exact poly_eq_of_norm (values [t])
      (1*1+0*0+0*0)
      (1) rfl
  · exact poly_eq_of_norm (values [t])
      (1*0+0*(1-var 0)+0*1)
      (0) rfl
  · exact poly_eq_of_norm (values [t])
      (1*0+0*var 0+0*0)
      (0) rfl

theorem burau_braid3 (t : Int) :
    mul3 (mul3 (left3 t) (right3 t)) (left3 t) =
      mul3 (mul3 (right3 t) (left3 t)) (right3 t) :=
  (aba3 t).trans (bab3 t).symm

theorem unreduced_noncommutative (t : Int) :
    mul3 (left3 t) (right3 t) ≠ mul3 (right3 t) (left3 t) := by
  rw [forward3, backward3]
  intro h
  exact (by decide : (0 : Int) ≠ 1) (congrArg M3.g h)

def act (m : M3) (x y z : Int) :=
  (m.a*x+m.b*y+m.c*z,m.d*x+m.e*y+m.f*z,m.g*x+m.h*y+m.i*z)

def reduceRow (m : M2) (u v : Int) := (u*m.a+v*m.c,u*m.b+v*m.d)

def diffs (v : Int × Int × Int) := (v.1-v.2.1,v.2.1-v.2.2)

def fixedForm (t : Int) (v : Int × Int × Int) := v.1+t*v.2.1+t*t*v.2.2

theorem left_diagonal (t x : Int) : act (left3 t) x x x = (x,x,x) := by
  apply Prod.ext
  · exact poly_eq_of_norm (values [t, x])
      ((1-var 0)*var 1+var 0*var 1+0*var 1)
      (var 1) rfl
  · apply Prod.ext
    · exact poly_eq_of_norm (values [t, x])
        (1*var 1+0*var 1+0*var 1)
        (var 1) rfl
    · exact poly_eq_of_norm (values [t, x])
        (0*var 1+0*var 1+1*var 1)
        (var 1) rfl

theorem left_invariant (t x y z : Int) :
    fixedForm t (act (left3 t) x y z) = x+t*y+t*t*z := by
  exact poly_eq_of_norm (values [t, x, y, z])
    (((1-var 0)*var 1+var 0*var 2+0*var 3)+var 0*(1*var 1+0*var 2+0*var 3)+(var 0*var 0)*(0*
     var 1+0*var 2+1*var 3))
    (var 1+var 0*var 2+var 0*var 0*var 3) rfl

theorem left_reduction (t x y z : Int) :
    diffs (act (left3 t) x y z) = reduceRow (left2 t) (x-y) (y-z) := by
  apply Prod.ext
  · exact poly_eq_of_norm (values [t, x, y, z])
      (((1-var 0)*var 1+var 0*var 2+0*var 3)-(1*var 1+0*var 2+0*var 3))
      ((var 1-var 2)*(-var 0)+(var 2-var 3)*0) rfl
  · exact poly_eq_of_norm (values [t, x, y, z])
      ((1*var 1+0*var 2+0*var 3)-(0*var 1+0*var 2+1*var 3))
      ((var 1-var 2)*1+(var 2-var 3)*1) rfl

theorem right_diagonal (t x : Int) : act (right3 t) x x x = (x,x,x) := by
  apply Prod.ext
  · exact poly_eq_of_norm (values [t, x])
      (1*var 1+0*var 1+0*var 1)
      (var 1) rfl
  · apply Prod.ext
    · exact poly_eq_of_norm (values [t, x])
        (0*var 1+(1-var 0)*var 1+var 0*var 1)
        (var 1) rfl
    · exact poly_eq_of_norm (values [t, x])
        (0*var 1+1*var 1+0*var 1)
        (var 1) rfl

theorem right_invariant (t x y z : Int) :
    fixedForm t (act (right3 t) x y z) = x+t*y+t*t*z := by
  exact poly_eq_of_norm (values [t, x, y, z])
    ((1*var 1+0*var 2+0*var 3)+var 0*(0*var 1+(1-var 0)*var 2+var 0*var 3)+(var 0*var 0)*(0*
     var 1+1*var 2+0*var 3))
    (var 1+var 0*var 2+var 0*var 0*var 3) rfl

theorem right_reduction (t x y z : Int) :
    diffs (act (right3 t) x y z) = reduceRow (right2 t) (x-y) (y-z) := by
  apply Prod.ext
  · exact poly_eq_of_norm (values [t, x, y, z])
      ((1*var 1+0*var 2+0*var 3)-(0*var 1+(1-var 0)*var 2+var 0*var 3))
      ((var 1-var 2)*1+(var 2-var 3)*var 0) rfl
  · exact poly_eq_of_norm (values [t, x, y, z])
      ((0*var 1+(1-var 0)*var 2+var 0*var 3)-(0*var 1+1*var 2+0*var 3))
      ((var 1-var 2)*0+(var 2-var 3)*(-var 0)) rfl

/-! ## A signed representation and separation of words

Specializing at t = -1 gives elementary shears. Soundness is by induction
on the derivation of equality, so distinct images separate group elements.
-/

def positive (i : Fin 2) : M2 :=
  match i.val with
  | 0 => left2 (-1)
  | _+1 => right2 (-1)

def negative (i : Fin 2) : M2 :=
  match i.val with
  | 0 => ⟨1,-1,0,1⟩
  | _+1 => ⟨1,0,1,1⟩

def burau : Word 2 → M2
  | one => id2
  | over i => positive i
  | under i => negative i
  | cat x y => mul2 (burau x) (burau y)

theorem inverse_generators (i : Fin 2) :
    mul2 (positive i) (negative i) = id2 ∧ mul2 (negative i) (positive i) = id2 := by
  rcases two_generators i with rfl | rfl <;> exact ⟨rfl,rfl⟩

theorem burau_invariant {x y : Word 2} (h : x ≈ᵦ y) : burau x = burau y := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ig => exact ih.trans ig
  | pair _ _ ih ig => rw [burau, burau, ih, ig]
  | assoc => exact matrix_product_assoc _ _ _
  | left => exact matrix_left_unit _
  | right => exact matrix_right_unit _
  | up i => exact (inverse_generators i).1
  | down i => exact (inverse_generators i).2
  | @braid i j _ =>
    rcases two_generators i with rfl | rfl <;> rcases two_generators j with rfl | rfl
    · rfl
    · exact burau_braid2 (-1)
    · exact (burau_braid2 (-1)).symm
    · rfl
  | @apart i j h =>
    have impossible : i.val+2 < 2 := Nat.lt_of_le_of_lt h j.isLt
    exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ impossible)))

theorem special_linear (x : Word 2) : det2 (burau x) = 1 := by
  induction x with
  | one => rfl
  | over i => rcases two_generators i with rfl | rfl <;> rfl
  | under i => rcases two_generators i with rfl | rfl <;> rfl
  | cat x y hx hy => rw [burau, matrix_determinant, hx, hy]; rfl

theorem inverse_image (x : Word 2) :
    mul2 (burau x) (burau (inverse x)) = id2 ∧ mul2 (burau (inverse x)) (burau x) = id2 :=
  ⟨burau_invariant (inverse_right x),burau_invariant (inverse_left x)⟩

theorem conjugate_trace (x y : Word 2) : tr2 (burau (conjugate x y)) = tr2 (burau y) := by
  rw [conjugate, burau, burau, matrix_trace_cycle, ← matrix_product_assoc,
      (inverse_image x).2, matrix_left_unit]

theorem nonabelian : ¬ (A ⋄ B ≈ᵦ B ⋄ A) :=
  fun h => reduced_noncommutative (-1) (burau_invariant h)

theorem commutator_nontrivial : ¬ (conjugate A B ⋄ inverse B ≈ᵦ one) := by
  intro h
  have e : (2 : Int) = 1 := congrArg M2.d (burau_invariant h)
  exact (by decide : (2 : Int) ≠ 1) e

theorem writhe_kernel : ∃ w : Word 2, wr w = 0 ∧ ¬ (w ≈ᵦ one) :=
  ⟨_, wr_commutator A B, commutator_nontrivial⟩

theorem burau_kernel : ∃ w : Word 2, burau w = id2 ∧ ¬ (w ≈ᵦ one) :=
  ⟨twist ⋄ twist, rfl, wr_obstruction (by decide)⟩

theorem generator_not_central : ¬ (A ⋄ delta ≈ᵦ delta ⋄ A) := by
  intro h
  have e : B ≈ᵦ A := cancel_prefix (garside_first.symm.trans h)
  exact nonabelian ((Moves.pair (.refl A) e).trans (.pair e.symm (.refl A)))

theorem zero_writhe_not_conjugate (x : Word 2) :
    ¬ (conjugate x (conjugate A B ⋄ inverse B) ≈ᵦ one) := by
  intro h
  have e := (conjugate_trace x (conjugate A B ⋄ inverse B)).symm.trans
    (congrArg tr2 (burau_invariant h))
  exact (by decide : (3 : Int) ≠ 2) e

end ExactCert8.Spectral
