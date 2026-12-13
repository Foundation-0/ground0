-- SPDX-License-Identifier: Apache-2.0
import LorentzSchwarzschildRelativityCore

/-!
# Finite Dirichlet rings, polynomial elimination and allocation

All convolution identities are pointwise, including the two cancellation
directions in inversion. Polynomial certificates use integer coefficients.
The allocation denominators are the sizes of the permutation groups.
-/

namespace ExactCert6.Arithmetic

open PExpr
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-! ## The divisor-closed interval from one to twelve

The row for 12 contains both 3·4 and 4·3 as well as 2·6 and 6·2.
The basis test checks every row against ordinary multiplication.
Restriction preserves convolution, so each shorter prefix inherits
the same ring operations.
-/

inductive Index where
  | n1 | n2 | n3 | n4 | n5 | n6 | n7 | n8 | n9 | n10 | n11 | n12

abbrev AF := Index → Int

def weight : Index → Nat
  | .n1 => 1
  | .n2 => 2
  | .n3 => 3
  | .n4 => 4
  | .n5 => 5
  | .n6 => 6
  | .n7 => 7
  | .n8 => 8
  | .n9 => 9
  | .n10 => 10
  | .n11 => 11
  | .n12 => 12

def epsilon : AF
  | .n1 => 1
  | .n2 => 0
  | .n3 => 0
  | .n4 => 0
  | .n5 => 0
  | .n6 => 0
  | .n7 => 0
  | .n8 => 0
  | .n9 => 0
  | .n10 => 0
  | .n11 => 0
  | .n12 => 0

def factors : Index → List (Index × Index)
  | .n1 => [(.n1, .n1)]
  | .n2 => [(.n1, .n2), (.n2, .n1)]
  | .n3 => [(.n1, .n3), (.n3, .n1)]
  | .n4 => [(.n1, .n4), (.n2, .n2), (.n4, .n1)]
  | .n5 => [(.n1, .n5), (.n5, .n1)]
  | .n6 => [(.n1, .n6), (.n2, .n3), (.n3, .n2), (.n6, .n1)]
  | .n7 => [(.n1, .n7), (.n7, .n1)]
  | .n8 => [(.n1, .n8), (.n2, .n4), (.n4, .n2), (.n8, .n1)]
  | .n9 => [(.n1, .n9), (.n3, .n3), (.n9, .n1)]
  | .n10 => [(.n1, .n10), (.n2, .n5), (.n5, .n2), (.n10, .n1)]
  | .n11 => [(.n1, .n11), (.n11, .n1)]
  | .n12 => [(.n1, .n12), (.n2, .n6), (.n3, .n4), (.n4, .n3), (.n6, .n2), (.n12, .n1)]

open Finite

def conv (f g : AF) (n : Index) := total (factors n) (fun ij => f ij.1 * g ij.2)

def spike (i : Index) : AF := fun n => if weight i == weight n then 1 else 0

theorem basis_product (i j n : Index) :
    conv (spike i) (spike j) n = if weight i * weight j == weight n then 1 else 0 := by
  cases i <;> cases j <;> cases n <;> rfl

/-- Evaluation at the multiplicative identity preserves convolution products. -/
theorem first_product (f g : AF) : conv f g .n1 = f .n1 * g .n1 := iadd_zero _

theorem first_zero {f : AF} (h : f .n1 = 0) (g : AF) : conv f g .n1 = 0 := by
  rw [first_product, h, izero_mul]

theorem no_inverse {f : AF} (h : f .n1 = 0) :
    ¬ ∃ g : AF, ∀ n, conv f g n = epsilon n := by
  rintro ⟨g, hg⟩
  have bad := (first_zero h g).symm.trans (hg .n1)
  exact (by decide : (0 : Int) ≠ 1) bad

/-- Reify a divisor sum. The two association orders are then checked
on 36 independent indeterminates, one block per input function. -/
def encode (xs : List (Index × Index)) (f g : Index → PExpr) : PExpr :=
  match xs with
  | [] => 0
  | (i,j) :: more => f i * g j + encode more f g

def symbolic (f g : Index → PExpr) (n : Index) := encode (factors n) f g

theorem eval_convolution (e : Nat → Int) (f g : Index → PExpr) (u v : AF)
    (hu : ∀ i, evalExpr e (f i) = u i) (hv : ∀ j, evalExpr e (g j) = v j)
    (n : Index) : evalExpr e (symbolic f g n) = conv u v n := by
  unfold symbolic conv
  induction factors n with
  | nil => rfl
  | cons ij xs ih =>
    change evalExpr e (f ij.1) * evalExpr e (g ij.2) + evalExpr e (encode xs f g) =
      u ij.1 * v ij.2 + total xs (fun t => u t.1 * v t.2)
    rw [hu, hv, ih]

private def block (k : Nat) (i : Index) := var (k + weight i)
private def samples (f : AF) :=
  [f .n1, f .n2, f .n3, f .n4, f .n5, f .n6, f .n7, f .n8, f .n9, f .n10, f .n11, f .n12]

theorem conv_comm (f g : AF) (n : Index) : conv f g n = conv g f n := by
  let e := values (0 :: (samples f ++ samples g))
  have hf : ∀ i, evalExpr e (block 0 i) = f i := by intro i; cases i <;> rfl
  have hg : ∀ i, evalExpr e (block 12 i) = g i := by intro i; cases i <;> rfl
  rw [← eval_convolution e _ _ f g hf hg, ← eval_convolution e _ _ g f hg hf]
  apply poly_eq_of_norm
  cases n <;> rfl

theorem conv_assoc (f g h : AF) (n : Index) :
    conv (conv f g) h n = conv f (conv g h) n := by
  let e := values (0 :: (samples f ++ samples g ++ samples h))
  have hf : ∀ i, evalExpr e (block 0 i) = f i := by intro i; cases i <;> rfl
  have hg : ∀ i, evalExpr e (block 12 i) = g i := by intro i; cases i <;> rfl
  have hh : ∀ i, evalExpr e (block 24 i) = h i := by intro i; cases i <;> rfl
  have hfg := eval_convolution e _ _ f g hf hg
  have hgh := eval_convolution e _ _ g h hg hh
  rw [← eval_convolution e _ _ _ _ hfg hh, ← eval_convolution e _ _ _ _ hf hgh]
  apply poly_eq_of_norm
  cases n <;> rfl

theorem conv_unit (f : AF) (n : Index) : conv epsilon f n = f n := by
  cases n <;> unfold conv factors <;> dsimp only [total, epsilon] <;>
    repeat first | rw [ione_mul] | rw [izero_mul] | rw [iadd_zero]

theorem conv_unit_right (f : AF) (n : Index) : conv f epsilon n = f n :=
  (conv_comm f _ _).trans (conv_unit f n)

theorem conv_congr_left {f g : AF} (h : ∀ n, f n = g n) (k : AF) (n : Index) :
    conv f k n = conv g k n := by
  exact total_congr _ (fun ij => congrArg (· * k ij.2) (h ij.1))

theorem conv_congr_right {f g : AF} (h : ∀ n, f n = g n) (k : AF) (n : Index) :
    conv k f n = conv k g n :=
  (conv_comm k f n).trans ((conv_congr_left h k n).trans (conv_comm _ _ _))

def plus (f g : AF) : AF := fun n => f n + g n
def scale (a : Int) (f : AF) : AF := fun n => a * f n

theorem conv_add (f g k : AF) (n : Index) :
    conv (plus f g) k n = conv f k n + conv g k n := by
  unfold conv plus
  rw [← total_add]
  exact total_congr _ (fun _ => iadd_mul _ _ _)

theorem conv_add_right (f g k : AF) (n : Index) :
    conv f (plus g k) n = conv f g n + conv f k n := by
  rw [conv_comm, conv_add, conv_comm g, conv_comm k]

theorem conv_scale (a : Int) (f g : AF) (n : Index) :
    conv (scale a f) g n = a * conv f g n := by
  unfold conv scale
  rw [← total_scale]
  exact total_congr _ (fun _ => imul_assoc _ _ _)

theorem conv_zero (f : AF) (n : Index) : conv (fun _ => 0) f n = 0 := by
  exact (total_congr (factors n) (fun ij => izero_mul (f ij.2))).trans (total_zero _)

theorem conv_neg (f g : AF) (n : Index) :
    conv (fun i => -f i) g n = -conv f g n := by
  have s : ∀ a : Int, (-1) * a = -a := fun a => (ineg_mul 1 a).trans (congrArg Neg.neg (ione_mul _))
  rw [conv_congr_left (g := scale (-1) f) (fun i => (s (f i)).symm), conv_scale, s]

theorem conv_exchange (f g k : AF) (n : Index) :
    conv f (conv g k) n = conv g (conv f k) n := by
  rw [← conv_assoc, ← conv_assoc]
  exact conv_congr_left (conv_comm f g) k n

def Inverse (f g : AF) := ∀ n, conv f g n = epsilon n

theorem inverse_swap {f g : AF} (h : Inverse f g) : Inverse g f :=
  fun n => (conv_comm g f n).trans (h n)

theorem inversion {f g : AF} (h : Inverse f g) (u : AF) (n : Index) :
    conv f (conv g u) n = u n := by
  rw [← conv_assoc, conv_congr_left h, conv_unit]

theorem inverse_cancel {f g u v : AF} (h : Inverse f g)
    (e : ∀ n, conv g u n = conv g v n) (n : Index) : u n = v n :=
  (inversion h u n).symm.trans ((conv_congr_right e f n).trans (inversion h v n))

theorem inverse_unique {f g k : AF} (h : Inverse f g) (e : Inverse f k)
    (n : Index) : g n = k n :=
  inverse_cancel (inverse_swap h) (fun i => (h i).trans (e i).symm) n

theorem inverse_product {f g u v : AF} (h : Inverse f g) (e : Inverse u v) :
    Inverse (conv f u) (conv g v) := by
  intro n
  rw [conv_assoc, conv_congr_right (conv_exchange u g v),
    conv_congr_right (conv_congr_right e g), conv_congr_right (conv_unit_right g), h]

/-! ## Arithmetic functions and inversion -/

def ones : AF := fun _ => 1

def identity : AF
  | .n1 => 1
  | .n2 => 2
  | .n3 => 3
  | .n4 => 4
  | .n5 => 5
  | .n6 => 6
  | .n7 => 7
  | .n8 => 8
  | .n9 => 9
  | .n10 => 10
  | .n11 => 11
  | .n12 => 12

def moebius : AF
  | .n1 => 1
  | .n2 => -1
  | .n3 => -1
  | .n4 => 0
  | .n5 => -1
  | .n6 => 1
  | .n7 => -1
  | .n8 => 0
  | .n9 => 0
  | .n10 => 1
  | .n11 => -1
  | .n12 => 0

def liouville : AF
  | .n1 => 1
  | .n2 => -1
  | .n3 => -1
  | .n4 => 1
  | .n5 => -1
  | .n6 => 1
  | .n7 => -1
  | .n8 => -1
  | .n9 => 1
  | .n10 => 1
  | .n11 => -1
  | .n12 => -1

def phi : AF
  | .n1 => 1
  | .n2 => 1
  | .n3 => 2
  | .n4 => 2
  | .n5 => 4
  | .n6 => 2
  | .n7 => 6
  | .n8 => 4
  | .n9 => 6
  | .n10 => 4
  | .n11 => 10
  | .n12 => 4

def square : AF
  | .n1 => 1
  | .n2 => 0
  | .n3 => 0
  | .n4 => 1
  | .n5 => 0
  | .n6 => 0
  | .n7 => 0
  | .n8 => 0
  | .n9 => 1
  | .n10 => 0
  | .n11 => 0
  | .n12 => 0

def squareFree : AF
  | .n1 => 1
  | .n2 => 1
  | .n3 => 1
  | .n4 => 0
  | .n5 => 1
  | .n6 => 1
  | .n7 => 1
  | .n8 => 0
  | .n9 => 0
  | .n10 => 1
  | .n11 => 1
  | .n12 => 0

def tau : AF
  | .n1 => 1
  | .n2 => 2
  | .n3 => 2
  | .n4 => 3
  | .n5 => 2
  | .n6 => 4
  | .n7 => 2
  | .n8 => 4
  | .n9 => 3
  | .n10 => 4
  | .n11 => 2
  | .n12 => 6

def sigma : AF
  | .n1 => 1
  | .n2 => 3
  | .n3 => 4
  | .n4 => 7
  | .n5 => 6
  | .n6 => 12
  | .n7 => 8
  | .n8 => 15
  | .n9 => 13
  | .n10 => 18
  | .n11 => 12
  | .n12 => 28

def dedekind : AF
  | .n1 => 1
  | .n2 => 3
  | .n3 => 4
  | .n4 => 6
  | .n5 => 6
  | .n6 => 12
  | .n7 => 8
  | .n8 => 12
  | .n9 => 12
  | .n10 => 18
  | .n11 => 12
  | .n12 => 24

def radical : Index → Index
  | .n1 => .n1
  | .n2 => .n2
  | .n3 => .n3
  | .n4 => .n2
  | .n5 => .n5
  | .n6 => .n6
  | .n7 => .n7
  | .n8 => .n2
  | .n9 => .n3
  | .n10 => .n10
  | .n11 => .n11
  | .n12 => .n6

theorem moebius_ones : Inverse moebius ones := by intro n; cases n <;> rfl

theorem moebius_inversion (f : AF) (n : Index) :
    conv moebius (conv ones f) n = f n := inversion moebius_ones f n

/-- Each factor pair lies in the same initial segment as its product. -/
inductive Covered (m : Nat) : List (Index × Index) → Prop where
  | nil : Covered m []
  | cons {i j : Index} {xs : List (Index × Index)} :
      weight i ≤ m → weight j ≤ m → Covered m xs → Covered m ((i,j) :: xs)

theorem divisor_closed (n : Index) : Covered (weight n) (factors n) := by
  cases n <;> repeat first | apply Covered.nil | apply Covered.cons | decide

def Agree (m : Nat) (f g : AF) := ∀ i, weight i ≤ m → f i = g i

theorem restrict_convolution {m : Nat} {f g u v : AF} (a : Agree m f u) (b : Agree m g v) :
    Agree m (conv f g) (conv u v) := by
  intro n hn
  have step : ∀ xs : List (Index × Index), Covered (weight n) xs →
      total xs (fun ij => f ij.1 * g ij.2) = total xs (fun ij => u ij.1 * v ij.2) := by
    intro xs ok
    induction ok with
    | nil => rfl
    | cons hi hj _ ih =>
      rw [total, total.eq_2, a _ (Nat.le_trans hi hn), b _ (Nat.le_trans hj hn), ih]
  exact step _ (divisor_closed n)

theorem recover_prefix {m : Nat} {f g : AF} (h : Agree m (conv ones f) g) :
    Agree m f (conv moebius g) := by
  have r := restrict_convolution (m := m) (f := moebius) (u := moebius) (fun _ _ => rfl) h
  intro i hi
  exact (moebius_inversion f i).symm.trans (r i hi)

theorem divisor_recovery {f g : AF} (n : Index) :
    (∀ k, conv ones f k = g k) → f n = conv moebius g n := by
  intro h
  exact (moebius_inversion f n).symm.trans (conv_congr_right h _ n)

theorem divisor_sum_iff (f g : AF) :
    (∀ n, conv ones f n = g n) ↔ ∀ n, conv moebius g n = f n :=
  ⟨fun h n => (divisor_recovery n h).symm, fun h n =>
    (conv_congr_right (fun i => (h i).symm) ones n).trans
      (inversion (inverse_swap moebius_ones) g n)⟩

theorem totient_sum (n : Index) : conv phi ones n = identity n := by cases n <;> rfl

theorem totient_inversion (n : Index) : conv moebius identity n = phi n :=
  (divisor_sum_iff _ _).mp (fun i => (conv_comm ones phi i).trans (totient_sum i)) n

theorem liouville_sum (n : Index) : conv liouville ones n = square n := by cases n <;> rfl

theorem liouville_inversion (n : Index) : conv moebius square n = liouville n :=
  (divisor_sum_iff _ _).mp (fun i => (conv_comm ones liouville i).trans (liouville_sum i)) n

theorem moebius_square (n : Index) : moebius n * moebius n = squareFree n := by
  cases n <;> rfl

theorem square_free_factorisation (n : Index) : conv square squareFree n = 1 := by
  cases n <;> rfl

theorem liouville_inverse : Inverse liouville squareFree := by
  intro n
  rw [conv_congr_left (fun i => (liouville_inversion i).symm), conv_assoc]
  exact (conv_congr_right (g := ones) square_free_factorisation moebius n).trans (moebius_ones n)

theorem divisor_count (n : Index) : conv ones ones n = tau n := by cases n <;> rfl

theorem divisor_sum (n : Index) : conv identity ones n = sigma n := by cases n <;> rfl

theorem totient_count (n : Index) : conv phi tau n = sigma n := by
  rw [conv_congr_right (fun i => (divisor_count i).symm), ← conv_assoc,
    conv_congr_left totient_sum, divisor_sum]

theorem dedekind_sum (n : Index) : conv squareFree identity n = dedekind n := by
  cases n <;> rfl

theorem dedekind_inverse (n : Index) : conv liouville dedekind n = identity n := by
  rw [conv_congr_right (fun i => (dedekind_sum i).symm)]
  exact inversion liouville_inverse identity n

theorem radical_totient (n : Index) :
    phi n * identity (radical n) = identity n * phi (radical n) := by
  cases n <;> rfl

/-! ## Cyclotomic factorisations

The geometric quotient may be used at a prime or evaluated at a
prime power. Its factorisation holds without any restriction on x.
-/

def power (x : Int) : Nat → Int
  | 0 => 1
  | n+1 => power x n * x

def geom (x : Int) : Nat → Int
  | 0 => 0
  | n+1 => geom x n + power x n

theorem power_add (x : Int) (m n : Nat) :
    power x (m+n) = power x m * power x n := by
  induction n with
  | zero => exact (imul_one _).symm
  | succ n ih =>
    change power x (m+n) * x = power x m * (power x n * x)
    rw [ih, imul_assoc]

theorem power_tower (x : Int) (m n : Nat) :
    power x (m*n) = power (power x m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change power x (m*n+m) = power (power x m) n * power x m
    rw [power_add, ih]

theorem geom_sum (x : Int) (n : Nat) :
    power x n - 1 = (x - 1) * geom x n := by
  induction n with
  | zero => exact (imul_zero _).symm
  | succ n ih =>
    change power x n * x - 1 = (x - 1) * (geom x n + power x n)
    rw [imul_add, ← ih]
    exact poly_eq_of_norm (values [power x n, x])
      (var 0 * var 1 - 1) (var 0 - 1 + (var 1 - 1) * var 0) rfl

theorem geom_concat (x : Int) (m n : Nat) :
    geom x (m+n) = geom x m + power x m * geom x n := by
  induction n with
  | zero => change geom x m = geom x m + power x m * 0; rw [imul_zero, iadd_zero]
  | succ n ih =>
    change geom x (m+n) + power x (m+n) = geom x m + power x m * (geom x n + power x n)
    rw [ih, power_add, iadd_assoc, imul_add]

theorem geom_blocks (x : Int) (m n : Nat) :
    geom x (m*n) = geom (power x m) n * geom x m := by
  induction n with
  | zero => exact (izero_mul _).symm
  | succ n ih =>
    change geom x (m*n+m) = (geom (power x m) n + power (power x m) n) * geom x m
    rw [geom_concat, ih, power_tower, iadd_mul]

theorem tower_quotient (x : Int) (m n : Nat) :
    power x (m*n) - 1 = (power x m - 1) * geom (power x m) n := by
  rw [power_tower, geom_sum]

theorem tower_telescoping (x : Int) (p n : Nat) :
    power x (p^(n+1)) - 1 = (power x (p^n) - 1) * geom (power x (p^n)) p :=
  tower_quotient x (p^n) p

def cyc1 (x : Int) := x - 1
def cyc2 (x : Int) := x + 1
def cyc3 (x : Int) := power x 2 + x + 1
def cyc4 (x : Int) := power x 2 + 1
def cyc5 (x : Int) := power x 4 + power x 3 + power x 2 + x + 1
def cyc6 (x : Int) := power x 2 - x + 1
def cyc7 (x : Int) := power x 6 + power x 5 + power x 4 + power x 3 + power x 2 + x + 1
def cyc8 (x : Int) := power x 4 + 1
def cyc9 (x : Int) := power x 6 + power x 3 + 1
def cyc10 (x : Int) := power x 4 - power x 3 + power x 2 - x + 1
def cyc11 (x : Int) := power x 10 + power x 9 + power x 8 + power x 7 + power x 6 +
  power x 5 + power x 4 + power x 3 + power x 2 + x + 1
def cyc12 (x : Int) := power x 4 - power x 2 + 1
def cyc15 (x : Int) := power x 8 - power x 7 + power x 5 - power x 4 + power x 3 - x + 1
def cyc16 (x : Int) := power x 8 + 1
def cyc18 (x : Int) := power x 6 - power x 3 + 1
def cyc20 (x : Int) := power x 8 - power x 6 + power x 4 - power x 2 + 1
def cyc24 (x : Int) := power x 8 - power x 4 + 1
def cyc30 (x : Int) := power x 8 + power x 7 - power x 5 - power x 4 - power x 3 + x + 1

private def xp : Nat → PExpr
  | 0 => 1
  | n+1 => xp n * var 0

theorem cyclotomic_2 (x : Int) :
    power x 2 - 1 = cyc1 x * cyc2 x :=
  poly_eq_of_norm (values [x])
    (xp 2 - 1)
    ((var 0 - 1) * (var 0 + 1)) rfl

theorem cyclotomic_3 (x : Int) :
    power x 3 - 1 = cyc1 x * cyc3 x :=
  poly_eq_of_norm (values [x])
    (xp 3 - 1)
    ((var 0 - 1) * (xp 2 + var 0 + 1)) rfl

theorem cyclotomic_4 (x : Int) :
    power x 4 - 1 = cyc1 x * cyc2 x * cyc4 x :=
  poly_eq_of_norm (values [x])
    (xp 4 - 1)
    ((var 0 - 1) * (var 0 + 1) * (xp 2 + 1)) rfl

theorem cyclotomic_5 (x : Int) :
    power x 5 - 1 = cyc1 x * cyc5 x :=
  poly_eq_of_norm (values [x])
    (xp 5 - 1)
    ((var 0 - 1) * (xp 4 + xp 3 + xp 2 + var 0 + 1)) rfl

theorem cyclotomic_6 (x : Int) :
    power x 6 - 1 = cyc1 x * cyc2 x * cyc3 x * cyc6 x :=
  poly_eq_of_norm (values [x])
    (xp 6 - 1)
    ((var 0 - 1) * (var 0 + 1) * (xp 2 + var 0 + 1) * (xp 2 - var 0 + 1)) rfl

theorem cyclotomic_7 (x : Int) :
    power x 7 - 1 = cyc1 x * cyc7 x :=
  poly_eq_of_norm (values [x])
    (xp 7 - 1)
    ((var 0 - 1) * (xp 6 + xp 5 + xp 4 + xp 3 + xp 2 + var 0 + 1)) rfl

theorem cyclotomic_8 (x : Int) :
    power x 8 - 1 = cyc1 x * cyc2 x * cyc4 x * cyc8 x :=
  poly_eq_of_norm (values [x])
    (xp 8 - 1)
    ((var 0 - 1) * (var 0 + 1) * (xp 2 + 1) * (xp 4 + 1)) rfl

theorem cyclotomic_9 (x : Int) :
    power x 9 - 1 = cyc1 x * cyc3 x * cyc9 x :=
  poly_eq_of_norm (values [x])
    (xp 9 - 1)
    ((var 0 - 1) * (xp 2 + var 0 + 1) * (xp 6 + xp 3 + 1)) rfl

theorem cyclotomic_10 (x : Int) :
    power x 10 - 1 = cyc1 x * cyc2 x * cyc5 x * cyc10 x :=
  poly_eq_of_norm (values [x])
    (xp 10 - 1)
    ((var 0 - 1) * (var 0 + 1) * (xp 4 + xp 3 + xp 2 + var 0 + 1) * (xp 4 - xp 3 + xp 2 - var 0 + 1)) rfl

theorem cyclotomic_11 (x : Int) :
    power x 11 - 1 = cyc1 x * cyc11 x :=
  poly_eq_of_norm (values [x])
    (xp 11 - 1)
    ((var 0 - 1) * (xp 10 + xp 9 + xp 8 + xp 7 + xp 6 + xp 5 + xp 4 + xp 3 + xp 2 + var 0 + 1)) rfl

theorem cyclotomic_12 (x : Int) :
    power x 12 - 1 = cyc1 x * cyc2 x * cyc3 x * cyc4 x * cyc6 x * cyc12 x :=
  poly_eq_of_norm (values [x])
    (xp 12 - 1)
    ((var 0 - 1) * (var 0 + 1) * (xp 2 + var 0 + 1) * (xp 2 + 1) * (xp 2 - var 0 + 1) *
      (xp 4 - xp 2 + 1)) rfl

theorem cyclotomic_15 (x : Int) :
    power x 15 - 1 = cyc1 x * cyc3 x * cyc5 x * cyc15 x :=
  poly_eq_of_norm (values [x])
    (xp 15 - 1)
    ((var 0 - 1) * (xp 2 + var 0 + 1) * (xp 4 + xp 3 + xp 2 + var 0 + 1) * (xp 8 - xp 7 +
      xp 5 - xp 4 + xp 3 - var 0 + 1)) rfl

theorem cyclotomic_16 (x : Int) :
    power x 16 - 1 = cyc1 x * cyc2 x * cyc4 x * cyc8 x * cyc16 x :=
  poly_eq_of_norm (values [x])
    (xp 16 - 1)
    ((var 0 - 1) * (var 0 + 1) * (xp 2 + 1) * (xp 4 + 1) * (xp 8 + 1)) rfl

theorem cyclotomic_18 (x : Int) :
    power x 18 - 1 = cyc1 x * cyc2 x * cyc3 x * cyc6 x * cyc9 x * cyc18 x :=
  poly_eq_of_norm (values [x])
    (xp 18 - 1)
    ((var 0 - 1) * (var 0 + 1) * (xp 2 + var 0 + 1) * (xp 2 - var 0 + 1) * (xp 6 + xp 3 + 1) *
      (xp 6 - xp 3 + 1)) rfl

theorem cyclotomic_20 (x : Int) :
    power x 20 - 1 = cyc1 x * cyc2 x * cyc4 x * cyc5 x * cyc10 x * cyc20 x :=
  poly_eq_of_norm (values [x])
    (xp 20 - 1)
    ((var 0 - 1) * (var 0 + 1) * (xp 2 + 1) * (xp 4 + xp 3 + xp 2 + var 0 + 1) * (xp 4 -
      xp 3 + xp 2 - var 0 + 1) * (xp 8 - xp 6 + xp 4 - xp 2 + 1)) rfl

theorem cyclotomic_24 (x : Int) :
    power x 24 - 1 = cyc1 x * cyc2 x * cyc3 x * cyc4 x * cyc6 x * cyc8 x * cyc12 x * cyc24 x :=
  poly_eq_of_norm (values [x])
    (xp 24 - 1)
    ((var 0 - 1) * (var 0 + 1) * (xp 2 + var 0 + 1) * (xp 2 + 1) * (xp 2 - var 0 + 1) *
      (xp 4 + 1) * (xp 4 - xp 2 + 1) * (xp 8 - xp 4 + 1)) rfl

theorem cyclotomic_30 (x : Int) :
    power x 30 - 1 = cyc1 x * cyc2 x * cyc3 x * cyc5 x * cyc6 x * cyc10 x * cyc15 x * cyc30 x :=
  poly_eq_of_norm (values [x])
    (xp 30 - 1)
    ((var 0 - 1) * (var 0 + 1) * (xp 2 + var 0 + 1) * (xp 4 + xp 3 + xp 2 + var 0 + 1) *
      (xp 2 - var 0 + 1) * (xp 4 - xp 3 + xp 2 - var 0 + 1) * (xp 8 - xp 7 + xp 5 - xp 4 +
      xp 3 - var 0 + 1) * (xp 8 + xp 7 - xp 5 - xp 4 - xp 3 + var 0 + 1)) rfl

theorem mobius_quotient_six (x : Int) :
    (power x 6 - 1) * (x - 1) = cyc6 x * (power x 2 - 1) * (power x 3 - 1) :=
  poly_eq_of_norm (values [x])
    ((xp 6 - 1) * (var 0 - 1))
    ((xp 2 - var 0 + 1) * (xp 2 - 1) * (xp 3 - 1)) rfl

theorem mobius_quotient_twelve (x : Int) :
    (power x 12 - 1) * (power x 2 - 1) = cyc12 x * (power x 4 - 1) * (power x 6 - 1) :=
  poly_eq_of_norm (values [x])
    ((xp 12 - 1) * (xp 2 - 1))
    ((xp 4 - xp 2 + 1) * (xp 4 - 1) * (xp 6 - 1)) rfl

theorem odd_quotient_fifteen (x : Int) :
    (power x 15 - 1) * (x - 1) = cyc15 x * (power x 3 - 1) * (power x 5 - 1) :=
  poly_eq_of_norm (values [x])
    ((xp 15 - 1) * (var 0 - 1))
    ((xp 8 - xp 7 + xp 5 - xp 4 + xp 3 - var 0 + 1) * (xp 3 - 1) * (xp 5 - 1)) rfl

theorem three_prime_quotient (x : Int) :
    (power x 30 - 1) * (power x 2 - 1) * (power x 3 - 1) * (power x 5 - 1) = cyc30 x * (x -
      1) * (power x 6 - 1) * (power x 10 - 1) * (power x 15 - 1) :=
  poly_eq_of_norm (values [x])
    ((xp 30 - 1) * (xp 2 - 1) * (xp 3 - 1) * (xp 5 - 1))
    ((xp 8 + xp 7 - xp 5 - xp 4 - xp 3 + var 0 + 1) * (var 0 - 1) * (xp 6 - 1) * (xp 10 - 1) *
      (xp 15 - 1)) rfl

theorem cyclotomic_bezout (x : Int) :
    cyc3 x + x * (cyc4 x - cyc3 x) + (cyc4 x - cyc3 x) = 1 :=
  poly_eq_of_norm (values [x])
    ((xp 2 + var 0 + 1) + var 0 * ((xp 2 + 1) - (xp 2 + var 0 + 1)) + ((xp 2 + 1) - (xp 2 + var 0 + 1)))
    (1) rfl

/-! ## Ballot paths, Catalan convolution and Narayana polynomials

The ballot triangle uses the number n of down steps and the final
height k. A path ending at k+1 has a last up step from k. What follows
that step is an arbitrary Dyck excursion, giving the convolution below.
-/

abbrev SeqZ := Nat → Int

def cauchy : Nat → SeqZ → SeqZ → Int
  | 0, f, g => f 0 * g 0
  | n+1, f, g => f 0 * g (n+1) + cauchy n (fun j => f (j+1)) g

theorem cauchy_add (n : Nat) (f g h : SeqZ) :
    cauchy n (fun i => f i + g i) h = cauchy n f h + cauchy n g h := by
  induction n generalizing f g with
  | zero => exact iadd_mul _ _ _
  | succ n ih =>
    rw [cauchy, cauchy.eq_2, cauchy.eq_2, iadd_mul, ih, iadd_four_swap]

theorem cauchy_congr {n : Nat} {f g u v : SeqZ}
    (a : ∀ i, i ≤ n → f i = u i) (b : ∀ i, i ≤ n → g i = v i) :
    cauchy n f g = cauchy n u v := by
  induction n generalizing f u with
  | zero => rw [cauchy, cauchy, a 0 (Nat.le_refl 0), b 0 (Nat.le_refl 0)]
  | succ n ih =>
    rw [cauchy, cauchy.eq_2, a 0 (Nat.zero_le _), b _ (Nat.le_refl _)]
    exact congrArg (_ + ·) (ih (fun i e => a (i+1) (Nat.succ_le_succ e))
      (fun i e => b i (Nat.le.step e)))

def ballotStep (v : SeqZ) : SeqZ
  | 0 => v 1
  | k+1 => ballotStep v k + v (k+2)

def ballot : Nat → SeqZ
  | 0 => fun _ => 1
  | n+1 => ballotStep (ballot n)

def catalan (n : Nat) := ballot n 0

theorem ballot_convolution (n k : Nat) :
    ballot n (k+1) = cauchy n (fun i => ballot i k) catalan := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    induction k with
    | zero =>
      change catalan (n+1) + ballot n 2 =
        1 * catalan (n+1) + cauchy n (fun i => ballot i 1) catalan
      rw [ih 1, ione_mul]
    | succ k recK =>
      change ballot (n+1) (k+1) + ballot n (k+3) = 1 * catalan (n+1) +
        cauchy n (fun i => ballot (i+1) k + ballot i (k+2)) catalan
      rw [recK, ih (k+2), cauchy_add, cauchy.eq_2, iadd_assoc]
      rfl

theorem segner (n : Nat) : catalan (n+1) = cauchy n catalan catalan :=
  ballot_convolution n 0

theorem catalan_first_return (n : Nat) :
    catalan (n+2) = catalan (n+1) + cauchy n (fun i => catalan (i+1)) catalan := by
  rw [segner (n+1), cauchy]
  exact congrArg (· + _) (ione_mul _)

/-- Polynomial iteration by first return. The coefficient of x^(k-1)
counts paths with k peaks when the semilength is positive. Each
iteration fixes the polynomial for one more semilength. -/
def narRow (x : Int) : Nat → SeqZ
  | 0 => fun _ => 1
  | t+1 => fun n => match n with
    | 0 => 1
    | 1 => 1
    | i+2 => narRow x t (i+1) + x*cauchy i (fun j => narRow x t (j+1)) (narRow x t)

def narayana (x : Int) (n : Nat) := narRow x n n

theorem narayana_stable (x : Int) (n t u : Nat) (a : n ≤ t) (b : n ≤ u) :
    narRow x t n = narRow x u n := by
  induction t generalizing n u with
  | zero =>
    have z := Nat.eq_zero_of_le_zero a
    rw [z]
    cases u <;> rfl
  | succ t ih =>
    cases u with
    | zero =>
      rw [Nat.eq_zero_of_le_zero b]
      rfl
    | succ u =>
      cases n with
      | zero => rfl
      | succ n =>
        cases n with
        | zero => rfl
        | succ n =>
          have p := Nat.le_of_succ_le_succ a
          have q := Nat.le_of_succ_le_succ b
          change narRow x t (n+1) + x*cauchy n (fun j => narRow x t (j+1)) (narRow x t) =
            narRow x u (n+1) + x*cauchy n (fun j => narRow x u (j+1)) (narRow x u)
          rw [ih (n+1) u p q]
          apply congrArg (_ + ·)
          apply congrArg (x * ·)
          apply cauchy_congr
          · intro i h
            exact ih _ _ (Nat.le_trans (Nat.succ_le_succ h) p) (Nat.le_trans (Nat.succ_le_succ h) q)
          · intro i h
            exact ih _ _ (Nat.le_trans (Nat.le.step h) p) (Nat.le_trans (Nat.le.step h) q)

theorem narayana_recurrence (x : Int) (n : Nat) :
    narayana x (n+2) = narayana x (n+1) +
      x * cauchy n (fun j => narayana x (j+1)) (narayana x) := by
  apply congrArg (narayana x (n+1) + ·)
  apply congrArg (x * ·)
  apply cauchy_congr
  · exact fun i h => narayana_stable x _ _ _ (Nat.succ_le_succ h) (Nat.le_refl _)
  · exact fun i h => narayana_stable x _ _ _ (Nat.le.step h) (Nat.le_refl _)

theorem narayana_sum (n : Nat) : narayana 1 n = catalan n := by
  suffices h : ∀ m i : Nat, i ≤ m → narayana 1 i = catalan i from h n n (Nat.le_refl n)
  intro m
  induction m with
  | zero =>
    intro i h
    rw [Nat.eq_zero_of_le_zero h]
    rfl
  | succ m ih =>
    intro i h
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i =>
        have e := Nat.le_of_succ_le_succ h
        rw [narayana_recurrence, ione_mul, catalan_first_return, ih (i+1) e]
        apply congrArg (_ + ·)
        apply cauchy_congr
        · exact fun j h => ih _ (Nat.le_trans (Nat.succ_le_succ h) e)
        · exact fun j h => ih _ (Nat.le_trans (Nat.le.step h) e)

theorem narayana_single_peak (n : Nat) : narayana 0 n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n => rw [narayana_recurrence, izero_mul, iadd_zero, ih]

/-! ## Inserting level steps into Dyck walks

Pascal summation chooses the positions of the non-level steps. The
other positions carry horizontal steps, which do not affect height.
-/

def choose : Nat → Nat → Int
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => choose n k + choose n (k+1)

def sumTo (f : SeqZ) : SeqZ
  | 0 => f 0
  | n+1 => sumTo f n + f (n+1)

theorem sum_shift (f : SeqZ) (n : Nat) :
    sumTo f (n+1) = f 0 + sumTo (fun i => f (i+1)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sumTo f (n+1) + f (n+2) = f 0 + (sumTo (fun i => f (i+1)) n + f (n+2))
    rw [ih, iadd_assoc]

theorem sum_add (f g : SeqZ) (n : Nat) :
    sumTo (fun j => f j + g j) n = sumTo f n + sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo, sumTo.eq_2, sumTo.eq_2, ih, iadd_four_swap]

theorem sum_congr {f g : SeqZ} (e : ∀ i, f i = g i) (n : Nat) :
    sumTo f n = sumTo g n := by
  induction n with
  | zero => exact e 0
  | succ n ih => rw [sumTo, sumTo.eq_2, ih, e]

theorem choose_above (n k : Nat) : choose n (n+1+k) = 0 := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    rw [Nat.succ_add]
    change choose n (n+1+k) + choose n (n+1+(k+1)) = 0
    rw [ih, ih]; rfl

def binomial (n : Nat) (f : SeqZ) := sumTo (fun k => choose n k * f k) n

theorem binomial_add (n : Nat) (f g : SeqZ) :
    binomial n (fun k => f k + g k) = binomial n f + binomial n g := by
  unfold binomial
  rw [← sum_add]
  exact sum_congr (fun _ => imul_add _ _ _) n

theorem binomial_step (n : Nat) (f : SeqZ) :
    binomial (n+1) f = binomial n f + binomial n (fun k => f (k+1)) := by
  unfold binomial
  have edge : choose (n+1) 0 = choose n 0 := by cases n <;> rfl
  have ext : sumTo (fun k => choose n k * f k) (n+1) = sumTo (fun k => choose n k * f k) n := by
    rw [sumTo, choose_above n 0, izero_mul, iadd_zero]
  rw [sum_shift, edge, ← ext, sum_shift (fun k => choose n k * f k), iadd_assoc, ← sum_add]
  apply congrArg (choose n 0 * f 0 + ·)
  exact sum_congr (fun k => (iadd_mul (choose n k) (choose n (k+1)) (f (k+1))).trans
    (iadd_comm _ _)) n

def walk (b : Int) : Nat → SeqZ
  | 0 => fun k => match k with
    | 0 => 1
    | _+1 => 0
  | n+1 => fun k => match k with
    | 0 => b * walk b n 0 + walk b n 1
    | k+1 => b * walk b n (k+1) + (walk b n k + walk b n (k+2))

theorem no_level_return (n : Nat) : walk 0 (n+1) 0 = walk 0 n 1 := by
  change 0 * walk 0 n 0 + walk 0 n 1 = _
  rw [izero_mul, izero_add]

theorem no_level_step (n k : Nat) :
    walk 0 (n+1) (k+1) = walk 0 n k + walk 0 n (k+2) := by
  change 0 * walk 0 n (k+1) + _ = _
  rw [izero_mul, izero_add]

theorem unreachable_height (n k : Nat) : walk 0 n (n+1+k) = 0 := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    rw [Nat.succ_add, no_level_step, ih, Nat.add_assoc, ih]; rfl

theorem all_up (n : Nat) : walk 0 n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [no_level_step, ih, unreachable_height n 1]; rfl

theorem walk_ballot (n k : Nat) : walk 0 (2*n+k) k = ballot n k := by
  induction n generalizing k with
  | zero => rw [Nat.zero_add]; exact all_up k
  | succ n ih =>
    rw [Nat.mul_succ]
    induction k with
    | zero =>
      change walk 0 (2*n+1+1) 0 = ballot n 1
      rw [no_level_return, ih]
    | succ k hk =>
      change walk 0 (2*n+2+k+1) (k+1) = ballot (n+1) k + ballot n (k+2)
      rw [no_level_step, hk, Nat.add_right_comm, Nat.add_assoc, ih]

theorem parity_gap (n k : Nat) : walk 0 (2*n+k+1) k = 0 := by
  induction n generalizing k with
  | zero =>
    change walk 0 (0+k+1) k = 0
    rw [Nat.zero_add]
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [no_level_step, ih, unreachable_height (k+1) 0]; rfl
  | succ n ih =>
    rw [Nat.mul_succ]
    induction k with
    | zero =>
      change walk 0 (2*n+2+1) 0 = 0
      rw [no_level_return, ih 1]
    | succ k hk =>
      rw [no_level_step, ← Nat.add_assoc _ k 1, hk]
      have t : 2*n+2+(k+1) = 2*n+(k+2)+1 := by
        change (2*n+2+k)+1 = _
        rw [Nat.add_right_comm (2*n) 2 k, Nat.add_assoc (2*n) k 2]
      rw [Nat.add_assoc (2*n+2) k 1, t, ih]; rfl

def dyck (n : Nat) := walk 0 n 0
def motzkin (n : Nat) := walk 1 n 0

theorem dyck_even (n : Nat) : dyck (2*n) = catalan n := walk_ballot n 0
theorem dyck_odd (n : Nat) : dyck (2*n+1) = 0 := parity_gap n 0

theorem insert_horizontals (n k : Nat) :
    walk 1 n k = binomial n (fun j => walk 0 j k) := by
  induction n generalizing k with
  | zero =>
    change walk 0 0 k = 1 * walk 0 0 k
    rw [ione_mul]
  | succ n ih =>
    rw [binomial_step]
    cases k with
    | zero =>
      change 1 * walk 1 n 0 + walk 1 n 1 = _
      rw [ione_mul, ih, ih]
      exact congrArg (_ + ·) (sum_congr
        (fun i => congrArg (choose n i * ·) (no_level_return i).symm) n)
    | succ k =>
      change 1 * walk 1 n (k+1) + (walk 1 n k + walk 1 n (k+2)) = _
      rw [ione_mul, ih, ih, ih, ← binomial_add]
      exact congrArg (_ + ·) (sum_congr
        (fun i => congrArg (choose n i * ·) (no_level_step i k).symm) n)

theorem motzkin_catalan (n : Nat) : motzkin n = sumTo (fun k => choose n k * dyck k) n :=
  insert_horizontals n 0

theorem discard_odd (f : SeqZ) (n : Nat) :
    sumTo (fun k => f k * dyck k) (2*n) = sumTo (fun j => f (2*j) * catalan j) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, sumTo, sumTo.eq_2, ih, dyck_odd, imul_zero, iadd_zero,
      sumTo.eq_2, ← Nat.mul_succ 2 n, dyck_even]

theorem motzkin_even_transform (n : Nat) :
    motzkin (2*n) = sumTo (fun j => choose (2*n) (2*j) * catalan j) n :=
  (motzkin_catalan (2*n)).trans (discard_odd _ _)

theorem motzkin_odd_transform (n : Nat) :
    motzkin (2*n+1) = sumTo (fun j => choose (2*n+1) (2*j) * catalan j) n := by
  rw [motzkin_catalan, sumTo, dyck_odd, imul_zero, iadd_zero]
  exact discard_odd _ _

/-! ## Consecutive Hankel minors

The four by four determinant expands across the first row. For three
by three minors, condensation works even when the centre is zero.
-/

def det2 (a b c d : Int) := a*d - b*c

def det3 (a b c d e f g h i : Int) :=
  a*det2 e f h i - b*det2 d f g i + c*det2 d e g h

def h2 (a b c : Int) := det2 a b b c
def h3 (a b c d e : Int) := det3 a b c b c d c d e
def h4 (a b c d e f g : Int) :=
  a * h3 c d e f g - b * det3 b d e c e f d f g +
  c * det3 b c e c d f d e g - d * h3 b c d e f

private def minor (a b c d e f g h i : PExpr) :=
  a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)

theorem condensation3 (a b c d e : Int) :
    c * h3 a b c d e = h2 a b c * h2 c d e - h2 b c d * h2 b c d :=
  poly_eq_of_norm (values [a,b,c,d,e])
    (var 2 * minor (var 0) (var 1) (var 2) (var 1) (var 2) (var 3) (var 2) (var 3) (var 4))
    ((var 0*var 2-var 1*var 1)*(var 2*var 4-var 3*var 3) -
      (var 1*var 3-var 2*var 2)*(var 1*var 3-var 2*var 2)) rfl

def hankel2 (s : SeqZ) (k : Nat) := h2 (s k) (s (k+1)) (s (k+2))

def hankel3 (s : SeqZ) (k : Nat) := h3 (s k) (s (k+1)) (s (k+2)) (s (k+3)) (s (k+4))

def hankel4 (s : SeqZ) (k : Nat) :=
  h4 (s k) (s (k+1)) (s (k+2)) (s (k+3)) (s (k+4)) (s (k+5)) (s (k+6))

theorem catalan_hankel2 : hankel2 catalan 0 = 1 := rfl
theorem catalan_hankel3 : hankel3 catalan 0 = 1 := rfl
theorem catalan_hankel4 : hankel4 catalan 0 = 1 := rfl

theorem catalan_shift2 : hankel2 catalan 1 = 1 := rfl
theorem catalan_shift3 : hankel3 catalan 1 = 1 := rfl
theorem catalan_shift4 : hankel4 catalan 1 = 1 := rfl

theorem catalan_double_shift2 : hankel2 catalan 2 = 3 := rfl
theorem catalan_double_shift3 : hankel3 catalan 2 = 4 := rfl
theorem catalan_double_shift4 : hankel4 catalan 2 = 5 := rfl

theorem motzkin_hankel :
    hankel2 motzkin 0 = 1 ∧ hankel3 motzkin 0 = 1 ∧ hankel4 motzkin 0 = 1 :=
  ⟨rfl, rfl, rfl⟩

theorem motzkin_signed_minors :
    hankel2 motzkin 1 = 0 ∧ hankel3 motzkin 1 = -1 ∧ hankel4 motzkin 1 = -1 :=
  ⟨rfl, rfl, rfl⟩
/-! ## Resultants and discriminants

Elimination here is fraction-free. Common-root tests use Bézout
identities, so leading coefficients may vanish.
-/

def quad (a b c x : Int) := a*x*x + b*x + c
def disc (a b c : Int) := b*b - 4*a*c
def res11 (a b c d : Int) := a*d - b*c
def res12 (u v a b c : Int) := a*v*v - b*u*v + c*u*u
def res22 (a b c d e f : Int) :=
  (a*f-c*d)*(a*f-c*d) - (a*e-b*d)*(b*f-c*e)

theorem linear_elimination (a b c d x : Int) :
    a*(c*x+d) - c*(a*x+b) = res11 a b c d :=
  poly_eq_of_norm (values [a, b, c, d, x])
    (var 0*(var 2*var 4+var 3) - var 2*(var 0*var 4+var 1))
    ((var 0*var 3-var 1*var 2)) rfl

theorem linear_exchange (a b c d : Int) :
    res11 a b c d = -(res11 c d a b) :=
  poly_eq_of_norm (values [a, b, c, d])
    ((var 0*var 3-var 1*var 2))
    (-(var 2*var 1-var 3*var 0)) rfl

theorem pluecker (a b c d e f g h : Int) :
    res11 a b c d * res11 e f g h - res11 a b e f * res11 c d g h = res11 a b g h * res11 e f c d :=
  poly_eq_of_norm (values [a, b, c, d, e, f, g, h])
    ((var 0*var 3-var 1*var 2)*(var 4*var 7-var 5*var 6)-(var 0*var 5-var 1*var 4)*(var 2*var 7-
      var 3*var 6))
    ((var 0*var 7-var 1*var 6)*(var 4*var 3-var 5*var 2)) rfl

theorem linear_quadratic_elimination (u v a b c x : Int) :
    u*u*quad a b c x - (a*u*x+b*u-a*v)*(u*x+v) = res12 u v a b c :=
  poly_eq_of_norm (values [u, v, a, b, c, x])
    (var 0*var 0*(var 2*var 5*var 5+var 3*var 5+var 4)-(var 2*var 0*var 5+var 3*var 0-
      var 2*var 1)*(var 0*var 5+var 1))
    ((var 2*var 1*var 1-var 3*var 0*var 1+var 4*var 0*var 0)) rfl

theorem common_linear_root {u v a b c x : Int}
    (h : u*x+v = 0) (k : quad a b c x = 0) : res12 u v a b c = 0 := by
  rw [← linear_quadratic_elimination u v a b c x, k, h, imul_zero, imul_zero, isub_self]

theorem resultant_split_linear (u v a b c d : Int) :
    res12 u v (a*c) (a*d+b*c) (b*d) = res11 u v a b * res11 u v c d :=
  poly_eq_of_norm (values [u, v, a, b, c, d])
    (((var 2*var 4)*var 1*var 1-(var 2*var 5+var 3*var 4)*var 0*var 1+(var 3*var 5)*var 0*var 0))
    ((var 0*var 3-var 1*var 2)*(var 0*var 5-var 1*var 4)) rfl

theorem resultant_derivative (a b c : Int) :
    res12 (2*a) b a b c = -(a * disc a b c) :=
  poly_eq_of_norm (values [a, b, c])
    ((var 0*var 1*var 1-var 1*(2*var 0)*var 1+var 2*(2*var 0)*(2*var 0)))
    (-(var 0*(var 1*var 1-4*var 0*var 2))) rfl

theorem quadratic_exchange (a b c d e f : Int) :
    res22 a b c d e f = res22 d e f a b c :=
  poly_eq_of_norm (values [a, b, c, d, e, f])
    (((var 0*var 5-var 2*var 3)*(var 0*var 5-var 2*var 3)-(var 0*var 4-var 1*var 3)*(var 1*var 5-
      var 2*var 4)))
    (((var 3*var 2-var 5*var 0)*(var 3*var 2-var 5*var 0)-(var 3*var 1-var 4*var 0)*(var 4*var 2-
      var 5*var 1))) rfl

theorem quadratic_reciprocal (a b c d e f : Int) :
    res22 c b a f e d = res22 a b c d e f :=
  poly_eq_of_norm (values [a, b, c, d, e, f])
    (((var 2*var 3-var 0*var 5)*(var 2*var 3-var 0*var 5)-(var 2*var 4-var 1*var 5)*(var 1*var 3-
      var 0*var 4)))
    (((var 0*var 5-var 2*var 3)*(var 0*var 5-var 2*var 3)-(var 0*var 4-var 1*var 3)*(var 1*var 5-
      var 2*var 4))) rfl

theorem resultant_reduce (a b c d e f : Int) :
    res12 (a*e-b*d) (a*f-c*d) a b c = a * res22 a b c d e f :=
  poly_eq_of_norm (values [a, b, c, d, e, f])
    ((var 0*(var 0*var 5-var 2*var 3)*(var 0*var 5-var 2*var 3)-var 1*(var 0*var 4-
      var 1*var 3)*(var 0*var 5-var 2*var 3)+var 2*(var 0*var 4-var 1*var 3)*(var 0*var 4-var 1*var 3)))
    (var 0*((var 0*var 5-var 2*var 3)*(var 0*var 5-var 2*var 3)-(var 0*var 4-
      var 1*var 3)*(var 1*var 5-var 2*var 4))) rfl

theorem quadratic_bezout (a b c d e f x : Int) :
    res22 a b c d e f = (a*f-c*d-(a*e-b*d)*x) * (a*quad d e f x - d*quad a b c x) -
      (a*e-b*d) * (b*quad d e f x - e*quad a b c x) :=
  poly_eq_of_norm (values [a, b, c, d, e, f, x])
    (((var 0*var 5-var 2*var 3)*(var 0*var 5-var 2*var 3)-(var 0*var 4-var 1*var 3)*(var 1*var 5-
      var 2*var 4)))
    ((var 0*var 5-var 2*var 3-(var 0*var 4-var 1*var 3)*var 6)*(var 0*(var 3*var 6*var 6+
      var 4*var 6+var 5)-var 3*(var 0*var 6*var 6+var 1*var 6+var 2))-
      (var 0*var 4-var 1*var 3)*(var 1*(var 3*var 6*var 6+var 4*var 6+var 5)-
      var 4*(var 0*var 6*var 6+var 1*var 6+var 2))) rfl

theorem common_quadratic_root {a b c d e f x : Int}
    (h : quad a b c x = 0) (k : quad d e f x = 0) : res22 a b c d e f = 0 := by
  rw [quadratic_bezout a b c d e f x, h, k, imul_zero, imul_zero, imul_zero, imul_zero,
    isub_self, imul_zero, imul_zero, isub_self]

theorem monic_norm (a b c d : Int) :
    res22 1 a b 1 c d = (d-b)*(d-b) + (c-a)*(b*c-a*d) :=
  poly_eq_of_norm (values [a, b, c, d])
    (((1*var 3-var 1*1)*(1*var 3-var 1*1)-(1*var 2-var 0*1)*(var 0*var 3-var 1*var 2)))
    ((var 3-var 1)*(var 3-var 1) + (var 2-var 0)*(var 1*var 2-var 0*var 3)) rfl

theorem discriminant_completion (a b c x : Int) :
    4*a*quad a b c x + disc a b c = (2*a*x+b)*(2*a*x+b) :=
  poly_eq_of_norm (values [a, b, c, x])
    (4*var 0*(var 0*var 3*var 3+var 1*var 3+var 2)+(var 1*var 1-4*var 0*var 2))
    ((2*var 0*var 3+var 1)*(2*var 0*var 3+var 1)) rfl

theorem root_disc {a b c x : Int} (h : quad a b c x = 0) :
    disc a b c = (2*a*x+b)*(2*a*x+b) := by
  have t := discriminant_completion a b c x
  rw [h, imul_zero, izero_add] at t
  exact t

theorem negative_disc_obstruction {a b c : Int} (h : ¬ 0 ≤ disc a b c) :
    ¬ ∃ x, quad a b c x = 0 := by
  rintro ⟨x, e⟩
  exact h ((root_disc e).symm ▸ isq_nonneg_af _)

theorem repeated_root_disc {a b c x : Int} (h : quad a b c x = 0)
    (k : 2*a*x+b = 0) : disc a b c = 0 := by
  rw [root_disc h, k]; rfl

theorem quadratic_shift (a b c t x : Int) :
    quad a b c (x+t) = quad a (2*a*t+b) (quad a b c t) x :=
  poly_eq_of_norm (values [a, b, c, t, x])
    ((var 0*(var 4+var 3)*(var 4+var 3)+var 1*(var 4+var 3)+var 2))
    ((var 0*var 4*var 4+(2*var 0*var 3+var 1)*var 4+(var 0*var 3*var 3+var 1*var 3+var 2))) rfl

theorem discriminant_shift (a b c t : Int) :
    disc a (2*a*t+b) (quad a b c t) = disc a b c :=
  poly_eq_of_norm (values [a, b, c, t])
    (((2*var 0*var 3+var 1)*(2*var 0*var 3+var 1)-4*var 0*(var 0*var 3*var 3+var 1*var 3+var 2)))
    ((var 1*var 1-4*var 0*var 2)) rfl

theorem discriminant_scale (a b c t : Int) :
    disc (t*a) (t*b) (t*c) = t*t*disc a b c :=
  poly_eq_of_norm (values [a, b, c, t])
    (((var 3*var 1)*(var 3*var 1)-4*(var 3*var 0)*(var 3*var 2)))
    (var 3*var 3*(var 1*var 1-4*var 0*var 2)) rfl

theorem discriminant_split (u v a b : Int) :
    disc (u*a) (u*b+v*a) (v*b) = res11 u v a b * res11 u v a b :=
  poly_eq_of_norm (values [u, v, a, b])
    (((var 0*var 3+var 1*var 2)*(var 0*var 3+var 1*var 2)-4*(var 0*var 2)*(var 1*var 3)))
    ((var 0*var 3-var 1*var 2)*(var 0*var 3-var 1*var 2)) rfl

theorem quadratic_secant (a b c x y : Int) :
    quad a b c x - quad a b c y = (x-y)*(a*(x+y)+b) :=
  poly_eq_of_norm (values [a, b, c, x, y])
    ((var 0*var 3*var 3+var 1*var 3+var 2)-(var 0*var 4*var 4+var 1*var 4+var 2))
    ((var 3-var 4)*(var 0*(var 3+var 4)+var 1)) rfl

theorem vieta_sum {a b c x y : Int} (h : quad a b c x = 0)
    (k : quad a b c y = 0) (ne : x ≠ y) : a*(x+y)+b = 0 := by
  have z : x-y ≠ 0 := fun e => ne (isub_eq_zero_iff.mp e)
  apply imul_cancel_ne_zero_af z
  rw [← quadratic_secant a b c, h, k, isub_self, imul_zero]

theorem vieta_product {a b c x y : Int} (h : quad a b c x = 0)
    (k : quad a b c y = 0) (ne : x ≠ y) : c = a*x*y := by
  have e := vieta_sum h k ne
  have t : c - a*x*y = quad a b c x - (a*(x+y)+b)*x :=
    poly_eq_of_norm (values [a,b,c,x,y])
      (var 2-var 0*var 3*var 4)
      (var 0*var 3*var 3+var 1*var 3+var 2-(var 0*(var 3+var 4)+var 1)*var 3) rfl
  rw [h,e,izero_mul,isub_self] at t
  exact isub_eq_zero_iff.mp t

/-! ### Cubics in depressed coordinates -/

def cubic (a b c d x : Int) := a*x*x*x + b*x*x + c*x + d
def slope (a b c x : Int) := 3*a*x*x + 2*b*x + c
def P (a b c : Int) := 3*a*c - b*b
def Q (a b c d : Int) := 27*a*a*d - 9*a*b*c + 2*b*b*b
def disc3 (a b c d : Int) :=
  b*b*c*c - 4*a*c*c*c - 4*b*b*b*d - 27*a*a*d*d + 18*a*b*c*d

theorem cubic_secant (a b c d x y : Int) :
    cubic a b c d x - cubic a b c d y = (x-y)*(a*(x*x+x*y+y*y)+b*(x+y)+c) :=
  poly_eq_of_norm (values [a, b, c, d, x, y])
    ((var 0*var 4*var 4*var 4+var 1*var 4*var 4+var 2*var 4+var 3)-(var 0*var 5*var 5*var 5+
      var 1*var 5*var 5+var 2*var 5+var 3))
    ((var 4-var 5)*(var 0*(var 4*var 4+var 4*var 5+var 5*var 5)+var 1*(var 4+var 5)+var 2)) rfl

theorem horner_remainder (a b c d x y : Int) :
    cubic a b c d x = (x-y)*quad a (b+a*y) (c+b*y+a*y*y) x + cubic a b c d y :=
  poly_eq_of_norm (values [a, b, c, d, x, y])
    ((var 0*var 4*var 4*var 4+var 1*var 4*var 4+var 2*var 4+var 3))
    ((var 4-var 5)*(var 0*var 4*var 4+(var 1+var 0*var 5)*var 4+(var 2+var 1*var 5+
      var 0*var 5*var 5))+(var 0*var 5*var 5*var 5+var 1*var 5*var 5+var 2*var 5+var 3)) rfl

theorem cubic_shift (a b c d t x : Int) :
    cubic a b c d (x+t) = cubic a (3*a*t+b) (slope a b c t) (cubic a b c d t) x :=
  poly_eq_of_norm (values [a, b, c, d, t, x])
    ((var 0*(var 5+var 4)*(var 5+var 4)*(var 5+var 4)+var 1*(var 5+var 4)*(var 5+var 4)+
      var 2*(var 5+var 4)+var 3))
    ((var 0*var 5*var 5*var 5+(3*var 0*var 4+var 1)*var 5*var 5+(3*var 0*var 4*var 4+
      2*var 1*var 4+var 2)*var 5+(var 0*var 4*var 4*var 4+var 1*var 4*var 4+var 2*var 4+var 3))) rfl

theorem derivative_disc (a b c : Int) :
    disc (3*a) (2*b) c = -(4 * P a b c) :=
  poly_eq_of_norm (values [a, b, c])
    (((2*var 1)*(2*var 1)-4*(3*var 0)*var 2))
    (-(4*(3*var 0*var 2-var 1*var 1))) rfl

theorem depressed_p_shift (a b c t : Int) :
    P a (3*a*t+b) (slope a b c t) = P a b c :=
  poly_eq_of_norm (values [a, b, c, t])
    ((3*var 0*(3*var 0*var 3*var 3+2*var 1*var 3+var 2)-(3*var 0*var 3+var 1)*(3*var 0*var 3+var 1)))
    ((3*var 0*var 2-var 1*var 1)) rfl

theorem depressed_q_shift (a b c d t : Int) :
    Q a (3*a*t+b) (slope a b c t) (cubic a b c d t) = Q a b c d :=
  poly_eq_of_norm (values [a, b, c, d, t])
    ((27*var 0*var 0*(var 0*var 4*var 4*var 4+var 1*var 4*var 4+var 2*var 4+var 3)-
      9*var 0*(3*var 0*var 4+var 1)*(3*var 0*var 4*var 4+2*var 1*var 4+var 2)+2*(3*var 0*var 4+
      var 1)*(3*var 0*var 4+var 1)*(3*var 0*var 4+var 1)))
    ((27*var 0*var 0*var 3-9*var 0*var 1*var 2+2*var 1*var 1*var 1)) rfl

theorem depressed_cubic (a b c d x : Int) :
    27*a*a*cubic a b c d x = (3*a*x+b)*(3*a*x+b)*(3*a*x+b) + 3*P a b c*(3*a*x+b) + Q a b c d :=
  poly_eq_of_norm (values [a, b, c, d, x])
    (27*var 0*var 0*(var 0*var 4*var 4*var 4+var 1*var 4*var 4+var 2*var 4+var 3))
    ((3*var 0*var 4+var 1)*(3*var 0*var 4+var 1)*(3*var 0*var 4+var 1)+3*(3*var 0*var 2-
      var 1*var 1)*(3*var 0*var 4+var 1)+(27*var 0*var 0*var 3-9*var 0*var 1*var 2+
      2*var 1*var 1*var 1)) rfl

theorem cardano_identity (a b c d : Int) :
    -(27*a*a*disc3 a b c d) = 4*P a b c*P a b c*P a b c + Q a b c d*Q a b c d :=
  poly_eq_of_norm (values [a, b, c, d])
    (-(27*var 0*var 0*(var 1*var 1*var 2*var 2-4*var 0*var 2*var 2*var 2-
      4*var 1*var 1*var 1*var 3-27*var 0*var 0*var 3*var 3+18*var 0*var 1*var 2*var 3)))
    (4*(3*var 0*var 2-var 1*var 1)*(3*var 0*var 2-var 1*var 1)*(3*var 0*var 2-var 1*var 1)+
      (27*var 0*var 0*var 3-9*var 0*var 1*var 2+2*var 1*var 1*var 1)*(27*var 0*var 0*var 3-
      9*var 0*var 1*var 2+2*var 1*var 1*var 1)) rfl

theorem cubic_reciprocal (a b c d : Int) :
    disc3 d c b a = disc3 a b c d :=
  poly_eq_of_norm (values [a, b, c, d])
    ((var 2*var 2*var 1*var 1-4*var 3*var 1*var 1*var 1-4*var 2*var 2*var 2*var 0-
      27*var 3*var 3*var 0*var 0+18*var 3*var 2*var 1*var 0))
    ((var 1*var 1*var 2*var 2-4*var 0*var 2*var 2*var 2-4*var 1*var 1*var 1*var 3-
      27*var 0*var 0*var 3*var 3+18*var 0*var 1*var 2*var 3)) rfl

theorem depressed_discriminant (p q : Int) :
    disc3 1 0 p q = -(4*p*p*p+27*q*q) :=
  poly_eq_of_norm (values [p, q])
    ((0*0*var 0*var 0-4*1*var 0*var 0*var 0-4*0*0*0*var 1-27*1*1*var 1*var 1+18*1*0*var 0*var 1))
    (-(4*var 0*var 0*var 0+27*var 1*var 1)) rfl

theorem cubic_deflation (a b c : Int) :
    disc3 a b c 0 = c*c*disc a b c :=
  poly_eq_of_norm (values [a, b, c])
    ((var 1*var 1*var 2*var 2-4*var 0*var 2*var 2*var 2-4*var 1*var 1*var 1*0-27*var 0*var 0*0*0+
      18*var 0*var 1*var 2*0))
    (var 2*var 2*(var 1*var 1-4*var 0*var 2)) rfl

theorem cubic_scale (a b c d t : Int) :
    disc3 (t*a) (t*b) (t*c) (t*d) = t*t*t*t*disc3 a b c d :=
  poly_eq_of_norm (values [a, b, c, d, t])
    (((var 4*var 1)*(var 4*var 1)*(var 4*var 2)*(var 4*var 2)-
      4*(var 4*var 0)*(var 4*var 2)*(var 4*var 2)*(var 4*var 2)-
      4*(var 4*var 1)*(var 4*var 1)*(var 4*var 1)*(var 4*var 3)-
      27*(var 4*var 0)*(var 4*var 0)*(var 4*var 3)*(var 4*var 3)+
      18*(var 4*var 0)*(var 4*var 1)*(var 4*var 2)*(var 4*var 3)))
    (var 4*var 4*var 4*var 4*(var 1*var 1*var 2*var 2-4*var 0*var 2*var 2*var 2-
      4*var 1*var 1*var 1*var 3-27*var 0*var 0*var 3*var 3+18*var 0*var 1*var 2*var 3)) rfl

theorem cubic_factor_discriminant (a b c x : Int) :
    disc3 a (b-a*x) (c-b*x) (-(c*x)) = disc a b c * quad a b c x * quad a b c x :=
  poly_eq_of_norm (values [a, b, c, x])
    (((var 1-var 0*var 3)*(var 1-var 0*var 3)*(var 2-var 1*var 3)*(var 2-var 1*var 3)-
      4*var 0*(var 2-var 1*var 3)*(var 2-var 1*var 3)*(var 2-var 1*var 3)-4*(var 1-
      var 0*var 3)*(var 1-var 0*var 3)*(var 1-var 0*var 3)*(-(var 2*var 3))-27*var 0*var 0*(-
      (var 2*var 3))*(-(var 2*var 3))+18*var 0*(var 1-var 0*var 3)*(var 2-var 1*var 3)*(-(var 2*var 3))))
    ((var 1*var 1-4*var 0*var 2)*(var 0*var 3*var 3+var 1*var 3+var 2)*(var 0*var 3*var 3+
      var 1*var 3+var 2)) rfl

theorem cubic_multiple_root {a b c x : Int} (h : quad a b c x = 0) :
    disc3 a (b-a*x) (c-b*x) (-(c*x)) = 0 := by
  rw [cubic_factor_discriminant, h, imul_zero]

theorem vanishing_invariants {a b c d : Int} (h : P a b c = 0) (k : Q a b c d = 0)
    (ne : a ≠ 0) : disc3 a b c d = 0 := by
  have t := cardano_identity a b c d
  rw [h, k, imul_zero, imul_zero, iadd_zero] at t
  have e : 27*(a*(a*disc3 a b c d)) = 0 := by
    rw [← imul_assoc, ← imul_assoc]
    exact (ineg_neg _).symm.trans (congrArg Neg.neg t)
  have r := imul_cancel_ne_zero_af (by decide : (27 : Int) ≠ 0) (e.trans (imul_zero _).symm)
  have s := imul_cancel_ne_zero_af ne (r.trans (imul_zero _).symm)
  exact imul_cancel_ne_zero_af ne (s.trans (imul_zero _).symm)

/-! ## Three-player transferable utility

The empty coalition has worth zero. A game stores its three singleton,
three pair and grand coalition values in that order. The value function
returns six times player A's Shapley share. Rotating the labels gives
the other players' shares.
-/

structure Game where
  a : Int
  b : Int
  c : Int
  ab : Int
  ac : Int
  bc : Int
  t : Int

def rotate (v : Game) : Game := ⟨v.b,v.c,v.a,v.bc,v.ab,v.ac,v.t⟩
def swapBC (v : Game) : Game := ⟨v.a,v.c,v.b,v.ac,v.ab,v.bc,v.t⟩
def dual (v : Game) : Game :=
  ⟨v.t-v.bc,v.t-v.ac,v.t-v.ab,v.t-v.c,v.t-v.b,v.t-v.a,v.t⟩
def addGame (v w : Game) : Game :=
  ⟨v.a+w.a,v.b+w.b,v.c+w.c,v.ab+w.ab,v.ac+w.ac,v.bc+w.bc,v.t+w.t⟩
def pay (k : Int) (v : Game) : Game :=
  ⟨k*v.a,k*v.b,k*v.c,k*v.ab,k*v.ac,k*v.bc,k*v.t⟩

def shapley (v : Game) :=
  2*v.a + (v.ab-v.b) + (v.ac-v.c) + 2*(v.t-v.bc)

def dividend (v : Game) := v.t-v.ab-v.ac-v.bc+v.a+v.b+v.c

def additive (x y z : Int) : Game := ⟨x,y,z,x+y,x+z,y+z,x+y+z⟩

def majority : Game := ⟨0,0,0,1,1,1,1⟩

theorem permutation_average (v : Game) :
    shapley v = v.a + v.a + (v.ab-v.b) + (v.t-v.bc) + (v.ac-v.c) + (v.t-v.bc) :=
  poly_eq_of_norm (values [v.a, v.b, v.c, v.ab, v.ac, v.bc, v.t])
    ((2*var 0+(var 3-var 1)+(var 4-var 2)+2*(var 6-var 5)))
    (var 0 + var 0 + (var 3-var 1) + (var 6-var 5) + (var 4-var 2) + (var 6-var 5)) rfl

theorem shapley_efficiency (v : Game) :
    shapley v + shapley (rotate v) + shapley (rotate (rotate v)) = 6*v.t :=
  poly_eq_of_norm (values [v.a, v.b, v.c, v.ab, v.ac, v.bc, v.t])
    ((2*var 0+(var 3-var 1)+(var 4-var 2)+2*(var 6-var 5))+(2*var 1+(var 5-var 2)+(var 3-var 0)+
      2*(var 6-var 4))+(2*var 2+(var 4-var 0)+(var 5-var 1)+2*(var 6-var 3)))
    (6*var 6) rfl

theorem relabel_others (v : Game) :
    shapley (swapBC v) = shapley v :=
  poly_eq_of_norm (values [v.a, v.b, v.c, v.ab, v.ac, v.bc, v.t])
    ((2*var 0+(var 4-var 2)+(var 3-var 1)+2*(var 6-var 5)))
    ((2*var 0+(var 3-var 1)+(var 4-var 2)+2*(var 6-var 5))) rfl

theorem shapley_difference (v : Game) :
    shapley v - shapley (rotate v) = 3*((v.a-v.b)+(v.ac-v.bc)) :=
  poly_eq_of_norm (values [v.a, v.b, v.c, v.ab, v.ac, v.bc, v.t])
    ((2*var 0+(var 3-var 1)+(var 4-var 2)+2*(var 6-var 5))-(2*var 1+(var 5-var 2)+(var 3-var 0)+
      2*(var 6-var 4)))
    (3*((var 0-var 1)+(var 4-var 5))) rfl

theorem shapley_symmetry {v : Game} (h : v.a = v.b) (k : v.ac = v.bc) :
    shapley v = shapley (rotate v) := by
  apply isub_eq_zero_iff.mp
  rw [shapley_difference, h, k, isub_self, isub_self]; rfl

theorem shapley_tie_iff (v : Game) :
    shapley v = shapley (rotate v) ↔ v.a + v.ac = v.b + v.bc := by
  have t : shapley v - shapley (rotate v) = 3*((v.a+v.ac)-(v.b+v.bc)) := by
    rw [shapley_difference]
    exact congrArg (3 * ·) (iadd_four_swap v.a (-v.b) v.ac (-v.bc) |>.trans
      (congrArg ((v.a+v.ac) + ·) (ineg_add v.b v.bc).symm))
  constructor
  · intro h
    rw [h, isub_self] at t
    exact isub_eq_zero_iff.mp (imul_cancel_ne_zero_af (by decide : (3 : Int) ≠ 0)
      (t.symm.trans (imul_zero _).symm))
  · intro h
    rw [h, isub_self, imul_zero] at t
    exact isub_eq_zero_iff.mp t

theorem shapley_dominance {v : Game} (h : v.b ≤ v.a) (k : v.bc ≤ v.ac) :
    shapley (rotate v) ≤ shapley v := by
  apply ile_of_sub_nonneg
  rw [shapley_difference]
  exact imul_nonneg_af (by decide) (ile_add_nonneg (isub_nonneg_of_le h) (isub_nonneg_of_le k))

theorem shapley_additivity (v w : Game) :
    shapley (addGame v w) = shapley v + shapley w :=
  poly_eq_of_norm (values [v.a, v.b, v.c, v.ab, v.ac, v.bc, v.t, w.a, w.b, w.c, w.ab, w.ac, w.bc, w.t])
    ((2*(var 0+var 7)+((var 3+var 10)-(var 1+var 8))+((var 4+var 11)-(var 2+var 9))+2*((var 6+
      var 13)-(var 5+var 12))))
    ((2*var 0+(var 3-var 1)+(var 4-var 2)+2*(var 6-var 5))+(2*var 7+(var 10-var 8)+(var 11-
      var 9)+2*(var 13-var 12))) rfl

theorem shapley_homogeneous (v : Game) (k : Int) :
    shapley (pay k v) = k*shapley v :=
  poly_eq_of_norm (values [v.a, v.b, v.c, v.ab, v.ac, v.bc, v.t, k])
    ((2*(var 7*var 0)+((var 7*var 3)-(var 7*var 1))+((var 7*var 4)-(var 7*var 2))+
      2*((var 7*var 6)-(var 7*var 5))))
    (var 7*(2*var 0+(var 3-var 1)+(var 4-var 2)+2*(var 6-var 5))) rfl

theorem dual_invariance (v : Game) :
    shapley (dual v) = shapley v :=
  poly_eq_of_norm (values [v.a, v.b, v.c, v.ab, v.ac, v.bc, v.t])
    ((2*(var 6-var 5)+((var 6-var 2)-(var 6-var 4))+((var 6-var 1)-(var 6-var 3))+2*(var 6-
      (var 6-var 0))))
    ((2*var 0+(var 3-var 1)+(var 4-var 2)+2*(var 6-var 5))) rfl

theorem harsanyi (v : Game) :
    shapley v = 6*v.a + 3*(v.ab-v.a-v.b) + 3*(v.ac-v.a-v.c) + 2*dividend v :=
  poly_eq_of_norm (values [v.a, v.b, v.c, v.ab, v.ac, v.bc, v.t])
    ((2*var 0+(var 3-var 1)+(var 4-var 2)+2*(var 6-var 5)))
    (6*var 0+3*(var 3-var 0-var 1)+3*(var 4-var 0-var 2)+2*(var 6-var 3-var 4-var 5+var 0+var 1+
      var 2)) rfl

theorem conditional_synergy (v : Game) :
    v.t-v.ac-v.bc+v.c = v.ab-v.a-v.b + dividend v :=
  poly_eq_of_norm (values [v.a, v.b, v.c, v.ab, v.ac, v.bc, v.t])
    (var 6-var 4-var 5+var 2)
    (var 3-var 0-var 1+(var 6-var 3-var 4-var 5+var 0+var 1+var 2)) rfl

theorem shapley_balanced_contributions (v : Game) :
    shapley v - 3*(v.a+v.ac-v.c) = shapley (rotate v) - 3*(v.b+v.bc-v.c) :=
  poly_eq_of_norm (values [v.a, v.b, v.c, v.ab, v.ac, v.bc, v.t])
    ((2*var 0+(var 3-var 1)+(var 4-var 2)+2*(var 6-var 5))-3*(var 0+var 4-var 2))
    ((2*var 1+(var 5-var 2)+(var 3-var 0)+2*(var 6-var 4))-3*(var 1+var 5-var 2)) rfl

theorem additive_share (x y z : Int) :
    shapley (additive x y z) = 6*x :=
  poly_eq_of_norm (values [x, y, z])
    ((2*var 0+((var 0+var 1)-var 1)+((var 0+var 2)-var 2)+2*((var 0+var 1+var 2)-(var 1+var 2))))
    (6*var 0) rfl

theorem additive_shift (v : Game) (x y z : Int) :
    shapley (addGame v (additive x y z)) = shapley v + 6*x := by
  rw [shapley_additivity, additive_share]

theorem dummy_player {v : Game} (h : v.ab = v.a + v.b) (k : v.ac = v.a + v.c)
    (l : v.t = v.a + v.bc) : shapley v = 6*v.a := by
  unfold shapley
  rw [h,k,l]
  exact poly_eq_of_norm (values [v.a,v.b,v.c,v.bc])
    (2*var 0+(var 0+var 1-var 1)+(var 0+var 2-var 2)+2*(var 0+var 3-var 3)) (6*var 0) rfl

theorem null_player {v : Game} (h : v.a = 0) (k : v.ab = v.b)
    (l : v.ac = v.c) (m : v.t = v.bc) : shapley v = 0 := by
  unfold shapley
  rw [h,k,l,m,isub_self,isub_self,isub_self]; rfl

theorem marginal_order {v w : Game}
    (h : v.a ≤ w.a) (j : v.ab-v.b ≤ w.ab-w.b)
    (k : v.ac-v.c ≤ w.ac-w.c) (l : v.t-v.bc ≤ w.t-w.bc) : shapley v ≤ shapley w :=
  iadd_le_iadd_af (iadd_le_iadd_af (iadd_le_iadd_af (imul_le_left (by decide) h) j) k)
    (imul_le_left (by decide) l)

theorem individual_rationality {v : Game}
    (j : v.a ≤ v.ab-v.b) (k : v.a ≤ v.ac-v.c) (l : v.a ≤ v.t-v.bc) :
    6*v.a ≤ shapley v := by
  have t := iadd_le_iadd_af (iadd_le_iadd_af (iadd_le_iadd_af
    (ile_refl_af (2*v.a)) j) k) (imul_le_left (c := 2) (by decide) l)
  have e : 2*v.a + v.a + v.a + 2*v.a = 6*v.a :=
    poly_eq_of_norm (values [v.a]) (2*var 0+var 0+var 0+2*var 0) (6*var 0) rfl
  rw [e] at t
  exact t

theorem pair_rationality {v : Game}
    (h : v.a ≤ v.t-v.bc) (j : v.ab-v.b ≤ v.t-v.bc) (k : v.ac-v.c ≤ v.t-v.bc) :
    6*v.bc ≤ shapley (rotate v) + shapley (rotate (rotate v)) := by
  have z := iadd_le_iadd_af (iadd_le_iadd_af (iadd_le_iadd_af
    (imul_le_left (c := 2) (by decide) h) j) k) (ile_refl_af (2*(v.t-v.bc)))
  have e : 2*(v.t-v.bc)+(v.t-v.bc)+(v.t-v.bc)+2*(v.t-v.bc) = 6*(v.t-v.bc) :=
    poly_eq_of_norm (values [v.t-v.bc]) (2*var 0+var 0+var 0+2*var 0) (6*var 0) rfl
  rw [e] at z
  have eff := shapley_efficiency v
  rw [iadd_assoc] at eff
  apply ile_of_sub_nonneg
  have id : shapley (rotate v) + shapley (rotate (rotate v)) - 6*v.bc =
      6*(v.t-v.bc)-shapley v := by
    rw [imul_sub, ← eff]
    exact poly_eq_of_norm (values [shapley v, shapley (rotate v) + shapley (rotate (rotate v)),6*v.bc])
      (var 1-var 2) (var 0+var 1-var 2-var 0) rfl
  rw [id]
  exact isub_nonneg_of_le z

/-! ### Balanced pair coalitions and the majority game

Each player occurs twice in the family AB, AC, BC. Price the three
constraints at one half each and compare their cost to the grand budget.
-/

def PairFeasible (ab ac bc x y z : Int) := ab ≤ x+y ∧ ac ≤ x+z ∧ bc ≤ y+z

theorem balanced_pairs {a b c x y z : Int} (h : PairFeasible a b c x y z) :
    a+b+c ≤ 2*(x+y+z) := by
  have t := iadd_le_iadd_af (iadd_le_iadd_af h.1 h.2.1) h.2.2
  have e : x+y+(x+z)+(y+z) = 2*(x+y+z) :=
    poly_eq_of_norm (values [x,y,z]) (var 0+var 1+(var 0+var 2)+(var 1+var 2))
      (2*(var 0+var 1+var 2)) rfl
  rw [e] at t
  exact t

theorem bondareva_shapley {v : Game} {x y z : Int} (h : PairFeasible v.ab v.ac v.bc x y z)
    (budget : x+y+z = v.t) : v.ab+v.ac+v.bc ≤ 2*v.t := by
  rw [← budget]
  exact balanced_pairs h

theorem majority_threshold {x y z : Int} (h : 1 ≤ x+y ∧ 1 ≤ x+z ∧ 1 ≤ y+z) :
    3 ≤ 2*(x+y+z) ∧ (2 : Int) < 3 := ⟨balanced_pairs h, by decide⟩

theorem majority_empty :
    ¬ ∃ x y z : Int, x+y+z = 1 ∧ 1 ≤ x+y ∧ 1 ≤ x+z ∧ 1 ≤ y+z := by
  rintro ⟨x,y,z,budget,h⟩
  have t := (majority_threshold h).1
  rw [budget] at t
  exact (by decide : ¬ (3 : Int) ≤ 2) t

theorem majority_shapley :
    shapley majority = 2 ∧ shapley (rotate majority) = 2 ∧
      shapley (rotate (rotate majority)) = 2 := ⟨rfl,rfl,rfl⟩

theorem majority_pair_deficit :
    6*majority.ab - (shapley majority + shapley (rotate majority)) = 2 := rfl

theorem least_core_bound {q d x y z : Int} (h : PairFeasible (q-d) (q-d) (q-d) x y z)
    (budget : x+y+z = q) : q ≤ 3*d := by
  have t := balanced_pairs h
  rw [budget] at t
  apply ile_of_sub_nonneg
  have e : 3*d-q = 2*q-(q-d+(q-d)+(q-d)) :=
    poly_eq_of_norm (values [q,d]) (3*var 1-var 0)
      (2*var 0-(var 0-var 1+(var 0-var 1)+(var 0-var 1))) rfl
  rw [e]
  exact isub_nonneg_of_le t

theorem majority_rational_empty {q : Int} (h : 0 < q) :
    ¬ ∃ x y z : Int, x+y+z = q ∧ PairFeasible q q q x y z := by
  rintro ⟨x,y,z,budget,pairs⟩
  have hh : q-0 = q := iadd_zero _
  have t := least_core_bound (d := 0) (by rw [hh]; exact pairs) budget
  obtain ⟨n, e⟩ := (ilt_iff_exists_succ _ _).mp h
  rw [e, izero_add] at t
  have bad := ile_antisymm t (ile_nonneg_ofNat (n+1))
  have impossible : n+1 = 0 := Int.ofNat.inj bad
  cases impossible

theorem least_core_attained (d : Int) :
    d+d+d = 3*d ∧ PairFeasible (3*d-d) (3*d-d) (3*d-d) d d d := by
  have budget : d+d+d = 3*d :=
    poly_eq_of_norm (values [d]) (var 0+var 0+var 0) (3*var 0) rfl
  have e : 3*d-d = d+d :=
    poly_eq_of_norm (values [d]) (3*var 0-var 0) (var 0+var 0) rfl
  rw [e]
  exact ⟨budget, ile_refl_af _, ile_refl_af _, ile_refl_af _⟩

end ExactCert6.Arithmetic
