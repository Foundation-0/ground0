import BedrockTheorems.Arithmetic

/-!
A determinant on two ordered lists, with repeated indices allowed.
The cofactor sum is a contraction. Anticommutation of two contractions
explains cancellation of terms that use the same intermediate index twice.
-/

namespace Bedrock.Modes
open CoreInit
variable {R C M : Type}

def prod (d : R → Int) : List R → Int
  | [] => 1
  | x :: xs => d x * prod d xs

/-- Signed sum over choices of one index, passing the remaining list to D. -/
def contract (f : R → Int) (D : List R → Int) : List R → Int
  | [] => 0
  | x :: xs => f x * D xs - contract f (fun ys => D (x :: ys)) xs

/-- Row Laplace expansion. Rectangular inputs have value zero. -/
def det (A : R → C → Int) : List R → List C → Int
  | [], [] => 1
  | [], _ :: _ => 0
  | r :: rs, xs => contract (A r) (det A rs) xs

theorem push (f : R → Int) (D : List R → Int) (x : R) (xs : List R) :
    contract f D (x :: xs) = f x * D xs - contract f (fun ys => D (x :: ys)) xs := rfl

theorem expand (A : R → C → Int) (r : R) (rs : List R) (xs : List C) :
    det A (r :: rs) xs = contract (A r) (det A rs) xs := rfl

theorem contract_congr {f g : R → Int} {D E : List R → Int}
    (h : ∀ x, f x = g x) (xs : List R) (k : ∀ ys, ys.length + 1 = xs.length → D ys = E ys) :
    contract f D xs = contract g E xs := by
  induction xs generalizing D E with
  | nil => rfl
  | cons x xs ih =>
    rw [push, push, h x, k xs rfl, ih (E := fun ys => E (x :: ys))]
    exact fun ys e => k (x :: ys) (congrArg Nat.succ e)

theorem contract_ext {f g : R → Int} {D E : List R → Int}
    (h : ∀ x, f x = g x) (k : ∀ ys, D ys = E ys) (xs : List R) :
    contract f D xs = contract g E xs :=
  contract_congr h xs (fun ys _ => k ys)

theorem det_congr {A B : R → C → Int} (h : ∀ r x, A r x = B r x)
    (rs : List R) (xs : List C) : det A rs xs = det B rs xs := by
  induction rs generalizing xs with
  | nil => cases xs <;> rfl
  | cons r rs ih => exact contract_ext (h r) ih xs

theorem contract_zero (f : R → Int) (xs : List R) :
    contract f (fun _ => 0) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [push, zmul_zero, ih, zsub_self]

theorem zero_contract (D : List R → Int) (xs : List R) :
    contract (fun _ => 0) D xs = 0 := by
  induction xs generalizing D with
  | nil => rfl
  | cons x xs ih => rw [push, zzero_mul, ih, zsub_self]

theorem sub_pair (a b c d : Int) : (a+b) - (c+d) = (a-c) + (b-d) := by
  rw [zsub_eq_add_neg, zneg_add, zadd_four_swap]
  rfl

theorem sub_swap (a b c d : Int) : (a-b) - (c-d) = (a-c) - (b-d) := by
  change a + -b + -(c + -d) = a + -c + -(b + -d)
  rw [zneg_add, zneg_add, zadd_four_swap]

theorem add_contract (f g : R → Int) (D : List R → Int) (xs : List R) :
    contract (fun x => f x + g x) D xs = contract f D xs + contract g D xs := by
  induction xs generalizing D with
  | nil => rfl
  | cons x xs ih => rw [push, push f, push g, zadd_mul, ih, sub_pair]

theorem contract_add (f : R → Int) (D E : List R → Int) (xs : List R) :
    contract f (fun ys => D ys + E ys) xs = contract f D xs + contract f E xs := by
  induction xs generalizing D E with
  | nil => rfl
  | cons x xs ih => rw [push, push f D, push f E, zmul_add, ih, sub_pair]

theorem contract_sub (f : R → Int) (D E : List R → Int) (xs : List R) :
    contract f (fun ys => D ys - E ys) xs = contract f D xs - contract f E xs := by
  induction xs generalizing D E with
  | nil => rfl
  | cons x xs ih => rw [push, push f D, push f E, zmul_sub, ih, sub_swap]

theorem scale_contract (a : Int) (f : R → Int) (D : List R → Int) (xs : List R) :
    contract (fun x => a * f x) D xs = a * contract f D xs := by
  induction xs generalizing D with
  | nil => exact (zmul_zero a).symm
  | cons x xs ih => rw [push, push f, zmul_assoc, ih, ← zmul_sub]

theorem mul_swap (a b c : Int) : a*(b*c) = b*(a*c) := by
  rw [← zmul_assoc, zmul_comm a b, zmul_assoc]

theorem contract_scale (a : Int) (f : R → Int) (D : List R → Int) (xs : List R) :
    contract f (fun ys => a * D ys) xs = a * contract f D xs := by
  induction xs generalizing D with
  | nil => exact (zmul_zero a).symm
  | cons x xs ih => rw [push, push f D, mul_swap, ih, ← zmul_sub]

theorem contract_flip (f : R → Int) (g : C → Int) (D : List R → List C → Int)
    (rs : List R) (xs : List C) :
    contract f (fun ss => contract g (D ss) xs) rs =
    contract g (fun ys => contract f (fun ss => D ss ys) rs) xs := by
  induction rs generalizing D with
  | nil => exact (contract_zero g xs).symm
  | cons r rs ih =>
    rw [push, ih (fun ss => D (r :: ss)), ← contract_scale, ← contract_sub]
    rfl

theorem contract_twice (f : R → Int) (D : List R → Int) (xs : List R) :
    contract f (contract f D) xs = 0 := by
  induction xs generalizing D with
  | nil => rfl
  | cons x xs ih =>
    rw [push]
    change f x * contract f D xs -
      contract f (fun ys => f x * D ys - contract f (fun zs => D (x :: zs)) ys) xs = 0
    rw [contract_sub, contract_scale, ih, zsub_zero, zsub_self]

theorem contract_anti (f g : R → Int) (D : List R → Int) (xs : List R) :
    contract f (contract g D) xs + contract g (contract f D) xs = 0 := by
  have h := contract_twice (fun x => f x + g x) D xs
  rw [add_contract] at h
  have k (a : R → Int) : contract a (contract (fun x => f x + g x) D) xs =
      contract a (contract f D) xs + contract a (contract g D) xs := by
    rw [← contract_add]
    exact contract_ext (fun _ => rfl) (add_contract f g D) xs
  rw [k f, k g, contract_twice, contract_twice, zzero_add, zadd_zero] at h
  exact h


theorem expand_column (A : R → C → Int) (rs : List R) (x : C) (xs : List C) :
    det A rs (x :: xs) = contract (fun r => A r x) (fun ss => det A ss xs) rs := by
  induction rs generalizing xs with
  | nil => rfl
  | cons r rs ih =>
    rw [expand, push, push]
    exact congrArg (fun t => A r x * det A rs xs - t)
      ((contract_ext (f := A r) (g := A r) (fun _ => rfl) ih xs).trans
        (contract_flip (fun t => A t x) (A r) (det A) rs xs).symm)

theorem det_transpose (A : R → C → Int) (rs : List R) (xs : List C) :
    det (fun x r => A r x) xs rs = det A rs xs := by
  induction rs generalizing xs with
  | nil => cases xs <;> rfl
  | cons r rs ih =>
    rw [expand_column, expand]
    exact contract_ext (fun _ => rfl) ih xs

theorem contract_swap (f g : R → Int) (D : List R → Int) (xs : List R) :
    contract f (contract g D) xs = -contract g (contract f D) xs :=
  zadd_right_cancel ((contract_anti f g D xs).trans (zneg_add_self _).symm)

theorem contract_plus_self (f g : R → Int) (a : Int) (D : List R → Int) (xs : List R) :
    contract f (contract (fun x => g x + a * f x) D) xs = contract f (contract g D) xs := by
  rw [contract_swap, add_contract, scale_contract, contract_twice, zmul_zero, zadd_zero,
      contract_swap f g]

/-- Adding any multiples of the leading row to later rows leaves volume unchanged. -/
theorem shear (f : C → Int) (A : R → C → Int) (u : R → Int) (rs : List R) (xs : List C) :
    contract f (det (fun r x => A r x + u r * f x) rs) xs = contract f (det A rs) xs := by
  induction rs generalizing xs with
  | nil => exact contract_ext (fun _ => rfl) (fun ys => by cases ys <;> rfl) xs
  | cons r rs ih =>
    change contract f (contract (fun x => A r x + u r * f x)
      (det (fun i x => A i x + u i * f x) rs)) xs = contract f (contract (A r) (det A rs)) xs
    rw [contract_plus_self, contract_swap, contract_swap f (A r) (det A rs)]
    exact congrArg Neg.neg (contract_ext (fun _ => rfl) ih xs)

theorem scale_rows (A : R → C → Int) (u : R → Int) (rs : List R) (xs : List C) :
    det (fun r x => u r * A r x) rs xs = prod u rs * det A rs xs := by
  induction rs generalizing xs with
  | nil => cases xs <;> rfl
  | cons r rs ih =>
    rw [expand, scale_contract, prod, expand A, zmul_assoc, ← contract_scale (prod u rs)]
    exact congrArg (fun t => u r * t) (contract_ext (fun _ => rfl) ih xs)

theorem scale_cols (A : R → C → Int) (d : C → Int) (rs : List R) (xs : List C) :
    det (fun r x => d x * A r x) rs xs = prod d xs * det A rs xs := by
  rw [← det_transpose, scale_rows, det_transpose]

/-- Finite matrix product with ordered intermediate list. -/
def comp (A : R → M → Int) (B : M → C → Int) : List M → R → C → Int
  | [], _, _ => 0
  | m :: ms, r, x => A r m * B m x + comp A B ms r x

theorem neg_contract (f : R → Int) (D : List R → Int) (xs : List R) :
    contract f (fun ys => -D ys) xs = -contract f D xs := by
  have e := contract_scale (-1) f D xs
  rw [zneg_mul, zone_mul] at e
  exact (contract_ext (fun _ => rfl)
    (D := fun ys => -D ys) (E := fun ys => -1 * D ys)
    (fun ys => by rw [zneg_mul, zone_mul]) xs).trans e

/-- Separate one rank-one term. Two or more uses cancel by alternation. -/
theorem rank_one (A : R → M → Int) (B : M → C → Int) (m : M) (ms : List M)
    (rs : List R) (xs : List C) :
    det (comp A B (m :: ms)) rs xs = det (comp A B ms) rs xs +
      contract (fun r => A r m) (fun ss => contract (B m) (det (comp A B ms) ss) xs) rs := by
  induction rs generalizing xs with
  | nil => cases xs <;> rfl
  | cons r rs ih =>
    let T := comp A B ms
    let D (ys : List C) :=
      contract (fun i => A i m) (fun ss => contract (B m) (det T ss) ys) rs
    have h (f : C → Int) :
        contract f (det (comp A B (m :: ms)) rs) xs =
          contract f (det T rs) xs + contract f D xs := by
      rw [← contract_add]
      exact contract_ext (fun _ => rfl) ih xs
    have sh (f : C → Int) : contract f D xs =
        contract (fun i => A i m) (fun ss => contract f (contract (B m) (det T ss)) xs) rs :=
      (contract_flip (fun i => A i m) f (fun ss => contract (B m) (det T ss)) rs xs).symm
    have z : contract (B m) D xs = 0 := by
      rw [sh, ← contract_zero (fun i => A i m) rs]
      exact contract_ext (fun _ => rfl) (fun ss => contract_twice _ _ _) rs
    have neg : contract (T r) D xs =
        -contract (fun i => A i m) (fun ss => contract (B m) (det T (r :: ss)) xs) rs := by
      rw [sh, ← neg_contract]
      exact contract_ext (fun _ => rfl) (fun ss => contract_swap _ _ _ _) rs
    change contract (fun x => A r m * B m x + T r x) (det (comp A B (m :: ms)) rs) xs =
      contract (T r) (det T rs) xs +
      contract (fun i => A i m) (fun ss => contract (B m) (det T ss) xs) (r :: rs)
    rw [add_contract, scale_contract, h, h, z, zadd_zero, neg, push, zadd_comm,
        zadd_assoc, zadd_comm (-_)]
    rfl

/-- No positivity or independence requirements for the rank bound. -/
theorem rank_drop (A : R → M → Int) (B : M → C → Int) (ms : List M)
    (rs : List R) (xs : List C) (h : ms.length < rs.length) :
    det (comp A B ms) rs xs = 0 := by
  induction ms generalizing rs xs with
  | nil =>
    cases rs with
    | nil => exact False.elim (Nat.lt_irrefl 0 h)
    | cons r rs => exact zero_contract _ _
  | cons m ms ih =>
    rw [rank_one, ih rs xs (Nat.lt_trans (Nat.lt_succ_self _) h), zzero_add,
      ← contract_zero (fun r => A r m) rs]
    apply contract_congr (fun _ => rfl)
    intro ss e
    have p : ms.length < ss.length :=
      Nat.lt_of_succ_lt_succ (e.symm ▸ h : ms.length + 1 < ss.length + 1)
    rw [← contract_zero (B m) xs]
    exact contract_ext (fun _ => rfl) (fun ys => ih ss ys p) xs

/-- Cauchy–Binet with exactly as many intermediate indices as rows. -/
theorem square_product (A : R → M → Int) (B : M → C → Int) (ms : List M)
    (rs : List R) (xs : List C) (h : rs.length = ms.length) :
    det (comp A B ms) rs xs = det A rs ms * det B ms xs := by
  induction ms generalizing rs xs with
  | nil =>
    cases rs with
    | nil => cases xs <;> rfl
    | cons r rs => exact False.elim (Nat.noConfusion h)
  | cons m ms ih =>
    have p : ms.length < rs.length := h.symm ▸ Nat.lt_succ_self _
    rw [rank_one, rank_drop A B ms rs xs p, zzero_add, expand_column, zmul_comm,
      ← contract_scale]
    apply contract_congr (fun _ => rfl)
    intro ss e
    have k : ss.length = ms.length := Nat.succ.inj (e.trans h)
    rw [zmul_comm, expand B, ← contract_scale]
    exact contract_ext (fun _ => rfl) (fun ys => ih ss ys k) xs

end Bedrock.Modes
