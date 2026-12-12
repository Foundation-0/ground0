import BedrockTheorems.Sums
import BedrockTheorems.Determinant

/-! Exact Gram determinants and complementary minors. Throughout, n is
the width before adding one column. The Barba matrix has order n+1. -/
namespace Bedrock.Frame
open CoreInit Bedrock.Modes
set_option genInjectivity false
set_option genSizeOf false

variable {A : Type} [DecidableEq A]

omit [DecidableEq A] in
/-- Laplace expansion in a direction that vanishes on the index list. -/
private theorem contractVanish {f : A → Int} :
    ∀ (xs : List A), (∀ i, i ∈ xs → f i = 0) →
      ∀ D : List A → Int, contract f D xs = 0
  | [], _, _ => rfl
  | i::xs, h, D => by
    rw [push, h i (.head _), zzero_mul, contractVanish xs (fun j hj => h j (.tail i hj)),
      zsub_self]

private theorem deltaSum (I : Index A) (i : A) :
    sum I (delta i) = 1 := by
  rw [sumExt I (fun j => (zmul_one (delta i j)).symm)]
  exact pick I i (fun _ => 1)

private theorem deltaNonneg (i j : A) : 0 ≤ delta i j := by
  cases decEq i j with
  | isTrue h => rw [h, deltaSelf]; exact znonneg_ofNat 1
  | isFalse h => rw [deltaNe h]; exact zle_refl 0

private theorem sumDeltaNonneg (i : A) : ∀ xs : List A, 0 ≤ sList (delta i) xs
  | [] => zle_refl 0
  | j::xs => znonneg_add (deltaNonneg i j) (sumDeltaNonneg i xs)

private theorem sumDeltaZero (i : A) : ∀ (xs : List A), sList (delta i) xs = 0 →
    ∀ j, j ∈ xs → delta i j = 0
  | j::xs, h, _, .head _ => by
    have v := zle_add_left (sumDeltaNonneg i xs) (delta i j)
    rw [zadd_zero, ← show sList (delta i) (j::xs) = delta i j + sList (delta i) xs from rfl, h] at v
    exact zle_antisymm v (deltaNonneg i j)
  | j::xs, h, k, .tail _ hk => by
    have v := zle_add_right (deltaNonneg i j) (sList (delta i) xs)
    rw [zzero_add, ← show sList (delta i) (j::xs) = delta i j + sList (delta i) xs from rfl, h] at v
    exact sumDeltaZero i xs (zle_antisymm v (sumDeltaNonneg i xs)) k hk

/-- Distinctness is a consequence of the index evaluation law. -/
private def Once (xs : List A) := ∀ i, i ∈ xs → sList (delta i) xs = 1

private theorem indexOnce (I : Index A) : Once I.xs := fun i _ => deltaSum I i

private theorem removeHead {i : A} {xs : List A} (h : Once (i::xs)) :
    (∀ j, j ∈ xs → delta i j = 0) ∧ Once xs := by
  have e := h i (.head _)
  rw [sList,deltaSelf] at e
  have he := sumDeltaZero i xs (zadd_left_cancel (e.trans (zadd_zero 1).symm))
  refine ⟨he, ?_⟩
  intro j hj
  have t := h j (.tail _ hj)
  rw [sList,deltaSym,he j hj,zzero_add] at t
  exact t

def diagonal (n : Nat) (i j : A) := Int.ofNat n*delta i j

private theorem diagonalMinor (n : Nat) : ∀ (xs : List A), Once xs →
    det (diagonal n) xs xs = Int.ofNat (n^xs.length)
  | [], _ => rfl
  | i::xs, h => by
    obtain ⟨hi,ht⟩ := removeHead h
    have v : ∀ j, j ∈ xs → diagonal n i j = 0 := by
      intro j hj
      unfold diagonal
      rw [hi j hj,zmul_zero]
    rw [expand,push,contractVanish xs v,zsub_zero,diagonalMinor n xs ht]
    unfold diagonal
    rw [deltaSelf,zmul_one,zmul_comm]
    rfl

theorem diagonalDet (I : Index A) (n : Nat) :
    det (diagonal n) I.xs I.xs = Int.ofNat (n^I.xs.length) :=
  diagonalMinor n I.xs (indexOnce I)

omit [DecidableEq A] in
/-- Explicit matrix multiplication agrees with the row Gram. -/
private theorem gramEntry (X : A → A → Int) (i j : A) :
    ∀ xs : List A, comp X (trans X) xs i j = sList (fun k => X i k*X j k) xs
  | [] => rfl
  | k::xs => congrArg (fun t => X i k * X j k + t) (gramEntry X i j xs)

theorem gramSquare (I : Index A) (X : A → A → Int) :
    det X I.xs I.xs * det X I.xs I.xs =
    det (fun i j => dot I (X i) (X j)) I.xs I.xs := by
  have h := square_product X (trans X) I.xs I.xs I.xs rfl
  have t : det (trans X) I.xs I.xs = det X I.xs I.xs := det_transpose X I.xs I.xs
  rw [t] at h
  exact h.symm.trans (det_congr (fun i j => gramEntry X i j I.xs) _ _)

theorem orthogonalSharp {I : Index A} {X : A → A → Int} {n : Nat}
    (h : ∀ i j, dot I (X i) (X j) = Int.ofNat n * delta i j) :
    det X I.xs I.xs * det X I.xs I.xs = Int.ofNat (n ^ I.xs.length) :=
  (gramSquare I X).trans ((det_congr h _ _).trans (diagonalDet I n))

/-- The normalized Gram nI+J of a sign matrix of order n+1. -/
def barbaGram (n : Nat) (i j : A) := diagonal n i j + 1

def barbaSquared (n : Nat) : Int := Int.ofNat (n^n * (2*n+1))

/-- The same squared bound in terms of the matrix order. -/
def boundSquared (order : Nat) :=
  Int.ofNat ((order-1)^(order-1)*(2*order-1))

theorem boundIndex (n : Nat) : boundSquared (n+1) = barbaSquared n := by
  unfold boundSquared
  rw [nat_mul_succ]
  rfl

def Barba (I : Index A) (n : Nat) (X : A → A → Int) : Prop :=
  I.xs.length = n+1 ∧ (∀ i j, UnitSign (X i j)) ∧
    ∀ i j, dot I (X i) (X j) = barbaGram n i j

theorem barbaDiagonal (n : Nat) (i : A) : barbaGram n i i = Int.ofNat (n+1) := by
  unfold barbaGram diagonal
  rw [deltaSelf,zmul_one]
  rfl

/-- Replacing the leading row by ones makes the rank-one part
of every later row removable by a determinant-preserving shear. -/
private theorem onesMinor (n : Nat) (i : A) (xs : List A) (h : Once (i::xs)) :
    contract (fun _ => 1) (det (barbaGram n) xs) (i::xs) = Int.ofNat (n^xs.length) := by
  obtain ⟨hi,ht⟩ := removeHead h
  have sh : contract (fun _ => 1) (det (barbaGram n) xs) (i::xs) =
      contract (fun _ => 1) (det (diagonal n) xs) (i::xs) :=
    shear (fun _ => 1) (diagonal n) (fun _ => 1) xs _
  have z (ys : List A) : det (diagonal n) xs (i::ys) = 0 := by
    rw [expand_column]
    apply contractVanish
    intro j hj
    unfold diagonal
    rw [deltaSym,hi j hj,zmul_zero]
  rw [sh,push,zone_mul,diagonalMinor n xs ht]
  have k := contract_ext (f := fun _ : A => (1 : Int)) (g := fun _ => 1)
    (D := fun ys => det (diagonal n) xs (i::ys)) (E := fun _ => 0)
    (fun _ => rfl) z xs
  rw [k,contract_zero,zsub_zero]

private theorem barbaStep (n : Nat) (i : A) (xs : List A) (h : Once (i::xs)) :
    det (barbaGram n) (i::xs) (i::xs) =
      Int.ofNat n*det (barbaGram n) xs xs + Int.ofNat (n^xs.length) := by
  have v : ∀ j, j ∈ xs → diagonal n i j = 0 := by
    intro j hj
    unfold diagonal
    rw [(removeHead h).1 j hj,zmul_zero]
  change contract (fun j => diagonal n i j + 1) (det (barbaGram n) xs) (i::xs) = _
  rw [add_contract,onesMinor n i xs h,push,contractVanish xs v,zsub_zero]
  unfold diagonal
  rw [deltaSelf,zmul_one]

private theorem minorFormula (n : Nat) : ∀ (xs : List A) (i : A), Once (i::xs) →
    det (barbaGram n) (i::xs) (i::xs) =
    Int.ofNat (n^xs.length) * (Int.ofNat n + Int.ofNat (i::xs).length)
  | [], i, h => by
    rw [barbaStep n i [] h]
    change Int.ofNat n*1 + 1 = 1*(Int.ofNat n + 1)
    rw [zmul_one,zone_mul]
  | j::xs, i, h => by
    rw [barbaStep n i (j::xs) h,minorFormula n xs j (removeHead h).2]
    change Int.ofNat n * (Int.ofNat (n^xs.length)*(Int.ofNat n + Int.ofNat (j::xs).length)) +
      Int.ofNat (n^xs.length)*Int.ofNat n =
      (Int.ofNat (n^xs.length)*Int.ofNat n) *
        (Int.ofNat n + (Int.ofNat (j::xs).length + 1))
    rw [← zmul_assoc, zmul_comm (Int.ofNat n), ← zadd_assoc,
      zmul_add _ (Int.ofNat n + _), zmul_one]

theorem barbaDet {I : Index A} {n : Nat} (order : I.xs.length = n+1) :
    det (barbaGram n) I.xs I.xs = barbaSquared n := by
  have h := indexOnce I
  cases e : I.xs with
  | nil => rw [e] at order; exact False.elim (Nat.noConfusion order)
  | cons i xs =>
    rw [e] at h order
    have hl : xs.length = n := Nat.succ.inj order
    rw [minorFormula n xs i h,hl,order]
    unfold barbaSquared
    rw [nat_two_mul_af]
    rfl

theorem barbaSharp {I : Index A} {n : Nat} {X : A → A → Int} (h : Barba I n X) :
    det X I.xs I.xs * det X I.xs I.xs = barbaSquared n :=
  (gramSquare I X).trans ((det_congr h.2.2 _ _).trans (barbaDet h.1))

/-- Off-diagonal inner products suffice when sign entries give the
correct diagonal. -/
theorem signAttainment {I : Index A} {n : Nat} {X : A → A → Int}
    (order : I.xs.length = n+1) (sign : ∀ i j, UnitSign (X i j))
    (off : ∀ i j, i ≠ j → dot I (X i) (X j) = 1) :
    det X I.xs I.xs * det X I.xs I.xs = boundSquared (n+1) := by
  rw [boundIndex]
  refine barbaSharp ⟨order,sign,?_⟩
  intro i j
  cases decEq i j with
  | isTrue h =>
    rw [h,dotSelf I (X j) (sign j),barbaDiagonal]
    unfold size
    rw [order]
  | isFalse h =>
    unfold barbaGram diagonal
    rw [off i j h,deltaNe h,zmul_zero,zzero_add]

section Cofactor

/-- Contraction of the cofactor matrix against a row and a column.
The two signs in the Laplace sums give the cofactor sign (-1)^(i+j). -/
def cofPair (M : A → A → Int) (f g : A → Int) (rs xs : List A) :=
  contract f (fun ss => contract g (det M ss) xs) rs

def cofactor (I : Index A) (M : A → A → Int) (i j : A) :=
  cofPair M (delta i) (delta j) I.xs I.xs

omit [DecidableEq A] in
private theorem repeatZero (M : A → A → Int) (r : A) :
    ∀ {rs : List A}, r ∈ rs → ∀ xs : List A, contract (M r) (det M rs) xs = 0
  | _::_, .head _, xs => contract_twice _ _ _
  | i::rs, .tail _ h, xs => by
    change contract (M r) (contract (M i) (det M rs)) xs = 0
    rw [contract_swap]
    have e := contract_ext (f := M i) (g := M i) (fun _ => rfl)
      (D := contract (M r) (det M rs)) (E := fun _ => 0) (repeatZero M r h) xs
    rw [e, contract_zero, zneg_zero]

omit [DecidableEq A] in
private theorem cofStep (M : A → A → Int) (f g : A → Int) (r : A) (rs xs : List A) :
    cofPair M f g (r::rs) xs =
      f r*contract g (det M rs) xs + contract (M r) (cofPair M f g rs) xs := by
  unfold cofPair
  rw [push]
  have e := contract_ext (f := f) (g := f) (fun _ => rfl)
    (D := fun ss => contract g (det M (r::ss)) xs)
    (E := fun ss => -contract (M r) (contract g (det M ss)) xs)
    (fun ss => contract_swap g (M r) (det M ss) xs) rs
  rw [e,neg_contract,contract_flip f (M r) (fun ss => contract g (det M ss)),
    zsub_eq_add_neg,zneg_neg]

omit [DecidableEq A] in
private theorem cofactorRow (M : A → A → Int) (f : A → Int) (r : A) :
    ∀ {rs : List A}, r ∈ rs →
      ∀ xs : List A, cofPair M f (M r) rs xs = f r * det M rs xs
  | _::rs, .head _, xs => by
    unfold cofPair
    rw [push]
    have e := contract_ext (f := f) (g := f) (fun _ => rfl)
      (D := fun ss => contract (M r) (det M (r::ss)) xs) (E := fun _ => 0)
      (fun ss => contract_twice _ _ _) rs
    rw [e,contract_zero,zsub_zero,expand]
  | i::rs, .tail _ h, xs => by
    rw [cofStep,repeatZero M r h,zmul_zero,zzero_add,expand,← contract_scale]
    exact contract_ext (fun _ => rfl) (cofactorRow M f r h) xs

theorem indexMember (I : Index A) (i : A) : i ∈ I.xs := by
  have h : ∀ xs : List A, sList (delta i) xs = 1 → i ∈ xs := by
    intro xs
    induction xs with
    | nil =>
      intro e
      exact False.elim (zne_of_lt (zpos_of_nat_succ 0) e)
    | cons j xs ih =>
      intro e
      cases decEq i j with
      | isTrue v => rw [v]; exact .head _
      | isFalse v =>
        rw [sList,deltaNe v,zzero_add] at e
        exact .tail _ (ih e)
  exact h _ (deltaSum I i)

omit [DecidableEq A] in
private theorem cofCongr (M : A → A → Int) (f : A → Int) {g k : A → Int}
    (h : ∀ i, g i = k i) (rs xs : List A) :
    cofPair M f g rs xs = cofPair M f k rs xs :=
  contract_ext (fun _ => rfl) (fun _ => contract_ext h (fun _ => rfl) xs) rs

omit [DecidableEq A] in
private theorem cofAdd (M : A → A → Int) (f g k : A → Int) (rs xs : List A) :
    cofPair M f (fun i => g i+k i) rs xs = cofPair M f g rs xs + cofPair M f k rs xs := by
  unfold cofPair
  rw [← contract_add]
  exact contract_ext (fun _ => rfl) (fun ss => add_contract g k (det M ss) xs) rs

omit [DecidableEq A] in
private theorem cofScale (M : A → A → Int) (f g : A → Int) (k : Int) (rs xs : List A) :
    cofPair M f (fun i => k*g i) rs xs = k*cofPair M f g rs xs := by
  unfold cofPair
  rw [← contract_scale]
  exact contract_ext (fun _ => rfl) (fun ss => scale_contract k g (det M ss) xs) rs

private theorem cofSum (I : Index A) (M : A → A → Int) (i : A) :
    cofPair M (delta i) (fun _ => 1) I.xs I.xs = sum I (cofactor I M i) := by
  have e (j : A) : 1 = sList (fun k => delta k j) I.xs :=
    (deltaSum I j).symm.trans (sumExt I (fun k => deltaSym j k))
  rw [cofCongr _ _ e]
  suffices h : ∀ xs : List A,
      cofPair M (delta i) (fun j => sList (fun k => delta k j) xs) I.xs I.xs =
      sList (cofactor I M i) xs from h _
  intro xs
  induction xs with
  | nil =>
    unfold cofPair
    have e₀ := contract_ext (f := delta i) (g := delta i) (fun _ => rfl)
      (D := fun ss => contract (fun _ => 0) (det M ss) I.xs) (E := fun _ => 0)
      (fun ss => zero_contract (det M ss) I.xs) I.xs
    exact e₀.trans (contract_zero _ _)
  | cons x xs ih =>
    change cofPair M (delta i) (fun j => delta x j+sList (fun k => delta k j) xs)
      I.xs I.xs = cofactor I M i x + sList (cofactor I M i) xs
    rw [cofAdd,ih]
    rfl

theorem cofactorEquation (I : Index A) (n : Nat) (i j : A) :
    Int.ofNat n * cofactor I (barbaGram n) i j + sum I (cofactor I (barbaGram n) i) =
      delta i j * det (barbaGram n) I.xs I.xs := by
  rw [← cofSum]
  unfold cofactor
  rw [← cofScale,← cofAdd]
  exact cofactorRow (barbaGram n) (delta i) j (indexMember I j) I.xs

theorem cofactorRowSum (I : Index A) (n : Nat) (i : A) :
    (Int.ofNat n+size I)*sum I (cofactor I (barbaGram n) i) =
      det (barbaGram n) I.xs I.xs := by
  have e := sumExt I (cofactorEquation I n i)
  rw [sumAdd,mulSum,sumConst,sumMul,deltaSum,zone_mul,← zadd_mul] at e
  exact e

/-- Exact cofactor formula for nI+J, with denominators cleared. -/
theorem barbaCofactor (I : Index A) (n : Nat) (i j : A) :
    Int.ofNat n * (Int.ofNat n + size I) * cofactor I (barbaGram n) i j =
      ((Int.ofNat n + size I)*delta i j - 1)*det (barbaGram n) I.xs I.xs := by
  have e := congrArg (fun t => (Int.ofNat n + size I)*t) (cofactorEquation I n i j)
  rw [zmul_add,cofactorRowSum,← zmul_assoc,zmul_comm (Int.ofNat n + size I) (Int.ofNat n),
      ← zmul_assoc] at e
  rw [zsub_mul,zone_mul,← e]
  exact zring_eq (env := values [Int.ofNat n * (Int.ofNat n + size I) *
    cofactor I (barbaGram n) i j,det (barbaGram n) I.xs I.xs])
    (e₁ := .var 0) (e₂ := PExpr.var 0 + .var 1 - .var 1) rfl

end Cofactor
end Bedrock.Frame
