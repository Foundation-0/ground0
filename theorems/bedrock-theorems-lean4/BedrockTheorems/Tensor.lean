import BedrockTheorems.Sums

/-!
# Hadamard tensors

A finite index carries its enumeration and a coordinate selection law.
Product enumeration evaluates the inner index first. Orthogonality and
the sign constraint are inherited by each tensor, including a Sylvester
doubling followed by any number of copies of a supplied matrix.
-/

namespace Bedrock.Frame
open CoreInit

variable {A B : Type}

def blockRow (a : A) : List B → List (A × B)
  | [] => []
  | b :: ys => (a,b) :: blockRow a ys

def grid : List A → List B → List (A × B)
  | [], _ => []
  | a :: xs, ys => blockRow a ys ++ grid xs ys

private theorem appendSum (f : A → Int) (xs ys : List A) :
    sList f (xs ++ ys) = sList f xs + sList f ys := by
  induction xs with
  | nil => exact (zzero_add _).symm
  | cons a xs ih =>
    change f a + sList f (xs ++ ys) = f a + sList f xs + sList f ys
    rw [ih, zadd_assoc]

private theorem lengthJoin (xs ys : List A) : (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => exact (nat_zero_add _).symm
  | cons _ xs ih => exact (congrArg Nat.succ ih).trans (nat_succ_add _ _).symm

theorem gridLength (xs : List A) (ys : List B) : (grid xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => exact (nat_zero_mul _).symm
  | cons a xs ih =>
    have row : (blockRow a ys).length = ys.length := by
      clear ih
      induction ys with
      | nil => rfl
      | cons _ ys hy => exact congrArg Nat.succ hy
    change (blockRow a ys ++ grid xs ys).length = (xs.length + 1)*ys.length
    rw [lengthJoin, row, ih, nat_succ_mul, nat_add_comm]

theorem gridSum (f : A × B → Int) (xs : List A) (ys : List B) :
    sList f (grid xs ys) = sList (fun a => sList (fun b => f (a,b)) ys) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have row : sList f (blockRow a ys) = sList (fun b => f (a,b)) ys := by
      clear ih
      induction ys with
      | nil => rfl
      | cons b ys hy => exact congrArg (fun z => f (a,b)+z) hy
    rw [grid, appendSum, row, ih]
    rfl

variable [DecidableEq A] [DecidableEq B]

def Hadamard (I : Index A) (X : A → A → Int) :=
  (∀ i j, UnitSign (X i j)) ∧ ∀ i j, dot I (X i) (X j) = size I * delta i j

theorem deltaProduct (i j : A × B) : delta i j = delta i.1 j.1 * delta i.2 j.2 := by
  cases decEq i.1 j.1 with
  | isFalse h =>
    rw [deltaNe h, zzero_mul, deltaNe (show i ≠ j from fun e => h (congrArg Prod.fst e))]
  | isTrue h =>
    cases decEq i.2 j.2 with
    | isFalse k =>
      rw [deltaNe k, zmul_zero, deltaNe (show i ≠ j from fun e => k (congrArg Prod.snd e))]
    | isTrue k =>
      have p : i = j := by
        cases i
        cases j
        cases h
        cases k
        rfl
      rw [p, deltaSelf, deltaSelf, deltaSelf, zmul_one]

def tensorIndex (I : Index A) (J : Index B) : Index (A × B) where
  xs := grid I.xs J.xs
  pick i f := by
    rw [gridSum]
    change sum I (fun x => sum J (fun y => delta i (x,y)*f (x,y))) = f i
    have row (x : A) : sum J (fun y => delta i (x,y)*f (x,y)) =
        delta i.1 x*f (x,i.2) := by
      have e (y : B) : delta i (x,y)*f (x,y) = delta i.1 x*(delta i.2 y*f (x,y)) := by
        rw [deltaProduct,zmul_assoc]
      rw [sumExt J e,mulSum,pick J i.2 (fun y => f (x,y))]
    rw [sumExt I row,pick I i.1 (fun x => f (x,i.2))]

theorem tensorLength (I : Index A) (J : Index B) :
    (tensorIndex I J).xs.length = I.xs.length * J.xs.length := gridLength _ _

theorem tensorSize (I : Index A) (J : Index B) :
    size (tensorIndex I J) = size I * size J := by
  unfold size
  rw [tensorLength]
  rfl

def tensor (X : A → A → Int) (Y : B → B → Int) (i j : A × B) := X i.1 j.1 * Y i.2 j.2

theorem tensorDot (I : Index A) (J : Index B) (X : A → A → Int) (Y : B → B → Int)
    (i j : A × B) : dot (tensorIndex I J) (tensor X Y i) (tensor X Y j) =
      dot I (X i.1) (X j.1) * dot J (Y i.2) (Y j.2) := by
  change sList (fun k => tensor X Y i k * tensor X Y j k) (grid I.xs J.xs) = _
  rw [gridSum]
  change sum I (fun x => sum J (fun y => X i.1 x * Y i.2 y * (X j.1 x * Y j.2 y))) = _
  rw [show dot I (X i.1) (X j.1) = sum I (fun x => X i.1 x * X j.1 x) from rfl,
      ← sumMul]
  apply sumExt
  intro x
  change _ = X i.1 x * X j.1 x * sum J (fun y => Y i.2 y * Y j.2 y)
  rw [← mulSum]
  exact sumExt J (fun _ => zmul_swap_pair _ _ _ _)

theorem kronecker (I : Index A) (J : Index B) (X : A → A → Int) (Y : B → B → Int)
    (hx : Hadamard I X) (hy : Hadamard J Y) :
    Hadamard (tensorIndex I J) (tensor X Y) := by
  refine ⟨fun _ _ => signMul (hx.1 _ _) (hy.1 _ _), ?_⟩
  intro i j
  rw [tensorDot, hx.2, hy.2, tensorSize, deltaProduct, zmul_swap_pair]

def binary : Index Bool where
  xs := [false,true]
  pick i f := by
    cases i
    · change 1*f false+(0*f true+0) = f false
      rw [zone_mul, zzero_mul, zadd_zero, zadd_zero]
    · change 0*f false+(1*f true+0) = f true
      rw [zzero_mul, zone_mul, zadd_zero, zzero_add]

def sylvester (i j : Bool) : Int := if i && j then -1 else 1

theorem sylvesterHadamard : Hadamard binary sylvester := by
  constructor
  · intro i j
    cases i <;> cases j
    · exact .inl rfl
    · exact .inl rfl
    · exact .inl rfl
    · exact .inr rfl
  · intro i j
    cases i <;> cases j <;> rfl

/-- H₂ ⊗ H^⊗d has order 2h^d. This is conditional only on the input H. -/
theorem lift (I : Index A) (X : A → A → Int) (h : Hadamard I X) (d : Nat) :
    ∃ (B : Type) (_ : DecidableEq B) (J : Index B) (Y : B → B → Int),
      J.xs.length = 2*I.xs.length^d ∧ Hadamard J Y := by
  induction d with
  | zero => exact ⟨Bool, inferInstance, binary, sylvester, rfl, sylvesterHadamard⟩
  | succ d ih =>
    obtain ⟨B, eq, J, Y, len, hy⟩ := ih
    letI : DecidableEq B := eq
    refine ⟨B × A, inferInstance, tensorIndex J I, tensor Y X, ?_, kronecker J I Y X hy h⟩
    rw [tensorLength, len, nat_pow_succ_af, nat_mul_assoc_af]

private theorem deltaSumNonneg (i : A) (xs : List A) :
    0 ≤ sList (fun k => delta i k * 1) xs := by
  induction xs with
  | nil => exact zle_refl _
  | cons j xs ih =>
    apply znonneg_add _ ih
    change 0 ≤ delta i j * 1
    rw [zmul_one]
    cases decEq i j with
    | isTrue e => rw [e, deltaSelf]; exact znonneg_ofNat _
    | isFalse e => rw [deltaNe e]; exact zle_refl _

theorem twoIndices (I : Index A) (large : 2 ≤ I.xs.length) : ∃ i j : A, i ≠ j := by
  cases e : I.xs with
  | nil =>
    rw [e] at large
    exact False.elim (Nat.not_succ_le_zero _ large)
  | cons i xs =>
    cases xs with
    | nil =>
      rw [e] at large
      exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ large))
    | cons j ys =>
      refine ⟨i,j,?_⟩
      intro eq
      have one := I.pick i (fun _ => 1)
      rw [e, ← eq, sList, sList, deltaSelf, zmul_one, ← zadd_assoc] at one
      have h := zle_add_left (deltaSumNonneg i ys) (1+1)
      rw [zadd_zero, one] at h
      exact znot_le_of_lt (show (1:Int) < 1+1 by decide) h

omit [DecidableEq A] in
theorem countPlus (f : A → Int) (h : ∀ i, UnitSign (f i)) (xs : List A) :
    ∃ n : Nat, Int.ofNat xs.length + sList f xs = Int.ofNat n + Int.ofNat n := by
  induction xs with
  | nil => exact ⟨0,rfl⟩
  | cons i xs ih =>
    obtain ⟨n,e⟩ := ih
    change ∃ n : Nat, Int.ofNat xs.length + 1 + (f i + sList f xs) = _
    rw [zadd_comm (f i), zadd_four_swap, e]
    cases h i with
    | inl p =>
      refine ⟨n+1,?_⟩
      rw [p,zadd_four_swap]
      rfl
    | inr p =>
      refine ⟨n,?_⟩
      rw [p,zadd_neg_self,zadd_zero]

/-- Two different orthogonal sign rows agree in exactly half their entries. -/
theorem evenOrder (I : Index A) (X : A → A → Int) (h : Hadamard I X)
    (large : 2 ≤ I.xs.length) : ∃ n : Nat, I.xs.length = 2*n := by
  obtain ⟨i,j,ne⟩ := twoIndices I large
  obtain ⟨n,e⟩ := countPlus (fun k => X i k*X j k)
    (fun k => signMul (h.1 i k) (h.1 j k)) I.xs
  change Int.ofNat I.xs.length + dot I (X i) (X j) = _ at e
  rw [h.2,deltaNe ne,zmul_zero,zadd_zero] at e
  refine ⟨n,?_⟩
  rw [nat_two_mul_af]
  exact Int.ofNat.inj e

end Bedrock.Frame
