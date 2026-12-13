import BedrockTheorems.Arithmetic

namespace Bedrock.Frame
open CoreInit
set_option genInjectivity false
set_option genSizeOf false

variable {A B : Type}

def sList (f : A → Int) : List A → Int
  | [] => 0
  | i::xs => f i + sList f xs

def delta [DecidableEq A] (i j : A) : Int := if i = j then 1 else 0

structure Index (A : Type) [DecidableEq A] where
  xs : List A
  pick : ∀ (i : A) (f : A → Int), sList (fun j => delta i j * f j) xs = f i

def UnitSign (x : Int) := x = 1 ∨ x = -1
def mag (x : Int) : Int := if x < 0 then -x else x

variable [DecidableEq A] [DecidableEq B]
def size (I : Index A) : Int := Int.ofNat I.xs.length
def sum (I : Index A) (f : A → Int) := sList f I.xs
def dot (I : Index A) (f g : A → Int) := sum I (fun i => f i * g i)
def trans (X : A → B → Int) (j : B) (i : A) := X i j
def defect (J : Index B) (X : A → B → Int) (i k : A) :=
  dot J (X i) (X k) - size J * delta i k

def Admissible (J : Index B) (X : A → B → Int) :=
  (∀ i j, UnitSign (X i j)) ∧
  ∀ i k, i ≠ k → mag (dot J (X i) (X k)) ≤ 2

def residual (I : Index A) (J : Index B) (X : A → B → Int) (v : B → Int) (j l : B) :=
  dot I (trans X j) (trans X l) - size J * delta j l - v j * v l

theorem sumExt (I : Index A) {f g : A → Int} (h : ∀ i, f i = g i) :
    sum I f = sum I g := by
  unfold sum
  induction I.xs with
  | nil => rfl
  | cons i xs ih => rw [sList,sList,h i,ih]

theorem sumLe (I : Index A) {f g : A → Int} (h : ∀ i, f i ≤ g i) :
    sum I f ≤ sum I g := by
  unfold sum
  induction I.xs with
  | nil => exact zle_refl _
  | cons i xs ih => exact zle_add_both (h i) ih

theorem sumAdd (I : Index A) (f g : A → Int) :
    sum I (fun i => f i + g i) = sum I f + sum I g := by
  unfold sum
  induction I.xs with
  | nil => rfl
  | cons i xs ih => rw [sList,sList,sList,ih,zadd_four_swap]

theorem sumSub (I : Index A) (f g : A → Int) :
    sum I (fun i => f i - g i) = sum I f - sum I g := by
  unfold sum
  induction I.xs with
  | nil => rfl
  | cons i xs ih =>
    rw [sList,sList,sList,ih,zsub_eq_add_neg,zsub_eq_add_neg,zsub_eq_add_neg,zneg_add,zadd_four_swap]

theorem sumMul (I : Index A) (a : Int) (f : A → Int) :
    sum I (fun i => f i * a) = sum I f * a := by
  unfold sum
  induction I.xs with
  | nil => exact (zzero_mul _).symm
  | cons i xs ih => rw [sList,sList,ih,zadd_mul]

theorem mulSum (I : Index A) (a : Int) (f : A → Int) :
    sum I (fun i => a * f i) = a * sum I f := by
  rw [sumExt I (fun i => zmul_comm a (f i)),sumMul,zmul_comm]

theorem sumConst (I : Index A) (a : Int) : sum I (fun _ => a) = size I * a := by
  unfold sum size
  induction I.xs with
  | nil => exact (zzero_mul _).symm
  | cons i xs ih =>
    change a + _ = (Int.ofNat xs.length + 1)*a
    rw [ih,zadd_mul,zone_mul,zadd_comm]

theorem sumZero (I : Index A) : sum I (fun _ => 0) = 0 := by rw [sumConst,zmul_zero]

theorem sumNonneg (I : Index A) {f : A → Int} (h : ∀ i, 0 ≤ f i) : 0 ≤ sum I f :=
  (sumZero I) ▸ sumLe I h

theorem sumSwap (I : Index A) (J : Index B) (f : A → B → Int) :
    sum I (fun i => sum J (f i)) = sum J (fun j => sum I (fun i => f i j)) := by
  suffices ∀ xs : List A, sList (fun i => sum J (f i)) xs =
      sum J (fun j => sList (fun i => f i j) xs) from this _
  intro xs
  induction xs with
  | nil => exact (sumZero J).symm
  | cons i xs ih =>
    change sum J (f i) + _ = sum J (fun j => f i j + sList (fun k => f k j) xs)
    rw [ih,sumAdd]

theorem pick (I : Index A) (i : A) (f : A → Int) :
    sum I (fun j => delta i j * f j) = f i := I.pick i f

theorem deltaSelf (i : A) : delta i i = 1 := ite_eq_left rfl
theorem deltaNe {i j : A} (h : i ≠ j) : delta i j = 0 := ite_eq_right h

theorem deltaSym (i j : A) : delta i j = delta j i := by
  cases decEq i j with
  | isTrue e => rw [e]
  | isFalse e => rw [deltaNe e,deltaNe (Ne.symm e)]

theorem signMul {a b : Int} (ha : UnitSign a) (hb : UnitSign b) : UnitSign (a*b) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact .inl rfl
  · exact .inr rfl
  · exact .inr rfl
  · exact .inl rfl

theorem signSq {a : Int} (ha : UnitSign a) : a*a = 1 := by rcases ha with rfl|rfl <;> rfl

theorem dotSym (I : Index A) (f g : A → Int) : dot I f g = dot I g f :=
  sumExt I (fun i => zmul_comm (f i) (g i))

theorem dotSelf (I : Index A) (f : A → Int) (h : ∀ i, UnitSign (f i)) : dot I f f = size I := by
  unfold dot
  rw [sumExt I (fun i => signSq (h i)),sumConst,zmul_one]

theorem dichotomy (x : Int) : x < 0 ∨ 0 ≤ x := by
  cases x with
  | ofNat n => exact .inr (znonneg_ofNat _)
  | negSucc n => exact .inl (zlt_intro (k := n) (by
      change 0 - (D 0 (n+1) + D 1 0) = _
      rw [d_add,zzero_sub,d_neg,d_succ_succ,d_pos]))

theorem magCases (x : Int) :
    (mag x = x ∧ 0 ≤ x) ∨ (mag x = -x ∧ x < 0) := by
  cases dichotomy x with
  | inl h => exact .inr ⟨ite_eq_left h,h⟩
  | inr h => exact .inl ⟨ite_eq_right (fun hl => znot_le_of_lt hl h),h⟩

theorem magPos (x : Int) : 0 ≤ mag x := by
  rcases magCases x with ⟨e,h⟩|⟨e,h⟩
  · rw [e]; exact h
  · rw [e]; exact zneg_le_neg (zle_of_lt h)

theorem magSq (x : Int) : mag x * mag x = x*x := by
  rcases magCases x with ⟨e,_⟩|⟨e,_⟩
  · rw [e]
  · rw [e,zneg_mul_neg]

theorem leMag (x : Int) : x ≤ mag x := by
  rcases magCases x with ⟨e,_⟩|⟨_,h⟩
  · rw [e]; exact zle_refl _
  · exact zle_trans (zle_of_lt h) (magPos x)

theorem negLeMag (x : Int) : -x ≤ mag x := by
  rcases magCases x with ⟨_,h⟩|⟨e,_⟩
  · exact zle_trans (zneg_le_neg h) (magPos x)
  · rw [e]; exact zle_refl _

theorem magLe {x y : Int} (h : x ≤ y) (k : -x ≤ y) : mag x ≤ y := by
  rcases magCases x with ⟨e,_⟩|⟨e,_⟩
  · rw [e]; exact h
  · rw [e]; exact k

end Bedrock.Frame
