import BedrockTheorems.Sums

/-! Restricting to any smaller row count preserves the pairwise constraints.
The selection identity for an index rules out repeated rows in its enumeration. -/

namespace Bedrock.Frame
open CoreInit

variable {A B : Type} [DecidableEq A] [DecidableEq B]

theorem optionPickNone (xs : List A) (f : Option A → Int) :
    sList (fun j => delta none j * f j) (xs.map some) = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons, sList, deltaNe (show (none : Option A) ≠ some a from fun e => nomatch e),
        zzero_mul, zzero_add, ih]

theorem optionPickSome (xs : List A) (a : A) (f : Option A → Int) :
    sList (fun j => delta (some a) j * f j) (xs.map some) =
    sList (fun j => delta a j * f (some j)) xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [List.map_cons, sList, sList, ih]
    cases decEq a b with
    | isTrue e => rw [e, deltaSelf, deltaSelf]
    | isFalse e => rw [deltaNe e, deltaNe (show some a ≠ some b from fun p => e (Option.some.inj p))]

def augmentIndex (I : Index A) : Index (Option A) where
  xs := none :: I.xs.map some
  pick := by
    intro i f
    cases i with
    | none => rw [sList, deltaSelf, zone_mul, optionPickNone, zadd_zero]
    | some a =>
      rw [sList, deltaNe (show some a ≠ none from fun e => nomatch e),
          zzero_mul, zzero_add, optionPickSome, I.pick a (fun i => f (some i))]

theorem augmentedLength (I : Index A) :
    (augmentIndex I).xs.length = I.xs.length + 1 := by
  have e (xs : List A) : (xs.map some).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons i xs ih => exact congrArg Nat.succ ih
  exact congrArg Nat.succ (e I.xs)

theorem deltaNonneg (i j : A) : 0 ≤ delta i j := by
  cases decEq i j with
  | isTrue e =>
    rw [e,deltaSelf]
    exact znonneg_ofNat 1
  | isFalse h =>
    rw [deltaNe h]
    exact zle_refl _

theorem countNonneg (a : A) (xs : List A) : 0 ≤ sList (delta a) xs := by
  induction xs with
  | nil => exact zle_refl _
  | cons b xs ih => exact znonneg_add (deltaNonneg a b) ih

theorem countTail (a b : A) (xs : List A) :
    sList (delta a) xs ≤ sList (delta a) (b::xs) := by
  have h := zle_add_right (deltaNonneg a b) (sList (delta a) xs)
  rw [zzero_add] at h
  exact h

theorem countMem {a : A} {xs : List A} (h : a ∈ xs) : 1 ≤ sList (delta a) xs := by
  induction h with
  | head xs =>
    rw [sList, deltaSelf]
    have e := zle_add_left (countNonneg a xs) 1
    rw [zadd_zero] at e
    exact e
  | tail b _ ih => exact zle_trans ih (countTail a b _)

theorem noRepeat {a : A} {xs : List A} (h : sList (delta a) (a :: xs) ≤ 1) : a ∉ xs := by
  intro mem
  rw [sList,deltaSelf] at h
  exact znot_le_of_lt (show (1:Int) < 1+1 by decide) (zle_trans (zle_add_left (countMem mem) 1) h)

def addFirst (a : A) (f : B → A) : Option B → A
  | none => a
  | some b => f b

/-- Select m different indices along a prefix. -/
theorem prefixInjection {m : Nat} (xs : List A) (le : m ≤ xs.length)
    (unique : ∀ i, sList (delta i) xs ≤ 1) :
    ∃ (C : Type) (_ : DecidableEq C) (K : Index C) (f : C → A),
      K.xs.length = m ∧ (∀ i j, f i = f j → i = j) ∧ (∀ i, f i ∈ xs) := by
  induction m generalizing xs with
  | zero =>
    let d : DecidableEq Empty := fun i => nomatch i
    let K : Index Empty := ⟨[],fun i => nomatch i⟩
    exact ⟨Empty,d,K,Empty.elim,rfl,(fun i => nomatch i),(fun i => nomatch i)⟩
  | succ m ih =>
    cases xs with
    | nil => exact False.elim (Nat.not_succ_le_zero m le)
    | cons a xs =>
      obtain ⟨C,d,K,f,len,inj,mem⟩ := ih xs (Nat.le_of_succ_le_succ le)
        (fun i => zle_trans (countTail i a xs) (unique i))
      have fresh : ∀ i, a ≠ f i := fun i e => noRepeat (unique a) (e.symm ▸ mem i)
      refine ⟨Option C, inferInstance, augmentIndex K, addFirst a f,
        (augmentedLength K).trans (congrArg Nat.succ len), ?_, ?_⟩
      · intro i j h
        cases i with
        | none =>
          cases j with
          | none => rfl
          | some j => exact False.elim (fresh j h)
        | some i =>
          cases j with
          | none => exact False.elim (fresh i h.symm)
          | some j => exact congrArg some (inj i j h)
      · intro i
        cases i with
        | none => exact List.Mem.head _
        | some i => exact List.Mem.tail _ (mem i)

theorem restrict {m : Nat} (I : Index A) (J : Index B) (X : A → B → Int)
    (h : Admissible J X) (le : m ≤ I.xs.length) :
    ∃ (C : Type) (_ : DecidableEq C) (K : Index C) (Y : C → B → Int),
      K.xs.length = m ∧ Admissible J Y := by
  have unique (i : A) : sList (delta i) I.xs ≤ 1 := by
    change sum I (delta i) ≤ 1
    rw [← sumExt I (fun j => zmul_one (delta i j)), pick I i (fun _ => 1)]
    exact zle_refl _
  obtain ⟨C,d,K,f,len,inj,_⟩ := prefixInjection I.xs le unique
  exact ⟨C,d,K,fun i => X (f i),len,fun i => h.1 (f i),
    fun i j ne => h.2 _ _ (fun e => ne (inj i j e))⟩

end Bedrock.Frame
