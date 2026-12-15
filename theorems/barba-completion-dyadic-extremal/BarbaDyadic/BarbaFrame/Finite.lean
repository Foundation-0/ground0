/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import BarbaDyadic.CoreInit.IntDiffRing

@[expose] public section

/- Finite operators on explicit enumerations. No function extensionality,
   quotients or global decidable equality. -/
namespace BarbaFrame
open CoreInit

variable {α β : Type}

def card (xs : List α) : Int := Int.ofNat xs.length

def sum : List α → (α → Int) → Int
  | [], _ => 0
  | x :: xs, f => f x + sum xs f

def dot (xs : List α) (f g : α → Int) := sum xs (fun x => f x * g x)

def Simple : List α → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ Simple xs

def Sign (z : Int) := z = 1 ∨ z = -1

def Signed (rs : List α) (cs : List β) (X : α → β → Int) :=
  ∀ i, i ∈ rs → ∀ j, j ∈ cs → Sign (X i j)

def Packed (rs : List α) (cs : List β) (X : α → β → Int) :=
  ∀ i, i ∈ rs → ∀ k, k ∈ rs → i ≠ k →
    dot cs (X i) (X k) * dot cs (X i) (X k) ≤ 4

/-- The indices are positions. The packing condition itself excludes equal
    or opposite rows as soon as the dimension exceeds two. -/
def Realizes (n m : Nat) : Prop :=
  ∃ (α β : Type) (rs : List α) (cs : List β) (X : α → β → Int) (_ : DecidableEq α) (_ : DecidableEq β),
    cs.length = n ∧ rs.length = m ∧ Simple rs ∧ Simple cs ∧
    Signed rs cs X ∧ Packed rs cs X

def Sharp (n m : Nat) := Realizes n m ∧ ∀ l, Realizes n l → l ≤ m

theorem sign_mul {a b : Int} (ha : Sign a) (hb : Sign b) : Sign (a*b) := by
  cases ha <;> cases hb <;> subst a <;> subst b
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem sign_sq {a : Int} (h : Sign a) : a*a = 1 := by
  cases h <;> subst a <;> rfl

theorem card_cons (x : α) (xs : List α) : card (x::xs) = card xs + 1 := rfl

theorem sum_congr (xs : List α) {f g : α → Int}
    (h : ∀ x, x ∈ xs → f x = g x) : sum xs f = sum xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact CoreInit.congrArg2 (· + ·) (h x (.head _))
      (ih (fun y hy => h y (.tail _ hy)))

theorem sum_le (xs : List α) {f g : α → Int}
    (h : ∀ x, x ∈ xs → f x ≤ g x) : sum xs f ≤ sum xs g := by
  induction xs with
  | nil => exact zle_refl _
  | cons x xs ih =>
    exact zle_add_both (h x (.head _)) (ih (fun y hy => h y (.tail _ hy)))

theorem sum_const (xs : List α) (c : Int) : sum xs (fun _ => c) = card xs * c := by
  induction xs with
  | nil => exact (zzero_mul c).symm
  | cons x xs ih =>
    rw [sum, ih, card_cons, zadd_mul, zone_mul, zadd_comm]

theorem sum_add (xs : List α) (f g : α → Int) :
    sum xs (fun i => f i + g i) = sum xs f + sum xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [sum, ih, sum, sum, zadd_four_swap]

theorem sum_mul (xs : List α) (f : α → Int) (a : Int) :
    sum xs (fun i => f i * a) = sum xs f * a := by
  induction xs with
  | nil => exact (zzero_mul a).symm
  | cons x xs ih => rw [sum, ih, sum, zadd_mul]

theorem mul_sum (xs : List α) (a : Int) (f : α → Int) :
    sum xs (fun i => a * f i) = a * sum xs f := by
  induction xs with
  | nil => exact (zmul_zero a).symm
  | cons x xs ih => rw [sum, ih, sum, zmul_add]

theorem sum_swap (xs : List α) (ys : List β) (f : α → β → Int) :
    sum xs (fun x => sum ys (f x)) = sum ys (fun y => sum xs (fun x => f x y)) := by
  induction xs with
  | nil => exact ((sum_const ys 0).trans (zmul_zero _)).symm
  | cons x xs ih =>
    rw [sum, ih]
    exact (sum_add ys (f x) (fun y => sum xs (fun i => f i y))).symm

theorem dot_self (xs : List α) (f : α → Int) (h : ∀ i, i ∈ xs → Sign (f i)) :
    dot xs f f = card xs := by
  exact (sum_congr xs (g := fun _ => 1) (fun i hi => sign_sq (h i hi))).trans
    ((sum_const xs 1).trans (zmul_one _))

theorem dot_sym (xs : List α) (f g : α → Int) : dot xs f g = dot xs g f :=
  sum_congr xs (fun _ _ => zmul_comm _ _)

/-- Add a fixed diagonal correction once per row. -/
theorem sum_diag (xs : List α) (hs : Simple xs) (x : α) (hx : x ∈ xs)
    (f g : α → Int) (d : Int) (hd : f x = g x + d)
    (h : ∀ y, y ∈ xs → x ≠ y → f y = g y) :
    sum xs f = sum xs g + d := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    cases hx with
    | head =>
      have ht := sum_congr ys (f := f) (g := g) (fun w hw =>
        h w (.tail _ hw) (fun e => hs.left (e.symm ▸ hw)))
      rw [sum, hd, ht, sum, zadd_assoc, zadd_comm d, zadd_assoc]
    | tail _ ht =>
      have hy := h y (.head _) (fun e => hs.left (e ▸ ht))
      rw [sum, hy, ih hs.right ht (fun w hw => h w (.tail _ hw)), sum, zadd_assoc]

theorem single (xs : List α) (hs : Simple xs) (x : α) (hx : x ∈ xs)
    (f : α → Int) (h : ∀ y, y ∈ xs → x ≠ y → f y = 0) :
    sum xs f = f x := by
  have he := sum_diag xs hs x hx f (fun _ => 0) (f x) (zzero_add _).symm h
  rw [he, sum_const, zmul_zero, zzero_add]

theorem shorter (xs : List α) (hs : Simple xs) (k : Nat) (hk : k ≤ xs.length) :
    ∃ ys : List α, ys.length = k ∧ Simple ys ∧ ∀ x, x ∈ ys → x ∈ xs := by
  induction xs generalizing k with
  | nil =>
    have e : k = 0 := Nat.le_antisymm hk (Nat.zero_le _)
    exact ⟨[], e.symm, hs, fun _ h => h⟩
  | cons x xs ih =>
    cases k with
    | zero => exact ⟨[], rfl, True.intro, fun _ h => nomatch h⟩
    | succ k =>
      obtain ⟨ys, he, hy, sub⟩ := ih hs.right k (Nat.le_of_succ_le_succ hk)
      refine ⟨x::ys, congrArg Nat.succ he, ⟨fun h => hs.left (sub _ h), hy⟩, ?_⟩
      intro z hz
      cases hz with
      | head => exact .head _
      | tail _ ht => exact .tail _ (sub _ ht)

end BarbaFrame

end
