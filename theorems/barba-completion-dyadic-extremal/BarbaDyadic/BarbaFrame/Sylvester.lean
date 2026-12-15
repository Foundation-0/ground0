/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import BarbaDyadic.BarbaFrame.Finite

@[expose] public section

/- Sylvester doubling. The recursive invariant is full row orthogonality,
   so both halves may be doubled again at the next stage. -/
namespace BarbaFrame
open CoreInit

variable {α : Type}

private def twins : List α → List (α × Bool)
  | [] => []
  | x :: xs => (x,true) :: (x,false) :: twins xs

private theorem twinsLength (xs : List α) : (twins xs).length = xs.length * 2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (twins xs).length + 2 = (xs.length + 1) * 2
    rw [ih, nat_succ_mul]

private theorem twinOrigin {xs : List α} {p : α × Bool} (h : p ∈ twins xs) : p.1 ∈ xs := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    cases h with
    | head => exact .head _
    | tail _ h' =>
      cases h' with
      | head => exact .head _
      | tail _ h'' => exact .tail _ (ih h'')

private theorem simpleTwins {xs : List α} (hs : Simple xs) : Simple (twins xs) := by
  induction xs with
  | nil => exact True.intro
  | cons x xs ih =>
    refine ⟨?_, fun h => hs.left (twinOrigin h), ih hs.right⟩
    intro h
    cases h with
    | tail _ h' => exact hs.left (twinOrigin h')

private def kernel (i j : Bool) : Int :=
  cond i (cond j (-1) 1) 1

private theorem kernelSign (i j : Bool) : Sign (kernel i j) := by
  cases i <;> cases j
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private def liftRow (i : Bool) (f : α → Int) (z : α × Bool) : Int :=
  kernel i z.2 * f z.1

private theorem liftedDot (xs : List α) (i j : Bool) (f g : α → Int) :
    dot (twins xs) (liftRow i f) (liftRow j g) =
    (kernel i true * kernel j true + kernel i false * kernel j false) * dot xs f g := by
  induction xs with
  | nil => exact (zmul_zero _).symm
  | cons x xs ih =>
    change (kernel i true * f x) * (kernel j true * g x) +
      ((kernel i false * f x) * (kernel j false * g x) +
        dot (twins xs) (liftRow i f) (liftRow j g)) =
      (kernel i true * kernel j true + kernel i false * kernel j false) *
        (f x * g x + dot xs f g)
    rw [ih, zmul_swap_pair (kernel i true), zmul_swap_pair (kernel i false),
      ← zadd_assoc, ← zadd_mul, zmul_add]

private def HasHadamard (n : Nat) : Prop :=
  ∃ (α : Type) (xs : List α) (X : α → α → Int) (_ : DecidableEq α),
    xs.length = n ∧ Simple xs ∧ Signed xs xs X ∧
    ∀ x, x ∈ xs → ∀ y, y ∈ xs → x ≠ y → dot xs (X x) (X y) = 0

private theorem doubleHadamard {n : Nat} (h : HasHadamard n) : HasHadamard (n * 2) := by
  obtain ⟨α, xs, X, de, size, hs, signs, orth⟩ := h
  letI : DecidableEq α := de
  let Y (p : α × Bool) := liftRow p.2 (X p.1)
  refine ⟨α × Bool, twins xs, Y, inferInstance, ?_, simpleTwins hs, ?_, ?_⟩
  · rw [twinsLength, size]
  · intro p hp q hq
    exact sign_mul (kernelSign p.2 q.2) (signs _ (twinOrigin hp) _ (twinOrigin hq))
  · intro p hp q hq ne
    obtain ⟨x,i⟩ := p
    obtain ⟨y,j⟩ := q
    change dot (twins xs) (liftRow i (X x)) (liftRow j (X y)) = 0
    rw [liftedDot]
    cases de x y with
    | isFalse hn =>
      rw [orth x (twinOrigin hp) y (twinOrigin hq) hn, zmul_zero]
    | isTrue he =>
      subst y
      have hzero : kernel i true * kernel j true + kernel i false * kernel j false = 0 := by
        cases i <;> cases j
        · exact False.elim (ne rfl)
        · rfl
        · rfl
        · exact False.elim (ne rfl)
      rw [hzero, zzero_mul]

private theorem powerHadamard (k : Nat) : HasHadamard (2^k) := by
  induction k with
  | zero =>
    refine ⟨Unit, [()], fun _ _ => 1, inferInstance, rfl, ⟨(fun h => nomatch h), True.intro⟩,
      fun _ _ _ _ => Or.inl rfl, ?_⟩
    intro x _ y _ ne
    exact False.elim (ne rfl)
  | succ k ih => exact doubleHadamard ih

/-- In every power-of-two dimension the Sylvester rows form a sign packing. -/
theorem sylvester (k : Nat) : Realizes (2^k) (2^k) := by
  obtain ⟨α, xs, X, de, size, hs, signs, orth⟩ := powerHadamard k
  refine ⟨α, α, xs, xs, X, de, de, size, size, hs, hs, signs, ?_⟩
  intro x hx y hy ne
  rw [orth x hx y hy ne]
  exact znonneg_ofNat 4

end BarbaFrame

end
