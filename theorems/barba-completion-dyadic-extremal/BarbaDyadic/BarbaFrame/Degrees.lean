/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import BarbaDyadic.BarbaFrame.Finite

@[expose] public section

/- Weighted degrees of a symmetric loopless matrix.  An edge touches two
   stars, whose union has at most half the total directed weight. -/
namespace BarbaFrame
open CoreInit
variable {α : Type}

def mag (z : Int) : Int := Int.ofNat z.natAbs

theorem mag_nn (z : Int) : 0 ≤ mag z := znonneg_ofNat _

theorem mag_bounds (z : Int) : -mag z ≤ z ∧ z ≤ mag z := by
  have h : -mag z ≤ mag z := by
    apply zle_of_nonneg_diff
    rw [zsub_eq_add_neg, zneg_neg]
    exact znonneg_add (mag_nn _) (mag_nn _)
  cases z with
  | ofNat _ => exact ⟨h, zle_refl _⟩
  | negSucc _ => exact ⟨zle_refl _, h⟩

theorem mag_sq (z : Int) : mag z * mag z = z*z := by
  cases z <;> rfl

theorem signed_bounds (a b : Int) (h : Sign b) :
    -mag a ≤ a*b ∧ a*b ≤ mag a := by
  cases h with
  | inl e =>
    rw [e, zmul_one]
    exact mag_bounds a
  | inr e =>
    rw [e, zmul_neg, zmul_one]
    have k := zneg_le_neg (mag_bounds a).left
    rw [zneg_neg] at k
    exact ⟨zneg_le_neg (mag_bounds a).right, k⟩

theorem row_bounds (xs : List α) (f x : α → Int) (hx : ∀ i, i ∈ xs → Sign (x i)) :
    -sum xs (fun j => mag (f j)) ≤ dot xs f x ∧
      dot xs f x ≤ sum xs (fun j => mag (f j)) := by
  induction xs with
  | nil => exact ⟨zle_refl _, zle_refl _⟩
  | cons i xs ih =>
    have a := signed_bounds (f i) (x i) (hx i (.head _))
    have b := ih (fun j hj => hx j (.tail _ hj))
    rw [sum, zneg_add]
    exact ⟨zle_add_both a.left b.left, zle_add_both a.right b.right⟩

private theorem sq_of_bounds (u v : Int) (h : -v ≤ u ∧ u ≤ v) : u*u ≤ v*v := by
  have a := znonneg_diff_of_le h.left
  rw [zsub_eq_add_neg, zneg_neg, zadd_comm] at a
  have b := znonneg_mul a (znonneg_diff_of_le h.right)
  rw [zmul_sub, zadd_mul, zadd_mul, zmul_comm u v, zsub_eq_add_neg, zneg_add,
    zadd_assoc, ← zadd_assoc (v * u), zadd_neg_self, zzero_add] at b
  exact zle_of_nonneg_diff b

/- Simplicity lets us compare indices constructively, even without
   decidable equality on the ambient type. -/
private theorem compare_members {xs : List α} (hs : Simple xs) {i j : α}
    (hi : i ∈ xs) (hj : j ∈ xs) : i = j ∨ i ≠ j := by
  induction xs with
  | nil => cases hi
  | cons a xs ih =>
    cases hi with
    | head =>
      cases hj with
      | head => exact Or.inl rfl
      | tail _ h => exact Or.inr (fun e => hs.left (e.symm ▸ h))
    | tail _ h =>
      cases hj with
      | head => exact Or.inr (fun e => hs.left (e ▸ h))
      | tail _ k => exact ih hs.right h k

private theorem total_nn (xs : List α) (f : α → Int) (hf : ∀ k, 0 ≤ f k) :
    0 ≤ sum xs f := by
  induction xs with
  | nil => exact zle_refl _
  | cons i _ ih => exact znonneg_add (hf i) ih

private theorem one_le {xs : List α} {i : α} (hi : i ∈ xs) (f : α → Int)
    (hf : ∀ k, 0 ≤ f k) : f i ≤ sum xs f := by
  induction hi with
  | head xs =>
    rw [sum]
    have h := zle_add_left (total_nn xs f hf) (f i)
    rw [zadd_zero] at h
    exact h
  | tail a _ ih =>
    rw [sum]
    have e := zle_add_both (hf a) ih
    rw [zzero_add] at e
    exact e

private theorem two_le {xs : List α} {i j : α} (hi : i ∈ xs) (hj : j ∈ xs)
    (ne : i ≠ j) (f : α → Int) (hf : ∀ k, 0 ≤ f k) :
    f i + f j ≤ sum xs f := by
  induction xs with
  | nil => cases hi
  | cons a xs ih =>
    rw [sum]
    cases hi with
    | head =>
      cases hj with
      | head => exact False.elim (ne rfl)
      | tail _ h => exact zle_add_left (one_le h f hf) _
    | tail _ h =>
      cases hj with
      | head =>
        rw [zadd_comm (f i)]
        exact zle_add_left (one_le h f hf) _
      | tail _ k =>
        have e := zle_add_both (hf a) (ih h k)
        rw [zzero_add] at e
        exact e

/-- The two endpoint degrees count their common edge twice. -/
private theorem endpoints (xs : List α) (W : α → α → Int)
    (sym : ∀ i j, W i j = W j i) (diag : ∀ i, i ∈ xs → W i i = 0)
    (nn : ∀ i j, 0 ≤ W i j) {i j : α} (hi : i ∈ xs) (hj : j ∈ xs) (ne : i ≠ j) :
    2 * (sum xs (W i) + sum xs (W j)) ≤
      sum xs (fun k => sum xs (W k)) + 2 * W i j := by
  let d := fun k => sum xs (W k)
  let r := fun k => d k - (W i k + W j k)
  have hn : ∀ k, 0 ≤ r k := by
    intro k
    have b := two_le hi hj ne (W k) (nn k)
    rw [sym k i, sym k j] at b
    exact znonneg_diff_of_le b
  have split : ∀ k, d k = (W i k + W j k) + r k := by
    intro k
    unfold r
    rw [zsub_eq_add_neg, zadd_comm (d k), ← zadd_assoc, zadd_neg_self, zzero_add]
  have di := split i
  have dj := split j
  rw [diag i hi, zzero_add, sym j i] at di
  rw [diag j hj, zadd_zero] at dj
  have total : sum xs d = (d i + d j) + sum xs r :=
    (sum_congr xs (g := fun k => (W i k + W j k) + r k) (fun k _ => split k)).trans
      ((sum_add xs (fun k => W i k + W j k) r).trans
       (congrArg (· + sum xs r) (sum_add xs (W i) (W j))))
  have e : d i + d j = (r i + r j) + 2 * W i j := by
    rw [di, dj, zadd_four_swap, zadd_comm (W i j + W i j), ztwo_mul]
  change 2 * (d i + d j) ≤ sum xs d + 2 * W i j
  rw [total, ztwo_mul, zadd_assoc (d i + d j)]
  apply zle_add_left
  rw [e]
  exact zle_add_right (two_le hi hj ne r hn) _

private def grid (xs : List α) (f : α → α → Int) :=
  sum xs (fun i => sum xs (f i))

private theorem grid_linear (xs : List α) (a b : Int) (f g : α → α → Int) :
    grid xs (fun i j => a * f i j + b * g i j) = a * grid xs f + b * grid xs g := by
  unfold grid
  have row : ∀ i, sum xs (fun j => a * f i j + b * g i j) =
      a * sum xs (f i) + b * sum xs (g i) := by
    intro i
    rw [sum_add, mul_sum, mul_sum]
  rw [sum_congr xs (g := fun i => a * sum xs (f i) + b * sum xs (g i))
    (fun i _ => row i), sum_add, mul_sum, mul_sum]

/-- Sum the two-star inequality with the edge magnitudes as weights.
    Each of the two endpoint contributions gives the same sum of squares. -/
private theorem degree_squares (xs : List α) (hs : Simple xs) (W : α → α → Int)
    (sym : ∀ i j, W i j = W j i) (diag : ∀ i, i ∈ xs → W i i = 0)
    (nn : ∀ i j, 0 ≤ W i j) :
    4 * sum xs (fun i => sum xs (W i) * sum xs (W i)) ≤
      grid xs W * grid xs W + 2 * grid xs (fun i j => W i j * W i j) := by
  let d := fun i => sum xs (W i)
  let f := fun i j => W i j * d i
  let g := fun i j => f j i
  let w2 := fun i j => W i j * W i j
  have step : grid xs (fun i j => 2 * f i j + 2 * g i j) ≤
      grid xs (fun i j => grid xs W * W i j + 2 * w2 i j) := by
    apply sum_le
    intro i hi
    apply sum_le
    intro j hj
    change 2 * (W i j * d i) + 2 * (W j i * d j) ≤
      grid xs W * W i j + 2 * (W i j * W i j)
    cases compare_members hs hi hj with
    | inl eq =>
      subst j
      rw [diag i hi, zzero_mul, zmul_zero, zmul_zero]
      exact zle_refl _
    | inr ne =>
      have h := zle_mul_nonneg_right (nn i j) (endpoints xs W sym diag nn hi hj ne)
      rw [zadd_mul (sum xs _), zmul_assoc, zadd_mul, zmul_add, zmul_assoc 2 (W i j)] at h
      rw [sym j i, zmul_comm (W i j) (d i), zmul_comm (W i j) (d j)]
      exact h
  have hf : grid xs f = sum xs (fun i => d i * d i) :=
    sum_congr xs (fun i _ => sum_mul xs (W i) (d i))
  have hg : grid xs f = grid xs g := sum_swap xs xs f
  rw [grid_linear xs 2 2 f g, grid_linear xs (grid xs W) 2 W w2, ← hg, hf,
    ← zadd_mul] at step
  exact step

/-- For any sign vector, the energy of a symmetric loopless residual is
    bounded by its total absolute weight and its squared Frobenius norm. -/
theorem degree_bound (xs : List α) (hs : Simple xs) (R : α → α → Int)
    (sym : ∀ i j, R i j = R j i) (diag : ∀ i, i ∈ xs → R i i = 0)
    (x : α → Int) (hx : ∀ i, i ∈ xs → Sign (x i)) :
    4 * sum xs (fun i => dot xs (R i) x * dot xs (R i) x) ≤
      (sum xs (fun i => sum xs (fun j => mag (R i j)))) *
      (sum xs (fun i => sum xs (fun j => mag (R i j)))) +
      2 * sum xs (fun i => dot xs (R i) (R i)) := by
  let W := fun i j => mag (R i j)
  have bound := degree_squares xs hs W (fun i j => congrArg mag (sym i j))
    (fun i hi => congrArg mag (diag i hi)) (fun _ _ => mag_nn _)
  have squares : grid xs (fun i j => W i j * W i j) = sum xs (fun i => dot xs (R i) (R i)) :=
    sum_congr xs (fun i _ => sum_congr xs (fun j _ => mag_sq (R i j)))
  rw [squares] at bound
  exact zle_trans (zle_mul_nonneg_left (znonneg_ofNat 4)
    (sum_le xs (fun i _ => sq_of_bounds _ _ (row_bounds xs (R i) x hx)))) bound

end BarbaFrame

end
