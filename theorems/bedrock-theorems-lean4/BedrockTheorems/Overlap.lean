import BedrockTheorems.Sums

/-!
# Overlap of weighted rows

For a symmetric matrix with zero diagonal, two rows together with the
corresponding columns count their common edge twice in each direction.
This gives a sharp bound on the sum of squared row masses.
-/

namespace Bedrock.Frame

open CoreInit
variable {A : Type} [DecidableEq A]

def mass (I : Index A) (R : A → A → Int) (i : A) := sum I (fun j => mag (R i j))
def squares (I : Index A) (f : A → Int) := sum I (fun i => f i * f i)
def energy (I : Index A) (R : A → A → Int) := sum I (fun i => squares I (R i))

theorem magNeg (x : Int) : mag (-x) = mag x := by
  apply zle_antisymm
  · exact magLe (negLeMag x) (by rw [zneg_neg]; exact leMag x)
  · exact magLe (by have h := negLeMag (-x); rw [zneg_neg] at h; exact h) (leMag _)

theorem magNonneg {x : Int} (h : 0 ≤ x) : mag x = x :=
  ite_eq_right (fun e => znot_le_of_lt e h)

theorem magMul (x y : Int) : mag (x*y) = mag x * mag y := by
  have h := magNonneg (znonneg_mul (magPos x) (magPos y))
  apply Eq.trans _ h
  rcases magCases x with ⟨e,_⟩|⟨e,_⟩ <;> rcases magCases y with ⟨f,_⟩|⟨f,_⟩ <;> rw [e,f]
  · rw [zmul_neg,magNeg]
  · rw [zneg_mul,magNeg]
  · rw [zneg_mul_neg]

theorem magAdd (x y : Int) : mag (x+y) ≤ mag x + mag y := by
  apply magLe (zle_add_both (leMag x) (leMag y))
  rw [zneg_add]
  exact zle_add_both (negLeMag x) (negLeMag y)

theorem magSum (I : Index A) (f : A → Int) : mag (sum I f) ≤ sum I (fun i => mag (f i)) := by
  unfold sum
  induction I.xs with
  | nil => exact zle_refl _
  | cons i l ih => exact zle_trans (magAdd (f i) (sList f l)) (zle_add_left ih _)

theorem magUnit {x : Int} (h : UnitSign x) : mag x = 1 := by rcases h with rfl|rfl <;> rfl

theorem weightedBound (I : Index A) (R : A → A → Int) (u : A → Int)
    (sign : ∀ i, UnitSign (u i)) :
    squares I (fun i => dot I (R i) u) ≤ squares I (mass I R) := by
  apply sumLe
  intro i
  have bound : mag (dot I (R i) u) ≤ mass I R i := by
    apply zle_trans (magSum I (fun j => R i j * u j))
    apply sumLe
    intro j
    rw [magMul, magUnit (sign j), zmul_one]
    exact zle_refl _
  rw [← magSq]
  exact zle_trans (zle_mul_nonneg_right (magPos _) bound)
    (zle_mul_nonneg_left (zle_trans (magPos _) bound) bound)

theorem pairLe (I : Index A) (f : A → Int) (nn : ∀ k, 0 ≤ f k) (i j : A) (h : i ≠ j) :
    f i + f j ≤ sum I f := by
  have e : f i + f j = sum I (fun k => delta i k * f k + delta j k * f k) := by
    rw [sumAdd, pick, pick]
  rw [e]
  apply sumLe
  intro k
  cases decEq i k with
  | isTrue hi =>
    rw [← hi, deltaSelf, deltaNe (Ne.symm h), zone_mul, zzero_mul, zadd_zero]
    exact zle_refl _
  | isFalse hi =>
    rw [deltaNe hi, zzero_mul, zzero_add]
    cases decEq j k with
    | isTrue hj => rw [← hj, deltaSelf, zone_mul]; exact zle_refl _
    | isFalse hj => rw [deltaNe hj, zzero_mul]; exact nn _

private theorem regroupBound (a b c t : Int) (h : (a-c)+(b-c) ≤ t-(a+b)) :
    2*(a+b) ≤ t+2*c := by
  have e := zle_add_right h ((a+b)+2*c)
  have p : (a-c)+(b-c)+((a+b)+2*c) = 2*(a+b) :=
    by
      rw [zsub_eq_add_neg, zsub_eq_add_neg, zadd_four_swap a (-c) b (-c),
          ← zneg_add, ztwo_mul c, zadd_four_swap, zneg_add_self, zadd_zero, ztwo_mul]
  have q : t-(a+b)+((a+b)+2*c) = t+2*c := by
    rw [zsub_eq_add_neg, zadd_assoc, ← zadd_assoc (-(a+b)), zneg_add_self, zzero_add]
  rw [p,q] at e
  exact e

/-- Before weighting by the common edge, each pair of distinct rows carries
at most half the total mass plus the mass of the edge that joins them. -/
theorem rowOverlap (I : Index A) (R : A → A → Int)
    (sym : ∀ i j, R i j = R j i) (diag : ∀ i, R i i = 0) (i j : A) (ne : i ≠ j) :
    2*(mass I R i + mass I R j) ≤ sum I (mass I R) + 2*mag (R i j) := by
  have left : ∀ k, 0 ≤ mass I R k - (mag (R i k)+mag (R j k)) := by
    intro k
    rw [sym i k, sym j k]
    exact znonneg_diff_of_le (pairLe I (fun r => mag (R k r)) (fun _ => magPos _) i j ne)
  have e := pairLe I (fun k => mass I R k - (mag (R i k)+mag (R j k))) left i j ne
  rw [sumSub, sumAdd, diag i, diag j, sym j i] at e
  have z : mag 0 = 0 := rfl
  rw [z, zzero_add, zadd_zero] at e
  exact regroupBound _ _ _ _ e

private theorem weightEdge (I : Index A) (R : A → A → Int)
    (sym : ∀ i j, R i j = R j i) (diag : ∀ i, R i i = 0) (i j : A) :
    2*(mag (R i j)*mass I R i + mag (R i j)*mass I R j) ≤
    mag (R i j)*sum I (mass I R) + 2*(R i j*R i j) := by
  cases decEq i j with
  | isTrue e =>
    rw [e, diag, show mag 0 = 0 from rfl, zzero_mul, zzero_mul, zzero_mul, zadd_zero,
        zmul_zero, zadd_zero]
    exact zle_refl _
  | isFalse e =>
    have h := zle_mul_nonneg_left (magPos (R i j)) (rowOverlap I R sym diag i j e)
    rw [zmul_add (mag (R i j)) (sum I (mass I R)), ← zmul_assoc (mag (R i j)) 2,
        zmul_comm (mag (R i j)) 2, zmul_assoc, zmul_add, ← zmul_assoc (mag (R i j)) 2,
        zmul_comm (mag (R i j)) 2, zmul_assoc 2, magSq] at h
    exact h

private theorem weightedLeft (I : Index A) (R : A → A → Int)
    (sym : ∀ i j, R i j = R j i) :
    sum I (fun i => sum I (fun j =>
      2*(mag (R i j)*mass I R i + mag (R i j)*mass I R j))) = 4*squares I (mass I R) := by
  let d := mass I R
  let f := fun i j => mag (R i j)*d i
  have row (i : A) : sum I (f i) = d i*d i := sumMul I (d i) (fun j => mag (R i j))
  have inner (i : A) : sum I (fun j => 2*(mag (R i j)*d i + mag (R i j)*d j)) =
      2*(d i*d i + sum I (fun j => f j i)) := by
    rw [mulSum, sumAdd, ← row]
    exact congrArg (fun x => 2*(sum I (f i)+x))
      (sumExt I (fun j => congrArg (fun y => mag y*d j) (sym i j)))
  rw [sumExt I inner, mulSum, sumAdd, ← sumSwap I I f, sumExt I row,
      ← ztwo_mul, ← zmul_assoc]
  rfl

private theorem weightedRight (I : Index A) (R : A → A → Int) :
    sum I (fun i => sum I (fun j =>
      mag (R i j)*sum I (mass I R) + 2*(R i j*R i j))) =
    sum I (mass I R) * sum I (mass I R) + 2*energy I R := by
  let t := sum I (mass I R)
  have inner (i : A) : sum I (fun j => mag (R i j)*t + 2*(R i j*R i j)) =
      mass I R i*t + 2*squares I (R i) := by
    rw [sumAdd, sumMul, mulSum]
    rfl
  rw [sumExt I inner, sumAdd, sumMul, mulSum]
  rfl

/-- Summing the overlap estimate against the nonnegative edge weights
counts each squared row mass four times. -/
theorem overlap (I : Index A) (R : A → A → Int)
    (sym : ∀ i j, R i j = R j i) (diag : ∀ i, R i i = 0) :
    4*squares I (mass I R) ≤ sum I (mass I R) * sum I (mass I R) + 2*energy I R := by
  rw [← weightedLeft I R sym, ← weightedRight I R]
  exact sumLe I (fun i => sumLe I (weightEdge I R sym diag i))

end Bedrock.Frame
