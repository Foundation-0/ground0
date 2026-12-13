-- SPDX-License-Identifier: Apache-2.0
import NetworkFlowMatchingOrderCore

/-!
# Split decoding, recurrent memory, sparse depth and quantized training

Logits in the split model are integer multiples of log 2. A common offset
can make them nonnegative. We keep each normalized mass and value sum as
a numerator over the implicit denominator 2^shift. This representation
handles empty splits without inventing a token. Linear recurrent maps act
on a single output row, so they also give entrywise matrix identities.
-/

namespace ExactCert7.Decoding

open Finite PExpr

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-! ## Split-K and the online maximum -/

def peak (a b : Nat) := if a ≤ b then b else a

theorem peak_right {a b : Nat} (h : a ≤ b) : peak a b = b := ite_eq_left h

theorem peak_left {a b : Nat} (h : b ≤ a) : peak a b = a := by
  by_cases e : a ≤ b
  · exact (peak_right e).trans (Nat.le_antisymm h e)
  · exact ite_eq_right e

theorem peak_comm (a b : Nat) : peak a b = peak b a := by
  rcases Nat.le_total a b with h|h
  · rw [peak_right h, peak_left h]
  · rw [peak_left h, peak_right h]

theorem peak_covers (a b : Nat) : a ≤ peak a b := by
  rcases Nat.le_total a b with h|h
  · exact (peak_right h).symm ▸ h
  · rw [peak_left h]; exact Nat.le_refl _

theorem peak_least {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) : peak a b ≤ c := by
  rcases Nat.le_total a b with h|h
  · rw [peak_right h]; exact hb
  · rw [peak_left h]; exact ha

theorem peak_assoc (a b c : Nat) : peak (peak a b) c = peak a (peak b c) := by
  have r (i j : Nat) : j ≤ peak i j := by rw [peak_comm]; exact peak_covers _ _
  apply Nat.le_antisymm
  · exact peak_least (peak_least (peak_covers _ _) (Nat.le_trans (peak_covers _ _) (r _ _)))
      (Nat.le_trans (r _ _) (r _ _))
  · exact peak_least (Nat.le_trans (peak_covers _ _) (peak_covers _ _))
      (peak_least (Nat.le_trans (r _ _) (peak_covers _ _)) (r _ _))

theorem peak_translate (a b t : Nat) : peak (a+t) (b+t) = peak a b + t := by
  rcases Nat.le_total a b with h|h
  · rw [peak_right h, peak_right (Nat.add_le_add_right h t)]
  · rw [peak_left h, peak_left (Nat.add_le_add_right h t)]

def power (a : Int) : Nat → Int
  | 0 => 1
  | n+1 => power a n * a

theorem shift_chain (a : Int) (s t : Nat) : power a (s+t) = power a s * power a t := by
  induction t with
  | zero => exact (imul_one _).symm
  | succ t ih =>
    change power a (s+t)*a = power a s * (power a t * a)
    rw [ih, imul_assoc]

theorem scale_positive {a : Int} (h : 0 < a) (s : Nat) : 0 < power a s := by
  induction s with
  | zero => exact (by decide : (0 : Int) < 1)
  | succ s ih => exact imul_pos_af ih h

structure Split where
  shift : Nat
  mass : Int
  moment : Int

def empty : Split := ⟨0, 0, 0⟩
def singleton (s : Nat) (v : Int) : Split := ⟨s, power 2 s, power 2 s * v⟩

def merge (x y : Split) : Split :=
  ⟨peak x.shift y.shift, x.mass + y.mass, x.moment + y.moment⟩

def translate (t : Nat) (x : Split) : Split :=
  ⟨x.shift+t, x.mass * power 2 t, x.moment * power 2 t⟩

def Reads (x : Split) (d v : Int) := d*x.moment = x.mass*v

theorem merge_comm (x y : Split) : merge x y = merge y x := by
  unfold merge
  rw [peak_comm, iadd_comm x.mass, iadd_comm x.moment]

theorem merge_assoc (x y z : Split) : merge (merge x y) z = merge x (merge y z) := by
  unfold merge
  dsimp only
  rw [peak_assoc, iadd_assoc, iadd_assoc x.moment]

theorem empty_unit (x : Split) : merge empty x = x ∧ merge x empty = x := by
  suffices h : merge empty x = x from ⟨h, (merge_comm _ _).trans h⟩
  unfold merge empty
  dsimp only
  rw [peak_right (Nat.zero_le _), izero_add, izero_add]

theorem normalized_token (s : Nat) (v : Int) : Reads (singleton s v) 1 v :=
  ione_mul _

theorem split_positive {x y : Split} (hx : 0 < x.mass) (hy : 0 ≤ y.mass) :
    0 < (merge x y).mass := ilt_add_pos_nonneg hx hy

/-- In the new frame, a split at shift s acquires the factor 1 / 2^delta. -/
theorem rescale_moment {x : Split} {d m : Int} (t : Nat)
    (h : d*x.moment = power 2 x.shift * m) :
    d * power 2 t * x.moment = power 2 (x.shift+t) * m := by
  rw [shift_chain, imul_assoc, imul_comm (power 2 t), ← imul_assoc, h, imul_assoc,
      imul_comm m, ← imul_assoc]

/-- Move a lower split into the higher frame, simultaneously for either
accumulator. The low numerator is added once, the high one is upscaled. -/
theorem online_rescale {s t : Nat} {d u v x y : Int}
    (lo : d*x = power 2 s*u) (hi : d*y = power 2 (s+t)*v) :
    d * power 2 t * (x+y) = power 2 (s+t) * (u + power 2 t*v) := by
  rw [imul_add, imul_assoc d, imul_comm (power 2 t) x, ← imul_assoc, lo,
      imul_assoc d, imul_comm (power 2 t) y, ← imul_assoc, hi, shift_chain]
  rw [imul_add, imul_assoc (power 2 s) u, imul_comm u, ← imul_assoc,
      imul_assoc (power 2 s * power 2 t) v, imul_comm v]

theorem token_offset (s t : Nat) (v : Int) :
    translate t (singleton s v) = singleton (s+t) v := by
  unfold translate singleton
  dsimp only
  rw [shift_chain, imul_assoc, imul_comm v, ← imul_assoc]

theorem offset_compose (x : Split) (s t : Nat) :
    translate t (translate s x) = translate (s+t) x := by
  unfold translate
  dsimp only
  rw [Nat.add_assoc, shift_chain, imul_assoc, imul_assoc x.moment]

theorem merge_offset (x y : Split) (t : Nat) :
    merge (translate t x) (translate t y) = translate t (merge x y) := by
  unfold merge translate
  dsimp only
  rw [peak_translate, iadd_mul, iadd_mul]

theorem offset_read (x : Split) (t : Nat) (d v : Int) :
    Reads (translate t x) d v ↔ Reads x d v := by
  unfold Reads translate
  dsimp only
  rw [imul_comm x.moment, imul_comm x.mass, ← imul_assoc, imul_comm d, imul_assoc, imul_assoc]
  exact ⟨imul_cancel_ne_zero_af (pos_ne (scale_positive (by decide) t)), congrArg _⟩

theorem uniform_merge {x y : Split} {d v : Int} (hx : Reads x d v) (hy : Reads y d v) :
    Reads (merge x y) d v := by
  change d*(x.moment + y.moment) = (x.mass+y.mass)*v
  rw [imul_add, hx, hy, iadd_mul]

theorem unique_read {x : Split} {d u v : Int} (p : 0 < x.mass)
    (hu : Reads x d u) (hv : Reads x d v) : u = v :=
  imul_cancel_ne_zero_af (pos_ne p) (Eq.trans (Eq.symm hu) hv)

def combine : List Split → Split
  | [] => empty
  | x :: xs => merge x (combine xs)

theorem split_partition (xs ys : List Split) :
    combine (xs ++ ys) = merge (combine xs) (combine ys) := by
  induction xs with
  | nil => exact (empty_unit _).1.symm
  | cons x xs ih => exact (congrArg (merge x) ih).trans (merge_assoc _ _ _).symm

theorem combine_mass (xs : List Split) : (combine xs).mass = total xs Split.mass := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (x.mass + ·) ih

theorem combine_moment (xs : List Split) : (combine xs).moment = total xs Split.moment := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (x.moment + ·) ih

theorem duplicate_read (x : Split) : Reads (merge x x) x.mass x.moment := by
  change x.mass*(x.moment+x.moment) = (x.mass+x.mass)*x.moment
  rw [imul_add, iadd_mul]

theorem unweighted_bias {x y : Split} {d u v : Int} (hx : Reads x d u) (hy : Reads y d v) :
    2*d*(merge x y).moment - (merge x y).mass*(u+v) = (x.mass-y.mass)*(u-v) := by
  change 2*d*(x.moment + y.moment) - (x.mass+y.mass)*(u+v) = _
  rw [imul_assoc, imul_add d, hx, hy]
  let a := x.mass
  let b := y.mass
  exact
    poly_eq_of_norm (values [a, b, u, v])
      (2*(var 0*var 2+var 1*var 3)-(var 0+var 1)*(var 2+var 3))
      ((var 0-var 1)*(var 2-var 3)) rfl

theorem average_exact_iff {x y : Split} {d u v : Int} (hx : Reads x d u) (hy : Reads y d v)
    (hm : x.mass ≠ y.mass) : Reads (merge x y) (2*d) (u+v) ↔ u = v := by
  have nz : x.mass-y.mass ≠ 0 := fun h => hm (isub_eq_zero_iff.mp h)
  constructor
  · intro h
    have e := (unweighted_bias hx hy).symm.trans (isub_eq_zero_iff.mpr h)
    exact isub_eq_zero_iff.mp (imul_cancel_ne_zero_af nz (e.trans (imul_zero _).symm))
  · intro h
    apply isub_eq_zero_iff.mp
    rw [unweighted_bias hx hy, h, isub_self, imul_zero]

theorem split_average_failure :
    let x := merge (singleton 1 3) (singleton 0 0)
    Reads x 3 6 ∧ ¬ Reads x 2 3 := by
  exact ⟨rfl, by change ¬ (12 : Int) = 9; decide⟩

/-- Treating m=0 as a live logit with value zero adds a unit denominator. -/
theorem phantom_error (x : Split) :
    (merge x (singleton 0 0)).mass*x.moment -
      (merge x (singleton 0 0)).moment*x.mass = x.moment := by
  change (x.mass+1)*x.moment-(x.moment+0)*x.mass = x.moment
  rw [iadd_zero, iadd_mul, ione_mul, imul_comm x.moment, iadd_comm,
      Int.sub_eq_add_neg, iadd_assoc, iadd_neg_right, iadd_zero]

theorem phantom_changes_read {x : Split} (h : x.moment ≠ 0) :
    ¬ Reads (merge x (singleton 0 0)) x.mass x.moment := by
  intro e
  apply h
  rw [← phantom_error x]
  exact isub_eq_zero_iff.mpr ((Eq.symm e).trans (imul_comm _ _))

/-! ## Smallest split count and active SMs

The recurrence increments the split count only when a new SM would
otherwise have no block. This also specifies the ceiling at zero.
-/

def splits (k : Nat) : Nat → Nat
  | 0 => 0
  | s+1 =>
    let p := splits k s
    if s+1 ≤ k*p then p else p+1

def active (s k p : Nat) := if s ≤ k*p then s else k*p

theorem active_full (s k p : Nat) : active s k p = s ↔ s ≤ k*p := by
  unfold active
  by_cases h : s ≤ k*p
  · exact ⟨fun _ => h, fun _ => ite_eq_left h⟩
  · rw [ite_eq_right h]
    exact ⟨fun e => Nat.le_of_eq e.symm, fun g => False.elim (h g)⟩

theorem active_unsaturated {s k p : Nat} (h : k*p < s) : active s k p = k*p :=
  ite_eq_right (Nat.not_le.mpr h)

theorem active_cap (s k p : Nat) : active s k p ≤ s ∧ active s k p ≤ k*p := by
  rcases Nat.lt_or_ge (k*p) s with h|h
  · rw [active_unsaturated h]; exact ⟨Nat.le_of_lt h, Nat.le_refl _⟩
  · rw [(active_full ..).mpr h]; exact ⟨Nat.le_refl _, h⟩

theorem active_mono (s k : Nat) {p q : Nat} (h : p ≤ q) :
    active s k p ≤ active s k q := by
  rcases Nat.lt_or_ge (k*q) s with e|e
  · rw [active_unsaturated e]
    exact Nat.le_trans (active_cap _ _ _).2 (Nat.mul_le_mul_left k h)
  · rw [(active_full ..).mpr e]; exact (active_cap _ _ _).1

theorem splits_sufficient {k : Nat} (h : 0 < k) (s : Nat) : s ≤ k * splits k s := by
  induction s with
  | zero => exact Nat.zero_le _
  | succ s ih =>
    rw [splits]
    by_cases e : s+1 ≤ k * splits k s
    · rw [ite_eq_left e]; exact e
    · rw [ite_eq_right e, Nat.mul_succ]
      exact Nat.add_le_add ih h

theorem splits_minimal {s k p : Nat} (h : s ≤ k*p) : splits k s ≤ p := by
  induction s with
  | zero => exact Nat.zero_le _
  | succ s ih =>
    have e := ih (Nat.le_trans (Nat.le_succ s) h)
    rw [splits]
    by_cases a : s+1 ≤ k * splits k s
    · rw [ite_eq_left a]; exact e
    · rw [ite_eq_right a]
      exact Nat.lt_of_le_of_ne e (fun eq => a (eq.symm ▸ h))

theorem saturation_threshold {b heads : Nat} (h : 0 < b*heads) (s p : Nat) :
    active s (b*heads) p = s ↔ splits (b*heads) s ≤ p := by
  refine (active_full ..).trans ?_
  exact ⟨splits_minimal, fun hp =>
    Nat.le_trans (splits_sufficient h _) (Nat.mul_le_mul_left _ hp)⟩

theorem below_threshold {s k p : Nat} (h : p < splits k s) : k*p < s :=
  Nat.lt_of_not_ge (fun e => Nat.not_lt_of_ge (splits_minimal e) h)

theorem ceiling_sandwich {k s p : Nat} (h : 0 < k) :
    splits k s = p+1 ↔ k*p < s ∧ s ≤ k*(p+1) := by
  constructor
  · intro e
    exact ⟨below_threshold (e.symm ▸ Nat.lt_succ_self p), e ▸ splits_sufficient h s⟩
  · rintro ⟨lo,hi⟩
    exact Nat.le_antisymm (splits_minimal hi) (Nat.lt_of_not_ge fun e =>
      Nat.not_lt_of_ge (Nat.le_trans (splits_sufficient h s) (Nat.mul_le_mul_left k e)) lo)

theorem split_slack {k s : Nat} (h : 0 < k) : k * splits k s < s+k := by
  cases e : splits k s with
  | zero => rw [Nat.mul_zero]; exact Nat.lt_of_lt_of_le h (Nat.le_add_left _ _)
  | succ p =>
    rw [Nat.mul_succ]
    exact Nat.add_lt_add_right ((ceiling_sandwich h).mp e).1 k

theorem exact_waves {k : Nat} (h : 0 < k) (p : Nat) : splits k (k*p) = p := by
  cases p with
  | zero => rfl
  | succ p =>
    exact (ceiling_sandwich h).mpr
      ⟨Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self p) h, Nat.le_refl _⟩

theorem threshold_demand {s t k : Nat} (h : 0 < k) (e : s ≤ t) :
    splits k s ≤ splits k t := splits_minimal (Nat.le_trans e (splits_sufficient h t))

theorem threshold_parallelism {k j : Nat} (h : 0 < k) (e : k ≤ j) (s : Nat) :
    splits j s ≤ splits k s :=
  splits_minimal (Nat.le_trans (splits_sufficient h s) (Nat.mul_le_mul_right _ e))

theorem batching_bound {k : Nat} (h : 0 < k) (s t : Nat) :
    splits k (s+t) ≤ splits k s + splits k t := by
  apply splits_minimal
  rw [Nat.mul_add]
  exact Nat.add_le_add (splits_sufficient h s) (splits_sufficient h t)

theorem saturate_single_split {s k : Nat} (hs : 0 < s) (hk : 0 < k) :
    splits k s = 1 ↔ s ≤ k := by
  refine (ceiling_sandwich (p := 0) hk).trans ?_
  rw [Nat.mul_zero, Nat.mul_one]
  exact ⟨And.right, fun h => ⟨hs,h⟩⟩

/-! ## Rank-one dynamics

The row index set is arbitrary. A list fixes the coordinates used in each
pairing. All equations on rows are pointwise.
-/

variable {I : Type}

abbrev Row (I : Type) := I → Int

def scaled (a : Int) (x : Row I) : Row I := fun i => a*x i
def move (x k : Row I) (a : Int) : Row I := fun i => x i + a*k i

theorem pair_scaled (is : List I) (x y : Row I) (a : Int) :
    dot is (scaled a x) y = a * dot is x y :=
  (total_congr is (fun _ => imul_assoc _ _ _)).trans (total_scale is _ _)

theorem pair_scaled_right (is : List I) (x y : Row I) (a : Int) :
    dot is x (scaled a y) = a * dot is x y := by
  rw [dot_comm, pair_scaled, dot_comm]

theorem pair_move (is : List I) (x k y : Row I) (a : Int) :
    dot is (move x k a) y = dot is x y + a * dot is k y := by
  unfold dot move
  rw [total_congr is (f := fun i => (x i+a*k i)*y i) (fun i => iadd_mul _ _ _), total_add]
  exact congrArg (_ + ·) (pair_scaled is k y a)

theorem pair_move_right (is : List I) (x k y : Row I) (a : Int) :
    dot is x (move y k a) = dot is x y + a * dot is x k := by
  rw [dot_comm, pair_move, dot_comm is y, dot_comm is k]

theorem move_compose (x k : Row I) (a b : Int) (i : I) :
    move (move x k a) k b i = move x k (a+b) i := by
  unfold move
  rw [iadd_mul, iadd_assoc]

theorem move_comm (x k q : Row I) (a b : Int) (i : I) :
    move (move x k a) q b i = move (move x q b) k a i := by
  unfold move
  rw [iadd_assoc, iadd_comm (a*k i), ← iadd_assoc]

theorem move_zero (x k : Row I) (i : I) : move x k 0 i = x i := by
  unfold move
  rw [izero_mul, iadd_zero]

theorem move_inverse (x k : Row I) (a : Int) (i : I) :
    move (move x k a) k (-a) i = x i := by
  rw [move_compose, iadd_neg_right, move_zero]

theorem move_energy (is : List I) (x k : Row I) (a : Int) :
    dot is (move x k a) (move x k a) =
      dot is x x + 2*a*dot is x k + sq a * dot is k k := by
  rw [pair_move, pair_move_right, pair_move_right, dot_comm is k x]
  let u := dot is x x
  let v := dot is x k
  let w := dot is k k
  exact
    poly_eq_of_norm (values [u, a, v, w])
      (var 0+var 1*var 2+var 1*(var 2+var 1*var 3))
      (var 0+2*var 1*var 2+var 1*var 1*var 3) rfl

def house (is : List I) (b : Int) (k x : Row I) :=
  move x k (-(b * dot is x k))

theorem key_eigen (is : List I) (b : Int) (k : Row I) (i : I) :
    house is b k k i = (1-b*dot is k k)*k i := by
  unfold house move
  rw [isub_mul, ione_mul, ineg_mul]; rfl

theorem perpendicular_eigen (is : List I) (b : Int) {k x : Row I}
    (h : dot is x k = 0) (i : I) : house is b k x i = x i := by
  unfold house
  rw [h, imul_zero, show -(0:Int) = 0 from rfl, move_zero]

theorem key_read (is : List I) (b : Int) (k x : Row I) :
    dot is (house is b k x) k = (1-b*dot is k k)*dot is x k := by
  unfold house
  rw [pair_move, isub_mul, ione_mul, ineg_mul, imul_assoc, imul_comm (dot is x k),
      ← imul_assoc]; rfl

theorem response (is : List I) (b : Int) (k x q : Row I) :
    dot is (house is b k x) q = dot is x q - b*dot is x k*dot is k q := by
  unfold house
  rw [pair_move, ineg_mul]; rfl

theorem self_adjoint (is : List I) (b : Int) (k x y : Row I) :
    dot is (house is b k x) y = dot is x (house is b k y) := by
  rw [response, dot_comm is x (house is b k y), response, dot_comm is y x, dot_comm is k y,
      dot_comm is k x, imul_assoc, imul_comm (dot is x k), ← imul_assoc]

theorem house_scale (is : List I) (b a : Int) (k x : Row I) (i : I) :
    house is b k (scaled a x) i = a*house is b k x i := by
  unfold house
  rw [pair_scaled]
  unfold move scaled
  let v := x i
  let w := k i
  let d := dot is x k
  exact
    poly_eq_of_norm (values [v, a, b, d, w])
      (var 1*var 0+(-(var 2*(var 1*var 3)))*var 4)
      (var 1*(var 0+(-(var 2*var 3))*var 4)) rfl

theorem rescaled_key (is : List I) (b a : Int) (k x : Row I) (i : I) :
    house is b (scaled a k) x i = house is (b*sq a) k x i := by
  unfold house
  rw [pair_scaled_right]
  unfold move scaled sq
  rw [← imul_assoc, ineg_mul, imul_assoc b, imul_assoc a, imul_comm (dot is x k) a,
      ← imul_assoc a, ← imul_assoc b]

theorem key_sign (is : List I) (b : Int) (k x : Row I) (i : I) :
    house is b (scaled (-1) k) x i = house is b k x i := by
  rw [rescaled_key, show sq (-1) = 1 from rfl, imul_one]

theorem double_house (is : List I) (a b : Int) (k x : Row I) (i : I) :
    house is a k (house is b k x) i =
      house is (b+a-a*b*dot is k k) k x i := by
  change move (house is b k x) k (-(a*dot is (house is b k x) k)) i = _
  rw [key_read]
  unfold house
  rw [move_compose]
  apply congrArg (fun t => move x k t i)
  let z := dot is x k
  let n := dot is k k
  exact
    poly_eq_of_norm (values [a, b, z, n])
      (-(var 1*var 2) + -(var 0*((1-var 1*var 3)*var 2)))
      (-((var 1+var 0-var 0*var 1*var 3)*var 2)) rfl

theorem same_key_commute (is : List I) (a b : Int) (k x : Row I) (i : I) :
    house is a k (house is b k x) i = house is b k (house is a k x) i := by
  rw [double_house, double_house, iadd_comm a, imul_comm a b]

theorem zero_update (is : List I) (k x : Row I) (i : I) : house is 0 k x i = x i := by
  unfold house
  rw [izero_mul, show -(0:Int) = 0 from rfl, move_zero]

theorem reverse_step (is : List I) {a b : Int} {k : Row I}
    (h : b+a = a*b*dot is k k) (x : Row I) (i : I) :
    house is a k (house is b k x) i = x i := by
  rw [double_house, h, isub_self, zero_update]

theorem erase_read (is : List I) {b : Int} {k : Row I} (h : b*dot is k k = 1)
    (x : Row I) : dot is (house is b k x) k = 0 := by
  rw [key_read, h, isub_self, izero_mul]

theorem erase_key (is : List I) {b : Int} {k : Row I} (h : b*dot is k k = 1)
    (i : I) : house is b k k i = 0 := by
  rw [key_eigen, h, isub_self, izero_mul]

theorem projector (is : List I) {b : Int} {k : Row I} (h : b*dot is k k = 1)
    (x : Row I) (i : I) : house is b k (house is b k x) i = house is b k x i :=
  perpendicular_eigen is b (erase_read is h x) i

theorem reverse_key (is : List I) {b : Int} {k : Row I} (h : b*dot is k k = 2)
    (i : I) : house is b k k i = -(k i) := by
  rw [key_eigen, h, show (1:Int)-2 = -1 from rfl, ineg_mul, ione_mul]

theorem involution (is : List I) {b : Int} {k : Row I} (h : b*dot is k k = 2)
    (x : Row I) (i : I) : house is b k (house is b k x) i = x i := by
  apply reverse_step
  rw [imul_assoc, h, imul_comm, itwo_mul]

theorem isometry (is : List I) {b : Int} {k : Row I} (h : b*dot is k k = 2)
    (x y : Row I) :
    dot is (house is b k x) (house is b k y) = dot is x y := by
  rw [self_adjoint]
  exact total_congr is (fun j => congrArg (x j * ·) (involution is h y j))

theorem energy_change (is : List I) (b : Int) (k x : Row I) :
    dot is (house is b k x) (house is b k x) - dot is x x =
      b*(b*dot is k k-2)*sq (dot is x k) := by
  unfold house
  rw [move_energy]
  let u := dot is x x
  let v := dot is x k
  let n := dot is k k
  exact
    poly_eq_of_norm (values [u, v, n, b])
      (var 0+2*(-(var 3*var 1))*var 1+(-(var 3*var 1))*(-(var 3*var 1))*var 2-var 0)
      (var 3*(var 3*var 2-2)*(var 1*var 1)) rfl

theorem projection_loss (is : List I) {b : Int} {k : Row I} (h : b*dot is k k = 1)
    (x : Row I) : dot is x x - dot is (house is b k x) (house is b k x) =
      b*sq (dot is x k) := by
  have e := energy_change is b k x
  rw [h, show (1:Int)-2 = -1 from rfl, imul_neg, imul_one, ineg_mul] at e
  rw [← ineg_neg (b*sq (dot is x k)), ← e, Int.sub_eq_add_neg,
      Int.sub_eq_add_neg, ineg_add, ineg_neg, iadd_comm]

theorem nonexpansive (is : List I) {b : Int} {k : Row I}
    (hb : 0 ≤ b) (h : b*dot is k k ≤ 2) (x : Row I) :
    dot is (house is b k x) (house is b k x) ≤ dot is x x := by
  have g := imul_le_right (isq_nonneg_af (dot is x k)) (imul_le_left hb
    (show b*dot is k k-2 ≤ 0 by
      have z := iadd_le_iadd_af h (ile_refl_af (-2))
      rw [iadd_neg_right] at z
      exact z))
  change b*(b*dot is k k-2)*sq (dot is x k) ≤ b*0*sq (dot is x k) at g
  rw [imul_zero, izero_mul, ← energy_change] at g
  have e := iadd_le_iadd_af g (ile_refl_af (dot is x x))
  rw [Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero, izero_add] at e
  exact e

theorem strict_growth (is : List I) {b : Int} {k x : Row I}
    (hb : 0 < b) (h : 2 < b*dot is k k) (hx : dot is x k ≠ 0) :
    dot is x x < dot is (house is b k x) (house is b k x) := by
  apply lt_of_gap
  rw [energy_change]
  exact imul_pos_af (imul_pos_af hb (gap_pos h)) (isq_pos_of_ne_zero_af hx)

def repeatHouse (is : List I) (b : Int) (k x : Row I) : Nat → Row I
  | 0 => x
  | n+1 => house is b k (repeatHouse is b k x n)

theorem repeated_read (is : List I) (b : Int) (k x : Row I) (n : Nat) :
    dot is (repeatHouse is b k x n) k = power (1-b*dot is k k) n * dot is x k := by
  induction n with
  | zero => exact (ione_mul _).symm
  | succ n ih =>
    rw [repeatHouse, key_read, ih, power, ← imul_assoc, imul_comm (1-b*dot is k k)]

theorem repeated_key (is : List I) (b : Int) (k : Row I) (n : Nat) (i : I) :
    repeatHouse is b k k n i = power (1-b*dot is k k) n * k i := by
  induction n with
  | zero => exact (ione_mul _).symm
  | succ n ih =>
    rw [repeatHouse]
    unfold house
    rw [repeated_read]
    unfold move
    rw [ih, power]
    let v := k i
    let p := power (1-b*dot is k k) n
    let w := dot is k k
    exact
      poly_eq_of_norm (values [b, v, p, w])
        (var 2*var 1+(-(var 0*(var 2*var 3)))*var 1)
        (var 2*(1-var 0*var 3)*var 1) rfl

theorem squared_gain (a : Int) (n : Nat) : sq (power a n) = power (sq a) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [power, power, ← ih]
    exact imul_four_swap ..

theorem exponential_energy (is : List I) (b : Int) (k : Row I) (n : Nat) :
    dot is (repeatHouse is b k k n) (repeatHouse is b k k n) =
      power (sq (1-b*dot is k k)) n * dot is k k := by
  unfold dot
  rw [← squared_gain, ← total_scale]
  apply total_congr
  intro i
  rw [repeated_key]
  exact imul_four_swap ..

theorem unstable_base {z : Int} (h : 2 < z) : 1 < sq (1-z) := by
  apply lt_of_gap
  have e : sq (1-z) - 1 = (z-2)*z :=
    poly_eq_of_norm (values [z])
      ((1-var 0)*(1-var 0)-1)
      ((var 0-2)*var 0) rfl
  rw [e]
  have hz := ilt_add_pos_nonneg (by decide : (0:Int) < 2) (pos_nonneg (gap_pos h))
  rw [Int.sub_eq_add_neg, iadd_comm z, ← iadd_assoc, iadd_neg_right, izero_add] at hz
  exact imul_pos_af (gap_pos h) hz

theorem exponential_instability (is : List I) {b : Int} {k : Row I}
    (h : 2 < b*dot is k k) (p : 0 < dot is k k) (n : Nat) :
    dot is (repeatHouse is b k k n) (repeatHouse is b k k n) <
      dot is (repeatHouse is b k k (n+1)) (repeatHouse is b k k (n+1)) := by
  rw [exponential_energy, exponential_energy, power]
  have g := unstable_base h
  have a := scale_positive (isq_pos_of_ne_zero_af (show 1-b*dot is k k ≠ 0 by
    intro e
    rw [e] at g
    exact exclude_le g (by decide))) n
  have t := scale_lt p (scale_lt a g)
  rw [imul_one, imul_comm (dot is k k), imul_comm (dot is k k)] at t
  exact t

/-! ## Residual writes and interference -/

def delta (is : List I) (b : Int) (k : Row I) (v : Int) (x : Row I) :=
  move x k (b*(v-dot is x k))

def hebb (b : Int) (k : Row I) (v : Int) (x : Row I) := move x k (b*v)

theorem write_as_house (is : List I) (b : Int) (k : Row I) (v : Int) (x : Row I) (i : I) :
    delta is b k v x i = hebb b k v (house is b k x) i := by
  unfold delta hebb house
  rw [move_compose, imul_sub, Int.sub_eq_add_neg, iadd_comm]

theorem write_query (is : List I) (b : Int) (k : Row I) (v : Int) (x q : Row I) :
    dot is (delta is b k v x) q = dot is x q + b*(v-dot is x k)*dot is k q :=
  pair_move ..

theorem write_residual (is : List I) (b : Int) (k : Row I) (v : Int) (x : Row I) :
    v - dot is (delta is b k v x) k = (1-b*dot is k k)*(v-dot is x k) := by
  rw [write_query]
  let n := dot is k k
  let u := dot is x k
  exact
    poly_eq_of_norm (values [v, u, b, n])
      (var 0-(var 1+var 2*(var 0-var 1)*var 3))
      ((1-var 2*var 3)*(var 0-var 1)) rfl

theorem residual_fixed (is : List I) (b : Int) (k x : Row I) (i : I) :
    delta is b k (dot is x k) x i = x i := by
  unfold delta
  rw [isub_self, imul_zero, move_zero]

theorem overwrite (is : List I) {b : Int} {k : Row I} (h : b*dot is k k = 1)
    (v : Int) (x : Row I) : dot is (delta is b k v x) k = v := by
  apply Eq.symm
  apply isub_eq_zero_iff.mp
  rw [write_residual, h, isub_self, izero_mul]

theorem overwrite_idempotent (is : List I) {b : Int} {k : Row I} (h : b*dot is k k = 1)
    (v : Int) (x : Row I) (i : I) :
    delta is b k v (delta is b k v x) i = delta is b k v x i := by
  have e := residual_fixed is b k (delta is b k v x) i
  rw [overwrite is h] at e
  exact e

theorem orthogonal_query (is : List I) {k q : Row I} (h : dot is k q = 0)
    (b v : Int) (x : Row I) : dot is (delta is b k v x) q = dot is x q := by
  rw [write_query, h, imul_zero, iadd_zero]

theorem disjoint_writes (is : List I) {k q : Row I} (h : dot is k q = 0)
    (a b u v : Int) (x : Row I) (i : I) :
    delta is a k u (delta is b q v x) i = delta is b q v (delta is a k u x) i := by
  have h' := (dot_comm is q k).trans h
  unfold delta
  rw [pair_move, pair_move, h, h', imul_zero, imul_zero, iadd_zero, iadd_zero, move_comm]

theorem hebb_contamination (is : List I) {b : Int} {k : Row I} (h : b*dot is k k = 1)
    (v : Int) (x : Row I) : dot is (hebb b k v x) k = dot is x k + v := by
  unfold hebb
  rw [pair_move, imul_assoc, imul_comm v, ← imul_assoc, h, ione_mul]

theorem hebb_overwrite_iff (is : List I) {b : Int} {k : Row I} (h : b*dot is k k = 1)
    (v : Int) (x : Row I) : dot is (hebb b k v x) k = v ↔ dot is x k = 0 := by
  rw [hebb_contamination is h]
  exact ⟨fun e => iadd_right_cancel (e.trans (izero_add v).symm),
    fun e => by rw [e, izero_add]⟩

theorem hebb_delta_gap (is : List I) (b : Int) (k : Row I) (v : Int) (x : Row I) (i : I) :
    hebb b k v x i - delta is b k v x i = b*dot is x k*k i := by
  let d := dot is x k
  let y := x i
  let z := k i
  exact
    poly_eq_of_norm (values [y, b, v, d, z])
      (var 0+var 1*var 2*var 4-(var 0+var 1*(var 2-var 3)*var 4))
      (var 1*var 3*var 4) rfl

theorem last_write_wins (is : List I) {b : Int} {k : Row I} (h : b*dot is k k = 1)
    (u v : Int) (x : Row I) (i : I) :
    delta is b k v (delta is b k u x) i = delta is b k v x i := by
  change move (delta is b k u x) k (b*(v-dot is (delta is b k u x) k)) i = _
  rw [overwrite is h]
  unfold delta
  rw [move_compose, ← imul_add]
  have e : u - dot is x k + (v-u) = v-dot is x k := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, iadd_four_swap, iadd_comm u,
        iadd_assoc v, iadd_comm (-(dot is x k)), ← iadd_assoc u, iadd_neg_right, izero_add]
    rfl
  rw [e]

theorem order_sensitive (is : List I) {b : Int} {k : Row I} (h : b*dot is k k = 1)
    {u v : Int} (hne : u ≠ v) (x : Row I) :
    dot is (delta is b k v (delta is b k u x)) k ≠
    dot is (delta is b k u (delta is b k v x)) k := by
  rw [overwrite is h, overwrite is h]
  exact Ne.symm hne

theorem error_energy (is : List I) (b : Int) (k : Row I) (v : Int) (x : Row I) :
    sq (v - dot is (delta is b k v x) k) = sq (1-b*dot is k k)*sq (v-dot is x k) := by
  rw [write_residual]
  exact imul_four_swap ..

theorem reflection_residual (is : List I) {b : Int} {k : Row I} (h : b*dot is k k = 2)
    (v : Int) (x : Row I) : dot is (delta is b k v x) k - v = v - dot is x k := by
  have e := write_residual is b k v x
  rw [h, show (1:Int)-2 = -1 from rfl, ineg_mul, ione_mul] at e
  rw [← ineg_neg (v-dot is x k), ← e, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      ineg_add, ineg_neg, iadd_comm]

/-! ## Parallel WY coefficients

Chunks are stored newest first. A query propagated backwards through
the chunk returns a key and a scalar bias. Thus all correction coefficients
can be prepared without evaluating any intermediate recurrent state.
-/

structure Write (I : Type) where
  key : Row I
  value : Int
  rate : Int
  gate : Int

def step (is : List I) (w : Write I) (x : Row I) :=
  delta is w.rate w.key w.value (scaled w.gate x)

def priorKey (is : List I) (w : Write I) (q : Row I) :=
  scaled w.gate (house is w.rate w.key q)

def injection (is : List I) (w : Write I) (q : Row I) :=
  w.rate*w.value*dot is w.key q

theorem dual_step (is : List I) (w : Write I) (x q : Row I) :
    dot is (step is w x) q = dot is x (priorKey is w q) + injection is w q := by
  unfold step priorKey injection
  rw [write_query, pair_scaled, pair_scaled, pair_scaled_right, ← self_adjoint, response]
  let a := w.gate
  let b := w.rate
  let v := w.value
  let c := dot is x q
  let d := dot is x w.key
  let r := dot is w.key q
  exact
    poly_eq_of_norm (values [a, b, v, c, d, r])
      (var 0*var 3+var 1*(var 2-var 0*var 4)*var 5)
      (var 0*(var 3-var 1*var 4*var 5)+var 1*var 2*var 5) rfl

theorem gated_residual (is : List I) (w : Write I) (x : Row I) :
    w.value - dot is (step is w x) w.key =
    (1-w.rate*dot is w.key w.key)*(w.value-w.gate*dot is x w.key) := by
  unfold step
  rw [write_residual, pair_scaled]

theorem reset_gate (is : List I) {w : Write I} (h : w.gate = 0)
    (x : Row I) (i : I) : step is w x i = w.rate*w.value*w.key i := by
  unfold step delta
  rw [pair_scaled, h, izero_mul]
  unfold move scaled
  rw [izero_mul, izero_add, Int.sub_eq_add_neg, show -(0:Int) = 0 from rfl, iadd_zero]

theorem gated_forget (is : List I) {w : Write I} {q : Row I}
    (h : dot is w.key q = 0) (x : Row I) :
    dot is (step is w x) q = w.gate * dot is x q := by
  unfold step
  rw [orthogonal_query is h, pair_scaled]

theorem gated_overwrite (is : List I) {w : Write I} (h : w.rate*dot is w.key w.key = 1)
    (x : Row I) : dot is (step is w x) w.key = w.value :=
  overwrite is h _ _

def sequential (is : List I) (x : Row I) : List (Write I) → Row I
  | [] => x
  | w :: ws => step is w (sequential is x ws)

def back (is : List I) : List (Write I) → Row I → Row I
  | [], q => q
  | w :: ws, q => back is ws (priorKey is w q)

def bias (is : List I) : List (Write I) → Row I → Int
  | [], _ => 0
  | w :: ws, q => bias is ws (priorKey is w q) + injection is w q

theorem chunk_query (is : List I) (x q : Row I) (ws : List (Write I)) :
    dot is (sequential is x ws) q = dot is x (back is ws q) + bias is ws q := by
  induction ws generalizing q with
  | nil => exact (iadd_zero _).symm
  | cons w ws ih =>
    rw [sequential, dual_step, ih, back, bias, iadd_assoc]

theorem chunk_compose (is : List I) (x : Row I) (ys zs : List (Write I)) :
    sequential is x (ys ++ zs) = sequential is (sequential is x zs) ys := by
  induction ys with
  | nil => rfl
  | cons w ys ih => exact congrArg (step is w) ih

theorem back_compose (is : List I) (q : Row I) (ys zs : List (Write I)) :
    back is (ys ++ zs) q = back is zs (back is ys q) := by
  induction ys generalizing q with
  | nil => rfl
  | cons w ys ih => exact ih (priorKey is w q)

theorem bias_compose (is : List I) (q : Row I) (ys zs : List (Write I)) :
    bias is (ys ++ zs) q = bias is zs (back is ys q) + bias is ys q := by
  induction ys generalizing q with
  | nil => exact (iadd_zero _).symm
  | cons w ys ih =>
    change bias is (ys ++ zs) (priorKey is w q) + injection is w q =
      bias is zs (back is ys (priorKey is w q)) + (bias is ys (priorKey is w q) + injection is w q)
    rw [ih, iadd_assoc]

def wyKey (is : List I) (w : Write I) (ws : List (Write I)) :=
  scaled (w.rate*w.gate) (back is ws w.key)

def wyValue (is : List I) (w : Write I) (ws : List (Write I)) :=
  w.rate*(w.value-w.gate*bias is ws w.key)

def correction (is : List I) (x : Row I) (w : Write I) (ws : List (Write I)) :=
  wyValue is w ws - dot is x (wyKey is w ws)

theorem triangular_solve (is : List I) (x : Row I) (w : Write I) (ws : List (Write I)) :
    correction is x w ws =
      w.rate*(w.value-w.gate*dot is (sequential is x ws) w.key) := by
  unfold correction wyKey wyValue
  rw [pair_scaled_right, chunk_query]
  let a := w.gate
  let b := w.rate
  let v := w.value
  let d := bias is ws w.key
  let c := dot is x (back is ws w.key)
  exact
    poly_eq_of_norm (values [a, b, v, d, c])
      (var 1*(var 2-var 0*var 3)-var 1*var 0*var 4)
      (var 1*(var 2-var 0*(var 4+var 3))) rfl

theorem first_residual (is : List I) (x : Row I) (w : Write I) :
    correction is x w [] = w.rate*(w.value-w.gate*dot is x w.key) :=
  triangular_solve is x w []

theorem two_write_coupling (is : List I) (x : Row I) (v w : Write I) :
    correction is x w [v] =
      w.rate*(w.value-w.gate*(v.gate*dot is x w.key +
        correction is x v [] * dot is v.key w.key)) := by
  rw [triangular_solve, sequential]
  unfold step
  rw [write_query, pair_scaled, pair_scaled, first_residual]
  rfl

def retention : List (Write I) → Int
  | [] => 1
  | w :: ws => w.gate * retention ws

def wySum (is : List I) (x : Row I) (i : I) : List (Write I) → Int
  | [] => 0
  | w :: ws => w.gate*wySum is x i ws + correction is x w ws*w.key i

theorem retention_compose (ys zs : List (Write I)) :
    retention (ys ++ zs) = retention ys * retention zs := by
  induction ys with
  | nil => exact (ione_mul _).symm
  | cons w ys ih => exact (congrArg (w.gate * ·) ih).trans (imul_assoc _ _ _).symm

theorem wy_chunkwise (is : List I) (x : Row I) (ws : List (Write I)) (i : I) :
    sequential is x ws i = retention ws * x i + wySum is x i ws := by
  induction ws with
  | nil => exact ((iadd_zero _).trans (ione_mul _)).symm
  | cons w ws ih =>
    rw [sequential, retention, wySum, triangular_solve]
    unfold step delta
    rw [pair_scaled]
    unfold move scaled
    rw [ih, imul_add, ← imul_assoc, iadd_assoc]

theorem wy_concat (is : List I) (x : Row I) (ys zs : List (Write I)) (i : I) :
    wySum is x i (ys ++ zs) =
      retention ys * wySum is x i zs + wySum is (sequential is x zs) i ys := by
  have e := chunk_compose is x ys zs
  have h := congrArg (fun z => z i) e
  change sequential is x (ys ++ zs) i = sequential is (sequential is x zs) ys i at h
  rw [wy_chunkwise, wy_chunkwise, wy_chunkwise, retention_compose, imul_add,
      ← imul_assoc, iadd_assoc] at h
  exact iadd_left_cancel h

/-! ## Mixture of Depths

Dense attention counts a multiply and an add in each of the score and
value passes. The triangular count includes the diagonal.
-/

def dense (d t : Int) := 4*d*t*t
def causal (d t : Int) := 2*d*t*(t+1)
def affCost (d f t : Int) := dense d t + f*t

theorem attention_ratio (d t c : Int) :
    dense d c * sq t = dense d t * sq c :=
  poly_eq_of_norm (values [d, t, c])
    (4*var 0*var 2*var 2*(var 1*var 1))
    (4*var 0*var 1*var 1*(var 2*var 2)) rfl

theorem attention_saved (d t c : Int) :
    dense d t - dense d c = 4*d*(t-c)*(t+c) :=
  poly_eq_of_norm (values [d, t, c])
    (4*var 0*var 1*var 1-4*var 0*var 2*var 2)
    (4*var 0*(var 1-var 2)*(var 1+var 2)) rfl

theorem fewer_flops {d t c : Int} (hd : 0 < d) (hc : 0 ≤ c) (ht : c < t) :
    dense d c < dense d t := by
  apply lt_of_gap
  rw [attention_saved]
  have h := ilt_add_nonneg_pos hc (gap_pos ht)
  rw [Int.sub_eq_add_neg, iadd_comm t, ← iadd_assoc, iadd_neg_right, izero_add] at h
  exact imul_pos_af (imul_pos_af (imul_pos_af (by decide) hd) (gap_pos ht))
    (ilt_add_pos_nonneg h hc)

theorem attention_scaling (d t a : Int) : dense d (a*t) = sq a*dense d t :=
  poly_eq_of_norm (values [d, t, a])
    (4*var 0*(var 2*var 1)*(var 2*var 1))
    (var 2*var 2*(4*var 0*var 1*var 1)) rfl

theorem marginal_capacity (d c : Int) : dense d (c+1) - dense d c = 4*d*(2*c+1) :=
  poly_eq_of_norm (values [d, c])
    (4*var 0*(var 1+1)*(var 1+1)-4*var 0*var 1*var 1)
    (4*var 0*(2*var 1+1)) rfl

theorem capacity_balance (d a b : Int) :
    2*(dense d a+dense d b) - dense d (a+b) = 4*d*sq (a-b) :=
  poly_eq_of_norm (values [d, a, b])
    (2*(4*var 0*var 1*var 1+4*var 0*var 2*var 2)-4*var 0*(var 1+var 2)*(var 1+var 2))
    (4*var 0*((var 1-var 2)*(var 1-var 2))) rfl

theorem balanced_capacity_bound {d : Int} (h : 0 ≤ d) (a b : Int) :
    dense d (a+b) ≤ 2*(dense d a+dense d b) := by
  apply ile_of_sub_nonneg
  rw [capacity_balance]
  exact imul_nonneg_af (imul_nonneg_af (by decide) h) (isq_nonneg_af _)

theorem cross_block_cost (d a b : Int) :
    dense d (a+b) - (dense d a+dense d b) = 8*d*a*b :=
  poly_eq_of_norm (values [d, a, b])
    (4*var 0*(var 1+var 2)*(var 1+var 2)-(4*var 0*var 1*var 1+4*var 0*var 2*var 2))
    (8*var 0*var 1*var 2) rfl

theorem causal_ratio (d t c : Int) :
    causal d c * (t*(t+1)) = causal d t * (c*(c+1)) :=
  poly_eq_of_norm (values [d, t, c])
    (2*var 0*var 2*(var 2+1)*(var 1*(var 1+1)))
    (2*var 0*var 1*(var 1+1)*(var 2*(var 2+1))) rfl

theorem diagonal_gap (d t : Int) : 2*causal d t - dense d t = 4*d*t :=
  poly_eq_of_norm (values [d, t])
    (2*(2*var 0*var 1*(var 1+1))-4*var 0*var 1*var 1)
    (4*var 0*var 1) rfl

theorem causal_ratio_correction (d t c : Int) :
    causal d c * sq t - causal d t * sq c = 2*d*t*c*(t-c) :=
  poly_eq_of_norm (values [d, t, c])
    (2*var 0*var 2*(var 2+1)*(var 1*var 1)-2*var 0*var 1*(var 1+1)*(var 2*var 2))
    (2*var 0*var 1*var 2*(var 1-var 2)) rfl

theorem feedforward_correction (d f t c : Int) :
    affCost d f c * sq t - affCost d f t * sq c = f*t*c*(t-c) :=
  poly_eq_of_norm (values [d, f, t, c])
    ((4*var 0*var 3*var 3+var 1*var 3)*(var 2*var 2)-(4*var 0*var 2*var 2+var 1*var 2)*(var 3*var
      3))
    (var 1*var 2*var 3*(var 2-var 3)) rfl

theorem routed_savings (d f t c : Int) :
    affCost d f t - affCost d f c = (t-c)*(4*d*(t+c)+f) :=
  poly_eq_of_norm (values [d, f, t, c])
    (4*var 0*var 2*var 2+var 1*var 2-(4*var 0*var 3*var 3+var 1*var 3))
    ((var 2-var 3)*(4*var 0*(var 2+var 3)+var 1)) rfl

theorem router_break_even (d f t c r : Int) :
    affCost d f c+r*t ≤ affCost d f t ↔ r*t ≤ (t-c)*(4*d*(t+c)+f) := by
  rw [← routed_savings]
  constructor
  · intro h
    have g := iadd_le_iadd_af h (ile_refl_af (-affCost d f c))
    rw [iadd_comm (affCost d f c), iadd_assoc, iadd_neg_right, iadd_zero] at g
    exact g
  · intro h
    have g := iadd_le_iadd_af h (ile_refl_af (affCost d f c))
    rw [Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero, iadd_comm] at g
    exact g

/-! ### Causality and ties

A stable top-k gives priority to earlier tokens at the same score.
The prefix policy compares against all prior tokens, including those
that were rejected. A final capacity check would need separate state.
-/

def ahead (higher : Nat → Bool) : List Nat → Nat
  | [] => 0
  | n :: ns => if higher n then ahead higher ns + 1 else ahead higher ns

def rankPast (s : Nat) := ahead (fun n => decide (s ≤ n))
def rankFuture (s : Nat) := ahead (fun n => decide (s < n))

def keep (k s : Nat) (xs : List Nat) := rankPast s xs < k
def batch (k s : Nat) (xs ys : List Nat) := rankPast s xs + rankFuture s ys < k

def stream (k : Nat) (xs : List Nat) : List Nat → List Bool
  | [] => []
  | s :: ys => decide (rankPast s xs < k) :: stream k (s :: xs) ys

theorem rank_append (higher : Nat → Bool) (xs ys : List Nat) :
    ahead higher (xs ++ ys) = ahead higher xs + ahead higher ys := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih =>
    change (if higher x then ahead higher (xs ++ ys)+1 else ahead higher (xs ++ ys)) =
      (if higher x then ahead higher xs+1 else ahead higher xs) + ahead higher ys
    rw [ih]
    cases higher x with
    | false => rfl
    | true => exact Nat.add_right_comm _ _ _

theorem rank_bound (higher : Nat → Bool) (xs : List Nat) : ahead higher xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [ahead]
    cases higher x with
    | true => exact Nat.succ_le_succ ih
    | false => exact Nat.le_trans ih (Nat.le_succ _)

theorem batch_implies_keep {k s : Nat} {xs ys : List Nat} (h : batch k s xs ys) :
    keep k s xs := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h

theorem future_budget {k s : Nat} {xs ys : List Nat}
    (h : rankPast s xs + ys.length < k) : batch k s xs ys :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (rank_bound _ ys) _) h

theorem batch_monotone {k s : Nat} {xs ys zs : List Nat}
    (h : batch k s xs (ys ++ zs)) : batch k s xs ys := by
  unfold batch rankFuture at *
  rw [rank_append, ← Nat.add_assoc] at h
  exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h

theorem batch_no_recovery {k s : Nat} {xs : List Nat}
    (h : ¬ keep k s xs) (ys : List Nat) : ¬ batch k s xs ys :=
  fun e => h (batch_implies_keep e)

theorem threshold_leak {k s : Nat} {xs : List Nat} (h : k = rankPast s xs+1) :
    batch k s xs [] ∧ ¬ batch k s xs [s+1] := by
  rw [h]
  refine ⟨Nat.lt_succ_self _, ?_⟩
  have e : rankFuture s [s+1] = 1 := by
    unfold rankFuture
    rw [ahead, decide_eq_true (Nat.lt_succ_self _)]
    rfl
  unfold batch
  rw [e]
  exact Nat.lt_irrefl _

theorem top_one_leak (s : Nat) : batch 1 s [] [] ∧ ¬ batch 1 s [] [s+1] :=
  threshold_leak rfl

theorem tie_stability (s k : Nat) (xs ys : List Nat) :
    batch k s xs (s :: ys) ↔ batch k s xs ys := by
  have e : rankFuture s (s :: ys) = rankFuture s ys := by
    unfold rankFuture
    rw [ahead, decide_eq_false (Nat.lt_irrefl _)]
    rfl
  unfold batch
  rw [e]

theorem earlier_tie (s : Nat) (xs : List Nat) :
    rankPast s (s :: xs) = rankPast s xs+1 := by
  unfold rankPast
  rw [ahead, decide_eq_true (Nat.le_refl _)]
  rfl

theorem keep_monotone {k j s : Nat} {xs : List Nat} (h : k ≤ j) (e : keep k s xs) :
    keep j s xs := Nat.lt_of_lt_of_le e h

theorem full_prefix {k : Nat} {xs : List Nat} (h : xs.length < k) (s : Nat) :
    keep k s xs := Nat.lt_of_le_of_lt (rank_bound _ _) h

theorem causal_prefix (k : Nat) (xs ys zs : List Nat) :
    ∃ tail, stream k xs (ys ++ zs) = stream k xs ys ++ tail := by
  induction ys generalizing xs with
  | nil => exact ⟨stream k xs zs, rfl⟩
  | cons y ys ih =>
    obtain ⟨tail,e⟩ := ih (y :: xs)
    exact ⟨tail, congrArg (List.cons (decide (rankPast y xs < k))) e⟩

theorem causal_length (k : Nat) (xs ys : List Nat) :
    (stream k xs ys).length = ys.length := by
  induction ys generalizing xs with
  | nil => rfl
  | cons y ys ih => exact congrArg Nat.succ (ih (y :: xs))

theorem prefix_overflow :
    stream 1 [] [0,1,2,3] = [true,true,true,true] ∧ ¬ batch 1 0 [] [1,2,3] := by
  exact ⟨rfl, fun h => (top_one_leak 0).2
    (batch_monotone (ys := [1]) (zs := [2,3]) h)⟩

/-! ## E2M1 nearest-even

The input magnitude is x/d and the reconstructed value is level/2.
The low mantissa bit supplies the tie penalty. The squared residual is
integral, so doubling it separates distinct distances even after adding
one penalty bit.
-/

inductive Code where
  | z | half | one | oneHalf | two | three | four | six

open Code

def level : Code → Int
  | z => 0
  | half => 1
  | one => 2
  | oneHalf => 3
  | two => 4
  | three => 6
  | four => 8
  | six => 12

def lsb : Code → Int
  | z | one | two | four => 0
  | half | oneHalf | three | six => 1

def error (x d : Int) (a : Code) := sq (2*x-d*level a)
def score (x d : Int) (a : Code) := 2*error x d a + lsb a

def closer (x d : Int) (a b : Code) := if score x d a ≤ score x d b then a else b

def rtne (x d : Int) :=
  let pick := closer x d
  pick (pick (pick z half) (pick one oneHalf))
    (pick (pick two three) (pick four six))

theorem penalty_bounds (a : Code) : 0 ≤ lsb a ∧ lsb a ≤ 1 := by
  cases a <;> decide

theorem score_nonnegative (x d : Int) (a : Code) : 0 ≤ score x d a :=
  ile_add_nonneg (imul_nonneg_af (by decide) (isq_nonneg_af _)) (penalty_bounds a).1

theorem closer_left (x d : Int) (a b : Code) :
    score x d (closer x d a b) ≤ score x d a := by
  unfold closer
  by_cases h : score x d a ≤ score x d b
  · rw [ite_eq_left h]; exact ile_refl_af _
  · rw [ite_eq_right h]
    exact (ile_total _ _).resolve_left h

theorem closer_right (x d : Int) (a b : Code) :
    score x d (closer x d a b) ≤ score x d b := by
  unfold closer
  by_cases h : score x d a ≤ score x d b
  · rw [ite_eq_left h]; exact h
  · rw [ite_eq_right h]; exact ile_refl_af _

theorem rtne_optimal (x d : Int) (a : Code) :
    score x d (rtne x d) ≤ score x d a := by
  let p := closer x d
  have tree (i j k l : Code) :
      score x d (p (p i j) (p k l)) ≤ score x d i ∧
      score x d (p (p i j) (p k l)) ≤ score x d j ∧
      score x d (p (p i j) (p k l)) ≤ score x d k ∧
      score x d (p (p i j) (p k l)) ≤ score x d l := by
    have left := closer_left x d (p i j) (p k l)
    have right := closer_right x d (p i j) (p k l)
    exact ⟨ile_trans_af left (closer_left ..), ile_trans_af left (closer_right ..),
      ile_trans_af right (closer_left ..), ile_trans_af right (closer_right ..)⟩
  have lo := tree z half one oneHalf
  have hi := tree two three four six
  have l := closer_left x d (p (p z half) (p one oneHalf)) (p (p two three) (p four six))
  have r := closer_right x d (p (p z half) (p one oneHalf)) (p (p two three) (p four six))
  cases a
  · exact ile_trans_af l lo.1
  · exact ile_trans_af l lo.2.1
  · exact ile_trans_af l lo.2.2.1
  · exact ile_trans_af l lo.2.2.2
  · exact ile_trans_af r hi.1
  · exact ile_trans_af r hi.2.1
  · exact ile_trans_af r hi.2.2.1
  · exact ile_trans_af r hi.2.2.2

theorem error_priority {x d : Int} {a b : Code} (h : score x d a ≤ score x d b) :
    error x d a ≤ error x d b := by
  have lower := iadd_le_iadd_af (ile_refl_af (2*error x d a)) (penalty_bounds a).1
  have upper := iadd_le_iadd_af (ile_refl_af (2*error x d b)) (penalty_bounds b).2
  rw [iadd_zero] at lower
  have g := ile_trans_af (ile_trans_af lower h) upper
  rcases ile_total (error x d a) (error x d b) with ok|rev
  · exact ok
  · rcases (izdiff_le_iff_nonneg _ _).mp rev with ⟨n,f⟩
    cases n with
    | zero => rw [f, show Int.ofNat 0 = 0 from rfl, iadd_zero]; exact ile_refl_af _
    | succ n =>
      rw [f, imul_add] at g
      have p : 1 < 2*Int.ofNat (n+1) := by
        apply (ilt_iff_exists_succ _ _).mpr
        refine ⟨n+n, ?_⟩
        rw [itwo_mul]
        change Int.ofNat ((n+1)+(n+1)) = Int.ofNat (1+(n+n+1))
        rw [nat_four_swap, Nat.add_comm 1 (n+n+1), Nat.add_assoc]
      apply False.elim
      apply exclude_le p
      rcases (izdiff_le_iff_nonneg _ _).mp g with ⟨m,r⟩
      rw [iadd_assoc] at r
      exact (izdiff_le_iff_nonneg _ _).mpr ⟨m,iadd_left_cancel r⟩

theorem nearest (x d : Int) (a : Code) : error x d (rtne x d) ≤ error x d a :=
  error_priority (rtne_optimal x d a)

theorem even_at_tie {x d : Int} {a : Code}
    (h : error x d (rtne x d) = error x d a) (he : lsb a = 0) :
    lsb (rtne x d) = 0 := by
  have e := rtne_optimal x d a
  unfold score at e
  rw [h, he] at e
  rcases (izdiff_le_iff_nonneg _ _).mp e with ⟨k,r⟩
  rw [iadd_assoc] at r
  exact ile_antisymm ((izdiff_le_iff_nonneg _ _).mpr ⟨k,iadd_left_cancel r⟩)
    (penalty_bounds _).1

theorem error_factor (x d : Int) (a b : Code) :
    error x d a - error x d b = d*(level b-level a)*(4*x-d*(level a+level b)) := by
  let i := level a
  let j := level b
  exact
    poly_eq_of_norm (values [x, d, i, j])
      ((2*var 0-var 1*var 2)*(2*var 0-var 1*var 2)-(2*var 0-var 1*var 3)*(2*var 0-var 1*var 3))
      (var 1*(var 3-var 2)*(4*var 0-var 1*(var 2+var 3))) rfl

theorem midpoint_tie {x d : Int} {a b : Code} (h : 4*x = d*(level a+level b)) :
    error x d a = error x d b := by
  apply isub_eq_zero_iff.mp
  rw [error_factor, h, isub_self, imul_zero]

theorem strict_side {x d : Int} {a b : Code} (hd : 0 < d)
    (hab : level a < level b) (h : d*(level a+level b) < 4*x) :
    error x d b < error x d a := by
  apply lt_of_gap
  rw [error_factor]
  exact imul_pos_af (imul_pos_af hd (gap_pos hab)) (gap_pos h)

theorem dyadic_rescale (x d s : Int) (a : Code) :
    error (s*x) (s*d) a = sq s * error x d a := by
  unfold error
  rw [← imul_assoc, imul_comm 2 s, imul_assoc, imul_assoc s d, ← imul_sub]
  exact imul_four_swap ..

theorem exact_reconstruction (d : Int) (a : Code) :
    error (d*level a) (2*d) (rtne (d*level a) (2*d)) = 0 := by
  have e := nearest (d*level a) (2*d) a
  have z : error (d*level a) (2*d) a = 0 := by
    unfold error
    rw [imul_assoc, isub_self]; rfl
  rw [z] at e
  exact ile_antisymm e (isq_nonneg_af _)

theorem signed_error (x d : Int) (a : Code) :
    sq (2*(-x)-d*(-level a)) = error x d a := by
  let i := level a
  exact
    poly_eq_of_norm (values [x, d, i])
      ((2*(-var 0)-var 1*(-var 2))*(2*(-var 0)-var 1*(-var 2)))
      ((2*var 0-var 1*var 2)*(2*var 0-var 1*var 2)) rfl

/-- All seven midpoints, including both changes of exponent. -/
theorem tie_table :
    rtne 1 4 = z ∧ rtne 3 4 = one ∧ rtne 5 4 = one ∧ rtne 7 4 = two ∧
    rtne 5 2 = two ∧ rtne 7 2 = four ∧ rtne 5 1 = four :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem flush_and_saturate :
    rtne 1 8 = z ∧ rtne 3 8 = half ∧ rtne 21 4 = six ∧ rtne 32 1 = six :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem even_code_not_even_level :
    level three = 2*3 ∧ lsb three = 1 ∧ rtne 7 2 ≠ three := by
  refine ⟨rfl,rfl,?_⟩
  intro e
  cases e

/-! ## Walsh–Hadamard butterflies

The type of a block at depth n has exactly 2^n integer coordinates.
The construction applies the same sum and difference gates at every
depth and does not assume an orthogonality certificate.
-/

def Block : Nat → Type
  | 0 => Int
  | n+1 => Block n × Block n

def lin (a b : Int) : (n : Nat) → Block n → Block n → Block n
  | 0, x, y => a*(show Int from x)+b*(show Int from y)
  | n+1, x, y => (lin a b n x.1 y.1, lin a b n x.2 y.2)

def stretch (a : Int) : (n : Nat) → Block n → Block n
  | 0, x => a*(show Int from x)
  | n+1, x => (stretch a n x.1, stretch a n x.2)

def inner : (n : Nat) → Block n → Block n → Int
  | 0, x, y => (show Int from x)*(show Int from y)
  | n+1, x, y => inner n x.1 y.1 + inner n x.2 y.2

def had : (n : Nat) → Block n → Block n
  | 0, x => x
  | n+1, x =>
    let u := had n x.1
    let v := had n x.2
    (lin 1 1 n u v, lin 1 (-1) n u v)

theorem linear_exchange (a b c d : Int) (n : Nat) (x y u v : Block n) :
    lin a b n (lin c d n x y) (lin c d n u v) =
      lin c d n (lin a b n x u) (lin a b n y v) := by
  induction n with
  | zero =>
    let i : Int := x
    let j : Int := y
    let k : Int := u
    let l : Int := v
    exact
      poly_eq_of_norm (values [a, b, c, d, i, j, k, l])
        (var 0*(var 2*var 4+var 3*var 5)+var 1*(var 2*var 6+var 3*var 7))
        (var 2*(var 0*var 4+var 1*var 6)+var 3*(var 0*var 5+var 1*var 7)) rfl
  | succ n ih =>
    change (lin a b n (lin c d n x.1 y.1) (lin c d n u.1 v.1),
      lin a b n (lin c d n x.2 y.2) (lin c d n u.2 v.2)) = _
    rw [ih, ih]
    rfl

theorem linear_stretch (a b c : Int) (n : Nat) (x y : Block n) :
    lin a b n (stretch c n x) (stretch c n y) = stretch c n (lin a b n x y) := by
  induction n with
  | zero =>
    let i : Int := x
    let j : Int := y
    exact
      poly_eq_of_norm (values [a, b, c, i, j])
        (var 0*(var 2*var 3)+var 1*(var 2*var 4))
        (var 2*(var 0*var 3+var 1*var 4)) rfl
  | succ n ih =>
    change (lin a b n (stretch c n x.1) (stretch c n y.1),
      lin a b n (stretch c n x.2) (stretch c n y.2)) = _
    rw [ih, ih]
    rfl

theorem had_linear (a b : Int) (n : Nat) (x y : Block n) :
    had n (lin a b n x y) = lin a b n (had n x) (had n y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [had, lin]
    dsimp only
    rw [ih, ih, linear_exchange 1 1, linear_exchange 1 (-1)]
    rfl

theorem had_stretch (a : Int) (n : Nat) (x : Block n) :
    had n (stretch a n x) = stretch a n (had n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [had, stretch]
    dsimp only
    rw [ih, ih, linear_stretch, linear_stretch]
    rfl

theorem stretch_twice (a b : Int) (n : Nat) (x : Block n) :
    stretch a n (stretch b n x) = stretch (a*b) n x := by
  induction n with
  | zero => exact (imul_assoc _ _ _).symm
  | succ n ih =>
    change (stretch a n (stretch b n x.1), stretch a n (stretch b n x.2)) = _
    rw [ih, ih]
    rfl

theorem butterfly_inverse (n : Nat) (x y : Block n) :
    lin 1 1 n (lin 1 1 n x y) (lin 1 (-1) n x y) = stretch 2 n x ∧
    lin 1 (-1) n (lin 1 1 n x y) (lin 1 (-1) n x y) = stretch 2 n y := by
  induction n with
  | zero =>
    let i : Int := x
    let j : Int := y
    constructor
    · exact
        poly_eq_of_norm (values [i, j])
          (1*(1*var 0+1*var 1)+1*(1*var 0+(-1)*var 1))
          (2*var 0) rfl
    · exact
        poly_eq_of_norm (values [i, j])
          (1*(1*var 0+1*var 1)+(-1)*(1*var 0+(-1)*var 1))
          (2*var 1) rfl
  | succ n ih =>
    have a := ih x.1 y.1
    have b := ih x.2 y.2
    dsimp only [lin, stretch]
    rw [a.1, a.2, b.1, b.2]
    exact ⟨rfl,rfl⟩

theorem had_twice (n : Nat) (x : Block n) :
    had n (had n x) = stretch (power 2 n) n x := by
  induction n with
  | zero => exact (ione_mul _).symm
  | succ n ih =>
    rw [had, had]
    dsimp only
    rw [had_linear, had_linear, ih, ih, (butterfly_inverse ..).1, (butterfly_inverse ..).2,
      stretch_twice, stretch_twice, imul_comm 2]
    rfl

theorem block_symmetry (n : Nat) (x y : Block n) : inner n x y = inner n y x := by
  induction n with
  | zero => exact imul_comm ..
  | succ n ih => rw [inner, inner, ih x.1, ih x.2]

theorem linear_inner (a b : Int) (n : Nat) (x y u : Block n) :
    inner n (lin a b n x y) u = a*inner n x u + b*inner n y u := by
  induction n with
  | zero =>
    let i : Int := x
    let j : Int := y
    let k : Int := u
    exact
      poly_eq_of_norm (values [a, b, i, j, k])
        ((var 0*var 2+var 1*var 3)*var 4)
        (var 0*(var 2*var 4)+var 1*(var 3*var 4)) rfl
  | succ n ih =>
    rw [inner, lin]
    dsimp only
    rw [ih, ih, iadd_four_swap, ← imul_add, ← imul_add]
    rfl

theorem butterfly_pair (n : Nat) (x y u v : Block n) :
    inner n (lin 1 1 n x y) (lin 1 1 n u v) +
    inner n (lin 1 (-1) n x y) (lin 1 (-1) n u v) =
      2*(inner n x u + inner n y v) := by
  rw [linear_inner, linear_inner, block_symmetry n x, block_symmetry n y,
      block_symmetry n x, block_symmetry n y, linear_inner, linear_inner, linear_inner,
      linear_inner, block_symmetry n x, block_symmetry n y]
  let a := inner n u x
  let b := inner n v x
  let c := inner n u y
  let d := inner n v y
  exact
    poly_eq_of_norm (values [a, b, c, d])
      (1*(1*var 0+1*var 1)+1*(1*var 2+1*var 3)+(1*(1*var 0+(-1)*var 1)+(-1)*(1*var 2+(-1)*var 3)))
      (2*(var 0+var 3)) rfl

theorem had_pair (n : Nat) (x y : Block n) :
    inner n (had n x) (had n y) = power 2 n * inner n x y := by
  induction n with
  | zero => exact (ione_mul _).symm
  | succ n ih =>
    rw [inner, had, had]
    dsimp only
    rw [butterfly_pair, ih, ih, ← imul_add, ← imul_assoc, imul_comm 2]
    rfl

theorem had_orthogonal (n : Nat) (x y : Block n) :
    inner n (had n x) (had n y) = 0 ↔ inner n x y = 0 := by
  rw [had_pair]
  have h := pos_ne (scale_positive (a := 2) (by decide) n)
  exact ⟨fun e => imul_cancel_ne_zero_af h (e.trans (imul_zero _).symm),
    fun e => by rw [e, imul_zero]⟩

theorem block_nonnegative (n : Nat) (x : Block n) : 0 ≤ inner n x x := by
  induction n with
  | zero => exact isq_nonneg_af _
  | succ n ih => exact ile_add_nonneg (ih _) (ih _)

theorem had16_norm (x : Block 4) : inner 4 (had 4 x) (had 4 x) = 16 * inner 4 x x :=
  had_pair 4 x x

theorem stretch_pair (a : Int) (n : Nat) (x y : Block n) :
    inner n (stretch a n x) (stretch a n y) = sq a * inner n x y := by
  induction n with
  | zero => exact imul_four_swap a x a y
  | succ n ih =>
    rw [inner, stretch, stretch]
    dsimp only
    rw [ih, ih, ← imul_add]
    rfl

theorem had16_normalized (x y : Block 4) (h : had 4 x = stretch 4 4 y) :
    inner 4 x x = inner 4 y y := by
  have e := had16_norm x
  rw [h, stretch_pair] at e
  exact imul_cancel_ne_zero_af (by decide : (16:Int) ≠ 0) e.symm

/-! ## Variable-length supervised fine-tuning

Each row contains a microbatch token count and its mean gradient on a
common integer scale. The sign of the discrepancy is token mean minus
mean of means when both normalizing totals are positive.
-/

def count (is : List I) := total is (fun _ => 1)

def discrepancy (is : List I) (len grad : Row I) :=
  count is * dot is len grad - total is len * total is grad

theorem sum_constant (is : List I) (a : Int) :
    total is (fun _ => a) = a * count is := by
  unfold count
  rw [← total_scale]
  exact total_congr is (fun _ => (imul_one a).symm)

theorem sum_difference (is : List I) (x y : Row I) :
    total is (fun i => x i - y i) = total is x - total is y := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change x i - y i + total is (fun j => x j-y j) =
      x i + total is x - (y i + total is y)
    rw [ih, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, ineg_add,
      iadd_four_swap]

theorem equal_lengths (is : List I) (a : Int) (grad : Row I) :
    discrepancy is (fun _ => a) grad = 0 := by
  unfold discrepancy dot
  rw [total_scale, sum_constant, ← imul_assoc, imul_comm (count is), isub_self]

theorem equal_means (is : List I) (a : Int) (len : Row I) :
    discrepancy is len (fun _ => a) = 0 := by
  unfold discrepancy
  rw [dot_comm, imul_comm (total is len)]
  exact equal_lengths ..

theorem shift_means (is : List I) (a : Int) (len grad : Row I) :
    discrepancy is len (fun i => grad i+a) = discrepancy is len grad := by
  unfold discrepancy dot
  have h : total is (fun i => len i * (grad i+a)) =
      total is (fun i => len i * grad i) + a*total is len := by
    rw [← total_scale, ← total_add]
    exact total_congr is (fun i => by rw [imul_add, imul_comm a])
  rw [h, total_add, sum_constant]
  let c := count is
  let w := total is (fun i => len i * grad i)
  let l := total is len
  let g := total is grad
  exact
    poly_eq_of_norm (values [c, w, a, l, g])
      (var 0*(var 1+var 2*var 3)-var 3*(var 4+var 2*var 0))
      (var 0*var 1-var 3*var 4) rfl

theorem duplicate_tokens (is : List I) (a : Int) (len grad : Row I) :
    discrepancy is (scaled a len) grad = a * discrepancy is len grad := by
  unfold discrepancy
  rw [pair_scaled]
  change count is * (a * dot is len grad) -
    total is (fun i => a * len i) * total is grad = _
  rw [total_scale, imul_sub, ← imul_assoc, imul_comm (count is), imul_assoc, imul_assoc]

theorem centered_cross (is : List I) (len grad : Row I) (a b : Int) :
    total is (fun i => (len i-a)*(grad i-b)) =
    dot is len grad - b*total is len - a*total is grad + a*b*count is := by
  rw [← sum_constant, ← total_scale, ← total_scale]
  unfold dot
  rw [← sum_difference, ← sum_difference, ← total_add]
  apply total_congr
  intro i
  let x := len i
  let y := grad i
  exact
    poly_eq_of_norm (values [x, y, a, b])
      ((var 0-var 2)*(var 1-var 3))
      (var 0*var 1-var 3*var 0-var 2*var 1+var 2*var 3) rfl

theorem centered_bias (is : List I) (len grad : Row I) {a : Int}
    (h : total is len = a * count is) (b : Int) :
    count is * total is (fun i => (len i-a)*(grad i-b)) = discrepancy is len grad := by
  unfold discrepancy
  rw [centered_cross, h]
  let w := dot is len grad
  let c := count is
  let g := total is grad
  exact
    poly_eq_of_norm (values [c, w, a, b, g])
      (var 0*(var 1-var 3*(var 2*var 0)-var 2*var 4+var 2*var 3*var 0))
      (var 0*var 1-var 2*var 0*var 4) rfl

theorem pairwise_bias (is : List I) (len grad : Row I) :
    total is (fun j => total is (fun i => (len i-len j)*(grad i-grad j))) =
      2*discrepancy is len grad := by
  have e (j : I) : total is (fun i => (len i-len j)*(grad i-grad j)) =
      dot is len grad - total is len * grad j - total is grad * len j +
      count is * (len j * grad j) := by
    rw [centered_cross, imul_comm (grad j), imul_comm (len j), imul_comm (len j * grad j)]
  rw [total_congr is e, total_add, sum_difference, sum_difference, sum_constant,
      total_scale, total_scale, total_scale]
  let c := count is
  let l := total is len
  let w := dot is len grad
  let g := total is grad
  exact
    poly_eq_of_norm (values [c, w, l, g])
      (var 1*var 0-var 2*var 3-var 3*var 2+var 0*var 1)
      (2*(var 0*var 1-var 2*var 3)) rfl

theorem ordered_bias (is : List I) (len grad : Row I)
    (h : ∀ i j, 0 ≤ (len i-len j)*(grad i-grad j)) : 0 ≤ discrepancy is len grad := by
  have nn (f : Row I) (g : ∀ i, 0 ≤ f i) : 0 ≤ total is f :=
    (total_zero is) ▸ total_mono is g
  have t := nn _ (fun j => nn _ (fun i => h i j))
  rw [pairwise_bias, itwo_mul] at t
  rcases ile_total 0 (discrepancy is len grad) with ok|rev
  · exact ok
  · have z := ile_trans_af t (iadd_le_iadd_af rev (ile_refl_af _))
    rw [izero_add] at z
    exact z

theorem equal_objectives (is : List I) (len grad : Row I) :
    discrepancy is len grad = 0 ↔
    count is * dot is len grad = total is len * total is grad := isub_eq_zero_iff

def microBias (a b u v : Int) := 2*(a*u+b*v) - (a+b)*(u+v)

theorem two_microbatches (len grad : Row I) (i j : I) :
    discrepancy [i,j] len grad = microBias (len i) (len j) (grad i) (grad j) := by
  change 2 * (len i*grad i+(len j*grad j+0)) -
    (len i+(len j+0)) * (grad i+(grad j+0)) = _
  rw [iadd_zero, iadd_zero, iadd_zero]
  rfl

theorem microbias_factor (a b u v : Int) : microBias a b u v = (a-b)*(u-v) :=
  poly_eq_of_norm (values [a, b, u, v])
    (2*(var 0*var 2+var 1*var 3)-(var 0+var 1)*(var 2+var 3))
    ((var 0-var 1)*(var 2-var 3)) rfl

theorem microbias_zero {a b : Int} (h : a ≠ b) (u v : Int) :
    microBias a b u v = 0 ↔ u = v := by
  rw [microbias_factor]
  have n : a-b ≠ 0 := fun e => h (isub_eq_zero_iff.mp e)
  exact ⟨fun e => isub_eq_zero_iff.mp
    (imul_cancel_ne_zero_af n (e.trans (imul_zero _).symm)), fun e => by
      rw [e, isub_self, imul_zero]⟩

theorem microbias_positive {a b u v : Int} (l : b < a) (g : v < u) :
    0 < microBias a b u v := by
  rw [microbias_factor]
  exact imul_pos_af (gap_pos l) (gap_pos g)

theorem microbias_negative {a b u v : Int} (l : b < a) (g : u < v) :
    microBias a b u v < 0 := by
  apply lt_of_gap
  rw [microbias_factor, Int.sub_eq_add_neg, izero_add, ← imul_neg,
      show u-v = u + -v from rfl, ineg_add, ineg_neg, iadd_comm (-u)]
  exact imul_pos_af (gap_pos l) (gap_pos g)

theorem microbias_bound (a b u v : Int) :
    2*microBias a b u v ≤ sq (a-b)+sq (u-v) := by
  apply ile_of_sub_nonneg
  rw [microbias_factor]
  have e (x y : Int) : sq x + sq y - 2*(x*y) = sq (x-y) :=
    poly_eq_of_norm (values [x, y])
      (var 0*var 0+var 1*var 1-2*(var 0*var 1))
      ((var 0-var 1)*(var 0-var 1)) rfl
  rw [e]
  exact isq_nonneg_af _

theorem unnormalized_bias (a b p q : Int) :
    2*a*b*(p+q) - (a+b)*(b*p+a*q) = (a-b)*(b*p-a*q) :=
  poly_eq_of_norm (values [a, b, p, q])
    (2*var 0*var 1*(var 2+var 3)-(var 0+var 1)*(var 1*var 2+var 0*var 3))
    ((var 0-var 1)*(var 1*var 2-var 0*var 3)) rfl

theorem weighted_variance (a b u v : Int) :
    (a+b)*(a*sq u+b*sq v)-sq (a*u+b*v) = a*b*sq (u-v) :=
  poly_eq_of_norm (values [a, b, u, v])
    ((var 0+var 1)*(var 0*(var 2*var 2)+var 1*(var 3*var 3))-(var 0*var 2+var 1*var 3)*(var 0*var
      2+var 1*var 3))
    (var 0*var 1*((var 2-var 3)*(var 2-var 3))) rfl

theorem reversal_window (a b u v : Int) :
    0 < u + -v ∧ a*u + b*(-v) < 0 ↔ v < u ∧ a*u < b*v := by
  rw [imul_neg]
  constructor
  · rintro ⟨p,q⟩
    have g := gap_pos q
    rw [Int.sub_eq_add_neg, izero_add, ineg_add, ineg_neg, iadd_comm] at g
    exact ⟨lt_of_gap p,lt_of_gap g⟩
  · rintro ⟨p,q⟩
    refine ⟨gap_pos p, lt_of_gap ?_⟩
    rw [Int.sub_eq_add_neg, izero_add, ineg_add, ineg_neg, iadd_comm]
    exact gap_pos q

theorem gradient_sign_reversal {n r : Int} (hn : 0 < n) (hr : 0 < r) :
    0 < 3*r + -(2*r) ∧ n*(3*r) + (2*n)*(-(2*r)) < 0 := by
  apply (reversal_window ..).mpr
  have e : 3*r-2*r = r :=
    poly_eq_of_norm (values [r])
      (3*var 0-2*var 0)
      (var 0) rfl
  have f : 2*n*(2*r)-n*(3*r) = n*r :=
    poly_eq_of_norm (values [n, r])
      (2*var 0*(2*var 1)-var 0*(3*var 1))
      (var 0*var 1) rfl
  exact ⟨lt_of_gap (e.symm ▸ hr), lt_of_gap (f.symm ▸ imul_pos_af hn hr)⟩

end ExactCert7.Decoding
