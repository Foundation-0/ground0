-- SPDX-License-Identifier: Apache-2.0
import OnlineSoftmaxMonoidCore

/-!
# Tropical products, dual certificates and finite ranks

An infinite tropical cost is represented separately from integer costs.
The same finite index types are used for path minima and linear systems.
The rank calculations count edges or ground elements only once per position.
-/
namespace ExactCert3.Tropical

variable {x y z : Int}

theorem meet_idem (x : Int) : min x x = x := min_left (ile_refl_af x)

theorem meet_bounds (x y : Int) : min x y ≤ x ∧ min x y ≤ y := by
  cases ile_total x y with
  | inl h => rw [min_left h]; exact ⟨ile_refl_af x, h⟩
  | inr h => rw [min_right h]; exact ⟨h, ile_refl_af y⟩

theorem join_bounds (x y : Int) : x ≤ max x y ∧ y ≤ max x y := by
  cases ile_total x y with
  | inl h => rw [Online.peak_right h]; exact ⟨h, ile_refl_af y⟩
  | inr h => rw [Online.peak_left h]; exact ⟨ile_refl_af x, h⟩

theorem meet_mono {a b : Int} (h : x ≤ a) (g : y ≤ b) : min x y ≤ min a b :=
  shared_glb (ile_trans_af (meet_bounds x y).1 h) (ile_trans_af (meet_bounds x y).2 g)

theorem meet_assoc (x y z : Int) : min (min x y) z = min x (min y z) := by
  have a := meet_bounds x y
  have b := meet_bounds y z
  have c := meet_bounds (min x y) z
  have d := meet_bounds x (min y z)
  exact ile_antisymm
    (shared_glb (ile_trans_af c.1 a.1) (shared_glb (ile_trans_af c.1 a.2) c.2))
    (shared_glb (shared_glb d.1 (ile_trans_af d.2 b.1)) (ile_trans_af d.2 b.2))

theorem min_plus_left (x y z : Int) : x + min y z = min (x + y) (x + z) := by
  rw [iadd_comm, ← shared_shift, iadd_comm y x, iadd_comm z x]

theorem max_plus_left (x y z : Int) : x + max y z = max (x + y) (x + z) := by
  rw [iadd_comm, ← Online.peak_shift, iadd_comm y x, iadd_comm z x]

theorem sorted_sum (x y : Int) : min x y + max x y = x + y := by
  cases ile_total x y with
  | inl h => rw [min_left h, Online.peak_right h]
  | inr h => rw [min_right h, Online.peak_left h, iadd_comm]

theorem meet_absorption (x y : Int) : min x (max x y) = x :=
  min_left (join_bounds x y).1

theorem join_absorption (x y : Int) : max x (min x y) = x :=
  Online.peak_left (meet_bounds x y).1

theorem negate_order (h : x ≤ y) : -y ≤ -x := by
  have t := iadd_le_iadd_af h (ile_refl_af (-x + -y))
  rw [← iadd_assoc, iadd_neg_right, izero_add, iadd_comm (-x), ← iadd_assoc,
    iadd_neg_right, izero_add] at t
  exact t

theorem negative_meet (x y : Int) : -(min x y) = max (-x) (-y) := by
  cases ile_total x y with
  | inl h => rw [min_left h, Online.peak_left (negate_order h)]
  | inr h => rw [min_right h, Online.peak_right (negate_order h)]

theorem negative_join (x y : Int) : -(max x y) = min (-x) (-y) := by
  cases ile_total x y with
  | inl h => rw [Online.peak_right h, min_right (negate_order h)]
  | inr h => rw [Online.peak_left h, min_left (negate_order h)]

/- Neither tropical sum has an identity in the integers. Adjoin an
   unreachable state, +∞ for minimum and -∞ for maximum. -/
abbrev Cost := Option Int

def choose (op : Int → Int → Int) : Cost → Cost → Cost
  | none, b => b
  | some a, none => some a
  | some a, some b => some (op a b)

def extend : Cost → Cost → Cost
  | some a, some b => some (a + b)
  | none, _ => none
  | some _, none => none

theorem infinity_zero (op : Int → Int → Int) (a : Cost) :
    choose op none a = a ∧ choose op a none = a := by cases a <;> exact ⟨rfl,rfl⟩

theorem infinity_absorbs (a : Cost) : extend a none = none ∧ extend none a = none := by
  cases a <;> exact ⟨rfl,rfl⟩

theorem extend_unit (a : Cost) : extend (some 0) a = a ∧ extend a (some 0) = a := by
  cases a with
  | none => exact ⟨rfl,rfl⟩
  | some x => exact ⟨congrArg some (izero_add x), congrArg some (iadd_zero x)⟩

theorem extend_comm (a b : Cost) : extend a b = extend b a := by
  cases a <;> cases b <;> first | rfl | exact congrArg some (iadd_comm _ _)

theorem extend_assoc (a b c : Cost) : extend (extend a b) c = extend a (extend b c) := by
  cases a <;> cases b <;> cases c <;> first | rfl | exact congrArg some (iadd_assoc _ _ _)

theorem choose_comm {op : Int → Int → Int} (h : ∀ a b, op a b = op b a) (a b : Cost) :
    choose op a b = choose op b a := by
  cases a <;> cases b <;> first | rfl | exact congrArg some (h _ _)

theorem choose_idem {op : Int → Int → Int} (h : ∀ a, op a a = a) (a : Cost) :
    choose op a a = a := by
  cases a <;> first | rfl | exact congrArg some (h _)

theorem choose_assoc {op : Int → Int → Int} (h : ∀ a b c, op (op a b) c = op a (op b c))
    (a b c : Cost) : choose op (choose op a b) c = choose op a (choose op b c) := by
  cases a <;> cases b <;> cases c <;> first | rfl | exact congrArg some (h _ _ _)

theorem extend_distributes {op : Int → Int → Int}
    (h : ∀ a b c, a + op b c = op (a + b) (a + c)) (a b c : Cost) :
    extend a (choose op b c) = choose op (extend a b) (extend a c) := by
  cases a <;> cases b <;> cases c <;> first | rfl | exact congrArg some (h _ _ _)

/-! ## Shortest paths and potentials -/

inductive Pair where | a | b
inductive Triple where | a | b | c

variable {I J : Type}

structure Minimum (I : Type) where
  val : (I → Int) → Int
  lower : ∀ f i, val f ≤ f i
  best : ∀ f z, (∀ i, z ≤ f i) → z ≤ val f

def two : Minimum Pair where
  val f := min (f .a) (f .b)
  lower f i := by cases i
                  · exact (meet_bounds _ _).1
                  · exact (meet_bounds _ _).2
  best _ _ h := shared_glb (h .a) (h .b)

def three : Minimum Triple where
  val f := min (f .a) (min (f .b) (f .c))
  lower f i := by
    cases i with
    | a => exact (meet_bounds _ _).1
    | b => exact ile_trans_af (meet_bounds _ _).2 (meet_bounds _ _).1
    | c => exact ile_trans_af (meet_bounds _ _).2 (meet_bounds _ _).2
  best _ _ h := shared_glb (h .a) (shared_glb (h .b) (h .c))

abbrev Matrix (I : Type) := I → I → Int

variable (L : Minimum I)

def product (A B : Matrix I) (i j : I) := L.val (fun t => A i t + B t j)

theorem via_bound (A B : Matrix I) (i j k : I) : product L A B i j ≤ A i k + B k j :=
  L.lower _ k

theorem product_mono {A B C D : Matrix I} (h : ∀ i j, A i j ≤ C i j)
    (g : ∀ i j, B i j ≤ D i j) (i j : I) : product L A B i j ≤ product L C D i j :=
  L.best _ _ (fun k => ile_trans_af (via_bound L A B i j k) (iadd_le_iadd_af (h i k) (g k j)))

theorem product_transpose (A B : Matrix I) (i j : I) :
    product L A B j i = product L (fun s t => B t s) (fun s t => A t s) i j := by
  apply ile_antisymm
  · apply L.best
    intro k
    rw [iadd_comm]
    exact via_bound L A B j i k
  · apply L.best
    intro k
    rw [iadd_comm]
    exact via_bound L _ _ i j k

theorem shift_lower_left {f : I → Int} {u v : Int} (h : ∀ t, u ≤ v + f t) :
    u ≤ v + L.val f := by
  have m : -v + u ≤ L.val f := by
    apply L.best
    intro t
    have g := iadd_le_iadd_af (ile_refl_af (-v)) (h t)
    rw [← iadd_assoc, iadd_neg_left, izero_add] at g
    exact g
  have g := iadd_le_iadd_af (ile_refl_af v) m
  rw [← iadd_assoc, iadd_neg_right, izero_add] at g
  exact g

theorem shift_lower_right {f : I → Int} {u v : Int} (h : ∀ t, u ≤ f t + v) :
    u ≤ L.val f + v := by
  rw [iadd_comm]
  apply shift_lower_left L
  intro t
  rw [iadd_comm]
  exact h t

theorem product_assoc (A B C : Matrix I) (i j : I) :
    product L (product L A B) C i j = product L A (product L B C) i j := by
  apply ile_antisymm
  · apply L.best
    intro s
    apply shift_lower_left L
    intro t
    rw [← iadd_assoc]
    exact ile_trans_af (via_bound L _ C i j t)
      (iadd_le_iadd_af (via_bound L A B i t s) (ile_refl_af _))
  · apply L.best
    intro t
    apply shift_lower_right L
    intro s
    rw [iadd_assoc]
    exact ile_trans_af (via_bound L A _ i j s)
      (iadd_le_iadd_af (ile_refl_af _) (via_bound L B C s j t))

theorem min_matrix2_assoc (A B C : Matrix Pair) (i j : Pair) :
    product two (product two A B) C i j = product two A (product two B C) i j :=
  product_assoc two A B C i j

theorem min_matrix3_assoc (A B C : Matrix Triple) (i j : Triple) :
    product three (product three A B) C i j = product three A (product three B C) i j :=
  product_assoc three A B C i j

def opposite (A : Matrix I) (i j : I) := -A i j

def longest (A B : Matrix I) := opposite (product L (opposite A) (opposite B))

theorem max_matrix2 (A B : Matrix Pair) (i j : Pair) :
    longest two A B i j = max (A i .a + B .a j) (A i .b + B .b j) := by
  change -(min (-A i .a + -B .a j) (-A i .b + -B .b j)) = _
  rw [negative_meet, ← ineg_add, ← ineg_add, ineg_neg, ineg_neg]

theorem max_matrix3 (A B : Matrix Triple) (i j : Triple) :
    longest three A B i j =
      max (A i .a + B .a j) (max (A i .b + B .b j) (A i .c + B .c j)) := by
  change -(min (-A i .a + -B .a j) (min (-A i .b + -B .b j) (-A i .c + -B .c j))) = _
  rw [negative_meet, negative_meet, ← ineg_add, ← ineg_add, ← ineg_add,
    ineg_neg, ineg_neg, ineg_neg]

theorem product_congr {A B C D : Matrix I} (h : ∀ i j, A i j = C i j)
    (g : ∀ i j, B i j = D i j) (i j : I) : product L A B i j = product L C D i j := by
  apply ile_antisymm
  · apply product_mono L <;> intro s t
    · rw [h]; exact ile_refl_af _
    · rw [g]; exact ile_refl_af _
  · apply product_mono L <;> intro s t
    · rw [h]; exact ile_refl_af _
    · rw [g]; exact ile_refl_af _

theorem longest_assoc (A B C : Matrix I) (i j : I) :
    longest L (longest L A B) C i j = longest L A (longest L B C) i j := by
  apply congrArg Neg.neg
  calc
    _ = product L (product L (opposite A) (opposite B)) (opposite C) i j :=
        product_congr L (fun _ _ => ineg_neg _) (fun _ _ => rfl) i j
    _ = _ := product_assoc L (opposite A) (opposite B) (opposite C) i j
    _ = _ := product_congr L (fun _ _ => rfl) (fun _ _ => (ineg_neg _).symm) i j

def permanent (A : Matrix Pair) := min (A .a .a + A .b .b) (A .a .b + A .b .a)

theorem permanent_choices (A : Matrix Pair) :
    permanent A ≤ A .a .a + A .b .b ∧ permanent A ≤ A .a .b + A .b .a :=
  meet_bounds _ _

theorem permanent_row_bound (A : Matrix Pair) :
    two.val (A .a) + two.val (A .b) ≤ permanent A :=
  shared_glb (iadd_le_iadd_af (two.lower _ .a) (two.lower _ .b))
    (iadd_le_iadd_af (two.lower _ .b) (two.lower _ .a))

theorem permanent_product (A B : Matrix Pair) :
    permanent (product two A B) ≤ permanent A + permanent B := by
  unfold permanent
  rw [← shared_shift, min_plus_left, min_plus_left]
  apply shared_glb <;> apply shared_glb
  · rw [iadd_four_swap]
    exact ile_trans_af (meet_bounds _ _).1
      (iadd_le_iadd_af (via_bound two A B .a .a .a) (via_bound two A B .b .b .b))
  · rw [iadd_four_swap]
    exact ile_trans_af (meet_bounds _ _).2
      (iadd_le_iadd_af (via_bound two A B .a .b .a) (via_bound two A B .b .a .b))
  · rw [iadd_comm (B .a .a), iadd_four_swap]
    exact ile_trans_af (meet_bounds _ _).2
      (iadd_le_iadd_af (via_bound two A B .a .b .b) (via_bound two A B .b .a .a))
  · rw [iadd_comm (B .a .b), iadd_four_swap]
    exact ile_trans_af (meet_bounds _ _).1
      (iadd_le_iadd_af (via_bound two A B .a .a .b) (via_bound two A B .b .b .a))

def reweight (w : Matrix I) (p : I → Int) (a b : I) := w a b + p a - p b

theorem reweight_pair (w v : Matrix I) (p : I → Int) (a b c : I) :
    reweight w p a b + reweight v p b c = w a b + v b c + p a - p c := by
  unfold reweight
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
    iadd_comm (v b c), ← iadd_assoc, iadd_assoc (w a b + p a),
    ← iadd_assoc (-p b), iadd_neg_left, izero_add, iadd_assoc (w a b), iadd_comm (p a),
    ← iadd_assoc]

theorem product_reweight (A B : Matrix I) (p : I → Int) (i j : I) :
    product L (reweight A p) (reweight B p) i j = reweight (product L A B) p i j := by
  unfold reweight
  rw [Int.sub_eq_add_neg, iadd_assoc]
  apply ile_antisymm
  · apply shift_lower_right L
    intro k
    rw [← iadd_assoc, ← Int.sub_eq_add_neg, ← reweight_pair A B p i k j]
    exact via_bound L _ _ i j k
  · apply L.best
    intro k
    change _ ≤ reweight A p i k + reweight B p k j
    rw [reweight_pair, Int.sub_eq_add_neg, iadd_assoc]
    exact iadd_le_iadd_af (via_bound L A B i j k) (ile_refl_af _)

def walk (w : Matrix I) (s : I) : List I → Int
  | [] => 0
  | t :: ts => w s t + walk w t ts

def finish (s : I) : List I → I
  | [] => s
  | t :: ts => finish t ts

theorem path_shift (w : Matrix I) (p : I → Int) (s : I) (ts : List I) :
    walk (reweight w p) s ts = walk w s ts + p s - p (finish s ts) := by
  induction ts generalizing s with
  | nil => exact ((congrArg (fun r => r - p s) (izero_add (p s))).trans (isub_self _)).symm
  | cons t ts ih =>
    change reweight w p s t + walk (reweight w p) t ts =
      w s t + walk w t ts + p s - p (finish t ts)
    rw [ih]
    exact reweight_pair w (fun _ _ => walk w t ts) p s t (finish t ts)

theorem closed_path {w : Matrix I} {p : I → Int} {s : I} {ts : List I}
    (h : finish s ts = s) : walk (reweight w p) s ts = walk w s ts := by
  rw [path_shift, h, Int.sub_eq_add_neg, iadd_assoc, iadd_neg_right, iadd_zero]

theorem cycle_two (w : Matrix I) (p : I → Int) (a b : I) :
    walk (reweight w p) a [b,a] = walk w a [b,a] :=
  closed_path (s := a) (ts := [b,a]) rfl

theorem cycle_three (w : Matrix I) (p : I → Int) (a b c : I) :
    walk (reweight w p) a [b,c,a] = walk w a [b,c,a] :=
  closed_path (s := a) (ts := [b,c,a]) rfl

theorem cycle_four (w : Matrix I) (p : I → Int) (a b c d : I) :
    walk (reweight w p) a [b,c,d,a] = walk w a [b,c,d,a] :=
  closed_path (s := a) (ts := [b,c,d,a]) rfl

theorem johnson_nonnegative (w : Matrix I) (p : I → Int) (i j : I) :
    0 ≤ reweight w p i j ↔ p j ≤ w i j + p i :=
  ⟨ile_of_sub_nonneg, isub_nonneg_of_le⟩

theorem path_monotone (w : Matrix I) (p : I → Int) (s : I) (us vs : List I)
    (ht : finish s us = finish s vs) (h : walk w s us ≤ walk w s vs) :
    walk (reweight w p) s us ≤ walk (reweight w p) s vs := by
  rw [path_shift, path_shift, ht, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  exact iadd_le_iadd_af (iadd_le_iadd_af h (ile_refl_af _)) (ile_refl_af _)

/-! ## Potentials as certificates -/

theorem reweight_self (w : Matrix I) (p : I → Int) (i : I) :
    reweight w p i i = w i i := by
  rw [reweight, Int.sub_eq_add_neg, iadd_assoc, iadd_neg_right, iadd_zero]

open PExpr in
theorem reweight_compose (w : Matrix I) (p q : I → Int) (i j : I) :
    reweight (reweight w p) q i j = reweight w (fun k => p k + q k) i j := by
  exact poly_eq_of_norm (values [w i j,p i,p j,q i,q j])
    (var 0+var 1-var 2+var 3-var 4) (var 0+(var 1+var 3)-(var 2+var 4)) rfl

theorem reweight_inverse (w : Matrix I) (p : I → Int) (i j : I) :
    reweight (reweight w p) (fun k => -p k) i j = w i j := by
  rw [reweight_compose, reweight, iadd_neg_right, iadd_neg_right, iadd_zero]
  exact (iadd_zero _)

theorem permanent_invariant (w : Matrix Pair) (p : Pair → Int) :
    permanent (reweight w p) = permanent w := by
  rw [permanent, reweight_self, reweight_self, reweight_pair, Int.sub_eq_add_neg,
      iadd_assoc (w .a .b + w .b .a), iadd_neg_right, iadd_zero]
  rfl

theorem permanent_transpose (w : Matrix Pair) :
    permanent (fun i j => w j i) = permanent w := by
  unfold permanent
  rw [iadd_comm (w .b .a)]

/-- A product can route both rows through a single intermediate vertex.
The tropical permanent inequality is therefore sometimes strict. -/
theorem permanent_strict :
    ∃ A B : Matrix Pair, permanent (product two A B) < permanent A + permanent B := by
  let w : Pair → Int := fun i => match i with | .a => 0 | .b => 1
  exact ⟨fun _ j => w j, fun i _ => w i, by decide⟩

theorem walk_nonnegative {w : Matrix I} (h : ∀ i j, 0 ≤ w i j) (s : I) (ts : List I) :
    0 ≤ walk w s ts := by
  induction ts generalizing s with
  | nil => exact ile_refl_af _
  | cons t ts ih => exact ile_add_nonneg (h s t) (ih t)

theorem potential_cycle_bound (w : Matrix I) (p : I → Int)
    (h : ∀ i j, p j ≤ w i j + p i) {s : I} {ts : List I} (e : finish s ts = s) :
    0 ≤ walk w s ts := by
  rw [← closed_path (w := w) (p := p) e]
  exact walk_nonnegative (fun i j => (johnson_nonnegative w p i j).mpr (h i j)) _ _

theorem negative_cycle_obstruction {w : Matrix I} {s : I} {ts : List I}
    (e : finish s ts = s) (bad : ¬ 0 ≤ walk w s ts) :
    ¬ ∃ p : I → Int, ∀ i j, p j ≤ w i j + p i := by
  rintro ⟨p,h⟩
  exact bad (potential_cycle_bound w p h e)

/-! ## List-indexed linear programs -/

open Finite

def onList : List I → (I → Prop) → Prop
  | [], _ => True
  | i :: is, P => P i ∧ onList is P

variable (is : List I) (js : List J)

theorem total_sub (f g : I → Int) :
    total is (fun i => f i - g i) = total is f - total is g := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change f i - g i + total is (fun t => f t - g t) = (f i + total is f) - (g i + total is g)
    rw [ih, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, ineg_add, iadd_four_swap]

theorem total_swap (f : I → J → Int) :
    total is (fun i => total js (f i)) = total js (fun j => total is (fun i => f i j)) := by
  induction is with
  | nil => exact (total_zero js).symm
  | cons i is ih =>
    exact (congrArg (total js (f i) + ·) ih).trans
      (total_add js (f i) (fun j => total is (fun s => f s j))).symm

theorem total_nonneg {f : I → Int} (h : onList is (fun i => 0 ≤ f i)) : 0 ≤ total is f := by
  induction is with
  | nil => exact ile_refl_af _
  | cons i is ih => exact ile_add_nonneg h.1 (ih h.2)

theorem sum_zero_iff (hx : 0 ≤ x) (hy : 0 ≤ y) : x + y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have k := iadd_le_iadd_af (ile_refl_af x) hy
    rw [iadd_zero, h] at k
    have z := ile_antisymm k hx
    rw [z, izero_add] at h
    exact ⟨z,h⟩
  · rintro ⟨a,b⟩
    rw [a, b, izero_add]

theorem total_zero_iff {f : I → Int} (h : onList is (fun i => 0 ≤ f i)) :
    total is f = 0 ↔ onList is (fun i => f i = 0) := by
  induction is with
  | nil => exact ⟨fun _ => True.intro, fun _ => rfl⟩
  | cons i is ih =>
    have k := sum_zero_iff (x := f i) h.1 (total_nonneg is (f := f) h.2)
    exact ⟨fun e => ⟨(k.mp e).1, (ih h.2).mp (k.mp e).2⟩,
      fun e => k.mpr ⟨e.1,(ih h.2).mpr e.2⟩⟩

theorem dot_sub (u v w : I → Int) : dot is u (fun i => v i - w i) = dot is u v - dot is u w :=
  (total_congr is (fun i => imul_sub (u i) (v i) (w i))).trans
    (total_sub is (fun i => u i * v i) (fun i => u i * w i))

def mv (A : I → J → Int) (v : J → Int) (i : I) := dot js (A i) v

def transpose (A : I → J → Int) (j : J) (i : I) := A i j

variable (A : I → J → Int) (b : I → Int) (c : J → Int) (u : J → Int) (v : I → Int)

theorem transpose_pairing : dot is v (mv js A u) = dot js u (mv is (transpose A) v) := by
  calc
    dot is v (mv js A u) = total is (fun i => total js (fun j => v i * (A i j * u j))) :=
      total_congr is (fun i => (total_scale js (v i) (fun j => A i j * u j)).symm)
    _ = _ := total_swap is js (fun i j => v i * (A i j * u j))
    _ = _ := by
      apply total_congr
      intro j
      unfold mv dot
      rw [← total_scale]
      apply total_congr
      intro i
      unfold transpose
      rw [imul_comm (v i), imul_comm (A i j) (u j), imul_assoc]

/-- Nonnegative multipliers and the associated one-sided inequalities. -/
def feasible (w d e : I → Int) := onList is (fun i => 0 ≤ w i ∧ d i ≤ e i)

def complementary (w d e : I → Int) := onList is (fun i => w i * (e i - d i) = 0)

theorem slack_nonnegative {w d e : I → Int} (h : feasible is w d e) :
    onList is (fun i => 0 ≤ w i * (e i - d i)) := by
  induction is with
  | nil => exact True.intro
  | cons i is ih => exact ⟨imul_nonneg_af h.1.1 (isub_nonneg_of_le h.1.2), ih h.2⟩

theorem duality_gap :
    dot js c u - dot is b v =
      dot js u (fun j => c j - mv is (transpose A) v j) +
      dot is v (fun i => mv js A u i - b i) := by
  rw [dot_sub, dot_sub, transpose_pairing is js A u v, dot_comm js c, dot_comm is b,
    Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, iadd_assoc, ← iadd_assoc (-_),
    iadd_neg_left, izero_add]

variable {is js A b c u v}

theorem weak_duality (hp : feasible is v b (mv js A u))
    (hd : feasible js u (mv is (transpose A) v) c) : dot is b v ≤ dot js c u := by
  apply ile_of_sub_nonneg
  rw [duality_gap is js A b c u v]
  exact ile_add_nonneg (total_nonneg js (slack_nonnegative js hd))
    (total_nonneg is (slack_nonnegative is hp))

theorem complementary_slackness (hp : feasible is v b (mv js A u))
    (hd : feasible js u (mv is (transpose A) v) c) :
    dot js c u = dot is b v ↔
      complementary js u (mv is (transpose A) v) c ∧ complementary is v b (mv js A u) := by
  have p := slack_nonnegative is hp
  have d := slack_nonnegative js hd
  have h := sum_zero_iff (total_nonneg js d) (total_nonneg is p)
  have g := duality_gap is js A b c u v
  constructor
  · intro e
    have t := h.mp (g.symm.trans (isub_eq_zero_iff.mpr e))
    exact ⟨(total_zero_iff js d).mp t.1, (total_zero_iff is p).mp t.2⟩
  · rintro ⟨r,s⟩
    exact isub_eq_zero_iff.mp (g.trans (h.mpr ⟨(total_zero_iff js d).mpr r,
      (total_zero_iff is p).mpr s⟩))

def rows2 : List Pair := [.a,.b]
def rows3 : List Triple := [.a,.b,.c]

theorem weak_duality2 {M : Matrix Pair} {x y b c : Pair → Int}
    (hp : feasible rows2 y b (mv rows2 M x)) (hd : feasible rows2 x (mv rows2 (transpose M) y) c) :
    dot rows2 b y ≤ dot rows2 c x :=
  weak_duality hp hd

theorem complementary2 {M : Matrix Pair} {x y b c : Pair → Int}
    (hp : feasible rows2 y b (mv rows2 M x)) (hd : feasible rows2 x (mv rows2 (transpose M) y) c) :
    dot rows2 c x = dot rows2 b y ↔ complementary rows2 x (mv rows2 (transpose M) y) c ∧
      complementary rows2 y b (mv rows2 M x) :=
  complementary_slackness hp hd

theorem weak_duality3 {M : Matrix Triple} {x y b c : Triple → Int}
    (hp : feasible rows3 y b (mv rows3 M x)) (hd : feasible rows3 x (mv rows3 (transpose M) y) c) :
    dot rows3 b y ≤ dot rows3 c x :=
  weak_duality hp hd

theorem complementary3 {M : Matrix Triple} {x y b c : Triple → Int}
    (hp : feasible rows3 y b (mv rows3 M x)) (hd : feasible rows3 x (mv rows3 (transpose M) y) c) :
    dot rows3 c x = dot rows3 b y ↔ complementary rows3 x (mv rows3 (transpose M) y) c ∧
      complementary rows3 y b (mv rows3 M x) :=
  complementary_slackness hp hd

/-! ## Uniform and partition ranks

Ground elements are Boolean coordinates. A list of coordinates can also be
used for a block of a partition. The size and submodularity arguments work
even when some blocks are empty.
-/

abbrev Mask (I : Type) := I → Bool
def sub (s t : Mask I) := ∀ i, s i = true → t i = true
def inter (s t : Mask I) : Mask I := fun i => s i && t i
def union (s t : Mask I) : Mask I := fun i => s i || t i
def bit : Bool → Int | false => 0 | true => 1
def card (g : List I) (s : Mask I) := total g (fun i => bit (s i))
def uniform (g : List I) (k : Nat) (s : Mask I) := min (.ofNat k : Int) (card g s)

variable (g : List I) (s t : Mask I) (k : Nat)

theorem card_nonneg : 0 ≤ card g s := by
  induction g with
  | nil => exact ile_refl_af _
  | cons i g ih =>
    apply ile_add_nonneg _ ih
    change 0 ≤ bit (s i)
    cases s i
    · exact ile_refl_af _
    · exact ile_nonneg_ofNat 1

theorem card_empty : card g (fun _ => false) = 0 := total_zero g

theorem card_mono {s t : Mask I} (h : sub s t) : card g s ≤ card g t := by
  apply total_mono
  intro i
  cases e : s i with
  | true => rw [h i e]; exact ile_refl_af _
  | false =>
    cases t i
    · exact ile_refl_af _
    · exact ile_nonneg_ofNat 1

theorem card_modular :
    card g (union s t) + card g (inter s t) = card g s + card g t := by
  unfold card
  rw [← total_add, ← total_add]
  apply total_congr
  intro i
  unfold union inter
  cases s i <;> cases t i <;> rfl

theorem uniform_bounds : 0 ≤ uniform g k s ∧ uniform g k s ≤ card g s :=
  ⟨shared_glb (ile_nonneg_ofNat k) (card_nonneg g s), (meet_bounds _ _).2⟩

theorem uniform_saturated (h : Int.ofNat k ≤ card g s) : uniform g k s = Int.ofNat k :=
  min_left h

theorem uniform_independent : uniform g k s = card g s ↔ card g s ≤ Int.ofNat k := by
  constructor
  · intro h
    exact h ▸ (show uniform g k s ≤ Int.ofNat k from (meet_bounds _ _).1)
  · exact min_right

theorem uniform_mono {s t : Mask I} (h : sub s t) : uniform g k s ≤ uniform g k t :=
  meet_mono (ile_refl_af _) (card_mono g h)

theorem truncation_submodular {a b u v : Int} (ha : v ≤ a) (hb : v ≤ b)
    (h : u + v ≤ a + b) (d : Int) :
    min d u + min d v ≤ min d a + min d b := by
  rw [← shared_shift d a, min_plus_left d d b, min_plus_left a]
  exact shared_glb
    (shared_glb (iadd_le_iadd_af (meet_bounds _ _).1 (meet_bounds _ _).1)
      (iadd_le_iadd_af (meet_bounds _ _).1 (ile_trans_af (meet_bounds _ _).2 hb)))
    (shared_glb
      (by rw [iadd_comm (min d u)]
          exact iadd_le_iadd_af (ile_trans_af (meet_bounds _ _).2 ha) (meet_bounds _ _).1)
      (ile_trans_af (iadd_le_iadd_af (meet_bounds _ _).2 (meet_bounds _ _).2) h))

theorem uniform_submodular :
    uniform g k (union s t) + uniform g k (inter s t) ≤ uniform g k s + uniform g k t := by
  apply truncation_submodular
  · apply card_mono
    intro i h
    cases a : s i
    · unfold inter at h; rw [a] at h; contradiction
    · rfl
  · apply card_mono
    intro i h
    unfold inter at h
    cases a : s i
    · rw [a] at h; contradiction
    · rw [a] at h; exact h
  · rw [card_modular]; exact ile_refl_af _

def partition (blocks : List (List I × Nat)) (s : Mask I) :=
  total blocks (fun d => uniform d.1 d.2 s)

def size (blocks : List (List I × Nat)) (s : Mask I) :=
  total blocks (fun d => card d.1 s)

variable (blocks : List (List I × Nat))

theorem partition_card_bound : partition blocks s ≤ size blocks s :=
  total_mono blocks (fun d => (uniform_bounds d.1 s d.2).2)

theorem partition_nonnegative : 0 ≤ partition blocks s := by
  rw [← total_zero blocks]
  exact total_mono blocks (fun d => (uniform_bounds d.1 s d.2).1)

theorem partition_mono {s t : Mask I} (h : sub s t) : partition blocks s ≤ partition blocks t :=
  total_mono blocks (fun d => uniform_mono d.1 d.2 h)

theorem partition_submodular :
    partition blocks (union s t) + partition blocks (inter s t) ≤
      partition blocks s + partition blocks t := by
  unfold partition
  rw [← total_add, ← total_add]
  exact total_mono blocks (fun d => uniform_submodular d.1 s t d.2)

/- A basis in a partition with attainable quotas selects exactly the prescribed
   number of elements of each colour. Equal cardinality is the one-colour case. -/

def single [DecidableEq I] (a : I) : Mask I := fun i => if i = a then true else false

def swap [DecidableEq I] (s : Mask I) (a b : I) : Mask I :=
  fun i => if i = a then false else if i = b then true else s i

def slice [DecidableEq J] (color : I → J) (j : J) (s : Mask I) : Mask I :=
  fun i => if color i = j then s i else false

section Exchanges
variable [DecidableEq I] [DecidableEq J] (color : I → J)

theorem swap_balance {s : Mask I} {a b : I} (ha : s a = true) (hb : s b = false)
    (j : J) :
    card g (slice color j (swap s a b)) + card g (slice color j (single a)) =
      card g (slice color j s) + card g (slice color j (single b)) := by
  unfold card
  rw [← total_add, ← total_add]
  apply total_congr
  intro i
  unfold slice single swap
  by_cases hi : color i = j
  · rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left hi, ite_eq_left hi]
    by_cases h : i = a
    · have ne : i ≠ b := by
        intro e
        rw [← h, e, hb] at ha
        contradiction
      rw [ite_eq_left h, ite_eq_left h, ite_eq_right ne, h, ha]
      rfl
    · rw [ite_eq_right h, ite_eq_right h]
      by_cases e : i = b
      · rw [ite_eq_left e, ite_eq_left e, e, hb]
        rfl
      · rw [ite_eq_right e, ite_eq_right e]
  · rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right hi, ite_eq_right hi]

theorem single_slice (j : J) (a : I) :
    card g (slice color j (single a)) = if color a = j then card g (single a) else 0 := by
  by_cases h : color a = j
  · rw [ite_eq_left h]
    apply total_congr
    intro i
    unfold slice single
    by_cases e : i = a
    · rw [e, ite_eq_left h]
    · rw [ite_eq_right e]
      by_cases c : color i = j
      · rw [ite_eq_left c]
      · rw [ite_eq_right c]
  · rw [ite_eq_right h, ← total_zero g]
    apply total_congr
    intro i
    unfold slice single
    by_cases e : i = a
    · rw [e, ite_eq_right h]; rfl
    · rw [ite_eq_right e]
      by_cases c : color i = j
      · rw [ite_eq_left c]; rfl
      · rw [ite_eq_right c]; rfl

theorem exchange_or_deficit {s t : Mask I} {a : I} (ha : s a = true) (ht : t a = false) :
    (∃ b, t b = true ∧ s b = false) ∨ card g (single a) + card g t ≤ card g s := by
  induction g with
  | nil => exact .inr (ile_refl_af 0)
  | cons i g ih =>
    cases ih with
    | inl e => exact .inl e
    | inr h =>
      have step : bit (single a i) + bit (t i) ≤ bit (s i) →
          card (i :: g) (single a) + card (i :: g) t ≤ card (i :: g) s := by
        intro h0
        change bit (single a i) + card g (single a) + (bit (t i) + card g t) ≤ _
        rw [iadd_four_swap]
        exact iadd_le_iadd_af h0 h
      by_cases e : i = a
      · apply Or.inr
        apply step
        unfold single
        rw [ite_eq_left e, e, ha, ht]
        exact ile_refl_af 1
      · unfold single at step
        rw [ite_eq_right e] at step
        cases u : s i <;> cases v : t i
        · apply Or.inr; apply step; rw [u,v]; exact ile_refl_af 0
        · exact .inl ⟨i,v,u⟩
        · apply Or.inr; apply step; rw [u,v]; exact ile_nonneg_ofNat 1
        · apply Or.inr; apply step; rw [u,v]; exact ile_refl_af 1

theorem exchange_witness {s t : Mask I} {a : I} (hg : card g (single a) = 1)
    (ha : s a = true) (ht : t a = false) (he : card g s = card g t) :
    ∃ b, t b = true ∧ s b = false := by
  cases exchange_or_deficit g ha ht with
  | inl e => exact e
  | inr h =>
    rw [hg, he] at h
    have e := iadd_le_iadd_af h (ile_refl_af (-(card g t)))
    rw [iadd_assoc, iadd_neg_right, iadd_zero] at e
    have z : (1 : Int) = 0 := ile_antisymm e (ile_nonneg_ofNat 1)
    contradiction

theorem partition_basis_exchange {s t : Mask I} {a : I} (hg : ∀ i, card g (single i) = 1)
    (ha : s a = true) (ht : t a = false)
    (he : ∀ j, card g (slice color j s) = card g (slice color j t)) :
    ∃ b, t b = true ∧ s b = false ∧ color b = color a ∧
      ∀ j, card g (slice color j (swap s a b)) = card g (slice color j s) := by
  have hs : slice color (color a) s a = true := (ite_eq_left rfl).trans ha
  have hn : slice color (color a) t a = false := (ite_eq_left rfl).trans ht
  obtain ⟨b,v,u⟩ := exchange_witness g (hg a) hs hn (he (color a))
  unfold slice at u v
  by_cases h : color b = color a
  · rw [ite_eq_left h] at u v
    refine ⟨b,v,u,h,?_⟩
    intro j
    have d := swap_balance g color ha u j
    rw [single_slice, single_slice, h, hg, hg] at d
    exact iadd_right_cancel d
  · rw [ite_eq_right h] at v
    contradiction

theorem uniform_basis_exchange {s t : Mask I} {a : I} (hg : ∀ i, card g (single i) = 1)
    (ha : s a = true) (ht : t a = false) (hs : card g s = Int.ofNat k)
    (hk : card g t = Int.ofNat k) :
    ∃ b, t b = true ∧ s b = false ∧ card g (swap s a b) = Int.ofNat k ∧
      uniform g k (swap s a b) = Int.ofNat k := by
  obtain ⟨b,v,u⟩ := exchange_witness g (hg a) ha ht (hs.trans hk.symm)
  have d : card g (swap s a b) + card g (single a) = card g s + card g (single b) :=
    swap_balance g (fun _ => false) ha u false
  rw [hg, hg] at d
  have e := (iadd_right_cancel d).trans hs
  exact ⟨b,v,u,e,uniform_saturated _ _ _ (e ▸ ile_refl_af _)⟩

end Exchanges

def weight (g : List I) (w : I → Int) (s : Mask I) := dot g w (fun i => bit (s i))

theorem weight_shift (w : I → Int) (d : Int) :
    weight g (fun i => w i - d) s = weight g w s - d * card g s := by
  unfold weight dot card
  rw [← total_scale, ← total_sub]
  exact total_congr g (fun i => isub_mul (w i) d (bit (s i)))

/-- The last accepted weight separates the k selected elements from the rest. -/
theorem uniform_greedy_optimal {s t : Mask I} {w : I → Int} {d : Int}
    (hs : ∀ i, s i = true → d ≤ w i) (hn : ∀ i, s i = false → w i ≤ d)
    (h : card g s = card g t) : weight g w t ≤ weight g w s := by
  have e : weight g (fun i => w i - d) t ≤ weight g (fun i => w i - d) s := by
    apply total_mono
    intro i
    change (w i - d) * bit (t i) ≤ (w i - d) * bit (s i)
    cases a : s i <;> cases b : t i
    · exact ile_refl_af _
    · change (w i - d) * 1 ≤ (w i - d) * 0
      rw [imul_one, imul_zero]
      have q := iadd_le_iadd_af (hn i a) (ile_refl_af (-d))
      rw [iadd_neg_right] at q
      exact q
    · change (w i - d) * 0 ≤ (w i - d) * 1
      rw [imul_one, imul_zero]
      exact isub_nonneg_of_le (hs i a)
    · exact ile_refl_af _
  rw [weight_shift, weight_shift, h] at e
  have r := iadd_le_iadd_af e (ile_refl_af (d * card g t))
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, iadd_assoc, iadd_assoc,
    iadd_neg_left, iadd_zero, iadd_zero] at r
  exact r

variable [DecidableEq J] (color : I → J)

theorem partition_greedy_optimal {s t : Mask I} {w : I → Int} {d : J → Int}
    (js : List J)
    (hs : ∀ j i, slice color j s i = true → d j ≤ w i)
    (hn : ∀ j i, color i = j → s i = false → w i ≤ d j)
    (h : ∀ j, card g (slice color j s) = card g (slice color j t)) :
    total js (fun j => weight g w (slice color j t)) ≤
      total js (fun j => weight g w (slice color j s)) := by
  apply total_mono
  intro j
  let wj := fun i => if color i = j then w i else d j
  have hw : ∀ r, weight g wj (slice color j r) = weight g w (slice color j r) := by
    intro r
    apply total_congr
    intro i
    change wj i * bit (slice color j r i) = w i * bit (slice color j r i)
    unfold wj slice
    by_cases e : color i = j
    · rw [ite_eq_left e]
    · rw [ite_eq_right e, ite_eq_right e]
      exact (imul_zero _).trans (imul_zero _).symm
  rw [← hw, ← hw]
  apply uniform_greedy_optimal g (d := d j) _ _ (h j)
  · intro i a
    unfold wj
    by_cases e : color i = j
    · rw [ite_eq_left e]; exact hs j i a
    · rw [ite_eq_right e]; exact ile_refl_af _
  · intro i a
    unfold wj
    by_cases e : color i = j
    · rw [ite_eq_left e]
      unfold slice at a
      rw [ite_eq_left e] at a
      exact hn j i e a
    · rw [ite_eq_right e]; exact ile_refl_af _

/-- In this hereditary system a conflicts with each of b and c. -/
def allowed (a b c : Bool) := !(a && (b || c))
def score (a b c : Bool) := 3 * bit a + 2 * bit b + 2 * bit c

theorem augmentation_fails :
    allowed true false false = true ∧ allowed false true true = true ∧
    allowed true true false = false ∧ allowed true false true = false :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem greedy_fails :
    score false true false < score true false false ∧
    score false false true < score true false false ∧
    score true false false < score false true true := by
  exact ⟨(ilt_iff_exists_succ _ _).2 ⟨0,rfl⟩, (ilt_iff_exists_succ _ _).2 ⟨0,rfl⟩,
    (ilt_iff_exists_succ _ _).2 ⟨0,rfl⟩⟩

/-! ## Graphic ranks on three and four vertices

The only cyclic three-edge subsets of K₄ are its four triangles. Every subset
with at least four edges is connected. These observations give a rank formula
depending only on the edge count and a four-term triangle test.
-/

structure Graph where
  ab : Bool
  ac : Bool
  ad : Bool
  bc : Bool
  bd : Bool
  cd : Bool

def edges (x : Graph) :=
  x.ab.toNat + x.ac.toNat + x.ad.toNat + x.bc.toNat + x.bd.toNat + x.cd.toNat

def triangle (x : Graph) :=
  (x.ab && x.ac && x.bc) || (x.ab && x.ad && x.bd) ||
  (x.ac && x.ad && x.cd) || (x.bc && x.bd && x.cd)

def rank4 (x : Graph) : Nat :=
  match edges x with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => if triangle x then 2 else 3
  | _ + 4 => 3

def combine (f : Bool → Bool → Bool) (x y : Graph) : Graph :=
  ⟨f x.ab y.ab, f x.ac y.ac, f x.ad y.ad, f x.bc y.bc, f x.bd y.bd, f x.cd y.cd⟩

def meetGraph := combine (· && ·)
def joinGraph := combine (· || ·)

private def both (P : Bool → Bool) := P false && P true

private def graphs (P : Graph → Bool) :=
  both fun a => both fun b => both fun c => both fun d => both fun e => both fun f =>
    P ⟨a,b,c,d,e,f⟩

private theorem from_both {P : Bool → Bool} (h : both P = true) (b : Bool) : P b = true := by
  unfold both at h
  cases b <;> cases h0 : P false <;> cases h1 : P true <;> first
    | rfl
    | rw [h0,h1] at h; contradiction

private theorem from_graphs {P : Graph → Bool} (h : graphs P = true) (x : Graph) : P x = true :=
  from_both (from_both (from_both (from_both (from_both (from_both h x.ab)
    x.ac) x.ad) x.bc) x.bd) x.cd

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

private theorem graph_bounds :
    graphs (fun x => Nat.ble (rank4 x) (edges x) && Nat.ble (rank4 x) 3) = true := rfl

private theorem graph_monotonicity :
    graphs (fun x => graphs (fun y => Nat.ble (rank4 x) (rank4 (joinGraph x y)))) = true := rfl

private theorem graph_diminishing :
    graphs (fun x => graphs (fun y => Nat.ble (rank4 (joinGraph x y) + rank4 (meetGraph x y))
      (rank4 x + rank4 y))) = true := rfl

theorem k4_monotone (x y : Graph) : rank4 x ≤ rank4 (joinGraph x y) :=
  Nat.le_of_ble_eq_true (from_graphs (from_graphs graph_monotonicity x) y)

theorem k4_submodular (x y : Graph) :
    rank4 (joinGraph x y) + rank4 (meetGraph x y) ≤ rank4 x + rank4 y :=
  Nat.le_of_ble_eq_true (from_graphs (from_graphs graph_diminishing x) y)

private theorem and_intro_elim {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | contradiction | exact ⟨rfl,rfl⟩

private theorem or_intro_elim {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a <;> cases b <;> first | contradiction | exact Or.inl rfl | exact Or.inr rfl

theorem k4_bounds (x : Graph) : rank4 x ≤ edges x ∧ rank4 x ≤ 3 := by
  obtain ⟨a,b⟩ := and_intro_elim (from_graphs graph_bounds x)
  exact ⟨Nat.le_of_ble_eq_true a,Nat.le_of_ble_eq_true b⟩

theorem k4_cycle_obstruction :
    rank4 ⟨true,true,false,true,false,false⟩ = 2 ∧
    rank4 ⟨true,false,false,true,false,true⟩ = 3 := ⟨rfl,rfl⟩

def embed3 (a b c : Bool) : Graph := ⟨a,b,false,c,false,false⟩

def rank3 (a b c : Bool) := rank4 (embed3 a b c)

theorem k3_uniform (a b c : Bool) :
    rank3 a b c = min 2 (a.toNat + b.toNat + c.toNat) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem k3_bounds (a b c : Bool) :
    rank3 a b c ≤ a.toNat + b.toNat + c.toNat ∧ rank3 a b c ≤ 2 := by
  cases a <;> cases b <;> cases c <;> constructor <;>
    first | exact Nat.le_refl _ | exact Nat.le.step (Nat.le_refl _) | exact Nat.zero_le _

theorem k3_monotone (a b c d e f : Bool) :
    rank3 a b c ≤ rank3 (a || d) (b || e) (c || f) :=
  k4_monotone (embed3 a b c) (embed3 d e f)

theorem k3_submodular (a b c d e f : Bool) :
    rank3 (a || d) (b || e) (c || f) + rank3 (a && d) (b && e) (c && f) ≤
      rank3 a b c + rank3 d e f :=
  k4_submodular (embed3 a b c) (embed3 d e f)

inductive Edge where | ab | ac | ad | bc | bd | cd

def has (x : Graph) : Edge → Bool
  | .ab => x.ab
  | .ac => x.ac
  | .ad => x.ad
  | .bc => x.bc
  | .bd => x.bd
  | .cd => x.cd

def mark (x : Graph) (b : Bool) : Edge → Graph
  | .ab => { x with ab := b }
  | .ac => { x with ac := b }
  | .ad => { x with ad := b }
  | .bc => { x with bc := b }
  | .bd => { x with bd := b }
  | .cd => { x with cd := b }

def trade (x : Graph) (e f : Edge) := mark (mark x false e) true f

def basis (k : Nat) (x : Graph) := Nat.beq (edges x) k && Nat.beq (rank4 x) k

theorem basis_certificate {k : Nat} {x : Graph} (h : basis k x = true) :
    edges x = k ∧ rank4 x = k :=
  ⟨Nat.eq_of_beq_eq_true (and_intro_elim h).1, Nat.eq_of_beq_eq_true (and_intro_elim h).2⟩

private def forallEdge (p : Edge → Bool) := p .ab && (p .ac && (p .ad && (p .bc && (p .bd && p .cd))))
private def someEdge (p : Edge → Bool) := p .ab || (p .ac || (p .ad || (p .bc || (p .bd || p .cd))))

private theorem edge_of_all {p : Edge → Bool} (h : forallEdge p = true) (e : Edge) : p e = true := by
  obtain ⟨a,h₁⟩ := and_intro_elim h
  obtain ⟨b,h₂⟩ := and_intro_elim h₁
  obtain ⟨c,h₃⟩ := and_intro_elim h₂
  obtain ⟨d,h₄⟩ := and_intro_elim h₃
  obtain ⟨f,g⟩ := and_intro_elim h₄
  cases e
  · exact a
  · exact b
  · exact c
  · exact d
  · exact f
  · exact g

private theorem edge_of_some {p : Edge → Bool} (h : someEdge p = true) : ∃ e, p e = true := by
  rcases or_intro_elim h with a|s
  · exact ⟨.ab,a⟩
  rcases or_intro_elim s with b|t
  · exact ⟨.ac,b⟩
  rcases or_intro_elim t with c|u
  · exact ⟨.ad,c⟩
  rcases or_intro_elim u with d|v
  · exact ⟨.bc,d⟩
  rcases or_intro_elim v with f|g
  · exact ⟨.bd,f⟩
  · exact ⟨.cd,g⟩

private def checkTrade (k : Nat) (x y : Graph) (e : Edge) :=
  if has x e && !has y e then
    someEdge fun f => has y f && (!has x f && basis k (trade x e f))
  else true

private def exchangeCheck (k : Nat) :=
  graphs fun x => if basis k x then
    graphs fun y => if basis k y then forallEdge (checkTrade k x y) else true
  else true

private theorem two_forests : exchangeCheck 2 = true := rfl
private theorem spanning_trees : exchangeCheck 3 = true := rfl

private theorem exchange_checked {k : Nat} (h : exchangeCheck k = true)
    {x y : Graph} {e : Edge} (hx : basis k x = true) (hy : basis k y = true)
    (he : has x e = true) (hn : has y e = false) :
    ∃ f, has y f = true ∧ has x f = false ∧ basis k (trade x e f) = true := by
  have s := from_graphs h x
  change (if basis k x then graphs (fun y => if basis k y then
    forallEdge (checkTrade k x y) else true) else true) = true at s
  rw [ite_eq_left hx] at s
  have t := from_graphs s y
  change (if basis k y then forallEdge (checkTrade k x y) else true) = true at t
  rw [ite_eq_left hy] at t
  have v := edge_of_all t e
  unfold checkTrade at v
  rw [he, hn, ite_eq_left (by rfl)] at v
  obtain ⟨f,hf⟩ := edge_of_some v
  obtain ⟨a,b⟩ := and_intro_elim hf
  obtain ⟨c,d⟩ := and_intro_elim b
  refine ⟨f,a,?_,d⟩
  cases g : has x f
  · rfl
  · rw [g] at c; contradiction

theorem k4_basis_exchange {x y : Graph} {e : Edge}
    (hx : basis 3 x = true) (hy : basis 3 y = true) (he : has x e = true) (hn : has y e = false) :
    ∃ f, has y f = true ∧ has x f = false ∧ basis 3 (trade x e f) = true :=
  exchange_checked spanning_trees hx hy he hn

theorem k3_basis_exchange {a b c d e f : Bool} {u : Edge}
    (hx : basis 2 (embed3 a b c) = true) (hy : basis 2 (embed3 d e f) = true)
    (he : has (embed3 a b c) u = true) (hn : has (embed3 d e f) u = false) :
    ∃ v, has (embed3 d e f) v = true ∧ has (embed3 a b c) v = false ∧
      basis 2 (trade (embed3 a b c) u v) = true :=
  exchange_checked two_forests hx hy he hn

/-- The three possible four-cycles have edge sets AB–BC–CD–AD,
AB–BD–CD–AC and AC–BC–BD–AD. -/
def squareCycle (x : Graph) :=
  (x.ab && x.bc && x.cd && x.ad) || (x.ab && x.bd && x.cd && x.ac) ||
  (x.ac && x.bc && x.bd && x.ad)

def forest (x : Graph) := !(triangle x || squareCycle x)

private theorem forest_check :
    graphs (fun x => if forest x then Nat.beq (rank4 x) (edges x) else true) = true := rfl

theorem forest_rank {x : Graph} (h : forest x = true) : rank4 x = edges x := by
  have t := from_graphs forest_check x
  change (if forest x then Nat.beq (rank4 x) (edges x) else true) = true at t
  rw [ite_eq_left h] at t
  exact Nat.eq_of_beq_eq_true t

private def eitherBit (P : Bool → Bool) := P false || P true

private theorem either_bit_witness {P : Bool → Bool} (h : eitherBit P = true) :
    ∃ b, P b = true := by
  cases or_intro_elim h with
  | inl a => exact ⟨false,a⟩
  | inr b => exact ⟨true,b⟩

private def someGraph (P : Graph → Bool) :=
  eitherBit fun a => eitherBit fun b => eitherBit fun c =>
    eitherBit fun d => eitherBit fun e => eitherBit fun f => P ⟨a,b,c,d,e,f⟩

private theorem graph_witness {P : Graph → Bool} (h : someGraph P = true) :
    ∃ y, P y = true := by
  obtain ⟨a,u⟩ := either_bit_witness h
  obtain ⟨b,v⟩ := either_bit_witness u
  obtain ⟨c,w⟩ := either_bit_witness v
  obtain ⟨d,x⟩ := either_bit_witness w
  obtain ⟨e,y⟩ := either_bit_witness x
  obtain ⟨f,z⟩ := either_bit_witness y
  exact ⟨⟨a,b,c,d,e,f⟩,z⟩

private def inside (x y : Graph) := forallEdge fun e => !has x e || has y e

private theorem edge_union {a b : Bool} (h : (!a || b) = true) : (a || b) = b := by
  cases a <;> cases b <;> first | rfl | contradiction

private theorem contained {x y : Graph} (h : inside x y = true) : joinGraph x y = y := by
  have e : ∀ i, (has x i || has y i) = has y i := fun i => edge_union (edge_of_all h i)
  change Graph.mk (x.ab || y.ab) (x.ac || y.ac) (x.ad || y.ad)
    (x.bc || y.bc) (x.bd || y.bd) (x.cd || y.cd) = y
  have a := e .ab
  have b := e .ac
  have c := e .ad
  have d := e .bc
  have f := e .bd
  have g := e .cd
  unfold has at a b c d f g
  rw [a,b,c,d,f,g]

private theorem maximal_forest_check :
    graphs (fun x => someGraph (fun y =>
      forest y && (Nat.beq (edges y) (rank4 x) && inside y x))) = true := rfl

theorem rank_attained (x : Graph) :
    ∃ y, joinGraph y x = x ∧ forest y = true ∧ edges y = rank4 x := by
  obtain ⟨y,h⟩ := graph_witness (from_graphs maximal_forest_check x)
  obtain ⟨f,a⟩ := and_intro_elim h
  obtain ⟨n,i⟩ := and_intro_elim a
  exact ⟨y,contained i,f,Nat.eq_of_beq_eq_true n⟩

theorem forest_upper_bound {x y : Graph} (h : joinGraph y x = x) (f : forest y = true) :
    edges y ≤ rank4 x := by
  have r := k4_monotone y x
  rw [h, forest_rank f] at r
  exact r

end ExactCert3.Tropical
