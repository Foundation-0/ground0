/- SPDX-License-Identifier: Apache-2.0 -/
import SymplecticCore

/-!
# Online attention, rotary positions and cache eviction

A scalar value represents one coordinate of a vector. Positive rational weights
can be multiplied by a common denominator before the fold. The maximum weight
then supplies the common denominator of both max-shifted sums.
-/

open ExactCert

namespace ExactCert.Attention

/-! ## Folding tiles -/

structure Acc where
  mass : Int
  output : Int

def emptyAcc : Acc := ⟨0, 0⟩

def combine (a b : Acc) : Acc := ⟨a.mass + b.mass, a.output + b.output⟩

theorem combine_assoc (a b c : Acc) :
    combine (combine a b) c = combine a (combine b c) := by
  unfold combine
  rw [iadd_assoc, iadd_assoc]

theorem combine_left (a : Acc) : combine emptyAcc a = a := by
  change Acc.mk (0 + a.mass) (0 + a.output) = a
  rw [izero_add, izero_add]

theorem combine_right (a : Acc) : combine a emptyAcc = a := by
  change Acc.mk (a.mass + 0) (a.output + 0) = a
  rw [iadd_zero, iadd_zero]

theorem combine_comm (a b : Acc) : combine a b = combine b a := by
  unfold combine
  rw [iadd_comm a.mass, iadd_comm a.output]

theorem fold_split {α : Type} (op : α → α → α) (z : α) (a b : List α) :
    (a ++ b).foldl op z = b.foldl op (a.foldl op z) := by
  induction a generalizing z with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, List.foldl_cons, List.foldl_cons]
    exact ih _

theorem fold_seed {α : Type} (op : α → α → α) (z : α)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (left : ∀ a, op z a = a) (right : ∀ a, op a z = a)
    (xs : List α) (seed : α) :
    xs.foldl op seed = op seed (xs.foldl op z) := by
  induction xs generalizing seed with
  | nil => exact (right seed).symm
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, left, ih (op seed x), assoc, ← ih x]

/-- Empty tiles and arbitrary changes of tile size are allowed. -/
theorem fold_partition {α : Type} (op : α → α → α) (z : α)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (left : ∀ a, op z a = a) (right : ∀ a, op a z = a)
    (tiles : List (List α)) (seed : α) :
    (tiles.map (fun t => t.foldl op z)).foldl op seed = tiles.flatten.foldl op seed := by
  induction tiles generalizing seed with
  | nil => rfl
  | cons t ts ih =>
    rw [List.map_cons, List.foldl_cons, ih, List.flatten_cons, fold_split,
      fold_seed op z assoc left right t seed]

def online (xs : List Acc) : Acc := xs.foldl combine emptyAcc

theorem online_partition (tiles : List (List Acc)) :
    online (tiles.map online) = online tiles.flatten :=
  fold_partition combine emptyAcc combine_assoc combine_left combine_right tiles emptyAcc

theorem online_append (xs ys : List Acc) :
    online (xs ++ ys) = combine (online xs) (online ys) := by
  unfold online
  rw [fold_split, fold_seed combine emptyAcc combine_assoc combine_left combine_right ys]

/-! ## Max-shifted accumulation -/

theorem peak_bounds (a b : Nat) : a ≤ max a b ∧ b ≤ max a b := by
  rw [Nat.max_def]
  by_cases h : a ≤ b
  · rw [ite_eq_left h]
    exact ⟨h, Nat.le_refl b⟩
  · rw [ite_eq_right h]
    exact ⟨Nat.le_refl a, Nat.le_of_not_le h⟩

theorem peak_least {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) : max a b ≤ c := by
  rw [Nat.max_def]
  by_cases h : a ≤ b
  · rw [ite_eq_left h]
    exact hb
  · rw [ite_eq_right h]
    exact ha

theorem peak_assoc (a b c : Nat) : max (max a b) c = max a (max b c) := by
  obtain ⟨ha, hb⟩ := peak_bounds a b
  obtain ⟨hb', hc⟩ := peak_bounds b c
  obtain ⟨hab, hc'⟩ := peak_bounds (max a b) c
  obtain ⟨ha', hbc⟩ := peak_bounds a (max b c)
  exact Nat.le_antisymm
    (peak_least (peak_least ha' (Nat.le_trans hb' hbc)) (Nat.le_trans hc hbc))
    (peak_least (Nat.le_trans ha hab) (peak_least (Nat.le_trans hb hab) hc'))

/-- The denominator is one plus the peak index. A single token of weight
`w + 1` starts with shifted mass one and shifted output equal to its value. -/
structure Shifted where
  peak : Nat
  num : Acc

def denominator (s : Shifted) : Int := Int.ofNat (s.peak + 1)

def token (w : Nat) (v : Int) : Shifted :=
  ⟨w, ⟨Int.ofNat (w + 1), Int.ofNat (w + 1) * v⟩⟩

def blank : Shifted := ⟨0, emptyAcc⟩

def merge (a b : Shifted) : Shifted :=
  ⟨max a.peak b.peak, combine a.num b.num⟩

theorem denominator_pos (s : Shifted) : 0 < denominator s :=
  (ilt_iff_exists_succ _ _).2 ⟨s.peak, (izero_add _).symm⟩

theorem merge_assoc (a b c : Shifted) : merge (merge a b) c = merge a (merge b c) := by
  unfold merge
  rw [peak_assoc, combine_assoc]

theorem merge_left (a : Shifted) : merge blank a = a := by
  change Shifted.mk (max 0 a.peak) (combine emptyAcc a.num) = a
  rw [Nat.max_eq_right (Nat.zero_le _), combine_left]

theorem merge_right (a : Shifted) : merge a blank = a := by
  change Shifted.mk (max a.peak 0) (combine a.num emptyAcc) = a
  rw [Nat.le_antisymm (peak_least (Nat.le_refl a.peak) (Nat.zero_le _))
    (peak_bounds a.peak 0).1, combine_right]

theorem merge_comm (a b : Shifted) : merge a b = merge b a := by
  have h : max a.peak b.peak = max b.peak a.peak :=
    Nat.le_antisymm
      (peak_least (peak_bounds _ _).2 (peak_bounds _ _).1)
      (peak_least (peak_bounds _ _).2 (peak_bounds _ _).1)
  unfold merge
  rw [h, combine_comm]

def shiftedOnline (xs : List Shifted) : Shifted := xs.foldl merge blank

theorem shifted_partition (tiles : List (List Shifted)) :
    shiftedOnline (tiles.map shiftedOnline) = shiftedOnline tiles.flatten :=
  fold_partition merge blank merge_assoc merge_left merge_right tiles blank

theorem shifted_forget (xs : List Shifted) (seed : Shifted) :
    (xs.foldl merge seed).num = (xs.map Shifted.num).foldl combine seed.num := by
  induction xs generalizing seed with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, List.map_cons, List.foldl_cons, ih]
    rfl

theorem shifted_peak (xs : List Shifted) (seed : Shifted) :
    (xs.foldl merge seed).peak = (xs.map Shifted.peak).foldl max seed.peak := by
  induction xs generalizing seed with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, List.map_cons, List.foldl_cons, ih]
    rfl

structure Fraction where
  num : Int
  den : Int
  pos : 0 < den

def sameValue (x y : Fraction) : Prop := x.num * y.den = y.num * x.den

def shiftedPart (field : Acc → Int) (x : Shifted) : Fraction :=
  ⟨field x.num, denominator x, denominator_pos x⟩

/-- Reweight `u/d` by the exact factor `d/M`, where `M` is the merged peak weight. -/
def rescale (x : Fraction) (d M : Shifted) : Fraction :=
  ⟨x.num * denominator d, x.den * denominator M, imul_pos_af x.pos (denominator_pos M)⟩

def plus (x y : Fraction) : Fraction :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, imul_pos_af x.pos y.pos⟩

theorem rescale_exact (f : Acc → Int) (a m : Shifted) :
    sameValue (rescale (shiftedPart f a) a m) ⟨f a.num, denominator m, denominator_pos m⟩ :=
  imul_assoc _ _ _

theorem plus_exact {x y : Fraction} {a b d : Int}
    (hx : x.num * d = a * x.den) (hy : y.num * d = b * y.den) :
    (plus x y).num * d = (a + b) * (plus x y).den := by
  change (x.num * y.den + y.num * x.den) * d = (a + b) * (x.den * y.den)
  rw [iadd_mul, imul_assoc, imul_comm y.den d, ← imul_assoc, hx, imul_assoc y.num,
    imul_comm x.den d, ← imul_assoc y.num, hy, imul_assoc, imul_assoc b, imul_comm y.den x.den,
    ← iadd_mul]

/-- Both coordinates obey the online softmax recurrence in shifted units. -/
theorem merge_rescale (a b : Shifted) :
    let m := merge a b
    ∀ f : Acc → Int, (∀ x y, f (combine x y) = f x + f y) →
      sameValue (plus (rescale (shiftedPart f a) a m) (rescale (shiftedPart f b) b m))
        (shiftedPart f m) := by
  intro m f hf
  change sameValue _ ⟨f (combine a.num b.num), denominator m, denominator_pos m⟩
  rw [hf]
  apply plus_exact
  · exact rescale_exact f a m
  · exact rescale_exact f b m

theorem shifted_mass (a b : Shifted) :
    let m := merge a b
    sameValue (plus (rescale (shiftedPart Acc.mass a) a m) (rescale (shiftedPart Acc.mass b) b m))
      (shiftedPart Acc.mass m) :=
  merge_rescale a b Acc.mass (fun _ _ => rfl)

theorem shifted_output (a b : Shifted) :
    let m := merge a b
    sameValue (plus (rescale (shiftedPart Acc.output a) a m) (rescale (shiftedPart Acc.output b) b m))
      (shiftedPart Acc.output m) :=
  merge_rescale a b Acc.output (fun _ _ => rfl)

theorem tokens_mass_pos (w : Nat) (v : Int) (xs : List (Nat × Int)) :
    0 < (shiftedOnline (token w v :: xs.map (fun x => token x.1 x.2))).num.mass := by
  have aux (s : Shifted) (h : 0 < s.num.mass) :
      0 < ((xs.map (fun x => token x.1 x.2)).foldl merge s).num.mass := by
    induction xs generalizing s with
    | nil => exact h
    | cons x ys ih =>
      rw [List.map_cons, List.foldl_cons]
      exact ih _ (ilt_add_pos_nonneg h (ile_nonneg_ofNat (x.1 + 1)))
  unfold shiftedOnline
  rw [List.foldl_cons, merge_left]
  exact aux _ (denominator_pos (token w v))

/-- The quotient of the two shifted coordinates, expressed without division. -/
def readout (s : Shifted) (r : Fraction) : Prop :=
  let l := shiftedPart Acc.mass s
  let o := shiftedPart Acc.output s
  0 < l.num ∧ o.den * (r.num * l.num) = l.den * (r.den * o.num)

/-- Cancelling the common peak weight recovers the raw weighted average. -/
theorem readout_iff (s : Shifted) (r : Fraction) :
    readout s r ↔ 0 < s.num.mass ∧ r.num * s.num.mass = r.den * s.num.output := by
  have nz : denominator s ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)
  constructor
  · intro h
    exact ⟨h.1, imul_cancel_ne_zero_af nz h.2⟩
  · intro h
    exact ⟨h.1, congrArg (fun z => denominator s * z) h.2⟩

theorem tiled_readout (tiles : List (List Shifted)) (r : Fraction) :
    let a := online (tiles.flatten.map Shifted.num)
    readout (shiftedOnline (tiles.map shiftedOnline)) r ↔
      0 < a.mass ∧ r.num * a.mass = r.den * a.output := by
  intro a
  rw [shifted_partition]
  apply Iff.trans (readout_iff _ _)
  have raw : (shiftedOnline tiles.flatten).num = a := shifted_forget _ blank
  rw [raw]

theorem readout_unique (s : Shifted) {x y : Fraction} (hx : readout s x) (hy : readout s y) :
    sameValue x y := by
  obtain ⟨hm, ex⟩ := (readout_iff _ _).mp hx
  have ey := ((readout_iff _ _).mp hy).2
  have nz : s.num.mass ≠ 0 := by
    obtain ⟨k, hk⟩ := (ilt_iff_exists_succ _ _).mp hm
    rw [izero_add] at hk
    rw [hk]
    exact fun h => Nat.noConfusion (Int.ofNat.inj h)
  apply imul_cancel_ne_zero_af nz
  rw [← imul_assoc, imul_comm s.num.mass, ex, ← imul_assoc s.num.mass,
    imul_comm s.num.mass, ey, imul_assoc, imul_assoc y.den,
    imul_comm s.num.output, imul_comm s.num.output, ← imul_assoc, ← imul_assoc, imul_comm x.den]

/-! ## Rational rotary positions -/

open ExactCert.Symplectic

def rotation (c s : Int) : Mat := ⟨c, -s, s, c⟩

theorem rotation_det (c s : Int) : det (rotation c s) = c * c + s * s := by
  change c * c - -s * s = _
  rw [ineg_mul, isub_eq, ineg_neg]

theorem rotation_product (c s u t : Int) :
    mul (rotation c s) (rotation u t) = rotation (c * u - s * t) (s * u + c * t) := by
  apply mat_ext
  · change c * u + -s * t = c * u - s * t
    rw [ineg_mul, isub_eq]
  · change c * -t + -s * u = -(s * u + c * t)
    rw [ineg_mul, imul_neg, ineg_add, iadd_comm]
  · rfl
  · change s * -t + c * u = c * u - s * t
    rw [imul_neg, isub_eq, iadd_comm]

/-- The rational point is (c/d, s/d). We keep unreduced denominators so
products of rotations have a literal common scale. -/
structure Phase where
  c : Int
  s : Int
  d : Int
  pos : 0 < d
  circle : c * c + s * s = d * d

def rope (a : Phase) : Mat := rotation a.c a.s

theorem rope_det (a : Phase) : det (rope a) = a.d * a.d :=
  (rotation_det _ _).trans a.circle

theorem circle_add (a b : Phase) :
    (a.c * b.c - a.s * b.s) * (a.c * b.c - a.s * b.s) +
    (a.s * b.c + a.c * b.s) * (a.s * b.c + a.c * b.s) = (a.d * b.d) * (a.d * b.d) := by
  rw [← rotation_det, ← rotation_product, det_mul, rotation_det, rotation_det,
    a.circle, b.circle, imul_four_swap]

def phaseAdd (a b : Phase) : Phase :=
  ⟨a.c * b.c - a.s * b.s, a.s * b.c + a.c * b.s, a.d * b.d,
    imul_pos_af a.pos b.pos, circle_add a b⟩

def reversePhase (a : Phase) : Phase :=
  ⟨a.c, -a.s, a.d, a.pos, by rw [ineg_mul, imul_neg, ineg_neg, a.circle]⟩

def phaseDiff (b a : Phase) : Phase := phaseAdd (reversePhase a) b

theorem rope_add (a b : Phase) : mul (rope a) (rope b) = rope (phaseAdd a b) :=
  rotation_product a.c a.s b.c b.s

theorem rope_transpose (a : Phase) : Symplectic.trans (rope a) = rope (reversePhase a) := by
  exact mat_ext rfl (ineg_neg a.s).symm rfl rfl

theorem rope_relative (a b : Phase) :
    mul (Symplectic.trans (rope a)) (rope b) = rope (phaseDiff b a) := by
  rw [rope_transpose, rope_add]
  rfl

theorem rope_score (a b : Phase) (query key : Vec) :
    dot (act (rope a) query) (act (rope b) key) =
      dot query (act (rope (phaseDiff b a)) key) := by
  rw [dot_trans, ← act_mul, rope_relative]

theorem rope_orthogonal (a : Phase) :
    mul (Symplectic.trans (rope a)) (rope a) = scale (a.d * a.d) eye := by
  have h : Symplectic.trans (rope a) = adj (rope a) := by
    exact mat_ext rfl (ineg_neg a.s).symm rfl rfl
  rw [h, adjugate_mul, rope_det]

theorem rope_dot (a : Phase) (x y : Vec) :
    dot (act (rope a) x) (act (rope a) y) = (a.d * a.d) * dot x y := by
  rw [dot_trans, ← act_mul, rope_orthogonal]
  simp only [scale, dot, act, eye, imul_one, imul_zero, izero_mul, izero_add, iadd_zero]
  rw [imul_add, ← imul_assoc x.q, imul_comm x.q, imul_assoc (a.d * a.d),
    ← imul_assoc x.p, imul_comm x.p, imul_assoc (a.d * a.d)]

theorem rope_norm (a : Phase) (x : Vec) :
    dot (act (rope a) x) (act (rope a) x) = (a.d * a.d) * dot x x :=
  rope_dot a x x

theorem rope_key_bias (a : Phase) (x bias : Vec) :
    act (rope a) (Symplectic.plus x bias) =
      Symplectic.plus (act (rope a) x) (act (rope a) bias) :=
  act_plus _ _ _

theorem rope_bias_score (a b : Phase) (query key bias : Vec) :
    dot (act (rope a) query) (act (rope b) (Symplectic.plus key bias)) =
      dot query (act (rope (phaseDiff b a)) key) + dot query (act (rope (phaseDiff b a)) bias) := by
  rw [rope_key_bias, dot_plus, rope_score, rope_score]

def position (a : Phase) : Nat → Phase
  | 0 => ⟨1, 0, 1, (ilt_iff_exists_succ 0 1).mpr ⟨0, rfl⟩, rfl⟩
  | n + 1 => phaseAdd (position a n) a

theorem position_add (a : Phase) (m n : Nat) :
    mul (rope (position a m)) (rope (position a n)) = rope (position a (m + n)) := by
  induction n with
  | zero => exact mul_eye _
  | succ n ih =>
    change mul (rope (position a m)) (rope (phaseAdd (position a n) a)) =
      rope (phaseAdd (position a (m + n)) a)
    rw [← rope_add, ← mul_assoc, ih, rope_add]

/-- Advancing both positions by m multiplies the cleared score by dₘ².
The same factor occurs in the product of the two denominators. -/
theorem rope_relative_position (a : Phase) (m k : Nat) (query key : Vec) :
    dot (act (rope (position a m)) query) (act (rope (position a (m + k))) key) =
      ((position a m).d * (position a m).d) * dot query (act (rope (position a k)) key) := by
  rw [← position_add, act_mul, rope_dot]

theorem position_denominator (a : Phase) (m k : Nat) :
    (position a (m + k)).d = (position a m).d * (position a k).d := by
  induction k with
  | zero => exact (imul_one _).symm
  | succ k ih =>
    change (position a (m + k)).d * a.d = (position a m).d * ((position a k).d * a.d)
    rw [ih, imul_assoc]

/-! ## Removing an arbitrary set of keys -/

/-- Tag each occurrence separately. Equal entries may lie on different sides of the split. -/
structure Entry where
  weight : Int
  value : Int
  nonneg : 0 ≤ weight
  evict : Bool

def contribution (x : Entry) : Acc := ⟨x.weight, x.weight * x.value⟩

def totals (xs : List Entry) : Acc := online (xs.map contribution)

def evicted : List Entry → List Entry
  | [] => []
  | x :: xs => if x.evict then x :: evicted xs else evicted xs

def kept : List Entry → List Entry
  | [] => []
  | x :: xs => if x.evict then kept xs else x :: kept xs

theorem totals_cons (x : Entry) (xs : List Entry) :
    totals (x :: xs) = combine (contribution x) (totals xs) := by
  unfold totals online
  rw [List.map_cons, List.foldl_cons, combine_left,
    fold_seed combine emptyAcc combine_assoc combine_left combine_right]

theorem totals_nonneg (xs : List Entry) : 0 ≤ (totals xs).mass := by
  induction xs with
  | nil => exact ile_refl_af _
  | cons x xs ih =>
    rw [totals_cons]
    exact ile_add_nonneg x.nonneg ih

theorem totals_partition (xs : List Entry) :
    totals xs = combine (totals (kept xs)) (totals (evicted xs)) := by
  induction xs with
  | nil => exact (combine_left _).symm
  | cons x xs ih =>
    rw [totals_cons, ih]
    rw [kept, evicted]
    cases x.evict
    · change _ = combine (totals (x :: kept xs)) (totals (evicted xs))
      rw [totals_cons, combine_assoc]
    · change _ = combine (totals (kept xs)) (totals (x :: evicted xs))
      rw [totals_cons, ← combine_assoc, combine_comm (contribution x), combine_assoc]

theorem kept_mass (xs : List Entry) :
    (totals (kept xs)).mass = (totals xs).mass - (totals (evicted xs)).mass := by
  rw [totals_partition xs]
  change _ = (totals (kept xs)).mass + (totals (evicted xs)).mass - (totals (evicted xs)).mass
  rw [isub_eq, iadd_assoc, iadd_neg_right, iadd_zero]

theorem kept_positive (xs : List Entry) (h : (totals (evicted xs)).mass < (totals xs).mass) :
    0 < (totals (kept xs)).mass := by
  obtain ⟨k, hk⟩ := (ilt_iff_exists_succ _ _).mp h
  rw [kept_mass, hk, isub_eq, iadd_comm (totals (evicted xs)).mass, iadd_assoc,
    iadd_neg_right, iadd_zero]
  exact (ilt_iff_exists_succ _ _).2 ⟨k, (izero_add _).symm⟩

def defect (d o : Int) (x : Entry) : Int := o - d * x.value

def weightedDefect (d o : Int) : List Entry → Int
  | [] => 0
  | x :: xs => x.weight * defect d o x + weightedDefect d o xs

theorem weighted_defect_sum (d o : Int) (xs : List Entry) :
    weightedDefect d o xs = (totals xs).mass * o - d * (totals xs).output := by
  induction xs with
  | nil =>
    change 0 = 0 * o - d * 0
    rw [izero_mul, imul_zero, isub_self]
  | cons x xs ih =>
    rw [totals_cons]
    change x.weight * (o - d * x.value) + weightedDefect d o xs =
      (x.weight + (totals xs).mass) * o - d * (x.weight * x.value + (totals xs).output)
    rw [ih, imul_sub, ← imul_assoc, imul_comm x.weight d, imul_assoc, iadd_mul,
      imul_add, isub_eq, isub_eq, isub_eq, ineg_add, iadd_four_swap]

/-- The change from O/D to Oₛ/(D−E), multiplied by D(D−E). -/
def perturbation (xs : List Entry) : Int :=
  let d := (totals xs).mass
  let e := (totals (evicted xs)).mass
  d * (totals (kept xs)).output - (d - e) * (totals xs).output

theorem eviction_identity (xs : List Entry) :
    perturbation xs = weightedDefect (totals xs).mass (totals xs).output (evicted xs) := by
  have out : (totals xs).output =
      (totals (kept xs)).output + (totals (evicted xs)).output :=
    congrArg Acc.output (totals_partition xs)
  dsimp only [perturbation]
  rw [weighted_defect_sum, isub_mul, out]
  let d := (totals xs).mass
  let k := (totals (kept xs)).output
  let r := (totals (evicted xs)).output
  let e := (totals (evicted xs)).mass
  change d * k - (d * (k + r) - e * (k + r)) = e * (k + r) - d * r
  rw [imul_add d, isub_eq, isub_eq, ineg_add, ineg_add, ineg_neg,
    ← iadd_assoc, ← iadd_assoc, iadd_neg_right, izero_add, iadd_comm, isub_eq]

def magnitude (x : Int) : Int := Int.ofNat x.natAbs

theorem magnitude_bounds (x : Int) : x ≤ magnitude x ∧ -x ≤ magnitude x := by
  have h (n : Nat) : -(Int.ofNat n) ≤ Int.ofNat n := by
    apply ile_of_sub_nonneg
    rw [isub_eq, ineg_neg]
    exact ile_add_nonneg (ile_nonneg_ofNat _) (ile_nonneg_ofNat _)
  cases x with
  | ofNat n => exact ⟨ile_refl_af _, h n⟩
  | negSucc n => exact ⟨h (n + 1), ile_refl_af _⟩

theorem magnitude_le {x m : Int} (h : x ≤ m) (hn : -x ≤ m) : magnitude x ≤ m := by
  cases x with
  | ofNat _ => exact h
  | negSucc _ => exact hn

theorem magnitude_triangle (x y : Int) : magnitude (x + y) ≤ magnitude x + magnitude y := by
  apply magnitude_le
  · exact iadd_le_iadd_af (magnitude_bounds x).1 (magnitude_bounds y).1
  · rw [ineg_add]
    exact iadd_le_iadd_af (magnitude_bounds x).2 (magnitude_bounds y).2

theorem magnitude_scale {p : Int} (hp : 0 ≤ p) (x : Int) :
    magnitude (p * x) = p * magnitude x := by
  apply ile_antisymm
  · apply magnitude_le
    · exact imul_le_left hp (magnitude_bounds x).1
    · rw [← imul_neg]
      exact imul_le_left hp (magnitude_bounds x).2
  · obtain ⟨ht, hn⟩ := magnitude_bounds (p * x)
    rw [← imul_neg] at hn
    cases x with
    | ofNat _ => exact ht
    | negSucc _ => exact hn

def peakDefect (d o : Int) : List Entry → Int
  | [] => 0
  | x :: xs => max (magnitude (defect d o x)) (peakDefect d o xs)

theorem max_bounds (a b : Int) : a ≤ max a b ∧ b ≤ max a b := by
  rw [Int.max_def]
  by_cases h : a ≤ b
  · rw [ite_eq_left h]
    exact ⟨h, ile_refl_af _⟩
  · rw [ite_eq_right h]
    exact ⟨ile_refl_af _, (ile_total a b).resolve_left h⟩

theorem peak_defect_bound (d o : Int) {x : Entry} {xs : List Entry} (h : x ∈ xs) :
    magnitude (defect d o x) ≤ peakDefect d o xs := by
  induction h with
  | head => exact (max_bounds _ _).1
  | tail _ _ ih => exact ile_trans_af ih (max_bounds _ _).2

theorem peak_defect_attained (d o : Int) (x : Entry) (xs : List Entry) :
    ∃ j, j ∈ x :: xs ∧ peakDefect d o (x :: xs) = magnitude (defect d o j) := by
  induction xs generalizing x with
  | nil =>
    refine ⟨x, .head _, ?_⟩
    change max (magnitude (defect d o x)) 0 = magnitude (defect d o x)
    rw [Int.max_def]
    by_cases h : magnitude (defect d o x) ≤ 0
    · rw [ite_eq_left h]
      exact ile_antisymm (ile_nonneg_ofNat _) h
    · rw [ite_eq_right h]
  | cons y ys ih =>
    rw [peakDefect, Int.max_def]
    by_cases h : magnitude (defect d o x) ≤ peakDefect d o (y :: ys)
    · rw [ite_eq_left h]
      obtain ⟨j, hj, he⟩ := ih y
      exact ⟨j, .tail _ hj, he⟩
    · rw [ite_eq_right h]
      exact ⟨x, .head _, rfl⟩

theorem weighted_defect_bound (d o : Int) (xs : List Entry) :
    magnitude (weightedDefect d o xs) ≤ (totals xs).mass * peakDefect d o xs := by
  induction xs with
  | nil => exact ile_refl_af 0
  | cons x xs ih =>
    obtain ⟨hx, hs⟩ := max_bounds (magnitude (defect d o x)) (peakDefect d o xs)
    rw [totals_cons, weightedDefect]
    change _ ≤ (x.weight + (totals xs).mass) * peakDefect d o (x :: xs)
    rw [iadd_mul]
    apply ile_trans_af (magnitude_triangle _ _)
    rw [magnitude_scale x.nonneg]
    exact iadd_le_iadd_af (imul_le_left x.nonneg hx)
      (ile_trans_af ih (imul_le_left (totals_nonneg xs) hs))

/-- This inequality still holds when every key is removed. In that case the
cleared expression represents no normalised output. -/
theorem eviction_bound (xs : List Entry) :
    magnitude (perturbation xs) ≤
      (totals (evicted xs)).mass * peakDefect (totals xs).mass (totals xs).output (evicted xs) := by
  rw [eviction_identity]
  exact weighted_defect_bound _ _ _

/-- The exact bound with the two positive denominators needed for normalisation. -/
theorem normalised_eviction_bound (xs : List Entry)
    (h : (totals (evicted xs)).mass < (totals xs).mass) :
    0 < (totals xs).mass ∧ 0 < (totals (kept xs)).mass ∧
      magnitude ((totals xs).mass * (totals (kept xs)).output -
        (totals (kept xs)).mass * (totals xs).output) ≤
        (totals (evicted xs)).mass * peakDefect (totals xs).mass (totals xs).output (evicted xs) := by
  refine ⟨?_, kept_positive xs h, ?_⟩
  · have hm := ilt_add_pos_nonneg (kept_positive xs h) (totals_nonneg (evicted xs))
    rw [totals_partition xs]
    exact hm
  · rw [kept_mass xs]
    exact eviction_bound xs

/-- Every single-key eviction saturates the bound, regardless of the other values. -/
theorem eviction_sharp (xs : List Entry) (x : Entry) (h : evicted xs = [x]) :
    magnitude (perturbation xs) =
      (totals (evicted xs)).mass * peakDefect (totals xs).mass (totals xs).output (evicted xs) := by
  rw [eviction_identity, h]
  obtain ⟨j, hj, he⟩ := peak_defect_attained (totals xs).mass (totals xs).output x []
  have hjx : j = x := by
    cases hj with
    | head => rfl
    | tail _ ht => cases ht
  rw [hjx] at he
  rw [he, weightedDefect, weightedDefect, iadd_zero, magnitude_scale x.nonneg, totals_cons]
  change _ = (x.weight + 0) * _
  rw [iadd_zero]

end ExactCert.Attention
