-- SPDX-License-Identifier: Apache-2.0
import OnlineSoftmaxMonoidCore

/-!
# Shared exponents, structured projections and error correction

The scale refers to integer units on a common binary grid. Rounding
certificates allow either choice at a tie. The code constructions use
systematic coordinates, with the check symbols stored after the data.
-/

namespace ExactCert3.Coding

/-! ## Shared binary scale -/

def scale : Nat → Int
  | 0 => 1
  | e+1 => 2 * scale e

theorem scale_pow (e : Nat) : scale e = (2 : Int)^e := by
  induction e with
  | zero => rfl
  | succ e ih =>
    change 2 * scale e = (2 : Int)^e * 2
    rw [ih, imul_comm]

def deq (e : Nat) (q : Int) := scale e * q

def residual (e : Nat) (x q : Int) := x - deq e q

def Within (r z : Int) := z ≤ r ∧ -z ≤ r

def Nearest (e : Nat) (x q : Int) := Within (scale e) (2 * residual e x q)

theorem scale_add (e f : Nat) : scale (e+f) = scale e * scale f := by
  induction f with
  | zero => exact (imul_one _).symm
  | succ f ih =>
    change 2 * scale (e + f) = scale e * (2 * scale f)
    rw [ih, ← imul_assoc, imul_comm 2, imul_assoc]

theorem scale_nonneg (e : Nat) : 0 ≤ scale e := by
  induction e with
  | zero => exact ile_nonneg_ofNat 1
  | succ e ih => exact imul_nonneg_af (ile_nonneg_ofNat 2) ih

theorem scale_growth (e : Nat) : scale e ≤ scale (e+1) := by
  have h := iadd_le_iadd_af (ile_refl_af (scale e)) (scale_nonneg e)
  rw [iadd_zero] at h
  change scale e ≤ 2 * scale e
  rw [itwo_mul]
  exact h

theorem scale_mono {e f : Nat} (h : e ≤ f) : scale e ≤ scale f := by
  induction h with
  | refl => exact ile_refl_af _
  | step _ ih => exact ile_trans_af ih (scale_growth _)

theorem scale_positive (e : Nat) : 0 < scale e :=
  scale_mono (Nat.zero_le e)

theorem scale_ne_zero (e : Nat) : scale e ≠ 0 := by
  intro h
  have hi := scale_positive e
  rw [h] at hi
  have h10 : (1 : Int) = 0 := ile_antisymm hi (ile_nonneg_ofNat 1)
  cases h10

theorem deq_sign (e : Nat) (q : Int) : deq e (-q) = -deq e q :=
  imul_neg _ _

theorem deq_add (e : Nat) (q r : Int) : deq e (q+r) = deq e q + deq e r :=
  imul_add _ _ _

theorem deq_sub (e : Nat) (q r : Int) : deq e (q-r) = deq e q - deq e r :=
  imul_sub _ _ _

theorem deq_compose (e f : Nat) (q : Int) : deq e (deq f q) = deq (e+f) q := by
  unfold deq
  rw [scale_add, imul_assoc]

theorem deq_rebase (e : Nat) (q : Int) : deq (e+1) q = deq e (2*q) :=
  (deq_compose e 1 q).symm

theorem deq_product (e f : Nat) (p q : Int) :
    deq e p * deq f q = deq (e+f) (p*q) := by
  unfold deq
  rw [scale_add, imul_four_swap]

theorem deq_injective {e : Nat} {p q : Int} (h : deq e p = deq e q) : p = q :=
  imul_cancel_ne_zero_af (scale_ne_zero e) h

theorem deq_order {e : Nat} {p q : Int} (h : p ≤ q) : deq e p ≤ deq e q :=
  imul_le_left (scale_nonneg e) h

theorem residual_exact (e : Nat) (q : Int) : residual e (deq e q) q = 0 :=
  isub_self _

theorem residual_recover (e : Nat) (x q : Int) : residual e x q + deq e q = x := by
  unfold residual
  rw [Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero]

theorem residual_sign (e : Nat) (x q : Int) : residual e (-x) (-q) = -residual e x q := by
  unfold residual
  rw [deq_sign, Int.sub_eq_add_neg, Int.sub_eq_add_neg, ineg_add]

theorem residual_add (e : Nat) (x y q r : Int) :
    residual e (x+y) (q+r) = residual e x q + residual e y r := by
  unfold residual
  rw [deq_add, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      ineg_add, iadd_four_swap]

theorem within_neg {r x : Int} (h : Within r x) : Within r (-x) := by
  exact ⟨h.2, (ineg_neg x).symm ▸ h.1⟩

theorem within_triangle {r s x y : Int} (hx : Within r x) (hy : Within s y) :
    Within (r+s) (x+y) := by
  refine ⟨iadd_le_iadd_af hx.1 hy.1, ?_⟩
  rw [ineg_add]
  exact iadd_le_iadd_af hx.2 hy.2

theorem within_scale {r x : Int} (e : Nat) (h : Within r x) :
    Within (deq e r) (deq e x) := by
  refine ⟨deq_order h.1, ?_⟩
  rw [← deq_sign]
  exact deq_order h.2

theorem nearest_exact (e : Nat) (q : Int) : Nearest e (deq e q) q := by
  unfold Nearest
  rw [residual_exact, imul_zero]
  exact ⟨scale_nonneg e, scale_nonneg e⟩

theorem nearest_sign {e : Nat} {x q : Int} (h : Nearest e x q) : Nearest e (-x) (-q) := by
  unfold Nearest
  rw [residual_sign, imul_neg]
  exact within_neg h

theorem quantization_triangle {e : Nat} {x y q r : Int}
    (hx : Nearest e x q) (hy : Nearest e y r) :
    Within (scale (e+1)) (2 * residual e (x+y) (q+r)) := by
  change Within (2*scale e) _
  rw [itwo_mul, residual_add, imul_add]
  exact within_triangle hx hy

theorem nearest_translate {e : Nat} {x q : Int} (h : Nearest e x q) (r : Int) :
    Nearest e (x+deq e r) (q+r) := by
  unfold Nearest
  rw [residual_add, residual_exact, iadd_zero]
  exact h

private theorem neg_order {a b : Int} (h : a ≤ b) : -b ≤ -a := by
  have t := iadd_le_iadd_af (ile_refl_af (-a)) (iadd_le_iadd_af h (ile_refl_af (-b)))
  rw [← iadd_assoc, iadd_neg_left, izero_add, iadd_neg_right, iadd_zero] at t
  exact t

private theorem cross_cell {s t : Int} (hs : (1 : Int) ≤ s)
    (ht : t ≤ s) (hc : s ≤ t + 2) : Within s (t + 2 - 2*s) := by
  have h2 : (2 : Int) ≤ 2*s := imul_le_left (ile_nonneg_ofNat 2) hs
  have h := iadd_le_iadd_af (iadd_le_iadd_af ht h2) (ile_refl_af (-(2*s)))
  rw [iadd_assoc s, iadd_neg_right, iadd_zero] at h
  refine ⟨h, ?_⟩
  rw [Int.sub_eq_add_neg, ineg_add, ineg_neg, itwo_mul s, ← iadd_assoc]
  have k := iadd_le_iadd_af (iadd_le_iadd_af (neg_order hc) (ile_refl_af s)) (ile_refl_af s)
  rw [iadd_neg_left, izero_add] at k
  exact k

theorem nearest_successor {e : Nat} {x q : Int} (h : Nearest e x q) :
    Nearest e (x+1) q ∨ Nearest e (x+1) (q+1) := by
  have t : 2 * residual e (x+1) q = 2 * residual e x q + 2 := by
    unfold residual
    rw [Int.sub_eq_add_neg, iadd_assoc, iadd_comm 1, ← iadd_assoc,
        imul_add, imul_one]
    rfl
  cases ile_total (2 * residual e x q + 2) (scale e) with
  | inl hlo =>
    left
    unfold Nearest
    rw [t]
    refine ⟨hlo, ?_⟩
    rw [ineg_add]
    have k := iadd_le_iadd_af h.2 (neg_order (ile_nonneg_ofNat 2))
    rw [show -(0 : Int) = 0 by rfl, iadd_zero] at k
    exact k
  | inr hhi =>
    right
    have u : residual e (x+1) (q+1) = residual e (x+1) q - scale e := by
      unfold residual deq
      rw [imul_add, imul_one, Int.sub_eq_add_neg, ineg_add, ← iadd_assoc]
      rfl
    unfold Nearest
    rw [u, imul_sub, t]
    exact cross_cell (scale_positive e) h.1 hhi

theorem nearest_exists (e : Nat) (x : Int) : ∃ q, Nearest e x q := by
  have pos (n : Nat) : ∃ q, Nearest e (Int.ofNat n) q := by
    induction n with
    | zero =>
      have h := nearest_exact e 0
      unfold deq at h
      rw [imul_zero] at h
      exact ⟨0, h⟩
    | succ n ih =>
      obtain ⟨q, h⟩ := ih
      cases nearest_successor h with
      | inl k => exact ⟨q, k⟩
      | inr k => exact ⟨q+1, k⟩
  cases x with
  | ofNat n => exact pos n
  | negSucc n =>
    obtain ⟨q, h⟩ := pos (n+1)
    exact ⟨-q, nearest_sign h⟩

theorem half_cell_tight (e : Nat) :
    Nearest (e+1) (scale e) 0 ∧ Nearest (e+1) (scale e) 1 := by
  have a : 2 * residual (e+1) (scale e) 0 = scale (e+1) := by
    unfold residual deq
    rw [imul_zero, Int.sub_eq_add_neg, show -(0 : Int) = 0 by rfl, iadd_zero]
    rfl
  have b : 2 * residual (e+1) (scale e) 1 = -scale (e+1) := by
    change 2 * (scale e - 2 * scale e * 1) = -(2 * scale e)
    rw [imul_one, itwo_mul (scale e), Int.sub_eq_add_neg, ineg_add,
        ← iadd_assoc, iadd_neg_right, izero_add, imul_neg, itwo_mul, ineg_add]
  have k := neg_order (scale_nonneg (e+1))
  have w : Within (scale (e+1)) (scale (e+1)) :=
    ⟨ile_refl_af _, ile_trans_af k (scale_nonneg _)⟩
  unfold Nearest
  rw [a, b]
  exact ⟨w, within_neg w⟩

/-! ## Block products on finite index lists -/

abbrev dot {ι : Type} (x y : ι → Int) (is : List ι) := Finite.dot is x y

theorem dot_append {ι : Type} (x y : ι → Int) (is js : List ι) :
    dot x y (is ++ js) = dot x y is + dot x y js := by
  induction is with
  | nil => exact (izero_add _).symm
  | cons i is ih =>
    change x i * y i + dot x y (is ++ js) = x i * y i + dot x y is + dot x y js
    rw [ih, iadd_assoc]

theorem dot_add {ι : Type} (x y z : ι → Int) (is : List ι) :
    dot (fun i => x i + y i) z is = dot x z is + dot y z is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change (x i + y i) * z i + dot _ z is = x i * z i + dot x z is + (y i * z i + dot y z is)
    rw [ih, iadd_mul, iadd_four_swap]

theorem block_dot_scale {ι : Type} (e f : Nat) (x y : ι → Int) (is : List ι) :
    dot (fun i => deq e (x i)) (fun i => deq f (y i)) is =
      deq (e+f) (dot x y is) := by
  induction is with
  | nil => exact (imul_zero _).symm
  | cons i is ih =>
    change deq e (x i) * deq f (y i) + dot _ _ is = deq (e+f) (x i * y i + dot x y is)
    rw [ih, deq_product, deq_add]

theorem block_energy_scale {ι : Type} (e : Nat) (x : ι → Int) (is : List ι) :
    dot (fun i => deq e (x i)) (fun i => deq e (x i)) is =
      scale e * scale e * dot x x is := by
  rw [block_dot_scale]
  unfold deq
  rw [scale_add]

theorem dot_error_split {ι : Type} (e : Nat) (x q y : ι → Int) (is : List ι) :
    dot (fun i => residual e (x i) (q i)) y is + dot (fun i => deq e (q i)) y is =
      dot x y is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change residual e (x i) (q i) * y i + dot _ y is + (deq e (q i) * y i + dot _ y is) =
      x i * y i + dot x y is
    rw [iadd_four_swap, ← iadd_mul, residual_recover, ih]

def magnitude : Int → Int
  | .ofNat n => .ofNat n
  | .negSucc n => .ofNat (n+1)

def mass {ι : Type} (y : ι → Int) : List ι → Int
  | [] => 0
  | i :: is => magnitude (y i) + mass y is

theorem within_product {r x : Int} (h : Within r x) (y : Int) :
    Within (r * magnitude y) (x * y) := by
  have pos (n : Nat) : Within (r * Int.ofNat n) (x * Int.ofNat n) := by
    refine ⟨imul_le_right (ile_nonneg_ofNat n) h.1, ?_⟩
    rw [← ineg_mul]
    exact imul_le_right (ile_nonneg_ofNat n) h.2
  cases y with
  | ofNat n => exact pos n
  | negSucc n =>
    change Within (r * Int.ofNat (n+1)) (x * -Int.ofNat (n+1))
    rw [imul_neg]
    exact within_neg (pos _)

theorem weighted_envelope {ι : Type} {e : Nat} {x q : ι → Int}
    (h : ∀ i, Nearest e (x i) (q i)) (y : ι → Int) (is : List ι) :
    Within (deq e (mass y is)) (2 * dot (fun i => residual e (x i) (q i)) y is) := by
  induction is with
  | nil =>
    change Within (scale e * 0) (2 * 0)
    rw [imul_zero, imul_zero]
    exact ⟨ile_refl_af _, ile_refl_af _⟩
  | cons i is ih =>
    change Within (deq e (magnitude (y i) + mass y is))
      (2 * (residual e (x i) (q i) * y i + dot _ y is))
    rw [deq_add, imul_add, ← imul_assoc]
    exact within_triangle (within_product (h i) (y i)) ih

theorem dot_quantization_gap {ι : Type} (e f : Nat) (x y q r : ι → Int) (is : List ι) :
    dot x y is - deq (e+f) (dot q r is) =
      dot (fun i => residual e (x i) (q i)) y is +
      dot (fun i => residual f (y i) (r i)) (fun i => deq e (q i)) is := by
  have flip (u v : ι → Int) : dot u v is = dot v u is := Finite.dot_comm is u v
  apply iadd_right_cancel (k := deq (e+f) (dot q r is))
  rw [Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero, iadd_assoc,
      ← block_dot_scale, flip (fun i => deq e (q i)) (fun i => deq f (r i)),
      dot_error_split, flip y, dot_error_split]

theorem block_error_envelope {ι : Type} {e f : Nat} {x y q r : ι → Int}
    (hx : ∀ i, Nearest e (x i) (q i)) (hy : ∀ i, Nearest f (y i) (r i)) (is : List ι) :
    Within (deq e (mass y is) + deq f (mass (fun i => deq e (q i)) is))
      (2 * (dot x y is - deq (e+f) (dot q r is))) := by
  rw [dot_quantization_gap, imul_add]
  exact within_triangle (weighted_envelope hx _ _) (weighted_envelope hy _ _)

/-! ## Two retained coordinates per block of four -/

structure Block where
  a : Int
  b : Int
  c : Int
  d : Int

inductive Mask where
  | ab | ac | ad | bc | bd | cd

def other : Mask → Mask
  | .ab => .cd
  | .ac => .bd
  | .ad => .bc
  | .bc => .ad
  | .bd => .ac
  | .cd => .ab

def keep (x : Block) : Mask → Block
  | .ab => ⟨x.a, x.b, 0, 0⟩
  | .ac => ⟨x.a, 0, x.c, 0⟩
  | .ad => ⟨x.a, 0, 0, x.d⟩
  | .bc => ⟨0, x.b, x.c, 0⟩
  | .bd => ⟨0, x.b, 0, x.d⟩
  | .cd => ⟨0, 0, x.c, x.d⟩

def plus (x y : Block) : Block := ⟨x.a+y.a, x.b+y.b, x.c+y.c, x.d+y.d⟩

def rescale (e : Nat) (x : Block) : Block :=
  ⟨deq e x.a, deq e x.b, deq e x.c, deq e x.d⟩

def inner (x y : Block) := x.a*y.a + x.b*y.b + (x.c*y.c + x.d*y.d)
def energy (x : Block) := inner x x
def score (x : Block) (m : Mask) := energy (keep x m)
def Largest (x : Block) (m : Mask) := ∀ n, score x n ≤ score x m

theorem complement_involution (m : Mask) : other (other m) = m := by
  cases m <;> rfl

theorem keep_idempotent (x : Block) (m : Mask) : keep (keep x m) m = keep x m := by
  cases m <;> rfl

theorem keep_disjoint (x : Block) (m : Mask) : keep (keep x m) (other m) = ⟨0,0,0,0⟩ := by
  cases m <;> rfl

theorem keep_reconstruct (x : Block) (m : Mask) :
    plus (keep x m) (keep x (other m)) = x := by
  cases m <;> dsimp only [plus, keep, other] <;>
    repeat first | rw [iadd_zero] | rw [izero_add]

theorem keep_add (x y : Block) (m : Mask) :
    keep (plus x y) m = plus (keep x m) (keep y m) := by
  cases m <;> rfl

theorem keep_rescale (x : Block) (m : Mask) (e : Nat) :
    keep (rescale e x) m = rescale e (keep x m) := by
  cases m <;> dsimp only [rescale, keep, deq] <;> rw [imul_zero]

theorem inner_add (x y z : Block) : inner (plus x y) z = inner x z + inner y z := by
  change (x.a+y.a)*z.a + (x.b+y.b)*z.b + ((x.c+y.c)*z.c + (x.d+y.d)*z.d) = _
  rw [iadd_mul, iadd_mul, iadd_mul, iadd_mul,
      iadd_four_swap (x.a*z.a), iadd_four_swap (x.c*z.c), iadd_four_swap]
  rfl

theorem inner_rescale (x y : Block) (e f : Nat) :
    inner (rescale e x) (rescale f y) = deq (e+f) (inner x y) := by
  dsimp only [inner, rescale]
  rw [deq_product, deq_product, deq_product, deq_product, deq_add, deq_add, deq_add]

theorem keep_self_adjoint (x y : Block) (m : Mask) :
    inner (keep x m) y = inner x (keep y m) := by
  cases m <;> dsimp only [keep, inner] <;> rw [izero_mul, izero_mul, imul_zero, imul_zero]

theorem keep_orthogonal (x y : Block) (m : Mask) :
    inner (keep x m) (keep y (other m)) = 0 := by
  rw [← keep_self_adjoint, keep_disjoint]
  change 0 * y.a + 0 * y.b + (0 * y.c + 0 * y.d) = 0
  rw [izero_mul, izero_mul, izero_mul, izero_mul]
  rfl

theorem score_inner (x : Block) (m : Mask) : score x m = inner (keep x m) x := by
  unfold score energy
  rw [← keep_self_adjoint, keep_idempotent]

theorem energy_split (x : Block) (m : Mask) : score x m + score x (other m) = energy x := by
  rw [score_inner, score_inner, ← inner_add, keep_reconstruct]
  rfl

theorem score_nonnegative (x : Block) (m : Mask) : 0 ≤ score x m :=
  ile_add_nonneg (ile_add_nonneg (isq_nonneg_af _) (isq_nonneg_af _))
    (ile_add_nonneg (isq_nonneg_af _) (isq_nonneg_af _))

theorem projection_contraction (x : Block) (m : Mask) : score x m ≤ energy x := by
  have h := iadd_le_iadd_af (ile_refl_af (score x m)) (score_nonnegative x (other m))
  rw [iadd_zero, energy_split] at h
  exact h

theorem score_scale (x : Block) (m : Mask) (e : Nat) :
    score (rescale e x) m = deq (e+e) (score x m) := by
  unfold score energy
  rw [keep_rescale, inner_rescale]

theorem largest_rescale {x : Block} {m : Mask} (h : Largest x m) (e : Nat) :
    Largest (rescale e x) m := by
  intro n
  rw [score_scale, score_scale]
  exact deq_order (h n)

def better (x : Block) (m n : Mask) := if score x m ≤ score x n then n else m

theorem better_bounds (x : Block) (m n : Mask) :
    score x m ≤ score x (better x m n) ∧ score x n ≤ score x (better x m n) := by
  unfold better
  by_cases h : score x m ≤ score x n
  · rw [ite_eq_left h]
    exact ⟨h, ile_refl_af _⟩
  · rw [ite_eq_right h]
    cases ile_total (score x m) (score x n) with
    | inl k => exact False.elim (h k)
    | inr k => exact ⟨ile_refl_af _, k⟩

/-- Compare the three complementary pairs of masks, then their winners. -/
def topTwo (x : Block) : Mask :=
  better x (better x (better x .ab .cd) (better x .ac .bd)) (better x .ad .bc)

theorem topTwo_optimal (x : Block) : Largest x (topTwo x) := by
  have f := better_bounds x (better x (better x .ab .cd) (better x .ac .bd))
    (better x .ad .bc)
  have s := better_bounds x (better x .ab .cd) (better x .ac .bd)
  have p := ile_trans_af s.1 f.1
  have q := ile_trans_af s.2 f.1
  intro m
  cases m with
  | ab => exact ile_trans_af (better_bounds x .ab .cd).1 p
  | ac => exact ile_trans_af (better_bounds x .ac .bd).1 q
  | ad => exact ile_trans_af (better_bounds x .ad .bc).1 f.2
  | bc => exact ile_trans_af (better_bounds x .ad .bc).2 f.2
  | bd => exact ile_trans_af (better_bounds x .ac .bd).2 q
  | cd => exact ile_trans_af (better_bounds x .ab .cd).2 p

theorem residual_minimal {x : Block} {m : Mask} (h : Largest x m) (n : Mask) :
    score x (other m) ≤ score x (other n) := by
  have k (p : Mask) : score x (other p) = energy x - score x p := by
    rw [← energy_split x p, iadd_comm (score x p), Int.sub_eq_add_neg, iadd_assoc,
        iadd_neg_right, iadd_zero]
  rw [k, k, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  exact iadd_le_iadd_af (ile_refl_af _) (neg_order (h n))

theorem topTwo_half (x : Block) : energy x ≤ 2 * score x (topTwo x) := by
  rw [itwo_mul, ← energy_split x (topTwo x)]
  exact iadd_le_iadd_af (ile_refl_af _) (topTwo_optimal x _)

theorem tail_half (x : Block) : 2 * score x (other (topTwo x)) ≤ energy x := by
  rw [itwo_mul, ← energy_split x (topTwo x)]
  exact iadd_le_iadd_af (topTwo_optimal x _) (ile_refl_af _)

theorem equal_amplitudes_sharp (a : Int) (m : Mask) :
    2 * score ⟨a,a,a,a⟩ m = energy ⟨a,a,a,a⟩ := by
  cases m <;> dsimp only [score, keep, energy, inner] <;> rw [itwo_mul, imul_zero] <;>
    repeat first | rw [iadd_zero] | rw [izero_add]

theorem all_ones_tight :
    energy ⟨1,1,1,1⟩ = 4 ∧ score ⟨1,1,1,1⟩ (topTwo ⟨1,1,1,1⟩) = 2 :=
  ⟨rfl, rfl⟩

/-! ## Binary sums, parity and Hamming distance

An unpaired position costs one. This extends equal-length Hamming
distance to lists of arbitrary lengths using a third, blank symbol.
-/

theorem xor_assoc (a b c : Bool) : ((a ^^ b) ^^ c) = (a ^^ (b ^^ c)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem xor_comm (a b : Bool) : (a ^^ b) = (b ^^ a) := by
  cases a <;> cases b <;> rfl

theorem xor_self (a : Bool) : (a ^^ a) = false := by
  cases a <;> rfl

theorem xor_zero (a : Bool) : (a ^^ false) = a := by
  cases a <;> rfl

theorem xor_cancel (a b : Bool) : ((a ^^ b) ^^ b) = a := by
  rw [xor_assoc, xor_self, xor_zero]

theorem xor_trivial {a b : Bool} (h : (a ^^ b) = false) : a = b := by
  rw [← xor_cancel a b, h, xor_comm, xor_zero]

theorem xor_shuffle (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  rw [xor_assoc, ← xor_assoc b, xor_comm b c, xor_assoc c, ← xor_assoc]

def parity {ι : Type} (x : ι → Bool) : List ι → Bool
  | [] => false
  | i :: is => x i ^^ parity x is

theorem parity_append {ι : Type} (x : ι → Bool) (is js : List ι) :
    parity x (is ++ js) = (parity x is ^^ parity x js) := by
  induction is with
  | nil => exact ((xor_comm false _).trans (xor_zero _)).symm
  | cons i is ih =>
    change (x i ^^ parity x (is ++ js)) = ((x i ^^ parity x is) ^^ parity x js)
    rw [ih, xor_assoc]

theorem parity_linear {ι : Type} (x y : ι → Bool) (is : List ι) :
    parity (fun i => x i ^^ y i) is = (parity x is ^^ parity y is) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change ((x i ^^ y i) ^^ parity _ is) = ((x i ^^ parity x is) ^^ (y i ^^ parity y is))
    rw [ih, xor_shuffle]

theorem parity_kernel {ι κ : Type} (H : κ → List ι) {x y : ι → Bool}
    (hx : ∀ r, parity x (H r) = false) (hy : ∀ r, parity y (H r) = false) :
    ∀ r, parity (fun i => x i ^^ y i) (H r) = false := by
  intro r
  rw [parity_linear, hx, hy, xor_self]

def bit : Bool → Nat
  | false => 0
  | true => 1

def dist : List Bool → List Bool → Nat
  | [], ys => ys.length
  | _ :: xs, [] => xs.length + 1
  | x :: xs, y :: ys => dist xs ys + bit (x ^^ y)

theorem bit_triangle (a b c : Bool) :
    bit (a ^^ c) ≤ bit (a ^^ b) + bit (b ^^ c) := by
  cases a <;> cases b <;> cases c <;> decide

theorem dist_nonneg (xs ys : List Bool) : 0 ≤ dist xs ys := Nat.zero_le _

theorem dist_empty (xs : List Bool) : dist xs [] = xs.length := by
  cases xs <;> rfl

theorem dist_symm (xs ys : List Bool) : dist xs ys = dist ys xs := by
  induction xs generalizing ys with
  | nil => exact (dist_empty ys).symm
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      change dist xs ys + bit (x ^^ y) = dist ys xs + bit (y ^^ x)
      rw [ih, xor_comm]

theorem dist_self (xs : List Bool) : dist xs xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change dist xs xs + bit (x ^^ x) = 0
    rw [ih, xor_self]
    rfl

theorem dist_zero_iff (xs ys : List Bool) : dist xs ys = 0 ↔ xs = ys := by
  constructor
  · induction xs generalizing ys with
    | nil =>
      cases ys with
      | nil => exact fun _ => rfl
      | cons y ys => intro h; cases h
    | cons x xs ih =>
      cases ys with
      | nil => intro h; cases h
      | cons y ys =>
        intro h
        change dist xs ys + bit (x ^^ y) = 0 at h
        have hd := ih ys (Nat.eq_zero_of_add_eq_zero_right h)
        have hb := Nat.eq_zero_of_add_eq_zero_left h
        have he : (x ^^ y) = false := by
          cases k : x ^^ y with
          | false => rfl
          | true => rw [k] at hb; cases hb
        rw [hd, xor_trivial he]
  · intro h
    rw [h, dist_self]

theorem dist_length_bound (xs ys : List Bool) : xs.length ≤ dist xs ys + ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    cases ys with
    | nil => exact Nat.le_refl _
    | cons y ys =>
      change xs.length + 1 ≤ dist xs ys + bit (x ^^ y) + (ys.length + 1)
      rw [← Nat.add_assoc]
      exact Nat.succ_le_succ (Nat.le_trans (ih ys)
        (Nat.add_le_add (Nat.le_add_right _ _) (Nat.le_refl _)))

theorem dist_length_sum (xs ys : List Bool) : dist xs ys ≤ xs.length + ys.length := by
  induction xs generalizing ys with
  | nil => change ys.length ≤ 0 + ys.length; rw [Nat.zero_add]; exact Nat.le_refl _
  | cons x xs ih =>
    cases ys with
    | nil => exact Nat.le_refl _
    | cons y ys =>
      change dist xs ys + bit (x ^^ y) ≤ xs.length + 1 + (ys.length + 1)
      rw [nat_four_swap]
      apply Nat.add_le_add (ih ys)
      cases x ^^ y <;> decide

theorem dist_triangle (xs ys zs : List Bool) : dist xs zs ≤ dist xs ys + dist ys zs := by
  induction xs generalizing ys zs with
  | nil =>
    rw [Nat.add_comm, dist_symm ys zs]
    exact dist_length_bound zs ys
  | cons x xs ih =>
    cases ys with
    | nil =>
      rw [dist_empty]
      exact dist_length_sum _ _
    | cons y ys =>
      cases zs with
      | nil =>
        rw [dist_empty, dist_empty]
        exact dist_length_bound _ _
      | cons z zs =>
        change dist xs zs + bit (x ^^ z) ≤
          dist xs ys + bit (x ^^ y) + (dist ys zs + bit (y ^^ z))
        rw [nat_four_swap]
        exact Nat.add_le_add (ih ys zs) (bit_triangle x y z)

theorem dist_prefix (ps xs ys : List Bool) : dist (ps ++ xs) (ps ++ ys) = dist xs ys := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change dist (ps ++ xs) (ps ++ ys) + bit (p ^^ p) = _
    rw [ih, xor_self]
    rfl

theorem dist_append {xs ys : List Bool} (h : xs.length = ys.length) (us vs : List Bool) :
    dist (xs ++ us) (ys ++ vs) = dist xs ys + dist us vs := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact (Nat.zero_add _).symm
    | cons y ys => cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      change dist (xs ++ us) (ys ++ vs) + bit (x ^^ y) =
        dist xs ys + bit (x ^^ y) + dist us vs
      rw [ih (Nat.succ.inj h), Nat.add_right_comm]

/-! ## The systematic binary [7,4,3] code

In little-endian order the columns have labels 3, 5, 6 and 7 for
data, then 1, 2 and 4 for parity. Thus every nonzero syndrome is a
column, which also explains the ambiguity after two changes.
-/

structure Payload where
  a : Bool
  b : Bool
  c : Bool
  d : Bool

structure Syndrome where
  x : Bool
  y : Bool
  z : Bool

structure Word where
  data : Payload
  checks : Syndrome

def zeroP : Payload := ⟨false,false,false,false⟩
def zeroS : Syndrome := ⟨false,false,false⟩
def zeroW : Word := ⟨zeroP,zeroS⟩

def addP (p q : Payload) : Payload := ⟨p.a ^^ q.a, p.b ^^ q.b, p.c ^^ q.c, p.d ^^ q.d⟩
def addS (s t : Syndrome) : Syndrome := ⟨s.x ^^ t.x, s.y ^^ t.y, s.z ^^ t.z⟩
def addW (x y : Word) : Word := ⟨addP x.data y.data, addS x.checks y.checks⟩

def rows (p : Payload) : Syndrome :=
  ⟨p.a ^^ p.b ^^ p.d, p.a ^^ p.c ^^ p.d, p.b ^^ p.c ^^ p.d⟩

def encode (p : Payload) : Word := ⟨p, rows p⟩
def syndrome (w : Word) := addS w.checks (rows w.data)

def bits (w : Word) : List Bool :=
  [w.data.a, w.data.b, w.data.c, w.data.d, w.checks.x, w.checks.y, w.checks.z]

def distance (u v : Word) := dist (bits u) (bits v)
def weight (w : Word) := distance w zeroW

theorem bits_injective {u v : Word} (h : bits u = bits v) : u = v := by
  cases u with
  | mk p s =>
    cases v with
    | mk q t =>
      cases p
      cases q
      cases s
      cases t
      cases h
      rfl

theorem distance_nonneg (u v : Word) : 0 ≤ distance u v := dist_nonneg _ _

theorem distance_symm (u v : Word) : distance u v = distance v u := dist_symm _ _

theorem distance_zero_iff (u v : Word) : distance u v = 0 ↔ u = v :=
  ⟨fun h => bits_injective ((dist_zero_iff _ _).1 h), fun h => (dist_zero_iff _ _).2 (congrArg bits h)⟩

theorem distance_triangle (u v w : Word) :
    distance u w ≤ distance u v + distance v w := dist_triangle _ _ _

theorem distance_as_weight (u v : Word) : distance u v = weight (addW u v) := by
  dsimp only [distance, weight, bits, addW, addP, addS, zeroW, zeroP, zeroS, dist]
  rw [xor_zero, xor_zero, xor_zero, xor_zero, xor_zero, xor_zero, xor_zero]

theorem syndrome_trivial {s t : Syndrome} (h : addS s t = zeroS) : s = t := by
  have a := xor_trivial (a := s.x) (b := t.x) (congrArg Syndrome.x h)
  have b := xor_trivial (a := s.y) (b := t.y) (congrArg Syndrome.y h)
  have c := xor_trivial (a := s.z) (b := t.z) (congrArg Syndrome.z h)
  exact congrArg (fun v => Syndrome.mk v s.y s.z) a |>.trans
    ((congrArg (fun v => Syndrome.mk t.x v s.z) b).trans
       (congrArg (fun v => Syndrome.mk t.x t.y v) c))

theorem syndrome_self (s : Syndrome) : addS s s = zeroS := by
  unfold addS
  rw [xor_self, xor_self, xor_self]
  rfl

theorem syndrome_zero (s : Syndrome) : addS zeroS s = s := by
  dsimp only [addS, zeroS]
  rw [xor_comm false s.x, xor_comm false s.y, xor_comm false s.z, xor_zero, xor_zero, xor_zero]

theorem word_cancel (u v : Word) : addW (addW u v) v = u := by
  dsimp only [addW, addP, addS]
  rw [xor_cancel, xor_cancel, xor_cancel, xor_cancel, xor_cancel, xor_cancel, xor_cancel]

theorem word_recover (u v : Word) : addW u (addW u v) = v := by
  have k (a b : Bool) : (a ^^ (a ^^ b)) = b := by
    rw [← xor_assoc, xor_self, xor_comm, xor_zero]
  dsimp only [addW, addP, addS]
  rw [k, k, k, k, k, k, k]

theorem word_zero (u : Word) : addW u zeroW = u := by
  dsimp only [addW, addP, addS, zeroW, zeroP, zeroS]
  rw [xor_zero, xor_zero, xor_zero, xor_zero, xor_zero, xor_zero, xor_zero]

theorem rows_linear (p q : Payload) : rows (addP p q) = addS (rows p) (rows q) := by
  dsimp only [addP, addS, rows]
  rw [xor_shuffle p.a q.a p.b, xor_shuffle (p.a ^^ p.b),
      xor_shuffle p.a q.a p.c, xor_shuffle (p.a ^^ p.c),
      xor_shuffle p.b q.b p.c, xor_shuffle (p.b ^^ p.c)]

theorem generator_linear (p q : Payload) : encode (addP p q) = addW (encode p) (encode q) := by
  dsimp only [encode, addW]
  rw [rows_linear]

theorem syndrome_linear (u v : Word) :
    syndrome (addW u v) = addS (syndrome u) (syndrome v) := by
  dsimp only [syndrome, addW]
  rw [rows_linear]
  dsimp only [addS]
  rw [xor_shuffle u.checks.x, xor_shuffle u.checks.y, xor_shuffle u.checks.z]

theorem code_closed {u v : Word} (hu : syndrome u = zeroS) (hv : syndrome v = zeroS) :
    syndrome (addW u v) = zeroS := by
  rw [syndrome_linear, hu, hv, syndrome_self]

theorem generator_orthogonality (p : Payload) : syndrome (encode p) = zeroS :=
  syndrome_self _

theorem check_complete (w : Word) : syndrome w = zeroS ↔ w = encode w.data := by
  constructor
  · intro h
    exact congrArg (Word.mk w.data) (syndrome_trivial h)
  · intro h
    exact (congrArg syndrome h).trans (generator_orthogonality _)

theorem generator_injective {p q : Payload} (h : encode p = encode q) : p = q :=
  congrArg Word.data h

theorem weight_lower {p : Payload} (h : p ≠ zeroP) : 3 ≤ weight (encode p) := by
  obtain ⟨a,b,c,d⟩ := p
  cases a <;> cases b <;> cases c <;> cases d <;>
    first | exact False.elim (h rfl) | decide

theorem minimum_distance {p q : Payload} (h : p ≠ q) : 3 ≤ distance (encode p) (encode q) := by
  rw [distance_as_weight, ← generator_linear]
  apply weight_lower
  intro k
  have hk : addW (encode p) (encode q) = zeroW := by
    rw [← generator_linear, k]
    rfl
  exact h (generator_injective ((distance_zero_iff _ _).1 (by
    rw [distance_as_weight, hk]
    rfl)))

theorem distance_attained : distance (encode ⟨true,false,false,false⟩) (encode zeroP) = 3 := rfl

/-- Inverse column table. The zero entry accounts for a clean channel. -/
def leader : Syndrome → Word
  | ⟨false,false,false⟩ => zeroW
  | ⟨true, false,false⟩ => ⟨zeroP,⟨true,false,false⟩⟩
  | ⟨false,true, false⟩ => ⟨zeroP,⟨false,true,false⟩⟩
  | ⟨true, true, false⟩ => ⟨⟨true,false,false,false⟩,zeroS⟩
  | ⟨false,false,true ⟩ => ⟨zeroP,⟨false,false,true⟩⟩
  | ⟨true, false,true ⟩ => ⟨⟨false,true,false,false⟩,zeroS⟩
  | ⟨false,true, true ⟩ => ⟨⟨false,false,true,false⟩,zeroS⟩
  | ⟨true, true, true ⟩ => ⟨⟨false,false,false,true⟩,zeroS⟩

def correct (w : Word) := addW w (leader (syndrome w))

theorem syndrome_table (s : Syndrome) : syndrome (leader s) = s := by
  obtain ⟨x,y,z⟩ := s
  cases x <;> cases y <;> cases z <;> rfl

theorem leader_injective {s t : Syndrome} (h : leader s = leader t) : s = t := by
  rw [← syndrome_table s, h, syndrome_table]

theorem leader_single {s : Syndrome} (h : s ≠ zeroS) : weight (leader s) = 1 := by
  obtain ⟨x,y,z⟩ := s
  cases x <;> cases y <;> cases z <;> first | rfl | exact False.elim (h rfl)

theorem leader_bound (s : Syndrome) : weight (leader s) ≤ 1 := by
  obtain ⟨x,y,z⟩ := s
  cases x <;> cases y <;> cases z <;> decide

theorem corrected_valid (w : Word) : syndrome (correct w) = zeroS := by
  unfold correct
  rw [syndrome_linear, syndrome_table, syndrome_self]

theorem corrected_radius (w : Word) : distance w (correct w) ≤ 1 := by
  unfold correct
  rw [distance_as_weight, word_recover]
  exact leader_bound _

theorem corrected_clean {w : Word} (h : syndrome w = zeroS) : correct w = w := by
  unfold correct
  rw [h]
  exact word_zero _

theorem corrected_twice (w : Word) : correct (correct w) = correct w :=
  corrected_clean (corrected_valid _)

theorem single_error_corrected (p : Payload) (s : Syndrome) :
    correct (addW (encode p) (leader s)) = encode p := by
  unfold correct
  rw [syndrome_linear, generator_orthogonality, syndrome_table, syndrome_zero, word_cancel]

theorem encoded_separation {p q : Payload} (h : distance (encode p) (encode q) ≤ 2) :
    p = q := by
  have small (r : Payload) (hr : weight (encode r) ≤ 2) : r = zeroP := by
    obtain ⟨a,b,c,d⟩ := r
    cases a <;> cases b <;> cases c <;> cases d <;>
      first | rfl | exact False.elim (Nat.not_lt_of_le hr (by decide))
  rw [distance_as_weight, ← generator_linear] at h
  apply generator_injective
  apply (distance_zero_iff _ _).1
  rw [distance_as_weight, ← generator_linear, small _ h]
  rfl

theorem unique_within_one {w : Word} {p q : Payload}
    (hp : distance w (encode p) ≤ 1) (hq : distance w (encode q) ≤ 1) : p = q := by
  apply encoded_separation
  rw [distance_symm] at hp
  exact Nat.le_trans (distance_triangle _ _ _) (Nat.add_le_add hp hq)

theorem correct_within_one {w : Word} {p : Payload} (h : distance w (encode p) ≤ 1) :
    correct w = encode p := by
  have k := (check_complete _).1 (corrected_valid w)
  have b := corrected_radius w
  rw [k] at b
  exact k.trans (congrArg encode (unique_within_one b h))

theorem channel_error_distance (w e : Word) : distance (addW w e) w = weight e := by
  rw [distance_symm, distance_as_weight, word_recover]

theorem any_single_corrected (p : Payload) {e : Word} (h : weight e = 1) :
    correct (addW (encode p) e) = encode p := by
  apply correct_within_one
  rw [channel_error_distance, h]
  exact Nat.le_refl _

theorem unit_column_complete {e : Word} (h : weight e = 1) : leader (syndrome e) = e := by
  have h0 : distance e (encode zeroP) ≤ 1 := by
    change weight e ≤ 1
    rw [h]
    exact Nat.le_refl _
  have k : addW e (leader (syndrome e)) = zeroW := correct_within_one h0
  rw [← word_recover e (leader (syndrome e)), k, word_zero]

theorem unit_column_unique {e f : Word} (he : weight e = 1) (hf : weight f = 1)
    (hs : syndrome e = syndrome f) : e = f := by
  rw [← unit_column_complete he, hs, unit_column_complete hf]

theorem distinct_columns_weight {s t : Syndrome} (hs : s ≠ zeroS) (ht : t ≠ zeroS)
    (hne : s ≠ t) : weight (addW (leader s) (leader t)) = 2 := by
  obtain ⟨a,b,c⟩ := s
  obtain ⟨d,e,f⟩ := t
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    first | exact False.elim (hs rfl) | exact False.elim (ht rfl) |
            exact False.elim (hne rfl) | rfl

theorem double_detection (p : Payload) {e : Word} (h : weight e = 2) :
    syndrome (addW (encode p) e) ≠ zeroS := by
  intro hz
  have hv := (check_complete _).1 hz
  have hd := (channel_error_distance (encode p) e).trans h
  rw [hv] at hd
  have he := encoded_separation (Nat.le_of_eq hd)
  rw [he, (distance_zero_iff _ _).2 rfl] at hd
  cases hd

theorem syndrome_collision {e : Word} (h : weight e = 2) :
    ∃ f, weight f = 1 ∧ syndrome f = syndrome e := by
  have hn : syndrome e ≠ zeroS := by
    have k := double_detection zeroP h
    rw [syndrome_linear, generator_orthogonality, syndrome_zero] at k
    exact k
  exact ⟨leader (syndrome e), leader_single hn, syndrome_table _⟩

theorem double_miscorrection (p : Payload) {e : Word} (h : weight e = 2) :
    correct (addW (encode p) e) ≠ encode p := by
  intro he
  have k := corrected_radius (addW (encode p) e)
  rw [he, channel_error_distance, h] at k
  exact Nat.not_succ_le_self 1 k

/-! ## Extended Reed–Solomon over the three-element field

The linear polynomial a + bX is evaluated at 0, 1 and -1. Its
coefficient b supplies the projective coordinate at infinity.
-/

abbrev F := Fin 3

-- Use the three canonical representatives directly.
local instance : OfNat F 0 := ⟨⟨0, by decide⟩⟩
local instance : OfNat F 1 := ⟨⟨1, by decide⟩⟩
local instance : OfNat F 2 := ⟨⟨2, by decide⟩⟩

private theorem f_cases (x : F) : x = 0 ∨ x = 1 ∨ x = 2 := by
  obtain ⟨n,hn⟩ := x
  cases n with
  | zero => exact .inl rfl
  | succ n =>
    cases n with
    | zero => exact .inr (.inl rfl)
    | succ n =>
      cases n with
      | zero => exact .inr (.inr rfl)
      | succ n => exact False.elim (Nat.not_lt_of_le (Nat.le_add_left 3 n) hn)

private theorem f_assoc (a b c : F) : (a+b)+c = a+(b+c) := by
  rcases f_cases a with rfl | rfl | rfl <;>
    rcases f_cases b with rfl | rfl | rfl <;>
      rcases f_cases c with rfl | rfl | rfl <;> rfl

private theorem f_comm (a b : F) : a+b = b+a := by
  rcases f_cases a with rfl | rfl | rfl <;>
    rcases f_cases b with rfl | rfl | rfl <;> rfl

private theorem f_zero (a : F) : 0 + a = a := by
  rcases f_cases a with rfl | rfl | rfl <;> rfl

private theorem f_sub (a b : F) : a-b = a+(0-b) := by
  rcases f_cases a with rfl | rfl | rfl <;>
    rcases f_cases b with rfl | rfl | rfl <;> rfl

private theorem f_neg_add (a b : F) : 0-(a+b) = (0-a)+(0-b) := by
  rcases f_cases a with rfl | rfl | rfl <;>
    rcases f_cases b with rfl | rfl | rfl <;> rfl

private theorem f_shuffle (a b c d : F) : (a+b)+(c+d) = (a+c)+(b+d) := by
  rw [f_assoc, ← f_assoc b, f_comm b c, f_assoc c, ← f_assoc]

private theorem f_sub_shuffle (a b c d : F) : (a+b)-(c+d) = (a-c)+(b-d) := by
  rw [f_sub, f_neg_add, f_shuffle, ← f_sub, ← f_sub]

private theorem f_cancel (a b : F) : (a+b)-b = a := by
  rcases f_cases a with rfl | rfl | rfl <;>
    rcases f_cases b with rfl | rfl | rfl <;> rfl

private theorem f_self (a : F) : a-a = 0 := by
  rcases f_cases a with rfl | rfl | rfl <;> rfl

private theorem f_sub_trivial {a b : F} (h : a-b = 0) : a = b := by
  rcases f_cases a with rfl | rfl | rfl <;>
    rcases f_cases b with rfl | rfl | rfl <;> first | rfl | cases h

structure RSWord where
  v0 : F
  vp : F
  vm : F
  vi : F

def rs (a b : F) : RSWord := ⟨a,a+b,a-b,b⟩
def rsAdd (x y : RSWord) : RSWord := ⟨x.v0+y.v0,x.vp+y.vp,x.vm+y.vm,x.vi+y.vi⟩
def rsSub (x y : RSWord) : RSWord := ⟨x.v0-y.v0,x.vp-y.vp,x.vm-y.vm,x.vi-y.vi⟩
def checks (x : RSWord) : F × F := (x.v0+x.vi-x.vp, x.v0-x.vi-x.vm)

inductive Slot where
  | zero | one | minusOne | infinity

def symbolError (d : F) : Slot → RSWord
  | .zero => ⟨d,0,0,0⟩
  | .one => ⟨0,d,0,0⟩
  | .minusOne => ⟨0,0,d,0⟩
  | .infinity => ⟨0,0,0,d⟩

def rsLeader (s : F × F) : RSWord :=
  if s.1 = 0 then symbolError (0-s.2) .minusOne
  else if s.2 = 0 then symbolError (0-s.1) .one
  else if s.1 = s.2 then symbolError s.1 .zero
  else symbolError s.1 .infinity

def rsCorrect (w : RSWord) := rsSub w (rsLeader (checks w))

theorem rs_linear (a b c d : F) : rs (a+c) (b+d) = rsAdd (rs a b) (rs c d) := by
  dsimp only [rs, rsAdd]
  rw [f_shuffle, f_sub_shuffle]

theorem rs_checks_linear (u v : RSWord) :
    checks (rsAdd u v) = ((checks u).1 + (checks v).1, (checks u).2 + (checks v).2) := by
  dsimp only [checks, rsAdd]
  rw [f_shuffle, f_sub_shuffle, f_sub_shuffle, f_sub_shuffle]

theorem rs_orthogonality (a b : F) : checks (rs a b) = (0,0) := by
  dsimp only [rs, checks]
  rw [f_self, f_self]

theorem rs_kernel (w : RSWord) : checks w = (0,0) ↔ w = rs w.v0 w.vi := by
  constructor
  · intro h
    have hp := f_sub_trivial (a := w.v0+w.vi) (b := w.vp) (congrArg Prod.fst h)
    have hm := f_sub_trivial (a := w.v0-w.vi) (b := w.vm) (congrArg Prod.snd h)
    unfold rs
    rw [hp, hm]
  · intro h
    exact (congrArg checks h).trans (rs_orthogonality _ _)

theorem rs_residual (a b : F) (e : RSWord) : checks (rsAdd (rs a b) e) = checks e := by
  rw [rs_checks_linear, rs_orthogonality]
  exact Prod.ext (f_zero _) (f_zero _)

theorem rs_table (s : F × F) : checks (rsLeader s) = s := by
  obtain ⟨x,y⟩ := s
  rcases f_cases x with rfl | rfl | rfl <;>
    rcases f_cases y with rfl | rfl | rfl <;> rfl

theorem rs_single_recovered (d : F) (i : Slot) :
    rsLeader (checks (symbolError d i)) = symbolError d i := by
  cases i <;> rcases f_cases d with rfl | rfl | rfl <;> rfl

theorem rs_unique {d k : F} {i j : Slot} (h : checks (symbolError d i) = checks (symbolError k j)) :
    symbolError d i = symbolError k j := by
  rw [← rs_single_recovered d i, h, rs_single_recovered]

theorem rs_single_corrected (a b d : F) (i : Slot) :
    rsCorrect (rsAdd (rs a b) (symbolError d i)) = rs a b := by
  unfold rsCorrect
  rw [rs_residual, rs_single_recovered]
  dsimp only [rsAdd, rsSub]
  rw [f_cancel, f_cancel, f_cancel, f_cancel]

def nonzero (x : F) : Nat := if x = 0 then 0 else 1
def symbolWeight (x : RSWord) := nonzero x.v0 + nonzero x.vp + nonzero x.vm + nonzero x.vi

theorem rs_minimum_weight {a b : F} (h : (a,b) ≠ (0,0)) : symbolWeight (rs a b) = 3 := by
  rcases f_cases a with rfl | rfl | rfl <;>
    rcases f_cases b with rfl | rfl | rfl <;> first | rfl | exact False.elim (h rfl)

end ExactCert3.Coding
