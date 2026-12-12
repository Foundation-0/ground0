-- SPDX-License-Identifier: Apache-2.0
import LorentzSchwarzschildRelativityCore

/-!
# Frame bounds, compressed updates and shared attention

Lists index coordinates, features and heads. Sums count multiplicities.
The coherence and dimension bounds ask for distinct feature indices.
A squared length is always an integer, even when a projection or mean
uses a separate scale.
-/

namespace ExactCert6.Frames
open Finite PExpr

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

variable {I J K : Type}

/-! ## Quadratic forms and the Gram determinant -/

def count (xs : List I) := total xs fun _ => 1
def energy (xs : List I) (u : I → Int) := dot xs u u

theorem sum_nonneg (xs : List I) {f : I → Int} (h : ∀ i, 0 ≤ f i) : 0 ≤ total xs f :=
  (total_zero xs) ▸ (total_mono xs (f := fun _ => 0) h)

theorem count_nonneg (xs : List I) : 0 ≤ count xs :=
  sum_nonneg xs fun _ => by decide

theorem constant_sum (xs : List I) (a : Int) :
    total xs (fun _ => a) = count xs * a := by
  rw [imul_comm, count, ← total_scale]
  exact total_congr xs fun _ => (imul_one a).symm

theorem sum_sub (xs : List I) (f g : I → Int) :
    total xs (fun i => f i - g i) = total xs f - total xs g := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change (f i - g i) + total xs (fun j => f j - g j) = f i + total xs f - (g i + total xs g)
    rw [ih, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, ineg_add, iadd_four_swap]

theorem sum_right (xs : List I) (a : Int) (f : I → Int) :
    total xs (fun i => f i * a) = total xs f * a := by
  rw [imul_comm, ← total_scale]
  exact total_congr xs fun _ => imul_comm _ _

theorem exchange (xs : List I) (ys : List J) (f : I → J → Int) :
    total xs (fun i => total ys (f i)) = total ys (fun j => total xs (fun i => f i j)) := by
  induction xs with
  | nil => exact (total_zero ys).symm
  | cons i xs ih =>
    change total ys (f i) + total xs (fun k => total ys (f k)) =
      total ys (fun j => f i j + total xs (fun k => f k j))
    rw [total_add, ih]

theorem sum_on (xs : List I) {f g : I → Int} (h : ∀ i, i ∈ xs → f i = g i) :
    total xs f = total xs g := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change f i + total xs f = g i + total xs g
    rw [h i (.head _), ih (fun j hj => h j (.tail _ hj))]

theorem sum_bound (xs : List I) {f g : I → Int} (h : ∀ i, i ∈ xs → f i ≤ g i) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact ile_refl_af _
  | cons i xs ih =>
    exact iadd_le_iadd_af (h i (.head _)) (ih fun j hj => h j (.tail _ hj))

theorem sq_mul (a b : Int) : sq (a*b) = sq a * sq b := imul_four_swap a b a b

private theorem slack {a b : Int} (h : 0 ≤ b) : a ≤ a+b := by
  have e := iadd_le_iadd_af (ile_refl_af a) h
  rw [iadd_zero] at e
  exact e

private theorem cancel_nonneg {k x : Int} (h : 0 ≤ k) (e : k ≠ 0) (a : 0 ≤ k*x) :
    0 ≤ x := by
  cases ile_total 0 x with
  | inl z => exact z
  | inr z =>
    have b := imul_le_left h z
    rw [imul_zero] at b
    rw [imul_cancel_ne_zero_af e ((ile_antisymm b a).trans (imul_zero k).symm)]
    exact ile_refl_af _

private theorem prod_ne {x y : Int} (hx : x ≠ 0) (hy : y ≠ 0) : x*y ≠ 0 :=
  fun h => hy (imul_cancel_ne_zero_af hx (h.trans (imul_zero x).symm))

variable (xs : List I) (u v w : I → Int)

theorem dot_plus : dot xs (fun i => u i + v i) w = dot xs u w + dot xs v w := by
  unfold dot
  rw [← total_add]
  exact total_congr xs fun _ => iadd_mul _ _ _

theorem dot_minus : dot xs (fun i => u i - v i) w = dot xs u w - dot xs v w := by
  unfold dot
  rw [← sum_sub]
  exact total_congr xs fun _ => isub_mul _ _ _

theorem dot_scale (a : Int) : dot xs (fun i => a*u i) v = a * dot xs u v := by
  unfold dot
  rw [← total_scale]
  exact total_congr xs fun _ => imul_assoc _ _ _

theorem dot_sum (ys : List J) (a : J → I → Int) :
    dot xs (fun i => total ys fun j => a j i) v = total ys fun j => dot xs (a j) v := by
  unfold dot
  rw [exchange ys xs (fun j i => a j i * v i)]
  exact total_congr xs fun _ => (sum_right _ _ _).symm

theorem energy_nonneg : 0 ≤ energy xs u := sum_nonneg xs fun _ => isq_nonneg_af _

theorem energy_scale (a : Int) :
    energy xs (fun i => a*u i) = sq a * energy xs u := by
  unfold energy dot
  rw [← total_scale]
  exact total_congr xs fun _ => sq_mul _ _

theorem energy_add :
    energy xs (fun i => u i + v i) = energy xs u + energy xs v + 2*dot xs u v := by
  unfold energy
  rw [dot_plus, dot_comm xs u, dot_comm xs v, dot_plus, dot_plus, dot_comm xs v u,
    itwo_mul, iadd_comm (dot xs u v) (dot xs v v), iadd_four_swap]

theorem energy_sub :
    energy xs (fun i => u i - v i) = energy xs u + energy xs v - 2*dot xs u v := by
  unfold energy
  rw [dot_minus, dot_comm xs u, dot_comm xs v, dot_minus, dot_minus, dot_comm xs v u]
  generalize dot xs u u = a
  generalize dot xs v v = b
  generalize dot xs u v = c
  exact poly_eq_of_norm (values [a,b,c])
    ((var 0-var 2)-(var 2-var 1))
    (var 0+var 1-2*var 2) rfl

theorem orthogonal_split (h : dot xs u v = 0) :
    energy xs (fun i => u i + v i) = energy xs u + energy xs v := by
  rw [energy_add, h, imul_zero, iadd_zero]

theorem parallelogram :
    energy xs (fun i => u i + v i) + energy xs (fun i => u i - v i) =
      2*(energy xs u + energy xs v) := by
  rw [energy_add, energy_sub, Int.sub_eq_add_neg, iadd_four_swap, iadd_neg_right,
    iadd_zero, itwo_mul]

theorem polarization :
    energy xs (fun i => u i + v i) - energy xs (fun i => u i - v i) = 4*dot xs u v := by
  rw [energy_add, energy_sub]
  generalize energy xs u + energy xs v = a
  generalize dot xs u v = b
  exact poly_eq_of_norm (values [a,b])
    ((var 0+2*var 1)-(var 0-2*var 1))
    (4*var 1) rfl

def minor (i j : I) := u i*v j - v i*u j

theorem minor_energy (i : I) :
    energy xs (minor u v i) =
      sq (u i)*energy xs v + sq (v i)*energy xs u - 2*(u i*(v i*dot xs u v)) := by
  unfold minor
  rw [energy_sub, energy_scale, energy_scale, dot_scale, dot_comm xs v, dot_scale]

theorem lagrange_identity :
    total xs (fun i => energy xs (minor u v i)) =
      2*(energy xs u * energy xs v - sq (dot xs u v)) := by
  rw [total_congr xs (minor_energy xs u v), sum_sub, total_add, sum_right, sum_right,
    total_scale]
  have h : total xs (fun i => u i*(v i*dot xs u v)) = sq (dot xs u v) := by
    unfold sq
    rw [show dot xs u v * dot xs u v = total xs (fun i => u i*v i*dot xs u v)
      from (sum_right _ _ _).symm]
    exact total_congr xs fun _ => (imul_assoc _ _ _).symm
  rw [h]
  change energy xs u * energy xs v + energy xs v * energy xs u - _ = _
  rw [imul_comm (energy xs v), imul_sub, itwo_mul, itwo_mul]

theorem cauchy_schwarz : sq (dot xs u v) ≤ energy xs u * energy xs v := by
  apply ile_of_sub_nonneg
  apply cancel_nonneg (k := 2) (by decide) (by decide)
  rw [← lagrange_identity]
  exact sum_nonneg xs fun _ => energy_nonneg _ _

theorem trace_bound : sq (total xs u) ≤ count xs * energy xs u := by
  have a := cauchy_schwarz xs (fun _ => 1) u
  have b : dot xs (fun _ => 1) u = total xs u := total_congr xs fun _ => ione_mul _
  rw [b] at a
  exact a

/-! ## Matrix products and frame superposition

Rows of A are the feature vectors. The sum of squared entries of
their Gram matrix equals the corresponding sum for the columns.
This exchange is what puts the ambient dimension in Welch's bound.
-/

def tr (a : I → J → Int) (j : J) (i : I) := a i j
def frob (a : I → J → Int) (ys : List J) := total xs fun i => energy ys (a i)
def gram (a : J → I → Int) (i j : J) := dot xs (a i) (a j)
def trace (g : I → I → Int) := total xs fun i => g i i
def traceSq (g : I → I → Int) := total xs fun i => total xs fun j => g i j * g j i
def off (g : I → I → Int) := frob xs g xs - total xs (fun i => sq (g i i))
def mv (a : J → I → Int) (f : I → Int) (j : J) := dot xs (a j) f

variable (ys : List J) (a : I → J → Int)

theorem frob_nonneg : 0 ≤ frob xs a ys := sum_nonneg xs fun _ => energy_nonneg _ _

theorem frob_transpose : frob xs a ys = frob ys (tr a) xs :=
  exchange xs ys fun i j => sq (a i j)

theorem gram_sym (i j : I) : gram ys a i j = gram ys a j i := dot_comm ys _ _

theorem trace_gram : trace xs (gram ys a) = trace ys (gram xs (tr a)) :=
  frob_transpose xs ys a

theorem trace_sq_gram : traceSq xs (gram ys a) = frob xs (gram ys a) xs := by
  apply total_congr
  intro i
  apply total_congr
  intro j
  exact congrArg (gram ys a i j * ·) (gram_sym ys a j i)

theorem transpose_adjoint (b : J → Int) :
    dot xs (mv ys a b) u = dot ys b (mv xs (tr a) u) := by
  unfold mv dot
  calc
    _ = total xs (fun i => total ys (fun j => b j * (a i j * u i))) := by
      apply total_congr
      intro i
      rw [← sum_right]
      exact total_congr ys fun j => by rw [imul_comm (a i j), imul_assoc]
    _ = _ := by
      rw [exchange xs ys (fun i j => b j * (a i j * u i))]
      exact total_congr ys fun _ => total_scale _ _ _

theorem normal_action (i : I) :
    mv ys a (mv xs (tr a) u) i = mv xs (gram ys a) u i := by
  refine (transpose_adjoint xs u ys a (a i)).symm.trans ?_
  exact total_congr xs fun k => congrArg (· * u k) (gram_sym ys a k i)

theorem gram_quadratic :
    dot xs (mv xs (gram ys a) u) u = energy ys (mv xs (tr a) u) := by
  unfold energy
  rw [← transpose_adjoint xs u ys a (mv xs (tr a) u)]
  exact total_congr xs fun i => congrArg (· * u i) (normal_action xs u ys a i).symm

theorem gram_psd : 0 ≤ dot xs (mv xs (gram ys a) u) u := by
  rw [gram_quadratic]
  exact energy_nonneg _ _

theorem overlap_bound (i j : I) :
    sq (gram ys a i j) ≤ gram ys a i i * gram ys a j j :=
  cauchy_schwarz ys _ _

theorem gram_squares :
    frob xs (gram ys a) xs = frob ys (gram xs (tr a)) ys := by
  calc
    _ = total xs (fun i => total ys (fun j => mv ys (gram xs (tr a)) (a i) j * a i j)) := by
      apply total_congr
      intro i
      change _ = dot ys (mv ys (gram xs (tr a)) (a i)) (a i)
      rw [gram_quadratic ys (a i) xs (tr a)]
      apply total_congr
      intro k
      exact congrArg sq (gram_sym ys a i k)
    _ = _ := by
      rw [exchange xs ys (fun i j => mv ys (gram xs (tr a)) (a i) j * a i j)]
      apply total_congr
      intro j
      let b := gram xs (tr a) j
      change dot xs (fun i => dot ys b (a i)) (tr a j) = dot ys b b
      rw [← show dot ys b (mv xs (tr a) (tr a j)) = dot ys b b by
        exact total_congr ys fun k => congrArg (b k * ·) (gram_sym xs (tr a) k j),
        ← transpose_adjoint]
      exact total_congr xs fun i => congrArg (· * a i j) (dot_comm ys b (a i))

theorem entry_bound (i : I) (h : i ∈ xs) : sq (u i) ≤ energy xs u := by
  induction h with
  | head is => exact slack (energy_nonneg is u)
  | tail k _ ih =>
    change sq (u i) ≤ sq (u k) + _
    rw [iadd_comm]
    exact ile_trans_af ih (slack (isq_nonneg_af _))

theorem off_nonneg (g : I → I → Int) : 0 ≤ off xs g :=
  isub_nonneg_of_le (sum_bound xs fun i h => entry_bound xs (g i) i h)

theorem welch_trace : sq (trace xs (gram ys a)) ≤ count ys * traceSq xs (gram ys a) := by
  rw [trace_gram, trace_sq_gram, gram_squares]
  exact ile_trans_af (trace_bound ys fun i => gram xs (tr a) i i)
    (imul_le_left (count_nonneg ys) (ile_of_sub_nonneg (off_nonneg ys (gram xs (tr a)))))

/-- Same integer squared length on each row. -/
def equalNorm (c : Int) : Prop := ∀ i, i ∈ xs → energy ys (a i) = c

theorem equal_trace {c : Int} (h : equalNorm xs ys a c) :
    trace xs (gram ys a) = count xs * c :=
  (sum_on xs (g := fun _ => c) h).trans (constant_sum _ _)

theorem equal_diagonal {c : Int} (h : equalNorm xs ys a c) :
    total xs (fun i => sq (gram ys a i i)) = count xs * sq c :=
  (sum_on xs (g := fun _ => sq c) (fun i hi => congrArg sq (h i hi))).trans (constant_sum _ _)

theorem welch_slack {c : Int} (h : equalNorm xs ys a c) :
    count ys * off xs (gram ys a) - count xs*(count xs-count ys)*sq c =
    count ys * traceSq xs (gram ys a) - sq (trace xs (gram ys a)) := by
  unfold off
  rw [equal_diagonal xs ys a h, equal_trace xs ys a h, trace_sq_gram, sq_mul]
  generalize count ys = d
  generalize count xs = m
  generalize frob xs (gram ys a) xs = f
  generalize sq c = z
  exact poly_eq_of_norm (values [d,m,f,z])
    (var 0*(var 2-var 1*var 3)-var 1*(var 1-var 0)*var 3)
    (var 0*var 2-(var 1*var 1)*var 3) rfl

theorem welch_bound {c : Int} (h : equalNorm xs ys a c) :
    count xs*(count xs-count ys)*sq c ≤ count ys * off xs (gram ys a) := by
  apply ile_of_sub_nonneg
  rw [welch_slack xs ys a h]
  exact isub_nonneg_of_le (welch_trace xs ys a)

def distinct : List I → Prop
  | [] => True
  | i :: is => i ∉ is ∧ distinct is

def spike [DecidableEq I] (i j : I) : Int := if i = j then 1 else 0

theorem spike_eval [DecidableEq I] (i : I) (hx : distinct xs) (hi : i ∈ xs) :
    dot xs (spike i) u = u i := by
  induction xs with
  | nil => cases hi
  | cons j js ih =>
    change spike i j * u j + dot js (spike i) u = u i
    cases hi with
    | head =>
      have z : dot js (spike i) u = 0 :=
        (sum_on js (g := fun _ => 0) fun k hk => by
          rw [spike, ite_eq_right (fun (e : i = k) => hx.1 (e.symm ▸ hk)), izero_mul]).trans (total_zero js)
      rw [spike, ite_eq_left rfl, ione_mul, z, iadd_zero]
    | tail _ hi =>
      have ne : i ≠ j := fun e => hx.1 (e ▸ hi)
      rw [spike, ite_eq_right ne, izero_mul, izero_add]
      exact ih hx.2 hi

theorem spike_sum [DecidableEq I] (i : I) (hx : distinct xs) (hi : i ∈ xs) :
    total xs (spike i) = 1 :=
  (total_congr xs (g := fun j => spike i j * 1) (fun _ => (imul_one _).symm)).trans
    (spike_eval xs (fun _ => 1) i hx hi)

theorem diagonal_shift [DecidableEq I] (i : I) (hx : distinct xs) (hi : i ∈ xs) (c k : Int) :
    total xs (fun j => k + (c-k)*spike i j) = c+(count xs-1)*k := by
  rw [total_add, constant_sum, total_scale, spike_sum xs i hx hi]
  generalize count xs = m
  exact poly_eq_of_norm (values [k,c,m])
    (var 2*var 0+(var 1-var 0)*1)
    (var 1+(var 2-1)*var 0) rfl

theorem off_cap [DecidableEq I] {c k : Int} (hx : distinct xs) (h : equalNorm xs ys a c)
    (b : ∀ i, i ∈ xs → ∀ j, j ∈ xs → i ≠ j → sq (gram ys a i j) ≤ k) :
    off xs (gram ys a) ≤ count xs*(count xs-1)*k := by
  have row : ∀ i, i ∈ xs → energy xs (gram ys a i) ≤ sq c + (count xs-1)*k := by
    intro i hi
    rw [← diagonal_shift xs i hx hi]
    apply sum_bound
    intro j hj
    unfold spike
    by_cases e : i = j
    · subst j
      rw [ite_eq_left rfl, imul_one, Int.sub_eq_add_neg, iadd_comm (sq c), ← iadd_assoc,
        iadd_neg_right, izero_add]
      change sq (energy ys (a i)) ≤ sq c
      rw [h i hi]
      exact ile_refl_af _
    · rw [ite_eq_right e, imul_zero, iadd_zero]
      exact b i hi j hj e
  have bd := sum_bound xs (g := fun _ => sq c + (count xs-1)*k) row
  rw [constant_sum, imul_add, ← imul_assoc] at bd
  unfold off
  rw [equal_diagonal xs ys a h, Int.sub_eq_add_neg]
  have t := iadd_le_iadd_af bd (ile_refl_af (-(count xs * sq c)))
  rw [iadd_comm (count xs * sq c), iadd_assoc, iadd_neg_right, iadd_zero] at t
  exact t

theorem welch_coherence [DecidableEq I] {c k : Int} (hx : distinct xs)
    (nonempty : count xs ≠ 0) (h : equalNorm xs ys a c)
    (b : ∀ i, i ∈ xs → ∀ j, j ∈ xs → i ≠ j → sq (gram ys a i j) ≤ k) :
    (count xs-count ys)*sq c ≤ count ys*(count xs-1)*k := by
  have q := ile_trans_af (welch_bound xs ys a h)
    (imul_le_left (count_nonneg ys) (off_cap xs ys a hx h b))
  apply ile_of_sub_nonneg
  apply cancel_nonneg (count_nonneg xs) nonempty
  rw [imul_sub, ← imul_assoc (count xs) (count xs-count ys),
    ← imul_assoc (count xs) (count ys * _), ← imul_assoc (count xs) (count ys),
    imul_comm (count xs) (count ys), imul_assoc (count ys), imul_assoc (count ys)]
  exact isub_nonneg_of_le q

def diagonal (g : I → I → Int) (i : I) := g i i

/-- Diagonal variance and off-diagonal energy account for the whole gap. -/
theorem trace_defect (g : I → I → Int) :
    2*(count xs*frob xs g xs - sq (trace xs g)) =
    2*count xs*off xs g +
      total xs (fun i => energy xs (minor (fun _ => 1) (diagonal g) i)) := by
  have e : dot xs (fun _ => 1) (diagonal g) = trace xs g :=
    total_congr xs fun _ => ione_mul _
  rw [lagrange_identity, e]
  change 2*(count xs*frob xs g xs - sq (trace xs g)) =
    2*count xs*(frob xs g xs-energy xs (diagonal g)) +
      2*(count xs*energy xs (diagonal g)-sq (trace xs g))
  generalize count xs = d
  generalize frob xs g xs = f
  generalize energy xs (diagonal g) = a
  generalize sq (trace xs g) = t
  exact poly_eq_of_norm (values [d,f,a,t])
    (2*(var 0*var 1-var 3))
    (2*var 0*(var 1-var 2)+2*(var 0*var 2-var 3)) rfl

theorem welch_variance {c : Int} (h : equalNorm xs ys a c) :
    2*(count ys * off xs (gram ys a) - count xs*(count xs-count ys)*sq c) =
    2*count ys*off ys (gram xs (tr a)) +
      total ys (fun j => energy ys (minor (fun _ => 1) (diagonal (gram xs (tr a))) j)) := by
  rw [welch_slack xs ys a h, trace_sq_gram, gram_squares, trace_gram, trace_defect]

theorem welch_plane_three {c : Int} (a : Nat → Bool → Int)
    (h : equalNorm [0,1,2] [false,true] a c) :
    3*sq c ≤ 2 * off [0,1,2] (gram [false,true] a) :=
  welch_bound _ _ _ h

theorem welch_space_six {c : Int} (a : Nat → Nat → Int)
    (h : equalNorm [0,1,2,3,4,5] [0,1,2] a c) :
    18*sq c ≤ 3 * off [0,1,2,3,4,5] (gram [0,1,2] a) :=
  welch_bound _ _ _ h

/-- The four alternate cube corners give equality. -/
def tetra : Nat → Nat → Int
  | 0, _ => 1
  | i, j => if i = j+1 then 1 else -1

theorem tetra_tight : off [0,1,2,3] (gram [0,1,2] tetra) = 12 := by decide

private theorem axis {i : Nat} (hi : i ∈ [0,1,2]) : i = 0 ∨ i = 1 ∨ i = 2 := by
  cases hi with
  | head => exact .inl rfl
  | tail _ h =>
    cases h with
    | head => exact .inr (.inl rfl)
    | tail _ h =>
      cases h with
      | head => exact .inr (.inr rfl)
      | tail _ h => cases h

theorem tetra_isotropic (i j : Nat) (hi : i ∈ [0,1,2]) (hj : j ∈ [0,1,2]) :
    gram [0,1,2,3] (tr tetra) i j = 4 * spike i j := by
  rcases axis hi with rfl | rfl | rfl <;> rcases axis hj with rfl | rfl | rfl <;> decide

/-! ## Gerzon's bound

The upper triangle stores each product once. The pairing doubles
the cross terms. A dual family separates the packed
projectors. Each elimination removes one row and a pivot coordinate.
-/

theorem append_sum (zs : List I) :
    total (xs ++ zs) u = total xs u + total zs u := by
  induction xs with
  | nil => exact (izero_add _).symm
  | cons i is ih =>
    change u i + total (is ++ zs) u = u i + total is u + total zs u
    rw [ih, iadd_assoc]

theorem relabel_sum (f : I → J) (g : J → Int) :
    total (xs.map f) g = total xs (fun i => g (f i)) := by
  induction xs with
  | nil => rfl
  | cons i is ih => exact congrArg (g (f i) + ·) ih

abbrev Slot (I : Type) := Int × I × I

def pack : List I → List (Slot I)
  | [] => []
  | i :: is => (1,i,i) :: ((is.map fun j => (2,i,j)) ++ pack is)

def tile (p : Slot I) := u p.2.1 * u p.2.2
def dualTile (p : Slot I) := p.1 * tile u p

theorem packed_step (i : I) :
    count (pack (i :: xs)) = 1 + (count xs + count (pack xs)) := by
  change 1 + total ((xs.map fun j => (2,i,j)) ++ pack xs) (fun _ => 1) = _
  rw [append_sum, relabel_sum]
  rfl

theorem symmetric_dimension : 2 * count (pack xs) = count xs * (count xs + 1) := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    rw [packed_step, imul_add, imul_add, ih]
    change 2*1 + (2*count is + count is*(count is+1)) = (1+count is)*((1+count is)+1)
    generalize count is = d
    exact poly_eq_of_norm (values [d])
      (2*1 + (2*var 0 + var 0*(var 0+1)))
      ((1+var 0)*((1+var 0)+1)) rfl

theorem tile_pair (i j : I) (k : Int) :
    tile u (k,i,j) * dualTile v (k,i,j) = k*(u i*v i)*(u j*v j) := by
  unfold dualTile tile
  rw [imul_comm (u i * u j), imul_assoc k, imul_comm (v i * v j),
    imul_four_swap (u i) (u j), imul_assoc k]

theorem projector_pair :
    dot (pack xs) (tile u) (dualTile v) = sq (dot xs u v) := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    let f := fun p => tile u p * dualTile v p
    change f (1,i,i) + total ((is.map fun j => (2,i,j)) ++ pack is) f =
      sq (u i*v i + dot is u v)
    rw [append_sum, relabel_sum]
    have row : total is (fun j => f (2,i,j)) = 2*(u i*v i) * dot is u v :=
      (total_congr is fun j => tile_pair u v i j 2).trans (total_scale _ _ _)
    rw [row, show total (pack is) f = _ from ih, show f (1,i,i) = _ from tile_pair u v i i 1]
    generalize u i*v i = b
    generalize dot is u v = d
    exact poly_eq_of_norm (values [b,d])
      (1*var 0*var 0 + (2*var 0*var 1+var 1*var 1))
      ((var 0+var 1)*(var 0+var 1)) rfl

theorem pivot (h : dot xs u v ≠ 0) :
    ∃ i : I, ∃ is : List I, u i ≠ 0 ∧ count xs = 1 + count is ∧
      ∀ f : I → Int, total xs f = f i + total is f := by
  induction xs with
  | nil => exact False.elim (h rfl)
  | cons j js ih =>
    by_cases z : u j = 0
    · have d : dot js u v ≠ 0 := by
        intro e
        apply h
        change u j * v j + dot js u v = 0
        rw [z, izero_mul, e]
        rfl
      obtain ⟨i,is,n,c,b⟩ := ih d
      refine ⟨i,j::is,n,?_,?_⟩
      · exact congrArg (1 + ·) c
      · intro f
        change f j + total js f = f i + (f j + total is f)
        rw [b f, ← iadd_assoc, iadd_comm (f j), iadd_assoc]
    · exact ⟨j,js,z,rfl,fun _ => rfl⟩

def separates [DecidableEq I] (b : I → J → Int) (s : Int) : Prop :=
  ∀ i, i ∈ xs → ∀ j, j ∈ xs → dot ys (a i) (b j) = s * spike i j

def eliminate (p : I) (k : J) (i : I) (j : J) := a p k * a i j - a i k * a p j

theorem eliminate_pivot (p : I) (k : J) (i : I) :
    eliminate a p k i k = 0 := by
  unfold eliminate
  rw [imul_comm, isub_self]

theorem biorthogonal_bound [DecidableEq I] (b : I → J → Int) (s : Int)
    (hx : distinct xs) (hs : s ≠ 0) (h : separates xs ys a b s) : count xs ≤ count ys := by
  induction xs generalizing ys a s with
  | nil => exact count_nonneg ys
  | cons i is ih =>
    have d := h i (.head _) i (.head _)
    rw [spike, ite_eq_left rfl, imul_one] at d
    obtain ⟨k,ks,n,c,f⟩ := pivot ys (a i) (b i) (fun e => hs (d.symm.trans e))
    have t : separates is ks (eliminate a i k) b (a i k*s) := by
      intro l hl j hj
      have full : dot ys (eliminate a i k l) (b j) =
          a i k * (s * spike l j) - a l k * (s * spike i j) := by
        unfold eliminate
        rw [dot_minus, dot_scale, dot_scale, h l (.tail _ hl) j (.tail _ hj),
          h i (.head _) j (.tail _ hj)]
      have e : spike i j = 0 := ite_eq_right (fun (he : i = j) => hx.1 (he.symm ▸ hj))
      rw [e, imul_zero, imul_zero, Int.sub_eq_add_neg, show -(0:Int) = 0 from rfl,
        iadd_zero, ← imul_assoc, dot, f, eliminate_pivot, izero_mul, izero_add] at full
      exact full
    rw [c]
    exact iadd_le_iadd_af (ile_refl_af 1) (ih ks (eliminate a i k) (a i k*s) hx.2
      (prod_ne n hs) t)

def projectors (i : I) := tile (a i)

def gramDual (c k : Int) (j : I) (p : Slot J) :=
  (c+(count xs-1)*k)*dualTile (a j) p - k*total xs (fun l => dualTile (a l) p)

def equiangular [DecidableEq I] (c k : Int) : Prop :=
  ∀ i, i ∈ xs → ∀ j, j ∈ xs → sq (gram ys a i j) = k+(c-k)*spike i j

theorem gerzon_duality [DecidableEq I] {c k : Int} (hx : distinct xs)
    (h : equiangular xs ys a c k) :
    separates xs (pack ys) (projectors a) (gramDual xs a c k) ((c+(count xs-1)*k)*(c-k)) := by
  intro i hi j hj
  let t := c+(count xs-1)*k
  have e : ∀ l, l ∈ xs → dot (pack ys) (dualTile (a l)) (tile (a i)) = k+(c-k)*spike i l :=
    fun l hl => (dot_comm _ _ _).trans ((projector_pair ys (a i) (a l)).trans (h i hi l hl))
  have r : total xs (fun l => dot (pack ys) (dualTile (a l)) (tile (a i))) = t :=
    (sum_on xs e).trans (diagonal_shift xs i hx hi c k)
  unfold gramDual projectors
  rw [dot_comm, dot_minus, dot_scale, dot_scale, dot_sum _ _ _ (fun l => dualTile (a l)),
    r, e j hj, imul_add, imul_comm k t, ← imul_assoc _ (c-k)]
  change t*k + t*(c-k)*spike i j - t*k = _
  rw [iadd_comm (t*k), Int.sub_eq_add_neg, iadd_assoc, iadd_neg_right, iadd_zero]

theorem gerzon [DecidableEq I] {c k : Int} (hx : distinct xs)
    (h : equiangular xs ys a c k) (gap : c ≠ k) (row : c+(count xs-1)*k ≠ 0) :
    2*count xs ≤ count ys*(count ys+1) := by
  rw [← symmetric_dimension ys]
  exact imul_le_left (by decide) (biorthogonal_bound xs (pack ys) _ _ _ hx
    (prod_ne row (fun z => gap (isub_eq_zero_iff.mp z))) (gerzon_duality xs ys a hx h))

/-- Equiangular lines with squared length c and common absolute overlap b.
The two projectors are distinct when the off-diagonal square differs
from the diagonal square. -/
theorem gerzon_lines [DecidableEq I] {c b : Int} (hx : distinct xs) (h : equalNorm xs ys a c)
    (overlap : ∀ i, i ∈ xs → ∀ j, j ∈ xs → i ≠ j → sq (gram ys a i j) = sq b)
    (hc : c ≠ 0) (gap : sq c ≠ sq b) : 2*count xs ≤ count ys*(count ys+1) := by
  cases xs with
  | nil =>
    rw [← symmetric_dimension]
    exact imul_le_left (by decide) (count_nonneg _)
  | cons i is =>
    refine gerzon _ ys a hx ?_ gap ?_
    · intro j hj l hl
      by_cases e : j = l
      · subst l
        rw [spike, ite_eq_left rfl, imul_one, Int.sub_eq_add_neg, iadd_comm (sq c),
          ← iadd_assoc, iadd_neg_right, izero_add]
        exact congrArg sq (h j hj)
      · rw [spike, ite_eq_right e, imul_zero, iadd_zero]
        exact overlap j hj l hl e
    · have z : count (i::is)-1 = count is := by
        change 1 + count is - 1 = count is
        rw [iadd_comm, Int.sub_eq_add_neg, iadd_assoc, iadd_neg_right, iadd_zero]
      rw [z]
      have t := ilt_add_pos_nonneg (isq_pos_of_ne_zero_af hc)
        (imul_nonneg_af (count_nonneg is) (isq_nonneg_af b))
      intro e
      exact (by decide : ¬ (0:Int) < 0) (e ▸ t)

/-! ## GaLore and orthogonal subspaces

The rows of p store the selected directions, so mv xs p applies the
transpose of the usual column basis. Completeness involves both blocks.
-/

variable (zs : List K) (p : J → I → Int) (q : K → I → Int)

def project (i : I) := mv ys (tr p) (mv xs p u) i

def complete : Prop := ∀ f i, i ∈ xs → project xs f ys p i + project xs f zs q i = f i

def orthoRows : Prop := ∀ g j, j ∈ ys → mv xs p (mv ys (tr p) g) j = g j

theorem projected_action (i : I) :
    project xs u ys p i = mv xs (gram ys (tr p)) u i :=
  normal_action xs u ys (tr p) i

theorem complementary [DecidableEq I] (hx : distinct xs)
    (h : ∀ i, i ∈ xs → ∀ j, j ∈ xs → gram ys (tr p) i j + gram zs (tr q) i j = spike i j) :
    complete xs ys zs p q := by
  intro f i hi
  rw [projected_action, projected_action, mv, mv, ← dot_plus, ← spike_eval xs f i hx hi]
  exact sum_on xs fun j hj => congrArg (· * f j) (h i hi j hj)

theorem orthonormal [DecidableEq J] (hy : distinct ys)
    (h : ∀ i, i ∈ ys → ∀ j, j ∈ ys → gram xs p i j = spike i j) : orthoRows xs ys p := by
  intro g i hi
  rw [normal_action, ← spike_eval ys g i hy hi]
  exact sum_on ys fun j hj => congrArg (· * g j) (h i hi j hj)

theorem projected_pair :
    dot xs (project xs u ys p) v = dot ys (mv xs p u) (mv xs p v) :=
  transpose_adjoint xs v ys (tr p) (mv xs p u)

theorem projector_self_adjoint :
    dot xs (project xs u ys p) v = dot xs u (project xs v ys p) := by
  rw [dot_comm xs u, projected_pair, projected_pair, dot_comm]

theorem projector_idempotent (h : orthoRows xs ys p) (i : I) :
    project xs (project xs u ys p) ys p i = project xs u ys p i :=
  sum_on ys fun j hj => congrArg (p j i * ·) (h (mv xs p u) j hj)

theorem projection_isometry (h : orthoRows xs ys p) :
    energy xs (project xs u ys p) = energy ys (mv xs p u) := by
  unfold energy
  rw [projected_pair]
  exact sum_on ys fun j hj => congrArg (mv xs p u j * ·) (h (mv xs p u) j hj)

theorem projection_orthogonal (h : orthoRows xs ys p) :
    dot xs (fun i => u i - project xs u ys p i) (project xs v ys p) = 0 := by
  rw [dot_minus, projector_self_adjoint]
  apply isub_eq_zero_iff.mpr
  exact sum_on xs fun i _ => congrArg (u i * ·) (projector_idempotent xs v ys p h i).symm

theorem projection_residual (h : orthoRows xs ys p) :
    energy xs (fun i => u i - project xs u ys p i) = energy xs u - energy ys (mv xs p u) := by
  rw [energy_sub, projection_isometry xs u ys p h, dot_comm xs u, projected_pair]
  change energy xs u + energy ys (mv xs p u) - 2*energy ys (mv xs p u) = _
  generalize energy xs u = b
  generalize energy ys (mv xs p u) = c
  exact poly_eq_of_norm (values [b,c])
    (var 0+var 1-2*var 1)
    (var 0-var 1) rfl

theorem projected_bound (h : orthoRows xs ys p) :
    energy ys (mv xs p u) ≤ energy xs u := by
  apply ile_of_sub_nonneg
  rw [← projection_residual xs u ys p h]
  exact energy_nonneg _ _

theorem complementary_pair (h : complete xs ys zs p q) :
    dot xs u v = dot ys (mv xs p u) (mv xs p v) + dot zs (mv xs q u) (mv xs q v) := by
  rw [← projected_pair, ← projected_pair, ← dot_plus]
  exact sum_on xs fun i hi => congrArg (· * v i) (h u i hi).symm

theorem complementary_orthogonal (h : complete xs ys zs p q) (hp : orthoRows xs ys p) :
    dot xs (project xs u zs q) (project xs v ys p) = 0 := by
  rw [← projection_orthogonal xs u v ys p hp]
  apply sum_on
  intro i hi
  have e : u i - project xs u ys p i = project xs u zs q i := by
    rw [← h u i hi, iadd_comm, Int.sub_eq_add_neg, iadd_assoc, iadd_neg_right, iadd_zero]
  exact congrArg (· * project xs v ys p i) e.symm

def coeff (g : K → I → Int) (k : K) := mv xs p (g k)

theorem galore_pythagoras (cs : List K) {R : Type} (r : R → I → Int) (rs : List R)
    (g : K → I → Int) (h : complete xs ys rs p r) :
    frob cs g xs = frob cs (coeff xs p g) ys + frob cs (coeff xs r g) rs := by
  unfold frob
  rw [← total_add]
  exact total_congr cs fun k => complementary_pair xs (g k) (g k) ys rs p r h

theorem galore_error (g : K → I → Int) (h : orthoRows xs ys p) :
    frob zs (fun k i => g k i - project xs (g k) ys p i) xs =
    frob zs g xs - frob zs (coeff xs p g) ys := by
  unfold frob
  rw [← sum_sub]
  exact total_congr zs fun k => projection_residual xs (g k) ys p h

theorem galore_contraction (g : K → I → Int) (h : orthoRows xs ys p) :
    frob zs (coeff xs p g) ys ≤ frob zs g xs :=
  total_mono zs fun k => projected_bound xs (g k) ys p h

theorem rotated_energy (b c x y : Int) :
    sq (b*x+c*y) + sq (b*y-c*x) = (sq b+sq c)*(sq x+sq y) := by
  exact poly_eq_of_norm (values [b,c,x,y])
    ((var 0*var 2+var 1*var 3)*(var 0*var 2+var 1*var 3)+(var 0*var 3-var 1*var 2)*(var 0*var 3-var 1*var 2))
    ((var 0*var 0+var 1*var 1)*(var 2*var 2+var 3*var 3)) rfl

theorem rational_galore {b c d : Int} (h : sq b + sq c = sq d) :
    energy xs (fun i => b*u i+c*v i) + energy xs (fun i => b*v i-c*u i) =
    sq d * (energy xs u + energy xs v) := by
  unfold energy dot
  rw [← total_add, ← total_add, ← total_scale, ← h]
  exact total_congr xs fun i => rotated_energy b c (u i) (v i)

/-! ## DoRA

Radial and tangential components are multiplied by the squared
length of the direction vector. The identities also describe the
singular direction where the unscaled update would divide by zero.
-/

def radial (i : I) := dot xs u v * v i
def tangent (i : I) := energy xs v * u i - radial xs u v i

theorem tangent_sum (i : I) :
    tangent xs u v i + radial xs u v i = energy xs v * u i := by
  unfold tangent
  rw [Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero]

theorem tangent_dot : dot xs (tangent xs u v) v = 0 := by
  unfold tangent radial
  rw [dot_minus, dot_scale, dot_scale, imul_comm, energy, isub_self]

theorem dora_orthogonality {c : Int} (h : energy xs v = sq c) :
    dot xs (fun i => sq c * u i - dot xs u v * v i) v = 0 := by
  rw [← h]
  exact tangent_dot xs u v

theorem radial_tangent : dot xs (tangent xs u v) (radial xs w v) = 0 := by
  unfold radial
  rw [dot_comm, dot_scale, dot_comm xs v, tangent_dot, imul_zero]

theorem radial_energy :
    energy xs (radial xs u v) = sq (dot xs u v) * energy xs v :=
  energy_scale _ _ _

theorem tangent_pair :
    dot xs (tangent xs u v) w = energy xs v * dot xs u w - dot xs u v * dot xs w v := by
  unfold tangent radial
  rw [dot_minus, dot_scale, dot_scale, dot_comm xs v]

theorem tangent_symmetric : dot xs (tangent xs u v) w = dot xs u (tangent xs w v) := by
  rw [dot_comm xs u, tangent_pair, tangent_pair, dot_comm xs w u, imul_comm (dot xs w v)]

theorem dora_split : sq (energy xs v) * energy xs u =
    energy xs (tangent xs u v) + energy xs (radial xs u v) := by
  rw [← energy_scale, ← orthogonal_split xs _ _ (radial_tangent xs u v u)]
  exact total_congr xs fun i => congrArg sq (tangent_sum xs u v i).symm

theorem tangent_energy : energy xs (tangent xs u v) =
    energy xs v * (energy xs v * energy xs u - sq (dot xs u v)) := by
  apply iadd_right_cancel (k := energy xs (radial xs u v))
  rw [← dora_split, radial_energy]
  generalize energy xs u = b
  generalize energy xs v = c
  generalize sq (dot xs u v) = z
  exact poly_eq_of_norm (values [b,c,z])
    (var 1*var 1*var 0)
    (var 1*(var 1*var 0-var 2)+var 2*var 1) rfl

theorem tangent_contraction : energy xs (tangent xs u v) ≤ sq (energy xs v)*energy xs u := by
  rw [dora_split]
  exact slack (energy_nonneg _ _)

theorem radial_contraction : energy xs (radial xs u v) ≤ sq (energy xs v)*energy xs u := by
  rw [dora_split, iadd_comm]
  exact slack (energy_nonneg _ _)

theorem tangent_kills_direction (i : I) : tangent xs v v i = 0 := isub_self _

theorem tangent_fixes_orthogonal (h : dot xs u v = 0) (i : I) :
    tangent xs u v i = energy xs v * u i := by
  rw [tangent, radial, h, izero_mul, Int.sub_eq_add_neg, show -(0:Int) = 0 from rfl, iadd_zero]

theorem tangent_twice (i : I) :
    tangent xs (tangent xs u v) v i = energy xs v * tangent xs u v i :=
  tangent_fixes_orthogonal xs _ v (tangent_dot xs u v) i

theorem radial_twice (i : I) :
    radial xs (radial xs u v) v i = energy xs v * radial xs u v i := by
  unfold radial energy
  rw [dot_scale, imul_comm (dot xs u v), imul_assoc]

theorem radial_after_tangent (i : I) : radial xs (tangent xs u v) v i = 0 := by
  rw [radial, tangent_dot, izero_mul]

theorem tangent_after_radial (i : I) : tangent xs (radial xs u v) v i = 0 := by
  rw [tangent, radial_twice, isub_self]

theorem tangent_scale (k : Int) (i : I) :
    tangent xs (fun j => k*u j) v i = k*tangent xs u v i := by
  unfold tangent radial
  rw [dot_scale, imul_sub, ← imul_assoc, imul_comm (energy xs v) k,
    imul_assoc, imul_assoc k]

theorem tangent_gauge (k : Int) (i : I) :
    tangent xs u (fun j => k*v j) i = sq k * tangent xs u v i := by
  unfold tangent radial
  rw [energy_scale, dot_comm xs u, dot_scale, dot_comm xs v, imul_sub, imul_assoc,
    imul_four_swap k (dot xs u v)]
  rfl

theorem tangent_add (i : I) :
    tangent xs (fun j => u j + w j) v i = tangent xs u v i + tangent xs w v i := by
  unfold tangent radial
  rw [dot_plus, imul_add, iadd_mul, Int.sub_eq_add_neg, ineg_add,
    iadd_four_swap]
  rfl

theorem tangent_shift (k : Int) (i : I) :
    tangent xs (fun j => u j + k*v j) v i = tangent xs u v i := by
  rw [tangent_add, tangent_scale, tangent_kills_direction, imul_zero, iadd_zero]

theorem radial_shift (k : Int) (i : I) :
    radial xs (fun j => u j + k*v j) v i = radial xs u v i + k*(energy xs v*v i) := by
  unfold radial
  rw [dot_plus, dot_scale, iadd_mul, imul_assoc]
  rfl

/-! ## Means, gauges and grouping

The predicate mean records a sum without dividing by the group size.
When the mean is fractional, scaledCenter works on the original data.
A column index can itself be a pair of matrix coordinates.
-/

def mean (m : Int) : Prop := total xs u = count xs * m
def center (m : Int) (i : I) := u i - m
def loss (m : Int) := energy xs (center u m)
def scaledCenter (i : I) := count xs*u i - total xs u

theorem mean_unique {m n : Int} (h : mean xs u m) (g : mean xs u n) (e : count xs ≠ 0) :
    m = n := imul_cancel_ne_zero_af e (h.symm.trans g)

theorem mean_add {m n : Int} (h : mean xs u m) (g : mean xs v n) :
    mean xs (fun i => u i + v i) (m+n) := by
  unfold mean at *
  rw [total_add, h, g, imul_add]

theorem mean_sub {m n : Int} (h : mean xs u m) (g : mean xs v n) :
    mean xs (fun i => u i - v i) (m-n) := by
  unfold mean at *
  rw [sum_sub, h, g, imul_sub]

theorem mean_scale {m : Int} (h : mean xs u m) (b : Int) :
    mean xs (fun i => b*u i) (b*m) := by
  unfold mean at *
  rw [total_scale, h, ← imul_assoc, imul_comm b, imul_assoc]

theorem mean_translate {m : Int} (h : mean xs u m) (b : Int) :
    mean xs (fun i => u i+b) (m+b) :=
  mean_add xs u (fun _ => b) h (constant_sum _ _)

theorem centered_zero {m : Int} (h : mean xs u m) :
    total xs (center u m) = 0 := by
  unfold center
  rw [sum_sub, constant_sum, h, isub_self]

theorem constant_component (b : Int) : dot xs u (fun _ => b) = total xs u * b :=
  sum_right _ _ _

theorem centered_orthogonal {m : Int} (h : mean xs u m) (b : Int) :
    dot xs (center u m) (fun _ => b) = 0 := by
  rw [constant_component, centered_zero xs u h, izero_mul]

theorem loss_quadratic (b : Int) :
    loss xs u b = energy xs u + count xs*sq b - 2*(total xs u*b) := by
  unfold loss center
  rw [energy_sub, constant_component, show energy xs (fun _ => b) = count xs*sq b from
    constant_sum xs (sq b)]

theorem bias_variance {m : Int} (h : mean xs u m) (b : Int) :
    loss xs u b = loss xs u m + count xs*sq (m-b) := by
  have d : ∀ i, center u b i = center u m i + (m-b) := by
    intro i
    unfold center
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, iadd_assoc,
      ← iadd_assoc (-m), iadd_neg_left, izero_add]
  unfold loss
  rw [← show energy xs (fun _ => m-b) = count xs*sq (m-b) from constant_sum xs (sq (m-b)),
    ← orthogonal_split xs _ _ (centered_orthogonal xs u h (m-b))]
  exact total_congr xs fun i => congrArg sq (d i)

theorem loss_minimal {m : Int} (h : mean xs u m) (b : Int) : loss xs u m ≤ loss xs u b := by
  rw [bias_variance xs u h b]
  exact slack (imul_nonneg_af (count_nonneg _) (isq_nonneg_af _))

theorem loss_unique {m b : Int} (h : mean xs u m) (n : count xs ≠ 0)
    (e : loss xs u b = loss xs u m) : b = m := by
  rw [bias_variance xs u h] at e
  have d := imul_cancel_ne_zero_af n
    ((iadd_left_cancel (e.trans (iadd_zero _).symm)).trans (imul_zero _).symm)
  by_cases he : m-b = 0
  · exact (isub_eq_zero_iff.mp he).symm
  · exact False.elim (prod_ne he he d)

theorem center_origin {m : Int} (h : mean xs u m) :
    energy xs u = loss xs u m + count xs*sq m := by
  have e : loss xs u 0 = energy xs u := by
    rw [loss_quadratic, imul_zero, imul_zero, show sq 0 = 0 from rfl, imul_zero,
      iadd_zero, Int.sub_eq_add_neg, show -(0:Int) = 0 from rfl, iadd_zero]
  rw [← e, bias_variance xs u h, Int.sub_eq_add_neg, show -(0:Int) = 0 from rfl, iadd_zero]

theorem centered_translation (m b : Int) (i : I) :
    center (fun j => u j+b) (m+b) i = center u m i := by
  unfold center
  rw [Int.sub_eq_add_neg, ineg_add, iadd_four_swap, iadd_neg_right, iadd_zero]
  rfl

theorem logit_gauge {m n : Int} (h : mean xs u m) (g : mean xs v n) :
    energy xs (fun i => u i - v i) =
      energy xs (fun i => center u m i - center v n i) + count xs*sq (m-n) := by
  rw [center_origin xs _ (mean_sub xs u v h g)]
  apply congrArg (· + count xs * sq (m-n))
  apply total_congr
  intro i
  apply congrArg sq
  change (u i-v i)-(m-n) = (u i-m)-(v i-n)
  generalize u i = b
  generalize v i = c
  exact poly_eq_of_norm (values [b,c,m,n])
    ((var 0-var 1)-(var 2-var 3))
    ((var 0-var 2)-(var 1-var 3)) rfl

theorem logit_contraction {m n : Int} (h : mean xs u m) (g : mean xs v n) :
    energy xs (fun i => center u m i - center v n i) ≤ energy xs (fun i => u i - v i) := by
  rw [logit_gauge xs u v h g]
  exact slack (imul_nonneg_af (count_nonneg _) (isq_nonneg_af _))

theorem scaled_zero : total xs (scaledCenter xs u) = 0 := by
  unfold scaledCenter
  rw [sum_sub, total_scale, constant_sum, isub_self]

theorem scaled_translation (b : Int) (i : I) :
    scaledCenter xs (fun j => u j + b) i = scaledCenter xs u i := by
  unfold scaledCenter
  rw [total_add, constant_sum, imul_add, Int.sub_eq_add_neg, ineg_add,
    iadd_four_swap, iadd_neg_right, iadd_zero]
  rfl

theorem scaled_energy :
    energy xs (scaledCenter xs u) = count xs * (count xs*energy xs u - sq (total xs u)) := by
  change loss xs (fun i => count xs*u i) (total xs u) = _
  rw [loss_quadratic, energy_scale, total_scale]
  generalize count xs = m
  generalize total xs u = b
  generalize energy xs u = z
  exact poly_eq_of_norm (values [m,b,z])
    (var 0*var 0*var 2+var 0*(var 1*var 1)-2*(var 0*var 1*var 1))
    (var 0*(var 0*var 2-var 1*var 1)) rfl

theorem scaled_bias (b : Int) :
    count xs * loss xs u b =
      count xs*energy xs u - sq (total xs u) + sq (total xs u-count xs*b) := by
  rw [loss_quadratic]
  generalize count xs = m
  generalize total xs u = y
  generalize energy xs u = z
  exact poly_eq_of_norm (values [m,b,y,z])
    (var 0*(var 3+var 0*(var 1*var 1)-2*(var 2*var 1)))
    (var 0*var 3-var 2*var 2+(var 2-var 0*var 1)*(var 2-var 0*var 1)) rfl

theorem pairwise_spread :
    total xs (fun j => loss xs u (u j)) = 2*(count xs*energy xs u - sq (total xs u)) := by
  rw [total_congr xs (fun j => loss_quadratic xs u (u j)), sum_sub, total_add,
    constant_sum, total_scale, total_scale, total_scale]
  change count xs * energy xs u + count xs * energy xs u - 2 * sq (total xs u) = _
  rw [imul_sub, itwo_mul, itwo_mul]

def centroid (b : J → Int) : Prop := ∀ j, mean xs (tr a j) (b j)
def distortion (b : J → Int) := frob xs (fun i j => a i j - b j) ys

theorem distortion_columns (b : J → Int) :
    distortion xs ys a b = total ys (fun j => loss xs (tr a j) (b j)) :=
  frob_transpose xs ys (fun i j => a i j - b j)

theorem centroid_pythagoras {m : J → Int} (h : centroid xs a m) (b : J → Int) :
    distortion xs ys a b = distortion xs ys a m + count xs * energy ys (fun j => m j - b j) := by
  rw [distortion_columns, distortion_columns, energy, dot, ← total_scale, ← total_add]
  exact total_congr ys fun j => bias_variance xs (tr a j) (h j) (b j)

theorem centroid_optimal {m : J → Int} (h : centroid xs a m) (b : J → Int) :
    distortion xs ys a m ≤ distortion xs ys a b := by
  rw [centroid_pythagoras xs ys a h b]
  exact slack (imul_nonneg_af (count_nonneg _) (energy_nonneg _ _))

theorem centroid_energy {m : J → Int} (h : centroid xs a m) :
    frob xs a ys = distortion xs ys a m + count xs * energy ys m := by
  rw [frob_transpose, distortion_columns, energy, dot, ← total_scale, ← total_add]
  exact total_congr ys fun j => center_origin xs (tr a j) (h j)

theorem pairwise_centroid {m : J → Int} (h : centroid xs a m) :
    total xs (fun i => distortion xs ys a (a i)) = 2*count xs*distortion xs ys a m := by
  rw [total_congr xs (fun i => centroid_pythagoras xs ys a h (a i)),
    total_add, constant_sum, total_scale]
  have e : total xs (fun i => energy ys fun j => m j-a i j) = distortion xs ys a m := by
    apply total_congr
    intro i
    rw [energy_sub, energy_sub, dot_comm ys m, iadd_comm]
  rw [e, ← itwo_mul, imul_assoc]

theorem merge_penalty (rs : List I) (m n b : Int) (h : mean xs u m) (g : mean rs u n) :
    loss (xs ++ rs) u b = loss xs u m + loss rs u n +
      (count xs * sq (m-b) + count rs * sq (n-b)) := by
  have e : loss (xs ++ rs) u b = loss xs u b + loss rs u b :=
    append_sum xs (fun i => sq (u i-b)) rs
  rw [e, bias_variance xs u h, bias_variance rs u g, iadd_four_swap]

/-! ## Optimiser state

A left projection keeps an m by r basis and two r by n moments.
A right projection interchanges the two dimensions.
-/

private theorem strict_gap {x y : Int} : x < y ↔ 0 < y-x := ⟨gap_pos, lt_of_gap⟩

private theorem positive_scale {x y : Int} (hx : 0 < x) : 0 < x*y ↔ 0 < y := by
  refine ⟨?_, imul_pos_af hx⟩
  intro h
  apply unscale_lt hx
  rw [imul_zero]
  exact h

def adam (m n : Int) := 2*m*n
def compressed (m n r : Int) := m*r + 2*r*n
def headroom (m n r : Int) := adam m n - compressed m n r

variable (m n r : Int)

theorem memory_crossover : compressed m n r < adam m n ↔ r*(m+2*n) < 2*m*n := by
  unfold compressed adam
  rw [imul_add, imul_comm m, ← imul_assoc r, imul_comm r 2]

theorem basis_budget : headroom m n r = 2*(m-r)*n - m*r := by
  exact poly_eq_of_norm (values [m,n,r])
    (2*var 0*var 1-(var 0*var 2+2*var 2*var 1))
    (2*(var 0-var 2)*var 1-var 0*var 2) rfl

theorem moment_budget : headroom m n r = m*(2*n-r)-2*r*n := by
  exact poly_eq_of_norm (values [m,n,r])
    (2*var 0*var 1-(var 0*var 2+2*var 2*var 1))
    (var 0*(2*var 1-var 2)-2*var 2*var 1) rfl

theorem rank_change (k : Int) :
    headroom m n r - headroom m n (r+k) = k*(m+2*n) := by
  exact poly_eq_of_norm (values [m,n,r,k])
    ((2*var 0*var 1-(var 0*var 2+2*var 2*var 1))-(2*var 0*var 1-(var 0*(var 2+var 3)+2*(var 2+var 3)*var 1)))
    (var 3*(var 0+2*var 1)) rfl

theorem rank_monotone (k : Int) (hk : 0 ≤ k) (h : 0 ≤ m+2*n) :
    headroom m n (r+k) ≤ headroom m n r := by
  apply ile_of_sub_nonneg
  rw [rank_change]
  exact imul_nonneg_af hk h

theorem last_saving_rank (e : compressed m n r < adam m n) (g : headroom m n r ≤ m+2*n) :
    0 < headroom m n r ∧ adam m n ≤ compressed m n (r+1) := by
  have h := rank_change m n r 1
  rw [ione_mul] at h
  have b := isub_nonneg_of_le g
  rw [← h] at b
  refine ⟨strict_gap.mp e, ile_of_sub_nonneg ?_⟩
  have d : ∀ x y z : Int, x-(y-z)-x = z-y := by
    intro x y z
    exact poly_eq_of_norm (values [x,y,z])
      (var 0-(var 1-var 2)-var 0)
      (var 2-var 1) rfl
  unfold headroom at b
  rw [d] at b
  exact b

theorem square_headroom : headroom n n r = n*(2*n-3*r) := by
  exact poly_eq_of_norm (values [n,r])
    (2*var 0*var 0-(var 0*var 1+2*var 1*var 0))
    (var 0*(2*var 0-3*var 1)) rfl

theorem square_crossover (hn : 0 < n) : compressed n n r < adam n n ↔ 3*r < 2*n := by
  refine strict_gap.trans (Iff.trans ?_ strict_gap.symm)
  change 0 < headroom n n r ↔ _
  rw [square_headroom]
  exact positive_scale hn

theorem orientation_gap : compressed n m r - compressed m n r = r*(m-n) := by
  exact poly_eq_of_norm (values [m,n,r])
    ((var 1*var 2+2*var 2*var 0)-(var 0*var 2+2*var 2*var 1))
    (var 2*(var 0-var 1)) rfl

theorem tall_prefers_left (hm : n ≤ m) (hr : 0 ≤ r) : compressed m n r ≤ compressed n m r := by
  apply ile_of_sub_nonneg
  rw [orientation_gap]
  exact imul_nonneg_af hr (isub_nonneg_of_le hm)

theorem full_rank_overhead : compressed m n m - adam m n = sq m := by
  exact poly_eq_of_norm (values [m,n])
    (var 0*var 0+2*var 0*var 1-2*var 0*var 1)
    (var 0*var 0) rfl

theorem shared_basis (k : Int) :
    k*compressed m n r - compressed m (k*n) r = (k-1)*m*r := by
  exact poly_eq_of_norm (values [m,n,r,k])
    (var 3*(var 0*var 2+2*var 2*var 1)-(var 0*var 2+2*var 2*(var 3*var 1)))
    ((var 3-1)*var 0*var 2) rfl

theorem two_sided_savings :
    adam m n - (r*(m+n)+2*r*r) = headroom m n r + r*(n-2*r) := by
  exact poly_eq_of_norm (values [m,n,r])
    (2*var 0*var 1-(var 2*(var 0+var 1)+2*var 2*var 2))
    (2*var 0*var 1-(var 0*var 2+2*var 2*var 1)+var 2*(var 1-2*var 2)) rfl

theorem equal_state_shards (k : Int) :
    k*compressed m n r - compressed (k*m) n r = 2*(k-1)*r*n := by
  exact poly_eq_of_norm (values [m,n,r,k])
    (var 3*(var 0*var 2+2*var 2*var 1)-(var 3*var 0*var 2+2*var 2*var 1))
    (2*(var 3-1)*var 2*var 1) rfl

/-! ## Grouped-query decode

Work counts both score products and weighted values. Cache traffic
counts one read of each stored key and value, in bytes.
-/

def work (b s h d : Int) := 4*b*s*h*d
def bytes (b s g d w : Int) := 2*b*s*g*d*w
def saved (b s h g d w : Int) := bytes b s h d w - bytes b s g d w

variable (b s h g d w : Int)

theorem decode_intensity : work b s h d * (g*w) = bytes b s g d w * (2*h) := by
  exact poly_eq_of_norm (values [b,s,h,d,g,w])
    (4*var 0*var 1*var 2*var 3*(var 4*var 5))
    (2*var 0*var 1*var 4*var 3*var 5*(2*var 2)) rfl

theorem mqa_intensity : work b s h d * w = bytes b s 1 d w * (2*h) := by
  rw [← decode_intensity, ione_mul]

theorem mha_intensity : work b s h d * w = bytes b s h d w * 2 := by
  exact poly_eq_of_norm (values [b,s,h,d,w])
    (4*var 0*var 1*var 2*var 3*var 4)
    (2*var 0*var 1*var 2*var 3*var 4*2) rfl

theorem grouped_intensity (k : Int) : work b s (g*k) d * w = bytes b s g d w * (2*k) := by
  exact poly_eq_of_norm (values [b,s,g,d,w,k])
    (4*var 0*var 1*(var 2*var 5)*var 3*var 4)
    (2*var 0*var 1*var 2*var 3*var 4*(2*var 5)) rfl

theorem grouped_cache (k : Int) : bytes b s (g*k) d w = k*bytes b s g d w := by
  exact poly_eq_of_norm (values [b,s,g,d,w,k])
    (2*var 0*var 1*(var 2*var 5)*var 3*var 4)
    (var 5*(2*var 0*var 1*var 2*var 3*var 4)) rfl

theorem grouped_savings (k : Int) : saved b s (g*k) g d w = (k-1)*bytes b s g d w := by
  unfold saved
  rw [grouped_cache, isub_mul, ione_mul]

theorem cache_savings : saved b s h g d w = 2*b*s*d*w*(h-g) := by
  exact poly_eq_of_norm (values [b,s,g,h,d,w])
    (2*var 0*var 1*var 3*var 4*var 5-2*var 0*var 1*var 2*var 4*var 5)
    (2*var 0*var 1*var 4*var 5*(var 3-var 2)) rfl

theorem cache_crossover (e : 0 < 2*b*s*d*w) :
    bytes b s g d w < bytes b s h d w ↔ g < h := by
  refine strict_gap.trans (Iff.trans ?_ strict_gap.symm)
  change 0 < saved b s h g d w ↔ _
  rw [cache_savings]
  exact positive_scale e

theorem bandwidth_gap (peak bandwidth : Int) :
    work b s h d * bandwidth - bytes b s g d w * peak =
    2*b*s*d*(2*h*bandwidth-g*w*peak) := by
  generalize peak = x
  generalize bandwidth = y
  exact poly_eq_of_norm (values [b,s,d,h,g,w,x,y])
    (4*var 0*var 1*var 3*var 2*var 7-2*var 0*var 1*var 4*var 2*var 5*var 6)
    (2*var 0*var 1*var 2*(2*var 3*var 7-var 4*var 5*var 6)) rfl

theorem roofline (peak bandwidth : Int) (e : 0 < 2*b*s*d) :
    bytes b s g d w * peak < work b s h d * bandwidth ↔ g*w*peak < 2*h*bandwidth := by
  refine strict_gap.trans (Iff.trans ?_ strict_gap.symm)
  rw [bandwidth_gap]
  exact positive_scale e

theorem chunked_cache (t : Int) :
    bytes b (s+t) g d w = bytes b s g d w + bytes b t g d w := by
  unfold bytes
  rw [imul_add, iadd_mul, iadd_mul, iadd_mul]

theorem window_cache (t : Int) :
    bytes b s g d w - bytes b t g d w = bytes b (s-t) g d w := by
  unfold bytes
  rw [imul_sub, isub_mul, isub_mul, isub_mul]

theorem replicated_cache (k : Int) : k*bytes b s g d w - bytes b s g d w =
    bytes b s ((k-1)*g) d w := by
  rw [imul_comm (k-1), grouped_cache, isub_mul, ione_mul]

theorem quantized_group_ratio (k : Int) :
    bytes b s (g*k) d (2*w) = 2*k*bytes b s g d w := by
  exact poly_eq_of_norm (values [b,s,g,d,w,k])
    (2*var 0*var 1*(var 2*var 5)*var 3*(2*var 4))
    (2*var 5*(2*var 0*var 1*var 2*var 3*var 4)) rfl

/-! ## Causal sliding windows

Each diagonal of the lower triangle is shorter by one. The first
diagonal counts self edges. The omitted diagonals are themselves a
triangle, including when the window exceeds the sequence length.
-/

def triangle : Nat → Int
  | 0 => 0
  | n+1 => Int.ofNat (n+1) + triangle n

def swa : Nat → Nat → Int
  | _, 0 => 0
  | 0, _+1 => 0
  | w+1, s+1 => Int.ofNat (s+1) + swa w s

theorem triangle_count (l : Nat) :
    2 * triangle l = Int.ofNat l * (Int.ofNat l + 1) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    change 2 * ((Int.ofNat l+1) + triangle l) = (Int.ofNat l+1)*((Int.ofNat l+1)+1)
    rw [imul_add, ih]
    generalize Int.ofNat l = t
    exact poly_eq_of_norm (values [t])
      (2*(var 0+1)+var 0*(var 0+1))
      ((var 0+1)*((var 0+1)+1)) rfl

theorem triangle_nonneg (l : Nat) : 0 ≤ triangle l := by
  induction l with
  | zero => exact ile_refl_af _
  | succ l ih => exact ile_add_nonneg (ile_nonneg_ofNat _) ih

theorem concatenated_edges (l t : Nat) :
    triangle (l+t) = triangle l + triangle t + Int.ofNat l * Int.ofNat t := by
  apply imul_cancel_ne_zero_af (k := 2) (by decide)
  rw [triangle_count, imul_add 2, imul_add 2, triangle_count, triangle_count]
  rw [show Int.ofNat (l+t) = Int.ofNat l + Int.ofNat t from rfl]
  generalize Int.ofNat l = a
  generalize Int.ofNat t = b
  exact poly_eq_of_norm (values [a,b])
    ((var 0+var 1)*((var 0+var 1)+1))
    (var 0*(var 0+1)+var 1*(var 1+1)+2*(var 0*var 1)) rfl

theorem swa_partition (window len : Nat) :
    swa window len + triangle (len-window) = triangle len := by
  induction window generalizing len with
  | zero =>
    cases len with
    | zero => rfl
    | succ l => exact izero_add _
  | succ w ih =>
    cases len with
    | zero => rw [swa, Nat.zero_sub]; rfl
    | succ l =>
      rw [Nat.succ_sub_succ_eq_sub, swa]
      change Int.ofNat (l+1) + swa w l + triangle (l-w) = Int.ofNat (l+1) + triangle l
      rw [iadd_assoc, ih]

theorem edge_savings (window len : Nat) :
    triangle len - swa window len = triangle (len-window) := by
  rw [← swa_partition window len, iadd_comm, Int.sub_eq_add_neg, iadd_assoc,
    iadd_neg_right, iadd_zero]

theorem edge_savings_closed (window len : Nat) :
    2 * (triangle len - swa window len) =
      Int.ofNat (len-window) * (Int.ofNat (len-window)+1) := by
  rw [edge_savings, triangle_count]

theorem swa_bound (window len : Nat) : swa window len ≤ triangle len := by
  apply ile_of_sub_nonneg
  rw [edge_savings]
  exact triangle_nonneg _

private theorem sub_front (l t : Nat) : l + t - l = t := by
  induction l with
  | zero => rw [Nat.zero_add, Nat.sub_zero]
  | succ l ih => rw [Nat.succ_add, Nat.succ_sub_succ_eq_sub, ih]

theorem swa_saturation (len extra : Nat) : swa (len+extra) len = triangle len := by
  induction len with
  | zero => rw [swa]; rfl
  | succ l ih =>
    rw [Nat.succ_add, swa, ih]
    rfl

theorem swa_plateau (window tail : Nat) :
    swa window (window+tail) = triangle window + Int.ofNat window * Int.ofNat tail := by
  apply iadd_right_cancel (k := triangle tail)
  have e := swa_partition window (window+tail)
  rw [sub_front, concatenated_edges] at e
  rw [e, iadd_assoc, iadd_comm (triangle tail), iadd_assoc]

theorem swa_affine (window tail : Nat) :
    swa window (window+tail+1) - swa window (window+tail) = Int.ofNat window := by
  rw [Nat.add_assoc, swa_plateau, swa_plateau, show Int.ofNat (tail+1) = Int.ofNat tail + 1 from rfl]
  generalize triangle window = a
  generalize Int.ofNat window = b
  generalize Int.ofNat tail = c
  exact poly_eq_of_norm (values [a,b,c])
    (var 0+var 1*(var 2+1)-(var 0+var 1*var 2))
    (var 1) rfl

theorem extra_diagonal (window tail : Nat) :
    swa (window+1) (window+1+tail) - swa window (window+1+tail) = Int.ofNat (tail+1) := by
  rw [swa_plateau, Nat.add_assoc, Nat.add_comm 1 tail, swa_plateau, triangle]
  rw [show Int.ofNat (tail+1) = Int.ofNat tail + 1 from rfl,
    show Int.ofNat (window+1) = Int.ofNat window + 1 from rfl]
  generalize Int.ofNat window = a
  generalize Int.ofNat tail = b
  generalize triangle window = c
  exact poly_eq_of_norm (values [a,b,c])
    ((var 0+1+var 2)+(var 0+1)*var 1-(var 2+var 0*(var 1+1)))
    (var 1+1) rfl

theorem triangular_padding (window tail : Nat) :
    2*(Int.ofNat window * Int.ofNat (window+tail) - swa window (window+tail)) =
      Int.ofNat window * (Int.ofNat window - 1) := by
  rw [swa_plateau, imul_sub, imul_add 2 (triangle window), triangle_count,
    show Int.ofNat (window+tail) = Int.ofNat window + Int.ofNat tail from rfl]
  generalize Int.ofNat window = a
  generalize Int.ofNat tail = b
  exact poly_eq_of_norm (values [a,b])
    (2*(var 0*(var 0+var 1))-(var 0*(var 0+1)+2*(var 0*var 1)))
    (var 0*(var 0-1)) rfl

theorem attention_work_saved (window len : Nat) :
    work b (triangle len) h d - work b (swa window len) h d =
    work b (triangle (len-window)) h d := by
  unfold work
  rw [← edge_savings, imul_sub, isub_mul, isub_mul]

/-! ## Propagation

A token can move back by any distance up to W−1 in a single
layer. A witness for a longer path splits its distance at each
layer boundary. The nonnegative coordinates below are distances.
-/

def cone (layers width : Int) := layers*(width-1)

def reaches (width : Int) : Nat → Int → Prop
  | 0, x => x = 0
  | l+1, x => ∃ t r, 0 ≤ t ∧ t ≤ width-1 ∧ reaches width l r ∧ x = t+r

theorem cone_stack (k : Int) : cone (h+k) w = cone h w + cone k w :=
  iadd_mul h k (w-1)

theorem window_composition (k : Int) :
    cone h (w+k-1) = cone h w + cone h k := by
  exact poly_eq_of_norm (values [h,w,k])
    (var 0*((var 1+var 2-1)-1))
    (var 0*(var 1-1)+var 0*(var 2-1)) rfl

theorem cone_step : cone (h+1) w = (w-1) + cone h w := by
  rw [cone_stack, iadd_comm, show cone 1 w = w-1 from ione_mul _]

theorem cone_growth (k : Int) : cone h (w+k) - cone h w = h*k := by
  exact poly_eq_of_norm (values [h,w,k])
    (var 0*(var 1+var 2-1)-var 0*(var 1-1))
    (var 0*var 2) rfl

theorem cone_nonnegative (l : Nat) (hw : 1 ≤ w) : 0 ≤ cone (Int.ofNat l) w :=
  imul_nonneg_af (ile_nonneg_ofNat l) (isub_nonneg_of_le hw)

theorem path_bound (l : Nat) (x : Int) (e : reaches w l x) :
    0 ≤ x ∧ x ≤ cone (Int.ofNat l) w := by
  induction l generalizing x with
  | zero =>
    change x = 0 at e
    rw [e, cone, show Int.ofNat 0 = 0 from rfl, izero_mul]
    exact ⟨ile_refl_af _, ile_refl_af _⟩
  | succ l ih =>
    obtain ⟨t,r,ht,bt,hr,rfl⟩ := e
    obtain ⟨z,a⟩ := ih r hr
    rw [show Int.ofNat (l+1) = Int.ofNat l + 1 from rfl, cone_step]
    exact ⟨ile_add_nonneg ht z, iadd_le_iadd_af bt a⟩

theorem path_exists (l : Nat) (x : Int) (hw : 1 ≤ w) (hx : 0 ≤ x)
    (e : x ≤ cone (Int.ofNat l) w) : reaches w l x := by
  induction l generalizing x with
  | zero =>
    rw [cone, show Int.ofNat 0 = 0 from rfl, izero_mul] at e
    exact ile_antisymm e hx
  | succ l ih =>
    rw [show Int.ofNat (l+1) = Int.ofNat l + 1 from rfl, cone_step] at e
    cases ile_total x (w-1) with
    | inl t => exact ⟨x,0,hx,t,ih 0 (ile_refl_af _) (cone_nonnegative w l hw), (iadd_zero x).symm⟩
    | inr t =>
      have a := iadd_le_iadd_af (ile_refl_af (-(w-1))) e
      rw [← iadd_assoc, iadd_neg_left, izero_add, iadd_comm] at a
      refine ⟨w-1,x-(w-1),isub_nonneg_of_le hw,ile_refl_af _,ih _ (isub_nonneg_of_le t) a,?_⟩
      rw [show x-(w-1) = x + -(w-1) from Int.sub_eq_add_neg, iadd_comm x, ← iadd_assoc, iadd_neg_right, izero_add]

theorem light_cone (l : Nat) (x : Int) (hw : 1 ≤ w) :
    reaches w l x ↔ 0 ≤ x ∧ x ≤ cone (Int.ofNat l) w :=
  ⟨path_bound w l x, fun e => path_exists w l x hw e.1 e.2⟩

theorem full_context (l : Nat) (hw : 1 ≤ w) (hs : 1 ≤ s) :
    (∀ x, 0 ≤ x → x ≤ s-1 → reaches w l x) ↔ s-1 ≤ cone (Int.ofNat l) w :=
  ⟨fun h => (path_bound w l _ (h _ (isub_nonneg_of_le hs) (ile_refl_af _))).2,
    fun h x hx he => path_exists w l x hw hx (ile_trans_af he h)⟩

end ExactCert6.Frames
