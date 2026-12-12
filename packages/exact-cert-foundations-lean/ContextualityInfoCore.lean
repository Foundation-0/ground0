-- SPDX-License-Identifier: Apache-2.0
import TransportCouplingCore

/-!
# Parity, squares and information loss

The parity obstructions use a single assignment to every observable that
appears in more than one context. An integer amplitude calculation gives the
contrasting quantum GHZ value. For the information inequalities, a density
certificate records the common denominator of the likelihood ratios.
-/

namespace ExactCert.Contextuality

open PExpr

def Sign (x : Int) := x = 1 ∨ x = -1

theorem sign_product {x y : Int} (hx : Sign x) (hy : Sign y) : Sign (x*y) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem sign_square {x : Int} (h : Sign x) : x*x = 1 := by
  rcases h with rfl | rfl <;> rfl

theorem sign_involution (x : Int) : x*x = 1 ↔ Sign x := by
  refine ⟨?_, sign_square⟩
  intro h
  have z : (x-1)*(x+1) = 0 := by
    rw [isub_mul, imul_add, imul_one, ione_mul, h, iadd_comm 1, isub_self]
  by_cases hx : x-1 = 0
  · exact Or.inl (isub_eq_zero_iff.mp hx)
  · have e := imul_cancel_ne_zero_af (a := x+1) hx (z.trans (imul_zero _).symm)
    exact Or.inr (iadd_right_cancel (e.trans (iadd_neg_left 1).symm))

abbrev Grid := Fin 3 → Fin 3 → Int

def signedGrid (v : Grid) := ∀ i j, Sign (v i j)
def i0 : Fin 3 := ⟨0, Nat.zero_lt_succ _⟩
def i1 : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩
def i2 : Fin 3 := ⟨2, Nat.lt_succ_self _⟩

def row (v : Grid) (i : Fin 3) := v i i0 * v i i1 * v i i2
def col (v : Grid) (i : Fin 3) := v i0 i * v i1 i * v i2 i

theorem row_sign {v : Grid} (h : signedGrid v) (i : Fin 3) : Sign (row v i) :=
  sign_product (sign_product (h i i0) (h i i1)) (h i i2)

theorem col_sign {v : Grid} (h : signedGrid v) (i : Fin 3) : Sign (col v i) :=
  sign_product (sign_product (h i0 i) (h i1 i)) (h i2 i)

/-- The product identity holds even without a restriction on the entries. -/
theorem magic_product (v : Grid) :
    row v i0 * row v i1 * row v i2 = col v i0 * col v i1 * col v i2 := by
  unfold row col
  rw [imul_four_swap (v i0 i0 * v i0 i1) (v i0 i2), imul_four_swap (v i0 i0) (v i0 i1),
      imul_four_swap _ (v i0 i2 * v i1 i2), imul_four_swap (v i0 i0 * v i1 i0) (v i0 i1 * v i1 i1)]

theorem magic_impossible (v : Grid)
    (a : row v i0 = 1) (b : row v i1 = 1) (c : row v i2 = 1)
    (d : col v i0 = 1) (e : col v i1 = 1) (f : col v i2 = -1) : False := by
  have h := magic_product v
  rw [a,b,c,d,e,f] at h
  cases h

/-- A success has signed product one, including the negative last column. -/
def tests (v : Grid) := [row v i0, row v i1, row v i2, col v i0, col v i1, -col v i2]

def score : List Int → Nat
  | [] => 0
  | x :: xs => if x = 1 then (score xs).succ else score xs

theorem score_le (xs : List Int) : score xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    rw [score]
    by_cases h : x = 1
    · rw [ite_eq_left h]; exact Nat.succ_le_succ ih
    · rw [ite_eq_right h]; exact Nat.le.step ih

theorem perfect_cons {x : Int} {xs : List Int} (h : (x :: xs).length ≤ score (x :: xs)) :
    x = 1 ∧ xs.length ≤ score xs := by
  rw [score] at h
  by_cases e : x = 1
  · rw [ite_eq_left e] at h
    exact ⟨e, Nat.le_of_succ_le_succ h⟩
  · rw [ite_eq_right e] at h
    exact False.elim (Nat.not_succ_le_self _ (Nat.le_trans h (score_le xs)))

theorem magic_score (v : Grid) : score (tests v) ≤ 5 := by
  cases Nat.lt_or_ge (score (tests v)) 6 with
  | inl h => exact Nat.le_of_succ_le_succ h
  | inr h =>
    change (tests v).length ≤ score (tests v) at h
    unfold tests at h
    obtain ⟨a,h⟩ := perfect_cons h
    obtain ⟨b,h⟩ := perfect_cons h
    obtain ⟨c,h⟩ := perfect_cons h
    obtain ⟨d,h⟩ := perfect_cons h
    obtain ⟨e,h⟩ := perfect_cons h
    have f := congrArg Neg.neg (perfect_cons h).1
    rw [ineg_neg] at f
    exact False.elim (magic_impossible v a b c d e f)

theorem magic_tight :
    ∃ v : Grid, signedGrid v ∧ score (tests v) = 5 ∧ ∀ w, score (tests w) ≤ score (tests v) :=
  ⟨fun _ _ => 1, fun _ _ => Or.inl rfl, rfl, magic_score⟩

/-! ## GHZ and CHSH -/

theorem ghz_parity {a b c x y z : Int} (ha : Sign a) (hb : Sign b) (hc : Sign c)
    (hx : Sign x) (hy : Sign y) (hz : Sign z) :
    (a*b*c)*(a*y*z)*(x*b*z)*(x*y*c) = 1 := by
  rw [imul_assoc (a*b*c * (a*y*z)), imul_four_swap (a*b) c, imul_four_swap (x*b) z,
      imul_four_swap a b, imul_four_swap x b, sign_square ha, sign_square hx,
      ione_mul, imul_comm z c, imul_four_swap (b*y), imul_four_swap b y,
      imul_four_swap c z, sign_square hb, sign_square hy, sign_square hc, sign_square hz]
  rfl

theorem ghz_obstruction {a b c x y z : Int} (ha : Sign a) (hb : Sign b) (hc : Sign c)
    (hx : Sign x) (hy : Sign y) (hz : Sign z)
    (u : a*b*c = 1) (v : a*y*z = -1) (w : x*b*z = -1) (t : x*y*c = -1) : False := by
  have h := ghz_parity ha hb hc hx hy hz
  rw [u,v,w,t] at h; cases h

def mermin (a b c x y z : Int) := a*b*c - a*y*z - x*b*z - x*y*c
def Two (r : Int) := r = 2 ∨ r = -2

theorem parity_two {a b c d : Int} (ha : Sign a) (hb : Sign b) (hc : Sign c)
    (hd : Sign d) (p : a*b*c*d = 1) : Two (a-b-c-d) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    first | exact Or.inl rfl | exact Or.inr rfl | cases p

theorem mermin_two {a b c x y z : Int} (ha : Sign a) (hb : Sign b) (hc : Sign c)
    (hx : Sign x) (hy : Sign y) (hz : Sign z) : Two (mermin a b c x y z) :=
  parity_two (sign_product (sign_product ha hb) hc) (sign_product (sign_product ha hy) hz)
    (sign_product (sign_product hx hb) hz) (sign_product (sign_product hx hy) hc)
    (ghz_parity ha hb hc hx hy hz)

theorem two_bounds {r : Int} (h : Two r) : -2 ≤ r ∧ r ≤ 2 := by
  rcases h with rfl | rfl
  · exact ⟨Int.NonNeg.mk 4, ile_refl_af _⟩
  · exact ⟨ile_refl_af _, Int.NonNeg.mk 4⟩

theorem mermin_bound {a b c x y z : Int} (ha : Sign a) (hb : Sign b) (hc : Sign c)
    (hx : Sign x) (hy : Sign y) (hz : Sign z) :
    -2 ≤ mermin a b c x y z ∧ mermin a b c x y z ≤ 2 :=
  two_bounds (mermin_two ha hb hc hx hy hz)

/-- Amplitudes in the computational basis. Two Y factors give a real phase
of minus one for equal bits and plus one for opposite bits. -/
abbrev State := Bool → Bool → Bool → Int
def ghz : State := fun a b c => if a == b && b == c then 1 else 0
def yy (a b : Bool) : Int := if a == b then -1 else 1

def merminOp (v : State) : State := fun a b c =>
  let w := v (!a) (!b) (!c)
  w - yy b c * w - yy a c * w - yy a b * w

theorem ghz_eigenvalue :
    ghz false false false ≠ 0 ∧ ∀ a b c, merminOp ghz a b c = 4 * ghz a b c := by
  constructor
  · intro h; cases h
  · intro a b c; cases a <;> cases b <;> cases c <;> rfl

def chsh (a b x y : Int) := a*x + a*y + b*x - b*y

theorem chsh_two {a b x y : Int} (ha : Sign a) (hb : Sign b) (hx : Sign x) (hy : Sign y) :
    Two (chsh a b x y) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    first | exact Or.inl rfl | exact Or.inr rfl

theorem chsh_bound {a b x y : Int} (ha : Sign a) (hb : Sign b) (hx : Sign x) (hy : Sign y) :
    -2 ≤ chsh a b x y ∧ chsh a b x y ≤ 2 :=
  two_bounds (chsh_two ha hb hx hy)

/-! ## The Tsirelson certificate in ℤ[√2] -/

/-- The two coordinates stand for `a + b√2`. -/
structure Surd where
  a : Int
  b : Int

def integer (a : Int) : Surd := ⟨a,0⟩
def root : Surd := ⟨0,1⟩
def sum (x y : Surd) : Surd := ⟨x.a+y.a, x.b+y.b⟩
def diff (x y : Surd) : Surd := ⟨x.a-y.a, x.b-y.b⟩
def prod (x y : Surd) : Surd := ⟨x.a*y.a + 2*(x.b*y.b), x.a*y.b + x.b*y.a⟩
def sq (x : Surd) := prod x x

theorem surd_ext {x y : Surd} (h : x.a = y.a) (k : x.b = y.b) : x = y := by
  cases x; cases y; cases h; cases k; rfl

theorem root_squared : sq root = integer 2 := rfl

theorem surd_comm (x y : Surd) : prod x y = prod y x := by
  unfold prod
  rw [imul_comm x.a y.a, imul_comm x.b y.b, imul_comm x.a y.b, imul_comm x.b y.a,
    iadd_comm (y.b*x.a)]

theorem surd_assoc (x y z : Surd) : prod (prod x y) z = prod x (prod y z) := by
  let v := values [x.a,x.b,y.a,y.b,z.a,z.b]
  let a := var 0*var 2 + 2*(var 1*var 3)
  let b := var 0*var 3 + var 1*var 2
  let c := var 2*var 4 + 2*(var 3*var 5)
  let d := var 2*var 5 + var 3*var 4
  exact surd_ext
    (poly_eq_of_norm v (a*var 4 + 2*(b*var 5)) (var 0*c + 2*(var 1*d)) rfl)
    (poly_eq_of_norm v (a*var 5 + b*var 4) (var 0*d + var 1*c) rfl)

theorem surd_distribute (x y z : Surd) : prod x (sum y z) = sum (prod x y) (prod x z) := by
  apply surd_ext <;> simp only [sum, prod, imul_add] <;> exact iadd_four_swap _ _ _ _

def residual (a b : Int) := diff (prod root (integer a)) (integer b)

theorem residual_squared (a b : Int) :
    sq (residual a b) = ⟨b*b + 2*(a*a), -(2*(a*b))⟩ := by
  have h : residual a b = ⟨-b,a⟩ := by
    conv => lhs; simp only [residual, diff, prod, root, integer, izero_mul, imul_zero,
      ione_mul, iadd_zero, izero_add, isub_eq, ineg_zero]
  rw [h]
  change Surd.mk (-b * -b + 2*(a*a)) (-b*a + a * -b) = _
  rw [ineg_mul, imul_neg, ineg_neg, ineg_mul, imul_neg, imul_comm b a, itwo_mul (a*b), ineg_add]

def squares (a b x y : Int) :=
  sum (sq (residual a (x+y))) (sq (residual b (x-y)))

theorem squares_expansion (a b x y : Int) :
    squares a b x y =
      ⟨2*(x*x + y*y + a*a + b*b), -(2 * chsh a b x y)⟩ := by
  unfold squares
  rw [residual_squared, residual_squared]
  let v := values [a,b,x,y]
  let p := var 2 + var 3
  let m := var 2 - var 3
  apply surd_ext
  · exact poly_eq_of_norm v (p*p + 2*(var 0*var 0) + (m*m + 2*(var 1*var 1)))
      (2*(var 2*var 2 + var 3*var 3 + var 0*var 0 + var 1*var 1)) rfl
  · exact poly_eq_of_norm v (-(2*(var 0*p)) + -(2*(var 1*m)))
      (-(2*(var 0*var 2 + var 0*var 3 + var 1*var 2 - var 1*var 3))) rfl

/-- Multiplying the gap `4√2 − 2S` by √2 clears the denominator.
The residuals are `√2a − (x+y)` and `√2b − (x−y)`. -/
theorem tsirelson_sos {a b x y : Int} (ha : a*a = 1) (hb : b*b = 1)
    (hx : x*x = 1) (hy : y*y = 1) :
    prod root (diff (prod (integer 4) root) (integer (2 * chsh a b x y))) =
      squares a b x y := by
  rw [squares_expansion, ha, hb, hx, hy]
  change prod root ⟨0 - 2 * chsh a b x y, 1*4⟩ = _
  conv => lhs; simp only [root, prod, izero_mul, ione_mul, izero_add, isub_eq]
  rfl

theorem tsirelson_gap {a b x y : Int} (ha : a*a = 1) (hb : b*b = 1)
    (hx : x*x = 1) (hy : y*y = 1) :
    prod (integer 2) (diff (prod (integer 4) root) (integer (2 * chsh a b x y))) =
      prod root (squares a b x y) := by
  rw [← tsirelson_sos ha hb hx hy, ← surd_assoc, ← root_squared]
  rfl

end ExactCert.Contextuality

/-! ## Pearson divergence over finite rational laws -/

namespace ExactCert.Information

open ExactCert.Transport

variable {m n : Nat} {D B : Int}

def moment (w f : Fin m → Int) := total (fun i => w i * f i)
def energy (w f : Fin m → Int) := total (fun i => w i * (f i * f i))

theorem energy_nonnegative {w : Fin m → Int} (hw : ∀ i, 0 ≤ w i) (f : Fin m → Int) :
    0 ≤ energy w f := total_nonneg (fun i => imul_nonneg_af (hw i) (isq_nonneg_af _))

theorem moment_scale (w f : Fin m → Int) (s : Int) :
    moment w (fun i => s * f i) = s * moment w f := by
  unfold moment
  rw [← total_scale]
  apply total_ext
  intro i
  rw [← imul_assoc, imul_comm (w i) s, imul_assoc]

theorem energy_scale (w f : Fin m → Int) (s : Int) :
    energy w (fun i => s * f i) = s * s * energy w f := by
  unfold energy
  rw [← total_scale]
  apply total_ext
  intro i
  rw [imul_four_swap s (f i), ← imul_assoc, imul_comm (w i), imul_assoc]

/-- The weighted Cauchy–Schwarz gap, when the weighted mean is `a`. -/
theorem centered_energy (w f : Fin m → Int) (a : Int) (ha : moment w f = total w * a) :
    energy w (fun i => f i - a) = energy w f - total w * (a * a) := by
  have step : ∀ i, w i * ((f i - a) * (f i - a)) =
      (w i * (f i * f i) - w i * f i * a) - (w i * f i * a - w i * (a * a)) := by
    intro i
    rw [isub_mul, imul_sub (f i), imul_sub a, imul_comm a (f i),
      imul_sub, imul_sub, imul_sub, imul_assoc]
  unfold energy
  rw [total_ext step, total_sub, total_sub, total_sub, total_scale_right, total_scale_right]
  unfold moment at ha
  rw [ha, imul_assoc, isub_self, isub_eq _ 0, ineg_zero, iadd_zero]

theorem weighted_cauchy_mean {w f : Fin m → Int} {a : Int} (hw : ∀ i, 0 ≤ w i)
    (ha : moment w f = total w * a) : total w * (a * a) ≤ energy w f := by
  apply ile_of_sub_nonneg
  rw [← centered_energy w f a ha]
  exact energy_nonnegative hw _

theorem weighted_cauchy_schwarz {w : Fin m → Int} (hw : ∀ i, 0 ≤ w i) (f : Fin m → Int) :
    moment w f * moment w f ≤ total w * energy w f := by
  cases zero_or_positive (total_nonneg hw) with
  | inl hz =>
    have h : moment w f = 0 := by
      rw [← total_zero m]
      apply total_ext
      intro i
      rw [vanishing_terms hw hz i, izero_mul]
    rw [h, hz, izero_mul, izero_mul]
    exact ile_refl_af _
  | inr hp =>
    have t := weighted_cauchy_mean hw (moment_scale w f (total w))
    rw [energy_scale, imul_assoc (total w) (total w)] at t
    cases ile_total (moment w f * moment w f) (total w * energy w f) with
    | inl h => exact h
    | inr h =>
      have e := ile_antisymm t (imul_le_left (total_nonneg hw) h)
      rw [imul_cancel_ne_zero_af (positive_ne_zero hp) e]
      exact ile_refl_af _

/-- Values are the deviations `p / q - 1` on a common positive scale.
At a zero of `q` this equation forces `p = 0` and the deviation is immaterial. -/
structure Density (p q : Law m D) where
  scale : Int
  positive : 0 < scale
  value : Fin m → Int
  clears : ∀ i, q.mass i * value i = scale * (p.mass i - q.mass i)

def prepend (x : Int) (xs : Fin m → Int) : Fin (m + 1) → Int
  | ⟨0, _⟩ => x
  | ⟨i + 1, h⟩ => xs ⟨i, Nat.lt_of_succ_lt_succ h⟩

/-- Build a common denominator by multiplying the positive masses. -/
theorem clear_deviations (p q : Fin m → Int) (hq : ∀ i, 0 ≤ q i)
    (h : ∀ i, q i = 0 → p i = 0) :
    ∃ s : Int, 0 < s ∧ ∃ x : Fin m → Int, ∀ i, q i * x i = s * (p i - q i) := by
  induction m with
  | zero =>
    refine ⟨1, by decide, p, ?_⟩
    intro i
    exact False.elim (Nat.not_lt_zero i.val i.isLt)
  | succ m ih =>
    obtain ⟨s, hs, x, hx⟩ := ih (fun i => p i.succ) (fun i => q i.succ)
      (fun i => hq i.succ) (fun i => h i.succ)
    cases zero_or_positive (hq firstIndex) with
    | inl hz =>
      refine ⟨s, hs, prepend 0 x, ?_⟩
      intro i
      rcases i with ⟨k, hk⟩
      cases k with
      | zero =>
        change q firstIndex * 0 = s * (p firstIndex - q firstIndex)
        rw [h firstIndex hz, hz, isub_self, imul_zero, imul_zero]
      | succ k => exact hx ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    | inr hp =>
      let a := q firstIndex
      refine ⟨a * s, imul_pos_af hp hs,
        prepend (s * (p firstIndex - a)) (fun i => a * x i), ?_⟩
      intro i
      rcases i with ⟨k, hk⟩
      cases k with
      | zero => exact (imul_assoc a s (p firstIndex - a)).symm
      | succ k =>
        let j : Fin m := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
        change q j.succ * (a * x j) = a * s * (p j.succ - q j.succ)
        rw [← imul_assoc, imul_comm (q j.succ) a, imul_assoc, hx j, imul_assoc]

variable {p q : Law m D}

theorem density_exists_iff : Nonempty (Density p q) ↔ ∀ i, q.mass i = 0 → p.mass i = 0 := by
  constructor
  · rintro ⟨d⟩ i hz
    have t := d.clears i
    rw [hz, izero_mul, isub_eq, ineg_zero, iadd_zero] at t
    exact imul_cancel_ne_zero_af (positive_ne_zero d.positive) (t.symm.trans (imul_zero _).symm)
  · intro h
    obtain ⟨s, hs, x, hx⟩ := clear_deviations p.mass q.mass q.nonneg h
    exact ⟨⟨s, hs, x, hx⟩⟩

def chiNum (d : Density p q) := energy q.mass d.value
def chiDen (d : Density p q) := D * (d.scale * d.scale)

theorem chi_square_nonnegative (d : Density p q) : 0 ≤ chiNum d ∧ 0 < chiDen d :=
  ⟨energy_nonnegative q.nonneg d.value, imul_pos_af p.positive (imul_pos_af d.positive d.positive)⟩

theorem chi_square_zero_iff (d : Density p q) :
    chiNum d = 0 ↔ ∀ i, p.mass i = q.mass i := by
  constructor
  · intro hz i
    have e := vanishing_terms
      (fun j => imul_nonneg_af (q.nonneg j) (isq_nonneg_af (d.value j))) hz i
    have t : q.mass i * d.value i = 0 := by
      by_cases h : d.value i = 0
      · rw [h, imul_zero]
      · rw [← imul_assoc, imul_comm _ (d.value i)] at e
        exact imul_cancel_ne_zero_af h (e.trans (imul_zero _).symm)
    exact isub_eq_zero_iff.mp (imul_cancel_ne_zero_af (positive_ne_zero d.positive)
      (((d.clears i).symm.trans t).trans (imul_zero _).symm))
  · intro h
    rw [← total_zero m]
    apply total_ext
    intro i
    rw [← imul_assoc, d.clears, h i, isub_self, imul_zero, izero_mul]

/-- Changing the common denominator leaves the rational value unchanged. -/
theorem chi_square_scale_independent (d e : Density p q) :
    chiNum d * chiDen e = chiNum e * chiDen d := by
  have h : energy q.mass (fun i => e.scale * d.value i) =
      energy q.mass (fun i => d.scale * e.value i) := by
    apply total_ext
    intro i
    cases zero_or_positive (q.nonneg i) with
    | inl hz => rw [hz, izero_mul, izero_mul]
    | inr hp =>
      have cross : e.scale * d.value i = d.scale * e.value i := by
        apply imul_cancel_ne_zero_af (positive_ne_zero hp)
        rw [← imul_assoc, imul_comm (q.mass i), imul_assoc, d.clears,
          ← imul_assoc (q.mass i) d.scale, imul_comm (q.mass i), imul_assoc d.scale,
          e.clears, ← imul_assoc, imul_comm e.scale d.scale, imul_assoc]
      exact congrArg (fun t => q.mass i * (t * t)) cross
  rw [energy_scale, energy_scale] at h
  unfold chiDen
  rw [imul_comm (chiNum d), imul_comm (chiNum e), imul_assoc D, imul_assoc D]
  exact congrArg (fun t => D * t) h

/-- A finite stochastic kernel with common denominator `B`. -/
structure Channel (m n : Nat) (B : Int) where
  entry : Matrix m n
  nonneg : ∀ i j, 0 ≤ entry i j
  rows : ∀ i, total (entry i) = B
  positive : 0 < B

variable (K : Channel m n B)

def column (q : Law m D) (j : Fin n) (i : Fin m) := q.mass i * K.entry i j

theorem column_nonnegative (q : Law m D) (j : Fin n) (i : Fin m) : 0 ≤ column K q j i :=
  imul_nonneg_af (q.nonneg i) (K.nonneg i j)

theorem sum_columns (q : Law m D) : total (fun j => total (column K q j)) = D * B := by
  rw [total_swap]
  have h : ∀ i, total (fun j => column K q j i) = q.mass i * B := by
    intro i
    unfold column
    rw [total_scale, K.rows]
  rw [total_ext h, total_scale_right, q.normalised]

def push (p : Law m D) : Law n (D * B) where
  mass := fun j => total (column K p j)
  nonneg := fun j => total_nonneg (column_nonnegative K p j)
  normalised := sum_columns K p
  positive := imul_pos_af p.positive K.positive

/-- Absolute continuity survives every finite channel, including empty columns. -/
theorem pushed_density_exists (d : Density p q) :
    Nonempty (Density (push K p) (push K q)) := by
  apply density_exists_iff.mpr
  intro j hj
  rw [← total_zero m]
  apply total_ext
  intro i
  have t := vanishing_terms (column_nonnegative K q j) hj i
  unfold column at t ⊢
  cases zero_or_positive (q.nonneg i) with
  | inl e =>
    rw [density_exists_iff.mp ⟨d⟩ i e, izero_mul]
  | inr h =>
    rw [imul_cancel_ne_zero_af (positive_ne_zero h) (t.trans (imul_zero _).symm), imul_zero]

theorem column_energy (q : Law m D) (f : Fin m → Int) :
    total (fun j => energy (column K q j) f) = B * energy q.mass f := by
  unfold energy
  rw [total_swap, ← total_scale]
  apply total_ext
  intro i
  unfold column
  rw [total_scale_right, total_scale, K.rows, imul_comm (q.mass i) B, imul_assoc]

theorem column_moment (d : Density p q) (j : Fin n) :
    moment (column K q j) d.value =
      d.scale * ((push K p).mass j - (push K q).mass j) := by
  change total _ = d.scale * (total (column K p j) - total (column K q j))
  rw [← total_sub, ← total_scale]
  apply total_ext
  intro i
  unfold column
  rw [← isub_mul, imul_comm (q.mass i) (K.entry i j), imul_assoc, d.clears,
    imul_comm (K.entry i j), imul_assoc]

theorem channel_cauchy_bound (d : Density p q) (e : Density (push K p) (push K q)) (j : Fin n) :
    (push K q).mass j * ((d.scale * e.value j) * (d.scale * e.value j)) ≤
      energy (column K q j) (fun i => e.scale * d.value i) := by
  apply weighted_cauchy_mean (column_nonnegative K q j)
  rw [moment_scale, column_moment]
  change _ = (push K q).mass j * (d.scale * e.value j)
  rw [← imul_assoc ((push K q).mass j), imul_comm ((push K q).mass j), imul_assoc,
    e.clears, ← imul_assoc, imul_comm e.scale d.scale, imul_assoc]

/-- Compare two rational divergences by cross multiplication. The input and
output certificates may use unrelated positive scales. -/
theorem chi_square_data_processing (d : Density p q) (e : Density (push K p) (push K q)) :
    chiNum e * chiDen d ≤ chiNum d * chiDen e := by
  have h : energy (push K q).mass (fun j => d.scale * e.value j) ≤
      total (fun j => energy (column K q j) (fun i => e.scale * d.value i)) :=
    total_mono (channel_cauchy_bound K d e)
  rw [energy_scale, column_energy, energy_scale] at h
  have t := imul_le_left (a := d.scale * d.scale * chiNum e)
    (b := B * (e.scale * e.scale * chiNum d)) (c := D) (ile_trans_af (ile_nonneg_ofNat 1) p.positive) h
  unfold chiDen
  rw [imul_comm (chiNum e), imul_comm (chiNum d), imul_assoc D, imul_assoc (D * B), imul_assoc D]
  exact t

end ExactCert.Information
