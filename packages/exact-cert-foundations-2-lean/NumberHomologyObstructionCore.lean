-- SPDX-License-Identifier: Apache-2.0
import CayleyOrthogonalityCore

/-!
# Arithmetic and boundary obstructions

Signed remainders come with explicit integer quotients. The obstruction
at six descends by two on the absolute value of the denominator.
In the discrete operators below, pairing against an arbitrary cochain
tests every coefficient of a boundary.
-/

open ExactCert2 ExactCert2.PExpr
namespace ExactCert2.Obstruction

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-! ## Residue certificates for signed inputs -/

def Res (m : Nat) (x r : Int) : Prop := ∃ q : Int, x = r + Int.ofNat m * q

theorem remainder_loop (d : Nat) (hd : 0 < d) (fuel x : Nat) (hf : x < fuel) :
    ∃ q, x = Nat.modCore.go d hd fuel x hf + d * q := by
  induction fuel generalizing x with
  | zero => exact False.elim (Nat.not_lt_zero x hf)
  | succ f ih =>
    rw [Nat.modCore.go.eq_1]
    by_cases h : d ≤ x
    · rw [dite_eq_left h]
      have hx : x - d < f := Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le hd h) hd)
        (Nat.le_of_lt_succ hf)
      obtain ⟨q, hq⟩ := ih (x - d) hx
      refine ⟨q + 1, ?_⟩
      rw [Nat.mul_succ, ← Nat.add_assoc, ← hq]
      obtain ⟨n, hn⟩ := nat_exists_add_of_le h
      rw [← hn, nat_add_sub_left_af, Nat.add_comm]
    · rw [dite_eq_right h]
      exact ⟨0, rfl⟩

theorem remainder_split (x : Nat) {d : Nat} (hd : 0 < d) :
    ∃ q, x = x % d + d * q := by
  cases x with
  | zero => exact ⟨0, rfl⟩
  | succ n =>
    change ∃ q, n.succ = Nat.mod n.succ d + d * q
    rw [Nat.mod.eq_2]
    by_cases h : d ≤ n.succ
    · rw [ite_eq_left h, Nat.modCore.eq_def, dite_eq_left hd]
      exact remainder_loop d hd _ _ (Nat.lt_succ_self _)
    · rw [ite_eq_right h]
      exact ⟨0, rfl⟩

theorem residue_emod (x : Int) {m : Nat} (hm : 0 < m) :
    Res m x (x % Int.ofNat m) := by
  cases x with
  | ofNat n =>
    obtain ⟨q,hq⟩ := remainder_split n hm
    exact ⟨Int.ofNat q, congrArg Int.ofNat hq⟩
  | negSucc n =>
    obtain ⟨q,hq⟩ := remainder_split n hm
    refine ⟨-(Int.ofNat q + 1), ?_⟩
    have h : Int.ofNat n = Int.ofNat (n % m) + Int.ofNat m * Int.ofNat q :=
      congrArg Int.ofNat hq
    change -(Int.ofNat n + 1) =
      (Int.ofNat m - (Int.ofNat (n % m) + 1)) + Int.ofNat m * -(Int.ofNat q + 1)
    rw [h]
    exact poly_eq_of_norm (values [Int.ofNat (n % m), Int.ofNat m, Int.ofNat q])
      (-(var 0 + var 1 * var 2 + 1))
      (var 1 - (var 0 + 1) + var 1 * -(var 2 + 1)) rfl

theorem Res.add {m : Nat} {x y r s : Int} (h : Res m x r) (g : Res m y s) :
    Res m (x+y) (r+s) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  exact ⟨a+b, by rw [ha, hb, imul_add, iadd_four_swap]⟩

theorem Res.mul {m : Nat} {x y r s : Int} (h : Res m x r) (g : Res m y s) :
    Res m (x*y) (r*s) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  refine ⟨a*y + r*b, ?_⟩
  rw [ha, iadd_mul, imul_add, ← imul_assoc, ← iadd_assoc,
    iadd_comm (r*s), iadd_assoc, ← imul_assoc (Int.ofNat m) r b, imul_comm (Int.ofNat m) r,
    imul_assoc r, ← imul_add, ← hb, iadd_comm]

theorem Res.trans {m : Nat} {x r s : Int} (h : Res m x r) (g : Res m r s) :
    Res m x s := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  exact ⟨b+a, by rw [ha,hb,iadd_assoc,imul_add]⟩

theorem abs_scale (m : Nat) (q : Int) : (Int.ofNat m * q).natAbs = m * q.natAbs := by
  cases q with
  | ofNat n => rfl
  | negSucc n =>
    change (-Int.ofNat (m * (n+1))).natAbs = m * (n+1)
    rw [Int.natAbs_neg]
    rfl

theorem Res.separate {m : Nat} {x r s : Int} (h : Res m x r) (g : Res m x s)
    (hp : 0 < (s-r).natAbs) (hlt : (s-r).natAbs < m) : False := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  have e : s-r = Int.ofNat m * (a-b) := by
    apply iadd_right_cancel (k := r + Int.ofNat m * b)
    rw [Int.sub_eq_add_neg,iadd_assoc s,← iadd_assoc (-r),iadd_neg_left,izero_add,← hb,
      imul_sub,iadd_comm r,← iadd_assoc,Int.sub_eq_add_neg,iadd_assoc (Int.ofNat m * a) _ (Int.ofNat m * b),
      iadd_neg_left,iadd_zero,iadd_comm,← ha]
  rw [e,abs_scale] at hp hlt
  cases Nat.eq_zero_or_pos (a-b).natAbs with
  | inl z =>
    rw [z,Nat.mul_zero] at hp
    exact Nat.lt_irrefl _ hp
  | inr p => exact Nat.not_lt_of_ge (Nat.le_mul_of_pos_right m p) hlt

theorem parity (x : Int) : (∃ a : Int, x = 2*a) ∨ (∃ a : Int, x = 1+2*a) := by
  have pos : ∀ n, (∃ a : Int, Int.ofNat n = 2*a) ∨ (∃ a : Int, Int.ofNat n = 1+2*a) := by
    intro n
    induction n with
    | zero => exact .inl ⟨0,rfl⟩
    | succ n ih =>
      change (∃ a : Int, Int.ofNat n + 1 = 2*a) ∨ (∃ a : Int, Int.ofNat n + 1 = 1+2*a)
      rcases ih with ⟨a,ha⟩ | ⟨a,ha⟩
      · exact .inr ⟨a, by rw [ha,iadd_comm]⟩
      · refine .inl ⟨a+1, ?_⟩
        rw [ha,imul_add,imul_one,iadd_comm 1 (2*a),iadd_assoc]
        rfl
  cases x with
  | ofNat n => exact pos n
  | negSucc n =>
    rcases pos (n+1) with ⟨a,ha⟩ | ⟨a,ha⟩
    · exact .inl ⟨-a, by rw [imul_neg,← ha]; rfl⟩
    · refine .inr ⟨-1 + -a, ?_⟩
      change -Int.ofNat (n+1) = _
      rw [ha,ineg_add,imul_add,imul_neg,← iadd_assoc,imul_neg]
      rfl

theorem square_even (a : Int) : (2*a)*(2*a) = 4*(a*a) := by
  rw [imul_four_swap]
  rfl

theorem square_odd (a : Int) : (1+2*a)*(1+2*a) = 1+4*(a*(a+1)) :=
  poly_eq_of_norm (values [a]) ((1+2*var 0)*(1+2*var 0)) (1+4*(var 0*(var 0+1))) rfl

theorem consecutive_even (a : Int) : ∃ b : Int, a*(a+1) = 2*b := by
  rcases parity a with ⟨q,hq⟩ | ⟨q,hq⟩
  · exact ⟨q*(a+1), by rw [hq,imul_assoc]⟩
  · have e : a+1 = 2*(q+1) := by
      rw [hq,imul_add,imul_one,iadd_comm 1 (2*q),iadd_assoc]
      rfl
    exact ⟨(q+1)*a, by rw [e,imul_comm a,imul_assoc]⟩

theorem square_mod_four (x : Int) :
    (Res 4 (x*x) 0 ∧ ∃ a : Int, x = 2*a) ∨ Res 4 (x*x) 1 := by
  rcases parity x with ⟨a,ha⟩ | ⟨a,ha⟩
  · exact .inl ⟨⟨a*a, by rw [ha,square_even,izero_add]; rfl⟩, a, ha⟩
  · exact .inr ⟨a*(a+1), by rw [ha,square_odd]; rfl⟩

theorem square_mod_eight (x : Int) :
    Res 8 (x*x) 0 ∨ Res 8 (x*x) 1 ∨ Res 8 (x*x) 4 := by
  rcases parity x with ⟨a,ha⟩ | ⟨a,ha⟩
  · rw [ha,square_even]
    rcases parity (a*a) with ⟨b,hb⟩ | ⟨b,hb⟩
    · exact .inl ⟨b, by rw [hb,← imul_assoc,izero_add]; rfl⟩
    · exact .inr (.inr ⟨b, by rw [hb,imul_add,imul_one,← imul_assoc]; rfl⟩)
  · obtain ⟨b,hb⟩ := consecutive_even a
    exact .inr (.inl ⟨b, by rw [ha,square_odd,hb,← imul_assoc]; rfl⟩)

theorem sum_four_cases (x y : Int) :
    Res 4 (x*x+y*y) 0 ∨ Res 4 (x*x+y*y) 1 ∨ Res 4 (x*x+y*y) 2 := by
  rcases square_mod_four x with ⟨hx,_⟩ | hx <;>
    rcases square_mod_four y with ⟨hy,_⟩ | hy
  · exact .inl (hx.add hy)
  · exact .inr (.inl (hx.add hy))
  · exact .inr (.inl (hx.add hy))
  · exact .inr (.inr (hx.add hy))

theorem four_forces_even {x y : Int} (h : Res 4 (x*x+y*y) 0) :
    (∃ a : Int, x = 2*a) ∧ (∃ b : Int, y = 2*b) := by
  rcases square_mod_four x with ⟨hx,ex⟩ | hx <;>
    rcases square_mod_four y with ⟨hy,ey⟩ | hy
  · exact ⟨ex,ey⟩
  · exact False.elim (h.separate (hx.add hy) (by decide) (by decide))
  · exact False.elim (h.separate (hx.add hy) (by decide) (by decide))
  · exact False.elim (h.separate (hx.add hy) (by decide) (by decide))

def TwoSquares (n : Int) : Prop := ∃ x y : Int, x*x + y*y = n

theorem three_obstruction {n : Int} (h : Res 4 n 3) : ¬TwoSquares n := by
  rintro ⟨x,y,e⟩
  rw [← e] at h
  rcases sum_four_cases x y with g | g | g <;>
    exact g.separate h (by decide) (by decide)

theorem sum_squares_mod_four {n : Int} (h : n % 4 = 3) : ¬TwoSquares n := by
  have e : Res 4 n (n % 4) := residue_emod n (by decide)
  rw [h] at e
  exact three_obstruction e

theorem six_obstruction {n : Int} (h : Res 8 n 6) : ¬TwoSquares n := by
  rintro ⟨x,y,e⟩
  rw [← e] at h
  rcases square_mod_eight x with hx | hx | hx <;>
    rcases square_mod_eight y with hy | hy | hy <;>
      exact (hx.add hy).separate h (by decide) (by decide)

theorem sum_squares_mod_eight {n : Int} (h : n % 8 = 6) : ¬TwoSquares n := by
  have e : Res 8 n (n % 8) := residue_emod n (by decide)
  rw [h] at e
  exact six_obstruction e

/-! ## Descent through a common factor of two -/

theorem cancel_four {a b n : Int} (h : (2*a)*(2*a)+(2*b)*(2*b) = 4*n) :
    a*a+b*b = n := by
  rw [square_even,square_even,← imul_add] at h
  exact imul_cancel_ne_zero_af (by decide) h

theorem four_representation (n : Int) : TwoSquares (4*n) ↔ TwoSquares n := by
  constructor
  · rintro ⟨x,y,h⟩
    have r : Res 4 (x*x+y*y) 0 := ⟨n, by rw [izero_add]; exact h⟩
    obtain ⟨⟨a,ha⟩,b,hb⟩ := four_forces_even r
    rw [ha,hb] at h
    exact ⟨a,b,cancel_four h⟩
  · rintro ⟨a,b,h⟩
    exact ⟨2*a,2*b,by rw [square_even,square_even,← imul_add,h]⟩

theorem four_power_representation (k : Nat) (n : Int) :
    TwoSquares (Int.ofNat (4^k)*n) ↔ TwoSquares n := by
  induction k with
  | zero =>
    change TwoSquares (1*n) ↔ _
    rw [ione_mul]
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_comm]
    change TwoSquares (4*Int.ofNat (4^k)*n) ↔ _
    rw [imul_assoc]
    exact (four_representation _).trans ih

theorem square_scale_down {n c : Int} (h : TwoSquares (n*((2*c)*(2*c)))) :
    TwoSquares (n*(c*c)) := by
  rw [square_even,← imul_assoc,imul_comm n 4,imul_assoc] at h
  exact (four_representation _).mp h

theorem odd_square_mod_eight (c : Int) : Res 8 ((1+2*c)*(1+2*c)) 1 := by
  obtain ⟨b,hb⟩ := consecutive_even c
  exact ⟨b, by rw [square_odd,hb,← imul_assoc]; rfl⟩

theorem denominator_descent {n : Int}
    (noOdd : ∀ c : Int, ¬TwoSquares (n*((1+2*c)*(1+2*c)))) (z : Int)
    (rep : TwoSquares (n*(z*z))) : z = 0 := by
  suffices step : ∀ k : Nat, ∀ w : Int, w.natAbs = k → TwoSquares (n*(w*w)) → w = 0 from
    step z.natAbs z rfl rep
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro w size hw
    rcases parity w with ⟨c,hc⟩ | ⟨c,hc⟩
    · rw [hc] at hw size ⊢
      have sz : 2 * c.natAbs = k := (abs_scale 2 c).symm.trans size
      cases Nat.eq_zero_or_pos c.natAbs with
      | inl ez =>
        cases c with
        | ofNat m => rw [show m = 0 from ez]; rfl
        | negSucc m => exact False.elim (Nat.noConfusion (show m+1 = 0 from ez))
      | inr pc =>
        have lt : c.natAbs < k := by
          rw [← sz,Nat.mul_comm,Nat.mul_succ,Nat.mul_one]
          exact Nat.lt_add_of_pos_right pc
        rw [ih c.natAbs lt c rfl (square_scale_down hw),imul_zero]
    · rw [hc] at hw
      exact False.elim (noOdd c hw)

/-- Rational sums of two squares written using a common denominator. -/
def RationalSquares (n : Int) : Prop := ∃ z : Int, z ≠ 0 ∧ TwoSquares (n*(z*z))

theorem rational_three_obstruction {n : Int} (h : Res 4 n 3) : ¬RationalSquares n := by
  rintro ⟨z,hz,rep⟩
  apply hz
  refine denominator_descent (n := n) ?_ z rep
  intro c
  have odd : Res 4 ((1+2*c)*(1+2*c)) 1 := ⟨c*(c+1), square_odd c⟩
  exact three_obstruction (h.mul odd)

theorem rational_six_obstruction {n : Int} (h : Res 8 n 6) : ¬RationalSquares n := by
  rintro ⟨z,hz,rep⟩
  exact hz (denominator_descent (n := n)
    (fun c => six_obstruction (h.mul (odd_square_mod_eight c))) z rep)

theorem zero_norm {x y : Int} (e : x*x+y*y = 0) : x = 0 ∧ y = 0 := by
  have sx : x*x = 0 := by
    have b := iadd_le_iadd_af (ile_refl_af (x*x)) (isq_nonneg_af y)
    rw [iadd_zero,e] at b
    exact ile_antisymm b (isq_nonneg_af x)
  rw [sx,izero_add] at e
  have zero : ∀ a : Int, a*a = 0 → a = 0 := by
    intro a ea
    by_cases h : a = 0
    · exact h
    · exact imul_cancel_ne_zero_af h (ea.trans (imul_zero a).symm)
  exact ⟨zero x sx,zero y e⟩

theorem bruck_ryser_six {x y z : Int} (h : x*x+y*y = 6*(z*z)) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have hz : z = 0 := by
    by_cases nz : z = 0
    · exact nz
    · exact False.elim (rational_six_obstruction (n := 6) ⟨0,rfl⟩ ⟨z,nz,x,y,h⟩)
  rw [hz,imul_zero,imul_zero] at h
  exact ⟨(zero_norm h).1,(zero_norm h).2,hz⟩

theorem six_no_nontrivial (x y z : Int) (nz : (x,y,z) ≠ (0,0,0)) :
    x*x+y*y ≠ 6*z*z := by
  intro e
  rw [imul_assoc] at e
  obtain ⟨rfl,rfl,rfl⟩ := bruck_ryser_six e
  exact nz rfl

/-! ## Composition of quadratic norms -/

theorem brahmagupta_fibonacci (a b c d : Int) :
    (a*a+b*b)*(c*c+d*d) = (a*c-b*d)*(a*c-b*d) + (a*d+b*c)*(a*d+b*c) :=
  poly_eq_of_norm (values [a,b,c,d])
    ((var 0*var 0+var 1*var 1)*(var 2*var 2+var 3*var 3))
    ((var 0*var 2-var 1*var 3)*(var 0*var 2-var 1*var 3) +
     (var 0*var 3+var 1*var 2)*(var 0*var 3+var 1*var 2)) rfl

theorem lagrange_plane (a b c d : Int) :
    (a*a+b*b)*(c*c+d*d) = (a*c+b*d)*(a*c+b*d) + (a*d-b*c)*(a*d-b*c) := by
  have h := brahmagupta_fibonacci a (-b) c d
  rw [ineg_mul,imul_neg,ineg_neg,ineg_mul,Int.sub_eq_add_neg,ineg_neg,ineg_mul] at h
  exact h

theorem product_two_squares {m n : Int} (hm : TwoSquares m) (hn : TwoSquares n) :
    TwoSquares (m*n) := by
  obtain ⟨a,b,rfl⟩ := hm
  obtain ⟨c,d,rfl⟩ := hn
  exact ⟨a*c-b*d,a*d+b*c,(brahmagupta_fibonacci a b c d).symm⟩

theorem rational_product_two_squares {m n : Int}
    (hm : RationalSquares m) (hn : RationalSquares n) : RationalSquares (m*n) := by
  obtain ⟨z,hz,rz⟩ := hm
  obtain ⟨w,hw,rw'⟩ := hn
  refine ⟨z*w,fun h => hw (imul_cancel_ne_zero_af hz (h.trans (imul_zero _).symm)),?_⟩
  rw [imul_four_swap z w,imul_four_swap m n]
  exact product_two_squares rz rw'

def pell (D a b : Int) := a*a-D*(b*b)

theorem pell_composition (D a b c d : Int) :
    pell D a b * pell D c d = pell D (a*c+D*b*d) (a*d+b*c) :=
  poly_eq_of_norm (values [D,a,b,c,d])
    ((var 1*var 1-var 0*(var 2*var 2))*(var 3*var 3-var 0*(var 4*var 4)))
    ((var 1*var 3+var 0*var 2*var 4)*(var 1*var 3+var 0*var 2*var 4) -
     var 0*((var 1*var 4+var 2*var 3)*(var 1*var 4+var 2*var 3))) rfl

theorem pell_conjugate (D a b : Int) : pell D a (-b) = pell D a b := by
  unfold pell
  rw [ineg_mul,imul_neg b b,ineg_neg]

theorem pell_transport {D a b : Int} (u : pell D a b = 1) (x y : Int) :
    pell D (a*x + D*b*y) (a*y + b*x) = pell D x y := by
  rw [← pell_composition,u,ione_mul]

theorem negative_unit_square {D a b : Int} (u : pell D a b = -1) :
    pell D (a*a + D*b*b) (2*(a*b)) = 1 := by
  have h := pell_composition D a b a b
  rw [u,imul_comm b a,← itwo_mul] at h
  exact h.symm

theorem negative_pell_residue {D a b : Int} (h : Res 4 D 3) (u : pell D a b = -1) :
    Res 4 (a*a+b*b) 3 := by
  obtain ⟨k,hk⟩ := h
  change D = 3+4*k at hk
  have e : a*a+b*b = pell D a b + (D+1)*(b*b) :=
    poly_eq_of_norm (values [D,a,b]) (var 1*var 1+var 2*var 2)
      (var 1*var 1-var 0*(var 2*var 2)+(var 0+1)*(var 2*var 2)) rfl
  refine ⟨(1+k)*(b*b)-1,?_⟩
  rw [e,u,hk]
  exact poly_eq_of_norm (values [k,b]) (-1+(3+4*var 0+1)*(var 1*var 1))
    (3+4*((1+var 0)*(var 1*var 1)-1)) rfl

theorem negative_pell_obstruction {D : Int} (h : D % 4 = 3) :
    ¬∃ x y : Int, x*x - D*y*y = -1 := by
  rintro ⟨x,y,e⟩
  have r : Res 4 D (D % 4) := residue_emod D (by decide)
  rw [h] at r
  rw [imul_assoc] at e
  exact three_obstruction (negative_pell_residue r e) ⟨x,y,rfl⟩

/-! ## Finite pairings, transposition and weak duality

Only indices below the indicated bounds contribute. Arrays need no
padding convention and the row and column bounds can differ.
-/

abbrev Vector := Nat → Int
abbrev Matrix := Nat → Vector

def total : Nat → Vector → Int
  | 0, _ => 0
  | n+1, f => total n f + f n

theorem total_ext {n : Nat} {f g : Vector} (h : ∀ i, i < n → f i = g i) :
    total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,total,ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),h n (Nat.lt_succ_self n)]

theorem total_const (n : Nat) (a : Int) : total n (fun _ => a) = Int.ofNat n * a := by
  induction n with
  | zero => exact (izero_mul _).symm
  | succ n ih =>
    change total n (fun _ => a) + a = (Int.ofNat n + 1)*a
    rw [ih,iadd_mul,ione_mul]

theorem total_zero {n : Nat} {f : Vector} (h : ∀ i, i < n → f i = 0) : total n f = 0 := by
  rw [total_ext (g := fun _ => 0) h,total_const,imul_zero]

theorem total_add (n : Nat) (f g : Vector) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,ih,total,total,iadd_four_swap]

theorem total_mul (n : Nat) (a : Int) (f : Vector) :
    total n (fun i => a * f i) = a * total n f := by
  induction n with
  | zero => exact (imul_zero _).symm
  | succ n ih => rw [total,ih,total,imul_add]

theorem total_sub (n : Nat) (f g : Vector) :
    total n (fun i => f i - g i) = total n f - total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,ih,total,total,Int.sub_eq_add_neg,Int.sub_eq_add_neg,Int.sub_eq_add_neg,ineg_add,iadd_four_swap]

theorem total_nonneg {n : Nat} {f : Vector} (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ total n f := by
  induction n with
  | zero => exact ile_refl_af 0
  | succ n ih =>
    exact ile_add_nonneg (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h n (Nat.lt_succ_self n))

theorem total_swap (m n : Nat) (A : Matrix) :
    total m (fun i => total n (A i)) = total n (fun j => total m (fun i => A i j)) := by
  induction m with
  | zero =>
    change 0 = total n (fun _ => 0)
    rw [total_const,imul_zero]
  | succ m ih =>
    change total m (fun i => total n (A i)) + total n (A m) =
      total n (fun j => total m (fun i => A i j) + A m j)
    rw [ih,total_add]

def pair (n : Nat) (x y : Vector) := total n (fun i => x i*y i)
def applyMat (n : Nat) (A : Matrix) (x : Vector) : Vector := fun i => pair n (A i) x
def transpose (A : Matrix) : Matrix := fun j i => A i j

theorem pair_comm (n : Nat) (x y : Vector) : pair n x y = pair n y x :=
  total_ext (fun i _ => imul_comm (x i) (y i))

theorem pair_difference (n : Nat) (x y z : Vector) :
    pair n x (fun i => y i-z i) = pair n x y - pair n x z := by
  unfold pair
  rw [← total_sub]
  exact total_ext (fun i _ => imul_sub (x i) (y i) (z i))

theorem pair_nonneg {n : Nat} {x y : Vector}
    (hx : ∀ i, i < n → 0 ≤ x i) (hy : ∀ i, i < n → 0 ≤ y i) : 0 ≤ pair n x y :=
  total_nonneg (fun i hi => imul_nonneg_af (hx i hi) (hy i hi))

theorem matrix_adjoint (m n : Nat) (A : Matrix) (x y : Vector) :
    pair m y (applyMat n A x) = pair n x (applyMat m (transpose A) y) := by
  calc
    _ = total m (fun i => total n (fun j => y i*(A i j*x j))) :=
      total_ext (fun i _ => (total_mul n (y i) (fun j => A i j*x j)).symm)
    _ = total n (fun j => total m (fun i => y i*(A i j*x j))) :=
      total_swap m n (fun i j => y i*(A i j*x j))
    _ = total n (fun j => total m (fun i => x j*(A i j*y i))) := by
      apply total_ext
      intro j _
      apply total_ext
      intro i _
      rw [imul_comm (y i),imul_comm (x j),imul_assoc,imul_assoc,imul_comm (x j)]
    _ = _ := total_ext (fun j _ => total_mul m (x j) (fun i => A i j*y i))

theorem duality_gap (m n : Nat) (A : Matrix) (b c x y : Vector) :
    pair m y b - pair n x c =
      pair m y (fun i => b i - applyMat n A x i) +
      pair n x (fun j => applyMat m (transpose A) y j - c j) := by
  rw [pair_difference,pair_difference,matrix_adjoint m n A x y]
  exact poly_eq_of_norm (values [pair m y b,pair n x c,pair n x (applyMat m (transpose A) y)])
    (var 0-var 1) (var 0-var 2+(var 2-var 1)) rfl

theorem weak_duality {m n : Nat} {A : Matrix} {b c x y : Vector}
    (hx : ∀ j, j < n → 0 ≤ x j) (hy : ∀ i, i < m → 0 ≤ y i)
    (primal : ∀ i, i < m → applyMat n A x i ≤ b i)
    (dual : ∀ j, j < n → c j ≤ applyMat m (transpose A) y j) :
    pair n x c ≤ pair m y b := by
  apply ile_of_sub_nonneg
  rw [duality_gap m n A]
  exact ile_add_nonneg
    (pair_nonneg hy (fun i hi => isub_nonneg_of_le (primal i hi)))
    (pair_nonneg hx (fun j hj => isub_nonneg_of_le (dual j hj)))

/-- A nonnegative multiplier annihilating every column rules out feasibility
when its pairing with the right hand side is negative. -/
theorem farkas_obstruction {m n : Nat} {A : Matrix} {b y : Vector}
    (hy : ∀ i, i < m → 0 ≤ y i)
    (ann : ∀ j, j < n → applyMat m (transpose A) y j = 0)
    (neg : pair m y b < 0) : ¬∃ x : Vector, ∀ i, i < m → applyMat n A x i ≤ b i := by
  rintro ⟨x,hx⟩
  have pos := pair_nonneg hy (y := fun i => b i - applyMat n A x i)
    (fun i hi => isub_nonneg_of_le (hx i hi))
  have z : pair n x (applyMat m (transpose A) y) = 0 := by
    apply total_zero
    intro j hj
    rw [ann j hj,imul_zero]
  rw [pair_difference,matrix_adjoint,z,Int.sub_eq_add_neg,Int.neg_zero,iadd_zero] at pos
  obtain ⟨q,hq⟩ := (ilt_iff_exists_succ _ _).mp neg
  obtain ⟨r,hr⟩ := (izdiff_le_iff_nonneg _ _).mp pos
  rw [hr,izero_add] at hq
  exact Nat.noConfusion (show 0 = r+q+1 from Int.ofNat.inj hq)

/-! ## Parity of signed orthogonal rows

The indicator counts columns where the three signs agree. Flipping
the sign of any column leaves this count unchanged.
-/

def Signed (n : Nat) (x : Vector) : Prop := ∀ i, i < n → x i = 1 ∨ x i = -1

def Hadamard (n : Nat) (A : Matrix) : Prop :=
  (∀ i, i < n → Signed n (A i)) ∧
  ∀ i j, i < n → j < n → i ≠ j → pair n (A i) (A j) = 0

def same (x y : Int) : Int := if x = y then 1 else 0

theorem signed_norm {n : Nat} {x : Vector} (h : Signed n x) : pair n x x = Int.ofNat n := by
  unfold pair
  rw [total_ext (g := fun _ => 1) (by
    intro i hi
    rcases h i hi with e | e <;> rw [e] <;> rfl),total_const,imul_one]

theorem signed_pair_count {n : Nat} {x y : Vector} (hx : Signed n x) (hy : Signed n y) :
    Int.ofNat n + pair n x y = 2 * total n (fun i => same (x i) (y i)) := by
  have e : total n (fun _ => 1) = Int.ofNat n := by rw [total_const,imul_one]
  unfold pair
  rw [← e,← total_add,← total_mul]
  apply total_ext
  intro i hi
  rcases hx i hi with a | a <;> rcases hy i hi with b | b <;> rw [a,b] <;> rfl

theorem orthogonal_pair_even {n : Nat} {x y : Vector} (hx : Signed n x) (hy : Signed n y)
    (h : pair n x y = 0) : 2 ∣ Int.ofNat n := by
  have p := signed_pair_count hx hy
  rw [h,iadd_zero] at p
  exact ⟨_,p⟩

theorem signed_triple_count {n : Nat} {x y z : Vector}
    (hx : Signed n x) (hy : Signed n y) (hz : Signed n z) :
    Int.ofNat n + pair n x y + pair n y z + pair n z x =
      4 * total n (fun i => same (x i) (y i) * same (y i) (z i)) := by
  have e : total n (fun _ => 1) = Int.ofNat n := by rw [total_const,imul_one]
  unfold pair
  rw [← e,← total_add,← total_add,← total_add,← total_mul]
  apply total_ext
  intro i hi
  rcases hx i hi with a | a <;> rcases hy i hi with b | b <;>
    rcases hz i hi with c | c <;> rw [a,b,c] <;> rfl

theorem three_rows_four_divides {n : Nat} {x y z : Vector}
    (hx : Signed n x) (hy : Signed n y) (hz : Signed n z)
    (xy : pair n x y = 0) (yz : pair n y z = 0) (zx : pair n z x = 0) :
    4 ∣ Int.ofNat n := by
  have p := signed_triple_count hx hy hz
  rw [xy,yz,zx,iadd_zero,iadd_zero,iadd_zero] at p
  exact ⟨_,p⟩

theorem hadamard_four_divides {n : Nat} {A : Matrix} (size : 3 ≤ n) (h : Hadamard n A) :
    4 ∣ n := by
  have i : 0 < n := Nat.lt_of_lt_of_le (by decide) size
  have j : 1 < n := Nat.lt_of_lt_of_le (by decide) size
  obtain ⟨q,hq⟩ := three_rows_four_divides (h.1 0 i) (h.1 1 j) (h.1 2 size)
    (h.2 _ _ i j (by decide)) (h.2 _ _ j size (by decide)) (h.2 _ _ size i (by decide))
  refine ⟨q.natAbs,?_⟩
  exact (congrArg Int.natAbs hq).trans (abs_scale 4 q)

theorem no_hadamard_six : ¬∃ A : Matrix, Hadamard 6 A := by
  rintro ⟨A,h⟩
  obtain ⟨q,hq⟩ := hadamard_four_divides (by decide) h
  have r : Res 4 6 0 := ⟨Int.ofNat q,by rw [izero_add]; exact congrArg Int.ofNat hq⟩
  exact r.separate (s := 2) ⟨1,rfl⟩ (by decide) (by decide)

/-! ## Oriented triangles

For a face (i,j,k), the directed path along i then j has the same
endpoints as k. This local gluing condition suffices even with shared
edges and with arbitrary integer face weights.
-/

abbrev Edges := Nat → Nat × Nat
abbrev Faces := Nat → Nat × Nat × Nat

def Triangle (E : Edges) (i j k : Nat) : Prop :=
  (E i).2 = (E j).1 ∧ (E i).1 = (E k).1 ∧ (E j).2 = (E k).2

def Complex (m n : Nat) (E : Edges) (F : Faces) : Prop :=
  ∀ t, t < m → (F t).1 < n ∧ (F t).2.1 < n ∧ (F t).2.2 < n ∧
    Triangle E (F t).1 (F t).2.1 (F t).2.2

def delta (i : Nat) : Vector := fun j => if i = j then 1 else 0

def gradient (E : Edges) (p : Vector) : Vector := fun i => p (E i).2 - p (E i).1

def incidence (F : Faces) : Matrix := fun t i =>
  delta (F t).1 i + delta (F t).2.1 i - delta (F t).2.2 i

def boundaryTwo (m : Nat) (F : Faces) (q : Vector) : Vector :=
  applyMat m (transpose (incidence F)) q

def boundaryOne (n : Nat) (E : Edges) (w : Vector) : Vector :=
  fun v => pair n (gradient E (delta v)) w

def circulation (i j k : Nat) (w : Vector) := w i + w j - w k

theorem pair_delta {n i : Nat} (hi : i < n) (w : Vector) : pair n (delta i) w = w i := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih =>
    change pair n (delta i) w + (if i = n then (1 : Int) else 0)*w n = w i
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
    | inl eq =>
      rw [eq,ite_eq_left rfl,ione_mul]
      have z : pair n (delta n) w = 0 := by
        apply total_zero
        intro j hj
        unfold delta
        rw [ite_eq_right (Nat.ne_of_gt hj),izero_mul]
      rw [z,izero_add]
    | inr lt =>
      rw [ite_eq_right (Nat.ne_of_lt lt),izero_mul,iadd_zero,ih lt]

theorem pair_sum (n : Nat) (x y z : Vector) :
    pair n x (fun i => y i + z i) = pair n x y + pair n x z := by
  unfold pair
  rw [← total_add]
  exact total_ext (fun i _ => imul_add (x i) (y i) (z i))

theorem incidence_circulation {m n : Nat} {E : Edges} {F : Faces} (h : Complex m n E F)
    (t : Nat) (ht : t < m) (w : Vector) :
    applyMat n (incidence F) w t = circulation (F t).1 (F t).2.1 (F t).2.2 w := by
  obtain ⟨hi,hj,hk,_⟩ := h t ht
  unfold applyMat incidence circulation
  rw [pair_comm,pair_difference,pair_sum,pair_comm n w,pair_comm n w,pair_comm n w,
    pair_delta hi,pair_delta hj,pair_delta hk]

theorem triangle_exact {E : Edges} {i j k : Nat} (h : Triangle E i j k) (p : Vector) :
    circulation i j k (gradient E p) = 0 := by
  obtain ⟨a,b,c⟩ := h
  unfold circulation gradient
  rw [a,b,c]
  exact poly_eq_of_norm (values [p (E j).1,p (E k).1,p (E k).2])
    (var 0-var 1+(var 2-var 0)-(var 2-var 1)) 0 rfl

theorem curl_gradient {m n : Nat} {E : Edges} {F : Faces} (h : Complex m n E F)
    (p : Vector) (t : Nat) (ht : t < m) :
    applyMat n (incidence F) (gradient E p) t = 0 := by
  rw [incidence_circulation h t ht]
  exact triangle_exact (h t ht).2.2.2 p

theorem discrete_stokes (m n : Nat) (F : Faces) (w q : Vector) :
    pair n w (boundaryTwo m F q) = pair m q (applyMat n (incidence F) w) :=
  (matrix_adjoint m n (incidence F) w q).symm

/-- The rotated gradient of a face potential is the signed edge boundary. -/
theorem hodge_orthogonality {m n : Nat} {E : Edges} {F : Faces}
    (h : Complex m n E F) (p q : Vector) :
    pair n (gradient E p) (boundaryTwo m F q) = 0 := by
  rw [discrete_stokes]
  apply total_zero
  intro t ht
  rw [curl_gradient h p t ht,imul_zero]

theorem boundary_boundary {m n : Nat} {E : Edges} {F : Faces}
    (h : Complex m n E F) (q : Vector) (v : Nat) :
    boundaryOne n E (boundaryTwo m F q) v = 0 :=
  hodge_orthogonality h (delta v) q

theorem cycle_obstruction {m n : Nat} {E : Edges} {F : Faces}
    (h : Complex m n E F) {w : Vector} {v : Nat} (bad : boundaryOne n E w v ≠ 0) :
    ¬∃ q : Vector, ∀ i, i < n → w i = boundaryTwo m F q i := by
  rintro ⟨q,hq⟩
  apply bad
  exact Eq.trans (total_ext (fun i hi =>
    congrArg (fun a => gradient E (delta v) i * a) (hq i hi))) (boundary_boundary h q v)

/-! ## Euler–Poincaré from rank and nullity certificates

Here r1 and r2 are boundary ranks, z1 counts independent cycles, and
b0, b1, b2 are the homology dimensions. All counts are natural.
-/

def euler (v e f : Nat) : Int := Int.ofNat v - Int.ofNat e + Int.ofNat f

theorem euler_poincare {v e f b0 b1 b2 r1 r2 z1 : Nat}
    (vertices : v = b0 + r1) (edges : e = r1 + z1) (faces : f = b2 + r2)
    (cycles : z1 = b1 + r2) : euler v e f = euler b0 b1 b2 := by
  rw [vertices,edges,faces,cycles]
  exact poly_eq_of_norm (values [Int.ofNat b0,Int.ofNat b1,Int.ofNat b2,Int.ofNat r1,Int.ofNat r2])
    (var 0+var 3-(var 3+(var 1+var 4))+(var 2+var 4)) (var 0-var 1+var 2) rfl

theorem surface_characteristic {v e f g : Nat} (h : euler v e f = euler 1 (2*g) 1) :
    euler v e f = 2-2*Int.ofNat g := by
  rw [h]
  exact poly_eq_of_norm (values [Int.ofNat g]) (1-2*var 0+1) (2-2*var 0) rfl

theorem triangulated_curvature {v e f : Nat} {degree : Vector}
    (triangles : 3 * f = 2 * e) (ends : total v degree = 2 * Int.ofNat e) :
    total v (fun i => 6 - degree i) = 6 * euler v e f := by
  have cnt : 3*Int.ofNat f = 2*Int.ofNat e := congrArg Int.ofNat triangles
  rw [total_sub,total_const,ends]
  have ident : 6 * euler v e f =
      Int.ofNat v * 6 - 2*Int.ofNat e + 2 * (3*Int.ofNat f - 2*Int.ofNat e) :=
    poly_eq_of_norm (values [Int.ofNat v,Int.ofNat e,Int.ofNat f])
      (6*(var 0-var 1+var 2)) (var 0*6-2*var 1+2*(3*var 2-2*var 1)) rfl
  rw [ident,cnt,isub_self,imul_zero,iadd_zero]

/-! ## Forward differences on the staggered cubic lattice

Each component stores its own staggered samples indexed by the base
cell. A lattice translation advances an index by one whole cell.
-/

abbrev Site := Int × Int × Int
abbrev Scalar := Site → Int
abbrev Shift := Site → Site

def sx : Shift := fun p => (p.1+1,p.2)
def sy : Shift := fun p => (p.1,p.2.1+1,p.2.2)
def sz : Shift := fun p => (p.1,p.2.1,p.2.2+1)
def diff (s : Shift) (f : Scalar) : Scalar := fun p => f (s p) - f p

structure Field where
  x : Scalar
  y : Scalar
  z : Scalar

def grad3 (f : Scalar) : Field := ⟨diff sx f,diff sy f,diff sz f⟩

def curl3 (u : Field) : Field :=
  ⟨fun p => diff sy u.z p - diff sz u.y p,
   fun p => diff sz u.x p - diff sx u.z p,
   fun p => diff sx u.y p - diff sy u.x p⟩

def div3 (u : Field) : Scalar := fun p => diff sx u.x p + diff sy u.y p + diff sz u.z p

def subtractStep (k : Int) (u v : Field) : Field :=
  ⟨fun p => u.x p - k*v.x p,fun p => u.y p - k*v.y p,fun p => u.z p - k*v.z p⟩

theorem difference_linear (s : Shift) (k : Int) (f g : Scalar) (p : Site) :
    diff s (fun q => f q-k*g q) p = diff s f p - k*diff s g p :=
  poly_eq_of_norm (values [f (s p),f p,g (s p),g p,k])
    (var 0-var 4*var 2-(var 1-var 4*var 3)) (var 0-var 1-var 4*(var 2-var 3)) rfl

theorem difference_sub (s : Shift) (f g : Scalar) (p : Site) :
    diff s (fun q => f q-g q) p = diff s f p - diff s g p :=
  poly_eq_of_norm (values [f (s p),f p,g (s p),g p])
    (var 0-var 2-(var 1-var 3)) (var 0-var 1-(var 2-var 3)) rfl

theorem difference_commutes (s t : Shift) (p : Site) (h : t (s p) = s (t p)) (f : Scalar) :
    diff s (diff t f) p = diff t (diff s f) p := by
  unfold diff
  rw [h]
  exact poly_eq_of_norm (values [f (s (t p)),f (s p),f (t p),f p])
    (var 0-var 1-(var 2-var 3)) (var 0-var 2-(var 1-var 3)) rfl

theorem curl3_grad3 (f : Scalar) (p : Site) :
    (curl3 (grad3 f)).x p = 0 ∧ (curl3 (grad3 f)).y p = 0 ∧ (curl3 (grad3 f)).z p = 0 :=
  ⟨isub_eq_zero_iff.mpr (difference_commutes sy sz p rfl f),
   isub_eq_zero_iff.mpr (difference_commutes sz sx p rfl f),
   isub_eq_zero_iff.mpr (difference_commutes sx sy p rfl f)⟩

theorem divergence_curl (u : Field) (p : Site) : div3 (curl3 u) p = 0 := by
  unfold div3 curl3
  rw [difference_sub,difference_sub,difference_sub,
    difference_commutes sx sy p rfl,difference_commutes sy sz p rfl,
    difference_commutes sz sx p rfl]
  exact poly_eq_of_norm
    (values [diff sy (diff sx u.z) p,diff sx (diff sz u.y) p,diff sz (diff sy u.x) p])
    (var 0-var 1+(var 2-var 0)+(var 1-var 2)) 0 rfl

theorem divergence_linear (k : Int) (u v : Field) (p : Site) :
    div3 (subtractStep k u v) p = div3 u p - k*div3 v p := by
  unfold div3 subtractStep
  rw [difference_linear,difference_linear,difference_linear]
  exact poly_eq_of_norm
    (values [diff sx u.x p,diff sy u.y p,diff sz u.z p,diff sx v.x p,diff sy v.y p,diff sz v.z p,k])
    (var 0-var 6*var 3+(var 1-var 6*var 4)+(var 2-var 6*var 5))
    (var 0+var 1+var 2-var 6*(var 3+var 4+var 5)) rfl

def yeeStep (k : Int) (b e : Field) : Field := subtractStep k b (curl3 e)

theorem yee_preserves_divergence (k : Int) (b e : Field) (p : Site) :
    div3 (yeeStep k b e) p = div3 b p := by
  unfold yeeStep
  rw [divergence_linear,divergence_curl,imul_zero,Int.sub_eq_add_neg,Int.neg_zero,iadd_zero]

def yeeEvolution (b : Field) : List (Int × Field) → Field
  | [] => b
  | (k,e)::steps => yeeEvolution (yeeStep k b e) steps

theorem yee_history (steps : List (Int × Field)) (b : Field) (p : Site) :
    div3 (yeeEvolution b steps) p = div3 b p := by
  induction steps generalizing b with
  | nil => rfl
  | cons step steps ih =>
    obtain ⟨k,e⟩ := step
    rw [yeeEvolution,ih,yee_preserves_divergence]

end ExactCert2.Obstruction
