/- SPDX-License-Identifier: Apache-2.0 -/
import SymplecticCore

/-!
# Valuations, balls and Newton lifting

An infinite depth records zero exactly. Finite depths count all the powers of
the base dividing an integer, with no fixed precision cutoff. At depth `k`
the same divisibility relation describes a ball and the input to a Newton step.
-/

open ExactCert
namespace ExactCert.Ultrametric

inductive Depth where
  | fin (k : Nat)
  | top

open Depth

def reaches : Depth → Nat → Prop
  | fin d, k => k ≤ d
  | top, _ => True

instance (d : Depth) (k : Nat) : Decidable (reaches d k) := by
  cases d with
  | fin n => exact Nat.decLe k n
  | top => exact isTrue True.intro

instance : LE Depth := ⟨fun x y => ∀ k, reaches x k → reaches y k⟩
instance : LT Depth := ⟨fun x y => ∃ k, reaches y k ∧ ¬reaches x k⟩

def meet : Depth → Depth → Depth
  | top, y => y
  | x, top => x
  | fin m, fin n => fin (min m n)

theorem shallower {d : Depth} {i j : Nat} (ij : i ≤ j) (dj : reaches d j) :
    reaches d i := by
  cases d with
  | top => exact True.intro
  | fin n => exact Nat.le_trans ij dj

theorem depth_ext {x y : Depth} (h : x ≤ y) (g : y ≤ x) : x = y := by
  cases x with
  | top =>
    cases y with
    | top => rfl
    | fin b => exact False.elim (Nat.lt_irrefl b (h (b+1) True.intro))
  | fin a =>
    cases y with
    | top => exact False.elim (Nat.lt_irrefl a (g (a+1) True.intro))
    | fin b => exact congrArg fin (Nat.le_antisymm (h a (Nat.le_refl a)) (g b (Nat.le_refl b)))

theorem depth_compare (x y : Depth) : x < y ∨ y ≤ x := by
  cases x with
  | top => exact .inr (fun _ _ => True.intro)
  | fin a =>
    cases y with
    | top => exact .inl ⟨a+1, True.intro, Nat.lt_irrefl a⟩
    | fin b =>
      cases Nat.lt_or_ge a b with
      | inl h => exact .inl ⟨a+1, h, Nat.lt_irrefl a⟩
      | inr h => exact .inr (fun _ g => Nat.le_trans g h)

theorem reaches_meet (x y : Depth) (k : Nat) :
    reaches (meet x y) k ↔ reaches x k ∧ reaches y k := by
  cases x with
  | top => exact ⟨fun h => ⟨True.intro, h⟩, fun h => h.2⟩
  | fin a =>
    cases y with
    | top => exact ⟨fun h => ⟨h, True.intro⟩, fun h => h.1⟩
    | fin b =>
      change k ≤ min a b ↔ k ≤ a ∧ k ≤ b
      rw [Nat.min_def]
      by_cases h : a ≤ b
      · rw [ite_eq_left h]
        exact ⟨fun ka => ⟨ka, Nat.le_trans ka h⟩, fun ka => ka.1⟩
      · rw [ite_eq_right h]
        exact ⟨fun kb => ⟨Nat.le_trans kb (Nat.le_of_lt (Nat.lt_of_not_ge h)), kb⟩,
          fun kb => kb.2⟩

/-- If two lower bounds share a strictly larger term, the other terms coincide. -/
theorem depth_rigid {x y z : Depth} (xy : x < y) (lo : meet x y ≤ z)
    (hi : meet z y ≤ x) : z = x := by
  obtain ⟨j, yj, xj⟩ := xy
  apply depth_ext
  · intro k zk
    cases Nat.le_total k j with
    | inl kj => exact hi k ((reaches_meet z y k).mpr ⟨zk, shallower kj yj⟩)
    | inr jk => exact False.elim (xj (hi j ((reaches_meet z y j).mpr ⟨shallower jk zk, yj⟩)))
  · intro k xk
    cases Nat.le_total k j with
    | inl kj => exact lo k ((reaches_meet x y k).mpr ⟨xk, shallower kj yj⟩)
    | inr jk => exact False.elim (xj (shallower jk xk))

structure Geometry (A : Type) where
  d : A → A → Depth
  self : ∀ x, d x x = top
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, meet (d x y) (d y z) ≤ d x z

variable {A : Type}

/-- A non-Archimedean additive valuation on a commutative group. -/
structure Valuation (A : Type) [Add A] [Neg A] [Zero A] where
  v : A → Depth
  assoc : ∀ x y z : A, (x + y) + z = x + (y + z)
  comm : ∀ x y : A, x + y = y + x
  unit : ∀ x : A, x + 0 = x
  cancel : ∀ x : A, x + -x = 0
  double : ∀ x : A, -(-x) = x
  negAdd : ∀ x y : A, -(x + y) = -x + -y
  vanish : v 0 = top
  neg : ∀ x : A, v (-x) = v x
  strong : ∀ x y : A, meet (v x) (v y) ≤ v (x + y)

section Additive
variable [Add A] [Neg A] [Zero A] (V : Valuation A)

theorem strict_add_left {x y : A} (h : V.v x < V.v y) : V.v (x + y) = V.v x := by
  apply depth_rigid h (V.strong x y)
  have hx := V.strong (x + y) (-y)
  rw [V.neg, V.assoc, V.cancel, V.unit] at hx
  exact hx

theorem strict_add_right {x y : A} (h : V.v y < V.v x) : V.v (x + y) = V.v y := by
  rw [V.comm]
  exact strict_add_left V h

theorem strict_add_min {x y : A} (h : V.v x ≠ V.v y) :
    V.v (x + y) = V.v x ∨ V.v (x + y) = V.v y := by
  cases depth_compare (V.v x) (V.v y) with
  | inl hxy => exact .inl (strict_add_left V hxy)
  | inr hyx =>
    cases depth_compare (V.v y) (V.v x) with
    | inl hy => exact .inr (strict_add_right V hy)
    | inr hx => exact False.elim (h (depth_ext hx hyx))

theorem difference_symm (x y : A) : V.v (x + -y) = V.v (y + -x) := by
  rw [← V.neg (x + -y), V.negAdd, V.double, V.comm]

theorem difference_triangle (x y z : A) :
    meet (V.v (x + -y)) (V.v (y + -z)) ≤ V.v (x + -z) := by
  have t := V.strong (x + -y) (y + -z)
  rw [← V.assoc (x + -y), V.assoc x, V.comm (-y), V.cancel, V.unit] at t
  exact t

def geometry : Geometry A where
  d x y := V.v (x + -y)
  self x := by rw [V.cancel, V.vanish]
  symm := difference_symm V
  triangle := difference_triangle V

end Additive

variable (G : Geometry A)

theorem strict_triangle {x y z : A} (h : G.d x y < G.d y z) :
    G.d x z = G.d x y := by
  apply depth_rigid h (G.triangle x y z)
  rw [G.symm y z]
  exact G.triangle x z y

/-- The equal pair has the least depth, hence the greatest distance. -/
theorem isosceles (x y z : A) :
    (G.d x y = G.d y z ∧ G.d x y ≤ G.d x z) ∨
    (G.d x z = G.d x y ∧ G.d x y ≤ G.d y z) ∨
    (G.d x z = G.d y z ∧ G.d y z ≤ G.d x y) := by
  cases depth_compare (G.d x y) (G.d y z) with
  | inl h =>
    refine .inr (.inl ⟨strict_triangle G h, ?_⟩)
    obtain ⟨j, yj, xj⟩ := h
    intro k xk
    cases Nat.le_total k j with
    | inl kj => exact shallower kj yj
    | inr jk => exact False.elim (xj (shallower jk xk))
  | inr hyx =>
    cases depth_compare (G.d y z) (G.d x y) with
    | inl h =>
      refine .inr (.inr ⟨?_, hyx⟩)
      rw [G.symm y z, G.symm x y] at h
      rw [G.symm x z, G.symm y z]
      exact strict_triangle G h
    | inr hxy =>
      refine .inl ⟨depth_ext hxy hyx, ?_⟩
      intro k xk
      exact G.triangle x y z k ((reaches_meet _ _ k).mpr ⟨xk, hxy k xk⟩)

def ball (a : A) (k : Nat) (x : A) : Prop := reaches (G.d a x) k

theorem ball_self (a : A) (k : Nat) : ball G a k a := by
  unfold ball
  rw [G.self]
  exact True.intro

theorem ball_symm {a b : A} {k : Nat} (h : ball G a k b) : ball G b k a := by
  unfold ball
  rw [G.symm]
  exact h

theorem ball_trans {a b c : A} {k : Nat} (ab : ball G a k b) (bc : ball G b k c) :
    ball G a k c := G.triangle a b c k ((reaches_meet _ _ k).mpr ⟨ab, bc⟩)

theorem ball_recenter {a b : A} {k : Nat} (ab : ball G a k b) (x : A) :
    ball G a k x ↔ ball G b k x :=
  ⟨ball_trans G (ball_symm G ab), ball_trans G ab⟩

theorem ball_nested {a b t : A} {i j : Nat} (ij : i ≤ j)
    (at' : ball G a i t) (bt : ball G b j t) :
    ∀ x, ball G b j x → ball G a i x := by
  intro x bx
  exact ball_trans G at' (shallower ij (ball_trans G (ball_symm G bt) bx))

theorem ball_dichotomy (a b : A) (i j : Nat) :
    (∀ x, ball G a i x → ¬ball G b j x) ∨
    (∀ x, ball G a i x → ball G b j x) ∨
    (∀ x, ball G b j x → ball G a i x) := by
  cases Nat.le_total i j with
  | inl ij =>
    by_cases ab : reaches (G.d a b) i
    · exact .inr (.inr (ball_nested G ij ab (ball_self G b j)))
    · exact .inl (fun x ax bx => ab (ball_nested G ij ax bx b (ball_self G b j)))
  | inr ji =>
    by_cases ba : reaches (G.d b a) j
    · exact .inr (.inl (ball_nested G ji ba (ball_self G a i)))
    · exact .inl (fun x ax bx => ba (ball_nested G ji bx ax a (ball_self G a i)))

def Contracts (f : A → A) : Prop := ∀ x y, x ≠ y → G.d x y < G.d (f x) (f y)

theorem fixed_point_unique [DecidableEq A] {f : A → A} (hf : Contracts G f) {x y : A}
    (hx : f x = x) (hy : f y = y) : x = y := by
  by_cases h : x = y
  · exact h
  · obtain ⟨j, h1, h2⟩ := hf x y h
    rw [hx, hy] at h1
    exact False.elim (h2 h1)

/-! ## Euclidean division and Bézout certificates

Lean's natural remainder and gcd both run a bounded recursion. We prove the
invariant directly at each fuel value so it also holds at the initial fuel.
-/

theorem mod_loop (d : Nat) (hd : 0 < d) (fuel x : Nat) (hf : x < fuel) :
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

theorem mod_split (x : Nat) {d : Nat} (hd : 0 < d) :
    ∃ q, x = x % d + d * q := by
  cases x with
  | zero => exact ⟨0, rfl⟩
  | succ n =>
    change ∃ q, n.succ = Nat.mod n.succ d + d * q
    rw [Nat.mod.eq_2]
    by_cases h : d ≤ n.succ
    · rw [ite_eq_left h, Nat.modCore.eq_def, dite_eq_left hd]
      exact mod_loop d hd _ _ (Nat.lt_succ_self _)
    · rw [ite_eq_right h]
      exact ⟨0, rfl⟩

abbrev Args := (_ : Nat) ×' Nat

def size (x : Args) : Nat := PSigma.casesOn x fun m _ => m

def step (x : Args) (next : (y : Args) → size y < size x → Nat) : Nat :=
  PSigma.casesOn (motive := fun t => ((y : Args) → size y < size t → Nat) → Nat) x
    (fun m n f => if h : m = 0 then n else f ⟨n % m, m⟩ (Nat.mod_lt n (Nat.pos_of_ne_zero h))) next

def euclid (fuel m n : Nat) (h : m < fuel) : Nat :=
  WellFounded.Nat.fix.go (motive := fun _ => Nat) size step fuel ⟨m,n⟩ h

theorem euclid_gcd (m n : Nat) :
    Nat.gcd m n = euclid (m + 1) m n (Nat.lt_succ_self m) := by
  have h : m < WellFounded.Nat.eager (m + 1) := by
    rw [WellFounded.Nat.eager_eq]
    exact Nat.lt_succ_self m
  have r : Nat.gcd m n = euclid (WellFounded.Nat.eager (m + 1)) m n h := by with_unfolding_all rfl
  generalize he : WellFounded.Nat.eager (m + 1) = k at h r
  have q : k = m + 1 := he.symm.trans (WellFounded.Nat.eager_eq _)
  cases q
  exact r

theorem euclid_bezout (fuel m n : Nat) (h : m < fuel) :
    ∃ u v : Int, Int.ofNat (euclid fuel m n h) = Int.ofNat m * u + Int.ofNat n * v := by
  induction fuel generalizing m n with
  | zero => exact False.elim (Nat.not_lt_zero m h)
  | succ f ih =>
    cases m with
    | zero =>
      refine ⟨0,1,?_⟩
      change Int.ofNat n = 0 * 0 + Int.ofNat n * 1
      rw [imul_one, izero_mul, izero_add]
    | succ m =>
      have lt := Nat.mod_lt n (Nat.succ_pos m)
      have hf := Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ h)
      obtain ⟨u,v,huv⟩ := ih (n % m.succ) m.succ hf
      obtain ⟨q,hq⟩ := mod_split n (Nat.succ_pos m)
      have hn : Int.ofNat n = Int.ofNat (n % m.succ) + Int.ofNat m.succ * Int.ofNat q :=
        congrArg Int.ofNat hq
      refine ⟨v - Int.ofNat q * u, u, ?_⟩
      change Int.ofNat (euclid f (n % m.succ) m.succ hf) = _
      rw [huv, hn, imul_sub, iadd_mul, isub_eq, ← imul_assoc, iadd_assoc,
        iadd_comm (Int.ofNat (n % m.succ) * u) (Int.ofNat m.succ * Int.ofNat q * u),
        ← iadd_assoc (-(Int.ofNat m.succ * Int.ofNat q * u)), iadd_neg_left, izero_add, iadd_comm]

/-- A certificate for the actual gcd in Init, including a signed first argument. -/
theorem bezout_gcd (z : Int) (p : Nat) :
    ∃ u v : Int, Int.ofNat (Int.gcd z (Int.ofNat p)) = z * u + Int.ofNat p * v := by
  change ∃ u v : Int, Int.ofNat (Nat.gcd z.natAbs p) = z * u + Int.ofNat p * v
  rw [euclid_gcd]
  obtain ⟨u,v,h⟩ := euclid_bezout _ z.natAbs p (Nat.lt_succ_self _)
  cases z with
  | ofNat n => exact ⟨u,v,h⟩
  | negSucc n =>
    refine ⟨-u,v,?_⟩
    rw [h, imul_neg, ← ineg_mul]
    rfl

theorem mod_zero_of_mul {x d n : Nat} (hd : 0 < d) (h : x = d * n) : x % d = 0 := by
  obtain ⟨q,hq⟩ := mod_split x hd
  cases Nat.lt_or_ge q n with
  | inl qn =>
    have l : x < d * (q+1) := by
      have hsmall := Nat.add_lt_add_right (Nat.mod_lt x hd) (d*q)
      rw [← hq, Nat.add_comm d, ← Nat.mul_succ] at hsmall
      exact hsmall
    exact False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul_left d qn) (h ▸ l))
  | inr nq =>
    have ge := Nat.mul_le_mul_left d nq
    rw [← h] at ge
    cases Nat.eq_zero_or_pos (x % d) with
    | inl e => exact e
    | inr pos =>
      have gt : d * q < x % d + d * q := Nat.lt_add_of_pos_left pos
      rw [← hq] at gt
      exact False.elim (Nat.not_lt_of_ge ge gt)

theorem modulus_criterion (x : Int) {d : Nat} (hd : 0 < d) :
    x.natAbs % d = 0 ↔ Int.ofNat d ∣ x := by
  constructor
  · intro h
    obtain ⟨q,hq⟩ := mod_split x.natAbs hd
    rw [h, Nat.zero_add] at hq
    cases x with
    | ofNat n => exact ⟨Int.ofNat q, congrArg Int.ofNat hq⟩
    | negSucc n =>
      refine ⟨-Int.ofNat q, ?_⟩
      rw [imul_neg]
      exact congrArg (fun t => -Int.ofNat t) hq
  · rintro ⟨m, hm⟩
    apply mod_zero_of_mul (n := m.natAbs) hd
    rw [hm]
    cases m with
    | ofNat n => rfl
    | negSucc n =>
      change (-Int.ofNat (d * (n + 1))).natAbs = d * (n + 1)
      rw [Int.natAbs_neg]
      rfl

/-! ## The integer valuation at every precision -/

def modulus (p k : Nat) : Int := Int.ofNat (p ^ k)

theorem modulus_succ (p k : Nat) : modulus p (k+1) = modulus p k * Int.ofNat p := by
  unfold modulus
  rw [Nat.pow_succ]
  rfl

theorem modulus_add (p i j : Nat) : modulus p (i+j) = modulus p i * modulus p j := by
  induction j with
  | zero => exact (imul_one (modulus p i)).symm
  | succ n ih => rw [← Nat.add_assoc, modulus_succ, ih, modulus_succ, imul_assoc]

theorem modulus_weaken {p i j : Nat} {x : Int} (ij : i ≤ j) (h : modulus p j ∣ x) :
    modulus p i ∣ x := by
  obtain ⟨k,hk⟩ := nat_exists_add_of_le ij
  obtain ⟨q,hq⟩ := h
  rw [← hk, modulus_add, imul_assoc] at hq
  exact ⟨modulus p k * q,hq⟩

theorem power_growth {p : Nat} (hp : 1 < p) (k : Nat) : k < p ^ k := by
  induction k with
  | zero => exact Nat.lt_succ_self 0
  | succ n ih =>
    have pos := Nat.lt_of_le_of_lt (Nat.zero_le n) ih
    have incr : p ^ n < p ^ n * 2 := by
      rw [Nat.mul_succ, Nat.mul_one]
      exact Nat.lt_add_of_pos_right pos
    rw [Nat.pow_succ]
    exact Nat.lt_of_le_of_lt ih (Nat.lt_of_lt_of_le incr (Nat.mul_le_mul_left _ hp))

theorem power_positive {p : Nat} (hp : 1 < p) (k : Nat) : 0 < p ^ k :=
  Nat.lt_of_le_of_lt (Nat.zero_le k) (power_growth hp k)

theorem order_bound {p k : Nat} {x : Int} (hp : 1 < p) (hx : x ≠ 0)
    (h : modulus p k ∣ x) : k < x.natAbs := by
  have hm := (modulus_criterion x (power_positive hp k)).mpr h
  obtain ⟨q,hq⟩ := mod_split x.natAbs (power_positive hp k)
  rw [hm, Nat.zero_add] at hq
  cases Nat.eq_zero_or_pos q with
  | inl q0 =>
    rw [q0, Nat.mul_zero] at hq
    cases x with
    | ofNat n => exact False.elim (hx (congrArg Int.ofNat hq))
    | negSucc n => exact False.elim (Nat.noConfusion hq)
  | inr qpos =>
    rw [hq]
    exact Nat.lt_of_lt_of_le (power_growth hp k) (Nat.le_mul_of_pos_right _ qpos)

def searchOrder (p : Nat) (x : Int) : Nat → Nat
  | 0 => 0
  | n+1 => if x.natAbs % (p ^ (n+1)) = 0 then n+1 else searchOrder p x n

theorem order_spec {p : Nat} (hp : 1 < p) (x : Int) (n k : Nat) :
    k ≤ searchOrder p x n ↔ k ≤ n ∧ modulus p k ∣ x := by
  induction n with
  | zero =>
    constructor
    · intro h
      change k ≤ 0 at h
      rw [Nat.eq_zero_of_le_zero h]
      exact ⟨Nat.le_refl _, x, (ione_mul x).symm⟩
    · exact fun h => h.1
  | succ n ih =>
    rw [searchOrder]
    by_cases h : x.natAbs % (p ^ (n+1)) = 0
    · rw [ite_eq_left h]
      have hd : modulus p (n+1) ∣ x := (modulus_criterion x (power_positive hp _)).mp h
      exact ⟨fun le => ⟨le, modulus_weaken le hd⟩,fun g => g.1⟩
    · rw [ite_eq_right h]
      constructor
      · intro g
        have r := ih.mp g
        exact ⟨Nat.le.step r.1, r.2⟩
      · rintro ⟨kn,hk⟩
        cases Nat.eq_or_lt_of_le kn with
        | inl e =>
          rw [e] at hk
          exact False.elim (h ((modulus_criterion x (power_positive hp _)).mpr hk))
        | inr lt => exact ih.mpr ⟨Nat.le_of_lt_succ lt, hk⟩

/-- The search bound is derived from the input, so no finite value is truncated. -/
def padic (p : Nat) (x : Int) : Depth :=
  if x = 0 then top else fin (searchOrder p x x.natAbs)

theorem padic_level {p : Nat} (hp : 1 < p) (x : Int) (k : Nat) :
    reaches (padic p x) k ↔ modulus p k ∣ x := by
  unfold padic
  by_cases h : x = 0
  · rw [ite_eq_left h, h]
    exact ⟨fun _ => ⟨0, (imul_zero _).symm⟩, fun _ => True.intro⟩
  · rw [ite_eq_right h]
    exact ⟨fun g => ((order_spec hp x x.natAbs k).mp g).2,
      fun g => (order_spec hp x x.natAbs k).mpr ⟨Nat.le_of_lt (order_bound hp h g), g⟩⟩

theorem padic_top (p : Nat) (x : Int) : padic p x = top ↔ x = 0 := by
  unfold padic
  by_cases h : x = 0
  · rw [ite_eq_left h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [ite_eq_right h]
    exact ⟨fun e => Depth.noConfusion e, fun e => False.elim (h e)⟩

theorem padic_neg {p : Nat} (hp : 1 < p) (x : Int) : padic p (-x) = padic p x := by
  apply depth_ext
  · intro k h
    obtain ⟨q,hq⟩ := (padic_level hp _ _).mp h
    apply (padic_level hp _ _).mpr
    refine ⟨-q, ?_⟩
    rw [imul_neg, ← hq, ineg_neg]
  · intro k h
    obtain ⟨q,hq⟩ := (padic_level hp _ _).mp h
    apply (padic_level hp _ _).mpr
    refine ⟨-q, ?_⟩
    rw [imul_neg, ← hq]

theorem padic_strong {p : Nat} (hp : 1 < p) (x y : Int) :
    meet (padic p x) (padic p y) ≤ padic p (x+y) := by
  intro k h
  obtain ⟨hx,hy⟩ := (reaches_meet _ _ _).mp h
  obtain ⟨r,hr⟩ := (padic_level hp _ _).mp hx
  obtain ⟨s,hs⟩ := (padic_level hp _ _).mp hy
  apply (padic_level hp _ _).mpr
  exact ⟨r+s, by rw [hr, hs, imul_add]⟩

def integerValuation (p : Nat) (hp : 1 < p) : Valuation Int where
  v := padic p
  assoc := iadd_assoc
  comm := iadd_comm
  unit := iadd_zero
  cancel := iadd_neg_right
  double := ineg_neg
  negAdd := ineg_add
  vanish := (padic_top p 0).mpr rfl
  neg := padic_neg hp
  strong := padic_strong hp

theorem congruence_ball {p : Nat} (hp : 1 < p) (k : Nat) (x y : Int) :
    ball (geometry (integerValuation p hp)) x k y ↔ modulus p k ∣ x - y :=
  padic_level hp (x - y) k

def depthSum : Depth → Depth → Depth
  | top, _ => top
  | fin _, top => top
  | fin i, fin j => fin (i+j)

/-- The prime condition required for multiplicativity, stated in the integer ring. -/
def PrimeBase (p : Nat) : Prop := 1 < p ∧ ∀ x y : Int,
  Int.ofNat p ∣ x*y → Int.ofNat p ∣ x ∨ Int.ofNat p ∣ y

theorem finite_order {p : Nat} (hp : 1 < p) (x : Int) (n : Nat) :
    padic p x = fin n ↔ (modulus p n ∣ x) ∧ ¬(modulus p (n+1) ∣ x) := by
  constructor
  · intro h
    constructor
    · apply (padic_level hp _ _).mp
      rw [h]
      exact Nat.le_refl n
    · intro g
      have r := (padic_level hp _ _).mpr g
      rw [h] at r
      exact Nat.lt_irrefl n r
  · rintro ⟨h,g⟩
    apply depth_ext
    · intro k hk
      cases Nat.lt_or_ge n k with
      | inl lt => exact False.elim (g ((padic_level hp _ _).mp (shallower lt hk)))
      | inr ge => exact ge
    · intro k hk
      exact shallower hk ((padic_level hp _ _).mpr h)

theorem extract_unit {p n : Nat} {x : Int} (hp : 1 < p) (h : padic p x = fin n) :
    ∃ q, x = modulus p n * q ∧ ¬(Int.ofNat p ∣ q) := by
  obtain ⟨⟨q,hq⟩, nd⟩ := (finite_order hp _ _).mp h
  refine ⟨q, hq, ?_⟩
  rintro ⟨r,hr⟩
  exact nd ⟨r, by rw [hq, hr, modulus_succ, imul_assoc]⟩

theorem unit_order {p : Nat} (hp : 1 < p) (n : Nat) (q : Int) (h : ¬Int.ofNat p ∣ q) :
    padic p (modulus p n * q) = fin n := by
  apply (finite_order hp _ _).mpr
  refine ⟨⟨q,rfl⟩, ?_⟩
  rintro ⟨r,hr⟩
  rw [modulus_succ, imul_assoc] at hr
  have nz : modulus p n ≠ 0 := fun e => Nat.ne_of_gt (power_positive hp n) (Int.ofNat.inj e)
  exact h ⟨r, imul_cancel_ne_zero_af nz hr⟩

theorem padic_mul {p : Nat} (hp : PrimeBase p) (x y : Int) :
    padic p (x * y) = depthSum (padic p x) (padic p y) := by
  cases hx : padic p x with
  | top =>
    rw [(padic_top p x).mp hx, izero_mul]
    exact (padic_top p 0).mpr rfl
  | fin i =>
    cases hy : padic p y with
    | top =>
      rw [(padic_top p y).mp hy, imul_zero]
      exact (padic_top p 0).mpr rfl
    | fin j =>
      obtain ⟨q,hq,nq⟩ := extract_unit hp.1 hx
      obtain ⟨r,hr,nr⟩ := extract_unit hp.1 hy
      rw [hq, hr, imul_four_swap, ← modulus_add]
      apply unit_order hp.1
      intro d
      exact (hp.2 q r d).elim nq nr

theorem parity (x : Int) : 2 ∣ x ∨ ∃ q : Int, x = 1 + 2 * q := by
  have pos : ∀ n, (2 : Int) ∣ Int.ofNat n ∨ ∃ q : Int, Int.ofNat n = 1 + 2 * q := by
    intro n
    induction n with
    | zero => exact .inl ⟨0,rfl⟩
    | succ n ih =>
      change (2 : Int) ∣ Int.ofNat n + 1 ∨ ∃ q : Int, Int.ofNat n + 1 = 1 + 2 * q
      cases ih with
      | inl h =>
        obtain ⟨q,hq⟩ := h
        exact .inr ⟨q, by rw [hq, iadd_comm]⟩
      | inr h =>
        obtain ⟨q,hq⟩ := h
        refine .inl ⟨q + 1, ?_⟩
        rw [hq, imul_add, imul_one, iadd_comm 1 (2*q), iadd_assoc]
        rfl
  cases x with
  | ofNat n => exact pos n
  | negSucc n =>
    cases pos (n+1) with
    | inl h =>
      obtain ⟨q,hq⟩ := h
      refine .inl ⟨-q, ?_⟩
      rw [imul_neg, ← hq]
      rfl
    | inr h =>
      obtain ⟨q,hq⟩ := h
      refine .inr ⟨-1 + -q, ?_⟩
      change -Int.ofNat (n+1) = _
      rw [hq, ineg_add, imul_add, imul_neg, ← iadd_assoc, imul_neg]
      rfl

theorem two_prime : PrimeBase 2 := by
  refine ⟨Nat.lt_succ_self 1, ?_⟩
  intro x y h
  cases parity x with
  | inl e => exact .inl e
  | inr o =>
    cases parity y with
    | inl e => exact .inr e
    | inr t =>
      obtain ⟨a,ha⟩ := o
      obtain ⟨b,hb⟩ := t
      obtain ⟨c,hc⟩ := h
      have bad : (2 : Int) ∣ 1 := by
        refine ⟨c - (b + a * y), ?_⟩
        change x * y = 2 * c at hc
        rw [imul_sub, ← hc, ha, iadd_mul, ione_mul, imul_assoc, imul_add, isub_eq,
          hb, iadd_assoc 1, iadd_assoc 1, iadd_neg_right, iadd_zero]
      have impossible := (modulus_criterion 1 (d := 2) (Nat.succ_pos _)).mpr bad
      exact False.elim (Nat.noConfusion impossible)

/-! ## Hensel lifting to twice the initial precision

A Taylor certificate gives an integer remainder after the constant and linear
terms. Horner evaluation supplies this certificate for every integer polynomial.
-/

def TaylorAt (f : Int → Int) (a d : Int) : Prop :=
  ∀ t : Int, ∃ r : Int, f (a+t) = f a + d*t + t*t*r

def horner : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * horner cs x

def derivative : List Int → Int → Int
  | [], _ => 0
  | _ :: cs, x => horner cs x + x * derivative cs x

theorem horner_step (c a t f d r : Int) :
    c + (a+t) * (f + d*t + t*t*r) =
      (c + a*f) + (f + a*d)*t + t*t*(d + (a+t)*r) := by
  rw [imul_add (a+t), iadd_mul a t (f + d*t), imul_add a, imul_add t,
    imul_comm t f, ← imul_assoc a d, imul_comm d t, ← imul_assoc t t d,
    ← imul_assoc (a+t) (t*t), imul_comm (a+t) (t*t), imul_assoc (t*t),
    iadd_mul f (a*d), imul_add (t*t), iadd_four_swap (a*f) (a*d*t) (f*t) (t*t*d)]
  rw [iadd_assoc, iadd_assoc, iadd_assoc, iadd_assoc, iadd_assoc, iadd_assoc]

theorem horner_taylor (cs : List Int) (a : Int) :
    TaylorAt (horner cs) a (derivative cs a) := by
  induction cs with
  | nil =>
    intro t
    refine ⟨0, ?_⟩
    change 0 = (0 : Int) + 0*t + t*t*0
    rw [izero_mul, imul_zero, iadd_zero, iadd_zero]
  | cons c cs ih =>
    intro t
    obtain ⟨r,hr⟩ := ih t
    refine ⟨derivative cs a + (a+t)*r, ?_⟩
    rw [horner, horner, derivative, hr]
    exact horner_step c a t _ _ _

theorem dvd_add {m x y : Int} (hx : m ∣ x) (hy : m ∣ y) : m ∣ x+y := by
  obtain ⟨r,hr⟩ := hx
  obtain ⟨s,hs⟩ := hy
  exact ⟨r+s, by rw [hr, hs, imul_add]⟩

theorem dvd_neg {m x : Int} (h : m ∣ x) : m ∣ -x := by
  obtain ⟨r,hr⟩ := h
  exact ⟨-r, by rw [hr, imul_neg]⟩

theorem dvd_scale {m x : Int} (h : m ∣ x) (a : Int) : m ∣ a*x := by
  obtain ⟨r,hr⟩ := h
  exact ⟨a*r, by rw [hr, ← imul_assoc, imul_comm a m, imul_assoc]⟩

theorem dvd_product {m n x y : Int} (hx : m ∣ x) (hy : n ∣ y) : m*n ∣ x*y := by
  obtain ⟨r,hr⟩ := hx
  obtain ⟨s,hs⟩ := hy
  exact ⟨r*s, by rw [hr, hs, imul_four_swap]⟩

theorem dvd_drop {m x y : Int} (h : m ∣ x+y) (hy : m ∣ y) : m ∣ x := by
  have g := dvd_add h (dvd_neg hy)
  rw [iadd_assoc, iadd_neg_right, iadd_zero] at g
  exact g

def InverseMod (d u m : Int) : Prop := m ∣ 1 - d*u

theorem bezout_inverse {d : Int} {p : Nat} (h : Int.gcd d (Int.ofNat p) = 1) :
    ∃ u : Int, InverseMod d u (Int.ofNat p) := by
  obtain ⟨u,v,hv⟩ := bezout_gcd d p
  rw [h] at hv
  change 1 = d*u + Int.ofNat p*v at hv
  refine ⟨u,v,?_⟩
  rw [hv, isub_eq, iadd_comm (d*u), iadd_assoc, iadd_neg_right, iadd_zero]

theorem inverse_product {d u v m n : Int} (hu : InverseMod d u m) (hv : InverseMod d v n) :
    InverseMod d (u + (1-d*u)*v) (m*n) := by
  have h := dvd_product hu hv
  unfold InverseMod
  rw [imul_add d u, ← imul_assoc d (1-d*u), imul_comm d (1-d*u),
    imul_assoc (1-d*u), isub_eq 1 (d*u + _), ineg_add, ← iadd_assoc]
  rw [imul_sub (1-d*u), imul_one] at h
  exact h

theorem inverse_power {d : Int} {p : Nat} (h : Int.gcd d (Int.ofNat p) = 1) (k : Nat) :
    ∃ u : Int, InverseMod d u (modulus p k) := by
  obtain ⟨v,hv⟩ := bezout_inverse h
  induction k with
  | zero => exact ⟨0, 1 - d*0, (ione_mul _).symm⟩
  | succ k ih =>
    obtain ⟨u,hu⟩ := ih
    rw [modulus_succ]
    exact ⟨_,inverse_product hu hv⟩

theorem linear_lift_iff {m a d t : Int} {f : Int → Int}
    (ht : TaylorAt f a d) (h : m ∣ t) :
    m*m ∣ f (a+t) ↔ m*m ∣ (f a + d*t) := by
  obtain ⟨r,hr⟩ := ht t
  rw [hr]
  have rem : m*m ∣ t*t*r := by
    rw [imul_comm (t*t)]
    exact dvd_scale (dvd_product h h) r
  exact ⟨fun g => dvd_drop g rem, fun g => dvd_add g rem⟩

def newton (f : Int → Int) (a u : Int) := a - u*f a

def Lift (f : Int → Int) (a m y : Int) : Prop := m ∣ y-a ∧ m*m ∣ f y

theorem newton_lift {m a d u : Int} {f : Int → Int}
    (ht : TaylorAt f a d) (root : m ∣ f a) (inv : InverseMod d u m) :
    Lift f a m (newton f a u) := by
  have t := dvd_neg (dvd_scale root u)
  unfold newton
  rw [isub_eq a]
  constructor
  · rw [isub_eq, iadd_comm a, iadd_assoc, iadd_neg_right, iadd_zero]
    exact t
  · apply (linear_lift_iff ht t).mpr
    have r := dvd_product inv root
    rw [isub_mul, ione_mul, imul_assoc d u] at r
    rw [imul_neg]
    exact r

theorem newton_unique {m a d u y : Int} {f : Int → Int}
    (ht : TaylorAt f a d) (inv : InverseMod d u m) (hy : Lift f a m y) :
    m*m ∣ y - newton f a u := by
  obtain ⟨t,rt⟩ := hy
  have r : m*m ∣ f (a+(y-a)) := by
    rw [isub_eq, iadd_comm y, ← iadd_assoc, iadd_neg_right, izero_add]
    exact rt
  have h := dvd_add (dvd_product inv t) (dvd_scale ((linear_lift_iff ht t).mp r) u)
  rw [isub_mul, ione_mul, imul_add, ← imul_assoc u d, imul_comm u d,
    isub_eq (y-a), iadd_four_swap, iadd_neg_left, iadd_zero] at h
  unfold newton
  rw [isub_eq y, isub_eq a, ineg_add, ineg_neg, ← iadd_assoc]
  exact h

theorem lift_congruent {m a d x y : Int} {f : Int → Int}
    (ht : TaylorAt f a d) (hx : Lift f a m x) (h : m*m ∣ y-x) :
    Lift f a m y := by
  obtain ⟨xm,xr⟩ := hx
  have r : m*m ∣ f (a+(x-a)) := by
    rw [isub_eq, iadd_comm x, ← iadd_assoc, iadd_neg_right, izero_add]
    exact xr
  have split : y-x + (x-a) = y-a := by
    rw [isub_eq y x, isub_eq x a, iadd_assoc, ← iadd_assoc (-x), iadd_neg_left, izero_add]
    rfl
  have weak : m ∣ y-x := by
    obtain ⟨q,hq⟩ := h
    exact ⟨m*q, by rw [hq, imul_assoc]⟩
  have ym := dvd_add weak xm
  rw [split] at ym
  refine ⟨ym,?_⟩
  have ry := dvd_add ((linear_lift_iff ht xm).mp r) (dvd_scale h d)
  rw [iadd_assoc, ← imul_add, iadd_comm (x-a), split] at ry
  have fy := (linear_lift_iff ht ym).mpr ry
  rw [isub_eq, iadd_comm y, ← iadd_assoc, iadd_neg_right, izero_add] at fy
  exact fy

theorem modulus_double (p k : Nat) : modulus p (2*k) = modulus p k * modulus p k := by
  rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_one, modulus_add]

/-- A root at depth `k` determines one entire residue class at depth `2*k`.
The derivative need only be coprime to the base, even for composite bases. -/
theorem hensel_newton {p k : Nat} {a d : Int} {f : Int → Int}
    (ht : TaylorAt f a d) (root : modulus p k ∣ f a)
    (coprime : Int.gcd d (Int.ofNat p) = 1) :
    ∃ u, InverseMod d u (modulus p k) ∧
      (modulus p k ∣ newton f a u - a) ∧ (modulus p (2*k) ∣ f (newton f a u)) ∧
      ∀ y, ((modulus p k ∣ y-a) ∧ (modulus p (2*k) ∣ f y)) ↔
        modulus p (2*k) ∣ y - newton f a u := by
  obtain ⟨u,hu⟩ := inverse_power coprime k
  have hn := newton_lift ht root hu
  rw [modulus_double]
  exact ⟨u,hu,hn.1,hn.2,fun _ => ⟨newton_unique ht hu, lift_congruent ht hn⟩⟩

/-- For arbitrary lists of coefficients (constant term first), no Taylor
hypothesis is needed. The modulus is literally the natural power cast to Int. -/
theorem polynomial_hensel (cs : List Int) (p k : Nat) (a : Int)
    (root : Int.ofNat (p ^ k) ∣ horner cs a)
    (coprime : Int.gcd (derivative cs a) (Int.ofNat p) = 1) :
    ∃ u, InverseMod (derivative cs a) u (Int.ofNat (p ^ k)) ∧
      (Int.ofNat (p ^ k) ∣ newton (horner cs) a u - a) ∧
      (Int.ofNat (p ^ (2*k)) ∣ horner cs (newton (horner cs) a u)) ∧
      ∀ y, ((Int.ofNat (p ^ k) ∣ y-a) ∧ (Int.ofNat (p ^ (2*k)) ∣ horner cs y)) ↔
        Int.ofNat (p ^ (2*k)) ∣ y - newton (horner cs) a u :=
  hensel_newton (p := p) (k := k) (horner_taylor cs a) root coprime

/-- The square roots of two in the ball of 3 modulo 7 lift to 10 modulo 49. -/
theorem square_root_two_lift (y : Int) :
    ((7 : Int) ∣ y-3) ∧ (49 : Int) ∣ y*y-2 ↔ (49 : Int) ∣ y-10 := by
  let f := fun x : Int => x*x-2
  have ht : TaylorAt f 3 6 := by
    intro t
    refine ⟨1, ?_⟩
    change (3+t)*(3+t)-2 = (3*3-2) + 6*t + t*t*1
    rw [iadd_mul, imul_add, imul_add, imul_comm t 3, imul_one,
      iadd_assoc, ← iadd_assoc (3*t), ← iadd_mul 3 3, isub_eq, isub_eq,
      iadd_assoc, iadd_comm ((3+3)*t + t*t), ← iadd_assoc, ← iadd_assoc]
    rfl
  have inv : InverseMod 6 (-1) 7 := ⟨1, rfl⟩
  have h : (7 : Int) ∣ f 3 := ⟨1, rfl⟩
  have hn := newton_lift ht h inv
  exact ⟨newton_unique ht inv, lift_congruent ht hn⟩

end ExactCert.Ultrametric
