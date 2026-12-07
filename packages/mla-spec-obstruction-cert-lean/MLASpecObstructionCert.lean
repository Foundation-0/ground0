/-!
Pure-Init rational arithmetic kernel for the MLA spec obstruction certificate.
This file intentionally uses only the Lean core prelude.
-/

theorem nat_mul_assoc_clean (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
      rw [Nat.mul_succ, ih, Nat.mul_succ, Nat.mul_add]

theorem nat_mul_left_comm_clean (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← nat_mul_assoc_clean, Nat.mul_comm a b, nat_mul_assoc_clean]

theorem nat_add_mul_clean (n m k : Nat) : (n + m) * k = n * k + m * k := by
  rw [Nat.mul_comm (n + m) k, Nat.mul_add, Nat.mul_comm k n, Nat.mul_comm k m]

theorem nat_add_left_cancel_clean {a b c : Nat} (h : a + b = a + c) : b = c := by
  induction a with
  | zero =>
      rw [Nat.zero_add, Nat.zero_add] at h
      exact h
  | succ a ih =>
      apply ih
      rw [Nat.succ_add, Nat.succ_add] at h
      exact Nat.succ.inj h

theorem nat_add_right_cancel_clean {a b c : Nat} (h : a + c = b + c) : a = b := by
  rw [Nat.add_comm a c, Nat.add_comm b c] at h
  exact nat_add_left_cancel_clean h

structure RatQ where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace RatQ

def diff : Nat → Nat → Int
  | Nat.succ p, Nat.succ n => diff p n
  | p, 0 => Int.ofNat p
  | 0, Nat.succ n => Int.negSucc n

structure Mags where
  pos : Nat
  negMagn : Nat

namespace Mags

def ofInt : Int → Mags
  | Int.ofNat n => ⟨n, 0⟩
  | Int.negSucc n => ⟨0, n + 1⟩

def balance (x y : Mags) : Prop := x.pos + y.negMagn = x.negMagn + y.pos

def add (x y : Mags) : Mags := ⟨x.pos + y.pos, x.negMagn + y.negMagn⟩

def neg (x : Mags) : Mags := ⟨x.negMagn, x.pos⟩

def mul (x y : Mags) : Mags :=
  ⟨x.pos * y.pos + x.negMagn * y.negMagn, x.pos * y.negMagn + x.negMagn * y.pos⟩

def scale (x : Mags) (d : Nat) : Mags := ⟨x.pos * d, x.negMagn * d⟩

def embed (d : Nat) : Mags := ⟨d, 0⟩


theorem balance_refl (x : Mags) : balance x x := Nat.add_comm x.pos x.negMagn

theorem balance_symm {x y : Mags} (h : balance x y) : balance y x := by
  calc
    y.pos + x.negMagn = x.negMagn + y.pos := Nat.add_comm _ _
    _ = x.pos + y.negMagn := h.symm
    _ = y.negMagn + x.pos := Nat.add_comm _ _

theorem balance_trans {x y z : Mags} (hxy : balance x y) (hyz : balance y z) : balance x z := by
  cases x; cases y; cases z
  rename_i xp xn yp yn zp zn
  change xp + zn = xn + zp
  change xp + yn = xn + yp at hxy
  change yp + zn = yn + zp at hyz
  have hs : (xp + zn) + (yn + yp) = (xn + zp) + (yn + yp) := by
    calc
      (xp + zn) + (yn + yp) = (xp + yn) + (yp + zn) := by
        conv => lhs; simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        conv => rhs; simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      _ = (xn + yp) + (yn + zp) := by rw [hxy, hyz]
      _ = (xn + zp) + (yp + yn) := by
        conv => lhs; simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        conv => rhs; simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      _ = (xn + zp) + (yn + yp) := by rw [Nat.add_comm yp yn]
  exact nat_add_right_cancel_clean hs

theorem balance_scale {x y : Mags} (d : Nat) (h : balance x y) : balance (scale x d) (scale y d) := by
  change (x.pos * d) + (y.negMagn * d) = (x.negMagn * d) + (y.pos * d)
  have hd := congrArg (fun t => t * d) h
  rw [nat_add_mul_clean, nat_add_mul_clean] at hd
  exact hd

theorem balance_scale_cancel {x y : Mags} {d : Nat} (hd : 0 < d)
    (h : balance (scale x d) (scale y d)) : balance x y := by
  change (x.pos * d) + (y.negMagn * d) = (x.negMagn * d) + (y.pos * d) at h
  have hfactor : (x.pos + y.negMagn) * d = (x.negMagn + y.pos) * d := by
    rw [nat_add_mul_clean, nat_add_mul_clean]
    exact h
  exact Nat.eq_of_mul_eq_mul_right hd hfactor



theorem balance_add_congr {x x' y y' : Mags} (hx : balance x x') (hy : balance y y') :
    balance (add x y) (add x' y') := by
  cases x; cases x'; cases y; cases y'
  rename_i xp xn x'p x'n yp yn y'p y'n
  change (xp + yp) + (x'n + y'n) = (xn + yn) + (x'p + y'p)
  change xp + x'n = xn + x'p at hx
  change yp + y'n = yn + y'p at hy
  calc
    (xp + yp) + (x'n + y'n) = (xp + x'n) + (yp + y'n) := by
      conv => lhs; simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      conv => rhs; simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    _ = (xn + x'p) + (yn + y'p) := by rw [hx, hy]
    _ = (xn + yn) + (x'p + y'p) := by
      conv => lhs; simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      conv => rhs; simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem balance_neg {x y : Mags} (h : balance x y) : balance (neg x) (neg y) := by
  exact h.symm

theorem mul_eq_scale_add (x y : Mags) :
    mul x y = add (scale x y.pos) (scale (neg x) y.negMagn) := by
  cases x; cases y
  conv => lhs; simp only [mul, add, scale, neg, Nat.add_comm, Nat.add_assoc, Nat.add_left_comm, Nat.mul_comm, nat_mul_assoc_clean, nat_mul_left_comm_clean]
  conv => rhs; simp only [mul, add, scale, neg, Nat.add_comm, Nat.add_assoc, Nat.add_left_comm, Nat.mul_comm, nat_mul_assoc_clean, nat_mul_left_comm_clean]

theorem mul_comm (x y : Mags) : mul x y = mul y x := by
  cases x; cases y
  conv => lhs; simp only [mul, nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm, Nat.mul_add, nat_add_mul_clean, Nat.add_comm, Nat.add_assoc, Nat.add_left_comm]
  conv => rhs; simp only [mul, nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm, Nat.mul_add, nat_add_mul_clean, Nat.add_comm, Nat.add_assoc, Nat.add_left_comm]

theorem balance_mul_right_congr {x y y' : Mags} (hy : balance y y') :
    balance (mul x y) (mul x y') := by
  cases x; cases y; cases y'
  rename_i xp xn yp yn y'p y'n
  change (xp * yp + xn * yn) + (xp * y'n + xn * y'p) =
    (xp * yn + xn * yp) + (xp * y'p + xn * y'n)
  change yp + y'n = yn + y'p at hy
  have hxp : (yp + y'n) * xp = (yn + y'p) * xp := congrArg (fun t => t * xp) hy
  have hxn : (yp + y'n) * xn = (yn + y'p) * xn := congrArg (fun t => t * xn) hy
  rw [nat_add_mul_clean, nat_add_mul_clean] at hxp
  rw [nat_add_mul_clean, nat_add_mul_clean] at hxn
  calc
    (xp * yp + xn * yn) + (xp * y'n + xn * y'p)
        = (yp * xp + y'n * xp) + (yn * xn + y'p * xn) := by
          conv => lhs; simp only [nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm, Nat.mul_add, nat_add_mul_clean, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          conv => rhs; simp only [nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm, Nat.mul_add, nat_add_mul_clean, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    _ = (yn * xp + y'p * xp) + (yp * xn + y'n * xn) := by rw [hxp, hxn]
    _ = (xp * yn + xn * yp) + (xp * y'p + xn * y'n) := by
          conv => lhs; simp only [nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm, Nat.mul_add, nat_add_mul_clean, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          conv => rhs; simp only [nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm, Nat.mul_add, nat_add_mul_clean, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem balance_mul_congr {x x' y y' : Mags} (hx : balance x x') (hy : balance y y') :
    balance (mul x y) (mul x' y') := by
  have h1 := balance_mul_right_congr (x := x) hy
  have h2 := balance_mul_right_congr (x := y') hx
  rw [← mul_comm x y', ← mul_comm x' y'] at h2
  exact balance_trans h1 h2

theorem scale_scale (x : Mags) (d e : Nat) : scale (scale x d) e = scale x (d * e) := by
  conv => lhs; simp only [scale, nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm]
  conv => rhs; simp only [scale, nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm]


theorem mul_scale_scale (x y : Mags) (d e : Nat) :
    mul (scale x d) (scale y e) = scale (mul x y) (d*e) := by
  cases x; cases y
  conv => lhs; simp only [mul, scale, nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm, Nat.mul_add, nat_add_mul_clean, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  conv => rhs; simp only [mul, scale, nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm, Nat.mul_add, nat_add_mul_clean, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

end Mags

def eq (a b : RatQ) : Prop := a.num * Int.ofNat b.den = b.num * Int.ofNat a.den

def numMags (z : Int) : Mags := Mags.ofInt z

def numOfMags (x : Mags) : Int := diff x.pos x.negMagn

def scaledNum (z : Int) (d : Nat) : Mags := Mags.scale (numMags z) d

def addNum (an bn : Mags) (ad bd : Nat) : Mags :=
  Mags.add (Mags.scale an bd) (Mags.scale bn ad)

def mulNum (an bn : Mags) : Mags := Mags.mul an bn

def zero : RatQ := ⟨0, 1, Nat.zero_lt_one⟩

def one : RatQ := ⟨1, 1, Nat.zero_lt_one⟩

def ofNat (n : Nat) : RatQ := ⟨Int.ofNat n, 1, Nat.zero_lt_one⟩

def ofInt (z : Int) : RatQ := ⟨z, 1, Nat.zero_lt_one⟩

def add (a b : RatQ) : RatQ :=
  let n := addNum (numMags a.num) (numMags b.num) a.den b.den
  ⟨numOfMags n, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def mul (a b : RatQ) : RatQ :=
  let n := mulNum (numMags a.num) (numMags b.num)
  ⟨numOfMags n, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : RatQ) : RatQ :=
  let n := Mags.neg (numMags a.num)
  ⟨numOfMags n, a.den, a.den_pos⟩

def sub (a b : RatQ) : RatQ := add a (neg b)

theorem diff_add_cancel (p n k : Nat) : diff (p + k) (n + k) = diff p n := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Nat.add_succ, Nat.add_succ]
      exact ih

theorem diff_eq_of_balance {p1 n1 p2 n2 : Nat}
    (h : p1 + n2 = n1 + p2) : diff p1 n1 = diff p2 n2 := by
  cases Nat.le_total p1 p2 with
  | inl hp =>
      rcases Nat.le.dest hp with ⟨k, hk⟩
      have hp2 : p2 = p1 + k := hk.symm
      have hscale : p1 + n2 = p1 + (n1 + k) := by
        calc
          p1 + n2 = n1 + p2 := h
          _ = n1 + (p1 + k) := by rw [hp2]
          _ = (n1 + p1) + k := by rw [← Nat.add_assoc]
          _ = (p1 + n1) + k := by rw [Nat.add_comm n1 p1]
          _ = p1 + (n1 + k) := by rw [Nat.add_assoc]
      have hn2 : n2 = n1 + k := nat_add_left_cancel_clean hscale
      rw [hp2, hn2, diff_add_cancel]
  | inr hp =>
      rcases Nat.le.dest hp with ⟨k, hk⟩
      have hp1 : p1 = p2 + k := hk.symm
      have hscale : p2 + n1 = p2 + (n2 + k) := by
        calc
          p2 + n1 = n1 + p2 := by rw [Nat.add_comm]
          _ = p1 + n2 := h.symm
          _ = (p2 + k) + n2 := by rw [hp1]
          _ = p2 + (k + n2) := by rw [Nat.add_assoc]
          _ = p2 + (n2 + k) := by rw [Nat.add_comm k n2]
      have hn1 : n1 = n2 + k := nat_add_left_cancel_clean hscale
      rw [hp1, hn1, diff_add_cancel]

theorem negOfNat_eq_diff_zero (k : Nat) (hk : 0 < k) : Int.negOfNat k = diff 0 k := by
  cases k with
  | zero => exact False.elim (Nat.lt_irrefl 0 hk)
  | succ k => rfl

theorem diff_mul_ofNat (p n d : Nat) (hd : 0 < d) :
    diff p n * Int.ofNat d = diff (p * d) (n * d) := by
  induction p generalizing n with
  | zero =>
      cases n with
      | zero =>
          rw [Nat.zero_mul, diff.eq_2 0]
          exact congrArg Int.ofNat (Nat.zero_mul d)
      | succ n =>
          rw [Nat.zero_mul]
          change Int.negOfNat (Nat.succ n * d) = diff 0 (Nat.succ n * d)
          exact negOfNat_eq_diff_zero (Nat.succ n * d) (Nat.mul_pos (Nat.succ_pos n) hd)
  | succ p ih =>
      cases n with
      | zero =>
          rw [Nat.zero_mul, diff.eq_2 ((p + 1) * d)]
          rfl
      | succ n =>
          have e1 : (Nat.succ p) * d = p * d + d := Nat.succ_mul p d
          have e2 : (Nat.succ n) * d = n * d + d := Nat.succ_mul n d
          calc
            diff (Nat.succ p) (Nat.succ n) * Int.ofNat d = diff p n * Int.ofNat d := rfl
            _ = diff (p * d) (n * d) := ih n
            _ = diff (p * d + d) (n * d + d) := (diff_add_cancel (p * d) (n * d) d).symm
            _ = diff ((Nat.succ p) * d) ((Nat.succ n) * d) := by rw [e1, e2]

theorem numOfMags_scale (x : Mags) (d : Nat) (hd : 0 < d) :
    numOfMags x * Int.ofNat d = numOfMags (Mags.scale x d) := by
  exact diff_mul_ofNat x.pos x.negMagn d hd

theorem eq_of_balance {x y : Mags} {dx dy : Nat} (hx : 0 < dx) (hy : 0 < dy)
    (h : Mags.balance (Mags.scale x dy) (Mags.scale y dx)) :
    numOfMags x * Int.ofNat dy = numOfMags y * Int.ofNat dx := by
  rw [numOfMags_scale x dy hy, numOfMags_scale y dx hx]
  exact diff_eq_of_balance h


theorem numOfMags_numMags (z : Int) : numOfMags (numMags z) = z := by
  cases z with
  | ofNat n =>
      change diff (Mags.ofInt (Int.ofNat n)).pos (Mags.ofInt (Int.ofNat n)).negMagn = Int.ofNat n
      rw [Mags.ofInt, diff.eq_2]
  | negSucc n => rfl

def canonMags (p n : Nat) : Mags := Mags.ofInt (diff p n)

theorem balance_canon (p n : Nat) : Mags.balance ⟨p, n⟩ (canonMags p n) := by
  induction p generalizing n with
  | zero =>
      cases n with
      | zero =>
          change Mags.balance ⟨0, 0⟩ (Mags.ofInt (diff 0 0))
          rw [diff.eq_2 0]
          exact Nat.add_comm 0 0
      | succ n =>
          change Mags.balance ⟨0, n + 1⟩ (Mags.ofInt (diff 0 (n + 1)))
          rw [diff.eq_3 n]
          exact Nat.add_comm 0 (n + 1)
  | succ p ih =>
      cases n with
      | zero =>
          change Mags.balance ⟨p + 1, 0⟩ (Mags.ofInt (diff (p + 1) 0))
          rw [diff.eq_2 (p + 1)]
          exact Nat.add_comm (p + 1) 0
      | succ n =>
          change Mags.balance ⟨p + 1, n + 1⟩ (Mags.ofInt (diff (p + 1) (n + 1)))
          rw [diff.eq_1 p n]
          have hb := ih n
          change p + (Mags.ofInt (diff p n)).negMagn = n + (Mags.ofInt (diff p n)).pos at hb
          change (p + 1) + (Mags.ofInt (diff p n)).negMagn = (n + 1) + (Mags.ofInt (diff p n)).pos
          rw [Nat.succ_add, Nat.succ_add]
          exact congrArg Nat.succ hb

theorem balance_of_diff_eq {p1 n1 p2 n2 : Nat}
    (h : diff p1 n1 = diff p2 n2) : p1 + n2 = n1 + p2 := by
  have hx := balance_canon p1 n1
  have hy := balance_canon p2 n2
  have hc : canonMags p1 n1 = canonMags p2 n2 := congrArg Mags.ofInt h
  rw [← hc] at hy
  exact Mags.balance_trans hx (Mags.balance_symm hy)

theorem balance_of_numOfMags_eq {x y : Mags}
    (h : numOfMags x = numOfMags y) : Mags.balance x y := by
  cases x; cases y
  exact balance_of_diff_eq h

theorem balance_of_cross_eq {x y : Mags} {dx dy : Nat} (hx : 0 < dx) (hy : 0 < dy)
    (h : numOfMags x * Int.ofNat dy = numOfMags y * Int.ofNat dx) :
    Mags.balance (Mags.scale x dy) (Mags.scale y dx) := by
  rw [numOfMags_scale x dy hy, numOfMags_scale y dx hx] at h
  exact balance_of_numOfMags_eq h


theorem balance_of_eq {a b : RatQ} (h : eq a b) :
    Mags.balance (Mags.scale (numMags a.num) b.den) (Mags.scale (numMags b.num) a.den) := by
  unfold eq at h
  rw [← numOfMags_numMags a.num, ← numOfMags_numMags b.num] at h
  exact balance_of_cross_eq a.den_pos b.den_pos h

theorem eq_refl (a : RatQ) : eq a a := rfl

theorem eq_symm {a b : RatQ} (h : eq a b) : eq b a := h.symm

theorem eq_trans {a b c : RatQ} (hab : eq a b) (hbc : eq b c) : eq a c := by
  unfold eq
  rw [← numOfMags_numMags a.num, ← numOfMags_numMags c.num]
  apply eq_of_balance a.den_pos c.den_pos
  have hab' := Mags.balance_scale c.den (balance_of_eq hab)
  have hbc' := Mags.balance_scale a.den (balance_of_eq hbc)
  rw [Mags.scale_scale, Mags.scale_scale] at hab'
  rw [Mags.scale_scale, Mags.scale_scale] at hbc'
  rw [Nat.mul_comm c.den a.den] at hbc'
  have hm := Mags.balance_trans hab' hbc'
  rw [Nat.mul_comm b.den c.den, Nat.mul_comm b.den a.den] at hm
  rw [← Mags.scale_scale (numMags a.num) c.den b.den, ← Mags.scale_scale (numMags c.num) a.den b.den] at hm
  exact Mags.balance_scale_cancel b.den_pos hm


theorem eq_of_balance_scaled {a b : RatQ}
    (h : Mags.balance (Mags.scale (numMags a.num) b.den) (Mags.scale (numMags b.num) a.den)) : eq a b := by
  unfold eq
  rw [← numOfMags_numMags a.num, ← numOfMags_numMags b.num]
  exact eq_of_balance a.den_pos b.den_pos h

theorem balance_numOfMags (x : Mags) : Mags.balance x (numMags (numOfMags x)) := by
  change Mags.balance x (canonMags x.pos x.negMagn)
  exact balance_canon x.pos x.negMagn

theorem eq_of_witness_balance {a b : RatQ} {x y : Mags}
    (hx : Mags.balance x (numMags a.num))
    (hy : Mags.balance y (numMags b.num))
    (h : Mags.balance (Mags.scale x b.den) (Mags.scale y a.den)) : eq a b := by
  apply eq_of_balance_scaled
  have hxs := Mags.balance_scale b.den hx
  have hys := Mags.balance_scale a.den hy
  exact Mags.balance_trans (Mags.balance_symm hxs) (Mags.balance_trans h hys)

theorem add_den (a b : RatQ) : (add a b).den = a.den * b.den := rfl

theorem mul_den (a b : RatQ) : (mul a b).den = a.den * b.den := rfl

theorem neg_den (a : RatQ) : (neg a).den = a.den := rfl

theorem sub_den (a b : RatQ) : (sub a b).den = a.den * b.den := rfl

theorem zero_den : zero.den = 1 := rfl

theorem one_den : one.den = 1 := rfl

theorem add_zero (a : RatQ) : eq (add a zero) a := by
  refine eq_of_witness_balance (x := addNum (numMags a.num) (numMags zero.num) a.den zero.den)
    (y := numMags a.num) ?_ ?_ ?_
  · exact balance_numOfMags _
  · exact Mags.balance_refl _
  · rw [add_den, zero_den, Nat.mul_one]
    change Mags.balance (Mags.scale (addNum (numMags a.num) ⟨0, 0⟩ a.den 1) a.den) (Mags.scale (numMags a.num) a.den)
    cases numMags a.num
    conv => lhs; simp only [addNum, Mags.add, Mags.scale, Mags.balance, Nat.mul_one, Nat.one_mul, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero, nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm, Nat.mul_add, nat_add_mul_clean, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    conv => rhs; simp only [addNum, Mags.add, Mags.scale, Mags.balance, Nat.mul_one, Nat.one_mul, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero, nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm, Nat.mul_add, nat_add_mul_clean, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    exact Mags.balance_refl _


theorem balance_addNum_congr {x x' y y' : Mags} {ad bd : Nat}
    (hx : Mags.balance x x') (hy : Mags.balance y y') :
    Mags.balance (addNum x y ad bd) (addNum x' y' ad bd) :=
  Mags.balance_add_congr (Mags.balance_scale bd hx) (Mags.balance_scale ad hy)

theorem balance_mulNum_congr {x x' y y' : Mags}
    (hx : Mags.balance x x') (hy : Mags.balance y y') :
    Mags.balance (mulNum x y) (mulNum x' y') :=
  Mags.balance_mul_congr hx hy

theorem sem_add_spec (a b : RatQ) :
    Mags.balance (addNum (numMags a.num) (numMags b.num) a.den b.den) (numMags (add a b).num) :=
  balance_numOfMags _

theorem sem_mul_spec (a b : RatQ) :
    Mags.balance (mulNum (numMags a.num) (numMags b.num)) (numMags (mul a b).num) :=
  balance_numOfMags _

theorem sem_neg_spec (a : RatQ) :
    Mags.balance (Mags.neg (numMags a.num)) (numMags (neg a).num) :=
  balance_numOfMags _

theorem add_comm (a b : RatQ) : eq (add a b) (add b a) := by
  refine eq_of_witness_balance (x := addNum (numMags a.num) (numMags b.num) a.den b.den)
    (y := addNum (numMags b.num) (numMags a.num) b.den a.den) ?_ ?_ ?_
  · exact sem_add_spec a b
  · exact sem_add_spec b a
  · rw [add_den, add_den]
    cases numMags a.num; cases numMags b.num
    unfold Mags.balance
    conv => lhs; simp only [addNum, Mags.add, Mags.scale, Nat.mul_one, Nat.one_mul, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero, nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm, Nat.mul_add, nat_add_mul_clean, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    conv => rhs; simp only [addNum, Mags.add, Mags.scale, Nat.mul_one, Nat.one_mul, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero, nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm, Nat.mul_add, nat_add_mul_clean, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]


theorem add_assoc (a b c : RatQ) : eq (add (add a b) c) (add a (add b c)) := by
  refine eq_of_witness_balance
    (x := addNum (addNum (numMags a.num) (numMags b.num) a.den b.den) (numMags c.num) (a.den*b.den) c.den)
    (y := addNum (numMags a.num) (addNum (numMags b.num) (numMags c.num) b.den c.den) a.den (b.den*c.den)) ?_ ?_ ?_
  · have hinner := balance_addNum_congr (ad := a.den*b.den) (bd := c.den) (sem_add_spec a b) (Mags.balance_refl (numMags c.num))
    exact Mags.balance_trans hinner (sem_add_spec (add a b) c)
  · have hinner := balance_addNum_congr (ad := a.den) (bd := b.den*c.den) (Mags.balance_refl (numMags a.num)) (sem_add_spec b c)
    exact Mags.balance_trans hinner (sem_add_spec a (add b c))
  · rw [add_den, add_den, add_den, add_den]
    cases numMags a.num; cases numMags b.num; cases numMags c.num
    unfold Mags.balance
    conv => lhs; simp only [addNum, Mags.add, Mags.scale, Nat.mul_one, Nat.one_mul, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero, nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm, Nat.mul_add, nat_add_mul_clean, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    conv => rhs; simp only [addNum, Mags.add, Mags.scale, Nat.mul_one, Nat.one_mul, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero, nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm, Nat.mul_add, nat_add_mul_clean, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem mul_comm (a b : RatQ) : eq (mul a b) (mul b a) := by
  refine eq_of_witness_balance (x := mulNum (numMags a.num) (numMags b.num))
    (y := mulNum (numMags b.num) (numMags a.num)) ?_ ?_ ?_
  · exact sem_mul_spec a b
  · exact sem_mul_spec b a
  · rw [mul_den, mul_den]
    cases numMags a.num; cases numMags b.num
    unfold Mags.balance
    conv => lhs; simp only [mulNum, Mags.mul, Mags.scale, Nat.mul_one, Nat.one_mul, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero, nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm, Nat.mul_add, nat_add_mul_clean, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    conv => rhs; simp only [mulNum, Mags.mul, Mags.scale, Nat.mul_one, Nat.one_mul, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero, nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm, Nat.mul_add, nat_add_mul_clean, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem mul_assoc (a b c : RatQ) : eq (mul (mul a b) c) (mul a (mul b c)) := by
  refine eq_of_witness_balance
    (x := mulNum (mulNum (numMags a.num) (numMags b.num)) (numMags c.num))
    (y := mulNum (numMags a.num) (mulNum (numMags b.num) (numMags c.num))) ?_ ?_ ?_
  · have hinner := balance_mulNum_congr (sem_mul_spec a b) (Mags.balance_refl (numMags c.num))
    exact Mags.balance_trans hinner (sem_mul_spec (mul a b) c)
  · have hinner := balance_mulNum_congr (Mags.balance_refl (numMags a.num)) (sem_mul_spec b c)
    exact Mags.balance_trans hinner (sem_mul_spec a (mul b c))
  · rw [mul_den, mul_den, mul_den, mul_den]
    cases numMags a.num; cases numMags b.num; cases numMags c.num
    unfold Mags.balance
    conv => lhs; simp only [mulNum, Mags.mul, Mags.scale, Nat.mul_one, Nat.one_mul, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero, nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm, Nat.mul_add, nat_add_mul_clean, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    conv => rhs; simp only [mulNum, Mags.mul, Mags.scale, Nat.mul_one, Nat.one_mul, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero, nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm, Nat.mul_add, nat_add_mul_clean, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem mul_one (a : RatQ) : eq (mul a one) a := by
  refine eq_of_witness_balance (x := mulNum (numMags a.num) (numMags one.num)) (y := numMags a.num) ?_ ?_ ?_
  · exact sem_mul_spec a one
  · exact Mags.balance_refl _
  · rw [mul_den, one_den, Nat.mul_one]
    change Mags.balance (Mags.scale (mulNum (numMags a.num) ⟨1,0⟩) a.den) (Mags.scale (numMags a.num) a.den)
    cases numMags a.num
    unfold Mags.balance
    conv => lhs; simp only [mulNum, Mags.mul, Mags.scale, Nat.mul_one, Nat.one_mul, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero, nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm, Nat.mul_add, nat_add_mul_clean, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    conv => rhs; simp only [mulNum, Mags.mul, Mags.scale, Nat.mul_one, Nat.one_mul, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero, nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm, Nat.mul_add, nat_add_mul_clean, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem mul_zero (a : RatQ) : eq (mul a zero) zero := by
  refine eq_of_witness_balance (x := mulNum (numMags a.num) (numMags zero.num)) (y := numMags zero.num) ?_ ?_ ?_
  · exact sem_mul_spec a zero
  · exact Mags.balance_refl _
  · rw [mul_den, zero_den, Nat.mul_one]
    change Mags.balance (Mags.scale (mulNum (numMags a.num) ⟨0,0⟩) 1) (Mags.scale ⟨0,0⟩ a.den)
    cases numMags a.num
    unfold Mags.balance
    conv => lhs; simp only [mulNum, Mags.mul, Mags.scale, Nat.mul_one, Nat.one_mul, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero, nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm, Nat.mul_add, nat_add_mul_clean, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    conv => rhs; simp only [mulNum, Mags.mul, Mags.scale, Nat.mul_one, Nat.one_mul, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero, nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm, Nat.mul_add, nat_add_mul_clean, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem add_neg (a : RatQ) : eq (add a (neg a)) zero := by
  refine eq_of_witness_balance
    (x := addNum (numMags a.num) (Mags.neg (numMags a.num)) a.den a.den)
    (y := numMags zero.num) ?_ ?_ ?_
  · have hneg := balance_addNum_congr (ad := a.den) (bd := a.den) (Mags.balance_refl (numMags a.num)) (sem_neg_spec a)
    exact Mags.balance_trans hneg (sem_add_spec a (neg a))
  · exact Mags.balance_refl _
  · rw [add_den, neg_den, zero_den]
    change Mags.balance (Mags.scale (addNum (numMags a.num) (Mags.neg (numMags a.num)) a.den a.den) 1)
      (Mags.scale ⟨0,0⟩ (a.den*a.den))
    cases numMags a.num
    unfold Mags.balance
    conv => lhs; simp only [addNum, Mags.add, Mags.neg, Mags.scale, Nat.mul_one, Nat.one_mul, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero, nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm, Nat.mul_add, nat_add_mul_clean, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    conv => rhs; simp only [addNum, Mags.add, Mags.neg, Mags.scale, Nat.mul_one, Nat.one_mul, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero, nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm, Nat.mul_add, nat_add_mul_clean, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]


theorem add_congr {a a' b b' : RatQ} (ha : eq a a') (hb : eq b b') :
    eq (add a b) (add a' b') := by
  refine eq_of_witness_balance
    (x := addNum (numMags a.num) (numMags b.num) a.den b.den)
    (y := addNum (numMags a'.num) (numMags b'.num) a'.den b'.den) ?_ ?_ ?_
  · exact sem_add_spec a b
  · exact sem_add_spec a' b'
  · have ha0 := balance_of_eq ha
    have hb0 := balance_of_eq hb
    rw [add_den, add_den]
    cases hA : numMags a.num; cases hA2 : numMags a'.num; cases hB : numMags b.num; cases hB2 : numMags b'.num
    rename_i ap an ap' an' bp bn bp' bn'
    rw [hA, hA2] at ha0; rw [hB, hB2] at hb0
    unfold Mags.balance Mags.scale at ha0 hb0
    unfold Mags.balance
    conv at ha0 => lhs; simp only [nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm, Nat.mul_add, nat_add_mul_clean, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    conv at ha0 => rhs; simp only [nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm, Nat.mul_add, nat_add_mul_clean, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    conv at hb0 => lhs; simp only [nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm, Nat.mul_add, nat_add_mul_clean, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    conv at hb0 => rhs; simp only [nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm, Nat.mul_add, nat_add_mul_clean, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    conv => lhs; simp only [addNum, Mags.add, Mags.scale, nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm, Nat.mul_add, nat_add_mul_clean, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    conv => rhs; simp only [addNum, Mags.add, Mags.scale, nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm, Nat.mul_add, nat_add_mul_clean, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    have ha2 := congrArg (fun t => t * (b.den * b'.den)) ha0
    have hb2 := congrArg (fun t => t * (a.den * a'.den)) hb0
    rw [nat_add_mul_clean, nat_add_mul_clean] at ha2
    rw [nat_add_mul_clean, nat_add_mul_clean] at hb2
    conv at ha2 => lhs; simp only [nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm, Nat.mul_add, nat_add_mul_clean, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    conv at ha2 => rhs; simp only [nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm, Nat.mul_add, nat_add_mul_clean, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    conv at hb2 => lhs; simp only [nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm, Nat.mul_add, nat_add_mul_clean, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    conv at hb2 => rhs; simp only [nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm, Nat.mul_add, nat_add_mul_clean, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    calc
      bn' * (a.den * (a'.den * b.den)) +
          (bp * (a.den * (a'.den * b'.den)) +
            (an' * (a.den * (b.den * b'.den)) + ap * (a'.den * (b.den * b'.den))))
          =
        (bn' * (a.den * (a'.den * b.den)) + bp * (a.den * (a'.den * b'.den))) +
          (an' * (a.den * (b.den * b'.den)) + ap * (a'.den * (b.den * b'.den))) := by
          conv => lhs; simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          conv => rhs; simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      _ =
        (bp' * (a.den * (a'.den * b.den)) + bn * (a.den * (a'.den * b'.den))) +
          (ap' * (a.den * (b.den * b'.den)) + an * (a'.den * (b.den * b'.den))) := by
          rw [hb2, ha2]
      _ =
        bp' * (a.den * (a'.den * b.den)) +
          (bn * (a.den * (a'.den * b'.den)) +
            (ap' * (a.den * (b.den * b'.den)) + an * (a'.den * (b.den * b'.den)))) := by
          conv => lhs; simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]



theorem mul_congr {a a' b b' : RatQ} (ha : eq a a') (hb : eq b b') :
    eq (mul a b) (mul a' b') := by
  refine eq_of_witness_balance
    (x := mulNum (numMags a.num) (numMags b.num))
    (y := mulNum (numMags a'.num) (numMags b'.num)) ?_ ?_ ?_
  · exact sem_mul_spec a b
  · exact sem_mul_spec a' b'
  · have hm := Mags.balance_mul_congr (balance_of_eq ha) (balance_of_eq hb)
    rw [Mags.mul_scale_scale, Mags.mul_scale_scale] at hm
    rw [mul_den, mul_den]
    exact hm

theorem add_sub_cancel (a b : RatQ) : eq (sub (add a b) b) a := by
  refine eq_of_witness_balance
    (x := addNum (addNum (numMags a.num) (numMags b.num) a.den b.den) (Mags.neg (numMags b.num)) (a.den*b.den) b.den)
    (y := numMags a.num) ?_ ?_ ?_
  · have hneg : Mags.balance (Mags.neg (numMags b.num)) (numMags (neg b).num) := sem_neg_spec b
    have houter0 := balance_addNum_congr (ad := a.den*b.den) (bd := b.den) (sem_add_spec a b) hneg
    have houter := Mags.balance_trans houter0 (sem_add_spec (add a b) (neg b))
    change Mags.balance (addNum (addNum (numMags a.num) (numMags b.num) a.den b.den) (Mags.neg (numMags b.num)) (a.den*b.den) b.den)
      (numMags (sub (add a b) b).num)
    exact houter
  · exact Mags.balance_refl _
  · rw [sub_den, add_den]
    cases numMags a.num; cases numMags b.num
    unfold Mags.balance
    conv => lhs; simp only [addNum, Mags.add, Mags.neg, Mags.scale, Nat.mul_one, Nat.one_mul, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero, nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm, Nat.mul_add, nat_add_mul_clean, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    conv => rhs; simp only [addNum, Mags.add, Mags.neg, Mags.scale, Nat.mul_one, Nat.one_mul, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero, nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm, Nat.mul_add, nat_add_mul_clean, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

end RatQ

namespace RatQ

theorem nat_add_le_add_right_cancel_clean {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b := by
  induction c with
  | zero =>
      rw [Nat.add_zero, Nat.add_zero] at h
      exact h
  | succ c ih =>
      rw [Nat.add_succ, Nat.add_succ] at h
      exact ih (Nat.le_of_succ_le_succ h)

theorem nat_add_le_add_left_cancel_clean {a b c : Nat} (h : a + b ≤ a + c) : b ≤ c := by
  rw [Nat.add_comm a b, Nat.add_comm a c] at h
  exact nat_add_le_add_right_cancel_clean h

namespace Mags

def le (x y : Mags) : Prop := x.pos + y.negMagn ≤ x.negMagn + y.pos

theorem le_refl (x : Mags) : le x x := Nat.le_of_eq (Nat.add_comm x.pos x.negMagn)

theorem le_antisymm {x y : Mags} (hxy : le x y) (hyx : le y x) : balance x y := by
  cases x; cases y
  rename_i xp xn yp yn
  change xp + yn ≤ xn + yp at hxy
  change yp + xn ≤ yn + xp at hyx
  have hyx' : xn + yp ≤ xp + yn := by
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hyx
  exact Nat.le_antisymm hxy hyx'

theorem le_total (x y : Mags) : le x y ∨ le y x := by
  cases x; cases y
  rename_i xp xn yp yn
  change xp + yn ≤ xn + yp ∨ yp + xn ≤ yn + xp
  cases Nat.le_total (xp + yn) (xn + yp) with
  | inl h => exact Or.inl h
  | inr h =>
      exact Or.inr (by
        simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h)

theorem le_trans {x y z : Mags} (hxy : le x y) (hyz : le y z) : le x z := by
  cases x; cases y; cases z
  rename_i xp xn yp yn zp zn
  change xp + yn ≤ xn + yp at hxy
  change yp + zn ≤ yn + zp at hyz
  change xp + zn ≤ xn + zp
  have hsum := Nat.add_le_add hxy hyz
  have hnorm : (xp + zn) + (yn + yp) ≤ (xn + zp) + (yn + yp) := by
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hsum
  exact nat_add_le_add_right_cancel_clean hnorm

theorem le_scale {x y : Mags} (d : Nat) (h : le x y) : le (scale x d) (scale y d) := by
  cases x; cases y
  rename_i xp xn yp yn
  change xp + yn ≤ xn + yp at h
  change xp * d + yn * d ≤ xn * d + yp * d
  have hm := Nat.mul_le_mul_right d h
  rw [nat_add_mul_clean, nat_add_mul_clean] at hm
  exact hm

theorem le_scale_cancel {x y : Mags} {d : Nat} (hd : 0 < d)
    (h : le (scale x d) (scale y d)) : le x y := by
  cases x; cases y
  rename_i xp xn yp yn
  change xp * d + yn * d ≤ xn * d + yp * d at h
  change xp + yn ≤ xn + yp
  have hfactor : (xp + yn) * d ≤ (xn + yp) * d := by
    rw [nat_add_mul_clean, nat_add_mul_clean]
    exact h
  exact Nat.le_of_mul_le_mul_right hfactor hd

theorem le_add_congr {x x' y y' : Mags} (hx : le x x') (hy : le y y') :
    le (add x y) (add x' y') := by
  cases x; cases x'; cases y; cases y'
  rename_i xp xn x'p x'n yp yn y'p y'n
  change xp + x'n ≤ xn + x'p at hx
  change yp + y'n ≤ yn + y'p at hy
  change (xp + yp) + (x'n + y'n) ≤ (xn + yn) + (x'p + y'p)
  have hsum := Nat.add_le_add hx hy
  simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hsum

theorem le_neg {x y : Mags} (h : le x y) : le (neg y) (neg x) := by
  cases x; cases y
  rename_i xp xn yp yn
  change xp + yn ≤ xn + yp at h
  change yn + xp ≤ yp + xn
  simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem le_mul_nonneg_left {x y z : Mags} (hz : z.negMagn = 0) (h : le x y) :
    le (mul z x) (mul z y) := by
  cases x; cases y; cases z
  rename_i xp xn yp yn zp zn
  change xp + yn ≤ xn + yp at h
  change (zp * xp + zn * xn) + (zp * yn + zn * yp) ≤
    (zp * xn + zn * xp) + (zp * yp + zn * yn)
  change zn = 0 at hz
  subst zn
  change (zp * xp + 0 * xn) + (zp * yn + 0 * yp) ≤
    (zp * xn + 0 * xp) + (zp * yp + 0 * yn)
  simp only [Nat.zero_mul, Nat.add_zero]
  have hm := Nat.mul_le_mul_left zp h
  have hm' : zp * (xp + yn) = zp * xp + zp * yn := Nat.mul_add zp xp yn
  have hm2 : zp * (xn + yp) = zp * xn + zp * yp := Nat.mul_add zp xn yp
  rw [hm', hm2] at hm
  exact hm

end Mags

def le (a b : RatQ) : Prop := Mags.le (scaledNum a.num b.den) (scaledNum b.num a.den)

def lt (a b : RatQ) : Prop := ¬ le b a

instance (a b : RatQ) : Decidable (le a b) :=
  inferInstanceAs (Decidable ((scaledNum a.num b.den).pos + (scaledNum b.num a.den).negMagn ≤
    (scaledNum a.num b.den).negMagn + (scaledNum b.num a.den).pos))

instance (a b : RatQ) : Decidable (lt a b) := inferInstanceAs (Decidable (¬ le b a))

def min (a b : RatQ) : RatQ := if le a b then a else b

def max (a b : RatQ) : RatQ := if le a b then b else a

theorem le_refl (a : RatQ) : le a a := Mags.le_refl _

theorem le_of_eq {a b : RatQ} (h : eq a b) : le a b := by
  unfold le
  exact Nat.le_of_eq (balance_of_eq h)

theorem eq_of_le_of_le {a b : RatQ} (hab : le a b) (hba : le b a) : eq a b := by
  apply eq_of_balance_scaled
  exact Mags.le_antisymm hab hba

theorem le_antisymm {a b : RatQ} (hab : le a b) (hba : le b a) : eq a b :=
  eq_of_le_of_le hab hba

theorem le_total (a b : RatQ) : le a b ∨ le b a := Mags.le_total _ _

theorem le_trans {a b c : RatQ} (hab : le a b) (hbc : le b c) : le a c := by
  unfold le at hab hbc ⊢
  unfold scaledNum at hab hbc ⊢
  have hab' := Mags.le_scale c.den hab
  have hbc' := Mags.le_scale a.den hbc
  rw [Mags.scale_scale, Mags.scale_scale] at hab'
  rw [Mags.scale_scale, Mags.scale_scale] at hbc'
  rw [Nat.mul_comm c.den a.den] at hbc'
  have hm := Mags.le_trans hab' hbc'
  rw [Nat.mul_comm b.den c.den, Nat.mul_comm b.den a.den] at hm
  rw [← Mags.scale_scale (numMags a.num) c.den b.den,
      ← Mags.scale_scale (numMags c.num) a.den b.den] at hm
  exact Mags.le_scale_cancel b.den_pos hm

theorem not_lt_self (a : RatQ) : ¬ lt a a := by
  intro h
  exact h (le_refl a)

theorem lt_of_le_not_le {a b : RatQ} (_hab : le a b) (hba : ¬ le b a) : lt a b := hba

theorem le_of_lt {a b : RatQ} (h : lt a b) : le a b := by
  cases RatQ.le_total a b with
  | inl hab => exact hab
  | inr hba => exact False.elim (h hba)

theorem eq_or_lt_of_le {a b : RatQ} (h : le a b) : eq a b ∨ lt a b := by
  cases (inferInstance : Decidable (le b a)) with
  | isTrue hba => exact Or.inl (le_antisymm h hba)
  | isFalse hba => exact Or.inr hba

namespace Mags

theorem add_comm_eq (x y : Mags) : Mags.add x y = Mags.add y x := by
  cases x; cases y
  rename_i xp xn yp yn
  change ({ pos := xp + yp, negMagn := xn + yn } : Mags) = { pos := yp + xp, negMagn := yn + xn }
  rw [Nat.add_comm xp yp, Nat.add_comm xn yn]

theorem add_assoc_eq (x y z : Mags) : Mags.add (Mags.add x y) z = Mags.add x (Mags.add y z) := by
  cases x; cases y; cases z
  rename_i xp xn yp yn zp zn
  change ({ pos := (xp + yp) + zp, negMagn := (xn + yn) + zn } : Mags) =
    { pos := xp + (yp + zp), negMagn := xn + (yn + zn) }
  rw [Nat.add_assoc xp yp zp, Nat.add_assoc xn yn zn]

theorem embed_add (k l : Nat) : Mags.embed (k + l) = Mags.add (Mags.embed k) (Mags.embed l) := rfl

theorem scale_add (x y : Mags) (d : Nat) : Mags.scale (Mags.add x y) d = Mags.add (Mags.scale x d) (Mags.scale y d) := by
  cases x; cases y
  rename_i xp xn yp yn
  change ({ pos := (xp + yp) * d, negMagn := (xn + yn) * d } : Mags) =
    { pos := xp * d + yp * d, negMagn := xn * d + yn * d }
  rw [nat_add_mul_clean xp yp d, nat_add_mul_clean xn yn d]

theorem scale_embed (k d : Nat) : Mags.scale (Mags.embed k) d = Mags.embed (k * d) := by
  change ({ pos := k * d, negMagn := 0 * d } : Mags) = { pos := k * d, negMagn := 0 }
  rw [Nat.zero_mul]

theorem balance_add_cancel_right {x y z : Mags} (h : Mags.balance (Mags.add x z) (Mags.add y z)) : Mags.balance x y := by
  cases x; cases y; cases z
  rename_i xp xn yp yn zp zn
  change (xp + zp) + (yn + zn) = (xn + zn) + (yp + zp) at h
  change xp + yn = xn + yp
  have hnorm : (xp + yn) + (zp + zn) = (xn + yp) + (zp + zn) := by
    conv => lhs; simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    conv => rhs; simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    conv at h => lhs; simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    conv at h => rhs; simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    exact h
  exact nat_add_right_cancel_clean hnorm

theorem le_iff_exists_embed (x y : Mags) : Mags.le x y ↔ ∃ k, Mags.balance (Mags.add x (Mags.embed k)) y := by
  constructor
  · intro h
    cases x; cases y
    rename_i xp xn yp yn
    change xp + yn ≤ xn + yp at h
    rcases Nat.le.dest h with ⟨k, hk⟩
    exists k
    change (xp + k) + yn = xn + yp
    have hrearr : (xp + k) + yn = (xp + yn) + k := by
      conv => lhs; simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      conv => rhs; simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    exact hrearr.trans hk
  · intro h
    rcases h with ⟨k, hk⟩
    cases x; cases y
    rename_i xp xn yp yn
    change (xp + k) + yn = xn + yp at hk
    change xp + yn ≤ xn + yp
    have hrearr : (xp + k) + yn = (xp + yn) + k := by
      conv => lhs; simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      conv => rhs; simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    exact Nat.le.intro (hrearr.symm.trans hk)


theorem scale_addNum (x y : Mags) (ad bd d : Nat) :
    Mags.scale (addNum x y ad bd) d =
      Mags.add (Mags.scale x (bd * d)) (Mags.scale y (ad * d)) := by
  unfold addNum
  rw [Mags.scale_add, Mags.scale_scale, Mags.scale_scale]

theorem le_of_balance_congr {x x' y y' : Mags} (hx : Mags.balance x x') (hy : Mags.balance y y')
    (h : Mags.le x y) : Mags.le x' y' := by
  rcases (Mags.le_iff_exists_embed x y).mp h with ⟨k, hk⟩
  apply (Mags.le_iff_exists_embed x' y').mpr
  exists k
  have hxk : Mags.balance (Mags.add x' (Mags.embed k)) (Mags.add x (Mags.embed k)) :=
    Mags.balance_add_congr (Mags.balance_symm hx) (Mags.balance_refl _)
  exact Mags.balance_trans hxk (Mags.balance_trans hk hy)

theorem add_right_rotate (x z k : Mags) :
    Mags.add (Mags.add x z) k = Mags.add (Mags.add x k) z := by
  rw [Mags.add_assoc_eq, Mags.add_comm_eq z k, ← Mags.add_assoc_eq]

theorem le_add_right_same {x y : Mags} (z : Mags) (h : Mags.le x y) :
    Mags.le (Mags.add x z) (Mags.add y z) :=
  Mags.le_add_congr h (Mags.le_refl z)

theorem le_add_cancel_right {x y z : Mags} (h : Mags.le (Mags.add x z) (Mags.add y z)) :
    Mags.le x y := by
  rcases (Mags.le_iff_exists_embed (Mags.add x z) (Mags.add y z)).mp h with ⟨k, hk⟩
  apply (Mags.le_iff_exists_embed x y).mpr
  exists k
  rw [Mags.add_right_rotate x z (Mags.embed k)] at hk
  exact Mags.balance_add_cancel_right hk

theorem le_add_left_same {x y : Mags} (z : Mags) (h : Mags.le x y) :
    Mags.le (Mags.add z x) (Mags.add z y) := by
  rw [Mags.add_comm_eq z x, Mags.add_comm_eq z y]
  exact Mags.le_add_right_same z h

theorem le_add_cancel_left {x y z : Mags} (h : Mags.le (Mags.add z x) (Mags.add z y)) :
    Mags.le x y := by
  rw [Mags.add_comm_eq z x, Mags.add_comm_eq z y] at h
  exact Mags.le_add_cancel_right h


end Mags

theorem le_of_eq_left {a a' b : RatQ} (ha : eq a a') (h : le a b) : le a' b :=
  le_trans (le_of_eq (eq_symm ha)) h

theorem le_of_eq_right {a b b' : RatQ} (hb : eq b b') (h : le a b) : le a b' :=
  le_trans h (le_of_eq hb)

theorem le_of_eq_of_eq {a a' b b' : RatQ} (ha : eq a a') (hb : eq b b') (h : le a b) : le a' b' :=
  le_of_eq_right hb (le_of_eq_left ha h)

theorem add_le_add_right (a b c : RatQ) (h : le a b) : le (add a c) (add b c) := by
  unfold le at h ⊢
  unfold scaledNum at h ⊢
  have hxsem : Mags.balance
      (Mags.scale (addNum (numMags a.num) (numMags c.num) a.den c.den) (add b c).den)
      (Mags.scale (numMags (add a c).num) (add b c).den) :=
    Mags.balance_scale (add b c).den (sem_add_spec a c)
  have hysem : Mags.balance
      (Mags.scale (addNum (numMags b.num) (numMags c.num) b.den c.den) (add a c).den)
      (Mags.scale (numMags (add b c).num) (add a c).den) :=
    Mags.balance_scale (add a c).den (sem_add_spec b c)
  refine Mags.le_of_balance_congr hxsem hysem ?_
  rw [add_den, add_den, Mags.scale_addNum, Mags.scale_addNum]
  have hbase0 := Mags.le_scale (c.den * c.den) h
  rw [Mags.scale_scale, Mags.scale_scale] at hbase0
  have fA : c.den * (b.den * c.den) = b.den * (c.den * c.den) := by
    conv => lhs; simp only [nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm]
  have fB : c.den * (a.den * c.den) = a.den * (c.den * c.den) := by
    conv => lhs; simp only [nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm]
  have fC : a.den * (b.den * c.den) = b.den * (a.den * c.den) := by
    conv => lhs; simp only [nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm]
    conv => rhs; simp only [nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm]
  rw [← fA, ← fB] at hbase0
  rw [fC]
  exact Mags.le_add_congr hbase0 (Mags.le_refl _)

theorem add_le_add_left (a b c : RatQ) (h : le a b) : le (add c a) (add c b) := by
  have hright := add_le_add_right a b c h
  exact le_of_eq_of_eq (add_comm a c) (add_comm b c) hright

theorem add_le_add {a b c d : RatQ} (hab : le a b) (hcd : le c d) : le (add a c) (add b d) := by
  have h1 := add_le_add_right a b c hab
  have h2 := add_le_add_left c d b hcd
  exact le_trans h1 h2


theorem le_of_add_le_add_right {a b c : RatQ} (h : le (add a c) (add b c)) : le a b := by
  unfold le at h ⊢
  unfold scaledNum at h ⊢
  have hxsem0 : Mags.balance
      (Mags.scale (addNum (numMags a.num) (numMags c.num) a.den c.den) (add b c).den)
      (Mags.scale (numMags (add a c).num) (add b c).den) :=
    Mags.balance_scale (add b c).den (sem_add_spec a c)
  have hysem0 : Mags.balance
      (Mags.scale (addNum (numMags b.num) (numMags c.num) b.den c.den) (add a c).den)
      (Mags.scale (numMags (add b c).num) (add a c).den) :=
    Mags.balance_scale (add a c).den (sem_add_spec b c)
  have hsem := Mags.le_of_balance_congr (Mags.balance_symm hxsem0) (Mags.balance_symm hysem0) h
  rw [add_den, add_den, Mags.scale_addNum, Mags.scale_addNum] at hsem
  have fA : c.den * (b.den * c.den) = b.den * (c.den * c.den) := by
    conv => lhs; simp only [nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm]
  have fB : c.den * (a.den * c.den) = a.den * (c.den * c.den) := by
    conv => lhs; simp only [nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm]
  have fC : a.den * (b.den * c.den) = b.den * (a.den * c.den) := by
    conv => lhs; simp only [nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm]
    conv => rhs; simp only [nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm]
  rw [fC] at hsem
  have hbase0 := Mags.le_add_cancel_right hsem
  rw [fA, fB] at hbase0
  rw [← Mags.scale_scale (numMags a.num) b.den (c.den*c.den),
      ← Mags.scale_scale (numMags b.num) a.den (c.den*c.den)] at hbase0
  exact Mags.le_scale_cancel (Nat.mul_pos c.den_pos c.den_pos) hbase0

theorem le_of_add_le_add_left {a b c : RatQ} (h : le (add c a) (add c b)) : le a b := by
  have hright : le (add a c) (add b c) :=
    le_of_eq_of_eq (eq_symm (add_comm a c)) (eq_symm (add_comm b c)) h
  exact le_of_add_le_add_right hright

theorem neg_add_cancel (a : RatQ) : eq (add (neg a) a) zero :=
  eq_trans (add_comm (neg a) a) (add_neg a)

theorem sub_add_cancel (a b : RatQ) : eq (add (sub b a) a) b := by
  have hassoc := add_assoc b (neg a) a
  have hinner : eq (add (neg a) a) zero := neg_add_cancel a
  have hstep : eq (add b (add (neg a) a)) (add b zero) := add_congr (eq_refl b) hinner
  exact eq_trans hassoc (eq_trans hstep (add_zero b))

theorem sub_nonneg_of_le {a b : RatQ} (h : le a b) : le zero (sub b a) := by
  have hadd := add_le_add_right a b (neg a) h
  exact le_of_eq_left (add_neg a) hadd

theorem le_of_sub_nonneg {a b : RatQ} (h : le zero (sub b a)) : le a b := by
  have hadd := add_le_add_right zero (sub b a) a h
  have hzero : eq (add zero a) a := eq_trans (add_comm zero a) (add_zero a)
  exact le_of_eq_of_eq hzero (sub_add_cancel a b) hadd


theorem numMags_negMagn_eq_zero_of_nonneg {q : RatQ} (h : le zero q) : (numMags q.num).negMagn = 0 := by
  unfold le at h
  unfold scaledNum at h
  cases hq : q.num with
  | ofNat n =>
      rfl
  | negSucc n =>
      rw [hq] at h
      change (0 * q.den) + ((n + 1) * 1) ≤ (0 * q.den) + (0 * 1) at h
      rw [Nat.zero_mul, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero] at h
      exact False.elim (Nat.not_succ_le_zero n h)


theorem mul_le_mul_of_nonneg_left {a b q : RatQ} (hq : le zero q) (h : le a b) :
    le (mul q a) (mul q b) := by
  unfold le at h ⊢
  unfold scaledNum at h ⊢
  have hxsem : Mags.balance
      (Mags.scale (mulNum (numMags q.num) (numMags a.num)) (mul q b).den)
      (Mags.scale (numMags (mul q a).num) (mul q b).den) :=
    Mags.balance_scale (mul q b).den (sem_mul_spec q a)
  have hysem : Mags.balance
      (Mags.scale (mulNum (numMags q.num) (numMags b.num)) (mul q a).den)
      (Mags.scale (numMags (mul q b).num) (mul q a).den) :=
    Mags.balance_scale (mul q a).den (sem_mul_spec q b)
  refine Mags.le_of_balance_congr hxsem hysem ?_
  rw [mul_den, mul_den]
  unfold mulNum
  rw [← Mags.mul_scale_scale (numMags q.num) (numMags a.num) q.den b.den,
      ← Mags.mul_scale_scale (numMags q.num) (numMags b.num) q.den a.den]
  apply Mags.le_mul_nonneg_left _ h
  change (Mags.scale (numMags q.num) q.den).negMagn = 0
  rw [Mags.scale]
  change (numMags q.num).negMagn * q.den = 0
  rw [numMags_negMagn_eq_zero_of_nonneg hq, Nat.zero_mul]

theorem mul_le_mul_of_nonneg_right {a b q : RatQ} (hq : le zero q) (h : le a b) :
    le (mul a q) (mul b q) := by
  have hleft := mul_le_mul_of_nonneg_left hq h
  exact le_of_eq_of_eq (mul_comm q a) (mul_comm q b) hleft

theorem mul_nonneg_of_nonneg_nonneg {a b : RatQ} (ha : le zero a) (hb : le zero b) :
    le zero (mul a b) := by
  have hmul := mul_le_mul_of_nonneg_left ha hb
  exact le_of_eq_left (mul_zero a) hmul


set_option maxHeartbeats 1000000 in
theorem mul_add (a b c : RatQ) : eq (mul a (add b c)) (add (mul a b) (mul a c)) := by
  refine eq_of_witness_balance
    (x := mulNum (numMags a.num) (addNum (numMags b.num) (numMags c.num) b.den c.den))
    (y := addNum (mulNum (numMags a.num) (numMags b.num)) (mulNum (numMags a.num) (numMags c.num)) (a.den*b.den) (a.den*c.den)) ?_ ?_ ?_
  · have hinner := Mags.balance_mul_congr (Mags.balance_refl (numMags a.num)) (sem_add_spec b c)
    exact Mags.balance_trans hinner (sem_mul_spec a (add b c))
  · have hinner := balance_addNum_congr (ad := a.den*b.den) (bd := a.den*c.den) (sem_mul_spec a b) (sem_mul_spec a c)
    exact Mags.balance_trans hinner (sem_add_spec (mul a b) (mul a c))
  · rw [mul_den, add_den, add_den, mul_den, mul_den]
    cases numMags a.num; cases numMags b.num; cases numMags c.num
    unfold Mags.balance
    conv => lhs; simp only [addNum, mulNum, Mags.add, Mags.mul, Mags.scale, Nat.mul_one, Nat.one_mul, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero, nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm, Nat.mul_add, nat_add_mul_clean, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    conv => rhs; simp only [addNum, mulNum, Mags.add, Mags.mul, Mags.scale, Nat.mul_one, Nat.one_mul, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero, nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm, Nat.mul_add, nat_add_mul_clean, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]


def inv (a : RatQ) : RatQ := match a.num with
  | .ofNat 0 => zero
  | .ofNat (n+1) => ⟨.ofNat a.den, n+1, Nat.succ_pos _⟩
  | .negSucc n => ⟨.negOfNat a.den, n+1, Nat.succ_pos _⟩

def div (a b : RatQ) : RatQ := mul a (inv b)

theorem mul_inv_cancel (a : RatQ) (h : a.num ≠ 0) : eq (mul a (inv a)) one := by
  cases a with
  | mk z d hd =>
      cases z with
      | ofNat n =>
          cases n with
          | zero =>
              exact False.elim (h rfl)
          | succ m =>
              refine eq_of_witness_balance
                (x := mulNum (numMags (Int.ofNat (m+1))) (numMags (Int.ofNat d)))
                (y := numMags one.num) ?_ ?_ ?_
              · exact sem_mul_spec ⟨Int.ofNat (m+1), d, hd⟩ (inv ⟨Int.ofNat (m+1), d, hd⟩)
              · exact Mags.balance_refl _
              · rw [mul_den, one_den]
                change Mags.balance (Mags.scale (mulNum ⟨m+1,0⟩ ⟨d,0⟩) 1) (Mags.scale ⟨1,0⟩ (d*(m+1)))
                unfold Mags.balance
                conv => lhs; simp only [mulNum, Mags.mul, Mags.scale, Nat.mul_one, Nat.one_mul, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero, nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm, Nat.mul_add, nat_add_mul_clean, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
                conv => rhs; simp only [mulNum, Mags.mul, Mags.scale, Nat.mul_one, Nat.one_mul, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero, nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm, Nat.mul_add, nat_add_mul_clean, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      | negSucc m =>
          cases d with
          | zero =>
              exact False.elim (Nat.lt_irrefl 0 hd)
          | succ dd =>
              refine eq_of_witness_balance
                (x := mulNum (numMags (Int.negSucc m)) (numMags (Int.negOfNat (dd+1))))
                (y := numMags one.num) ?_ ?_ ?_
              · exact sem_mul_spec ⟨Int.negSucc m, dd+1, hd⟩ (inv ⟨Int.negSucc m, dd+1, hd⟩)
              · exact Mags.balance_refl _
              · rw [mul_den, one_den]
                change Mags.balance (Mags.scale (mulNum ⟨0,m+1⟩ ⟨0,dd+1⟩) 1) (Mags.scale ⟨1,0⟩ ((dd+1)*(m+1)))
                unfold Mags.balance
                conv => lhs; simp only [mulNum, Mags.mul, Mags.scale, Nat.mul_one, Nat.one_mul, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero, nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm, Nat.mul_add, nat_add_mul_clean, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
                conv => rhs; simp only [mulNum, Mags.mul, Mags.scale, Nat.mul_one, Nat.one_mul, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero, nat_mul_assoc_clean, nat_mul_left_comm_clean, Nat.mul_comm, Nat.mul_add, nat_add_mul_clean, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]


theorem eq_of_add_eq_add_right {a b c : RatQ} (h : eq (add a c) (add b c)) : eq a b := by
  have h2 : eq (add (add a c) (neg c)) (add (add b c) (neg c)) := add_congr h (eq_refl (neg c))
  exact eq_trans (eq_trans (eq_symm (add_sub_cancel a c)) h2) (add_sub_cancel b c)

theorem eq_of_add_eq_add_left {a b c : RatQ} (h : eq (add c a) (add c b)) : eq a b := by
  have hright : eq (add a c) (add b c) :=
    eq_trans (add_comm a c) (eq_trans h (add_comm c b))
  exact eq_of_add_eq_add_right hright

theorem sub_nonpos_of_le {a b : RatQ} (h : le a b) : le (sub a b) zero := by
  have hadd := add_le_add_right a b (neg b) h
  exact le_of_eq_right (add_neg b) hadd

theorem min_le_left (a b : RatQ) : le (min a b) a := by
  unfold min
  split
  · exact le_refl a
  · rename_i hna
    cases le_total a b with
    | inl hab => exact False.elim (hna hab)
    | inr hba => exact hba

theorem min_le_right (a b : RatQ) : le (min a b) b := by
  unfold min
  split
  · rename_i hab
    exact hab
  · exact le_refl b

theorem le_max_left (a b : RatQ) : le a (max a b) := by
  unfold max
  split
  · rename_i hab
    exact hab
  · exact le_refl a

theorem le_max_right (a b : RatQ) : le b (max a b) := by
  unfold max
  split
  · exact le_refl b
  · rename_i hna
    cases le_total a b with
    | inl hab => exact False.elim (hna hab)
    | inr hba => exact hba

theorem max_zero_eq_of_nonneg {x : RatQ} (h : le zero x) : eq (max zero x) x := by
  unfold max
  split
  · exact eq_refl x
  · rename_i hn
    exact False.elim (hn h)

theorem max_zero_eq_zero_of_nonpos {x : RatQ} (h : le x zero) : eq (max zero x) zero := by
  unfold max
  split
  · rename_i hz
    exact le_antisymm h hz
  · exact eq_refl zero

theorem min_add_max_sub (a b : RatQ) : eq (add (min a b) (max zero (sub a b))) a := by
  unfold min
  split
  · rename_i hab
    have hz := max_zero_eq_zero_of_nonpos (sub_nonpos_of_le hab)
    have hsum := add_congr (eq_refl a) hz
    exact eq_trans hsum (add_zero a)
  · rename_i hna
    have hba : le b a := by
      cases le_total a b with
      | inl hab => exact False.elim (hna hab)
      | inr hba => exact hba
    have hx := max_zero_eq_of_nonneg (sub_nonneg_of_le hba)
    have hsum := add_congr (eq_refl b) hx
    have hcancel : eq (add b (sub a b)) a :=
      eq_trans (add_comm b (sub a b)) (sub_add_cancel b a)
    exact eq_trans hsum hcancel


theorem eq_zero_of_num_zero {a : RatQ} (h : a.num = 0) : eq a zero := by
  apply eq_of_balance_scaled
  rw [h]
  change Mags.balance (Mags.scale ⟨0,0⟩ 1) (Mags.scale ⟨0,0⟩ a.den)
  change 0 * 1 + 0 * a.den = 0 * 1 + 0 * a.den
  rfl

theorem num_ne_zero_of_pos {a : RatQ} (h : lt zero a) : a.num ≠ 0 := by
  intro hz
  have heq := eq_zero_of_num_zero hz
  have hle : le a zero := le_of_eq heq
  exact h hle

theorem mul_div_cancel (a b : RatQ) (hb : b.num ≠ 0) : eq (mul (div a b) b) a := by
  unfold div
  have hassoc := mul_assoc a (inv b) b
  have hcomm : eq (mul (inv b) b) one := eq_trans (mul_comm (inv b) b) (mul_inv_cancel b hb)
  have hstep : eq (mul a (mul (inv b) b)) (mul a one) := mul_congr (eq_refl a) hcomm
  exact eq_trans hassoc (eq_trans hstep (mul_one a))


end RatQ

namespace MLASpec

open RatQ

def finSum : (n : Nat) → (Fin n → RatQ) → RatQ
  | 0, _ => RatQ.zero
  | n+1, f => RatQ.add (finSum n (fun i => f i.castSucc)) (f (Fin.last n))

def IsProbDist (V : Nat) (p : Fin V → RatQ) : Prop :=
  (∀ i, RatQ.le RatQ.zero (p i)) ∧ RatQ.eq (finSum V p) RatQ.one

def acceptMass {V : Nat} (p q : Fin V → RatQ) (x : Fin V) : RatQ :=
  RatQ.min (p x) (q x)

def acceptProb {V : Nat} (p q : Fin V → RatQ) (x : Fin V) : RatQ :=
  RatQ.min RatQ.one (RatQ.div (p x) (q x))

def beta (V : Nat) (p q : Fin V → RatQ) : RatQ :=
  finSum V (acceptMass p q)

def resMass {V : Nat} (p q : Fin V → RatQ) (x : Fin V) : RatQ :=
  RatQ.max RatQ.zero (RatQ.sub (p x) (q x))

def resSum (V : Nat) (p q : Fin V → RatQ) : RatQ :=
  finSum V (resMass p q)

def specOutProb_reject (V : Nat) (p q : Fin V → RatQ) (x : Fin V) : RatQ :=
  RatQ.add (acceptMass p q x)
    (RatQ.mul (RatQ.sub RatQ.one (beta V p q))
      (RatQ.div (resMass p q x) (RatQ.sub RatQ.one (beta V p q))))

def specOutProb (V : Nat) (p q : Fin V → RatQ) (x : Fin V) : RatQ :=
  if RatQ.lt (beta V p q) RatQ.one then specOutProb_reject V p q x else acceptMass p q x

theorem finSum_zero (f : Fin 0 → RatQ) : finSum 0 f = RatQ.zero := rfl

theorem finSum_succ {n : Nat} (f : Fin (n+1) → RatQ) :
    finSum (n+1) f = RatQ.add (finSum n (fun i => f i.castSucc)) (f (Fin.last n)) := rfl

theorem finSum_congr {n : Nat} {f g : Fin n → RatQ}
    (h : ∀ i, RatQ.eq (f i) (g i)) : RatQ.eq (finSum n f) (finSum n g) := by
  induction n with
  | zero => exact RatQ.eq_refl _
  | succ n ih =>
      change RatQ.eq (RatQ.add (finSum n (fun i => f i.castSucc)) (f (Fin.last n)))
        (RatQ.add (finSum n (fun i => g i.castSucc)) (g (Fin.last n)))
      exact RatQ.add_congr (ih (fun i => h i.castSucc)) (h (Fin.last n))


theorem add_four_interchange (a b c d : RatQ) :
    RatQ.eq (RatQ.add (RatQ.add a b) (RatQ.add c d))
      (RatQ.add (RatQ.add a c) (RatQ.add b d)) := by
  have hac := RatQ.add_assoc a b (RatQ.add c d)
  have hbcd : RatQ.eq (RatQ.add b (RatQ.add c d)) (RatQ.add c (RatQ.add b d)) := by
    have hbc := RatQ.add_comm b c
    have hinside : RatQ.eq (RatQ.add (RatQ.add b c) d) (RatQ.add (RatQ.add c b) d) :=
      RatQ.add_congr hbc (RatQ.eq_refl d)
    have hl := RatQ.eq_symm (RatQ.add_assoc b c d)
    have hr := RatQ.add_assoc c b d
    exact RatQ.eq_trans (RatQ.eq_trans hl hinside) hr
  have h2 := RatQ.add_congr (RatQ.eq_refl a) hbcd
  have h3 := RatQ.eq_trans hac h2
  have h4 := RatQ.eq_symm (RatQ.add_assoc a c (RatQ.add b d))
  exact RatQ.eq_trans h3 h4

theorem finSum_add {n : Nat} (f g : Fin n → RatQ) :
    RatQ.eq (finSum n (fun i => RatQ.add (f i) (g i)))
      (RatQ.add (finSum n f) (finSum n g)) := by
  induction n with
  | zero =>
      change RatQ.eq RatQ.zero (RatQ.add RatQ.zero RatQ.zero)
      exact RatQ.eq_symm (RatQ.add_zero RatQ.zero)
  | succ n ih =>
      change RatQ.eq
        (RatQ.add (finSum n (fun i => RatQ.add (f i.castSucc) (g i.castSucc)))
          (RatQ.add (f (Fin.last n)) (g (Fin.last n))))
        (RatQ.add
          (RatQ.add (finSum n (fun i => f i.castSucc)) (f (Fin.last n)))
          (RatQ.add (finSum n (fun i => g i.castSucc)) (g (Fin.last n))))
      have h1 := RatQ.add_congr (ih (fun i => f i.castSucc) (fun i => g i.castSucc)) (RatQ.eq_refl (RatQ.add (f (Fin.last n)) (g (Fin.last n))))
      have hs : RatQ.eq
          (RatQ.add (RatQ.add (finSum n (fun i => f i.castSucc)) (finSum n (fun i => g i.castSucc)))
            (RatQ.add (f (Fin.last n)) (g (Fin.last n))))
          (RatQ.add
            (RatQ.add (finSum n (fun i => f i.castSucc)) (f (Fin.last n)))
            (RatQ.add (finSum n (fun i => g i.castSucc)) (g (Fin.last n)))) := by
        exact add_four_interchange _ _ _ _
      exact RatQ.eq_trans h1 hs

theorem finSum_const_mul {n : Nat} (c : RatQ) (f : Fin n → RatQ) :
    RatQ.eq (finSum n (fun i => RatQ.mul c (f i)))
      (RatQ.mul c (finSum n f)) := by
  induction n with
  | zero =>
      change RatQ.eq RatQ.zero (RatQ.mul c RatQ.zero)
      exact RatQ.eq_symm (RatQ.mul_zero c)
  | succ n ih =>
      change RatQ.eq
        (RatQ.add (finSum n (fun i => RatQ.mul c (f i.castSucc))) (RatQ.mul c (f (Fin.last n))))
        (RatQ.mul c (RatQ.add (finSum n (fun i => f i.castSucc)) (f (Fin.last n))))
      have hd := RatQ.mul_add c (finSum n (fun i => f i.castSucc)) (f (Fin.last n))
      have hr := RatQ.add_congr (ih (fun i => f i.castSucc)) (RatQ.eq_refl (RatQ.mul c (f (Fin.last n))))
      exact RatQ.eq_trans hr (RatQ.eq_symm hd)

theorem finSum_nonneg {n : Nat} {f : Fin n → RatQ}
    (h : ∀ i, RatQ.le RatQ.zero (f i)) : RatQ.le RatQ.zero (finSum n f) := by
  induction n with
  | zero => exact RatQ.le_refl RatQ.zero
  | succ n ih =>
      change RatQ.le RatQ.zero
        (RatQ.add (finSum n (fun i => f i.castSucc)) (f (Fin.last n)))
      have hz : RatQ.le (RatQ.add RatQ.zero RatQ.zero)
          (RatQ.add (finSum n (fun i => f i.castSucc)) (f (Fin.last n))) :=
        RatQ.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))
      have hzz : RatQ.eq (RatQ.add RatQ.zero RatQ.zero) RatQ.zero := RatQ.add_zero RatQ.zero
      exact RatQ.le_of_eq_left hzz hz

theorem finSum_le {n : Nat} {f g : Fin n → RatQ}
    (h : ∀ i, RatQ.le (f i) (g i)) : RatQ.le (finSum n f) (finSum n g) := by
  induction n with
  | zero => exact RatQ.le_refl RatQ.zero
  | succ n ih =>
      change RatQ.le
        (RatQ.add (finSum n (fun i => f i.castSucc)) (f (Fin.last n)))
        (RatQ.add (finSum n (fun i => g i.castSucc)) (g (Fin.last n)))
      exact RatQ.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem finSum_eq_of_le_sum_eq {n : Nat} {f g : Fin n → RatQ}
    (h : ∀ i, RatQ.le (f i) (g i))
    (hs : RatQ.eq (finSum n f) (finSum n g)) : ∀ i, RatQ.eq (f i) (g i) := by
  induction n with
  | zero =>
      intro i
      exact False.elim (Nat.not_lt_zero i.val i.isLt)
  | succ n ih =>
      intro i
      let fp : Fin n → RatQ := fun j => f j.castSucc
      let gp : Fin n → RatQ := fun j => g j.castSucc
      have hp_le : ∀ j, RatQ.le (fp j) (gp j) := fun j => h j.castSucc
      have hsum_le : RatQ.le (finSum n fp) (finSum n gp) := finSum_le hp_le
      have hlast_le : RatQ.le (f (Fin.last n)) (g (Fin.last n)) := h (Fin.last n)
      have htot : RatQ.eq
          (RatQ.add (finSum n fp) (f (Fin.last n)))
          (RatQ.add (finSum n gp) (g (Fin.last n))) := hs
      have htot_back : RatQ.le
          (RatQ.add (finSum n gp) (g (Fin.last n)))
          (RatQ.add (finSum n fp) (f (Fin.last n))) :=
        RatQ.le_of_eq (RatQ.eq_symm htot)
      have hshift : RatQ.le
          (RatQ.add (finSum n fp) (f (Fin.last n)))
          (RatQ.add (finSum n fp) (g (Fin.last n))) :=
        RatQ.add_le_add_left (f (Fin.last n)) (g (Fin.last n)) (finSum n fp) hlast_le
      have hpre_rev_added : RatQ.le
          (RatQ.add (finSum n gp) (g (Fin.last n)))
          (RatQ.add (finSum n fp) (g (Fin.last n))) :=
        RatQ.le_trans htot_back hshift
      have hpre_rev : RatQ.le (finSum n gp) (finSum n fp) :=
        RatQ.le_of_add_le_add_right hpre_rev_added
      have hpre_eq : RatQ.eq (finSum n fp) (finSum n gp) :=
        RatQ.le_antisymm hsum_le hpre_rev
      have htot_left : RatQ.eq
          (RatQ.add (finSum n fp) (f (Fin.last n)))
          (RatQ.add (finSum n gp) (f (Fin.last n))) :=
        RatQ.add_congr hpre_eq (RatQ.eq_refl _)
      have htot_same_left : RatQ.eq
          (RatQ.add (finSum n gp) (f (Fin.last n)))
          (RatQ.add (finSum n gp) (g (Fin.last n))) :=
        RatQ.eq_trans (RatQ.eq_symm htot_left) htot
      have hlast_eq : RatQ.eq (f (Fin.last n)) (g (Fin.last n)) :=
        RatQ.eq_of_add_eq_add_left htot_same_left
      have hprefix : ∀ j, RatQ.eq (fp j) (gp j) := ih hp_le hpre_eq
      by_cases hi : i.val < n
      · have hi0 : i = (⟨i.val, hi⟩ : Fin n).castSucc := Fin.ext rfl
        rw [hi0]
        exact hprefix ⟨i.val, hi⟩
      · have hle : n ≤ i.val := Nat.le_of_not_lt hi
        have hlt : i.val < n + 1 := i.isLt
        have hv : i.val = n := Nat.le_antisymm (Nat.le_of_lt_succ hlt) hle
        have hi0 : i = Fin.last n := Fin.ext hv
        rw [hi0]
        exact hlast_eq

theorem min_eq_left_of_le {a b : RatQ} (h : RatQ.le a b) :
    RatQ.eq (RatQ.min a b) a := by
  unfold RatQ.min
  split
  · exact RatQ.eq_refl a
  · rename_i hn
    exact False.elim (hn h)

theorem min_eq_right_of_le {a b : RatQ} (h : RatQ.le b a) :
    RatQ.eq (RatQ.min a b) b := by
  unfold RatQ.min
  split
  · rename_i hab
    have heq := RatQ.le_antisymm hab h
    exact heq
  · exact RatQ.eq_refl b

theorem min_comm (a b : RatQ) : RatQ.eq (RatQ.min a b) (RatQ.min b a) := by
  cases RatQ.le_total a b with
  | inl hab =>
      have h1 := min_eq_left_of_le hab
      have h2 := min_eq_right_of_le hab
      exact RatQ.eq_trans h1 (RatQ.eq_symm h2)
  | inr hba =>
      have h1 := min_eq_right_of_le hba
      have h2 := min_eq_left_of_le hba
      exact RatQ.eq_trans h1 (RatQ.eq_symm h2)

theorem min_congr {a a' b b' : RatQ} (ha : RatQ.eq a a') (hb : RatQ.eq b b') :
    RatQ.eq (RatQ.min a b) (RatQ.min a' b') := by
  cases RatQ.le_total a b with
  | inl hab =>
      have hab' : RatQ.le a' b' := RatQ.le_of_eq_of_eq ha hb hab
      have h1 := min_eq_left_of_le hab
      have h2 := min_eq_left_of_le hab'
      exact RatQ.eq_trans h1 (RatQ.eq_trans ha (RatQ.eq_symm h2))
  | inr hba =>
      have hba' : RatQ.le b' a' := RatQ.le_of_eq_of_eq hb ha hba
      have h1 := min_eq_right_of_le hba
      have h2 := min_eq_right_of_le hba'
      exact RatQ.eq_trans h1 (RatQ.eq_trans hb (RatQ.eq_symm h2))

theorem mul_min_eq_min_mul_of_nonneg (q a b : RatQ) (hq : RatQ.le RatQ.zero q) :
    RatQ.eq (RatQ.mul q (RatQ.min a b))
      (RatQ.min (RatQ.mul q a) (RatQ.mul q b)) := by
  cases RatQ.le_total a b with
  | inl hab =>
      have hp : RatQ.le (RatQ.mul q a) (RatQ.mul q b) :=
        RatQ.mul_le_mul_of_nonneg_left hq hab
      have hleft0 := min_eq_left_of_le hab
      have hleft : RatQ.eq (RatQ.mul q (RatQ.min a b)) (RatQ.mul q a) :=
        RatQ.mul_congr (RatQ.eq_refl q) hleft0
      have hright := min_eq_left_of_le hp
      exact RatQ.eq_trans hleft (RatQ.eq_symm hright)
  | inr hba =>
      have hp : RatQ.le (RatQ.mul q b) (RatQ.mul q a) :=
        RatQ.mul_le_mul_of_nonneg_left hq hba
      have hleft0 := min_eq_right_of_le hba
      have hleft : RatQ.eq (RatQ.mul q (RatQ.min a b)) (RatQ.mul q b) :=
        RatQ.mul_congr (RatQ.eq_refl q) hleft0
      have hright := min_eq_right_of_le hp
      exact RatQ.eq_trans hleft (RatQ.eq_symm hright)

theorem mul_div_cancel_left (a b : RatQ) (hb : b.num ≠ 0) :
    RatQ.eq (RatQ.mul b (RatQ.div a b)) a := by
  have hc := RatQ.mul_comm b (RatQ.div a b)
  have hk := RatQ.mul_div_cancel a b hb
  exact RatQ.eq_trans hc hk

theorem spec_acceptMass_eq_q_mul_alpha {V : Nat} (p q : Fin V → RatQ) (x : Fin V) :
    (RatQ.lt RatQ.zero (q x) →
      RatQ.eq (RatQ.mul (q x) (acceptProb p q x)) (acceptMass p q x)) ∧
    (RatQ.eq (q x) RatQ.zero → RatQ.le RatQ.zero (p x) →
      RatQ.eq (acceptMass p q x) RatQ.zero) := by
  constructor
  · intro hqpos
    let r := RatQ.div (p x) (q x)
    have hqnn : RatQ.le RatQ.zero (q x) := RatQ.le_of_lt hqpos
    have hdist := mul_min_eq_min_mul_of_nonneg (q x) RatQ.one r hqnn
    have hqone : RatQ.eq (RatQ.mul (q x) RatQ.one) (q x) := RatQ.mul_one (q x)
    have hqnum : (q x).num ≠ 0 := RatQ.num_ne_zero_of_pos hqpos
    have hqr : RatQ.eq (RatQ.mul (q x) r) (p x) := mul_div_cancel_left (p x) (q x) hqnum
    have hminprod : RatQ.eq
        (RatQ.min (RatQ.mul (q x) RatQ.one) (RatQ.mul (q x) r))
        (RatQ.min (q x) (p x)) :=
      min_congr hqone hqr
    have hcomm := min_comm (q x) (p x)
    exact RatQ.eq_trans hdist (RatQ.eq_trans hminprod hcomm)
  · intro hqz hpn
    have hqp : RatQ.le (q x) (p x) := RatQ.le_of_eq_left (RatQ.eq_symm hqz) hpn
    have hmin := min_eq_right_of_le hqp
    exact RatQ.eq_trans hmin hqz

theorem min_nonneg_of_nonneg {a b : RatQ} (ha : RatQ.le RatQ.zero a)
    (hb : RatQ.le RatQ.zero b) : RatQ.le RatQ.zero (RatQ.min a b) := by
  cases RatQ.le_total a b with
  | inl hab =>
      have hm := min_eq_left_of_le hab
      exact RatQ.le_of_eq_right (RatQ.eq_symm hm) ha
  | inr hba =>
      have hm := min_eq_right_of_le hba
      exact RatQ.le_of_eq_right (RatQ.eq_symm hm) hb

theorem beta_add_resSum {V : Nat} {p q : Fin V → RatQ}
    (hp : IsProbDist V p) :
    RatQ.eq (RatQ.add (beta V p q) (resSum V p q)) RatQ.one := by
  have hpoint : ∀ i, RatQ.eq
      (RatQ.add (acceptMass p q i) (resMass p q i)) (p i) := fun i =>
    RatQ.min_add_max_sub (p i) (q i)
  have hcong : RatQ.eq
      (finSum V (fun i => RatQ.add (acceptMass p q i) (resMass p q i)))
      (finSum V p) :=
    finSum_congr hpoint
  have hsplit := finSum_add (acceptMass p q) (resMass p q)
  have hsum : RatQ.eq (RatQ.add (beta V p q) (resSum V p q)) (finSum V p) :=
    RatQ.eq_trans (RatQ.eq_symm hsplit) hcong
  exact RatQ.eq_trans hsum hp.2

theorem resSum_eq_one_sub_beta {V : Nat} {p q : Fin V → RatQ}
    (hp : IsProbDist V p) :
    RatQ.eq (resSum V p q) (RatQ.sub RatQ.one (beta V p q)) := by
  have hb := beta_add_resSum (p := p) (q := q) hp
  have hr : RatQ.eq (RatQ.add (resSum V p q) (beta V p q)) RatQ.one :=
    RatQ.eq_trans (RatQ.eq_symm (RatQ.add_comm (beta V p q) (resSum V p q))) hb
  have hs : RatQ.eq (RatQ.add (RatQ.sub RatQ.one (beta V p q)) (beta V p q)) RatQ.one :=
    RatQ.sub_add_cancel (beta V p q) RatQ.one
  have both : RatQ.eq (RatQ.add (resSum V p q) (beta V p q))
      (RatQ.add (RatQ.sub RatQ.one (beta V p q)) (beta V p q)) :=
    RatQ.eq_trans hr (RatQ.eq_symm hs)
  exact RatQ.eq_of_add_eq_add_right both

theorem resSum_symm {V : Nat} {p q : Fin V → RatQ}
    (hp : IsProbDist V p) (hq : IsProbDist V q) :
    RatQ.eq (resSum V p q) (resSum V q p) := by
  have hmin : ∀ i, RatQ.eq (acceptMass p q i) (acceptMass q p i) := fun i =>
    min_comm (p i) (q i)
  have hbetas : RatQ.eq (beta V p q) (beta V q p) := finSum_congr hmin
  have h1 := beta_add_resSum (p := p) (q := q) hp
  have h2 := beta_add_resSum (p := q) (q := p) hq
  have h1r : RatQ.eq (RatQ.add (resSum V p q) (beta V p q)) RatQ.one :=
    RatQ.eq_trans (RatQ.eq_symm (RatQ.add_comm (beta V p q) (resSum V p q))) h1
  have h2r0 : RatQ.eq (RatQ.add (resSum V q p) (beta V q p)) RatQ.one :=
    RatQ.eq_trans (RatQ.eq_symm (RatQ.add_comm (beta V q p) (resSum V q p))) h2
  have hswap : RatQ.eq (RatQ.add (resSum V q p) (beta V q p))
      (RatQ.add (resSum V q p) (beta V p q)) :=
    RatQ.add_congr (RatQ.eq_refl _) (RatQ.eq_symm hbetas)
  have h2r : RatQ.eq (RatQ.add (resSum V q p) (beta V p q)) RatQ.one :=
    RatQ.eq_trans (RatQ.eq_symm hswap) h2r0
  have both : RatQ.eq (RatQ.add (resSum V p q) (beta V p q))
      (RatQ.add (resSum V q p) (beta V p q)) :=
    RatQ.eq_trans h1r (RatQ.eq_symm h2r)
  exact RatQ.eq_of_add_eq_add_right both

theorem beta_bounds {V : Nat} {p q : Fin V → RatQ}
    (hp : IsProbDist V p) (hq : IsProbDist V q) :
    RatQ.le RatQ.zero (beta V p q) ∧ RatQ.le (beta V p q) RatQ.one := by
  constructor
  · apply finSum_nonneg
    intro i
    exact min_nonneg_of_nonneg (hp.1 i) (hq.1 i)
  · have hle : RatQ.le (beta V p q) (finSum V p) := by
      apply finSum_le
      intro i
      exact RatQ.min_le_left (p i) (q i)
    exact RatQ.le_of_eq_right hp.2 hle

theorem zero_add_eq (a : RatQ) : RatQ.eq (RatQ.add RatQ.zero a) a := by
  exact RatQ.eq_trans (RatQ.add_comm RatQ.zero a) (RatQ.add_zero a)

theorem sub_pos_of_lt {a b : RatQ} (h : RatQ.lt a b) :
    RatQ.lt RatQ.zero (RatQ.sub b a) := by
  intro hz
  have hadd := RatQ.add_le_add_right (RatQ.sub b a) RatQ.zero a hz
  have hleft : RatQ.eq (RatQ.add (RatQ.sub b a) a) b := RatQ.sub_add_cancel a b
  have hright : RatQ.eq (RatQ.add RatQ.zero a) a := zero_add_eq a
  have hba : RatQ.le b a := RatQ.le_of_eq_of_eq hleft hright hadd
  exact h hba

theorem spec_unbiased_reject {V : Nat} {p q : Fin V → RatQ}
    (_hp : IsProbDist V p) (_hq : IsProbDist V q)
    (hb : RatQ.lt (beta V p q) RatQ.one) :
    ∀ x, RatQ.eq (specOutProb_reject V p q x) (p x) := by
  intro x
  let gap := RatQ.sub RatQ.one (beta V p q)
  have hpos : RatQ.lt RatQ.zero gap := sub_pos_of_lt hb
  have hnum : gap.num ≠ 0 := RatQ.num_ne_zero_of_pos hpos
  have hcancel : RatQ.eq (RatQ.mul gap (RatQ.div (resMass p q x) gap)) (resMass p q x) :=
    mul_div_cancel_left (resMass p q x) gap hnum
  have hadd : RatQ.eq (specOutProb_reject V p q x)
      (RatQ.add (acceptMass p q x) (resMass p q x)) :=
    RatQ.add_congr (RatQ.eq_refl _) hcancel
  have hdecomp : RatQ.eq (RatQ.add (acceptMass p q x) (resMass p q x)) (p x) :=
    RatQ.min_add_max_sub (p x) (q x)
  exact RatQ.eq_trans hadd hdecomp

theorem beta_eq_one_imp_eq {V : Nat} {p q : Fin V → RatQ}
    (hp : IsProbDist V p) (hq : IsProbDist V q)
    (hb : RatQ.eq (beta V p q) RatQ.one) :
    ∀ x, RatQ.eq (p x) (q x) ∧ RatQ.eq (acceptMass p q x) (p x) := by
  have hs_p : RatQ.eq (beta V p q) (finSum V p) :=
    RatQ.eq_trans hb (RatQ.eq_symm hp.2)
  have hmin_p : ∀ x, RatQ.eq (acceptMass p q x) (p x) := by
    apply finSum_eq_of_le_sum_eq
    · intro i
      exact RatQ.min_le_left (p i) (q i)
    · exact hs_p
  have hs_q : RatQ.eq (beta V p q) (finSum V q) :=
    RatQ.eq_trans hb (RatQ.eq_symm hq.2)
  have hmin_q : ∀ x, RatQ.eq (acceptMass p q x) (q x) := by
    apply finSum_eq_of_le_sum_eq
    · intro i
      exact RatQ.min_le_right (p i) (q i)
    · exact hs_q
  intro x
  constructor
  · exact RatQ.eq_trans (RatQ.eq_symm (hmin_p x)) (hmin_q x)
  · exact hmin_p x

theorem spec_unbiased {V : Nat} {p q : Fin V → RatQ}
    (hp : IsProbDist V p) (hq : IsProbDist V q) :
    ∀ x, RatQ.eq (specOutProb V p q x) (p x) := by
  intro x
  unfold specOutProb
  split
  · rename_i hb
    exact spec_unbiased_reject hp hq hb x
  · rename_i hnot
    have hbnd := beta_bounds hp hq
    have hb : RatQ.eq (beta V p q) RatQ.one := by
      cases RatQ.eq_or_lt_of_le hbnd.2 with
      | inl heq => exact heq
      | inr hlt => exact False.elim (hnot hlt)
    exact (beta_eq_one_imp_eq hp hq hb x).2

abbrev LatentVec (r : Nat) := Fin r → RatQ
abbrev MLACache (r : Nat) := List (LatentVec r)

def mlaAppend {r : Nat} (pref draft : MLACache r) : MLACache r := pref ++ draft

def mlaRollback {r : Nat} (t k : Nat) (cache : MLACache r) : MLACache r :=
  cache.take (t+k)

def listGetOpt {α : Type u} : List α → Nat → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: xs, i+1 => listGetOpt xs i

theorem mla_prefix_rollback_exact {r : Nat} {pref draft : MLACache r} {t k : Nat}
    (ht : pref.length = t) (_hk : k ≤ draft.length) :
    mlaRollback t k (mlaAppend pref draft) = pref ++ draft.take k := by
  subst ht
  rw [mlaRollback, mlaAppend, List.take_append]
  have hpref : pref.take (pref.length + k) = pref :=
    List.take_of_length_le (Nat.le_add_right pref.length k)
  have hsub : pref.length + k - pref.length = k := Nat.add_sub_cancel_left pref.length k
  rw [hpref, hsub]

theorem listGetOpt_append_of_lt {α : Type u} {xs ys : List α} {i : Nat}
    (hi : i < xs.length) : listGetOpt (xs ++ ys) i = listGetOpt xs i := by
  induction xs generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero i hi)
  | cons a xs ih =>
      cases i with
      | zero => rfl
      | succ i =>
          change listGetOpt (xs ++ ys) i = listGetOpt xs i
          exact ih (Nat.lt_of_succ_lt_succ hi)

theorem mla_zero_recompute_prefix_latents {r : Nat} {pref draft : MLACache r} {t k i : Nat}
    (ht : pref.length = t) (hk : k ≤ draft.length) (hi : i < t) :
    listGetOpt (mlaRollback t k (mlaAppend pref draft)) i = listGetOpt pref i := by
  rw [mla_prefix_rollback_exact ht hk]
  rw [← ht] at hi
  exact listGetOpt_append_of_lt hi

theorem mla_attention_readout_invariant {r : Nat} {Query Output : Type u}
    (attend : Query → MLACache r → Output) (qry : Query) {c1 c2 : MLACache r}
    (h : c1 = c2) : attend qry c1 = attend qry c2 :=
  congrArg (attend qry) h

theorem mla_kv_compression_ratio : 320 * 32 = 2048 * 5 ∧ 256 * 8 = 2048 := by
  constructor <;> rfl

def draftKVBytes (layers batch tokens bytesPerToken : Nat) : Nat :=
  layers * batch * tokens * bytesPerToken

theorem zero_draft_kv_bytes (batch tokens bytesPerToken : Nat) :
    draftKVBytes 0 batch tokens bytesPerToken = 0 := by
  simp [draftKVBytes]

abbrev Vec2 := RatQ × RatQ

def vec2Eq (u v : Vec2) : Prop := RatQ.eq u.1 v.1 ∧ RatQ.eq u.2 v.2

def vec2Add (u v : Vec2) : Vec2 := (RatQ.add u.1 v.1, RatQ.add u.2 v.2)

abbrev Mat2 := Vec2 × Vec2

def vec2Dot (u v : Vec2) : RatQ :=
  RatQ.add (RatQ.mul u.1 v.1) (RatQ.mul u.2 v.2)

def matVec2 (A : Mat2) (s : Vec2) : Vec2 :=
  (vec2Dot A.1 s, vec2Dot A.2 s)

def ssmStep (A : Mat2) (b s : Vec2) : Vec2 :=
  vec2Add (matVec2 A s) b

def ssmRollout : List (Mat2 × Vec2) → Vec2 → Vec2
  | [], s => s
  | (A,b) :: rest, s => ssmRollout rest (ssmStep A b s)

def ssmRolloutTrace : List (Mat2 × Vec2) → Vec2 → List Vec2
  | [], s => [s]
  | (A,b) :: rest, s => s :: ssmRolloutTrace rest (ssmStep A b s)

theorem ssm_rollback_impossible_of_collision
    {A : Mat2} {b s1 s2 : Vec2} {rest : List (Mat2 × Vec2)}
    (hne : ¬ vec2Eq s1 s2)
    (hcoll : ssmStep A b s1 = ssmStep A b s2) :
    ssmRollout ((A,b) :: rest) s1 = ssmRollout ((A,b) :: rest) s2 ∧
    ¬ (∃ R : Vec2 → Vec2, ∀ s, vec2Eq (R (ssmRollout ((A,b) :: rest) s)) s) := by
  have hroll : ssmRollout ((A,b) :: rest) s1 = ssmRollout ((A,b) :: rest) s2 :=
    congrArg (ssmRollout rest) hcoll
  constructor
  · exact hroll
  · intro hinv
    rcases hinv with ⟨R, hR⟩
    have e1 := hR s1
    have e2 := hR s2
    rw [hroll] at e1
    have h1 : RatQ.eq s1.1 s2.1 := RatQ.eq_trans (RatQ.eq_symm e1.1) e2.1
    have h2 : RatQ.eq s1.2 s2.2 := RatQ.eq_trans (RatQ.eq_symm e1.2) e2.2
    exact hne ⟨h1, h2⟩

theorem ssm_ring_buffer_exact_rollback {steps : List (Mat2 × Vec2)} {s0 : Vec2} {k : Nat}
    (hk : k ≤ steps.length) :
    listGetOpt (ssmRolloutTrace steps s0) k = some (ssmRollout (steps.take k) s0) := by
  induction steps generalizing k s0 with
  | nil =>
      cases k with
      | zero => rfl
      | succ k => exact False.elim (Nat.not_succ_le_zero k hk)
  | cons step rest ih =>
      cases k with
      | zero => rfl
      | succ k =>
          change listGetOpt (ssmRolloutTrace rest (ssmStep step.1 step.2 s0)) k =
            some (ssmRollout (rest.take k) (ssmStep step.1 step.2 s0))
          exact ih (Nat.le_of_succ_le_succ hk)

def rat16_25 : RatQ := ⟨16, 25, by decide⟩
def ratNeg12_25 : RatQ := ⟨-12, 25, by decide⟩
def rat9_25 : RatQ := ⟨9, 25, by decide⟩
def rat3_5 : RatQ := ⟨3, 5, by decide⟩
def rat4_5 : RatQ := ⟨4, 5, by decide⟩
def rat0_5 : RatQ := ⟨0, 5, by decide⟩

def ssmZeroMat : Mat2 := ((RatQ.zero, RatQ.zero), (RatQ.zero, RatQ.zero))
def ssmAxisMat : Mat2 := ((RatQ.zero, RatQ.zero), (RatQ.zero, RatQ.one))
def ssmTiltedMat : Mat2 := ((rat16_25, ratNeg12_25), (ratNeg12_25, rat9_25))
def ssmOneZero : Vec2 := (RatQ.one, RatQ.zero)
def ssmZeroState : Vec2 := (RatQ.zero, RatQ.zero)
def ssmTiltedWitness : Vec2 := (rat3_5, rat4_5)
def ssmTiltedZero : Vec2 := (rat0_5, rat0_5)

theorem vec2Eq_one_zero_false : ¬ vec2Eq ssmOneZero ssmZeroState := by
  intro h
  have hz : (1 : Int) = 0 := h.1
  nomatch hz

theorem vec2Eq_tilted_zero_false : ¬ vec2Eq ssmTiltedWitness ssmTiltedZero := by
  intro h
  have hz : (15 : Int) = 0 := h.1
  nomatch hz

theorem ssm_forget_zero_obstruction {rest : List (Mat2 × Vec2)} {b : Vec2} :
    ssmRollout ((ssmZeroMat,b) :: rest) ssmOneZero =
      ssmRollout ((ssmZeroMat,b) :: rest) ssmZeroState ∧
    ¬ (∃ R : Vec2 → Vec2, ∀ s,
      vec2Eq (R (ssmRollout ((ssmZeroMat,b) :: rest) s)) s) := by
  have hcoll : ssmStep ssmZeroMat b ssmOneZero = ssmStep ssmZeroMat b ssmZeroState := rfl
  exact ssm_rollback_impossible_of_collision vec2Eq_one_zero_false hcoll

theorem gdn_axis_key_projection_obstruction {rest : List (Mat2 × Vec2)} {b : Vec2} :
    ssmRollout ((ssmAxisMat,b) :: rest) ssmOneZero =
      ssmRollout ((ssmAxisMat,b) :: rest) ssmZeroState ∧
    ¬ (∃ R : Vec2 → Vec2, ∀ s,
      vec2Eq (R (ssmRollout ((ssmAxisMat,b) :: rest) s)) s) := by
  have hcoll : ssmStep ssmAxisMat b ssmOneZero = ssmStep ssmAxisMat b ssmZeroState := rfl
  exact ssm_rollback_impossible_of_collision vec2Eq_one_zero_false hcoll

set_option maxRecDepth 20000 in
theorem gdn_tilted_key_projection_obstruction {rest : List (Mat2 × Vec2)} {b : Vec2} :
    ssmRollout ((ssmTiltedMat,b) :: rest) ssmTiltedWitness =
      ssmRollout ((ssmTiltedMat,b) :: rest) ssmTiltedZero ∧
    ¬ (∃ R : Vec2 → Vec2, ∀ s,
      vec2Eq (R (ssmRollout ((ssmTiltedMat,b) :: rest) s)) s) := by
  have hcoll : ssmStep ssmTiltedMat b ssmTiltedWitness = ssmStep ssmTiltedMat b ssmTiltedZero := rfl
  exact ssm_rollback_impossible_of_collision vec2Eq_tilted_zero_false hcoll

theorem mul_four_interchange (a b c d : RatQ) :
    RatQ.eq (RatQ.mul (RatQ.mul a b) (RatQ.mul c d))
      (RatQ.mul (RatQ.mul a d) (RatQ.mul c b)) := by
  have hstart := RatQ.mul_assoc a b (RatQ.mul c d)
  have hinner1 : RatQ.eq (RatQ.mul b (RatQ.mul c d)) (RatQ.mul c (RatQ.mul b d)) := by
    have h1 := RatQ.eq_symm (RatQ.mul_assoc b c d)
    have h2 : RatQ.eq (RatQ.mul (RatQ.mul b c) d) (RatQ.mul (RatQ.mul c b) d) :=
      RatQ.mul_congr (RatQ.mul_comm b c) (RatQ.eq_refl d)
    have h3 := RatQ.mul_assoc c b d
    exact RatQ.eq_trans h1 (RatQ.eq_trans h2 h3)
  have hinner2 : RatQ.eq (RatQ.mul c (RatQ.mul b d)) (RatQ.mul d (RatQ.mul c b)) := by
    have h1 := RatQ.eq_symm (RatQ.mul_assoc c b d)
    have h2 := RatQ.mul_comm (RatQ.mul c b) d
    exact RatQ.eq_trans h1 h2
  have hinner := RatQ.eq_trans hinner1 hinner2
  have hmiddle := RatQ.mul_congr (RatQ.eq_refl a) hinner
  have hend := RatQ.eq_symm (RatQ.mul_assoc a d (RatQ.mul c b))
  exact RatQ.eq_trans hstart (RatQ.eq_trans hmiddle hend)

theorem one_mul_eq (a : RatQ) : RatQ.eq (RatQ.mul RatQ.one a) a := by
  exact RatQ.eq_trans (RatQ.mul_comm RatQ.one a) (RatQ.mul_one a)

theorem div_mul_div_cancel_left (d n T : RatQ) (hd : d.num ≠ 0) :
    RatQ.eq (RatQ.mul (RatQ.div d T) (RatQ.div n d)) (RatQ.div n T) := by
  unfold RatQ.div
  have hre := mul_four_interchange d (RatQ.inv T) n (RatQ.inv d)
  have hcancel : RatQ.eq (RatQ.mul d (RatQ.inv d)) RatQ.one := RatQ.mul_inv_cancel d hd
  have hfactor : RatQ.eq (RatQ.mul (RatQ.mul d (RatQ.inv d)) (RatQ.mul n (RatQ.inv T)))
      (RatQ.mul RatQ.one (RatQ.mul n (RatQ.inv T))) :=
    RatQ.mul_congr hcancel (RatQ.eq_refl _)
  have hone := one_mul_eq (RatQ.mul n (RatQ.inv T))
  exact RatQ.eq_trans hre (RatQ.eq_trans hfactor hone)

theorem add_mul_eq (a b c : RatQ) :
    RatQ.eq (RatQ.mul (RatQ.add a b) c)
      (RatQ.add (RatQ.mul a c) (RatQ.mul b c)) := by
  have hc := RatQ.mul_comm (RatQ.add a b) c
  have hd := RatQ.mul_add c a b
  have hswap : RatQ.eq (RatQ.add (RatQ.mul c a) (RatQ.mul c b))
      (RatQ.add (RatQ.mul a c) (RatQ.mul b c)) :=
    RatQ.add_congr (RatQ.mul_comm c a) (RatQ.mul_comm c b)
  exact RatQ.eq_trans hc (RatQ.eq_trans hd hswap)

theorem split_attention_lse_merge_exact
    {num_p num_d den_p den_d : RatQ}
    (hp : RatQ.lt RatQ.zero den_p) (hd : RatQ.lt RatQ.zero den_d) :
    RatQ.eq
      (RatQ.add
        (RatQ.mul (RatQ.div den_p (RatQ.add den_p den_d)) (RatQ.div num_p den_p))
        (RatQ.mul (RatQ.div den_d (RatQ.add den_p den_d)) (RatQ.div num_d den_d)))
      (RatQ.div (RatQ.add num_p num_d) (RatQ.add den_p den_d)) := by
  have hpn : den_p.num ≠ 0 := RatQ.num_ne_zero_of_pos hp
  have hdn : den_d.num ≠ 0 := RatQ.num_ne_zero_of_pos hd
  let T := RatQ.add den_p den_d
  have h1 : RatQ.eq (RatQ.mul (RatQ.div den_p T) (RatQ.div num_p den_p))
      (RatQ.div num_p T) := div_mul_div_cancel_left den_p num_p T hpn
  have h2 : RatQ.eq (RatQ.mul (RatQ.div den_d T) (RatQ.div num_d den_d))
      (RatQ.div num_d T) := div_mul_div_cancel_left den_d num_d T hdn
  have hsum := RatQ.add_congr h1 h2
  unfold RatQ.div at hsum ⊢
  have hfactor0 := add_mul_eq num_p num_d (RatQ.inv T)
  have hfactor : RatQ.eq
      (RatQ.add (RatQ.mul num_p (RatQ.inv T)) (RatQ.mul num_d (RatQ.inv T)))
      (RatQ.mul (RatQ.add num_p num_d) (RatQ.inv T)) :=
    RatQ.eq_symm hfactor0
  exact RatQ.eq_trans hsum hfactor

def trimAtEOS (eos : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => x :: (if x = eos then [] else trimAtEOS eos xs)

def containsEOS (eos : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => (x == eos) || containsEOS eos xs

structure DecodeState where
  completed : List Nat
  endPos : Nat
  alive : Bool

def stateValid (s : DecodeState) : Prop := s.completed.length = s.endPos

def safeDecodeStep (eos : Nat) (s : DecodeState) (emitted : List Nat) : DecodeState :=
  if s.alive then
    let trimmed := trimAtEOS eos emitted
    ⟨s.completed ++ trimmed, s.endPos + trimmed.length, !containsEOS eos trimmed⟩
  else s

def naiveDecodeStep (eos : Nat) (s : DecodeState) (emitted : List Nat) : DecodeState :=
  if s.alive then
    let trimmed := trimAtEOS eos emitted
    ⟨s.completed ++ trimmed, s.endPos + emitted.length, !containsEOS eos trimmed⟩
  else s

theorem eos_trim_preserves_valid (eos : Nat) (s : DecodeState) (emitted : List Nat)
    (h : stateValid s) : stateValid (safeDecodeStep eos s emitted) := by
  unfold safeDecodeStep
  split
  · unfold stateValid at h ⊢
    simp [h]
  · exact h

theorem eos_trim_no_post_eos_tokens (eos : Nat) :
    ∀ pre post, containsEOS eos pre = false →
      trimAtEOS eos (pre ++ eos :: post) = pre ++ [eos] := by
  intro pre
  induction pre with
  | nil =>
      intro post _
      change eos :: (if eos = eos then [] else trimAtEOS eos post) = [eos]
      split
      · rfl
      · rename_i hne; exact False.elim (hne rfl)
  | cons x xs ih =>
      intro post h
      have hxbeq : (x == eos) = false := by
        change ((x == eos) || containsEOS eos xs) = false at h
        cases hb : (x == eos) with
        | false => rfl
        | true =>
            rw [hb] at h
            cases h
      have hxnot : x ≠ eos := by
        intro hx
        subst hx
        have htr : (x == x) = true := Nat.beq_refl x
        rw [htr] at hxbeq
        cases hxbeq
      have hxs : containsEOS eos xs = false := by
        change ((x == eos) || containsEOS eos xs) = false at h
        rw [hxbeq] at h
        exact h
      change x :: (if x = eos then [] else trimAtEOS eos (xs ++ eos :: post)) =
        x :: (xs ++ [eos])
      split
      · rename_i heq; exact False.elim (hxnot heq)
      · exact congrArg (List.cons x) (ih post hxs)

theorem naive_eos_length_mismatch_witness :
    let start : DecodeState := ⟨[], 0, true⟩
    let emitted := [11, 2, 17]
    let eos := 2
    ¬ stateValid (naiveDecodeStep eos start emitted) ∧
      stateValid (safeDecodeStep eos start emitted) := by
  constructor
  · intro h
    change (2 : Nat) = 3 at h
    contradiction
  · rfl

theorem hybrid_eka1_layer_stack_exact
    {r batch tokens bytesPerToken gamma t k : Nat}
    {pref draft : MLACache r} {steps : List (Mat2 × Vec2)} {s0 : Vec2}
    (ht : pref.length = t) (hd : draft.length = gamma) (hs : steps.length = gamma)
    (hk : k ≤ gamma) :
    draftKVBytes 0 batch tokens bytesPerToken = 0 ∧
      mlaRollback t k (mlaAppend pref draft) = pref ++ draft.take k ∧
      listGetOpt (ssmRolloutTrace steps s0) k = some (ssmRollout (steps.take k) s0) := by
  constructor
  · exact zero_draft_kv_bytes batch tokens bytesPerToken
  · constructor
    · apply mla_prefix_rollback_exact ht
      rw [hd]
      exact hk
    · apply ssm_ring_buffer_exact_rollback
      rw [hs]
      exact hk

def cdfPrefix (V : Nat) (p : Fin V → RatQ) : Nat → RatQ
  | 0 => RatQ.zero
  | k+1 => if h : k < V then RatQ.add (cdfPrefix V p k) (p ⟨k,h⟩) else cdfPrefix V p k

def cdfPrev (V : Nat) (p : Fin V → RatQ) (i : Fin V) : RatQ :=
  cdfPrefix V p i.val

def cdf (V : Nat) (p : Fin V → RatQ) (i : Fin V) : RatQ :=
  cdfPrefix V p (i.val+1)

def finRestrict {V k : Nat} (p : Fin V → RatQ) (hk : k ≤ V) : Fin k → RatQ :=
  fun i => p ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩

theorem cdfPrefix_eq_finSum {V k : Nat} (p : Fin V → RatQ) (hk : k ≤ V) :
    RatQ.eq (cdfPrefix V p k) (finSum k (finRestrict p hk)) := by
  induction k with
  | zero => exact RatQ.eq_refl RatQ.zero
  | succ k ih =>
      have hk0 : k ≤ V := Nat.le_trans (Nat.le_succ k) hk
      have hkv : k < V := Nat.lt_of_succ_le hk
      change RatQ.eq (if h : k < V then RatQ.add (cdfPrefix V p k) (p ⟨k,h⟩) else cdfPrefix V p k)
        (RatQ.add (finSum k (fun i => finRestrict p hk i.castSucc)) (finRestrict p hk (Fin.last k)))
      rw [dite_eq_left hkv]
      have hpre := ih hk0
      have hleft : RatQ.eq (finSum k (finRestrict p hk0)) (finSum k (fun i => finRestrict p hk i.castSucc)) :=
        finSum_congr (fun i => RatQ.eq_refl _)
      have hpref : RatQ.eq (cdfPrefix V p k) (finSum k (fun i => finRestrict p hk i.castSucc)) :=
        RatQ.eq_trans hpre hleft
      exact RatQ.add_congr hpref (RatQ.eq_refl _)

theorem cdf_last_eq_one {n : Nat} {p : Fin (n+1) → RatQ}
    (hp : IsProbDist (n+1) p) :
    RatQ.eq (cdf (n+1) p (Fin.last n)) RatQ.one := by
  have hpre := cdfPrefix_eq_finSum p (Nat.le_refl (n+1))
  have hsame : RatQ.eq (finSum (n+1) (finRestrict p (Nat.le_refl (n+1)))) (finSum (n+1) p) :=
    finSum_congr (fun i => RatQ.eq_refl _)
  exact RatQ.eq_trans hpre (RatQ.eq_trans hsame hp.2)

theorem cdf_step {V : Nat} (p : Fin V → RatQ) (i : Fin V) :
    RatQ.eq (cdf V p i) (RatQ.add (cdfPrev V p i) (p i)) := by
  change RatQ.eq (cdfPrefix V p (i.val+1)) (RatQ.add (cdfPrefix V p i.val) (p i))
  change RatQ.eq (if h : i.val < V then RatQ.add (cdfPrefix V p i.val) (p ⟨i.val,h⟩) else cdfPrefix V p i.val)
    (RatQ.add (cdfPrefix V p i.val) (p i))
  rw [dite_eq_left i.isLt]
  exact RatQ.eq_refl _

theorem cdfPrefix_step_mono {V : Nat} {p : Fin V → RatQ}
    (hp : ∀ i, RatQ.le RatQ.zero (p i)) (k : Nat) :
    RatQ.le (cdfPrefix V p k) (cdfPrefix V p (k+1)) := by
  change RatQ.le (cdfPrefix V p k)
    (if h : k < V then RatQ.add (cdfPrefix V p k) (p ⟨k,h⟩) else cdfPrefix V p k)
  split
  · rename_i hkv
    have hinc : RatQ.le (RatQ.add (cdfPrefix V p k) RatQ.zero)
        (RatQ.add (cdfPrefix V p k) (p ⟨k,hkv⟩)) :=
      RatQ.add_le_add_left RatQ.zero (p ⟨k,hkv⟩) (cdfPrefix V p k) (hp ⟨k,hkv⟩)
    have heq : RatQ.eq (RatQ.add (cdfPrefix V p k) RatQ.zero) (cdfPrefix V p k) :=
      RatQ.add_zero (cdfPrefix V p k)
    exact RatQ.le_of_eq_left heq hinc
  · exact RatQ.le_refl _

theorem cdfPrefix_mono_add {V : Nat} {p : Fin V → RatQ}
    (hp : ∀ i, RatQ.le RatQ.zero (p i)) : ∀ d k,
    RatQ.le (cdfPrefix V p k) (cdfPrefix V p (k+d)) := by
  intro d
  induction d with
  | zero =>
      intro k
      exact RatQ.le_refl _
  | succ d ih =>
      intro k
      have hstep := cdfPrefix_step_mono hp (k+d)
      exact RatQ.le_trans (ih k) hstep

theorem cdf_mono {V : Nat} {p : Fin V → RatQ}
    (hp : ∀ i, RatQ.le RatQ.zero (p i)) {i j : Fin V} (hij : i.val ≤ j.val) :
    RatQ.le (cdfPrev V p i) (cdfPrev V p j) := by
  have hm := cdfPrefix_mono_add hp (j.val - i.val) i.val
  have heq : i.val + (j.val - i.val) = j.val := Nat.add_sub_of_le hij
  rw [heq] at hm
  exact hm

def cdfScan (hit : Nat → Bool) (fallback : Nat) : Nat → Nat → Nat
  | _, 0 => fallback
  | i, n+1 => if hit i then i else cdfScan hit fallback (i+1) n

theorem cdfScan_le_fallback (hit : Nat → Bool) :
    ∀ fuel start fallback, fallback = start + fuel →
      cdfScan hit fallback start fuel ≤ fallback := by
  intro fuel
  induction fuel with
  | zero =>
      intro start fallback hf
      exact Nat.le_refl fallback
  | succ fuel ih =>
      intro start fallback hf
      change (if hit start then start else cdfScan hit fallback (start+1) fuel) ≤ fallback
      split
      · omega
      · apply ih
        omega

theorem cdfPrefix_total {V : Nat} {p : Fin V → RatQ}
    (hp : IsProbDist V p) : RatQ.eq (cdfPrefix V p V) RatQ.one := by
  have hpre := cdfPrefix_eq_finSum p (Nat.le_refl V)
  have hsame : RatQ.eq (finSum V (finRestrict p (Nat.le_refl V))) (finSum V p) :=
    finSum_congr (fun i => RatQ.eq_refl _)
  exact RatQ.eq_trans hpre (RatQ.eq_trans hsame hp.2)

theorem cdfScan_bracket {V : Nat} {p : Fin V → RatQ} (u : RatQ)
    (hV : 0 < V) (hp : IsProbDist V p) (hu1 : RatQ.lt u RatQ.one) :
    ∀ fuel start,
      start + fuel = V - 1 →
      RatQ.le (cdfPrefix V p start) u →
      let hit := fun i => decide (RatQ.lt u (cdfPrefix V p (i+1)))
      RatQ.le (cdfPrefix V p (cdfScan hit (V-1) start fuel)) u ∧
      RatQ.lt u (cdfPrefix V p ((cdfScan hit (V-1) start fuel)+1)) := by
  intro fuel
  induction fuel with
  | zero =>
      intro start hfuel lower hit
      have hs : start = V - 1 := by omega
      subst start
      change RatQ.le (cdfPrefix V p (V-1)) u ∧
        RatQ.lt u (cdfPrefix V p ((V-1)+1))
      constructor
      · exact lower
      · have hv : (V - 1) + 1 = V := by omega
        rw [hv]
        intro hle
        have htot := cdfPrefix_total hp
        have hle1 : RatQ.le RatQ.one u := RatQ.le_of_eq_left htot hle
        exact hu1 hle1
  | succ fuel ih =>
      intro start hfuel lower hit
      change RatQ.le (cdfPrefix V p ((if hit start then start else cdfScan hit (V-1) (start+1) fuel))) u ∧
        RatQ.lt u (cdfPrefix V p ((if hit start then start else cdfScan hit (V-1) (start+1) fuel)+1))
      split
      · rename_i hh
        constructor
        · exact lower
        · exact of_decide_eq_true hh
      · rename_i hh
        have hhfalse : hit start = false := by
          cases hv : hit start
          · rfl
          · exact False.elim (hh hv)
        change decide (RatQ.lt u (cdfPrefix V p (start+1))) = false at hhfalse
        have hnot : ¬ RatQ.lt u (cdfPrefix V p (start+1)) := of_decide_eq_false hhfalse
        have hnext : RatQ.le (cdfPrefix V p (start+1)) u :=
          (Decidable.not_not).mp hnot
        exact ih (start+1) (by omega) hnext

def invCDFClamped (V : Nat) (hV : 0 < V) (p : Fin V → RatQ) (u : RatQ) : Fin V :=
  let hit := fun i => decide (RatQ.lt u (cdfPrefix V p (i+1)))
  let r := cdfScan hit (V-1) 0 (V-1)
  ⟨r, by
    have hb := cdfScan_le_fallback hit (V-1) 0 (V-1) (by omega)
    omega⟩

theorem invCDFClamped_bracket {V : Nat} {p : Fin V → RatQ} {u : RatQ}
    (hp : IsProbDist V p) (hV : 0 < V)
    (hu0 : RatQ.le RatQ.zero u) (hu1 : RatQ.lt u RatQ.one) :
    let x := invCDFClamped V hV p u
    RatQ.le (cdfPrev V p x) u ∧ RatQ.lt u (cdf V p x) := by
  let hit := fun i => decide (RatQ.lt u (cdfPrefix V p (i+1)))
  have h0 : RatQ.le (cdfPrefix V p 0) u := hu0
  have hb := cdfScan_bracket u hV hp hu1 (V-1) 0 (by omega) h0
  exact hb

theorem invCDFClamped_no_spurious_tok0 {V : Nat} {p : Fin V → RatQ} {u : RatQ}
    (hp : IsProbDist V p) (hV : 0 < V)
    (hu0 : RatQ.le RatQ.zero u) (hu1 : RatQ.lt u RatQ.one)
    (hp0 : RatQ.eq (p ⟨0,hV⟩) RatQ.zero) :
    (invCDFClamped V hV p u).val ≠ 0 := by
  intro hz
  have hb := invCDFClamped_bracket hp hV hu0 hu1
  let x := invCDFClamped V hV p u
  have hupper : RatQ.lt u (cdf V p x) := hb.2
  have hstep := cdf_step p x
  have hx0 : x = ⟨0,hV⟩ := Fin.ext hz
  have hcdf0 : RatQ.eq (cdf V p x) RatQ.zero := by
    have h1 : RatQ.eq (cdf V p x) (RatQ.add (cdfPrev V p x) (p x)) := hstep
    rw [hx0]
    change RatQ.eq (cdf V p ⟨0,hV⟩) RatQ.zero
    have hs : RatQ.eq (cdf V p ⟨0,hV⟩)
        (RatQ.add RatQ.zero (p ⟨0,hV⟩)) := cdf_step p ⟨0,hV⟩
    have h2 : RatQ.eq (RatQ.add RatQ.zero (p ⟨0,hV⟩)) (p ⟨0,hV⟩) := zero_add_eq _
    exact RatQ.eq_trans hs (RatQ.eq_trans h2 hp0)
  have hlt0 : RatQ.lt u RatQ.zero := by
    intro hzu
    apply hupper
    exact RatQ.le_of_eq_left (RatQ.eq_symm hcdf0) hzu
  exact hlt0 hu0

theorem lt_of_eq_right {a b c : RatQ} (hbc : RatQ.eq b c) (h : RatQ.lt a b) :
    RatQ.lt a c := by
  intro hca
  apply h
  exact RatQ.le_of_eq_left (RatQ.eq_symm hbc) hca

theorem cdf_zero_eq {V : Nat} (hV : 0 < V) (p : Fin V → RatQ) :
    RatQ.eq (cdf V p ⟨0,hV⟩) (p ⟨0,hV⟩) := by
  have hs := cdf_step p ⟨0,hV⟩
  change RatQ.eq (cdf V p ⟨0,hV⟩) (RatQ.add RatQ.zero (p ⟨0,hV⟩)) at hs
  exact RatQ.eq_trans hs (zero_add_eq _)

theorem invCDFClamped_tok0_iff {V : Nat} {p : Fin V → RatQ} {u : RatQ}
    (hp : IsProbDist V p) (hV : 0 < V)
    (hu0 : RatQ.le RatQ.zero u) (hu1 : RatQ.lt u RatQ.one) :
    (invCDFClamped V hV p u).val = 0 ↔ RatQ.lt u (p ⟨0,hV⟩) := by
  constructor
  · intro hz
    have hb := invCDFClamped_bracket hp hV hu0 hu1
    let x := invCDFClamped V hV p u
    have hx0 : x = ⟨0,hV⟩ := Fin.ext hz
    have hupper : RatQ.lt u (cdf V p x) := hb.2
    rw [hx0] at hupper
    exact lt_of_eq_right (cdf_zero_eq hV p) hupper
  · intro hu
    by_cases hz : (invCDFClamped V hV p u).val = 0
    · exact hz
    · exfalso
      let x := invCDFClamped V hV p u
      have hb := invCDFClamped_bracket hp hV hu0 hu1
      have hlower : RatQ.le (cdfPrev V p x) u := hb.1
      have hxpos : 1 ≤ x.val := Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hz)
      have hm := cdfPrefix_mono_add hp.1 (x.val - 1) 1
      have hxrewrite : 1 + (x.val - 1) = x.val := Nat.add_sub_of_le hxpos
      rw [hxrewrite] at hm
      have hprefix1 : RatQ.eq (cdfPrefix V p 1) (p ⟨0,hV⟩) := by
        change RatQ.eq (cdf V p ⟨0,hV⟩) (p ⟨0,hV⟩)
        exact cdf_zero_eq hV p
      have hp0pre : RatQ.le (p ⟨0,hV⟩) (cdfPrev V p x) :=
        RatQ.le_of_eq_left hprefix1 hm
      have hp0u := RatQ.le_trans hp0pre hlower
      exact hu hp0u

theorem mla_rollback_attention_readout_exact {r : Nat} {Query Output : Type u}
    (attend : Query → MLACache r → Output) (qry : Query)
    {pref draft : MLACache r} {t k : Nat}
    (ht : pref.length = t) (hk : k ≤ draft.length) :
    attend qry (mlaRollback t k (mlaAppend pref draft)) =
    attend qry (pref ++ draft.take k) :=
  mla_attention_readout_invariant attend qry (mla_prefix_rollback_exact ht hk)

def unclampedScan (V : Nat) (cdfApprox : Fin V → RatQ) (u : RatQ) : Nat → Nat → Nat
  | _, 0 => 0
  | start, rem + 1 =>
      if h : start < V then
        if decide (RatQ.le u (cdfApprox ⟨start, h⟩)) then start
        else unclampedScan V cdfApprox u (start + 1) rem
      else 0

theorem unclampedScan_lt (V : Nat) (hV : 0 < V) (cdfApprox : Fin V → RatQ) (u : RatQ) :
    ∀ rem start, unclampedScan V cdfApprox u start rem < V
  | 0, _ => hV
  | rem + 1, start => by
      unfold unclampedScan
      split
      · rename_i hlt
        split
        · exact hlt
        · exact unclampedScan_lt V hV cdfApprox u rem (start + 1)
      · exact hV

def invCDFUnclampedBuggy (V : Nat) (hV : 0 < V) (cdfApprox : Fin V → RatQ) (u : RatQ) : Fin V :=
  ⟨unclampedScan V cdfApprox u 0 V, unclampedScan_lt V hV cdfApprox u V 0⟩

def ratHalf : RatQ := ⟨1, 2, by decide⟩
def rat999_1000 : RatQ := ⟨999, 1000, by decide⟩
def rat9995_10000 : RatQ := ⟨9995, 10000, by decide⟩

def tok0WitnessP : Fin 3 → RatQ
  | ⟨0, _⟩ => RatQ.zero
  | ⟨1, _⟩ => ratHalf
  | ⟨2, _⟩ => ratHalf

def tok0WitnessCDFApprox : Fin 3 → RatQ
  | ⟨0, _⟩ => RatQ.zero
  | ⟨1, _⟩ => ratHalf
  | ⟨2, _⟩ => rat999_1000

theorem tok0WitnessP_isProbDist : IsProbDist 3 tok0WitnessP := by
  constructor
  · intro i
    match i with
    | ⟨0, _⟩ => exact RatQ.le_refl RatQ.zero
    | ⟨1, _⟩ =>
      change RatQ.le RatQ.zero ratHalf
      decide
    | ⟨2, _⟩ =>
      change RatQ.le RatQ.zero ratHalf
      decide
  · rfl

theorem unclamped_cdf_spurious_tok0_witness :
    IsProbDist 3 tok0WitnessP ∧
    RatQ.eq (tok0WitnessP ⟨0, by decide⟩) RatQ.zero ∧
    RatQ.le RatQ.zero rat9995_10000 ∧
    RatQ.lt rat9995_10000 RatQ.one ∧
    RatQ.lt (tok0WitnessCDFApprox ⟨2, by decide⟩) rat9995_10000 ∧
    (invCDFUnclampedBuggy 3 (by decide) tok0WitnessCDFApprox rat9995_10000).val = 0 ∧
    (invCDFClamped 3 (by decide) tok0WitnessP rat9995_10000).val = 2 := by
  refine ⟨tok0WitnessP_isProbDist, rfl, by decide, by decide, by decide, rfl, rfl⟩

end MLASpec
