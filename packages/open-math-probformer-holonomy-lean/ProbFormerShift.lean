/-!
# `ProbFormerShift.lean` — Clean-Room Pure-`Init` Lean `4.36.0` Formalization of
# `ProbFormer` (`arXiv:2612.05810v1`) `Eq.(33)` Shift-Invariance Obstruction & Exact Repair

Standalone Pure-`Init` constructive formalization with zero external packages, zero imports,
zero `Float`, and literal `[]` empty axiom dependencies across every theorem.
-/

namespace ProbFormerShift

structure ZPair where
  p : Nat
  m : Nat

def ZEq (x y : ZPair) : Prop := x.p + y.m = y.p + x.m

def zdiff : Nat → Nat → Int
  | 0, 0         => .ofNat 0
  | 0, m+1       => .negSucc m
  | p+1, 0       => .ofNat (p+1)
  | p+1, m+1     => zdiff p m

def ZPair.toInt (x : ZPair) : Int := zdiff x.p x.m

def ZPair.ofInt : Int → ZPair
  | .ofNat p   => ⟨p, 0⟩
  | .negSucc m => ⟨0, m+1⟩

def zadd (x y : ZPair) : ZPair := ⟨x.p + y.p, x.m + y.m⟩
def zneg (x : ZPair) : ZPair := ⟨x.m, x.p⟩
def zscale (x : ZPair) (k : Nat) : ZPair := ⟨x.p*k, x.m*k⟩
def zmul (x y : ZPair) : ZPair :=
  ⟨x.p*y.p + x.m*y.m, x.p*y.m + x.m*y.p⟩

structure RatQ where
  num : ZPair
  dp  : Nat

def RatQ.den (x : RatQ) : Nat := x.dp.succ
def prodDP (x y : RatQ) : Nat := x.dp * y.den + y.dp

def cross (x y : RatQ) : Nat := x.num.p * y.den + y.num.m * x.den
def RatEq (x y : RatQ) : Prop := cross x y = cross y x
local infix:50 " ≐ " => RatEq

instance : LE RatQ := ⟨fun x y => cross x y ≤ cross y x⟩
instance : LT RatQ := ⟨fun x y => cross x y < cross y x⟩
instance (k : Nat) : OfNat RatQ k := ⟨⟨⟨k, 0⟩, 0⟩⟩
instance : Add RatQ where
  add x y := ⟨zadd (zscale x.num y.den) (zscale y.num x.den), prodDP x y⟩
instance : Neg RatQ where
  neg x := ⟨zneg x.num, x.dp⟩
instance : Sub RatQ where
  sub x y := x + (-y)
instance : Mul RatQ where
  mul x y := ⟨zmul x.num y.num, prodDP x y⟩

def inv (x : RatQ) : RatQ :=
  match x.num.toInt with
  | .ofNat 0     => 0
  | .ofNat (k+1) => ⟨⟨x.den, 0⟩, k⟩
  | .negSucc k   => ⟨⟨0, x.den⟩, k⟩

def sq (x : RatQ) : RatQ := x*x
abbrev V (n : Nat) := Fin n → RatQ
abbrev K (n d : Nat) := Fin n → Fin d → RatQ

def finSum : (n : Nat) → V n → RatQ
  | 0,   _ => 0
  | n+1, f => f ⟨0, Nat.zero_lt_succ n⟩ + finSum n (fun i => f i.succ)

variable {n d : Nat}

def total (f : V n) : RatQ := finSum n f
def C (x : RatQ) : V n := fun _ => x
def omitSum (j : Fin n) (f : V n) : RatQ :=
  total (fun k => if k.val = j.val then 0 else f k)

def Pos (f : V n) : Prop := ∀ j, 0 < f j
def NN (f : V n) : Prop := ∀ j, 0 ≤ f j
def UnitMass (a : V n) : Prop := total a ≐ 1
def Constant (v : V n) : Prop := ∀ i j, v i ≐ v j

def scale (s : RatQ) (e : V n) : V n := fun j => s * e j
def shift (c : RatQ) (v : V n) : V n := fun j => v j + c
def keyShift (b : V d) (k : K n d) : K n d := fun j r => k j r + b r

def softmax (e : V n) : V n := fun j => e j * inv (total e)
def unnormMoment (e v : V n) : RatQ :=
  total (fun j => sq (e j) * sq (v j))

def mu (a v : V n) : RatQ := total (fun j => a j * v j)
def noise (a u : V n) : RatQ := total (fun j => sq (a j) * u j)

def uA (a uS : V n) : V n := fun j =>
  sq (a j) * (noise a uS + (1 - 2*a j) * uS j)

def eq33Var (a uS v uV : V n) : RatQ :=
  noise a uV + total (fun j => uA a uS j * sq (v j))

def repairedVar (a uS v uV : V n) : RatQ :=
  noise a uV + total (fun j => sq (a j) * uS j * sq (v j - mu a v))

def covA (a uS : V n) (j m : Fin n) : RatQ :=
  if j.val = m.val then uA a uS j
  else a j * a m * (noise a uS - a j * uS j - a m * uS m)

def varQ (a : V n) (uQ : V d) (k : K n d) (v : V n) : RatQ :=
  total (fun r => uQ r *
    sq (total (fun j => a j * (v j - mu a v) * k j r)))

def half : RatQ := ⟨⟨1, 0⟩, 1⟩
def a2 : V 2 := C half
def ones1 : V 1 := C 1
def pair2 (x y : RatQ) : V 2 := fun j => if j.val = 0 then x else y

/-! ## Section 1: Constructive `[]`-Axiom `Nat` & `ZPair` Foundation -/

theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nat_mul_assoc : ∀ (a b c : Nat), a * b * c = a * (b * c)
  | _, _, 0 => rfl
  | a, b, c + 1 => by
    change a * b * c + a * b = a * (b * c + b)
    rw [nat_mul_assoc a b c, Nat.mul_add]

theorem nat_add_swap4 (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc a b (c + d), ← Nat.add_assoc b c d, Nat.add_comm b c]
  rw [Nat.add_assoc c b d, ← Nat.add_assoc a c (b + d)]

theorem nat_mul_swap4 (a b c d : Nat) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [nat_mul_assoc a b (c * d), ← nat_mul_assoc b c d, Nat.mul_comm b c]
  rw [nat_mul_assoc c b d, ← nat_mul_assoc a c (b * d)]

theorem nat_add_rcancel : ∀ (k a b : Nat), a + k = b + k → a = b
  | 0, _, _, h => h
  | k + 1, a, b, h => nat_add_rcancel k a b (Nat.succ.inj h)

theorem nat_add_lcancel (k a b : Nat) (h : k + a = k + b) : a = b := by
  rw [Nat.add_comm k a, Nat.add_comm k b] at h
  exact nat_add_rcancel k a b h

theorem nat_zero_le : ∀ (a : Nat), 0 ≤ a
  | 0 => Nat.le.refl
  | a + 1 => Nat.le.step (nat_zero_le a)

theorem nat_succ_le_succ : ∀ {a b : Nat}, a ≤ b → a + 1 ≤ b + 1
  | _, _, Nat.le.refl => Nat.le.refl
  | _, _, Nat.le.step h => Nat.le.step (nat_succ_le_succ h)

theorem nat_le_trans : ∀ {a b c : Nat}, a ≤ b → b ≤ c → a ≤ c
  | _, _, _, h1, Nat.le.refl => h1
  | _, _, _, h1, Nat.le.step h2 => Nat.le.step (nat_le_trans h1 h2)

theorem nat_pred_le : ∀ (a : Nat), Nat.pred a ≤ a
  | 0 => Nat.le.refl
  | _ + 1 => Nat.le.step Nat.le.refl

theorem nat_pred_le_pred : ∀ {a b : Nat}, a ≤ b → Nat.pred a ≤ Nat.pred b
  | _, _, Nat.le.refl => Nat.le.refl
  | _, _, Nat.le.step h => nat_le_trans (nat_pred_le _) h

theorem nat_le_of_succ_le_succ {a b : Nat} (h : a + 1 ≤ b + 1) : a ≤ b :=
  nat_pred_le_pred h

theorem nat_not_succ_le_zero : ∀ (a : Nat), ¬ (a + 1 ≤ 0) := by
  intro a h
  have hp : ∀ {x y : Nat}, x ≤ y → y = 0 → x = 0 := by
    intro x y hle
    induction hle with
    | refl => intro hy; exact hy
    | step _ _ => intro hy; exact False.elim (Nat.noConfusion hy)
  exact Nat.noConfusion (hp h rfl)

theorem nat_lt_irrefl : ∀ (a : Nat), ¬ (a < a)
  | 0, h => nat_not_succ_le_zero 0 h
  | a + 1, h => nat_lt_irrefl a (nat_le_of_succ_le_succ h)

theorem nat_le_antisymm : ∀ {a b : Nat}, a ≤ b → b ≤ a → a = b
  | 0, 0, _, _ => rfl
  | 0, _ + 1, _, h2 => False.elim (nat_not_succ_le_zero _ h2)
  | _ + 1, 0, h1, _ => False.elim (nat_not_succ_le_zero _ h1)
  | _ + 1, _ + 1, h1, h2 =>
    congrArg Nat.succ (nat_le_antisymm (nat_le_of_succ_le_succ h1) (nat_le_of_succ_le_succ h2))

theorem nat_add_le_add_right : ∀ {a b : Nat}, a ≤ b → ∀ (c : Nat), a + c ≤ b + c
  | _, _, h, 0 => h
  | _, _, h, c + 1 => nat_succ_le_succ (nat_add_le_add_right h c)

theorem nat_add_le_add_left (c : Nat) {a b : Nat} (h : a ≤ b) : c + a ≤ c + b := by
  rw [Nat.add_comm c a, Nat.add_comm c b]
  exact nat_add_le_add_right h c

theorem nat_add_le_add {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Nat.le_trans (nat_add_le_add_right h1 c) (nat_add_le_add_left b h2)

theorem nat_le_of_add_le_add_right : ∀ {a b c : Nat}, a + c ≤ b + c → a ≤ b
  | _, _, 0, h => h
  | _, _, _ + 1, h => nat_le_of_add_le_add_right (nat_le_of_succ_le_succ h)

theorem nat_le_of_add_le_add_left {a b c : Nat} (h : c + a ≤ c + b) : a ≤ b := by
  rw [Nat.add_comm c a, Nat.add_comm c b] at h
  exact nat_le_of_add_le_add_right h

theorem nat_add_lt_add_right {a b : Nat} (h : a < b) (c : Nat) : a + c < b + c := by
  have h1 : (a + 1) + c ≤ b + c := nat_add_le_add_right h c
  rw [Nat.add_assoc a 1 c, Nat.add_comm 1 c, ← Nat.add_assoc a c 1] at h1
  exact h1

theorem nat_add_lt_add_left (c : Nat) {a b : Nat} (h : a < b) : c + a < c + b := by
  rw [Nat.add_comm c a, Nat.add_comm c b]
  exact nat_add_lt_add_right h c

theorem nat_lt_of_add_lt_add_right {a b c : Nat} (h : a + c < b + c) : a < b := by
  have h1 : (a + 1) + c ≤ b + c := by
    rw [Nat.add_assoc a 1 c, Nat.add_comm 1 c, ← Nat.add_assoc a c 1]
    exact h
  exact nat_le_of_add_le_add_right h1

theorem nat_mul_le_mul_left : ∀ (c : Nat) {a b : Nat}, a ≤ b → c * a ≤ c * b
  | 0, _, _, _ => by rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.le.refl
  | c + 1, a, b, h => by
    rw [nat_add_mul c 1 a, nat_add_mul c 1 b, Nat.one_mul, Nat.one_mul]
    exact nat_add_le_add (nat_mul_le_mul_left c h) h

theorem nat_mul_le_mul_right {a b : Nat} (h : a ≤ b) (c : Nat) : a * c ≤ b * c := by
  rw [Nat.mul_comm a c, Nat.mul_comm b c]
  exact nat_mul_le_mul_left c h

theorem nat_mul_lt_mul_right {a b c : Nat} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  have h1 : (a + 1) * c ≤ b * c := nat_mul_le_mul_right h c
  rw [nat_add_mul, Nat.one_mul] at h1
  exact Nat.le_trans (nat_add_le_add_left (a * c) hc) h1

theorem nat_le_of_mul_le_mul_right : ∀ {a b c : Nat}, 0 < c → a * c ≤ b * c → a ≤ b
  | 0, b, _, _, _ => nat_zero_le b
  | a + 1, 0, c, hc, h => by
    rw [Nat.zero_mul] at h
    have hpos : 1 ≤ (a + 1) * c := by
      rw [nat_add_mul, Nat.one_mul]
      have h0 : c ≤ a * c + c := by
        have ht := nat_add_le_add_right (nat_zero_le (a * c)) c
        rw [Nat.zero_add] at ht
        exact ht
      exact Nat.le_trans hc h0
    exact False.elim (nat_not_succ_le_zero 0 (Nat.le_trans hpos h))
  | a + 1, b + 1, c, hc, h => by
    rw [nat_add_mul a 1 c, nat_add_mul b 1 c, Nat.one_mul] at h
    exact nat_succ_le_succ (nat_le_of_mul_le_mul_right hc (nat_le_of_add_le_add_right h))

theorem nat_mul_rcancel {a b c : Nat} (hc : 0 < c) (h : a * c = b * c) : a = b := by
  have h1 : a * c ≤ b * c := Eq.subst (motive := fun t => a * c ≤ t) h Nat.le.refl
  have h2 : b * c ≤ a * c := Eq.subst (motive := fun t => b * c ≤ t) (Eq.symm h) Nat.le.refl
  exact nat_le_antisymm (nat_le_of_mul_le_mul_right hc h1) (nat_le_of_mul_le_mul_right hc h2)

theorem nat_trichotomy : ∀ (a b : Nat), a < b ∨ a = b ∨ b < a
  | 0, 0 => Or.inr (Or.inl rfl)
  | 0, b + 1 => Or.inl (nat_succ_le_succ (nat_zero_le b))
  | a + 1, 0 => Or.inr (Or.inr (nat_succ_le_succ (nat_zero_le a)))
  | a + 1, b + 1 =>
    match nat_trichotomy a b with
    | Or.inl h => Or.inl (nat_succ_le_succ h)
    | Or.inr (Or.inl h) => Or.inr (Or.inl (congrArg Nat.succ h))
    | Or.inr (Or.inr h) => Or.inr (Or.inr (nat_succ_le_succ h))

theorem nat_lt_of_mul_lt_mul_right {a b c : Nat} (h : a * c < b * c) : a < b := by
  cases nat_trichotomy a b with
  | inl hlt => exact hlt
  | inr hrest =>
    cases hrest with
    | inl heq =>
      rw [heq] at h
      exact False.elim (nat_lt_irrefl (b * c) h)
    | inr hgt =>
      have hle : b * c ≤ a * c := nat_mul_le_mul_right (Nat.le_trans (Nat.le.step Nat.le.refl) hgt) c
      exact False.elim (nat_lt_irrefl (b * c) (Nat.le_trans (nat_succ_le_succ hle) h))

theorem nat_pos_mul {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have h1 : 0 * b < a * b := nat_mul_lt_mul_right ha hb
  rw [Nat.zero_mul] at h1
  exact h1

-- Locked Theorems 1-3: ZPair <-> Int roundtrip and exactness
theorem int_roundtrip (z : Int) : (ZPair.ofInt z).toInt = z := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k => rfl
  | negSucc k => rfl

theorem pair_roundtrip_aux : ∀ (p m : Nat), ZEq (ZPair.ofInt (zdiff p m)) ⟨p, m⟩
  | 0, 0 => rfl
  | 0, m + 1 => rfl
  | p + 1, 0 => rfl
  | p + 1, m + 1 => by
    have ih : ZEq (ZPair.ofInt (zdiff p m)) ⟨p, m⟩ := pair_roundtrip_aux p m
    unfold ZEq at ih ⊢
    change (ZPair.ofInt (zdiff p m)).p + (m + 1) = (p + 1) + (ZPair.ofInt (zdiff p m)).m
    rw [← Nat.add_assoc, Nat.add_comm (p + 1), ← Nat.add_assoc, Nat.add_comm (ZPair.ofInt (zdiff p m)).m p]
    exact congrArg Nat.succ ih

theorem pair_roundtrip (x : ZPair) : ZEq (ZPair.ofInt x.toInt) x :=
  pair_roundtrip_aux x.p x.m

theorem zeq_refl (x : ZPair) : ZEq x x := rfl

theorem zeq_symm {x y : ZPair} (h : ZEq x y) : ZEq y x := Eq.symm h

theorem zeq_trans {x y z : ZPair} (h1 : ZEq x y) (h2 : ZEq y z) : ZEq x z := by
  unfold ZEq at h1 h2 ⊢
  have h3 : (x.p + z.m) + (y.p + y.m) = (z.p + x.m) + (y.p + y.m) := by
    calc (x.p + z.m) + (y.p + y.m)
        = (x.p + y.m) + (y.p + z.m) := by
          rw [Nat.add_comm y.p y.m, nat_add_swap4 x.p z.m y.m y.p, Nat.add_comm z.m y.p]
      _ = (y.p + x.m) + (z.p + y.m) := by rw [h1, h2]
      _ = (z.p + x.m) + (y.p + y.m) := by
          rw [nat_add_swap4 y.p x.m z.p y.m, Nat.add_comm y.p z.p, nat_add_swap4 z.p y.p x.m y.m]
  exact nat_add_rcancel (y.p + y.m) (x.p + z.m) (z.p + x.m) h3

theorem zdiff_succ_succ (a b : Nat) : zdiff (a + 1) (b + 1) = zdiff a b := rfl

theorem zdiff_add_right : ∀ (k a b : Nat), zdiff (a + k) (b + k) = zdiff a b
  | 0, _, _ => rfl
  | k + 1, a, b => zdiff_add_right k a b

theorem zdiff_eq_of_zeq (a b c d : Nat) (h : a + d = c + b) : zdiff a b = zdiff c d := by
  have h1 : zdiff a b = zdiff (a + d) (b + d) := Eq.symm (zdiff_add_right d a b)
  have h2 : zdiff (c + b) (d + b) = zdiff c d := zdiff_add_right b c d
  rw [h1, h, Nat.add_comm b d, h2]

theorem pair_exact (x y : ZPair) : ZEq x y ↔ x.toInt = y.toInt := by
  constructor
  · intro h
    exact zdiff_eq_of_zeq x.p x.m y.p y.m h
  · intro h
    have hx : ZEq (ZPair.ofInt x.toInt) x := pair_roundtrip x
    have hy : ZEq (ZPair.ofInt y.toInt) y := pair_roundtrip y
    have hxy : ZEq (ZPair.ofInt x.toInt) y := Eq.subst (motive := fun t => ZEq (ZPair.ofInt t) y) (Eq.symm h) hy
    exact zeq_trans (zeq_symm hx) hxy

/-! ## Section 2: `ZPair` Commutative Ring Laws (`[]` Axioms) -/

theorem zadd_comm (x y : ZPair) : ZEq (zadd x y) (zadd y x) := by
  unfold ZEq zadd
  rw [Nat.add_comm x.p y.p, Nat.add_comm x.m y.m]

theorem zadd_assoc (x y z : ZPair) : ZEq (zadd (zadd x y) z) (zadd x (zadd y z)) := by
  unfold ZEq zadd
  rw [Nat.add_assoc x.p y.p z.p, Nat.add_assoc x.m y.m z.m]

theorem zadd_congr {x1 x2 y1 y2 : ZPair} (hx : ZEq x1 x2) (hy : ZEq y1 y2) :
    ZEq (zadd x1 y1) (zadd x2 y2) := by
  unfold ZEq at hx hy
  change (x1.p + y1.p) + (x2.m + y2.m) = (x2.p + y2.p) + (x1.m + y1.m)
  rw [nat_add_swap4 x1.p y1.p x2.m y2.m, hx, hy, ← nat_add_swap4 x2.p y2.p x1.m y1.m]

theorem zneg_congr {x y : ZPair} (h : ZEq x y) : ZEq (zneg x) (zneg y) := by
  unfold ZEq at h
  change x.m + y.p = y.m + x.p
  rw [Nat.add_comm x.m y.p, Nat.add_comm y.m x.p]
  exact Eq.symm h

theorem zscale_congr {x y : ZPair} (h : ZEq x y) (k : Nat) :
    ZEq (zscale x k) (zscale y k) := by
  unfold ZEq at h
  change x.p * k + y.m * k = y.p * k + x.m * k
  rw [← nat_add_mul, ← nat_add_mul, h]

theorem zscale_add (x y : ZPair) (k : Nat) :
    ZEq (zscale (zadd x y) k) (zadd (zscale x k) (zscale y k)) := by
  unfold ZEq zscale zadd
  rw [nat_add_mul, nat_add_mul]

theorem zscale_scale (x : ZPair) (a b : Nat) :
    ZEq (zscale (zscale x a) b) (zscale x (a * b)) := by
  unfold ZEq zscale
  rw [nat_mul_assoc, nat_mul_assoc]

theorem zscale_one (x : ZPair) : ZEq (zscale x 1) x := by
  unfold ZEq zscale
  rw [Nat.mul_one, Nat.mul_one]

theorem zscale_neg (x : ZPair) (k : Nat) :
    ZEq (zscale (zneg x) k) (zneg (zscale x k)) := rfl

theorem zmul_comm (x y : ZPair) : ZEq (zmul x y) (zmul y x) := by
  unfold ZEq zmul
  rw [Nat.mul_comm x.p y.p, Nat.mul_comm x.m y.m, Nat.mul_comm x.p y.m, Nat.mul_comm x.m y.p]
  rw [Nat.add_comm (y.m * x.p) (y.p * x.m)]

theorem zmul_scale_left (x y : ZPair) (k : Nat) :
    ZEq (zmul (zscale x k) y) (zscale (zmul x y) k) := by
  unfold ZEq zmul zscale
  rw [nat_add_mul, nat_add_mul]
  rw [nat_mul_assoc x.p k y.p, Nat.mul_comm k y.p, ← nat_mul_assoc x.p y.p k]
  rw [nat_mul_assoc x.m k y.m, Nat.mul_comm k y.m, ← nat_mul_assoc x.m y.m k]
  rw [nat_mul_assoc x.p k y.m, Nat.mul_comm k y.m, ← nat_mul_assoc x.p y.m k]
  rw [nat_mul_assoc x.m k y.p, Nat.mul_comm k y.p, ← nat_mul_assoc x.m y.p k]

theorem zmul_scale_right (x y : ZPair) (k : Nat) :
    ZEq (zmul x (zscale y k)) (zscale (zmul x y) k) :=
  zeq_trans (zmul_comm x (zscale y k))
    (zeq_trans (zmul_scale_left y x k) (zscale_congr (zmul_comm y x) k))

theorem zmul_congr_left {x1 x2 : ZPair} (hx : ZEq x1 x2) (y : ZPair) :
    ZEq (zmul x1 y) (zmul x2 y) := by
  unfold ZEq at hx
  change (x1.p * y.p + x1.m * y.m) + (x2.p * y.m + x2.m * y.p) =
         (x2.p * y.p + x2.m * y.m) + (x1.p * y.m + x1.m * y.p)
  have h1 : (x1.p * y.p + x1.m * y.m) + (x2.p * y.m + x2.m * y.p)
      = (x1.p + x2.m) * y.p + (x2.p + x1.m) * y.m := by
    rw [nat_add_mul, nat_add_mul]
    rw [nat_add_swap4 (x1.p * y.p) (x1.m * y.m) (x2.p * y.m) (x2.m * y.p)]
    rw [Nat.add_comm (x1.p * y.p) (x2.p * y.m)]
    rw [nat_add_swap4 (x2.p * y.m) (x1.p * y.p) (x1.m * y.m) (x2.m * y.p)]
    rw [Nat.add_comm (x2.p * y.m + x1.m * y.m) (x1.p * y.p + x2.m * y.p)]
  have h2 : (x2.p * y.p + x2.m * y.m) + (x1.p * y.m + x1.m * y.p)
      = (x2.p + x1.m) * y.p + (x1.p + x2.m) * y.m := by
    rw [nat_add_mul, nat_add_mul]
    rw [nat_add_swap4 (x2.p * y.p) (x2.m * y.m) (x1.p * y.m) (x1.m * y.p)]
    rw [Nat.add_comm (x2.p * y.p) (x1.p * y.m)]
    rw [nat_add_swap4 (x1.p * y.m) (x2.p * y.p) (x2.m * y.m) (x1.m * y.p)]
    rw [Nat.add_comm (x1.p * y.m + x2.m * y.m) (x2.p * y.p + x1.m * y.p)]
  rw [h1, h2, hx]

theorem zmul_congr {x1 x2 y1 y2 : ZPair} (hx : ZEq x1 x2) (hy : ZEq y1 y2) :
    ZEq (zmul x1 y1) (zmul x2 y2) :=
  zeq_trans (zmul_congr_left hx y1)
    (zeq_trans (zmul_comm x2 y1) (zeq_trans (zmul_congr_left hy x2) (zmul_comm y2 x2)))

theorem zmul_add_right (x y z : ZPair) :
    ZEq (zmul x (zadd y z)) (zadd (zmul x y) (zmul x z)) := by
  unfold ZEq zmul zadd
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  rw [nat_add_swap4 (x.p * y.p) (x.p * z.p) (x.m * y.m) (x.m * z.m)]
  rw [nat_add_swap4 (x.p * y.m) (x.p * z.m) (x.m * y.p) (x.m * z.p)]

theorem zmul_add_left (x y z : ZPair) :
    ZEq (zmul (zadd x y) z) (zadd (zmul x z) (zmul y z)) :=
  zeq_trans (zmul_comm (zadd x y) z)
    (zeq_trans (zmul_add_right z x y) (zadd_congr (zmul_comm z x) (zmul_comm z y)))

theorem zmul_assoc (x y z : ZPair) :
    ZEq (zmul (zmul x y) z) (zmul x (zmul y z)) := by
  unfold ZEq zmul
  rw [nat_add_mul, nat_add_mul, nat_add_mul, nat_add_mul]
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  rw [nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc]
  rw [nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc]
  have hp : (x.p * (y.p * z.p) + x.m * (y.m * z.p)) + (x.p * (y.m * z.m) + x.m * (y.p * z.m))
      = (x.p * (y.p * z.p) + x.p * (y.m * z.m)) + (x.m * (y.p * z.m) + x.m * (y.m * z.p)) := by
    rw [nat_add_swap4 (x.p * (y.p * z.p)) (x.m * (y.m * z.p)) (x.p * (y.m * z.m)) (x.m * (y.p * z.m))]
    rw [Nat.add_comm (x.m * (y.m * z.p)) (x.m * (y.p * z.m))]
  have hm : (x.p * (y.p * z.m) + x.m * (y.m * z.m)) + (x.p * (y.m * z.p) + x.m * (y.p * z.p))
      = (x.p * (y.p * z.m) + x.p * (y.m * z.p)) + (x.m * (y.p * z.p) + x.m * (y.m * z.m)) := by
    rw [nat_add_swap4 (x.p * (y.p * z.m)) (x.m * (y.m * z.m)) (x.p * (y.m * z.p)) (x.m * (y.p * z.p))]
    rw [Nat.add_comm (x.m * (y.m * z.m)) (x.m * (y.p * z.p))]
  rw [hp, hm]

theorem zscale_cancel {x y : ZPair} {k : Nat} (hk : 0 < k) (h : ZEq (zscale x k) (zscale y k)) :
    ZEq x y := by
  change x.p * k + y.m * k = y.p * k + x.m * k at h
  change x.p + y.m = y.p + x.m
  rw [← nat_add_mul, ← nat_add_mul] at h
  exact nat_mul_rcancel hk h

/-! ## Section 3: `RatQ` Ordered Field Laws (`[]` Axioms) -/

theorem den_pos (x : RatQ) : 0 < x.den := Nat.zero_lt_succ x.dp

theorem prodDP_den (x y : RatQ) : (prodDP x y).succ = x.den * y.den := by
  unfold prodDP RatQ.den
  change (x.dp * y.dp.succ + y.dp) + 1 = (x.dp + 1) * y.dp.succ
  rw [Nat.add_assoc, nat_add_mul x.dp 1 y.dp.succ, Nat.one_mul]

theorem ratEq_iff_zEq (x y : RatQ) :
    (x ≐ y) ↔ ZEq (zscale x.num y.den) (zscale y.num x.den) :=
  Iff.intro (fun h => h) (fun h => h)

theorem ratEq_refl (x : RatQ) : x ≐ x := rfl
theorem ratEq_symm {x y : RatQ} (h : x ≐ y) : y ≐ x := Eq.symm h

theorem ratEq_trans {x y z : RatQ} (h1 : x ≐ y) (h2 : y ≐ z) : x ≐ z := by
  have h1' : ZEq (zscale x.num y.den) (zscale y.num x.den) := h1
  have h2' : ZEq (zscale y.num z.den) (zscale z.num y.den) := h2
  have s1 : ZEq (zscale x.num (y.den * z.den)) (zscale y.num (x.den * z.den)) :=
    zeq_trans (zeq_symm (zscale_scale x.num y.den z.den))
      (zeq_trans (zscale_congr h1' z.den) (zscale_scale y.num x.den z.den))
  have s2 : ZEq (zscale y.num (x.den * z.den)) (zscale z.num (x.den * y.den)) := by
    have t1 : ZEq (zscale y.num (z.den * x.den)) (zscale z.num (y.den * x.den)) :=
      zeq_trans (zeq_symm (zscale_scale y.num z.den x.den))
        (zeq_trans (zscale_congr h2' x.den) (zscale_scale z.num y.den x.den))
    rw [Nat.mul_comm z.den x.den, Nat.mul_comm y.den x.den] at t1
    exact t1
  have s3 : ZEq (zscale (zscale x.num z.den) y.den) (zscale (zscale z.num x.den) y.den) := by
    have t := zeq_trans s1 s2
    have l1 := zscale_scale x.num z.den y.den
    rw [Nat.mul_comm z.den y.den] at l1
    have r1 := zscale_scale z.num x.den y.den
    exact zeq_trans l1 (zeq_trans t (zeq_symm r1))
  exact zscale_cancel (den_pos y) s3

theorem ratAdd_congr {x1 x2 y1 y2 : RatQ} (hx : x1 ≐ x2) (hy : y1 ≐ y2) :
    x1 + y1 ≐ x2 + y2 := by
  change ZEq (zscale (zadd (zscale x1.num y1.den) (zscale y1.num x1.den)) (prodDP x2 y2).succ)
             (zscale (zadd (zscale x2.num y2.den) (zscale y2.num x2.den)) (prodDP x1 y1).succ)
  rw [prodDP_den x2 y2, prodDP_den x1 y1]
  have lhs1 : ZEq (zscale (zadd (zscale x1.num y1.den) (zscale y1.num x1.den)) (x2.den * y2.den))
      (zadd (zscale x1.num (y1.den * (x2.den * y2.den))) (zscale y1.num (x1.den * (x2.den * y2.den)))) :=
    zeq_trans (zscale_add _ _ _) (zadd_congr (zscale_scale _ _ _) (zscale_scale _ _ _))
  have rhs1 : ZEq (zscale (zadd (zscale x2.num y2.den) (zscale y2.num x2.den)) (x1.den * y1.den))
      (zadd (zscale x2.num (y2.den * (x1.den * y1.den))) (zscale y2.num (x2.den * (x1.den * y1.den)))) :=
    zeq_trans (zscale_add _ _ _) (zadd_congr (zscale_scale _ _ _) (zscale_scale _ _ _))
  have tx : ZEq (zscale x1.num (y1.den * (x2.den * y2.den)))
      (zscale x2.num (y2.den * (x1.den * y1.den))) := by
    have hx' : ZEq (zscale x1.num x2.den) (zscale x2.num x1.den) := hx
    have h := zscale_congr hx' (y1.den * y2.den)
    have hl : y1.den * (x2.den * y2.den) = x2.den * (y1.den * y2.den) := by
      rw [← nat_mul_assoc, Nat.mul_comm y1.den x2.den, nat_mul_assoc]
    have hr : y2.den * (x1.den * y1.den) = x1.den * (y1.den * y2.den) := by
      rw [← nat_mul_assoc, Nat.mul_comm y2.den x1.den, nat_mul_assoc, Nat.mul_comm y2.den y1.den]
    rw [hl, hr]
    exact zeq_trans (zeq_symm (zscale_scale _ _ _)) (zeq_trans h (zscale_scale _ _ _))
  have ty : ZEq (zscale y1.num (x1.den * (x2.den * y2.den)))
      (zscale y2.num (x2.den * (x1.den * y1.den))) := by
    have hy' : ZEq (zscale y1.num y2.den) (zscale y2.num y1.den) := hy
    have h := zscale_congr hy' (x1.den * x2.den)
    have hl : x1.den * (x2.den * y2.den) = y2.den * (x1.den * x2.den) := by
      rw [← nat_mul_assoc, Nat.mul_comm (x1.den * x2.den) y2.den]
    have hr : x2.den * (x1.den * y1.den) = y1.den * (x1.den * x2.den) := by
      rw [← nat_mul_assoc, Nat.mul_comm x2.den x1.den, Nat.mul_comm (x1.den * x2.den) y1.den]
    rw [hl, hr]
    exact zeq_trans (zeq_symm (zscale_scale _ _ _)) (zeq_trans h (zscale_scale _ _ _))
  exact zeq_trans lhs1 (zeq_trans (zadd_congr tx ty) (zeq_symm rhs1))

theorem ratNeg_congr {x y : RatQ} (h : x ≐ y) : -x ≐ -y := by
  have h' : ZEq (zscale x.num y.den) (zscale y.num x.den) := h
  change ZEq (zscale (zneg x.num) y.den) (zscale (zneg y.num) x.den)
  exact zeq_trans (zscale_neg _ _) (zeq_trans (zneg_congr h') (zeq_symm (zscale_neg _ _)))

theorem ratSub_congr {x1 x2 y1 y2 : RatQ} (hx : x1 ≐ x2) (hy : y1 ≐ y2) :
    x1 - y1 ≐ x2 - y2 :=
  ratAdd_congr hx (ratNeg_congr hy)

theorem ratMul_congr {x1 x2 y1 y2 : RatQ} (hx : x1 ≐ x2) (hy : y1 ≐ y2) :
    x1 * y1 ≐ x2 * y2 := by
  have hx' : ZEq (zscale x1.num x2.den) (zscale x2.num x1.den) := hx
  have hy' : ZEq (zscale y1.num y2.den) (zscale y2.num y1.den) := hy
  change ZEq (zscale (zmul x1.num y1.num) (prodDP x2 y2).succ)
             (zscale (zmul x2.num y2.num) (prodDP x1 y1).succ)
  rw [prodDP_den x2 y2, prodDP_den x1 y1]
  have lhs1 : ZEq (zscale (zmul x1.num y1.num) (x2.den * y2.den))
      (zmul (zscale x1.num x2.den) (zscale y1.num y2.den)) := by
    have s1 := zscale_scale (zmul x1.num y1.num) x2.den y2.den
    have s2 := zscale_congr (zeq_symm (zmul_scale_left x1.num y1.num x2.den)) y2.den
    have s3 := zeq_symm (zmul_scale_right (zscale x1.num x2.den) y1.num y2.den)
    exact zeq_trans (zeq_symm s1) (zeq_trans s2 s3)
  have rhs1 : ZEq (zscale (zmul x2.num y2.num) (x1.den * y1.den))
      (zmul (zscale x2.num x1.den) (zscale y2.num y1.den)) := by
    have s1 := zscale_scale (zmul x2.num y2.num) x1.den y1.den
    have s2 := zscale_congr (zeq_symm (zmul_scale_left x2.num y2.num x1.den)) y1.den
    have s3 := zeq_symm (zmul_scale_right (zscale x2.num x1.den) y2.num y1.den)
    exact zeq_trans (zeq_symm s1) (zeq_trans s2 s3)
  exact zeq_trans lhs1 (zeq_trans (zmul_congr hx' hy') (zeq_symm rhs1))

theorem ratAdd_comm (x y : RatQ) : x + y ≐ y + x := by
  change ZEq (zscale (zadd (zscale x.num y.den) (zscale y.num x.den)) (prodDP y x).succ)
             (zscale (zadd (zscale y.num x.den) (zscale x.num y.den)) (prodDP x y).succ)
  rw [prodDP_den y x, prodDP_den x y, Nat.mul_comm y.den x.den]
  exact zscale_congr (zadd_comm _ _) _

theorem ratAdd_assoc (x y z : RatQ) : (x + y) + z ≐ x + (y + z) := by
  change ZEq (zscale (zadd (zscale (zadd (zscale x.num y.den) (zscale y.num x.den)) z.den)
                            (zscale z.num (prodDP x y).succ)) (prodDP x (y + z)).succ)
             (zscale (zadd (zscale x.num (prodDP y z).succ)
                            (zscale (zadd (zscale y.num z.den) (zscale z.num y.den)) x.den))
                     (prodDP (x + y) z).succ)
  rw [prodDP_den x y, prodDP_den x (y + z), prodDP_den y z, prodDP_den (x + y) z]
  change ZEq (zscale (zadd (zscale (zadd (zscale x.num y.den) (zscale y.num x.den)) z.den)
                            (zscale z.num (x.den * y.den))) (x.den * (prodDP y z).succ))
             (zscale (zadd (zscale x.num (y.den * z.den))
                            (zscale (zadd (zscale y.num z.den) (zscale z.num y.den)) x.den))
                     ((prodDP x y).succ * z.den))
  rw [prodDP_den y z, prodDP_den x y, ← nat_mul_assoc x.den y.den z.den]
  apply zscale_congr _ (x.den * y.den * z.den)
  have hl : ZEq (zadd (zscale (zadd (zscale x.num y.den) (zscale y.num x.den)) z.den)
                      (zscale z.num (x.den * y.den)))
                (zadd (zadd (zscale x.num (y.den * z.den)) (zscale y.num (x.den * z.den)))
                      (zscale z.num (x.den * y.den))) :=
    zadd_congr (zeq_trans (zscale_add _ _ _) (zadd_congr (zscale_scale _ _ _) (zscale_scale _ _ _)))
      (zeq_refl _)
  have hr : ZEq (zadd (zscale x.num (y.den * z.den))
                      (zscale (zadd (zscale y.num z.den) (zscale z.num y.den)) x.den))
                (zadd (zscale x.num (y.den * z.den))
                      (zadd (zscale y.num (x.den * z.den)) (zscale z.num (x.den * y.den)))) := by
    apply zadd_congr (zeq_refl _)
    have t := zeq_trans (zscale_add _ _ _) (zadd_congr (zscale_scale y.num z.den x.den) (zscale_scale z.num y.den x.den))
    rw [Nat.mul_comm z.den x.den, Nat.mul_comm y.den x.den] at t
    exact t
  exact zeq_trans hl (zeq_trans (zadd_assoc _ _ _) (zeq_symm hr))

theorem ratAdd_zero (x : RatQ) : x + 0 ≐ x := by
  change ZEq (zscale (zadd (zscale x.num 1) (zscale ⟨0, 0⟩ x.den)) x.den)
             (zscale x.num (prodDP x 0).succ)
  rw [prodDP_den x 0]
  change ZEq (zscale (zadd (zscale x.num 1) (zscale ⟨0, 0⟩ x.den)) x.den)
             (zscale x.num (x.den * 1))
  rw [Nat.mul_one]
  apply zscale_congr _ x.den
  change (x.num.p * 1 + 0 * x.den) + x.num.m = x.num.p + (x.num.m * 1 + 0 * x.den)
  rw [Nat.mul_one, Nat.mul_one, Nat.zero_mul, Nat.add_zero, Nat.add_zero]

theorem ratZero_add (x : RatQ) : 0 + x ≐ x :=
  ratEq_trans (ratAdd_comm 0 x) (ratAdd_zero x)

theorem ratAdd_neg (x : RatQ) : x + (-x) ≐ 0 := by
  change (x.num.p * x.den + x.num.m * x.den) * 1 + 0 * (prodDP x (-x)).succ =
         0 * (prodDP x (-x)).succ + (x.num.m * x.den + x.num.p * x.den) * 1
  rw [Nat.mul_one, Nat.mul_one, Nat.zero_mul, Nat.add_zero, Nat.zero_add]
  exact Nat.add_comm _ _

theorem ratSub_self (x : RatQ) : x - x ≐ 0 := ratAdd_neg x

theorem ratMul_comm (x y : RatQ) : x * y ≐ y * x := by
  change ZEq (zscale (zmul x.num y.num) (prodDP y x).succ)
             (zscale (zmul y.num x.num) (prodDP x y).succ)
  rw [prodDP_den y x, prodDP_den x y, Nat.mul_comm y.den x.den]
  exact zscale_congr (zmul_comm _ _) _

theorem ratMul_assoc (x y z : RatQ) : (x * y) * z ≐ x * (y * z) := by
  change ZEq (zscale (zmul (zmul x.num y.num) z.num) (prodDP x (y * z)).succ)
             (zscale (zmul x.num (zmul y.num z.num)) (prodDP (x * y) z).succ)
  rw [prodDP_den x (y * z), prodDP_den (x * y) z]
  change ZEq (zscale (zmul (zmul x.num y.num) z.num) (x.den * (prodDP y z).succ))
             (zscale (zmul x.num (zmul y.num z.num)) ((prodDP x y).succ * z.den))
  rw [prodDP_den y z, prodDP_den x y, ← nat_mul_assoc x.den y.den z.den]
  exact zscale_congr (zmul_assoc _ _ _) _

theorem ratMul_one (x : RatQ) : x * 1 ≐ x := by
  change ZEq (zscale (zmul x.num ⟨1, 0⟩) x.den) (zscale x.num (prodDP x 1).succ)
  rw [prodDP_den x 1]
  change ZEq (zscale (zmul x.num ⟨1, 0⟩) x.den) (zscale x.num (x.den * 1))
  rw [Nat.mul_one]
  apply zscale_congr _ x.den
  change (x.num.p * 1 + x.num.m * 0) + x.num.m = x.num.p + (x.num.p * 0 + x.num.m * 1)
  rw [Nat.mul_one, Nat.mul_zero, Nat.add_zero, Nat.mul_zero, Nat.mul_one, Nat.zero_add]

theorem ratOne_mul (x : RatQ) : 1 * x ≐ x :=
  ratEq_trans (ratMul_comm 1 x) (ratMul_one x)

theorem ratMul_zero (x : RatQ) : x * 0 ≐ 0 := by
  change (x.num.p * 0 + x.num.m * 0) * 1 + 0 * (prodDP x 0).succ =
         0 * (prodDP x 0).succ + (x.num.p * 0 + x.num.m * 0) * 1
  rw [Nat.mul_zero, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add]

theorem ratZero_mul (x : RatQ) : 0 * x ≐ 0 :=
  ratEq_trans (ratMul_comm 0 x) (ratMul_zero x)

theorem ratMul_add (x y z : RatQ) : x * (y + z) ≐ x * y + x * z := by
  change ZEq (zscale (zmul x.num (zadd (zscale y.num z.den) (zscale z.num y.den)))
                     (prodDP (x * y) (x * z)).succ)
             (zscale (zadd (zscale (zmul x.num y.num) (prodDP x z).succ)
                           (zscale (zmul x.num z.num) (prodDP x y).succ))
                     (prodDP x (y + z)).succ)
  rw [prodDP_den (x * y) (x * z), prodDP_den x (y + z), prodDP_den x z, prodDP_den x y]
  change ZEq (zscale (zmul x.num (zadd (zscale y.num z.den) (zscale z.num y.den)))
                     ((prodDP x y).succ * (prodDP x z).succ))
             (zscale (zadd (zscale (zmul x.num y.num) (x.den * z.den))
                           (zscale (zmul x.num z.num) (x.den * y.den)))
                     (x.den * (prodDP y z).succ))
  rw [prodDP_den x y, prodDP_den x z, prodDP_den y z]
  have lhs1 : ZEq (zscale (zmul x.num (zadd (zscale y.num z.den) (zscale z.num y.den)))
                          ((x.den * y.den) * (x.den * z.den)))
                  (zadd (zscale (zmul x.num y.num) (z.den * ((x.den * y.den) * (x.den * z.den))))
                        (zscale (zmul x.num z.num) (y.den * ((x.den * y.den) * (x.den * z.den))))) := by
    let D := (x.den * y.den) * (x.den * z.den)
    have s1 := zscale_congr (zmul_add_right x.num (zscale y.num z.den) (zscale z.num y.den)) D
    have s2 := zscale_add (zmul x.num (zscale y.num z.den)) (zmul x.num (zscale z.num y.den)) D
    have s3a := zeq_trans (zscale_congr (zmul_scale_right x.num y.num z.den) D) (zscale_scale (zmul x.num y.num) z.den D)
    have s3b := zeq_trans (zscale_congr (zmul_scale_right x.num z.num y.den) D) (zscale_scale (zmul x.num z.num) y.den D)
    exact zeq_trans s1 (zeq_trans s2 (zadd_congr s3a s3b))
  have rhs1 : ZEq (zscale (zadd (zscale (zmul x.num y.num) (x.den * z.den))
                                (zscale (zmul x.num z.num) (x.den * y.den)))
                          (x.den * (y.den * z.den)))
                  (zadd (zscale (zmul x.num y.num) ((x.den * z.den) * (x.den * (y.den * z.den))))
                        (zscale (zmul x.num z.num) ((x.den * y.den) * (x.den * (y.den * z.den))))) :=
    zeq_trans (zscale_add _ _ _) (zadd_congr (zscale_scale _ _ _) (zscale_scale _ _ _))
  have kd1 : z.den * ((x.den * y.den) * (x.den * z.den))
      = (x.den * z.den) * (x.den * (y.den * z.den)) := by
    rw [← nat_mul_assoc z.den (x.den * y.den) (x.den * z.den)]
    rw [Nat.mul_comm (z.den * (x.den * y.den)) (x.den * z.den)]
    rw [Nat.mul_comm z.den (x.den * y.den), nat_mul_assoc x.den y.den z.den]
  have kd2 : y.den * ((x.den * y.den) * (x.den * z.den))
      = (x.den * y.den) * (x.den * (y.den * z.den)) := by
    rw [← nat_mul_assoc y.den (x.den * y.den) (x.den * z.den)]
    rw [Nat.mul_comm y.den (x.den * y.den)]
    rw [nat_mul_assoc (x.den * y.den) y.den (x.den * z.den)]
    rw [← nat_mul_assoc y.den x.den z.den, Nat.mul_comm y.den x.den, nat_mul_assoc x.den y.den z.den]
  rw [kd1, kd2] at lhs1
  exact zeq_trans lhs1 (zeq_symm rhs1)

theorem ratAdd_mul (x y z : RatQ) : (x + y) * z ≐ x * z + y * z :=
  ratEq_trans (ratMul_comm (x + y) z)
    (ratEq_trans (ratMul_add z x y) (ratAdd_congr (ratMul_comm z x) (ratMul_comm z y)))

theorem ratNeg_mul (x y : RatQ) : (-x) * y ≐ -(x * y) := by
  change ZEq (zscale (zmul (zneg x.num) y.num) (prodDP x y).succ)
             (zscale (zneg (zmul x.num y.num)) (prodDP (-x) y).succ)
  have hd : prodDP (-x) y = prodDP x y := rfl
  rw [hd]
  apply zscale_congr _ (prodDP x y).succ
  change (x.num.m * y.num.p + x.num.p * y.num.m) + (x.num.p * y.num.p + x.num.m * y.num.m) =
         (x.num.p * y.num.m + x.num.m * y.num.p) + (x.num.m * y.num.m + x.num.p * y.num.p)
  rw [Nat.add_comm (x.num.m * y.num.p) (x.num.p * y.num.m), Nat.add_comm (x.num.m * y.num.m) (x.num.p * y.num.p)]

theorem ratMul_neg (x y : RatQ) : x * (-y) ≐ -(x * y) :=
  ratEq_trans (ratMul_comm x (-y))
    (ratEq_trans (ratNeg_mul y x) (ratNeg_congr (ratMul_comm y x)))

theorem ratNeg_neg (x : RatQ) : -(-x) ≐ x := rfl

theorem ratNeg_add (x y : RatQ) : -(x + y) ≐ (-x) + (-y) := by
  change ZEq (zscale (zneg (zadd (zscale x.num y.den) (zscale y.num x.den))) (prodDP (-x) (-y)).succ)
             (zscale (zadd (zscale (zneg x.num) y.den) (zscale (zneg y.num) x.den)) (prodDP x y).succ)
  have hd : prodDP (-x) (-y) = prodDP x y := rfl
  rw [hd]
  rfl

theorem ratMul_sub (x y z : RatQ) : x * (y - z) ≐ x * y - x * z :=
  ratEq_trans (ratMul_add x y (-z)) (ratAdd_congr (ratEq_refl _) (ratMul_neg x z))

theorem ratSub_mul (x y z : RatQ) : (x - y) * z ≐ x * z - y * z :=
  ratEq_trans (ratAdd_mul x (-y) z) (ratAdd_congr (ratEq_refl _) (ratNeg_mul y z))

/-! ## Section 4: `RatQ` Order, Positivity, Inverse & Squares (`[]` Axioms) -/

theorem ratLe_refl (x : RatQ) : x ≤ x := Nat.le.refl

theorem ratLe_of_eq {x y : RatQ} (h : x ≐ y) : x ≤ y :=
  Eq.subst (motive := fun t => cross x y ≤ t) h Nat.le.refl

theorem ratLe_trans {x y z : RatQ} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  change x.num.p * y.den + y.num.m * x.den ≤ y.num.p * x.den + x.num.m * y.den at h1
  change y.num.p * z.den + z.num.m * y.den ≤ z.num.p * y.den + y.num.m * z.den at h2
  change x.num.p * z.den + z.num.m * x.den ≤ z.num.p * x.den + x.num.m * z.den
  have m1 : (x.num.p * y.den + y.num.m * x.den) * z.den ≤ (y.num.p * x.den + x.num.m * y.den) * z.den :=
    nat_mul_le_mul_right h1 z.den
  have m2 : (y.num.p * z.den + z.num.m * y.den) * x.den ≤ (z.num.p * y.den + y.num.m * z.den) * x.den :=
    nat_mul_le_mul_right h2 x.den
  have m12 := nat_add_le_add m1 m2
  rw [nat_add_mul, nat_add_mul, nat_add_mul, nat_add_mul] at m12
  have hl : (x.num.p * y.den * z.den + y.num.m * x.den * z.den) +
            (y.num.p * z.den * x.den + z.num.m * y.den * x.den)
          = (x.num.p * z.den + z.num.m * x.den) * y.den +
            (y.num.p * x.den * z.den + y.num.m * x.den * z.den) := by
    rw [nat_add_mul]
    rw [nat_mul_assoc x.num.p y.den z.den, Nat.mul_comm y.den z.den, ← nat_mul_assoc x.num.p z.den y.den]
    rw [nat_mul_assoc z.num.m y.den x.den, Nat.mul_comm y.den x.den, ← nat_mul_assoc z.num.m x.den y.den]
    rw [nat_mul_assoc y.num.p z.den x.den, Nat.mul_comm z.den x.den, ← nat_mul_assoc y.num.p x.den z.den]
    rw [nat_add_swap4 (x.num.p * z.den * y.den) (y.num.m * x.den * z.den)
                      (y.num.p * x.den * z.den) (z.num.m * x.den * y.den)]
    rw [Nat.add_comm (y.num.m * x.den * z.den) (z.num.m * x.den * y.den)]
    rw [nat_add_swap4 (x.num.p * z.den * y.den) (y.num.p * x.den * z.den)
                      (z.num.m * x.den * y.den) (y.num.m * x.den * z.den)]
  have hr : (y.num.p * x.den * z.den + x.num.m * y.den * z.den) +
            (z.num.p * y.den * x.den + y.num.m * z.den * x.den)
          = (z.num.p * x.den + x.num.m * z.den) * y.den +
            (y.num.p * x.den * z.den + y.num.m * x.den * z.den) := by
    rw [nat_add_mul]
    rw [nat_mul_assoc x.num.m y.den z.den, Nat.mul_comm y.den z.den, ← nat_mul_assoc x.num.m z.den y.den]
    rw [nat_mul_assoc z.num.p y.den x.den, Nat.mul_comm y.den x.den, ← nat_mul_assoc z.num.p x.den y.den]
    rw [nat_mul_assoc y.num.m z.den x.den, Nat.mul_comm z.den x.den, ← nat_mul_assoc y.num.m x.den z.den]
    rw [nat_add_swap4 (y.num.p * x.den * z.den) (x.num.m * z.den * y.den)
                      (z.num.p * x.den * y.den) (y.num.m * x.den * z.den)]
    rw [Nat.add_comm (y.num.p * x.den * z.den) (z.num.p * x.den * y.den)]
    rw [nat_add_swap4 (z.num.p * x.den * y.den) (y.num.p * x.den * z.den)
                      (x.num.m * z.den * y.den) (y.num.m * x.den * z.den)]
  rw [hl, hr] at m12
  exact nat_le_of_mul_le_mul_right (den_pos y) (nat_le_of_add_le_add_right m12)

theorem ratLt_of_le_of_lt {x y z : RatQ} (h1 : x ≤ y) (h2 : y < z) : x < z := by
  change x.num.p * y.den + y.num.m * x.den ≤ y.num.p * x.den + x.num.m * y.den at h1
  change y.num.p * z.den + z.num.m * y.den < z.num.p * y.den + y.num.m * z.den at h2
  change x.num.p * z.den + z.num.m * x.den < z.num.p * x.den + x.num.m * z.den
  have m1 : (x.num.p * y.den + y.num.m * x.den) * z.den ≤ (y.num.p * x.den + x.num.m * y.den) * z.den :=
    nat_mul_le_mul_right h1 z.den
  have m2 : (y.num.p * z.den + z.num.m * y.den) * x.den < (z.num.p * y.den + y.num.m * z.den) * x.den :=
    nat_mul_lt_mul_right h2 (den_pos x)
  have m12 : (x.num.p * y.den + y.num.m * x.den) * z.den + (y.num.p * z.den + z.num.m * y.den) * x.den <
             (y.num.p * x.den + x.num.m * y.den) * z.den + (z.num.p * y.den + y.num.m * z.den) * x.den :=
    Nat.le_trans
      (nat_succ_le_succ (nat_add_le_add_right m1 ((y.num.p * z.den + z.num.m * y.den) * x.den)))
      (nat_add_lt_add_left ((y.num.p * x.den + x.num.m * y.den) * z.den) m2)
  rw [nat_add_mul, nat_add_mul, nat_add_mul, nat_add_mul] at m12
  have hl : (x.num.p * y.den * z.den + y.num.m * x.den * z.den) +
            (y.num.p * z.den * x.den + z.num.m * y.den * x.den)
          = (x.num.p * z.den + z.num.m * x.den) * y.den +
            (y.num.p * x.den * z.den + y.num.m * x.den * z.den) := by
    rw [nat_add_mul]
    rw [nat_mul_assoc x.num.p y.den z.den, Nat.mul_comm y.den z.den, ← nat_mul_assoc x.num.p z.den y.den]
    rw [nat_mul_assoc z.num.m y.den x.den, Nat.mul_comm y.den x.den, ← nat_mul_assoc z.num.m x.den y.den]
    rw [nat_mul_assoc y.num.p z.den x.den, Nat.mul_comm z.den x.den, ← nat_mul_assoc y.num.p x.den z.den]
    rw [nat_add_swap4 (x.num.p * z.den * y.den) (y.num.m * x.den * z.den)
                      (y.num.p * x.den * z.den) (z.num.m * x.den * y.den)]
    rw [Nat.add_comm (y.num.m * x.den * z.den) (z.num.m * x.den * y.den)]
    rw [nat_add_swap4 (x.num.p * z.den * y.den) (y.num.p * x.den * z.den)
                      (z.num.m * x.den * y.den) (y.num.m * x.den * z.den)]
  have hr : (y.num.p * x.den * z.den + x.num.m * y.den * z.den) +
            (z.num.p * y.den * x.den + y.num.m * z.den * x.den)
          = (z.num.p * x.den + x.num.m * z.den) * y.den +
            (y.num.p * x.den * z.den + y.num.m * x.den * z.den) := by
    rw [nat_add_mul]
    rw [nat_mul_assoc x.num.m y.den z.den, Nat.mul_comm y.den z.den, ← nat_mul_assoc x.num.m z.den y.den]
    rw [nat_mul_assoc z.num.p y.den x.den, Nat.mul_comm y.den x.den, ← nat_mul_assoc z.num.p x.den y.den]
    rw [nat_mul_assoc y.num.m z.den x.den, Nat.mul_comm z.den x.den, ← nat_mul_assoc y.num.m x.den z.den]
    rw [nat_add_swap4 (y.num.p * x.den * z.den) (x.num.m * z.den * y.den)
                      (z.num.p * x.den * y.den) (y.num.m * x.den * z.den)]
    rw [Nat.add_comm (y.num.p * x.den * z.den) (z.num.p * x.den * y.den)]
    rw [nat_add_swap4 (z.num.p * x.den * y.den) (y.num.p * x.den * z.den)
                      (x.num.m * z.den * y.den) (y.num.m * x.den * z.den)]
  rw [hl, hr] at m12
  exact nat_lt_of_mul_lt_mul_right (nat_lt_of_add_lt_add_right m12)

theorem ratLt_of_lt_of_le {x y z : RatQ} (h1 : x < y) (h2 : y ≤ z) : x < z := by
  change x.num.p * y.den + y.num.m * x.den < y.num.p * x.den + x.num.m * y.den at h1
  change y.num.p * z.den + z.num.m * y.den ≤ z.num.p * y.den + y.num.m * z.den at h2
  change x.num.p * z.den + z.num.m * x.den < z.num.p * x.den + x.num.m * z.den
  have m1 : (x.num.p * y.den + y.num.m * x.den) * z.den < (y.num.p * x.den + x.num.m * y.den) * z.den :=
    nat_mul_lt_mul_right h1 (den_pos z)
  have m2 : (y.num.p * z.den + z.num.m * y.den) * x.den ≤ (z.num.p * y.den + y.num.m * z.den) * x.den :=
    nat_mul_le_mul_right h2 x.den
  have m12 : (x.num.p * y.den + y.num.m * x.den) * z.den + (y.num.p * z.den + z.num.m * y.den) * x.den <
             (y.num.p * x.den + x.num.m * y.den) * z.den + (z.num.p * y.den + y.num.m * z.den) * x.den :=
    Nat.le_trans (nat_add_lt_add_right m1 _) (nat_add_le_add_left _ m2)
  rw [nat_add_mul, nat_add_mul, nat_add_mul, nat_add_mul] at m12
  have hl : (x.num.p * y.den * z.den + y.num.m * x.den * z.den) +
            (y.num.p * z.den * x.den + z.num.m * y.den * x.den)
          = (x.num.p * z.den + z.num.m * x.den) * y.den +
            (y.num.p * x.den * z.den + y.num.m * x.den * z.den) := by
    rw [nat_add_mul]
    rw [nat_mul_assoc x.num.p y.den z.den, Nat.mul_comm y.den z.den, ← nat_mul_assoc x.num.p z.den y.den]
    rw [nat_mul_assoc z.num.m y.den x.den, Nat.mul_comm y.den x.den, ← nat_mul_assoc z.num.m x.den y.den]
    rw [nat_mul_assoc y.num.p z.den x.den, Nat.mul_comm z.den x.den, ← nat_mul_assoc y.num.p x.den z.den]
    rw [nat_add_swap4 (x.num.p * z.den * y.den) (y.num.m * x.den * z.den)
                      (y.num.p * x.den * z.den) (z.num.m * x.den * y.den)]
    rw [Nat.add_comm (y.num.m * x.den * z.den) (z.num.m * x.den * y.den)]
    rw [nat_add_swap4 (x.num.p * z.den * y.den) (y.num.p * x.den * z.den)
                      (z.num.m * x.den * y.den) (y.num.m * x.den * z.den)]
  have hr : (y.num.p * x.den * z.den + x.num.m * y.den * z.den) +
            (z.num.p * y.den * x.den + y.num.m * z.den * x.den)
          = (z.num.p * x.den + x.num.m * z.den) * y.den +
            (y.num.p * x.den * z.den + y.num.m * x.den * z.den) := by
    rw [nat_add_mul]
    rw [nat_mul_assoc x.num.m y.den z.den, Nat.mul_comm y.den z.den, ← nat_mul_assoc x.num.m z.den y.den]
    rw [nat_mul_assoc z.num.p y.den x.den, Nat.mul_comm y.den x.den, ← nat_mul_assoc z.num.p x.den y.den]
    rw [nat_mul_assoc y.num.m z.den x.den, Nat.mul_comm z.den x.den, ← nat_mul_assoc y.num.m x.den z.den]
    rw [nat_add_swap4 (y.num.p * x.den * z.den) (x.num.m * z.den * y.den)
                      (z.num.p * x.den * y.den) (y.num.m * x.den * z.den)]
    rw [Nat.add_comm (y.num.p * x.den * z.den) (z.num.p * x.den * y.den)]
    rw [nat_add_swap4 (z.num.p * x.den * y.den) (y.num.p * x.den * z.den)
                      (x.num.m * z.den * y.den) (y.num.m * x.den * z.den)]
  rw [hl, hr] at m12
  exact nat_lt_of_mul_lt_mul_right (nat_lt_of_add_lt_add_right m12)

theorem ratLe_of_lt {x y : RatQ} (h : x < y) : x ≤ y :=
  Nat.le_trans (Nat.le.step Nat.le.refl) h

theorem ratLe_antisymm {x y : RatQ} (h1 : x ≤ y) (h2 : y ≤ x) : x ≐ y :=
  nat_le_antisymm h1 h2

theorem ratLt_irrefl (x : RatQ) : ¬ (x < x) := nat_lt_irrefl (cross x x)

theorem ratNe_of_lt {x y : RatQ} (h : x < y) : ¬ (x ≐ y) := by
  intro heq
  exact ratLt_irrefl y (ratLt_of_le_of_lt (ratLe_of_eq (ratEq_symm heq)) h)

theorem ratLe_congr {x1 x2 y1 y2 : RatQ} (hx : x1 ≐ x2) (hy : y1 ≐ y2) (h : x1 ≤ y1) : x2 ≤ y2 :=
  ratLe_trans (ratLe_of_eq (ratEq_symm hx)) (ratLe_trans h (ratLe_of_eq hy))

theorem ratLt_congr {x1 x2 y1 y2 : RatQ} (hx : x1 ≐ x2) (hy : y1 ≐ y2) (h : x1 < y1) : x2 < y2 :=
  ratLt_of_lt_of_le (ratLt_of_le_of_lt (ratLe_of_eq (ratEq_symm hx)) h) (ratLe_of_eq hy)

theorem zero_le_iff (x : RatQ) : (0 ≤ x) ↔ x.num.m ≤ x.num.p := by
  constructor
  · intro h
    change 0 * x.den + x.num.m * 1 ≤ x.num.p * 1 + 0 * x.den at h
    rw [Nat.zero_mul, Nat.zero_add, Nat.mul_one, Nat.mul_one, Nat.add_zero] at h
    exact h
  · intro h
    change 0 * x.den + x.num.m * 1 ≤ x.num.p * 1 + 0 * x.den
    rw [Nat.zero_mul, Nat.zero_add, Nat.mul_one, Nat.mul_one, Nat.add_zero]
    exact h

theorem zero_lt_iff (x : RatQ) : (0 < x) ↔ x.num.m < x.num.p := by
  constructor
  · intro h
    change 0 * x.den + x.num.m * 1 < x.num.p * 1 + 0 * x.den at h
    rw [Nat.zero_mul, Nat.zero_add, Nat.mul_one, Nat.mul_one, Nat.add_zero] at h
    exact h
  · intro h
    change 0 * x.den + x.num.m * 1 < x.num.p * 1 + 0 * x.den
    rw [Nat.zero_mul, Nat.zero_add, Nat.mul_one, Nat.mul_one, Nat.add_zero]
    exact h

theorem eq_zero_iff (x : RatQ) : (x ≐ 0) ↔ x.num.p = x.num.m := by
  constructor
  · intro h
    change x.num.p * 1 + 0 * x.den = 0 * x.den + x.num.m * 1 at h
    rw [Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.mul_one, Nat.mul_one] at h
    exact h
  · intro h
    change x.num.p * 1 + 0 * x.den = 0 * x.den + x.num.m * 1
    rw [Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.mul_one, Nat.mul_one]
    exact h

theorem ratAdd_nonneg {x y : RatQ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x + y := by
  have hx' := (zero_le_iff x).mp hx
  have hy' := (zero_le_iff y).mp hy
  apply (zero_le_iff (x + y)).mpr
  change x.num.m * y.den + y.num.m * x.den ≤ x.num.p * y.den + y.num.p * x.den
  exact nat_add_le_add (nat_mul_le_mul_right hx' y.den) (nat_mul_le_mul_right hy' x.den)

theorem ratAdd_pos_left {x y : RatQ} (hx : 0 < x) (hy : 0 ≤ y) : 0 < x + y := by
  have hx' := (zero_lt_iff x).mp hx
  have hy' := (zero_le_iff y).mp hy
  apply (zero_lt_iff (x + y)).mpr
  change x.num.m * y.den + y.num.m * x.den < x.num.p * y.den + y.num.p * x.den
  exact Nat.le_trans (nat_add_lt_add_right (nat_mul_lt_mul_right hx' (den_pos y)) _)
    (nat_add_le_add_left _ (nat_mul_le_mul_right hy' x.den))

theorem ratAdd_pos_right {x y : RatQ} (hx : 0 ≤ x) (hy : 0 < y) : 0 < x + y :=
  ratLt_congr (ratEq_refl 0) (ratAdd_comm y x) (ratAdd_pos_left hy hx)

theorem nat_diff_exists : ∀ (a b : Nat), a ≤ b → ∃ k, a + k = b
  | 0, b, _ => ⟨b, Nat.zero_add b⟩
  | a + 1, 0, h => False.elim (nat_not_succ_le_zero a h)
  | a + 1, b + 1, h =>
    match nat_diff_exists a b (nat_le_of_succ_le_succ h) with
    | ⟨k, hk⟩ => ⟨k, by rw [Nat.add_assoc, Nat.add_comm 1 k, ← Nat.add_assoc]; exact congrArg Nat.succ hk⟩

theorem ratMul_nonneg {x y : RatQ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  have hx' := (zero_le_iff x).mp hx
  have hy' := (zero_le_iff y).mp hy
  match nat_diff_exists x.num.m x.num.p hx', nat_diff_exists y.num.m y.num.p hy' with
  | ⟨a, ha⟩, ⟨b, hb⟩ =>
    apply (zero_le_iff (x * y)).mpr
    change x.num.p * y.num.m + x.num.m * y.num.p ≤ x.num.p * y.num.p + x.num.m * y.num.m
    rw [← ha, ← hb]
    have hL : (x.num.m + a) * y.num.m + x.num.m * (y.num.m + b)
            = (x.num.m * y.num.m + x.num.m * y.num.m) + (x.num.m * b + a * y.num.m) := by
      rw [nat_add_mul x.num.m a y.num.m, Nat.mul_add x.num.m y.num.m b]
      rw [nat_add_swap4, Nat.add_comm (a * y.num.m) (x.num.m * b)]
    have hR : (x.num.m + a) * (y.num.m + b) + x.num.m * y.num.m
            = (x.num.m * y.num.m + x.num.m * y.num.m) + ((x.num.m * b + a * y.num.m) + a * b) := by
      rw [nat_add_mul x.num.m a (y.num.m + b), Nat.mul_add x.num.m y.num.m b, Nat.mul_add a y.num.m b]
      rw [Nat.add_assoc (x.num.m * y.num.m) (x.num.m * b) (a * y.num.m + a * b)]
      rw [Nat.add_assoc (x.num.m * y.num.m) _ (x.num.m * y.num.m)]
      rw [Nat.add_comm (x.num.m * b + (a * y.num.m + a * b)) (x.num.m * y.num.m)]
      rw [← Nat.add_assoc (x.num.m * y.num.m) (x.num.m * y.num.m)]
      rw [← Nat.add_assoc (x.num.m * b) (a * y.num.m) (a * b)]
    rw [hL, hR]
    have h0 := nat_add_le_add_left (x.num.m * b + a * y.num.m) (nat_zero_le (a * b))
    rw [Nat.add_zero] at h0
    exact nat_add_le_add_left (x.num.m * y.num.m + x.num.m * y.num.m) h0

theorem ratMul_pos {x y : RatQ} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  have hx' := (zero_lt_iff x).mp hx
  have hy' := (zero_lt_iff y).mp hy
  match nat_diff_exists (x.num.m + 1) x.num.p hx', nat_diff_exists (y.num.m + 1) y.num.p hy' with
  | ⟨a, ha⟩, ⟨b, hb⟩ =>
    apply (zero_lt_iff (x * y)).mpr
    change x.num.p * y.num.m + x.num.m * y.num.p < x.num.p * y.num.p + x.num.m * y.num.m
    have ha' : x.num.m + (a + 1) = x.num.p := by
      rw [Nat.add_comm a 1, ← Nat.add_assoc]; exact ha
    have hb' : y.num.m + (b + 1) = y.num.p := by
      rw [Nat.add_comm b 1, ← Nat.add_assoc]; exact hb
    rw [← ha', ← hb']
    have hL : (x.num.m + (a + 1)) * y.num.m + x.num.m * (y.num.m + (b + 1))
            = (x.num.m * y.num.m + x.num.m * y.num.m) + (x.num.m * (b + 1) + (a + 1) * y.num.m) := by
      rw [nat_add_mul x.num.m (a + 1) y.num.m, Nat.mul_add x.num.m y.num.m (b + 1)]
      rw [nat_add_swap4, Nat.add_comm ((a + 1) * y.num.m) (x.num.m * (b + 1))]
    have hR : (x.num.m + (a + 1)) * (y.num.m + (b + 1)) + x.num.m * y.num.m
            = (x.num.m * y.num.m + x.num.m * y.num.m) +
              ((x.num.m * (b + 1) + (a + 1) * y.num.m) + (a + 1) * (b + 1)) := by
      rw [nat_add_mul x.num.m (a + 1) (y.num.m + (b + 1)),
          Nat.mul_add x.num.m y.num.m (b + 1), Nat.mul_add (a + 1) y.num.m (b + 1)]
      rw [Nat.add_assoc (x.num.m * y.num.m) (x.num.m * (b + 1)) ((a + 1) * y.num.m + (a + 1) * (b + 1))]
      rw [Nat.add_assoc (x.num.m * y.num.m) _ (x.num.m * y.num.m)]
      rw [Nat.add_comm (x.num.m * (b + 1) + ((a + 1) * y.num.m + (a + 1) * (b + 1))) (x.num.m * y.num.m)]
      rw [← Nat.add_assoc (x.num.m * y.num.m) (x.num.m * y.num.m)]
      rw [← Nat.add_assoc (x.num.m * (b + 1)) ((a + 1) * y.num.m) ((a + 1) * (b + 1))]
    rw [hL, hR]
    have hpos : 0 < (a + 1) * (b + 1) := nat_pos_mul (Nat.zero_lt_succ a) (Nat.zero_lt_succ b)
    have hlt : x.num.m * (b + 1) + (a + 1) * y.num.m + 0 <
               x.num.m * (b + 1) + (a + 1) * y.num.m + (a + 1) * (b + 1) :=
      nat_add_lt_add_left _ hpos
    rw [Nat.add_zero] at hlt
    exact nat_add_lt_add_left _ hlt

theorem ratSq_nonneg (x : RatQ) : 0 ≤ sq x := by
  cases nat_trichotomy x.num.p x.num.m with
  | inl hlt =>
    have hneg : 0 ≤ -x := (zero_le_iff (-x)).mpr (Nat.le_trans (Nat.le.step Nat.le.refl) hlt)
    have hsq : (-x) * (-x) ≐ sq x :=
      ratEq_trans (ratNeg_mul x (-x)) (ratEq_trans (ratNeg_congr (ratMul_neg x x)) (ratNeg_neg (x * x)))
    exact ratLe_congr (ratEq_refl 0) hsq (ratMul_nonneg hneg hneg)
  | inr hrest =>
    cases hrest with
    | inl heq =>
      have hx0 : x ≐ 0 := (eq_zero_iff x).mpr heq
      have hsq0 : sq x ≐ 0 := ratEq_trans (ratMul_congr hx0 hx0) (ratMul_zero 0)
      exact ratLe_of_eq (ratEq_symm hsq0)
    | inr hgt =>
      have hpos : 0 ≤ x := (zero_le_iff x).mpr (Nat.le_trans (Nat.le.step Nat.le.refl) hgt)
      exact ratMul_nonneg hpos hpos

theorem ratSq_pos_of_ne_zero {x : RatQ} (hx : ¬ (x ≐ 0)) : 0 < sq x := by
  cases nat_trichotomy x.num.p x.num.m with
  | inl hlt =>
    have hneg : 0 < -x := (zero_lt_iff (-x)).mpr hlt
    have hsq : (-x) * (-x) ≐ sq x :=
      ratEq_trans (ratNeg_mul x (-x)) (ratEq_trans (ratNeg_congr (ratMul_neg x x)) (ratNeg_neg (x * x)))
    exact ratLt_congr (ratEq_refl 0) hsq (ratMul_pos hneg hneg)
  | inr hrest =>
    cases hrest with
    | inl heq => exact False.elim (hx ((eq_zero_iff x).mpr heq))
    | inr hgt =>
      have hpos : 0 < x := (zero_lt_iff x).mpr hgt
      exact ratMul_pos hpos hpos

theorem ratSq_eq_zero_imp {x : RatQ} (h : sq x ≐ 0) : x ≐ 0 := by
  cases nat_trichotomy x.num.p x.num.m with
  | inl hlt =>
    have hpos : 0 < sq x := ratSq_pos_of_ne_zero (fun hx =>
      nat_lt_irrefl x.num.p (Eq.subst (motive := fun t => x.num.p < t) (Eq.symm ((eq_zero_iff x).mp hx)) hlt))
    exact False.elim (ratNe_of_lt hpos (ratEq_symm h))
  | inr hrest =>
    cases hrest with
    | inl heq => exact (eq_zero_iff x).mpr heq
    | inr hgt =>
      have hpos : 0 < sq x := ratSq_pos_of_ne_zero (fun hx =>
        nat_lt_irrefl x.num.m (Eq.subst (motive := fun t => x.num.m < t) ((eq_zero_iff x).mp hx) hgt))
      exact False.elim (ratNe_of_lt hpos (ratEq_symm h))

theorem ratAdd_eq_zero_left {x y : RatQ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y ≐ 0) : x ≐ 0 := by
  cases nat_trichotomy x.num.p x.num.m with
  | inl hlt =>
    have hle := (zero_le_iff x).mp hx
    exact False.elim (nat_lt_irrefl x.num.p (Nat.le_trans hlt hle))
  | inr hrest =>
    cases hrest with
    | inl heq => exact (eq_zero_iff x).mpr heq
    | inr hgt =>
      have hpos : 0 < x + y := ratAdd_pos_left ((zero_lt_iff x).mpr hgt) hy
      exact False.elim (ratNe_of_lt hpos (ratEq_symm h))

theorem ratAdd_eq_zero_right {x y : RatQ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y ≐ 0) : y ≐ 0 :=
  ratAdd_eq_zero_left hy hx (ratEq_trans (ratAdd_comm y x) h)

theorem zdiff_add_nat : ∀ (m k : Nat), zdiff (m + k) m = Int.ofNat k
  | 0, k => by
    rw [Nat.zero_add]
    cases k with
    | zero => rfl
    | succ k' => rfl
  | m + 1, k => by
    have h1 : m + 1 + k = (m + k) + 1 := by
      rw [Nat.add_assoc m 1 k, Nat.add_comm 1 k, ← Nat.add_assoc]
    rw [h1]
    exact zdiff_add_nat m k

theorem ratMul_inv_of_pos {x : RatQ} (hx : 0 < x) : x * inv x ≐ 1 := by
  have hx' := (zero_lt_iff x).mp hx
  match nat_diff_exists (x.num.m + 1) x.num.p hx' with
  | ⟨k, hk⟩ =>
    have hp : x.num.m + (k + 1) = x.num.p := by
      rw [Nat.add_comm k 1, ← Nat.add_assoc]; exact hk
    have hto : x.num.toInt = Int.ofNat (k + 1) := by
      unfold ZPair.toInt
      rw [← hp]
      exact zdiff_add_nat x.num.m (k + 1)
    have hinv : inv x = ⟨⟨x.den, 0⟩, k⟩ := by
      unfold inv
      rw [hto]
    rw [hinv]
    change (x.num.p * x.den + x.num.m * 0) * 1 + 0 * (prodDP x ⟨⟨x.den, 0⟩, k⟩).succ =
           1 * (prodDP x ⟨⟨x.den, 0⟩, k⟩).succ + (x.num.p * 0 + x.num.m * x.den) * 1
    rw [prodDP_den x ⟨⟨x.den, 0⟩, k⟩]
    change (x.num.p * x.den + x.num.m * 0) * 1 + 0 * (x.den * (k + 1)) =
           1 * (x.den * (k + 1)) + (x.num.p * 0 + x.num.m * x.den) * 1
    rw [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.zero_mul, Nat.add_zero]
    rw [Nat.one_mul, Nat.mul_zero, Nat.zero_add, Nat.mul_one]
    rw [← hp, nat_add_mul, Nat.add_comm (x.num.m * x.den) ((k + 1) * x.den), Nat.mul_comm (k + 1) x.den]

theorem ratInv_congr_pos {x y : RatQ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≐ y) : inv x ≐ inv y := by
  have h1 : inv x ≐ inv x * 1 := ratEq_symm (ratMul_one (inv x))
  have h2 : inv x * 1 ≐ inv x * (y * inv y) := ratMul_congr (ratEq_refl _) (ratEq_symm (ratMul_inv_of_pos hy))
  have h3 : inv x * (y * inv y) ≐ (inv x * y) * inv y := ratEq_symm (ratMul_assoc _ _ _)
  have h4 : (inv x * y) * inv y ≐ (inv x * x) * inv y :=
    ratMul_congr (ratMul_congr (ratEq_refl _) (ratEq_symm hxy)) (ratEq_refl _)
  have h5 : (inv x * x) * inv y ≐ 1 * inv y :=
    ratMul_congr (ratEq_trans (ratMul_comm _ _) (ratMul_inv_of_pos hx)) (ratEq_refl _)
  have h6 : 1 * inv y ≐ inv y := ratOne_mul (inv y)
  exact ratEq_trans h1 (ratEq_trans h2 (ratEq_trans h3 (ratEq_trans h4 (ratEq_trans h5 h6))))

theorem ratInv_mul_pos {x y : RatQ} (hx : 0 < x) (hy : 0 < y) : inv (x * y) ≐ inv x * inv y := by
  have hxy : 0 < x * y := ratMul_pos hx hy
  have h1 : inv (x * y) ≐ inv (x * y) * 1 := ratEq_symm (ratMul_one _)
  have hprod : (x * y) * (inv x * inv y) ≐ 1 := by
    have s1 : (x * y) * (inv x * inv y) ≐ (x * inv x) * (y * inv y) := by
      have t1 := ratMul_assoc (x * y) (inv x) (inv y)
      have t2 := ratMul_assoc x y (inv x)
      have t3 := ratMul_comm y (inv x)
      have t4 := ratEq_symm (ratMul_assoc x (inv x) y)
      have t5 := ratEq_trans (ratEq_trans t2 (ratMul_congr (ratEq_refl x) t3)) t4
      exact ratEq_trans (ratEq_symm t1) (ratEq_trans (ratMul_congr t5 (ratEq_refl (inv y))) (ratMul_assoc (x * inv x) y (inv y)))
    exact ratEq_trans s1 (ratEq_trans (ratMul_congr (ratMul_inv_of_pos hx) (ratMul_inv_of_pos hy)) (ratMul_one 1))
  have h2 : inv (x * y) * 1 ≐ inv (x * y) * ((x * y) * (inv x * inv y)) :=
    ratMul_congr (ratEq_refl _) (ratEq_symm hprod)
  have h3 : inv (x * y) * ((x * y) * (inv x * inv y)) ≐ (inv (x * y) * (x * y)) * (inv x * inv y) :=
    ratEq_symm (ratMul_assoc _ _ _)
  have h4 : (inv (x * y) * (x * y)) * (inv x * inv y) ≐ 1 * (inv x * inv y) :=
    ratMul_congr (ratEq_trans (ratMul_comm _ _) (ratMul_inv_of_pos hxy)) (ratEq_refl _)
  exact ratEq_trans h1 (ratEq_trans h2 (ratEq_trans h3 (ratEq_trans h4 (ratOne_mul _))))

/-! ## Section 5: Finite Sum `finSum` / `total` / `omitSum` Library (`[]` Axioms) -/

theorem finSum_congr : ∀ {k : Nat} {f g : V k}, (∀ j, f j ≐ g j) → finSum k f ≐ finSum k g
  | 0, _, _, _ => ratEq_refl 0
  | k + 1, _, _, h =>
    ratAdd_congr (h ⟨0, Nat.zero_lt_succ k⟩) (finSum_congr (fun i => h i.succ))

theorem total_congr {f g : V n} (h : ∀ j, f j ≐ g j) : total f ≐ total g := finSum_congr h

theorem finSum_zero : ∀ (k : Nat), finSum k (fun _ => 0) ≐ 0
  | 0 => ratEq_refl 0
  | k + 1 => ratEq_trans (ratAdd_congr (ratEq_refl 0) (finSum_zero k)) (ratAdd_zero 0)

theorem finSum_add : ∀ {k : Nat} (f g : V k),
    finSum k (fun j => f j + g j) ≐ finSum k f + finSum k g
  | 0, _, _ => ratEq_symm (ratAdd_zero 0)
  | k + 1, f, g => by
    let a := f ⟨0, Nat.zero_lt_succ k⟩
    let b := g ⟨0, Nat.zero_lt_succ k⟩
    let c := finSum k (fun i => f i.succ)
    let e := finSum k (fun i => g i.succ)
    have ih := finSum_add (fun i => f i.succ) (fun i => g i.succ)
    have h1 : (a + b) + finSum k (fun i => f i.succ + g i.succ) ≐ (a + b) + (c + e) :=
      ratAdd_congr (ratEq_refl (a + b)) ih
    have hswap : (a + b) + (c + e) ≐ (a + c) + (b + e) :=
      ratEq_trans (ratAdd_assoc a b (c + e))
        (ratEq_trans (ratAdd_congr (ratEq_refl a)
          (ratEq_trans (ratEq_symm (ratAdd_assoc b c e))
            (ratEq_trans (ratAdd_congr (ratAdd_comm b c) (ratEq_refl e)) (ratAdd_assoc c b e))))
          (ratEq_symm (ratAdd_assoc a c (b + e))))
    exact ratEq_trans h1 hswap

theorem total_add (f g : V n) : total (fun j => f j + g j) ≐ total f + total g := finSum_add f g

theorem finSum_neg : ∀ {k : Nat} (f : V k), finSum k (fun j => -f j) ≐ -(finSum k f)
  | 0, _ => rfl
  | k + 1, f => by
    change -f ⟨0, Nat.zero_lt_succ k⟩ + finSum k (fun i => -f i.succ) ≐
           -(f ⟨0, Nat.zero_lt_succ k⟩ + finSum k (fun i => f i.succ))
    exact ratEq_trans (ratAdd_congr (ratEq_refl _) (finSum_neg (fun i => f i.succ)))
      (ratEq_symm (ratNeg_add _ _))

theorem total_sub (f g : V n) : total (fun j => f j - g j) ≐ total f - total g :=
  ratEq_trans (total_add f (fun j => -g j)) (ratAdd_congr (ratEq_refl _) (finSum_neg g))

theorem finSum_scale_left : ∀ {k : Nat} (s : RatQ) (f : V k),
    finSum k (fun j => s * f j) ≐ s * finSum k f
  | 0, s, _ => ratEq_symm (ratMul_zero s)
  | k + 1, s, f => by
    change s * f ⟨0, Nat.zero_lt_succ k⟩ + finSum k (fun i => s * f i.succ) ≐
           s * (f ⟨0, Nat.zero_lt_succ k⟩ + finSum k (fun i => f i.succ))
    exact ratEq_trans (ratAdd_congr (ratEq_refl _) (finSum_scale_left s (fun i => f i.succ)))
      (ratEq_symm (ratMul_add s _ _))

theorem total_scale_left (s : RatQ) (f : V n) : total (fun j => s * f j) ≐ s * total f :=
  finSum_scale_left s f

theorem total_scale_right (s : RatQ) (f : V n) : total (fun j => f j * s) ≐ total f * s :=
  ratEq_trans (total_congr (fun j => ratMul_comm (f j) s))
    (ratEq_trans (total_scale_left s f) (ratMul_comm s (total f)))

theorem finSum_swap : ∀ {m k : Nat} (F : Fin m → Fin k → RatQ),
    finSum m (fun i => finSum k (fun j => F i j)) ≐ finSum k (fun j => finSum m (fun i => F i j))
  | 0, k, _ => ratEq_symm (finSum_zero k)
  | m + 1, k, F => by
    change finSum k (fun j => F ⟨0, Nat.zero_lt_succ m⟩ j) +
           finSum m (fun i => finSum k (fun j => F i.succ j)) ≐
           finSum k (fun j => F ⟨0, Nat.zero_lt_succ m⟩ j + finSum m (fun i => F i.succ j))
    exact ratEq_trans
      (ratAdd_congr (ratEq_refl _) (finSum_swap (fun i j => F i.succ j)))
      (ratEq_symm (finSum_add (fun j => F ⟨0, Nat.zero_lt_succ m⟩ j) (fun j => finSum m (fun i => F i.succ j))))

theorem total_swap (F : Fin n → Fin d → RatQ) :
    total (fun i => total (fun j => F i j)) ≐ total (fun j => total (fun i => F i j)) :=
  finSum_swap F

theorem finSum_nonneg : ∀ {k : Nat} {f : V k}, NN f → 0 ≤ finSum k f
  | 0, _, _ => ratLe_refl 0
  | k + 1, _, hf => ratAdd_nonneg (hf ⟨0, Nat.zero_lt_succ k⟩) (finSum_nonneg (fun i => hf i.succ))

theorem total_nonneg {f : V n} (hf : NN f) : 0 ≤ total f := finSum_nonneg hf

theorem finSum_pos_of_pos : ∀ {k : Nat} {f : V (k + 1)}, Pos f → 0 < finSum (k + 1) f
  | 0, _, hf =>
    ratLt_congr (ratEq_refl 0) (ratEq_symm (ratAdd_zero _)) (hf ⟨0, Nat.zero_lt_succ 0⟩)
  | k + 1, _, hf =>
    ratAdd_pos_left (hf ⟨0, Nat.zero_lt_succ (k + 1)⟩)
      (ratLe_of_lt (finSum_pos_of_pos (fun i => hf i.succ)))

theorem finSum_split : ∀ {k : Nat} (j : Fin k) (f : V k),
    finSum k f ≐ f j + finSum k (fun i => if i.val = j.val then 0 else f i)
  | 0, j, _ => nomatch j.isLt
  | k + 1, ⟨0, _⟩, f => by
    change f ⟨0, Nat.zero_lt_succ k⟩ + finSum k (fun i => f i.succ) ≐
           f ⟨0, Nat.zero_lt_succ k⟩ +
             ((if (0 : Nat) = 0 then 0 else f ⟨0, Nat.zero_lt_succ k⟩) +
              finSum k (fun i => if i.succ.val = 0 then 0 else f i.succ))
    have hrest : finSum k (fun i => if i.succ.val = 0 then 0 else f i.succ) ≐ finSum k (fun i => f i.succ) :=
      finSum_congr (fun i => by
        have hne : ¬ (i.val + 1 = 0) := fun h => Nat.noConfusion h
        change (if i.val + 1 = 0 then 0 else f i.succ) ≐ f i.succ
        split
        · rename_i heq; exact False.elim (hne heq)
        · exact ratEq_refl _)
    have hzero : (if (0 : Nat) = 0 then (0 : RatQ) else f ⟨0, Nat.zero_lt_succ k⟩) = 0 := rfl
    rw [hzero]
    exact ratAdd_congr (ratEq_refl _) (ratEq_symm (ratEq_trans (ratZero_add _) hrest))
  | k + 1, ⟨j + 1, hj⟩, f => by
    change f ⟨0, Nat.zero_lt_succ k⟩ + finSum k (fun i => f i.succ) ≐
           f ⟨j + 1, hj⟩ +
             ((if (0 : Nat) = j + 1 then 0 else f ⟨0, Nat.zero_lt_succ k⟩) +
              finSum k (fun i => if i.succ.val = j + 1 then 0 else f i.succ))
    have hne0 : ¬ ((0 : Nat) = j + 1) := fun h => Nat.noConfusion h
    have h0 : (if (0 : Nat) = j + 1 then (0 : RatQ) else f ⟨0, Nat.zero_lt_succ k⟩) = f ⟨0, Nat.zero_lt_succ k⟩ := by
      split
      · rename_i heq; exact False.elim (hne0 heq)
      · rfl
    rw [h0]
    have ih := finSum_split ⟨j, nat_le_of_succ_le_succ hj⟩ (fun i => f i.succ)
    have htail : finSum k (fun i => if i.val = j then 0 else f i.succ) ≐
                 finSum k (fun i => if i.succ.val = j + 1 then 0 else f i.succ) :=
      finSum_congr (fun i => by
        change (if i.val = j then 0 else f i.succ) ≐ (if i.val + 1 = j + 1 then 0 else f i.succ)
        split
        · rename_i h1
          split
          · exact ratEq_refl 0
          · rename_i h2; exact False.elim (h2 (congrArg Nat.succ h1))
        · rename_i h1
          split
          · rename_i h2; exact False.elim (h1 (Nat.succ.inj h2))
          · exact ratEq_refl _)
    have hstep : f ⟨0, Nat.zero_lt_succ k⟩ + finSum k (fun i => f i.succ) ≐
                 f ⟨0, Nat.zero_lt_succ k⟩ + (f ⟨j + 1, hj⟩ + finSum k (fun i => if i.succ.val = j + 1 then 0 else f i.succ)) :=
      ratAdd_congr (ratEq_refl _) (ratEq_trans ih (ratAdd_congr (ratEq_refl _) htail))
    have hswap : f ⟨0, Nat.zero_lt_succ k⟩ + (f ⟨j + 1, hj⟩ + finSum k (fun i => if i.succ.val = j + 1 then 0 else f i.succ)) ≐
                 f ⟨j + 1, hj⟩ + (f ⟨0, Nat.zero_lt_succ k⟩ + finSum k (fun i => if i.succ.val = j + 1 then 0 else f i.succ)) :=
      ratEq_trans (ratEq_symm (ratAdd_assoc _ _ _))
        (ratEq_trans (ratAdd_congr (ratAdd_comm _ _) (ratEq_refl _)) (ratAdd_assoc _ _ _))
    exact ratEq_trans hstep hswap

theorem total_split (j : Fin n) (f : V n) : total f ≐ f j + omitSum j f := finSum_split j f

theorem omitSum_nonneg (j : Fin n) {f : V n} (hf : NN f) : 0 ≤ omitSum j f := by
  apply total_nonneg
  intro k
  change 0 ≤ if k.val = j.val then 0 else f k
  split
  · exact ratLe_refl 0
  · exact hf k

theorem total_pos_of_exists {f : V n} (hf : NN f) (hex : ∃ j, 0 < f j) : 0 < total f := by
  match hex with
  | ⟨j, hj⟩ =>
    exact ratLt_congr (ratEq_refl 0) (ratEq_symm (total_split j f))
      (ratAdd_pos_left hj (omitSum_nonneg j hf))

theorem total_zero_imp_all_zero {f : V n} (hf : NN f) (hz : total f ≐ 0) : ∀ j, f j ≐ 0 := by
  intro j
  exact ratAdd_eq_zero_left (hf j) (omitSum_nonneg j hf)
    (ratEq_trans (ratEq_symm (total_split j f)) hz)

/-! ## Section 6: Reflective Commutative-Ring Normalization (`[]` Axioms) -/

instance : Trans RatEq RatEq RatEq where
  trans := ratEq_trans

theorem ratAdd_left_swap (x a b : RatQ) : a + (x + b) ≐ x + (a + b) := by
  calc a + (x + b)
      ≐ a + (b + x) := ratAdd_congr (ratEq_refl a) (ratAdd_comm x b)
    _ ≐ (a + b) + x := ratEq_symm (ratAdd_assoc a b x)
    _ ≐ x + (a + b) := ratAdd_comm (a + b) x

theorem ratNeg_add_self (x : RatQ) : (-x) + x ≐ 0 :=
  ratEq_trans (ratAdd_comm (-x) x) (ratAdd_neg x)

theorem nat_beq_sound : ∀ (a b : Nat), Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by nomatch h
  | _ + 1, 0, h => by nomatch h
  | a + 1, b + 1, h => congrArg Nat.succ (nat_beq_sound a b h)

abbrev MMon := List Nat

def insertMon (v : Nat) : MMon → MMon
  | [] => [v]
  | w::ws =>
      match Nat.blt v w with
      | true => v::w::ws
      | false => w::insertMon v ws

def sortMon : MMon → MMon
  | [] => []
  | v::vs => insertMon v (sortMon vs)

def monLt : MMon → MMon → Bool
  | [], [] => false
  | [], _::_ => true
  | _::_, [] => false
  | a::as, b::bs =>
      match Nat.beq a b with
      | true => monLt as bs
      | false => Nat.blt a b

def monEq : MMon → MMon → Bool
  | [], [] => true
  | [], _::_ => false
  | _::_, [] => false
  | x::xs, y::ys =>
      match Nat.beq x y with
      | true => monEq xs ys
      | false => false

theorem monEq_sound : ∀ (a b : MMon), monEq a b = true → a = b
  | [], [], _ => rfl
  | [], _::_, h => by nomatch h
  | _::_, [], h => by nomatch h
  | x::xs, y::ys, h => by
    change (match Nat.beq x y with
      | true => monEq xs ys
      | false => false) = true at h
    cases hb : Nat.beq x y
    · rw [hb] at h
      nomatch h
    · rw [hb] at h
      rw [nat_beq_sound x y hb, monEq_sound xs ys h]

inductive RExpr where
  | zero : RExpr
  | one : RExpr
  | var (v : Nat) : RExpr
  | add (a b : RExpr) : RExpr
  | mul (a b : RExpr) : RExpr
  | neg (a : RExpr) : RExpr

def reval (env : Nat → RatQ) : RExpr → RatQ
  | .zero => 0
  | .one => 1
  | .var v => env v
  | .add a b => reval env a + reval env b
  | .mul a b => reval env a * reval env b
  | .neg a => -reval env a

def qmeval (env : Nat → RatQ) : MMon → RatQ
  | [] => 1
  | v::vs => env v * qmeval env vs

theorem qmonInsertEval (env : Nat → RatQ) (v : Nat) (m : MMon) :
    qmeval env (insertMon v m) ≐ env v * qmeval env m := by
  induction m with
  | nil => exact ratEq_refl (env v * 1)
  | cons w ws ih =>
      cases h : Nat.blt v w
      · rw [insertMon, h]
        change qmeval env (w::insertMon v ws) ≐ env v * (env w * qmeval env ws)
        change env w * qmeval env (insertMon v ws) ≐ env v * (env w * qmeval env ws)
        calc env w * qmeval env (insertMon v ws)
            ≐ env w * (env v * qmeval env ws) := ratMul_congr (ratEq_refl _) ih
          _ ≐ (env w * env v) * qmeval env ws := ratEq_symm (ratMul_assoc _ _ _)
          _ ≐ (env v * env w) * qmeval env ws := ratMul_congr (ratMul_comm _ _) (ratEq_refl _)
          _ ≐ env v * (env w * qmeval env ws) := ratMul_assoc _ _ _
      · rw [insertMon, h]
        exact ratEq_refl _

theorem qmonSortEval (env : Nat → RatQ) (m : MMon) :
    qmeval env (sortMon m) ≐ qmeval env m := by
  induction m with
  | nil => exact ratEq_refl 1
  | cons v vs ih =>
      calc qmeval env (sortMon (v::vs))
          ≐ env v * qmeval env (sortMon vs) := qmonInsertEval env v (sortMon vs)
        _ ≐ env v * qmeval env vs := ratMul_congr (ratEq_refl _) ih
        _ ≐ qmeval env (v::vs) := ratEq_refl _

theorem qmonAppendEval (env : Nat → RatQ) (m₁ m₂ : MMon) :
    qmeval env (m₁ ++ m₂) ≐ qmeval env m₁ * qmeval env m₂ := by
  induction m₁ with
  | nil =>
      calc qmeval env ([] ++ m₂)
          ≐ qmeval env m₂ := ratEq_refl _
        _ ≐ 1 * qmeval env m₂ := ratEq_symm (ratOne_mul _)
        _ ≐ qmeval env [] * qmeval env m₂ := ratEq_refl _
  | cons v vs ih =>
      calc qmeval env ((v::vs) ++ m₂)
          ≐ env v * qmeval env (vs ++ m₂) := ratEq_refl _
        _ ≐ env v * (qmeval env vs * qmeval env m₂) := ratMul_congr (ratEq_refl _) ih
        _ ≐ (env v * qmeval env vs) * qmeval env m₂ := ratEq_symm (ratMul_assoc _ _ _)
        _ ≐ qmeval env (v::vs) * qmeval env m₂ := ratEq_refl _

inductive Sign where
  | pos : Sign
  | neg : Sign

def signFlip : Sign → Sign
  | .pos => .neg
  | .neg => .pos

def signMul : Sign → Sign → Sign
  | .pos, .pos => .pos
  | .neg, .neg => .pos
  | .pos, .neg => .neg
  | .neg, .pos => .neg

structure SMon where
  sign : Sign
  vars : MMon

def smeval (env : Nat → RatQ) (x : SMon) : RatQ :=
  match x.sign with
  | .pos => qmeval env x.vars
  | .neg => -qmeval env x.vars

def speval (env : Nat → RatQ) : List SMon → RatQ
  | [] => 0
  | x::xs => smeval env x + speval env xs

theorem speval_append (env : Nat → RatQ) (p q : List SMon) :
    speval env (p ++ q) ≐ speval env p + speval env q := by
  induction p with
  | nil =>
      calc speval env ([] ++ q)
          ≐ speval env q := ratEq_refl _
        _ ≐ 0 + speval env q := ratEq_symm (ratZero_add _)
        _ ≐ speval env [] + speval env q := ratEq_refl _
  | cons x xs ih =>
      calc speval env ((x::xs) ++ q)
          ≐ smeval env x + speval env (xs ++ q) := ratEq_refl _
        _ ≐ smeval env x + (speval env xs + speval env q) := ratAdd_congr (ratEq_refl _) ih
        _ ≐ (smeval env x + speval env xs) + speval env q := ratEq_symm (ratAdd_assoc _ _ _)
        _ ≐ speval env (x::xs) + speval env q := ratEq_refl _

def sflip (x : SMon) : SMon := ⟨signFlip x.sign, x.vars⟩

theorem smeval_flip (env : Nat → RatQ) (x : SMon) :
    smeval env (sflip x) ≐ -smeval env x := by
  cases x with
  | mk p vars =>
    cases p
    · exact ratEq_refl _
    · change qmeval env vars ≐ -(-qmeval env vars)
      exact ratEq_symm (ratNeg_neg _)

theorem flipPolyEval (env : Nat → RatQ) (p : List SMon) :
    speval env (p.map sflip) ≐ -speval env p := by
  induction p with
  | nil => exact ratEq_refl 0
  | cons x xs ih =>
      calc speval env ((x::xs).map sflip)
          ≐ smeval env (sflip x) + speval env (xs.map sflip) := ratEq_refl _
        _ ≐ (-smeval env x) + (-speval env xs) := ratAdd_congr (smeval_flip env x) ih
        _ ≐ -(smeval env x + speval env xs) := ratEq_symm (ratNeg_add _ _)
        _ ≐ -speval env (x::xs) := ratEq_refl _

def smulMon (x y : SMon) : SMon := ⟨signMul x.sign y.sign, x.vars ++ y.vars⟩

theorem smeval_mulMon (env : Nat → RatQ) (x y : SMon) :
    smeval env (smulMon x y) ≐ smeval env x * smeval env y := by
  cases x with
  | mk px vx =>
    cases y with
    | mk py vy =>
      cases px <;> cases py
      · change qmeval env (vx ++ vy) ≐ qmeval env vx * qmeval env vy
        exact qmonAppendEval env vx vy
      · change -qmeval env (vx ++ vy) ≐ qmeval env vx * (-qmeval env vy)
        calc -qmeval env (vx ++ vy)
            ≐ -(qmeval env vx * qmeval env vy) := ratNeg_congr (qmonAppendEval env vx vy)
          _ ≐ qmeval env vx * (-qmeval env vy) := ratEq_symm (ratMul_neg _ _)
      · change -qmeval env (vx ++ vy) ≐ (-qmeval env vx) * qmeval env vy
        calc -qmeval env (vx ++ vy)
            ≐ -(qmeval env vx * qmeval env vy) := ratNeg_congr (qmonAppendEval env vx vy)
          _ ≐ (-qmeval env vx) * qmeval env vy := ratEq_symm (ratNeg_mul _ _)
      · change qmeval env (vx ++ vy) ≐ (-qmeval env vx) * (-qmeval env vy)
        calc qmeval env (vx ++ vy)
            ≐ qmeval env vx * qmeval env vy := qmonAppendEval env vx vy
          _ ≐ -((-qmeval env vx) * qmeval env vy) := by
              calc qmeval env vx * qmeval env vy
                  ≐ -(-(qmeval env vx * qmeval env vy)) := ratEq_symm (ratNeg_neg _)
                _ ≐ -((-qmeval env vx) * qmeval env vy) := ratNeg_congr (ratEq_symm (ratNeg_mul _ _))
          _ ≐ (-qmeval env vx) * (-qmeval env vy) := ratEq_symm (ratMul_neg _ _)

theorem smulMonPolyEval (env : Nat → RatQ) (x : SMon) (p : List SMon) :
    speval env (p.map (smulMon x)) ≐ smeval env x * speval env p := by
  induction p with
  | nil =>
      calc speval env ([].map (smulMon x))
          ≐ 0 := ratEq_refl 0
        _ ≐ smeval env x * 0 := ratEq_symm (ratMul_zero _)
        _ ≐ smeval env x * speval env [] := ratEq_refl _
  | cons y ys ih =>
      calc speval env ((y::ys).map (smulMon x))
          ≐ smeval env (smulMon x y) + speval env (ys.map (smulMon x)) := ratEq_refl _
        _ ≐ (smeval env x * smeval env y) + smeval env x * speval env ys :=
            ratAdd_congr (smeval_mulMon env x y) ih
        _ ≐ smeval env x * (smeval env y + speval env ys) := ratEq_symm (ratMul_add _ _ _)
        _ ≐ smeval env x * speval env (y::ys) := ratEq_refl _

def smulPoly : List SMon → List SMon → List SMon
  | [], _ => []
  | x::xs, q => q.map (smulMon x) ++ smulPoly xs q

theorem smulPolyEval (env : Nat → RatQ) (p q : List SMon) :
    speval env (smulPoly p q) ≐ speval env p * speval env q := by
  induction p with
  | nil =>
      calc speval env (smulPoly [] q)
          ≐ 0 := ratEq_refl 0
        _ ≐ 0 * speval env q := ratEq_symm (ratZero_mul _)
        _ ≐ speval env [] * speval env q := ratEq_refl _
  | cons x xs ih =>
      calc speval env (smulPoly (x::xs) q)
          ≐ speval env (q.map (smulMon x)) + speval env (smulPoly xs q) := speval_append env _ _
        _ ≐ (smeval env x * speval env q) + (speval env xs * speval env q) :=
            ratAdd_congr (smulMonPolyEval env x q) ih
        _ ≐ (smeval env x + speval env xs) * speval env q := ratEq_symm (ratAdd_mul _ _ _)
        _ ≐ speval env (x::xs) * speval env q := ratEq_refl _

def rexpand : RExpr → List SMon
  | .zero => []
  | .one => [⟨.pos, []⟩]
  | .var v => [⟨.pos, [v]⟩]
  | .add a b => rexpand a ++ rexpand b
  | .mul a b => smulPoly (rexpand a) (rexpand b)
  | .neg a => (rexpand a).map sflip

theorem rexpandEval (env : Nat → RatQ) (e : RExpr) :
    speval env (rexpand e) ≐ reval env e := by
  induction e with
  | zero => exact ratEq_refl 0
  | one =>
      calc speval env (rexpand .one)
          ≐ 1 + 0 := ratEq_refl _
        _ ≐ 1 := ratAdd_zero 1
        _ ≐ reval env .one := ratEq_refl _
  | var v =>
      calc speval env (rexpand (.var v))
          ≐ (env v * 1) + 0 := ratEq_refl _
        _ ≐ env v * 1 := ratAdd_zero _
        _ ≐ env v := ratMul_one _
        _ ≐ reval env (.var v) := ratEq_refl _
  | add a b iha ihb =>
      calc speval env (rexpand (.add a b))
          ≐ speval env (rexpand a) + speval env (rexpand b) := speval_append env _ _
        _ ≐ reval env a + reval env b := ratAdd_congr iha ihb
        _ ≐ reval env (.add a b) := ratEq_refl _
  | mul a b iha ihb =>
      calc speval env (rexpand (.mul a b))
          ≐ speval env (rexpand a) * speval env (rexpand b) := smulPolyEval env _ _
        _ ≐ reval env a * reval env b := ratMul_congr iha ihb
        _ ≐ reval env (.mul a b) := ratEq_refl _
  | neg a ih =>
      calc speval env (rexpand (.neg a))
          ≐ -speval env (rexpand a) := flipPolyEval env _
        _ ≐ -reval env a := ratNeg_congr ih
        _ ≐ reval env (.neg a) := ratEq_refl _

def ssortVars (x : SMon) : SMon := ⟨x.sign, sortMon x.vars⟩

theorem smeval_ssortVars (env : Nat → RatQ) (x : SMon) :
    smeval env (ssortVars x) ≐ smeval env x := by
  cases x with
  | mk p vars =>
    cases p
    · exact qmonSortEval env vars
    · exact ratNeg_congr (qmonSortEval env vars)

theorem sortVarsPolyEval (env : Nat → RatQ) (p : List SMon) :
    speval env (p.map ssortVars) ≐ speval env p := by
  induction p with
  | nil => exact ratEq_refl 0
  | cons x xs ih =>
      exact ratAdd_congr (smeval_ssortVars env x) ih

def smonLt (x y : SMon) : Bool :=
  match monEq x.vars y.vars with
  | true =>
      match x.sign with
      | .neg =>
          match y.sign with
          | .pos => true
          | .neg => false
      | .pos => false
  | false => monLt x.vars y.vars

def insertSPoly (x : SMon) : List SMon → List SMon
  | [] => [x]
  | y::ys =>
      match smonLt x y with
      | true => x::y::ys
      | false => y::insertSPoly x ys

def sortSPoly : List SMon → List SMon
  | [] => []
  | x::xs => insertSPoly x (sortSPoly xs)

theorem insertSPolyEval (env : Nat → RatQ) (x : SMon) (p : List SMon) :
    speval env (insertSPoly x p) ≐ smeval env x + speval env p := by
  induction p with
  | nil => exact ratEq_refl _
  | cons y ys ih =>
      cases h : smonLt x y
      · rw [insertSPoly, h]
        change smeval env y + speval env (insertSPoly x ys) ≐
               smeval env x + (smeval env y + speval env ys)
        calc smeval env y + speval env (insertSPoly x ys)
            ≐ smeval env y + (smeval env x + speval env ys) := ratAdd_congr (ratEq_refl _) ih
          _ ≐ smeval env x + (smeval env y + speval env ys) := ratAdd_left_swap _ _ _
      · rw [insertSPoly, h]
        exact ratEq_refl _

theorem sortSPolyEval (env : Nat → RatQ) (p : List SMon) :
    speval env (sortSPoly p) ≐ speval env p := by
  induction p with
  | nil => exact ratEq_refl 0
  | cons x xs ih =>
      calc speval env (sortSPoly (x::xs))
          ≐ smeval env x + speval env (sortSPoly xs) := insertSPolyEval env x _
        _ ≐ smeval env x + speval env xs := ratAdd_congr (ratEq_refl _) ih
        _ ≐ speval env (x::xs) := ratEq_refl _

def cancelPush (x : SMon) : List SMon → List SMon
  | [] => [x]
  | y::ys =>
      match monEq x.vars y.vars with
      | false => x::y::ys
      | true =>
          match x.sign with
          | .pos =>
              match y.sign with
              | .neg => ys
              | .pos => x::y::ys
          | .neg =>
              match y.sign with
              | .pos => ys
              | .neg => x::y::ys

theorem smeval_add_opposite (env : Nat → RatQ) (x y : SMon)
    (hv : x.vars = y.vars)
    (hp : (x.sign = .pos ∧ y.sign = .neg) ∨ (x.sign = .neg ∧ y.sign = .pos)) :
    smeval env x + smeval env y ≐ 0 := by
  cases hp with
  | inl hpp =>
      cases x with
      | mk px vx =>
        cases y with
        | mk py vy =>
          have hpx : px = .pos := hpp.left
          have hpy : py = .neg := hpp.right
          have hvars : vx = vy := hv
          rw [hpx, hpy]
          change qmeval env vx + (-qmeval env vy) ≐ 0
          rw [← hvars]
          exact ratAdd_neg (qmeval env vx)
  | inr hpp =>
      cases x with
      | mk px vx =>
        cases y with
        | mk py vy =>
          have hpx : px = .neg := hpp.left
          have hpy : py = .pos := hpp.right
          have hvars : vx = vy := hv
          rw [hpx, hpy]
          change (-qmeval env vx) + qmeval env vy ≐ 0
          rw [← hvars]
          exact ratNeg_add_self (qmeval env vx)

theorem cancelPushEval (env : Nat → RatQ) (x : SMon) (p : List SMon) :
    speval env (cancelPush x p) ≐ smeval env x + speval env p := by
  cases p with
  | nil => exact ratEq_refl _
  | cons y ys =>
      cases heq : monEq x.vars y.vars
      · rw [cancelPush, heq]
        exact ratEq_refl _
      · rw [cancelPush, heq]
        have hv0 := monEq_sound x.vars y.vars heq
        cases x with
        | mk px vx =>
          cases y with
          | mk py vy =>
            have hv : vx = vy := hv0
            cases px <;> cases py
            · change speval env ((⟨.pos, vx⟩ : SMon)::(⟨.pos, vy⟩ : SMon)::ys) ≐
                    smeval env ⟨.pos, vx⟩ + speval env ((⟨.pos, vy⟩ : SMon)::ys)
              exact ratEq_refl _
            · change speval env ys ≐
                    smeval env ⟨.pos, vx⟩ + speval env ((⟨.neg, vy⟩ : SMon)::ys)
              rw [hv]
              change speval env ys ≐ qmeval env vy + ((-qmeval env vy) + speval env ys)
              have hz : qmeval env vy + (-qmeval env vy) ≐ 0 := ratAdd_neg _
              calc speval env ys
                  ≐ 0 + speval env ys := ratEq_symm (ratZero_add _)
                _ ≐ (qmeval env vy + (-qmeval env vy)) + speval env ys :=
                    ratAdd_congr (ratEq_symm hz) (ratEq_refl _)
                _ ≐ qmeval env vy + ((-qmeval env vy) + speval env ys) :=
                    ratAdd_assoc _ _ _
            · change speval env ys ≐
                    smeval env ⟨.neg, vx⟩ + speval env ((⟨.pos, vy⟩ : SMon)::ys)
              rw [hv]
              change speval env ys ≐ (-qmeval env vy) + (qmeval env vy + speval env ys)
              have hz : (-qmeval env vy) + qmeval env vy ≐ 0 := ratNeg_add_self _
              calc speval env ys
                  ≐ 0 + speval env ys := ratEq_symm (ratZero_add _)
                _ ≐ ((-qmeval env vy) + qmeval env vy) + speval env ys :=
                    ratAdd_congr (ratEq_symm hz) (ratEq_refl _)
                _ ≐ (-qmeval env vy) + (qmeval env vy + speval env ys) :=
                    ratAdd_assoc _ _ _
            · change speval env ((⟨.neg, vx⟩ : SMon)::(⟨.neg, vy⟩ : SMon)::ys) ≐
                    smeval env ⟨.neg, vx⟩ + speval env ((⟨.neg, vy⟩ : SMon)::ys)
              exact ratEq_refl _

def cancelAux : List SMon → List SMon → List SMon
  | [], acc => acc
  | x::xs, acc => cancelAux xs (cancelPush x acc)

theorem cancelAuxEval (env : Nat → RatQ) (p acc : List SMon) :
    speval env (cancelAux p acc) ≐ speval env p + speval env acc := by
  induction p generalizing acc with
  | nil =>
      calc speval env (cancelAux [] acc)
          ≐ speval env acc := ratEq_refl _
        _ ≐ 0 + speval env acc := ratEq_symm (ratZero_add _)
        _ ≐ speval env [] + speval env acc := ratEq_refl _
  | cons x xs ih =>
      calc speval env (cancelAux (x::xs) acc)
          ≐ speval env (cancelAux xs (cancelPush x acc)) := ratEq_refl _
        _ ≐ speval env xs + speval env (cancelPush x acc) := ih _
        _ ≐ speval env xs + (smeval env x + speval env acc) :=
            ratAdd_congr (ratEq_refl _) (cancelPushEval env x acc)
        _ ≐ smeval env x + (speval env xs + speval env acc) := ratAdd_left_swap _ _ _
        _ ≐ (smeval env x + speval env xs) + speval env acc := ratEq_symm (ratAdd_assoc _ _ _)
        _ ≐ speval env (x::xs) + speval env acc := ratEq_refl _

def normRExpr (e : RExpr) : List SMon :=
  cancelAux (sortSPoly ((rexpand e).map ssortVars)) []

theorem normRExprEval (env : Nat → RatQ) (e : RExpr) :
    speval env (normRExpr e) ≐ reval env e := by
  calc speval env (normRExpr e)
      ≐ speval env (sortSPoly ((rexpand e).map ssortVars)) + speval env [] :=
        cancelAuxEval env _ []
    _ ≐ speval env (sortSPoly ((rexpand e).map ssortVars)) + 0 := ratEq_refl _
    _ ≐ speval env (sortSPoly ((rexpand e).map ssortVars)) := ratAdd_zero _
    _ ≐ speval env ((rexpand e).map ssortVars) := sortSPolyEval env _
    _ ≐ speval env (rexpand e) := sortVarsPolyEval env _
    _ ≐ reval env e := rexpandEval env e

theorem rexprEqOfNorm (env : Nat → RatQ) (a b : RExpr)
    (h : normRExpr a = normRExpr b) : reval env a ≐ reval env b := by
  have ha := normRExprEval env a
  have hb := normRExprEval env b
  have hs : speval env (normRExpr a) ≐ speval env (normRExpr b) := by
    rw [h]
    exact ratEq_refl _
  exact ratEq_trans (ratEq_symm ha) (ratEq_trans hs hb)


theorem ring_sq_mul (x y : RatQ) : sq (x*y) ≐ sq x * sq y := by
  change reval (fun
    | 0 => x
    | 1 => y
    | _ => 0) ((.mul ((.mul (.var 0) (.var 1))) ((.mul (.var 0) (.var 1))))) ≐ reval (fun
    | 0 => x
    | 1 => y
    | _ => 0) ((.mul ((.mul (.var 0) (.var 0))) ((.mul (.var 1) (.var 1)))))
  exact rexprEqOfNorm (fun
    | 0 => x
    | 1 => y
    | _ => 0) ((.mul ((.mul (.var 0) (.var 1))) ((.mul (.var 0) (.var 1))))) ((.mul ((.mul (.var 0) (.var 0))) ((.mul (.var 1) (.var 1))))) rfl

theorem ring_shift_point (w v t : RatQ) : w*sq (v+t) ≐ w*sq v + 2*t*(w*v) + sq t*w := by
  change reval (fun
    | 0 => w
    | 1 => v
    | 2 => t
    | _ => 0) ((.mul (.var 0) ((.mul ((.add (.var 1) (.var 2))) ((.add (.var 1) (.var 2))))))) ≐ reval (fun
    | 0 => w
    | 1 => v
    | 2 => t
    | _ => 0) ((.add ((.add ((.mul (.var 0) ((.mul (.var 1) (.var 1))))) ((.mul ((.mul ((.add .one .one)) (.var 2))) ((.mul (.var 0) (.var 1))))))) ((.mul ((.mul (.var 2) (.var 2))) (.var 0)))))
  exact rexprEqOfNorm (fun
    | 0 => w
    | 1 => v
    | 2 => t
    | _ => 0) ((.mul (.var 0) ((.mul ((.add (.var 1) (.var 2))) ((.add (.var 1) (.var 2))))))) ((.add ((.add ((.mul (.var 0) ((.mul (.var 1) (.var 1))))) ((.mul ((.mul ((.add .one .one)) (.var 2))) ((.mul (.var 0) (.var 1))))))) ((.mul ((.mul (.var 2) (.var 2))) (.var 0))))) rfl

theorem ring_center_point (w v m : RatQ) : w*sq (v-m) ≐ w*sq v - 2*m*(w*v) + sq m*w := by
  change reval (fun
    | 0 => w
    | 1 => v
    | 2 => m
    | _ => 0) ((.mul (.var 0) ((.mul ((.add (.var 1) ((.neg (.var 2))))) ((.add (.var 1) ((.neg (.var 2))))))))) ≐ reval (fun
    | 0 => w
    | 1 => v
    | 2 => m
    | _ => 0) ((.add ((.add ((.mul (.var 0) ((.mul (.var 1) (.var 1))))) ((.neg ((.mul ((.mul ((.add .one .one)) (.var 2))) ((.mul (.var 0) (.var 1))))))))) ((.mul ((.mul (.var 2) (.var 2))) (.var 0)))))
  exact rexprEqOfNorm (fun
    | 0 => w
    | 1 => v
    | 2 => m
    | _ => 0) ((.mul (.var 0) ((.mul ((.add (.var 1) ((.neg (.var 2))))) ((.add (.var 1) ((.neg (.var 2))))))))) ((.add ((.add ((.mul (.var 0) ((.mul (.var 1) (.var 1))))) ((.neg ((.mul ((.mul ((.add .one .one)) (.var 2))) ((.mul (.var 0) (.var 1))))))))) ((.mul ((.mul (.var 2) (.var 2))) (.var 0))))) rfl

theorem ring_add_noise_shift (N B L Q : RatQ) : N+(B+L+Q) ≐ (N+B)+L+Q := by
  change reval (fun
    | 0 => N
    | 1 => B
    | 2 => L
    | 3 => Q
    | _ => 0) ((.add (.var 0) ((.add ((.add (.var 1) (.var 2))) (.var 3))))) ≐ reval (fun
    | 0 => N
    | 1 => B
    | 2 => L
    | 3 => Q
    | _ => 0) ((.add ((.add ((.add (.var 0) (.var 1))) (.var 2))) (.var 3)))
  exact rexprEqOfNorm (fun
    | 0 => N
    | 1 => B
    | 2 => L
    | 3 => Q
    | _ => 0) ((.add (.var 0) ((.add ((.add (.var 1) (.var 2))) (.var 3))))) ((.add ((.add ((.add (.var 0) (.var 1))) (.var 2))) (.var 3))) rfl

theorem ring_second_diff (E M T c : RatQ) : (E + 2*c*M + sq c*T) + (E + 2*(-c)*M + sq (-c)*T) - 2*E ≐ 2*sq c*T := by
  change reval (fun
    | 0 => E
    | 1 => M
    | 2 => T
    | 3 => c
    | _ => 0) ((.add ((.add ((.add ((.add (.var 0) ((.mul ((.mul ((.add .one .one)) (.var 3))) (.var 1))))) ((.mul ((.mul (.var 3) (.var 3))) (.var 2))))) ((.add ((.add (.var 0) ((.mul ((.mul ((.add .one .one)) ((.neg (.var 3))))) (.var 1))))) ((.mul ((.mul ((.neg (.var 3))) ((.neg (.var 3))))) (.var 2))))))) ((.neg ((.mul ((.add .one .one)) (.var 0))))))) ≐ reval (fun
    | 0 => E
    | 1 => M
    | 2 => T
    | 3 => c
    | _ => 0) ((.mul ((.mul ((.add .one .one)) ((.mul (.var 3) (.var 3))))) (.var 2)))
  exact rexprEqOfNorm (fun
    | 0 => E
    | 1 => M
    | 2 => T
    | 3 => c
    | _ => 0) ((.add ((.add ((.add ((.add (.var 0) ((.mul ((.mul ((.add .one .one)) (.var 3))) (.var 1))))) ((.mul ((.mul (.var 3) (.var 3))) (.var 2))))) ((.add ((.add (.var 0) ((.mul ((.mul ((.add .one .one)) ((.neg (.var 3))))) (.var 1))))) ((.mul ((.mul ((.neg (.var 3))) ((.neg (.var 3))))) (.var 2))))))) ((.neg ((.mul ((.add .one .one)) (.var 0))))))) ((.mul ((.mul ((.add .one .one)) ((.mul (.var 3) (.var 3))))) (.var 2))) rfl

theorem ring_cancel_add (x y : RatQ) : (x+y)-x ≐ y := by
  change reval (fun
    | 0 => x
    | 1 => y
    | _ => 0) ((.add ((.add (.var 0) (.var 1))) ((.neg (.var 0))))) ≐ reval (fun
    | 0 => x
    | 1 => y
    | _ => 0) (.var 1)
  exact rexprEqOfNorm (fun
    | 0 => x
    | 1 => y
    | _ => 0) ((.add ((.add (.var 0) (.var 1))) ((.neg (.var 0))))) (.var 1) rfl

theorem ring_center_shift (v m c : RatQ) : (v+c)-(m+c) ≐ v-m := by
  change reval (fun
    | 0 => v
    | 1 => m
    | 2 => c
    | _ => 0) ((.add ((.add (.var 0) (.var 2))) ((.neg ((.add (.var 1) (.var 2))))))) ≐ reval (fun
    | 0 => v
    | 1 => m
    | 2 => c
    | _ => 0) ((.add (.var 0) ((.neg (.var 1)))))
  exact rexprEqOfNorm (fun
    | 0 => v
    | 1 => m
    | 2 => c
    | _ => 0) ((.add ((.add (.var 0) (.var 2))) ((.neg ((.add (.var 1) (.var 2))))))) ((.add (.var 0) ((.neg (.var 1))))) rfl

theorem ring_inv_reorder (s e is it : RatQ) : (s*e)*(is*it) ≐ (s*is)*(e*it) := by
  change reval (fun
    | 0 => s
    | 1 => e
    | 2 => is
    | 3 => it
    | _ => 0) ((.mul ((.mul (.var 0) (.var 1))) ((.mul (.var 2) (.var 3))))) ≐ reval (fun
    | 0 => s
    | 1 => e
    | 2 => is
    | 3 => it
    | _ => 0) ((.mul ((.mul (.var 0) (.var 2))) ((.mul (.var 1) (.var 3)))))
  exact rexprEqOfNorm (fun
    | 0 => s
    | 1 => e
    | 2 => is
    | 3 => it
    | _ => 0) ((.mul ((.mul (.var 0) (.var 1))) ((.mul (.var 2) (.var 3))))) ((.mul ((.mul (.var 0) (.var 2))) ((.mul (.var 1) (.var 3))))) rfl

theorem ring_mul_inv_right (c y iy : RatQ) : (c*y)*iy ≐ c*(y*iy) := by
  change reval (fun
    | 0 => c
    | 1 => y
    | 2 => iy
    | _ => 0) ((.mul ((.mul (.var 0) (.var 1))) (.var 2))) ≐ reval (fun
    | 0 => c
    | 1 => y
    | 2 => iy
    | _ => 0) ((.mul (.var 0) ((.mul (.var 1) (.var 2)))))
  exact rexprEqOfNorm (fun
    | 0 => c
    | 1 => y
    | 2 => iy
    | _ => 0) ((.mul ((.mul (.var 0) (.var 1))) (.var 2))) ((.mul (.var 0) ((.mul (.var 1) (.var 2))))) rfl

theorem ring_uA_expand (a n u : RatQ) : sq a*(n+(1-2*a)*u) ≐ sq a*n + sq a*(1-2*a)*u := by
  change reval (fun
    | 0 => a
    | 1 => n
    | 2 => u
    | _ => 0) ((.mul ((.mul (.var 0) (.var 0))) ((.add (.var 1) ((.mul ((.add .one ((.neg ((.mul ((.add .one .one)) (.var 0))))))) (.var 2))))))) ≐ reval (fun
    | 0 => a
    | 1 => n
    | 2 => u
    | _ => 0) ((.add ((.mul ((.mul (.var 0) (.var 0))) (.var 1))) ((.mul ((.mul ((.mul (.var 0) (.var 0))) ((.add .one ((.neg ((.mul ((.add .one .one)) (.var 0))))))))) (.var 2)))))
  exact rexprEqOfNorm (fun
    | 0 => a
    | 1 => n
    | 2 => u
    | _ => 0) ((.mul ((.mul (.var 0) (.var 0))) ((.add (.var 1) ((.mul ((.add .one ((.neg ((.mul ((.add .one .one)) (.var 0))))))) (.var 2))))))) ((.add ((.mul ((.mul (.var 0) (.var 0))) (.var 1))) ((.mul ((.mul ((.mul (.var 0) (.var 0))) ((.add .one ((.neg ((.mul ((.add .one .one)) (.var 0))))))))) (.var 2))))) rfl

theorem ring_uA_collect (a u o : RatQ) : (sq a*u)*(sq a+o) + sq a*(1-2*a)*u ≐ sq a*(sq (1-a)+o)*u := by
  change reval (fun
    | 0 => a
    | 1 => u
    | 2 => o
    | _ => 0) ((.add ((.mul ((.mul ((.mul (.var 0) (.var 0))) (.var 1))) ((.add ((.mul (.var 0) (.var 0))) (.var 2))))) ((.mul ((.mul ((.mul (.var 0) (.var 0))) ((.add .one ((.neg ((.mul ((.add .one .one)) (.var 0))))))))) (.var 1))))) ≐ reval (fun
    | 0 => a
    | 1 => u
    | 2 => o
    | _ => 0) ((.mul ((.mul ((.mul (.var 0) (.var 0))) ((.add ((.mul ((.add .one ((.neg (.var 0))))) ((.add .one ((.neg (.var 0))))))) (.var 2))))) (.var 1)))
  exact rexprEqOfNorm (fun
    | 0 => a
    | 1 => u
    | 2 => o
    | _ => 0) ((.add ((.mul ((.mul ((.mul (.var 0) (.var 0))) (.var 1))) ((.add ((.mul (.var 0) (.var 0))) (.var 2))))) ((.mul ((.mul ((.mul (.var 0) (.var 0))) ((.add .one ((.neg ((.mul ((.add .one .one)) (.var 0))))))))) (.var 1))))) ((.mul ((.mul ((.mul (.var 0) (.var 0))) ((.add ((.mul ((.add .one ((.neg (.var 0))))) ((.add .one ((.neg (.var 0))))))) (.var 2))))) (.var 1))) rfl

theorem ring_two_mul (x : RatQ) : 2*x ≐ x+x := by
  change reval (fun
    | 0 => x
    | _ => 0) ((.mul ((.add .one .one)) (.var 0))) ≐ reval (fun
    | 0 => x
    | _ => 0) ((.add (.var 0) (.var 0)))
  exact rexprEqOfNorm (fun
    | 0 => x
    | _ => 0) ((.mul ((.add .one .one)) (.var 0))) ((.add (.var 0) (.var 0))) rfl

theorem ring_self_cancel2 (E : RatQ) : E+E-2*E ≐ 0 := by
  change reval (fun
    | 0 => E
    | _ => 0) ((.add ((.add (.var 0) (.var 0))) ((.neg ((.mul ((.add .one .one)) (.var 0))))))) ≐ reval (fun
    | 0 => E
    | _ => 0) .zero
  exact rexprEqOfNorm (fun
    | 0 => E
    | _ => 0) ((.add ((.add (.var 0) (.var 0))) ((.neg ((.mul ((.add .one .one)) (.var 0))))))) .zero rfl

theorem ring_center_weight_zero (m : RatQ) : m - m*1 ≐ 0 := by
  change reval (fun
    | 0 => m
    | _ => 0) ((.add (.var 0) ((.neg ((.mul (.var 0) .one)))))) ≐ reval (fun
    | 0 => m
    | _ => 0) .zero
  exact rexprEqOfNorm (fun
    | 0 => m
    | _ => 0) ((.add (.var 0) ((.neg ((.mul (.var 0) .one)))))) .zero rfl

theorem ring_add_scalar_mass (m c : RatQ) : m+c*1 ≐ m+c := by
  change reval (fun
    | 0 => m
    | 1 => c
    | _ => 0) ((.add (.var 0) ((.mul (.var 1) .one)))) ≐ reval (fun
    | 0 => m
    | 1 => c
    | _ => 0) ((.add (.var 0) (.var 1)))
  exact rexprEqOfNorm (fun
    | 0 => m
    | 1 => c
    | _ => 0) ((.add (.var 0) ((.mul (.var 1) .one)))) ((.add (.var 0) (.var 1))) rfl

theorem ring_cov_row_zero (a u n : RatQ) : sq a*(n+(1-2*a)*u) + ((a*n)*(1-a) - (sq a*u)*(1-a) - a*(n-sq a*u)) ≐ 0 := by
  change reval (fun
    | 0 => a
    | 1 => u
    | 2 => n
    | _ => 0) ((.add ((.mul ((.mul (.var 0) (.var 0))) ((.add (.var 2) ((.mul ((.add .one ((.neg ((.mul ((.add .one .one)) (.var 0))))))) (.var 1))))))) ((.add ((.add ((.mul ((.mul (.var 0) (.var 2))) ((.add .one ((.neg (.var 0))))))) ((.neg ((.mul ((.mul ((.mul (.var 0) (.var 0))) (.var 1))) ((.add .one ((.neg (.var 0))))))))))) ((.neg ((.mul (.var 0) ((.add (.var 2) ((.neg ((.mul ((.mul (.var 0) (.var 0))) (.var 1))))))))))))))) ≐ reval (fun
    | 0 => a
    | 1 => u
    | 2 => n
    | _ => 0) .zero
  exact rexprEqOfNorm (fun
    | 0 => a
    | 1 => u
    | 2 => n
    | _ => 0) ((.add ((.mul ((.mul (.var 0) (.var 0))) ((.add (.var 2) ((.mul ((.add .one ((.neg ((.mul ((.add .one .one)) (.var 0))))))) (.var 1))))))) ((.add ((.add ((.mul ((.mul (.var 0) (.var 2))) ((.add .one ((.neg (.var 0))))))) ((.neg ((.mul ((.mul ((.mul (.var 0) (.var 0))) (.var 1))) ((.add .one ((.neg (.var 0))))))))))) ((.neg ((.mul (.var 0) ((.add (.var 2) ((.neg ((.mul ((.mul (.var 0) (.var 0))) (.var 1))))))))))))))) .zero rfl

theorem ring_inv_zero_pull (x y ix : RatQ) : ix*(x*y) ≐ ix*x*y := by
  change reval (fun
    | 0 => x
    | 1 => y
    | 2 => ix
    | _ => 0) ((.mul (.var 2) ((.mul (.var 0) (.var 1))))) ≐ reval (fun
    | 0 => x
    | 1 => y
    | 2 => ix
    | _ => 0) ((.mul ((.mul (.var 2) (.var 0))) (.var 1)))
  exact rexprEqOfNorm (fun
    | 0 => x
    | 1 => y
    | 2 => ix
    | _ => 0) ((.mul (.var 2) ((.mul (.var 0) (.var 1))))) ((.mul ((.mul (.var 2) (.var 0))) (.var 1))) rfl



theorem total_three (f g h : V n) :
    total (fun j => f j + g j + h j) ≐ total f + total g + total h := by
  calc total (fun j => f j + g j + h j)
      ≐ total (fun j => f j + g j) + total h := total_add _ _
    _ ≐ (total f + total g) + total h := ratAdd_congr (total_add f g) (ratEq_refl _)

theorem total_zero : total (fun _ : Fin n => 0) ≐ 0 := finSum_zero n

theorem total_shift_square (w v : V n) (t : RatQ) :
    total (fun j => w j * sq (v j + t)) ≐
      total (fun j => w j * sq (v j)) + 2*t*total (fun j => w j * v j) + sq t * total w := by
  calc total (fun j => w j * sq (v j + t))
      ≐ total (fun j => w j * sq (v j) + 2*t*(w j*v j) + sq t*w j) :=
        total_congr (fun j => ring_shift_point (w j) (v j) t)
    _ ≐ total (fun j => w j * sq (v j)) +
          total (fun j => 2*t*(w j*v j)) +
          total (fun j => sq t*w j) := total_three _ _ _
    _ ≐ total (fun j => w j * sq (v j)) +
          2*t*total (fun j => w j*v j) +
          sq t*total w :=
        ratAdd_congr
          (ratAdd_congr (ratEq_refl _) (total_scale_left (2*t) (fun j => w j*v j)))
          (total_scale_left (sq t) w)

theorem centered_three_sums (w v : V n) (m : RatQ) :
    total (fun j => w j * sq (v j - m)) ≐
      total (fun j => w j * sq (v j)) - 2*m*total (fun j => w j * v j) + sq m * total w := by
  calc total (fun j => w j * sq (v j - m))
      ≐ total (fun j => w j * sq (v j) - 2*m*(w j*v j) + sq m*w j) :=
        total_congr (fun j => ring_center_point (w j) (v j) m)
    _ ≐ total (fun j => w j * sq (v j) - 2*m*(w j*v j)) +
          total (fun j => sq m*w j) := total_add _ _
    _ ≐ (total (fun j => w j * sq (v j)) - total (fun j => 2*m*(w j*v j))) +
          total (fun j => sq m*w j) :=
        ratAdd_congr (total_sub _ _) (ratEq_refl _)
    _ ≐ (total (fun j => w j * sq (v j)) - 2*m*total (fun j => w j*v j)) +
          sq m*total w :=
        ratAdd_congr
          (ratSub_congr (ratEq_refl _) (total_scale_left (2*m) (fun j => w j*v j)))
          (total_scale_left (sq m) w)

theorem noise_zero (a : V n) : noise a (C 0) ≐ 0 := by
  calc noise a (C 0)
      ≐ total (fun _ : Fin n => 0) :=
        total_congr (fun j => ratMul_zero (sq (a j)))
    _ ≐ 0 := total_zero

theorem total_mul_total (f g : V n) :
    total f * total g ≐ total (fun j => total (fun m => f j * g m)) := by
  calc total f * total g
      ≐ total (fun j => f j * total g) := ratEq_symm (total_scale_right (total g) f)
    _ ≐ total (fun j => total (fun m => f j * g m)) :=
        total_congr (fun j => ratEq_symm (total_scale_left (f j) g))

theorem omit_congr (j : Fin n) {f g : V n} (h : ∀ k, f k ≐ g k) :
    omitSum j f ≐ omitSum j g :=
  total_congr (fun k => by
    change (if k.val = j.val then 0 else f k) ≐ (if k.val = j.val then 0 else g k)
    split
    · exact ratEq_refl 0
    · exact h k)

theorem omit_add (j : Fin n) (f g : V n) :
    omitSum j (fun k => f k + g k) ≐ omitSum j f + omitSum j g := by
  calc omitSum j (fun k => f k + g k)
      ≐ total (fun k => (if k.val = j.val then 0 else f k) +
                         (if k.val = j.val then 0 else g k)) :=
        total_congr (fun k => by
          change (if k.val = j.val then 0 else f k + g k) ≐
                 ((if k.val = j.val then 0 else f k) + (if k.val = j.val then 0 else g k))
          split
          · exact ratEq_symm (ratAdd_zero 0)
          · exact ratEq_refl _)
    _ ≐ omitSum j f + omitSum j g := total_add _ _

theorem omit_scale_left (j : Fin n) (s : RatQ) (f : V n) :
    omitSum j (fun k => s * f k) ≐ s * omitSum j f := by
  calc omitSum j (fun k => s * f k)
      ≐ total (fun k => s * (if k.val = j.val then 0 else f k)) :=
        total_congr (fun k => by
          change (if k.val = j.val then 0 else s * f k) ≐
                 s * (if k.val = j.val then 0 else f k)
          split
          · exact ratEq_symm (ratMul_zero s)
          · exact ratEq_refl _)
    _ ≐ s * omitSum j f := total_scale_left _ _

theorem fin_eq_of_val_eq {i j : Fin n} (h : i.val = j.val) : i = j := by
  cases i
  cases j
  cases h
  rfl

theorem total_singleton (j : Fin n) (x : RatQ) :
    total (fun m : Fin n => if m.val = j.val then x else 0) ≐ x := by
  let g : V n := fun m => if m.val = j.val then x else 0
  have hs : total g ≐ g j + omitSum j g := total_split j g
  have hgz : g j ≐ x := by
    change (if j.val = j.val then x else 0) ≐ x
    split
    · exact ratEq_refl x
    · rename_i hne
      exact False.elim (hne rfl)
  have ho : omitSum j g ≐ 0 := by
    calc omitSum j g
        ≐ total (fun _ : Fin n => 0) := total_congr (fun k => by
          change (if k.val = j.val then 0 else g k) ≐ 0
          change (if k.val = j.val then 0 else (if k.val = j.val then x else 0)) ≐ 0
          split
          · exact ratEq_refl 0
          · exact ratEq_refl 0)
      _ ≐ 0 := total_zero
  calc total g
      ≐ g j + omitSum j g := hs
    _ ≐ x + 0 := ratAdd_congr hgz ho
    _ ≐ x := ratAdd_zero x



theorem ratSub_pos_of_lt {x y : RatQ} (h : x < y) : 0 < y - x := by
  apply (zero_lt_iff (y - x)).mpr
  change y.num.m * x.den + x.num.p * y.den < y.num.p * x.den + x.num.m * y.den
  rw [Nat.add_comm (y.num.m * x.den) (x.num.p * y.den)]
  exact h

theorem zero_lt_one : (0 : RatQ) < 1 := by
  change 1 ≤ 1
  exact Nat.le.refl

theorem zero_lt_two : (0 : RatQ) < 2 := by
  change 1 ≤ 2
  exact nat_succ_le_succ (nat_zero_le 1)

theorem zero_lt_half : (0 : RatQ) < half := by
  change 1 ≤ 1
  exact Nat.le.refl

theorem ratAdd_imp_sub_right {x y z : RatQ} (h : x + y ≐ z) : y ≐ z - x := by
  have hc : (x + y) - x ≐ y := ring_cancel_add x y
  have hs : (x + y) - x ≐ z - x := ratSub_congr h (ratEq_refl x)
  exact ratEq_trans (ratEq_symm hc) hs

theorem ratMul_eq_zero_right_of_pos {x y : RatQ} (hx : 0 < x) (h : x * y ≐ 0) : y ≐ 0 := by
  have hinv : x * inv x ≐ 1 := ratMul_inv_of_pos hx
  have h1 : y ≐ 1 * y := ratEq_symm (ratOne_mul y)
  have h2 : 1 * y ≐ (x * inv x) * y := ratMul_congr (ratEq_symm hinv) (ratEq_refl y)
  have h3 : (x * inv x) * y ≐ (inv x * x) * y := ratMul_congr (ratMul_comm x (inv x)) (ratEq_refl y)
  have h4 : (inv x * x) * y ≐ inv x * (x * y) := ratEq_symm (ring_inv_zero_pull x y (inv x))
  have h5 : inv x * (x * y) ≐ inv x * 0 := ratMul_congr (ratEq_refl (inv x)) h
  have h6 : inv x * 0 ≐ 0 := ratMul_zero (inv x)
  exact ratEq_trans h1 (ratEq_trans h2 (ratEq_trans h3 (ratEq_trans h4 (ratEq_trans h5 h6))))

theorem ratMul_inv_eq_one_of_eq {x y : RatQ} (hy : 0 < y) (h : x ≐ y) : x * inv y ≐ 1 := by
  calc x * inv y
      ≐ y * inv y := ratMul_congr h (ratEq_refl _)
    _ ≐ 1 := ratMul_inv_of_pos hy

theorem ratMul_inv_eq_scale_of_eq {x y c : RatQ} (hy : 0 < y) (h : x ≐ c * y) : x * inv y ≐ c := by
  calc x * inv y
      ≐ (c*y) * inv y := ratMul_congr h (ratEq_refl _)
    _ ≐ c * (y * inv y) := ring_mul_inv_right c y (inv y)
    _ ≐ c * 1 := ratMul_congr (ratEq_refl c) (ratMul_inv_of_pos hy)
    _ ≐ c := ratMul_one c



theorem unnorm_scale (s : RatQ) (e v : V n) :
    unnormMoment (scale s e) v ≐ sq s * unnormMoment e v := by
  unfold unnormMoment
  calc total (fun j => sq ((scale s e) j) * sq (v j))
      ≐ total (fun j => sq s * (sq (e j) * sq (v j))) := total_congr (fun j =>
        ratEq_trans
          (ratMul_congr (ring_sq_mul s (e j)) (ratEq_refl (sq (v j))))
          (ratMul_assoc (sq s) (sq (e j)) (sq (v j))))
    _ ≐ sq s * total (fun j => sq (e j) * sq (v j)) := total_scale_left _ _
    _ ≐ sq s * unnormMoment e v := ratEq_refl _

theorem unnorm_double_counterexample :
    (unnormMoment ones1 ones1 ≐ 1) ∧
    (unnormMoment (scale 2 ones1) ones1 ≐ 4) ∧
    ¬ (unnormMoment (scale 2 ones1) ones1 ≐ unnormMoment ones1 ones1) := by
  constructor
  · rfl
  constructor
  · rfl
  · intro h
    change 4 = 1 at h
    exact Nat.noConfusion (Nat.succ.inj h)

theorem softmax_scale (e : V (n+1)) (s : RatQ) (he : Pos e) (hs : 0 < s) (j : Fin (n+1)) :
    softmax (scale s e) j ≐ softmax e j := by
  have hte : 0 < total e := finSum_pos_of_pos he
  have hst : 0 < s * total e := ratMul_pos hs hte
  have htot : total (scale s e) ≐ s * total e := total_scale_left s e
  have hts : 0 < total (scale s e) :=
    ratLt_congr (ratEq_refl 0) (ratEq_symm htot) hst
  have hinv : inv (total (scale s e)) ≐ inv s * inv (total e) :=
    ratEq_trans (ratInv_congr_pos hts hst htot) (ratInv_mul_pos hs hte)
  calc softmax (scale s e) j
      ≐ (s * e j) * (inv s * inv (total e)) :=
        ratMul_congr (ratEq_refl _) hinv
    _ ≐ (s * inv s) * (e j * inv (total e)) :=
        ring_inv_reorder s (e j) (inv s) (inv (total e))
    _ ≐ 1 * (e j * inv (total e)) :=
        ratMul_congr (ratMul_inv_of_pos hs) (ratEq_refl _)
    _ ≐ e j * inv (total e) := ratOne_mul _
    _ ≐ softmax e j := ratEq_refl _

theorem softmax_partition (e : V (n+1)) (he : Pos e) :
    total (softmax e) ≐ 1 := by
  have hte : 0 < total e := finSum_pos_of_pos he
  calc total (softmax e)
      ≐ total e * inv (total e) := total_scale_right (inv (total e)) e
    _ ≐ 1 := ratMul_inv_of_pos hte



theorem uA_mass_identity (a uS : V n) :
    total (uA a uS) ≐
      total (fun j => sq (a j) * (sq (1 - a j) + omitSum j (fun k => sq (a k))) * uS j) := by
  let N : RatQ := noise a uS
  let T : RatQ := total (fun k => sq (a k))
  have hexpand : total (uA a uS) ≐
      total (fun j => sq (a j)*noise a uS + sq (a j)*(1 - 2*a j)*uS j) :=
    total_congr (fun j => ring_uA_expand (a j) (noise a uS) (uS j))
  have hsplit : total (fun j => sq (a j)*noise a uS + sq (a j)*(1 - 2*a j)*uS j) ≐
      total (fun j => sq (a j)*noise a uS) +
      total (fun j => sq (a j)*(1 - 2*a j)*uS j) := total_add _ _
  have hfirst : total (fun j => sq (a j)*noise a uS) ≐ noise a uS * T :=
    ratEq_trans (total_scale_right N (fun j => sq (a j))) (ratMul_comm T N)
  have hprod : noise a uS * T ≐
      total (fun j => (sq (a j)*uS j) * T) :=
    ratEq_symm (total_scale_right T (fun j => sq (a j)*uS j))
  have hcombine : total (fun j => (sq (a j)*uS j) * T) +
        total (fun j => sq (a j)*(1 - 2*a j)*uS j) ≐
      total (fun j => (sq (a j)*uS j) * T + sq (a j)*(1 - 2*a j)*uS j) :=
    ratEq_symm (total_add _ _)
  have hcollect : total (fun j => (sq (a j)*uS j) * T + sq (a j)*(1 - 2*a j)*uS j) ≐
      total (fun j => sq (a j) * (sq (1 - a j) + omitSum j (fun k => sq (a k))) * uS j) := by
    apply total_congr
    intro j
    have hT : T ≐ sq (a j) + omitSum j (fun k => sq (a k)) :=
      total_split j (fun k => sq (a k))
    have hmul : (sq (a j)*uS j) * T ≐
        (sq (a j)*uS j) * (sq (a j) + omitSum j (fun k => sq (a k))) :=
      ratMul_congr (ratEq_refl _) hT
    exact ratEq_trans (ratAdd_congr hmul (ratEq_refl _))
      (ring_uA_collect (a j) (uS j) (omitSum j (fun k => sq (a k))))
  calc total (uA a uS)
      ≐ total (fun j => sq (a j)*noise a uS + sq (a j)*(1 - 2*a j)*uS j) := hexpand
    _ ≐ total (fun j => sq (a j)*noise a uS) +
          total (fun j => sq (a j)*(1 - 2*a j)*uS j) := hsplit
    _ ≐ noise a uS * T + total (fun j => sq (a j)*(1 - 2*a j)*uS j) :=
        ratAdd_congr hfirst (ratEq_refl _)
    _ ≐ total (fun j => (sq (a j)*uS j) * T) +
          total (fun j => sq (a j)*(1 - 2*a j)*uS j) :=
        ratAdd_congr hprod (ratEq_refl _)
    _ ≐ total (fun j => (sq (a j)*uS j) * T + sq (a j)*(1 - 2*a j)*uS j) := hcombine
    _ ≐ total (fun j => sq (a j) * (sq (1 - a j) + omitSum j (fun k => sq (a k))) * uS j) := hcollect



theorem uA_mass_nonneg (a uS : V n) (hu : NN uS) :
    0 ≤ total (uA a uS) := by
  have hid := uA_mass_identity a uS
  have hnn : NN (fun j => sq (a j) * (sq (1 - a j) + omitSum j (fun k => sq (a k))) * uS j) := by
    intro j
    have hsqnn : ∀ k, 0 ≤ sq (a k) := fun k => ratSq_nonneg (a k)
    have ho : 0 ≤ omitSum j (fun k => sq (a k)) := omitSum_nonneg j hsqnn
    have hfactor : 0 ≤ sq (1 - a j) + omitSum j (fun k => sq (a k)) :=
      ratAdd_nonneg (ratSq_nonneg _) ho
    exact ratMul_nonneg (ratMul_nonneg (ratSq_nonneg _) hfactor) (hu j)
  have htarget : 0 ≤ total (fun j => sq (a j) * (sq (1 - a j) + omitSum j (fun k => sq (a k))) * uS j) :=
    total_nonneg hnn
  exact ratLe_congr (ratEq_refl 0) (ratEq_symm hid) htarget

theorem uA_mass_pos (a uS : V n) (hu : NN uS)
    (hw : ∃ j, 0 < a j ∧ a j < 1 ∧ 0 < uS j) :
    0 < total (uA a uS) := by
  have hid := uA_mass_identity a uS
  have hnn : NN (fun j => sq (a j) * (sq (1 - a j) + omitSum j (fun k => sq (a k))) * uS j) := by
    intro j
    have hsqnn : ∀ k, 0 ≤ sq (a k) := fun k => ratSq_nonneg (a k)
    have ho : 0 ≤ omitSum j (fun k => sq (a k)) := omitSum_nonneg j hsqnn
    have hfactor : 0 ≤ sq (1 - a j) + omitSum j (fun k => sq (a k)) :=
      ratAdd_nonneg (ratSq_nonneg _) ho
    exact ratMul_nonneg (ratMul_nonneg (ratSq_nonneg _) hfactor) (hu j)
  match hw with
  | ⟨j, hj⟩ =>
    have ha0 : 0 < a j := hj.left
    have ha1 : a j < 1 := hj.right.left
    have huj : 0 < uS j := hj.right.right
    have hsa : 0 < sq (a j) := ratMul_pos ha0 ha0
    have hcomp : 0 < 1 - a j := ratSub_pos_of_lt ha1
    have hsqcomp : 0 < sq (1 - a j) := ratMul_pos hcomp hcomp
    have hsqnn : ∀ k, 0 ≤ sq (a k) := fun k => ratSq_nonneg (a k)
    have ho : 0 ≤ omitSum j (fun k => sq (a k)) := omitSum_nonneg j hsqnn
    have hfactor : 0 < sq (1 - a j) + omitSum j (fun k => sq (a k)) :=
      ratAdd_pos_left hsqcomp ho
    have hterm : 0 < sq (a j) * (sq (1 - a j) + omitSum j (fun k => sq (a k))) * uS j :=
      ratMul_pos (ratMul_pos hsa hfactor) huj
    have htarget : 0 < total (fun j => sq (a j) * (sq (1 - a j) + omitSum j (fun k => sq (a k))) * uS j) :=
      total_pos_of_exists hnn ⟨j, hterm⟩
    exact ratLt_congr (ratEq_refl 0) (ratEq_symm hid) htarget



theorem eq33_shift (a uS v uV : V n) (c : RatQ) :
    eq33Var a uS (shift c v) uV ≐
      eq33Var a uS v uV + 2*c*total (fun j => uA a uS j * v j) + sq c * total (uA a uS) := by
  have hexp := total_shift_square (uA a uS) v c
  calc eq33Var a uS (shift c v) uV
      ≐ noise a uV + total (fun j => uA a uS j * sq ((shift c v) j)) := ratEq_refl _
    _ ≐ noise a uV +
          (total (fun j => uA a uS j * sq (v j)) +
           2*c*total (fun j => uA a uS j * v j) +
           sq c*total (uA a uS)) :=
        ratAdd_congr (ratEq_refl _) hexp
    _ ≐ (noise a uV + total (fun j => uA a uS j * sq (v j))) +
          2*c*total (fun j => uA a uS j * v j) +
          sq c*total (uA a uS) :=
        ring_add_noise_shift _ _ _ _
    _ ≐ eq33Var a uS v uV + 2*c*total (fun j => uA a uS j * v j) + sq c * total (uA a uS) :=
        ratEq_refl _

theorem eq33_second_diff (a uS v uV : V n) (c : RatQ) :
    eq33Var a uS (shift c v) uV + eq33Var a uS (shift (-c) v) uV -
      2 * eq33Var a uS v uV ≐ 2 * sq c * total (uA a uS) := by
  have hp := eq33_shift a uS v uV c
  have hn := eq33_shift a uS v uV (-c)
  have hsum : eq33Var a uS (shift c v) uV + eq33Var a uS (shift (-c) v) uV ≐
      (eq33Var a uS v uV + 2*c*total (fun j => uA a uS j * v j) + sq c * total (uA a uS)) +
      (eq33Var a uS v uV + 2*(-c)*total (fun j => uA a uS j * v j) + sq (-c) * total (uA a uS)) :=
    ratAdd_congr hp hn
  have hsub := ratSub_congr hsum (ratEq_refl (2 * eq33Var a uS v uV))
  exact ratEq_trans hsub
    (ring_second_diff (eq33Var a uS v uV)
      (total (fun j => uA a uS j * v j)) (total (uA a uS)) c)

theorem eq33_obstruction (a uS v uV : V n) (c : RatQ) (hc : ¬ (c ≐ 0))
    (hm : 0 < total (uA a uS)) :
    0 < eq33Var a uS (shift c v) uV + eq33Var a uS (shift (-c) v) uV -
      2 * eq33Var a uS v uV ∧
    ¬ ((eq33Var a uS (shift c v) uV ≐ eq33Var a uS v uV) ∧
       (eq33Var a uS (shift (-c) v) uV ≐ eq33Var a uS v uV)) := by
  have hdiff := eq33_second_diff a uS v uV c
  have hposP : 0 < 2 * sq c * total (uA a uS) :=
    ratMul_pos (ratMul_pos zero_lt_two (ratSq_pos_of_ne_zero hc)) hm
  have hposD : 0 < eq33Var a uS (shift c v) uV + eq33Var a uS (shift (-c) v) uV -
      2 * eq33Var a uS v uV :=
    ratLt_congr (ratEq_refl 0) (ratEq_symm hdiff) hposP
  constructor
  · exact hposD
  · intro hboth
    have hsum : eq33Var a uS (shift c v) uV + eq33Var a uS (shift (-c) v) uV ≐
        eq33Var a uS v uV + eq33Var a uS v uV :=
      ratAdd_congr hboth.left hboth.right
    have hsub := ratSub_congr hsum (ratEq_refl (2 * eq33Var a uS v uV))
    have hz : eq33Var a uS (shift c v) uV + eq33Var a uS (shift (-c) v) uV -
        2 * eq33Var a uS v uV ≐ 0 :=
      ratEq_trans hsub (ring_self_cancel2 (eq33Var a uS v uV))
    exact (ratNe_of_lt hposD) (ratEq_symm hz)



theorem constant_ten_counterexample :
    (eq33Var a2 (C 1) (C 10) (C 0) ≐ 25) ∧
    0 < eq33Var a2 (C 1) (C 10) (C 0) ∧
    (repairedVar a2 (C 1) (C 10) (C 0) ≐ 0) := by
  have heq : eq33Var a2 (C 1) (C 10) (C 0) ≐ 25 := rfl
  constructor
  · exact heq
  constructor
  · have h25 : (0 : RatQ) < 25 := by
      change 1 ≤ 25
      exact nat_succ_le_succ (nat_zero_le 24)
    exact ratLt_congr (ratEq_refl 0) (ratEq_symm heq) h25
  · rfl

theorem nonconstant_ratio_counterexample :
    let v := pair2 0 2
    let t := shift 2 v
    let E := fun x : V 2 => eq33Var a2 (C 1) x (C 0)
    let R := fun x : V 2 => repairedVar a2 (C 1) x (C 0)
    ¬ Constant v ∧ (R v ≐ half) ∧ (R t ≐ half) ∧
      (E v * inv (R v) ≐ 1) ∧ (E t * inv (R t) ≐ 5) := by
  have hrv : repairedVar a2 (C 1) (pair2 0 2) (C 0) ≐ half := rfl
  have hrt : repairedVar a2 (C 1) (shift 2 (pair2 0 2)) (C 0) ≐ half := rfl
  have hev : eq33Var a2 (C 1) (pair2 0 2) (C 0) ≐ half := rfl
  have het : eq33Var a2 (C 1) (shift 2 (pair2 0 2)) (C 0) ≐ 5 * half := rfl
  have hposv : 0 < repairedVar a2 (C 1) (pair2 0 2) (C 0) :=
    ratLt_congr (ratEq_refl 0) (ratEq_symm hrv) zero_lt_half
  have hpost : 0 < repairedVar a2 (C 1) (shift 2 (pair2 0 2)) (C 0) :=
    ratLt_congr (ratEq_refl 0) (ratEq_symm hrt) zero_lt_half
  have hevR : eq33Var a2 (C 1) (pair2 0 2) (C 0) ≐ repairedVar a2 (C 1) (pair2 0 2) (C 0) :=
    ratEq_trans hev (ratEq_symm hrv)
  have hscalet : eq33Var a2 (C 1) (shift 2 (pair2 0 2)) (C 0) ≐ 5 * repairedVar a2 (C 1) (shift 2 (pair2 0 2)) (C 0) := by
    have hmul : 5 * repairedVar a2 (C 1) (shift 2 (pair2 0 2)) (C 0) ≐ 5 * half :=
      ratMul_congr (ratEq_refl 5) hrt
    exact ratEq_trans het (ratEq_symm hmul)
  constructor
  · intro hc
    have h := hc ⟨0, nat_succ_le_succ (nat_zero_le 1)⟩ ⟨1, Nat.le.refl⟩
    change (0 : RatQ) ≐ 2 at h
    change 0 = 2 at h
    exact Nat.noConfusion h
  constructor
  · exact hrv
  constructor
  · exact hrt
  constructor
  · exact ratMul_inv_eq_one_of_eq hposv hevR
  · exact ratMul_inv_eq_scale_of_eq hpost hscalet



theorem mu_congr {a b v : V n} (h : ∀ j, a j ≐ b j) :
    mu a v ≐ mu b v :=
  total_congr (fun j => ratMul_congr (h j) (ratEq_refl (v j)))

theorem noise_congr {a b u : V n} (h : ∀ j, a j ≐ b j) :
    noise a u ≐ noise b u := by
  apply total_congr
  intro j
  exact ratMul_congr (ratMul_congr (h j) (h j)) (ratEq_refl (u j))

theorem sq_congr {x y : RatQ} (h : x ≐ y) : sq x ≐ sq y :=
  ratMul_congr h h

theorem repairedVar_congr_left {a b uS v uV : V n} (h : ∀ j, a j ≐ b j) :
    repairedVar a uS v uV ≐ repairedVar b uS v uV := by
  have hmu : mu a v ≐ mu b v := mu_congr h
  have hn : noise a uV ≐ noise b uV := noise_congr h
  have ht : total (fun j => sq (a j) * uS j * sq (v j - mu a v)) ≐
      total (fun j => sq (b j) * uS j * sq (v j - mu b v)) := by
    apply total_congr
    intro j
    have hsqa : sq (a j) ≐ sq (b j) := sq_congr (h j)
    have hc : v j - mu a v ≐ v j - mu b v := ratSub_congr (ratEq_refl _) hmu
    exact ratMul_congr (ratMul_congr hsqa (ratEq_refl _)) (sq_congr hc)
  exact ratAdd_congr hn ht

theorem mu_shift (a v : V n) (ha : UnitMass a) (c : RatQ) :
    mu a (shift c v) ≐ mu a v + c := by
  calc mu a (shift c v)
      ≐ total (fun j => a j * (v j + c)) := ratEq_refl _
    _ ≐ total (fun j => a j * v j + a j * c) :=
        total_congr (fun j => ratMul_add (a j) (v j) c)
    _ ≐ total (fun j => a j * v j) + total (fun j => a j * c) := total_add _ _
    _ ≐ mu a v + total a * c :=
        ratAdd_congr (ratEq_refl _) (total_scale_right c a)
    _ ≐ mu a v + 1 * c :=
        ratAdd_congr (ratEq_refl _) (ratMul_congr ha (ratEq_refl c))
    _ ≐ mu a v + c := ratAdd_congr (ratEq_refl _) (ratOne_mul c)

theorem centered_weighted_sum_zero (a v : V n) (ha : UnitMass a) :
    total (fun j => a j * (v j - mu a v)) ≐ 0 := by
  have hsecond : total (fun j => a j * mu a v) ≐ mu a v := by
    calc total (fun j => a j * mu a v)
        ≐ total a * mu a v := total_scale_right (mu a v) a
      _ ≐ 1 * mu a v := ratMul_congr ha (ratEq_refl _)
      _ ≐ mu a v := ratOne_mul _
  calc total (fun j => a j * (v j - mu a v))
      ≐ total (fun j => a j * v j - a j * mu a v) :=
        total_congr (fun j => ratMul_sub (a j) (v j) (mu a v))
    _ ≐ total (fun j => a j * v j) - total (fun j => a j * mu a v) := total_sub _ _
    _ ≐ mu a v - mu a v := ratSub_congr (ratEq_refl _) hsecond
    _ ≐ 0 := ratSub_self _

theorem repaired_value_shift (a uS v uV : V n) (ha : UnitMass a) (c : RatQ) :
    repairedVar a uS (shift c v) uV ≐ repairedVar a uS v uV := by
  have hmu : mu a (shift c v) ≐ mu a v + c := mu_shift a v ha c
  have ht : total (fun j => sq (a j) * uS j * sq ((shift c v) j - mu a (shift c v))) ≐
      total (fun j => sq (a j) * uS j * sq (v j - mu a v)) := by
    apply total_congr
    intro j
    have hc1 : (shift c v) j - mu a (shift c v) ≐ (v j + c) - (mu a v + c) :=
      ratSub_congr (ratEq_refl _) hmu
    have hc2 : (v j + c) - (mu a v + c) ≐ v j - mu a v :=
      ring_center_shift (v j) (mu a v) c
    exact ratMul_congr (ratEq_refl _) (sq_congr (ratEq_trans hc1 hc2))
  exact ratAdd_congr (ratEq_refl _) ht

theorem repaired_nonneg (a uS v uV : V n) (hS : NN uS) (hV : NN uV) :
    0 ≤ repairedVar a uS v uV := by
  have hn : 0 ≤ noise a uV := by
    apply total_nonneg
    intro j
    exact ratMul_nonneg (ratSq_nonneg _) (hV j)
  have ht : 0 ≤ total (fun j => sq (a j) * uS j * sq (v j - mu a v)) := by
    apply total_nonneg
    intro j
    exact ratMul_nonneg (ratMul_nonneg (ratSq_nonneg _) (hS j)) (ratSq_nonneg _)
  exact ratAdd_nonneg hn ht

theorem repaired_both_shifts (e uS v uV : V (n+1)) (s c : RatQ) (he : Pos e) (hs : 0 < s) :
    repairedVar (softmax (scale s e)) uS (shift c v) uV ≐ repairedVar (softmax e) uS v uV := by
  have hse : Pos (scale s e) := fun j => ratMul_pos hs (he j)
  have ha1 : UnitMass (softmax (scale s e)) := softmax_partition (scale s e) hse
  have hshift := repaired_value_shift (softmax (scale s e)) uS v uV ha1 c
  have hsame : repairedVar (softmax (scale s e)) uS v uV ≐ repairedVar (softmax e) uS v uV :=
    repairedVar_congr_left (fun j => softmax_scale e s he hs j)
  exact ratEq_trans hshift hsame



/-! ## Section 9: Covariance Kernels, Centered Contractions, and Locked Repair Theorems -/

def delta (j r : Fin n) : RatQ := if j.val = r.val then 1 else 0

def J (a : V n) (j r : Fin n) : RatQ := a j * (delta j r - a r)

theorem delta_eq_one_of_val_eq {j r : Fin n} (h : j.val = r.val) : delta j r ≐ 1 := by
  change (if j.val = r.val then (1 : RatQ) else 0) ≐ 1
  split
  · exact ratEq_refl 1
  · rename_i hne
    exact False.elim (hne h)

theorem delta_eq_zero_of_val_ne {j r : Fin n} (h : ¬ j.val = r.val) : delta j r ≐ 0 := by
  change (if j.val = r.val then (1 : RatQ) else 0) ≐ 0
  split
  · rename_i heq
    exact False.elim (h heq)
  · exact ratEq_refl 0

theorem total_eq_single (j : Fin n) (f : V n) (x : RatQ)
    (hj : f j ≐ x) (hout : ∀ k, ¬ k.val = j.val → f k ≐ 0) :
    total f ≐ x := by
  have ho : omitSum j f ≐ 0 := by
    calc omitSum j f
        ≐ total (fun _ : Fin n => 0) := total_congr (fun k => by
          change (if k.val = j.val then 0 else f k) ≐ 0
          split
          · exact ratEq_refl 0
          · rename_i hne
            exact hout k hne)
      _ ≐ 0 := total_zero
  calc total f
      ≐ f j + omitSum j f := total_split j f
    _ ≐ x + 0 := ratAdd_congr hj ho
    _ ≐ x := ratAdd_zero x

theorem total_delta_mul (j : Fin n) (f : V n) :
    total (fun r => f r * delta j r) ≐ f j := by
  have hj : f j * delta j j ≐ f j :=
    ratEq_trans (ratMul_congr (ratEq_refl _) (delta_eq_one_of_val_eq rfl)) (ratMul_one _)
  have hout : ∀ k, ¬ k.val = j.val → f k * delta j k ≐ 0 := by
    intro k hk
    have hk' : ¬ j.val = k.val := fun h => hk (Eq.symm h)
    exact ratEq_trans (ratMul_congr (ratEq_refl _) (delta_eq_zero_of_val_ne hk')) (ratMul_zero _)
  exact total_eq_single j (fun r => f r * delta j r) (f j) hj hout

theorem ratMul_pair_reorder (f x y : RatQ) : (f*x)*y ≐ (f*y)*x := by
  calc (f*x)*y
      ≐ f*(x*y) := ratMul_assoc f x y
    _ ≐ f*(y*x) := ratMul_congr (ratEq_refl f) (ratMul_comm x y)
    _ ≐ (f*y)*x := ratEq_symm (ratMul_assoc f y x)

theorem total_delta_pair (j m : Fin n) (f : V n) :
    total (fun r => f r * delta j r * delta m r) ≐ f j * delta m j := by
  calc total (fun r => f r * delta j r * delta m r)
      ≐ total (fun r => f r * delta m r * delta j r) :=
        total_congr (fun r => ratMul_pair_reorder (f r) (delta j r) (delta m r))
    _ ≐ f j * delta m j := total_delta_mul j (fun r => f r * delta m r)

theorem total_delta_pair_same (j m : Fin n) (f : V n) (h : j.val = m.val) :
    total (fun r => f r * delta j r * delta m r) ≐ f j := by
  have hd : delta m j ≐ 1 := delta_eq_one_of_val_eq (Eq.symm h)
  calc total (fun r => f r * delta j r * delta m r)
      ≐ f j * delta m j := total_delta_pair j m f
    _ ≐ f j * 1 := ratMul_congr (ratEq_refl _) hd
    _ ≐ f j := ratMul_one _

theorem total_delta_pair_ne (j m : Fin n) (f : V n) (h : ¬ j.val = m.val) :
    total (fun r => f r * delta j r * delta m r) ≐ 0 := by
  have hm : ¬ m.val = j.val := fun heq => h (Eq.symm heq)
  have hd : delta m j ≐ 0 := delta_eq_zero_of_val_ne hm
  calc total (fun r => f r * delta j r * delta m r)
      ≐ f j * delta m j := total_delta_pair j m f
    _ ≐ f j * 0 := ratMul_congr (ratEq_refl _) hd
    _ ≐ 0 := ratMul_zero _

theorem ring_cov_J_expand (u aj dj ar am dm : RatQ) :
    u*(aj*(dj-ar))*(am*(dm-ar)) ≐
      (aj*am)*((((u*dj)*dm - (u*ar)*dj) - (u*ar)*dm) + sq ar*u) := by
  exact rexprEqOfNorm (fun
    | 0 => u
    | 1 => aj
    | 2 => dj
    | 3 => ar
    | 4 => am
    | 5 => dm
    | _ => 0)
    (.mul (.mul (.var 0) (.mul (.var 1) (.add (.var 2) (.neg (.var 3))))) (.mul (.var 4) (.add (.var 5) (.neg (.var 3)))))
    (.mul (.mul (.var 1) (.var 4)) (.add (.add (.add (.mul (.mul (.var 0) (.var 2)) (.var 5)) (.neg (.mul (.mul (.var 0) (.var 3)) (.var 2)))) (.neg (.mul (.mul (.var 0) (.var 3)) (.var 5)))) (.mul (.mul (.var 3) (.var 3)) (.var 0)))) rfl

theorem ring_cov_diag_collect (a u n0 : RatQ) :
    (a*a)*((((u - u*a) - u*a) + n0)) ≐ sq a*(n0+(1-2*a)*u) := by
  exact rexprEqOfNorm (fun
    | 0 => a
    | 1 => u
    | 2 => n0
    | _ => 0)
    (.mul (.mul (.var 0) (.var 0)) (.add (.add (.add (.var 1) (.neg (.mul (.var 1) (.var 0)))) (.neg (.mul (.var 1) (.var 0)))) (.var 2)))
    (.mul (.mul (.var 0) (.var 0)) (.add (.var 2) (.mul (.add .one (.neg (.mul (.add .one .one) (.var 0)))) (.var 1)))) rfl

theorem ring_cov_offdiag_collect (aj uj am um n0 : RatQ) :
    (aj*am)*((((0 - uj*aj) - um*am) + n0)) ≐
      (aj*am)*(n0 - aj*uj - am*um) := by
  exact rexprEqOfNorm (fun
    | 0 => aj
    | 1 => uj
    | 2 => am
    | 3 => um
    | 4 => n0
    | _ => 0)
    (.mul (.mul (.var 0) (.var 2)) (.add (.add (.add .zero (.neg (.mul (.var 1) (.var 0)))) (.neg (.mul (.var 3) (.var 2)))) (.var 4)))
    (.mul (.mul (.var 0) (.var 2)) (.add (.add (.var 4) (.neg (.mul (.var 0) (.var 1)))) (.neg (.mul (.var 2) (.var 3))))) rfl

theorem ring_cov_factor_scalars (u xj xm vj vm : RatQ) :
    ((u*xj)*xm)*(vj*vm) ≐ (u*(vj*xj))*(vm*xm) := by
  exact rexprEqOfNorm (fun
    | 0 => u
    | 1 => xj
    | 2 => xm
    | 3 => vj
    | 4 => vm
    | _ => 0)
    (.mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.var 3) (.var 4)))
    (.mul (.mul (.var 0) (.mul (.var 3) (.var 1))) (.mul (.var 4) (.var 2))) rfl

theorem ring_u_sq_center (u a c : RatQ) :
    u*sq (a*c) ≐ sq a*u*sq c := by
  exact rexprEqOfNorm (fun
    | 0 => u
    | 1 => a
    | 2 => c
    | _ => 0)
    (.mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.mul (.var 1) (.var 2))))
    (.mul (.mul (.mul (.var 1) (.var 1)) (.var 0)) (.mul (.var 2) (.var 2))) rfl

theorem ring_vJ_expand (v a d ar : RatQ) :
    v*(a*(d-ar)) ≐ (v*a)*d - (v*a)*ar := by
  exact rexprEqOfNorm (fun
    | 0 => v
    | 1 => a
    | 2 => d
    | 3 => ar
    | _ => 0)
    (.mul (.var 0) (.mul (.var 1) (.add (.var 2) (.neg (.var 3)))))
    (.add (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.neg (.mul (.mul (.var 0) (.var 1)) (.var 3)))) rfl

theorem ring_vJ_collect (vr ar m : RatQ) :
    vr*ar - m*ar ≐ ar*(vr-m) := by
  exact rexprEqOfNorm (fun
    | 0 => vr
    | 1 => ar
    | 2 => m
    | _ => 0)
    (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 2) (.var 1))))
    (.mul (.var 1) (.add (.var 0) (.neg (.var 2)))) rfl

theorem ring_J_collect (ar t : RatQ) :
    ar - t*ar ≐ ar*(1-t) := by
  exact rexprEqOfNorm (fun
    | 0 => ar
    | 1 => t
    | _ => 0)
    (.add (.var 0) (.neg (.mul (.var 1) (.var 0))))
    (.mul (.var 0) (.add .one (.neg (.var 1)))) rfl

theorem ring_sub_add_cancel (x y : RatQ) :
    (x-y)+y ≐ x := by
  exact rexprEqOfNorm (fun
    | 0 => x
    | 1 => y
    | _ => 0)
    (.add (.add (.var 0) (.neg (.var 1))) (.var 1))
    (.var 0) rfl

theorem ratEq_of_sub_eq_zero {x y : RatQ} (h : x - y ≐ 0) : x ≐ y := by
  calc x
      ≐ (x-y)+y := ratEq_symm (ring_sub_add_cancel x y)
    _ ≐ 0+y := ratAdd_congr h (ratEq_refl y)
    _ ≐ y := ratZero_add y


theorem cov_inner_expand_total (a uS : V n) (j m : Fin n) :
    total (fun r => (((uS r*delta j r)*delta m r - (uS r*a r)*delta j r) -
      (uS r*a r)*delta m r) + sq (a r)*uS r) ≐
    (((total (fun r => (uS r*delta j r)*delta m r) -
       total (fun r => (uS r*a r)*delta j r)) -
       total (fun r => (uS r*a r)*delta m r)) + noise a uS) := by
  calc total (fun r => (((uS r*delta j r)*delta m r - (uS r*a r)*delta j r) -
        (uS r*a r)*delta m r) + sq (a r)*uS r)
      ≐ total (fun r => ((uS r*delta j r)*delta m r - (uS r*a r)*delta j r) -
        (uS r*a r)*delta m r) + total (fun r => sq (a r)*uS r) := total_add _ _
    _ ≐ (total (fun r => (uS r*delta j r)*delta m r - (uS r*a r)*delta j r) -
        total (fun r => (uS r*a r)*delta m r)) + total (fun r => sq (a r)*uS r) :=
        ratAdd_congr (total_sub _ _) (ratEq_refl _)
    _ ≐ ((total (fun r => (uS r*delta j r)*delta m r) -
        total (fun r => (uS r*a r)*delta j r)) -
        total (fun r => (uS r*a r)*delta m r)) + noise a uS :=
        ratAdd_congr (ratSub_congr (total_sub _ _) (ratEq_refl _)) (ratEq_refl _)

theorem covA_factor (a uS : V n) (j m : Fin n) :
    covA a uS j m ≐ total (fun r => uS r*J a j r*J a m r) := by
  let E : V n := fun r => (((uS r*delta j r)*delta m r - (uS r*a r)*delta j r) -
      (uS r*a r)*delta m r) + sq (a r)*uS r
  have hexpand : total (fun r => uS r*J a j r*J a m r) ≐ total (fun r => (a j*a m)*E r) :=
    total_congr (fun r => ring_cov_J_expand (uS r) (a j) (delta j r) (a r) (a m) (delta m r))
  have hfactor : total (fun r => (a j*a m)*E r) ≐ (a j*a m)*total E :=
    total_scale_left (a j*a m) E
  have hform : total E ≐
      (((total (fun r => (uS r*delta j r)*delta m r) -
         total (fun r => (uS r*a r)*delta j r)) -
         total (fun r => (uS r*a r)*delta m r)) + noise a uS) :=
    cov_inner_expand_total a uS j m
  change (if j.val = m.val then uA a uS j
    else a j*a m*(noise a uS - a j*uS j - a m*uS m)) ≐
    total (fun r => uS r*J a j r*J a m r)
  split
  · rename_i hjmval
    have hjm : j = m := fin_eq_of_val_eq hjmval
    subst m
    have hP : total (fun r => (uS r*delta j r)*delta j r) ≐ uS j :=
      total_delta_pair_same j j uS rfl
    have hB : total (fun r => (uS r*a r)*delta j r) ≐ uS j*a j :=
      total_delta_mul j (fun r => uS r*a r)
    have hinner : total (fun r => (((uS r*delta j r)*delta j r - (uS r*a r)*delta j r) -
        (uS r*a r)*delta j r) + sq (a r)*uS r) ≐
        (((uS j - uS j*a j) - uS j*a j) + noise a uS) := by
      have h1 : total (fun r => (uS r*delta j r)*delta j r) -
          total (fun r => (uS r*a r)*delta j r) ≐ uS j - uS j*a j :=
        ratSub_congr hP hB
      have h2 : (total (fun r => (uS r*delta j r)*delta j r) -
          total (fun r => (uS r*a r)*delta j r)) -
          total (fun r => (uS r*a r)*delta j r) ≐
          (uS j - uS j*a j) - uS j*a j :=
        ratSub_congr h1 hB
      exact ratEq_trans (cov_inner_expand_total a uS j j) (ratAdd_congr h2 (ratEq_refl _))
    have htotal : total (fun r => uS r*J a j r*J a j r) ≐ uA a uS j := by
      have hsum : total (fun r => uS r*J a j r*J a j r) ≐
          (a j*a j)*total (fun r => (((uS r*delta j r)*delta j r - (uS r*a r)*delta j r) -
          (uS r*a r)*delta j r) + sq (a r)*uS r) :=
        ratEq_trans hexpand hfactor
      have hval : (a j*a j)*total (fun r => (((uS r*delta j r)*delta j r - (uS r*a r)*delta j r) -
          (uS r*a r)*delta j r) + sq (a r)*uS r) ≐
          (a j*a j)*((((uS j - uS j*a j) - uS j*a j) + noise a uS)) :=
        ratMul_congr (ratEq_refl _) hinner
      exact ratEq_trans hsum (ratEq_trans hval (ring_cov_diag_collect (a j) (uS j) (noise a uS)))
    exact ratEq_symm htotal
  · rename_i hne
    have hP : total (fun r => (uS r*delta j r)*delta m r) ≐ 0 :=
      total_delta_pair_ne j m uS hne
    have hB : total (fun r => (uS r*a r)*delta j r) ≐ uS j*a j :=
      total_delta_mul j (fun r => uS r*a r)
    have hC : total (fun r => (uS r*a r)*delta m r) ≐ uS m*a m :=
      total_delta_mul m (fun r => uS r*a r)
    have hinner : total E ≐ (((0 - uS j*a j) - uS m*a m) + noise a uS) := by
      have h1 : total (fun r => (uS r*delta j r)*delta m r) -
          total (fun r => (uS r*a r)*delta j r) ≐ 0 - uS j*a j :=
        ratSub_congr hP hB
      have h2 : (total (fun r => (uS r*delta j r)*delta m r) -
          total (fun r => (uS r*a r)*delta j r)) -
          total (fun r => (uS r*a r)*delta m r) ≐
          (0 - uS j*a j) - uS m*a m :=
        ratSub_congr h1 hC
      exact ratEq_trans hform (ratAdd_congr h2 (ratEq_refl _))
    have htotal : total (fun r => uS r*J a j r*J a m r) ≐
        a j*a m*(noise a uS - a j*uS j - a m*uS m) := by
      have hsum : total (fun r => uS r*J a j r*J a m r) ≐ (a j*a m)*total E :=
        ratEq_trans hexpand hfactor
      have hval : (a j*a m)*total E ≐
          (a j*a m)*((((0 - uS j*a j) - uS m*a m) + noise a uS)) :=
        ratMul_congr (ratEq_refl _) hinner
      exact ratEq_trans hsum (ratEq_trans hval
        (ring_cov_offdiag_collect (a j) (uS j) (a m) (uS m) (noise a uS)))
    exact ratEq_symm htotal



theorem total_mul_delta (r : Fin n) (f : V n) :
    total (fun j => f j*delta j r) ≐ f r := by
  have hr : f r*delta r r ≐ f r :=
    ratEq_trans (ratMul_congr (ratEq_refl _) (delta_eq_one_of_val_eq rfl)) (ratMul_one _)
  have hout : ∀ k, ¬ k.val = r.val → f k*delta k r ≐ 0 := by
    intro k hk
    exact ratEq_trans (ratMul_congr (ratEq_refl _) (delta_eq_zero_of_val_ne hk)) (ratMul_zero _)
  exact total_eq_single r (fun j => f j*delta j r) (f r) hr hout

theorem vJ_contract (a v : V n) (r : Fin n) :
    total (fun j => v j*J a j r) ≐ a r*(v r - mu a v) := by
  have hmucomm : total (fun j => v j*a j) ≐ mu a v :=
    total_congr (fun j => ratMul_comm (v j) (a j))
  have hfirst : total (fun j => (v j*a j)*delta j r) ≐ v r*a r :=
    total_mul_delta r (fun j => v j*a j)
  have hsecondscale : total (fun j => (v j*a j)*a r) ≐ total (fun j => v j*a j)*a r :=
    total_scale_right (a r) (fun j => v j*a j)
  have hsecond : total (fun j => (v j*a j)*a r) ≐ mu a v*a r :=
    ratEq_trans hsecondscale (ratMul_congr hmucomm (ratEq_refl _))
  calc total (fun j => v j*J a j r)
      ≐ total (fun j => (v j*a j)*delta j r - (v j*a j)*a r) :=
        total_congr (fun j => ring_vJ_expand (v j) (a j) (delta j r) (a r))
    _ ≐ total (fun j => (v j*a j)*delta j r) - total (fun j => (v j*a j)*a r) :=
        total_sub _ _
    _ ≐ v r*a r - mu a v*a r := ratSub_congr hfirst hsecond
    _ ≐ a r*(v r - mu a v) := ring_vJ_collect (v r) (a r) (mu a v)

theorem J_row_sum (a : V n) (r : Fin n) :
    total (fun m => J a m r) ≐ a r*(1 - total a) := by
  have hfirst : total (fun m => a m*delta m r) ≐ a r := total_mul_delta r a
  have hsecond : total (fun m => a m*a r) ≐ total a*a r := total_scale_right (a r) a
  calc total (fun m => J a m r)
      ≐ total (fun m => a m*delta m r - a m*a r) :=
        total_congr (fun m => ratMul_sub (a m) (delta m r) (a r))
    _ ≐ total (fun m => a m*delta m r) - total (fun m => a m*a r) := total_sub _ _
    _ ≐ a r - total a*a r := ratSub_congr hfirst hsecond
    _ ≐ a r*(1 - total a) := ring_J_collect (a r) (total a)

theorem J_row_sum_zero (a : V n) (ha : UnitMass a) (r : Fin n) :
    total (fun m => J a m r) ≐ 0 := by
  have hdiff : 1 - total a ≐ 0 :=
    ratEq_trans (ratSub_congr (ratEq_refl 1) ha) (ratSub_self 1)
  calc total (fun m => J a m r)
      ≐ a r*(1 - total a) := J_row_sum a r
    _ ≐ a r*0 := ratMul_congr (ratEq_refl _) hdiff
    _ ≐ 0 := ratMul_zero _

theorem covariance_row_zero (a uS : V n) (ha : UnitMass a) (j : Fin n) :
    total (fun m => covA a uS j m) ≐ 0 := by
  calc total (fun m => covA a uS j m)
      ≐ total (fun m => total (fun r => uS r*J a j r*J a m r)) :=
        total_congr (fun m => covA_factor a uS j m)
    _ ≐ total (fun r => total (fun m => uS r*J a j r*J a m r)) :=
        total_swap (fun m r => uS r*J a j r*J a m r)
    _ ≐ total (fun r => (uS r*J a j r)*total (fun m => J a m r)) :=
        total_congr (fun r => total_scale_left (uS r*J a j r) (fun m => J a m r))
    _ ≐ total (fun r => (uS r*J a j r)*0) :=
        total_congr (fun r => ratMul_congr (ratEq_refl _) (J_row_sum_zero a ha r))
    _ ≐ total (fun _ : Fin n => 0) := total_congr (fun r => ratMul_zero _)
    _ ≐ 0 := total_zero


theorem total_move_inner_index_out (F : Fin n → Fin n → Fin n → RatQ) :
    total (fun j => total (fun m => total (fun r => F j m r))) ≐
    total (fun r => total (fun j => total (fun m => F j m r))) := by
  have hinner : total (fun j => total (fun m => total (fun r => F j m r))) ≐
      total (fun j => total (fun r => total (fun m => F j m r))) := by
    apply total_congr
    intro j
    exact total_swap (fun m r => F j m r)
  have houter : total (fun j => total (fun r => total (fun m => F j m r))) ≐
      total (fun r => total (fun j => total (fun m => F j m r))) :=
    total_swap (fun j r => total (fun m => F j m r))
  exact ratEq_trans hinner houter

theorem cov_quadratic_term_factor (a uS v : V n) (j m : Fin n) :
    covA a uS j m*v j*v m ≐
      total (fun r => uS r*(v j*J a j r)*(v m*J a m r)) := by
  let T : RatQ := total (fun r => uS r*J a j r*J a m r)
  have hf : covA a uS j m ≐ T := covA_factor a uS j m
  calc covA a uS j m*v j*v m
      ≐ (T*v j)*v m :=
        ratMul_congr (ratMul_congr hf (ratEq_refl _)) (ratEq_refl _)
    _ ≐ T*(v j*v m) := ratMul_assoc T (v j) (v m)
    _ ≐ total (fun r => (uS r*J a j r*J a m r)*(v j*v m)) :=
        ratEq_symm (total_scale_right (v j*v m) (fun r => uS r*J a j r*J a m r))
    _ ≐ total (fun r => uS r*(v j*J a j r)*(v m*J a m r)) :=
        total_congr (fun r => ring_cov_factor_scalars (uS r) (J a j r) (J a m r) (v j) (v m))

theorem cov_inner_double (a uS v : V n) (r : Fin n) :
    total (fun j => total (fun m => uS r*(v j*J a j r)*(v m*J a m r))) ≐
      uS r*sq (total (fun j => v j*J a j r)) := by
  let x : V n := fun j => v j*J a j r
  calc total (fun j => total (fun m => uS r*(v j*J a j r)*(v m*J a m r)))
      ≐ total (fun j => total (fun m => uS r*((v j*J a j r)*(v m*J a m r)))) :=
        total_congr (fun j => total_congr (fun m =>
          ratMul_assoc (uS r) (v j*J a j r) (v m*J a m r)))
    _ ≐ total (fun j => uS r*total (fun m => (v j*J a j r)*(v m*J a m r))) :=
        total_congr (fun j => total_scale_left (uS r) (fun m => (v j*J a j r)*(v m*J a m r)))
    _ ≐ uS r*total (fun j => total (fun m => x j*x m)) :=
        total_scale_left (uS r) (fun j => total (fun m => x j*x m))
    _ ≐ uS r*(total x*total x) :=
        ratMul_congr (ratEq_refl _) (ratEq_symm (total_mul_total x x))
    _ ≐ uS r*sq (total x) := ratEq_refl _

theorem covariance_quadratic_full (a uS v : V n) :
    total (fun j => total (fun m => covA a uS j m*v j*v m)) ≐
      total (fun r => sq (a r)*uS r*sq (v r - mu a v)) := by
  calc total (fun j => total (fun m => covA a uS j m*v j*v m))
      ≐ total (fun j => total (fun m =>
          total (fun r => uS r*(v j*J a j r)*(v m*J a m r)))) :=
        total_congr (fun j => total_congr (fun m => cov_quadratic_term_factor a uS v j m))
    _ ≐ total (fun r => total (fun j => total (fun m =>
          uS r*(v j*J a j r)*(v m*J a m r)))) :=
        total_move_inner_index_out (fun j m r => uS r*(v j*J a j r)*(v m*J a m r))
    _ ≐ total (fun r => uS r*sq (total (fun j => v j*J a j r))) :=
        total_congr (fun r => cov_inner_double a uS v r)
    _ ≐ total (fun r => sq (a r)*uS r*sq (v r - mu a v)) :=
        total_congr (fun r => by
          have hc : total (fun j => v j*J a j r) ≐ a r*(v r - mu a v) :=
            vJ_contract a v r
          have hs : sq (total (fun j => v j*J a j r)) ≐ sq (a r*(v r - mu a v)) :=
            sq_congr hc
          exact ratEq_trans (ratMul_congr (ratEq_refl _) hs)
            (ring_u_sq_center (uS r) (a r) (v r - mu a v)))


theorem covA_diag (a uS : V n) (j : Fin n) :
    covA a uS j j ≐ uA a uS j := by
  change (if j.val = j.val then uA a uS j
    else a j*a j*(noise a uS - a j*uS j - a j*uS j)) ≐ uA a uS j
  split
  · exact ratEq_refl _
  · rename_i hne
    exact False.elim (hne rfl)

theorem covariance_quadratic_split (a uS v : V n) :
    total (fun j => total (fun m => covA a uS j m*v j*v m)) ≐
      total (fun j => uA a uS j*sq (v j)) +
      total (fun j => omitSum j (fun m => covA a uS j m*v j*v m)) := by
  have hpoint : ∀ j, total (fun m => covA a uS j m*v j*v m) ≐
      uA a uS j*sq (v j) + omitSum j (fun m => covA a uS j m*v j*v m) := by
    intro j
    have hcov : covA a uS j j ≐ uA a uS j := covA_diag a uS j
    have hrepl : (covA a uS j j*v j)*v j ≐ (uA a uS j*v j)*v j :=
      ratMul_congr (ratMul_congr hcov (ratEq_refl _)) (ratEq_refl _)
    have hdiag : covA a uS j j*v j*v j ≐ uA a uS j*sq (v j) :=
      ratEq_trans hrepl (ratMul_assoc (uA a uS j) (v j) (v j))
    calc total (fun m => covA a uS j m*v j*v m)
        ≐ covA a uS j j*v j*v j + omitSum j (fun m => covA a uS j m*v j*v m) :=
          total_split j (fun m => covA a uS j m*v j*v m)
      _ ≐ uA a uS j*sq (v j) + omitSum j (fun m => covA a uS j m*v j*v m) :=
          ratAdd_congr hdiag (ratEq_refl _)
  calc total (fun j => total (fun m => covA a uS j m*v j*v m))
      ≐ total (fun j => uA a uS j*sq (v j) +
          omitSum j (fun m => covA a uS j m*v j*v m)) :=
        total_congr hpoint
    _ ≐ total (fun j => uA a uS j*sq (v j)) +
          total (fun j => omitSum j (fun m => covA a uS j m*v j*v m)) :=
        total_add _ _

theorem covariance_recovery (a uS v : V n) :
    repairedVar a uS v (C 0) ≐
      eq33Var a uS v (C 0) + total (fun j => omitSum j (fun m => covA a uS j m * v j * v m)) := by
  have hfull := covariance_quadratic_full a uS v
  have hsplit := covariance_quadratic_split a uS v
  have hcenter : total (fun r => sq (a r)*uS r*sq (v r - mu a v)) ≐
      total (fun j => uA a uS j*sq (v j)) +
      total (fun j => omitSum j (fun m => covA a uS j m*v j*v m)) :=
    ratEq_trans (ratEq_symm hfull) hsplit
  calc repairedVar a uS v (C 0)
      ≐ noise a (C 0) +
          (total (fun j => uA a uS j*sq (v j)) +
           total (fun j => omitSum j (fun m => covA a uS j m*v j*v m))) :=
        ratAdd_congr (ratEq_refl _) hcenter
    _ ≐ (noise a (C 0) + total (fun j => uA a uS j*sq (v j))) +
          total (fun j => omitSum j (fun m => covA a uS j m*v j*v m)) :=
        ratEq_symm (ratAdd_assoc _ _ _)
    _ ≐ eq33Var a uS v (C 0) +
          total (fun j => omitSum j (fun m => covA a uS j m*v j*v m)) :=
        ratEq_refl _


theorem mu_eq_of_constant (a v : V n) (ha : UnitMass a) (hv : Constant v) (j : Fin n) :
    mu a v ≐ v j := by
  calc mu a v
      ≐ total (fun i => a i*v j) :=
        total_congr (fun i => ratMul_congr (ratEq_refl _) (hv i j))
    _ ≐ total a*v j := total_scale_right (v j) a
    _ ≐ 1*v j := ratMul_congr ha (ratEq_refl _)
    _ ≐ v j := ratOne_mul _

theorem center_zero_of_constant (a v : V n) (ha : UnitMass a) (hv : Constant v) (j : Fin n) :
    v j - mu a v ≐ 0 := by
  have hm : mu a v ≐ v j := mu_eq_of_constant a v ha hv j
  calc v j - mu a v
      ≐ v j - v j := ratSub_congr (ratEq_refl _) hm
    _ ≐ 0 := ratSub_self _

theorem sq_zero_of_eq {x : RatQ} (h : x ≐ 0) : sq x ≐ 0 := by
  calc sq x
      ≐ 0*0 := ratMul_congr h h
    _ ≐ 0 := ratZero_mul 0

theorem repaired_zero_iff (a uS v : V n) (ha : UnitMass a)
    (hp : ∀ j, 0 < a j ∧ 0 < uS j) :
    (repairedVar a uS v (C 0) ≐ 0) ↔ Constant v := by
  let T : RatQ := total (fun j => sq (a j)*uS j*sq (v j - mu a v))
  have hnn : NN (fun j => sq (a j)*uS j*sq (v j - mu a v)) := by
    intro j
    exact ratMul_nonneg
      (ratMul_nonneg (ratSq_nonneg _) (ratLe_of_lt (hp j).right))
      (ratSq_nonneg _)
  have hrepT : repairedVar a uS v (C 0) ≐ T := by
    calc repairedVar a uS v (C 0)
        ≐ 0 + T := ratAdd_congr (noise_zero a) (ratEq_refl _)
      _ ≐ T := ratZero_add _
  constructor
  · intro hz
    have hTz : T ≐ 0 := ratEq_trans (ratEq_symm hrepT) hz
    have hall : ∀ j, sq (a j)*uS j*sq (v j - mu a v) ≐ 0 :=
      total_zero_imp_all_zero hnn hTz
    intro i j
    have hcenter_of : ∀ k, v k - mu a v ≐ 0 := by
      intro k
      have hposfactor : 0 < sq (a k)*uS k :=
        ratMul_pos (ratMul_pos (hp k).left (hp k).left) (hp k).right
      have hsq : sq (v k - mu a v) ≐ 0 :=
        ratMul_eq_zero_right_of_pos hposfactor (hall k)
      exact ratSq_eq_zero_imp hsq
    have hi : v i ≐ mu a v := ratEq_of_sub_eq_zero (hcenter_of i)
    have hj : v j ≐ mu a v := ratEq_of_sub_eq_zero (hcenter_of j)
    exact ratEq_trans hi (ratEq_symm hj)
  · intro hv
    have hTzero : T ≐ 0 := by
      calc T
          ≐ total (fun _ : Fin n => 0) := total_congr (fun j => by
            have hd : v j - mu a v ≐ 0 := center_zero_of_constant a v ha hv j
            have hsq : sq (v j - mu a v) ≐ 0 := sq_zero_of_eq hd
            exact ratEq_trans
              (ratMul_congr (ratEq_refl _) hsq)
              (ratMul_zero _))
        _ ≐ 0 := total_zero
    exact ratEq_trans hrepT hTzero


theorem center_shift_point (a v : V n) (ha : UnitMass a) (c : RatQ) (j : Fin n) :
    (shift c v) j - mu a (shift c v) ≐ v j - mu a v := by
  have hmu : mu a (shift c v) ≐ mu a v + c := mu_shift a v ha c
  calc (shift c v) j - mu a (shift c v)
      ≐ (v j + c) - (mu a v + c) := ratSub_congr (ratEq_refl _) hmu
    _ ≐ v j - mu a v := ring_center_shift (v j) (mu a v) c

theorem varQ_inner_key_shift (a v : V n) (ha : UnitMass a) (k : K n d) (b : V d) (r : Fin d) :
    total (fun j => a j*(v j - mu a v)*(keyShift b k) j r) ≐
      total (fun j => a j*(v j - mu a v)*k j r) := by
  let w : V n := fun j => a j*(v j - mu a v)
  have hwz : total w ≐ 0 := centered_weighted_sum_zero a v ha
  calc total (fun j => a j*(v j - mu a v)*(keyShift b k) j r)
      ≐ total (fun j => w j*k j r + w j*b r) :=
        total_congr (fun j => ratMul_add (w j) (k j r) (b r))
    _ ≐ total (fun j => w j*k j r) + total (fun j => w j*b r) := total_add _ _
    _ ≐ total (fun j => w j*k j r) + total w*b r :=
        ratAdd_congr (ratEq_refl _) (total_scale_right (b r) w)
    _ ≐ total (fun j => w j*k j r) + 0*b r :=
        ratAdd_congr (ratEq_refl _) (ratMul_congr hwz (ratEq_refl _))
    _ ≐ total (fun j => w j*k j r) + 0 :=
        ratAdd_congr (ratEq_refl _) (ratZero_mul _)
    _ ≐ total (fun j => w j*k j r) := ratAdd_zero _
    _ ≐ total (fun j => a j*(v j - mu a v)*k j r) := ratEq_refl _

theorem varQ_both_shifts (a : V n) (uQ : V d) (k : K n d) (v : V n)
    (ha : UnitMass a) (c : RatQ) (b : V d) :
    varQ a uQ (keyShift b k) (shift c v) ≐ varQ a uQ k v := by
  have hinner : ∀ r,
      total (fun j => a j*((shift c v) j - mu a (shift c v))*(keyShift b k) j r) ≐
        total (fun j => a j*(v j - mu a v)*k j r) := by
    intro r
    have hk := varQ_inner_key_shift a (shift c v) ha k b r
    have hc : total (fun j => a j*((shift c v) j - mu a (shift c v))*k j r) ≐
        total (fun j => a j*(v j - mu a v)*k j r) := by
      apply total_congr
      intro j
      have hw : (shift c v) j - mu a (shift c v) ≐ v j - mu a v :=
        center_shift_point a v ha c j
      exact ratMul_congr (ratMul_congr (ratEq_refl _) hw) (ratEq_refl _)
    exact ratEq_trans hk hc
  calc varQ a uQ (keyShift b k) (shift c v)
      ≐ total (fun r => uQ r*sq (total (fun j => a j*(v j - mu a v)*k j r))) :=
        total_congr (fun r => ratMul_congr (ratEq_refl _) (sq_congr (hinner r)))
    _ ≐ varQ a uQ k v := ratEq_refl _

theorem varQ_nonneg (a : V n) (uQ : V d) (k : K n d) (v : V n) (hu : NN uQ) :
    0 ≤ varQ a uQ k v := by
  apply total_nonneg
  intro r
  exact ratMul_nonneg (hu r) (ratSq_nonneg _)

theorem varQ_constant_zero (a : V n) (uQ : V d) (k : K n d) (v : V n)
    (ha : UnitMass a) (hv : Constant v) :
    varQ a uQ k v ≐ 0 := by
  have hinnerzero : ∀ r,
      total (fun j => a j*(v j - mu a v)*k j r) ≐ 0 := by
    intro r
    calc total (fun j => a j*(v j - mu a v)*k j r)
        ≐ total (fun _ : Fin n => 0) := total_congr (fun j => by
          have hd : v j - mu a v ≐ 0 := center_zero_of_constant a v ha hv j
          have haw : a j*(v j - mu a v) ≐ 0 :=
            ratEq_trans (ratMul_congr (ratEq_refl _) hd) (ratMul_zero _)
          exact ratEq_trans (ratMul_congr haw (ratEq_refl _)) (ratZero_mul _))
      _ ≐ 0 := total_zero
  calc varQ a uQ k v
      ≐ total (fun _ : Fin d => 0) := total_congr (fun r => by
        have hs : sq (total (fun j => a j*(v j - mu a v)*k j r)) ≐ 0 :=
          sq_zero_of_eq (hinnerzero r)
        exact ratEq_trans (ratMul_congr (ratEq_refl _) hs) (ratMul_zero _))
    _ ≐ 0 := total_zero

end ProbFormerShift
