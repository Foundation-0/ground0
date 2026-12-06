namespace W1

-- Ring core mechanically adapted from ../hist0ria_ab_fusion/lean/Hist0riaAB/IntRingNorm.lean.
theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add c a b, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nat_mul_assoc (a b : Nat) : ∀ c : Nat, a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    change a * b * c + a * b = a * (b * c + b)
    rw [nat_mul_assoc a b c, Nat.mul_add]

-- ============================================================================
-- 2. Zero-Axiom `Int` Commutative Ring via Grothendieck Pairs (`subPair`)
-- ============================================================================

def subPairAux : Nat → Nat → Int
  | 0, a => Int.ofNat a
  | b + 1, 0 => Int.negSucc b
  | b + 1, a + 1 => subPairAux b a

def subPair (a b : Nat) : Int := subPairAux b a

theorem subPair_eq_subNatNat (a b : Nat) : subPair a b = Int.subNatNat a b := by
  induction b generalizing a with
  | zero =>
    unfold subPair subPairAux Int.subNatNat
    change Int.ofNat a = match 0 - a with | 0 => Int.ofNat (a - 0) | k + 1 => Int.negSucc k
    rw [Nat.zero_sub, Nat.sub_zero]
  | succ b ih =>
    cases a with
    | zero =>
      unfold subPair subPairAux Int.subNatNat
      change Int.negSucc b = match (b + 1) - 0 with | 0 => Int.ofNat (0 - (b + 1)) | k + 1 => Int.negSucc k
      rw [Nat.sub_zero]
    | succ a =>
      change subPair a b = Int.subNatNat (a + 1) (b + 1)
      rw [ih a]
      unfold Int.subNatNat
      rw [Nat.succ_sub_succ, Nat.succ_sub_succ]

theorem subPair_add_cancel (a b : Nat) : ∀ k : Nat, subPair (a + k) (b + k) = subPair a b
  | 0 => rfl
  | k + 1 => by
    change subPair (a + k) (b + k) = subPair a b
    exact subPair_add_cancel a b k

theorem subPair_of_add_eq {a b c d : Nat} (h : a + d = c + b) :
    subPair a b = subPair c d := by
  calc subPair a b = subPair (a + d) (b + d) := (subPair_add_cancel a b d).symm
    _ = subPair (c + b) (d + b) := by rw [h, Nat.add_comm b d]
    _ = subPair c d := subPair_add_cancel c d b

def zPos : Int → Nat
  | .ofNat n => n
  | .negSucc _ => 0

def zNeg : Int → Nat
  | .ofNat _ => 0
  | .negSucc n => n + 1

theorem z_eq_subPair : ∀ x : Int, x = subPair (zPos x) (zNeg x)
  | .ofNat _ => rfl
  | .negSucc _ => rfl

theorem subPair_neg (a b : Nat) : -(subPair a b) = subPair b a := by
  induction b generalizing a with
  | zero =>
    cases a with
    | zero => rfl
    | succ a => rfl
  | succ b ih =>
    cases a with
    | zero => rfl
    | succ a => exact ih a

theorem subPair_add (a b c d : Nat) :
    subPair a b + subPair c d = subPair (a + c) (b + d) := by
  induction b generalizing a with
  | zero =>
    induction d generalizing c with
    | zero => rfl
    | succ d ihd =>
      cases c with
      | zero =>
        change Int.ofNat a + Int.negSucc d = subPair (a + 0) (0 + (d + 1))
        rw [Nat.add_zero, Nat.zero_add]
        exact (subPair_eq_subNatNat a (d + 1)).symm
      | succ c =>
        change subPair a 0 + subPair c d = subPair (a + (c + 1)) (0 + (d + 1))
        rw [ihd c, Nat.add_succ, Nat.zero_add, Nat.zero_add]
        rfl
  | succ b ihb =>
    cases a with
    | zero =>
      clear ihb
      induction d generalizing c with
      | zero =>
        change Int.negSucc b + Int.ofNat c = subPair (0 + c) ((b + 1) + 0)
        rw [Nat.zero_add, Nat.add_zero]
        exact (subPair_eq_subNatNat c (b + 1)).symm
      | succ d ihd =>
        cases c with
        | zero =>
          change Int.negSucc (b + d + 1) = subPair 0 ((b + 1) + (d + 1))
          rw [Nat.add_succ, Nat.succ_add]
          rfl
        | succ c =>
          change subPair 0 (b + 1) + subPair c d = subPair (0 + (c + 1)) ((b + 1) + (d + 1))
          rw [ihd c, Nat.add_succ, Nat.add_succ]
          rfl
    | succ a =>
      change subPair a b + subPair c d = subPair (a + 1 + c) (b + 1 + d)
      rw [ihb a, Nat.succ_add, Nat.succ_add]
      rfl

theorem subPair_mul_ofNat (a b c : Nat) :
    subPair a b * Int.ofNat c = subPair (a * c) (b * c) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero =>
      change Int.ofNat (0 * c) = subPair (0 * c) (0 * c)
      rw [Nat.zero_mul]
      rfl
    | succ k =>
      change Int.negSucc k * Int.ofNat c = subPair (0 * c) ((k + 1) * c)
      rw [Nat.zero_mul]
      cases c with
      | zero =>
        rw [Nat.mul_zero]
        rfl
      | succ m =>
        change Int.negOfNat (Nat.succ k * Nat.succ m) = subPair 0 (Nat.succ k * Nat.succ m)
        have hpos : Nat.succ k * Nat.succ m = (Nat.succ k * m + k) + 1 := by
          change Nat.succ k * m + Nat.succ k = Nat.succ k * m + k + 1
          rw [Nat.add_succ]
        rw [hpos]
        rfl
  | succ a ih =>
    cases b with
    | zero =>
      change Int.ofNat ((a + 1) * c) = subPair ((a + 1) * c) (0 * c)
      rw [Nat.zero_mul]
      rfl
    | succ b =>
      change subPair a b * Int.ofNat c = subPair ((a + 1) * c) ((b + 1) * c)
      rw [ih b]
      apply subPair_of_add_eq
      rw [nat_add_mul a 1 c, nat_add_mul b 1 c, Nat.one_mul]
      rw [Nat.add_comm (b * c) c, ← Nat.add_assoc, Nat.add_comm (a * c) c, Nat.add_assoc]

theorem subPair_mul_negSucc (a b d : Nat) :
    subPair a b * Int.negSucc d = subPair (b * (d + 1)) (a * (d + 1)) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero =>
      change Int.negOfNat (0 * Nat.succ d) = subPair (0 * (d + 1)) (0 * (d + 1))
      rw [Nat.zero_mul]
      rfl
    | succ k =>
      change Int.ofNat (Nat.succ k * Nat.succ d) = subPair ((k + 1) * (d + 1)) (0 * (d + 1))
      rw [Nat.zero_mul]
      rfl
  | succ a ih =>
    cases b with
    | zero =>
      change Int.negOfNat (Nat.succ a * Nat.succ d) = subPair (0 * (d + 1)) ((a + 1) * (d + 1))
      rw [Nat.zero_mul]
      have hpos : Nat.succ a * Nat.succ d = (Nat.succ a * d + a) + 1 := by
        change Nat.succ a * d + Nat.succ a = Nat.succ a * d + a + 1
        rw [Nat.add_succ]
      rw [hpos]
      rfl
    | succ b =>
      change subPair a b * Int.negSucc d = subPair ((b + 1) * (d + 1)) ((a + 1) * (d + 1))
      rw [ih b]
      apply subPair_of_add_eq
      rw [nat_add_mul a 1 (d + 1), nat_add_mul b 1 (d + 1), Nat.one_mul]
      rw [Nat.add_comm (a * (d + 1)) (d + 1), ← Nat.add_assoc,
          Nat.add_comm (b * (d + 1)) (d + 1), Nat.add_assoc]

theorem subPair_mul (a b c d : Nat) :
    subPair a b * subPair c d = subPair (a * c + b * d) (a * d + b * c) := by
  induction d generalizing c with
  | zero =>
    rw [Nat.mul_zero, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
    exact subPair_mul_ofNat a b c
  | succ d ihd =>
    cases c with
    | zero =>
      rw [Nat.mul_zero, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
      exact subPair_mul_negSucc a b d
    | succ c =>
      change subPair a b * subPair c d =
        subPair (a * (c + 1) + b * (d + 1)) (a * (d + 1) + b * (c + 1))
      rw [ihd c]
      apply subPair_of_add_eq
      rw [Nat.mul_succ a d, Nat.mul_succ b c, Nat.mul_succ a c, Nat.mul_succ b d]
      have lhs : (a * c + b * d) + (a * d + a + (b * c + b)) =
          ((a * c + b * d) + (a * d + b * c)) + (a + b) := by
        rw [Nat.add_assoc (a * d) a (b * c + b),
            Nat.add_comm a (b * c + b), Nat.add_assoc (b * c) b a,
            Nat.add_comm b a, ← Nat.add_assoc (a * d) (b * c) (a + b),
            ← Nat.add_assoc (a * c + b * d) (a * d + b * c) (a + b)]
      have rhs : (a * c + a + (b * d + b)) + (a * d + b * c) =
          ((a * c + b * d) + (a * d + b * c)) + (a + b) := by
        rw [Nat.add_assoc (a * c) a (b * d + b),
            Nat.add_comm a (b * d + b), Nat.add_assoc (b * d) b a,
            Nat.add_comm b a, ← Nat.add_assoc (a * c) (b * d) (a + b),
            Nat.add_assoc (a * c + b * d) (a + b) (a * d + b * c),
            Nat.add_comm (a + b) (a * d + b * c),
            ← Nat.add_assoc (a * c + b * d) (a * d + b * c) (a + b)]
      rw [lhs, rhs]

theorem z_add_comm (x y : Int) : x + y = y + x := by
  rw [z_eq_subPair x, z_eq_subPair y, subPair_add, subPair_add,
      Nat.add_comm (zPos x) (zPos y), Nat.add_comm (zNeg x) (zNeg y)]

theorem z_add_assoc (x y z : Int) : x + y + z = x + (y + z) := by
  rw [z_eq_subPair x, z_eq_subPair y, z_eq_subPair z,
      subPair_add, subPair_add, subPair_add, subPair_add,
      Nat.add_assoc, Nat.add_assoc]

theorem z_add_zero (x : Int) : x + 0 = x := Int.add_zero x

theorem z_zero_add (x : Int) : 0 + x = x := by
  rw [z_add_comm, z_add_zero]

theorem z_neg_neg (x : Int) : -(-x) = x := Int.neg_neg x

theorem z_add_right_neg (x : Int) : x + -x = 0 := by
  rw [z_eq_subPair x, subPair_neg, subPair_add]
  change subPair (zPos x + zNeg x) (zNeg x + zPos x) = subPair 0 0
  apply subPair_of_add_eq
  rw [Nat.add_zero, Nat.zero_add, Nat.add_comm]

theorem z_add_left_neg (x : Int) : -x + x = 0 := by
  rw [z_add_comm, z_add_right_neg]

theorem z_neg_add (x y : Int) : -(x + y) = -x + -y := by
  rw [z_eq_subPair x, z_eq_subPair y, subPair_add, subPair_neg, subPair_neg, subPair_neg, subPair_add]

theorem z_sub_eq_add_neg (x y : Int) : x - y = x + -y := Int.sub_eq_add_neg

theorem z_mul_comm (x y : Int) : x * y = y * x := by
  rw [z_eq_subPair x, z_eq_subPair y, subPair_mul, subPair_mul]
  rw [Nat.mul_comm (zPos x) (zPos y), Nat.mul_comm (zNeg x) (zNeg y),
      Nat.mul_comm (zPos x) (zNeg y), Nat.mul_comm (zNeg x) (zPos y),
      Nat.add_comm (zNeg y * zPos x) (zPos y * zNeg x)]

theorem z_one_mul (x : Int) : 1 * x = x := Int.one_mul x

theorem z_mul_one (x : Int) : x * 1 = x := by
  rw [z_mul_comm, z_one_mul]

theorem z_mul_zero (x : Int) : x * 0 = 0 := Int.mul_zero x

theorem z_zero_mul (x : Int) : 0 * x = 0 := by
  rw [z_mul_comm, z_mul_zero]

theorem z_neg_mul (x y : Int) : (-x) * y = -(x * y) := by
  rw [z_eq_subPair x, z_eq_subPair y, subPair_neg, subPair_mul, subPair_mul, subPair_neg]
  rw [Nat.add_comm (zNeg x * zPos y) (zPos x * zNeg y),
      Nat.add_comm (zNeg x * zNeg y) (zPos x * zPos y)]

theorem z_mul_neg (x y : Int) : x * (-y) = -(x * y) := by
  rw [z_mul_comm, z_neg_mul, z_mul_comm]

theorem z_mul_add (x y z : Int) : x * (y + z) = x * y + x * z := by
  rw [z_eq_subPair x, z_eq_subPair y, z_eq_subPair z,
      subPair_add, subPair_mul, subPair_mul, subPair_mul, subPair_add]
  rw [Nat.mul_add (zPos x), Nat.mul_add (zNeg x), Nat.mul_add (zPos x), Nat.mul_add (zNeg x)]
  have h1 : (zPos x * zPos y + zPos x * zPos z) + (zNeg x * zNeg y + zNeg x * zNeg z) =
      (zPos x * zPos y + zNeg x * zNeg y) + (zPos x * zPos z + zNeg x * zNeg z) := by
    rw [Nat.add_assoc (zPos x * zPos y),
        ← Nat.add_assoc (zPos x * zPos z),
        Nat.add_comm (zPos x * zPos z) (zNeg x * zNeg y),
        Nat.add_assoc (zNeg x * zNeg y),
        ← Nat.add_assoc (zPos x * zPos y)]
  have h2 : (zPos x * zNeg y + zPos x * zNeg z) + (zNeg x * zPos y + zNeg x * zPos z) =
      (zPos x * zNeg y + zNeg x * zPos y) + (zPos x * zNeg z + zNeg x * zPos z) := by
    rw [Nat.add_assoc (zPos x * zNeg y),
        ← Nat.add_assoc (zPos x * zNeg z),
        Nat.add_comm (zPos x * zNeg z) (zNeg x * zPos y),
        Nat.add_assoc (zNeg x * zPos y),
        ← Nat.add_assoc (zPos x * zNeg y)]
  rw [h1, h2]

theorem z_add_mul (x y z : Int) : (x + y) * z = x * z + y * z := by
  rw [z_mul_comm (x + y) z, z_mul_add z x y, z_mul_comm z x, z_mul_comm z y]

theorem z_sub_mul (x y z : Int) : (x - y) * z = x * z - y * z := by
  rw [z_sub_eq_add_neg, z_add_mul, z_neg_mul, ← z_sub_eq_add_neg]

theorem z_mul_sub (x y z : Int) : x * (y - z) = x * y - x * z := by
  rw [z_sub_eq_add_neg, z_mul_add, z_mul_neg, ← z_sub_eq_add_neg]

theorem z_mul_assoc (x y z : Int) : x * y * z = x * (y * z) := by
  rw [z_eq_subPair x, z_eq_subPair y, z_eq_subPair z,
      subPair_mul, subPair_mul, subPair_mul, subPair_mul]
  let xp := zPos x; let xn := zNeg x
  let yp := zPos y; let yn := zNeg y
  let zp := zPos z; let zn := zNeg z
  change subPair ((xp * yp + xn * yn) * zp + (xp * yn + xn * yp) * zn)
                 ((xp * yp + xn * yn) * zn + (xp * yn + xn * yp) * zp) =
         subPair (xp * (yp * zp + yn * zn) + xn * (yp * zn + yn * zp))
                 (xp * (yp * zn + yn * zp) + xn * (yp * zp + yn * zn))
  rw [nat_add_mul, nat_add_mul, nat_add_mul, nat_add_mul,
      Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc,
      nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc]
  have h1 : (xp * (yp * zp) + xn * (yn * zp)) + (xp * (yn * zn) + xn * (yp * zn)) =
      (xp * (yp * zp) + xp * (yn * zn)) + (xn * (yp * zn) + xn * (yn * zp)) := by
    rw [Nat.add_assoc (xp * (yp * zp)),
        ← Nat.add_assoc (xn * (yn * zp)),
        Nat.add_comm (xn * (yn * zp)) (xp * (yn * zn)),
        Nat.add_assoc (xp * (yn * zn)),
        Nat.add_comm (xn * (yn * zp)) (xn * (yp * zn)),
        ← Nat.add_assoc (xp * (yp * zp))]
  have h2 : (xp * (yp * zn) + xn * (yn * zn)) + (xp * (yn * zp) + xn * (yp * zp)) =
      (xp * (yp * zn) + xp * (yn * zp)) + (xn * (yp * zp) + xn * (yn * zn)) := by
    rw [Nat.add_assoc (xp * (yp * zn)),
        ← Nat.add_assoc (xn * (yn * zn)),
        Nat.add_comm (xn * (yn * zn)) (xp * (yn * zp)),
        Nat.add_assoc (xp * (yn * zp)),
        Nat.add_comm (xn * (yn * zn)) (xn * (yp * zp)),
        ← Nat.add_assoc (xp * (yp * zn))]
  rw [h1, h2]

inductive ZExpr where
  | const (c : Int)
  | var   (i : Nat)
  | neg   (a : ZExpr)
  | add   (a b : ZExpr)
  | sub   (a b : ZExpr)
  | mul   (a b : ZExpr)
  deriving Repr

instance : Add ZExpr := ⟨ZExpr.add⟩
instance : Sub ZExpr := ⟨ZExpr.sub⟩
instance : Mul ZExpr := ⟨ZExpr.mul⟩
instance : Neg ZExpr := ⟨ZExpr.neg⟩
instance (n : Nat) : OfNat ZExpr n := ⟨ZExpr.const (Int.ofNat n)⟩

def zLookup : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => zLookup xs k

def ZExpr.eval (env : List Int) : ZExpr → Int
  | .const c => c
  | .var i   => zLookup env i
  | .neg a   => -(a.eval env)
  | .add a b => a.eval env + b.eval env
  | .sub a b => a.eval env - b.eval env
  | .mul a b => a.eval env * b.eval env

abbrev ZMonom := List Nat
abbrev ZPoly  := List (ZMonom × Int)

def zEvalMonom (env : List Int) : ZMonom → Int
  | [] => 1
  | i :: is => zLookup env i * zEvalMonom env is

def zEvalPoly (env : List Int) : ZPoly → Int
  | [] => 0
  | (m, c) :: rest => c * zEvalMonom env m + zEvalPoly env rest

def zNatBle : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | m + 1, n + 1 => zNatBle m n

def zNatCmp : Nat → Nat → Ordering
  | 0, 0 => .eq
  | 0, _ + 1 => .lt
  | _ + 1, 0 => .gt
  | m + 1, n + 1 => zNatCmp m n

theorem zNatCmp_eq : ∀ m n : Nat, zNatCmp m n = .eq → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Ordering.noConfusion h
  | _ + 1, 0, h => Ordering.noConfusion h
  | m + 1, n + 1, h => congrArg Nat.succ (zNatCmp_eq m n h)

def zInsertVar (i : Nat) : ZMonom → ZMonom
  | [] => [i]
  | j :: js =>
    match zNatBle i j with
    | true  => i :: j :: js
    | false => j :: zInsertVar i js

def zMulMonom : ZMonom → ZMonom → ZMonom
  | [], m2 => m2
  | i :: is, m2 => zInsertVar i (zMulMonom is m2)

def zCmpMonom : ZMonom → ZMonom → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    match zNatCmp x y with
    | .lt => .lt
    | .eq => zCmpMonom xs ys
    | .gt => .gt

theorem zCmpMonom_eq : ∀ m1 m2 : ZMonom, zCmpMonom m1 m2 = .eq → m1 = m2
  | [], [], _ => rfl
  | [], _ :: _, h => Ordering.noConfusion h
  | _ :: _, [], h => Ordering.noConfusion h
  | x :: xs, y :: ys, h => by
    unfold zCmpMonom at h
    cases hc : zNatCmp x y with
    | lt => rw [hc] at h; exact Ordering.noConfusion h
    | gt => rw [hc] at h; exact Ordering.noConfusion h
    | eq =>
      rw [hc] at h
      have hxy : x = y := zNatCmp_eq x y hc
      have hxs : xs = ys := zCmpMonom_eq xs ys h
      rw [hxy, hxs]

def zIntIsZero : Int → Bool
  | .ofNat n =>
    match n with
    | 0 => true
    | _ + 1 => false
  | .negSucc _ => false

theorem zIntIsZero_spec : ∀ c : Int, zIntIsZero c = true → c = 0
  | .ofNat 0, _ => rfl
  | .ofNat (_ + 1), h => Bool.noConfusion h
  | .negSucc _, h => Bool.noConfusion h

def zInsertTerm (m : ZMonom) (c : Int) : ZPoly → ZPoly
  | [] =>
    match zIntIsZero c with
    | true  => []
    | false => [(m, c)]
  | (m', c') :: rest =>
    match zCmpMonom m m' with
    | .lt =>
      match zIntIsZero c with
      | true  => (m', c') :: rest
      | false => (m, c) :: (m', c') :: rest
    | .eq =>
      let s := c + c'
      match zIntIsZero s with
      | true  => rest
      | false => (m', s) :: rest
    | .gt => (m', c') :: zInsertTerm m c rest

def zAddPoly : ZPoly → ZPoly → ZPoly
  | [], q => q
  | (m, c) :: ps, q => zInsertTerm m c (zAddPoly ps q)

def zNegPoly : ZPoly → ZPoly
  | [] => []
  | (m, c) :: ps =>
    match zIntIsZero (-c) with
    | true  => zNegPoly ps
    | false => (m, -c) :: zNegPoly ps

def zMulTermPoly (m : ZMonom) (c : Int) : ZPoly → ZPoly
  | [] => []
  | (m', c') :: qs => zInsertTerm (zMulMonom m m') (c * c') (zMulTermPoly m c qs)

def zMulPoly : ZPoly → ZPoly → ZPoly
  | [], _ => []
  | (m, c) :: ps, q => zAddPoly (zMulTermPoly m c q) (zMulPoly ps q)

def zNorm : ZExpr → ZPoly
  | .const c =>
    match zIntIsZero c with
    | true  => []
    | false => [([], c)]
  | .var i   => [([i], 1)]
  | .neg a   => zNegPoly (zNorm a)
  | .add a b => zAddPoly (zNorm a) (zNorm b)
  | .sub a b => zAddPoly (zNorm a) (zNegPoly (zNorm b))
  | .mul a b => zMulPoly (zNorm a) (zNorm b)

theorem zEvalMonom_insertVar (env : List Int) (i : Nat) :
    ∀ m : ZMonom, zEvalMonom env (zInsertVar i m) = zLookup env i * zEvalMonom env m
  | [] => rfl
  | j :: js => by
    unfold zInsertVar
    cases zNatBle i j with
    | true => rfl
    | false =>
      change zLookup env j * zEvalMonom env (zInsertVar i js) =
        zLookup env i * (zLookup env j * zEvalMonom env js)
      rw [zEvalMonom_insertVar env i js]
      rw [← z_mul_assoc, z_mul_comm (zLookup env j) (zLookup env i), z_mul_assoc]

theorem zEvalMonom_mulMonom (env : List Int) :
    ∀ m1 m2 : ZMonom, zEvalMonom env (zMulMonom m1 m2) = zEvalMonom env m1 * zEvalMonom env m2
  | [], m2 => by
    change zEvalMonom env m2 = 1 * zEvalMonom env m2
    exact (z_one_mul (zEvalMonom env m2)).symm
  | i :: is, m2 => by
    change zEvalMonom env (zInsertVar i (zMulMonom is m2)) =
      (zLookup env i * zEvalMonom env is) * zEvalMonom env m2
    rw [zEvalMonom_insertVar, zEvalMonom_mulMonom env is m2, z_mul_assoc]

theorem zEvalPoly_insertTerm (env : List Int) (m : ZMonom) (c : Int) :
    ∀ p : ZPoly, zEvalPoly env (zInsertTerm m c p) = c * zEvalMonom env m + zEvalPoly env p
  | [] => by
    unfold zInsertTerm
    cases hz : zIntIsZero c with
    | true =>
      have hc0 : c = 0 := zIntIsZero_spec c hz
      change 0 = c * zEvalMonom env m + 0
      rw [hc0, z_zero_mul, z_zero_add]
    | false => rfl
  | (m', c') :: rest => by
    unfold zInsertTerm
    cases hcmp : zCmpMonom m m' with
    | lt =>
      cases hz : zIntIsZero c with
      | true =>
        have hc0 : c = 0 := zIntIsZero_spec c hz
        change zEvalPoly env ((m', c') :: rest) =
          c * zEvalMonom env m + zEvalPoly env ((m', c') :: rest)
        rw [hc0, z_zero_mul, z_zero_add]
      | false => rfl
    | eq =>
      have hm_eq : m = m' := zCmpMonom_eq m m' hcmp
      dsimp only
      cases hz : zIntIsZero (c + c') with
      | true =>
        have hs0 : c + c' = 0 := zIntIsZero_spec (c + c') hz
        change zEvalPoly env rest =
          c * zEvalMonom env m + (c' * zEvalMonom env m' + zEvalPoly env rest)
        rw [hm_eq, ← z_add_assoc, ← z_add_mul, hs0, z_zero_mul, z_zero_add]
      | false =>
        change (c + c') * zEvalMonom env m' + zEvalPoly env rest =
          c * zEvalMonom env m + (c' * zEvalMonom env m' + zEvalPoly env rest)
        rw [hm_eq, z_add_mul, z_add_assoc]
    | gt =>
      change c' * zEvalMonom env m' + zEvalPoly env (zInsertTerm m c rest) =
        c * zEvalMonom env m + (c' * zEvalMonom env m' + zEvalPoly env rest)
      rw [zEvalPoly_insertTerm env m c rest]
      rw [← z_add_assoc, z_add_comm (c' * zEvalMonom env m') (c * zEvalMonom env m), z_add_assoc]

theorem zEvalPoly_addPoly (env : List Int) :
    ∀ p q : ZPoly, zEvalPoly env (zAddPoly p q) = zEvalPoly env p + zEvalPoly env q
  | [], q => by
    change zEvalPoly env q = 0 + zEvalPoly env q
    exact (z_zero_add (zEvalPoly env q)).symm
  | (m, c) :: ps, q => by
    change zEvalPoly env (zInsertTerm m c (zAddPoly ps q)) =
      (c * zEvalMonom env m + zEvalPoly env ps) + zEvalPoly env q
    rw [zEvalPoly_insertTerm, zEvalPoly_addPoly env ps q, z_add_assoc]

theorem zEvalPoly_negPoly (env : List Int) :
    ∀ p : ZPoly, zEvalPoly env (zNegPoly p) = -(zEvalPoly env p)
  | [] => rfl
  | (m, c) :: ps => by
    unfold zNegPoly
    cases hz : zIntIsZero (-c) with
    | true =>
      have hc0 : -c = 0 := zIntIsZero_spec (-c) hz
      change zEvalPoly env (zNegPoly ps) = -(c * zEvalMonom env m + zEvalPoly env ps)
      rw [zEvalPoly_negPoly env ps, z_neg_add, ← z_neg_mul, hc0, z_zero_mul, z_zero_add]
    | false =>
      change (-c) * zEvalMonom env m + zEvalPoly env (zNegPoly ps) =
        -(c * zEvalMonom env m + zEvalPoly env ps)
      rw [zEvalPoly_negPoly env ps, z_neg_mul, z_neg_add]

theorem zEvalPoly_mulTermPoly (env : List Int) (m : ZMonom) (c : Int) :
    ∀ q : ZPoly, zEvalPoly env (zMulTermPoly m c q) = (c * zEvalMonom env m) * zEvalPoly env q
  | [] => by
    change 0 = (c * zEvalMonom env m) * 0
    exact (z_mul_zero (c * zEvalMonom env m)).symm
  | (m', c') :: qs => by
    change zEvalPoly env (zInsertTerm (zMulMonom m m') (c * c') (zMulTermPoly m c qs)) =
      (c * zEvalMonom env m) * (c' * zEvalMonom env m' + zEvalPoly env qs)
    rw [zEvalPoly_insertTerm, zEvalMonom_mulMonom, zEvalPoly_mulTermPoly env m c qs, z_mul_add]
    have hmul : c * c' * (zEvalMonom env m * zEvalMonom env m') =
        c * zEvalMonom env m * (c' * zEvalMonom env m') := by
      rw [z_mul_assoc c c', ← z_mul_assoc c' (zEvalMonom env m),
          z_mul_comm c' (zEvalMonom env m), z_mul_assoc (zEvalMonom env m), ← z_mul_assoc]
    rw [hmul]

theorem zEvalPoly_mulPoly (env : List Int) :
    ∀ p q : ZPoly, zEvalPoly env (zMulPoly p q) = zEvalPoly env p * zEvalPoly env q
  | [], q => by
    change 0 = 0 * zEvalPoly env q
    exact (z_zero_mul (zEvalPoly env q)).symm
  | (m, c) :: ps, q => by
    change zEvalPoly env (zAddPoly (zMulTermPoly m c q) (zMulPoly ps q)) =
      (c * zEvalMonom env m + zEvalPoly env ps) * zEvalPoly env q
    rw [zEvalPoly_addPoly, zEvalPoly_mulTermPoly, zEvalPoly_mulPoly env ps q, z_add_mul]

theorem zEvalPoly_zNorm (env : List Int) : ∀ e : ZExpr, zEvalPoly env (zNorm e) = e.eval env
  | .const c => by
    unfold zNorm
    cases hz : zIntIsZero c with
    | true =>
      have hc0 : c = 0 := zIntIsZero_spec c hz
      exact hc0.symm
    | false =>
      change c * 1 + 0 = c
      rw [z_mul_one, z_add_zero]
  | .var i => by
    change 1 * (zLookup env i * 1) + 0 = zLookup env i
    rw [z_mul_one, z_one_mul, z_add_zero]
  | .neg a => by
    change zEvalPoly env (zNegPoly (zNorm a)) = -(a.eval env)
    rw [zEvalPoly_negPoly, zEvalPoly_zNorm env a]
  | .add a b => by
    change zEvalPoly env (zAddPoly (zNorm a) (zNorm b)) = a.eval env + b.eval env
    rw [zEvalPoly_addPoly, zEvalPoly_zNorm env a, zEvalPoly_zNorm env b]
  | .sub a b => by
    change zEvalPoly env (zAddPoly (zNorm a) (zNegPoly (zNorm b))) = a.eval env - b.eval env
    rw [zEvalPoly_addPoly, zEvalPoly_negPoly, zEvalPoly_zNorm env a, zEvalPoly_zNorm env b,
        z_sub_eq_add_neg]
  | .mul a b => by
    change zEvalPoly env (zMulPoly (zNorm a) (zNorm b)) = a.eval env * b.eval env
    rw [zEvalPoly_mulPoly, zEvalPoly_zNorm env a, zEvalPoly_zNorm env b]

theorem zpoly_eq_of_znorm_eq (env : List Int) (e1 e2 : ZExpr) (h : zNorm e1 = zNorm e2) :
    e1.eval env = e2.eval env := by
  rw [← zEvalPoly_zNorm env e1, ← zEvalPoly_zNorm env e2, h]




abbrev Vec := Nat → Int
abbrev Mat := Nat → Nat → Int

def s : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => s n f + f n

def dot (k : Nat) (x y : Vec) : Int := s k (fun i => x i * y i)

def tr (a : Mat) : Mat := fun i j => a j i

def mv (k : Nat) (a : Mat) (x : Vec) : Vec := fun i => s k (fun j => a i j * x j)

def mm (k : Nat) (a b : Mat) : Mat := fun i j => s k (fun t => a i t * b t j)

theorem z_add4swap (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  exact zpoly_eq_of_znorm_eq [a,b,c,d]
    (ZExpr.add (ZExpr.add (ZExpr.var 0) (ZExpr.var 1)) (ZExpr.add (ZExpr.var 2) (ZExpr.var 3)))
    (ZExpr.add (ZExpr.add (ZExpr.var 0) (ZExpr.var 2)) (ZExpr.add (ZExpr.var 1) (ZExpr.var 3))) rfl

theorem z_pair_align (u a x y : Int) : ((u * a) * x) * y = (a * x) * (u * y) := by
  exact zpoly_eq_of_znorm_eq [u,a,x,y]
    (ZExpr.mul (ZExpr.mul (ZExpr.mul (ZExpr.var 0) (ZExpr.var 1)) (ZExpr.var 2)) (ZExpr.var 3))
    (ZExpr.mul (ZExpr.mul (ZExpr.var 1) (ZExpr.var 2)) (ZExpr.mul (ZExpr.var 0) (ZExpr.var 3))) rfl

theorem s_congr (k : Nat) (f g : Nat → Int) (h : ∀ i, f i = g i) :
    s k f = s k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change s k f + f k = s k g + g k
    rw [ih, h k]

theorem s_add (k : Nat) (f g : Nat → Int) :
    s k (fun i => f i + g i) = s k f + s k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change s k (fun i => f i + g i) + (f k + g k) = (s k f + f k) + (s k g + g k)
    rw [ih]
    exact z_add4swap (s k f) (s k g) (f k) (g k)

theorem s_mul_left (k : Nat) (a : Int) (f : Nat → Int) :
    a * s k f = s k (fun i => a * f i) := by
  induction k with
  | zero =>
    change a * 0 = 0
    exact z_mul_zero a
  | succ k ih =>
    change a * (s k f + f k) = s k (fun i => a * f i) + a * f k
    rw [z_mul_add, ih]

theorem s_mul_right (k : Nat) (f : Nat → Int) (a : Int) :
    s k f * a = s k (fun i => f i * a) := by
  rw [z_mul_comm (s k f) a, s_mul_left k a f]
  apply s_congr
  intro i
  exact z_mul_comm a (f i)

theorem s_zero_val (k : Nat) : s k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change s k (fun _ => 0) + 0 = 0
    rw [ih]
    exact z_add_zero 0

theorem s_swap (m n : Nat) (F : Nat → Nat → Int) :
    s m (fun i => s n (fun j => F i j)) =
    s n (fun j => s m (fun i => F i j)) := by
  induction m with
  | zero =>
    change 0 = s n (fun _ => 0)
    exact (s_zero_val n).symm
  | succ m ih =>
    change s m (fun i => s n (fun j => F i j)) + s n (fun j => F m j) =
      s n (fun j => s m (fun i => F i j) + F m j)
    rw [s_add, ih]

theorem s_mul_s (m n : Nat) (f g : Nat → Int) :
    s m f * s n g = s m (fun i => s n (fun j => f i * g j)) := by
  induction m with
  | zero =>
    change 0 * s n g = 0
    exact z_zero_mul (s n g)
  | succ m ih =>
    change (s m f + f m) * s n g =
      s m (fun i => s n (fun j => f i * g j)) + s n (fun j => f m * g j)
    rw [z_add_mul, ih, s_mul_left n (f m) g]

theorem s_perm3 (h m c : Nat) (T : Nat → Nat → Nat → Int) :
    s h (fun i => s m (fun j => s c (fun l => T i j l))) =
    s c (fun l => s m (fun j => s h (fun i => T i j l))) := by
  rw [s_swap h m (fun i j => s c (fun l => T i j l))]
  have step : s m (fun j => s h (fun i => s c (fun l => T i j l))) =
      s m (fun j => s c (fun l => s h (fun i => T i j l))) := by
    apply s_congr
    intro j
    exact s_swap h c (fun i l => T i j l)
  rw [step]
  exact s_swap m c (fun j l => s h (fun i => T i j l))

theorem contraction_rearrange (m c h : Nat) (Q U : Mat) (q z : Vec) :
    s h (fun i => s m (fun j => Q i j * q j) * s c (fun l => U i l * z l)) =
    s c (fun l => s m (fun j => s h (fun i => U i l * Q i j) * q j) * z l) := by
  let T : Nat → Nat → Nat → Int := fun i j l => (Q i j * q j) * (U i l * z l)
  have lhs_expand :
      s h (fun i => s m (fun j => Q i j * q j) * s c (fun l => U i l * z l)) =
      s h (fun i => s m (fun j => s c (fun l => T i j l))) := by
    apply s_congr
    intro i
    exact s_mul_s m c (fun j => Q i j * q j) (fun l => U i l * z l)
  have rhs_expand :
      s c (fun l => s m (fun j => s h (fun i => U i l * Q i j) * q j) * z l) =
      s c (fun l => s m (fun j => s h (fun i => T i j l))) := by
    apply s_congr
    intro l
    rw [s_mul_right m (fun j => s h (fun i => U i l * Q i j) * q j) (z l)]
    apply s_congr
    intro j
    rw [s_mul_right h (fun i => U i l * Q i j) (q j)]
    rw [s_mul_right h (fun i => (U i l * Q i j) * q j) (z l)]
    apply s_congr
    intro i
    exact z_pair_align (U i l) (Q i j) (q j) (z l)
  rw [lhs_expand, rhs_expand]
  exact s_perm3 h m c T

theorem mla (m c h : Nat) (Q U D : Mat) (q k : Vec) :
    dot h (mv m Q q) (mv c U (mv m D k)) =
    dot c (mv m (mm h (tr U) Q) q) (mv m D k) := by
  exact contraction_rearrange m c h Q U q (mv m D k)



theorem mv_congr_vec (k : Nat) (a : Mat) (x y : Vec) (i : Nat)
    (h : ∀ j, x j = y j) :
    mv k a x i = mv k a y i := by
  unfold mv
  apply s_congr
  intro j
  rw [h j]

theorem mv_add_pointwise (k : Nat) (a : Mat) (x y : Vec) (i : Nat) :
    mv k a (fun j => x j + y j) i = mv k a x i + mv k a y i := by
  unfold mv
  have hp : s k (fun j => a i j * (x j + y j)) =
      s k (fun j => a i j * x j + a i j * y j) := by
    apply s_congr
    intro j
    exact z_mul_add (a i j) (x j) (y j)
  rw [hp, s_add]

theorem hbri (m : Nat) (W : Vec → Vec) (A P : Mat) (x n : Vec) (i : Nat)
    (factor : ∀ z j, W z j = mv m A (mv m P z) j)
    (hn : ∀ j, mv m P n j = 0) :
    W (fun j => x j + n j) i = W x i := by
  rw [factor, factor]
  apply mv_congr_vec
  intro j
  rw [mv_add_pointwise m P x n j, hn j]
  exact z_add_zero (mv m P x j)



def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * pow2 n

def enc (bits : Nat) (w : Int) : Nat :=
  let m := pow2 bits
  match w with
  | .ofNat n => n % m
  | .negSucc n => (m - ((n + 1) % m)) % m

def dec (bits : Nat) (e : Nat) : Int :=
  let m := pow2 bits
  if m / 2 <= e then Int.ofNat e - Int.ofNat m else Int.ofNat e

theorem round4 (w : Int) (lo : -7 <= w) (hi : w <= 7) :
    dec 4 (enc 4 w) = w := by
  cases w with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n0 =>
      cases n0 with
      | zero => rfl
      | succ n1 =>
        cases n1 with
        | zero => rfl
        | succ n2 =>
          cases n2 with
          | zero => rfl
          | succ n3 =>
            cases n3 with
            | zero => rfl
            | succ n4 =>
              cases n4 with
              | zero => rfl
              | succ n5 =>
                cases n5 with
                | zero => rfl
                | succ n6 =>
                  cases n6 with
                  | zero => rfl
                  | succ n7 =>
                    cases hi
  | negSucc n =>
    cases n with
    | zero => rfl
    | succ n0 =>
      cases n0 with
      | zero => rfl
      | succ n1 =>
        cases n1 with
        | zero => rfl
        | succ n2 =>
          cases n2 with
          | zero => rfl
          | succ n3 =>
            cases n3 with
            | zero => rfl
            | succ n4 =>
              cases n4 with
              | zero => rfl
              | succ n5 =>
                cases n5 with
                | zero => rfl
                | succ n6 =>
                  cases lo

theorem round2 (w : Int) (lo : -1 <= w) (hi : w <= 1) :
    dec 2 (enc 2 w) = w := by
  cases w with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n0 =>
      cases n0 with
      | zero => rfl
      | succ n1 =>
        cases hi
  | negSucc n =>
    cases n with
    | zero => rfl
    | succ n0 =>
      cases lo

def dequantNum (bits scaleExp : Nat) (code : Nat) : Int :=
  dec bits code * Int.ofNat (pow2 scaleExp)

def dyadicNum (scaleExp : Nat) (w : Int) : Int :=
  w * Int.ofNat (pow2 scaleExp)

theorem dyadic_dequant_round4 (w : Int) (scaleExp : Nat)
    (lo : -7 <= w) (hi : w <= 7) :
    dequantNum 4 scaleExp (enc 4 w) = dyadicNum scaleExp w := by
  exact congrArg (fun x => x * Int.ofNat (pow2 scaleExp)) (round4 w lo hi)

theorem dyadic_dequant_round2 (w : Int) (scaleExp : Nat)
    (lo : -1 <= w) (hi : w <= 1) :
    dequantNum 2 scaleExp (enc 2 w) = dyadicNum scaleExp w := by
  exact congrArg (fun x => x * Int.ofNat (pow2 scaleExp)) (round2 w lo hi)



def relu : Int → Int
  | .ofNat n => .ofNat n
  | .negSucc _ => 0

def unitDepthOracle : Int → Int
  | .ofNat _ => 1
  | .negSucc _ => 0

theorem saturated_unit_depth (d : Int) :
    relu (d + 1) - relu d = unitDepthOracle d := by
  cases d with
  | ofNat n =>
    change (Int.ofNat n + 1) - Int.ofNat n = 1
    exact zpoly_eq_of_znorm_eq [Int.ofNat n]
      (ZExpr.sub (ZExpr.add (ZExpr.var 0) (ZExpr.const 1)) (ZExpr.var 0))
      (ZExpr.const 1) rfl
  | negSucc n =>
    cases n with
    | zero => rfl
    | succ n =>
      change relu (Int.negSucc n) - relu (Int.negSucc (n + 1)) = 0
      rfl

theorem unit_depth_below_threshold : unitDepthOracle (-1) = 0 := rfl

theorem unit_depth_at_threshold : unitDepthOracle 0 = 1 := rfl



def parityNat : Nat → Bool
  | 0 => false
  | 1 => true
  | n + 2 => parityNat n

def flip (t : Int) : Bool :=
  match t with
  | .ofNat n => parityNat n
  | .negSucc n => parityNat (n + 1)

def boolBit : Bool → Int
  | false => 0
  | true => 1

def depthClamp (z : Int) : Int := relu z - relu (z - 1)

def xorOne : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n + 2 => xorOne n + 2

def defaultToggle : Int → Bool
  | .ofNat .zero => true
  | .ofNat (.succ .zero) => true
  | .ofNat (.succ (.succ _)) => false
  | .negSucc _ => false

def affineTrans (toggleFn : Int → Bool) (p t : Int) : Int :=
  let f := boolBit (toggleFn t)
  (1 - 2 * f) * p + f

def pyExpert (toggleFn : Int → Bool) (p t : Int) : Int := depthClamp (affineTrans toggleFn p t)

def compiledExpert (toggleFn : Int → Bool) (p t : Int) : Int := relu (affineTrans toggleFn p t)

theorem python_compiled_expert_bit_exact (toggleFn : Int → Bool) (b : Bool) (t : Int) :
    pyExpert toggleFn (boolBit b) t = compiledExpert toggleFn (boolBit b) t := by
  cases b with
  | false =>
    cases h : toggleFn t with
    | false => unfold pyExpert compiledExpert affineTrans depthClamp boolBit; rw [h]; rfl
    | true => unfold pyExpert compiledExpert affineTrans depthClamp boolBit; rw [h]; rfl
  | true =>
    cases h : toggleFn t with
    | false => unfold pyExpert compiledExpert affineTrans depthClamp boolBit; rw [h]; rfl
    | true => unfold pyExpert compiledExpert affineTrans depthClamp boolBit; rw [h]; rfl

theorem compiled_parity_step (toggleFn : Int → Bool) (acc : Bool) (t : Int) :
    compiledExpert toggleFn (boolBit acc) t = boolBit (xor acc (toggleFn t)) := by
  cases acc with
  | false =>
    cases h : toggleFn t with
    | false => unfold compiledExpert affineTrans boolBit; rw [h]; rfl
    | true => unfold compiledExpert affineTrans boolBit; rw [h]; rfl
  | true =>
    cases h : toggleFn t with
    | false => unfold compiledExpert affineTrans boolBit; rw [h]; rfl
    | true => unfold compiledExpert affineTrans boolBit; rw [h]; rfl

def compiledParityRun (toggleFn : Int → Bool) : List Int → Int → Int
  | [], p => p
  | t :: ts, p => compiledParityRun toggleFn ts (compiledExpert toggleFn p t)

def specParityRun (toggleFn : Int → Bool) : List Int → Bool → Bool
  | [], b => b
  | t :: ts, b => specParityRun toggleFn ts (xor b (toggleFn t))

theorem compiled_parity_universal (toggleFn : Int → Bool) (xs : List Int) (acc : Bool) :
    compiledParityRun toggleFn xs (boolBit acc) = boolBit (specParityRun toggleFn xs acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons t ts ih =>
    change compiledParityRun toggleFn ts (compiledExpert toggleFn (boolBit acc) t) =
      boolBit (specParityRun toggleFn ts (xor acc (toggleFn t)))
    rw [compiled_parity_step toggleFn acc t]
    exact ih (xor acc (toggleFn t))

theorem compiled_parity_default_zero : compiledParityRun defaultToggle [0] 0 = 1 := rfl

theorem compiled_parity_default_word : compiledParityRun defaultToggle [-1, 0, 1] 0 = 0 := rfl

theorem corrupt_low_bit_changes_affine :
    affineTrans flip (Int.ofNat (xorOne 0)) 0 - affineTrans flip 0 0 = 1 := rfl



def lookup (csr : Mat) (row col : Nat) : Int := csr row col

def updateRow (csr : Mat) (target : Nat) (v : Vec) : Mat :=
  fun row col => if row = target then v col else csr row col

theorem cow_update_neq (csr : Mat) (target row col : Nat) (v : Vec)
    (h : row ≠ target) :
    lookup (updateRow csr target v) row col = lookup csr row col := by
  unfold lookup updateRow
  rw [ite_eq_right h]

structure CSR (n : Nat) where
  rowPtr : Fin (n+1) → Nat
  entries : List (Nat × Nat)

def csrFromRules (rs : List Bool) : CSR rs.length :=
  ⟨fun i => (rs.take i.val).count true, List.replicate (rs.count true) (0, 1)⟩

def csrRow (c : CSR n) (j : Fin n) : List (Nat × Nat) :=
  (c.entries.drop (c.rowPtr j.castSucc)).take (c.rowPtr j.succ - c.rowPtr j.castSucc)

def csrValue (row : List (Nat × Nat)) : Nat :=
  (row.map (fun x => if x.1 = 0 then x.2 else 0)).sum

def csrLookup (c : CSR n) (j : Fin n) : Nat := csrValue (csrRow c j)

def csrUpdate (c : CSR n) (e : Fin n) (v : Bool) : CSR n :=
  let a := c.rowPtr e.castSucc
  let b := c.rowPtr e.succ
  let ins : List (Nat × Nat) := if v then [(0, 1)] else []
  ⟨fun i => if i.val ≤ e.val then c.rowPtr i else a + ins.length + (c.rowPtr i - b),
    (c.entries.take a ++ ins) ++ c.entries.drop b⟩

-- For valid binary rows b-a is the old occupancy and ins.length is the new one,
-- so the suffix pointer formula is Python's p+v-old without negative Nat differences.
def CSR.WellFormed (c : CSR n) : Prop :=
  (∀ i j : Fin (n+1), i.val ≤ j.val → c.rowPtr i ≤ c.rowPtr j) ∧
  (∀ i, c.rowPtr i ≤ c.entries.length)

theorem list_take_length_of_le {α : Type} :
    ∀ (xs : List α) (k : Nat), k ≤ xs.length → (xs.take k).length = k
  | [], 0, _ => rfl
  | [], k + 1, h => False.elim (Nat.not_succ_le_zero k h)
  | _ :: _, 0, _ => rfl
  | _ :: xs, k + 1, h => congrArg Nat.succ (list_take_length_of_le xs k (Nat.le_of_succ_le_succ h))

theorem list_drop_append_of_le {α : Type} :
    ∀ (xs ys : List α) (k : Nat), k ≤ xs.length → (xs ++ ys).drop k = xs.drop k ++ ys
  | _, _, 0, _ => rfl
  | [], _, k + 1, h => False.elim (Nat.not_succ_le_zero k h)
  | _ :: xs, ys, k + 1, h => list_drop_append_of_le xs ys k (Nat.le_of_succ_le_succ h)

theorem list_drop_append_add {α : Type} :
    ∀ (xs ys : List α) (d : Nat), (xs ++ ys).drop (xs.length + d) = ys.drop d
  | [], ys, d => by change ys.drop (0 + d) = ys.drop d; rw [Nat.zero_add]
  | _ :: xs, ys, d => by
    show ((_ :: xs) ++ ys).drop ((xs.length + 1) + d) = ys.drop d
    rw [Nat.succ_add]
    exact list_drop_append_add xs ys d

theorem list_take_append_of_le {α : Type} :
    ∀ (xs ys : List α) (k : Nat), k ≤ xs.length → (xs ++ ys).take k = xs.take k
  | _, _, 0, _ => rfl
  | [], _, k + 1, h => False.elim (Nat.not_succ_le_zero k h)
  | x :: xs, ys, k + 1, h => congrArg (List.cons x) (list_take_append_of_le xs ys k (Nat.le_of_succ_le_succ h))

theorem list_drop_length {α : Type} :
    ∀ (xs : List α) (k : Nat), (xs.drop k).length = xs.length - k
  | [], 0 => rfl
  | [], k + 1 => (Nat.zero_sub (k + 1)).symm
  | _ :: _, 0 => rfl
  | _ :: xs, k + 1 => by
    show (xs.drop k).length = (xs.length + 1) - (k + 1)
    rw [Nat.succ_sub_succ]
    exact list_drop_length xs k

theorem list_drop_drop {α : Type} :
    ∀ (xs : List α) (a b : Nat), (xs.drop a).drop b = xs.drop (a + b)
  | xs, 0, b => by change xs.drop b = xs.drop (0 + b); rw [Nat.zero_add]
  | [], a + 1, b => by
    rw [Nat.succ_add]
    cases b with
    | zero => rfl
    | succ _ => rfl
  | _ :: xs, a + 1, b => by
    rw [Nat.succ_add]
    exact list_drop_drop xs a b

theorem list_drop_take_comm {α : Type} :
    ∀ (xs : List α) (p a : Nat), (xs.take a).drop p = (xs.drop p).take (a - p)
  | _, 0, _ => by rw [Nat.sub_zero]; rfl
  | xs, p + 1, 0 => by rw [Nat.zero_sub]; rfl
  | [], p + 1, a + 1 => by
    rw [Nat.succ_sub_succ]
    cases (a - p) with
    | zero => rfl
    | succ _ => rfl
  | _ :: xs, p + 1, a + 1 => by
    rw [Nat.succ_sub_succ]
    exact list_drop_take_comm xs p a

theorem list_take_take_of_le {α : Type} :
    ∀ (xs : List α) (m n : Nat), m ≤ n → (xs.take n).take m = xs.take m
  | _, 0, _, _ => rfl
  | _, m + 1, 0, h => False.elim (Nat.not_succ_le_zero m h)
  | [], _ + 1, _ + 1, _ => rfl
  | x :: xs, m + 1, n + 1, h => congrArg (List.cons x) (list_take_take_of_le xs m n (Nat.le_of_succ_le_succ h))

theorem list_append_assoc {α : Type} :
    ∀ (xs ys zs : List α), (xs ++ ys) ++ zs = xs ++ (ys ++ zs)
  | [], _, _ => rfl
  | x :: xs, ys, zs => congrArg (List.cons x) (list_append_assoc xs ys zs)

theorem list_length_append {α : Type} :
    ∀ (xs ys : List α), (xs ++ ys).length = xs.length + ys.length
  | [], ys => by change ys.length = 0 + ys.length; rw [Nat.zero_add]
  | _ :: xs, ys => by
    show (xs ++ ys).length + 1 = (xs.length + 1) + ys.length
    rw [list_length_append xs ys, Nat.succ_add]

theorem nat_sub_le_sub_right : ∀ (p q a : Nat), q ≤ a → q - p ≤ a - p
  | 0, _, _, h => h
  | p + 1, 0, a, _ => by rw [Nat.zero_sub]; exact Nat.zero_le (a - (p + 1))
  | p + 1, q + 1, 0, h => False.elim (Nat.not_succ_le_zero q h)
  | p + 1, q + 1, a + 1, h => by
    rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
    exact nat_sub_le_sub_right p q a (Nat.le_of_succ_le_succ h)

theorem nat_add_sub_add_left (k x y : Nat) : (k + x) - (k + y) = x - y := by
  induction k with
  | zero => rw [Nat.zero_add, Nat.zero_add]
  | succ k ih => rw [Nat.succ_add, Nat.succ_add, Nat.succ_sub_succ]; exact ih

theorem nat_sub_sub_cancel : ∀ (b p q : Nat), b ≤ p → (q - b) - (p - b) = q - p
  | 0, _, _, _ => by rw [Nat.sub_zero, Nat.sub_zero]
  | b + 1, 0, _, h => False.elim (Nat.not_succ_le_zero b h)
  | b + 1, p + 1, 0, _ => by rw [Nat.zero_sub, Nat.zero_sub, Nat.zero_sub]
  | b + 1, p + 1, q + 1, h => by
    rw [Nat.succ_sub_succ, Nat.succ_sub_succ, Nat.succ_sub_succ]
    exact nat_sub_sub_cancel b p q (Nat.le_of_succ_le_succ h)

theorem nat_add_sub_of_le : ∀ (b p : Nat), b ≤ p → b + (p - b) = p
  | 0, _, _ => by rw [Nat.zero_add, Nat.sub_zero]
  | b + 1, 0, h => False.elim (Nat.not_succ_le_zero b h)
  | b + 1, p + 1, h => by
    rw [Nat.succ_sub_succ, Nat.succ_add]
    exact congrArg Nat.succ (nat_add_sub_of_le b p (Nat.le_of_succ_le_succ h))

theorem ite_eq_left_local {α : Type} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := by
  cases ‹Decidable P› with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

theorem csrRow_update_ne (c : CSR n) (e j : Fin n) (v : Bool)
    (hc : c.WellFormed) (hne : j ≠ e) :
    csrRow (csrUpdate c e v) j = csrRow c j := by
  unfold csrRow csrUpdate
  dsimp only
  have ha_len : c.rowPtr e.castSucc ≤ c.entries.length := hc.2 e.castSucc
  have htake_len : (c.entries.take (c.rowPtr e.castSucc)).length = c.rowPtr e.castSucc :=
    list_take_length_of_le c.entries (c.rowPtr e.castSucc) ha_len
  cases Nat.decLt j.val e.val with
  | isTrue hlt =>
    have hle1 : j.castSucc.val ≤ e.val := Nat.le_of_lt hlt
    have hle2 : j.succ.val ≤ e.val := hlt
    rw [ite_eq_left_local hle1, ite_eq_left_local hle2]
    have hpa : c.rowPtr j.castSucc ≤ c.rowPtr e.castSucc := hc.1 j.castSucc e.castSucc hle1
    have hqa : c.rowPtr j.succ ≤ c.rowPtr e.castSucc := hc.1 j.succ e.castSucc hle2
    rw [list_append_assoc]
    have hp_len : c.rowPtr j.castSucc ≤ (c.entries.take (c.rowPtr e.castSucc)).length := by
      rw [htake_len]; exact hpa
    rw [list_drop_append_of_le (c.entries.take (c.rowPtr e.castSucc))
      ((if v then [(0, 1)] else []) ++ c.entries.drop (c.rowPtr e.succ)) (c.rowPtr j.castSucc) hp_len]
    have hqp_le : c.rowPtr j.succ - c.rowPtr j.castSucc ≤
        ((c.entries.take (c.rowPtr e.castSucc)).drop (c.rowPtr j.castSucc)).length := by
      rw [list_drop_length, htake_len]
      exact nat_sub_le_sub_right (c.rowPtr j.castSucc) (c.rowPtr j.succ) (c.rowPtr e.castSucc) hqa
    rw [list_take_append_of_le ((c.entries.take (c.rowPtr e.castSucc)).drop (c.rowPtr j.castSucc))
      ((if v then [(0, 1)] else []) ++ c.entries.drop (c.rowPtr e.succ))
      (c.rowPtr j.succ - c.rowPtr j.castSucc) hqp_le]
    rw [list_drop_take_comm c.entries (c.rowPtr j.castSucc) (c.rowPtr e.castSucc)]
    exact list_take_take_of_le (c.entries.drop (c.rowPtr j.castSucc))
      (c.rowPtr j.succ - c.rowPtr j.castSucc)
      (c.rowPtr e.castSucc - c.rowPtr j.castSucc)
      (nat_sub_le_sub_right (c.rowPtr j.castSucc) (c.rowPtr j.succ) (c.rowPtr e.castSucc) hqa)
  | isFalse hlt =>
    have hne_val : j.val ≠ e.val := fun hv => hne (Fin.ext hv)
    have hge : e.val ≤ j.val := Nat.le_of_not_lt hlt
    have hgt : e.val < j.val := Nat.lt_of_le_of_ne hge (fun h => hne_val h.symm)
    have hnot1 : ¬ (j.castSucc.val ≤ e.val) := Nat.not_le_of_gt hgt
    have hnot2 : ¬ (j.succ.val ≤ e.val) := Nat.not_le_of_gt (Nat.lt_trans hgt (Nat.lt_succ_self j.val))
    rw [ite_eq_right hnot1, ite_eq_right hnot2]
    have hbp : c.rowPtr e.succ ≤ c.rowPtr j.castSucc := hc.1 e.succ j.castSucc hgt
    have hpre_len : (c.entries.take (c.rowPtr e.castSucc) ++ (if v then [(0, 1)] else [])).length =
        c.rowPtr e.castSucc + (if v then [(0, 1)] else []).length := by
      rw [list_length_append, htake_len]
    rw [← hpre_len, list_drop_append_add
      (c.entries.take (c.rowPtr e.castSucc) ++ (if v then [(0, 1)] else []))
      (c.entries.drop (c.rowPtr e.succ)) (c.rowPtr j.castSucc - c.rowPtr e.succ)]
    rw [list_drop_drop, nat_add_sub_of_le (c.rowPtr e.succ) (c.rowPtr j.castSucc) hbp]
    rw [hpre_len, nat_add_sub_add_left
      (c.rowPtr e.castSucc + (if v then [(0, 1)] else []).length)
      (c.rowPtr j.succ - c.rowPtr e.succ) (c.rowPtr j.castSucc - c.rowPtr e.succ),
      nat_sub_sub_cancel (c.rowPtr e.succ) (c.rowPtr j.castSucc) (c.rowPtr j.succ) hbp]

theorem csrLookup_update_ne (c : CSR n) (e j : Fin n) (v : Bool)
    (hc : c.WellFormed) (hne : j ≠ e) :
    csrLookup (csrUpdate c e v) j = csrLookup c j :=
  congrArg csrValue (csrRow_update_ne c e j v hc hne)

theorem list_replicate_length {α : Type} :
    ∀ (n : Nat) (x : α), (List.replicate n x).length = n
  | 0, _ => rfl
  | n + 1, x => congrArg Nat.succ (list_replicate_length n x)

theorem list_countP_go_succ {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (acc : Nat),
      List.countP.go p xs (acc + 1) = List.countP.go p xs acc + 1
  | [], _ => rfl
  | x :: xs, acc => by
    change (if p x = true then List.countP.go p xs (acc + 1 + 1) else List.countP.go p xs (acc + 1)) =
      (if p x = true then List.countP.go p xs (acc + 1) else List.countP.go p xs acc) + 1
    cases p x with
    | false => exact list_countP_go_succ p xs acc
    | true => exact list_countP_go_succ p xs (acc + 1)

theorem list_count_cons_bool (b x : Bool) (xs : List Bool) :
    (x :: xs).count b = xs.count b + (if x == b then 1 else 0) := by
  change (if (x == b) = true then List.countP.go (fun z => z == b) xs 1 else List.countP.go (fun z => z == b) xs 0) =
    List.countP.go (fun z => z == b) xs 0 + (if x == b then 1 else 0)
  cases b <;> cases x
  · exact list_countP_go_succ (fun z => z == false) xs 0
  · rfl
  · rfl
  · exact list_countP_go_succ (fun z => z == true) xs 0

theorem list_take_nil {α : Type} : ∀ (k : Nat), ([] : List α).take k = []
  | 0 => rfl
  | _ + 1 => rfl

theorem list_take_count_mono (b : Bool) :
    ∀ (xs : List Bool) (i j : Nat), i ≤ j → (xs.take i).count b ≤ (xs.take j).count b
  | [], i, _, _ => by rw [list_take_nil i]; exact Nat.zero_le _
  | _ :: _, 0, _, _ => Nat.zero_le _
  | _ :: _, i + 1, 0, h => False.elim (Nat.not_succ_le_zero i h)
  | x :: xs, i + 1, j + 1, h => by
    change (x :: xs.take i).count b ≤ (x :: xs.take j).count b
    rw [list_count_cons_bool, list_count_cons_bool]
    exact Nat.add_le_add_right (list_take_count_mono b xs i j (Nat.le_of_succ_le_succ h)) _

theorem list_take_count_le (b : Bool) :
    ∀ (xs : List Bool) (i : Nat), (xs.take i).count b ≤ xs.count b
  | [], i => by rw [list_take_nil i]; exact Nat.zero_le _
  | _ :: _, 0 => Nat.zero_le _
  | x :: xs, i + 1 => by
    change (x :: xs.take i).count b ≤ (x :: xs).count b
    rw [list_count_cons_bool, list_count_cons_bool]
    exact Nat.add_le_add_right (list_take_count_le b xs i) _

theorem csrFromRules_wellFormed (rs : List Bool) : (csrFromRules rs).WellFormed := by
  constructor
  · intro i j hij
    exact list_take_count_mono true rs i.val j.val hij
  · intro i
    change (rs.take i.val).count true ≤ (List.replicate (rs.count true) (0, 1)).length
    rw [list_replicate_length]
    exact list_take_count_le true rs i.val

theorem csrUpdate_entries_length (c : CSR n) (e : Fin n) (v : Bool) (hc : c.WellFormed) :
    (csrUpdate c e v).entries.length =
      c.rowPtr e.castSucc + (if v then ([(0, 1)] : List (Nat × Nat)) else []).length +
        (c.entries.length - c.rowPtr e.succ) := by
  unfold csrUpdate
  dsimp only
  rw [list_length_append, list_length_append,
    list_take_length_of_le c.entries (c.rowPtr e.castSucc) (hc.2 e.castSucc),
    list_drop_length]

theorem csrUpdate_wellFormed (c : CSR n) (e : Fin n) (v : Bool) (hc : c.WellFormed) :
    (csrUpdate c e v).WellFormed := by
  constructor
  · intro i j hij
    unfold csrUpdate
    dsimp only
    cases Nat.decLe i.val e.val with
    | isTrue hi =>
      rw [ite_eq_left hi]
      cases Nat.decLe j.val e.val with
      | isTrue hj =>
        rw [ite_eq_left hj]
        exact hc.1 i j hij
      | isFalse hnj =>
        rw [ite_eq_right hnj]
        have hia : c.rowPtr i ≤ c.rowPtr e.castSucc := hc.1 i e.castSucc hi
        have ha_add : c.rowPtr e.castSucc ≤
            c.rowPtr e.castSucc + (if v then ([(0, 1)] : List (Nat × Nat)) else []).length +
              (c.rowPtr j - c.rowPtr e.succ) := by
          rw [Nat.add_assoc]
          exact Nat.le_add_right _ _
        exact Nat.le_trans hia ha_add
    | isFalse hni =>
      cases Nat.decLe j.val e.val with
      | isTrue hj => exact False.elim (hni (Nat.le_trans hij hj))
      | isFalse hnj =>
        rw [ite_eq_right hni, ite_eq_right hnj]
        have hsub : c.rowPtr i - c.rowPtr e.succ ≤ c.rowPtr j - c.rowPtr e.succ :=
          nat_sub_le_sub_right (c.rowPtr e.succ) (c.rowPtr i) (c.rowPtr j) (hc.1 i j hij)
        exact Nat.add_le_add_left hsub _
  · intro i
    rw [csrUpdate_entries_length c e v hc]
    unfold csrUpdate
    dsimp only
    cases Nat.decLe i.val e.val with
    | isTrue hi =>
      rw [ite_eq_left hi]
      have hia : c.rowPtr i ≤ c.rowPtr e.castSucc := hc.1 i e.castSucc hi
      have ha_add : c.rowPtr e.castSucc ≤
          c.rowPtr e.castSucc + (if v then ([(0, 1)] : List (Nat × Nat)) else []).length +
            (c.entries.length - c.rowPtr e.succ) := by
        rw [Nat.add_assoc]
        exact Nat.le_add_right _ _
      exact Nat.le_trans hia ha_add
    | isFalse hni =>
      rw [ite_eq_right hni]
      have hsub : c.rowPtr i - c.rowPtr e.succ ≤ c.entries.length - c.rowPtr e.succ :=
        nat_sub_le_sub_right (c.rowPtr e.succ) (c.rowPtr i) c.entries.length (hc.2 i)
      exact Nat.add_le_add_left hsub _

theorem csrRow_update_eq (c : CSR n) (e : Fin n) (v : Bool) (hc : c.WellFormed) :
    csrRow (csrUpdate c e v) e = if v then [(0, 1)] else [] := by
  unfold csrRow csrUpdate
  dsimp only
  have hle : e.castSucc.val ≤ e.val := Nat.le_refl e.val
  have hnot : ¬ (e.succ.val ≤ e.val) := Nat.not_succ_le_self e.val
  rw [ite_eq_left hle, ite_eq_right hnot, Nat.sub_self, Nat.add_zero]
  have hsub_len : c.rowPtr e.castSucc + (if v then ([(0, 1)] : List (Nat × Nat)) else []).length - c.rowPtr e.castSucc =
      (if v then ([(0, 1)] : List (Nat × Nat)) else []).length := by
    have h := nat_add_sub_add_left (c.rowPtr e.castSucc) (if v then ([(0, 1)] : List (Nat × Nat)) else []).length 0
    rw [Nat.add_zero, Nat.sub_zero] at h
    exact h
  rw [hsub_len]
  have ha_len : c.rowPtr e.castSucc ≤ c.entries.length := hc.2 e.castSucc
  have htake_len : (c.entries.take (c.rowPtr e.castSucc)).length = c.rowPtr e.castSucc :=
    list_take_length_of_le c.entries (c.rowPtr e.castSucc) ha_len
  rw [list_append_assoc]
  have hdrop : ((c.entries.take (c.rowPtr e.castSucc)) ++
      ((if v then ([(0, 1)] : List (Nat × Nat)) else []) ++ c.entries.drop (c.rowPtr e.succ))).drop
        (c.rowPtr e.castSucc) =
      (if v then ([(0, 1)] : List (Nat × Nat)) else []) ++ c.entries.drop (c.rowPtr e.succ) := by
    have h1 := list_drop_append_add (c.entries.take (c.rowPtr e.castSucc))
      ((if v then ([(0, 1)] : List (Nat × Nat)) else []) ++ c.entries.drop (c.rowPtr e.succ)) 0
    rw [htake_len, Nat.add_zero] at h1
    exact h1
  rw [hdrop]
  cases v <;> rfl

theorem csrLookup_update_eq (c : CSR n) (e : Fin n) (v : Bool) (hc : c.WellFormed) :
    csrLookup (csrUpdate c e v) e = if v then 1 else 0 := by
  unfold csrLookup
  rw [csrRow_update_eq c e v hc]
  cases v <;> rfl

theorem csrLookup_fromRules_update_ne (rs : List Bool) (e j : Fin rs.length) (v : Bool)
    (hne : j ≠ e) :
    csrLookup (csrUpdate (csrFromRules rs) e v) j = csrLookup (csrFromRules rs) j :=
  csrLookup_update_ne (csrFromRules rs) e j v (csrFromRules_wellFormed rs) hne

theorem csrLookup_update_two_ne (c : CSR n) (e1 e2 k : Fin n) (v1 v2 : Bool)
    (hc : c.WellFormed) (hk1 : k ≠ e1) (hk2 : k ≠ e2) :
    csrLookup (csrUpdate (csrUpdate c e1 v1) e2 v2) k = csrLookup c k := by
  rw [csrLookup_update_ne (csrUpdate c e1 v1) e2 k v2 (csrUpdate_wellFormed c e1 v1 hc) hk2]
  exact csrLookup_update_ne c e1 k v1 hc hk1

theorem csrUpdate_fromRules_insert_hit :
    csrLookup (csrUpdate (csrFromRules [false, true]) ⟨0, by decide⟩ true) ⟨0, by decide⟩ = 1 := rfl

theorem csrUpdate_fromRules_remove_hit :
    csrLookup (csrUpdate (csrFromRules [true, true]) ⟨0, by decide⟩ false) ⟨0, by decide⟩ = 0 := rfl

def rotForwardScaled (v : Int × Int) : Int × Int :=
  (3 * v.1 - 4 * v.2, 4 * v.1 + 3 * v.2)

def rotBackwardScaled (v : Int × Int) : Int × Int :=
  (3 * v.1 + 4 * v.2, -4 * v.1 + 3 * v.2)

theorem exact_rotation_inverse_scaled_witness :
    rotBackwardScaled (rotForwardScaled (1, 0)) = (25, 0) := rfl

def trunc5 (z : Int) : Int := z / 5

def quantRotForward (v : Int × Int) : Int × Int :=
  (trunc5 (3 * v.1 - 4 * v.2), trunc5 (4 * v.1 + 3 * v.2))

def quantRotBackward (v : Int × Int) : Int × Int :=
  (trunc5 (3 * v.1 + 4 * v.2), trunc5 (-4 * v.1 + 3 * v.2))

theorem quantized_rotation_trunc_witness :
    quantRotBackward (quantRotForward (1, 0)) = (0, 0) := rfl

theorem quantized_rotation_drift_witness :
    quantRotBackward (quantRotForward (1, 0)) ≠ (1, 0) := by
  rw [quantized_rotation_trunc_witness]
  intro h
  have hf : (0 : Int) = 1 := congrArg Prod.fst h
  have hn : (0 : Nat) = 1 := Int.ofNat.inj hf
  exact Nat.noConfusion hn

def laneOut (packed : Nat) : Int := 2 * Int.ofNat packed + 1

theorem packed_low_bit_flip_output :
    laneOut (xorOne 0) - laneOut 0 = 2 := rfl

def expert2Depth (packed : Nat) (d : Int) : Int :=
  relu (dec 4 packed * d + 1) - relu (d + 1 - 4)

theorem int4_low_bit_changes_weight : dec 4 (xorOne (enc 4 1)) ≠ dec 4 (enc 4 1) := by decide

theorem int4_low_bit_depth_witness :
    let clean := expert2Depth (enc 4 1)
    let faulty := expert2Depth (xorOne (enc 4 1))
    clean (clean 0) = 2 ∧ faulty (faulty 0) = 1 := ⟨rfl, rfl⟩



-- The result lane decodes as lane / 2^k at a fixed covering scale; no saturation is involved.
def roundDyadicLane (num : Int) (den : Nat) (_h : 0 < den) (k : Nat) : Int :=
  let s := num * Int.ofNat (pow2 k)
  let d := Int.ofNat den
  let q := s / d
  let r2 := 2 * (s % d)
  if r2 < d then q else if d < r2 then q + 1 else if q % 2 = 0 then q else q + 1

theorem ptq_rotation_lane_k2 :
    roundDyadicLane (rotForwardScaled (1, 0)).1 5 (by decide) 2 = 2 := by decide

theorem ptq_rotation_drift_k2 :
    5 * roundDyadicLane (rotForwardScaled (1, 0)).1 5 (by decide) 2 ≠
      (rotForwardScaled (1, 0)).1 * Int.ofNat (pow2 2) := by decide

theorem ptq_int4_expert2_lane_k3 :
    roundDyadicLane (rotForwardScaled (1, 0)).1 5 (by decide) 3 = 5 := by decide

theorem ptq_int4_expert2_drift_k3 :
    5 * roundDyadicLane (rotForwardScaled (1, 0)).1 5 (by decide) 3 ≠
      (rotForwardScaled (1, 0)).1 * Int.ofNat (pow2 3) := by decide

theorem ptq_ties_even_k2 :
    roundDyadicLane 1 8 (by decide) 2 = 0 ∧
    roundDyadicLane 3 8 (by decide) 2 = 2 ∧
    roundDyadicLane (-1) 8 (by decide) 2 = 0 ∧
    roundDyadicLane (-3) 8 (by decide) 2 = -2 := ⟨rfl, rfl, rfl, rfl⟩

def dyadicEncodeNum (bits numExp : Nat) (w : Int) : Int :=
  dequantNum bits numExp (enc bits w)

def dyadicEncodePair (bits numExp denExp : Nat) (w : Int) : Int × Nat :=
  (dyadicEncodeNum bits numExp w, denExp)

def dyadicSourcePair (numExp denExp : Nat) (w : Int) : Int × Nat :=
  (dyadicNum numExp w, denExp)

theorem dyadic_pair_round4 (w : Int) (numExp denExp : Nat)
    (lo : -7 <= w) (hi : w <= 7) :
    dyadicEncodePair 4 numExp denExp w = dyadicSourcePair numExp denExp w := by
  unfold dyadicEncodePair dyadicSourcePair dyadicEncodeNum
  rw [dyadic_dequant_round4 w numExp lo hi]

theorem dyadic_pair_round2 (w : Int) (numExp denExp : Nat)
    (lo : -1 <= w) (hi : w <= 1) :
    dyadicEncodePair 2 numExp denExp w = dyadicSourcePair numExp denExp w := by
  unfold dyadicEncodePair dyadicSourcePair dyadicEncodeNum
  rw [dyadic_dequant_round2 w numExp lo hi]

def exactRotationComposeScaled (v : Int × Int) : Int × Int :=
  rotBackwardScaled (rotForwardScaled v)

def descale25 (v : Int × Int) : Int × Int := (v.1 / 25, v.2 / 25)

theorem exact_rotation_inverse_witness :
    descale25 (exactRotationComposeScaled (1, 0)) = (1, 0) := rfl

end W1
