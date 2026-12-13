prelude
import Init.Data.Int.Basic
import Init.NotationExtra
import Init.RCases

namespace Holonomy

-- Normalize differences without propositional or function extensionality.
open Int (ofNat negSucc)
abbrev diff := Int.subNatNat

theorem stepDiff (a b : Nat) : diff (a+1) (b+1) = diff a b := by
  unfold diff Int.subNatNat
  rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]

theorem diffNat (a : Nat) : diff a 0 = ofNat a := by
  unfold diff Int.subNatNat
  rw [Nat.zero_sub]
  rfl

theorem diffNeg (b : Nat) : diff 0 (b+1) = negSucc b := rfl

theorem rep (x : Int) : ∃ a b, x = diff a b := by
  cases x with
  | ofNat a => exact ⟨a, 0, (diffNat a).symm⟩
  | negSucc b => exact ⟨0, b+1, rfl⟩

theorem ac (x y : Int) : x + y = y + x := by
  cases x <;> cases y
  · exact congrArg ofNat (Nat.add_comm ..)
  · rfl
  · rfl
  · exact congrArg (fun n => negSucc (n+1)) (Nat.add_comm ..)

theorem az (x : Int) : x + 0 = x := by cases x <;> rfl

theorem za (x : Int) : 0 + x = x := (ac ..).trans (az x)

theorem shiftPos (a b c : Nat) : diff a b + ofNat c = diff (a+c) b := by
  induction a generalizing b with
  | zero =>
    rw [Nat.zero_add]
    cases b with
    | zero => rw [diffNat, diffNat]; exact za _
    | succ b => rfl
  | succ a ih =>
    cases b with
    | zero => rw [diffNat, diffNat]; rfl
    | succ b => rw [stepDiff, Nat.succ_add, stepDiff, ih]

theorem shiftNeg (a b c : Nat) : diff a b + negSucc c = diff a (b+(c+1)) := by
  induction b generalizing a with
  | zero => rw [diffNat, Nat.zero_add]; rfl
  | succ b ih =>
    cases a with
    | zero =>
      rw [diffNeg, Nat.succ_add, diffNeg]
      rfl
    | succ a => rw [stepDiff, Nat.succ_add, stepDiff, ih]

theorem diffAdd (a b c d : Nat) : diff a b + diff c d = diff (a+c) (b+d) := by
  induction c generalizing d with
  | zero =>
    cases d with
    | zero => rw [diffNat]; exact az _
    | succ d => exact shiftNeg a b d
  | succ c ih =>
    cases d with
    | zero => rw [diffNat, shiftPos]; rfl
    | succ d => rw [stepDiff, ih]; exact (stepDiff ..).symm

theorem aa (x y z : Int) : x+y+z = x+(y+z) := by
  obtain ⟨a,b,h⟩ := rep x
  obtain ⟨c,d,k⟩ := rep y
  obtain ⟨e,f,l⟩ := rep z
  rw [h, k, l, diffAdd, diffAdd, diffAdd, diffAdd, Nat.add_assoc, Nat.add_assoc b]

theorem shuffle (x y z w : Int) : x+y+(z+w) = x+z+(y+w) := by
  rw [aa, ← aa y, ac y z, aa z, ← aa]

theorem negCancel (x : Int) : x + -x = 0 := by
  have self (n : Nat) : diff n n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => exact (stepDiff ..).trans ih
  cases x with
  | ofNat n => cases n with
    | zero => rfl
    | succ n => exact self (n+1)
  | negSucc n => exact self (n+1)

theorem cancel {x y z : Int} (h : x+z = y+z) : x = y := by
  have e := congrArg (fun t => t + -z) h
  change x+z + -z = y+z + -z at e
  rw [aa, aa, negCancel, az, az] at e
  exact e

theorem negUnique {x y : Int} (h : y+x = 0) : y = -x :=
  cancel (h.trans ((ac _ _).trans (negCancel x)).symm)

theorem negAdd (x y : Int) : -(x+y) = -x + -y := by
  symm
  apply negUnique
  rw [ac, shuffle, negCancel, negCancel, az]

theorem subZero (x y : Int) : x-y = 0 ↔ x = y :=
  ⟨fun h => cancel (h.trans (negCancel y).symm), fun h => h.symm ▸ negCancel y⟩

theorem subAdd (x y z w : Int) : (x+y)-(z+w) = (x-z)+(y-w) := by
  change x+y + -(z+w) = _
  rw [negAdd, shuffle]; rfl

theorem mc (x y : Int) : x*y = y*x := by
  cases x <;> cases y
  · exact congrArg ofNat (Nat.mul_comm ..)
  · exact congrArg Int.negOfNat (Nat.mul_comm ..)
  · exact congrArg Int.negOfNat (Nat.mul_comm ..)
  · exact congrArg ofNat (Nat.mul_comm ..)

theorem mz (x : Int) : x * 0 = 0 := by cases x <;> rfl
theorem zm (x : Int) : 0 * x = 0 := (mc ..).trans (mz x)

theorem mo (x : Int) : x * 1 = x := by
  cases x with
  | ofNat n => exact congrArg ofNat (Nat.mul_one n)
  | negSucc n => exact congrArg Int.negOfNat (Nat.mul_one (n+1))

theorem om (x : Int) : 1 * x = x := (mc ..).trans (mo x)

theorem negNeg (x : Int) : -(-x) = x := by
  cases x with
  | ofNat n => cases n <;> rfl
  | negSucc n => rfl

theorem mulNeg (x y : Int) : x * -y = -(x*y) := by
  cases y with
  | ofNat n =>
    cases n with
    | zero => change x * 0 = -(x * 0); rw [mz]; rfl
    | succ n =>
      cases x with
      | ofNat m => rfl
      | negSucc m => exact (negNeg (ofNat ((m+1)*(n+1)))).symm
  | negSucc n =>
    cases x with
    | ofNat m => exact (negNeg (ofNat (m*(n+1)))).symm
    | negSucc m => rfl

theorem mulStep (x : Int) (n : Nat) : x * ofNat (n+1) = x * ofNat n + x := by
  cases x with
  | ofNat m => exact congrArg ofNat (Nat.mul_succ m n)
  | negSucc m =>
    exact (congrArg (fun k => -(ofNat k)) (Nat.mul_succ (m+1) n)).trans
      (negAdd (ofNat ((m+1)*n)) (ofNat (m+1)))

theorem addMul (x y z : Int) : (x+y)*z = x*z+y*z := by
  have pos (n : Nat) : (x+y)*ofNat n = x*ofNat n + y*ofNat n := by
    induction n with
    | zero => rw [show ofNat 0 = (0:Int) from rfl, mz, mz, mz, az]
    | succ n ih => rw [mulStep, mulStep x, mulStep y, ih, shuffle]
  cases z with
  | ofNat n => exact pos n
  | negSucc n =>
    change (x+y) * -ofNat (n+1) = x * -ofNat (n+1) + y * -ofNat (n+1)
    rw [mulNeg, mulNeg, mulNeg, pos, negAdd]

theorem mulAdd (x y z : Int) : x*(y+z) = x*y+x*z := by
  rw [mc, addMul, mc y, mc z]

theorem ma (x y z : Int) : x*y*z = x*(y*z) := by
  have pos (n : Nat) : x*y*ofNat n = x*(y*ofNat n) := by
    induction n with
    | zero => rw [show ofNat 0 = (0:Int) from rfl, mz, mz, mz]
    | succ n ih => rw [mulStep, mulStep y, ih, mulAdd]
  cases z with
  | ofNat n => exact pos n
  | negSucc n =>
    change x*y * -ofNat (n+1) = x*(y * -ofNat (n+1))
    rw [mulNeg, mulNeg, mulNeg, pos]

theorem mulSub (x y z : Int) : x*(y-z) = x*y-x*z := by
  change x*(y + -z) = _
  rw [mulAdd, mulNeg]; rfl

theorem absNeg (n : Nat) : (Int.negOfNat n).natAbs = n := by cases n <;> rfl

theorem magnitude (x y : Int) : (x*y).natAbs = x.natAbs * y.natAbs := by
  cases x <;> cases y
  · rfl
  · exact absNeg _
  · exact absNeg _
  · rfl

theorem absZero (x : Int) : x.natAbs = 0 ↔ x = 0 := by
  constructor
  · cases x with
    | ofNat n => exact fun h => congrArg ofNat h
    | negSucc n => intro h; change n+1 = 0 at h; cases h
  · intro h; rw [h]; rfl

theorem positive {a : Nat} (h : a ≠ 0) : 1 ≤ a := by
  cases a with
  | zero => exact False.elim (h rfl)
  | succ a => exact Nat.succ_le_succ (Nat.zero_le _)

theorem absPos {x : Int} (h : x ≠ 0) : 0 < x.natAbs :=
  positive (fun e => h ((absZero x).mp e))

theorem nonzero {x y : Int} (a : x ≠ 0) (b : y ≠ 0) : x*y ≠ 0 := by
  intro h
  have p := Nat.mul_pos (absPos a) (absPos b)
  rw [← magnitude, h] at p
  exact Nat.not_lt_zero _ p

theorem cancelMul {d x y : Int} (hd : d ≠ 0) (h : d*x = d*y) : x = y := by
  have e : d*(x-y) = 0 := by rw [mulSub]; exact (subZero ..).mpr h
  match Int.decEq (x-y) 0 with
  | isTrue t => exact (subZero ..).mp t
  | isFalse f => exact False.elim (nonzero hd f e)

-- Finite sums and matrices. Equality of operators is pointwise throughout.
inductive Ix : Nat → Type where
  | z {n} : Ix (n+1)
  | s {n} : Ix n → Ix (n+1)

abbrev Vec (n : Nat) := Ix n → Int
abbrev Mat (n : Nat) := Ix n → Vec n
variable {n : Nat}

def total : {k : Nat} → Vec k → Int
  | 0, _ => 0
  | _+1, f => f .z + total (fun i => f (.s i))

def unit : {k : Nat} → Mat k
  | _+1, .z, .z => 1
  | _+1, .z, .s _ => 0
  | _+1, .s _, .z => 0
  | _+1, .s i, .s j => unit i j

theorem congrArg₂ {α β γ : Type} (f : α → β → γ) {a b : α} {c d : β}
    (h : a = b) (k : c = d) : f a c = f b d := by rw [h,k]

theorem totalEq {x y : Vec n} (h : ∀ i, x i = y i) : total x = total y := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg₂ (· + ·) (h .z) (ih (fun i => h (.s i)))

theorem totalZero : total (k := n) (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (za _).trans ih

theorem totalAdd (x y : Vec n) :
    total (fun i => x i + y i) = total x + total y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (congrArg (fun t => x .z + y .z + t)
      (ih (fun i => x (.s i)) (fun i => y (.s i)))).trans (shuffle ..)

theorem totalMul (d : Int) (x : Vec n) : total (fun i => d*x i) = d*total x := by
  induction n with
  | zero => exact (mz d).symm
  | succ n ih =>
    exact (congrArg (fun t => d*x .z+t) (ih (fun i => x (.s i)))).trans (mulAdd ..).symm

theorem mulTotal (x : Vec n) (d : Int) : total (fun i => x i*d) = total x*d :=
  (totalEq (fun i => mc (x i) d)).trans ((totalMul ..).trans (mc ..))

theorem swap {m : Nat} (f : Ix m → Vec n) :
    total (fun i => total (f i)) = total (fun j => total (fun i => f i j)) := by
  induction m with
  | zero => exact totalZero.symm
  | succ m ih =>
    exact (congrArg (fun t => total (f .z)+t) (ih (fun i => f (.s i)))).trans
      (totalAdd _ _).symm

theorem symmetric (i j : Ix n) : unit i j = unit j i := by
  induction i with
  | z => cases j <;> rfl
  | s i ih => cases j with
    | z => rfl
    | s j => exact ih j

theorem select (i : Ix n) (x : Vec n) : total (fun j => unit i j*x j) = x i := by
  induction i with
  | @z n =>
    have tail : total (fun j : Ix n => 0*x (.s j)) = 0 :=
      (totalEq (fun _ => zm _)).trans totalZero
    exact (congrArg₂ (· + ·) (om (x .z)) tail).trans (az _)
  | s i ih =>
    exact (congrArg₂ (· + ·) (zm (x .z)) (ih (fun j => x (.s j)))).trans (za _)

def mv (a : Mat n) (x : Vec n) (i : Ix n) := total (fun j => a i j*x j)
def mm (a b : Mat n) (i j : Ix n) := mv a (fun k => b k j) i
def tr (a : Mat n) := total (fun i => a i i)
def scale (d : Int) (a : Mat n) (i j : Ix n) := d*a i j
def plus (a b : Mat n) (i j : Ix n) := a i j+b i j
def Same (a b : Mat n) := ∀ i j, a i j = b i j

theorem leftUnit (a : Mat n) (i j : Ix n) : mm unit a i j = a i j :=
  select i (fun k => a k j)

theorem rightUnit (a : Mat n) (i j : Ix n) : mm a unit i j = a i j := by
  apply Eq.trans _ (select j (a i))
  apply totalEq
  intro k
  rw [mc, symmetric]

theorem actProduct (a b : Mat n) (x : Vec n) (i : Ix n) :
    mv (mm a b) x i = mv a (mv b x) i := by
  unfold mv mm mv
  apply Eq.trans (totalEq (fun j => (mulTotal (fun k => a i k*b k j) (x j)).symm))
  apply Eq.trans (swap _)
  apply totalEq
  intro k
  exact (totalEq (fun j => ma (a i k) (b k j) (x j))).trans (totalMul ..)

theorem assoc (a b c : Mat n) (i j : Ix n) :
    mm (mm a b) c i j = mm a (mm b c) i j := actProduct a b (fun k => c k j) i

theorem cyclic (a b : Mat n) : tr (mm a b) = tr (mm b a) := by
  unfold tr mm mv
  apply Eq.trans (swap _)
  exact totalEq (fun _ => totalEq (fun _ => mc ..))

theorem mvZero (a : Mat n) (i : Ix n) : mv a (fun _ => 0) i = 0 :=
  (totalEq (fun j => mz (a i j))).trans totalZero

theorem mvAdd (a : Mat n) (x y : Vec n) (i : Ix n) :
    mv a (fun j => x j+y j) i = mv a x i + mv a y i :=
  (totalEq (fun j => mulAdd (a i j) (x j) (y j))).trans (totalAdd ..)

theorem mvScale (a : Mat n) (d : Int) (x : Vec n) (i : Ix n) :
    mv a (fun j => d*x j) i = d*mv a x i := by
  unfold mv
  rw [← totalMul]
  apply totalEq
  intro j
  rw [← ma, mc (a i j), ma]

theorem scaleAct (d : Int) (a : Mat n) (x : Vec n) (i : Ix n) :
    mv (scale d a) x i = d*mv a x i :=
  (totalEq (fun j => ma d (a i j) (x j))).trans (totalMul ..)

theorem plusAct (a b : Mat n) (x : Vec n) (i : Ix n) :
    mv (plus a b) x i = mv a x i + mv b x i :=
  (totalEq (fun j => addMul (a i j) (b i j) (x j))).trans (totalAdd ..)

theorem mvSub (a b : Mat n) (x : Vec n) (i : Ix n) :
    mv (fun j k => a j k-b j k) x i = mv a x i - mv b x i := by
  have h (u v t : Int) : (u-v)*t = u*t + -(v*t) := by
    rw [mc, mulSub, mc t, mc t]; rfl
  unfold mv
  apply Eq.trans (totalEq (fun j => h (a i j) (b i j) (x j)))
  rw [totalAdd]
  have neg (y : Vec n) : total (fun j => -y j) = -total y := by
    apply negUnique
    rw [ac, ← totalAdd]
    exact (totalEq (fun _ => negCancel _)).trans totalZero
  rw [neg]; rfl

theorem productEq {a b c d : Mat n} (h : Same a b) (k : Same c d) :
    Same (mm a c) (mm b d) :=
  fun i j => totalEq (fun l => congrArg₂ (· * ·) (h i l) (k l j))

theorem leftScale (s : Int) (a b : Mat n) (i j : Ix n) :
    mm (scale s a) b i j = s*mm a b i j := scaleAct s a (fun k => b k j) i

theorem rightScale (s : Int) (a b : Mat n) (i j : Ix n) :
    mm a (scale s b) i j = s*mm a b i j := mvScale a s (fun k => b k j) i

-- A pass is (a x + b) / d. Defects use the unnormalized numerator.
structure Pass (n : Nat) where
  a : Mat n
  b : Vec n
  d : Int
  valid : d ≠ 0

def eval (t : Pass n) (x : Vec n) (i : Ix n) := mv t.a x i + t.b i
def compose (t u : Pass n) : Pass n :=
  ⟨mm t.a u.a, fun i => mv t.a u.b i + u.d*t.b i, t.d*u.d, nonzero t.valid u.valid⟩

def path : List (Pass n) → Pass n
  | [] => ⟨unit, fun _ => 0, 1, Int.zero_ne_one.symm⟩
  | t :: ts => compose t (path ts)

def hol (t : Pass n) (x : Vec n) (i : Ix n) := eval t x i - t.d*x i
def Faithful (t : Pass n) := ∀ x i, hol t x i = 0

theorem composeEval (t u : Pass n) (x : Vec n) (i : Ix n) :
    eval (compose t u) x i = mv t.a (eval u x) i + u.d*t.b i := by
  change mv (mm t.a u.a) x i + (mv t.a u.b i + u.d*t.b i) = _
  unfold eval
  rw [actProduct, mvAdd, aa]

theorem origin (t : Pass n) (i : Ix n) : eval t (fun _ => 0) i = t.b i := by
  unfold eval
  rw [mvZero, za]

theorem basis (t : Pass n) (i j : Ix n) :
    eval t (fun k => unit k j) i = t.a i j + t.b i :=
  congrArg (· + t.b i) (rightUnit t.a i j)

theorem determine (t u : Pass n) :
    (∀ x i, eval t x i = eval u x i) ↔ Same t.a u.a ∧ ∀ i, t.b i = u.b i := by
  constructor
  · intro h
    have b (i : Ix n) := (origin t i).symm.trans ((h _ i).trans (origin u i))
    refine ⟨?_, b⟩
    intro i j
    have e := h (fun k => unit k j) i
    rw [basis, basis, b] at e
    exact cancel e
  · intro h x i
    exact congrArg₂ (· + ·) (totalEq (fun j => congrArg (· * x j) (h.1 i j))) (h.2 i)

def defect (t : Pass n) (i j : Ix n) := t.a i j-t.d*unit i j
def boundary (t : Pass n) (v : Vec n) (i : Ix n) := mv t.a v i-t.d*v i

theorem boundaryAction (t : Pass n) (v : Vec n) (i : Ix n) :
    mv (defect t) v i = boundary t v i := by
  apply Eq.trans (mvSub t.a (scale t.d unit) v i)
  rw [scaleAct, show mv unit v i = v i from select i v]; rfl

theorem fullDrift (t : Pass n) (x : Vec n) (i : Ix n) :
    hol t x i = mv (defect t) x i + t.b i := by
  rw [boundaryAction]
  change mv t.a x i+t.b i + -(t.d*x i) = mv t.a x i + -(t.d*x i) + t.b i
  rw [aa, ac (t.b i), ← aa]

theorem faithfulCriterion (t : Pass n) :
    Faithful t ↔ Same t.a (scale t.d unit) ∧ ∀ i, t.b i = 0 := by
  let id : Pass n := ⟨scale t.d unit, fun _ => 0, t.d, t.valid⟩
  have e (x : Vec n) (i : Ix n) : eval id x i = t.d*x i := by
    change mv (scale t.d unit) x i + 0 = _
    rw [az, scaleAct, show mv unit x i = x i from select i x]
  exact ⟨fun h => (determine t id).mp
    (fun x i => ((subZero ..).mp (h x i)).trans (e x i).symm),
    fun h x i => (subZero ..).mpr (((determine t id).mpr h x i).trans (e x i))⟩

def bracket (a b : Mat n) (i j : Ix n) := mm a b i j-mm b a i j
def square (t u : Pass n) (x : Vec n) (i : Ix n) :=
  eval (compose t u) x i - eval (compose u t) x i

theorem balance (a b c d : Int) : (a+b)-(c+d) = (a-d)-(c-b) := by
  change a+b + -(c+d) = a + -d + -(c + -b)
  rw [negAdd, negAdd, negNeg, ac (-c) (-d), shuffle, ac b (-c)]

theorem translation (t u : Pass n) (i : Ix n) :
    (compose t u).b i - (compose u t).b i = boundary t u.b i - boundary u t.b i :=
  balance (mv t.a u.b i) (u.d*t.b i) (mv u.a t.b i) (t.d*u.b i)

theorem squareFormula (t u : Pass n) (x : Vec n) (i : Ix n) :
    square t u x i = mv (bracket t.a u.a) x i + (boundary t u.b i-boundary u t.b i) := by
  unfold square eval bracket
  rw [subAdd, mvSub, translation]; rfl

theorem pathIndependence (t u : Pass n) :
    (∀ x i, square t u x i = 0) ↔
    (∀ i j, bracket t.a u.a i j = 0) ∧ ∀ i, boundary t u.b i = boundary u t.b i := by
  constructor
  · intro h
    have k := (determine (compose t u) (compose u t)).mp (fun x i => (subZero ..).mp (h x i))
    exact ⟨fun i j => (subZero ..).mpr (k.1 i j),
      fun i => (subZero ..).mp ((translation t u i).symm.trans ((subZero ..).mpr (k.2 i)))⟩
  · intro h x i
    apply (subZero ..).mpr
    apply (determine (compose t u) (compose u t)).mpr
    exact ⟨fun j k => (subZero ..).mp (h.1 j k),
      fun j => (subZero ..).mp ((translation t u j).trans ((subZero ..).mpr (h.2 j)))⟩

-- G = g/p and its inverse r/q. The output denominator grows along a path.
structure Gauge (n : Nat) where
  g : Mat n
  r : Mat n
  p : Int
  q : Int
  hp : p ≠ 0
  hq : q ≠ 0
  gr : Same (mm g r) (scale (p*q) unit)
  rg : Same (mm r g) (scale (p*q) unit)

variable (w : Gauge n)

def reencode (t : Pass n) : Pass n :=
  ⟨mm (mm w.g t.a) w.r, fun i => w.q * mv w.g t.b i, w.p*w.q*t.d,
   nonzero (nonzero w.hp w.hq) t.valid⟩

def Inter (f : Int) (a b : Mat n) :=
  Same (mm b w.g) (scale f (mm w.g a))

structure Related (f : Int) (t u : Pass n) : Prop where
  nz : f ≠ 0
  den : u.d = f*t.d
  lin : Inter w f t.a u.a
  off : ∀ i, w.p*u.b i = f*mv w.g t.b i

theorem recoded (t : Pass n) : Related w (w.p*w.q) t (reencode w t) := by
  refine ⟨nonzero w.hp w.hq, rfl, ?_, fun i => (ma ..).symm⟩
  intro i j
  change mm (mm (mm w.g t.a) w.r) w.g i j = w.p*w.q*mm w.g t.a i j
  rw [assoc]
  apply Eq.trans (productEq (a := mm w.g t.a) (fun _ _ => rfl) w.rg i j)
  rw [rightScale, rightUnit]

theorem interProduct {f k : Int} {a b c d : Mat n} (h : Inter w f a b) (l : Inter w k c d) :
    Inter w (f*k) (mm a c) (mm b d) := by
  intro i j
  unfold scale
  rw [assoc]
  apply Eq.trans (productEq (a := b) (fun _ _ => rfl) l i j)
  rw [rightScale, ← assoc]
  have e := productEq h (c := c) (fun _ _ => rfl) i j
  rw [e, leftScale, assoc, ← ma, mc k]

theorem interAct {f : Int} {a b : Mat n} (h : Inter w f a b) (x : Vec n) (i : Ix n) :
    mv b (mv w.g x) i = f*mv w.g (mv a x) i := by
  rw [← actProduct, ← actProduct, ← scaleAct]
  exact totalEq (fun j => congrArg (· * x j) (h i j))

theorem composeRelated {f k : Int} {t u v z : Pass n}
    (h : Related w f t u) (l : Related w k v z) :
    Related w (f*k) (compose t v) (compose u z) := by
  refine ⟨nonzero h.nz l.nz, ?_, interProduct w h.lin l.lin, ?_⟩
  · change u.d*z.d = f*k*(t.d*v.d)
    rw [h.den, l.den, ma, ← ma t.d, mc t.d k, ma k, ← ma]
  · intro i
    change w.p*(mv u.a z.b i + z.d*u.b i) =
      f*k*mv w.g (fun j => mv t.a v.b j + v.d*t.b j) i
    rw [mulAdd, mvAdd, mulAdd, ← mvScale]
    have e : mv u.a (fun j => w.p*z.b j) i = mv u.a (fun j => k*mv w.g v.b j) i :=
      totalEq (fun j => congrArg (u.a i j * ·) (l.off j))
    rw [e, mvScale, interAct w h.lin, ← ma, mc k f, ← ma w.p, mc w.p,
        ma z.d, h.off, l.den, mvScale, ma k, ← ma v.d, mc v.d f, ma f v.d, ← ma k, mc k f]

theorem pathGauge (ts : List (Pass n)) :
    ∃ f, Related w f (path ts) (path (ts.map (reencode w))) := by
  induction ts with
  | nil =>
    refine ⟨1, Int.zero_ne_one.symm, rfl, ?_, ?_⟩
    · intro i j
      change mm unit w.g i j = 1*mm w.g unit i j
      rw [leftUnit, rightUnit, om]
    · intro i
      change w.p*0 = 1*mv w.g (fun _ => 0) i
      rw [mz, mvZero, mz]
  | cons t ts ih =>
    obtain ⟨k,l⟩ := ih
    exact ⟨_, composeRelated w (recoded w t) l⟩

theorem injectiveGauge {x y : Vec n} (h : ∀ i, mv w.g x i = mv w.g y i) (i : Ix n) :
    x i = y i := by
  have e (v : Vec n) : mv w.r (mv w.g v) i = w.p*w.q*v i := by
    rw [← actProduct]
    apply Eq.trans (totalEq (fun j => congrArg (· * v j) (w.rg i j)))
    change mv (scale (w.p*w.q) unit) v i = _
    rw [scaleAct, show mv unit v i = v i from select i v]
  apply cancelMul (nonzero w.hp w.hq)
  rw [← e, ← e]
  exact totalEq (fun j => congrArg (w.r i j * ·) (h j))

theorem undoRight (a : Mat n) (i j : Ix n) :
    mm (mm a w.g) w.r i j = w.p*w.q*a i j := by
  rw [assoc]
  apply Eq.trans (productEq (a := a) (fun _ _ => rfl) w.gr i j)
  rw [rightScale, rightUnit]

theorem gaugeFaithful {f : Int} {t u : Pass n} (h : Related w f t u) :
    Faithful t ↔ Faithful u := by
  constructor
  · intro ht
    obtain ⟨a,b⟩ := (faithfulCriterion t).mp ht
    apply (faithfulCriterion u).mpr
    constructor
    · intro i j
      apply cancelMul (nonzero w.hp w.hq)
      rw [← undoRight, ← undoRight]
      apply productEq _ (fun _ _ => rfl)
      intro k l
      apply Eq.trans (h.lin k l)
      have e := productEq (a := w.g) (fun _ _ => rfl) a k l
      change f*mm w.g t.a k l = mm (scale u.d unit) w.g k l
      rw [e, rightScale, rightUnit, leftScale, leftUnit, h.den, ma]
    · intro i
      apply cancelMul w.hp
      have e : mv w.g t.b i = 0 :=
        (totalEq (fun j => congrArg (w.g i j * ·) (b j))).trans (mvZero w.g i)
      rw [h.off, e, mz, mz]
  · intro hu
    obtain ⟨a,b⟩ := (faithfulCriterion u).mp hu
    apply (faithfulCriterion t).mpr
    constructor
    · intro i j
      apply injectiveGauge w (x := fun k => t.a k j) (y := fun k => scale t.d unit k j) _ i
      intro k
      change mm w.g t.a k j = mm w.g (scale t.d unit) k j
      apply cancelMul h.nz
      apply Eq.trans (h.lin k j).symm
      apply Eq.trans (productEq a (c := w.g) (fun _ _ => rfl) k j)
      rw [leftScale, leftUnit, rightScale, rightUnit, h.den, ma]
    · intro i
      apply injectiveGauge w (x := t.b) (y := fun _ => 0) _ i
      intro k
      apply cancelMul h.nz
      rw [← h.off, b, mz, mvZero, mz]

theorem gaugeLoop (ts : List (Pass n)) :
    Faithful (path ts) ↔ Faithful (path (ts.map (reencode w))) := by
  obtain ⟨_,h⟩ := pathGauge w ts
  exact gaugeFaithful w h

theorem traceEq {a b : Mat n} (h : Same a b) : tr a = tr b :=
  totalEq (fun i => h i i)

theorem traceScale (f : Int) (a : Mat n) : tr (scale f a) = f*tr a :=
  totalMul f (fun i => a i i)

theorem gaugeTrace {f : Int} {a b : Mat n} (h : Inter w f a b) :
    tr b = f*tr a := by
  apply cancelMul (nonzero w.hp w.hq)
  have e : Same (mm (mm b w.g) w.r) (scale (w.p*w.q) b) := undoRight w b
  have k : Same (mm w.r (mm w.g a)) (scale (w.p*w.q) a) := by
    intro i j
    rw [← assoc]
    apply Eq.trans (productEq w.rg (c := a) (fun _ _ => rfl) i j)
    exact (leftScale ..).trans (congrArg _ (leftUnit a i j))
  have l : Same (mm (scale f (mm w.g a)) w.r) (scale f (mm (mm w.g a) w.r)) :=
    leftScale f (mm w.g a) w.r
  rw [← traceScale, ← traceEq e, traceEq (productEq h (c := w.r) (fun _ _ => rfl)),
      traceEq l, traceScale, cyclic, traceEq k, traceScale, ← ma, mc f, ma]

-- Newton determinants with fixed clearings 2 and 6 respectively.
def second (a : Mat n) := tr a*tr a - tr (mm a a)
def third (a : Mat n) :=
  tr a * second a - (tr a * tr (mm a a) + tr a * tr (mm a a)) +
    (tr (mm (mm a a) a) + tr (mm (mm a a) a))
def det2 (a : Mat 2) := second a
def det3 (a : Mat 3) := third a

def Spectral (a b : Mat n) :=
  tr b = tr a ∧ tr (mm b b) = tr (mm a a) ∧
    tr (mm (mm b b) b) = tr (mm (mm a a) a)

theorem gaugeSpectrum {f : Int} {a b : Mat n} (h : Inter w f a b) :
    Spectral (scale f a) b := by
  have u : Inter w 1 (scale f a) b := by
    intro i j
    apply Eq.trans (h i j)
    change f*mm w.g a i j = 1*mm w.g (scale f a) i j
    rw [om, rightScale]
  have v : Inter w 1 (mm (scale f a) (scale f a)) (mm b b) := interProduct w u u
  exact ⟨(gaugeTrace w u).trans (om _), (gaugeTrace w v).trans (om _),
    (gaugeTrace w (interProduct w v u)).trans (om _)⟩

theorem spectralSecond {a b : Mat n} (h : Spectral a b) : second b = second a := by
  unfold second
  rw [h.1, h.2.1]

theorem spectralThird {a b : Mat n} (h : Spectral a b) : third b = third a := by
  unfold third
  rw [spectralSecond h, h.1, h.2.1, h.2.2]

theorem gaugeDet2 (g : Gauge 2) {f : Int} {a b : Mat 2} (h : Inter g f a b) :
    det2 b = det2 (scale f a) := spectralSecond (gaugeSpectrum g h)

theorem gaugeDet3 (g : Gauge 3) {f : Int} {a b : Mat 3} (h : Inter g f a b) :
    det3 b = det3 (scale f a) := spectralThird (gaugeSpectrum g h)

theorem pathSpectrum (ts : List (Pass n)) :
    ∃ f, f ≠ 0 ∧ (path (ts.map (reencode w))).d = f*(path ts).d ∧
    Spectral (scale f (path ts).a) (path (ts.map (reencode w))).a := by
  obtain ⟨f,h⟩ := pathGauge w ts
  exact ⟨f,h.nz,h.den,gaugeSpectrum w h.lin⟩

-- Square-zero increments and their exact first-order obstruction.
def power (a : Mat n) : Nat → Mat n
  | 0 => unit
  | m+1 => mm a (power a m)

def shear (a : Mat n) := plus unit a
def Nil2 (a : Mat n) := ∀ i j, mm a a i j = 0

theorem shearProduct (a b : Mat n) (i j : Ix n) :
    mm (shear a) (shear b) i j = unit i j + (a i j + b i j) + mm a b i j := by
  have h := plusAct unit a (fun k => shear b k j) i
  change mm (shear a) (shear b) i j = mm unit (shear b) i j + mm a (shear b) i j at h
  have e : mm a (shear b) i j = mm a unit i j + mm a b i j :=
    mvAdd a (fun k => unit k j) (fun k => b k j) i
  rw [h, leftUnit, e, rightUnit]
  change unit i j + b i j + (a i j + mm a b i j) = _
  rw [← aa, aa (unit i j), ac (b i j)]

theorem shearBracket (a b : Mat n) (i j : Ix n) :
    bracket (shear a) (shear b) i j = bracket a b i j := by
  unfold bracket
  rw [shearProduct, shearProduct, ac (b i j), subAdd, (subZero ..).mpr rfl, za]

theorem shearPower {a : Mat n} (h : Nil2 a) (m : Nat) :
    Same (power (shear a) m) (shear (scale (ofNat m) a)) := by
  induction m with
  | zero =>
    intro i j
    change unit i j = unit i j + 0*a i j
    rw [zm, az]
  | succ m ih =>
    intro i j
    apply Eq.trans (productEq (a := shear a) (fun _ _ => rfl) ih i j)
    rw [shearProduct, rightScale, h, mz, az]
    change unit i j + (a i j + ofNat m*a i j) = unit i j + ofNat (m+1)*a i j
    rw [mc (ofNat (m+1)), mulStep, mc (ofNat m), ac (a i j)]

theorem shearDrift {a : Mat n} (h : Nil2 a) (m : Nat) (i j : Ix n) :
    power (shear a) m i j - unit i j = ofNat m*a i j := by
  rw [shearPower h m i j]
  change unit i j + ofNat m*a i j + -unit i j = _
  rw [ac (unit i j), aa, negCancel, az]

theorem unbounded {a : Mat n} (h : Nil2 a) {i j : Ix n} (e : a i j ≠ 0) (m : Nat) :
    m ≤ (power (shear a) m i j - unit i j).natAbs := by
  rw [shearDrift h, magnitude]
  change m ≤ m*(a i j).natAbs
  have pos := absPos e
  cases k : (a i j).natAbs with
  | zero => rw [k] at pos; exact False.elim (Nat.not_lt_zero _ pos)
  | succ k => rw [Nat.mul_succ]; exact Nat.le_add_left ..

def outer (u v : Vec n) (i j : Ix n) := u i*v j

theorem outerNil {u v : Vec n} (h : total (fun i => u i*v i) = 0) : Nil2 (outer u v) := by
  intro i j
  unfold mm mv outer
  have e (k : Ix n) : u i*v k*(u k*v j) = u i*((u k*v k)*v j) := by
    rw [ma, ← ma (v k), mc (v k)]
  rw [totalEq e, totalMul, mulTotal, h, zm, mz]

theorem powerAdd (a : Mat n) (k m : Nat) :
    Same (mm (power a k) (power a m)) (power a (m+k)) := by
  induction k with
  | zero => exact leftUnit _
  | succ k ih =>
    intro i j
    exact (assoc a (power a k) (power a m) i j).trans
      (productEq (a := a) (fun _ _ => rfl) ih i j)

theorem shearTrace {a : Mat n} (h : Nil2 a) (t : tr a = 0) (m : Nat) :
    tr (power (shear a) m) = tr (unit (k := n)) := by
  rw [traceEq (shearPower h m)]
  apply Eq.trans (totalAdd (fun i : Ix n => unit i i) (fun i => scale (ofNat m) a i i))
  change tr unit + tr (scale (ofNat m) a) = tr (unit (k := n))
  rw [traceScale, t, mz, az]

theorem unitTrace (k : Nat) : tr (unit (k := k)) = ofNat k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change 1 + tr (unit (k := k)) = _
    rw [ih, ac]; rfl

theorem blind {a : Mat n} (h : Nil2 a) (t : tr a = 0) (m : Nat) :
    Spectral unit (power (shear a) m) := by
  have e : Same (mm unit unit) (unit (k := n)) := leftUnit _
  have l := powerAdd (shear a) m m
  refine ⟨shearTrace h t m, ?_, ?_⟩
  · rw [traceEq l, shearTrace h t, traceEq e]
  · rw [traceEq (productEq l (c := power (shear a) m) (fun _ _ => rfl)),
        traceEq (powerAdd (shear a) (m+m) m), shearTrace h t,
        traceEq (productEq e (c := unit) (fun _ _ => rfl)), traceEq e]

theorem shearBlind2 {u v : Vec 2} (h : total (fun i => u i*v i) = 0) (m : Nat) :
    det2 (power (shear (outer u v)) m) = det2 unit ∧
    tr (power (shear (outer u v)) m) = ofNat 2 :=
  ⟨spectralSecond (blind (outerNil h) h m), (shearTrace (outerNil h) h m).trans (unitTrace _)⟩

theorem shearBlind3 {u v : Vec 3} (h : total (fun i => u i*v i) = 0) (m : Nat) :
    det3 (power (shear (outer u v)) m) = det3 unit ∧
    tr (power (shear (outer u v)) m) = ofNat 3 :=
  ⟨spectralThird (blind (outerNil h) h m), (shearTrace (outerNil h) h m).trans (unitTrace _)⟩

-- Energy is the sum of squares of all cleared coefficients.
def sumN : {k : Nat} → (Ix k → Nat) → Nat
  | 0, _ => 0
  | _+1, f => f .z + sumN (fun i => f (.s i))

theorem splitSum (a b : Nat) : a+b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    exact ⟨Nat.eq_zero_of_add_eq_zero_left ((Nat.add_comm b a).trans h),
      Nat.eq_zero_of_add_eq_zero_left h⟩
  · intro h; rw [h.1,h.2]

theorem sumZero (f : Ix n → Nat) : sumN f = 0 ↔ ∀ i, f i = 0 := by
  induction n with
  | zero => exact ⟨fun _ i => (nomatch i), fun _ => rfl⟩
  | succ n ih =>
    have k := ih (fun i => f (.s i))
    constructor
    · intro h i
      have p := (splitSum (f .z) (sumN (fun j => f (.s j)))).mp h
      cases i with
      | z => exact p.1
      | s i => exact k.mp p.2 i
    · intro h
      exact (splitSum ..).mpr ⟨h .z, k.mpr (fun i => h (.s i))⟩

def squareNorm (x : Int) := x.natAbs*x.natAbs
def lengthSq (v : Vec n) := sumN (fun i => squareNorm (v i))
def energy (t : Pass n) := sumN (fun i => lengthSq (defect t i)) + lengthSq t.b

theorem squareZero (x : Int) : squareNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have e := (absZero (x*x)).mp ((magnitude x x).trans h)
    match Int.decEq x 0 with
    | isTrue t => exact t
    | isFalse f => exact False.elim (nonzero f f e)
  · intro h; rw [h]; rfl

theorem lengthZero (v : Vec n) : lengthSq v = 0 ↔ ∀ i, v i = 0 :=
  ⟨fun h i => (squareZero _).mp ((sumZero _).mp h i),
   fun h => (sumZero _).mpr (fun i => (squareZero _).mpr (h i))⟩

theorem zeroEnergy (t : Pass n) : energy t = 0 ↔ Faithful t := by
  constructor
  · intro h
    have k := (splitSum ..).mp h
    exact (faithfulCriterion t).mpr
      ⟨fun i j => (subZero ..).mp ((lengthZero _).mp ((sumZero _).mp k.1 i) j),
       (lengthZero _).mp k.2⟩
  · intro h
    have k := (faithfulCriterion t).mp h
    exact (splitSum ..).mpr
      ⟨(sumZero _).mpr (fun i => (lengthZero _).mpr (fun j => (subZero ..).mpr (k.1 i j))),
       (lengthZero _).mpr k.2⟩

theorem driftEnergy (t : Pass n) : 1 ≤ energy t ↔ ¬ Faithful t := by
  constructor
  · intro h k
    rw [(zeroEnergy t).mpr k] at h
    exact Nat.not_lt_zero _ h
  · exact fun h => positive (fun e => h ((zeroEnergy t).mp e))

theorem perfectRanking {p q : Nat} (good : Ix p → Pass n) (bad : Ix q → Pass n)
    (h : ∀ i, Faithful (good i)) (k : ∀ j, ¬ Faithful (bad j)) (i : Ix p) (j : Ix q) :
    energy (good i) < energy (bad j) := by
  rw [(zeroEnergy _).mpr (h i)]
  exact (driftEnergy _).mpr (k j)

-- Make the powers of the clearing factor explicit in the determinant laws.
theorem regroup (a b x y : Int) : (a*x)*(b*y) = (a*b)*(x*y) := by
  rw [ma, ← ma x, mc x b, ma b, ← ma]

theorem squareScaling (a : Mat n) (f : Int) :
    Same (mm (scale f a) (scale f a)) (scale (f*f) (mm a a)) := by
  intro i j
  rw [leftScale, rightScale, ← ma]; rfl

theorem secondScaling (a : Mat n) (f : Int) :
    second (scale f a) = (f*f)*second a := by
  have e := squareScaling a f
  unfold second
  rw [traceScale, traceEq e, traceScale, regroup, mulSub]

theorem thirdScaling (a : Mat n) (f : Int) :
    third (scale f a) = (f*f*f)*third a := by
  have e := squareScaling a f
  have k : Same (mm (mm (scale f a) (scale f a)) (scale f a))
      (scale (f*f*f) (mm (mm a a) a)) := by
    intro i j
    apply Eq.trans (productEq e (c := scale f a) (fun _ _ => rfl) i j)
    rw [leftScale, rightScale, ← ma]; rfl
  unfold third
  rw [traceEq k, traceEq e, secondScaling, traceScale, traceScale, traceScale,
      regroup f (f*f), regroup f (f*f), ← ma f f f, mulAdd (f*f*f), mulSub,
      mulAdd (f*f*f), mulAdd (f*f*f)]

theorem clearedDet2 (g : Gauge 2) {f : Int} {t u : Pass 2} (h : Related g f t u) :
    det2 u.a = f*f*det2 t.a :=
  (gaugeDet2 g h.lin).trans (secondScaling t.a f)

theorem clearedDet3 (g : Gauge 3) {f : Int} {t u : Pass 3} (h : Related g f t u) :
    det3 u.a = f*f*f*det3 t.a :=
  (gaugeDet3 g h.lin).trans (thirdScaling t.a f)

-- ABRS - I = (AB - BA)RS for AR = BS = I.
theorem subtractProduct (a b c : Mat n) (i j : Ix n) :
    mm (fun k l => a k l-b k l) c i j = mm a c i j-mm b c i j :=
  mvSub a b (fun k => c k j) i

theorem reverseCancel {a b r s : Mat n} (h : Same (mm a r) unit) (k : Same (mm b s) unit) :
    Same (mm (mm b a) (mm r s)) unit := by
  intro i j
  rw [← assoc]
  have e : Same (mm (mm b a) r) b := fun l m =>
    (assoc b a r l m).trans ((productEq (a := b) (fun _ _ => rfl) h l m).trans (rightUnit b l m))
  exact (productEq e (c := s) (fun _ _ => rfl) i j).trans (k i j)

theorem groupDefect {a b r s : Mat n} (h : Same (mm a r) unit) (k : Same (mm b s) unit)
    (i j : Ix n) :
    mm (mm a b) (mm r s) i j - unit i j = mm (bracket a b) (mm r s) i j := by
  unfold bracket
  rw [subtractProduct, reverseCancel h k i j]

theorem commutatorLoop {a b r s : Mat n} (h : Same (mm a r) unit) (k : Same (mm b s) unit)
    (l : Same (mm r a) unit) (m : Same (mm s b) unit) :
    Same (mm (mm a b) (mm r s)) unit ↔ ∀ i j, bracket a b i j = 0 := by
  have e (i j : Ix n) := groupDefect h k i j
  constructor
  · intro u i j
    have v : Same (mm (bracket a b) (mm r s)) (fun _ _ => 0) :=
      fun x y => (e x y).symm.trans ((subZero ..).mpr (u x y))
    have right := reverseCancel m l
    have w := productEq v (c := mm b a) (fun _ _ => rfl) i j
    rw [assoc, productEq (a := bracket a b) (fun _ _ => rfl) right i j, rightUnit] at w
    exact w.trans ((totalEq (fun _ => zm _)).trans totalZero)
  · intro v i j
    apply (subZero ..).mp
    rw [e]
    exact (totalEq (fun z => (congrArg (· * mm r s z j) (v i z)).trans (zm _))).trans totalZero

#print axioms stepDiff
#print axioms diffNat
#print axioms diffNeg
#print axioms rep
#print axioms ac
#print axioms az
#print axioms za
#print axioms shiftPos
#print axioms shiftNeg
#print axioms diffAdd
#print axioms aa
#print axioms shuffle
#print axioms negCancel
#print axioms cancel
#print axioms negUnique
#print axioms negAdd
#print axioms subZero
#print axioms subAdd
#print axioms mc
#print axioms mz
#print axioms zm
#print axioms mo
#print axioms om
#print axioms negNeg
#print axioms mulNeg
#print axioms mulStep
#print axioms addMul
#print axioms mulAdd
#print axioms ma
#print axioms mulSub
#print axioms absNeg
#print axioms magnitude
#print axioms absZero
#print axioms positive
#print axioms absPos
#print axioms nonzero
#print axioms cancelMul
#print axioms congrArg₂
#print axioms totalEq
#print axioms totalZero
#print axioms totalAdd
#print axioms totalMul
#print axioms mulTotal
#print axioms swap
#print axioms symmetric
#print axioms select
#print axioms leftUnit
#print axioms rightUnit
#print axioms actProduct
#print axioms assoc
#print axioms cyclic
#print axioms mvZero
#print axioms mvAdd
#print axioms mvScale
#print axioms scaleAct
#print axioms plusAct
#print axioms mvSub
#print axioms productEq
#print axioms leftScale
#print axioms rightScale
#print axioms composeEval
#print axioms origin
#print axioms basis
#print axioms determine
#print axioms boundaryAction
#print axioms fullDrift
#print axioms faithfulCriterion
#print axioms balance
#print axioms translation
#print axioms squareFormula
#print axioms pathIndependence
#print axioms recoded
#print axioms interProduct
#print axioms interAct
#print axioms composeRelated
#print axioms pathGauge
#print axioms injectiveGauge
#print axioms undoRight
#print axioms gaugeFaithful
#print axioms gaugeLoop
#print axioms traceEq
#print axioms traceScale
#print axioms gaugeTrace
#print axioms gaugeSpectrum
#print axioms spectralSecond
#print axioms spectralThird
#print axioms gaugeDet2
#print axioms gaugeDet3
#print axioms pathSpectrum
#print axioms shearProduct
#print axioms shearBracket
#print axioms shearPower
#print axioms shearDrift
#print axioms unbounded
#print axioms outerNil
#print axioms powerAdd
#print axioms shearTrace
#print axioms unitTrace
#print axioms blind
#print axioms shearBlind2
#print axioms shearBlind3
#print axioms splitSum
#print axioms sumZero
#print axioms squareZero
#print axioms lengthZero
#print axioms zeroEnergy
#print axioms driftEnergy
#print axioms perfectRanking
#print axioms regroup
#print axioms squareScaling
#print axioms secondScaling
#print axioms thirdScaling
#print axioms clearedDet2
#print axioms clearedDet3
#print axioms subtractProduct
#print axioms reverseCancel
#print axioms groupDefect
#print axioms commutatorLoop

end Holonomy
