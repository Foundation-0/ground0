import BedrockTheorems.Arithmetic

/-!
# Ordered products and orthogonal transport

The list order is multiplication order, so the rightmost entry acts first.
Use the ring of square matrices in fixed coordinates. Parameters act by central
elements (scalar matrices), and no commutation of increments is required.
-/

namespace BedrockTheorems.Merge

set_option genInjectivity false
set_option genSizeOf false

/-- The unital associative ring laws used for matrix arithmetic. -/
class Algebra (M : Type) extends Zero M, One M, Neg M, Add M, Mul M where
  addA (a b c : M) : a+b+c = a+(b+c)
  addC (a b : M) : a+b = b+a
  addZ (a : M) : a+0 = a
  opp (a : M) : a + -a = 0
  mulA (a b c : M) : a*b*c = a*(b*c)
  mulU (a : M) : a*1 = a
  unitMul (a : M) : 1*a = a
  leftD (a b c : M) : a*(b+c) = a*b+a*c
  rightD (a b c : M) : (a+b)*c = a*c+b*c

open CoreInit

instance : Algebra Int where
  addA := zadd_assoc
  addC := zadd_comm
  addZ := zadd_zero
  opp := zadd_neg_self
  mulA := zmul_assoc
  mulU := zmul_one
  unitMul := zone_mul
  leftD := zmul_add
  rightD := zadd_mul

open Algebra
variable {M : Type} [Algebra M]

theorem zeroAdd (x : M) : 0+x = x := (addC _ _).trans (addZ x)

theorem cancel {x y z : M} (h : x+y = x+z) : y=z := by
  have e := congrArg (fun b => -x+b) h
  change -x+(x+y) = -x+(x+z) at e
  rw [← addA, ← addA, addC (-x), opp, zeroAdd, zeroAdd] at e
  exact e

theorem mulZero (x : M) : x*0 = 0 := by
  apply cancel (x := x*0)
  rw [← leftD, addZ, addZ]

theorem zeroMul (x : M) : 0*x = 0 := by
  apply cancel (x := 0*x)
  rw [← rightD, addZ, addZ]

theorem negMul (x y : M) : (-x)*y = -(x*y) := by
  apply cancel (x := x*y)
  rw [← rightD, opp, zeroMul, opp]

theorem mulNeg (x y : M) : x*(-y) = -(x*y) := by
  apply cancel (x := x*y)
  rw [← leftD, opp, mulZero, opp]

theorem doubleNeg (x : M) : - -x = x := by
  apply cancel (x := -x)
  rw [opp, addC (-x), opp]

theorem negZero : -(0 : M) = 0 := (zeroAdd _).symm.trans (opp _)

theorem swap (x y z : M) : x+y+z = x+z+y := by rw [addA, addC y, ← addA]

theorem regroup (a b c d : M) : a+b+(c+d) = a+c+(b+d) := by
  rw [← addA, swap a b c, addA]

def Central (t : M) : Prop := ∀ x, t*x = x*t

/-- Distinct parameters have regular differences. This holds for scalar
matrices over a domain, even when the full algebra has zero divisors. -/
def Separated (S : M → Prop) : Prop :=
  ∀ x y, S x → S y → x ≠ y → ∀ u v : M, (x + -y)*u = (x + -y)*v → u = v

def Infinite (S : M → Prop) : Prop := ∀ l : List M, ∃ t, S t ∧ t ∉ l

omit [Algebra M] in
theorem offPoint {S : M → Prop} (h : Infinite S) (s : M) :
    Infinite (fun t => S t ∧ t ≠ s) := by
  intro l
  obtain ⟨t, ht, hn⟩ := h (s :: l)
  refine ⟨t, ⟨ht, ?_⟩, fun e => hn (List.Mem.tail s e)⟩
  intro e
  cases e
  exact hn (List.Mem.head _)

/-- Evaluate the first n coefficients, in increasing order. -/
def horner : Nat → (Nat → M) → M → M
  | 0, _, _ => 0
  | n+1, c, t => c 0 + t*horner n (fun i => c (i+1)) t

/-- Synthetic division of c by T-s. Input length n+1, output length n. -/
def quotient : Nat → (Nat → M) → M → Nat → M
  | 0, _, _, _ => 0
  | n+1, c, s, 0 => horner (n+1) (fun i => c (i+1)) s
  | n+1, c, s, j+1 => quotient n (fun i => c (i+1)) s j

theorem division (n : Nat) (c : Nat → M) (s t : M) (hs : Central s) :
    horner (n+1) c t + s*horner n (quotient n c s) t =
    horner (n+1) c s + t*horner n (quotient n c s) t := by
  induction n generalizing c with
  | zero =>
    change c 0 + t*0 + s*0 = c 0 + s*0 + t*0
    rw [mulZero, mulZero]
  | succ n ih =>
    let d := fun i => c (i+1)
    let z := horner n (quotient n d s) t
    change c 0 + t*horner (n+1) d t + s*(horner (n+1) d s + t*z) =
      c 0 + s*horner (n+1) d s + t*(horner (n+1) d s + t*z)
    have e : horner (n+1) d t + s*z = horner (n+1) d s + t*z := ih d
    rw [leftD s, ← mulA s, hs t, mulA, ← addA, swap (c 0), addA,
        ← leftD, e]

theorem fromDivision (n : Nat) (c d : Nat → M) (s : M)
    (head : horner (n+1) c s = horner (n+1) d s)
    (tail : ∀ i, i < n → quotient n c s i = quotient n d s i) :
    ∀ i, i < n+1 → c i = d i := by
  induction n generalizing c d with
  | zero =>
    intro i hi
    cases i with
    | zero =>
      change c 0 + s*0 = d 0 + s*0 at head
      rw [mulZero, addZ, addZ] at head
      exact head
    | succ i => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hi))
  | succ n ih =>
    have q : horner (n+1) (fun i => c (i+1)) s =
        horner (n+1) (fun i => d (i+1)) s := tail 0 (Nat.zero_lt_succ _)
    intro i hi
    cases i with
    | zero =>
      change c 0 + s*horner (n+1) (fun i => c (i+1)) s =
        d 0 + s*horner (n+1) (fun i => d (i+1)) s at head
      rw [q, addC, addC (d 0)] at head
      exact cancel head
    | succ i =>
      exact ih _ _ q (fun j hj => tail (j+1) (Nat.succ_lt_succ hj))
        i (Nat.lt_of_succ_lt_succ hi)

/-- Equality on an infinite set of scalar samples forces equality of every
coefficient. No analytic continuation or numerical rank test is needed. -/
theorem unique (n : Nat) (c d : Nat → M) (S : M → Prop)
    (many : Infinite S) (cent : ∀ x, S x → Central x) (sep : Separated S)
    (agree : ∀ t, S t → horner n c t = horner n d t) :
    ∀ i, i < n → c i = d i := by
  induction n generalizing c d S with
  | zero => exact fun i hi => False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    obtain ⟨s, hs, _⟩ := many []
    apply fromDivision n c d s (agree s hs)
    apply ih _ _ _ (offPoint many s) (fun x h => cent x h.1)
      (fun x y hx hy => sep x y hx.1 hy.1)
    intro t ht
    let u := horner n (quotient n c s) t
    let v := horner n (quotient n d s) t
    have id : ∀ b : Nat → M,
        horner (n+1) b s + (t + -s)*horner n (quotient n b s) t = horner (n+1) b t := by
      intro b
      rw [rightD, negMul, ← addA, ← division n b s t (cent s hs), addA, opp, addZ]
    apply sep t s ht.1 hs ht.2 u v
    apply cancel (x := horner (n+1) c s)
    change horner (n+1) c s + (t + -s)*horner n (quotient n c s) t =
      horner (n+1) c s + (t + -s)*horner n (quotient n d s) t
    rw [id, agree s hs, id, agree t ht.1]

/-- Coefficients sum products of the chosen increments in list order. -/
def coeff (l : List M) (k : Nat) : M := match k with
  | 0 => 1
  | n+1 => match l with
    | [] => 0
    | a :: l => coeff l (n+1) + a*coeff l n
theorem coeffZero (l : List M) : coeff l 0 = 1 := by cases l <;> rfl

def path : List M → M → M
  | [], _ => 1
  | a :: l, t => (1+t*a)*path l t

theorem degree (l : List M) (k : Nat) (hk : l.length < k) : coeff l k = 0 := by
  induction l generalizing k with
  | nil =>
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ hk)
    | succ k => rfl
  | cons a l ih =>
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ hk)
    | succ k =>
      have h := Nat.lt_of_succ_lt_succ hk
      change coeff l (k+1)+a*coeff l k = 0
      rw [ih (k+1) (Nat.lt_succ_of_lt h), ih k h, mulZero, addZ]

theorem linearEval (n : Nat) (a t : M) (ct : Central t) (b c d : Nat → M)
    (sums : ∀ i, b i = c i + a*d i) :
    horner n b t = horner n c t + a*horner n d t := by
  induction n generalizing b c d with
  | zero =>
    change 0 = 0 + a*0
    rw [mulZero, addZ]
  | succ n ih =>
    change b 0 + t*horner n (fun i => b (i+1)) t =
      c 0 + t*horner n (fun i => c (i+1)) t + a*(d 0+t*horner n (fun i => d (i+1)) t)
    rw [sums, ih _ (fun i => c (i+1)) (fun i => d (i+1)) (fun i => sums (i+1)),
        leftD t, ← mulA t a, ct a, mulA a t, regroup, ← leftD a]

theorem zeroEval (n : Nat) (b : Nat → M) (t : M) (hz : ∀ i, b i = 0) :
    horner n b t = 0 := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    change b 0+t*horner n (fun i => b (i+1)) t = 0
    rw [hz, ih _ (fun i => hz (i+1)), mulZero, addZ]

theorem expansion (l : List M) (t : M) (ct : Central t) (n : Nat) (bound : l.length < n) :
    horner n (coeff l) t = path l t := by
  induction l generalizing n with
  | nil =>
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ bound)
    | succ n =>
      change 1 + t*horner n (fun i => coeff [] (i+1)) t = 1
      rw [zeroEval n (fun i => coeff [] (i+1)) t (fun _ => rfl), mulZero, addZ]
  | cons a l ih =>
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ bound)
    | succ n =>
      have ht := Nat.lt_of_succ_lt_succ bound
      change 1 + t*horner n (fun i => coeff (a::l) (i+1)) t = (1+t*a)*path l t
      rw [linearEval n a t ct (fun i => coeff (a::l) (i+1)) (fun i => coeff l (i+1)) (coeff l) (fun _ => rfl),
          leftD, ← addA, ← mulA]
      rw [← coeffZero l]
      change horner (n+1) (coeff l) t + t*a*horner n (coeff l) t = _
      rw [ih n ht, ih (n+1) (Nat.lt_succ_of_lt ht), coeffZero, rightD, unitMul]

def line (b : M) : Nat → M
  | 0 => 1
  | 1 => b
  | _+2 => 0

theorem evalLine (n : Nat) (b t : M) : horner (n+2) (line b) t = 1+t*b := by
  change 1+t*(b+t*horner n (fun i => line b (i+2)) t) = 1+t*b
  rw [zeroEval n (fun i => line b (i+2)) t (fun _ => rfl), mulZero, addZ]

theorem orderedLinear {S : M → Prop} (many : Infinite S) (cent : ∀ x, S x → Central x)
    (sep : Separated S) {l : List M} {b : M}
    (agree : ∀ t, S t → path l t = 1+t*b) : ∀ i, coeff l i = line b i := by
  intro i
  let n := l.length+i
  have hl : l.length < n+2 := Nat.lt_succ_of_lt (Nat.succ_le_succ (Nat.le_add_right _ _))
  have hi : i < n+2 := Nat.lt_succ_of_lt (Nat.succ_le_succ (Nat.le_add_left _ _))
  apply unique (n+2) _ _ S many cent sep _ i hi
  intro t ht
  rw [expansion l t (cent t ht) _ hl, evalLine, agree t ht]

theorem linearPath {l : List M} (vanish : ∀ i, coeff l (i+2) = 0)
    {t : M} (ct : Central t) : path l t = 1 + t*coeff l 1 := by
  rw [← expansion l t ct (l.length+2) (Nat.lt_succ_of_lt (Nat.lt_succ_self _))]
  change coeff l 0+t*(coeff l 1+t*horner l.length (fun i => coeff l (i+2)) t) = 1+t*coeff l 1
  rw [zeroEval _ _ _ vanish, mulZero, addZ, coeffZero]

def Chord (l : List M) (S : M → Prop) : Prop :=
  ∀ t, S t → path l t = 1+t*(path l 1 + -1)

theorem zeroParameter (l : List M) : path l 0 = 1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (1+0*a)*path l 0 = 1
    rw [zeroMul, addZ, unitMul, ih]

/-- Exact interpolation is equivalent to vanishing of the ordered sums in
degrees at least two. Endpoint equality is not needed for this test. -/
theorem chordCriterion (l : List M) {S : M → Prop} (many : Infinite S)
    (cent : ∀ x, S x → Central x) (sep : Separated S) :
    Chord l S ↔ ∀ i, coeff l (i+2) = 0 := by
  constructor
  · intro h i
    exact orderedLinear many cent sep h (i+2)
  · intro h t ht
    have one : Central (1 : M) := fun x => (unitMul x).trans (mulU x).symm
    rw [linearPath h (cent t ht), linearPath h one, unitMul, swap, opp, zeroAdd]

/-- Formal constant product. -/
def Exact (l : List M) : Prop := ∀ i, coeff l (i+1) = 0

theorem constantCriterion (l : List M) {S : M → Prop} (many : Infinite S)
    (cent : ∀ x, S x → Central x) (sep : Separated S) :
    (∀ t, S t → path l t = 1) ↔ Exact l := by
  constructor
  · intro h i
    have eq : ∀ t, S t → path l t = 1+t*0 := by
      intro t ht
      rw [h t ht, mulZero, addZ]
    have hc := orderedLinear many cent sep eq (i+1)
    cases i with
    | zero => exact hc
    | succ i => exact hc
  · intro h t ht
    rw [linearPath (fun i => h (i+1)) (cent t ht), h 0, mulZero, addZ]

def power (x : M) : Nat → M
  | 0 => 1
  | n+1 => x*power x n

theorem commPower {a x : M} (comm : a*x = x*a) (n : Nat) :
    a*power x n = power x n*a := by
  induction n with
  | zero => change a*1 = 1*a; rw [mulU, unitMul]
  | succ n ih =>
    change a*(x*power x n) = x*power x n*a
    rw [← mulA, comm, mulA, ih, mulA]

theorem unsigned (x : M) (n : Nat) :
    power (-x) n = power x n ∨ power (-x) n = -power x n := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    change (-x)*power (-x) n = x*power x n ∨ (-x)*power (-x) n = -(x*power x n)
    rw [negMul]
    cases ih with
    | inl h => exact Or.inr (congrArg (fun u => -(x*u)) h)
    | inr h => exact Or.inl (by rw [h, mulNeg, doubleNeg])

theorem inverseCoeff {a : M} {l : List M} (h : Exact (a::l)) (n : Nat) :
    coeff l n = power (-a) n := by
  induction n with
  | zero => exact coeffZero _
  | succ n ih =>
    have e : coeff l (n+1) + a * coeff l n = 0 := h n
    change coeff l (n+1) = (-a)*power (-a) n
    rw [negMul, ← ih]
    apply cancel (x := a*coeff l n)
    rw [addC _ (coeff l (n+1)), e, opp]

theorem appendCoeff (l : List M) (a : M) (n : Nat) :
    coeff (l ++ [a]) (n+1) = coeff l (n+1) + coeff l n*a := by
  induction l generalizing n with
  | nil =>
    change 0 + a*coeff [] n = 0 + coeff [] n*a
    cases n with
    | zero => change 0 + a*1 = 0 + 1*a; rw [unitMul, mulU]
    | succ n => change 0 + a*0 = 0 + 0*a; rw [zeroMul, mulZero]
  | cons x l ih =>
    change coeff (l ++ [a]) (n+1) + x*coeff (l ++ [a]) n =
      coeff l (n+1) + x*coeff l n + coeff (x::l) n*a
    rw [ih n]
    cases n with
    | zero => rw [coeffZero, coeffZero, coeffZero, mulU, unitMul, swap]
    | succ n =>
      change _ = coeff l (n+2) + x*coeff l (n+1) + (coeff l (n+1)+x*coeff l n)*a
      rw [ih n, leftD, rightD, mulA, regroup]

theorem rotateOnce {a : M} {l : List M} (h : Exact (a::l)) : Exact (l ++ [a]) := by
  intro n
  have comm : a*coeff l n = coeff l n*a := by
    rw [inverseCoeff h]
    exact commPower ((mulNeg a a).trans (negMul a a).symm) n
  rw [appendCoeff, ← comm]
  exact h n

omit [Algebra M] in
private theorem appendA (u v w : List M) : (u ++ v) ++ w = u ++ (v ++ w) := by
  induction u with
  | nil => rfl
  | cons a u ih => exact congrArg (List.cons a) ih

omit [Algebra M] in
private theorem appendLength (u v : List M) : (u ++ v).length = u.length + v.length := by
  induction u with
  | nil => exact (nat_zero_add _).symm
  | cons a u ih => exact (congrArg Nat.succ ih).trans (nat_succ_add _ _).symm

theorem rotate (u v : List M) (h : Exact (u ++ v)) : Exact (v ++ u) := by
  induction u generalizing v with
  | nil =>
    have e : v ++ [] = v := by
      clear h
      induction v with
      | nil => rfl
      | cons b v ih => exact congrArg (List.cons b) ih
    rw [e]
    exact h
  | cons a u ih =>
    have r := rotateOnce (a := a) (l := u ++ v) h
    rw [appendA] at r
    have z := ih _ r
    rw [appendA] at z
    exact z

/-- Every factor in an exact product has nilpotent increment. Its cyclic
complement is the truncated geometric inverse of degree at most L-1. -/
theorem depthBound (u v : List M) (a : M) (h : Exact (u ++ a::v)) :
    power a (u ++ a::v).length = 0 := by
  have cyclic : Exact (a :: (v ++ u)) := rotate u (a::v) h
  have z : power (-a) (u ++ a::v).length = 0 := by
    rw [← inverseCoeff cyclic]
    apply degree
    rw [appendLength, appendLength, List.length_cons, nat_add_comm v.length]
    exact Nat.lt_succ_self _
  cases unsigned a (u ++ a::v).length with
  | inl eq => exact eq.symm.trans z
  | inr eq =>
    rw [eq] at z
    exact (doubleNeg _).symm.trans ((congrArg Neg.neg z).trans negZero)

/-- A straight chord with identical endpoints is constant. Without the
endpoint hypothesis a single affine factor can have any increment. -/
theorem chordNilpotent (u v : List M) (a : M) {S : M → Prop}
    (many : Infinite S) (cent : ∀ x, S x → Central x) (sep : Separated S)
    (endpoint : path (u ++ a::v) 1 = 1) (straight : Chord (u ++ a::v) S) :
    power a (u ++ a::v).length = 0 := by
  apply depthBound
  apply (constantCriterion _ many cent sep).mp
  intro t ht
  have e := straight t ht
  rw [endpoint, opp, mulZero, addZ] at e
  exact e

/-! ## Orthogonal Cayley transport -/

/-- A two-sided inverse supplied as data, with no choice of an inverse function. -/
def Inverse (x y : M) : Prop := x*y = 1 ∧ y*x = 1

class Transpose (M : Type) [Algebra M] where
  tr : M → M
  twice (x : M) : tr (tr x) = x
  idTr : tr 1 = 1
  sumTr (x y : M) : tr (x+y) = tr x + tr y
  prodTr (x y : M) : tr (x*y) = tr y * tr x

instance : Transpose Int where
  tr x := x
  twice _ := rfl
  idTr := rfl
  sumTr _ _ := rfl
  prodTr := zmul_comm

open Transpose
section Orthogonality
variable [Transpose M]

theorem trZero : tr (0 : M) = 0 := by
  apply cancel (x := tr (0 : M))
  rw [← sumTr, addZ, addZ]

theorem trNeg (x : M) : tr (-x) = -tr x := by
  apply cancel (x := tr x)
  rw [← sumTr, opp, trZero, opp]

theorem skewScale {a t : M} (skew : tr a = -a) (real : tr t = t) (ct : Central t) :
    tr (t*a) = -(t*a) := by
  rw [prodTr, skew, real, negMul, ct]

omit [Transpose M] in
theorem commuteInverse {a b r : M} (h : Inverse a r) (comm : a*b = b*a) :
    b*r = r*b := by
  calc
    b*r = (r*a)*(b*r) := by rw [h.2, unitMul]
    _ = r*b := by rw [mulA, ← mulA a, comm, mulA b, h.1, mulU]

omit [Transpose M] in
theorem commutePair (a : M) : (1+a)*(1 + -a) = (1 + -a)*(1+a) := by
  rw [rightD, rightD (1 : M) (-a), unitMul, unitMul, leftD a, leftD (-a),
      mulU, mulU, mulNeg, negMul, ← addA, ← addA, swap (1 : M) (-a) a]

theorem inverseTr {a b : M} (h : Inverse a b) : Inverse (tr a) (tr b) :=
  ⟨by rw [← prodTr, h.2, idTr], by rw [← prodTr, h.1, idTr]⟩

/-- Q=(I-A)R for R the supplied inverse of I+A. -/
def cayley (a r : M) : M := (1 + -a)*r

/-- Invertibility of I-A follows automatically by transposition. -/
theorem cayleyOrthogonal {a r : M} (skew : tr a = -a) (inv : Inverse (1+a) r) :
    Inverse (tr (cayley a r)) (cayley a r) := by
  have other : Inverse (1 + -a) (tr r) := by
    have h := inverseTr inv
    rw [sumTr, idTr, skew] at h
    exact h
  have flip : tr (1 + -a) = 1+a := by rw [sumTr, idTr, trNeg, skew, doubleNeg]
  unfold cayley
  constructor
  · rw [prodTr, flip, mulA, ← mulA (1+a), commutePair, mulA (1 + -a), inv.1, mulU, other.2]
  · rw [commuteInverse inv (commutePair a), prodTr, flip, mulA, ← mulA (1 + -a),
        ← commutePair, mulA (1+a), other.1, mulU, inv.2]

def gram (w : M) : M := tr w*w

/-- Taking the ordinary matrix trace for `trace` gives the squared Frobenius norm. -/
def normSquared {K : Type} (trace : M → K) (w : M) : K := trace (gram w)

theorem paired {q : M} (orth : Inverse (tr q) q) (w₁ w₂ : M) :
    (w₂*tr q)*(q*w₁) = w₂*w₁ := by
  rw [mulA, ← mulA (tr q), orth.1, unitMul]

theorem preserveGram {q : M} (orth : Inverse (tr q) q) (w : M) :
    gram (q*w) = gram w := by
  unfold gram
  rw [prodTr, paired orth]

theorem preserveNorm {K : Type} (trace : M → K) {q : M} (orth : Inverse (tr q) q) (w : M) :
    normSquared trace (q*w) = normSquared trace w := congrArg trace (preserveGram orth w)

theorem preserveRowGram {q : M} (orth : Inverse (tr q) q) (w : M) :
    (w*tr q)*tr (w*tr q) = w*tr w := by
  rw [prodTr, twice, paired orth]

/-- A paired path has zero composition error at every parameter where
the chart exists. The left and right features preserve their respective Grams. -/
theorem cayleyPath {a t r : M} (skew : tr a = -a) (real : tr t = t) (ct : Central t)
    (inv : Inverse (1+t*a) r) (w₁ w₂ : M) :
    let q := cayley (t*a) r
    tr q*q = 1 ∧ q*tr q = 1 ∧ (w₂*tr q)*(q*w₁) = w₂*w₁ ∧
    gram (q*w₁) = gram w₁ ∧ (w₂*tr q)*tr (w₂*tr q) = w₂*tr w₂ := by
  have h := cayleyOrthogonal (skewScale skew real ct) inv
  exact ⟨h.1, h.2, paired h _ _, preserveGram h _, preserveRowGram h _⟩

end Orthogonality

/-! ## Sharpness

An ordered chain has J a₁ = 0 where J is the sum of its links, and the
same condition recursively on every suffix. For the simple matrix units
E₁₂, E₂₃, … each link is annihilated by all links at or to its right.
-/

def total : List M → M
  | [] => 0
  | a::l => a + total l

def product : List M → M
  | [] => 1
  | a::l => a * product l

def Chain : List M → Prop
  | [] => True
  | a::l => (a+total l)*a = 0 ∧ Chain l

theorem chainCoeff {l : List M} (h : Chain l) (n : Nat) :
    coeff l (n+1) = total l * coeff l n := by
  induction l with
  | nil =>
    change 0 = 0 * coeff [] n
    rw [zeroMul]
  | cons a l ih =>
    change (a+total l)*a = 0 ∧ Chain l at h
    change coeff l (n+1) + a*coeff l n = (a+total l)*coeff (a::l) n
    rw [ih h.2, addC, ← rightD]
    cases n with
    | zero => rw [coeffZero, coeffZero]
    | succ n =>
      change _ = (a+total l)*(coeff l (n+1)+a*coeff l n)
      rw [leftD, ← mulA, h.1, zeroMul, addZ]

theorem chainExact {l : List M} (h : Chain l) : Exact ((-total l)::l) := by
  intro n
  change coeff l (n+1) + (-total l)*coeff l n = 0
  rw [chainCoeff h, negMul, opp]

theorem leadingCoeff (l : List M) : coeff l l.length = product l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change coeff l (l.length+1)+a*coeff l l.length = a*product l
    rw [degree l _ (Nat.lt_succ_self _), zeroAdd, ih]

/-- The upper bound L is attained whenever the chain has nonzero full word. -/
theorem sharpChain {l : List M} (h : Chain l) (nz : product l ≠ 0) :
    Exact ((-total l)::l) ∧ power (-total l) l.length ≠ 0 ∧
    power (-total l) (l.length+1) = 0 := by
  have e := chainExact h
  refine ⟨e, ?_, depthBound [] l (-total l) e⟩
  have nzp : power (total l) l.length ≠ 0 := by
    have hc := inverseCoeff e l.length
    rw [doubleNeg, leadingCoeff] at hc
    exact fun q => nz (hc.trans q)
  intro eq
  cases unsigned (total l) l.length with
  | inl q => exact nzp (q.symm.trans eq)
  | inr q =>
    rw [q] at eq
    exact nzp ((doubleNeg _).symm.trans ((congrArg Neg.neg eq).trans negZero))

/-- A concrete 2×2 block algebra. Iterating the construction gives an
integer matrix model at arbitrarily large depths without function equality. -/
structure Block (M : Type) where
  a : M
  b : M
  c : M
  d : M

namespace Block

omit [Algebra M] in
theorem entries {x y : Block M} (a : x.a = y.a) (b : x.b = y.b)
    (c : x.c = y.c) (d : x.d = y.d) : x = y := by
  cases x
  cases y
  cases a
  cases b
  cases c
  cases d
  rfl

def plus (x y : Block M) : Block M := ⟨x.a+y.a, x.b+y.b, x.c+y.c, x.d+y.d⟩
def negate (x : Block M) : Block M := ⟨-x.a, -x.b, -x.c, -x.d⟩
def times (x y : Block M) : Block M :=
  ⟨x.a*y.a+x.b*y.c, x.a*y.b+x.b*y.d, x.c*y.a+x.d*y.c, x.c*y.b+x.d*y.d⟩

theorem elemAssoc (a b c d e f g h : M) :
    (a*c+b*e)*g+(a*d+b*f)*h = a*(c*g+d*h)+b*(e*g+f*h) := by
  rw [rightD, rightD, leftD, leftD, mulA, mulA, mulA, mulA, regroup]

theorem elemLeft (a b c d e f : M) :
    a*(c+e)+b*(d+f) = a*c+b*d+(a*e+b*f) := by
  rw [leftD, leftD, regroup]

theorem elemRight (a b c d e f : M) :
    (c+e)*a+(d+f)*b = c*a+d*b+(e*a+f*b) := by
  rw [rightD, rightD, regroup]

instance : Algebra (Block M) where
  zero := ⟨0,0,0,0⟩
  one := ⟨1,0,0,1⟩
  add := plus
  neg := negate
  mul := times
  addA x y z := by
    change plus (plus x y) z = plus x (plus y z)
    apply entries <;> apply addA
  addC x y := by
    change plus x y = plus y x
    apply entries <;> apply addC
  addZ x := by
    change plus x ⟨0,0,0,0⟩ = x
    apply entries <;> apply addZ
  opp x := by
    change plus x (negate x) = ⟨0,0,0,0⟩
    apply entries <;> apply opp
  mulA x y z := by
    change times (times x y) z = times x (times y z)
    apply entries <;> apply elemAssoc
  mulU x := by
    change times x ⟨1,0,0,1⟩ = x
    unfold times
    rw [mulU, mulZero, addZ, mulZero, mulU, zeroAdd,
        mulU, mulZero, addZ, mulZero, mulU, zeroAdd]
  unitMul x := by
    change times ⟨1,0,0,1⟩ x = x
    unfold times
    rw [unitMul, zeroMul, addZ, unitMul, zeroMul, addZ,
        zeroMul, unitMul, zeroAdd, zeroMul, unitMul, zeroAdd]
  leftD x y z := by
    change times x (plus y z) = plus (times x y) (times x z)
    apply entries <;> apply elemLeft
  rightD x y z := by
    change times (plus x y) z = plus (times x z) (times y z)
    apply entries <;> apply elemRight

instance [Transpose M] : Transpose (Block M) where
  tr x := ⟨tr x.a, tr x.c, tr x.b, tr x.d⟩
  twice x := by
    change Block.mk (tr (tr x.a)) (tr (tr x.b)) (tr (tr x.c)) (tr (tr x.d)) = x
    rw [twice, twice, twice, twice]
  idTr := by
    change Block.mk (tr (1 : M)) (tr 0) (tr 0) (tr 1) = 1
    rw [idTr, trZero]
    rfl
  sumTr x y := by
    change Block.mk (tr (x.a+y.a)) (tr (x.c+y.c)) (tr (x.b+y.b)) (tr (x.d+y.d)) = _
    rw [sumTr, sumTr, sumTr, sumTr]
    rfl
  prodTr x y := by
    change Block.mk (tr (x.a*y.a+x.b*y.c)) (tr (x.c*y.a+x.d*y.c))
      (tr (x.a*y.b+x.b*y.d)) (tr (x.c*y.b+x.d*y.d)) = _
    rw [sumTr, sumTr, sumTr, sumTr, prodTr, prodTr, prodTr, prodTr,
        prodTr, prodTr, prodTr, prodTr]
    rfl

/-- Embed a link in the southeast corner and leave the northwest corner free
for a new link. -/
def embed (x : M) : Block M := ⟨0,0,0,x⟩
def first : Block M := ⟨0,1,0,0⟩

theorem embedAdd (a b : M) : embed a + embed b = embed (a+b) := by
  change Block.mk (0+0) (0+0) (0+0) (a+b) = _
  rw [addZ]
  rfl

theorem embedMul (a b : M) : embed a * embed b = embed (a*b) := by
  change Block.mk (0*0+0*0) (0*0+0*b) (0*0+a*0) (0*0+a*b) = _
  rw [mulZero, zeroMul, mulZero, zeroAdd, zeroAdd]
  rfl

theorem annihilate (x : M) : (first+embed x)*first = 0 := by
  change times (plus ⟨0,1,0,0⟩ ⟨0,0,0,x⟩) ⟨0,1,0,0⟩ = 0
  unfold plus times
  rw [addZ, addZ, zeroAdd, mulZero, mulZero, mulU, mulZero, addZ]
  rfl

def enlarge : List M → List (Block M)
  | [] => []
  | a::l => embed a :: enlarge l

theorem enlargeLength (l : List M) : (enlarge l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg Nat.succ ih

theorem enlargeTotal (l : List M) : total (enlarge l) = embed (total l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change embed a + total (enlarge l) = embed (a+total l)
    rw [ih, embedAdd]

theorem enlargeChain {l : List M} (h : Chain l) : Chain (enlarge l) := by
  induction l with
  | nil => exact True.intro
  | cons a l ih =>
    change (a+total l)*a = 0 ∧ Chain l at h
    change (embed a + total (enlarge l))*embed a = 0 ∧ Chain (enlarge l)
    refine ⟨?_, ih h.2⟩
    rw [enlargeTotal, embedAdd, embedMul, h.1]
    rfl

theorem extendChain {l : List M} (h : Chain l) : Chain (first :: enlarge l) := by
  change (first+total (enlarge l))*first = 0 ∧ Chain (enlarge l)
  rw [enlargeTotal]
  exact ⟨annihilate _, enlargeChain h⟩

theorem corner (l : List M) : (product (enlarge l)).d = product l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change 0*(product (enlarge l)).b + a*(product (enlarge l)).d = a*product l
    rw [zeroMul, zeroAdd, ih]

theorem extendNonzero {l : List M} (h : product l ≠ 0) :
    product (first :: enlarge l) ≠ 0 := by
  intro e
  have q := congrArg Block.b e
  change 0*(product (enlarge l)).b + 1*(product (enlarge l)).d = 0 at q
  rw [zeroMul, zeroAdd, unitMul, corner] at q
  exact h q

end Block

open Block

/-- At each depth we construct a concrete, possibly padded, integer block
matrix ring and an exact product attaining nilpotence index equal to depth. -/
theorem chains (n : Nat) : ∃ (M : Type) (_ : Algebra M) (l : List M),
    l.length = n ∧ Chain l ∧ product l ≠ 0 := by
  induction n with
  | zero =>
    refine ⟨Int, inferInstance, [], rfl, True.intro, ?_⟩
    exact fun e => zne_of_lt (zpos_of_nat_succ 0) e.symm
  | succ n ih =>
    obtain ⟨R, inst, l, len, h, nz⟩ := ih
    letI : Algebra R := inst
    refine ⟨Block R, inferInstance, first :: enlarge l, ?_, extendChain h, extendNonzero nz⟩
    exact congrArg Nat.succ ((enlargeLength _).trans len)

theorem sharpDepth (n : Nat) : ∃ (M : Type) (_ : Algebra M) (a : M) (l : List M),
    (a::l).length = n+1 ∧ Exact (a::l) ∧ power a n ≠ 0 ∧ power a (n+1) = 0 := by
  obtain ⟨R, inst, l, len, h, nz⟩ := chains n
  letI : Algebra R := inst
  cases len
  exact ⟨R, inst, -total l, l, rfl, sharpChain h nz⟩

/-! ## Transport from general invertible bases -/

def affine : List (M × M) → M → M
  | [], _ => 1
  | (a,e)::d, t => (a+t*e)*affine d t

/-- The accumulated base P is built from right to left. A step with base A
requires an inverse R of AP and produces normalized increment R E P. -/
inductive Rebased : List (M × M) → M → List M → Prop
  | base : Rebased [] 1 []
  | step {d p l} (a e r : M) (prev : Rebased d p l) (inv : Inverse (a*p) r) :
      Rebased ((a,e)::d) (a*p) ((r*e*p)::l)

theorem normalize {d : List (M × M)} {p : M} {l : List M} (h : Rebased d p l)
    {t : M} (ct : Central t) : affine d t = p*path l t := by
  induction h with
  | base => exact (unitMul 1).symm
  | @step d p l a e r prev inv ih =>
    change (a+t*e)*affine d t = a*p*((1+t*(r*e*p))*path l t)
    rw [ih, ← mulA, rightD, ← mulA (a*p), leftD, mulU,
        ← mulA (a*p) t, ← ct (a*p), mulA t (a*p), ← mulA (a*p), ← mulA (a*p),
        inv.1, unitMul, mulA t]

theorem accumulatedInverse {d : List (M × M)} {p : M} {l : List M} (h : Rebased d p l) :
    ∃ r, Inverse p r := by
  cases h with
  | base => exact ⟨1, unitMul _, unitMul _⟩
  | step _ _ r _ h => exact ⟨r, h⟩

theorem transportedNilpotent (u v : List M) (a : M) {d : List (M × M)} {p : M}
    (data : Rebased d p (u ++ a::v)) {S : M → Prop}
    (many : Infinite S) (cent : ∀ x, S x → Central x) (sep : Separated S)
    (constant : ∀ t, S t → affine d t = p) : power a (u ++ a::v).length = 0 := by
  apply depthBound
  apply (constantCriterion _ many cent sep).mp
  obtain ⟨r, hr⟩ := accumulatedInverse data
  intro t ht
  have h := congrArg (fun x => r*x) (constant t ht)
  change r*affine d t = r*p at h
  rw [normalize data (cent t ht), ← mulA, hr.2, unitMul] at h
  exact h

/-! ## Concrete controls -/

namespace Examples

/-- Depth one always interpolates, even with nonzero increment. -/
theorem affineControl (t : Int) : path [1] t = 1+t ∧ power (1:Int) 1 = 1 := by
  change (1+t*1)*1 = 1+t ∧ power (1:Int) 1 = 1
  rw [zmul_one, zmul_one]
  exact ⟨rfl, rfl⟩

/-- Minimal depth with equal endpoints and nonzero leading obstruction.
The midpoint expression is cleared by four. -/
theorem scalarDefect :
    path [(-2:Int),-2] 0 = 1 ∧ path [(-2:Int),-2] 1 = 1 ∧
    coeff [(-2:Int),-2] 2 = 4 ∧ power (-2:Int) 2 = 4 ∧
    ((2:Int)+(-2))*(2+(-2)) = 0 := ⟨rfl,rfl,rfl,rfl,rfl⟩

abbrev Mat₂ := Block Int
abbrev Mat₄ := Block Mat₂

def skew : Mat₂ := ⟨0,1,-1,0⟩
def turn : Mat₂ := ⟨0,-1,1,0⟩

/-- At t=1, the integer identities clear the inverse denominator two. -/
theorem quarterTurn :
    tr skew = -skew ∧ (1+skew)*(1 + -skew) = 1+1 ∧
    turn*(1+skew) = 1 + -skew ∧ Inverse (tr turn) turn := ⟨rfl,rfl,rfl,rfl,rfl⟩

def e₁₂ : Mat₄ := ⟨first,0,0,0⟩
def e₂₃ : Mat₄ := ⟨0,⟨0,0,1,0⟩,0,0⟩
def e₁₃ : Mat₄ := ⟨0,⟨1,0,0,0⟩,0,0⟩
def bend : Mat₄ := -(e₁₂ + e₂₃) + e₁₃

/- Individual nilpotence does not suffice. Reversal gives the defect
T(1-T)E₁₃, while leaving both endpoints unchanged. -/
set_option maxRecDepth 2048 in
set_option maxHeartbeats 900000 in
theorem reversed :
    path [bend,e₂₃,e₁₂] 1 = 1 ∧ coeff [bend,e₂₃,e₁₂] 1 = e₁₃ ∧
    coeff [bend,e₂₃,e₁₂] 2 = -e₁₃ ∧ coeff [bend,e₂₃,e₁₂] 3 = 0 ∧
    power bend 3 = 0 ∧ power e₂₃ 3 = 0 ∧ power e₁₂ 3 = 0 ∧ e₁₃ ≠ 0 := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro e
  exact zne_of_lt (zpos_of_nat_succ 0) (congrArg (fun x : Mat₄ => x.b.a) e.symm)

end Examples
end BedrockTheorems.Merge
