import GaugeMatrix

/-! Spectral features from finite matrices. Equality is entrywise. The inverse
square root consumes a materialized matrix to admit every deterministic estimator
without postulating a spectral decomposition or function extensionality. -/
namespace Gauge.Traces
open Matrix
variable {R : Type} {n m k : Nat}
local infixl:70 " ⬝ " => mm

private def tab : (n : Nat) → (Fin n → R) → List R
  | 0, _ => []
  | n + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ :: tab n (fun j => f j.succ)

private theorem tab_congr {f g : Fin n → R} (h : ∀ i, f i = g i) :
    tab n f = tab n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let z : Fin (n+1) := ⟨0, Nat.zero_lt_succ _⟩
    change f z :: tab n (fun j => f j.succ) = g z :: tab n (fun j => g j.succ)
    rw [h z, ih (f := fun j => f j.succ) (g := fun j => g j.succ) (fun j => h j.succ)]

def materialize (A : Mat R m n) := tab m (fun i => tab n (A i))

private theorem materialize_congr {A B : Mat R m n} (h : Same A B) :
    materialize A = materialize B :=
  tab_congr (fun i => tab_congr (h i))

variable [Add R] [Mul R] [OfNat R 0]

def gram (X : Mat R m n) : Mat R n n := tr X ⬝ X
def trace (A : Mat R n n) := sum n (fun i => A i i)
def powers (A : Mat R n n) : R × R × R :=
  (trace A, trace (A ⬝ A), trace (A ⬝ A ⬝ A))

private theorem mul_congr {A B : Mat R m k} {C D : Mat R k n}
    (h : Same A B) (g : Same C D) : Same (A ⬝ C) (B ⬝ D) :=
  (post h C).chain (pre B g)

private theorem gram_congr {X Y : Mat R m n} (h : Same X Y) :
    Same (gram X) (gram Y) := mul_congr (fun i j => h j i) h

omit [Mul R] in
private theorem trace_congr {A B : Mat R n n} (h : Same A B) :
    trace A = trace B := congrSum (fun i => h i i)

theorem powers_congr {A B : Mat R n n} (h : Same A B) : powers A = powers B := by
  unfold powers
  rw [trace_congr h, trace_congr (mul_congr h h), trace_congr (mul_congr (mul_congr h h) h)]

section Algebra
variable [OfNat R 1] [Laws R]

theorem cyclic (A : Mat R n m) (B : Mat R m n) : trace (A ⬝ B) = trace (B ⬝ A) := by
  unfold trace mm
  rw [exchange (fun i j => A i j * B j i)]
  exact congrSum (fun j => congrSum (fun i => Laws.mc (A i j) (B j i)))

theorem cyclic_powers (A : Mat R n m) (B : Mat R m n) :
    powers (A ⬝ B) = powers (B ⬝ A) := by
  let X := A ⬝ B
  let Y := B ⬝ A
  have second : Same (X ⬝ X) (A ⬝ Y ⬝ B) :=
    (assoc X A B).rev.chain (post (assoc A B A) B)
  have third : Same (X ⬝ X ⬝ X) (A ⬝ (Y ⬝ Y) ⬝ B) :=
    (assoc (X ⬝ X) A B).rev.chain
      (post ((post second A).chain ((assoc (A ⬝ Y) B A).chain (assoc A Y Y))) B)
  have second_tr : trace (X ⬝ X) = trace (Y ⬝ Y) :=
    (trace_congr second).trans ((cyclic (A ⬝ Y) B).trans (trace_congr (assoc B A Y).rev))
  have third_tr : trace (X ⬝ X ⬝ X) = trace (Y ⬝ Y ⬝ Y) :=
    (trace_congr third).trans ((cyclic (A ⬝ (Y ⬝ Y)) B).trans
      (trace_congr ((assoc B A (Y ⬝ Y)).rev.chain (assoc Y Y Y).rev)))
  change (trace X, trace (X ⬝ X), trace (X ⬝ X ⬝ X)) =
    (trace Y, trace (Y ⬝ Y), trace (Y ⬝ Y ⬝ Y))
  rw [second_tr, third_tr, show trace X = trace Y from cyclic A B]

theorem similarity (P Q A : Mat R n n) (h : Same (Q ⬝ P) (eye n)) :
    powers (P ⬝ A ⬝ Q) = powers A :=
  (cyclic_powers (P ⬝ A) Q).trans
    (powers_congr ((assoc Q P A).rev.chain ((post h A).chain (left A))))

/-- The right-hand side avoids ever constructing the inverse square root. -/
theorem whitened_powers (B A Hinv : Mat R n n) (h : Same (B ⬝ B) Hinv) :
    powers (B ⬝ A ⬝ B) = powers (Hinv ⬝ A) :=
  (cyclic_powers (B ⬝ A) B).trans
    (powers_congr ((assoc B B A).rev.chain (post h A)))

end Algebra

section Coefficients
variable [Neg R] [Sub R] [Div R] [OfNat R 2] [OfNat R 3] [OfNat R 6]

/-- Signed coefficients for det(tI − S), with implicit leading coefficient 1. -/
def flv (v : R × R × R) : R × R × R :=
  let (p, q, r) := v
  (-p, (p*p - q) / 2, -(p*p*p - 3*p*q + 2*r) / 6)

def spectral (B A : Mat R n n) :=
  let v := powers (B ⬝ A ⬝ B)
  (v, flv v)

theorem spectral_congr (B : Mat R n n) {A D : Mat R n n} (h : Same A D) :
    spectral B A = spectral B D :=
  congrArg (fun v => (v, flv v)) (powers_congr (post (pre B h) B))

theorem gl_spectral [OfNat R 1] [Laws R] (g : GL R k) (x : Pair R m k n) (B : Mat R n n) :
    spectral B (gram (contract (act g x))) = spectral B (gram (contract x)) :=
  spectral_congr B (gram_congr (invariant g x))

theorem orthogonal_spectral [OfNat R 1] [Laws R]
    (g : GL R k) (orth : g.orthogonal) (Q K : Mat R k m) (B : Mat R m m) :
    spectral B (gram (tr (g.f ⬝ Q) ⬝ (g.f ⬝ K))) = spectral B (gram (tr Q ⬝ K)) :=
  spectral_congr B (gram_congr (rotate g orth Q K))

variable [OfNat R 1]

/-- In the numerical test, X is the fixed eight-row design and a = 1/8. -/
def ridge (a : R) (X : Mat R m n) : Mat R n n :=
  fun i j => eye n i j + a * gram X i j

def wishart (root : List (List R) → Mat R n n) (a : R) (X : Mat R m n) (A : Mat R n n) :=
  spectral (root (materialize (ridge a X))) A

theorem wishart_invariant (root : List (List R) → Mat R n n) (a : R)
    {X Y : Mat R m n} {A D : Mat R n n} (h : Same X Y) (g : Same A D) :
    wishart root a X A = wishart root a Y D := by
  have e : Same (ridge a X) (ridge a Y) :=
    fun i j => congrArg (fun t => eye n i j + a * t) (gram_congr h i j)
  unfold wishart
  rw [materialize_congr e]
  exact spectral_congr _ g

theorem gl_wishart {s : Nat} [Laws R] (g : GL R k) (x : Pair R m k n)
    (root : List (List R) → Mat R n n) (a : R) (Z : Mat R s n) :
    wishart root a Z (gram (contract (act g x))) = wishart root a Z (gram (contract x)) :=
  gl_spectral g x (root (materialize (ridge a Z)))

end Coefficients

section Newton

/-- Scalar identities used in addition to Matrix.Laws. Only the fixed
denominators are needed, so any commutative Q-algebra suffices. -/
class SmallDiv (F : Type) [Add F] [Mul F] [Neg F] [Sub F] [Div F]
    [OfNat F 2] [OfNat F 3] [OfNat F 6] : Prop where
  sub_def (x y : F) : x - y = x + -y
  neg_neg (x : F) : - -x = x
  neg_add (x y : F) : -(x + y) = -x + -y
  neg_mul (x y : F) : -x * y = -(x * y)
  twice (x : F) : 2 * x = x + x
  thrice (x : F) : 3 * x = x + (x + x)
  half (x : F) : 2 * (x / 2) = x
  halve (x : F) : 2 * x / 2 = x
  third (x : F) : 3 * (x / 3) = x
  sixth (x : F) : x / 6 = x / 2 / 3

variable [Neg R] [Sub R] [Div R] [OfNat R 2] [OfNat R 3] [OfNat R 6]
variable [OfNat R 1] [Laws R] [SmallDiv R]
open SmallDiv Laws

/-- The three closed forms solve the signed Newton trace recurrence. -/
theorem flv_newton (p q r : R) :
    let c := flv (p,q,r)
    c.1 = -p ∧ 2 * c.2.1 = -(c.1*p + q) ∧
    3 * c.2.2 = -(c.2.1*p + c.1*q + r) := by
  change -p = -p ∧ 2 * ((p*p - q) / 2) = -(-p*p + q) ∧
    3 * (-(p*p*p - 3*p*q + 2*r) / 6) = -((p*p - q) / 2 * p + -p*q + r)
  refine ⟨rfl, ?_, ?_⟩
  · rw [half, neg_mul, neg_add, neg_neg, sub_def]
  · have cancel (x y : R) (h : 2 * x = 2 * y) : x = y :=
      (halve x).symm.trans ((congrArg (fun t => t / 2) h).trans (halve y))
    have right_neg (x : R) : 2 * -x = -(2 * x) := by
      rw [mc, neg_mul, mc]
    have sub_mul (x y : R) : (x-y)*p = x*p + -(y*p) := by
      rw [sub_def, mc _ p, dist, mc p x, mc p (-y), neg_mul]
    have triple : 3*p*q = p*q + 2*(p*q) := by
      rw [ma, thrice, twice]
    apply cancel
    rw [sixth, third, half, right_neg]
    apply congrArg Neg.neg
    rw [dist, dist, ← ma 2 _ p, half, sub_mul, mc q p, neg_mul p q,
        right_neg, sub_def, triple, neg_add, ← aa]

end Newton

/-! Executable rational test. Unreduced representations are compared by
cross multiplication. No ring laws on the representation are assumed. -/
namespace Example

private structure Q where
  num : Int
  den : Nat
  pos : 0 < den

private instance (n : Nat) : OfNat Q n := ⟨⟨Int.ofNat n, 1, Nat.zero_lt_one⟩⟩
private instance : Neg Q := ⟨fun x => ⟨-x.num, x.den, x.pos⟩⟩
private instance : Add Q := ⟨fun x y =>
  ⟨x.num * Int.ofNat y.den + y.num * Int.ofNat x.den,
    x.den * y.den, Nat.mul_pos x.pos y.pos⟩⟩
private instance : Sub Q := ⟨fun x y => x + -y⟩
private instance : Mul Q := ⟨fun x y =>
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.pos y.pos⟩⟩

private def inv (x : Q) : Q :=
  match x.num with
  | .ofNat 0 => 0
  | .ofNat (n+1) => ⟨Int.ofNat x.den, n+1, Nat.zero_lt_succ n⟩
  | .negSucc n => ⟨-Int.ofNat x.den, n+1, Nat.zero_lt_succ n⟩

private instance : Div Q := ⟨fun x y => x * inv y⟩

private def diag (a b c : Q) : Mat Q 3 3 :=
  fun i j => if i.val = j.val then
    match i.val with
    | 0 => a
    | 1 => b
    | _ => c
  else 0

private def matchesQ (x : Q) (n : Int) (d : Nat) : Prop :=
  x.num * Int.ofNat d = n * Int.ofNat x.den

/-- A=diag(2,3,4), B=diag(1/2,1/3,1/4). Thus B A B has three
distinct non-integral eigenvalues. Check all six outputs by reduction. -/
theorem rational_check :
    let v := spectral (diag (1/2) (1/3) (1/4)) (diag 2 3 4)
    matchesQ v.1.1 13 12 ∧ matchesQ v.1.2.1 61 144 ∧ matchesQ v.1.2.2 307 1728 ∧
    matchesQ v.2.1 (-13) 12 ∧ matchesQ v.2.2.1 3 8 ∧ matchesQ v.2.2.2 (-1) 24 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def scalar (a : Int) : Mat Int 1 1 := fun _ _ => a

/-- Reflection in dimension one. Every raw coordinate changes, with both
attention contractions unchanged. This gives zero coordinate agreement. -/
theorem raw_flip :
    let R := scalar (-1)
    let Q := scalar 1
    let K := scalar 2
    let V := scalar 3
    let O := scalar 4
    Same (tr R ⬝ R) (scalar 1) ∧
    Same (tr (R ⬝ Q) ⬝ (R ⬝ K)) (tr Q ⬝ K) ∧
    Same (V ⬝ R ⬝ (R ⬝ O)) (V ⬝ O) ∧
    ∀ i j, (R ⬝ Q) i j ≠ Q i j ∧ (R ⬝ K) i j ≠ K i j ∧
      (V ⬝ R) i j ≠ V i j ∧ (R ⬝ O) i j ≠ O i j :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
   fun _ _ => ⟨fun h => Int.noConfusion h, fun h => Int.noConfusion h,
               fun h => Int.noConfusion h, fun h => Int.noConfusion h⟩⟩

end Example


end Gauge.Traces
