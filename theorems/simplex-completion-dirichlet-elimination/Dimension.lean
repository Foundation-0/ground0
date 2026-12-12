import Branches

/-!
An orthogonal chart in ambient dimension n+1. The pinned face consists
of the origin and n basis points. Its Gram matrix can have any signature.
A signed normal coefficient also allows a non-unit rational normal.
-/
namespace Simplex.Face
open CoreInit
set_option genInjectivity false
set_option genSizeOf false

abbrev Vec (n : Nat) := Fin n → Int
abbrev Matrix (n : Nat) := Fin n → Vec n
abbrev Apex (n : Nat) := Vec n × Int

variable {n : Nat}

private def up (i : Fin n) : Fin (n+1) :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_succ n)⟩

private def last (n : Nat) : Fin (n+1) := ⟨n,Nat.le_refl _⟩

def total : {n : Nat} → Vec n → Int
  | 0, _ => 0
  | n+1, f => f (last n) + total (fun i : Fin n => f (up i))

private theorem totalCongr {f g : Vec n} (h : ∀ i, f i = g i) :
    total f = total g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total, h]
    exact congrArg (fun t => g (last n) + t) (ih (fun i => h (up i)))

private theorem totalSub (f g : Vec n) :
    total (fun i => f i - g i) = total f - total g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f (last n) - g (last n) + total (fun i : Fin n => f (up i) - g (up i)) =
      (f (last n) + total (fun i : Fin n => f (up i))) -
      (g (last n) + total (fun i : Fin n => g (up i)))
    rw [ih (fun i => f (up i)) (fun i => g (up i))]
    exact zring_eq (env := values [f (last n),g (last n),
      total (fun i : Fin n => f (up i)), total (fun i : Fin n => g (up i))])
      (e₁ := (.var 0 - .var 1) + (.var 2 - .var 3))
      (e₂ := (.var 0 + .var 2) - (.var 1 + .var 3)) rfl

private theorem totalZero {f : Vec n} (h : ∀ i, f i = 0) : total f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, h, zzero_add]
    exact ih (fun i => h (up i))

private theorem totalSingle {f : Vec n} (i : Fin n)
    (h : ∀ j : Fin n, j.val ≠ i.val → f j = 0) : total f = f i := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ i.isLt)
  | succ n ih =>
    rw [total]
    by_cases hi : n = i.val
    · have hz : total (fun j : Fin n => f (up j)) = 0 :=
        totalZero (fun j => h (up j) (fun e => Nat.ne_of_lt j.isLt (e.trans hi.symm)))
      rw [hz, zadd_zero, show last n = i from Fin.ext hi]
    · have lt : i.val < n := by
        rcases nat_lt_or_ge_af i.val n with hl | hl
        · exact hl
        · exact False.elim (hi (Nat.le_antisymm hl (Nat.le_of_succ_le_succ i.isLt)))
      rw [h (last n) hi, zzero_add]
      exact ih (f := fun j => f (up j)) ⟨i.val,lt⟩ (fun j => h (up j))

def act (M : Matrix n) (x : Vec n) : Vec n :=
  fun i => total (fun j => M i j * x j)

def bil (M : Matrix n) (x y : Vec n) := total (fun i => x i * act M y i)

structure Form (n : Nat) where
  G : Matrix n
  symmetric : ∀ x y, bil G x y = bil G y x
  ε : Int

/-- A scaled left inverse on vectors. For a Gram adjugate take δ = det G. -/
def Nonsingular (g : Form n) : Prop :=
  ∃ A : Matrix n, ∃ δ : Int, δ ≠ 0 ∧ ∀ x i, act A (act g.G x) i = δ * x i

theorem recoverVector {g : Form n} (hg : Nonsingular g) {x y : Vec n}
    (equal : ∀ i, act g.G x i = act g.G y i) : ∀ i, x i = y i := by
  obtain ⟨A,δ,hd,hA⟩ := hg
  intro i
  apply zcancel hd
  rw [← hA, ← hA]
  exact totalCongr (fun j => congrArg (fun t => A i j * t) (equal j))

def pair (g : Form n) (p q : Apex n) :=
  bil g.G p.1 q.1 + g.ε*(p.2*q.2)

def norm (g : Form n) (p : Apex n) := pair g p p
def diff (p q : Apex n) : Apex n := (fun i => p.1 i - q.1 i, p.2-q.2)
def interval (g : Form n) (p q : Apex n) := norm g (diff p q)

theorem pairSymm (g : Form n) (p q : Apex n) : pair g p q = pair g q p := by
  unfold pair
  rw [g.symmetric, zmul_comm p.2 q.2]

theorem pairSub (g : Form n) (p q z : Apex n) :
    pair g (diff p q) z = pair g p z - pair g q z := by
  have e : bil g.G (diff p q).1 z.1 = bil g.G p.1 z.1 - bil g.G q.1 z.1 := by
    unfold bil
    rw [← totalSub]
    exact totalCongr (fun i => zsub_mul (p.1 i) (q.1 i) _)
  unfold pair
  rw [e, show (diff p q).2 = p.2-q.2 from rfl, zsub_mul, zmul_sub,
      zsub_eq_add_neg, zsub_eq_add_neg, zsub_eq_add_neg, zneg_add, zadd_four_swap]

/-- Polarization uses the signed interval itself, with no causal or rank test. -/
theorem polarization (g : Form n) (p q : Apex n) :
    norm g p + norm g q - interval g p q = 2 * pair g p q := by
  unfold interval norm
  rw [pairSub, pairSymm g p (diff p q), pairSymm g q (diff p q),
      pairSub, pairSub, pairSymm g q p]
  exact zring_eq (env := values [pair g p p, pair g q q, pair g p q])
    (e₁ := .var 0 + .var 1 - ((.var 0 - .var 2) - (.var 2 - .var 1)))
    (e₂ := 2 * .var 2) rfl

def anchor (i : Fin n) : Apex n :=
  (fun j => if j.val = i.val then 1 else 0, 0)

theorem basisPair (g : Form n) (i : Fin n) (p : Apex n) :
    pair g (anchor i) p = act g.G p.1 i := by
  have e : ∀ j : Fin n, j.val ≠ i.val → (anchor i).1 j * act g.G p.1 j = 0 := by
    intro j hj
    change (if j.val = i.val then 1 else 0) * act g.G p.1 j = 0
    rw [ite_eq_right hj, zzero_mul]
  unfold pair bil
  rw [totalSingle i e, show (anchor i).1 i = 1 from ite_eq_left rfl,
      zone_mul, show (anchor i).2 = 0 from rfl, zzero_mul, zmul_zero, zadd_zero]

/-- The radius from zero and all n intervals to the pinned basis vertices. -/
def Agrees (g : Form n) (p q : Apex n) : Prop :=
  norm g p = norm g q ∧ ∀ i, interval g (anchor i) p = interval g (anchor i) q

theorem observations {g : Form n} {p q : Apex n} (h : Agrees g p q) :
    ∀ i, act g.G p.1 i = act g.G q.1 i := by
  intro i
  apply zeq_of_pos_mul_eq (show (0 : Int) < 2 from zpos_of_nat_succ 1)
  rw [← basisPair, ← basisPair, ← polarization, ← polarization, h.1, h.2 i]

theorem recovery {g : Form n} (hg : Nonsingular g) (he : g.ε ≠ 0)
    {p q : Apex n} (h : Agrees g p q) :
    (∀ i, p.1 i = q.1 i) ∧ p.2*p.2 = q.2*q.2 := by
  have ho := observations h
  have hx := recoverVector hg ho
  have eq : bil g.G p.1 p.1 = bil g.G q.1 q.1 :=
    totalCongr (fun i => CoreInit.congrArg2 (· * ·) (hx i) (ho i))
  have hn := h.1
  unfold norm pair at hn
  rw [eq] at hn
  exact ⟨hx,zcancel he (zadd_left_cancel hn)⟩

theorem intervalFormula (g : Form n) (p q : Apex n) :
    interval g p q = norm g p + norm g q - 2 * pair g p q := by
  rw [← polarization]
  exact zring_eq (env := values [interval g p q,norm g p + norm g q])
    (e₁ := .var 0) (e₂ := .var 1 - (.var 1 - .var 0)) rfl

def reflect (p : Apex n) : Apex n := (p.1,-p.2)

theorem reflectAgrees (g : Form n) (p : Apex n) : Agrees g p (reflect p) := by
  have e : norm g p = norm g (reflect p) := by
    unfold norm pair reflect
    dsimp only
    rw [zneg_mul_neg]
  refine ⟨e,fun i => ?_⟩
  rw [intervalFormula, intervalFormula, basisPair, basisPair, e]
  rfl

theorem selfAgrees (g : Form n) (p : Apex n) : Agrees g p p :=
  ⟨rfl,fun _ => rfl⟩

def center (g : Form n) (p q : Apex n) :=
  norm g p + norm g q - 2 * bil g.G p.1 q.1

def shift (g : Form n) (p q : Apex n) := 2 * (g.ε * (p.2*q.2))

theorem original (g : Form n) (p q : Apex n) :
    interval g p q = center g p q - shift g p q := by
  rw [intervalFormula]
  unfold center shift pair
  rw [zmul_add, zsub_eq_add_neg, zneg_add, ← zadd_assoc]
  rfl

theorem reflected (g : Form n) (p q : Apex n) :
    interval g p (reflect q) = center g p q + shift g p q := by
  have e : center g p (reflect q) = center g p q := by
    unfold center
    rw [← (reflectAgrees g q).1]
    rfl
  rw [original, e]
  unfold shift
  rw [show (reflect q).2 = -q.2 from rfl, zmul_neg, zmul_neg, zmul_neg,
      zsub_eq_add_neg, zneg_neg]

theorem centerDetermined {g : Form n} (hg : Nonsingular g)
    {p q x y : Apex n} (h₁ : Agrees g p x) (h₂ : Agrees g q y) :
    center g p q = center g x y := by
  have e : bil g.G p.1 q.1 = bil g.G x.1 y.1 :=
    totalCongr (fun i => CoreInit.congrArg2 (· * ·)
      (recoverVector hg (observations h₁) i) (observations h₂ i))
  unfold center
  rw [h₁.1,h₂.1,e]

/-- All completions keep the face fixed and vary both apexes. -/
def Attainable (g : Form n) (p q : Apex n) (D : Int) : Prop :=
  ∃ x y, Agrees g p x ∧ Agrees g q y ∧ interval g x y = D

/-- General pinned completion. The two signs are relative, so either
reflecting one apex or keeping both gives a concrete representative. -/
theorem completion {g : Form n} (hg : Nonsingular g) (he : g.ε ≠ 0)
    (p q : Apex n) (D : Int) :
    Attainable g p q D ↔ D = center g p q - shift g p q ∨
      D = center g p q + shift g p q := by
  constructor
  · rintro ⟨x,y,h₁,h₂,rfl⟩
    have hx := (recovery hg he h₁).2
    have hy := (recovery hg he h₂).2
    have eq : (x.2*y.2)*(x.2*y.2) = (p.2*q.2)*(p.2*q.2) := by
      rw [zmul_swap_pair, ← hx, ← hy, zmul_swap_pair]
    rw [original, ← centerDetermined hg h₁ h₂]
    unfold shift
    rcases (Roots.squareRoots _ _).mp eq with plus | minus
    · exact .inl (by rw [plus])
    · exact .inr (by rw [minus,zmul_neg,zmul_neg,zsub_eq_add_neg,zneg_neg])
  · rintro (rfl | rfl)
    · exact ⟨p,q,selfAgrees g p,selfAgrees g q,original g p q⟩
    · exact ⟨p,reflect q,selfAgrees g p,reflectAgrees g q,reflected g p q⟩

/-- Both spacelike and timelike unit normals have the same unordered roots. -/
theorem unitCompletion {g : Form n} (hg : Nonsingular g) (he : g.ε = 1 ∨ g.ε = -1)
    (p q : Apex n) (D : Int) :
    Attainable g p q D ↔ D = center g p q - 2*(p.2*q.2) ∨
      D = center g p q + 2*(p.2*q.2) := by
  have hn : g.ε ≠ 0 := by
    rcases he with h | h <;> rw [h] <;> decide
  refine (completion hg hn p q D).trans ?_
  unfold shift
  rcases he with h | h
  · rw [h,zone_mul]
  · rw [h,zneg_mul,zone_mul,zmul_neg,zsub_eq_add_neg,zneg_neg]
    exact ⟨fun e => e.elim Or.inr Or.inl, fun e => e.elim Or.inr Or.inl⟩

/-- The measured completion problem in dimension n+1 is equivalent to the
scalar quadratic for either non-null unit normal. -/
theorem quadratic {g : Form n} (hg : Nonsingular g) (he : g.ε = 1 ∨ g.ε = -1)
    (p q : Apex n) (D : Int) :
    Attainable g p q D ↔ Roots.quadratic (center g p q) p.2 q.2 D := by
  refine (unitCompletion hg he p q D).trans ?_
  refine Iff.trans ?_ (Roots.classify (center g p q) p.2 q.2 D).symm
  exact ⟨fun e => e.elim Or.inr Or.inl, fun e => e.elim Or.inr Or.inl⟩

/-- A nonzero vector in the radical rules out the inverse certificate.
Its two displayed representatives agree at every anchor but differ at i. -/
theorem nullObstruction (g : Form n) (u : Vec n) (hu : ∀ j, act g.G u j = 0)
    (i : Fin n) (hi : u i ≠ 0) :
    ¬Nonsingular g ∧ Agrees g (u,0) (fun _ => 0,0) := by
  let z : Vec n := fun _ => 0
  have hz (j : Fin n) : act g.G z j = 0 := totalZero (fun _ => zmul_zero _)
  have ho (j : Fin n) : act g.G u j = act g.G z j := (hu j).trans (hz j).symm
  refine ⟨fun hg => hi (recoverVector hg ho i), ?_⟩
  have eq : norm g (u,0) = norm g (z,0) := by
    have left : bil g.G u u = 0 :=
      totalZero (fun j => by rw [hu j,zmul_zero])
    have right : bil g.G z z = 0 :=
      totalZero (fun j => by rw [hz j,zmul_zero])
    unfold norm pair
    dsimp only
    rw [left,right]
  change Agrees g (u,0) (z,0)
  refine ⟨eq, fun j => ?_⟩
  rw [intervalFormula, intervalFormula, basisPair, basisPair, eq]
  exact congrArg (fun t => norm g (anchor j) + norm g (z,0) - 2*t) (ho j)

end Simplex.Face
