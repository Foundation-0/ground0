import Init

/-! Entrywise algebra of finite matrices. No extensionality axiom. -/
namespace Gauge.Matrix

class Laws (R : Type) [Add R] [Mul R] [OfNat R 0] [OfNat R 1] where
  az (x : R) : x + 0 = x
  ac (x y : R) : x + y = y + x
  aa (x y z : R) : (x + y) + z = x + (y + z)
  mz (x : R) : x * 0 = 0
  mo (x : R) : x * 1 = x
  mc (x y : R) : x * y = y * x
  ma (x y z : R) : (x * y) * z = x * (y * z)
  dist (x y z : R) : x * (y + z) = x * y + x * z

open Laws
abbrev Mat (R : Type) (m n : Nat) := Fin m → Fin n → R
variable {R : Type} {m n p k l : Nat}

def Same (a b : Mat R m n) := ∀ i j, a i j = b i j
local infix:50 " ≃ₘ " => Same

theorem Same.rev {a b : Mat R m n} (h : a ≃ₘ b) : b ≃ₘ a := fun i j => (h i j).symm
theorem Same.chain {a b c : Mat R m n} (h : a ≃ₘ b) (g : b ≃ₘ c) : a ≃ₘ c :=
  fun i j => (h i j).trans (g i j)

def tr (a : Mat R m n) : Mat R n m := fun i j => a j i

variable [Add R] [Mul R] [OfNat R 0]

def sum : (n : Nat) → (Fin n → R) → R
  | 0, _ => 0
  | n+1, f => f ⟨0, Nat.zero_lt_succ _⟩ + sum n (fun i => f i.succ)

def mm (a : Mat R m k) (b : Mat R k n) : Mat R m n :=
  fun i j => sum k (fun u => a i u * b u j)
local infixl:70 " ⬝ " => mm

omit [Mul R] in
theorem congrSum : ∀ {k} {f g : Fin k → R},
    (∀ i, f i = g i) → sum k f = sum k g
  | 0, _, _, _ => rfl
  | k+1, f, g, h => by
    change f ⟨0, Nat.zero_lt_succ _⟩ + sum k (fun i => f i.succ) = g ⟨0, Nat.zero_lt_succ _⟩ + sum k (fun i => g i.succ)
    rw [h ⟨0, Nat.zero_lt_succ _⟩, congrSum (f := fun i : Fin k => f i.succ) (g := fun i => g i.succ)
      (fun i => h i.succ)]

theorem post {a b : Mat R m n} (h : a ≃ₘ b) (c : Mat R n p) :
    a ⬝ c ≃ₘ b ⬝ c := by
  intro i j
  apply congrSum
  intro t
  exact congrArg (· * c t j) (h i t)

theorem pre (a : Mat R m n) {b c : Mat R n p} (h : b ≃ₘ c) :
    a ⬝ b ≃ₘ a ⬝ c := by
  intro i j
  apply congrSum
  intro t
  exact congrArg (a i t * ·) (h t j)

variable [OfNat R 1] [Laws R]

private theorem zero_sum : ∀ k, sum k (fun _ => (0 : R)) = 0
  | 0 => rfl
  | k+1 => by
    change 0 + sum k (fun _ => (0 : R)) = 0
    rw [zero_sum k, az]

private theorem sum_add : ∀ {k} (f g : Fin k → R),
    sum k (fun i => f i + g i) = sum k f + sum k g
  | 0, _, _ => (az 0).symm
  | k+1, f, g => by
    change (f ⟨0, Nat.zero_lt_succ _⟩ + g ⟨0, Nat.zero_lt_succ _⟩) + sum k (fun i => f i.succ + g i.succ) =
      (f ⟨0, Nat.zero_lt_succ _⟩ + sum k (fun i => f i.succ)) + (g ⟨0, Nat.zero_lt_succ _⟩ + sum k (fun i => g i.succ))
    rw [sum_add (fun i : Fin k => f i.succ) (fun i => g i.succ),
        aa, ← aa (g ⟨0, Nat.zero_lt_succ _⟩), ac (g ⟨0, Nat.zero_lt_succ _⟩), aa, aa]

private theorem scale_sum (x : R) : ∀ {k} (f : Fin k → R),
    x * sum k f = sum k (fun i => x * f i)
  | 0, _ => mz x
  | k+1, f => by
    change x * (f ⟨0, Nat.zero_lt_succ _⟩ + sum k (fun i => f i.succ)) =
      x * f ⟨0, Nat.zero_lt_succ _⟩ + sum k (fun i => x * f i.succ)
    rw [dist, scale_sum x (fun i : Fin k => f i.succ)]

theorem exchange : ∀ {k} (f : Fin k → Fin l → R),
    sum k (fun i => sum l (f i)) = sum l (fun j => sum k (fun i => f i j))
  | 0, _ => (zero_sum l).symm
  | k+1, f => by
    change sum l (f ⟨0, Nat.zero_lt_succ _⟩) + sum k (fun i => sum l (f i.succ)) =
      sum l (fun j => f ⟨0, Nat.zero_lt_succ _⟩ j + sum k (fun i => f i.succ j))
    rw [exchange (fun i : Fin k => f i.succ),
        sum_add (f ⟨0, Nat.zero_lt_succ _⟩) (fun j => sum k (fun i => f i.succ j))]

theorem assoc (a : Mat R m k) (b : Mat R k l) (c : Mat R l n) :
    a ⬝ b ⬝ c ≃ₘ a ⬝ (b ⬝ c) := by
  intro i j
  unfold mm
  refine Eq.trans ?_ (Eq.trans (exchange (fun v u => a i u * (b u v * c v j))) ?_)
  · apply congrSum
    intro v
    rw [mc _ (c v j), scale_sum]
    apply congrSum
    intro u
    change c v j * (a i u * b u v) = a i u * (b u v * c v j)
    rw [mc (c v j), ma]
  · apply congrSum
    intro u
    exact (scale_sum (a i u) (fun v => b u v * c v j)).symm

def eye (n : Nat) : Mat R n n := fun i j => if i.val = j.val then 1 else 0

private theorem diagonal : ∀ {n} (f : Fin n → R) (j : Fin n),
    sum n (fun i => f i * eye n i j) = f j
  | 0, _, j => nomatch j
  | n+1, f, ⟨0, h⟩ => by
    change f ⟨0, Nat.zero_lt_succ _⟩ * 1 + sum n (fun i => f i.succ * 0) = f ⟨0, Nat.zero_lt_succ _⟩
    have e : sum n (fun i => f i.succ * 0) = 0 :=
      (congrSum (g := fun _ => 0) (fun i => mz (f i.succ))).trans (zero_sum n)
    rw [e, az, mo]
  | n+1, f, ⟨j+1, h⟩ => by
    let t : Fin n := ⟨j, Nat.lt_of_succ_lt_succ h⟩
    change f ⟨0, Nat.zero_lt_succ _⟩ * 0 + sum n (fun i => f i.succ * eye (n+1) i.succ t.succ) = f t.succ
    rw [mz, ac, az]
    refine Eq.trans ?_ (diagonal (fun i : Fin n => f i.succ) t)
    apply congrSum
    intro i
    apply congrArg (f i.succ * ·)
    change (if i.val.succ = t.val.succ then (1 : R) else 0) = (if i.val = t.val then 1 else 0)
    by_cases e : i.val = t.val
    · rw [ite_eq_left e, ite_eq_left (congrArg Nat.succ e)]
    · rw [ite_eq_right e, ite_eq_right (fun h => e (Nat.succ.inj h))]

theorem right (a : Mat R m n) : a ⬝ eye n ≃ₘ a := fun i j => diagonal (a i) j

theorem left (a : Mat R m n) : eye m ⬝ a ≃ₘ a := by
  intro i j
  refine Eq.trans ?_ (diagonal (fun t => a t j) i)
  apply congrSum
  intro t
  change eye m i t * a t j = a t j * eye m t i
  rw [mc]
  unfold eye
  by_cases h : i.val = t.val
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (fun g => h g.symm)]


/-- A head basis with its two-sided inverse. -/
structure GL (R : Type) [Add R] [Mul R] [OfNat R 0] [OfNat R 1] (k : Nat) where
  f : Mat R k k
  b : Mat R k k
  fb : f ⬝ b ≃ₘ eye k
  bf : b ⬝ f ≃ₘ eye k

def GL.orthogonal (g : GL R k) := g.b ≃ₘ tr g.f
def GL.id : GL R k := ⟨eye k, eye k, left _, left _⟩
def GL.inv (g : GL R k) : GL R k := ⟨g.b, g.f, g.bf, g.fb⟩

theorem middle {u v : Mat R k k} (d : u ⬝ v ≃ₘ eye k) (x : Mat R m k) (y : Mat R k n) :
    x ⬝ u ⬝ (v ⬝ y) ≃ₘ x ⬝ y :=
  (assoc _ _ _).rev.chain ((post (assoc _ _ _) _).chain
    ((post (pre x d) y).chain (post (right x) y)))

def GL.comp (g h : GL R k) : GL R k :=
  ⟨g.f ⬝ h.f, h.b ⬝ g.b, (middle h.fb _ _).chain g.fb, (middle g.bf _ _).chain h.bf⟩

/-- Pair of output and input factors, e.g. (W₂,W₁), (Qᵀ,K) or (V,O). -/
abbrev Pair (R : Type) (m k n : Nat) := Mat R m k × Mat R k n
def equivPair (x y : Pair R m k n) := x.1 ≃ₘ y.1 ∧ x.2 ≃ₘ y.2
def act (g : GL R k) (x : Pair R m k n) : Pair R m k n := (x.1 ⬝ g.b, g.f ⬝ x.2)
def contract (x : Pair R m k n) := x.1 ⬝ x.2

theorem act_id (x : Pair R m k n) : equivPair (act GL.id x) x := ⟨right _, left _⟩

theorem act_comp (g h : GL R k) (x : Pair R m k n) :
    equivPair (act (g.comp h) x) (act g (act h x)) :=
  ⟨(assoc _ _ _).rev, assoc _ _ _⟩

theorem act_inv (g : GL R k) (x : Pair R m k n) :
    equivPair (act g.inv (act g x)) x :=
  ⟨(assoc _ _ _).chain ((pre _ g.bf).chain (right _)),
   (assoc _ _ _).rev.chain ((post g.bf _).chain (left _))⟩

theorem invariant (g : GL R k) (x : Pair R m k n) : contract (act g x) ≃ₘ contract x :=
  middle g.bf x.1 x.2

theorem transpose_mul (a : Mat R m k) (b : Mat R k n) :
    tr (a ⬝ b) ≃ₘ tr b ⬝ tr a := by
  intro i j
  apply congrSum
  intro t
  exact mc (a j t) (b t i)

theorem attention (g : GL R k) (h : GL R l) (Q K : Mat R k m) (V : Mat R m l) (O : Mat R l n) :
    tr (tr g.b ⬝ Q) ⬝ (g.f ⬝ K) ≃ₘ tr Q ⬝ K ∧
    V ⬝ h.b ⬝ (h.f ⬝ O) ≃ₘ V ⬝ O :=
  ⟨(post (transpose_mul _ _) _).chain (invariant g (tr Q, K)), invariant h (V, O)⟩

theorem rotate (g : GL R k) (orth : g.orthogonal) (Q K : Mat R k m) :
    tr (g.f ⬝ Q) ⬝ (g.f ⬝ K) ≃ₘ tr Q ⬝ K := by
  have h : tr (g.f ⬝ Q) ≃ₘ tr Q ⬝ g.b := by
    intro i j
    apply congrSum
    intro t
    change g.f j t * Q t i = Q t i * g.b t j
    rw [orth t j, mc]
    rfl
  exact (post h _).chain (invariant g (tr Q, K))

/-- Split mono on the left and split epi on the right. Over fields this is
    exactly the stratum of full inner rank. -/
def Full (x : Pair R m k n) : Prop :=
  (∃ l : Mat R k m, l ⬝ x.1 ≃ₘ eye k) ∧ (∃ r : Mat R n k, x.2 ⬝ r ≃ₘ eye k)

def Orbit (x y : Pair R m k n) := ∃ g : GL R k, equivPair (act g x) y

private theorem recover {x y : Pair R m k n} (same : contract x ≃ₘ contract y)
    {a : Mat R k m} (ax : a ⬝ x.1 ≃ₘ eye k) {b : Mat R n k} (yb : y.2 ⬝ b ≃ₘ eye k) :
    x.1 ⬝ (a ⬝ y.1) ≃ₘ y.1 := by
  have t : a ⬝ y.1 ⬝ y.2 ≃ₘ x.2 :=
    (assoc _ _ _).chain ((pre a same.rev).chain
      ((assoc _ _ _).rev.chain ((post ax _).chain (left _))))
  have s : x.1 ⬝ (a ⬝ y.1) ⬝ y.2 ≃ₘ y.1 ⬝ y.2 :=
    (assoc _ _ _).chain ((pre _ t).chain same)
  have cancel (z : Mat R m k) : z ⬝ y.2 ⬝ b ≃ₘ z :=
    (assoc _ _ _).chain ((pre _ yb).chain (right _))
  exact (cancel _).rev.chain ((post s b).chain (cancel _))

theorem separation {x y : Pair R m k n} (hx : Full x) (hy : Full y) :
    contract x ≃ₘ contract y ↔ Orbit x y := by
  constructor
  · intro same
    obtain ⟨⟨a, ax⟩, b, xb⟩ := hx
    obtain ⟨⟨c, cy⟩, d, yd⟩ := hy
    have xy := recover same ax yd
    have yx := recover same.rev cy xb
    let g : GL R k :=
      ⟨c ⬝ x.1, a ⬝ y.1,
       (assoc _ _ _).chain ((pre c xy).chain cy),
       (assoc _ _ _).chain ((pre a yx).chain ax)⟩
    exact ⟨g, xy, (assoc _ _ _).chain ((pre c same).chain
      ((assoc _ _ _).rev.chain ((post cy _).chain (left _))))⟩
  · rintro ⟨g, h, e⟩
    exact (invariant g x).rev.chain ((post h _).chain (pre _ e))

/-- One extra Gram is enough on the full stratum. -/
def OOrbit (x y : Pair R m k n) := ∃ g : GL R k, g.orthogonal ∧ equivPair (act g x) y

omit [OfNat R 1] [Laws R] in
private theorem congrGram {u v : Mat R k n} (h : u ≃ₘ v) :
    tr u ⬝ u ≃ₘ tr v ⬝ v :=
  (post (show tr u ≃ₘ tr v from fun i j => h j i) _).chain (pre _ h)

private theorem pullback (u : Mat R k n) (r : Mat R n k) :
    tr (u ⬝ r) ⬝ (u ⬝ r) ≃ₘ tr r ⬝ (tr u ⬝ u) ⬝ r :=
  (post (transpose_mul _ _) _).chain
    ((assoc _ _ _).rev.chain (post (assoc _ _ _) _))

omit [Add R] [Mul R] [Laws R] in
private theorem eye_transpose : tr (eye (R := R) k) ≃ₘ eye k := by
  intro i j
  unfold tr eye
  by_cases h : i.val = j.val
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (fun g => h g.symm)]

theorem orthogonal_separation {x y : Pair R m k n} (hx : Full x) (hy : Full y) :
    (contract x ≃ₘ contract y ∧ tr x.2 ⬝ x.2 ≃ₘ tr y.2 ⬝ y.2) ↔ OOrbit x y := by
  constructor
  · rintro ⟨e, d⟩
    obtain ⟨g, a, b⟩ := (separation hx hy).mp e
    obtain ⟨r, hr⟩ := hx.2
    have fr : y.2 ⬝ r ≃ₘ g.f :=
      (post b.rev _).chain ((assoc _ _ _).chain ((pre _ hr).chain (right _)))
    have h : tr g.f ⬝ g.f ≃ₘ eye k :=
      (congrGram fr).rev.chain ((pullback y.2 r).chain
        ((post (pre (tr r) d.rev) r).chain ((pullback x.2 r).rev.chain
          ((congrGram hr).chain ((right (tr (eye (R := R) k))).chain eye_transpose)))))
    have orth : g.orthogonal :=
      (left _).rev.chain ((post h.rev g.b).chain
        ((assoc _ _ _).chain ((pre _ g.fb).chain (right _))))
    exact ⟨g, orth, a, b⟩
  · rintro ⟨g, orth, a, b⟩
    exact ⟨(separation hx hy).mpr ⟨g, a, b⟩,
           (rotate g orth x.2 x.2).rev.chain (congrGram b)⟩

/-- GL composition, inverse and identity laws on forward and inverse entries. -/
def sameGL (g h : GL R k) := g.f ≃ₘ h.f ∧ g.b ≃ₘ h.b

theorem group_laws (g h u : GL R k) :
    sameGL ((g.comp h).comp u) (g.comp (h.comp u)) ∧
    sameGL (g.comp GL.id) g ∧ sameGL (GL.id.comp g) g ∧
    sameGL (g.comp g.inv) GL.id ∧ sameGL (g.inv.comp g) GL.id :=
  ⟨⟨assoc _ _ _, (assoc _ _ _).rev⟩, ⟨right _, left _⟩, ⟨left _, right _⟩,
   ⟨g.fb, g.fb⟩, ⟨g.bf, g.bf⟩⟩

end Gauge.Matrix
