/-!
Exact Integer & Rational Farkas Subtree-Pruning Soundness Certificates.

Proves from Lean's core `Init` kernel alone (zero external imports, zero custom axioms)
that any exact dual certificate satisfying the Farkas inequalities strictly rules out
existence of a primal solution, both for nonnegative cones `{x >= 0 : A x <= b}` and for
general mixed linear systems `{x : A x <= b, C x = d}`, and is invariant under positive
integer denominator clearing.
-/

namespace FrontierMath.Farkas

def dotZ : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotZ as bs

def vecAddZ : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: vecAddZ xs ys

def vecScaleZ (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => (c * x) :: vecScaleZ c xs

def vecZeroZ : Nat → List Int
  | 0 => []
  | n + 1 => 0 :: vecZeroZ n

def matVecZ (A : List (List Int)) (x : List Int) : List Int :=
  A.map (fun row => dotZ row x)

def matTVecZ (n : Nat) : List (List Int) → List Int → List Int
  | [], _ => vecZeroZ n
  | _, [] => vecZeroZ n
  | row :: rows, y :: ys => vecAddZ (vecScaleZ y row) (matTVecZ n rows ys)

def allNonneg : List Int → Prop
  | [] => True
  | x :: xs => 0 ≤ x ∧ allNonneg xs

def allZero : List Int → Prop
  | [] => True
  | x :: xs => x = 0 ∧ allZero xs

def listLe : List Int → List Int → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | a :: as, b :: bs => a ≤ b ∧ listLe as bs

def listEq : List Int → List Int → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | a :: as, b :: bs => a = b ∧ listEq as bs

def allLen (n : Nat) : List (List Int) → Prop
  | [] => True
  | row :: rows => row.length = n ∧ allLen n rows

theorem dotZ_zero_left : ∀ (n : Nat) (x : List Int), dotZ (vecZeroZ n) x = 0
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: xs => by
      simp [vecZeroZ, dotZ, dotZ_zero_left n xs]

theorem dotZ_scale_left (c : Int) : ∀ (u x : List Int),
    dotZ (vecScaleZ c u) x = c * dotZ u x
  | [], _ => by simp [vecScaleZ, dotZ]
  | _ :: _, [] => by simp [vecScaleZ, dotZ]
  | a :: as, b :: bs => by
      simp [vecScaleZ, dotZ, dotZ_scale_left c as bs, Int.mul_add, Int.mul_assoc]

theorem dotZ_add_left : ∀ (u v x : List Int),
    u.length = v.length → dotZ (vecAddZ u v) x = dotZ u x + dotZ v x
  | [], [], _, _ => by simp [vecAddZ, dotZ]
  | a :: as, b :: bs, [], _ => by simp [vecAddZ, dotZ]
  | a :: as, b :: bs, c :: cs, hlen => by
      have hsub : as.length = bs.length := Nat.succ.inj hlen
      have ih := dotZ_add_left as bs cs hsub
      simp [vecAddZ, dotZ, ih, Int.add_mul]
      omega

theorem vecZeroZ_length (n : Nat) : (vecZeroZ n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [vecZeroZ, ih]

theorem vecScaleZ_length (c : Int) : ∀ (u : List Int), (vecScaleZ c u).length = u.length
  | [] => rfl
  | _ :: us => by simp [vecScaleZ, vecScaleZ_length c us]

theorem vecAddZ_length : ∀ (u v : List Int),
    u.length = v.length → (vecAddZ u v).length = u.length
  | [], [], _ => rfl
  | _ :: us, _ :: vs, h => by
      have hs : us.length = vs.length := Nat.succ.inj h
      simp [vecAddZ, vecAddZ_length us vs hs]

theorem matTVecZ_length (n : Nat) : ∀ (A : List (List Int)) (y : List Int),
    allLen n A → (matTVecZ n A y).length = n
  | [], _, _ => vecZeroZ_length n
  | _ :: _, [], _ => vecZeroZ_length n
  | row :: rows, y :: ys, ⟨hrow, hrows⟩ => by
      have hl1 : (vecScaleZ y row).length = n := by rw [vecScaleZ_length, hrow]
      have hl2 : (matTVecZ n rows ys).length = n := matTVecZ_length n rows ys hrows
      have heq : (vecScaleZ y row).length = (matTVecZ n rows ys).length := by rw [hl1, hl2]
      rw [matTVecZ, vecAddZ_length _ _ heq, hl1]

theorem dotZ_nil_right : ∀ (u : List Int), dotZ u [] = 0
  | [] => rfl
  | _ :: _ => rfl

theorem bilinear_fubini_Z (n : Nat) : ∀ (A : List (List Int)) (y x : List Int),
    allLen n A → dotZ y (matVecZ A x) = dotZ (matTVecZ n A y) x
  | [], _, _, _ => by simp [matVecZ, matTVecZ, dotZ_nil_right, dotZ_zero_left]
  | _ :: _, [], _, _ => by simp [matTVecZ, dotZ, dotZ_zero_left]
  | row :: rows, y :: ys, x, ⟨hrow, hrows⟩ => by
      have hl1 : (vecScaleZ y row).length = n := by rw [vecScaleZ_length, hrow]
      have hl2 : (matTVecZ n rows ys).length = n := matTVecZ_length n rows ys hrows
      have heq : (vecScaleZ y row).length = (matTVecZ n rows ys).length := by rw [hl1, hl2]
      have ih := bilinear_fubini_Z n rows ys x hrows
      simp only [matVecZ, List.map, dotZ, matTVecZ]
      rw [dotZ_add_left _ _ x heq, dotZ_scale_left]
      dsimp only [matVecZ] at ih
      rw [ih]

theorem dotZ_nonneg_of_nonneg : ∀ (u v : List Int),
    allNonneg u → allNonneg v → 0 ≤ dotZ u v
  | [], _, _, _ => Int.le_refl 0
  | _ :: _, [], _, _ => Int.le_refl 0
  | a :: as, b :: bs, ⟨ha, has⟩, ⟨hb, hbs⟩ => by
      have h1 : 0 ≤ a * b := Int.mul_nonneg ha hb
      have h2 : 0 ≤ dotZ as bs := dotZ_nonneg_of_nonneg as bs has hbs
      simp only [dotZ]
      omega

theorem dotZ_zero_of_allZero : ∀ (u v : List Int),
    allZero u → dotZ u v = 0
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | a :: as, b :: bs, ⟨ha, has⟩ => by
      have ih := dotZ_zero_of_allZero as bs has
      simp [dotZ, ha, ih]

theorem dotZ_mono_right : ∀ (y u v : List Int),
    allNonneg y → listLe u v → dotZ y u ≤ dotZ y v
  | [], _, _, _, _ => Int.le_refl 0
  | _ :: _, [], [], _, _ => Int.le_refl 0
  | _ :: _, [], _ :: _, _, h => False.elim h
  | _ :: _, _ :: _, [], _, h => False.elim h
  | y :: ys, u :: us, v :: vs, ⟨hy, hys⟩, ⟨huv, huvs⟩ => by
      have hdiff : 0 ≤ v - u := by omega
      have hmul : 0 ≤ y * (v - u) := Int.mul_nonneg hy hdiff
      have hstep : y * u ≤ y * v := by
        have hsub : y * (v - u) = y * v - y * u := Int.mul_sub y v u
        omega
      have ih := dotZ_mono_right ys us vs hys huvs
      simp only [dotZ]
      omega

theorem dotZ_eq_right : ∀ (w u v : List Int),
    listEq u v → dotZ w u = dotZ w v
  | [], _, _, _ => rfl
  | _ :: _, [], [], _ => rfl
  | _ :: _, [], _ :: _, h => False.elim h
  | _ :: _, _ :: _, [], h => False.elim h
  | w :: ws, u :: us, v :: vs, ⟨huv, huvs⟩ => by
      have ih := dotZ_eq_right ws us vs huvs
      simp [dotZ, huv, ih]

/-- Universal exact Farkas soundness for nonnegative cones `{x >= 0 : A x <= b}`:
    if `y >= 0`, `y^T A >= 0`, and `y^T b < 0`, then NO `x >= 0` satisfies `A x <= b`. -/
theorem farkas_nonneg_sound (n : Nat) (A : List (List Int)) (b y x : List Int)
    (hA : allLen n A)
    (hy : allNonneg y)
    (hyA : allNonneg (matTVecZ n A y))
    (hyb : dotZ y b < 0)
    (hx : allNonneg x)
    (hAx : listLe (matVecZ A x) b) : False := by
  have hlow : 0 ≤ dotZ (matTVecZ n A y) x := dotZ_nonneg_of_nonneg _ _ hyA hx
  have hfub : dotZ y (matVecZ A x) = dotZ (matTVecZ n A y) x := bilinear_fubini_Z n A y x hA
  have hup : dotZ y (matVecZ A x) ≤ dotZ y b := dotZ_mono_right y (matVecZ A x) b hy hAx
  omega

/-- Universal exact Farkas soundness for mixed linear systems `{x : A x <= b, C x = d}`:
    if `z >= 0`, `z^T A + w^T C = 0`, and `z^T b + w^T d < 0`, then NO `x` satisfies
    `A x <= b` and `C x = d`. -/
theorem farkas_general_sound (n : Nat) (A C : List (List Int)) (b d z w x : List Int)
    (hA : allLen n A)
    (hC : allLen n C)
    (hz : allNonneg z)
    (hbal : allZero (vecAddZ (matTVecZ n A z) (matTVecZ n C w)))
    (hrhs : dotZ z b + dotZ w d < 0)
    (hAx : listLe (matVecZ A x) b)
    (hCx : listEq (matVecZ C x) d) : False := by
  have hl1 : (matTVecZ n A z).length = n := matTVecZ_length n A z hA
  have hl2 : (matTVecZ n C w).length = n := matTVecZ_length n C w hC
  have hsum_zero : dotZ (matTVecZ n A z) x + dotZ (matTVecZ n C w) x = 0 := by
    have h1 := dotZ_zero_of_allZero _ x hbal
    rw [dotZ_add_left _ _ x (by rw [hl1, hl2])] at h1
    exact h1
  have hfA := bilinear_fubini_Z n A z x hA
  have hfC := bilinear_fubini_Z n C w x hC
  have hleA : dotZ z (matVecZ A x) ≤ dotZ z b := dotZ_mono_right z (matVecZ A x) b hz hAx
  have heqC : dotZ w (matVecZ C x) = dotZ w d := dotZ_eq_right w (matVecZ C x) d hCx
  omega

/-- Positive integer scaling preserves `dotZ` sign and Farkas validity (exact denominator clearing). -/
theorem farkas_scale_pos_invariant (D : Int) (hD : 0 < D) (u v : List Int) :
    (dotZ u v < 0 ↔ dotZ (vecScaleZ D u) v < 0) := by
  rw [dotZ_scale_left]
  constructor
  · intro h
    have hpos : 0 < D * (-dotZ u v) := Int.mul_pos hD (by omega)
    have hneg : D * (-dotZ u v) = -(D * dotZ u v) := Int.mul_neg D (dotZ u v)
    omega
  · intro h
    by_cases hge : 0 ≤ dotZ u v
    · have hnn : 0 ≤ D * dotZ u v := Int.mul_nonneg (by omega) hge
      omega
    · omega

/-- Decidable exact integer certificate verifier matching `farkas_nonneg_sound`. -/
def checkFarkasNonnegBool (n : Nat) (A : List (List Int)) (b y : List Int) : Bool :=
  A.all (fun row => decide (row.length = n)) &&
  y.all (fun yi => decide (0 ≤ yi)) &&
  (matTVecZ n A y).all (fun cj => decide (0 ≤ cj)) &&
  decide (dotZ y b < 0)

theorem allLen_of_all_eq (n : Nat) : ∀ (A : List (List Int)),
    A.all (fun row => decide (row.length = n)) = true → allLen n A
  | [], _ => trivial
  | row :: rows, h => by
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1, allLen_of_all_eq n rows h.2⟩

theorem allNonneg_of_all_le : ∀ (u : List Int),
    u.all (fun x => decide (0 ≤ x)) = true → allNonneg u
  | [], _ => trivial
  | x :: xs, h => by
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1, allNonneg_of_all_le xs h.2⟩

/-- Soundness bridge: whenever `checkFarkasNonnegBool` returns `true`, the primal cone is empty. -/
theorem checkFarkasNonnegBool_sound (n : Nat) (A : List (List Int)) (b y x : List Int)
    (hcheck : checkFarkasNonnegBool n A b y = true)
    (hx : allNonneg x) (hAx : listLe (matVecZ A x) b) : False := by
  simp only [checkFarkasNonnegBool, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  exact farkas_nonneg_sound n A b y x
    (allLen_of_all_eq n A hcheck.1.1.1)
    (allNonneg_of_all_le y hcheck.1.1.2)
    (allNonneg_of_all_le (matTVecZ n A y) hcheck.1.2)
    hcheck.2 hx hAx

/-- Concrete certified multi-row 0/1 packing subtree infeasibility witness (checked in kernel). -/
theorem farkas_packing_subtree_cert_verified :
    checkFarkasNonnegBool 4
      [[7, 5, 4, 3], [2, 6, 5, 4], [-10, -11, -9, -7], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
      [10, 10, -22, 1, 1, 1, 1]
      [1, 1, 1, 1, 0, 0, 0] = true := by
  decide

end FrontierMath.Farkas
