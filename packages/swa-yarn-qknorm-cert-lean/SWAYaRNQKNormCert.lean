namespace W10

def dot : List Int -> List Int -> Int
  | [], _ => 0
  | _::_, [] => 0
  | x::xs, y::ys => x*y + dot xs ys

def normSq : List Int -> Int
  | [] => 0
  | x::xs => x*x + normSq xs

def row (a b : Int) : List Int -> List Int -> Int
  | [], _ => 0
  | _::_, [] => 0
  | x::xs, y::ys => (a*y-b*x)*(a*y-b*x) + row a b xs ys

def crossSumSq : List Int -> List Int -> Int
  | [], _ => 0
  | _::_, [] => 0
  | a::xs, b::ys => row a b xs ys + crossSumSq xs ys

def absVector : List Int -> List Nat
  | [] => []
  | x::xs => x.natAbs :: absVector xs

def ones : Nat -> List Int
  | 0 => []
  | n+1 => 1 :: ones n

def norm1 : List Nat -> Nat
  | [] => 0
  | x::xs => x + norm1 xs

def normInf : List Nat -> Nat
  | [] => 0
  | x::xs => max x (normInf xs)

def vAdd : List Int -> List Int -> List Int
  | [], _ => []
  | _::_, [] => []
  | x::xs, y::ys => (x+y) :: vAdd xs ys

def vSub : List Int -> List Int -> List Int
  | [], _ => []
  | _::_, [] => []
  | x::xs, y::ys => (x-y) :: vSub xs ys

def vScale (c : Int) : List Int -> List Int
  | [] => []
  | x::xs => (c*x) :: vScale c xs

def l1Diff (a b : List Int) : Nat := norm1 (absVector (vSub a b))

def hybridKV (L W : Nat) := 7*L+21*min L W
def fullKV (L : Nat) := 28*L
def bitsUnif3 (L W : Nat) := 42*L+126*min L W
def bitsMix42Sym (L W : Nat) := 56*L+84*min L W
def bitsMix42K2V (L W : Nat) := 42*L+84*min L W
def bitsMix32K2V (L W : Nat) := 35*L+84*min L W
def bitsUnif32 (L W : Nat) := 35*L+105*min L W

def canAttend (isGlobal : Bool) (W tq tk : Nat) : Bool :=
  decide (tk <= tq) && (isGlobal || decide (tq < tk+W))

def archTotal : Nat := 409659392
def blockTotal : Nat := 67113216
def correctedSubtotal : Nat := 2288829440
def finalTotal : Nat := 2288831488

def halfStep (C : Nat) : Nat := C+1
def levelCount (b : Nat) : Nat := 2^b
def maxLevel (b C : Nat) : Nat := (2^b-1)*halfStep C
def mirroredRadius (b C : Nat) : Nat := (2^(b-1)*2-1)*halfStep C
def mirroredLevel (b C j : Nat) : Int :=
  Int.ofNat ((2*j)*halfStep C) - Int.ofNat (maxLevel b C)

def checkpointCount : Nat := 4
def checkpointBytes : List Nat := [2048,4096,6144,32768]
def checkpointNumerators : List Nat := [64,40,32,19]
def checkpointDenominators : List Nat := [64,64,64,64]

theorem nadd_mul (a b c : Nat) : (a+b)*c=a*c+b*c := by
  rw [Nat.mul_comm (a+b) c, Nat.mul_add c a b, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nmul_assoc : ∀ a b c : Nat, a*b*c=a*(b*c)
  | a,b,0 => by
      rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
  | a,b,c+1 => by
      rw [Nat.mul_succ (a*b) c, nmul_assoc a b c, Nat.mul_succ b c, Nat.mul_add a (b*c) b]

theorem nmin_eq_right {a b : Nat} (h : b ≤ a) : min a b = b := by
  rw [Nat.min_def]
  by_cases hle : a ≤ b
  · rw [ite_eq_left hle, Nat.le_antisymm hle h]
  · rw [ite_eq_right hle]

theorem dot_nil_left (ys : List Int) : dot [] ys = 0 := rfl
theorem dot_nil_right (xs : List Int) : dot xs [] = 0 := by
  cases xs with
  | nil => rfl
  | cons x xs => rfl
theorem dot_cons (x y : Int) (xs ys : List Int) : dot (x::xs) (y::ys) = x*y + dot xs ys := rfl
theorem dot_two (x1 x2 y1 y2 : Int) : dot [x1,x2] [y1,y2] = x1*y1 + x2*y2 := by
  rw [dot_cons, dot_cons, dot_nil_left, Int.add_zero]
theorem dot_example : dot [1,2,3] [4,5,6] = 32 := by decide

theorem normSq_nil : normSq [] = 0 := rfl
theorem normSq_cons (x : Int) (xs : List Int) : normSq (x::xs) = x*x + normSq xs := rfl
theorem normSq_two (x y : Int) : normSq [x,y] = x*x + y*y := by
  rw [normSq_cons, normSq_cons, normSq_nil, Int.add_zero]
theorem normSq_example : normSq [1,2,3] = 14 := by decide

theorem row_nil_left (a b : Int) (ys : List Int) : row a b [] ys = 0 := rfl
theorem row_nil_right (a b : Int) (xs : List Int) : row a b xs [] = 0 := by
  cases xs with
  | nil => rfl
  | cons x xs => rfl
theorem row_cons (a b x y : Int) (xs ys : List Int) : row a b (x::xs) (y::ys) = (a*y-b*x)*(a*y-b*x) + row a b xs ys := rfl
theorem row_example : row 1 2 [3] [4] = 4 := by decide

theorem crossSumSq_cons (a b : Int) (xs ys : List Int) : crossSumSq (a::xs) (b::ys) = row a b xs ys + crossSumSq xs ys := rfl
theorem crossSumSq_example : crossSumSq [1,2] [3,4] = 4 := by decide

theorem absVector_nil : absVector [] = [] := rfl
theorem absVector_cons (x : Int) (xs : List Int) : absVector (x::xs) = x.natAbs :: absVector xs := rfl
theorem absVector_example : absVector [1,-2,3] = [1,2,3] := rfl

theorem ones_zero : ones 0 = [] := rfl
theorem ones_succ (n : Nat) : ones (n+1) = 1 :: ones n := rfl
theorem ones_three : ones 3 = [1,1,1] := rfl

theorem norm1_nil : norm1 [] = 0 := rfl
theorem norm1_cons (x : Nat) (xs : List Nat) : norm1 (x::xs) = x + norm1 xs := rfl
theorem norm1_singleton (x : Nat) : norm1 [x] = x := by
  rw [norm1_cons, norm1_nil, Nat.add_zero]
theorem norm1_two (x y : Nat) : norm1 [x,y] = x+y := by
  rw [norm1_cons, norm1_cons, norm1_nil, Nat.add_zero]
theorem norm1_example : norm1 [1,2,3] = 6 := rfl

theorem normInf_nil : normInf [] = 0 := rfl
theorem normInf_cons (x : Nat) (xs : List Nat) : normInf (x::xs) = max x (normInf xs) := rfl
theorem normInf_example : normInf [1,7,3] = 7 := rfl

theorem vAdd_nil_left (ys : List Int) : vAdd [] ys = [] := rfl
theorem vAdd_nil_right (xs : List Int) : vAdd xs [] = [] := by
  cases xs with
  | nil => rfl
  | cons x xs => rfl
theorem vAdd_cons (x y : Int) (xs ys : List Int) : vAdd (x::xs) (y::ys) = (x+y) :: vAdd xs ys := rfl
theorem vAdd_example : vAdd [1,2] [3,4] = [4,6] := by decide

theorem vSub_nil_left (ys : List Int) : vSub [] ys = [] := rfl
theorem vSub_nil_right (xs : List Int) : vSub xs [] = [] := by
  cases xs with
  | nil => rfl
  | cons x xs => rfl
theorem vSub_cons (x y : Int) (xs ys : List Int) : vSub (x::xs) (y::ys) = (x-y) :: vSub xs ys := rfl
theorem vSub_example : vSub [5,2] [3,4] = [2,-2] := by decide

theorem vScale_nil (c : Int) : vScale c [] = [] := rfl
theorem vScale_cons (c x : Int) (xs : List Int) : vScale c (x::xs) = (c*x) :: vScale c xs := rfl
theorem vScale_example : vScale 3 [1,-2] = [3,-6] := by decide

theorem l1Diff_expand (a b : List Int) : l1Diff a b = norm1 (absVector (vSub a b)) := rfl
theorem l1Diff_nil : l1Diff [] [] = 0 := rfl
theorem l1Diff_example : l1Diff [5,2] [3,4] = 4 := by decide

theorem hybridKV_expand (L W : Nat) : hybridKV L W = 7*L+21*min L W := rfl
theorem fullKV_expand (L : Nat) : fullKV L = 28*L := rfl
theorem bitsUnif3_expand (L W : Nat) : bitsUnif3 L W = 42*L+126*min L W := rfl
theorem bitsMix42Sym_expand (L W : Nat) : bitsMix42Sym L W = 56*L+84*min L W := rfl
theorem bitsMix42K2V_expand (L W : Nat) : bitsMix42K2V L W = 42*L+84*min L W := rfl
theorem bitsMix32K2V_expand (L W : Nat) : bitsMix32K2V L W = 35*L+84*min L W := rfl
theorem bitsUnif32_expand (L W : Nat) : bitsUnif32 L W = 35*L+105*min L W := rfl

theorem hybrid_four_add (L W : Nat) : 4*hybridKV L W = fullKV L + 84*min L W := by
  rw [hybridKV, fullKV, Nat.mul_add 4 (7*L) (21*min L W), ← nmul_assoc 4 7 L, ← nmul_assoc 4 21 (min L W)]

theorem hybrid_four_add_w (L W : Nat) (h : W ≤ L) : 4*hybridKV L W = fullKV L + 84*W := by
  rw [hybrid_four_add L W, nmin_eq_right h]

theorem fullKV_at_8 : fullKV 8 = 224 := rfl
theorem hybridKV_at_8_4 : hybridKV 8 4 = 140 := rfl
theorem hybrid_savings_at_8_4 : fullKV 8 - hybridKV 8 4 = 84 := rfl
theorem bits_unif3_at_8_4 : bitsUnif3 8 4 = 840 := rfl
theorem bits_mix42sym_at_8_4 : bitsMix42Sym 8 4 = 784 := rfl
theorem bits_mix42k2v_at_8_4 : bitsMix42K2V 8 4 = 672 := rfl
theorem bits_mix32k2v_at_8_4 : bitsMix32K2V 8 4 = 616 := rfl
theorem bits_unif32_at_8_4 : bitsUnif32 8 4 = 700 := rfl
theorem mix42k2v_cheaper_at_8_4 : bitsMix42K2V 8 4 < bitsUnif3 8 4 := by decide
theorem mix32k2v_cheaper_at_8_4 : bitsMix32K2V 8 4 < bitsUnif32 8 4 := by decide

theorem k16_cost_gap (W : Nat) : 980*W = 798*W + 182*W := by
  change (798+182)*W = 798*W + 182*W
  rw [nadd_mul 798 182 W]

theorem archTotal_value : archTotal = 409659392 := rfl
theorem blockTotal_value : blockTotal = 67113216 := rfl
theorem corrected_subtotal_value : correctedSubtotal = 2288829440 := rfl
theorem final_correction : correctedSubtotal + 2048 = finalTotal := rfl
theorem final_total_value : finalTotal = 2288831488 := rfl
theorem final_minus_subtotal : finalTotal - correctedSubtotal = 2048 := rfl

theorem checkpoint_first : checkpointBytes.length = 4 := rfl
theorem checkpoint_second : checkpointNumerators.length = 4 := rfl
theorem checkpoint_third : checkpointDenominators.length = 4 := rfl
theorem checkpoint_fourth : norm1 checkpointBytes = 45056 := by decide

theorem halfStep_expand (C : Nat) : halfStep C = C+1 := rfl
theorem halfStep_positive (C : Nat) : 0 < halfStep C := by
  rw [halfStep]
  exact Nat.succ_pos C
theorem halfStep_gt_cap (C : Nat) : C < halfStep C := by
  rw [halfStep]
  exact Nat.lt_succ_self C
theorem levelCount_b1 : levelCount 1 = 2 := rfl
theorem levelCount_b2 : levelCount 2 = 4 := rfl
theorem levelCount_b3 : levelCount 3 = 8 := rfl
theorem maxLevel_b1 (C : Nat) : maxLevel 1 C = halfStep C := by
  rw [maxLevel, Nat.one_mul]
theorem maxLevel_b2 (C : Nat) : maxLevel 2 C = 3*halfStep C := by
  rw [maxLevel]
theorem zero_free_spacing_example : (2*(0+1)+1)*halfStep 7 - (2*0+1)*halfStep 7 = 2*halfStep 7 := by decide
theorem nearest_zero_distance (C : Nat) : Int.ofNat (halfStep C) - 0 = Int.ofNat (halfStep C) := by
  rw [Int.sub_eq_add_neg, Int.neg_zero, Int.add_zero]

theorem canAttend_global_true (W tq tk : Nat) (h : tk ≤ tq) : canAttend true W tq tk = true := by
  rw [canAttend, decide_eq_true h]
  rfl
theorem canAttend_example_future : canAttend true 8 3 5 = false := by decide
theorem canAttend_example_global : canAttend true 8 20 3 = true := by decide

theorem simplex_sum_two (x y : Nat) : norm1 [x,y] = x+y := norm1_two x y
theorem simplex_nonnegative_sum_example : norm1 (absVector [1,-2,3]) = 6 := rfl
theorem simplex_exact_difference_example : dot (vSub [2,1] [1,1]) [3,4] + dot [2,1] (vSub [5,6] [3,4]) = dot [2,1] [5,6] - dot [1,1] [3,4] := by decide


theorem nadd_sub_cancel (a b : Nat) : a+b-b=a := by
  induction b with
  | zero => rfl
  | succ b ih =>
      rw [Nat.add_succ, Nat.succ_sub_succ]
      exact ih

theorem min_pos (a b : Nat) (ha : 0<a) (hb : 0<b) : 0 < min a b := by
  cases Nat.le_total a b with
  | inl hle =>
      rw [Nat.min_eq_left hle]
      exact ha
  | inr hle =>
      rw [nmin_eq_right hle]
      exact hb

theorem vScale_length (c : Int) (xs : List Int) : (vScale c xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [vScale_cons, List.length_cons, List.length_cons, ih]

theorem absVector_length (xs : List Int) : (absVector xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [absVector_cons, List.length_cons, List.length_cons, ih]

theorem vAdd_length (xs ys : List Int) (h : xs.length = ys.length) : (vAdd xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons y ys => cases h
  | cons x xs ih =>
      cases ys with
      | nil => cases h
      | cons y ys =>
          rw [vAdd_cons, List.length_cons, List.length_cons]
          apply congrArg Nat.succ
          apply ih
          exact Nat.succ.inj h

theorem vSub_length (xs ys : List Int) (h : xs.length = ys.length) : (vSub xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons y ys => cases h
  | cons x xs ih =>
      cases ys with
      | nil => cases h
      | cons y ys =>
          rw [vSub_cons, List.length_cons, List.length_cons]
          apply congrArg Nat.succ
          apply ih
          exact Nat.succ.inj h

theorem nmax_le_of_le {x y d : Nat} (hx : x≤d) (hy : y≤d) : max x y ≤ d := by
  rw [Nat.max_def]
  by_cases hxy : x ≤ y
  · rw [ite_eq_left hxy]
    exact hy
  · rw [ite_eq_right hxy]
    exact hx

theorem nle_max_right (x y : Nat) : y ≤ max x y := by
  rw [Nat.max_def]
  by_cases hxy : x ≤ y
  · rw [ite_eq_left hxy]
    exact Nat.le_refl y
  · rw [ite_eq_right hxy]
    cases Nat.le_total x y with
    | inl hle => exact False.elim (hxy hle)
    | inr hle => exact hle

theorem head_le_normInf (x : Nat) (xs : List Nat) : x ≤ normInf (x::xs) := by
  rw [normInf_cons]
  rw [Nat.max_def]
  by_cases hxy : x ≤ normInf xs
  · rw [ite_eq_left hxy]
    exact Nat.le_trans hxy (Nat.le_refl (normInf xs))
  · rw [ite_eq_right hxy]
    exact Nat.le_refl x

theorem tail_normInf_le (x : Nat) (xs : List Nat) : normInf xs ≤ normInf (x::xs) := by
  rw [normInf_cons]
  exact nle_max_right x (normInf xs)

theorem full_lt_four_hybrid (L W : Nat) (hL : 0<L) (hW : 0<W) : fullKV L < 4*hybridKV L W := by
  rw [hybrid_four_add]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (by decide) (min_pos L W hL hW))

theorem hybrid_lt_full_strict (L W : Nat) (h : W<L) : hybridKV L W < fullKV L := by
  have hm : min L W = W := nmin_eq_right (Nat.le_of_lt h)
  have h21 : 21*W < 21*L := Nat.mul_lt_mul_of_pos_left h (by decide)
  have hs : 7*L + 21*W < 7*L + 21*L := Nat.add_lt_add_left h21 (7*L)
  have hp : 7*L + 21*L = 28*L := by
    rw [← nadd_mul 7 21 L]
  rw [hybridKV, fullKV, hm]
  exact hp ▸ hs

theorem hybrid_exact_gap_w (L W : Nat) (h : W≤L) : 4*hybridKV L W - fullKV L = 84*W := by
  rw [hybrid_four_add_w L W h, Nat.add_comm (fullKV L) (84*W), nadd_sub_cancel]

theorem mix42k2v_lt_unif3 (L W : Nat) (hL : 0<L) (hW : 0<W) : bitsMix42K2V L W < bitsUnif3 L W := by
  have hm : 0 < min L W := min_pos L W hL hW
  have hc : 84*min L W < 126*min L W := Nat.mul_lt_mul_of_pos_right (by decide) hm
  rw [bitsMix42K2V, bitsUnif3]
  exact Nat.add_lt_add_left hc (42*L)

theorem mix32k2v_lt_unif32 (L W : Nat) (hL : 0<L) (hW : 0<W) : bitsMix32K2V L W < bitsUnif32 L W := by
  have hm : 0 < min L W := min_pos L W hL hW
  have hc : 84*min L W < 105*min L W := Nat.mul_lt_mul_of_pos_right (by decide) hm
  rw [bitsMix32K2V, bitsUnif32]
  exact Nat.add_lt_add_left hc (35*L)

theorem k16_mixed_lt_uniform (W : Nat) (hW : 0<W) : 798*W < 980*W := by
  exact Nat.mul_lt_mul_of_pos_right (by decide) hW


theorem int_sq_nonneg (x : Int) : 0 ≤ x*x := by
  cases x with
  | ofNat n => exact Int.natCast_nonneg (n*n)
  | negSucc n => exact Int.natCast_nonneg ((n+1)*(n+1))

theorem iadd_nonneg (a b : Int) (ha : 0≤a) (hb : 0≤b) : 0 ≤ a+b := by
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n => exact Int.natCast_nonneg (m+n)
      | negSucc n => cases hb
  | negSucc m => cases ha

theorem normSq_nonneg (xs : List Int) : 0 ≤ normSq xs := by
  induction xs with
  | nil => exact Int.natCast_nonneg 0
  | cons x xs ih =>
      rw [normSq_cons]
      exact iadd_nonneg (x*x) (normSq xs) (int_sq_nonneg x) ih

theorem row_nonneg (a b : Int) (xs ys : List Int) : 0 ≤ row a b xs ys := by
  induction xs generalizing ys with
  | nil => exact Int.natCast_nonneg 0
  | cons x xs ih =>
      cases ys with
      | nil => exact Int.natCast_nonneg 0
      | cons y ys =>
          rw [row_cons]
          exact iadd_nonneg ((a*y-b*x)*(a*y-b*x)) (row a b xs ys) (int_sq_nonneg (a*y-b*x)) (ih ys)

theorem crossSumSq_nonneg (xs ys : List Int) : 0 ≤ crossSumSq xs ys := by
  induction xs generalizing ys with
  | nil => exact Int.natCast_nonneg 0
  | cons a xs ih =>
      cases ys with
      | nil => exact Int.natCast_nonneg 0
      | cons b ys =>
          rw [crossSumSq_cons]
          exact iadd_nonneg (row a b xs ys) (crossSumSq xs ys) (row_nonneg a b xs ys) (ih ys)


theorem canAttend_local_visible (W tq tk : Nat) (hle : tk ≤ tq) (hlt : tq < tk+W) : canAttend false W tq tk = true := by
  rw [canAttend, decide_eq_true hle, decide_eq_true hlt]
  rfl

theorem canAttend_local_invisible (W tq tk : Nat) (h : tk+W ≤ tq) : canAttend false W tq tk = false := by
  have hle : tk ≤ tq := Nat.le_trans (Nat.le_add_right tk W) h
  have hnlt : ¬ tq < tk+W := Nat.not_lt_of_ge h
  rw [canAttend, decide_eq_true hle, decide_eq_false hnlt]
  rfl


def aionYarnLayers : List Nat := [2, 3, 4, 9, 13, 15, 16]
def absIntVec (q : List Int) : List Int := (absVector q).map Int.ofNat
def allNonneg : List Int -> Prop | [] => True | x::xs => 0 <= x ∧ allNonneg xs
def sumInt : List Int -> Int | [] => 0 | x::xs => x + sumInt xs
def visibleLayerCount (W tq tk : Nat) : Nat := ((List.range 28).filter (fun i => canAttend (aionYarnLayers.contains i) W tq tk)).length


-- Exact inner-product algebra and norm interfaces.
theorem dot_comm (q k : List Int) : dot q k = dot k q := by
  induction q generalizing k with
  | nil =>
      cases k with
      | nil => rfl
      | cons y ys => rfl
  | cons x xs ih =>
      cases k with
      | nil => rfl
      | cons y ys =>
          rw [dot_cons, dot_cons, ih ys, Int.mul_comm x y]

theorem dot_vScale_left (c : Int) (q k : List Int) :
    dot (vScale c q) k = c * dot q k := by
  induction q generalizing k with
  | nil =>
      cases k with
      | nil => simp only [vScale, dot, Int.mul_zero]
      | cons y ys => simp only [vScale, dot, Int.mul_zero]
  | cons x xs ih =>
      cases k with
      | nil =>
          rw [vScale_cons, dot_nil_right, dot_nil_right, Int.mul_zero]
      | cons y ys =>
          rw [vScale_cons, dot_cons, dot_cons, ih ys, Int.mul_add]
          exact congrArg (fun z => z + c * dot xs ys) (Int.mul_assoc c x y)

theorem dot_vScale_right (c : Int) (q k : List Int) :
    dot q (vScale c k) = c * dot q k := by
  induction q generalizing k with
  | nil =>
      cases k with
      | nil => simp only [dot, Int.mul_zero]
      | cons y ys => simp only [dot, Int.mul_zero]
  | cons x xs ih =>
      cases k with
      | nil =>
          rw [vScale_nil, dot_nil_right, Int.mul_zero]
      | cons y ys =>
          rw [vScale_cons, dot_cons, dot_cons, ih ys, Int.mul_add]
          exact congrArg (fun z => z + c * dot xs ys) (Int.mul_left_comm x c y)

theorem normSq_vScale (c : Int) (q : List Int) : normSq (vScale c q) = c*c*normSq q := by
  induction q with
  | nil =>
      simp only [vScale, normSq, Int.mul_zero]
  | cons x xs ih =>
      rw [vScale_cons, normSq_cons, normSq_cons, ih, Int.mul_add]
      have hsq : (c*x)*(c*x) = c*c*(x*x) := by
        calc
          (c*x)*(c*x) = c*(x*(c*x)) := Int.mul_assoc c x (c*x)
          _ = c*(c*(x*x)) := congrArg (HMul.hMul c) (Int.mul_left_comm x c x)
          _ = c*c*(x*x) := (Int.mul_assoc c c (x*x)).symm
      exact congrArg (fun z => z + c*c*normSq xs) hsq

theorem dot_vAdd_left (q k dq : List Int) (h : q.length = k.length) (hdq : dq.length = q.length) :
    dot (vAdd q dq) k = dot q k + dot dq k := by
  induction q generalizing k dq with
  | nil =>
      cases k with
      | nil =>
          cases dq with
          | nil => rfl
          | cons dx dxs => cases hdq
      | cons y ys => cases h
  | cons x xs ih =>
      cases k with
      | nil => cases h
      | cons y ys =>
          cases dq with
          | nil => cases hdq
          | cons dx dxs =>
              have ht : xs.length = ys.length := Nat.succ.inj h
              have hdt : dxs.length = xs.length := Nat.succ.inj hdq
              rw [vAdd_cons, dot_cons, dot_cons, dot_cons, ih ys dxs ht hdt, Int.add_mul]
              omega

theorem dot_vAdd_right (q k dk : List Int) (h : q.length = k.length) (hdk : dk.length = k.length) :
    dot q (vAdd k dk) = dot q k + dot q dk := by
  induction q generalizing k dk with
  | nil =>
      cases k with
      | nil =>
          cases dk with
          | nil => rfl
          | cons dy dys => cases hdk
      | cons y ys => cases h
  | cons x xs ih =>
      cases k with
      | nil => cases h
      | cons y ys =>
          cases dk with
          | nil => cases hdk
          | cons dy dys =>
              have ht : xs.length = ys.length := Nat.succ.inj h
              have hdt : dys.length = ys.length := Nat.succ.inj hdk
              rw [vAdd_cons, dot_cons, dot_cons, dot_cons, ih ys dys ht hdt, Int.mul_add]
              omega

theorem dot_vSub_left (q k dq : List Int) (h : q.length = k.length) (hdq : dq.length = q.length) :
    dot (vSub q dq) k = dot q k - dot dq k := by
  induction q generalizing k dq with
  | nil =>
      cases k with
      | nil =>
          cases dq with
          | nil => rfl
          | cons dx dxs => cases hdq
      | cons y ys => cases h
  | cons x xs ih =>
      cases k with
      | nil => cases h
      | cons y ys =>
          cases dq with
          | nil => cases hdq
          | cons dx dxs =>
              have ht : xs.length = ys.length := Nat.succ.inj h
              have hdt : dxs.length = xs.length := Nat.succ.inj hdq
              rw [vSub_cons, dot_cons, dot_cons, dot_cons, ih ys dxs ht hdt, Int.sub_mul]
              omega

theorem dot_vSub_right (q k dk : List Int) (h : q.length = k.length) (hdk : dk.length = k.length) :
    dot q (vSub k dk) = dot q k - dot q dk := by
  induction q generalizing k dk with
  | nil =>
      cases k with
      | nil =>
          cases dk with
          | nil => rfl
          | cons dy dys => cases hdk
      | cons y ys => cases h
  | cons x xs ih =>
      cases k with
      | nil => cases h
      | cons y ys =>
          cases dk with
          | nil => cases hdk
          | cons dy dys =>
              have ht : xs.length = ys.length := Nat.succ.inj h
              have hdt : dys.length = ys.length := Nat.succ.inj hdk
              rw [vSub_cons, dot_cons, dot_cons, dot_cons, ih ys dys ht hdt, Int.mul_sub]
              omega

theorem row_head_algebra (a b x y : Int) :
    (a*y-b*x)*(a*y-b*x) + (a*b+a*b)*(x*y) = a*a*(y*y)+b*b*(x*x) := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.add_mul]
  simp only [Int.mul_left_comm, Int.mul_comm]
  omega

theorem row_expansion_balanced (a b : Int) (xs ys : List Int) (h : xs.length = ys.length) :
    row a b xs ys + (a*b+a*b)*dot xs ys = a*a*normSq ys + b*b*normSq xs := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil =>
          simp only [row, dot, normSq, Int.mul_zero, Int.add_zero]
      | cons y ys => cases h
  | cons x xs ih =>
      cases ys with
      | nil => cases h
      | cons y ys =>
          have ht : xs.length = ys.length := Nat.succ.inj h
          have hi := ih ys ht
          rw [row_cons, dot_cons, normSq_cons, normSq_cons]
          have hh := row_head_algebra a b x y
          simp only [Int.add_mul, Int.mul_add] at *
          omega

theorem lagrange_step (x y d c r nq nk : Int)
    (hc : d*d+c=nq*nk)
    (hr : r+(x*y+x*y)*d=x*x*nk+y*y*nq) :
    (x*y+d)*(x*y+d)+(r+c)=(x*x+nq)*(y*y+nk) := by
  simp only [Int.add_mul, Int.mul_add] at *
  simp only [Int.mul_left_comm, Int.mul_comm] at *
  omega

theorem lagrange_identity (q k : List Int) (h : q.length = k.length) :
    dot q k * dot q k + crossSumSq q k = normSq q * normSq k := by
  induction q generalizing k with
  | nil =>
      cases k with
      | nil => rfl
      | cons y ys => cases h
  | cons x xs ih =>
      cases k with
      | nil => cases h
      | cons y ys =>
          have ht : xs.length = ys.length := Nat.succ.inj h
          have hi := ih ys ht
          have hr := row_expansion_balanced x y xs ys ht
          rw [dot_cons, crossSumSq_cons, normSq_cons, normSq_cons]
          exact lagrange_step x y (dot xs ys) (crossSumSq xs ys) (row x y xs ys) (normSq xs) (normSq ys) hi hr

theorem cauchy_schwarz (q k : List Int) (h : q.length = k.length) :
    dot q k * dot q k ≤ normSq q * normSq k := by
  have hl := lagrange_identity q k h
  have hc := crossSumSq_nonneg q k
  omega


theorem holder_l1_linf (q k : List Int) (h : q.length = k.length) :
    (dot q k).natAbs ≤ norm1 (absVector q) * normInf (absVector k) := by
  induction q generalizing k with
  | nil =>
      cases k with
      | nil => exact Nat.le_refl 0
      | cons y ys => cases h
  | cons x xs ih =>
      cases k with
      | nil => cases h
      | cons y ys =>
          have ht : xs.length = ys.length := Nat.succ.inj h
          have hi := ih ys ht
          rw [dot_cons, absVector_cons, absVector_cons, norm1_cons, normInf_cons,
            nadd_mul x.natAbs (norm1 (absVector xs)) (max y.natAbs (normInf (absVector ys)))]
          have htriangle := Int.natAbs_add_le (x*y) (dot xs ys)
          have hmul : (x*y).natAbs ≤ x.natAbs*y.natAbs := Nat.le_of_eq (Int.natAbs_mul x y)
          have hfirst : (x*y + dot xs ys).natAbs ≤ x.natAbs*y.natAbs + norm1 (absVector xs)*normInf (absVector ys) :=
            Nat.le_trans htriangle (Nat.add_le_add hmul hi)
          have hyhead : y.natAbs ≤ max y.natAbs (normInf (absVector ys)) := head_le_normInf y.natAbs (absVector ys)
          have hhead : x.natAbs*y.natAbs ≤ x.natAbs*max y.natAbs (normInf (absVector ys)) :=
            Nat.mul_le_mul_left x.natAbs hyhead
          have htaille : normInf (absVector ys) ≤ max y.natAbs (normInf (absVector ys)) :=
            tail_normInf_le y.natAbs (absVector ys)
          have htail : norm1 (absVector xs)*normInf (absVector ys) ≤
              norm1 (absVector xs)*max y.natAbs (normInf (absVector ys)) :=
            Nat.mul_le_mul_left (norm1 (absVector xs)) htaille
          exact Nat.le_trans hfirst (Nat.add_le_add hhead htail)

theorem absIntVec_length (q : List Int) : (absIntVec q).length = q.length := by
  rw [absIntVec, List.length_map, absVector_length]

theorem ones_length (n : Nat) : (ones n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [ones_succ, List.length_cons, ih]

theorem normSq_absIntVec (q : List Int) : normSq (absIntVec q) = normSq q := by
  induction q with
  | nil => rfl
  | cons x xs ih =>
      change (Int.ofNat x.natAbs * Int.ofNat x.natAbs) + normSq (absIntVec xs) = x*x + normSq xs
      rw [ih]
      exact congrArg (fun z => z + normSq xs) Int.natAbs_mul_self

theorem dot_absIntVec_ones (q : List Int) :
    dot (absIntVec q) (ones q.length) = Int.ofNat (norm1 (absVector q)) := by
  induction q with
  | nil => rfl
  | cons x xs ih =>
      change (Int.ofNat x.natAbs * 1 + dot (absIntVec xs) (ones xs.length)) = Int.ofNat (x.natAbs + norm1 (absVector xs))
      rw [Int.mul_one, ih]
      exact Int.ofNat_add_ofNat x.natAbs (norm1 (absVector xs))

theorem normSq_ones (n : Nat) : normSq (ones n) = Int.ofNat n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [ones_succ, normSq_cons, ih]
      simp only [Int.ofNat_eq_natCast]
      rw [Int.mul_one, Nat.add_comm n 1]
      exact (Int.natCast_add 1 n).symm

theorem l1_l2_cauchy (q : List Int) :
    Int.ofNat (norm1 (absVector q) * norm1 (absVector q)) ≤ Int.ofNat q.length * normSq q := by
  have hlen : (absIntVec q).length = (ones q.length).length := by
    rw [absIntVec_length, ones_length]
  have hc := cauchy_schwarz (absIntVec q) (ones q.length) hlen
  rw [dot_absIntVec_ones, normSq_absIntVec, normSq_ones, Int.mul_comm (normSq q) (Int.ofNat q.length)] at hc
  exact hc

theorem qknorm_logit_ceiling (q k : List Int) (Bq Bk : Int) (h : q.length = k.length)
    (hq : normSq q ≤ Bq) (hk : normSq k ≤ Bk) (hz : 0 ≤ Bq) :
    dot q k * dot q k ≤ Bq * Bk := by
  have hc := cauchy_schwarz q k h
  have hbk : 0 ≤ Bk := Int.le_trans (normSq_nonneg k) hk
  have hnq : 0 ≤ normSq q := normSq_nonneg q
  have hnprod : normSq q * normSq k ≤ Bq * Bk := Int.mul_le_mul hq hk (normSq_nonneg k) hz
  exact Int.le_trans hc hnprod


theorem outlier_scale_cancel_monomial (M d nq nk : Int) :
    (M*d)*(M*d)*(nq*nk) = d*d*((M*M*nq)*nk) := by
  simp only [Int.mul_left_comm, Int.mul_comm]

theorem outlier_scale_cancellation (M : Int) (q k : List Int) :
    dot (vScale M q) k * dot (vScale M q) k * (normSq q * normSq k) =
      dot q k * dot q k * (normSq (vScale M q) * normSq k) := by
  rw [dot_vScale_left, normSq_vScale]
  exact outlier_scale_cancel_monomial M (dot q k) (normSq q) (normSq k)

theorem unnormalized_outlier_blowup (M : Int) (q k : List Int) :
    dot (vScale M q) k = M*dot q k ∧
      dot (vScale M q) (vScale M k) = M*M*dot q k := by
  constructor
  · exact dot_vScale_left M q k
  · rw [dot_vScale_left, dot_vScale_right, Int.mul_assoc]

theorem dot_vAdd_vAdd (q k dq dk : List Int) (h : q.length = k.length)
    (hdq : dq.length = q.length) (hdk : dk.length = k.length) :
    dot (vAdd q dq) (vAdd k dk) = dot q k + dot q dk + dot dq k + dot dq dk := by
  have hkadd : (vAdd k dk).length = k.length := vAdd_length k dk hdk.symm
  have hqkadd : q.length = (vAdd k dk).length := Eq.trans h hkadd.symm
  have hdqkadd : dq.length = (vAdd k dk).length := Eq.trans hdq hqkadd
  rw [dot_vAdd_left q (vAdd k dk) dq hqkadd hdq,
    dot_vAdd_right q k dk h hdk,
    dot_vAdd_right dq k dk (Eq.trans hdq h) hdk]
  omega

theorem dot_bilinear_error (q k dq dk : List Int) (h : q.length = k.length)
    (hdq : dq.length = q.length) (hdk : dk.length = k.length) :
    dot (vAdd q dq) (vAdd k dk) - dot q k = dot q dk + dot dq k + dot dq dk := by
  rw [dot_vAdd_vAdd q k dq dk h hdq hdk]
  omega

theorem three_squares_slack (a b c : Int) :
    3*(a*a+b*b+c*c)-(a+b+c)*(a+b+c) = (a-b)*(a-b)+(b-c)*(b-c)+(c-a)*(c-a) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub] at *
  simp only [Int.mul_comm] at *
  omega

theorem three_squares_ineq (a b c : Int) : (a+b+c)*(a+b+c) ≤ 3*(a*a+b*b+c*c) := by
  have hs := three_squares_slack a b c
  have h1 := int_sq_nonneg (a-b)
  have h2 := int_sq_nonneg (b-c)
  have h3 := int_sq_nonneg (c-a)
  omega

theorem quantized_logit_perturbation_bound (q k dq dk : List Int) (Bq Bk eq ek : Int)
    (h : q.length = k.length) (hdq : dq.length = q.length) (hdk : dk.length = k.length)
    (hq : normSq q ≤ Bq) (hk : normSq k ≤ Bk) (hdqcap : normSq dq ≤ eq) (hdkcap : normSq dk ≤ ek)
    (hBq : 0 ≤ Bq) (_hBk : 0 ≤ Bk) (heq : 0 ≤ eq) (_hek : 0 ≤ ek) :
    (dot (vAdd q dq) (vAdd k dk)-dot q k)*(dot (vAdd q dq) (vAdd k dk)-dot q k) ≤
      3*(Bq*ek+eq*Bk+eq*ek) := by
  have herr := dot_bilinear_error q k dq dk h hdq hdk
  rw [herr]
  have hqdklen : q.length = dk.length := Eq.trans h hdk.symm
  have hdqklen : dq.length = k.length := Eq.trans hdq h
  have hdqdklen : dq.length = dk.length := Eq.trans hdqklen hdk.symm
  have c1 : dot q dk * dot q dk ≤ Bq*ek := qknorm_logit_ceiling q dk Bq ek hqdklen hq hdkcap hBq
  have c2 : dot dq k * dot dq k ≤ eq*Bk := qknorm_logit_ceiling dq k eq Bk hdqklen hdqcap hk heq
  have c3 : dot dq dk * dot dq dk ≤ eq*ek := qknorm_logit_ceiling dq dk eq ek hdqdklen hdqcap hdkcap heq
  have h3 := three_squares_ineq (dot q dk) (dot dq k) (dot dq dk)
  have hsum : dot q dk * dot q dk + dot dq k * dot dq k + dot dq dk * dot dq dk ≤ Bq*ek+eq*Bk+eq*ek := by
    omega
  have hmul := Int.mul_le_mul_of_nonneg_left hsum (by omega : 0 ≤ (3:Int))
  exact Int.le_trans h3 hmul

theorem kv_only_logit_perturbation_bound (q k dk : List Int) (Bq ek : Int)
    (h : q.length = k.length) (hdk : dk.length = k.length)
    (hq : normSq q ≤ Bq) (hekcap : normSq dk ≤ ek) (hBq : 0 ≤ Bq) :
    (dot q (vAdd k dk)-dot q k)*(dot q (vAdd k dk)-dot q k) ≤ Bq*ek := by
  have hadd := dot_vAdd_right q k dk h hdk
  have herr : dot q (vAdd k dk)-dot q k = dot q dk := by
    rw [hadd]
    omega
  rw [herr]
  have hqdklen : q.length = dk.length := Eq.trans h hdk.symm
  exact qknorm_logit_ceiling q dk Bq ek hqdklen hq hekcap hBq

theorem int_sq_le_of_natAbs_le (x : Int) (d : Nat) (h : x.natAbs ≤ d) :
    x*x ≤ Int.ofNat (d*d) := by
  have hn : x.natAbs*x.natAbs ≤ d*d := Nat.mul_le_mul h h
  rw [← Int.natAbs_mul_self]
  exact Int.ofNat_le.mpr hn

theorem int_length_square_step (len d : Nat) :
    Int.ofNat (((len+1)*d)*d) = Int.ofNat (d*d)+Int.ofNat ((len*d)*d) := by
  rw [nadd_mul len 1 d, nadd_mul (len*d) (1*d) d, Nat.one_mul]
  simp only [Int.ofNat_eq_natCast]
  rw [Int.natCast_add]
  omega

theorem coord_bounded_normSq (dk : List Int) (delta : Nat)
    (h : normInf (absVector dk) ≤ delta) :
    normSq dk ≤ Int.ofNat (dk.length*delta*delta) := by
  induction dk with
  | nil =>
      change (0:Int) ≤ Int.ofNat ((0:Nat)*delta*delta)
      repeat rw [Nat.zero_mul]
      exact Int.le_refl 0
  | cons x xs ih =>
      rw [absVector_cons, normInf_cons] at h
      have hxmax : x.natAbs ≤ max x.natAbs (normInf (absVector xs)) := head_le_normInf x.natAbs (absVector xs)
      have htxs : normInf (absVector xs) ≤ max x.natAbs (normInf (absVector xs)) := tail_normInf_le x.natAbs (absVector xs)
      have hx : x.natAbs ≤ delta := Nat.le_trans hxmax h
      have ht : normInf (absVector xs) ≤ delta := Nat.le_trans htxs h
      have hsq := int_sq_le_of_natAbs_le x delta hx
      have hi := ih ht
      rw [normSq_cons, List.length_cons, int_length_square_step xs.length delta]
      exact Int.add_le_add hsq hi

theorem coord_bounded_kv_perturbation (q k dk : List Int) (Bq : Int) (delta : Nat)
    (h : q.length = k.length) (hdk : dk.length = k.length)
    (hq : normSq q ≤ Bq) (hBq : 0 ≤ Bq)
    (hdelta : normInf (absVector dk) ≤ delta) :
    (dot q (vAdd k dk)-dot q k)*(dot q (vAdd k dk)-dot q k) ≤
      Bq * Int.ofNat (dk.length*delta*delta) := by
  have hadd := dot_vAdd_right q k dk h hdk
  have herr : dot q (vAdd k dk)-dot q k = dot q dk := by
    rw [hadd]
    omega
  rw [herr]
  have hqdklen : q.length = dk.length := Eq.trans h hdk.symm
  have hcap := coord_bounded_normSq dk delta hdelta
  exact qknorm_logit_ceiling q dk Bq (Int.ofNat (dk.length*delta*delta)) hqdklen hq hcap hBq


-- Architecture accounting and exact hybrid-memory crossover facts.
theorem aionYarnLayers_length : aionYarnLayers.length = 7 := rfl
theorem aionYarnLayers_pairwise_lt : List.Pairwise (· < ·) aionYarnLayers := by decide
theorem aionYarnLayers_all_lt_28 : ∀ x ∈ aionYarnLayers, x < 28 := by
  intro x hx
  simp [aionYarnLayers] at hx
  omega
theorem aionYarnLayers_complement_count_28 :
    ((List.range 28).filter (fun i => !(aionYarnLayers.contains i))).length = 21 := rfl
theorem aionYarnLayers_partition_28 : 7+21 = 28 := rfl
theorem aionYarnLayers_four_sevens : 28 = 4*7 := rfl

theorem arch_embedding_product : 200029*2048 = 409659392 := rfl
theorem arch_corrected_subtotal_eq : 409659392+28*67113216 = 2288829440 := rfl
theorem arch_final_total_eq : 2288829440+2048 = 2288831488 := rfl

theorem hybridKV_short_zero_savings (L W : Nat) (h : L ≤ W) : hybridKV L W = fullKV L := by
  rw [hybridKV, fullKV, Nat.min_eq_left h]
  omega

theorem hybridKV_asymptotic_quarter (L W eps_den : Nat) (hw : 0 < W) (hd : 0 < eps_den)
    (h : 3*W*eps_den ≤ L) :
    4*eps_den*(4*hybridKV L W - fullKV L) ≤ 4*fullKV L := by
  have h1eps : 1 ≤ eps_den := hd
  have hscale : (3*W)*1 ≤ (3*W)*eps_den := Nat.mul_le_mul_left (3*W) h1eps
  rw [Nat.mul_one] at hscale
  have hw3 : W ≤ 3*W := by omega
  have hwl : W ≤ L := Nat.le_trans (Nat.le_trans hw3 hscale) h
  rw [hybrid_exact_gap_w L W hwl]
  have hm := Nat.mul_le_mul_left 112 h
  rw [fullKV]
  simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] at *
  omega

theorem hybridKV_checkpoint_2048 : hybridKV 2048 2048 = fullKV 2048 := rfl
theorem hybridKV_checkpoint_4096 : 8*hybridKV 4096 2048 = 5*fullKV 4096 := rfl
theorem hybridKV_checkpoint_6144 : 2*hybridKV 6144 2048 = fullKV 6144 := rfl
theorem hybridKV_checkpoint_32768 : 64*hybridKV 32768 2048 = 19*fullKV 32768 := rfl

theorem mix42sym_lt_unif3 (L W : Nat) (hL : 0 < L) (h : L < 3*W) :
    bitsMix42Sym L W < bitsUnif3 L W := by
  rw [bitsMix42Sym, bitsUnif3]
  cases Nat.le_total L W with
  | inl hlw =>
      rw [Nat.min_eq_left hlw]
      omega
  | inr hwl =>
      rw [nmin_eq_right hwl]
      omega

theorem mix42sym_eq_unif3 (W : Nat) : bitsMix42Sym (3*W) W = bitsUnif3 (3*W) W := by
  rw [bitsMix42Sym, bitsUnif3]
  have hw : W ≤ 3*W := by omega
  rw [nmin_eq_right hw]
  omega

theorem unif3_lt_mix42sym (L W : Nat) (h : 3*W < L) :
    bitsUnif3 L W < bitsMix42Sym L W := by
  rw [bitsMix42Sym, bitsUnif3]
  cases Nat.le_total L W with
  | inl hlw =>
      rw [Nat.min_eq_left hlw]
      omega
  | inr hwl =>
      rw [nmin_eq_right hwl]
      omega

theorem mix32k2v_lt_unif3 (L W : Nat) (hL : 0<L) (hW : 0<W) :
    bitsMix32K2V L W < bitsUnif3 L W := by
  have hm : 0 < min L W := min_pos L W hL hW
  have hc1 : 35*L < 42*L := Nat.mul_lt_mul_of_pos_right (by decide) hL
  have hc2 : 84*min L W < 126*min L W := Nat.mul_lt_mul_of_pos_right (by decide) hm
  rw [bitsMix32K2V, bitsUnif3]
  exact Nat.add_lt_add hc1 hc2

theorem layer_visibility_separation (W tq tk : Nat) (h : tk+W ≤ tq) :
    canAttend false W tq tk = false ∧ canAttend true W tq tk = true := by
  constructor
  · exact canAttend_local_invisible W tq tk h
  · exact canAttend_global_true W tq tk (Nat.le_trans (Nat.le_add_right tk W) h)

theorem visibleLayerCount_seven (W tq tk : Nat) (h : tk+W ≤ tq) :
    visibleLayerCount W tq tk = 7 := by
  unfold visibleLayerCount
  have hf := canAttend_local_invisible W tq tk h
  have ht := canAttend_global_true W tq tk (Nat.le_trans (Nat.le_add_right tk W) h)
  have hflag : ∀ b : Bool, canAttend b W tq tk = b := by
    intro b
    cases b
    · exact hf
    · exact ht
  simp only [hflag]
  rfl


-- Mirrored mid-rise levels are odd multiples of the half-step.
theorem mirroredLevel_factor (b C j : Nat) :
    mirroredLevel b C j =
      (2*Int.ofNat j - Int.ofNat (2^b-1)) * Int.ofNat (halfStep C) := by
  unfold mirroredLevel maxLevel
  simp only [Int.ofNat_eq_natCast]
  rw [Int.natCast_mul (2*j) (halfStep C), Int.natCast_mul 2 j, Int.natCast_mul (2^b-1) (halfStep C)]
  simp only [Int.cast_ofNat_Int]
  simp only [Int.sub_mul]

theorem pow2_even_of_positive_exponent (b : Nat) (hb : 1 ≤ b) : ∃ u, 2^b = 2*u := by
  cases b with
  | zero => cases hb
  | succ n =>
      exists 2^n
      rw [Nat.pow_succ, Nat.mul_comm]

theorem mirror_coeff_nonzero (b j : Nat) (hb : 1 ≤ b) :
    2*Int.ofNat j - Int.ofNat (2^b-1) ≠ 0 := by
  intro hz
  obtain ⟨u,hu⟩ := pow2_even_of_positive_exponent b hb
  have hpos : 1 ≤ 2^b := by
    exact Nat.one_le_pow b 2 (by decide)
  have hsub := Int.natCast_sub hpos (n := 1) (m := 2^b)
  have hui : Int.ofNat (2^b) = 2*Int.ofNat u := by
    have hc := congrArg Int.ofNat hu
    simp only [Int.ofNat_eq_natCast] at hc
    rw [Int.natCast_mul] at hc
    simp only [Int.cast_ofNat_Int] at hc
    exact hc
  simp only [Int.ofNat_eq_natCast] at *
  omega

theorem scaled_nonzero_natAbs_lower (t : Int) (h : Nat) (ht : t ≠ 0) :
    h ≤ (t*Int.ofNat h).natAbs := by
  rw [Int.natAbs_mul]
  change h ≤ t.natAbs * h
  have htpos : 0 < t.natAbs := Int.natAbs_pos.mpr ht
  have ht1 : 1 ≤ t.natAbs := htpos
  have hm := Nat.mul_le_mul_right h ht1
  rw [Nat.one_mul] at hm
  exact hm

theorem one_sub_scaled_lower (t : Int) (h : Nat) (ht : t ≠ 0) (hh : 2 ≤ h) :
    h-1 ≤ (1 - t*(↑h : Int)).natAbs := by
  have hhposNat : 0 < h := by omega
  have hh0 : 0 ≤ (↑h : Int) := Int.natCast_nonneg h
  have hcastsub : (↑(h-1) : Int) = (↑h : Int) - 1 := by
    exact Int.natCast_sub (n := 1) (m := h) (by omega)
  cases Int.lt_or_gt_of_ne ht with
  | inl htneg =>
      have htle : t ≤ -1 := by omega
      have hm := Int.mul_le_mul_of_nonneg_right htle hh0
      rw [Int.neg_one_mul] at hm
      have hznonneg : 0 ≤ 1 - t*(↑h : Int) := by omega
      have hleInt : Int.ofNat (h-1) ≤ Int.ofNat ((1 - t*(↑h : Int)).natAbs) := by
        simp only [Int.ofNat_eq_natCast]
        rw [Int.ofNat_natAbs_of_nonneg hznonneg, hcastsub]
        omega
      exact Int.ofNat_le.mp hleInt
  | inr htpos =>
      have htge : 1 ≤ t := by omega
      have hm : 1*(↑h : Int) ≤ t*(↑h : Int) := Int.mul_le_mul_of_nonneg_right htge hh0
      rw [Int.one_mul] at hm
      have hznonpos : 1 - t*(↑h : Int) ≤ 0 := by omega
      have hleInt : Int.ofNat (h-1) ≤ Int.ofNat ((1 - t*(↑h : Int)).natAbs) := by
        simp only [Int.ofNat_eq_natCast]
        rw [Int.ofNat_natAbs_of_nonpos hznonpos, hcastsub]
        omega
      exact Int.ofNat_le.mp hleInt

theorem midrise_unbounded_error (b C : Nat) (hb : 1 ≤ b) :
    let h := C+2
    let M := (2^b-1)*h
    C < M ∧ ∀ j, j < 2^b →
      (h ≤ (mirroredLevel b (C+1) j).natAbs ∧ C < h) ∧
      (C+1 ≤ (1 - mirroredLevel b (C+1) j).natAbs ∧ C < C+1) := by
  dsimp
  constructor
  · have hpos2 : 0 < 2^b := Nat.pow_pos (by decide : 0 < 2)
    obtain ⟨u,hu⟩ := pow2_even_of_positive_exponent b hb
    have huPos : 0 < u := by omega
    have hcoef : 1 ≤ 2^b-1 := by omega
    have hm := Nat.mul_le_mul_right (C+2) hcoef
    rw [Nat.one_mul] at hm
    have hstep : C < C+2 := by omega
    exact Nat.lt_of_lt_of_le hstep hm
  · intro j _hj
    have htne := mirror_coeff_nonzero b j hb
    have hrep := mirroredLevel_factor b (C+1) j
    rw [hrep]
    constructor
    · constructor
      · exact scaled_nonzero_natAbs_lower (2*Int.ofNat j - Int.ofNat (2^b-1)) (C+2) htne
      · omega
    · constructor
      · exact one_sub_scaled_lower (2*Int.ofNat j - Int.ofNat (2^b-1)) (C+2) htne (by omega)
      · omega


-- Simplex attention error decomposition and output bound.
theorem simplex_head_algebra (x xh p vv D E A B : Int) (hi : D-E=A+B) :
    (x*xh+D)-(p*vv+E) = ((x-p)*vv+A) + (x*(xh-vv)+B) := by
  simp only [Int.sub_mul, Int.mul_sub] at *
  omega

theorem simplex_dot_decomposition (ph p v vh : List Int)
    (hp : ph.length = p.length) (hv : ph.length = v.length) (hh : ph.length = vh.length) :
    dot ph vh - dot p v = dot (vSub ph p) v + dot ph (vSub vh v) := by
  induction ph generalizing p v vh with
  | nil =>
      cases p with
      | nil =>
          cases v with
          | nil =>
              cases vh with
              | nil => rfl
              | cons xh vhs => cases hh
          | cons vv vs => cases hv
      | cons pp ps => cases hp
  | cons x phs ih =>
      cases p with
      | nil => cases hp
      | cons pp ps =>
          cases v with
          | nil => cases hv
          | cons vv vs =>
              cases vh with
              | nil => cases hh
              | cons xh vhs =>
                  have hpt : phs.length = ps.length := Nat.succ.inj hp
                  have hvt : phs.length = vs.length := Nat.succ.inj hv
                  have hht : phs.length = vhs.length := Nat.succ.inj hh
                  have hi := ih ps vs vhs hpt hvt hht
                  rw [dot_cons, dot_cons, vSub_cons, vSub_cons, dot_cons, dot_cons]
                  exact simplex_head_algebra x xh pp vv (dot phs vhs) (dot ps vs)
                    (dot (vSub phs ps) vs) (dot phs (vSub vhs vs)) hi

theorem sumInt_abs_eq_of_allNonneg (ph : List Int) (hnn : allNonneg ph) :
    sumInt ph = Int.ofNat (norm1 (absVector ph)) := by
  induction ph with
  | nil => rfl
  | cons x xs ih =>
      cases hnn with
      | intro hx htail =>
          have hi := ih htail
          change x + sumInt xs = Int.ofNat (x.natAbs + norm1 (absVector xs))
          rw [hi]
          have hxabs : Int.ofNat x.natAbs = x := Int.natAbs_of_nonneg hx
          rw [← hxabs]
          exact Int.ofNat_add_ofNat x.natAbs (norm1 (absVector xs))

theorem simplex_attention_output_bound (p ph v vh : List Int) (S Vmax epsV : Nat)
    (hp : ph.length = p.length) (hv : ph.length = v.length) (hh : ph.length = vh.length)
    (hnn : allNonneg ph) (hsum : sumInt ph = Int.ofNat S)
    (hvmax : normInf (absVector v) ≤ Vmax)
    (heps : normInf (absVector (vSub vh v)) ≤ epsV) :
    (dot ph vh-dot p v).natAbs ≤ l1Diff ph p * Vmax + S*epsV := by
  have hdecomp := simplex_dot_decomposition ph p v vh hp hv hh
  rw [hdecomp]
  have hdphlen0 : (vSub ph p).length = ph.length := vSub_length ph p hp
  have hdphlen : (vSub ph p).length = v.length := Eq.trans hdphlen0 hv
  have hold1 := holder_l1_linf (vSub ph p) v hdphlen
  have hweak1 : norm1 (absVector (vSub ph p))*normInf (absVector v) ≤ l1Diff ph p * Vmax := by
    exact Nat.mul_le_mul_left (l1Diff ph p) hvmax
  have hfirst : (dot (vSub ph p) v).natAbs ≤ l1Diff ph p * Vmax := Nat.le_trans hold1 hweak1
  have hvsub_len0 : (vSub vh v).length = vh.length := by
    have hvvh : vh.length = v.length := Eq.trans hh.symm hv
    exact vSub_length vh v hvvh
  have hvsub_len : ph.length = (vSub vh v).length := Eq.trans hh hvsub_len0.symm
  have hold2 := holder_l1_linf ph (vSub vh v) hvsub_len
  have hmass := sumInt_abs_eq_of_allNonneg ph hnn
  rw [hmass] at hsum
  have hnatmass : norm1 (absVector ph) = S := Int.ofNat_inj.mp hsum
  have hweak2 : norm1 (absVector ph)*normInf (absVector (vSub vh v)) ≤ norm1 (absVector ph)*epsV :=
    Nat.mul_le_mul_left (norm1 (absVector ph)) heps
  rw [hnatmass] at hold2 hweak2
  have hsecond : (dot ph (vSub vh v)).natAbs ≤ S*epsV := Nat.le_trans hold2 hweak2
  have htriangle := Int.natAbs_add_le (dot (vSub ph p) v) (dot ph (vSub vh v))
  exact Nat.le_trans htriangle (Nat.add_le_add hfirst hsecond)

end W10
