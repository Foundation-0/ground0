abbrev D := Int.subNatNat
theorem D_pos (p:Nat) : D p 0 = Int.ofNat p := by
  unfold D Int.subNatNat
  rw [Nat.zero_sub]
  rfl
theorem D_succ_succ (p n : Nat) : D (p+1) (n+1) = D p n := by
  unfold D Int.subNatNat
  repeat rw [Nat.succ_sub_succ_eq_sub]
theorem D_add_add (p n k : Nat) : D (p+k) (n+k) = D p n := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Nat.add_succ p k, Nat.add_succ n k]
      rw [D_succ_succ]
      exact ih
theorem D_add_add_zero (a c:Nat) : D (a+c) c = D a 0 := by
  have h := D_add_add a 0 c
  rw [Nat.zero_add c] at h
  exact h
theorem D_zero_add_add (a c:Nat) : D c (a+c) = D 0 a := by
  have h := D_add_add 0 a c
  rw [Nat.zero_add c] at h
  exact h
theorem nms (k b l : Nat) : k+(b+l)=b+(k+l) := by
  rw [← Nat.add_assoc k b l, Nat.add_comm k b, Nat.add_assoc b k l]
theorem nswap (a k b l : Nat) : (a+k)+(b+l)=(a+b)+(k+l) := by
  rw [Nat.add_assoc a k (b+l), nms k b l, ← Nat.add_assoc a b (k+l)]
theorem pos_add_neg_D (a b:Nat) : Int.ofNat a + Int.negOfNat b = D a b := by
  cases b with
  | zero => exact (D_pos a).symm
  | succ b => rfl
theorem neg_add_pos_D (a b:Nat) : Int.negOfNat a + Int.ofNat b = D b a := by
  cases a with
  | zero =>
      calc Int.negOfNat 0 + Int.ofNat b = Int.ofNat (0+b) := rfl
        _ = Int.ofNat b := congrArg Int.ofNat (Nat.zero_add b)
        _ = D b 0 := (D_pos b).symm
  | succ a => rfl
theorem negOfNat_D (n:Nat) : Int.negOfNat n = D 0 n := by cases n <;> rfl
theorem neg_add_neg_D (a b:Nat) : Int.negOfNat a + Int.negOfNat b = D 0 (a+b) := by
  calc Int.negOfNat a + Int.negOfNat b = Int.negOfNat (a+b) := Int.negOfNat_add a b
    _ = D 0 (a+b) := negOfNat_D (a+b)
theorem D_pos_shift (a c:Nat) : D (a+c) c = Int.ofNat a :=
  (D_add_add_zero a c).trans (D_pos a)
theorem D_neg_shift (a c:Nat) : D c (a+c) = Int.negOfNat a :=
  (D_zero_add_add a c).trans (negOfNat_D a).symm

theorem pp (a k b l:Nat) : Int.ofNat a + Int.ofNat b = D ((a+k)+(b+l)) (k+l) := by
  symm
  calc D ((a+k)+(b+l)) (k+l)
      = D ((a+b)+(k+l)) (k+l) := by rw [nswap a k b l]
    _ = D (a+b) 0 := D_add_add_zero (a+b) (k+l)
    _ = Int.ofNat (a+b) := D_pos (a+b)
    _ = Int.ofNat a + Int.ofNat b := rfl
theorem pn (a k b l:Nat) : Int.ofNat a + Int.negOfNat b = D ((a+k)+l) (k+(b+l)) := by
  symm
  calc D ((a+k)+l) (k+(b+l))
      = D (a+(k+l)) (b+(k+l)) := by
          rw [Nat.add_assoc a k l, nms k b l]
    _ = D a b := D_add_add a b (k+l)
    _ = Int.ofNat a + Int.negOfNat b := (pos_add_neg_D a b).symm
theorem np (a k b l:Nat) : Int.negOfNat a + Int.ofNat b = D (k+(b+l)) ((a+k)+l) := by
  symm
  calc D (k+(b+l)) ((a+k)+l)
      = D (b+(k+l)) (a+(k+l)) := by
          rw [nms k b l, Nat.add_assoc a k l]
    _ = D b a := D_add_add b a (k+l)
    _ = Int.negOfNat a + Int.ofNat b := (neg_add_pos_D a b).symm
theorem nn (a k b l:Nat) : Int.negOfNat a + Int.negOfNat b = D (k+l) ((a+k)+(b+l)) := by
  symm
  calc D (k+l) ((a+k)+(b+l))
      = D (k+l) ((a+b)+(k+l)) := by rw [nswap a k b l]
    _ = D 0 (a+b) := D_zero_add_add (a+b) (k+l)
    _ = Int.negOfNat a + Int.negOfNat b := (neg_add_neg_D a b).symm

theorem D_decomp (p n : Nat) :
    (∃ a k, p = a + k ∧ n = k) ∨ (∃ b k, p = k ∧ n = b + k) := by
  induction p generalizing n with
  | zero => exact Or.inr ⟨n, 0, rfl, rfl⟩
  | succ p ih =>
      cases n with
      | zero => exact Or.inl ⟨p+1, 0, rfl, rfl⟩
      | succ n =>
          have h := ih n
          cases h with
          | inl hp =>
              obtain ⟨a,k,h1,h2⟩ := hp
              exact Or.inl ⟨a, k+1, congrArg Nat.succ h1, congrArg Nat.succ h2⟩
          | inr hn =>
              obtain ⟨b,k,h1,h2⟩ := hn
              exact Or.inr ⟨b, k+1, congrArg Nat.succ h1, congrArg Nat.succ h2⟩

theorem D_add (p n r s : Nat) : D p n + D r s = D (p+r) (n+s) := by
  have hpd := D_decomp p n
  have hrd := D_decomp r s
  cases hpd with
  | inl hp =>
      obtain ⟨a,k,hpk,hnk⟩ := hp
      cases hrd with
      | inl hr =>
          obtain ⟨b,l,hrl,hsl⟩ := hr
          rw [hpk, hnk, hrl, hsl]
          rw [D_pos_shift a k, D_pos_shift b l]
          exact pp a k b l
      | inr hr =>
          obtain ⟨b,l,hrl,hsl⟩ := hr
          rw [hpk, hnk, hrl, hsl]
          rw [D_pos_shift a k, D_neg_shift b l]
          exact pn a k b l
  | inr hp =>
      obtain ⟨a,k,hpk,hnk⟩ := hp
      cases hrd with
      | inl hr =>
          obtain ⟨b,l,hrl,hsl⟩ := hr
          rw [hpk, hnk, hrl, hsl]
          rw [D_neg_shift a k, D_pos_shift b l]
          exact np a k b l
      | inr hr =>
          obtain ⟨b,l,hrl,hsl⟩ := hr
          rw [hpk, hnk, hrl, hsl]
          rw [D_neg_shift a k, D_neg_shift b l]
          exact nn a k b l

theorem int_eq_D (x:Int) : ∃ p n:Nat, x = D p n := by
  cases x with
  | ofNat a => exact ⟨a,0,(D_pos a).symm⟩
  | negSucc a => exact ⟨0,a+1,rfl⟩

theorem int_add_comm_af (x y:Int) : x+y=y+x := by
  obtain ⟨p,n,hx⟩ := int_eq_D x
  obtain ⟨r,s,hy⟩ := int_eq_D y
  rw [hx, hy, D_add, D_add, Nat.add_comm p r, Nat.add_comm n s]

theorem int_add_assoc_af (x y z:Int) : x+y+z=x+(y+z) := by
  obtain ⟨p,n,hx⟩ := int_eq_D x
  obtain ⟨r,s,hy⟩ := int_eq_D y
  obtain ⟨u,v,hz⟩ := int_eq_D z
  rw [hx, hy, hz, D_add, D_add, D_add, D_add, Nat.add_assoc p r u, Nat.add_assoc n s v]

theorem int_zero_add_af (x:Int) : 0+x=x := by
  obtain ⟨p,n,hx⟩ := int_eq_D x
  rw [hx]
  have hz : (0:Int) = D 0 0 := rfl
  rw [hz, D_add]
  rw [Nat.zero_add p, Nat.zero_add n]

theorem int_add_zero_af (x:Int) : x+0=x := by
  rw [int_add_comm_af x 0]
  exact int_zero_add_af x

theorem D_self_zero (p:Nat) : D p p = 0 := Int.subNatNat_self p

theorem int_add_right_neg_af (x:Int) : x + (-x) = 0 := by
  cases x with
  | ofNat a =>
      calc Int.ofNat a + (-Int.ofNat a) = Int.ofNat a + Int.negOfNat a := rfl
        _ = D a a := pos_add_neg_D a a
        _ = 0 := D_self_zero a
  | negSucc a =>
      calc Int.negSucc a + (-Int.negSucc a) = Int.negOfNat (a+1) + Int.ofNat (a+1) := rfl
        _ = D (a+1) (a+1) := neg_add_pos_D (a+1) (a+1)
        _ = 0 := D_self_zero (a+1)

theorem int_add_left_neg_af (x:Int) : (-x)+x=0 := by
  rw [int_add_comm_af (-x) x]
  exact int_add_right_neg_af x


theorem D_neg (p n:Nat) : -(D p n) = D n p := by
  have hd := D_decomp p n
  cases hd with
  | inl hp =>
      obtain ⟨a,k,h1,h2⟩ := hp
      rw [h1,h2]
      rw [D_pos_shift a k]
      calc -(Int.ofNat a) = Int.negOfNat a := rfl
        _ = D 0 a := negOfNat_D a
        _ = D k (a+k) := (D_zero_add_add a k).symm
  | inr hn =>
      obtain ⟨a,k,h1,h2⟩ := hn
      rw [h1,h2]
      rw [D_neg_shift a k]
      calc -(Int.negOfNat a) = Int.ofNat a := by cases a <;> rfl
        _ = D a 0 := (D_pos a).symm
        _ = D (a+k) k := (D_add_add_zero a k).symm

theorem int_neg_add_af (x y:Int) : -(x+y)=(-x)+(-y) := by
  obtain ⟨p,n,hx⟩ := int_eq_D x
  obtain ⟨r,s,hy⟩ := int_eq_D y
  rw [hx,hy,D_add,D_neg,D_neg,D_neg,D_add]


theorem int_add_middle_swap_af (b c d:Int) : b+(c+d)=c+(b+d) := by
  rw [← int_add_assoc_af b c d, int_add_comm_af b c, int_add_assoc_af c b d]
theorem int_add_add_swap_af (a b c d:Int) : (a+b)+(c+d)=(a+c)+(b+d) := by
  rw [int_add_assoc_af a b (c+d), int_add_middle_swap_af b c d, ← int_add_assoc_af a c (b+d)]

theorem int_mul_comm_af (x y:Int) : x*y=y*x := by
  cases x with
  | ofNat a => cases y with
    | ofNat b =>
        change Int.ofNat (a*b) = Int.ofNat (b*a)
        exact congrArg Int.ofNat (Nat.mul_comm a b)
    | negSucc b =>
        change Int.negOfNat (a*(b+1)) = Int.negOfNat ((b+1)*a)
        exact congrArg Int.negOfNat (Nat.mul_comm a (b+1))
  | negSucc a => cases y with
    | ofNat b =>
        change Int.negOfNat ((a+1)*b) = Int.negOfNat (b*(a+1))
        exact congrArg Int.negOfNat (Nat.mul_comm (a+1) b)
    | negSucc b =>
        change Int.ofNat ((a+1)*(b+1)) = Int.ofNat ((b+1)*(a+1))
        exact congrArg Int.ofNat (Nat.mul_comm (a+1) (b+1))

theorem int_zero_mul_af (x:Int) : 0*x=0 := by
  rw [int_mul_comm_af 0 x]
  exact Int.mul_zero x
theorem int_one_mul_af (x:Int) : 1*x=x := Int.one_mul x
theorem int_mul_one_af (x:Int) : x*1=x := by
  rw [int_mul_comm_af x 1]
  exact int_one_mul_af x


theorem mul_ofNat_succ_af (z:Int)(n:Nat) : z*(Int.ofNat (n+1)) = z*Int.ofNat n+z := by
  cases z with
  | ofNat a =>
      exact congrArg Int.ofNat (Nat.mul_succ a n)
  | negSucc a =>
      calc Int.negSucc a * Int.ofNat (n+1)
          = Int.negOfNat ((a+1)*(n+1)) := rfl
        _ = Int.negOfNat ((a+1)*n+(a+1)) := congrArg Int.negOfNat (Nat.mul_succ (a+1) n)
        _ = Int.negOfNat ((a+1)*n) + Int.negOfNat (a+1) := (Int.negOfNat_add _ _).symm
        _ = Int.negSucc a * Int.ofNat n + Int.negSucc a := rfl

theorem mul_negOfNat_succ_af (z:Int)(n:Nat) : z*(Int.negOfNat (n+1)) = z*Int.negOfNat n+(-z) := by
  cases z with
  | ofNat a =>
      calc Int.ofNat a * Int.negOfNat (n+1)
          = Int.negOfNat (a*(n+1)) := Int.ofNat_mul_negOfNat a (n+1)
        _ = Int.negOfNat (a*n+a) := congrArg Int.negOfNat (Nat.mul_succ a n)
        _ = Int.negOfNat (a*n) + Int.negOfNat a := (Int.negOfNat_add _ _).symm
        _ = Int.ofNat a * Int.negOfNat n + (-Int.ofNat a) :=
              congrArg (fun t => t + (-Int.ofNat a)) (Int.ofNat_mul_negOfNat a n).symm
  | negSucc q =>
      calc Int.negSucc q * Int.negOfNat (n+1)
          = Int.ofNat ((q+1)*(n+1)) := Int.negSucc_mul_negOfNat q (n+1)
        _ = Int.ofNat ((q+1)*n+(q+1)) := congrArg Int.ofNat (Nat.mul_succ (q+1) n)
        _ = Int.ofNat ((q+1)*n) + Int.ofNat (q+1) := rfl
        _ = Int.negSucc q * Int.negOfNat n + (-Int.negSucc q) :=
              congrArg (fun t => t + (-Int.negSucc q)) (Int.negSucc_mul_negOfNat q n).symm

theorem right_distrib_pos_af (y z:Int) : ∀ n:Nat,
    (y+z)*Int.ofNat n = y*Int.ofNat n+z*Int.ofNat n := by
  intro n
  induction n with
  | zero =>
      change (y+z)*0 = y*0+z*0
      rw [Int.mul_zero, Int.mul_zero, Int.mul_zero, int_add_zero_af]
  | succ n ih =>
      calc (y+z)*Int.ofNat (n+1)
          = (y+z)*Int.ofNat n+(y+z) := mul_ofNat_succ_af (y+z) n
        _ = (y*Int.ofNat n+z*Int.ofNat n)+(y+z) := by rw [ih]
        _ = (y*Int.ofNat n+y)+(z*Int.ofNat n+z) := int_add_add_swap_af _ _ _ _
        _ = y*Int.ofNat (n+1)+z*Int.ofNat (n+1) := by
              rw [← mul_ofNat_succ_af y n, ← mul_ofNat_succ_af z n]

theorem right_distrib_neg_af (y z:Int) : ∀ n:Nat,
    (y+z)*Int.negOfNat n = y*Int.negOfNat n+z*Int.negOfNat n := by
  intro n
  induction n with
  | zero =>
      change (y+z)*0 = y*0+z*0
      rw [Int.mul_zero, Int.mul_zero, Int.mul_zero, int_add_zero_af]
  | succ n ih =>
      calc (y+z)*Int.negOfNat (n+1)
          = (y+z)*Int.negOfNat n+(-(y+z)) := mul_negOfNat_succ_af (y+z) n
        _ = (y*Int.negOfNat n+z*Int.negOfNat n)+((-y)+(-z)) := by
              rw [ih, int_neg_add_af y z]
        _ = (y*Int.negOfNat n+(-y))+(z*Int.negOfNat n+(-z)) := int_add_add_swap_af _ _ _ _
        _ = y*Int.negOfNat (n+1)+z*Int.negOfNat (n+1) := by
              rw [← mul_negOfNat_succ_af y n, ← mul_negOfNat_succ_af z n]


theorem int_add_mul_af (y z x:Int) : (y+z)*x = y*x+z*x := by
  cases x with
  | ofNat n => exact right_distrib_pos_af y z n
  | negSucc q => exact right_distrib_neg_af y z (q+1)

theorem int_mul_add_af (x y z:Int) : x*(y+z)=x*y+x*z := by
  calc x*(y+z) = (y+z)*x := int_mul_comm_af x (y+z)
    _ = y*x+z*x := int_add_mul_af y z x
    _ = x*y+z*x := by rw [int_mul_comm_af y x]
    _ = x*y+x*z := by rw [int_mul_comm_af z x]


theorem int_add_left_cancel_af (a b c:Int) (h:a+b=a+c) : b=c := by
  calc b = 0+b := (int_zero_add_af b).symm
    _ = ((-a)+a)+b := by rw [int_add_left_neg_af a]
    _ = (-a)+(a+b) := int_add_assoc_af (-a) a b
    _ = (-a)+(a+c) := by rw [h]
    _ = ((-a)+a)+c := (int_add_assoc_af (-a) a c).symm
    _ = 0+c := by rw [int_add_left_neg_af a]
    _ = c := int_zero_add_af c

theorem int_add_right_cancel_af (a b c:Int) (h:a+c=b+c) : a=b := by
  apply int_add_left_cancel_af c a b
  rw [int_add_comm_af c a, int_add_comm_af c b]
  exact h

theorem int_neg_mul_af (x y:Int) : (-x)*y=-(x*y) := by
  have hz : (-x)*y+x*y = 0 := by
    calc (-x)*y+x*y = ((-x)+x)*y := (int_add_mul_af (-x) x y).symm
      _ = 0*y := by rw [int_add_left_neg_af x]
      _ = 0 := int_zero_mul_af y
  have hn : (-(x*y))+x*y = 0 := int_add_left_neg_af (x*y)
  apply int_add_right_cancel_af ((-x)*y) (-(x*y)) (x*y)
  exact hz.trans hn.symm

theorem int_mul_neg_af (x y:Int) : x*(-y)=-(x*y) := by
  calc x*(-y) = (-y)*x := int_mul_comm_af x (-y)
    _ = -(y*x) := int_neg_mul_af y x
    _ = -(x*y) := by rw [int_mul_comm_af y x]


theorem int_mul_assoc_pos_af (y z:Int) : ∀ n:Nat,
    Int.ofNat n*y*z = Int.ofNat n*(y*z) := by
  intro n
  induction n with
  | zero =>
      change (0*y)*z = 0*(y*z)
      rw [int_zero_mul_af y, int_zero_mul_af z, int_zero_mul_af (y*z)]
  | succ n ih =>
      change ((Int.ofNat n)+1)*y*z = ((Int.ofNat n)+1)*(y*z)
      rw [int_add_mul_af (Int.ofNat n) 1 y]
      rw [int_add_mul_af ((Int.ofNat n)*y) (1*y) z]
      rw [ih, int_one_mul_af y]
      exact calc Int.ofNat n*(y*z)+y*z
          = Int.ofNat n*(y*z)+1*(y*z) :=
            congrArg (fun t => Int.ofNat n*(y*z)+t) (int_one_mul_af (y*z)).symm
        _ = (Int.ofNat n+1)*(y*z) := (int_add_mul_af (Int.ofNat n) 1 (y*z)).symm

theorem int_mul_assoc_af (x y z:Int) : x*y*z = x*(y*z) := by
  cases x with
  | ofNat n => exact int_mul_assoc_pos_af y z n
  | negSucc q =>
      calc (Int.negSucc q)*y*z
          = (-(Int.ofNat (q+1)))*y*z := rfl
        _ = (-((Int.ofNat (q+1))*y))*z := by rw [int_neg_mul_af]
        _ = -(((Int.ofNat (q+1))*y)*z) := int_neg_mul_af _ z
        _ = -((Int.ofNat (q+1))*(y*z)) := by rw [int_mul_assoc_pos_af y z (q+1)]
        _ = (-(Int.ofNat (q+1)))*(y*z) := (int_neg_mul_af _ (y*z)).symm
        _ = (Int.negSucc q)*(y*z) := rfl


abbrev Doc := List (Int × Int × Int)

def step (a b x h : Int) : Int := a*h+b*x

def runDoc (h : Int) : Doc → Int
  | [] => h
  | (a,b,x)::t => runDoc (step a b x h) t

def transProd : Doc → Int
  | [] => 1
  | (a,_,_)::t => transProd t * a

def cleanState (d:Doc) : Int := runDoc 0 d

def runCorpus (lam h : Int) : List Doc → Int
  | [] => h
  | d::ds => runCorpus lam (runDoc (lam*h) d) ds

def gain (l : Int) : List Doc → Int
  | [] => 1
  | d::ds => gain l ds * (transProd d * l)


theorem step_zero (a b x:Int) : step a b x 0 = b*x := by
  unfold step
  rw [Int.mul_zero, int_zero_add_af]

theorem int_mul_affine_expand (T a h b x:Int) :
    T*(a*h+b*x) = (T*a)*h+T*(b*x) := by
  rw [int_mul_add_af]
  rw [← int_mul_assoc_af T a h]

theorem runDoc_affine (h:Int) (d:Doc) : runDoc h d = transProd d*h+cleanState d := by
  induction d generalizing h with
  | nil =>
      change h = 1*h+0
      rw [int_one_mul_af, int_add_zero_af]
  | cons e t ih =>
      obtain ⟨a,b,x⟩ := e
      have hc : cleanState ((a,b,x)::t) = transProd t*(b*x)+cleanState t := by
        calc cleanState ((a,b,x)::t)
            = runDoc (step a b x 0) t := rfl
          _ = runDoc (b*x) t := by rw [step_zero]
          _ = transProd t*(b*x)+cleanState t := ih (b*x)
      calc runDoc h ((a,b,x)::t)
          = runDoc (a*h+b*x) t := rfl
        _ = transProd t*(a*h+b*x)+cleanState t := ih (a*h+b*x)
        _ = ((transProd t*a)*h+transProd t*(b*x))+cleanState t := by
              rw [int_mul_affine_expand]
        _ = (transProd t*a)*h+(transProd t*(b*x)+cleanState t) :=
              int_add_assoc_af _ _ _
        _ = transProd ((a,b,x)::t)*h+cleanState ((a,b,x)::t) := by
              rw [← hc]
              rfl

theorem step_difference (a b x h k:Int) :
    (a*h+b*x)-(a*k+b*x)=a*(h-k) := by
  change (a*h+b*x)+(-(a*k+b*x))=a*(h+(-k))
  have hneg : -(a*k+b*x)=a*(-k)+b*(-x) := by
    rw [int_neg_add_af, ← int_mul_neg_af a k, ← int_mul_neg_af b x]
  have hzero : b*x+b*(-x)=0 := by
    calc b*x+b*(-x) = b*(x+(-x)) := (int_mul_add_af b x (-x)).symm
      _ = b*0 := by rw [int_add_right_neg_af x]
      _ = 0 := Int.mul_zero b
  calc (a*h+b*x)+(-(a*k+b*x))
      = (a*h+b*x)+(a*(-k)+b*(-x)) := by rw [hneg]
    _ = a*h+(b*x+(a*(-k)+b*(-x))) := int_add_assoc_af _ _ _
    _ = a*h+(a*(-k)+(b*x+b*(-x))) :=
          congrArg (fun t => a*h+t) (int_add_middle_swap_af (b*x) (a*(-k)) (b*(-x)))
    _ = (a*h+a*(-k))+(b*x+b*(-x)) := (int_add_assoc_af _ _ _).symm
    _ = (a*h+a*(-k))+0 := by rw [hzero]
    _ = a*h+a*(-k) := int_add_zero_af _
    _ = a*(h+(-k)) := (int_mul_add_af a h (-k)).symm
theorem runDoc_difference (h k:Int) (d:Doc) :
    runDoc h d - runDoc k d = transProd d*(h-k) := by
  induction d generalizing h k with
  | nil =>
      change h-k = 1*(h-k)
      exact (int_one_mul_af (h-k)).symm
  | cons e t ih =>
      obtain ⟨a,b,x⟩ := e
      calc runDoc h ((a,b,x)::t) - runDoc k ((a,b,x)::t)
          = runDoc (a*h+b*x) t - runDoc (a*k+b*x) t := rfl
        _ = transProd t*((a*h+b*x)-(a*k+b*x)) := ih _ _
        _ = transProd t*(a*(h-k)) := by rw [step_difference]
        _ = (transProd t*a)*(h-k) := (int_mul_assoc_af _ _ _).symm
        _ = transProd ((a,b,x)::t)*(h-k) := rfl
theorem transProd_append (d e:Doc) :
    transProd (d++e) = transProd e*transProd d := by
  induction d with
  | nil =>
      change transProd e = transProd e*1
      exact (int_mul_one_af (transProd e)).symm
  | cons x t ih =>
      obtain ⟨a,b,v⟩ := x
      calc transProd (((a,b,v)::t)++e)
          = transProd (t++e)*a := rfl
        _ = (transProd e*transProd t)*a := by rw [ih]
        _ = transProd e*(transProd t*a) := int_mul_assoc_af _ _ _
        _ = transProd e*transProd ((a,b,v)::t) := rfl

theorem runDoc_append (h:Int) (d e:Doc) :
    runDoc h (d++e) = runDoc (runDoc h d) e := by
  induction d generalizing h with
  | nil => rfl
  | cons x t ih =>
      obtain ⟨a,b,v⟩ := x
      exact ih (step a b v h)

theorem cleanState_append (d e:Doc) :
    cleanState (d++e) = runDoc (cleanState d) e := by
  exact runDoc_append 0 d e

theorem gain_append (l:Int) (ds es:List Doc) :
    gain l (ds++es) = gain l es*gain l ds := by
  induction ds with
  | nil =>
      change gain l es = gain l es*1
      exact (int_mul_one_af _).symm
  | cons d t ih =>
      calc gain l ((d::t)++es)
          = gain l (t++es)*(transProd d*l) := rfl
        _ = (gain l es*gain l t)*(transProd d*l) := by rw [ih]
        _ = gain l es*(gain l t*(transProd d*l)) := int_mul_assoc_af _ _ _
        _ = gain l es*gain l (d::t) := rfl

theorem runCorpus_append (lam h:Int) (ds es:List Doc) :
    runCorpus lam h (ds++es) = runCorpus lam (runCorpus lam h ds) es := by
  induction ds generalizing h with
  | nil => rfl
  | cons d t ih => exact ih (runDoc (lam*h) d)

theorem int_mul_sub_af (a b c:Int) : a*(b-c)=a*b-a*c := by
  change a*(b+(-c))=a*b+(-(a*c))
  rw [int_mul_add_af, int_mul_neg_af]

theorem corpus_difference (l h1 h2:Int) (ds:List Doc) :
    runCorpus l h1 ds - runCorpus l h2 ds = gain l ds*(h1-h2) := by
  induction ds generalizing h1 h2 with
  | nil =>
      change h1-h2 = 1*(h1-h2)
      exact (int_one_mul_af _).symm
  | cons d t ih =>
      calc runCorpus l h1 (d::t) - runCorpus l h2 (d::t)
          = runCorpus l (runDoc (l*h1) d) t - runCorpus l (runDoc (l*h2) d) t := rfl
        _ = gain l t*(runDoc (l*h1) d - runDoc (l*h2) d) := ih _ _
        _ = gain l t*(transProd d*((l*h1)-(l*h2))) := by rw [runDoc_difference]
        _ = gain l t*(transProd d*(l*(h1-h2))) := by rw [← int_mul_sub_af l h1 h2]
        _ = gain l t*((transProd d*l)*(h1-h2)) := by rw [← int_mul_assoc_af (transProd d) l (h1-h2)]
        _ = (gain l t*(transProd d*l))*(h1-h2) := (int_mul_assoc_af _ _ _).symm
        _ = gain l (d::t)*(h1-h2) := rfl
theorem int_sub_add_swap (A B C D:Int) : (A+C)-(B+D)=(A-B)+(C-D) := by
  change (A+C)+(-(B+D))=(A+(-B))+(C+(-D))
  rw [int_neg_add_af]
  exact int_add_add_swap_af A C (-B) (-D)

theorem int_sub_mul (a b c:Int) : (a-b)*c=a*c-b*c := by
  change (a+(-b))*c=a*c+(-(b*c))
  rw [int_add_mul_af, int_neg_mul_af]

theorem runDoc_doc_difference (H:Int) (e d:Doc) :
    runDoc H e - runDoc H d =
      (transProd e-transProd d)*H+(cleanState e-cleanState d) := by
  rw [runDoc_affine H e, runDoc_affine H d]
  calc transProd e*H+cleanState e - (transProd d*H+cleanState d)
      = (transProd e*H-transProd d*H)+(cleanState e-cleanState d) :=
        int_sub_add_swap _ _ _ _
    _ = (transProd e-transProd d)*H+(cleanState e-cleanState d) := by
        rw [← int_sub_mul]

theorem first_doc_correction (l h:Int) (e d:Doc) (ds:List Doc) :
    runCorpus l h (e::ds) - runCorpus l h (d::ds) =
      gain l ds*((transProd e-transProd d)*(l*h)+(cleanState e-cleanState d)) := by
  calc runCorpus l h (e::ds) - runCorpus l h (d::ds)
      = runCorpus l (runDoc (l*h) e) ds - runCorpus l (runDoc (l*h) d) ds := rfl
    _ = gain l ds*(runDoc (l*h) e - runDoc (l*h) d) := corpus_difference _ _ _ _
    _ = gain l ds*((transProd e-transProd d)*(l*h)+(cleanState e-cleanState d)) := by
        rw [runDoc_doc_difference]

/-- Scalar recurrence through a doubling transition. -/
theorem step_two_zero (h:Int) : step 2 0 0 h = 2*h := by
  unfold step
  rw [int_zero_mul_af, int_add_zero_af]
theorem int_two_pow_succ (n:Nat) : (2:Int)^(n+1)=(2:Int)^n*2 := by
  change Int.ofNat ((2:Nat)^(n+1)) = Int.ofNat ((2:Nat)^n) * (2:Int)
  rw [Nat.pow_succ]
  rfl
theorem replicate_two (h:Int) (m:Nat) :
    runDoc h (List.replicate m ((2,0,0):(Int×Int×Int))) = (2:Int)^m*h := by
  induction m generalizing h with
  | zero =>
      change h=1*h
      exact (int_one_mul_af h).symm
  | succ m ih =>
      calc runDoc h (List.replicate (m+1) ((2,0,0):(Int×Int×Int)))
          = runDoc (step 2 0 0 h) (List.replicate m ((2,0,0):(Int×Int×Int))) := rfl
        _ = runDoc (2*h) (List.replicate m ((2,0,0):(Int×Int×Int))) := by rw [step_two_zero]
        _ = (2:Int)^m*(2*h) := ih _
        _ = ((2:Int)^m*2)*h := (int_mul_assoc_af _ _ _).symm
        _ = (2:Int)^(m+1)*h := by rw [← int_two_pow_succ]


/-- Pointwise vector state: each channel is an independent scalar corpus. -/
abbrev VD (n:Nat) := Fin n → Doc
abbrev VS (n:Nat) := Fin n → Int

def runDocVec (s:VS n) (v:VD n) : VS n := fun i => runDoc (s i) (v i)
def transProdVec (v:VD n) : VS n := fun i => transProd (v i)
def cleanStateVec (v:VD n) : VS n := fun i => cleanState (v i)
def appendVD (v w:VD n) : VD n := fun i => v i ++ w i
def resetVec : VS n := fun _ => 0

def runCorpusVec (lam:Int) (s:VS n) : List (VD n) → VS n
  | [] => s
  | d::ds => runCorpusVec lam (runDocVec (fun i => lam*s i) d) ds

theorem runDocVec_apply (s:VS n)(v:VD n)(i:Fin n) :
    runDocVec s v i = runDoc (s i) (v i) := rfl

theorem runDocVec_affine_at (s:VS n)(v:VD n)(i:Fin n) :
    runDocVec s v i = transProdVec v i*s i+cleanStateVec v i :=
  runDoc_affine (s i) (v i)

theorem runDocVec_append_at (s:VS n)(v w:VD n)(i:Fin n) :
    runDocVec s (appendVD v w) i = runDocVec (runDocVec s v) w i :=
  runDoc_append (s i) (v i) (w i)

theorem cleanStateVec_append_at (v w:VD n)(i:Fin n) :
    cleanStateVec (appendVD v w) i = runDocVec (cleanStateVec v) w i :=
  cleanState_append (v i) (w i)

theorem runCorpusVec_pointwise (lam:Int) (s:VS n) (corpus:List (VD n)) (i:Fin n) :
    runCorpusVec lam s corpus i =
      runCorpus lam (s i) (corpus.map (fun v => v i)) := by
  induction corpus generalizing s with
  | nil => rfl
  | cons d ds ih =>
      exact ih (runDocVec (fun j => lam*s j) d)


def setVS (s:VS n)(i:Fin n)(z:Int) : VS n := fun j => if j=i then z else s j

theorem setVS_same (s:VS n)(i:Fin n)(z:Int) : setVS s i z i = z := by
  unfold setVS
  rw [ite_eq_left rfl]

theorem setVS_other (s:VS n)(i j:Fin n)(z:Int) (h:j≠i) :
    setVS s i z j = s j := by
  unfold setVS
  rw [ite_eq_right h]

theorem channel_reset_cross_talk (s:VS n)(v:VD n)(i j:Fin n)(z:Int) (h:j≠i) :
    runDocVec (setVS s i z) v j = runDocVec s v j := by
  unfold runDocVec
  rw [setVS_other s i j z h]


/-- Explicit gain normal forms used in multi-hop correction terms. -/
theorem gain_singleton_explicit (l:Int)(d:Doc) :
    gain l [d] = l*transProd d := by
  change 1*(transProd d*l)=l*transProd d
  rw [int_one_mul_af, int_mul_comm_af (transProd d) l]

theorem mul4_reorder (l T2 T3:Int) :
    (T3*l)*(T2*l)=((l*l)*T3)*T2 := by
  calc (T3*l)*(T2*l)
      = (l*T3)*(l*T2) := by rw [int_mul_comm_af T3 l, int_mul_comm_af T2 l]
    _ = l*(T3*(l*T2)) := int_mul_assoc_af _ _ _
    _ = l*((T3*l)*T2) := by rw [← int_mul_assoc_af T3 l T2]
    _ = l*((l*T3)*T2) := by rw [int_mul_comm_af T3 l]
    _ = l*(l*(T3*T2)) := by rw [← int_mul_assoc_af l T3 T2]
    _ = (l*l)*(T3*T2) := (int_mul_assoc_af _ _ _).symm
    _ = ((l*l)*T3)*T2 := (int_mul_assoc_af _ _ _).symm

theorem gain_pair_explicit (l:Int)(d2 d3:Doc) :
    gain l [d2,d3] = ((l*l)*transProd d3)*transProd d2 := by
  change (1*(transProd d3*l))*(transProd d2*l)=((l*l)*transProd d3)*transProd d2
  rw [int_one_mul_af]
  exact mul4_reorder l (transProd d2) (transProd d3)


/-- Concrete two- and three-hop correction forms. -/
theorem two_hop_correction (l h:Int)(e d d2:Doc) :
    runCorpus l h [e,d2] - runCorpus l h [d,d2] =
      l*transProd d2*((transProd e-transProd d)*(l*h)+(cleanState e-cleanState d)) := by
  rw [first_doc_correction, gain_singleton_explicit]

theorem three_hop_correction (l h:Int)(e d d2 d3:Doc) :
    runCorpus l h [e,d2,d3] - runCorpus l h [d,d2,d3] =
      ((l*l)*transProd d3)*transProd d2*((transProd e-transProd d)*(l*h)+(cleanState e-cleanState d)) := by
  rw [first_doc_correction, gain_pair_explicit]


/-- Small subtraction facts and product/clean-state correction corollaries. -/
theorem int_sub_self (x:Int) : x-x=0 := by
  change x+(-x)=0
  exact int_add_right_neg_af x

theorem first_doc_correction_equal_products (l h:Int)(e d:Doc)(ds:List Doc)
    (hp:transProd e=transProd d) :
    runCorpus l h (e::ds)-runCorpus l h (d::ds)=gain l ds*(cleanState e-cleanState d) := by
  rw [first_doc_correction, hp, int_sub_self, int_zero_mul_af, int_zero_add_af]

theorem first_doc_correction_equal_clean (l h:Int)(e d:Doc)(ds:List Doc)
    (hc:cleanState e=cleanState d) :
    runCorpus l h (e::ds)-runCorpus l h (d::ds)=gain l ds*((transProd e-transProd d)*(l*h)) := by
  rw [first_doc_correction, hc, int_sub_self, int_add_zero_af]

/-- Subtracting zero on the right, proved from the axiom-free additive facts above. -/
theorem int_sub_zero_af (x:Int) : x-0=x := by
  change x+(-0)=x
  change x+0=x
  exact int_add_zero_af x

/-- At zero retention, the final document in a corpus determines the final state. -/
theorem runCorpus_zero_last (h0 : Int) (prior : List Doc) (dLast : Doc) :
    runCorpus 0 h0 (prior ++ [dLast]) = cleanState dLast := by
  rw [runCorpus_append]
  change runDoc (0 * runCorpus 0 h0 prior) dLast = runDoc 0 dLast
  rw [int_zero_mul_af]

/-- With zero retention, arbitrarily different prefixes leave no cross-talk in the readout. -/
theorem zero_cross_talk_perturbation (h0 h0' : Int) (prior prior' : List Doc) (dLast : Doc) :
    runCorpus 0 h0 (prior ++ [dLast]) - runCorpus 0 h0' (prior' ++ [dLast]) = 0 := by
  rw [runCorpus_zero_last, runCorpus_zero_last, int_sub_self]

/-- Pointwise form of terminal-document collapse at zero retention. -/
theorem runCorpusVec_zero_last (s : VS n) (prior : List (VD n)) (v : VD n) (i : Fin n) :
    runCorpusVec 0 s (prior ++ [v]) i = cleanStateVec v i := by
  induction prior generalizing s with
  | nil => change runDoc (0 * s i) (v i) = runDoc 0 (v i); rw [int_zero_mul_af]
  | cons d ds ih => exact ih (runDocVec (fun j => 0 * s j) d)

/-- Pointwise zero-retention cross-talk cancellation for independent vector channels. -/
theorem vec_zero_cross_talk (s t : VS n) (p q : List (VD n)) (v : VD n) (i : Fin n) :
    runCorpusVec 0 s (p ++ [v]) i - runCorpusVec 0 t (q ++ [v]) i = 0 := by
  rw [runCorpusVec_zero_last, runCorpusVec_zero_last, int_sub_self]

/-- A nonempty tail has zero gain when the retention coefficient is zero. -/
theorem gain_zero_nonempty (d : Doc) (ds : List Doc) : gain 0 (d :: ds) = 0 := by
  change gain 0 ds * (transProd d * 0) = 0
  rw [Int.mul_zero, Int.mul_zero]

/-- A one-cell document injecting `x` into the state. -/
def impulse (x : Int) : Doc := [(0,1,x)]

/-- A document consisting of `m` independent doubling transitions. -/
def doublingDoc (m : Nat) : Doc := List.replicate m (2,0,0)

/-- Difference between unit and zero impulse responses after `m` doublings. -/
def impulseLeakage (l : Int) (m : Nat) : Int :=
  runCorpus l 0 [impulse 1, doublingDoc m] - runCorpus l 0 [impulse 0, doublingDoc m]

theorem int_two_pow_eq_ofNat (m:Nat) : (2:Int)^m = Int.ofNat ((2:Nat)^m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [int_two_pow_succ, ih, Nat.pow_succ]
      rfl

theorem nat_two_pow_succ_exists (m:Nat) : ∃ k, (2:Nat)^m = k+1 := by
  induction m with
  | zero => exact ⟨0,rfl⟩
  | succ m ih =>
      obtain ⟨k,hk⟩ := ih
      refine ⟨k+1+k, ?_⟩
      rw [Nat.pow_succ, hk]
      calc (k+1)*2
          = (k+1)*1+(k+1) := Nat.mul_succ (k+1) 1
        _ = (k+1)+(k+1) := by rw [Nat.mul_one]
        _ = (k+1+k)+1 := Nat.add_succ (k+1) k

theorem nat_two_pow_ne_zero (m:Nat) : (2:Nat)^m ≠ 0 := by
  intro h
  obtain ⟨k,hk⟩ := nat_two_pow_succ_exists m
  rw [hk] at h
  exact Nat.noConfusion h

theorem int_two_pow_ne_zero (m:Nat) : (2:Int)^m ≠ 0 := by
  intro h
  have h0 : Int.ofNat ((2:Nat)^m) = 0 := (int_two_pow_eq_ofNat m).symm.trans h
  have hn : (2:Nat)^m = 0 := congrArg Int.toNat h0
  exact nat_two_pow_ne_zero m hn

/-- Exponential signal leakage at unit retention, contrasted with exact reset isolation. -/
theorem explosive_leakage_two_pow (m : Nat) :
    impulseLeakage 1 m = (2 : Int)^m ∧ (2 : Int)^m ≠ 0 ∧ impulseLeakage 0 m = 0 := by
  refine ⟨?_, int_two_pow_ne_zero m, zero_cross_talk_perturbation 0 0 [impulse 1] [impulse 0] (doublingDoc m)⟩
  change runDoc 1 (List.replicate m (2,0,0)) - runDoc 0 (List.replicate m (2,0,0)) = _
  rw [replicate_two, replicate_two, int_mul_one_af, Int.mul_zero]
  exact int_sub_zero_af _

/-- Concrete exponential leakage witness: twelve doublings amplify the impulse to 4096. -/
theorem concrete_leakage_witness : impulseLeakage 1 12 = 4096 ∧ impulseLeakage 0 12 = 0 := ⟨rfl, rfl⟩

/-- Inductive list permutation relation sufficient for order-independence of clean-state sums. -/
inductive ListPerm {α : Type u} : List α → List α → Prop where
  | nil : ListPerm [] []
  | cons (x : α) {xs ys} : ListPerm xs ys → ListPerm (x::xs) (x::ys)
  | swap (x y : α) (xs : List α) : ListPerm (x::y::xs) (y::x::xs)
  | trans {xs ys zs} : ListPerm xs ys → ListPerm ys zs → ListPerm xs zs

def cleanSum : List Doc → Int
  | [] => 0
  | d::ds => cleanState d + cleanSum ds

/-- Additive clean-state summaries are invariant under document permutation. -/
theorem cleanSum_perm {ds es : List Doc} (p : ListPerm ds es) : cleanSum ds = cleanSum es := by
  induction p with
  | nil => rfl
  | cons x _ ih => exact congrArg (cleanState x + ·) ih
  | swap x y xs => exact int_add_middle_swap_af _ _ _
  | trans _ _ ih jh => exact ih.trans jh

structure ScoredDoc where
  id : Nat
  score : Int
  doc : Doc

/-- Descending score order, with document id as a deterministic tie break. -/
def ranksBefore (a b : ScoredDoc) : Bool :=
  decide (b.score < a.score) || (decide (a.score = b.score) && decide (a.id < b.id))

def insertScored (a : ScoredDoc) : List ScoredDoc → List ScoredDoc
  | [] => [a]
  | b :: bs => if ranksBefore a b then a :: b :: bs else b :: insertScored a bs

def canonicalRanking : List ScoredDoc → List ScoredDoc
  | [] => []
  | x :: xs => insertScored x (canonicalRanking xs)

/-- Concatenate the top-`k` ranked candidate documents in front of `query`. -/
def replayDoc (k : Nat) (candidates : List ScoredDoc) (query : Doc) : Doc :=
  ((canonicalRanking candidates).take k).foldr (fun r tail => r.doc ++ tail) query

/-- Canonical top-k replay is exactly its clean state under zero retention. -/
theorem canonical_top_k_clean_replay (h0 : Int) (p : List Doc) (k : Nat) (candidates : List ScoredDoc) (query : Doc) :
    runCorpus 0 h0 (p ++ [replayDoc k candidates query]) = cleanState (replayDoc k candidates query) :=
  runCorpus_zero_last _ _ _

/-- Canonical top-k replay is invariant to arbitrary prefix corpora under zero retention. -/
theorem canonical_top_k_prefix_invariance (h h' : Int) (p q : List Doc) (k : Nat) (candidates : List ScoredDoc) (query : Doc) :
    runCorpus 0 h (p ++ [replayDoc k candidates query]) = runCorpus 0 h' (q ++ [replayDoc k candidates query]) :=
  (canonical_top_k_clean_replay ..).trans (canonical_top_k_clean_replay ..).symm

/-- Without reset, execution order matters even when additive clean summaries agree. -/
theorem unreset_not_perm_invariant : ∃ dA dB : Doc, runCorpus 1 0 [dA,dB] ≠ runCorpus 1 0 [dB,dA] ∧ cleanSum [dA,dB] = cleanSum [dB,dA] :=
  ⟨impulse 1, impulse 2, by decide, cleanSum_perm (.swap _ _ [])⟩

/-- Reset removes cross-document dependence before any downstream readout. -/
theorem reset_kills_cross_doc_chain (h0 : Int) (d1 d1' d2 : Doc) (readout : Int → Int) : readout (runCorpus 0 h0 [d1,d2]) = readout (runCorpus 0 h0 [d1',d2]) :=
  congrArg readout ((runCorpus_zero_last h0 [d1] d2).trans (runCorpus_zero_last h0 [d1'] d2).symm)

/-- A boundary note records the first document's clean state, then resumes the second document. -/
def bridgeNote (first second : Doc) : Doc := impulse (cleanState first) ++ second

/-- The bridge note preserves exactly the clean state of the unbroken document chain. -/
theorem bridgeNote_correct (first second : Doc) : cleanState (bridgeNote first second) = cleanState (first ++ second) := by
  unfold bridgeNote
  rw [cleanState_append, cleanState_append]
  change runDoc (0 * 0 + 1 * cleanState first) second = runDoc (cleanState first) second
  rw [int_zero_mul_af, int_one_mul_af, int_zero_add_af]

/-- Bridging preserves relevant chain information while reset still isolates arbitrary prefixes. -/
theorem summary_bridge_restores_chain (h0 : Int) (p q : List Doc) :
    let d1 : Doc := [(0,1,1),(1,1,2)]
    let d1' : Doc := [(0,1,0),(1,1,2)]
    let d2 : Doc := [(2,1,1)]
    let dBridge := bridgeNote d1 d2
    let dBridge' := bridgeNote d1' d2
    runCorpus 0 h0 (p ++ [d1 ++ d2]) ≠ runCorpus 0 h0 (q ++ [d1' ++ d2]) ∧
    runCorpus 0 h0 (p ++ [dBridge]) ≠ runCorpus 0 h0 (q ++ [dBridge']) ∧
    runCorpus 0 h0 (p ++ [dBridge]) = runCorpus 0 h0 (q ++ [dBridge]) ∧
    runCorpus 0 h0 (p ++ [dBridge']) = runCorpus 0 h0 (q ++ [dBridge']) := by
  dsimp only
  constructor
  · rw [runCorpus_zero_last h0 p ([(0,1,1),(1,1,2)] ++ [(2,1,1)]),
        runCorpus_zero_last h0 q ([(0,1,0),(1,1,2)] ++ [(2,1,1)])]
    decide
  constructor
  · rw [runCorpus_zero_last h0 p (bridgeNote [(0,1,1),(1,1,2)] [(2,1,1)]),
        runCorpus_zero_last h0 q (bridgeNote [(0,1,0),(1,1,2)] [(2,1,1)])]
    decide
  constructor
  · rw [runCorpus_zero_last h0 p (bridgeNote [(0,1,1),(1,1,2)] [(2,1,1)]),
        runCorpus_zero_last h0 q (bridgeNote [(0,1,1),(1,1,2)] [(2,1,1)])]
  · rw [runCorpus_zero_last h0 p (bridgeNote [(0,1,0),(1,1,2)] [(2,1,1)]),
        runCorpus_zero_last h0 q (bridgeNote [(0,1,0),(1,1,2)] [(2,1,1)])]
