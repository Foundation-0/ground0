import BedrockTheorems.PowerArithmetic

namespace Bedrock.Width
open CoreInit

theorem oddSide {x y p b a : Nat} (pr : Prime p) (ha : 0 < a) (hb : 0 < b)
    (adj : Adjacent x y) (hy : Odd y) (e : x*y = 2^b*p^a) :
    Adjacent (p^a) (2^b) := by
  obtain ⟨w,ew,h⟩ := distributeTwo hy b e
  have pp := Nat.lt_of_lt_of_le pr.1 (pBound (Nat.lt_trans (by decide) pr.1) ha)
  have ny : y ≠ 1 := by
    intro ey
    rw [ey,Nat.mul_one] at h
    rw [ew,h,ey] at adj
    have bigger : 2 < 2^b*p^a := by
      have hw := Nat.mul_lt_mul_of_pos_left pp (Nat.pow_pos (a := 2) (by decide) (n := b))
      rw [Nat.mul_one] at hw
      exact Nat.lt_of_le_of_lt (pBound (by decide) hb) hw
    cases adj with
    | inl f => exact Nat.not_lt_of_ge (Nat.le_of_eq f) (Nat.lt_trans (by decide : 1 < 2)
        (Nat.lt_trans bigger (Nat.lt_succ_self _)))
    | inr f => exact Nat.ne_of_lt bigger f
  have nw : ¬ p ∣ w := by
    intro pw
    have px := dvTrans pw (show w ∣ x from ⟨2^b,by rw [ew,Nat.mul_comm]⟩)
    exact ny (primeSide pr (fun py => Nat.not_le_of_gt pr.1 (adjCoprime adj px py)) a h)
  have w1 := primeSide pr nw a (show y*w = p^a by rw [Nat.mul_comm,h])
  rw [w1,Nat.one_mul] at h
  rw [ew,w1,Nat.mul_one,h] at adj
  exact adjacent_symm adj

theorem squareNeighbor {p a b : Nat} (pr : Prime p) (ha : 0 < a) (hb : 0 < b) :
    Square (2^(b+1)*p^a) ↔ Adjacent (p^a) (2^b) := by
  rw [Nat.pow_succ,Nat.mul_comm _ 2,nat_mul_assoc_af]
  apply Iff.trans (squareForm _)
  constructor
  · rintro ⟨k,ek⟩
    cases parity k with
    | inl he =>
      obtain ⟨j,rfl⟩ := he
      exact oddSide pr ha hb (.inl rfl) ⟨j,rfl⟩ ek.symm
    | inr ho => exact oddSide pr ha hb (.inr rfl) ho (by rw [Nat.mul_comm,ek])
  · intro h
    cases h with
    | inl e => exact ⟨p^a,by rw [e,Nat.mul_comm]⟩
    | inr e => exact ⟨2^b,by rw [e]⟩

theorem differenceSquare {x : Nat} (hx : 0 < x) :
    (x-1)*(x+1)+1 = x*x := by
  obtain ⟨k,e⟩ := nat_exists_eq_add_of_le (show 1 ≤ x from hx)
  rw [Nat.add_comm] at e
  rw [e,nat_add_sub_cancel_af,Nat.succ_mul]
  rfl

/-- Extending an odd exponent by two adds a positive even summand to
    each of (p^a - 1)/(p - 1) and (p^a + 1)/(p + 1). -/
theorem oddQuotients {p : Nat} (hp : 1 < p) (op : Odd p) (j : Nat) :
    ∃ u v : Nat, Odd u ∧ Odd v ∧ j+1 ≤ u ∧ j+1 ≤ v ∧
      p^(2*j+1) = (p-1)*u+1 ∧ p^(2*j+1)+1 = (p+1)*v := by
  have pos := Nat.lt_trans (by decide : 0 < 1) hp
  induction j with
  | zero =>
    refine ⟨1,1,⟨0,rfl⟩,⟨0,rfl⟩,Nat.le_refl _,Nat.le_refl _,?_,?_⟩
    · rw [Nat.mul_one,nat_sub_add_cancel_af pos]; exact powOne _
    · rw [Nat.mul_one]; exact congrArg Nat.succ (powOne _)
  | succ j ih =>
    obtain ⟨u,v,ou,ov,hu,hv,eu,ev⟩ := ih
    let z := p^(2*j+1)
    have inc : p^(2*j.succ+1) = z + (p-1)*((p+1)*z) := by
      change p^(2*j+1+2) = _
      rw [powAdd, Nat.pow_succ p 1,powOne, Nat.mul_comm z,← differenceSquare pos,
        Nat.succ_mul,nat_mul_assoc_af,Nat.add_comm]
    have aux {m w : Nat} (hm : 0 < m) (em : 2 ∣ m) (ow : Odd w) (hw : j+1 ≤ w) :
        Odd (w+m*z) ∧ j+1+1 ≤ w+m*z := by
      obtain ⟨l,el⟩ := dvMul em z
      obtain ⟨i,rfl⟩ := ow
      exact ⟨⟨i+l,by rw [el,Nat.mul_add,Nat.succ_add]⟩,
        Nat.add_le_add hw (Nat.mul_pos hm (Nat.pow_pos pos))⟩
    obtain ⟨k,ek⟩ := op
    have au := aux (Nat.zero_lt_succ p) ⟨k+1,by rw [ek];rfl⟩ ou hu
    have av := aux (show 0 < p-1 by
      have h := nat_sub_add_cancel_af pos
      exact Nat.le_of_succ_le_succ (Nat.le_trans hp (Nat.le_of_eq h.symm)))
      ⟨k,by rw [ek,nat_add_sub_cancel_af]⟩ ov hv
    refine ⟨_,_,au.1,av.1,au.2,av.2,?_,?_⟩
    · rw [inc,Nat.mul_add,Nat.add_right_comm _ _ 1,← eu]
    · rw [inc,Nat.mul_add (p+1),← ev, Nat.succ_add,
        ← nat_mul_assoc_af (p-1),Nat.mul_comm (p-1),nat_mul_assoc_af]

theorem noOddExponent {p a b : Nat} (hp : 1 < p) (op : Odd p) (ha : Odd a)
    (h : Adjacent (p^a) (2^b)) : a = 1 := by
  obtain ⟨j,rfl⟩ := ha
  obtain ⟨u,v,ou,ov,hu,hv,eu,ev⟩ := oddQuotients hp op j
  have hj : j+1 ≤ 1 := by
    cases h with
    | inl e => exact Nat.le_trans hv (noOddFactor ov b ⟨p+1,by rw [← e,ev,Nat.mul_comm]⟩)
    | inr e =>
      rw [eu] at e
      exact Nat.le_trans hu (noOddFactor ou b ⟨p-1,by rw [Nat.succ.inj e,Nat.mul_comm]⟩)
  rw [Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hj)]

theorem divisorTwo {x : Nat} (d : Nat) (h : x ∣ 2^d) : ∃ j, x = 2^j := by
  induction d generalizing x with
  | zero =>
    have he : x ≤ 1 := factorLe h (by decide)
    cases Nat.eq_zero_or_pos x with
    | inr hp => exact ⟨0,Nat.le_antisymm he hp⟩
    | inl e =>
      obtain ⟨i,hi⟩ := h
      rw [e,Nat.zero_mul] at hi
      exact False.elim (Nat.zero_ne_one hi.symm)
  | succ d ih =>
    cases parity x with
    | inr odd =>
      obtain ⟨i,rfl⟩ := odd
      exact ⟨0,Nat.le_antisymm (noOddFactor ⟨i,rfl⟩ (d+1) h) (Nat.zero_lt_succ _)⟩
    | inl even =>
      obtain ⟨k,rfl⟩ := even
      obtain ⟨w,e⟩ := h
      rw [Nat.pow_succ,Nat.mul_comm _ 2,nat_mul_assoc_af] at e
      obtain ⟨j,hj⟩ := ih ⟨w,Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) e⟩
      exact ⟨j+1,by rw [hj,Nat.pow_succ,Nat.mul_comm]⟩

theorem adjacentSquare {y b : Nat} (oy : Odd y) (hy : 1 < y)
    (h : Adjacent (y*y) (2^b)) : y = 3 := by
  have pos := Nat.lt_trans (by decide : 0 < 1) hy
  obtain ⟨k,ek⟩ := oy
  have hk : 0 < k := by
    cases Nat.eq_zero_or_pos k with
    | inr hp => exact hp
    | inl z => rw [z] at ek; exact False.elim (Nat.ne_of_gt hy ek)
  have pm : y-1 = 2*k := by rw [ek,nat_add_sub_cancel_af]
  have pm2 : 2 ≤ y-1 := by
    rw [pm]
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one 2).symm)
      (Nat.mul_le_mul_left 2 hk)
  have ds := differenceSquare pos
  cases h with
  | inl eq =>
    have a : y*y+1 = 2*(k*(y+1)+1) := by
      rw [← ds,pm,nat_mul_assoc_af,Nat.mul_succ 2]
    have od : Odd (k*(y+1)+1) := by
      refine ⟨k*(k+1),?_⟩
      have ep : y+1 = 2*(k+1) := by rw [ek];rfl
      rw [ep,← nat_mul_assoc_af,Nat.mul_comm k 2,nat_mul_assoc_af]
    have hle := noOddFactor od b ⟨2,by rw [← eq,a,Nat.mul_comm]⟩
    exact False.elim (Nat.not_le_of_gt (Nat.succ_lt_succ (Nat.mul_pos hk (Nat.zero_lt_succ y))) hle)
  | inr eq =>
    rw [← ds] at eq
    have f := Nat.succ.inj eq
    obtain ⟨i,ei⟩ := divisorTwo (x := y-1) b ⟨_,f⟩
    obtain ⟨j,ej⟩ := divisorTwo (x := y+1) b ⟨_,by rw [f,Nat.mul_comm]⟩
    have gap : y-1+2 = y+1 := congrArg Nat.succ (nat_sub_add_cancel_af pos)
    have ij : i ≤ j := by
      cases Nat.lt_or_ge j i with
      | inl lt =>
        have small := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt lt)
        rw [← ei,← ej,← gap] at small
        exact False.elim (Nat.not_le_of_gt (Nat.lt_add_of_pos_right (by decide : 0 < 2)) small)
      | inr le => exact le
    obtain ⟨t,rfl⟩ := nat_exists_eq_add_of_le ij
    rw [powAdd,← ei] at ej
    have dvd := dvDiff (Nat.dvd_mul_right (y-1) 1)
      (show (y-1) ∣ (y-1)*1+2 from by
        rw [Nat.mul_one,gap]; exact ⟨_,ej⟩)
    have small := factorLe dvd (by decide : 0 < 2)
    exact (nat_sub_add_cancel_af pos).symm.trans (congrArg Nat.succ (Nat.le_antisymm small pm2))

end Bedrock.Width

namespace Bedrock.Width
open CoreInit

theorem evenException {p a b : Nat} (hp : 1 < p) (op : Odd p) (ha : 0 < a)
    (he : 2 ∣ a) (adj : Adjacent (p^a) (2^b)) :
    b = 3 ∧ p = 3 ∧ a = 2 := by
  obtain ⟨k,rfl⟩ := he
  have hk : 0 < k := by
    cases Nat.eq_zero_or_pos k with
    | inr h => exact h
    | inl e => rw [e] at ha; exact False.elim (Nat.lt_irrefl _ ha)
  rw [nat_two_mul_af,powAdd] at adj
  have pos := Nat.lt_trans (by decide : 0 < 1) hp
  have bound := pBound pos hk
  have eq := adjacentSquare (oddPow op k) (Nat.lt_of_lt_of_le hp bound) adj
  have k1 : k = 1 := by
    cases Nat.eq_or_lt_of_le hk with
    | inl e => exact e.symm
    | inr e =>
      have bad : 2^2 ≤ p^k := Nat.le_trans (Nat.pow_le_pow_left hp 2)
        (Nat.pow_le_pow_right pos e)
      rw [eq] at bad
      exact False.elim (Nat.not_le_of_gt (by decide : 3 < 2^2) bad)
  rw [eq] at adj
  rw [k1,powOne] at eq
  refine ⟨?_,eq,by rw [k1]⟩
  cases Nat.lt_trichotomy b 3 with
  | inl h =>
    have sm := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_succ_le_succ h)
    cases adj with
    | inl e => rw [← e] at sm; exact False.elim (Nat.not_le_of_gt (by decide) sm)
    | inr e =>
      have hh := Nat.succ_le_succ sm
      rw [Nat.succ_eq_add_one (2^b),e] at hh
      exact False.elim (Nat.not_le_of_gt (by decide) hh)
  | inr h =>
    cases h with
    | inl e => exact e
    | inr h =>
      have big := Nat.pow_le_pow_right (by decide : 0 < 2) h
      cases adj with
      | inl e => rw [← e] at big; exact False.elim (Nat.not_le_of_gt (by decide) big)
      | inr e =>
        have hh := Nat.succ_le_succ big
        rw [Nat.succ_eq_add_one (2^b),e] at hh
        exact False.elim (Nat.not_le_of_gt (by decide) hh)

/-- The square obstruction concerns the proposed completion of order n+1.
    Passing the test does not construct a sign matrix. -/
theorem primePowerCriterion {t p a : Nat} (ht : 2 ≤ t) (pr : Prime p)
    (op : Odd p) (ha : 1 ≤ a) :
    Square (2^t*p^a) ↔
    (a = 1 ∧ (p+1 = 2^(t-1) ∨ 2^(t-1)+1 = p)) ∨
    (t = 4 ∧ p = 3 ∧ a = 2) := by
  cases t with
  | zero => exact False.elim (Nat.not_lt_zero _ ht)
  | succ b =>
    rw [show b.succ-1 = b from nat_add_sub_cancel_af b 1]
    apply Iff.trans (squareNeighbor pr ha (Nat.le_of_succ_le_succ ht))
    constructor
    · intro adj
      cases parity a with
      | inl he =>
        obtain ⟨e,g,f⟩ := evenException pr.1 op ha he adj
        exact .inr ⟨congrArg Nat.succ e,g,f⟩
      | inr ho =>
        have a1 := noOddExponent pr.1 op ho adj
        rw [a1,powOne] at adj
        exact .inl ⟨a1,adj⟩
    · intro h
      cases h with
      | inl g => rw [g.1,powOne]; exact g.2
      | inr g =>
        rw [Nat.succ.inj g.1,g.2.1,g.2.2]
        exact .inr rfl

theorem sporadic : 2^4*3^2 = (144 : Nat) ∧ Square 144 := ⟨rfl,17,rfl⟩
end Bedrock.Width
