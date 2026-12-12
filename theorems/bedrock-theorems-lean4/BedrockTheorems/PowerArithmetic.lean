import BedrockTheorems.Arithmetic

/-! Natural-number arithmetic for the one-column extension test.
    Divisibility is constructive throughout. -/
namespace Bedrock.Width
open CoreInit

def Square (n : Nat) := ∃ r : Nat, 2*n+1 = r*r
def Odd (n : Nat) := ∃ j : Nat, n = 2*j+1
def Adjacent (x y : Nat) := x+1 = y ∨ y+1 = x

/-- Euclid's definition of a prime element of the natural numbers. -/
def Prime (p : Nat) := 1 < p ∧ ∀ x y : Nat, p ∣ x*y → p ∣ x ∨ p ∣ y

theorem adjacent_symm {x y} (h : Adjacent x y) : Adjacent y x := h.symm

theorem powOne (a : Nat) : a^1 = a := Nat.one_mul a

theorem powAdd (a b c : Nat) : a^(b+c) = a^b*a^c := by
  induction c with
  | zero => exact (Nat.mul_one _).symm
  | succ c ih => rw [Nat.add_succ, Nat.pow_succ, ih, Nat.pow_succ a c, nat_mul_assoc_af]

theorem swap4 (a b c d : Nat) : a*b*(c*d) = a*c*(b*d) := by
  rw [nat_mul_assoc_af, ← nat_mul_assoc_af b, Nat.mul_comm b c,
    nat_mul_assoc_af c, nat_mul_assoc_af]

theorem powProd (a b d : Nat) : (a*b)^d = a^d*b^d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Nat.pow_succ, ih, Nat.pow_succ a, Nat.pow_succ b, swap4]

theorem pBound {p a : Nat} (hp : 0 < p) (ha : 0 < a) : p ≤ p^a :=
  Nat.le_trans (Nat.le_of_eq (powOne _).symm) (Nat.pow_le_pow_right hp ha)

theorem factorLe {x y : Nat} (h : x ∣ y) (hy : 0 < y) : x ≤ y := by
  obtain ⟨k,rfl⟩ := h
  cases k with
  | zero => exact False.elim (Nat.lt_irrefl _ hy)
  | succ k => exact Nat.le_add_left _ _

theorem dvMul {x y : Nat} (h : x ∣ y) (z : Nat) : x ∣ y*z := by
  obtain ⟨k,rfl⟩ := h
  exact ⟨k*z, nat_mul_assoc_af ..⟩

theorem dvTrans {x y z : Nat} (h : x ∣ y) (g : y ∣ z) : x ∣ z := by
  obtain ⟨k,rfl⟩ := g
  exact dvMul h k

theorem dvAdd {x y z : Nat} (hy : x ∣ y) (hz : x ∣ z) : x ∣ y+z := by
  obtain ⟨k,rfl⟩ := hy
  obtain ⟨l,rfl⟩ := hz
  exact ⟨k+l, (Nat.mul_add ..).symm⟩

theorem dvDiff {x y z : Nat} (hy : x ∣ y) (hs : x ∣ y+z) : x ∣ z := by
  obtain ⟨k,rfl⟩ := hy
  obtain ⟨l,e⟩ := hs
  cases Nat.le_total k l with
  | inl h =>
    obtain ⟨m,rfl⟩ := nat_exists_eq_add_of_le h
    rw [Nat.mul_add] at e
    exact ⟨m,nat_add_left_cancel_af e⟩
  | inr h =>
    have h' := Nat.le_trans (Nat.le_of_eq e) (Nat.mul_le_mul_left x h)
    exact ⟨0,Nat.eq_zero_of_le_zero (nat_le_of_add_le_add_left_af h')⟩

theorem adjCoprime {x y d : Nat} (h : Adjacent x y) (hx : d ∣ x) (hy : d ∣ y) : d ≤ 1 := by
  cases h with
  | inl e => exact factorLe (dvDiff hx (e.symm ▸ hy : d ∣ x+1)) (Nat.zero_lt_succ 0)
  | inr e => exact factorLe (dvDiff hy (e.symm ▸ hx : d ∣ y+1)) (Nat.zero_lt_succ 0)

/-- Addition of the modulus does not affect cancellability in a product. -/
def Cancel (x y : Nat) := ∀ z : Nat, x ∣ y*z → x ∣ z

theorem cancelFlip {a b : Nat} (ab : Cancel a b) (ha : 0 < a) : Cancel b a := by
  intro z h
  obtain ⟨k,e⟩ := h
  obtain ⟨l,rfl⟩ := ab k ⟨z,e.symm⟩
  refine ⟨l,Nat.eq_of_mul_eq_mul_left ha ?_⟩
  rw [e, ← nat_mul_assoc_af, Nat.mul_comm b, nat_mul_assoc_af]

theorem cancelShift {a b : Nat} (ab : Cancel a b) : Cancel a (a+b) := by
  intro z h
  rw [nat_add_mul_af] at h
  exact ab z (dvDiff (Nat.dvd_mul_right ..) h)

theorem splitFactors (x y : Nat) (hx : 0 < x) :
    ∃ g a b : Nat, x = g*a ∧ y = g*b ∧ Cancel a b := by
  suffices ∀ s u v : Nat, u+v = s → 0 < u →
      ∃ g a b : Nat, u = g*a ∧ v = g*b ∧ Cancel a b from this _ x y rfl hx
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro u v eq hu
    cases Nat.eq_zero_or_pos v with
    | inl hv =>
      exact ⟨u,1,0,(Nat.mul_one _).symm,hv,fun z _ => ⟨z,(Nat.one_mul _).symm⟩⟩
    | inr hv =>
      cases Nat.le_total u v with
      | inl h =>
        obtain ⟨t,rfl⟩ := nat_exists_eq_add_of_le h
        have lt : u+t < s := by rw [← eq]; exact Nat.lt_add_of_pos_left hu
        obtain ⟨g,a,b,ea,eb,ab⟩ := ih _ lt u t rfl hu
        exact ⟨g,a,a+b,ea,by rw [ea,eb,Nat.mul_add], cancelShift ab⟩
      | inr h =>
        obtain ⟨t,rfl⟩ := nat_exists_eq_add_of_le h
        have lt : v+t < s := by rw [← eq]; exact Nat.lt_add_of_pos_right hv
        obtain ⟨g,a,b,ea,eb,ab⟩ := ih _ lt v t rfl hv
        have ha : 0 < a := by
          cases Nat.eq_zero_or_pos a with
          | inr h => exact h
          | inl h => rw [h] at ea; exact False.elim (Nat.ne_of_gt hv ea)
        exact ⟨g,a+b,a,by rw [ea,eb,Nat.mul_add],ea,
          cancelFlip (cancelShift ab) ha⟩

theorem cancelAdjacent {u x y : Nat} (h : Adjacent x y) (hu : u ∣ x) : Cancel u y := by
  intro z hz
  have hx := dvMul hu z
  cases h with
  | inl e => rw [← e,Nat.succ_mul] at hz; exact dvDiff hx hz
  | inr e => rw [← e,Nat.succ_mul] at hx; exact dvDiff hz hx

theorem cancelPower {u y : Nat} (h : Cancel u y) (d : Nat) : Cancel (u^d) y := by
  induction d with
  | zero => exact fun z _ => ⟨z,(Nat.one_mul _).symm⟩
  | succ d ih =>
    intro z hz
    rw [Nat.pow_succ] at hz
    obtain ⟨k,rfl⟩ := ih z (dvTrans (Nat.dvd_mul_right ..) hz)
    obtain ⟨t,e⟩ := hz
    rw [← nat_mul_assoc_af, Nat.mul_comm y, nat_mul_assoc_af, nat_mul_assoc_af] at e
    cases Nat.eq_zero_or_pos (u^d) with
    | inl eq => exact ⟨0,by rw [eq,Nat.zero_mul,Nat.mul_zero]⟩
    | inr pos =>
      obtain ⟨l,rfl⟩ := h k ⟨t,Nat.eq_of_mul_eq_mul_left pos e⟩
      exact ⟨l,(nat_mul_assoc_af ..).symm⟩

theorem powerSplit {x y h d : Nat} (adj : Adjacent x y) (hh : 0 < h) (hd : 0 < d)
    (e : x*y = h^d) : ∃ u v : Nat, x = u^d ∧ y = v^d := by
  obtain ⟨u,v,b,eh,ex,hvb⟩ := splitFactors h x hh
  have ha : 0 < x*y := e.symm ▸ Nat.pow_pos hh
  have hx : 0 < x := by
    cases Nat.eq_zero_or_pos x with
    | inr hp => exact hp
    | inl eq => rw [eq,Nat.zero_mul] at ha; exact False.elim (Nat.lt_irrefl _ ha)
  have hu : 0 < u := by
    cases Nat.eq_zero_or_pos u with
    | inr hp => exact hp
    | inl eq => rw [eq,Nat.zero_mul] at eh; exact False.elim (Nat.ne_of_gt hh eh)
  have hxy : h ∣ x*y := by
    cases d with
    | zero => exact False.elim (Nat.lt_irrefl _ hd)
    | succ d => rw [e,Nat.pow_succ]; exact Nat.dvd_mul_left ..
  obtain ⟨l,el⟩ := hxy
  rw [ex,eh,nat_mul_assoc_af,nat_mul_assoc_af] at el
  have hvy := hvb y ⟨l,Nat.eq_of_mul_eq_mul_left hu el⟩
  rw [eh,powProd] at e
  have aux := cancelPower (cancelAdjacent adj (show u ∣ x from ⟨b,ex⟩)) d
  have ax := aux x ⟨v^d, by rw [Nat.mul_comm y,e]⟩
  have ay := cancelPower (cancelAdjacent (adjacent_symm adj) hvy) d y
      ⟨u^d,by rw [e,Nat.mul_comm]⟩
  have xx : x = u^d := by
    apply Nat.le_antisymm _ (factorLe ax hx)
    have lt := Nat.mul_le_mul_left x (factorLe ay (by
      cases Nat.eq_zero_or_pos y with
      | inr hp => exact hp
      | inl eq => rw [eq] at ha; exact False.elim (Nat.lt_irrefl _ ha)))
    rw [e] at lt
    have hv : 0 < v := by
      cases Nat.eq_zero_or_pos v with
      | inr hp => exact hp
      | inl eq => rw [eq] at eh; exact False.elim (Nat.ne_of_gt hh eh)
    exact nat_le_of_mul_le_mul_right_pos_af (Nat.pow_pos hv) lt
  exact ⟨u,v,xx,Nat.eq_of_mul_eq_mul_left hx (by rw [e,xx])⟩

end Bedrock.Width

namespace Bedrock.Width
open CoreInit

theorem parity (n : Nat) : 2 ∣ n ∨ Odd n := by
  induction n with
  | zero => exact .inl ⟨0,rfl⟩
  | succ n ih =>
    cases ih with
    | inl h => obtain ⟨k,rfl⟩ := h; exact .inr ⟨k,rfl⟩
    | inr h => obtain ⟨k,rfl⟩ := h; exact .inl ⟨k+1,rfl⟩

theorem oddNotEven {n : Nat} (h : Odd n) : ¬ 2 ∣ n := by
  obtain ⟨k,rfl⟩ := h
  intro he
  exact Nat.not_succ_le_self 1 (adjCoprime (.inl rfl : Adjacent (2*k) (2*k+1))
    (Nat.dvd_mul_right ..) he)

theorem oddMul {a b : Nat} (ha : Odd a) (hb : Odd b) : Odd (a*b) := by
  obtain ⟨j,rfl⟩ := ha
  obtain ⟨k,rfl⟩ := hb
  refine ⟨j*(2*k+1)+k,?_⟩
  rw [Nat.succ_mul,Nat.mul_add 2 (j*(2*k+1)),nat_mul_assoc_af,Nat.add_assoc]

theorem oddPow {p : Nat} (h : Odd p) (d : Nat) : Odd (p^d) := by
  induction d with
  | zero => exact ⟨0,rfl⟩
  | succ d ih => exact oddMul ih h

theorem noOddFactor {u : Nat} (odd : Odd u) (d : Nat) (h : u ∣ 2^d) : u ≤ 1 := by
  induction d generalizing u with
  | zero => exact factorLe h (Nat.zero_lt_succ 0)
  | succ d ih =>
    obtain ⟨j,hj⟩ := h
    have even : 2 ∣ u*j := by rw [← hj,Nat.pow_succ]; exact Nat.dvd_mul_left ..
    cases parity j with
    | inr ho => exact False.elim (oddNotEven (oddMul odd ho) even)
    | inl he =>
      obtain ⟨l,rfl⟩ := he
      rw [Nat.pow_succ,Nat.mul_comm 2 l,← nat_mul_assoc_af] at hj
      exact ih odd ⟨l,nat_mul_right_cancel_pos_af (by decide : 0 < 2) hj⟩

theorem squareForm (m : Nat) : Square (2*m) ↔ ∃ k : Nat, m = k*(k+1) := by
  have alg (k : Nat) : (2*k+1)*(2*k+1) = 2*(2*(k*(k+1)))+1 := by
    rw [Nat.succ_mul,Nat.mul_succ, Nat.mul_succ k, Nat.mul_add 2 (k*k),
      Nat.mul_add 2 (2*(k*k)),swap4 2 k 2 k, nat_mul_assoc_af 2 2,
      nat_two_mul_af (2*k), ← Nat.add_assoc _ (2*k) 1, ← Nat.add_assoc]
  constructor
  · rintro ⟨r,e⟩
    cases parity r with
    | inl he => exact False.elim (oddNotEven (show Odd (r*r) from ⟨2*m,e.symm⟩) (dvMul he r))
    | inr ho =>
      obtain ⟨k,rfl⟩ := ho
      rw [alg] at e
      exact ⟨k,Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
        (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.succ.inj e))⟩
  · rintro ⟨k,rfl⟩
    exact ⟨2*k+1,(alg k).symm⟩

theorem powGap {u v d : Nat} (hu : 0 < u) (d2 : 2 ≤ d) (e : u^d+1 = v^d) : False := by
  have uv : u < v := by
    apply Nat.lt_of_not_ge
    intro h
    have he := Nat.pow_le_pow_left h d
    rw [← e] at he
    exact Nat.not_succ_le_self _ he
  cases d with
  | zero => exact Nat.not_lt_zero _ d2
  | succ d =>
    have hd : 0 < d := Nat.le_of_succ_le_succ d2
    have hv := Nat.lt_of_le_of_lt hu uv
    have hw := Nat.add_le_add (Nat.le_refl (u^d*u)) (Nat.le_trans hv (pBound (Nat.lt_trans hu uv) hd))
    have hh := Nat.le_trans hw (Nat.add_le_add_right
      (Nat.mul_le_mul_right u (Nat.pow_le_pow_left (Nat.le_of_lt uv) d)) _)
    have ht := Nat.le_trans hh (Nat.mul_le_mul_left (v^d) uv)
    exact Nat.not_succ_le_self (u^d*u+1) (Nat.le_trans ht (Nat.le_of_eq e.symm))

theorem excludePowers {h d : Nat} (hh : 2 ≤ h) (hd : 2 ≤ d) : ¬ Square (2*h^d) := by
  intro q
  obtain ⟨k,e⟩ := (squareForm _).mp q
  have hp := Nat.lt_of_le_of_lt (Nat.zero_le 1) hh
  obtain ⟨u,v,eu,ev⟩ := powerSplit (.inl rfl) hp (Nat.le_trans (by decide : 1 ≤ 2) hd) e.symm
  have hu : 0 < u := by
    cases Nat.eq_zero_or_pos u with
    | inr h => exact h
    | inl h =>
      cases d with
      | zero => exact False.elim (Nat.not_lt_zero _ hd)
      | succ d =>
        have he := Nat.pow_pos (n := d+1) hp
        rw [e,eu,h,Nat.pow_succ,Nat.mul_zero,Nat.zero_mul] at he
        exact False.elim (Nat.lt_irrefl _ he)
  exact powGap (v := v) hu hd (by rw [← eu,ev])

/-- The even neighbour absorbs the whole power of two. -/
theorem distributeTwo {x y m : Nat} (o : Odd y) (b : Nat)
    (h : x*y = 2^b*m) : ∃ w, x = 2^b*w ∧ w*y = m := by
  obtain ⟨k,rfl⟩ := o
  have c : Cancel 2 (2*k+1) := cancelAdjacent (.inl rfl : Adjacent (2*k) (2*k+1))
    (Nat.dvd_mul_right ..)
  obtain ⟨w,e⟩ := cancelPower c b x ⟨m, by rw [Nat.mul_comm _ x,h]⟩
  rw [e,nat_mul_assoc_af] at h
  exact ⟨w,e,Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) h⟩

theorem primeSide {p u v : Nat} (pr : Prime p) (hn : ¬ p ∣ v)
    (a : Nat) (e : u*v = p^a) : v = 1 := by
  have hp : 0 < p := Nat.lt_trans (by decide) pr.1
  induction a generalizing u with
  | zero =>
    have h : v ∣ 1 := ⟨u,by rw [Nat.mul_comm]; exact e.symm⟩
    cases Nat.eq_zero_or_pos v with
    | inr h' => exact Nat.le_antisymm (factorLe h (by decide)) h'
    | inl h' => rw [h',Nat.mul_zero] at e; exact False.elim (Nat.zero_ne_one e)
  | succ a ih =>
    rw [Nat.pow_succ,Nat.mul_comm _ p] at e
    cases pr.2 u v ⟨_,e⟩ with
    | inl h =>
      obtain ⟨k,rfl⟩ := h
      rw [nat_mul_assoc_af] at e
      exact ih (Nat.eq_of_mul_eq_mul_left hp e)
    | inr h => exact False.elim (hn h)
end Bedrock.Width
