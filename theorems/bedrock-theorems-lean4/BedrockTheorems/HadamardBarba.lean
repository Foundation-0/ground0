import BedrockTheorems.Completion
import BedrockTheorems.Restriction
import BedrockTheorems.BarbaGram
import BedrockTheorems.Transpose

/-! Orthogonal powers, sharp packing and the exact integrality test.

The width is n. The proposed extension has order n+1, so its squared
Barba bound is n^n (2n+1). Every input Hadamard matrix is supplied. -/

namespace Bedrock.Width
open CoreInit

theorem removeSquare {q b r : Nat} (hq : 0 < q) (eq : q*q*b = r*r) :
    ∃ s, b = s*s := by
  obtain ⟨g,a,c,qa,rc,cancel⟩ := splitFactors q r hq
  have hg : 0 < g := by
    cases Nat.eq_zero_or_pos g with
    | inr h => exact h
    | inl h => rw [h,Nat.zero_mul] at qa; exact False.elim (Nat.ne_of_gt hq qa)
  have h := eq
  rw [qa,rc,swap4 g a g a,swap4 g c g c,nat_mul_assoc_af (g*g)] at h
  have e := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hg hg) h
  obtain ⟨s,es⟩ := cancel c ⟨a*b,by rw [← e,nat_mul_assoc_af]⟩
  have er : r = q*s := by rw [rc,es,qa,nat_mul_assoc_af]
  rw [er,swap4] at eq
  exact ⟨s,Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hq hq) eq⟩

end Bedrock.Width

namespace Bedrock.Frame
open CoreInit Width Modes

def IntegralBound (n : Nat) := ∃ z : Int, barbaSquared n = z*z

theorem integralIff {n : Nat} (even : 2 ∣ n) (pos : 0 < n) :
    IntegralBound n ↔ Square n := by
  obtain ⟨j,ej⟩ := even
  have pp : n^n = n^j*n^j := by
    have e := ej.trans (nat_two_mul_af _)
    exact (congrArg (fun k : Nat => n^k) e).trans (powAdd ..)
  unfold IntegralBound barbaSquared
  rw [pp]
  constructor
  · rintro ⟨z,e⟩
    obtain ⟨k,hk⟩ := zle_elim (magPos z)
    rw [zsub_zero] at hk
    rw [← magSq,hk] at e
    exact removeSquare (r := k) (Nat.pow_pos pos) (Int.ofNat_inj.mp e)
  · rintro ⟨k,e⟩
    exact ⟨Int.ofNat (n^j*k),by rw [e,swap4];rfl⟩

/-- Classification for the full squared determinant bound, including
the positive odd prime-power hypothesis. No design follows at 144. -/
theorem classify {t p a : Nat} (ht : 2 ≤ t) (pr : Prime p)
    (op : Odd p) (ha : 1 ≤ a) :
    IntegralBound (2^t*p^a) ↔
    (a = 1 ∧ (p+1 = 2^(t-1) ∨ 2^(t-1)+1 = p)) ∨ (t = 4 ∧ p = 3 ∧ a = 2) := by
  have e : 2 ∣ 2^t := by
    cases t with
    | zero => exact False.elim (Nat.not_lt_zero _ ht)
    | succ t => rw [Nat.pow_succ]; exact Nat.dvd_mul_left ..
  exact (integralIff (dvMul e _) (Nat.mul_pos (Nat.pow_pos (by decide))
    (Nat.pow_pos (Nat.lt_trans (by decide) pr.1)))).trans (primePowerCriterion ht pr op ha)

def Packing (n m : Nat) : Prop :=
  ∃ (A B : Type) (_ : DecidableEq A) (_ : DecidableEq B)
    (I : Index A) (J : Index B) (X : A → B → Int),
    I.xs.length = m ∧ J.xs.length = n ∧ Admissible J X

/-- Relational maximum. It includes a witness and an upper bound on every packing. -/
def Maximum (n m : Nat) := Packing n m ∧ ∀ k, Packing n k → k ≤ m

theorem excludeExtra {n m : Nat} (big : 4 < n) (four : 4 ∣ n)
    (fail : ¬ Square n) (h : Packing n m) : m ≤ n := by
  obtain ⟨A,B,da,db,I,J,X,rm,cn,hx⟩ := h
  letI : DecidableEq A := da
  letI : DecidableEq B := db
  cases Nat.lt_or_ge n m with
  | inr h => exact h
  | inl extra =>
    obtain ⟨C,dc,K,Y,len,hy⟩ := restrict I J X hx (show n+1 ≤ I.xs.length by rw [rm]; exact extra)
    letI : DecidableEq C := dc
    have eq : size K = size J+1 := by unfold size; rw [len,cn];rfl
    have hi : 4 < size J := by
      obtain ⟨k,ek⟩ := nat_exists_eq_add_of_le big
      unfold size
      rw [cn,ek]
      apply zlt_intro (k := k)
      change Int.ofNat (5+k) - Int.ofNat 5 = _
      rw [← d_pos (5+k), ← d_pos 5, zsub_eq_add_neg,d_neg,d_add,Nat.zero_add]
      exact d_pos_shift _ _
    obtain ⟨w,ew⟩ := four
    have div : size J = 4*Int.ofNat w := by unfold size; rw [cn,ew];rfl
    have sq := squareNecessary K J Y hy eq hi ⟨_,div⟩
    rw [cn] at sq
    exact False.elim (fail sq)

variable {A : Type} [DecidableEq A]

theorem hadamardPacking (I : Index A) (X : A → A → Int) (h : Hadamard I X) :
    Packing I.xs.length I.xs.length := by
  refine ⟨A,A,inferInstance,inferInstance,I,I,X,rfl,rfl,h.1,?_⟩
  intro i k ne
  rw [h.2,deltaNe ne,zmul_zero]
  exact magLe (by decide) (by decide)

theorem powerRealization (I : Index A) (X : A → A → Int) (h : Hadamard I X) (d : Nat) :
    let n := 2*I.xs.length^d
    ∃ (B : Type) (_ : DecidableEq B) (J : Index B) (Y : B → B → Int),
      J.xs.length = n ∧ Hadamard J Y ∧
      det Y J.xs J.xs * det Y J.xs J.xs = Int.ofNat (n^n) := by
  obtain ⟨B,db,J,Y,eq,hy⟩ := lift I X h d
  letI : DecidableEq B := db
  have e := orthogonalSharp (I := J) (X := Y) (n := J.xs.length) hy.2
  rw [eq] at e
  exact ⟨B,db,J,Y,eq,hy,e⟩

/-- M(2h^d) = 2h^d for any supplied Hadamard matrix of order h ≥ 2. -/
theorem hadamardPower (I : Index A) (X : A → A → Int) (h : Hadamard I X)
    (large : 2 ≤ I.xs.length) {d : Nat} (hd : 2 ≤ d) :
    Maximum (2*I.xs.length^d) (2*I.xs.length^d) := by
  have pos : 0 < I.xs.length := Nat.lt_trans (by decide) large
  have q : 2^2 ≤ I.xs.length^d :=
    Nat.le_trans (Nat.pow_le_pow_left large _) (Nat.pow_le_pow_right pos hd)
  have big := Nat.lt_of_lt_of_le (by decide : 4 < 2*2^2) (Nat.mul_le_mul_left 2 q)
  obtain ⟨k,hk⟩ := evenOrder I X h large
  have even : 2 ∣ I.xs.length^d := by
    cases d with
    | zero => exact False.elim (Nat.not_lt_zero _ hd)
    | succ d =>
      rw [Nat.pow_succ,Nat.mul_comm]
      exact dvMul ⟨k,hk⟩ _
  obtain ⟨w,ew⟩ := even
  have four : 4 ∣ 2*I.xs.length^d := ⟨w,by rw [ew,← nat_mul_assoc_af]⟩
  refine ⟨?_,fun _ => excludeExtra big four (excludePowers large hd)⟩
  obtain ⟨B,db,J,Y,e,hy⟩ := lift I X h d
  letI : DecidableEq B := db
  have pack := hadamardPacking J Y hy
  rw [e] at pack
  exact pack

theorem widthEight : Maximum 8 8 := hadamardPower binary sylvester sylvesterHadamard
  (by decide) (d := 2) (by decide)
end Bedrock.Frame
