/-
SPDX-License-Identifier: MIT
CWCSiliQuantCert: constructive kernel-checked certification of the Boolean,
signed-lift, parity-packing, incidence, and decoder calculations.
-/

namespace CWC

set_option maxRecDepth 20000

def bit : Bool → Nat
  | true => 1
  | false => 0

def boolXor : Bool → Bool → Bool
  | true, true => false
  | true, false => true
  | false, true => true
  | false, false => false

def weight : List Bool → Nat
  | [] => 0
  | b :: bs => weight bs + bit b

def hammingDist : List Bool → List Bool → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: as, b :: bs => hammingDist as bs + bit (boolXor a b)

def dotBin : List Bool → List Bool → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: as, b :: bs => dotBin as bs + bit (a && b)

def euclidSq : List Int → List Int → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | x :: xs, y :: ys =>
      let d := x - y
      euclidSq xs ys + Int.natAbs d * Int.natAbs d

def euclidNormSq : List Int → Nat
  | [] => 0
  | x :: xs => euclidNormSq xs + Int.natAbs x * Int.natAbs x

def liftSigned : List Bool → List Bool → List Int
  | [], _ => []
  | _ :: _, [] => []
  | active :: as, sign :: ss =>
      (if active then (if sign then -1 else 1) else 0) :: liftSigned as ss

def signDiffCount : List Bool → List Bool → List Bool → Nat
  | [], _, _ => 0
  | _ :: _, [], _ => 0
  | _ :: _, _ :: _, [] => 0
  | active :: as, s1 :: ss1, s2 :: ss2 =>
      signDiffCount as ss1 ss2 +
        (if active then bit (boolXor s1 s2) else 0)

theorem add_congr {a b c d : Nat} (h1 : a = b) (h2 : c = d) :
    a + c = b + d := by
  rw [h1, h2]

theorem one_add_exchange (a b : Nat) : 1 + (a + b) = a + (1 + b) :=
  Nat.add_left_comm 1 a b

theorem two_factor_front (h d : Nat) : h + 2 * (1 + d) = 2 + (h + 2 * d) := by
  calc
    h + 2 * (1 + d) = h + (2 + 2 * d) := by
      rw [Nat.mul_add]
    _ = (h + 2) + 2 * d := (Nat.add_assoc h 2 (2 * d)).symm
    _ = (2 + h) + 2 * d := by rw [Nat.add_comm h 2]
    _ = 2 + (h + 2 * d) := Nat.add_assoc 2 h (2 * d)

theorem two_weight_reorder (u v : Nat) :
    (1 + u) + (1 + v) = 2 + (u + v) := by
  calc
    (1 + u) + (1 + v) = 1 + (u + (1 + v)) := Nat.add_assoc 1 u (1 + v)
    _ = 1 + (1 + (u + v)) := by rw [Nat.add_left_comm u 1 v]
    _ = (1 + 1) + (u + v) := (Nat.add_assoc 1 1 (u + v)).symm
    _ = 2 + (u + v) := rfl


theorem addLeLeftCancel (a b c : Nat) (h : a + b ≤ a + c) : b ≤ c := by
  induction a generalizing b c with
  | zero =>
      rw [Nat.zero_add b, Nat.zero_add c] at h
      exact h
  | succ a ih =>
      rw [Nat.succ_add a b, Nat.succ_add a c] at h
      exact ih b c (Nat.le_of_succ_le_succ h)

theorem addLeRightCancel (a b c : Nat) (h : a + c ≤ b + c) : a ≤ b := by
  rw [Nat.add_comm a c, Nat.add_comm b c] at h
  exact addLeLeftCancel c a b h

theorem weightEqArithmetic (h d : Nat) (e : h + 2 * d = 12) :
    h ≥ 8 ↔ d ≤ 2 := by
  constructor
  · intro hh
    have hs : 8 + 2 * d ≤ h + 2 * d := Nat.add_le_add_right hh (2 * d)
    rw [e] at hs
    change 8 + 2 * d ≤ 8 + 4 at hs
    have hm : 2 * d ≤ 4 := addLeLeftCancel 8 (2 * d) 4 hs
    change 2 * d ≤ 2 * 2 at hm
    exact Nat.le_of_mul_le_mul_left hm (by decide)
  · intro hd
    have hm : 2 * d ≤ 2 * 2 := Nat.mul_le_mul_left 2 hd
    have hm4 : 2 * d ≤ 4 := hm
    have hs : h + 2 * d ≤ h + 4 := Nat.add_le_add_left hm4 h
    rw [e] at hs
    change 8 + 4 ≤ h + 4 at hs
    exact addLeRightCancel 8 h 4 hs

theorem binaryIdentity (u v : List Bool) (h : u.length = v.length) :
    hammingDist u v + 2 * dotBin u v = weight u + weight v := by
  induction u generalizing v with
  | nil =>
      cases v with
      | nil => rfl
      | cons b bs => cases h
  | cons a as ih =>
      cases v with
      | nil => cases h
      | cons b bs =>
          have hlen : as.length = bs.length := Nat.succ.inj h
          have ihb : hammingDist as bs + 2 * dotBin as bs = weight as + weight bs :=
            ih bs hlen
          cases a <;> cases b
          · exact ihb
          · -- false head of u, true head of v
            calc
              (hammingDist as bs + 1) + 2 * dotBin as bs
                  = (hammingDist as bs + 2 * dotBin as bs) + 1 :=
                    Nat.add_right_comm (hammingDist as bs) 1 (2 * dotBin as bs)
              _ = (weight as + weight bs) + 1 := by rw [ihb]
              _ = weight as + (weight bs + 1) :=
                    Nat.add_assoc (weight as) (weight bs) 1
          · -- true head of u, false head of v
            calc
              (hammingDist as bs + 1) + 2 * dotBin as bs
                  = (hammingDist as bs + 2 * dotBin as bs) + 1 :=
                    Nat.add_right_comm (hammingDist as bs) 1 (2 * dotBin as bs)
              _ = (weight as + weight bs) + 1 := by rw [ihb]
              _ = (weight as + 1) + weight bs :=
                    (Nat.add_right_comm (weight as) 1 (weight bs)).symm
          · -- both heads true
            calc
              hammingDist as bs + 2 * (dotBin as bs + 1)
                  = (hammingDist as bs + 2 * dotBin as bs) + 2 := by
                    rw [Nat.mul_add]
                    exact (Nat.add_assoc (hammingDist as bs) (2 * dotBin as bs) 2).symm
              _ = (weight as + weight bs) + 2 := by rw [ihb]
              _ = (weight as + 1) + (weight bs + 1) := by
                    calc
                      (weight as + weight bs) + 2
                          = ((weight as + weight bs) + 1) + 1 := rfl
                      _ = (weight as + (weight bs + 1)) + 1 := by
                            rw [Nat.add_assoc (weight as) (weight bs) 1]
                      _ = weight as + ((weight bs + 1) + 1) :=
                            Nat.add_assoc (weight as) (weight bs + 1) 1
                      _ = weight as + (1 + (weight bs + 1)) := by
                            rw [Nat.add_comm (weight bs + 1) 1]
                      _ = (weight as + 1) + (weight bs + 1) :=
                            (Nat.add_assoc (weight as) 1 (weight bs + 1)).symm

theorem weightSix {u v : List Bool} (hu : weight u = 6) (hv : weight v = 6)
    (h : u.length = v.length) :
    hammingDist u v ≥ 8 ↔ dotBin u v ≤ 2 := by
  have id := binaryIdentity u v h
  rw [hu, hv] at id
  change hammingDist u v + 2 * dotBin u v = 12 at id
  exact weightEqArithmetic (hammingDist u v) (dotBin u v) id


theorem add_const_congr {a b : Nat} (h : a = b) (c : Nat) : a + c = b + c := by
  rw [h]

theorem liftSameDist (support signs1 signs2 : List Bool)
    (h1 : support.length = signs1.length) (h2 : support.length = signs2.length) :
    euclidSq (liftSigned support signs1) (liftSigned support signs2) =
      4 * signDiffCount support signs1 signs2 := by
  induction support generalizing signs1 signs2 with
  | nil =>
      cases signs1 with
      | nil =>
          cases signs2 with
          | nil => rfl
          | cons s2 ss2 => cases h2
      | cons s1 ss1 => cases h1
  | cons active as ih =>
      cases signs1 with
      | nil => cases h1
      | cons s1 ss1 =>
          cases signs2 with
          | nil => cases h2
          | cons s2 ss2 =>
              have ht1 : as.length = ss1.length := Nat.succ.inj h1
              have ht2 : as.length = ss2.length := Nat.succ.inj h2
              have ihh := ih ss1 ss2 ht1 ht2
              cases active <;> cases s1 <;> cases s2
              · exact ihh
              · exact ihh
              · exact ihh
              · exact ihh
              · exact ihh
              · -- active, sign1 false, sign2 true
                calc
                  euclidSq (liftSigned as ss1) (liftSigned as ss2) + 4
                      = 4 * signDiffCount as ss1 ss2 + 4 := add_const_congr ihh 4
                  _ = 4 * (signDiffCount as ss1 ss2 + 1) := by
                        rw [Nat.mul_add]
              · -- active, sign1 true, sign2 false
                calc
                  euclidSq (liftSigned as ss1) (liftSigned as ss2) + 4
                      = 4 * signDiffCount as ss1 ss2 + 4 := add_const_congr ihh 4
                  _ = 4 * (signDiffCount as ss1 ss2 + 1) := by
                        rw [Nat.mul_add]
              · exact ihh


theorem liftNormWeight (support signs : List Bool)
    (h : support.length = signs.length) :
    euclidNormSq (liftSigned support signs) = weight support := by
  induction support generalizing signs with
  | nil =>
      cases signs with
      | nil => rfl
      | cons s ss => cases h
  | cons active as ih =>
      cases signs with
      | nil => cases h
      | cons s ss =>
          have ht : as.length = ss.length := Nat.succ.inj h
          have ihh := ih ss ht
          cases active <;> cases s
          · exact ihh
          · exact ihh
          · exact add_const_congr ihh 1
          · exact add_const_congr ihh 1


theorem liftCrossGeHamming (supportA supportB signsA signsB : List Bool)
    (ha : supportA.length = signsA.length) (hb : supportB.length = signsB.length)
    (hab : supportA.length = supportB.length) :
    euclidSq (liftSigned supportA signsA) (liftSigned supportB signsB) ≥
      hammingDist supportA supportB := by
  induction supportA generalizing supportB signsA signsB with
  | nil =>
      cases supportB with
      | nil =>
          cases signsA with
          | nil =>
              cases signsB with
              | nil => exact Nat.zero_le 0
              | cons sb ssb => cases hb
          | cons sa ssa => cases ha
      | cons b bs => cases hab
  | cons a as ih =>
      cases supportB with
      | nil => cases hab
      | cons b bs =>
          cases signsA with
          | nil => cases ha
          | cons sa ssa =>
              cases signsB with
              | nil => cases hb
              | cons sb ssb =>
                  have hta : as.length = ssa.length := Nat.succ.inj ha
                  have htb : bs.length = ssb.length := Nat.succ.inj hb
                  have htab : as.length = bs.length := Nat.succ.inj hab
                  have ihh := ih bs ssa ssb hta htb htab
                  cases a <;> cases b <;> cases sa <;> cases sb <;>
                    exact Nat.add_le_add ihh (by decide)


section FiniteCardinality

def removeFirst [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | y :: ys => if x = y then ys else y :: removeFirst x ys

theorem mem_cons_cases {α} {x y : α} {ys : List α} (h : x ∈ y :: ys) :
    x = y ∨ x ∈ ys := by
  cases h with
  | head => exact Or.inl rfl
  | tail z hz => exact Or.inr hz

theorem mem_append_cases {α} {x : α} {xs ys : List α} :
    x ∈ xs ++ ys → x ∈ xs ∨ x ∈ ys := by
  induction xs with
  | nil =>
      intro h
      exact Or.inr h
  | cons z zs ih =>
      intro h
      change x ∈ z :: (zs ++ ys) at h
      cases mem_cons_cases h with
      | inl hxz =>
          exact Or.inl (hxz.symm ▸ List.Mem.head zs)
      | inr hxs =>
          cases ih hxs with
          | inl hxzs => exact Or.inl (List.Mem.tail z hxzs)
          | inr hxyz => exact Or.inr hxyz

theorem mem_split {α} {x : α} :
    ∀ {xs : List α}, x ∈ xs → ∃ pre post : List α, xs = pre ++ x :: post := by
  intro xs
  induction xs with
  | nil =>
      intro hx
      cases hx
  | cons y ys ih =>
      intro hx
      cases mem_cons_cases hx with
      | inl hxy =>
          subst y
          exact ⟨[], ys, rfl⟩
      | inr hxs =>
          cases ih hxs with
          | intro pre hp =>
              cases hp with
              | intro post hsplit =>
                  exact ⟨y :: pre, post, congrArg (fun zs => y :: zs) hsplit⟩

theorem length_append_cons_clean {α} :
    ∀ (pre : List α) (x : α) (post : List α),
      (pre ++ x :: post).length = (pre ++ post).length + 1 := by
  intro pre
  induction pre with
  | nil =>
      intro x post
      rfl
  | cons y ys ih =>
      intro x post
      exact congrArg Nat.succ (ih x post)

theorem nodup_cons_inv {α} {x : α} {xs : List α} (h : (x :: xs).Nodup) :
    x ∉ xs ∧ xs.Nodup := by
  cases h with
  | cons hall htail =>
      constructor
      · intro hx
        exact hall x hx rfl
      · exact htail

theorem mem_remove_of_ne [DecidableEq α] {x y : α} {xs : List α}
    (hne : y ≠ x) (hy : y ∈ xs) : y ∈ removeFirst x xs := by
  induction xs with
  | nil => cases hy
  | cons z zs ih =>
      cases mem_cons_cases hy with
      | inl hz =>
          subst z
          unfold removeFirst
          by_cases hxy : x = y
          · exact False.elim (hne hxy.symm)
          · rw [ite_eq_right hxy]
            exact List.Mem.head _
      | inr hz =>
          unfold removeFirst
          by_cases hxz : x = z
          · rw [ite_eq_left hxz]
            exact hz
          · rw [ite_eq_right hxz]
            exact List.Mem.tail z (ih hz)

theorem length_remove_member [DecidableEq α] {x : α} {xs : List α}
    (hx : x ∈ xs) : xs.length = (removeFirst x xs).length + 1 := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
      unfold removeFirst
      by_cases hxy : x = y
      · subst y
        rw [ite_eq_left rfl]
        rfl
      · rw [ite_eq_right hxy]
        cases mem_cons_cases hx with
        | inl hxx => exact False.elim (hxy hxx)
        | inr hxs =>
            have r := ih hxs
            calc
              (y :: ys).length = ys.length + 1 := rfl
              _ = ((removeFirst x ys).length + 1) + 1 := by rw [r]
              _ = (y :: removeFirst x ys).length + 1 := rfl

theorem nodup_incl_length_le [DecidableEq α] :
    ∀ (xs enum : List α), xs.Nodup →
      (∀ z, z ∈ xs → z ∈ enum) → xs.length ≤ enum.length := by
  intro xs
  induction xs with
  | nil =>
      intro enum hn hi
      exact Nat.zero_le enum.length
  | cons x xs ih =>
      intro enum hn hi
      cases hn with
      | cons hall htail =>
          have hxenum : x ∈ enum := hi x (List.Mem.head xs)
          have inclr : ∀ z, z ∈ xs → z ∈ removeFirst x enum := by
            intro z hz
            have hzenum : z ∈ enum := hi z (List.Mem.tail x hz)
            have hzx : z ≠ x := by
              intro hzx
              exact hall z hz hzx.symm
            exact mem_remove_of_ne hzx hzenum
          have ihle := ih (removeFirst x enum) htail inclr
          have hs := Nat.succ_le_succ ihle
          rw [length_remove_member hxenum]
          exact hs

def filterB (p : α → Bool) : List α → List α
  | [] => []
  | x :: xs => if p x then x :: filterB p xs else filterB p xs

theorem mem_filterB_of_mem {α} (p : α → Bool) {x : α} :
    ∀ {xs : List α}, x ∈ xs → p x = true → x ∈ filterB p xs := by
  intro xs
  induction xs with
  | nil => intro hx hp; cases hx
  | cons y ys ih =>
      intro hx hp
      cases mem_cons_cases hx with
      | inl hxy =>
          subst y
          unfold filterB
          rw [hp]
          exact List.Mem.head _
      | inr hxs =>
          have r := ih hxs hp
          unfold filterB
          by_cases hy : p y = true
          · rw [hy]
            exact List.Mem.tail y r
          · generalize hpy : p y = py
            cases py
            · exact r
            · exact False.elim (hy hpy)

end FiniteCardinality

structure Sign6 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
deriving DecidableEq

def parity6 (x : Sign6) : Bool :=
  boolXor x.b0 (boolXor x.b1 (boolXor x.b2 (boolXor x.b3 (boolXor x.b4 x.b5))))

def parity6Even (x : Sign6) : Prop := parity6 x = false

def parity6EvenB (x : Sign6) : Bool := !(parity6 x)

def boolDiff (a b : Bool) : Nat := if a = b then 0 else 1

theorem boolDiff_self (a : Bool) : boolDiff a a = 0 := by
  cases a <;> rfl

theorem boolDiff_le_one (a b : Bool) : boolDiff a b ≤ 1 := by
  cases a <;> cases b <;> decide

theorem boolDiff_eq_of_zero {a b : Bool} (h : boolDiff a b = 0) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem boolDiff_mod_two (a b : Bool) : boolDiff a b % 2 = bit (boolXor a b) := by
  cases a <;> cases b <;> rfl

theorem boolDiff_false_true : boolDiff false true = 1 := rfl
theorem boolDiff_true_false : boolDiff true false = 1 := rfl

def signDist (x y : Sign6) : Nat :=
  boolDiff x.b0 y.b0 +
  (boolDiff x.b1 y.b1 +
  (boolDiff x.b2 y.b2 +
  (boolDiff x.b3 y.b3 +
  (boolDiff x.b4 y.b4 +
   boolDiff x.b5 y.b5))))

def bothSigns (f : Bool → List α) : List α := f false ++ f true

def allSign6 : List Sign6 :=
  bothSigns fun a =>
    bothSigns fun b =>
      bothSigns fun c =>
        bothSigns fun d =>
          bothSigns fun e =>
            bothSigns fun f => [⟨a, b, c, d, e, f⟩]

theorem mem_bothSigns {α} {x : α} (f : Bool → List α) (b : Bool) (h : x ∈ f b) :
    x ∈ bothSigns f := by
  cases b
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ h

def evenSign6Enum : List Sign6 := filterB parity6EvenB allSign6

theorem allSign6_length : allSign6.length = 64 := rfl

theorem evenSign6Enum_length : evenSign6Enum.length = 32 := rfl

theorem sign6MemAll (x : Sign6) : x ∈ allSign6 := by
  cases x
  rename_i b0 b1 b2 b3 b4 b5
  apply mem_bothSigns _ b0
  apply mem_bothSigns _ b1
  apply mem_bothSigns _ b2
  apply mem_bothSigns _ b3
  apply mem_bothSigns _ b4
  apply mem_bothSigns _ b5
  exact List.Mem.head []

theorem evenSign6Mem (x : Sign6) (h : parity6Even x) : x ∈ evenSign6Enum := by
  unfold evenSign6Enum
  apply mem_filterB_of_mem parity6EvenB (sign6MemAll x)
  unfold parity6EvenB parity6Even at *
  rw [h]
  rfl


theorem signDist_self (x : Sign6) : signDist x x = 0 := by
  cases x
  rename_i b0 b1 b2 b3 b4 b5
  unfold signDist
  rw [boolDiff_self b0, boolDiff_self b1, boolDiff_self b2,
    boolDiff_self b3, boolDiff_self b4, boolDiff_self b5]

theorem signDist_positive_ne {x y : Sign6} (h : signDist x y ≥ 2) : x ≠ y := by
  intro hxy
  subst y
  rw [signDist_self x] at h
  exact (by decide : ¬ 2 ≤ 0) h

def Sign6Separated (xs : List Sign6) : Prop :=
  List.Pairwise (fun x y => signDist x y ≥ 2) xs

theorem sign6SeparatedNodup :
    ∀ xs : List Sign6, Sign6Separated xs → xs.Nodup := by
  intro xs
  induction xs with
  | nil =>
      intro h
      exact List.Pairwise.nil
  | cons x xs ih =>
      intro h
      cases h with
      | cons hall htail =>
          constructor
          · intro y hy hxy
            have hd := hall y hy
            subst y
            rw [signDist_self x] at hd
            exact (by decide : ¬ 2 ≤ 0) hd
          · exact ih htail

theorem evenParityPacking32 (xs : List Sign6)
    (heven : ∀ x, x ∈ xs → parity6Even x)
    (hsep : Sign6Separated xs) :
    xs.length ≤ 32 := by
  have hn := sign6SeparatedNodup xs hsep
  have hinc : ∀ x, x ∈ xs → x ∈ evenSign6Enum := by
    intro x hx
    exact evenSign6Mem x (heven x hx)
  have hbound := nodup_incl_length_le xs evenSign6Enum hn hinc
  rw [evenSign6Enum_length] at hbound
  exact hbound

theorem boolXor_assoc (a b c : Bool) :
    boolXor (boolXor a b) c = boolXor a (boolXor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem boolXor_reassoc6 (a b c d e f : Bool) :
    boolXor a (boolXor b (boolXor c (boolXor d (boolXor e f)))) =
      boolXor (boolXor a (boolXor b (boolXor c (boolXor d e)))) f := by
  repeat rw [← boolXor_assoc]

theorem boolXor_eq_false {a b : Bool} (h : boolXor a b = false) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem parity6LastForced (x : Sign6) (h : parity6Even x) :
    x.b5 = boolXor x.b0 (boolXor x.b1 (boolXor x.b2 (boolXor x.b3 x.b4))) := by
  unfold parity6Even parity6 at h
  rw [boolXor_reassoc6] at h
  exact (boolXor_eq_false h).symm

def oddBit : Nat → Bool
  | 0 => false
  | n + 1 => !(oddBit n)

theorem oddBit_succ (n : Nat) : oddBit n.succ = !(oddBit n) := rfl

theorem oddBit_boolDiff_base (a b : Bool) :
    oddBit (boolDiff a b) = boolXor a b := by
  cases a <;> cases b <;> rfl

theorem oddBit_boolDiff_add (a b px py : Bool) (d : Nat)
    (hd : oddBit d = boolXor px py) :
    oddBit (boolDiff a b + d) = boolXor (boolXor a px) (boolXor b py) := by
  cases a <;> cases b <;> cases px <;> cases py <;>
    first
      | (rw [boolDiff_self]; rw [Nat.zero_add]; exact hd)
      | (rw [boolDiff_false_true]; rw [Nat.one_add]; rw [oddBit_succ]; rw [hd]; rfl)
      | (rw [boolDiff_true_false]; rw [Nat.one_add]; rw [oddBit_succ]; rw [hd]; rfl)

theorem oddBit_signDist (x y : Sign6) :
    oddBit (signDist x y) = boolXor (parity6 x) (parity6 y) := by
  unfold signDist parity6
  have h5 : oddBit (boolDiff x.b5 y.b5) = boolXor x.b5 y.b5 :=
    oddBit_boolDiff_base x.b5 y.b5
  have h4 := oddBit_boolDiff_add x.b4 y.b4 x.b5 y.b5 (boolDiff x.b5 y.b5) h5
  have h3 := oddBit_boolDiff_add x.b3 y.b3
    (boolXor x.b4 x.b5) (boolXor y.b4 y.b5)
    (boolDiff x.b4 y.b4 + boolDiff x.b5 y.b5) h4
  have h2 := oddBit_boolDiff_add x.b2 y.b2
    (boolXor x.b3 (boolXor x.b4 x.b5)) (boolXor y.b3 (boolXor y.b4 y.b5))
    (boolDiff x.b3 y.b3 + (boolDiff x.b4 y.b4 + boolDiff x.b5 y.b5)) h3
  have h1 := oddBit_boolDiff_add x.b1 y.b1
    (boolXor x.b2 (boolXor x.b3 (boolXor x.b4 x.b5)))
    (boolXor y.b2 (boolXor y.b3 (boolXor y.b4 y.b5)))
    (boolDiff x.b2 y.b2 +
      (boolDiff x.b3 y.b3 + (boolDiff x.b4 y.b4 + boolDiff x.b5 y.b5))) h2
  exact oddBit_boolDiff_add x.b0 y.b0
    (boolXor x.b1 (boolXor x.b2 (boolXor x.b3 (boolXor x.b4 x.b5))))
    (boolXor y.b1 (boolXor y.b2 (boolXor y.b3 (boolXor y.b4 y.b5))))
    (boolDiff x.b1 y.b1 +
      (boolDiff x.b2 y.b2 +
        (boolDiff x.b3 y.b3 + (boolDiff x.b4 y.b4 + boolDiff x.b5 y.b5)))) h1

theorem signDist_le_six (x y : Sign6) : signDist x y ≤ 6 := by
  unfold signDist
  exact Nat.add_le_add (boolDiff_le_one x.b0 y.b0)
    (Nat.add_le_add (boolDiff_le_one x.b1 y.b1)
      (Nat.add_le_add (boolDiff_le_one x.b2 y.b2)
        (Nat.add_le_add (boolDiff_le_one x.b3 y.b3)
          (Nat.add_le_add (boolDiff_le_one x.b4 y.b4)
            (boolDiff_le_one x.b5 y.b5)))))

theorem mod_two_eq_bit_oddBit_of_le_six (n : Nat) (h : n ≤ 6) :
    n % 2 = bit (oddBit n) := by
  cases n with
  | zero => rfl
  | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
          cases n with
          | zero => rfl
          | succ n =>
              cases n with
              | zero => rfl
              | succ n =>
                  cases n with
                  | zero => rfl
                  | succ n =>
                      cases n with
                      | zero => rfl
                      | succ n =>
                          cases n with
                          | zero => rfl
                          | succ n =>
                              have hle : 7 ≤ n + 1 + 1 + 1 + 1 + 1 + 1 + 1 :=
                                Nat.le_add_left 7 n
                              have hb : 7 ≤ 6 := Nat.le_trans hle h
                              exact False.elim ((by decide : ¬ 7 ≤ 6) hb)

theorem signDist_mod_two_parity (x y : Sign6) :
    signDist x y % 2 = bit (boolXor (parity6 x) (parity6 y)) := by
  have hb := mod_two_eq_bit_oddBit_of_le_six (signDist x y) (signDist_le_six x y)
  rw [oddBit_signDist x y] at hb
  exact hb

theorem nat_add_eq_zero_left (a b : Nat) (h : a + b = 0) : a = 0 := by
  have ha : a ≤ 0 := by
    have hh : a ≤ a + b := Nat.le_add_right a b
    rw [h] at hh
    exact hh
  exact Nat.le_antisymm ha (Nat.zero_le a)

theorem nat_add_eq_zero_right (a b : Nat) (h : a + b = 0) : b = 0 := by
  have hb : b ≤ 0 := by
    have hh : b ≤ a + b := Nat.le_add_left b a
    rw [h] at hh
    exact hh
  exact Nat.le_antisymm hb (Nat.zero_le b)

theorem signDist_eq_of_zero {x y : Sign6} (h : signDist x y = 0) : x = y := by
  cases x with
  | mk a0 a1 a2 a3 a4 a5 =>
      cases y with
      | mk b0 b1 b2 b3 b4 b5 =>
          change boolDiff a0 b0 +
            (boolDiff a1 b1 +
              (boolDiff a2 b2 +
                (boolDiff a3 b3 +
                  (boolDiff a4 b4 + boolDiff a5 b5)))) = 0 at h
          have h0 := nat_add_eq_zero_left _ _ h
          have hr := nat_add_eq_zero_right _ _ h
          have h1 := nat_add_eq_zero_left _ _ hr
          have hr := nat_add_eq_zero_right _ _ hr
          have h2 := nat_add_eq_zero_left _ _ hr
          have hr := nat_add_eq_zero_right _ _ hr
          have h3 := nat_add_eq_zero_left _ _ hr
          have hr := nat_add_eq_zero_right _ _ hr
          have h4 := nat_add_eq_zero_left _ _ hr
          have h5 := nat_add_eq_zero_right _ _ hr
          have e0 : a0 = b0 := boolDiff_eq_of_zero h0
          have e1 : a1 = b1 := boolDiff_eq_of_zero h1
          have e2 : a2 = b2 := boolDiff_eq_of_zero h2
          have e3 : a3 = b3 := boolDiff_eq_of_zero h3
          have e4 : a4 = b4 := boolDiff_eq_of_zero h4
          have e5 : a5 = b5 := boolDiff_eq_of_zero h5
          subst b0
          subst b1
          subst b2
          subst b3
          subst b4
          subst b5
          rfl

theorem sign6DistanceAtLeastTwoStructural (x y : Sign6)
    (hxy : x ≠ y) (hx : parity6Even x) (hy : parity6Even y) :
    signDist x y ≥ 2 := by
  unfold parity6Even at hx hy
  have hm := signDist_mod_two_parity x y
  rw [hx, hy] at hm
  generalize hd : signDist x y = n
  cases n with
  | zero =>
      exact False.elim (hxy (signDist_eq_of_zero hd))
  | succ d =>
      cases d with
      | zero =>
          rw [hd] at hm
          cases hm
      | succ d =>
          exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le d))


def liftPositive : List Bool → List Int
  | [] => []
  | active :: as => (if active then 1 else 0) :: liftPositive as

def falseLike : List Bool → List Bool
  | [] => []
  | _ :: as => false :: falseLike as

theorem falseLike_length (u : List Bool) : (falseLike u).length = u.length := by
  induction u with
  | nil => rfl
  | cons a as ih => exact congrArg Nat.succ ih

theorem liftPositive_eq_liftSigned (u : List Bool) :
    liftPositive u = liftSigned u (falseLike u) := by
  induction u with
  | nil => rfl
  | cons a as ih =>
      cases a
      · exact congrArg (fun z => (0 : Int) :: z) ih
      · exact congrArg (fun z => (1 : Int) :: z) ih

theorem positiveEuclidHamming (u v : List Bool) (h : u.length = v.length) :
    euclidSq (liftPositive u) (liftPositive v) = hammingDist u v := by
  induction u generalizing v with
  | nil =>
      cases v with
      | nil => rfl
      | cons b bs => cases h
  | cons a as ih =>
      cases v with
      | nil => cases h
      | cons b bs =>
          have ht : as.length = bs.length := Nat.succ.inj h
          have ihh := ih bs ht
          cases a <;> cases b
          · exact ihh
          · exact add_const_congr ihh 1
          · exact add_const_congr ihh 1
          · exact ihh

theorem liftCrossEight (u v signsU signsV : List Bool)
    (hu : weight u = 6) (hv : weight v = 6)
    (huv : u.length = v.length)
    (hus : u.length = signsU.length) (hvs : v.length = signsV.length)
    (hdot : dotBin u v ≤ 2) :
    euclidSq (liftSigned u signsU) (liftSigned v signsV) ≥ 8 := by
  have hh := (weightSix hu hv huv).mpr hdot
  have hc := liftCrossGeHamming u v signsU signsV hus hvs huv
  exact Nat.le_trans hh hc

def natBit (n i : Nat) : Bool := (n / 2 ^ i) % 2 = 1

def bitVec24ToBits (x : BitVec 24) : List Bool :=
  [natBit x.toNat 0, natBit x.toNat 1, natBit x.toNat 2, natBit x.toNat 3,
   natBit x.toNat 4, natBit x.toNat 5, natBit x.toNat 6, natBit x.toNat 7,
   natBit x.toNat 8, natBit x.toNat 9, natBit x.toNat 10, natBit x.toNat 11,
   natBit x.toNat 12, natBit x.toNat 13, natBit x.toNat 14, natBit x.toNat 15,
   natBit x.toNat 16, natBit x.toNat 17, natBit x.toNat 18, natBit x.toNat 19,
   natBit x.toNat 20, natBit x.toNat 21, natBit x.toNat 22, natBit x.toNat 23]

theorem bitVec24ToBits_length (x : BitVec 24) :
    (bitVec24ToBits x).length = 24 := rfl

theorem weightSix24 {u v : List Bool}
    (hul : u.length = 24) (hvl : v.length = 24)
    (hu : weight u = 6) (hv : weight v = 6) :
    hammingDist u v ≥ 8 ↔ dotBin u v ≤ 2 := by
  have hlen : u.length = v.length := hul.trans hvl.symm
  exact weightSix hu hv hlen

theorem bitVec24_weightSix (x y : BitVec 24)
    (hu : weight (bitVec24ToBits x) = 6) (hv : weight (bitVec24ToBits y) = 6) :
    hammingDist (bitVec24ToBits x) (bitVec24ToBits y) ≥ 8 ↔
      dotBin (bitVec24ToBits x) (bitVec24ToBits y) ≤ 2 :=
  weightSix24 (bitVec24ToBits_length x) (bitVec24ToBits_length y) hu hv


theorem signAssignmentScaling (m : Nat) : allSign6.length * m = 64 * m := by
  rw [allSign6_length]

theorem evenSignAssignmentScaling (m : Nat) : evenSign6Enum.length * m = 32 * m := by
  rw [evenSign6Enum_length]

theorem signCount64times88 : 64 * 88 = 5632 := rfl
theorem signCount64times92 : 64 * 92 = 5888 := rfl
theorem evenSignCount32times88 : 32 * 88 = 2816 := rfl
theorem evenSignCount32times92 : 32 * 92 = 2944 := rfl

theorem extension88_high_arithmetic : 23 + 65 = 88 := rfl
theorem extension88_low_arithmetic : 22 + 66 = 88 := rfl

theorem leave23_uncovered_pairs : 253 - 23 * 10 = 23 := rfl
theorem leave23_missing_neighbors : 22 - 4 * 5 = 2 := rfl

def support6 : List Bool := [true, true, true, true, true, true]
def signs6Zero : List Bool := [false, false, false, false, false, false]
def signs6OneFlip : List Bool := [true, false, false, false, false, false]
def signs6TwoFlip : List Bool := [true, true, false, false, false, false]

theorem support6_weight : weight support6 = 6 := rfl
theorem signs6OneFlip_distance4 :
    euclidSq (liftSigned support6 signs6Zero) (liftSigned support6 signs6OneFlip) = 4 := rfl
theorem signs6OneFlip_below8 :
    euclidSq (liftSigned support6 signs6Zero) (liftSigned support6 signs6OneFlip) < 8 := by
  decide
theorem signs6TwoFlip_even :
    weight signs6TwoFlip % 2 = 0 := rfl
theorem signs6TwoFlip_distance8 :
    euclidSq (liftSigned support6 signs6Zero) (liftSigned support6 signs6TwoFlip) = 8 := rfl
theorem signs6TwoFlip_signDiff2 :
    signDiffCount support6 signs6Zero signs6TwoFlip = 2 := rfl
theorem signs6OneFlip_signDiff1 :
    signDiffCount support6 signs6Zero signs6OneFlip = 1 := rfl

def sign6Zero : Sign6 := ⟨false, false, false, false, false, false⟩
def sign6OneFlip : Sign6 := ⟨true, false, false, false, false, false⟩
def sign6TwoFlip : Sign6 := ⟨true, true, false, false, false, false⟩

theorem sign6_oneflip_distance1 : signDist sign6Zero sign6OneFlip = 1 := rfl
theorem sign6_twoflip_distance2 : signDist sign6Zero sign6TwoFlip = 2 := rfl
theorem sign6_twoflip_even : parity6Even sign6TwoFlip := rfl
theorem sign6_oneflip_odd : parity6 sign6OneFlip = true := rfl


def Int6Tuple := Int × Int × Int × Int × Int × Int

def signedCoordinate (sign : Bool) (x : Int) : Int :=
  if sign then -x else x

def score6 (x : Int6Tuple) (s : Sign6) : Int :=
  signedCoordinate s.b0 x.1 +
  signedCoordinate s.b1 x.2.1 +
  signedCoordinate s.b2 x.2.2.1 +
  signedCoordinate s.b3 x.2.2.2.1 +
  signedCoordinate s.b4 x.2.2.2.2.1 +
  signedCoordinate s.b5 x.2.2.2.2.2

def maxIntList : List Int → Int
  | [] => 0
  | x :: xs => xs.foldl max x

def decoderExampleInput : Int6Tuple := (5, -4, 3, -2, 1, -6)

def decoderExampleWitness : Sign6 := ⟨false, true, false, true, true, true⟩

def AllList (p : α → Prop) : List α → Prop
  | [] => True
  | x :: xs => p x ∧ AllList p xs

def allB (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => if p x then allB p xs else false

theorem allB_mem {α} (p : α → Bool) {x : α} :
    ∀ {xs : List α}, allB p xs = true → x ∈ xs → p x = true := by
  intro xs
  induction xs with
  | nil => intro hall hx; cases hx
  | cons y ys ih =>
      intro hall hx
      unfold allB at hall
      generalize hpy : p y = py
      cases py
      · rw [hpy] at hall
        cases hall
      · rw [hpy] at hall
        cases mem_cons_cases hx with
        | inl hxy =>
            subst y
            exact hpy
        | inr hxs => exact ih hall hxs

theorem allList_mem {α} (p : α → Prop) {x : α} :
    ∀ {xs : List α}, AllList p xs → x ∈ xs → p x := by
  intro xs
  induction xs with
  | nil => intro hall hx; cases hx
  | cons y ys ih =>
      intro hall hx
      cases hall with
      | intro hy htail =>
          cases mem_cons_cases hx with
          | inl hxy =>
              subst y
              exact hy
          | inr hxs => exact ih htail hxs

theorem decoderExampleWitness_even : parity6Even decoderExampleWitness := rfl
theorem decoderExampleWitness_score :
    score6 decoderExampleInput decoderExampleWitness = 19 := rfl
theorem decoderExampleMaximum :
    maxIntList (evenSign6Enum.map (score6 decoderExampleInput)) = 19 := rfl

theorem decoderExampleFiniteUpper :
    allB (fun s => decide (score6 decoderExampleInput s ≤ 19)) evenSign6Enum = true := rfl

theorem decoderExampleUpperAll (s : Sign6) (hs : parity6Even s) :
    score6 decoderExampleInput s ≤ 19 :=
  of_decide_eq_true (allB_mem (fun s => decide (score6 decoderExampleInput s ≤ 19))
    decoderExampleFiniteUpper (evenSign6Mem s hs))

theorem decoderExampleOptimal :
    score6 decoderExampleInput decoderExampleWitness = 19 ∧
      parity6Even decoderExampleWitness ∧
      ∀ s : Sign6, parity6Even s → score6 decoderExampleInput s ≤ 19 := by
  exact ⟨decoderExampleWitness_score, decoderExampleWitness_even, decoderExampleUpperAll⟩


def ConflictCliques {α} (R : α → α → Prop) (cliques : List (List α)) : Prop :=
  ∀ C ∈ cliques, ∀ x ∈ C, ∀ y ∈ C, x ≠ y → R x y

def IndependentCode {α} (R : α → α → Prop) (code : List α) : Prop :=
  ∀ x ∈ code, ∀ y ∈ code, x ≠ y → ¬ R x y

def Covers {α} (cliques : List (List α)) (code : List α) : Prop :=
  ∀ x ∈ code, ∃ C ∈ cliques, x ∈ C

theorem cliqueCover_bound {α} (R : α → α → Prop) :
    ∀ (code : List α) (cliques : List (List α)),
      code.Nodup → IndependentCode R code → ConflictCliques R cliques →
      Covers cliques code → code.length ≤ cliques.length := by
  intro code
  induction code with
  | nil =>
      intro cliques hn hi hc hv
      exact Nat.zero_le cliques.length
  | cons x xs ih =>
      intro cliques hn hi hc hv
      have hnp := nodup_cons_inv hn
      cases hnp with
      | intro hxnotin hnodupxs =>
          have hxcover := hv x (List.Mem.head xs)
          cases hxcover with
          | intro C hC =>
              cases hC with
              | intro hCin hxC =>
                  cases mem_split hCin with
                  | intro pre hp =>
                      cases hp with
                      | intro post hsplit =>
                          rw [hsplit] at hc hv
                          have hi_tail : IndependentCode R xs := by
                            intro y hy z hz hne
                            exact hi y (List.Mem.tail x hy) z (List.Mem.tail x hz) hne
                          have hc_tail : ConflictCliques R (pre ++ post) := by
                            intro D hD u hu v hvu hne
                            cases mem_append_cases hD with
                            | inl hDpre =>
                                exact hc D (List.mem_append_left (C :: post) hDpre) u hu v hvu hne
                            | inr hDpost =>
                                exact hc D (List.mem_append_right pre (List.Mem.tail C hDpost))
                                  u hu v hvu hne
                          have hv_tail : Covers (pre ++ post) xs := by
                            intro y hy
                            have hycover := hv y (List.Mem.tail x hy)
                            cases hycover with
                            | intro D hD =>
                                cases hD with
                                | intro hDin hyD =>
                                    cases mem_append_cases hDin with
                                    | inl hDpre =>
                                        exact ⟨D, List.mem_append_left post hDpre, hyD⟩
                                    | inr hDcp =>
                                        cases mem_cons_cases hDcp with
                                        | inl hDC =>
                                            subst D
                                            have xney : x ≠ y := by
                                              intro hxy
                                              subst y
                                              exact hxnotin hy
                                            have hCsplit : C ∈ pre ++ C :: post :=
                                              List.mem_append_right pre (List.Mem.head post)
                                            have hconflict : R x y :=
                                              hc C hCsplit x hxC y hyD xney
                                            have hind : ¬ R x y :=
                                              hi x (List.Mem.head xs) y (List.Mem.tail x hy) xney
                                            exact False.elim (hind hconflict)
                                        | inr hDpost =>
                                            exact ⟨D, List.mem_append_right pre hDpost, hyD⟩
                          have ihlen := ih (pre ++ post) hnodupxs hi_tail hc_tail hv_tail
                          rw [hsplit, length_append_cons_clean]
                          exact Nat.succ_le_succ ihlen

theorem cliqueCover_extension88 {α} (R : α → α → Prop) (code : List α)
    (cliques : List (List α)) (hn : code.Nodup) (hi : IndependentCode R code)
    (hc : ConflictCliques R cliques) (hv : Covers cliques code)
    (hlen : cliques.length ≤ 65) :
    23 + code.length ≤ 88 := by
  have hcover := cliqueCover_bound R code cliques hn hi hc hv
  have hle := Nat.le_trans hcover hlen
  exact Nat.add_le_add_left hle 23

theorem add4_interchange (a b c d : Nat) :
    (a + c) + (b + d) = (a + b) + (c + d) := by
  calc
    (a + c) + (b + d) = a + (c + (b + d)) := Nat.add_assoc a c (b + d)
    _ = a + (b + (c + d)) := by rw [Nat.add_left_comm c b d]
    _ = (a + b) + (c + d) := (Nat.add_assoc a b (c + d)).symm

theorem addEqRightCancel (a b c : Nat) (h : a + c = b + c) : a = b := by
  have h1 : a ≤ b := addLeRightCancel a b c (Nat.le_of_eq h)
  have h2 : b ≤ a := addLeRightCancel b a c (Nat.le_of_eq h.symm)
  exact Nat.le_antisymm h1 h2

theorem addEqLeftCancel (a b c : Nat) (h : a + b = a + c) : b = c := by
  rw [Nat.add_comm a b, Nat.add_comm a c] at h
  exact addEqRightCancel b c a h

def posPart : Int → Nat
  | .ofNat n => n
  | .negSucc _ => 0

def negPart : Int → Nat
  | .ofNat _ => 0
  | .negSucc n => n + 1

def Represents (z : Int) (p n : Nat) : Prop := posPart z + n = negPart z + p

theorem subNatNat_succ_succ (p n : Nat) :
    Int.subNatNat (p + 1) (n + 1) = Int.subNatNat p n := by
  unfold Int.subNatNat
  repeat rw [Nat.succ_sub_succ]

theorem repSub : ∀ p n : Nat, Represents (Int.subNatNat p n) p n := by
  intro p
  induction p with
  | zero =>
      intro n
      cases n
      · rfl
      · unfold Represents Int.subNatNat posPart negPart
        rw [Nat.sub_zero, Nat.zero_add, Nat.add_zero]
  | succ p ih =>
      intro n
      cases n with
      | zero =>
          unfold Represents Int.subNatNat posPart negPart
          rw [Nat.zero_sub, Nat.sub_zero, Nat.zero_add, Nat.add_zero]
      | succ n =>
          rw [subNatNat_succ_succ]
          exact congrArg Nat.succ (ih n)

theorem repAddRaw (a b : Int) :
    Represents (a + b) (posPart a + posPart b) (negPart a + negPart b) := by
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n =>
          change Represents (Int.ofNat (m + n)) (m + n) 0
          unfold Represents posPart negPart
          rw [Nat.add_zero, Nat.zero_add]
      | negSucc n =>
          change Represents (Int.subNatNat m (n + 1)) (m + 0) (0 + (n + 1))
          rw [Nat.add_zero, Nat.zero_add]
          exact repSub m (n + 1)
  | negSucc m =>
      cases b with
      | ofNat n =>
          change Represents (Int.subNatNat n (m + 1)) (0 + n) ((m + 1) + 0)
          rw [Nat.zero_add, Nat.add_zero]
          exact repSub n (m + 1)
      | negSucc n =>
          change Represents (Int.negSucc ((m + n) + 1)) 0 ((m + 1) + (n + 1))
          unfold Represents posPart negPart
          rw [Nat.zero_add, Nat.add_zero]
          change (m + 1) + (n + 1) = ((m + n) + 1) + 1
          calc
            (m + 1) + (n + 1) = (1 + m) + (1 + n) := by
              rw [Nat.add_comm m 1, Nat.add_comm n 1]
            _ = 2 + (m + n) := two_weight_reorder m n
            _ = (1 + (m + n)) + 1 := Nat.succ_add 1 (m + n)
            _ = ((m + n) + 1) + 1 := by rw [Nat.one_add]

theorem repAdd {z w : Int} {pz nz pw nw : Nat}
    (hz : Represents z pz nz) (hw : Represents w pw nw) :
    Represents (z + w) (pz + pw) (nz + nw) := by
  have hsum : (posPart z + nz) + (posPart w + nw) =
      (negPart z + pz) + (negPart w + pw) := add_congr hz hw
  rw [add4_interchange (posPart z) (posPart w) nz nw,
    add4_interchange (negPart z) (negPart w) pz pw] at hsum
  have hraw := repAddRaw z w
  unfold Represents at hraw ⊢
  have step : (posPart (z + w) + (nz + nw)) + (posPart z + posPart w) =
      (negPart (z + w) + (pz + pw)) + (posPart z + posPart w) := by
    calc
      (posPart (z + w) + (nz + nw)) + (posPart z + posPart w)
          = posPart (z + w) + ((nz + nw) + (posPart z + posPart w)) :=
            Nat.add_assoc _ _ _
      _ = posPart (z + w) + ((posPart z + posPart w) + (nz + nw)) := by
            rw [Nat.add_comm (nz + nw) (posPart z + posPart w)]
      _ = posPart (z + w) + ((negPart z + negPart w) + (pz + pw)) := by
            rw [hsum]
      _ = (posPart (z + w) + (negPart z + negPart w)) + (pz + pw) :=
            (Nat.add_assoc _ _ _).symm
      _ = (negPart (z + w) + (posPart z + posPart w)) + (pz + pw) := by
            rw [hraw]
      _ = negPart (z + w) + ((posPart z + posPart w) + (pz + pw)) :=
            Nat.add_assoc _ _ _
      _ = negPart (z + w) + ((pz + pw) + (posPart z + posPart w)) := by
            rw [Nat.add_comm (posPart z + posPart w) (pz + pw)]
      _ = (negPart (z + w) + (pz + pw)) + (posPart z + posPart w) :=
            (Nat.add_assoc _ _ _).symm
  exact addEqRightCancel _ _ _ step

theorem repNeg {z : Int} {p n : Nat} (h : Represents z p n) :
    Represents (-z) n p := by
  cases z with
  | ofNat m =>
      cases m with
      | zero =>
          change 0 + n = 0 + p at h
          change 0 + p = 0 + n
          repeat rw [Nat.zero_add] at h ⊢
          exact h.symm
      | succ m =>
          change (m + 1) + n = 0 + p at h
          change 0 + p = (m + 1) + n
          repeat rw [Nat.zero_add] at h
          repeat rw [Nat.zero_add]
          exact h.symm
  | negSucc m =>
      change 0 + n = (m + 1) + p at h
      change (m + 1) + p = 0 + n
      repeat rw [Nat.zero_add] at h
      repeat rw [Nat.zero_add]
      exact h.symm

theorem repNonneg {z : Int} {p n : Nat} (hrep : Represents z p n) (hn : n ≤ p) :
    Int.NonNeg z := by
  cases z with
  | ofNat k => exact Int.NonNeg.mk k
  | negSucc k =>
      change 0 + n = (k + 1) + p at hrep
      repeat rw [Nat.zero_add] at hrep
      rw [Nat.add_comm (k + 1) p] at hrep
      rw [hrep] at hn
      have hsucc : (p + k).succ ≤ p := hn
      have hself : (p + k).succ ≤ p + k := Nat.le_trans hsucc (Nat.le_add_right p k)
      exact False.elim (Nat.not_succ_le_self (p + k) hself)

theorem repScore_le {z w : Int} {p nz nw : Nat}
    (hz : Represents z p nz) (hw : Represents w p nw) (hle : nw ≤ nz) :
    z ≤ w := by
  have hneg := repNeg hz
  have hsum := repAdd hw hneg
  have hp_le : nw + p ≤ p + nz := by
    have h := Nat.add_le_add_right hle p
    rw [Nat.add_comm nz p] at h
    exact h
  exact repNonneg hsum hp_le

inductive Coord6 where
  | c0 | c1 | c2 | c3 | c4 | c5

def atX (x : Int6Tuple) : Coord6 → Int
  | .c0 => x.1
  | .c1 => x.2.1
  | .c2 => x.2.2.1
  | .c3 => x.2.2.2.1
  | .c4 => x.2.2.2.2.1
  | .c5 => x.2.2.2.2.2

def signAt (s : Sign6) : Coord6 → Bool
  | .c0 => s.b0
  | .c1 => s.b1
  | .c2 => s.b2
  | .c3 => s.b3
  | .c4 => s.b4
  | .c5 => s.b5

def intAbs (z : Int) : Nat := Int.natAbs z

def greedySign : Int → Bool
  | .ofNat _ => false
  | .negSucc _ => true

def greedy6 (x : Int6Tuple) : Sign6 :=
  ⟨greedySign x.1, greedySign x.2.1, greedySign x.2.2.1,
    greedySign x.2.2.2.1, greedySign x.2.2.2.2.1, greedySign x.2.2.2.2.2⟩

def flipAt (s : Sign6) : Coord6 → Sign6
  | .c0 => { s with b0 := !s.b0 }
  | .c1 => { s with b1 := !s.b1 }
  | .c2 => { s with b2 := !s.b2 }
  | .c3 => { s with b3 := !s.b3 }
  | .c4 => { s with b4 := !s.b4 }
  | .c5 => { s with b5 := !s.b5 }

def lighter (x : Int6Tuple) (i j : Coord6) : Coord6 :=
  if intAbs (atX x i) ≤ intAbs (atX x j) then i else j

def minIndex6 (x : Int6Tuple) : Coord6 :=
  lighter x .c0 (lighter x .c1 (lighter x .c2 (lighter x .c3 (lighter x .c4 .c5))))

def optEvenSign6 (x : Int6Tuple) : Sign6 :=
  let g := greedy6 x
  if parity6 g then flipAt g (minIndex6 x) else g

theorem boolXor_not_left (a b : Bool) :
    boolXor (!a) b = !(boolXor a b) := by
  cases a <;> cases b <;> rfl

theorem boolXor_not_right (a b : Bool) :
    boolXor a (!b) = !(boolXor a b) := by
  cases a <;> cases b <;> rfl

theorem parity6_flipAt (s : Sign6) (c : Coord6) :
    parity6 (flipAt s c) = !(parity6 s) := by
  cases c
  · cases s with
    | mk b0 b1 b2 b3 b4 b5 =>
        change boolXor (!b0) (boolXor b1 (boolXor b2 (boolXor b3 (boolXor b4 b5)))) =
          !(boolXor b0 (boolXor b1 (boolXor b2 (boolXor b3 (boolXor b4 b5)))))
        rw [boolXor_not_left]
  · cases s with
    | mk b0 b1 b2 b3 b4 b5 =>
        change boolXor b0 (boolXor (!b1) (boolXor b2 (boolXor b3 (boolXor b4 b5)))) =
          !(boolXor b0 (boolXor b1 (boolXor b2 (boolXor b3 (boolXor b4 b5)))))
        rw [boolXor_not_left]
        repeat rw [boolXor_not_right]
  · cases s with
    | mk b0 b1 b2 b3 b4 b5 =>
        change boolXor b0 (boolXor b1 (boolXor (!b2) (boolXor b3 (boolXor b4 b5)))) =
          !(boolXor b0 (boolXor b1 (boolXor b2 (boolXor b3 (boolXor b4 b5)))))
        rw [boolXor_not_left]
        repeat rw [boolXor_not_right]
  · cases s with
    | mk b0 b1 b2 b3 b4 b5 =>
        change boolXor b0 (boolXor b1 (boolXor b2 (boolXor (!b3) (boolXor b4 b5)))) =
          !(boolXor b0 (boolXor b1 (boolXor b2 (boolXor b3 (boolXor b4 b5)))))
        rw [boolXor_not_left]
        repeat rw [boolXor_not_right]
  · cases s with
    | mk b0 b1 b2 b3 b4 b5 =>
        change boolXor b0 (boolXor b1 (boolXor b2 (boolXor b3 (boolXor (!b4) b5)))) =
          !(boolXor b0 (boolXor b1 (boolXor b2 (boolXor b3 (boolXor b4 b5)))))
        rw [boolXor_not_left]
        repeat rw [boolXor_not_right]
  · cases s with
    | mk b0 b1 b2 b3 b4 b5 =>
        change boolXor b0 (boolXor b1 (boolXor b2 (boolXor b3 (boolXor b4 (!b5))))) =
          !(boolXor b0 (boolXor b1 (boolXor b2 (boolXor b3 (boolXor b4 b5)))))
        repeat rw [boolXor_not_right]

theorem optEvenSign6_even (x : Int6Tuple) : parity6Even (optEvenSign6 x) := by
  unfold optEvenSign6 parity6Even
  generalize hg : parity6 (greedy6 x) = pg
  cases pg
  · have hn : ¬ (parity6 (greedy6 x) = true) := by
      intro ht
      rw [hg] at ht
      cases ht
    rw [ite_eq_right hn]
    exact hg
  · rw [ite_eq_left hg]
    rw [parity6_flipAt, hg]
    rfl

theorem lighter_le_left (x : Int6Tuple) (i j : Coord6) :
    intAbs (atX x (lighter x i j)) ≤ intAbs (atX x i) := by
  unfold lighter
  by_cases h : intAbs (atX x i) ≤ intAbs (atX x j)
  · rw [ite_eq_left h]
    exact Nat.le_refl _
  · rw [ite_eq_right h]
    exact Nat.le_of_lt (Nat.lt_of_not_ge h)

theorem lighter_le_right (x : Int6Tuple) (i j : Coord6) :
    intAbs (atX x (lighter x i j)) ≤ intAbs (atX x j) := by
  unfold lighter
  by_cases h : intAbs (atX x i) ≤ intAbs (atX x j)
  · rw [ite_eq_left h]
    exact h
  · rw [ite_eq_right h]
    exact Nat.le_refl _

theorem minIndex6_le (x : Int6Tuple) (j : Coord6) :
    intAbs (atX x (minIndex6 x)) ≤ intAbs (atX x j) := by
  unfold minIndex6
  cases j
  · exact lighter_le_left x .c0 _
  · exact Nat.le_trans (lighter_le_right x .c0 _)
      (lighter_le_left x .c1 _)
  · exact Nat.le_trans (lighter_le_right x .c0 _)
      (Nat.le_trans (lighter_le_right x .c1 _)
        (lighter_le_left x .c2 _))
  · exact Nat.le_trans (lighter_le_right x .c0 _)
      (Nat.le_trans (lighter_le_right x .c1 _)
        (Nat.le_trans (lighter_le_right x .c2 _)
          (lighter_le_left x .c3 _)))
  · exact Nat.le_trans (lighter_le_right x .c0 _)
      (Nat.le_trans (lighter_le_right x .c1 _)
        (Nat.le_trans (lighter_le_right x .c2 _)
          (Nat.le_trans (lighter_le_right x .c3 _)
            (lighter_le_left x .c4 _))))
  · exact Nat.le_trans (lighter_le_right x .c0 _)
      (Nat.le_trans (lighter_le_right x .c1 _)
        (Nat.le_trans (lighter_le_right x .c2 _)
          (Nat.le_trans (lighter_le_right x .c3 _)
            (lighter_le_right x .c4 _))))

def sum6 (f : Coord6 → Nat) : Nat :=
  f .c0 + f .c1 + f .c2 + f .c3 + f .c4 + f .c5

def mismatchCost (a : Nat) (g b : Bool) : Nat :=
  if b = g then 0 else a + a

def signCost (x : Int6Tuple) (s : Sign6) (i : Coord6) : Nat :=
  mismatchCost (intAbs (atX x i)) (signAt (greedy6 x) i) (signAt s i)

theorem signedCoordinate_rep (z : Int) (b : Bool) :
    Represents (signedCoordinate b z) (intAbs z)
      (mismatchCost (intAbs z) (greedySign z) b) := by
  cases z with
  | ofNat k =>
      cases b
      · change Represents (Int.ofNat k) k 0
        unfold Represents posPart negPart
        rw [Nat.add_zero, Nat.zero_add]
      · change Represents (-Int.ofNat k) k (k + k)
        cases k
        · change Represents 0 0 0
          unfold Represents posPart negPart
          rfl
        · rename_i k
          change Represents (Int.negSucc k) (k+1) ((k+1)+(k+1))
          unfold Represents posPart negPart
          rw [Nat.zero_add]
  | negSucc k =>
      cases b
      · change Represents (Int.negSucc k) (k+1) ((k+1)+(k+1))
        unfold Represents posPart negPart
        rw [Nat.zero_add]
      · change Represents (-Int.negSucc k) (k+1) 0
        change Represents (Int.ofNat (k+1)) (k+1) 0
        unfold Represents posPart negPart
        rw [Nat.add_zero, Nat.zero_add]

theorem score6_rep (x : Int6Tuple) (s : Sign6) : Represents (score6 x s)
    (sum6 (fun i => intAbs (atX x i))) (sum6 (signCost x s)) :=
  repAdd (repAdd (repAdd (repAdd (repAdd (signedCoordinate_rep x.1 s.b0)
    (signedCoordinate_rep x.2.1 s.b1)) (signedCoordinate_rep x.2.2.1 s.b2))
    (signedCoordinate_rep x.2.2.2.1 s.b3)) (signedCoordinate_rep x.2.2.2.2.1 s.b4))
    (signedCoordinate_rep x.2.2.2.2.2 s.b5)

theorem mismatchCost_self (a : Nat) (b : Bool) : mismatchCost a b b = 0 := by
  rw [mismatchCost, ite_eq_left rfl]

theorem mismatchCost_flip (a : Nat) (b : Bool) : mismatchCost a b (!b) = a + a := by
  cases b <;> rfl

theorem sum6_greedy (x : Int6Tuple) : sum6 (signCost x (greedy6 x)) = 0 := by
  unfold sum6 signCost
  repeat rw [mismatchCost_self]

theorem sum6_flip (x : Int6Tuple) (i : Coord6) :
    sum6 (signCost x (flipAt (greedy6 x) i)) = intAbs (atX x i) + intAbs (atX x i) := by
  cases i <;> dsimp only [sum6, signCost, signAt, flipAt] <;>
    rw [mismatchCost_self, mismatchCost_self, mismatchCost_self, mismatchCost_self,
      mismatchCost_self, mismatchCost_flip] <;> repeat rw [Nat.add_zero] <;> repeat rw [Nat.zero_add]

theorem le_sum6 (f : Coord6 → Nat) (i : Coord6) : f i ≤ sum6 f := by
  cases i <;> unfold sum6 <;> repeat first | exact Nat.le_refl _ | exact Nat.le_add_left _ _ | apply Nat.le_add_right_of_le

theorem signAt_mismatch {s g : Sign6} (hne : s ≠ g) : ∃ j, signAt s j ≠ signAt g j := by
  by_cases h0 : s.b0 = g.b0
  · by_cases h1 : s.b1 = g.b1
    · by_cases h2 : s.b2 = g.b2
      · by_cases h3 : s.b3 = g.b3
        · by_cases h4 : s.b4 = g.b4
          · by_cases h5 : s.b5 = g.b5
            · cases s; cases g
              cases h0; cases h1; cases h2; cases h3; cases h4; cases h5
              exact False.elim (hne rfl)
            · exact ⟨.c5, h5⟩
          · exact ⟨.c4, h4⟩
        · exact ⟨.c3, h3⟩
      · exact ⟨.c2, h2⟩
    · exact ⟨.c1, h1⟩
  · exact ⟨.c0, h0⟩

theorem optEvenSign6_optimal (x : Int6Tuple) (s : Sign6) (hs : parity6Even s) :
    score6 x s ≤ score6 x (optEvenSign6 x) := by
  apply repScore_le (score6_rep x s) (score6_rep x (optEvenSign6 x))
  unfold optEvenSign6
  by_cases hp : parity6 (greedy6 x) = true
  · rw [ite_eq_left hp, sum6_flip]
    have hne : s ≠ greedy6 x := by
      intro he
      subst s
      unfold parity6Even at hs
      rw [hp] at hs
      cases hs
    obtain ⟨j, hj⟩ := signAt_mismatch hne
    have hjle := le_sum6 (signCost x s) j
    have hcost : signCost x s j = intAbs (atX x j) + intAbs (atX x j) := by
      unfold signCost mismatchCost
      rw [ite_eq_right hj]
    rw [hcost] at hjle
    exact Nat.le_trans (Nat.add_le_add (minIndex6_le x j) (minIndex6_le x j)) hjle
  · rw [ite_eq_right hp, sum6_greedy]
    exact Nat.zero_le _

def natSum : List Nat → Nat
  | [] => 0
  | x :: xs => natSum xs + x

def countTrue : List Bool → Nat
  | [] => 0
  | b :: bs => countTrue bs + bit b

theorem natSum_pointwise_add (f g : Nat → Nat) :
    ∀ xs : List Nat,
      natSum (xs.map fun x => f x + g x) =
        natSum (xs.map f) + natSum (xs.map g) := by
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      calc
        natSum ((x :: xs).map fun x => f x + g x)
            = natSum (xs.map fun x => f x + g x) + (f x + g x) := rfl
        _ = (natSum (xs.map f) + natSum (xs.map g)) + (f x + g x) := by rw [ih]
        _ = (natSum (xs.map f) + f x) + (natSum (xs.map g) + g x) := by
              exact add4_interchange (natSum (xs.map f)) (f x) (natSum (xs.map g)) (g x)
        _ = natSum ((x :: xs).map f) + natSum ((x :: xs).map g) := rfl

def rowWeight (row : Nat → Bool) (cols : List Nat) : Nat :=
  natSum (cols.map fun c => bit (row c))

def colDegree (rows : List (Nat → Bool)) (c : Nat) : Nat :=
  natSum (rows.map fun row => bit (row c))

def rowWeightSum (rows : List (Nat → Bool)) (cols : List Nat) : Nat :=
  natSum (rows.map fun row => rowWeight row cols)

def colDegreeSum (rows : List (Nat → Bool)) (cols : List Nat) : Nat :=
  natSum (cols.map fun c => colDegree rows c)

theorem incidenceDoubleCount :
    ∀ (rows : List (Nat → Bool)) (cols : List Nat),
      rowWeightSum rows cols = colDegreeSum rows cols := by
  intro rows
  induction rows with
  | nil =>
      intro cols
      induction cols with
      | nil => rfl
      | cons c cs ih =>
          exact ih
  | cons row rows ih =>
      intro cols
      calc
        rowWeightSum (row :: rows) cols
            = rowWeightSum rows cols + rowWeight row cols := rfl
        _ = colDegreeSum rows cols + rowWeight row cols := by rw [ih cols]
        _ = natSum (cols.map fun c => colDegree rows c) +
              natSum (cols.map fun c => bit (row c)) := rfl
        _ = natSum (cols.map fun c => colDegree rows c + bit (row c)) :=
              (natSum_pointwise_add (fun c => colDegree rows c) (fun c => bit (row c)) cols).symm
        _ = colDegreeSum (row :: rows) cols := rfl


theorem add_mul_clean (n m k : Nat) : (n + m) * k = n * k + m * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      calc
        (n + m) * (k + 1) = (n + m) * k + (n + m) := rfl
        _ = (n * k + m * k) + (n + m) := by rw [ih]
        _ = (n * k + n) + (m * k + m) :=
              add4_interchange (n * k) n (m * k) m
        _ = n * (k + 1) + m * (k + 1) := rfl

theorem succ_mul_clean (n w : Nat) : (n + 1) * w = n * w + w := by
  calc
    (n + 1) * w = n * w + 1 * w := add_mul_clean n 1 w
    _ = n * w + w := by rw [Nat.one_mul]

def dotInt : List Int → List Int → Int
  | [], _ => 0
  | _ :: _, [] => 0
  | x :: xs, v :: vs => dotInt xs vs + x * v

def nonzeroCount : List Int → Nat
  | [] => 0
  | v :: vs => if v = 0 then nonzeroCount vs else nonzeroCount vs + 1

theorem intAbs_subNatNat_le (m n : Nat) : intAbs (Int.subNatNat m n) ≤ m + n := by
  unfold Int.subNatNat
  cases h : n - m with
  | zero =>
      exact Nat.le_trans (Nat.sub_le m n) (Nat.le_add_right m n)
  | succ k =>
      change k + 1 ≤ m + n
      rw [← h]
      exact Nat.le_trans (Nat.sub_le n m) (Nat.le_add_left n m)

theorem intAbs_add_le (x y : Int) : intAbs (x + y) ≤ intAbs x + intAbs y := by
  cases x with
  | ofNat m =>
      cases y with
      | ofNat n =>
          exact Nat.le_refl _
      | negSucc n =>
          exact intAbs_subNatNat_le m (n + 1)
  | negSucc m =>
      cases y with
      | ofNat n =>
          change intAbs (Int.subNatNat n (m + 1)) ≤ (m + 1) + n
          rw [Nat.add_comm (m + 1) n]
          exact intAbs_subNatNat_le n (m + 1)
      | negSucc n =>
          change ((m + n) + 1) + 1 ≤ (m + 1) + (n + 1)
          have he : ((m + n) + 1) + 1 = (m + 1) + (n + 1) := by
            calc
              ((m + n) + 1) + 1 = (1 + (m + n)) + 1 := by rw [Nat.one_add]
              _ = 2 + (m + n) := (Nat.succ_add 1 (m + n)).symm
              _ = (1 + m) + (1 + n) := (two_weight_reorder m n).symm
              _ = (m + 1) + (n + 1) := by rw [Nat.add_comm 1 m, Nat.add_comm 1 n]
          exact Nat.le_of_eq he

theorem intAbs_mul (a b : Int) : intAbs (a * b) = intAbs a * intAbs b := by
  cases a <;> cases b <;> first | rfl | exact Int.natAbs_negOfNat _

theorem dotInt_ternary_bound (c : Nat) (xs vs : List Int) (hlen : xs.length = vs.length)
    (hx : ∀ x ∈ xs, intAbs x ≤ c) (hv : ∀ v ∈ vs, v = -1 ∨ v = 0 ∨ v = 1) :
    intAbs (dotInt xs vs) ≤ nonzeroCount vs * c := by
  induction xs generalizing vs with
  | nil =>
      cases vs with
      | nil => exact Nat.zero_le _
      | cons v vs => cases hlen
  | cons x xs ih =>
      cases vs with
      | nil => cases hlen
      | cons v vs =>
          have hlen' : xs.length = vs.length := Nat.succ.inj hlen
          have hxs : ∀ x' ∈ xs, intAbs x' ≤ c := by
            intro x' hx'
            exact hx x' (List.Mem.tail x hx')
          have hvs : ∀ v' ∈ vs, v' = -1 ∨ v' = 0 ∨ v' = 1 := by
            intro v' hv'
            exact hv v' (List.Mem.tail v hv')
          have ihbound := ih vs hlen' hxs hvs
          have htri := intAbs_add_le (dotInt xs vs) (x * v)
          have hxle : intAbs x ≤ c := hx x (List.Mem.head xs)
          have hvhead := hv v (List.Mem.head vs)
          cases hvhead with
          | inl hm1 =>
              subst v
              have hne : ¬((-1 : Int) = 0) := by intro h; cases h
              unfold dotInt nonzeroCount
              rw [ite_eq_right hne, succ_mul_clean (nonzeroCount vs) c]
              have hmul := intAbs_mul x (-1)
              have hone : intAbs (-1 : Int) = 1 := rfl
              rw [hone, Nat.mul_one] at hmul
              have hx1 : intAbs (x * -1) ≤ c := by
                rw [hmul]
                exact hxle
              exact Nat.le_trans htri (Nat.add_le_add ihbound hx1)
          | inr h01 =>
              cases h01 with
              | inl h0 =>
                  subst v
                  unfold dotInt nonzeroCount
                  rw [ite_eq_left rfl, Int.mul_zero, Int.add_zero]
                  exact ihbound
              | inr h1 =>
                  subst v
                  have hne : ¬((1 : Int) = 0) := by intro h; cases h
                  unfold dotInt nonzeroCount
                  rw [ite_eq_right hne, succ_mul_clean (nonzeroCount vs) c]
                  have hmul := intAbs_mul x 1
                  have hone : intAbs (1 : Int) = 1 := rfl
                  rw [hone, Nat.mul_one] at hmul
                  have hx1 : intAbs (x * 1) ≤ c := by
                    rw [hmul]
                    exact hxle
                  exact Nat.le_trans htri (Nat.add_le_add ihbound hx1)

theorem mul_assoc_clean (a b k : Nat) : (a * b) * k = a * (b * k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, Nat.mul_succ b k, Nat.mul_add, ih]

theorem flat24_scale (c : Nat) : 4 * ((6 * c) * (6 * c)) = (24 * (c * c)) * 6 := by
  calc
    4 * ((6 * c) * (6 * c)) = 4 * ((6 * c) * (c * 6)) :=
      congrArg (fun t => 4 * ((6 * c) * t)) (Nat.mul_comm 6 c)
    _ = (4 * (((6 * c) * c))) * 6 := by
      rw [← mul_assoc_clean (6 * c) c 6, ← mul_assoc_clean 4 ((6 * c) * c) 6]
    _ = (24 * (c * c)) * 6 := by
      rw [mul_assoc_clean 6 c c, ← mul_assoc_clean 4 6 (c * c)]

theorem flat24_hadamard_ceiling (c : Nat) (xs vs : List Int)
    (hxs : xs.length = 24) (hvs : vs.length = 24)
    (hx : ∀ x ∈ xs, intAbs x ≤ c) (hv : ∀ v ∈ vs, v = -1 ∨ v = 0 ∨ v = 1)
    (hsix : nonzeroCount vs = 6) :
    intAbs (dotInt xs vs) ≤ 6 * c ∧
    4 * (intAbs (dotInt xs vs) * intAbs (dotInt xs vs)) ≤ (24 * (c * c)) * 6 := by
  have h := dotInt_ternary_bound c xs vs (hxs.trans hvs.symm) hx hv
  rw [hsix] at h
  exact ⟨h, Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.mul_le_mul h h))
    (Nat.le_of_eq (flat24_scale c))⟩

theorem rowWeightSum_constant (cols : List Nat) (w : Nat) :
    ∀ rows : List (Nat → Bool),
      (∀ row, row ∈ rows → rowWeight row cols = w) →
      rowWeightSum rows cols = rows.length * w := by
  intro rows
  induction rows with
  | nil =>
      intro h
      exact (Nat.zero_mul w).symm
  | cons row rows ih =>
      intro h
      have hhead : rowWeight row cols = w := h row (List.Mem.head rows)
      have htail : ∀ r, r ∈ rows → rowWeight r cols = w := by
        intro r hr
        exact h r (List.Mem.tail row hr)
      have ihh := ih htail
      calc
        rowWeightSum (row :: rows) cols = rowWeightSum rows cols + rowWeight row cols := rfl
        _ = rows.length * w + w := by rw [ihh, hhead]
        _ = (rows.length + 1) * w := (succ_mul_clean rows.length w).symm
        _ = (row :: rows).length * w := rfl

theorem colDegreeSum_bounded (rows : List (Nat → Bool)) (d : Nat) :
    ∀ cols : List Nat,
      (∀ c, c ∈ cols → colDegree rows c ≤ d) →
      colDegreeSum rows cols ≤ cols.length * d := by
  intro cols
  induction cols with
  | nil =>
      intro h
      exact Nat.zero_le (0 * d)
  | cons c cols ih =>
      intro h
      have hhead : colDegree rows c ≤ d := h c (List.Mem.head cols)
      have htail : ∀ z, z ∈ cols → colDegree rows z ≤ d := by
        intro z hz
        exact h z (List.Mem.tail c hz)
      have ihh := ih htail
      have hs := Nat.add_le_add ihh hhead
      calc
        colDegreeSum rows (c :: cols) = colDegreeSum rows cols + colDegree rows c := rfl
        _ ≤ cols.length * d + d := hs
        _ = (cols.length + 1) * d := (succ_mul_clean cols.length d).symm
        _ = (c :: cols).length * d := rfl

theorem incidenceUniformBound (rows : List (Nat → Bool)) (cols : List Nat) (w d : Nat)
    (hrows : ∀ row, row ∈ rows → rowWeight row cols = w)
    (hcols : ∀ c, c ∈ cols → colDegree rows c ≤ d) :
    rows.length * w ≤ cols.length * d := by
  have hrw := rowWeightSum_constant cols w rows hrows
  have hcd := colDegreeSum_bounded rows d cols hcols
  have hdc := incidenceDoubleCount rows cols
  rw [← hdc] at hcd
  rw [hrw] at hcd
  exact hcd


theorem nat_sum_component_eq_right (A h B d : Nat)
    (hsum : A + h = B + d) (hA : A ≤ B) (hh : h ≤ d) : h = d := by
  have h1 : B + d ≤ B + h := by
    have hs : B + d ≤ A + h := Nat.le_of_eq hsum.symm
    have hc : A + h ≤ B + h := Nat.add_le_add_right hA h
    exact Nat.le_trans hs hc
  have hdh : d ≤ h := addLeLeftCancel B d h h1
  exact Nat.le_antisymm hh hdh

theorem nat_sum_component_eq_left (A h B d : Nat)
    (hsum : A + h = B + d) (hA : A ≤ B) (hh : h ≤ d) : A = B := by
  have h1 : B + d ≤ A + d := by
    have hs : B + d ≤ A + h := Nat.le_of_eq hsum.symm
    have hc : A + h ≤ A + d := Nat.add_le_add_left hh A
    exact Nat.le_trans hs hc
  have hBA : B ≤ A := addLeRightCancel B A d h1
  exact Nat.le_antisymm hA hBA

theorem mul6_le_552_bound (m : Nat) (h : m * 6 ≤ 552) : m ≤ 92 := by
  cases Nat.lt_or_ge m 93 with
  | inl hlt => exact Nat.le_of_lt_succ hlt
  | inr hge =>
      have hm : 93 * 6 ≤ m * 6 := Nat.mul_le_mul_right 6 hge
      have hb : 558 ≤ 552 := Nat.le_trans hm h
      exact False.elim ((by decide : ¬ 558 ≤ 552) hb)

theorem mul6_le_528_bound (m : Nat) (h : m * 6 ≤ 528) : m ≤ 88 := by
  cases Nat.lt_or_ge m 89 with
  | inl hlt => exact Nat.le_of_lt_succ hlt
  | inr hge =>
      have hm : 89 * 6 ≤ m * 6 := Nat.mul_le_mul_right 6 hge
      have hb : 534 ≤ 528 := Nat.le_trans hm h
      exact False.elim ((by decide : ¬ 534 ≤ 528) hb)

theorem mul5_le_115_bound (m : Nat) (h : m * 5 ≤ 115) : m ≤ 23 := by
  cases Nat.lt_or_ge m 24 with
  | inl hlt => exact Nat.le_of_lt_succ hlt
  | inr hge =>
      have hm : 24 * 5 ≤ m * 5 := Nat.mul_le_mul_right 5 hge
      have hb : 120 ≤ 115 := Nat.le_trans hm h
      exact False.elim ((by decide : ¬ 120 ≤ 115) hb)

theorem mul4_le_22_bound (m : Nat) (h : m * 4 ≤ 22) : m ≤ 5 := by
  cases Nat.lt_or_ge m 6 with
  | inl hlt => exact Nat.le_of_lt_succ hlt
  | inr hge =>
      have hm : 6 * 4 ≤ m * 4 := Nat.mul_le_mul_right 4 hge
      have hb : 24 ≤ 22 := Nat.le_trans hm h
      exact False.elim ((by decide : ¬ 24 ≤ 22) hb)

theorem johnson92_of_degree23 (rows : List (Nat → Bool)) (cols : List Nat)
    (hlen : cols.length = 24)
    (hrows : ∀ row, row ∈ rows → rowWeight row cols = 6)
    (hcols : ∀ c, c ∈ cols → colDegree rows c ≤ 23) :
    rows.length ≤ 92 := by
  have h := incidenceUniformBound rows cols 6 23 hrows hcols
  rw [hlen] at h
  change rows.length * 6 ≤ 552 at h
  exact mul6_le_552_bound rows.length h

theorem johnson88_of_degree22 (rows : List (Nat → Bool)) (cols : List Nat)
    (hlen : cols.length = 24)
    (hrows : ∀ row, row ∈ rows → rowWeight row cols = 6)
    (hcols : ∀ c, c ∈ cols → colDegree rows c ≤ 22) :
    rows.length ≤ 88 := by
  have h := incidenceUniformBound rows cols 6 22 hrows hcols
  rw [hlen] at h
  change rows.length * 6 ≤ 528 at h
  exact mul6_le_528_bound rows.length h

theorem colDegreeSum_saturated (rows : List (Nat → Bool)) (d : Nat) :
    ∀ cols : List Nat,
      (∀ c, c ∈ cols → colDegree rows c ≤ d) →
      colDegreeSum rows cols = cols.length * d →
      ∀ c, c ∈ cols → colDegree rows c = d := by
  intro cols
  induction cols with
  | nil =>
      intro hd heq c hc
      cases hc
  | cons c cs ih =>
      intro hd heq z hz
      have hheadle : colDegree rows c ≤ d := hd c (List.Mem.head cs)
      have htaille : ∀ x, x ∈ cs → colDegree rows x ≤ d := by
        intro x hx
        exact hd x (List.Mem.tail c hx)
      have hsumle := colDegreeSum_bounded rows d cs htaille
      change colDegreeSum rows cs + colDegree rows c = (cs.length + 1) * d at heq
      rw [succ_mul_clean] at heq
      have hhead : colDegree rows c = d :=
        nat_sum_component_eq_right _ _ _ _ heq hsumle hheadle
      have htail : colDegreeSum rows cs = cs.length * d :=
        nat_sum_component_eq_left _ _ _ _ heq hsumle hheadle
      cases mem_cons_cases hz with
      | inl hzc =>
          subst z
          exact hhead
      | inr hzs =>
          exact ih htaille htail z hzs

theorem colDegree5_saturated23 (rows : List (Nat → Bool)) (cols : List Nat)
    (hrlen : rows.length = 23) (hclen : cols.length = 23)
    (hrows : ∀ row, row ∈ rows → rowWeight row cols = 5)
    (hcols : ∀ c, c ∈ cols → colDegree rows c ≤ 5) :
    ∀ c, c ∈ cols → colDegree rows c = 5 := by
  have hrow := rowWeightSum_constant cols 5 rows hrows
  have hdouble := incidenceDoubleCount rows cols
  rw [hrlen] at hrow
  change rowWeightSum rows cols = 115 at hrow
  have hcolsum : colDegreeSum rows cols = cols.length * 5 := by
    rw [← hdouble, hrow, hclen]
  exact colDegreeSum_saturated rows 5 cols hcols hcolsum

theorem johnson23_of_degree5 (rows : List (Nat → Bool)) (cols : List Nat)
    (hlen : cols.length = 23)
    (hrows : ∀ row, row ∈ rows → rowWeight row cols = 5)
    (hcols : ∀ c, c ∈ cols → colDegree rows c ≤ 5) :
    rows.length ≤ 23 := by
  have h := incidenceUniformBound rows cols 5 5 hrows hcols
  rw [hlen] at h
  change rows.length * 5 ≤ 115 at h
  exact mul5_le_115_bound rows.length h

theorem disjointWeight4_bound5 (rows : List (Nat → Bool)) (cols : List Nat)
    (hlen : cols.length = 22)
    (hrows : ∀ row, row ∈ rows → rowWeight row cols = 4)
    (hcols : ∀ c, c ∈ cols → colDegree rows c ≤ 1) :
    rows.length ≤ 5 := by
  have h := incidenceUniformBound rows cols 4 1 hrows hcols
  rw [hlen] at h
  change rows.length * 4 ≤ 22 at h
  exact mul4_le_22_bound rows.length h


theorem map_append_clean (f : α → β) :
    ∀ xs ys : List α, (xs ++ ys).map f = xs.map f ++ ys.map f := by
  intro xs
  induction xs with
  | nil => intro ys; rfl
  | cons x xs ih =>
      intro ys
      exact congrArg (fun zs => f x :: zs) (ih ys)

theorem natSum_append_clean :
    ∀ xs ys : List Nat, natSum (xs ++ ys) = natSum xs + natSum ys := by
  intro xs
  induction xs with
  | nil =>
      intro ys
      exact (Nat.zero_add (natSum ys)).symm
  | cons x xs ih =>
      intro ys
      calc
        natSum ((x :: xs) ++ ys) = natSum (xs ++ ys) + x := rfl
        _ = (natSum xs + natSum ys) + x := by rw [ih ys]
        _ = (natSum xs + x) + natSum ys := Nat.add_right_comm (natSum xs) (natSum ys) x
        _ = natSum (x :: xs) + natSum ys := rfl

def countNat (f : Nat → Bool) (cols : List Nat) : Nat :=
  natSum (cols.map fun c => bit (f c))

theorem countNat_append (f : Nat → Bool) (xs ys : List Nat) :
    countNat f (xs ++ ys) = countNat f xs + countNat f ys := by
  unfold countNat
  rw [map_append_clean, natSum_append_clean]

theorem countNat_delete_split (f : Nat → Bool) (pre : List Nat) (j : Nat) (post : List Nat) :
    countNat f (pre ++ j :: post) = countNat f (pre ++ post) + bit (f j) := by
  calc
    countNat f (pre ++ j :: post) = countNat f pre + countNat f (j :: post) :=
      countNat_append f pre (j :: post)
    _ = countNat f pre + (countNat f post + bit (f j)) := rfl
    _ = (countNat f pre + countNat f post) + bit (f j) :=
      (Nat.add_assoc (countNat f pre) (countNat f post) (bit (f j))).symm
    _ = countNat f (pre ++ post) + bit (f j) := by
      rw [countNat_append f pre post]

theorem rowWeight_delete_split (row : Nat → Bool) (pre : List Nat) (j : Nat) (post : List Nat) :
    rowWeight row (pre ++ j :: post) = rowWeight row (pre ++ post) + bit (row j) :=
  countNat_delete_split row pre j post

def overlapRows (row1 row2 : Nat → Bool) (cols : List Nat) : Nat :=
  countNat (fun c => row1 c && row2 c) cols

theorem overlap_delete_split (row1 row2 : Nat → Bool) (pre : List Nat) (j : Nat) (post : List Nat) :
    overlapRows row1 row2 (pre ++ j :: post) =
      overlapRows row1 row2 (pre ++ post) + bit (row1 j && row2 j) :=
  countNat_delete_split (fun c => row1 c && row2 c) pre j post

theorem mem_of_mem_filterB {α} (p : α → Bool) {x : α} :
    ∀ {xs : List α}, x ∈ filterB p xs → x ∈ xs := by
  intro xs
  induction xs with
  | nil => intro hx; cases hx
  | cons y ys ih =>
      intro hx
      unfold filterB at hx
      by_cases hy : p y = true
      · rw [hy] at hx
        cases mem_cons_cases hx with
        | inl hxy => exact hxy.symm ▸ List.Mem.head ys
        | inr hxs => exact List.Mem.tail y (ih hxs)
      · generalize hpy : p y = py
        cases py
        · rw [hpy] at hx
          exact List.Mem.tail y (ih hx)
        · exact False.elim (hy hpy)

theorem rows_containing_length (j : Nat) :
    ∀ rows : List (Nat → Bool),
      (filterB (fun row => row j) rows).length = colDegree rows j := by
  intro rows
  induction rows with
  | nil => rfl
  | cons row rows ih =>
      unfold filterB colDegree
      by_cases hr : row j = true
      · rw [ite_eq_left hr]
        change (filterB (fun row => row j) rows).length + 1 = colDegree rows j + bit (row j)
        rw [hr]
        exact congrArg Nat.succ ih
      · rw [ite_eq_right hr]
        change (filterB (fun row => row j) rows).length = colDegree rows j + bit (row j)
        generalize hj : row j = bj
        cases bj
        · exact ih
        · exact False.elim (hr hj)

theorem length_filterB_split {α} (p : α → Bool) :
    ∀ xs : List α,
      xs.length = (filterB p xs).length + (filterB (fun x => !(p x)) xs).length := by
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      unfold filterB
      by_cases hp : p x = true
      · rw [ite_eq_left hp]
        have hnp : ¬ ((!(p x)) = true) := by
          intro hn
          rw [hp] at hn
          cases hn
        rw [ite_eq_right hnp]
        calc
          (x :: xs).length = ((filterB p xs).length +
              (filterB (fun x => !(p x)) xs).length) + 1 :=
                congrArg Nat.succ ih
          _ = ((filterB p xs).length + 1) + (filterB (fun x => !(p x)) xs).length :=
                (Nat.add_right_comm (filterB p xs).length 1
                  (filterB (fun x => !(p x)) xs).length).symm
      · have hnp : (!(p x)) = true := by
          generalize hpx : p x = px
          cases px
          · rfl
          · exact False.elim (hp hpx)
        rw [ite_eq_right hp, ite_eq_left hnp]
        calc
          (x :: xs).length = ((filterB p xs).length +
              (filterB (fun x => !(p x)) xs).length) + 1 :=
                congrArg Nat.succ ih
          _ = (filterB p xs).length + ((filterB (fun x => !(p x)) xs).length + 1) :=
                (Nat.add_assoc (filterB p xs).length
                  (filterB (fun x => !(p x)) xs).length 1).symm

theorem rows_length_degree_ext_split (j : Nat) :
    ∀ rows : List (Nat → Bool),
      rows.length = colDegree rows j + (filterB (fun r => !(r j)) rows).length := by
  intro rows
  calc
    rows.length = (filterB (fun r => r j) rows).length +
        (filterB (fun r => !(r j)) rows).length :=
      length_filterB_split (fun r => r j) rows
    _ = colDegree rows j + (filterB (fun r => !(r j)) rows).length := by
      rw [rows_containing_length j rows]

theorem johnson88_conditional_extension (rows : List (Nat → Bool)) (cols : List Nat) (j : Nat)
    (hj : j ∈ cols)
    (hmax : ∀ c, c ∈ cols → colDegree rows c ≤ colDegree rows j)
    (hlen : cols.length = 24)
    (hrows : ∀ row, row ∈ rows → rowWeight row cols = 6)
    (hbranch : colDegree rows j ≤ 22 ∨
      (colDegree rows j = 23 ∧
        (filterB (fun r => !(r j)) rows).length ≤ 65)) :
    rows.length ≤ 88 := by
  have hself : colDegree rows j ≤ colDegree rows j := hmax j hj
  cases hbranch with
  | inl hlow =>
      have hcols : ∀ c, c ∈ cols → colDegree rows c ≤ 22 := by
        intro c hc
        exact Nat.le_trans (hmax c hc) hlow
      exact johnson88_of_degree22 rows cols hlen hrows hcols
  | inr hhigh =>
      cases hhigh with
      | intro hdeg hext =>
          have hsplit := rows_length_degree_ext_split j rows
          rw [hdeg] at hsplit
          have hle := Nat.add_le_add_left hext 23
          rw [← hsplit] at hle
          exact hle

theorem filter_pairwise_preserve (rows : List (Nat → Bool)) (j : Nat) (bound : Nat) (cols : List Nat) :
    (∀ row1 row2, row1 ∈ rows → row2 ∈ rows → row1 ≠ row2 →
      overlapRows row1 row2 cols ≤ bound) →
    (∀ row1 row2, row1 ∈ filterB (fun row => row j) rows →
      row2 ∈ filterB (fun row => row j) rows → row1 ≠ row2 →
      overlapRows row1 row2 cols ≤ bound) := by
  intro hall row1 row2 h1 h2 hne
  exact hall row1 row2 (mem_of_mem_filterB _ h1) (mem_of_mem_filterB _ h2) hne


theorem add_one_le_two_cancel (x : Nat) (h : x + 1 ≤ 2) : x ≤ 1 :=
  Nat.le_of_succ_le_succ h

theorem add_one_le_one_cancel (x : Nat) (h : x + 1 ≤ 1) : x ≤ 0 :=
  Nat.le_of_succ_le_succ h

theorem link_weight6_drop (row : Nat → Bool) (pre : List Nat) (j : Nat) (post : List Nat)
    (hw : rowWeight row (pre ++ j :: post) = 6) (hj : row j = true) :
    rowWeight row (pre ++ post) = 5 := by
  have e := rowWeight_delete_split row pre j post
  rw [hw, hj] at e
  exact Nat.succ.inj e.symm

theorem link_weight5_drop (row : Nat → Bool) (pre : List Nat) (j : Nat) (post : List Nat)
    (hw : rowWeight row (pre ++ j :: post) = 5) (hj : row j = true) :
    rowWeight row (pre ++ post) = 4 := by
  have e := rowWeight_delete_split row pre j post
  rw [hw, hj] at e
  exact Nat.succ.inj e.symm

theorem link_overlap2_drop (row1 row2 : Nat → Bool) (pre : List Nat) (j : Nat) (post : List Nat)
    (ho : overlapRows row1 row2 (pre ++ j :: post) ≤ 2)
    (hj1 : row1 j = true) (hj2 : row2 j = true) :
    overlapRows row1 row2 (pre ++ post) ≤ 1 := by
  have e := overlap_delete_split row1 row2 pre j post
  rw [e, hj1, hj2] at ho
  exact add_one_le_two_cancel _ ho

theorem link_overlap1_drop (row1 row2 : Nat → Bool) (pre : List Nat) (j : Nat) (post : List Nat)
    (ho : overlapRows row1 row2 (pre ++ j :: post) ≤ 1)
    (hj1 : row1 j = true) (hj2 : row2 j = true) :
    overlapRows row1 row2 (pre ++ post) ≤ 0 := by
  have e := overlap_delete_split row1 row2 pre j post
  rw [e, hj1, hj2] at ho
  exact add_one_le_one_cancel _ ho


theorem certifiedParityDecoder (x : Int6Tuple) (maximum : Int) (witness : Sign6)
    (hwitness_even : parity6Even witness)
    (hwitness_score : score6 x witness = maximum)
    (hcertificate : allB (fun s => decide (score6 x s ≤ maximum)) evenSign6Enum = true) :
    score6 x witness = maximum ∧
      parity6Even witness ∧
      ∀ s : Sign6, parity6Even s → score6 x s ≤ maximum := by
  constructor
  · exact hwitness_score
  · constructor
    · exact hwitness_even
    · intro s hs
      exact of_decide_eq_true (allB_mem (fun s => decide (score6 x s ≤ maximum))
        hcertificate (evenSign6Mem s hs))

theorem decoderExampleOptimal_certified :
    score6 decoderExampleInput decoderExampleWitness = 19 ∧
      parity6Even decoderExampleWitness ∧
      ∀ s : Sign6, parity6Even s → score6 decoderExampleInput s ≤ 19 :=
  certifiedParityDecoder decoderExampleInput 19 decoderExampleWitness
    decoderExampleWitness_even decoderExampleWitness_score decoderExampleFiniteUpper
end CWC
