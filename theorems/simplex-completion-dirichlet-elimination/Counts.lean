import Arithmetic

/-!
Counting distinct regular placements in compatible finite chains.

A host fixes one graph, one length assignment and one direct-motion chart.
The types of hosts and regular placements are external geometric inputs.
The lemmas below construct finite injections without any enumeration of
the entire realization space. In particular, the two missing distances
are different from the four choices of ordered height signs.
-/
namespace SimplexCompletion.Counts
open CoreInit
set_option genInjectivity false
set_option genSizeOf false

/-- Divide an index into a parent and a local branch. The reconstruction
equation avoids any appeal to a quotient or cardinality library. -/
def unpack (m n : Nat) (i : Fin (n*m)) :
    {p : Fin n × Fin m // p.1.val*m + p.2.val = i.val} := by
  induction n with
  | zero =>
    exact False.elim (Nat.not_lt_zero _
      (Nat.lt_of_lt_of_le i.isLt (Nat.le_of_eq (nat_zero_mul m))))
  | succ n ih =>
    exact if h : i.val < n*m then
      let u := ih ⟨i.val,h⟩
      ⟨(⟨u.val.1.val, Nat.lt_of_lt_of_le u.val.1.isLt (Nat.le_succ n)⟩, u.val.2), u.property⟩
    else by
      have e : n*m + (i.val - n*m) = i.val := nat_add_sub_of_le_af (Nat.le_of_not_lt h)
      have lt : i.val - n*m < m := by
        apply nat_le_of_add_le_add_left_af (k := n*m)
        rw [nat_add_succ, e, ← nat_succ_mul]
        exact i.isLt
      exact ⟨(⟨n,Nat.le_refl _⟩, ⟨i.val-n*m,lt⟩), e⟩

def Distinct {α β : Type} (f : α → β) : Prop := ∀ i j, f i = f j → i = j

/-- Separate parent and local labels suffice to obtain n·m distinct points. -/
theorem multiply {α : Type} {n m : Nat} (g : Fin n → Fin m → α)
    (parents : ∀ i j u v, g i u = g j v → i = j)
    (branches : ∀ i, Distinct (g i)) :
    ∃ f : Fin (n*m) → α, Distinct f := by
  refine ⟨fun t => g (unpack m n t).val.1 (unpack m n t).val.2, ?_⟩
  intro s t h
  have hp := parents _ _ _ _ h
  change g (unpack m n s).val.1 (unpack m n s).val.2 =
    g (unpack m n t).val.1 (unpack m n t).val.2 at h
  rw [hp] at h
  have hb := branches _ _ _ h
  apply Fin.ext
  rw [← (unpack m n s).property, ← (unpack m n t).property, hp, hb]

/-- Catalogs may be different at each stage. Only the chosen compatible
hosts and regular placements have to support the next attachment. -/
structure Catalog where
  Host : Nat → Type
  Regular : {n : Nat} → Host n → Type

def Has (C : Catalog) (n count : Nat) : Prop :=
  ∃ X : C.Host n, ∃ f : Fin count → C.Regular X, Distinct f

/-- Two independent signs at the base. Regularity and separation in the
chosen chart have to be supplied by the geometric construction. -/
def SignBase (C : Catalog) : Prop :=
  ∃ X : C.Host 5, ∃ f : Fin 2 → Fin 2 → C.Regular X,
    (∀ i j u v, f i u = f j v → i = j) ∧ (∀ i, Distinct (f i))

theorem fourSigns {C : Catalog} (base : SignBase C) : Has C 5 4 := by
  obtain ⟨X,f,hp,hb⟩ := base
  exact ⟨X, multiply f hp hb⟩

/-- All parent placements have extensions in one common new host. Forgetting
the attached vertices recovers the parent, and labels distinguish extensions
of a fixed parent. No inequality about a global maximum is assumed. -/
def Extension (C D : Catalog) (vertices choices : Nat) : Prop :=
  ∀ {n count : Nat} (X : C.Host n) (f : Fin count → C.Regular X), Distinct f →
    ∃ Y : D.Host (n+vertices), ∃ forget : D.Regular Y → C.Regular X,
    ∃ g : Fin count → Fin choices → D.Regular Y,
      (∀ i u, forget (g i u) = f i) ∧ (∀ i, Distinct (g i))

variable {C D : Catalog} {n count vertices choices : Nat}

theorem attach (step : Extension C D vertices choices) (old : Has C n count) :
    Has D (n+vertices) (count*choices) := by
  obtain ⟨X,f,hf⟩ := old
  obtain ⟨Y,forget,g,restrict,branches⟩ := step X f hf
  refine ⟨Y, multiply g ?_ branches⟩
  intro i j u v h
  apply hf
  exact (restrict i u).symm.trans ((congrArg forget h).trans (restrict j v))

theorem reflection (step : Extension C D 1 2) (old : Has C n count) :
    Has D (n+1) (count*2) := attach step old

theorem fourVertex (step : Extension C D 4 64) (old : Has C n count) :
    Has D (n+4) (count*64) := attach step old

theorem fiveVertex (step : Extension C D 5 144) (old : Has C n count) :
    Has D (n+5) (count*144) := attach step old

/-- Induction needs a compatible chain only up to the requested finite length. -/
theorem iterate (F : Nat → Catalog) (k : Nat) (base : Has (F 0) n count)
    (steps : ∀ i, i < k → Extension (F i) (F (i+1)) vertices choices) :
    Has (F k) (n+vertices*k) (count*choices^k) := by
  induction k with
  | zero =>
    rw [nat_mul_zero, nat_add_zero, nat_pow_zero_af, nat_mul_one]
    exact base
  | succ k ih =>
    have prior := ih (fun i hi => steps i (Nat.lt_of_lt_of_le hi (Nat.le_succ k)))
    rw [nat_mul_succ, ← nat_add_assoc, nat_pow_succ_af, ← nat_mul_assoc_af]
    exact attach (steps k (Nat.le_refl _)) prior

/-- Conditional direct-motion bound. The external certificates must establish
a four-sign base, simultaneous regular extensions for the selected blocks,
and that R bounds the sizes of finite families on each final host. -/
theorem branching (R : Nat → Nat) (F : Nat → Nat → Nat → Catalog) (k j r : Nat)
    (base : SignBase (F 0 0 0))
    (blocks₄ : ∀ i, i < k → Extension (F i 0 0) (F (i+1) 0 0) 4 64)
    (blocks₅ : ∀ i, i < j → Extension (F k i 0) (F k (i+1) 0) 5 144)
    (mirrors : ∀ i, i < r → Extension (F k j i) (F k j (i+1)) 1 2)
    (capacity : ∀ n c, Has (F k j r) n c → c ≤ R n) :
    R (5 + 4*k + 5*j + r) ≥ 4 * 64^k * 144^j * 2^r := by
  have h₄ := iterate (fun i => F i 0 0) k (fourSigns base) blocks₄
  have h₅ := iterate (fun i => F k i 0) j h₄ blocks₅
  have h₂ := iterate (F k j) r h₅ mirrors
  rw [nat_one_mul] at h₂
  exact capacity _ _ h₂

end SimplexCompletion.Counts
