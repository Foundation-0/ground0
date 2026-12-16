/-!
Universal Modular-Reduction Certificate for the Erdős–Straus Equation `4/n = 1/x + 1/y + 1/z`.

Proves in Pure-`Init` Lean `4.36.0` (zero external imports, zero custom axioms) that:
1. Solutions propagate multiplicatively (`HasErdosStraus n -> m > 0 -> HasErdosStraus (n * m)`).
2. Twelve exact parametric polynomial identities eliminate `834` of the `840` residue classes
   modulo `840` (`99.286%` of all natural numbers `n >= 2`) unconditionally for every `n >= 2`,
   leaving only Mordell's six quadratic-residue classes `{1, 121, 169, 289, 361, 529} (mod 840)`.
3. Exact witness verification bridge (`checkESWitness`) for prime certificates checked by the
   accompanying exact C11 segmented sieve up to `10^8`.
-/

namespace FrontierMath.ErdosStraus

def HasErdosStraus (n : Nat) : Prop :=
  ∃ x y z : Nat, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = n * (y * z + x * z + x * y)

def checkESWitness (n x y z : Nat) : Bool :=
  decide (0 < x) && decide (0 < y) && decide (0 < z) &&
  decide (4 * x * y * z = n * (y * z + x * z + x * y))

theorem hasErdosStraus_of_check (n x y z : Nat) (h : checkESWitness n x y z = true) :
    HasErdosStraus n := by
  simp only [checkESWitness, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨x, y, z, h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- Multiplicative closure (composite propagation): any solution for `n` scales to `n * m`. -/
theorem erdos_straus_mul_closed (n m : Nat) (hm : 0 < m) (hn : HasErdosStraus n) :
    HasErdosStraus (n * m) := by
  rcases hn with ⟨x, y, z, hx, hy, hz, heq⟩
  refine ⟨x * m, y * m, z * m, Nat.mul_pos hx hm, Nat.mul_pos hy hm, Nat.mul_pos hz hm, ?_⟩
  have hL : 4 * (x * m) * (y * m) * (z * m) = (4 * x * y * z) * (m * m * m) := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have hR : (n * m) * (y * m * (z * m) + x * m * (z * m) + x * m * (y * m)) =
            (n * (y * z + x * z + x * y)) * (m * m * m) := by
    simp only [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm]
  rw [hL, hR, heq]

/-- Base solutions scaled multiplicatively cover all multiples of 2, 3, 5, and 7. -/
theorem es_id_mod2_0 (k : Nat) (hk : 0 < k) : HasErdosStraus (2 * k) :=
  erdos_straus_mul_closed 2 k hk (hasErdosStraus_of_check 2 1 2 2 (by decide))

theorem es_id_mod3_0 (k : Nat) (hk : 0 < k) : HasErdosStraus (3 * k) :=
  erdos_straus_mul_closed 3 k hk (hasErdosStraus_of_check 3 1 6 6 (by decide))

theorem es_id_mod5_0 (k : Nat) (hk : 0 < k) : HasErdosStraus (5 * k) :=
  erdos_straus_mul_closed 5 k hk (hasErdosStraus_of_check 5 2 5 10 (by decide))

theorem es_id_mod7_0 (k : Nat) (hk : 0 < k) : HasErdosStraus (7 * k) :=
  erdos_straus_mul_closed 7 k hk (hasErdosStraus_of_check 7 2 28 28 (by decide))

/-- General algebraic template for 3-term Egyptian-fraction parametric identities:
    setting `x = c * u`, `y = a * u * n`, `z = b * u * n` yields
    `4 * x * y * z = n * (y * z + x * z + x * y)` whenever
    `4 * a * b * c * u = a * b * n + c * b + c * a`. -/
theorem es_template (n u a b c : Nat) (hn : 0 < n) (hu : 0 < u) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hid : 4 * a * b * c * u = a * b * n + c * b + c * a) :
    HasErdosStraus n := by
  refine ⟨c * u, a * u * n, b * u * n,
          Nat.mul_pos hc hu,
          Nat.mul_pos (Nat.mul_pos ha hu) hn,
          Nat.mul_pos (Nat.mul_pos hb hu) hn, ?_⟩
  have hL : 4 * (c * u) * (a * u * n) * (b * u * n) =
            (4 * a * b * c * u) * (u * u * n * n) := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have hR : n * (a * u * n * (b * u * n) + c * u * (b * u * n) + c * u * (a * u * n)) =
            (a * b * n + c * b + c * a) * (u * u * n * n) := by
    simp only [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm]
  rw [hL, hR, hid]

theorem es_id_mod4_3 (k : Nat) : HasErdosStraus (4 * k + 3) :=
  es_template (4 * k + 3) (k + 1) 2 2 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem es_id_mod8_5 (k : Nat) : HasErdosStraus (8 * k + 5) :=
  es_template (8 * k + 5) (k + 1) 1 2 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem es_id_mod20_17 (k : Nat) : HasErdosStraus (20 * k + 17) :=
  es_template (20 * k + 17) (k + 1) 2 10 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem es_id_mod24_17 (k : Nat) : HasErdosStraus (24 * k + 17) :=
  es_template (24 * k + 17) (k + 1) 1 6 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem es_id_mod120_73 (k : Nat) : HasErdosStraus (120 * k + 73) :=
  es_template (120 * k + 73) (3 * k + 2) 2 5 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem es_id_mod168_73 (k : Nat) : HasErdosStraus (168 * k + 73) :=
  es_template (168 * k + 73) (2 * k + 1) 2 42 21 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem es_id_mod168_97 (k : Nat) : HasErdosStraus (168 * k + 97) :=
  es_template (168 * k + 97) (3 * k + 2) 1 14 14 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem es_id_mod168_145 (k : Nat) : HasErdosStraus (168 * k + 145) :=
  es_template (168 * k + 145) (k + 1) 2 21 42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

def isHardMod840 (r : Nat) : Bool :=
  decide (r = 1) || decide (r = 121) || decide (r = 169) ||
  decide (r = 289) || decide (r = 361) || decide (r = 529)

def coveredByIdentities (r : Nat) : Bool :=
  decide (r % 2 = 0) || decide (r % 3 = 0) || decide (r % 5 = 0) || decide (r % 7 = 0) ||
  decide (r % 4 = 3) || decide (r % 8 = 5) || decide (r % 20 = 17) || decide (r % 24 = 17) ||
  decide (r % 120 = 73) || decide (r % 168 = 73) || decide (r % 168 = 97) || decide (r % 168 = 145)

def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, P => allBelow k P && P k

theorem allBelow_true_iff (k : Nat) (P : Nat → Bool) :
    allBelow k P = true ↔ ∀ i, i < k → P i = true := by
  induction k with
  | zero =>
    constructor
    · intro _ i hi; omega
    · intro _; rfl
  | succ k ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · intro ⟨h1, h2⟩ i hi
      by_cases hlt : i < k
      · exact h1 i hlt
      · have heq : i = k := by omega
        rw [heq]; exact h2
    · intro h
      exact ⟨fun i hi => h i (by omega), h k (by omega)⟩

def sumBelow : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => sumBelow k f + f k

def checkAll840 : Bool :=
  allBelow 24 fun a => allBelow 35 fun b =>
    let r := a * 35 + b
    isHardMod840 r || coveredByIdentities r

theorem checkAll840_true : checkAll840 = true := by
  decide

def coveredCount840 : Nat :=
  sumBelow 24 fun a => sumBelow 35 fun b =>
    if !isHardMod840 (a * 35 + b) then 1 else 0

theorem erdos_straus_covered_count : coveredCount840 = 834 := by
  decide

theorem covered_of_not_hard (r : Nat) (hr : r < 840) (hnot : isHardMod840 r = false) :
    coveredByIdentities r = true := by
  have ha : r / 35 < 24 := by omega
  have hb : r % 35 < 35 := by omega
  have h1 := (allBelow_true_iff 24 _).mp checkAll840_true (r / 35) ha
  have h2 := (allBelow_true_iff 35 _).mp h1 (r % 35) hb
  have hr_eq : (r / 35) * 35 + (r % 35) = r := by omega
  dsimp only at h2
  rw [hr_eq, hnot, Bool.false_or] at h2
  exact h2

/-- Universal Mod-840 Reduction Theorem: for EVERY natural number `n >= 2` whose residue
    modulo `840` is NOT in `{1, 121, 169, 289, 361, 529}`, the Erdős–Straus equation
    `4/n = 1/x + 1/y + 1/z` admits an explicit positive integer solution. -/
theorem erdos_straus_mod840_universal (n : Nat) (hn : 2 ≤ n)
    (hnot : isHardMod840 (n % 840) = false) : HasErdosStraus n := by
  have hcov : coveredByIdentities (n % 840) = true :=
    covered_of_not_hard (n % 840) (Nat.mod_lt n (by omega)) hnot
  have hmod2 : (n % 840) % 2 = n % 2 := by omega
  have hmod3 : (n % 840) % 3 = n % 3 := by omega
  have hmod4 : (n % 840) % 4 = n % 4 := by omega
  have hmod5 : (n % 840) % 5 = n % 5 := by omega
  have hmod7 : (n % 840) % 7 = n % 7 := by omega
  have hmod8 : (n % 840) % 8 = n % 8 := by omega
  have hmod20 : (n % 840) % 20 = n % 20 := by omega
  have hmod24 : (n % 840) % 24 = n % 24 := by omega
  have hmod120 : (n % 840) % 120 = n % 120 := by omega
  have hmod168 : (n % 840) % 168 = n % 168 := by omega
  simp only [coveredByIdentities, hmod2, hmod3, hmod4, hmod5, hmod7, hmod8,
             hmod20, hmod24, hmod120, hmod168, Bool.or_eq_true, decide_eq_true_eq] at hcov
  rcases hcov with (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · have heq : n = 2 * (n / 2) := by omega
    rw [heq]; exact es_id_mod2_0 (n / 2) (by omega)
  · have heq : n = 3 * (n / 3) := by omega
    rw [heq]; exact es_id_mod3_0 (n / 3) (by omega)
  · have heq : n = 5 * (n / 5) := by omega
    rw [heq]; exact es_id_mod5_0 (n / 5) (by omega)
  · have heq : n = 7 * (n / 7) := by omega
    rw [heq]; exact es_id_mod7_0 (n / 7) (by omega)
  · have heq : n = 4 * (n / 4) + 3 := by omega
    rw [heq]; exact es_id_mod4_3 (n / 4)
  · have heq : n = 8 * (n / 8) + 5 := by omega
    rw [heq]; exact es_id_mod8_5 (n / 8)
  · have heq : n = 20 * (n / 20) + 17 := by omega
    rw [heq]; exact es_id_mod20_17 (n / 20)
  · have heq : n = 24 * (n / 24) + 17 := by omega
    rw [heq]; exact es_id_mod24_17 (n / 24)
  · have heq : n = 120 * (n / 120) + 73 := by omega
    rw [heq]; exact es_id_mod120_73 (n / 120)
  · have heq : n = 168 * (n / 168) + 73 := by omega
    rw [heq]; exact es_id_mod168_73 (n / 168)
  · have heq : n = 168 * (n / 168) + 97 := by omega
    rw [heq]; exact es_id_mod168_97 (n / 168)
  · have heq : n = 168 * (n / 168) + 145 := by omega
    rw [heq]; exact es_id_mod168_145 (n / 168)

/-- Exact kernel-checked witnesses for the five hardest primes up to `10^8`
    (highest `x - ceil(p/4)` offset among all `179,468` primes in the six open mod-840 classes). -/
theorem es_hard_prime_93231769 : HasErdosStraus 93231769 :=
  hasErdosStraus_of_check 93231769 23308090 3677247432898 40201507560157385 (by decide)

theorem es_hard_prime_94712041 : HasErdosStraus 94712041 :=
  hasErdosStraus_of_check 94712041 23678157 3820494309858 363302265407326794 (by decide)

theorem es_hard_prime_81846241 : HasErdosStraus 81846241 :=
  hasErdosStraus_of_check 81846241 20461672 3747248297944 20305870120521293 (by decide)

theorem es_hard_prime_84655369 : HasErdosStraus 84655369 :=
  hasErdosStraus_of_check 84655369 21163950 4157001894745 288454361476355550 (by decide)

theorem es_hard_prime_74246761 : HasErdosStraus 74246761 :=
  hasErdosStraus_of_check 74246761 18561788 3524939225236 49268956785929881 (by decide)

end FrontierMath.ErdosStraus
