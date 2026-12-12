import Init

/-! Finite witnesses with no analysis assumptions. -/
namespace Gauge.Examples

/-- A raw first-coordinate threshold after exchanging the hidden units.
    Use two equal outgoing coefficients. The unordered pair of responses
    has exactly the same sum on every input. -/
def raw (x : Nat × Nat) := x.1 == 1
def agree (x : Nat × Nat) : Nat := if raw x == raw x.swap then 1 else 0

theorem raw_zero :
    (∀ f : Nat → Nat, f 1 + f 2 = f 2 + f 1) ∧
    agree (1,2) + agree (2,1) = 0 :=
  ⟨fun f => Nat.add_comm (f 1) (f 2), rfl⟩

/-- Products do not separate even positive scalar orthogonal orbits.
    For GL(1), a zero in the left factor is preserved, and conversely. -/
theorem finite_obstructions :
    1*2 = 2*1 ∧ (1:Nat)^2 ≠ 2^2 ∧ 0*1 = 1*0 ∧
    (∀ u : Nat, 0 * u ≠ 1) := by
  refine ⟨rfl, by decide, rfl, ?_⟩
  intro u
  rw [Nat.zero_mul]
  exact fun h => Nat.noConfusion h

/-- Four positive eigenvalues, same first three traces, different determinant. -/
def moments (a b c d : Nat) :=
  (a+b+c+d, a*a+b*b+c*c+d*d, a*a*a+b*b*b+c*c*c+d*d*d)

theorem missing_determinant : moments 1 5 8 12 = moments 2 3 10 11 ∧
    1*5*8*12 ≠ 2*3*10*11 := ⟨rfl, by decide⟩

end Gauge.Examples
