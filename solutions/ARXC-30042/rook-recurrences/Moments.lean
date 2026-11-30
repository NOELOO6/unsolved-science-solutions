import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

namespace RookRecurrences

/-- The factorial moment of a coefficient list beginning at exponent k. -/
def moment (k : Nat) : List ℚ → ℚ
  | [] => 0
  | c :: cs => c * (k.factorial : ℚ) + moment (k+1) cs

def differentiated (k : Nat) : List ℚ → List ℚ
  | [] => []
  | c :: cs => (k : ℚ) * c :: differentiated (k+1) cs

theorem factorial_step (cs : List ℚ) (s : Nat) :
    moment s (differentiated (s+1) cs) = moment (s+1) cs := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    simp only [differentiated, moment, ih, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    ring

/-- Algebraic integration by parts, for every polynomial coefficient list. -/
theorem by_parts (c : ℚ) (cs : List ℚ) :
    moment 0 (differentiated 1 cs) = moment 0 (c :: cs) - c := by
  rw [factorial_step cs 0]
  simp [moment]

/-- A bounded-degree polynomial row checked at distinct nodes vanishes for
every argument. Applying it to any moment state proves the scalar residual. -/
theorem row_certificate {d : Nat} (rows : Fin d → Polynomial ℚ)
    (nodes : Finset ℚ) (small : ∀ j, (rows j).natDegree < nodes.card)
    (checked : ∀ j, ∀ x ∈ nodes, (rows j).eval x = 0)
    (n : ℚ) (state : Fin d → ℚ) (den residual : ℚ) (hd : den ≠ 0)
    (cleared : den * residual = ∑ j, (rows j).eval n * state j) :
    residual = 0 := by
  have zero : ∀ j, rows j = 0 := fun j =>
    (rows j).eq_zero_of_natDegree_lt_card_of_eval_eq_zero' nodes (checked j) (small j)
  have h : den * residual = 0 := by simpa [zero] using cleared
  exact (mul_eq_zero.mp h).resolve_left hd

end RookRecurrences
