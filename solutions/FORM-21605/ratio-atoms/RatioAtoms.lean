import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace RatioAtoms

/-- Subtracting the same Turan-Kubilius center at the two shifted inputs. -/
theorem centeredShift (a b m : ℝ) :
    (a-b)^2 ≤ 2*((a-m)^2 + (b-m)^2) := by
  nlinarith [sq_nonneg (a+b-2*m)]

/-- The nonzero local valuation law, including a shift divisible by p^b.
The positive tail beyond j is obtained by telescoping this identity. -/
theorem localMass (p : ℝ) (hp : 1 < p) (b j : ℕ) :
    (1/p)^b * ((1/p)^j - (1/p)^(j+1)) =
    (1/p)^b * (1-1/p) * (1/p)^j := by
  rw [pow_succ]
  ring

theorem totalMass (p : ℝ) (hp : 1 < p) (b : ℕ) :
    (1-2*(1/p)^(b+1)) + 2*((1/p)^b/p) = 1 := by
  rw [pow_succ]
  ring

/-- Equal signed sums of strictly positive weights form an antichain.
Here the inclusion is written as adjoining the nonempty list of extra weights. -/
theorem positiveList (xs : List ℝ) (hn : xs ≠ [])
    (hp : ∀ a ∈ xs, 0 < a) : 0 < xs.sum := by
  induction xs with
  | nil => exact False.elim (hn rfl)
  | cons h t ih =>
    have hh : 0 < h := hp h (by simp)
    have ht : 0 ≤ t.sum := by
      by_cases he : t = []
      · simp [he]
      · exact le_of_lt (ih he (fun a ha => hp a (by simp [ha])))
    simp only [List.sum_cons]
    linarith

theorem strictFlip (old : ℝ) (extra : List ℝ) (hn : extra ≠ [])
    (hp : ∀ a ∈ extra, 0 < a) : old < old+2*extra.sum := by
  linarith [positiveList extra hn hp]

end RatioAtoms
