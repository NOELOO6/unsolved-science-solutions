import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

namespace SeparatorKernel

variable {α : Type*} [DecidableEq α]

/-- Boolean-lattice difference table on a separator F. Each additional atom
subtracts the upper summand. Summing the two resulting branches reconstructs
the transform restricted to the remaining atoms. -/
def diff (q : Finset α → ℚ) (s : Finset α) : List α → ℚ
  | [] => q s
  | a::xs => diff q s xs - diff q (insert a s) xs

private theorem sumBranches (q : Finset α → ℚ) (s : Finset α) (a : α) (xs : List α) :
    diff q s (a::xs) + diff q (insert a s) xs = diff q s xs := by
  simp [diff]

/-- Sum over all supersets of a fixed test, represented by binary
include/exclude choices on the other atoms. The mass in each leaf of this
sum is the finite difference over exactly the atoms left out. -/
def zetaLeaves (q : Finset α → ℚ) (s : Finset α) :
    List α → List α → ℚ
  | [],outside => diff q s outside
  | a::xs,outside => zetaLeaves q s xs (a::outside) +
      zetaLeaves q (insert a s) xs outside

theorem inversion (q : Finset α → ℚ) (s : Finset α) (free outside : List α) :
    zetaLeaves q s free outside = diff q s outside := by
  induction free generalizing s outside with
  | nil => rfl
  | cons a xs ih =>
    rw [zetaLeaves,ih,ih,sumBranches]

/-- Multiplication of finite focal inclusion tails recovers the raw
D-composition commonality after separator inversion. -/
theorem factorTails {ι κ : Type*} (f : Finset ι) (g : Finset κ)
    (a : ι → ℚ) (b : κ → ℚ) (sep : ℚ) :
    (∑ i ∈ f, ∑ j ∈ g, a i*b j*sep) =
      (∑ i ∈ f, a i)*(∑ j ∈ g, b j)*sep := by
  calc
    _ = (∑ i ∈ f, a i * (∑ j ∈ g, b j)) * sep := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum, Finset.sum_mul]
    _ = _ := by
      congr 1
      rw [Finset.sum_mul]

end SeparatorKernel
