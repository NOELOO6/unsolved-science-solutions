import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

namespace ZeroSumMultiplicity
open scoped BigOperators

/-- Odd many copies, with every underlying edge used evenly, force an even copy. -/
theorem parity_witness {I A : Type*} [Fintype I] [Fintype A]
    (use : I → A → ℕ) (color half : A → ℕ)
    (pairs : ∀ a, (∑ i, use i a) = 2*half a)
    (oddSize : Fintype.card I % 2 = 1) :
    ∃ i, (∑ a, use i a * color a) % 2 = 0 := by
  classical
  let row := fun i => ∑ a, use i a * color a
  change ∃ i, row i % 2 = 0
  by_contra! h
  have oddRow (i : I) : row i = 2*(row i / 2)+1 := by
    have := h i
    omega
  have evenTotal : (∑ i, row i) = 2*(∑ a, half a * color a) := by
    dsimp [row]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_mul, pairs]
    ring
  have oddTotal : (∑ i, row i) = 2*(∑ i, row i/2) + Fintype.card I := by
    calc
      _ = ∑ i, (2*(row i/2)+1) := Finset.sum_congr rfl (fun i _ => oddRow i)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
  omega

end ZeroSumMultiplicity
