import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace DistinctSpectrumProduct

/-- Scalar-free projective orbit counts supply the integer normalized higher moment. -/
theorem projective_moment (q N b u v M : ℤ) (hq : 1 < q)
    (solutions : N=1+(q-1)*u) (powerCount : b=1+(q-1)*v)
    (fourier : q^2*N = q^2*b+(q-1)*M) : M=q^2*(u-v) := by
  rw [solutions, powerCount] at fourier
  have h : (q-1)*(M-q^2*(u-v))=0 := by linear_combination -fourier
  have hz := (mul_eq_zero.mp h).resolve_left (by omega)
  linarith

/-- Every distinct nonzero root is killed by the annihilator; higher power sums
are integral multiples of q².  Converting the complex identity back to ℤ
then gives an explicit quotient for the constant term. -/
theorem product_from_spectrum {ι : Type*} [Fintype ι] (W : ι → ℂ)
    (q c0 : ℤ) (hq : q ≠ 0) (n : ℕ) (c normalized : ℕ → ℤ)
    (first : ∑ a, W a = (q : ℂ))
    (higher : ∀ i ∈ Finset.range n,
      ∑ a, W a^(i+2) = (q : ℂ)^2 * (normalized i : ℂ))
    (annihilator : ∀ a, (c0 : ℂ)*W a +
      ∑ i ∈ Finset.range n, (c i : ℂ)*W a^(i+2) = 0) :
    q ∣ c0 := by
  classical
  have total : (∑ a, ((c0 : ℂ)*W a +
      ∑ i ∈ Finset.range n, (c i : ℂ)*W a^(i+2))) = 0 := by
    simp [annihilator]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, first, Finset.sum_comm] at total
  have inner : ∀ i ∈ Finset.range n,
      (∑ a, (c i : ℂ)*W a^(i+2)) =
      (q : ℂ)^2*((c i : ℂ)*(normalized i : ℂ)) := by
    intro i hi
    rw [← Finset.mul_sum, higher i hi]
    ring
  rw [Finset.sum_congr rfl inner, ← Finset.mul_sum] at total
  have integerIdentity : c0*q + q^2*(∑ i ∈ Finset.range n, c i*normalized i) = 0 := by
    exact_mod_cast total
  refine ⟨-(∑ i ∈ Finset.range n, c i*normalized i), ?_⟩
  have factored : q*(c0+q*(∑ i ∈ Finset.range n, c i*normalized i))=0 := by
    linear_combination integerIdentity
  have hz := (mul_eq_zero.mp factored).resolve_left hq
  linarith

/-- Integer coefficient extraction from the graph projection. -/
theorem graph_coefficient (q p0 pq entry tail : ℤ)
    (projection : pq=q*entry) (evaluation : pq=p0+q*tail) : q ∣ p0 := by
  refine ⟨entry-tail, ?_⟩
  linear_combination projection - evaluation

end DistinctSpectrumProduct
