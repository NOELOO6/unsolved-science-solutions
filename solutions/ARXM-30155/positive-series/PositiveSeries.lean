import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PositiveSeries

/-- At completed stages, the nonnegative ramp mass is uniformly bounded
and each newly emitted event adds exactly one. This is the boundedness
equivalence that carries FIN into the convergence problem. -/
theorem stage_bounded_iff (events base : ℕ → ℝ)
    (nonneg : ∀ n, 0 ≤ base n) (bounded : ∀ n, base n ≤ 7/4) :
    (∃ B : ℝ, ∀ n, base n + events n ≤ B) ↔
    (∃ B : ℝ, ∀ n, events n ≤ B) := by
  constructor
  · rintro ⟨B, h⟩
    exact ⟨B, fun n => by linarith [nonneg n, h n]⟩
  · rintro ⟨B, h⟩
    exact ⟨B+7/4, fun n => by linarith [bounded n, h n]⟩

/-- Closed baseline tails telescope. Here z is 2^(-j). -/
theorem ramp_tail (j z : ℝ) :
    (3*(j-1)+7)/4*(2*z) - (3*j+7)/4*z = (3*j+1)/4*z := by ring

/-- Summing a length-j linear ramp using the arithmetic progression sum. -/
theorem ramp_mass (j z : ℝ) :
    2*j*(z*(3*j+1)/4) = z*(2*j*j-j*(j-1)/2) := by ring

/-- Boundedness persists when all dyadic bin masses vary between one
half and one times the reference mass. -/
theorem bounded_comparison (exactMass refMass : ℕ → ℝ)
    (lo : ∀ k, refMass k/2 ≤ exactMass k)
    (hi : ∀ k, exactMass k ≤ refMass k) :
    (∃ B : ℝ, ∀ k, exactMass k ≤ B) ↔
    (∃ B : ℝ, ∀ k, refMass k ≤ B) := by
  constructor
  · rintro ⟨B,h⟩
    exact ⟨2*B, fun n => by linarith [lo n, h n]⟩
  · rintro ⟨B,h⟩
    exact ⟨B, fun n => le_trans (hi n) (h n)⟩

/-- Removing any fixed finite prefix preserves a positive fraction of a
growing count bound when the prefix is at most half its target size. -/
theorem discard_prefix (count initial threshold : ℝ) (h : threshold ≤ count)
    (hs : initial ≤ threshold / 2) : threshold / 2 ≤ count-initial := by linarith

end PositiveSeries
