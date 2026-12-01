import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ZeroLevelDensity

theorem satellite_zero :
    2 * Real.cos (2 * Real.pi * (3/4) * (1/3)) = 0 := by
  rw [show 2 * Real.pi * (3/4) * (1/3) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  norm_num

theorem contraction_budget :
    51200 * (1/1000000 : ℝ) / (1 - 16/1000000) < 52/1000 ∧
    8400/1000000000000 + (52/1000 : ℝ) / 1000000 < 1/1000000 := by norm_num

/-- Count intervals with left endpoint x - 1/2 and integer length. -/
def UniformDensity (count : ℤ → ℕ → ℝ) (density : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ∀ x : ℤ,
    |count x k - density * (k : ℝ)| ≤ ε * (k : ℝ)

theorem no_uniform_density (count : ℤ → ℕ → ℝ) (left right : ℕ → ℤ)
    (low : ∀ k, count (left k) k = (k : ℝ))
    (high : ∀ k, count (right k) k = 3 * (k : ℝ)) :
    ¬ ∃ d : ℝ, UniformDensity count d := by
  rintro ⟨d, hd⟩
  obtain ⟨N, hN⟩ := hd (1/2) (by norm_num)
  let k := N+1
  have hn : N ≤ k := by dsimp [k]; omega
  have hk : 0 < (k : ℝ) := by dsimp [k]; positivity
  have hl := hN k hn (left k)
  have hr := hN k hn (right k)
  rw [low] at hl
  rw [high] at hr
  linarith [(abs_le.mp hl).1, (abs_le.mp hr).2]

theorem left_satellite_cell (i j k : ℤ) :
    (4*j-2 ≤ 4*i-3 ∧ 4*i-3 < 4*(j+k)-2) ↔ (j+1 ≤ i ∧ i < j+k+1) := by omega

theorem right_satellite_cell (i j k : ℤ) :
    (4*j-2 ≤ 4*i+3 ∧ 4*i+3 < 4*(j+k)-2) ↔ (j-1 ≤ i ∧ i < j+k-1) := by omega

end ZeroLevelDensity
