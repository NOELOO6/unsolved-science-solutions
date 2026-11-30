import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped InnerProductSpace
namespace GreedySchedules

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For h(m)=m+1, the scaled residual goes from v to v+f-d. -/
theorem drift (v f d : H) :
    ‖(v+f-d)-f‖^2 - ‖v-f‖^2 =
      2 * (⟪v,f⟫_ℝ - ⟪v,d⟫_ℝ) + ‖d‖^2 - ‖f‖^2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_add_left, inner_add_right, real_inner_comm]
  ring

theorem greedy_drift (v f d : H) (hd : ‖d‖ = 1)
    (greedy : ⟪v,f⟫_ℝ ≤ ⟪v,d⟫_ℝ) :
    ‖(v+f-d)-f‖^2 ≤ ‖v-f‖^2 + 1 - ‖f‖^2 := by
  have h := drift v f d
  rw [hd] at h
  linarith

/-- With the paper's pure-greedy first step the initial shifted residual
is a reflection in the hyperplane perpendicular to the chosen unit atom. -/
theorem initial_energy (f d : H) (hd : ‖d‖ = 1) :
    ‖f - (2 * ⟪f,d⟫_ℝ) • d‖^2 = ‖f‖^2 := by
  have hu : ⟪d,d⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hd]; norm_num
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm, hu]
  ring

/-- A convex update can add at most its step size to the mass on coordinates
that were untouched at the checkpoint. -/
theorem tail_step (mass atom step spent : ℝ)
    (hm : 0 ≤ mass) (hb : mass ≤ spent) (ha : atom ≤ 1) (hs : 0 ≤ step) :
    (1-step)*mass + step*atom ≤ spent + step := by
  nlinarith [mul_nonneg hs hm, mul_nonneg hs (sub_nonneg.mpr ha)]

end GreedySchedules
