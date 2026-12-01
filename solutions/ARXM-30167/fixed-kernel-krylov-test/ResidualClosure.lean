import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace FixedKernelKrylov

/-- Two-sided residual control characterizes actual membership in the closure
of a trial set, without knowledge of the minimizing trial or of a limit rate. -/
theorem closure_iff_residual {E : Type*} [PseudoMetricSpace E] (x : E)
    (trials : Set E) (residual : E → ℝ) (L D : ℝ) (hL : 0 < L) (hD : 0 < D)
    (upper : ∀ y ∈ trials, residual y ≤ L * dist x y)
    (lower : ∀ y ∈ trials, dist x y ≤ D * residual y) :
    x ∈ closure trials ↔ ∀ ε : ℝ, 0 < ε → ∃ y ∈ trials, residual y < ε := by
  rw [Metric.mem_closure_iff]
  constructor
  · intro h ε hε
    obtain ⟨y, hy, near⟩ := h (ε / L) (div_pos hε hL)
    refine ⟨y, hy, lt_of_le_of_lt (upper y hy) ?_⟩
    have step := (lt_div_iff₀ hL).mp near
    linarith
  · intro h ε hε
    obtain ⟨y, hy, near⟩ := h (ε / D) (div_pos hε hD)
    refine ⟨y, hy, lt_of_le_of_lt (lower y hy) ?_⟩
    have step := (lt_div_iff₀ hD).mp near
    linarith

theorem residual_quasioptimal {E : Type*} (trials : Set E)
    (err residual : E → ℝ) (L D : ℝ) (hD : 0 ≤ D)
    (upper : ∀ y ∈ trials, residual y ≤ L * err y)
    (lower : ∀ y ∈ trials, err y ≤ D * residual y)
    (w : E) (hw : w ∈ trials) (minimal : ∀ y ∈ trials, residual w ≤ residual y) :
    ∀ y ∈ trials, err w ≤ D * (L * err y) := by
  intro y hy
  exact (lower w hw).trans (mul_le_mul_of_nonneg_left ((minimal y hy).trans (upper y hy)) hD)

end FixedKernelKrylov
