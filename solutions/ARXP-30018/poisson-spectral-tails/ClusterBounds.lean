import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PoissonSpectralTails

/-- At the edge of largest oscillation a common neighbor costs the larger
incident weight. Here x,y are the two edge differences, so x-y is the
oscillation on the selected edge. -/
theorem shared_edge_bound {a b x y : ℝ} (hb : 0 ≤ b) (hab : b ≤ a)
    (hx : x ≤ 1) (hxy : x-y ≤ 1) : a*x-b*y ≤ a := by
  have h₁ := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hab)
  have h₂ := mul_le_mul_of_nonneg_left hxy hb
  nlinarith only [h₁,h₂]

theorem balanced_packet (k a : ℝ) :
    (k/2)*a*(1-(-1)) = k*a := by ring

/-- A residual below half the gap leaves at least three quarters of
the mass on the desired spectral side. -/
theorem projection_mass {bad good gap err : ℝ}
    (mass : bad+good=1) (hg : 0 < gap) (hres : bad*gap^2 ≤ err^2)
    (he : 0 ≤ err) (hh : err ≤ gap/2) : 3/4 ≤ good := by
  have hsq := mul_nonneg (show 0 ≤ gap/2-err by linarith)
    (show 0 ≤ gap/2+err by linarith)
  have hgap := sq_pos_of_ne_zero (ne_of_gt hg)
  by_contra! h
  have hp := mul_pos (show 0 < bad-1/4 by linarith) hgap
  nlinarith only [hp, hres, hsq]

end PoissonSpectralTails
