import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace HeatSnapshots

/-- At a space-time point the two heat residuals agree if the spatial
profiles satisfy the two radial divergence identities. The quantities
la and lb are the diffusion operators for the two conductivities. -/
theorem common_source (p p1 p2 phi chi psi laPhi lbPhi laChi lbChi laPsi : ℝ)
    (first : laPhi-lbPhi=psi) (second : laChi-lbChi=laPsi) :
    (p2*phi-p1*chi+p1*psi)-(p1*laPhi-p*laChi+p*laPsi) =
    (p2*phi-p1*chi)-(p1*lbPhi-p*lbChi) := by
  rw [← first, ← second]
  ring

/-- If P(t)=0 and P'(t)=1, both perturbations recover the same profile. -/
theorem prescribed_snapshot (p p1 phi chi psi : ℝ) (h : p=0) (h1 : p1=1) :
    p1*phi-p*chi+p*psi=phi ∧ p1*phi-p*chi=phi := by
  simp [h,h1]

/-- Explicit polynomial example on the two-dimensional disk: s=r²,
d=(1-s)² and phi=(1-s)⁴. The radial operator is 4 (s d phi')'. -/
theorem polynomial_profile (s : ℝ) :
    4*((1-s)^2*(-4*(1-s)^3) +
       s*((-2*(1-s))*(-4*(1-s)^3)+(1-s)^2*(12*(1-s)^2))) =
       16*(1-s)^4*(6*s-1) := by ring

/-- The derivative of psi cancels the apparent division by the
conductivity contrast in the compensating radial profile. -/
theorem polynomial_flux (s : ℝ) :
    (1-s)^2 * ((1+(1-s)^2)*160*(1-s)*(1-3*s)) =
    (1+(1-s)^2) * (16*((-4*(1-s)^3)*(6*s-1)+6*(1-s)^4)) := by ring

/-- In the planar elliptic example div(A grad y) cancels identically.
The second displayed residual expands div(A grad (xy+phi(x))). -/
theorem elliptic_plane (x y phix phixx b bx : ℝ) (h : phixx = -2*b) :
    bx-bx=0 ∧ (phixx + bx*x + b) + (b-bx*x)=0 := by
  constructor
  · ring
  · rw [h]
    ring

end HeatSnapshots
