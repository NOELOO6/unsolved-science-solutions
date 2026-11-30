import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

open scoped InnerProductSpace
open Set
namespace CommonProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable def energy (v p q : H) : ℝ :=
  ⟪p, p⟫_ℝ + ⟪q, q⟫_ℝ + 4 * ⟪p, q⟫_ℝ + 2 * ⟪v, p+q⟫_ℝ

def commonPoint (v p q : H) : H := v + (p+q) + (p+q)

def exposes (C : Set H) (x p : H) : Prop :=
  p ∈ C ∧ ∀ y ∈ C, ‖y-p‖^2 ≤ 2 * ⟪x-p, p-y⟫_ℝ

theorem energy_change (v p q y : H) :
    energy v y q - energy v p q =
      ‖y-p‖^2 + 2 * ⟪commonPoint v p q-p, y-p⟫_ℝ := by
  simp only [energy, commonPoint, ← real_inner_self_eq_norm_sq, inner_sub_left,
    inner_sub_right, inner_add_left, inner_add_right, real_inner_comm]
  ring

theorem first_exposure {v p q y : H} (h : energy v y q ≤ energy v p q) :
    ‖y-p‖^2 ≤ 2 * ⟪commonPoint v p q-p, p-y⟫_ℝ := by
  have he := energy_change v p q y
  rw [inner_sub_right] at he ⊢
  linarith

/-- Both quadratic exposure inequalities hold at projections from the same point,
for any prescribed translation v. Compactness is in the norm topology. -/
theorem simultaneous (C D : Set H) (hC : IsCompact C) (hD : IsCompact D)
    (nC : C.Nonempty) (nD : D.Nonempty) (v : H) :
    ∃ p q : H, exposes C (commonPoint v p q) p ∧ exposes D (commonPoint v p q) q := by
  have cont : Continuous (fun z : H × H => energy v z.1 z.2) := by
    unfold energy
    fun_prop
  obtain ⟨⟨p,q⟩, hpq, hm⟩ :=
    (hC.prod hD).exists_isMaxOn (nC.prod nD) cont.continuousOn
  refine ⟨p, q, ⟨hpq.1, ?_⟩, ⟨hpq.2, ?_⟩⟩
  · intro y hy
    apply first_exposure
    exact hm (show (y,q) ∈ C ×ˢ D from ⟨hy, hpq.2⟩)
  · intro y hy
    have h : energy v p y ≤ energy v p q :=
      hm (show (p,y) ∈ C ×ˢ D from ⟨hpq.1, hy⟩)
    have hs (a b : H) : energy v a b = energy v b a := by
      simp only [energy, inner_add_right, real_inner_comm]
      ring
    rw [hs p y, hs p q] at h
    have e := first_exposure h
    simpa only [commonPoint, add_comm q p] using e

/-- Quantitative projection gap for any tested point of the set. -/
theorem distance_gap {C : Set H} {x p y : H} (h : exposes C x p) (hy : y ∈ C) :
    ‖x-p‖^2 + 2 * ‖y-p‖^2 ≤ ‖x-y‖^2 := by
  have hb := h.2 y hy
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    real_inner_comm] at hb ⊢
  linarith

end CommonProjection
