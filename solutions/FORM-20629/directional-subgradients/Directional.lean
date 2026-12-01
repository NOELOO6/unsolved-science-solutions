import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Directional

theorem chord (a b q : ℝ) :
    (a+b)*(q*a+(1-q)*b) - (q*a^2+(1-q)*b^2) = a*b := by ring

theorem vertexGap (a b v : ℝ) :
    a*b - ((a+b)*v-v^2) = (v-a)*(v-b) := by ring

theorem strictGap (a b v : ℝ) (hab : b < a) (hv : v < b ∨ a < v) :
    (a+b)*v-v^2 < a*b := by
  have pos : 0 < (v-a)*(v-b) := by
    rcases hv with h | h
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · exact mul_pos (by linarith) (by linarith)
  linarith [vertexGap a b v]

theorem midpointMajorant (left right cone : ℝ) (h : 0 ≤ left + right) :
    |left| ≤ max (max left right) cone := by
  apply le_trans _ (le_max_left _ _)
  apply abs_le.mpr
  constructor
  · have := le_max_right left right
    linarith
  · exact le_max_left _ _

/-- Metric definition of membership in the norm inner limit on a ray. -/
def InLower {E : Type*} [NormedAddCommGroup E] (A : ℝ → Set E) (p : E) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ s : ℝ, 0 < s ∧
    ∀ t : ℝ, 0 < t → t < s → ∃ v ∈ A t, ‖v-p‖ < r

/-- Applies to every Hilbert space, and to Lipschitz perturbations with
    a strict separation between origin-cluster norms and escape norms. -/
theorem excluded {E : Type*} [NormedAddCommGroup E] (A : ℝ → Set E) (p : E)
    (low high : ℝ) (hp : ‖p‖ ≤ low) (gap : low < high)
    (escape : ∀ s : ℝ, 0 < s → ∃ t : ℝ, 0 < t ∧ t < s ∧
      ∀ v ∈ A t, high ≤ ‖v‖) : ¬ InLower A p := by
  intro hl
  obtain ⟨s, hs, near⟩ := hl (high-low) (sub_pos.mpr gap)
  obtain ⟨t, ht, hts, far⟩ := escape s hs
  obtain ⟨v, hv, close⟩ := near t ht hts
  have triangle : ‖v‖ ≤ ‖v-p‖ + ‖p‖ := by
    calc
      ‖v‖ = ‖(v-p)+p‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  linarith [far v hv]

theorem perturbedGap (eps : ℝ) (h : eps < 1 / 2) :
    eps < (eps + (1-eps))/2 ∧ (eps + (1-eps))/2 < 1-eps := by
  constructor <;> linarith

end Directional
