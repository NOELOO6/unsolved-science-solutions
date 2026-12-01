import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace IntervalBramble

/-- A list of k points of the real line meets each of m closed intervals. -/
def Hits {m k : ℕ} (a b : Fin m → ℝ) (p : Fin k → ℝ) : Prop :=
  ∀ i, ∃ t, a i ≤ p t ∧ p t ≤ b i

theorem separated_order {m k : ℕ} (a b : Fin m → ℝ) (p : Fin k → ℝ)
    (sep : ∀ i j, i < j → b i < a j) (hits : Hits a b p) : m ≤ k := by
  classical
  choose t ht using hits
  have inj : Function.Injective t := by
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · have h₁ := (ht i).2
      have h₂ := (ht j).1
      rw [hij] at h₁
      linarith [sep i j h]
    · exact h
    · have h₁ := (ht i).1
      have h₂ := (ht j).2
      rw [hij] at h₁
      linarith [sep j i h]
  simpa using Fintype.card_le_of_injective t inj

/-- For every positive radius and every finite order, exhibit nondegenerate
    intervals strictly inside one edge, pairwise close even at their left ends. -/
theorem arbitrary_order (m : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ a b : Fin m → ℝ,
      (∀ i, 0 < a i ∧ a i < b i ∧ b i < 1) ∧
      (∀ i j, |a i - a j| ≤ r) ∧
      Hits a b a ∧ (∀ k (p : Fin k → ℝ), Hits a b p → m ≤ k) := by
  let s : ℝ := min r 1 / (3 * (m : ℝ) + 3)
  have hd : 0 < 3 * (m : ℝ) + 3 := by positivity
  have hs : 0 < s := div_pos (lt_min hr zero_lt_one) hd
  have cap : (3 * (m : ℝ) + 3) * s = min r 1 := by
    dsimp [s]
    field_simp [hd.ne']
  let a : Fin m → ℝ := fun i => (3 * (i.val : ℝ) + 1) * s
  let b : Fin m → ℝ := fun i => (3 * (i.val : ℝ) + 2) * s
  have bounds (i : Fin m) : 0 < a i ∧ a i < b i ∧ b i < min r 1 := by
    have hi : (i.val : ℝ) < (m : ℝ) := by exact_mod_cast i.isLt
    dsimp [a,b]
    refine ⟨by positivity, by nlinarith, ?_⟩
    rw [← cap]
    exact mul_lt_mul_of_pos_right (by linarith) hs
  refine ⟨a,b,?_,?_,?_,?_⟩
  · intro i
    exact ⟨(bounds i).1,(bounds i).2.1,lt_of_lt_of_le (bounds i).2.2 (min_le_right _ _)⟩
  · intro i j
    have u (q : Fin m) : a q < r := lt_of_lt_of_le ((bounds q).2.1.trans (bounds q).2.2) (min_le_left _ _)
    exact abs_le.mpr ⟨by linarith [(bounds i).1,u j], by linarith [(bounds j).1,u i]⟩
  · exact fun i => ⟨i,le_rfl,(bounds i).2.1.le⟩
  · intro k p hp
    apply separated_order a b p _ hp
    intro i j h
    have hv : i.val + 1 ≤ j.val := h
    have hh : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hv
    exact mul_lt_mul_of_pos_right (by linarith) hs

end IntervalBramble
