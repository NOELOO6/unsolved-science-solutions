import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace BudgetedExperiments

/-- Select the Fourier moment of a fixed-word outcome table by its Boolean mask. -/
def coefficient : List Bool → (List Bool → ℝ) → ℝ
  | [], p => p []
  | take :: rest, p =>
    coefficient rest (fun ys => p (false :: ys)) +
      (if take then -coefficient rest (fun ys => p (true :: ys))
       else coefficient rest (fun ys => p (true :: ys)))

/-- All noise moments at one horizon determine every output cylinder at that horizon. -/
theorem recover_word (ys : List Bool) (p q : List Bool → ℝ)
    (h : ∀ mask : List Bool, mask.length = ys.length →
      coefficient mask p = coefficient mask q) : p ys = q ys := by
  induction ys generalizing p q with
  | nil => exact h [] rfl
  | cons y ys ih =>
    cases y
    · apply ih (fun z => p (false :: z)) (fun z => q (false :: z))
      intro mask hm
      have hsum := h (false :: mask) (by simpa using hm)
      have hdif := h (true :: mask) (by simpa using hm)
      simp [coefficient] at hsum hdif
      linarith
    · apply ih (fun z => p (true :: z)) (fun z => q (true :: z))
      intro mask hm
      have hsum := h (false :: mask) (by simpa using hm)
      have hdif := h (true :: mask) (by simpa using hm)
      simp [coefficient] at hsum hdif
      linarith

variable {A : Type}

/-- History is most recent first. The scheduled experiment itself is chronological. -/
def actionsOnLeaf (schedule : List (A × Bool) → A) (history : List (A × Bool)) :
    List Bool → List (A × Bool)
  | [] => []
  | y :: ys =>
    let step := (schedule history, y)
    step :: actionsOnLeaf schedule (step :: history) ys

def openMass (kernel : List (A × Bool) → A → Bool → ℝ)
    (history : List (A × Bool)) : List (A × Bool) → ℝ
  | [] => 1
  | step :: steps =>
    kernel history step.1 step.2 * openMass kernel (step :: history) steps

def adaptiveMass (kernel : List (A × Bool) → A → Bool → ℝ)
    (schedule : List (A × Bool) → A) (history : List (A × Bool)) : List Bool → ℝ
  | [] => 1
  | y :: ys =>
    let a := schedule history
    kernel history a y * adaptiveMass kernel schedule ((a,y) :: history) ys

/-- The probability of a given adaptive leaf is exactly its fixed-word cylinder mass. -/
theorem adaptive_cylinder (kernel : List (A × Bool) → A → Bool → ℝ)
    (schedule : List (A × Bool) → A) (history : List (A × Bool)) (ys : List Bool) :
    adaptiveMass kernel schedule history ys =
    openMass kernel history (actionsOnLeaf schedule history ys) := by
  induction ys generalizing history with
  | nil => rfl
  | cons y ys ih => simp only [actionsOnLeaf, adaptiveMass, openMass, ih]

end BudgetedExperiments
