import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace DivisorBarrier

/-- A jump of size f m, starting before n, exceeds the barrier n + B. -/
def Crosses (f : ℕ → ℕ) (n B : ℕ) : Prop :=
  ∃ m, 0 < m ∧ m < n ∧ n + B < m + f m

theorem finite_test (f : ℕ → ℕ) (n B J K : ℕ)
    (bound : ∀ m, 0 < m → m < n → f m ≤ K)
    (first : ∀ j, 0 < j → j ≤ J → j < n → f (n-j) ≤ B+j) :
    Crosses f n B ↔ ∃ j, J < j ∧ j ≤ K ∧ j < n ∧ B+j < f (n-j) := by
  constructor
  · rintro ⟨m, hm, hmn, hcross⟩
    have hid : n - (n-m) = m := by omega
    have hj : J < n-m := by
      by_contra h
      have hh := first (n-m) (by omega) (by omega) (by omega)
      rw [hid] at hh
      omega
    have hbound := bound m hm hmn
    exact ⟨n-m, hj, by omega, by omega, by rw [hid]; omega⟩
  · rintro ⟨j, hj, _, hjn, hcross⟩
    exact ⟨n-j, by omega, by omega, by omega⟩

theorem cover (m n jump Y : ℕ) (hprior : m < n) (h : n+Y ≤ m+jump) :
    n-m ≤ jump ∧ Y < jump := by omega

theorem lower_window (m n jump Y : ℕ) (hprior : m < n) (hd : n-m ≤ Y)
    (hj : 3*Y ≤ jump) : n+2*Y ≤ m+jump := by omega

theorem saddle (v theta logLambda logV gamma : ℝ)
    (root : v*(logV-logLambda)-v+1=0) (t : theta*logLambda=logV)
    (g : gamma=v*logLambda) :
    v-1=(theta-1)*gamma ∧ v*logV-v+1=gamma := by
  subst gamma
  rw [← t] at root ⊢
  constructor <;> nlinarith [root]

end DivisorBarrier
