import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace ThinningGrowth

/-- The antichain comparison of two birth orders cancels both stage
normalizers and fixes the ratio of a nonempty weight to the empty weight. -/
theorem swapRatio (a b e f z w : ℝ) (he : e≠0) (hf : f≠0)
    (hz : z≠0) (hw : w≠0)
    (swap : a/z*(f/w)=e/z*(b/w)) : a/e=b/f := by
  field_simp [hz,hw] at swap
  apply (div_eq_div_iff he hf).2
  nlinarith [swap]

theorem fixedRows (weights : ℕ → ℕ → ℝ)
    (swap : ∀ n k, k≤n → weights (n+1) k=weights n k)
    (n k : ℕ) (h : k≤n) : weights n k=weights k k := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih => exact (swap n k hn).trans ih

inductive Mark (α : Type*) where
  | chain : α → Mark α
  | tip : Mark α

def compatible {α : Type*} : Mark α → Mark α → Prop
  | .chain a,.chain b => a=b
  | .chain _,.tip => True
  | .tip,_ => False

theorem compatibleTrans {α : Type*} (a b c : Mark α)
    (h : compatible a b) (j : compatible b c) : compatible a c := by
  cases a <;> cases b <;> cases c <;> simp_all [compatible]

def precedes {α : Type*} (marks : ℕ → Mark α) (i j : ℕ) : Prop :=
  i<j ∧ compatible (marks i) (marks j)

theorem transitiveBirths {α : Type*} (marks : ℕ → Mark α) {i j k : ℕ}
    (h : precedes marks i j) (g : precedes marks j k) : precedes marks i k :=
  ⟨lt_trans h.1 g.1, compatibleTrans _ _ _ h.2 g.2⟩

/-- Every increasing restriction of labels has exactly the order obtained
from the restricted marks. This is pathwise and precedes averaging. -/
theorem induced {α : Type*} (marks : ℕ → Mark α) (f : ℕ → ℕ) (hf : StrictMono f)
    (i j : ℕ) : precedes (marks ∘ f) i j ↔ precedes marks (f i) (f j) := by
  simp only [precedes,Function.comp_apply,hf.lt_iff_lt]

end ThinningGrowth
