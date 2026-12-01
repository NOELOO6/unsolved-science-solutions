import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace BudgetedSensing

theorem three_read_error (p : ℝ) :
    3*p^2*(1-p)+p^3 = 3*p^2-2*p^3 := by ring

theorem expected_reads (p : ℝ) :
    3*(2 + p*(1-p)+(1-p)*p) = 6+6*p*(1-p) := by ring

theorem exact_transfer_budget :
    1-(1-(3*(1/50 : ℝ)^2-2*(1/50 : ℝ)^3))^3 < 355/100000 := by norm_num

end BudgetedSensing
