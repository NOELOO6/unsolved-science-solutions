import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace RussoCounterexample

private theorem factor_gap (b c t : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (b*c)^t-b^t=b^t*(c^t-1) := by
  rw [Real.mul_rpow hb hc]
  ring

private theorem power16 (x : ℝ) (hx : 0 ≤ x) :
    (x^(9/16 : ℝ))^16=x^(9 : ℕ) := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

/-- The parameter is fixed by the 113 to 127 prime gap in the source. -/
theorem parameter_lower (a : ℝ) (ha : 0 ≤ a)
    (hroot : (127:ℝ)^a-113^a=1) : 9/16 < a := by
  have l : (1427/100:ℝ) < 113^(9/16:ℝ) := by
    by_contra! h
    have H := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 113) _) h 16
    rw [power16 113 (by norm_num)] at H
    norm_num at H
  have u : (127:ℝ)^(9/16:ℝ) < 1526/100 := by
    by_contra! h
    have H := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1526/100) h 16
    rw [power16 127 (by norm_num)] at H
    norm_num at H
  by_contra! h
  have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 113) h
  have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 127/113) h
  have hz := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 127/113) ha
  have hm := mul_le_mul h1 (sub_le_sub_right h2 1) (sub_nonneg.mpr hz)
    (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 113) _)
  have f (t : ℝ) : (127:ℝ)^t-113^t=113^t*((127/113:ℝ)^t-1) := by
    convert factor_gap 113 (127/113) t (by norm_num) (by norm_num) using 1 <;> norm_num
  rw [← f, ← f] at hm
  linarith

private theorem pair_lower (t : ℝ) (ht : 0 ≤ t) :
    (2/5)*t ≤ (5:ℝ)^t-3^t := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3/5)
  rw [Real.log_div (by norm_num) (by norm_num)] at h
  have hl : (2/5:ℝ) ≤ Real.log (5/3) := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    linarith
  have he := Real.add_one_le_exp (Real.log (5/3)*t)
  rw [← Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 5/3)] at he
  have h1 : (2/5)*t ≤ (5/3:ℝ)^t-1 := by linarith [mul_le_mul_of_nonneg_right hl ht]
  have h2 : (0:ℝ) ≤ (5/3:ℝ)^t-1 := sub_nonneg.mpr (Real.one_le_rpow (by norm_num) ht)
  have h3 := mul_le_mul_of_nonneg_right (Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 3) ht) h2
  have f : (5:ℝ)^t-3^t=3^t*((5/3:ℝ)^t-1) := by
    convert factor_gap 3 (5/3) t (by norm_num) (by norm_num) using 1 <;> norm_num
  rw [f]
  linarith

/-- An explicit violation for the consecutive primes 3,5. The separate
    rational interval certificate gives the earlier sharp cutoff 25920. -/
theorem violates_russo (a : ℝ) (ha : 0 ≤ a) (hroot : (127:ℝ)^a-113^a=1) :
    2/(16777216:ℝ)^(2*a) <
       (5:ℝ)^(1/16777216:ℝ)-(3:ℝ)^(1/16777216:ℝ) := by
  have h := parameter_lower a ha hroot
  have denom : (134217728:ℝ) ≤ (16777216:ℝ)^(2*a) := by
    have power : (16777216:ℝ)^(9/8:ℝ)=134217728 := by
      calc
        _ = ((2:ℝ)^(24:ℕ))^(9/8:ℝ) := by norm_num
        _ = (2:ℝ)^((24:ℝ)*(9/8:ℝ)) := (Real.rpow_natCast_mul (by norm_num) 24 _).symm
        _ = _ := by norm_num
    rw [← power]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hsmall := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (0:ℝ) < 134217728) denom
  exact lt_of_le_of_lt hsmall (lt_of_lt_of_le (by norm_num)
    (pair_lower (1/16777216) (by norm_num)))

end RussoCounterexample
