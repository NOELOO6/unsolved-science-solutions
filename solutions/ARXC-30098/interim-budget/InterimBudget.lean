import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace InterimBudget

/-- Low seller's Bayesian IC together with the high seller's interim IR. -/
theorem seller_receipts (L H lowSales highSales pL pH : ℚ)
    (ir : H*highSales ≤ pH)
    (ic : pH-L*highSales ≤ pL-L*lowSales) :
    L*lowSales+(2*H-L)*highSales ≤ pL+pH := by linarith

/-- A vertex offered at a served edge cannot be charged more than its
outside report plus the value of its additional high-cost trade. -/
theorem exposed_charge (B s charge edgeCharge L : ℚ)
    (edgeIR : edgeCharge ≤ L+1)
    (bic : B-edgeCharge ≤ B*(1+s)-charge) :
    charge ≤ L+1+B*s := by nlinarith

/-- Interim arithmetic certificate after buyer and seller payments are
summed, using only expected no-deficit. -/
theorem budget_gap (D q s p n e buyer seller : ℚ)
    (upper : buyer ≤ D*q+D*p+n+e+2*D*s)
    (lower : D*q+(2*(2*D-1)-D)*s ≤ seller)
    (balanced : seller ≤ buyer) :
    D*s ≤ D*p+n+e+2*s := by linarith

/-- The large utility gap converts the relaxed interim bound into an
integer bound on the number of high-cost sales. -/
theorem integral_count (D s p n e : ℤ)
    (hs : s ≤ n) (scale : 3*n+e < D) (hd : 0 ≤ D)
    (budget : D*s ≤ D*p+n+e+2*s) : s ≤ p := by
  by_contra! bad
  have h := mul_nonneg hd (show 0 ≤ s-p-1 by omega)
  nlinarith

/-- Deleting at most one vertex per missing edge bounds welfare. -/
theorem welfare_bound (D n e s missing p alpha : ℤ)
    (hs : s ≤ p) (graph : p-missing ≤ alpha) :
    D*n+e-missing+s ≤ D*n+e+alpha := by omega

end InterimBudget
