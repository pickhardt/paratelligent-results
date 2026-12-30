import KAnalyticTail
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! The coefficients in the Cauchy estimate are the ordinary Taylor
coefficients at the midpoint of the edge. -/
namespace Klein.Column
open scoped NNReal
noncomputable section

def taylorCoeff (F : ℂ → ℂ) (k : ℕ) := iteratedDeriv k F 0 / k.factorial

theorem EdgeAnalytic.taylor {F : ℂ → ℂ} {M : ℝ} (h : EdgeAnalytic F M) (k : ℕ) :
    diskCoeff F k = taylorCoeff F k := by
  have a := h.diff.hasFPowerSeriesOnBall (R := (3:ℝ≥0)) (by norm_num)
  have e := a.hasFPowerSeriesAt.eq_formalMultilinearSeries a.analyticAt.hasFPowerSeriesAt
  change (cauchyPowerSeries F 0 ((3:ℝ≥0):ℝ)).coeff k = _
  rw [e,FormalMultilinearSeries.coeff_ofScalars]
  rfl

#print axioms EdgeAnalytic.taylor
end
end Klein.Column
