import MirrorQuadratic
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # Analyticity of the three quadratic coefficient polynomials

The sparse lists describe ordinary complex polynomials with each
successive exponent incremented by eight. -/
namespace Bolza.Quasi.QCenter
open Mirror.Q
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1900000
set_option maxRecDepth 16000

private theorem analytic_block (m : ℕ) (a : List ℤ) (z : ℂ) :
    AnalyticAt ℂ (fun w => block (fun n => w^n) m a) z := by
  induction a generalizing m with
  | nil => simp only [block]; exact analyticAt_const
  | cons d t ih =>
    simp only [block]
    exact (analyticAt_const.fun_mul (analyticAt_id.fun_pow m)).fun_add (ih (m+8))

theorem analytic_polynomial (i : ℕ) (z : ℂ) :
    AnalyticAt ℂ (fun w => component (fun n => w^n) i) z := by
  have a := analytic_block 0 qa z
  have b := analytic_block 4 qb z
  by_cases h₀ : i = 0
  · simp only [component,h₀,if_true]
    exact a.fun_add b
  by_cases h₁ : i = 1
  · simp only [component,if_neg h₀,if_pos h₁]
    exact analyticAt_const.fun_mul (a.fun_sub b)
  simp only [component,if_neg h₀,if_neg h₁]
  exact analytic_block 2 qc z

#print axioms analytic_polynomial
end
end Bolza.Quasi.QCenter
