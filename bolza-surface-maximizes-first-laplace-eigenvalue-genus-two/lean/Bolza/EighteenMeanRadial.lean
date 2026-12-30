import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The radial lower bound on a unit disk -/
namespace Bolza.MeanRadial
open MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

private theorem moment : (∫ r in (0:ℝ)..1, r * (1-r^2)^2) = 1/6 := by
  have d (t : ℝ) (_ : t ∈ Set.uIcc (0:ℝ) 1) :
      HasDerivAt (fun r : ℝ => (1-(1-r^2)^3)/6) (t*(1-t^2)^2) t := by
    convert (((((hasDerivAt_id' t).pow 2).const_sub 1).pow 3).const_sub 1).div_const 6 using 1
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (by
    apply Continuous.intervalIntegrable
    fun_prop)]
  norm_num

theorem bound {b q : ℝ → ℝ} {U : ℝ} (hU : 0 ≤ U)
    (hb : ∀ r ∈ Set.Icc (0:ℝ) 1, 1-r^2 ≤ b r)
    (hq : ∀ r ∈ Set.Icc (0:ℝ) 1, (U*b r)^2 ≤ q r)
    (hi : IntervalIntegrable (fun r => Real.sinh r * q r) MeasureTheory.volume 0 1)
    (upper : 2*Real.pi*(∫ r in (0:ℝ)..1, Real.sinh r * q r) ≤ U) :
    U/3 ≤ 1/Real.pi := by
  have low : (∫ r in (0:ℝ)..1, U^2 * (r * (1-r^2)^2)) ≤
      ∫ r in (0:ℝ)..1, Real.sinh r * q r := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (by apply Continuous.intervalIntegrable; fun_prop) hi ?_
    intro r hr
    have l := Real.self_le_sinh_iff.mpr hr.1
    have a : 0 ≤ 1-r^2 := by linarith only [pow_le_pow_left₀ hr.1 hr.2 2]
    calc
      _ = r * (U*(1-r^2))^2 := by ring
      _ ≤ Real.sinh r * q r := mul_le_mul l
        ((pow_le_pow_left₀ (mul_nonneg hU a)
          (mul_le_mul_of_nonneg_left (hb r hr) hU) 2).trans (hq r hr))
        (sq_nonneg _) (hr.1.trans l)
  rw [intervalIntegral.integral_const_mul,moment] at low
  apply (le_div_iff₀ Real.pi_pos).mpr
  rcases hU.eq_or_lt with e|p
  · rw [← e]
    norm_num
  apply le_of_mul_le_mul_right _ p
  linarith only [upper,mul_le_mul_of_nonneg_left low Real.pi_pos.le]

#print axioms bound
end
end Bolza.MeanRadial
