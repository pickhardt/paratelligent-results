import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Klein.Stability
open MeasureTheory Real Metric
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option maxRecDepth 20000

def angular (q : ℂ → ℂ) (r : ℝ) :=
  ∫ x in (0:ℝ)..2*π, ‖q (circleMap 0 r x)‖^2

theorem circle_mean {q : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hq : DiffContOnCl ℂ q (ball 0 r)) :
    2*π*‖q 0‖^2 ≤ angular q r := by
  have h := hq.circleIntegral_sub_inv_smul (mem_ball_self hr)
  unfold circleIntegral at h
  have v := intervalIntegral.norm_integral_le_integral_norm
    (f:=fun x => deriv (circleMap 0 r) x • ((circleMap 0 r x-(0:ℂ))⁻¹ • q (circleMap 0 r x)))
    (μ:=volume) (by positivity : (0:ℝ) ≤ 2*π)
  rw [h] at v
  have w (x : ℝ) : ‖deriv (circleMap 0 r) x •
      ((circleMap 0 r x-(0:ℂ))⁻¹ • q (circleMap 0 r x))‖ = ‖q (circleMap 0 r x)‖ := by
    rw [deriv_circleMap,sub_zero,norm_smul,norm_mul,Complex.norm_I,mul_one,
      norm_smul,norm_inv,norm_circleMap_zero,abs_of_pos hr]
    exact mul_inv_cancel_left₀ hr.ne' _
  simp only [w, norm_smul, norm_mul,Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_ofNat] at v
  have C : Continuous (fun x => ‖q (circleMap 0 r x)‖) :=
    (hq.continuousOn_ball.comp_continuous (continuous_circleMap 0 r)
      (fun x => circleMap_mem_closedBall 0 hr.le x)).norm
  have a := ((continuous_const.mul C).intervalIntegrable (μ:=volume) 0 (2*π) :
    IntervalIntegrable (fun x => 2*‖q 0‖*‖q (circleMap 0 r x)‖) volume 0 (2*π))
  have b := (C.pow 2).intervalIntegrable (μ:=volume) 0 (2*π)
  have t := intervalIntegral.integral_mono_on (by positivity : (0:ℝ) ≤ 2*π)
    (a.sub (intervalIntegrable_const (c:=‖q 0‖^2))) b (by
      intro x _
      linarith only [sq_nonneg (‖q (circleMap 0 r x)‖-‖q 0‖)])
  rw [intervalIntegral.integral_sub a intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul] at t
  unfold angular
  linarith only [t,mul_le_mul_of_nonneg_left v (norm_nonneg (q 0))]
#print axioms circle_mean
end
end Klein.Stability
