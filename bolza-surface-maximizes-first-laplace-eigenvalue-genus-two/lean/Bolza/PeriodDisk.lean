import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! An embedded disk estimate. Cauchy's formula applied to the square
of the holomorphic coefficient gives its angular L² estimate directly.
The radial variable x is squared Euclidean distance. -/
namespace Bolza.PeriodDisk
open Real Metric MeasureTheory
noncomputable section
set_option maxHeartbeats 1700000

def angular (f : ℂ → ℂ) (x : ℝ) : ℝ :=
  ∫ θ in (0:ℝ)..2*π, ‖f (circleMap 0 (Real.sqrt x) θ)‖^2

theorem mean {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall 0 r)) :
    2*π*‖f 0‖^2 ≤ ∫ θ in (0:ℝ)..2*π, ‖f (circleMap 0 r θ)‖^2 := by
  have eqn := (hf.pow 2).circleIntegral_sub_inv_smul
    (show (0:ℂ) ∈ ball 0 r by simpa using hr)
  have t := intervalIntegral.norm_integral_le_integral_norm
    (μ:=volume) (f:=fun θ => deriv (circleMap 0 r) θ •
      ((circleMap 0 r θ - (0:ℂ))⁻¹ • (f (circleMap 0 r θ))^2))
    (show (0:ℝ) ≤ 2*π by positivity)
  unfold circleIntegral at eqn
  change (∫ θ in (0:ℝ)..2*π, deriv (circleMap 0 r) θ •
      ((circleMap 0 r θ - (0:ℂ))⁻¹ • (f (circleMap 0 r θ))^2)) =
    (2*(π:ℂ)*Complex.I) • (f 0)^2 at eqn
  rw [eqn] at t
  have e (θ : ℝ) : ‖deriv (circleMap 0 r) θ •
      ((circleMap 0 r θ - (0:ℂ))⁻¹ • (f (circleMap 0 r θ))^2)‖ =
      ‖f (circleMap 0 r θ)‖^2 := by
    have b : circleMap 0 r θ ≠ 0 := circleMap_ne_center hr.ne'
    rw [sub_zero,deriv_circleMap, norm_smul,norm_mul,Complex.norm_I,mul_one,
      norm_smul,norm_inv,norm_pow,← mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr b),one_mul]
  simpa only [e,norm_smul,norm_mul,Complex.norm_I,mul_one,Complex.norm_ofNat,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,norm_pow] using t

def radial (f : ℂ → ℂ) (x : ℝ) := (1-x)^2 * angular f x
def mass (f : ℂ → ℂ) := 2 * ∫ x in (0:ℝ)..0.41, radial f x

theorem estimate (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hint : IntervalIntegrable (radial f) volume 0 0.41) :
    4*3.1415*(0.41-0.41^2+0.41^3/3)*‖f 0‖^2 ≤ mass f := by
  have small (x : ℝ) (hx : x ∈ Set.Ioo 0 (0.41:ℝ)) : Real.sqrt x < 1 :=
    (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)).mpr (by linarith [hx.2])
  have w : (∫ x in (0:ℝ)..0.41, (1-x)^2 * (2*π*‖f 0‖^2)) ≤
      ∫ x in (0:ℝ)..0.41, radial f x := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
      (Continuous.intervalIntegrable (by fun_prop) _ _) hint ?_
    intro x hx
    exact mul_le_mul_of_nonneg_left (mean (Real.sqrt_pos.mpr hx.1)
      (hf.mono (closedBall_subset_ball (small x hx)))) (sq_nonneg _)
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^2),integral_pow] at w
  unfold mass
  linarith only [w,mul_le_mul_of_nonneg_right Real.pi_gt_d4.le (sq_nonneg ‖f 0‖)]

#print axioms mean
#print axioms estimate
end
end Bolza.PeriodDisk
