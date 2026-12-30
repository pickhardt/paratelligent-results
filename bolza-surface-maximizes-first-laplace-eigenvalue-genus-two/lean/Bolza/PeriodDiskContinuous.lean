import PeriodDisk
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Continuity of the angular integral, including at the center.
The radius is parametrized by the closed interval of squared radii. -/
namespace Bolza.PeriodDisk
open Real Metric MeasureTheory
noncomputable section
set_option maxHeartbeats 1300000

theorem angular_continuous {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) :
    ContinuousOn (angular f) (Set.Icc 0 0.41) := by
  rw [continuousOn_iff_continuous_restrict]
  let J := Set.Icc (0:ℝ) 0.41
  let z : J × ℝ → ℂ := fun p => circleMap 0 (Real.sqrt p.1.val) p.2
  have hc : Continuous z := by
    unfold z circleMap
    fun_prop
  have hin (p : J × ℝ) : z p ∈ ball (0:ℂ) 1 := by
    rw [mem_ball,dist_zero_right]
    dsimp only [z]
    rw [norm_circleMap_zero, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)).mpr
    linarith only [show p.1.val ≤ 0.41 from p.1.property.2]
  let g : J → ℝ → ℝ := fun x θ => ‖f (z (x,θ))‖^2
  have h : Continuous g.uncurry := (hf.continuousOn.comp_continuous hc hin).norm.pow 2
  have main : Continuous (fun x : J => ∫ θ in Set.Icc (0:ℝ) (2*π), g x θ) :=
    continuous_parametric_integral_of_continuous h isCompact_Icc
  have heq : J.restrict (angular f) =
      (fun x : J => ∫ θ in Set.Icc (0:ℝ) (2*π), g x θ) := by
    funext x
    rw [Set.restrict_apply, angular,intervalIntegral.integral_of_le (by positivity),
      integral_Icc_eq_integral_Ioc]
  rw [heq]
  exact main

theorem radial_integrable {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) :
    IntervalIntegrable (radial f) volume 0 0.41 := by
  apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
  exact ((continuousOn_const.sub continuousOn_id).pow 2).mul (angular_continuous hf)

theorem holomorphic_estimate {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) :
    4*3.1415*(0.41-0.41^2+0.41^3/3)*‖f 0‖^2 ≤ mass f :=
  estimate f hf (radial_integrable hf)

#print axioms radial_integrable
#print axioms holomorphic_estimate
end
end Bolza.PeriodDisk
