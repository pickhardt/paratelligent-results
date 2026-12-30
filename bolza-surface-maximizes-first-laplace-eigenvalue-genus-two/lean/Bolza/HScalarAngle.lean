import SixteenAverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # Rotating a centered circle

Its angular average does not depend on the tangent frame at its center.
No measurability of the rotation as a function of the center is needed. -/
namespace Bolza.Disk
open Real
noncomputable section

theorem average_rotate (f : ℂ → ℝ) (t : ℝ) {a : ℂ} (ha : ‖a‖ = 1) :
    average (fun z => f (a*z)) t = average f t := by
  have j : circleMap 0 1 a.arg = a := by
    simpa only [ha,circleMap_zero] using Complex.norm_mul_exp_arg_mul_I a
  let g := f ∘ circleMap 0 (Real.sqrt t)
  have e (u : ℝ) : f (a * circleMap 0 (Real.sqrt t) u) = g (a.arg + u) := by
    calc
      _ = f (circleMap 0 1 a.arg * circleMap 0 (Real.sqrt t) u) := by rw [j]
      _ = _ := by rw [circleMap_zero_mul,one_mul]; rfl
  have per := (periodic_circleMap 0 (Real.sqrt t)).comp f
  unfold average
  simp_rw [e]
  rw [intervalIntegral.integral_comp_add_left,add_zero]
  exact congrArg (· / (2*π)) (by simpa only [zero_add] using per.intervalIntegral_add_eq a.arg 0)

#print axioms average_rotate
end
end Bolza.Disk
