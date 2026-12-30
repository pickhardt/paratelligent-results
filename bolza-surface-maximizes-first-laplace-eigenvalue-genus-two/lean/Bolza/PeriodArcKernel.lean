import PeriodArcKernelCore
import PeriodArcMean

/-! Explicit integral of the reciprocal kernel for the segment [0,1]. -/
namespace Bolza.PC.RoundPath
noncomputable section

theorem arc_kernel {z : ℂ} (hz : ‖w z‖ = 3/4) :
    (∫ t in (0:ℝ)..2*Real.pi, (z - ((1/2:ℂ) + (Real.cos t:ℂ)/2))⁻¹) =
      ((2 * Real.pi : ℝ):ℂ) * (w z * R (inside z))⁻¹ := by
  simp_rw [arc_factor hz]
  rw [intervalIntegral.integral_const_mul, arc_mean (innerRoot_lt hz), mul_comm]

#print axioms arc_kernel
end
end Bolza.PC.RoundPath
