import PeriodArcCauchy
import PeriodArcKernel
import PeriodArcSwap
import PeriodSymVandermonde

/-! The arcsine transform of the three exterior factors evaluates the
period of the lift. Fubini and Cauchy's formula keep both contours
away from the branch points. -/
namespace Bolza.PC
open RoundPath
open Complex (I)
noncomputable section
set_option maxHeartbeats 1800000

theorem round_integral (h : ℕ) :
    round.period h 0 = I * ∫ t in (0:ℝ)..2*Real.pi,
      outside h ((1/2:ℂ) + (Real.cos t:ℂ)/2) := by
  have c : Continuous (fun s => deriv path s * outside h (path s)) := by
    apply (RoundPath.smooth.continuous_deriv le_rfl).mul
    apply continuous_iff_continuousAt.mpr
    intro s
    exact (outside_diff h (path_in s).2).continuousAt.comp
      (f := path) (RoundPath.smooth.continuous.continuousAt)
  have e := arc_swap _ c.continuousOn
  have ker (s : ℝ) := arc_kernel (z := path s) (round_radius s)
  have inner (s : ℝ) :
      (∫ t in (0:ℝ)..2*Real.pi, deriv path s * outside h (path s) *
        (path s - ((1/2:ℂ) + (Real.cos t:ℂ)/2))⁻¹) =
        ((2 * Real.pi : ℝ):ℂ) * round.form h 0 s := by
    rw [intervalIntegral.integral_const_mul, ker s]
    change _ = _ * (deriv path s * alpha h 0 (path s) (RoundPath.lift (path s)))
    simp only [outside, RoundPath.lift, alpha, Nat.cast_zero,mul_zero,zero_add,zpow_neg_one,
      zpow_natCast,div_eq_mul_inv,mul_inv_rev]
    ring
  simp_rw [inner, arc_cauchy] at e
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    mul_assoc ((2 * Real.pi : ℝ):ℂ) I] at e
  rw [Cycle.period, ← intervalIntegral.integral_of_le zero_le_one]
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity : (2*Real.pi:ℝ) ≠ 0)) e

#print axioms round_integral
end
end Bolza.PC
