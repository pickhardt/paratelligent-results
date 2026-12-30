import PeriodGraphInfinity
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Analyticity of the binomial branch used in the Bolza periods.
The series has radius at least one, and its value at the origin
selects the square root with constant coefficient one. -/
namespace Bolza.Geo.InfinityChart
open PeriodNorm FormalMultilinearSeries
open scoped NNReal ENNReal
noncomputable section
set_option maxHeartbeats 1000000

def root (z : ℂ) : ℂ := ∑' n, kernelTerm z n

private theorem root_series : root = ofScalarsSum (fun n => (a n:ℂ)) := by
  funext z
  simp only [root,kernelTerm,ofScalars_sum_eq,smul_eq_mul]

theorem root_zero : root 0 = 1 := by
  rw [root_series,ofScalarsSum_zero]
  simp [a,Nat.centralBinom]

theorem analytic_root {z : ℂ} (hz : ‖z‖ < 1) : AnalyticAt ℂ root z := by
  let p := ofScalars ℂ (fun n => (a n:ℂ))
  have hr : ((1:ℝ≥0):ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_bound 1
    intro n
    simpa only [p,ofScalars_norm,Complex.norm_real,Real.norm_of_nonneg (a_nonneg n),
      NNReal.coe_one,one_pow,mul_one] using a_le n
  have h : z ∈ EMetric.ball (0:ℂ) p.radius := by
    refine EMetric.mem_ball.mpr (lt_of_lt_of_le ?_ hr)
    simpa using edist_lt_ofReal.mpr (show dist z 0 < 1 by simpa using hz)
  rw [root_series]
  exact (p.hasFPowerSeriesOnBall (lt_of_lt_of_le (by simp) hr)).analyticOnNhd z h

theorem root_ne {z : ℂ} (hz : ‖z‖ < 1) : root z ≠ 0 := by
  have h : 1-z ≠ 0 := sub_ne_zero.mpr (fun e => by rw [← e,norm_one] at hz; exact hz.false)
  intro e
  have r : root z ^ 2 = (1-z)⁻¹ := root_square hz
  rw [e,zero_pow (by decide)] at r
  exact inv_ne_zero h r.symm

theorem kernel_zero : PC.Infinity.kernel 0 = 1 := by
  change root (0^8) = 1
  rw [zero_pow (by decide),root_zero]

theorem kernel_ne {t : ℂ} (ht : ‖t‖ < 1) : PC.Infinity.kernel t ≠ 0 :=
  root_ne (PC.Infinity.small ht)

theorem analytic_kernel {t : ℂ} (ht : ‖t‖ < 1) :
    AnalyticAt ℂ PC.Infinity.kernel t :=
  (analytic_root (PC.Infinity.small ht)).comp (f := fun z : ℂ => z^8)
    (analyticAt_id.fun_pow 8)

#print axioms analytic_kernel
end
end Bolza.Geo.InfinityChart
