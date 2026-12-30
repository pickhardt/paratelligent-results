import HScalarPolar
import HScalarPoisson

/-! # Integrating over a complete circle

For negative geodesic radii the signed parametrization differs by a
half-turn. Its mean therefore agrees with the squared-radius convention
on both sides of the origin. -/
namespace Bolza.Quasi.Surface.PolarDisk
open Filter Topology Metric Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2900000

theorem signed_avg (f : ℂ → ℝ) (t : ℝ) :
    radialAverage f t = avg (fun θ => f (P t θ)) := by
  by_cases p : 0 ≤ t
  · simp only [positiveP p,radialAverage,Disk.average,avg]
  have n : R t ≤ 0 := by
    rw [scale]
    exact mul_nonpos_of_nonpos_of_nonneg (sinh_nonpos_iff.mpr (not_le.mp p).le) (Kpos t).le
  have e (θ : ℝ) : P t θ = (-1:ℂ) * circleMap 0 (√(circleSq t)) θ := by
    rw [← Rsq,Real.sqrt_sq_eq_abs,abs_of_nonpos n,P,E,Complex.real_smul,circleMap_zero,
      circleMap_zero,Complex.ofReal_one,one_mul,Complex.ofReal_neg]
    ring
  simp_rw [e]
  exact (Disk.average_rotate f (circleSq t) (by norm_num : ‖(-1:ℂ)‖ = 1)).symm

theorem linear_avg {a b d g : ℝ → ℝ} {c e : ℝ}
    (ca : Continuous a) (cb : Continuous b) (cd : Continuous d)
    (h : ∀ t, a t + c * b t + e * d t = -g t) (zero : avg d = 0) :
    avg a = -avg g - c * avg b := by
  have t : avg (fun t => a t + c * b t + e * d t) = -avg g := by
    simp_rw [h]
    rw [avg,intervalIntegral.integral_neg,avg,neg_div]
  have eq : avg (fun t => a t + c * b t + e * d t) =
      avg a + c * avg b + e * avg d := by
    have u : Continuous (fun t => c * b t) := continuous_const.mul cb
    have v : Continuous (fun t => e * d t) := continuous_const.mul cd
    unfold avg
    rw [intervalIntegral.integral_add ((ca.add u).intervalIntegrable _ _) (v.intervalIntegrable _ _),
      intervalIntegral.integral_add (ca.intervalIntegrable _ _) (u.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    ring
  rw [eq,zero,mul_zero,add_zero] at t
  exact eq_sub_of_add_eq t

#print axioms signed_avg
end
end Bolza.Quasi.Surface.PolarDisk
