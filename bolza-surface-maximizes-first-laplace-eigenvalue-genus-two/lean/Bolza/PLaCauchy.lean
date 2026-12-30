import PLaPrimitive

/-! # Cauchy moments of an analytic function

The coefficients of the Cauchy power series equal the normalized Taylor
coefficients. The circle integral is taken with positive orientation.
-/
namespace Bolza.Geo.InfinityChart
open PC PC.Bilinear Filter Topology FormalMultilinearSeries Complex Metric
open scoped NNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000

variable {F : ℂ → ℂ} {r : ℝ}

theorem cauchy_moment (hr : 0 < r) (hf : AnalyticAt ℂ F 0)
    (hd : DifferentiableOn ℂ F (closedBall 0 r)) (n : ℕ) :
    (∮ t in C((0:ℂ),r), t⁻¹^n * (t⁻¹ * F t)) =
      2 * (Real.pi:ℂ) * I * (iteratedDeriv n F 0 / (n.factorial:ℂ)) := by
  let R : ℝ≥0 := ⟨r,hr.le⟩
  have hp := hd.hasFPowerSeriesOnBall (R:=R) (show 0 < R from hr)
  have same := hp.hasFPowerSeriesAt.eq_formalMultilinearSeries hf.hasFPowerSeriesAt
  have h := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p n (fun _ => 1)) same
  change (cauchyPowerSeries F 0 r n fun _ => 1) =
    (ofScalars ℂ (fun k => iteratedDeriv k F 0 / (k.factorial:ℂ)) n fun _ => 1) at h
  rw [cauchyPowerSeries_apply,ofScalars_apply_eq] at h
  simp only [sub_zero,one_div,smul_eq_mul,one_pow,mul_one] at h
  rw [← h,mul_inv_cancel_left₀]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero

theorem sum_on_circle {ι : Type} (s : Finset ι) (A : ι → ℂ → ℂ) (hr : 0 < r)
    (h : ∀ i ∈ s, ContinuousOn (A i) (sphere 0 r)) :
    (∮ t in C((0:ℂ),r), ∑ i ∈ s, A i t) =
      ∑ i ∈ s, ∮ t in C((0:ℂ),r), A i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [circleIntegral]
  | @insert i s hn ih =>
    have g : ∀ j ∈ s, ContinuousOn (A j) (sphere 0 r) :=
      fun j hj => h j (Finset.mem_insert_of_mem hj)
    have gc : ContinuousOn (fun t => ∑ j ∈ s, A j t) (sphere 0 r) :=
      continuousOn_finset_sum s g
    simp only [Finset.sum_insert hn]
    rw [circleIntegral.integral_add ((h i (Finset.mem_insert_self _ _)).circleIntegrable hr.le)
      (gc.circleIntegrable hr.le),ih g]

#print axioms cauchy_moment
#print axioms sum_on_circle
end
end Bolza.Geo.InfinityChart
