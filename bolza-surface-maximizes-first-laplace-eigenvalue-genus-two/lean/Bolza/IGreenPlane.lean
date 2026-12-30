import WBochnerDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! # Stokes' formula for coefficients supported inside a disk

Extend by zero across an annulus on which the coefficient vanishes.
The two real directional derivatives integrate to zero by Euclidean
integration by parts.
-/
namespace Bolza.Poincare.Center.Disks
open Complex MeasureTheory Filter Topology Metric Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000

variable {F : ℂ → ℂ}

private theorem plane (h : ContDiff ℝ 1 F) (k : HasCompactSupport F) :
    ∫ z, (D I F z).re = 0 := by
  have d (v : ℂ) : Integrable (fun z => fderiv ℝ F z v) := by
    exact ((h.continuous_fderiv le_rfl).clm_apply continuous_const).integrable_of_hasCompactSupport
      (k.fderiv_apply ℝ v)
  have a (v : ℂ) : ∫ z, fderiv ℝ F z v = 0 := by
    have eq := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := volume) (f := fun _ : ℂ => (1:ℂ)) (g := F) (v := v)
      (by simp [fderiv_const]) (by simpa using d v)
      (by simpa using h.continuous.integrable_of_hasCompactSupport (μ:=volume) k)
      (differentiable_const _) (h.differentiable le_rfl)
    simpa [fderiv_const] using eq
  have i : Integrable (D I F) := ((d 1).add ((d I).const_mul I)).mul_const _
  refine (integral_re i).trans ?_
  simp only [D,integral_mul_const,integral_add (d 1) ((d I).const_mul I),
    integral_const_mul,a,mul_zero,zero_add,zero_mul,map_zero]

theorem disk {r t R : ℝ} (rt : r < t) (tR : t < R)
    (h : ∀ z ∈ ball (0:ℂ) R, ContDiffAt ℝ 1 F z)
    (k : ∀ z ∈ ball (0:ℂ) R, z ∉ closedBall (0:ℂ) r → F z = 0) :
    ∫ z in closedBall (0:ℂ) t, (D I F z).re = 0 := by
  let K := closedBall (0:ℂ) t
  let E := K.indicator F
  have agree {z : ℂ} (hz : z ∈ ball (0:ℂ) R) : E =ᶠ[𝓝 z] F := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    by_cases m : w ∈ K
    · exact indicator_of_mem m _
    · exact (indicator_of_not_mem m _).trans (k w hw
        (fun e => m (closedBall_subset_closedBall rt.le e))).symm
  have out {z : ℂ} (hz : z ∉ K) : E =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw
    exact indicator_of_not_mem hw _
  have diff : ContDiff ℝ 1 E := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases m : z ∈ K
    · have a := closedBall_subset_ball tR m
      exact (h z a).congr_of_eventuallyEq (agree a)
    · exact contDiffAt_const.congr_of_eventuallyEq (out m)
  have co : HasCompactSupport E := by
    apply (isCompact_closedBall (0:ℂ) t).of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_closedBall
    intro z hz
    exact by_contradiction fun m => hz (out m).self_of_nhds
  calc
    _ = ∫ z in K, (D I E z).re := by
      apply setIntegral_congr_fun measurableSet_closedBall
      intro z hz
      simp only [D, (agree (closedBall_subset_ball tR hz)).fderiv_eq]
    _ = ∫ z, (D I E z).re := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      simp [D, (out hz).fderiv_eq, fderiv_const]
    _ = 0 := plane diff co

#print axioms disk
end
end Bolza.Poincare.Center.Disks
