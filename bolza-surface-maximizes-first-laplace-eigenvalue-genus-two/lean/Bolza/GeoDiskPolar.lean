import GeoDiskRadius
import PeriodDiskContinuous
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! The integral defining the local mass is the ordinary Euclidean
integral of 4(1-|z|²)² |f(z)|² on the embedded disc. The radial variable
in PeriodDisk.mass is squared radius, so this includes both the polar
Jacobian and the substitution x = r². -/
namespace Bolza.PeriodDisk
open Real Metric MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1700000

private theorem polar (g : ℂ → ℝ) :
    (∫ z in patch, g z) =
      ∫ p in Ioc 0 radius ×ˢ Ioo (-π) π, p.1 * g (circleMap 0 p.1 p.2) := by
  let cut := {p : ℝ × ℝ | p.1 ≤ radius}
  have hm : MeasurableSet cut := measurable_fst measurableSet_Iic
  have e : (Ioi (0:ℝ) ×ˢ Ioo (-π) π) ∩ cut = Ioc 0 radius ×ˢ Ioo (-π) π := by
    ext ⟨r,t⟩
    simp only [cut,mem_prod,mem_inter_iff,mem_Ioi,mem_Ioc,mem_setOf_eq]
    exact and_right_comm
  rw [← integral_indicator patch_measurable,← Complex.integral_comp_polarCoord_symm,
    ← e,← setIntegral_indicator hm]
  change (∫ p in Ioi 0 ×ˢ Ioo (-π) π, p.1 • patch.indicator g (Complex.polarCoord.symm p)) = _
  apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
  intro p hp
  have v : Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
    rw [Complex.polarCoord_symm_apply,circleMap,zero_add,Complex.exp_mul_I,
      Complex.ofReal_cos,Complex.ofReal_sin]
  have b : Complex.polarCoord.symm p ∈ patch ↔ p ∈ cut := by
    rw [patch,mem_closedBall,dist_zero_right,Complex.norm_polarCoord_symm,
      abs_of_pos (show 0 < p.1 from hp.1)]
    rfl
  dsimp only
  by_cases h : p ∈ cut
  · rw [indicator_of_mem h,indicator_of_mem (b.mpr h),v,smul_eq_mul]
  · rw [indicator_of_not_mem h,indicator_of_not_mem (mt b.mp h),smul_zero]

private theorem in_ball {r : ℝ} (hr : r ∈ Icc 0 radius) (t : ℝ) :
    circleMap 0 r t ∈ ball (0:ℂ) 1 := by
  rw [mem_ball,dist_zero_right,norm_circleMap_zero,abs_of_nonneg hr.1]
  exact hr.2.trans_lt radius_small

private theorem shift {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {r : ℝ} (hr : r ∈ Icc 0 radius) :
    (∫ t in Ioo (-π) π, ‖f (circleMap 0 r t)‖^2) = angular f (r^2) := by
  let g := fun t => ‖f (circleMap 0 r t)‖^2
  have h : Continuous g := (hf.continuousOn.comp_continuous
    (show Continuous (circleMap 0 r) by unfold circleMap; fun_prop) (in_ball hr)).norm.pow 2
  have v := intervalIntegral.integral_comp_add_right (a:= -π) (b:=0) g (2*π)
  have hg (t : ℝ) : g (t+2*π) = g t := by unfold g; rw [periodic_circleMap 0 r t]
  simp_rw [hg,show -π+2*π = π by ring,zero_add] at v
  rw [angular,Real.sqrt_sq hr.1,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π)]
  change (∫ t in -π..π, g t) = ∫ t in (0:ℝ)..2*π, g t
  rw [← intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable (-π) 0)
      (h.intervalIntegrable 0 π),v,add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable _ _) (h.intervalIntegrable _ _)

private theorem substitute {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) :
    mass f = ∫ r in Ioc 0 radius, 2 * (radial f (r^2) * (2*r)) := by
  have d (r : ℝ) (_h : r ∈ uIcc 0 radius) :
      HasDerivAt (fun x => x^2) (2*r) r := by
    simpa using (hasDerivAt_id' r).pow 2
  have c : ContinuousOn (radial f) ((fun r => r^2) '' uIcc 0 radius) := by
    apply ContinuousOn.mono (s := Icc 0 0.41)
      (((continuousOn_const.sub continuousOn_id).pow 2).mul (angular_continuous hf))
    rw [uIcc_of_le radius_pos.le]
    rintro _ ⟨r,hr,rfl⟩
    exact ⟨sq_nonneg _,(pow_le_pow_left₀ hr.1 hr.2 2).trans_eq radius_sq⟩
  have sub := intervalIntegral.integral_comp_mul_deriv' d
    (show ContinuousOn (fun r => 2*r) (uIcc 0 radius) by fun_prop) c
  rw [radius_sq,zero_pow (by decide : 2 ≠ 0)] at sub
  rw [mass,← sub,← intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le radius_pos.le]
  rfl

def euclidean (f : ℂ → ℂ) (z : ℂ) : ℝ := 4 * (1-‖z‖^2)^2 * ‖f z‖^2

theorem mass_eq {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) :
    mass f = ∫ z in patch, euclidean f z := by
  let g := fun p : ℝ × ℝ => p.1 * euclidean f (circleMap 0 p.1 p.2)
  have hi : IntegrableOn g (Ioc 0 radius ×ˢ Ioo (-π) π) ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod ℝ ℝ]
    refine IntegrableOn.mono_set (ContinuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc) ?_) (Set.prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
    have cv : Continuous (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) := by unfold circleMap; fun_prop
    have cf := hf.continuousOn.comp cv.continuousOn
      (show MapsTo (fun p : ℝ × ℝ => circleMap 0 p.1 p.2)
        (Icc 0 radius ×ˢ Icc (-π) π) (ball (0:ℂ) 1) from fun p hp => in_ball hp.1 p.2)
    exact continuous_fst.continuousOn.mul ((continuousOn_const.mul
      ((continuousOn_const.sub (cv.norm.pow 2).continuousOn).pow 2)).mul (cf.norm.pow 2))
  rw [substitute hf,polar,Measure.volume_eq_prod ℝ ℝ,setIntegral_prod _ hi]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  have a : 0 ≤ r := hr.1.le
  simp only [g,euclidean,norm_circleMap_zero,abs_of_nonneg a,integral_const_mul,
    shift hf (Ioc_subset_Icc_self hr),radial]
  ring

#print axioms mass_eq
end
end Bolza.PeriodDisk
