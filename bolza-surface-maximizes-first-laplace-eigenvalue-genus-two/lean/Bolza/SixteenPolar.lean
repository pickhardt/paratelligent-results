import GeoDiskPolar
import SixteenAverage

/-! # Polar integration in squared radius

The Euclidean area of the disk of squared radius s is πs. The angular
mean has mass one and the variable t is squared Euclidean distance
to the origin. Continuity is only needed inside the open unit disk.
-/
namespace Bolza.Disk
open Real Metric MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1700000

theorem average_cont {f : ℂ → ℝ} (hf : ContinuousOn f (ball 0 1)) {s : ℝ}
    (_hs : 0 ≤ s) (hlt : s < 1) : ContinuousOn (average f) (Icc 0 s) := by
  rw [continuousOn_iff_continuous_restrict]
  let J := Icc (0:ℝ) s
  let z : J × ℝ → ℂ := fun p => circleMap 0 (Real.sqrt p.1.val) p.2
  have hc : Continuous z := by
    unfold z circleMap
    fun_prop
  have hin (p : J × ℝ) : z p ∈ ball (0:ℂ) 1 := by
    rw [mem_ball,dist_zero_right]
    dsimp only [z]
    rw [norm_circleMap_zero, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)).mpr
    linarith only [hlt, show p.1.val ≤ s from p.1.property.2]
  let g : J → ℝ → ℝ := fun x θ => f (z (x,θ))
  have h : Continuous g.uncurry := hf.comp_continuous hc hin
  have main : Continuous (fun x : J => ∫ θ in Icc (0:ℝ) (2*π), g x θ) :=
    continuous_parametric_integral_of_continuous h isCompact_Icc
  have heq : J.restrict (average f) =
      (fun x : J => (∫ θ in Icc (0:ℝ) (2*π), g x θ) / (2*π)) := by
    funext x
    rw [Set.restrict_apply, average, intervalIntegral.integral_of_le (by positivity),
      integral_Icc_eq_integral_Ioc]
  rw [heq]
  exact main.div_const _

private theorem polar_raw (g : ℂ → ℝ) (radius : ℝ) :
    (∫ z in closedBall (0:ℂ) radius, g z) =
      ∫ p in Ioc 0 radius ×ˢ Ioo (-π) π, p.1 * g (circleMap 0 p.1 p.2) := by
  let cut := {p : ℝ × ℝ | p.1 ≤ radius}
  have hm : MeasurableSet cut := measurable_fst measurableSet_Iic
  have e : (Ioi (0:ℝ) ×ˢ Ioo (-π) π) ∩ cut = Ioc 0 radius ×ˢ Ioo (-π) π := by
    ext ⟨r,t⟩
    simp only [cut,mem_prod,mem_inter_iff,mem_Ioi,mem_Ioc,mem_setOf_eq]
    exact and_right_comm
  rw [← integral_indicator measurableSet_closedBall,← Complex.integral_comp_polarCoord_symm,
    ← e,← setIntegral_indicator hm]
  change (∫ p in Ioi 0 ×ˢ Ioo (-π) π, p.1 •
    (closedBall (0:ℂ) radius).indicator g (Complex.polarCoord.symm p)) = _
  apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
  intro p hp
  have v : Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
    rw [Complex.polarCoord_symm_apply,circleMap,zero_add,Complex.exp_mul_I,
      Complex.ofReal_cos,Complex.ofReal_sin]
  have b : Complex.polarCoord.symm p ∈ closedBall (0:ℂ) radius ↔ p ∈ cut := by
    rw [mem_closedBall,dist_zero_right,Complex.norm_polarCoord_symm,
      abs_of_pos (show 0 < p.1 from hp.1)]
    rfl
  dsimp only
  by_cases h : p ∈ cut
  · rw [indicator_of_mem h,indicator_of_mem (b.mpr h),v,smul_eq_mul]
  · rw [indicator_of_not_mem h,indicator_of_not_mem (mt b.mp h),smul_zero]

private theorem in_ball {r s : ℝ} (hr : r ∈ Icc 0 (Real.sqrt s)) (hs : s < 1) (t : ℝ) :
    circleMap 0 r t ∈ ball (0:ℂ) 1 := by
  rw [mem_ball,dist_zero_right,norm_circleMap_zero,abs_of_nonneg hr.1]
  apply hr.2.trans_lt
  exact (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)).mpr (by simpa using hs)

private theorem shift {f : ℂ → ℝ} (hf : ContinuousOn f (ball 0 1))
    {r s : ℝ} (hr : r ∈ Icc 0 (Real.sqrt s)) (hs : s < 1) :
    (∫ t in Ioo (-π) π, f (circleMap 0 r t)) = 2*π * average f (r^2) := by
  let g := fun t => f (circleMap 0 r t)
  have h : Continuous g := hf.comp_continuous
    (show Continuous (circleMap 0 r) by unfold circleMap; fun_prop) (in_ball hr hs)
  have v := intervalIntegral.integral_comp_add_right (a:= -π) (b:=0) g (2*π)
  have hg (t : ℝ) : g (t+2*π) = g t := by unfold g; rw [periodic_circleMap 0 r t]
  simp_rw [hg,show -π+2*π = π by ring,zero_add] at v
  rw [average,Real.sqrt_sq hr.1,mul_div_cancel₀ _ (by positivity : 2*π ≠ 0),
    ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π)]
  change (∫ t in -π..π, g t) = ∫ t in (0:ℝ)..2*π, g t
  rw [← intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable (-π) 0)
      (h.intervalIntegrable 0 π),v,add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable _ _) (h.intervalIntegrable _ _)

private theorem substitute {f : ℂ → ℝ} {s : ℝ} (hs : 0 ≤ s) (hlt : s < 1)
    (hf : ContinuousOn f (ball 0 1)) :
    π * (∫ t in (0:ℝ)..s, average f t) =
      ∫ r in Ioc 0 (Real.sqrt s), π * (average f (r^2) * (2*r)) := by
  have d (r : ℝ) (_h : r ∈ uIcc 0 (Real.sqrt s)) :
      HasDerivAt (fun x => x^2) (2*r) r := by
    simpa using (hasDerivAt_id' r).pow 2
  have c : ContinuousOn (average f) ((fun r => r^2) '' uIcc 0 (Real.sqrt s)) := by
    apply ContinuousOn.mono (s := Icc 0 s) (average_cont hf hs hlt)
    rw [uIcc_of_le (Real.sqrt_nonneg s)]
    rintro _ ⟨r,hr,rfl⟩
    exact ⟨sq_nonneg _,(pow_le_pow_left₀ hr.1 hr.2 2).trans_eq (Real.sq_sqrt hs)⟩
  have sub := intervalIntegral.integral_comp_mul_deriv' d
    (show ContinuousOn (fun r => 2*r) (uIcc 0 (Real.sqrt s)) by fun_prop) c
  rw [Real.sq_sqrt hs, zero_pow (by decide : 2 ≠ 0)] at sub
  rw [← sub, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le (Real.sqrt_nonneg s)]
  rfl

theorem polar {f : ℂ → ℝ} {s : ℝ} (hs : 0 ≤ s) (hlt : s < 1)
    (hf : ContinuousOn f (Metric.ball 0 1)) :
    (∫ z in Metric.closedBall (0:ℂ) (Real.sqrt s), f z) =
      Real.pi * ∫ t in (0:ℝ)..s, average f t := by
  let g := fun p : ℝ × ℝ => p.1 * f (circleMap 0 p.1 p.2)
  have hi : IntegrableOn g (Ioc 0 (Real.sqrt s) ×ˢ Ioo (-π) π)
      ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod ℝ ℝ]
    refine IntegrableOn.mono_set (ContinuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc) ?_) (Set.prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
    have cv : Continuous (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) := by unfold circleMap; fun_prop
    have cf := hf.comp cv.continuousOn
      (show MapsTo (fun p : ℝ × ℝ => circleMap 0 p.1 p.2)
        (Icc 0 (Real.sqrt s) ×ˢ Icc (-π) π) (ball (0:ℂ) 1)
        from fun p hp => in_ball hp.1 hlt p.2)
    exact continuous_fst.continuousOn.mul cf
  rw [substitute hs hlt hf, polar_raw, Measure.volume_eq_prod ℝ ℝ, setIntegral_prod _ hi]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  simp only [g, integral_const_mul, shift hf (Ioc_subset_Icc_self hr) hlt]
  ring

#print axioms average_cont
#print axioms polar
end
end Bolza.Disk
