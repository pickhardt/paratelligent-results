import PeriodSymRound
import Mathlib.MeasureTheory.Integral.Prod

/-! The circular contour has radius 3/4, while the cosine arc is confined
to the closed disk of radius 1/2 about the same center. Thus the Cauchy
kernel is continuous on the entire parameter rectangle. -/
namespace Bolza.PC.RoundPath
open MeasureTheory
noncomputable section
set_option maxHeartbeats 1400000

theorem arc_ne (s t : ℝ) :
    path s - ((1/2:ℂ) + (Real.cos t:ℂ)/2) ≠ 0 := by
  intro e
  have a := congrArg norm (add_left_cancel (show (1/2:ℂ) + circleMap 0 (3/4) (2*Real.pi*s) =
    1/2 + (Real.cos t:ℂ)/2 from sub_eq_zero.mp e))
  rw [norm_circleMap_zero,abs_of_pos (by norm_num : (0:ℝ) < 3/4),norm_div,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat] at a
  linarith only [a,Real.abs_cos_le_one t]

theorem arc_swap (f : ℝ → ℂ) (hf : ContinuousOn f (Set.Icc (0:ℝ) 1)) :
    (∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..2*Real.pi,
      f s * (path s - ((1/2:ℂ) + (Real.cos t:ℂ)/2))⁻¹) =
    ∫ t in (0:ℝ)..2*Real.pi, ∫ s in (0:ℝ)..1,
      f s * (path s - ((1/2:ℂ) + (Real.cos t:ℂ)/2))⁻¹ := by
  have pos : (0:ℝ) ≤ 2*Real.pi := by positivity
  simp only [intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le pos,← integral_Icc_eq_integral_Ioc]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  let rectangle := Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) (2*Real.pi)
  have a : ContinuousOn (fun z : ℝ × ℝ => f z.1) rectangle :=
    hf.comp continuous_fst.continuousOn (fun _ h => h.1)
  have b : Continuous (fun z : ℝ × ℝ => path z.1 - ((1/2:ℂ) + (Real.cos z.2:ℂ)/2)) :=
    (smooth.continuous.comp continuous_fst).sub
      (continuous_const.add ((Complex.continuous_ofReal.comp
        (Real.continuous_cos.comp continuous_snd)).div_const _))
  exact (a.mul (b.continuousOn.inv₀ (fun z _ => arc_ne z.1 z.2))).integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)

#print axioms arc_swap
end
end Bolza.PC.RoundPath
