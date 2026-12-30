import WTestsBase
import SixteenPolar
import EighteenCircles

/-! # Uniform angular probability measure pushed forward to the chart -/
namespace Bolza.Quasi.Surface
open MeasureTheory Metric Set Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000

variable {X : Type} [MeasurableSpace X] (p : ℂ → X) (t : ℝ)

def roundMeasure : Measure X := ENNReal.ofReal ((2*π)⁻¹) •
  Measure.map (p ∘ circleMap 0 (Real.sqrt t)) (volume.restrict (Ioc 0 (2*π)))

private theorem mc (hp : Measurable p) : Measurable (p ∘ circleMap 0 (Real.sqrt t)) :=
  hp.comp (show Continuous (circleMap 0 (Real.sqrt t)) by unfold circleMap; fun_prop).measurable

theorem round_probability (hp : Measurable p) : IsProbabilityMeasure (roundMeasure p t) := by
  constructor
  rw [roundMeasure,Measure.smul_apply,Measure.map_apply (mc p t hp) MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ (by positivity),ENNReal.ofReal_one]

theorem round_average (hp : Measurable p) {f : X → ℝ} (hf : Measurable f) :
    (∫ z, f z ∂roundMeasure p t) = Disk.average (f ∘ p) t := by
  rw [roundMeasure,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    integral_map (mc p t hp).aemeasurable hf.aestronglyMeasurable,Disk.average,
    intervalIntegral.integral_of_le (by positivity),div_eq_inv_mul]
  rfl

#print axioms round_probability
#print axioms round_average
end
end Bolza.Quasi.Surface
