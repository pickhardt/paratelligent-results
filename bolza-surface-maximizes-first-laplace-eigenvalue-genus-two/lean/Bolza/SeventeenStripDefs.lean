import SeventeenQuotient
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Prod

/-! # The fundamental strip in the signed plane

Use the half-open real interval [0,1) on the axis. The pushforward
of its Lebesgue measure has mass one, and the imaginary part gives
a global signed coordinate transverse to the core.
-/
namespace Bolza.Tube
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1400000

def strip : Set ℂ := {z | z.re ∈ Ico (0:ℝ) 1}

def planeArea (ℓ : ℝ) : Measure ℂ := volume.withDensity
  (fun z : ℂ => ENNReal.ofReal (ℓ * R / (4*Real.pi) * weight z.im))

theorem strip_measurable : MeasurableSet strip :=
  Complex.continuous_re.measurable measurableSet_Ico

variable {S : Type} [MeasurableSpace S]

def axisMeasure (a : ℝ → S) := Measure.map a (volume.restrict (Ico (0:ℝ) 1))

variable [TopologicalSpace S] [BorelSpace S]

theorem axis_prob {a : ℝ → S} (ha : Continuous a) : IsProbabilityMeasure (axisMeasure a) := by
  constructor
  rw [axisMeasure, Measure.map_apply ha.measurable MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ico]
  norm_num

theorem cylinder_map_strip {a : ℝ → S} (ha : Continuous a) :
    (volume.restrict strip).map (cylinderMap a) = (axisMeasure a).prod volume := by
  let D : Set (ℝ × ℝ) := Ico (0:ℝ) 1 ×ˢ univ
  have hD : MeasurableSet D := measurableSet_Ico.prod MeasurableSet.univ
  have eq : strip = Complex.measurableEquivRealProd ⁻¹' D := by
    ext z
    simp [strip, D]
  have unit : (volume.restrict strip).map Complex.measurableEquivRealProd =
      (volume.restrict (Ico (0:ℝ) 1)).prod volume := by
    rw [eq, ← Measure.restrict_map Complex.measurableEquivRealProd.measurable hD,
      Complex.volume_preserving_equiv_real_prod.map_eq]
    simpa only [Measure.restrict_univ] using
      (Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        (Ico (0:ℝ) 1) univ).symm
  have e := Measure.map_prod_map (volume.restrict (Ico (0:ℝ) 1)) (volume : Measure ℝ)
    ha.measurable measurable_id
  rw [Measure.map_id, ← unit, Measure.map_map (ha.measurable.prodMap measurable_id)
    Complex.measurableEquivRealProd.measurable] at e
  exact e.symm

#print axioms axis_prob
#print axioms cylinder_map_strip
end
end Bolza.Tube
