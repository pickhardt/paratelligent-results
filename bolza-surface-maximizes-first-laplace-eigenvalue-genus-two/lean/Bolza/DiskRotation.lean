import DiskCharts
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Multiplication by a unit complex number preserves the Euclidean
area measure and the radial density of hyperbolic area. -/
namespace Bolza.Geo.DiskCharts
open MeasureTheory
noncomputable section

private def turn {a : ℂ} (ha : ‖a‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  let hn : a ≠ 0 := norm_ne_zero_iff.mp (ha ▸ one_ne_zero)
  { (LinearEquiv.smulOfNeZero ℂ ℂ a hn).restrictScalars ℝ with
    norm_map' z := by
      change ‖a * z‖ = ‖z‖
      rw [norm_mul,ha,one_mul] }

theorem measurableSet_rotate {a : ℂ} (ha : ‖a‖ = 1) {s : Set ℂ} (hs : MeasurableSet s) :
    MeasurableSet ((fun z => a * z) '' s) :=
  (turn ha).toMeasurableEquiv.measurableEmbedding.measurableSet_image' hs

theorem rotate_area {a : ℂ} (ha : ‖a‖ = 1) (s : Set ℂ) :
    (∫⁻ z in (fun z => a * z) '' s, PeriodDisk.areaDensity z) =
      ∫⁻ z in s, PeriodDisk.areaDensity z := by
  let r := turn ha
  change (∫⁻ z in r '' s, PeriodDisk.areaDensity z) = _
  have hm : MeasurableEmbedding r := r.toMeasurableEquiv.measurableEmbedding
  rw [← r.measurePreserving.setLIntegral_comp_emb hm PeriodDisk.areaDensity s]
  simp only [PeriodDisk.areaDensity,LinearIsometryEquiv.norm_map]

#print axioms measurableSet_rotate
#print axioms rotate_area
end
end Bolza.Geo.DiskCharts
