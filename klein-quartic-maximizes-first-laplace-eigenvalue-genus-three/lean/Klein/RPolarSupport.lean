import RPolarDef

/-! The origin has zero mass. The polar density is finite on the rectangle
and the image measure is supported on the indicated closed subdisk. -/
namespace Klein.Stability.Tiles.Triangulation
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2850000
set_option maxRecDepth 29000
open Real MeasureTheory ComplexTest Filter


theorem polar_measurable : Measurable (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) := by
  apply Continuous.measurable
  unfold circleMap
  fun_prop

theorem polar_radial : ∀ᵐ x ∂polarRectangle, x.1 ∈ Set.Ioc (0:ℝ) 0.753 := by
  unfold polarRectangle
  exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)

theorem polar_nonnegative :
    ∀ᵐ x ∂polarRectangle, 0 ≤ volumeFactor x.1 := by
  filter_upwards [polar_radial] with x hx
  have := hx.1
  unfold volumeFactor
  positivity

private theorem polar_range :
    ∀ᵐ u ∂polarArea, ‖circleMap 0 u.1 u.2‖ ∈ Set.Ioc (0:ℝ) 0.753 := by
  have h : ∀ᵐ x ∂polarArea, x.1 ∈ Set.Ioc (0:ℝ) 0.753 :=
    polar_radial.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [h] with x hx
  rwa [norm_circleMap_zero,abs_of_pos hx.1]

theorem patch_zero : hyperbolicPatch {0} = 0 := by
  rw [hyperbolicPatch,Measure.map_apply polar_measurable (measurableSet_singleton _)]
  apply measure_mono_null _ (ae_iff.mp polar_range)
  intro x hx
  change circleMap 0 x.1 x.2 = 0 at hx
  change ¬ ‖circleMap 0 x.1 x.2‖ ∈ Set.Ioc (0:ℝ) 0.753
  rw [hx,norm_zero]
  exact fun h => lt_irrefl _ h.1

theorem patch_supported : ∀ᵐ z ∂hyperbolicPatch, ‖z‖ ≤ 0.753 := by
  rw [hyperbolicPatch,ae_map_iff polar_measurable.aemeasurable
    (measurableSet_le measurable_norm measurable_const)]
  exact polar_range.mono (fun _ e => e.2)

#print axioms patch_zero
#print axioms patch_supported
end
end Klein.Stability.Tiles.Triangulation
