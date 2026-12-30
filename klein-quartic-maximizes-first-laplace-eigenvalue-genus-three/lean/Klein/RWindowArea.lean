import RWindow

/-! It suffices to compare areas of compact subsets inside the support
of the polar measure. Inner regularity then yields the global measure
inequality for each projective chart. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory ComplexTest Symmetry.Canonical ComplexColumn _root_.Metric
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 28000
variable {S B : Type} [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableSpace B] {μ : Measure S} [IsFiniteMeasure μ]
  {ν : Measure B} [IsFiniteMeasure ν] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ}
  {a : Triangulation H μ ν g}

namespace Layout
variable (r : Layout a)

theorem window_bound (x : S) (ρ : Measure KleinCurve) [IsFiniteMeasure ρ]
    (h : ∀ E : Set ℂ, IsCompact E → E ⊆ closedBall (0:ℂ) 0.753 →
      hyperbolicPatch E ≤ ρ (r.window x '' E)) :
    Measure.map (r.window x) hyperbolicPatch ≤ ρ := by
  let K := closedBall (0:ℂ) 0.753
  have compact : IsCompact K := isCompact_closedBall _ _
  have support : hyperbolicPatch Kᶜ = 0 := by
    apply ae_iff.mp
    filter_upwards [patch_supported] with z hz
    simpa only [K,mem_closedBall,dist_zero_right] using hz
  haveI : IsFiniteMeasure hyperbolicPatch := by
    constructor
    rw [← measure_inter_conull support,Set.univ_inter]
    exact (h K compact Set.Subset.rfl).trans_lt (measure_lt_top _ _)
  apply Measure.le_iff.mpr
  intro U hU
  rw [Measure.map_apply (r.window_measurable x) hU,← measure_inter_conull support]
  have m := ((r.window_measurable x) hU).inter compact.measurableSet
  rw [m.measure_eq_iSup_isCompact hyperbolicPatch]
  refine iSup_le fun E => iSup_le fun hE => iSup_le fun cE => ?_
  exact (h E cE (fun _ hz => (hE hz).2)).trans
    (measure_mono (Set.image_subset_iff.mpr fun _ hz => (hE hz).1))

#print axioms window_bound
end Layout
end
end Klein.Stability.Tiles.Triangulation
