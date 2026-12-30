import XRead
import XEnergy
import XCut
/-! The readout, lengths, restriction, stress pairing, transport and
two-sided agreement are constructed from the same scalar analysis. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000

variable (c : Coding) (a : Laws)
def traceSystem : TraceBanks (columns (c.domain a) pole_measurable).calculus :=
  traces c.basis _ (keepBlock.comp (whole c)) (dropBlock.comp (whole c)) (whole_split c)

theorem restrict_norm (w : ColumnSpace Bulk) :
    ‖(traceSystem c a).restriction w‖ = ‖keepBlock (whole c w)‖ :=
  restriction_norm c.basis (columns (c.domain a) pole_measurable).calculus
    (keepBlock.comp (whole c)) (dropBlock.comp (whole c)) (whole_split c) w

theorem integrate (w : ColumnSpace Bulk) (i : ℕ) (hi : i < 8) (j : ℕ) (hj : j < 8) :
    (traceSystem c a).mirror.matrix w i j =
    ∑ b ∈ Finset.range 36, Gallery.contribution (readCut c w) i j b :=
  (matrix c.basis (columns (c.domain a) pole_measurable).calculus
    (keepBlock.comp (whole c)) (dropBlock.comp (whole c)) (whole_split c) w i hi j hj).trans
      (stress (represents c w) i hi j hj)

variable {u : UpperUniformization} {g : ℝ} (s : ScalarInputs u g)
def measured : Readings s.analysis.tiling.sectionData.data.model where
  traces := traceSystem s.coding s.laws
  bankMeasure := σ
  finite := inferInstance
  lengths b := Atlas.length (Glass.wallAt b)
  arclength := σ_length
  edge _ := Atlas.short _
  coord := sidePoint
  radius := Filter.Eventually.of_forall sidePoint_radius
  integrable := trial_gradient_integrable
  norm := by
    have t := trial_field s
    exact (congrArg (fun v : ℝ => v^2) (restrict_norm s.coding s.laws s.analysis.tiling.f)).trans
      (norm_trial _ (represents_chart _ _ t.1 t.2))
  read := readCut s.coding
  integrate := integrate s.coding s.laws
  finiteColumn := chart_finite (reads _ _ (trial_field s).1 (trial_field s).2)
  common w hw m := by
    obtain ⟨P,d,k,r⟩ := eigen_field s w hw m
    exact chart_common k r (reads _ _ d k)

#print axioms integrate
#print axioms measured
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
