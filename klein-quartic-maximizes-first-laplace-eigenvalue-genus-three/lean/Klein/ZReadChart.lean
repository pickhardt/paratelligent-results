import ZReadGrad

/-! # Centered maps descend through all chamber representatives
The centered disk and the representative selected by the seed agree
as points of the quartic, including at an edge or vertex. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken Hurwitz DeckFrame _root_.Metric
open Symmetry.Canonical ComplexColumn Symmetry.Projective
open scoped Topology RealInnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5100000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 38000
variable {u : UpperUniformization} {g : ℝ}

variable (s : ScalarInputs u g)

theorem chart_in (x : Faces) {z : ℂ} (h : ‖z‖ < 1) :
    ‖centerChart s x z‖ < 1 := by
  rw [centerChart,Function.comp_apply]
  apply Motion.maps
  rwa [direct_norm]

theorem chart_site (x : Faces) {z : ℂ} (h : ‖z‖ < 1) :
    (s.analysis.realized u).tiling.chambers.layout.site x z = centerChart s x z :=
  ((s.analysis.realized u).tiling.chambers.layout.frame_site x h).symm

theorem chart_position (x : Faces) :
    (s.analysis.realized u).tiling.chambers.layout.center x = place x.1 x.2.val := by
  rw [Layout.center,chart_site s x (by simp),centerChart_0]

theorem chart_projects (x : Faces) {z : ℂ} (h : ‖z‖ < 1) :
    u.placeMap ((generator s).seed.disks.pt x z) = u.p (upperPoint (centerChart s x z)) := by
  let t := (s.analysis.realized u).tiling
  let r := t.chambers.layout
  let b := t.measure.selection t.chambers.trace
  have e := (r.cover.fibers _ _ (r.center_in (b.natural.pt x z))
    (r.site_in x h)).mp (b.locate x h)
  have i := place_in (b.natural.pt x z).1 (b.natural.pt x z).2.property.1
  apply (u.data.exact_fibers i (chart_in s x h)).mpr
  rw [← chart_position s,← chart_site s x h]
  exact e

#print axioms chart_projects
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
