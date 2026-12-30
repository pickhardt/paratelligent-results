import WStokesCore
import WBochnerBlend

/-! # The quadratic projection from the smooth test core

Only the glued coefficient must define a global C¹ quadratic
differential. Projection is applied to the raw L² field, whose
representative can jump along the seams. -/
namespace Bolza.Poincare.Atlas.Core
open MeasureTheory Quasi.Weight
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {a : Atlas μ} (s : Core a) {raw : L μ}
    (g : CenteredGerms raw) (f : a.Form 2 g.chart)

def blend : Blend s.diskTests.toLowering raw :=
  g.toBlend s.diskTests (s.green g.sectionData f)

include f in
theorem projection (vol : μ.real Set.univ = 4*Real.pi) :
    ‖s.diskTests.toLowering.project raw - raw‖ ≤ budget + δ :=
  (s.blend g f).to_raw vol

include f in
theorem smooth_projection (vol : μ.real Set.univ = 4*Real.pi) :
    ‖s.diskTests.toLowering.project raw - g.smooth‖ ≤ budget :=
  (s.blend g f).to_blend vol

#print axioms projection
#print axioms smooth_projection
end
end Bolza.Poincare.Atlas.Core
