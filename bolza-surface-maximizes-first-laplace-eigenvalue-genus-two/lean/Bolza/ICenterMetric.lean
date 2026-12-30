import IGreenMetric
import IChartCriterion

/-! The side presentation and trace locate the central gap before
the period metric is constructed. Thus the ordinary differentiability
hypothesis for high-gap surfaces already applies at the center. -/
namespace Bolza.Geo
open PeriodSym.Curve PC
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] SheetArea.pointSpace Crossing.Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 32000

variable {D : ChosenDisks} (s : CentralSpectral (sharedBase (borelDisks D))) (o : OrdinaryDisks D)

include s in
theorem center_threshold : 3.838886 ≤ gapOf (familyOn D) Quintic.base.moduli := by
  rw [← borelGap]
  have e := (abs_le.mp s.inputs.octagon.tight).1
  change -0.000000464 ≤ gapOf (familyOn (borelDisks D)) Quintic.base.moduli - Bolza.center at e
  unfold Bolza.center at e
  linarith

def center_metric : SharedMetric (borelDisks D) (centralDensity (borelDisks D)) :=
  metricOfForward (borelForward D _ (o.algebraic _ (center_threshold s)))

def center_data : HyperbolicData (centralDensity (borelDisks D)) :=
  (center_metric s o).data s

#print axioms center_data
end
end Bolza.Geo
