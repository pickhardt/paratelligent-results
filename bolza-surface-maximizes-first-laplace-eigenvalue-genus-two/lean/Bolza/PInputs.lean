import NPeriods
import PReduce

/-! # Period input in terms of the two contour identities -/
namespace Bolza.Geo
open PeriodSym.Curve PC Quasi Quasi.Surface MeasureTheory Metric
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] SheetArea.pointSpace Crossing.Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 19000000
set_option synthInstance.maxHeartbeats 1100000
set_option maxRecDepth 46000

structure ContourPeriods where
  a : PeriodFrame
  ex : DeRhamExact a.hom
  contour : MonicContour a.reference
  H : SurfaceLaw
  eh : ClassicalEhresmann

def ContourPeriods.classicalData (l : ContourPeriods) : ClassicalPeriods :=
  ⟨l.a,l.a.poleLaws l.ex l.contour,l.ex,l.H,l.eh⟩

def ClassicalPeriods.toContour (l : ClassicalPeriods) : ContourPeriods :=
  ⟨l.a,l.ex,PoleLaws.contour (a:=l.a) l.k,l.H,l.eh⟩

theorem ContourPeriods.available_iff :
    Nonempty ContourPeriods ↔ Nonempty ClassicalPeriods :=
  ⟨fun ⟨l⟩ => ⟨l.classicalData⟩,fun ⟨l⟩ => ⟨l.toContour⟩⟩

#print axioms ContourPeriods.classicalData
#print axioms ClassicalPeriods.toContour
#print axioms ContourPeriods.available_iff
end
end Bolza.Geo
