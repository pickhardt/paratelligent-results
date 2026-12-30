import MFinal
import NGeometry
import NPeriodFrame

/-! The period input is independent of the disk family. The chart estimates
provide the whole energy field. Only the chosen four paths, their evaluations
and the inverse direction of Torelli enter the marking. -/
namespace Bolza.Geo
open PeriodSym.Curve PC Quasi Quasi.Surface MeasureTheory Metric
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] SheetArea.pointSpace Crossing.Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 19000000
set_option synthInstance.maxHeartbeats 1100000
set_option maxRecDepth 46000

structure ClassicalPeriods where
  a : PeriodFrame
  k : PoleLaws a.hom
  ex : DeRhamExact a.hom
  H : SurfaceLaw
  eh : ClassicalEhresmann

variable {D : ChosenDisks}

theorem CentralBasis.energy (s : CentralBasis D) (o : OrdinaryDisks D) :
    ∀ d : Density (centralDensity D), Energy d := by
  rw [← s.density]
  exact (center_metric s.spectral (s.ordinary o)).energy s.spectral.mark s.spectral.sides s.spectral.meas

def ClassicalPeriods.raw (l : ClassicalPeriods) (s : CentralBasis D) (o : OrdinaryDisks D) :
    RawPeriods (centralDensity D) where
  a := l.a.basis
  k := l.k
  ex := l.ex
  u := s.energy o
  H := l.H
  eh := l.eh

#print axioms CentralBasis.energy
#print axioms ClassicalPeriods.raw
end
end Bolza.Geo
