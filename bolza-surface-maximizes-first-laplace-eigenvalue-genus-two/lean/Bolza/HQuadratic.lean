import HGerms
import HBlendMeas
import HBlendTensor
import HWeightSelected
import HScalar
import HSixAdjusted
import WRealize

/-! # The central quadratic certificate from a marked disk

The raw and smoothed sections have one common choice of the three
disk columns. Thus the frame relation for the primary and its two
neighbors controls the error of the section to which Stokes applies. -/
namespace Bolza.Quasi.Surface.Layout
open MeasureTheory Mirrors Filter Topology Poincare.Center
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 28000
variable {X Q : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {centered : Tube.Centered p} {charts : ∀ x, Disk.Chart ν (p x)}
    (q : Layout ν p centered charts)
    (r : ProgramIdentities) (a : q.MirrorIdentities) (trace : Thermal.DiskTrace ν p q.res.lam)
    (m : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => p x z)
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]

def gluedColumn (a : q.MirrorIdentities) (m : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => p x z)
    (i : Fin 3) : Weight.CenteredGerms (coefficient (q.rawWeights m) i) :=
  q.centeredGerms (q.rowColumn i) a (q.column_mirror i) (q.coefficient_piece m i)
    (q.blendChart_measurable (q.rowColumn i) m)

def quadraticCharts (m : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => p x z)
    (s : Stokes centered (area ν)) (model : AnalyticModel centered (area ν) Q)
    (reg : AnalyticModel.Weyl ((canonical centered (area ν)).core s)) :
    Quadratics.ChartData (q.adjusted r a trace) q.mirrorGerm centered Q where
  stokes := s
  model := model
  regular := reg
  cross := q.adjusted_cross r a trace
  raw := q.rawWeights m
  base := q.rawWeights_base m _ rfl
  law := q.rawWeights_law m
  selectRows := q.selected m
  germs := q.gluedColumn a m
  tensor i := q.blendChart_tensor (q.rowColumn i)
  smooth i := q.blendChart_smooth (q.rowColumn i)

#print axioms gluedColumn
#print axioms quadraticCharts
end
end Bolza.Quasi.Surface.Layout
