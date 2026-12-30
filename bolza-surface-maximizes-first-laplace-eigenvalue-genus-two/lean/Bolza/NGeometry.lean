import NHodge
import IGreenMetric
import IChartCriterion

namespace Bolza.Geo
open MeasureTheory PeriodSym.Curve GeoProducts Quasi Quasi.Surface Metric Filter Topology
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] SheetArea.pointSpace Crossing.Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 850000
set_option maxRecDepth 32000

variable {D : ChosenDisks} {ρ : Point → ℝ}

/-- The common metric of the marked disks supplies the Dirichlet space data. -/
theorem SharedMetric.energy (a : SharedMetric D ρ)
    (mark : (sharedBase D).Y.Curve)
    (sides : Mirrors.Oct.Presentation ((sharedBase D).cover mark))
    (meas : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => (sharedBase D).cover x z)
    (d : Density ρ) : Energy d := by
  let B := sharedBase D
  have sys := (Mirrors.Oct.presentation_iff.mp sides).lengths B.centered
  let m := a.common.ofLengths sys
  let j := (centralId D).toMeasurableEquiv.trans SheetArea.borelEquiv
  have mp := monic_measure (centralId D) B.centered B.charts m.disks (a.coverOfLengths sys)
  exact m.energy_of_disks B.centered j.toEquiv (a.coverOfLengths sys) meas B.charts
    mp j.measurableEmbedding sys

theorem marked_energy (D : ChosenDisks)
    (mark : (sharedBase D).Y.Curve)
    (sides : Mirrors.Oct.Presentation ((sharedBase D).cover mark))
    (meas : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => (sharedBase D).cover x z)
    (o : Crossing.OrdinaryProjection (sharedBase D).Y (sharedBase D).cover)
    (d : Density (centralDensity D)) : Energy d :=
  (metricOfForward (D:=D) (o.forward (sharedBase D).centered)).energy mark sides meas d

#print axioms SharedMetric.energy
#print axioms marked_energy
end
end Bolza.Geo
