import TwentyBlend
import WAreaSelection
import WStokesCenter

/-! # The marked six-disk quadratic blend

A column is expressed in the oriented frame of each disk. The
partition of unity averages its six values in the common frame
over the surface. The pullback to an ordinary unit disk has the
squared tangent factor and the metric normalization at its center.
-/
namespace Bolza.Quasi.Surface.Layout
open MeasureTheory Mirrors Lens Filter Topology Radial Weight Poincare Poincare.Center
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {centered : Tube.Centered p} {charts : ∀ x, Disk.Chart ν (p x)}
    (q : Layout ν p centered charts) (d : DiskColumn p q.center q.mirrors)

def blendCoeff (x : X) : ℂ :=
  (∑ i, capped (‖q.point i x‖^2) • d.piece i (q.point i x)) / (q.mass x : ℂ)

def blendChart (x : X) (z : ℂ) : ℂ :=
  deriv (transition centered x z) z ^ 2 * (4 * star (q.blendCoeff d (p x z)))

end
end Bolza.Quasi.Surface.Layout
