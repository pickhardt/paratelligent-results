import RLinear
import QTransport

/-! Differential forms in the same centered disk frames as the three
canonical coordinate forms. -/
namespace Klein.Stability.Tiles.Triangulation
open Symmetry.Canonical Filter Topology Jets CyclicCover Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option maxRecDepth 29000

open MeasureTheory ComplexTest
variable {S : Type} [TopologicalSpace S] [MeasurableSpace S]
  {μ : Measure S} {d : Trivialization μ}


structure DifferentialForm (b : Disks d) where
  value : S → ℂ
  continuous : Continuous value
  localValue : S → ℂ → ℂ
  hol : ∀ x, DifferentiableOn ℂ (localValue x) (_root_.Metric.ball 0 1)
  change : ∀ x z, ‖z‖ < 1 → direct (d.orientation x) (value (d.pt x z)) =
    b.forms.scale x z * localValue x z

end
end Klein.Stability.Tiles.Triangulation
