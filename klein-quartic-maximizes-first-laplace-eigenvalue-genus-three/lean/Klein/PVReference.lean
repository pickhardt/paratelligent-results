import PVClassical
import RSpan
/-! # The scalar bound for the metric spectrum
This argument is independent of the local deformation family. -/
namespace Klein.Hexagonal.Poisson
open Stability.Tiles.Triangulation Stability.Tiles.Triangulation.Standard
open Stability.Tiles.Triangulation.Standard.Broken
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 45000
variable {Y K : Type} [MetricSpace Y] [MetricSpace K] {u : UpperUniformization}

structure Reference (a : Calculus K) where
  uniformization : UpperUniformization
  modes : Spectrum uniformization a.eigenvalue
  gauss : ChamberGauss
  estimate : SobolevBound
  weitzenbock : modes.GradientLaw

namespace Reference
variable {a : Calculus K} (s : Reference a)

include s in
theorem classical : 2.67793290664785 < a.eigenvalue ∧ a.eigenvalue < 2.67793290664788 :=
  s.modes.tight s.gauss s.estimate s.weitzenbock

include s in
theorem metric [CompactSpace K] : 2.67793290664785 < first K ∧ first K < 2.67793290664788 := by
  rw [← a.equality]
  exact s.classical

#print axioms metric
end Reference
end
end Klein.Hexagonal.Poisson
