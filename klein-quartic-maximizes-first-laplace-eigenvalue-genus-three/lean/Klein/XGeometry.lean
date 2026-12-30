import XBand
import XReturn
/-! # Geometric input after developing the closed circuit
The analytic strip map is fixed. An area chart must represent this
particular strip modulo the arithmetic group. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000
open Hurwitz DeckFrame Symmetry.Canonical _root_.Metric

variable {u : UpperUniformization} {g : ℝ}

structure HalfBand (g : ℝ) where
  area : Strip μ (collar g)
  lift : ∀ᵐ p ∂rectangle (collar g),
    Related gamma (tube.F p) (place (area.chart p).1 (area.chart p).2.val)

def HalfBand.fixed (a : HalfBand g) := stripFrame tube g a.area a.lift

structure Geometry (s : ScalarInputs u g) where
  half : HalfBand g
  tensor : TensorData s tube half.fixed

def Geometry.collars {s : ScalarInputs u g} (d : Geometry s) :
    Collars s.analysis.tiling (generator s) (measured s) := build s d.tensor

structure Source (g : ℝ) where
  quotient : UpperUniformization
  scalar : ScalarInputs quotient g
  geometry : Geometry scalar

def Source.reference {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Source g)
    (c : E ≃ₗ[ℝ] Parts) (m : ∀ h, ‖h‖^2 =
      Symmetry.dot (c h).1 (c h).1 + Symmetry.dot (c h).2 (c h).2) :
    CircuitComparison.Reference E μ ν g where
  H := ColumnSpace Bulk
  tiling := s.scalar.analysis.tiling
  generator := generator s.scalar
  measured := measured s.scalar
  surface := s.geometry.collars
  coord := c
  metric := m

#print axioms Geometry.collars
#print axioms Source.reference
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
