import XCircuit
import XAbstract
/-! The remaining tensor data live on a single annulus. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000
open Hurwitz DeckFrame Symmetry.Canonical _root_.Metric

open ComplexTest StripField Klein.Core
variable {u : UpperUniformization} {g : ℝ} (s : ScalarInputs u g)
def generator := (s.analysis.realized u).tiling.generator

structure Band where
  q : Parts →ₗ[ℝ] (ℂ → ℂ)
  periodic : ∀ y, ∀ z ∈ StripField.strip, q y (z+mark 18) = q y z
  holo : ∀ y, DifferentiableOn ℂ (q y) StripField.strip
  region : Set Faces
  measurable : MeasurableSet region
  chart : StripPoint → Faces
  regular : AEMeasurable chart ((fullRectangle (mark 18)).withDensity fullJac)
  area : Measure.map chart ((fullRectangle (mark 18)).withDensity fullJac) =
    μ.restrict region
  transition : ∀ y, ∀ᵐ x ∂fullRectangle (mark 18),
    ‖(generator s).seed.field y (chart x)‖ = ‖q y (flat x.1 x.2)‖ / Real.cosh x.2 ^ 2

def full (b : Band s) (q : Tube) : FullStrips (generator s).seed (mirrors s q) where
  q _ := b.q
  periodic _ := b.periodic
  holo _ := b.holo
  region _ := b.region
  measurable _ := b.measurable
  disjoint := fun _ _ h => (h (Subsingleton.elim (α:=Fin 1) _ _)).elim
  chart _ := b.chart
  regular _ := b.regular
  area _ := b.area
  transition _ := b.transition

structure TensorData (q : Tube) (k : StripData q g) where
  band : Band s
  transition : ∀ z, ∀ᵐ x ∂rectangle (collar g),
    ((collar g).density x.2 ^ 2) • (generator s).seed.field z (k.strip.chart x) =
      (k.axes x).harmonic (band.q z (flatPoint x))
  split : Splitting s.analysis.tiling (generator s).seed (shear s q k).m

def build {q : Tube} {k : StripData q g} (d : TensorData s q k) :
    Collars s.analysis.tiling (generator s) (measured s) where
  mirrors := mirrors s q
  shear := shear s q k
  full := full s d.band q
  narrow _ := narrow
  transition _ := d.transition
  split := d.split

#print axioms build
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
