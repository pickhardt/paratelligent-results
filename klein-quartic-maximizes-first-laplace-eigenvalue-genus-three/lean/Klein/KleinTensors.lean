import KleinSignedArea

/-! # Tensor hypotheses on the fixed, measured collar
Both area charts and the lift are now determined by the uniformization.
The equations remaining here concern the tensor field and its splitting. -/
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

structure TensorEquations where
  q : Parts →ₗ[ℝ] (ℂ → ℂ)
  periodic : ∀ y, ∀ z ∈ StripField.strip, q y (z+mark 18) = q y z
  holo : ∀ y, DifferentiableOn ℂ (q y) StripField.strip
  norm : ∀ y, ∀ᵐ x ∂fullRectangle (mark 18),
    ‖(generator s).seed.field y (annChart u x)‖ = ‖q y (flat x.1 x.2)‖ / Real.cosh x.2 ^ 2
  transition : ∀ z, ∀ᵐ x ∂rectangle (collar g),
    ((collar g).density x.2 ^ 2) • (generator s).seed.field z (shearChart u x) =
      ((halfBand u g).fixed.axes x).harmonic (q z (flatPoint x))
  split : Splitting s.analysis.tiling (generator s).seed (shear s tube (halfBand u g).fixed).m

variable {s}
def TensorEquations.band (d : TensorEquations s) : Band s where
  q := d.q
  periodic := d.periodic
  holo := d.holo
  region := annRegion u
  measurable := ann_region u
  chart := annChart u
  regular := (ann_chart u).aemeasurable
  area := ann_area u
  transition := d.norm

def TensorEquations.geometry (d : TensorEquations s) : Geometry s :=
  withTensors u s ⟨d.band,d.transition,d.split⟩

def TensorEquations.source (d : TensorEquations s) : Source g :=
  ⟨u,s,d.geometry⟩

#print axioms TensorEquations.source
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
