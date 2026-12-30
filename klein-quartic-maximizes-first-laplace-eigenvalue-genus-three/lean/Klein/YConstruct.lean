import YField
import YDensity

/-! # Construction of the two tensor restrictions
The same six coefficients give both restrictions. The splitting
plays no role in constructing the band or identifying its shear. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000
open Hurwitz DeckFrame Symmetry.Canonical _root_.Metric
open ComplexTest StripField Klein.Core

variable {u : UpperUniformization} {g : ℝ} (s : ScalarInputs u g)

theorem signed_size (y : Parts) : ∀ᵐ x ∂fullRectangle (mark 18),
    ‖(generator s).seed.field y (annChart u x)‖ =
      ‖coefficient s y (flat x.1 x.2)‖ / Real.cosh x.2 ^ 2 :=
  norm_transfer u (quadratic u (coordinates s y)) _ (shear_size s y)

def quadraticBand : Band s where
  q := coefficient s
  periodic y _ hz := pull_period u (coordinates s y) hz
  holo y := pull_holo u (coordinates s y)
  region := annRegion u
  measurable := ann_region u
  chart := annChart u
  regular := (ann_chart u).aemeasurable
  area := ann_area u
  transition := signed_size s

def fixedShear := shear s tube (halfBand u g).fixed
abbrev Split := Splitting s.analysis.tiling (generator s).seed (fixedShear s).m

def equations (w : Split s) : TensorEquations s where
  q := coefficient s
  periodic := (quadraticBand s).periodic
  holo := (quadraticBand s).holo
  norm := signed_size s
  transition := shear_formula s
  split := w

#print axioms quadraticBand
#print axioms equations
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
