import KleinArea
import KleinSection

/-! # Construction of the shear chart from the quartic uniformization
The collar receives its own area measure, with the same density used
in the energy argument. Only the inverse on faces is almost everywhere.
The lift represents the developed point for every parameter. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000
open Hurwitz DeckFrame Symmetry.Canonical _root_.Metric

open ComplexTest
variable (u : UpperUniformization) (g : ℝ)

def shearChart : StripPoint → Faces := choose u ∘ inCurve u
def shearCoord : Faces → StripPoint := fromCurve u ∘ u.placeMap
def shearRegion := u.placeMap ⁻¹' patchSet u

theorem shear_area :
    Measure.map (shearCoord u) (μ.restrict (shearRegion u)) = bandArea g := by
  rw [shearCoord,shearRegion,←Measure.map_map (fromCurve_meas u) u.measure.measurable,
    (u.measure.restrict_preimage (patch_meas u)).map_eq,fromCurve_area]

theorem shear_inverse : ∀ᵐ x ∂μ.restrict (shearRegion u),
    shearChart u (shearCoord u x) = x := by
  have h : MeasurableSet (shearRegion u) := u.measure.measurable (patch_meas u)
  filter_upwards [ae_restrict_mem h,ae_restrict_of_ae (ae_left u)] with x hx e
  exact (congrArg (choose u) (fromCurve_right u hx)).trans e

theorem shear_lift (p : StripPoint) :
    Related gamma (tube.F p) (place (shearChart u p).1 (shearChart u p).2.val) := by
  apply (u.data.exact_fibers (tube.inside p) (pos_in (shearChart u p))).mp
  exact (right u (inCurve u p)).symm

def halfBand : HalfBand g where
  area := {
    region := shearRegion u
    measurable := u.measure.measurable (patch_meas u)
    coord := shearCoord u
    chart := shearChart u
    inverse := shear_inverse u
    regular := ((fromCurve_meas u).comp u.measure.measurable).aemeasurable
    density := Real.continuous_cos.measurable.inv
    area := shear_area u g }
  lift := Filter.Eventually.of_forall (shear_lift u)

def withTensors {g : ℝ} (s : ScalarInputs u g)
    (d : TensorData s tube (halfBand u g).fixed) : Geometry s :=
  ⟨halfBand u g,d⟩

#print axioms halfBand
#print axioms withTensors
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
