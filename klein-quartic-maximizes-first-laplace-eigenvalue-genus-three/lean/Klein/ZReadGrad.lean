import YLocalChart

/-! # The scalar gradient in the reference orthonormal frame -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken Hurwitz DeckFrame _root_.Metric
open Symmetry.Canonical ComplexColumn Symmetry.Projective
open scoped Topology RealInnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5100000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 38000
variable {u : UpperUniformization} {g : ℝ}

def originalGrad (s : ScalarInputs u g) (f : KleinCurve → ℝ) (x : Faces) : ℂ :=
  let v := diskRead u f ∘ centerChart s x
  ⟨fderiv ℝ v 0 1 / 2, fderiv ℝ v 0 Complex.I / 2⟩

end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
