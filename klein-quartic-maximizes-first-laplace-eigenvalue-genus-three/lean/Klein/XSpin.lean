import XRun

/-! # The chart transition for a pair of incident reflections -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Gallery Finset
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000

def spinMap (s t : Wall) : ℕ → ℂ → ℂ
  | 0 => _root_.id
  | k+1 => spinMap s t k ∘ Glass.change t ∘ Glass.change s


end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut

