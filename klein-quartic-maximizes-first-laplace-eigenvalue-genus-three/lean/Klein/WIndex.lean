import WSum
import Mathlib.LinearAlgebra.Dimension.Free

/-! A surjection from the domain of the operator to the ambient space
identifies their algebraic dimensions. The resulting indexing equivalence
need have no continuity with respect to the ambient norm. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open MeasureTheory Atlas
open scoped ComplexConjugate RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def indexSpace (D : Submodule ℝ H) (S : D →ₗ[ℝ] H)
    (h : Function.Surjective S) : H ≃ₗ[ℝ] D :=
  LinearEquiv.ofRankEq H D <| le_antisymm (S.rank_le_of_surjective h)
    (D.subtype.rank_le_of_injective (fun _ _ e => Subtype.ext e))

#print axioms indexSpace
end
end Klein.Stability.Tiles.Triangulation.Standard
