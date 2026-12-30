import UInputs
import VRealized

/-! # Inputs for comparison on the fixed Klein chambers -/
namespace Klein.HurwitzComparison
open MeasureTheory Stability Tiles.Triangulation
open Tiles.Triangulation.Standard (μ ν)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option maxRecDepth 42000
variable {X M E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {eig : X → ℝ} {K x : X} {model : E → X} {g : ℝ}

structure Reference (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ) where
  H : Type
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace ℝ H]
  quotient : UpperUniformization
  analysis : Standard.Analysis H g
  surface : analysis.tiling.Surface (analysis.realized quotient).tiling.generator
  coord : E ≃ₗ[ℝ] Parts
  metric : ∀ h, ‖h‖^2 = Symmetry.dot (coord h).1 (coord h).1 + Symmetry.dot (coord h).2 (coord h).2

attribute [local instance] Reference.normed Reference.inner

def Reference.data (r : Reference E g) : ArithmeticSurface.Reference E μ ν g :=
  ⟨r.H,r.analysis.tiling,r.analysis.realized r.quotient,r.surface,r.coord,r.metric⟩

structure Inputs (M : Type) (eig : X → ℝ) (K : X) (model : E → X) where
  atlas : Pants.Atlas M K model
  reference : Reference E (eig K)
  deformed : reference.data.data.data.data.Deformed (fun h => eig (model h))
  mode : Sys.FirstMode
  degree : BrouwerDegree E
  surfaces : ∀ x, G ≤ eig x → SpectralSurface.WithRestrictions atlas eig x

def Inputs.comparison (a : Inputs M eig K model) : ArithmeticSurface.Inputs M μ ν eig K model :=
  ⟨a.atlas,a.reference.data,a.deformed,a.mode,a.degree,a.surfaces⟩

#print axioms Inputs.comparison
end
end Klein.HurwitzComparison
