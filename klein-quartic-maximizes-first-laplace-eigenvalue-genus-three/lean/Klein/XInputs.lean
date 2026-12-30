import XGeometry
/-! # Hypotheses of the comparison using the developed circuit -/
namespace Klein.CircuitComparison
open Stability Tiles.Triangulation Standard Standard.MirrorCut
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 42000
variable {X M E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {eig : X → ℝ} {K : X} {model : E → X} {g : ℝ}

structure FamilyFor (M : Type) (eig : X → ℝ) (K : X) (model : E → X)
    {Q : Type} (t : Q → Reference E μ ν (eig K)) where
  atlas : Pants.Atlas M K model
  source : Q
  deformed : (t source).Deformed (fun h => eig (model h))
  mode : Sys.FirstMode
  degree : BrouwerDegree E
  surfaces : ∀ x, G ≤ eig x → SpectralSurface.WithRestrictions atlas eig x

def FamilyFor.data {Q : Type} {t : Q → Reference E μ ν (eig K)}
    (a : FamilyFor M eig K model t) : Abstract M μ ν eig K model :=
  ⟨a.atlas,t a.source,a.deformed,a.mode,a.degree,a.surfaces⟩

structure ReferenceData (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ) where
  source : Source g
  coord : E ≃ₗ[ℝ] Parts
  metric : ∀ h, ‖h‖^2 = Symmetry.dot (coord h).1 (coord h).1 + Symmetry.dot (coord h).2 (coord h).2

def ReferenceData.use (a : ReferenceData E g) : Reference E μ ν g :=
  a.source.reference a.coord a.metric

abbrev Inputs (M : Type) (eig : X → ℝ) (K : X) (model : E → X) :=
  FamilyFor M eig K model ReferenceData.use

def Inputs.comparison (a : Inputs M eig K model) : SpectralSurface.Inputs M μ ν eig K model :=
  a.data.comparison

#print axioms Inputs.comparison
end
end Klein.CircuitComparison
