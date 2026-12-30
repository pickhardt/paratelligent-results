import YFoundation
import XResults

/-! # The comparison from test fields on the reference surface -/
namespace Klein.QuadraticComparison
open Stability Tiles.Triangulation Standard Standard.MirrorCut
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 42000
variable {X M E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {eig : X → ℝ} {K : X} {model : E → X} {g : ℝ}

structure Data (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ) where
  quotient : UpperUniformization
  scalar : Standard.Broken.ScalarInputs quotient g
  vectors : WeakJet.Foundation scalar
  coord : E ≃ₗ[ℝ] Parts
  metric : ∀ h, ‖h‖^2 = Symmetry.dot (coord h).1 (coord h).1 + Symmetry.dot (coord h).2 (coord h).2

def Data.reference (a : Data E g) : CircuitComparison.ReferenceData E g :=
  ⟨a.vectors.reference,a.coord,a.metric⟩

def Data.use (a : Data E g) : CircuitComparison.Reference E μ ν g :=
  a.reference.use

abbrev Inputs (M : Type) (eig : X → ℝ) (K : X) (model : E → X) :=
  CircuitComparison.FamilyFor M eig K model Data.use

def Inputs.circuit (a : Inputs M eig K model) : CircuitComparison.Inputs M eig K model :=
  ⟨a.atlas,a.source.reference,a.deformed,a.mode,a.degree,a.surfaces⟩

def Inputs.comparison (a : Inputs M eig K model) : SpectralSurface.Inputs M μ ν eig K model :=
  a.circuit.comparison

#print axioms Inputs.comparison
end
end Klein.QuadraticComparison
