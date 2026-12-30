import WTarget
import WRealized

/-! # Comparison on the quartic from a scalar Hilbert basis

The two dependent records below are parameterized by the construction
of the reference analysis. The exported Inputs type specializes this
parameter to the proved construction on the fixed scalar space. -/
namespace Klein.SobolevComparison
open Stability Tiles.Triangulation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 40000
variable {X M E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {eig : X → ℝ} {K : X} {model : E → X} {g : ℝ}

structure ReferenceFor (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ) {Q : Type} (t : Q → Target g) where
  scalar : Q
  surface : (t scalar).Geo
  coord : E ≃ₗ[ℝ] Parts
  metric : ∀ h, ‖h‖^2 = Symmetry.dot (coord h).1 (coord h).1 + Symmetry.dot (coord h).2 (coord h).2

def ReferenceFor.data {Q : Type} {t : Q → Target g}
    (r : ReferenceFor E g t) : HurwitzComparison.Reference E g :=
  (t r.scalar).use r.surface r.coord r.metric

structure FamilyFor (M : Type) (eig : X → ℝ) (K : X) (model : E → X)
    {Q : Type} (t : Q → Target (eig K)) where
  atlas : Pants.Atlas M K model
  reference : ReferenceFor E (eig K) t
  deformed : Deformation reference.data (fun h => eig (model h))
  mode : Sys.FirstMode
  degree : BrouwerDegree E
  surfaces : ∀ x, G ≤ eig x → SpectralSurface.WithRestrictions atlas eig x

def FamilyFor.data {Q : Type} {t : Q → Target (eig K)}
    (a : FamilyFor M eig K model t) : HurwitzComparison.Inputs M eig K model :=
  assemble a.atlas a.reference.data a.deformed a.mode a.degree a.surfaces

abbrev QuarticData (g : ℝ) := Σ u : UpperUniformization, Standard.Broken.ScalarInputs u g

def target (s : QuarticData g) : Target g :=
  ⟨Standard.ColumnSpace Standard.Bulk,s.1,s.2.analysis⟩

abbrev Reference (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ) :=
  ReferenceFor E g target

abbrev Inputs (M : Type) (eig : X → ℝ) (K : X) (model : E → X) :=
  FamilyFor M eig K model target

def Inputs.comparison (a : Inputs M eig K model) : HurwitzComparison.Inputs M eig K model :=
  a.data

#print axioms Inputs.comparison
end
end Klein.SobolevComparison
