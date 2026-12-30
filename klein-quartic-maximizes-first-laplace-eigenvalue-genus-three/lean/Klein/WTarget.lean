import WBridge

/-! Bundle the scalar construction before forming the dependent
record of the remaining geometric obligations. -/
namespace Klein.SobolevComparison
open Stability Tiles.Triangulation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2900000
set_option maxRecDepth 41000

structure Target (g : ℝ) where
  H : Type
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace ℝ H]
  quotient : UpperUniformization
  a : Standard.Analysis H g

attribute [local instance] Target.normed Target.inner
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ}
def Target.Geo (t : Target g) := Surface t.quotient t.a

def Target.use (t : Target g) (s : t.Geo) (c : E ≃ₗ[ℝ] Parts)
    (m : ∀ h, ‖h‖^2 = Symmetry.dot (c h).1 (c h).1 + Symmetry.dot (c h).2 (c h).2) :
    HurwitzComparison.Reference E g := make t.quotient t.a s c m

def assemble {X M : Type} [FiniteDimensional ℝ E] {eig : X → ℝ} {K : X} {model : E → X}
    (a : Pants.Atlas M K model) (r : HurwitzComparison.Reference E (eig K))
    (d : Deformation r (fun h => eig (model h))) (m : Sys.FirstMode)
    (b : BrouwerDegree E) (s : ∀ x, G ≤ eig x → SpectralSurface.WithRestrictions a eig x) :
    HurwitzComparison.Inputs M eig K model :=
  ⟨a,r,d,m,b,s⟩

#print axioms Target.use
end
end Klein.SobolevComparison
