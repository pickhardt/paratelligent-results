import VInputs
/-! Keep the remaining geometric obligations independent of the
coordinate presentation of the Hilbert space. -/
namespace Klein.SobolevComparison
open Stability Tiles.Triangulation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 41000
variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ}

def Surface (u : UpperUniformization) (a : Standard.Analysis H g) :=
  a.tiling.Surface (a.realized u).tiling.generator

def make (u : UpperUniformization) (a : Standard.Analysis H g) (s : Surface u a)
    (c : E ≃ₗ[ℝ] Parts) (m : ∀ h, ‖h‖^2 = Symmetry.dot (c h).1 (c h).1 +
      Symmetry.dot (c h).2 (c h).2) : HurwitzComparison.Reference E g :=
  ⟨H,u,a,s,c,m⟩

def Deformation [FiniteDimensional ℝ E] (r : HurwitzComparison.Reference E g) (e : E → ℝ) :=
  r.data.data.data.data.Deformed e

#print axioms make
end
end Klein.SobolevComparison
