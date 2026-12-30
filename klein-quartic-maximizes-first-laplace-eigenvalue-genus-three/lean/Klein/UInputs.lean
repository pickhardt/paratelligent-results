import RInputs
import URealized

/-! # Surface data used by the three-reflection construction comparison -/
namespace Klein.ArithmeticSurface
open MeasureTheory Stability
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 42000

variable {X M E S B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [MeasurableSpace S] [BorelSpace S] [MeasurableSpace B]
    {μ : Measure S} {ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {eig : X → ℝ} {K x : X} {model : E → X} {g : ℝ}

structure Reference (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure S) (ν : Measure B) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (g : ℝ) where
  H : Type
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace ℝ H]
  tiling : Tiles.Triangulation H μ ν g
  realization : tiling.Realized
  surface : tiling.Surface realization.tiling.generator
  coord : E ≃ₗ[ℝ] Parts
  metric : ∀ h, ‖h‖^2 = Symmetry.dot (coord h).1 (coord h).1 + Symmetry.dot (coord h).2 (coord h).2

attribute [local instance] Reference.normed Reference.inner SpectralSurface.Base.normed SpectralSurface.Base.inner

def Reference.data (r : Reference E μ ν g) : DiskQuotient.Reference E μ ν g :=
  ⟨r.H,r.tiling,r.realization.tiling,r.surface,r.coord,r.metric⟩

structure Inputs (M : Type) (μ : Measure S) (ν : Measure B) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (eig : X → ℝ) (K : X) (model : E → X) where
  atlas : Pants.Atlas M K model
  reference : Reference E μ ν (eig K)
  deformed : reference.data.data.data.Deformed (fun h => eig (model h))
  mode : Sys.FirstMode
  degree : BrouwerDegree E
  surfaces : ∀ x, G ≤ eig x → SpectralSurface.WithRestrictions atlas eig x

def Inputs.comparison (a : Inputs M μ ν eig K model) : DiskQuotient.Inputs M μ ν eig K model :=
  ⟨a.atlas,a.reference.data,a.deformed,a.mode,a.degree,a.surfaces⟩

#print axioms Inputs.comparison
end
end Klein.ArithmeticSurface
