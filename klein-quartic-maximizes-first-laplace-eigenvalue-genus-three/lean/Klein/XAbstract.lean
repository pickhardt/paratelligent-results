import XDeform
import NGreen

/-! # Surface data used by the calibrated comparison -/
namespace Klein.CircuitComparison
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

attribute [local instance] Reference.normed Reference.inner SpectralSurface.Base.normed SpectralSurface.Base.inner
structure Abstract (M : Type) (μ : Measure S) (ν : Measure B) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (eig : X → ℝ) (K : X) (model : E → X) where
  atlas : Pants.Atlas M K model
  reference : Reference E μ ν (eig K)
  deformed : reference.Deformed (fun h => eig (model h))
  mode : Sys.FirstMode
  degree : BrouwerDegree E
  surfaces : ∀ x, G ≤ eig x → SpectralSurface.WithRestrictions atlas eig x

def Abstract.comparison (a : Abstract M μ ν eig K model) : SpectralSurface.Inputs M μ ν eig K model where
  atlas := a.atlas
  reference := a.reference.base
  harmonic := a.reference.harmonic
  family := a.deformed.family
  mode := a.mode
  degree := a.degree
  surfaces x h := (a.surfaces x h).competitor

#print axioms Abstract.comparison
end
end Klein.CircuitComparison

