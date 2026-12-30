import XFamily
namespace Klein.CircuitComparison
open MeasureTheory Stability
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 42000

variable {X M E S B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [MeasurableSpace S] [BorelSpace S] [MeasurableSpace B]
    {μ : Measure S} {ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {eig : X → ℝ} {K x : X} {model : E → X} {g : ℝ}
attribute [local instance] Reference.normed Reference.inner SpectralSurface.Base.normed SpectralSurface.Base.inner
namespace Reference
structure Deformed (r : Reference E μ ν g) (eigen : E → ℝ) where
  uniformizer : ∀ h : E, 0 < ‖h‖ → ‖h‖ ≤ 0.065 →
    ComplexTest.Uniformizer (r.disks.differential h)
  rayleigh : ∀ h l s, (uniformizer h l s).Rayleigh r.seed.frame.tests (eigen h)
def Deformed.family {r : Reference E μ ν g} {eigen : E → ℝ} (v : r.Deformed eigen) :
    r.harmonic.Family eigen :=
  r.family eigen v.uniformizer v.rayleigh
#print axioms Deformed.family
end Reference
end
end Klein.CircuitComparison

