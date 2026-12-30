import XCollars
import MBChart

/-! One coordinate system controls the variation, the mirror twist and the
test functions for the deformed surfaces. -/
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

structure Reference (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure S) (ν : Measure B) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (g : ℝ) where
  H : Type
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace ℝ H]
  tiling : Tiles.Triangulation H μ ν g
  generator : tiling.Generator
  measured : Readings tiling.sectionData.data.model
  surface : tiling.Collars generator measured
  coord : E ≃ₗ[ℝ] Parts
  metric : ∀ h, ‖h‖^2 = Symmetry.dot (coord h).1 (coord h).1 + Symmetry.dot (coord h).2 (coord h).2

attribute [local instance] Reference.normed Reference.inner SpectralSurface.Base.normed SpectralSurface.Base.inner
namespace Reference
variable (r : Reference E μ ν g)
abbrev seed := r.generator.seed
abbrev base := r.surface.data.base

def harmonic : ComplexTest.Harmonic E r.base.fields where
  coord := r.coord
  metric := r.metric
  plus := ⟨r.seed.plus,r.seed.cp,fun i j k => r.tiling.wirtinger_entry (r.seed.plus i) j k⟩
  minus := ⟨r.seed.minus,r.seed.cm,fun i j k => r.tiling.wirtinger_entry (r.seed.minus i) j k⟩

def disks : ComplexTest.Harmonic.Atlas r.harmonic where
  disks := r.seed.disks
  plus := r.seed.gp
  minus := r.seed.gm
  orthogonal := ⟨r.seed.pp,r.seed.mm,r.seed.pm⟩

def family (eigen : E → ℝ)
    (u : ∀ h : E, 0 < ‖h‖ → ‖h‖ ≤ 0.065 → ComplexTest.Uniformizer (r.disks.differential h))
    (v : ∀ h l s, (u h l s).Rayleigh r.seed.frame.tests (eigen h)) :
    r.harmonic.Family eigen where
  atlas := r.disks
  tests := r.seed.frame.tests
  vectors := r.seed.frame.vectors
  uniformizer := u
  rayleigh := v
#print axioms family
end Reference
end
end Klein.CircuitComparison

