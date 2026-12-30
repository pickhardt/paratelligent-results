import MBChart
import MRecovery
import MReference
import JHarmonic

/-! # A common local model and global localization

The trial and the signed mirror estimates refer to the same projected
column. A single atlas, and hence a single unmarked family, is used for
all competitors. -/
namespace Klein.SpectralSurface
open MeasureTheory Stability
attribute [local instance] Base.normed Base.inner
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6800000
set_option maxRecDepth 48000

variable {X M E S B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace S] [CompactSpace S] [T2Space S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace B]
    {μ : Measure S} {ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {eig : X → ℝ} {K x : X} {model : E → X}

structure Inputs (M : Type) (μ : Measure S) (ν : Measure B) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (eig : X → ℝ) (K : X) (model : E → X) where
  atlas : Pants.Atlas M K model
  reference : Base μ ν (eig K)
  harmonic : ComplexTest.Harmonic E reference.fields
  family : harmonic.Family (fun h => eig (model h))
  mode : Sys.FirstMode
  degree : BrouwerDegree E
  surfaces : ∀ x, G ≤ eig x → Competitor atlas eig x

variable (a : Inputs M μ ν eig K model)
abbrev Inputs.trials (a : Inputs M μ ν eig K model) := a.family.chart
include a

abbrev Inputs.center := a.reference.marked.physical.center

omit [CompactSpace S] [T2Space S] [BorelSpace S] in
theorem Inputs.origin : model 0 = K := a.atlas.origin

theorem local_drop {h : E} (ht : 0 < ‖h‖) (hu : ‖h‖ ≤ 0.065) :
    loss ‖h‖ < eig K - eig (model h) ∧ 0.0021*‖h‖ < eig K - eig (model h) := by
  have fall := (a.trials h ht hu).deformation.fall ht hu
  exact ⟨fall,(linear_loss ht.le hu).trans_lt fall⟩

theorem locate (high : G ≤ eig x) :
    ∃ h, model h = x ∧ ‖h‖ ≤ 0.065 := by
  obtain ⟨sys,sorted,last,b,same⟩ := (a.surfaces x high).recover a.mode high
  obtain ⟨h,hit,r⟩ := b.localize (eig:=eig) a.degree sys sorted last (by
    intro z pos small accept
    rw [same z small] at accept
    linarith only [accept,(local_drop a pos small).2,pos])
  exact ⟨h,(same h r).symm.trans hit,r⟩


#print axioms local_drop
end
end Klein.SpectralSurface
