import WPull
import WCorePull

/-! # The lift of central inversion as a word in disk generators -/
namespace Bolza.Quasi.Surface
open MeasureTheory Metric Filter Topology Moment Deformation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 20000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}
    {b : MirrorGerm p q.orbit.mirrors}

variable (q : Realization ν p charts)

def step : X ≃ᵐ X := (q.orbit.mirrors.g 2).trans (q.orbit.mirrors.g 1)
def inversion : X ≃ᵐ X := ((step q).trans (step q)).trans (step q)

theorem inversion_apply (x : X) :
    inversion q x = q.orbit.mirrors.g 1 (q.orbit.mirrors.g 2
      (q.orbit.mirrors.g 1 (q.orbit.mirrors.g 2
      (q.orbit.mirrors.g 1 (q.orbit.mirrors.g 2 x))))) := rfl

theorem step_mp : MeasurePreserving (step q) (area ν) (area ν) :=
  (q.orbit.mirrors.mp 1).comp (q.orbit.mirrors.mp 2)

theorem inversion_mp : MeasurePreserving (inversion q) (area ν) (area ν) :=
  (step_mp q).comp ((step_mp q).comp (step_mp q))

variable (b : MirrorGerm p q.orbit.mirrors)

def stepPhase (x : X) := b.A 1 (q.orbit.mirrors.g 2 x) 1 * b.A 2 x 1

def inversionPhase (x : X) := stepPhase q b (step q (step q x)) *
    star (stepPhase q b (step q x)) * stepPhase q b x

theorem stepPhase_unit (x : X) : ‖stepPhase q b x‖ = 1 := by
  simp [stepPhase,norm_mul]

theorem inversionPhase_unit (x : X) : ‖inversionPhase q b x‖ = 1 := by
  simp [inversionPhase,norm_mul,stepPhase_unit]

end
end Bolza.Quasi.Surface
