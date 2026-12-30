import MResults
import MDistance
import NInputs

/-! # Global comparison from the calibrated model

The calibrated construction supplies the global comparison data.
Only the distance statement requires a realization by admissible maps. -/
namespace Klein.Calibrated
open MeasureTheory Stability
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 23000

variable {X M E S B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [MeasurableSpace S] [BorelSpace S] [MeasurableSpace B]
    {μ : Measure S} {ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {eig : X → ℝ} {K x : X} {model : E → X}

section
variable (a : Inputs M μ ν eig K model)
include a

theorem stability (high : G ≤ eig x) :
    ∃ h, model h = x ∧ ‖h‖ < 0.00000000182 ∧ (h = 0 ↔ x = K) ∧
      loss ‖h‖ ≤ eig K - eig x ∧ 0.02633*‖h‖ ≤ eig K - eig x :=
  SpectralSurface.stability a.comparison high

theorem strict (hx : x ≠ K) : eig x < eig K :=
  SpectralSurface.strict a.comparison hx

theorem maximizer (x : X) :
    eig x ≤ eig K ∧ (eig x = eig K ↔ x = K) :=
  SpectralSurface.maximizer a.comparison x

theorem near {ε : ℝ} (small : ε ≤ 0.00000000004785)
    (hx : eig K - eig x ≤ ε) :
    ∃ h, model h = x ∧ ‖h‖ < 0.00000000182 ∧ ‖h‖ ≤ ε / 0.02633 :=
  SpectralSurface.near a.comparison small hx

theorem quantitative {r : ℝ} (outside : ∀ h, model h = x → r ≤ ‖h‖) :
    min 0.00000000004785 (0.02633*r) ≤ eig K - eig x :=
  SpectralSurface.quantitative a.comparison outside

#print axioms maximizer
end

namespace Realization
variable {a : Inputs M μ ν eig K model} {A : X → Set (S → ℂ)}
    (r : SpectralSurface.Realization a.comparison A)
include r

theorem gap (x : X) :
    min 0.00000000004785 (0.05162*SpectralSurface.distance μ A x) ≤ eig K - eig x :=
  SpectralSurface.Realization.gap r x

#print axioms gap
end Realization
end
end Klein.Calibrated
