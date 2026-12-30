import RResults
import UInputs

/-! # Global comparison from the three-reflection construction

Agreement of analytic charts on the edges supplies the global comparison data.
Only the distance statement requires a realization by admissible maps. -/
namespace Klein.ArithmeticSurface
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
  DiskQuotient.stability a.comparison high

theorem strict (hx : x ≠ K) : eig x < eig K :=
  DiskQuotient.strict a.comparison hx

theorem maximizer (x : X) :
    eig x ≤ eig K ∧ (eig x = eig K ↔ x = K) :=
  DiskQuotient.maximizer a.comparison x

theorem near {ε : ℝ} (small : ε ≤ 0.00000000004785)
    (hx : eig K - eig x ≤ ε) :
    ∃ h, model h = x ∧ ‖h‖ < 0.00000000182 ∧ ‖h‖ ≤ ε / 0.02633 :=
  DiskQuotient.near a.comparison small hx

theorem quantitative {r : ℝ} (outside : ∀ h, model h = x → r ≤ ‖h‖) :
    min 0.00000000004785 (0.02633*r) ≤ eig K - eig x :=
  DiskQuotient.quantitative a.comparison outside

#print axioms maximizer
end

namespace Realization
variable {a : Inputs M μ ν eig K model} {A : X → Set (S → ℂ)}
    (r : SpectralSurface.Realization a.comparison.comparison.comparison.comparison A)
include r

theorem gap (x : X) :
    min 0.00000000004785 (0.05162*SpectralSurface.distance μ A x) ≤ eig K - eig x :=
  DiskQuotient.Realization.gap (a:=a.comparison) r x

#print axioms gap
end Realization
end
end Klein.ArithmeticSurface
