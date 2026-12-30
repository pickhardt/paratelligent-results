import VResults
import WInputs

/-! # Conditional global comparison on the scalar quartic model
The six conclusions share the same reference data. The last conclusion
also uses the realization by admissible maps. -/
namespace Klein.SobolevComparison
open MeasureTheory Stability
open Stability.Tiles.Triangulation.Standard (μ Faces)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 42000

variable {X M E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {eig : X → ℝ} {K x : X} {model : E → X}

section
variable (a : Inputs M eig K model)
include a

theorem stability (high : G ≤ eig x) :
    ∃ h, model h = x ∧ ‖h‖ < 0.00000000182 ∧ (h = 0 ↔ x = K) ∧
      loss ‖h‖ ≤ eig K - eig x ∧ 0.02633*‖h‖ ≤ eig K - eig x :=
  HurwitzComparison.stability a.comparison high

theorem strict (hx : x ≠ K) : eig x < eig K :=
  HurwitzComparison.strict a.comparison hx

theorem maximizer (x : X) :
    eig x ≤ eig K ∧ (eig x = eig K ↔ x = K) :=
  HurwitzComparison.maximizer a.comparison x

theorem near {ε : ℝ} (small : ε ≤ 0.00000000004785)
    (hx : eig K - eig x ≤ ε) :
    ∃ h, model h = x ∧ ‖h‖ < 0.00000000182 ∧ ‖h‖ ≤ ε / 0.02633 :=
  HurwitzComparison.near a.comparison small hx

theorem quantitative {r : ℝ} (outside : ∀ h, model h = x → r ≤ ‖h‖) :
    min 0.00000000004785 (0.02633*r) ≤ eig K - eig x :=
  HurwitzComparison.quantitative a.comparison outside

#print axioms maximizer
end

namespace Realization
variable {a : Inputs M eig K model} {A : X → Set (Faces → ℂ)}
    (r : SpectralSurface.Realization a.comparison.comparison.comparison.comparison.comparison.comparison A)
include r

theorem gap (x : X) :
    min 0.00000000004785 (0.05162*SpectralSurface.distance μ A x) ≤ eig K - eig x :=
  HurwitzComparison.Realization.gap (a:=a.comparison) r x

#print axioms gap
end Realization
end
end Klein.SobolevComparison

