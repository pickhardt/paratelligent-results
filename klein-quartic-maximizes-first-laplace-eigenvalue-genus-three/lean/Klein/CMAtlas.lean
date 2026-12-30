import CMModuli
import LGCuts

/-! Local deformation data suffice for an atlas. The marked space,
the forgetful map and the reference normalization have already been constructed. -/
namespace Klein.Hexagonal
open Pants
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 40000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Chart (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  P : E → Marking
  center : P 0 = reference
  J : E ≃L[ℝ] (Fin 12 → ℝ)
  continuous : ContinuousOn (fun h => (P h).val) (Metric.closedBall (0:E) 0.14)
  derivative : HasFDerivAt (fun h => (P h).val) (J : E →L[ℝ] (Fin 12 → ℝ)) 0
  outer : ∀ h : E, 0.065 ≤ ‖h‖ → ‖h‖ ≤ 0.14 →
    Nonempty (Core.Annulus ‖h‖ (8 * scale) (P h).val)

namespace Chart
variable (a : Chart E)

def model (h : E) : Moduli := forget (a.P h)

def atlas : Atlas Marking basepoint a.model where
  P := a.P
  forget := Hexagonal.forget
  origin := congrArg Hexagonal.forget a.center
  agrees _ _ := rfl
  C := coordinates
  deck := periodic
  J := a.J
  continuous := a.continuous
  derivative := a.derivative
  length := 8 * scale
  regular := by rw [a.center]; exact Hexagonal.regular
  outer := a.outer

theorem mirrorLaw : MirrorLaw a.atlas := fun p q => reflected p q

#print axioms atlas
#print axioms mirrorLaw
end Chart
end
end Klein.Hexagonal
