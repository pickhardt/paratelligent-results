import WAction

/-! # The orientation-reversing action on complex gradients -/
namespace Bolza.Green.Tensor
open MeasureTheory
noncomputable section
set_option Elab.async false

variable {X : Type} [MeasurableSpace X] {μ : Measure X} (J : X ≃ᵐ X)
    (mp : MeasurePreserving J μ μ) (r : X → ℂ) (unit : ∀ x, ‖r x‖=1)
    (meas : Measurable r)

def twist : Lp ℂ 2 μ ≃ₗᵢ[ℝ] Lp ℂ 2 μ :=
  Quasi.Weight.twist J mp r meas.aestronglyMeasurable unit 0

theorem twist_ae (a : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, twist J mp r unit meas a x = r x * star (a (J x)) := by
  filter_upwards [Quasi.Weight.twist_ae J mp r meas.aestronglyMeasurable unit 0 a] with x h
  simpa only [twist,if_neg (by decide : (0:Fin 3) ≠ 1),star_mul',star_star] using h

#print axioms twist_ae
end
end Bolza.Green.Tensor
