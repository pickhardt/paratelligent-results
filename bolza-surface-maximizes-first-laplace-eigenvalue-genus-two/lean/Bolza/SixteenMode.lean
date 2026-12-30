import SixteenFixed
import SixteenShoot
import SixteenAmplitude
import SixteenMinimal

/-! # A certified first Neumann mode on the fixed interval -/
namespace Bolza.Tube

theorem mode_exists : ∃ ξ : ℝ, Nonempty (Eigenmode ξ) := by
  obtain ⟨k,hk,endpt,mono⟩ := shoot Shooting.solution Shooting.endpoint_cont
  exact ⟨k^2 / R^2, (Shooting.solution k).eigen hk endpt mono⟩

theorem first_neumann :
    ∃ ξ : ℝ, Nonempty (Eigenmode ξ) ∧ NeumannGap ξ ∧ 0 < ξ ∧ ξ < 3.838878 := by
  obtain ⟨ξ,⟨e⟩⟩ := mode_exists
  exact ⟨ξ,⟨e⟩,e.minimal,e.pos,e.bound⟩

#print axioms mode_exists
#print axioms first_neumann
end Bolza.Tube
