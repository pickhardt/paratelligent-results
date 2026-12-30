import TwentyReach

/-! # Keeping the relative disk radius while changing centers

Choose the preimage under the recentering isometry. The second
radius constraint then follows by clearing its nonzero denominator. -/

namespace Bolza.Quasi.Mirrors
open Metric Tube
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 12000

theorem reach_sharp {X : Type} [TopologicalSpace X] {p : X → ℂ → X}
    (centered : Tube.Centered p) (o : X) (z w : ℂ)
    (hz : ‖z‖^2 ≤ 0.17) (hw : ‖w‖^2 ≤ 0.23) :
    ∃ v : ℂ, ‖v‖ ≤ 0.76 ∧ p o v = p (p o z) w ∧
      ‖v - z‖^2 ≤ 0.23 * ‖1 - star z * v‖^2 := by
  have b : z ∈ ball (0:ℂ) 1 := by rw [mem_ball,dist_zero_right]; nlinarith
  have c : w ∈ ball (0:ℂ) 1 := by rw [mem_ball,dist_zero_right]; nlinarith
  obtain ⟨r,hr,move⟩ := centered.move o z b
  obtain ⟨v,hv,rfl⟩ := (shift_bij b hr).surjOn c
  refine ⟨v,reach_bound hz hr hv hw,(move v hv).symm,?_⟩
  rw [shift,norm_mul,hr,one_mul,norm_div,div_pow] at hw
  exact (div_le_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (shift_denom b hv)))).mp hw

#print axioms reach_sharp
end
end Bolza.Quasi.Mirrors
