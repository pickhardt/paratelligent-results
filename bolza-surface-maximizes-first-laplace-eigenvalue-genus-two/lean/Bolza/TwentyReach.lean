import SeventeenShortest

/-! # Reaching the neighboring chart from a fixed center

For a translation taking z to zero and v to w, the defect identity
and reverse triangle inequality imply |v| - |z| ≤ |w|(1 - |z||v|).
This places the second chart inside a fixed disk about the first. -/

namespace Bolza.Quasi.Mirrors
open Metric Tube
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 12000

theorem reach_bound {z r v : ℂ} (hz : ‖z‖^2 ≤ 0.17) (hr : ‖r‖ = 1)
    (hv : v ∈ ball (0:ℂ) 1) (hw : ‖shift z r v‖^2 ≤ 0.23) :
    ‖v‖ ≤ 0.76 := by
  have a : ‖z‖ ≤ 0.42 := by nlinarith
  have b : z ∈ ball (0:ℂ) 1 := by rw [mem_ball,dist_zero_right]; linarith
  have c : ‖v‖ < 1 := by simpa [mem_ball] using hv
  have gap : 0 ≤ 1-‖z‖*‖v‖ :=
    sub_nonneg.mpr ((mul_le_of_le_one_right (norm_nonneg z) c.le).trans (by linarith))
  have d : 1 - ‖z‖*‖v‖ ≤ ‖1-star z*v‖ := by
    simpa only [norm_one,norm_mul,norm_star] using norm_sub_norm_le (1:ℂ) (star z*v)
  have e := shift_defect b hr hv
  have den := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (shift_denom b hv))
  have key : (1-0.23)*(1-‖z‖*‖v‖)^2 ≤ (1-‖z‖^2)*(1-‖v‖^2) := by
    apply le_trans _ ((eq_div_iff den.ne').mp e).le
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ gap d 2) (sq_nonneg _) (by linarith)
  have lin : ‖v‖-‖z‖ ≤ 0.48*(1-‖z‖*‖v‖) := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [key,sq_nonneg (1-‖z‖*‖v‖)]
  linarith only [lin,mul_le_mul_of_nonneg_right a (show 0 ≤ 1-0.48*‖v‖ by linarith)]

theorem reach {X : Type} [TopologicalSpace X] {p : X → ℂ → X}
    (centered : Tube.Centered p) (o : X) (z w : ℂ)
    (hz : ‖z‖^2 ≤ 0.17) (hw : ‖w‖^2 ≤ 0.23) :
    ∃ v : ℂ, ‖v‖ ≤ 0.76 ∧ p o v = p (p o z) w := by
  have b : z ∈ ball (0:ℂ) 1 := by rw [mem_ball,dist_zero_right]; nlinarith
  have c : w ∈ ball (0:ℂ) 1 := by rw [mem_ball,dist_zero_right]; nlinarith
  obtain ⟨r,hr,move⟩ := centered.move o z b
  obtain ⟨v,hv,rfl⟩ := (shift_bij b hr).surjOn c
  exact ⟨v,reach_bound hz hr hv hw,(move v hv).symm⟩

#print axioms reach
end
end Bolza.Quasi.Mirrors
