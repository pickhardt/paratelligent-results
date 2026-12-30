import Period

/-! Distortion of marked period coordinates on the full closed ball. -/
namespace Bolza.PeriodCore
noncomputable section
set_option maxHeartbeats 1600000
variable {H U V Y : Type}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (p : PeriodCore H U V Y)

theorem linear_upper (v : H) : ‖p.L v‖ ≤ 0.78 * ‖v‖ := by
  have band (i : Fin 2) : ‖p.col i (p.L v)‖^2 ≤ (0.55 * ‖v‖)^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [p.lin]
    have h := (p.boundP _).trans (p.mult v (p.eta i))
    rwa [p.unit, mul_one] at h
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (norm_nonneg _))
  nlinarith only [p.frob (p.L v), band 0, band 1, sq_nonneg ‖v‖]

variable [CompleteSpace U]

theorem biLipschitz {h k : H} (hh : ‖h‖ ≤ 0.033) (hk : ‖k‖ ≤ 0.033) :
    ‖h-k‖ ≤ 3.39 * ‖p.F h-p.F k‖ ∧ ‖p.F h-p.F k‖ ≤ 0.81 * ‖h-k‖ := by
  have e : p.F h - p.F k = p.L (h-k) + (p.R h - p.R k) := by
    rw [R, R, map_sub]
    abel
  have a := norm_sub_le (p.F h - p.F k) (p.R h - p.R k)
  rw [show p.F h - p.F k - (p.R h - p.R k) = p.L (h-k) by
    rw [e,add_sub_cancel_right]] at a
  have b := norm_add_le (p.L (h-k)) (p.R h - p.R k)
  rw [← e] at b
  constructor
  · linarith only [a, p.lower (h-k), p.lipschitz hh hk, norm_nonneg (h-k)]
  · linarith only [b, p.linear_upper (h-k), p.lipschitz hh hk]

#print axioms biLipschitz
end
end Bolza.PeriodCore
