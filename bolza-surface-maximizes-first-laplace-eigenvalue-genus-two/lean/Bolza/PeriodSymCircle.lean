import PeriodSymRound
import PeriodCircle

namespace Bolza.PC
noncomputable section

theorem round_radius (t : ℝ) : ‖round.x t - 1/2‖ = 3/4 := by
  rw [round_x,add_sub_cancel_left,norm_circleMap_zero,
      abs_of_pos (by norm_num : (0:ℝ) < 3/4)]

theorem round_circle : CircleCycle round := by
  intro t _
  exact ⟨1,round.x t,norm_one,one_pow _,(one_mul _).symm,round_radius t⟩

#print axioms round_circle
end
end Bolza.PC
