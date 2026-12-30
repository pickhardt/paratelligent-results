import PeriodSymBranch
import Mathlib.MeasureTheory.Integral.CircleIntegral
namespace Bolza.PC
open Filter Topology
noncomputable section
set_option maxHeartbeats 350000
namespace RoundPath

def path (t : ℝ) := (1/2:ℂ) + circleMap 0 (3/4) (2*Real.pi*t)

theorem path_in (t : ℝ) : annulus (path t) := by
  unfold annulus w path
  rw [add_sub_cancel_left,norm_circleMap_zero,abs_of_pos (by norm_num : (0:ℝ) < 3/4)]
  norm_num

theorem smooth : ContDiff ℝ 1 path := by
  exact contDiff_const.add ((contDiff_circleMap 0 (3/4)).comp
    (contDiff_const.mul contDiff_id))

theorem endpoint : path 1 = path 0 := by
  unfold path
  rw [mul_one,mul_zero]
  simpa only [zero_add] using congrArg ((1/2:ℂ) + ·) (periodic_circleMap 0 (3/4) 0)

end RoundPath

def round : Cycle where
  x := RoundPath.path
  y := RoundPath.lift ∘ RoundPath.path
  diff := fun t _ => RoundPath.smooth.differentiable le_rfl t
  smooth := (RoundPath.smooth.continuous_deriv le_rfl).continuousOn
  lift := fun t _ => ⟨RoundPath.lift,RoundPath.branch (RoundPath.path_in t),EventuallyEq.rfl⟩
  closedX := RoundPath.endpoint
  closedY := congrArg RoundPath.lift RoundPath.endpoint

theorem round_x (t : ℝ) :
    round.x t = (1/2:ℂ) + circleMap 0 (3/4) (2*Real.pi*t) := rfl

#print axioms RoundPath.branch
#print axioms round
end
end Bolza.PC
