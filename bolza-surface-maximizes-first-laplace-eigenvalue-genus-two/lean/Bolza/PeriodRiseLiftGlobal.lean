import PeriodRiseLift
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.TotallyDisconnected

/-! Fixed projections on the entire closed parameter disk.
For a given point of the cycle the quotient of two lifts can take
only the two values 1 and −1. Its continuity in the parameter and
its value at zero force the same choice of sheet everywhere. -/
namespace Bolza.PC.Cycle
open MeasureTheory Filter Topology Set Metric
noncomputable section
set_option maxHeartbeats 1300000
variable (γ : Cycle) (a : Parameters)

theorem lift_disk (small : ∀ t ∈ Icc (0:ℝ) 1, ‖γ.ratio a t‖ ≤ 1/2)
    (z : ℂ) (hz : ‖z‖ ≤ 1) : γ.ClosedLift a z := by
  apply γ.closed_lift a
  intro t ht
  rw [norm_mul]
  exact (mul_le_mul hz (small t ht) (norm_nonneg _) zero_le_one).trans_lt (by norm_num)

theorem moving_cont (small : ∀ t ∈ Icc (0:ℝ) 1, ‖γ.ratio a t‖ ≤ 1/2)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ContinuousOn (fun z => γ.moving a z t) (closedBall 0 1) := by
  intro z hz
  have h : ContinuousAt (fun w : ℂ => (w,t)) z :=
    continuousAt_id.prodMk continuousAt_const
  have k := (γ.lift_disk a small z (mem_closedBall_zero_iff.mp hz)).joint t ht
  exact (ContinuousAt.comp (f := fun w : ℂ => (w,t)) (x := z) k h).continuousWithinAt

/-- Only continuity in z is needed for uniqueness. Closure, regularity
and continuity in both arguments will follow from the explicit lift. -/
structure DiskLift where
  lift : ℂ → ℝ → ℂ
  start : ∀ t ∈ Icc (0:ℝ) 1, lift 0 t = γ.y t
  cont : ∀ t ∈ Icc (0:ℝ) 1, ContinuousOn (fun z => lift z t) (closedBall 0 1)
  equation : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ t ∈ Icc (0:ℝ) 1, lift z t ^ 2 = a.poly z (γ.x t)

def diskLift (small : ∀ t ∈ Icc (0:ℝ) 1, ‖γ.ratio a t‖ ≤ 1/2) : γ.DiskLift a where
  lift := γ.moving a
  start := fun t _ => γ.moving_zero a t
  cont := γ.moving_cont a small
  equation := fun z _ => γ.moving_equation a z

namespace DiskLift
variable {γ a} (l : γ.DiskLift a)

theorem unique (small : ∀ t ∈ Icc (0:ℝ) 1, ‖γ.ratio a t‖ ≤ 1/2)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    l.lift z t = γ.moving a z t := by
  let f (w : ℂ) := l.lift w t / γ.moving a w t
  have nz (w : ℂ) (hw : w ∈ closedBall (0:ℂ) 1) : γ.moving a w t ≠ 0 :=
    (γ.lift_disk a small w (mem_closedBall_zero_iff.mp hw)).nonzero t ht
  have cf : ContinuousOn f (closedBall 0 1) :=
    (l.cont t ht).div (γ.moving_cont a small t ht) nz
  have finite : MapsTo f (closedBall 0 1) ({1,-1} : Set ℂ) := by
    intro w hw
    have eq := (l.equation w (mem_closedBall_zero_iff.mp hw) t ht).trans
      (γ.moving_equation a w t ht).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h
    · simp [f,h,div_self (nz w hw)]
    · simp [f,h,neg_div,div_self (nz w hw)]
  have hz' : z ∈ closedBall (0:ℂ) 1 := mem_closedBall_zero_iff.mpr hz
  have h := (convex_closedBall (0:ℂ) 1).isPreconnected.constant_of_mapsTo cf finite
    hz' (show (0:ℂ) ∈ closedBall (0:ℂ) 1 by simp)
  unfold f at h
  rw [l.start t ht,γ.moving_zero,div_self (γ.y_ne t ht)] at h
  exact (div_eq_one_iff_eq (nz z hz')).mp h

theorem integral (small : ∀ t ∈ Icc (0:ℝ) 1, ‖γ.ratio a t‖ ≤ 1/2)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (j : ℕ) :
    (∫ t in Ioc (0:ℝ) 1, deriv γ.x t * (γ.x t ^ j) / l.lift z t) =
      (∫ t in Ioc (0:ℝ) 1, γ.form j 0 t * (1 + z * γ.ratio a t)^(-1/2:ℂ)) := by
  rw [← γ.moving_integral]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  simp only [l.unique small z hz t (Ioc_subset_Icc_self ht)]

#print axioms unique
#print axioms integral
end DiskLift
end
end Bolza.PC.Cycle
