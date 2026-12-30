import LWeight
import SixteenPolar
import Mathlib.MeasureTheory.Group.Integral

/-! # The mass of the radial weight

A plateau in squared radius covers [0.002,0.39]. Its mass alone
suffices for the strict inequality needed by the trace argument.
-/
namespace Bolza.WeakRank
open MeasureTheory Set Metric Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000

def mass := ∫ z : ℂ, g (‖z‖^2)

theorem mass_shift (a : ℂ) : (∫ z : ℂ, g (‖z-a‖^2)) = mass :=
  integral_sub_right_eq_self (fun z : ℂ => g (‖z‖^2)) a

theorem weight_integrable (a : ℂ) : Integrable (fun z : ℂ => g (‖z-a‖^2)) := by
  have h := smooth.continuous.comp ((continuous_id'.sub (continuous_const (y:=a))).norm.pow 2)
  apply h.integrable_of_hasCompactSupport
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall a 1) ?_
  intro z hz
  by_contra he
  rw [mem_closedBall,dist_eq_norm,not_le] at he
  exact hz (cut _ (by nlinarith))

private theorem avg {t : ℝ} (ht : 0 ≤ t) :
    Disk.average (fun z : ℂ => g (‖z‖^2)) t = g t := by
  rw [Disk.average]
  simp only [norm_circleMap_zero,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt ht,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

private theorem strip :
    0.255 ≤ ∫ t in (0:ℝ)..0.39, g t := by
  have s : ∀ t ∈ uIcc (0.002:ℝ) 0.39,
      HasDerivAt (fun x : ℝ => x - x^2 + x^3 / 3) (g t) t := by
    rw [uIcc_of_le (by norm_num)]
    intro t ht
    rw [plateau ht]
    convert (((hasDerivAt_id' t).sub ((hasDerivAt_id' t).pow 2)).add
      (((hasDerivAt_id' t).pow 3).div_const 3)) using 1
    norm_num
    ring
  have part := intervalIntegral.integral_eq_sub_of_hasDerivAt s
    (smooth.continuous.intervalIntegrable _ _)
  have hz : 0 ≤ ∫ t in (0:ℝ)..0.002, g t :=
    intervalIntegral.integral_nonneg (by norm_num) (fun t _ => pos t)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (smooth.continuous.intervalIntegrable (0:ℝ) 0.002)
    (smooth.continuous.intervalIntegrable _ 0.39),part]
  linarith

theorem mass_lower : 0.255 * Real.pi ≤ mass := by
  have i : Integrable (fun z : ℂ => g (‖z‖^2)) := by simpa using weight_integrable 0
  have h : Continuous (fun z : ℂ => g (‖z‖^2)) :=
    smooth.continuous.comp (continuous_id'.norm.pow 2)
  have nn : 0 ≤ (0.39:ℝ) := by norm_num
  unfold mass
  apply le_trans _ (setIntegral_le_integral i
    (Filter.Eventually.of_forall fun z => pos _) (s:=closedBall (0:ℂ) (Real.sqrt 0.39)))
  rw [Disk.polar nn (by norm_num) h.continuousOn,mul_comm (0.255:ℝ)]
  apply mul_le_mul_of_nonneg_left _ pi_pos.le
  apply strip.trans_eq
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le nn]
  exact fun _ ht => (avg ht.1).symm

#print axioms mass_lower
end
end Bolza.WeakRank
