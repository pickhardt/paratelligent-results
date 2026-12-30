import HLMean
import Mathlib.Data.Real.Pi.Bounds

/-! The coefficient is normalized by the density at the disk center.
In the centered disk metric the squared norm times area is
4(1−r²)² |q|² r dr dθ. The choice 0.753 is strictly below tanh 0.98. -/
namespace Klein.Stability
open MeasureTheory Real Metric
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

theorem physicalRadius : 0.753 < tanh 0.98 := by
  have h : 7.098 ≤ exp (2*0.98) := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 12)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  rw [two_mul,exp_add] at h
  rw [tanh_eq_sinh_div_cosh,lt_div_iff₀ (cosh_pos _),cosh_eq,sinh_eq,exp_neg,←one_div]
  have b := exp_pos 0.98
  field_simp
  rw [div_lt_div_iff_of_pos_right (by positivity)]
  nlinarith only [h]

def radial (x : ℝ) := 4*x*(1-x^2)^2

theorem radial_value : 0.612 ≤ ∫ r in (0:ℝ)..0.753, radial r := by
  have h : radial = fun x => 4*x^1-8*x^3+4*x^5 := by funext x; unfold radial; ring
  rw [h,intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_const_mul,integral_pow]
  norm_num

structure Centered (m : ℂ) (t : ℝ) where
  q : ℂ → ℂ
  analytic : DiffContOnCl ℂ q (ball 0 0.753)
  value : ‖q 0‖ = ‖m‖
  integrable : IntervalIntegrable (fun x => radial x*angular q x) volume 0 0.753
  embedded : (∫ x in (0:ℝ)..0.753, radial x*angular q x) ≤ t^2

theorem Centered.bound {m : ℂ} {t : ℝ} (a : Centered m t) (ht : 0 ≤ t) :
    ‖m‖ ≤ 0.51*t := by
  have cmp := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (0:ℝ) ≤ 0.753)
    (f:=fun x => radial x*(2*π*‖a.q 0‖^2))
    (Continuous.intervalIntegrable (by unfold radial; fun_prop) _ _) a.integrable (by
      intro x hx
      have z := hx.1
      exact mul_le_mul_of_nonneg_left (circle_mean hx.1
        (a.analytic.mono (ball_subset_ball hx.2.le))) (by unfold radial; positivity))
  rw [intervalIntegral.integral_mul_const,a.value] at cmp
  have g : 0.612 * (2*3.1415*‖m‖^2) ≤ t^2 :=
    le_trans (mul_le_mul radial_value
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left pi_gt_d4.le (by norm_num)) (sq_nonneg _))
      (by positivity) (le_trans (by norm_num) radial_value)) (cmp.trans a.embedded)
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [g,sq_nonneg ‖m‖]

#print axioms physicalRadius
#print axioms Centered.bound
end
end Klein.Stability
