import SixteenPhase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Uniform estimates on the phase velocity

The difference of two turning terms factors as a sine of the difference
times a cosine of the sum. This gives Lipschitz constant one globally.
-/
namespace Bolza.Tube
open Real
noncomputable section

theorem friction_bound (x : ℝ) : |friction x| ≤ R := by
  have hR : 0 ≤ R := by norm_num [R]
  have h : |sinh (R*x)| ≤ weight x := by
    have e := Real.cosh_sq_sub_sinh_sq (R*x)
    have le : sinh (R*x)^2 ≤ Real.cosh (R*x)^2 := by linarith
    simpa only [weight, abs_of_pos (Real.cosh_pos _)] using (sq_le_sq.mp le)
  rw [friction, abs_div, abs_mul, abs_of_nonneg hR, abs_of_pos (weight_pos x),
    div_le_iff₀ (weight_pos x)]
  exact mul_le_mul_of_nonneg_left h hR

theorem turn_bound (y : ℝ) : |turn y| ≤ 1/2 := by
  have e : turn y = sin (2*y)/2 := by rw [turn, sin_two_mul]; ring
  rw [e,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right (abs_sin_le_one _) (by norm_num)

theorem turn_diff (y z : ℝ) : |turn y - turn z| ≤ |y-z| := by
  have e : turn y - turn z = sin (y-z) * cos (y+z) := by
    have a := Real.sin_sub_sin (2*y) (2*z)
    rw [sin_two_mul, sin_two_mul, show (2*y-2*z)/2 = y-z by ring,
      show (2*y+2*z)/2 = y+z by ring] at a
    unfold turn
    linarith only [a]
  rw [e, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans Real.abs_sin_le_abs

theorem rate_bound (k x y : ℝ) : |rate k x y - k| ≤ 0.8 := by
  rw [rate, sub_right_comm, sub_self, zero_sub, abs_neg, abs_mul]
  apply le_trans (mul_le_mul (friction_bound x) (turn_bound y) (abs_nonneg _)
    (by norm_num [R]))
  norm_num [R]

theorem rate_diff (k l x y z : ℝ) : |rate k x y - rate l x z| ≤ |k-l| + R * |y-z| := by
  rw [show rate k x y - rate l x z = k-l - friction x * (turn y-turn z) by
    unfold rate; ring]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul]
  exact mul_le_mul (friction_bound x) (turn_diff y z) (abs_nonneg _) (by norm_num [R])

#print axioms rate_bound
#print axioms rate_diff
end
end Bolza.Tube
