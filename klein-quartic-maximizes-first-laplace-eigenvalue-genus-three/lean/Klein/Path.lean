import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Klein
open Real
set_option maxHeartbeats 2500000

/-- Log of twice the half-trace, clamped at zero length. The additive
constant cancels from the interpolation inequality. -/
noncomputable def pathValue (x : ℝ) :=
  log (exp (max x 0 / 2) + exp (-(max x 0 / 2)))

theorem pathMono : Monotone pathValue := by
  intro x y h
  let u := max x 0 / 2
  let v := max y 0 / 2
  have hu : 0 ≤ u := div_nonneg (le_max_right _ _) (by norm_num)
  have huv : u ≤ v := div_le_div_of_nonneg_right (max_le_max h (le_refl (0:ℝ))) (by norm_num)
  have a : 1 ≤ exp u := by simpa using exp_le_exp_of_le hu
  have b := exp_le_exp_of_le huv
  have c : 1 ≤ exp u * exp v := one_le_mul_of_one_le_of_one_le a (a.trans b)
  change log (exp u + exp (-u)) ≤ log (exp v + exp (-v))
  apply log_le_log (add_pos (exp_pos _) (exp_pos _))
  rw [exp_neg,exp_neg]
  apply le_of_mul_le_mul_right _ (mul_pos (exp_pos u) (exp_pos v))
  have m := mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr c)
  rw [add_mul,add_mul,← mul_assoc (exp u)⁻¹,inv_mul_cancel₀ (exp_pos u).ne',
    mul_left_comm (exp v)⁻¹, inv_mul_cancel₀ (exp_pos v).ne']
  linarith only [m]

theorem pathSeparation {L : ℝ} (gap : L-0.006627 ≤ 3.92932) :
    pathValue (L-0.012) < pathValue 3.92932 - 0.017/8 := by
  apply lt_of_le_of_lt (pathMono (show L-0.012 ≤ 3.924 by linarith))
  unfold pathValue
  rw [max_eq_left (by norm_num : (0:ℝ) ≤ 3.924),max_eq_left (by norm_num : (0:ℝ) ≤ 3.92932),
    lt_sub_iff_add_lt]
  let x : ℝ := 3.92932/2
  let y : ℝ := 3.924/2
  let d : ℝ := 0.017/8
  have expGain : 1.00053 ≤ exp (x-(y+d)) :=
    le_trans (by unfold x y d; norm_num) (add_one_le_exp _)
  have expLoss : exp ((-y+d)-(-x)) ≤ 1.005 := by
    apply le_trans (exp_bound_div_one_sub_of_interval (by unfold x y d; norm_num)
      (by unfold x y d; norm_num))
    unfold x y d; norm_num
  have ratio : 10 ≤ exp (y+d-(-x)) := by
    apply le_trans _ (sum_le_exp_of_nonneg (by unfold x y d; norm_num) 3)
    unfold x y d; norm_num [Finset.sum_range_succ,Nat.factorial]
  rw [exp_sub,le_div_iff₀ (exp_pos _)] at expGain ratio
  rw [exp_sub,div_le_iff₀ (exp_pos _)] at expLoss
  have h : (exp y + exp (-y))*exp d < exp x + exp (-x) := by
    rw [add_mul, ← exp_add, ← exp_add]
    have aux (a b c e : ℝ) (ha : 1.00053*a ≤ c) (hb : b ≤ 1.005*e) (hc : 10*e ≤ a) (he : 0 < e) : a+b < c+e := by linarith
    exact aux _ _ _ _ expGain expLoss ratio (exp_pos _)
  have r := log_lt_log (mul_pos (add_pos (exp_pos _) (exp_pos _)) (exp_pos _)) h
  rw [log_mul (add_pos (exp_pos _) (exp_pos _)).ne' (exp_pos _).ne', log_exp] at r
  exact r
#print axioms pathSeparation
end Klein
