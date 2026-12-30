import ThermalMoments

namespace Bolza.Thermal
open Set MeasureTheory Real
noncomputable section
set_option maxHeartbeats 5000000

/-- Packing uses a radius just below the half systole. -/
theorem expI : 4.61125 ≤ exp 1.5285 ∧ exp 1.5285 ≤ 4.6113 := by
  rw [show (1.5285:ℝ) = ↑(2:ℕ)*0.76425 by norm_num,exp_nat_mul]
  have a : 2.147383 ≤ exp 0.76425 := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 11)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have b : exp 0.76425 ≤ 2.14739 := by
    refine le_trans (exp_bound' (by norm_num) (by norm_num) (show 0 < 11 by decide)) ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  exact ⟨le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) a 2),
         le_trans (pow_le_pow_left₀ (exp_pos _).le b 2) (by norm_num)⟩

theorem coshI : 2.414 ≤ cosh 1.5285 ∧ cosh 1.5285 ≤ 1+√2 := by
  rw [cosh_eq,exp_neg,← one_div]
  have a : 0.2168 ≤ 1 / exp 1.5285 := by
    rw [le_div_iff₀ (exp_pos _)]; linarith only [expI.2]
  have b : 1 / exp 1.5285 ≤ 0.21688 := by
    rw [div_le_iff₀ (exp_pos _)]; linarith only [expI.1]
  have c : 1.4142 ≤ √2 := le_sqrt_of_sq_le (by norm_num)
  constructor <;> linarith only [a,b,c,expI.1,expI.2]

theorem expR : 98 ≤ exp 4.5855 ∧ exp 4.5855 ≤ 98.06 := by
  rw [show (4.5855:ℝ) = ↑(3:ℕ)*1.5285 by norm_num,exp_nat_mul]
  exact ⟨le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) expI.1 3),
         le_trans (pow_le_pow_left₀ (exp_pos _).le expI.2 3) (by norm_num)⟩

theorem coshR : cosh 4.5855 ≤ 49.04 := by
  rw [cosh_eq,exp_neg,← one_div]
  have b : 1 / exp 4.5855 ≤ 0.011 := by
    rw [div_le_iff₀ (exp_pos _)]; linarith only [expR.1]
  linarith only [expR.2,b]

theorem sinhD : 10.608 ≤ sinh 3.057 := by
  have a : 21.2635 ≤ exp 3.057 := by
    rw [show (3.057:ℝ) = ↑(2:ℕ)*1.5285 by norm_num,exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) expI.1 2)
  rw [sinh_eq,exp_neg,← one_div]
  have b : 1 / exp 3.057 ≤ 0.0471 := by
    rw [div_le_iff₀ (exp_pos _)]; linarith only [a]
  linarith only [a,b]

theorem tangent (x : ℝ) : exp (-0.0875 - (3.057+x)^2/1.4) ≤
    0.0011775 * exp (-(4.595*x)) := by
  have p : 1/0.0011775 ≤ exp 6.7445 := by
    have q : 2.32345 ≤ exp (6.7445/8) := by
      refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 9)
      norm_num [Finset.sum_range_succ,Nat.factorial]
    rw [show (6.7445:ℝ) = ↑(8:ℕ)*(6.7445/8) by norm_num,exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) q 8)
  have b : exp (-6.7445) ≤ 0.0011775 := by
    rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
    linarith only [p]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right b (exp_pos _).le)
  rw [← exp_add,exp_le_exp,sub_le_iff_le_add',←sub_le_iff_le_add,le_div_iff₀ (by norm_num)]
  nlinarith only [sq_nonneg (x-0.1595)]

def pref : ℝ := √(2 / (1.4*π)^3)

theorem prefBound :
    pref / √10.608 * √(1/4.845) * √π ≤ 0.03791 := by
  apply le_of_sq_le_sq _ (by norm_num)
  unfold pref
  rw [mul_pow,mul_pow,div_pow,sq_sqrt (by positivity),sq_sqrt (by norm_num),
      sq_sqrt (by norm_num),sq_sqrt pi_pos.le]
  field_simp
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [pi_lt_d4, pow_le_pow_left₀ (by norm_num) pi_gt_d4.le 2,
    pow_le_pow_left₀ (by norm_num) pi_gt_d4.le 3]

end
end Bolza.Thermal
