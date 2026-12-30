import HBColumn
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
/-! # The constant mode of the simultaneous twist

Use Cauchy–Schwarz on all the disjoint collars together. The constant
vector has squared norm equal to total mirror length. The rotation in
twist-length duality is absorbed into the coefficient map.
-/
namespace Klein.Stability
open MeasureTheory Real
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 23000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def collarFactor := arctan (sinh 0.98) + sinh 0.98 / (1 + sinh 0.98 ^ 2)

private theorem sinh_bounds : 1.14 ≤ sinh 0.98 ∧ sinh 0.98 ≤ 1.15 := by
  have a : 2.66 ≤ exp 0.98 := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 6)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have b : exp 0.98 ≤ 2.67 := by
    refine le_trans (exp_bound' (by norm_num) (by norm_num) (show 0 < 7 by decide)) ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have p := one_div_le_one_div_of_le (by norm_num) a
  have q := one_div_le_one_div_of_le (exp_pos _) b
  rw [sinh_eq,exp_neg,← one_div]
  constructor <;> linarith only [a,b,p,q]

theorem collar_lower : 1.34 ≤ collarFactor := by
  obtain ⟨h,k⟩ := sinh_bounds
  have q : 0.064 ≤ arctan 0.065 := by
    have p : 0 ≤ arctan 0.065 := by
      rw [← arctan_zero]
      exact arctan_strictMono.monotone (by norm_num)
    apply le_trans _ (sin_le p)
    rw [sin_arctan,le_div_iff₀ (by positivity)]
    have e : √(1 + (0.065:ℝ)^2) ≤ 1.01 :=
      (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
    linarith only [e]
  have v : arctan 1 + arctan 0.065 ≤ arctan (sinh 0.98) := by
    rw [arctan_add (by norm_num : (1:ℝ)*0.065 < 1)]
    exact arctan_strictMono.monotone (le_trans (by norm_num) h)
  rw [arctan_one] at v
  have r : 0.494 ≤ sinh 0.98 / (1+sinh 0.98^2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k),k,h]
  unfold collarFactor
  linarith only [pi_gt_d2,v,q,r]

structure Twist (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  vector : H
  constant : H
  mode : H →ₗ[ℝ] H
  length : ‖constant‖^2 ≤ 8.72
  parseval : ∀ x, collarFactor * ‖mode x‖^2 ≤ ‖x‖^2
  duality : ∀ x, 2*⟪vector,x⟫ = ⟪constant,mode x⟫

theorem Twist.size (a : Twist H) : 4*‖a.vector‖^2*collarFactor ≤ 8.72 := by
  by_cases h : a.vector = 0
  · rw [h,norm_zero];norm_num
  have cs := abs_real_inner_le_norm a.constant (a.mode a.vector)
  rw [← a.duality,real_inner_self_eq_norm_sq,abs_of_nonneg (by positivity)] at cs
  have b := (pow_le_pow_left₀ (by positivity) cs 2)
  rw [mul_pow ‖a.constant‖] at b
  have cp : 0 ≤ collarFactor := le_trans (by norm_num) collar_lower
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr h) 2)
  linarith only [mul_le_mul_of_nonneg_left b cp,
    mul_le_mul a.length (a.parseval a.vector) (mul_nonneg cp (sq_nonneg _)) (by norm_num)]

#print axioms Twist.size
end
end Klein.Stability
