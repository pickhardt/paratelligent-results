import PeriodSymRound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The two geometric kernels give the reciprocal linear cosine
denominator. The principal square root chooses the root inside the disk. -/
namespace Bolza.PC.RoundPath
noncomputable section
set_option maxHeartbeats 1500000

private theorem root_re (z : ℂ) : 0 ≤ (R z).re := by
  rw [R, Complex.exp_re, Complex.div_ofNat_im, Complex.log_im]
  refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ?_)
  constructor
  · linarith only [Complex.neg_pi_lt_arg z]
  · linarith only [Complex.arg_le_pi z]

def innerRoot (z : ℂ) := (2*w z*(1+R (inside z)))⁻¹

theorem innerRoot_lt {z : ℂ} (hz : ‖w z‖ = 3/4) : ‖innerRoot z‖ < 1 := by
  have h : 1 ≤ ‖1+R (inside z)‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    rw [Complex.add_re,Complex.one_re]
    exact le_add_of_nonneg_right (root_re _)
  rw [innerRoot,norm_inv,norm_mul,norm_mul,Complex.norm_ofNat,hz]
  exact inv_lt_one_of_one_lt₀ (by linarith)

private theorem root_rel {z : ℂ} (hz : ‖w z‖ = 3/4) :
    4 * w z * innerRoot z = 1 + innerRoot z ^ 2 ∧
    4 * w z * innerRoot z * R (inside z) = 1 - innerRoot z ^ 2 := by
  have h : annulus z := by unfold annulus; rw [hz]; norm_num
  have hw := w_ne h
  have p : 2*w z*(1+R (inside z)) * (2*w z*(1-R (inside z))) = 1 := by
    rw [mul_mul_mul_comm,← sq, ← sq_sub_sq, R_sq (slit h).1]
    unfold inside
    field_simp
    ring
  have h₁ : 2*w z*(1+R (inside z)) * innerRoot z = 1 :=
    mul_inv_cancel₀ (left_ne_zero_of_mul_eq_one p)
  have h₂ : innerRoot z = 2*w z*(1-R (inside z)) :=
    mul_left_cancel₀ (left_ne_zero_of_mul_eq_one p) (h₁.trans p.symm)
  constructor
  · linear_combination h₁ - innerRoot z * h₂
  · linear_combination h₁ + innerRoot z * h₂

private theorem reciprocal_identity (a b c A B : ℂ) (hA : A ≠ 0) (hB : B ≠ 0) (hc : c ≠ 0)
    (p : A*B = 4*a*b) (q : A+B-A*B = 4*a*c) :
    b⁻¹ = c⁻¹ * (A⁻¹+B⁻¹-1) := by
  have hb : b ≠ 0 := right_ne_zero_of_mul (p ▸ mul_ne_zero hA hB : 4*a*b ≠ 0)
  have e : c = b * (A⁻¹+B⁻¹-1) := by
    apply mul_left_cancel₀ (mul_ne_zero hA hB)
    calc
      A*B*c = b*(A+B-A*B) := by rw [q,p]; ring
      _ = A*B*(b*(A⁻¹+B⁻¹-1)) := by field_simp; ring_nf; simp
  rw [← div_eq_inv_mul,eq_div_iff hc,e,← mul_assoc,inv_mul_cancel₀ hb,one_mul]

theorem arc_factor {z : ℂ} (hz : ‖w z‖ = 3/4) (t : ℝ) :
    (z - ((1/2:ℂ) + (Real.cos t:ℂ)/2))⁻¹ =
      (w z * R (inside z))⁻¹ *
        ((1-innerRoot z*Complex.exp ((t:ℂ)*Complex.I))⁻¹ +
         (1-innerRoot z*Complex.exp (-((t:ℂ)*Complex.I)))⁻¹ - 1) := by
  let a := innerRoot z
  let x := Complex.exp ((t:ℂ)*Complex.I)
  let y := Complex.exp (-((t:ℂ)*Complex.I))
  have xy : x*y = 1 := by simp [x,y,← Complex.exp_add]
  have sum : (Real.cos t:ℂ) = (x+y)/2 := by
    rw [Complex.ofReal_cos,Complex.cos,neg_mul]
  have nonzero (u : ℂ) (hu : ‖u‖ = 1) : 1-a*u ≠ 0 := by
    apply sub_ne_zero.mpr
    intro e
    have d := congrArg norm e
    rw [norm_one,norm_mul,hu,mul_one] at d
    exact (innerRoot_lt hz).ne d.symm
  have hx := nonzero x (Complex.norm_exp_ofReal_mul_I _)
  have hy := nonzero y (by rw [show y = x⁻¹ by exact Complex.exp_neg _,norm_inv,
    Complex.norm_exp_ofReal_mul_I,inv_one])
  have h : annulus z := by unfold annulus; rw [hz]; norm_num
  have hc : w z * R (inside z) ≠ 0 := mul_ne_zero (w_ne h) (Complex.exp_ne_zero _)
  rw [sum,← sub_sub,show z-1/2 = w z by rfl]
  refine reciprocal_identity a _ _ _ _ hx hy hc ?_ ?_
  · linear_combination a^2 * xy - (root_rel hz).1
  · linear_combination -a^2 * xy - (root_rel hz).2

#print axioms arc_factor
end
end Bolza.PC.RoundPath
