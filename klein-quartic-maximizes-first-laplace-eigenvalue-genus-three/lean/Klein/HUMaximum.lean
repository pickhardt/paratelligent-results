import HUFields
namespace Klein.Core.Conformal
open MeasureTheory Finset Set Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000

variable {t L : ℝ} (a : Conformal t L)

def alpha (t : ℝ) := (1-0.51*t)/(1+0.51*t)
def beta (t : ℝ) := sqrt (1/(1-(0.51*t)^2))

include a in
theorem k0 : 0 ≤ 0.51*t := by linarith only [a.ht]

include a in
theorem k1 : 0 < 1-0.51*t := by linarith only [a.hu]

include a in
theorem den : 0 < 1-(0.51*t)^2 := by
  linarith only [pow_le_pow_left₀ a.ht a.hu 2]

include a in
theorem beta_sq : (beta t)^2 = 1/(1-(0.51*t)^2) := by
  exact sq_sqrt (one_div_nonneg.mpr a.den.le)

include a in
theorem one_le_beta : 1 ≤ beta t := by
  rw [beta,le_sqrt (by norm_num) (one_div_nonneg.mpr a.den.le),le_div_iff₀ a.den]
  linarith only [sq_nonneg (0.51*t)]

theorem low (x : a.Ω) : 0 ≤ a.v x := by
  obtain ⟨p,h,m⟩ := a.lower
  apply le_trans _ (h x)
  have e : exp 0 ≤ exp (2*a.v p) := by
    unfold reaction at m
    rw [exp_zero]
    linarith only [m,mul_nonneg (a.positive p) (exp_pos (2*a.v p)).le]
  linarith only [exp_le_exp.mp e]

theorem high (x : a.Ω) : exp (2*a.v x) ≤ 1/(1-(0.51*t)^2) := by
  obtain ⟨p,h,m⟩ := a.upper
  apply le_trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h x) (by norm_num : (0:ℝ) ≤ 2)))
  rw [le_div_iff₀ a.den]
  unfold reaction at m
  linarith only [m,mul_le_mul_of_nonneg_left (a.small p) (exp_pos (2*a.v p)).le]

theorem high_exp (x : a.Ω) : exp (a.v x) ≤ beta t := by
  have b := a.one_le_beta
  apply le_of_not_gt
  intro k
  have e := pow_lt_pow_left₀ k (by linarith only [b]) (by decide : 2 ≠ 0)
  rw [a.beta_sq,sq (exp (a.v x)),← exp_add,← two_mul] at e
  exact (not_lt_of_ge (a.high x)) e

theorem root (x : a.Ω) : sqrt (a.e x) ≤ 0.51*t :=
  (sqrt_le_left a.k0).mpr (a.small x)

theorem ell (x : a.Ω) : alpha t * (a.g x)^2 ≤ a.U x := by
  have e := a.elliptic x
  have m := a.root x
  have s := sqrt_nonneg (a.e x)
  have u : 0 ≤ a.U x := by
    apply nonneg_of_mul_nonneg_right (le_trans _ e) (by positivity)
    exact mul_nonneg (by linarith only [m,a.k1]) (sq_nonneg _)
  rw [alpha,div_mul_eq_mul_div,div_le_iff₀ (by linarith only [a.k0] : 0 < 1+0.51*t)]
  linarith only [e,mul_le_mul_of_nonneg_right m (sq_nonneg (a.g x)), mul_le_mul_of_nonneg_right m u]

theorem coercive (x : a.Ω) :
    2*(1-(0.51*t)^2)*a.v x^2 - a.e x*a.v x ≤ reaction (a.e x) (a.v x)*a.v x := by
  have h : 0 ≤ 1-a.e x := by linarith only [a.small x,a.den]
  have w := mul_le_mul_of_nonneg_left (add_one_le_exp (2*a.v x)) h
  have e : 2*(1-(0.51*t)^2)*a.v x - a.e x ≤ reaction (a.e x) (a.v x) := by
    unfold reaction
    linarith only [w,mul_le_mul_of_nonneg_right (a.small x) (a.low x)]
  linarith only [mul_le_mul_of_nonneg_right e (a.low x)]

theorem residual (x : a.Ω) :
    2*a.v x*a.Z x - reaction (a.e x) (a.v x)*a.Z x ≤
      (1/(1-(0.51*t)^2))*(a.e x*a.Z x) := by
  have e : 2*a.v x - reaction (a.e x) (a.v x) ≤ (1/(1-(0.51*t)^2))*a.e x := by
    unfold reaction
    linarith only [add_one_le_exp (2*a.v x),mul_le_mul_of_nonneg_left (a.high x) (a.positive x)]
  linarith only [mul_le_mul_of_nonneg_right e (a.Zpos x)]

#print axioms residual
end
end Klein.Core.Conformal
