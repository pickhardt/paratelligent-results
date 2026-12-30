import SeventeenShift
import TrialProjection

/-! # The centered comparison disk

In the chart sending b to zero via `shift b r`, the inverse first
undoes the rotation r and then translates zero to b. The defect identity
gives both the conformal scale and the containment of the whole closed
comparison disk in the certified overlap range. -/
namespace Bolza.Quasi.QCenter
open Metric Tube
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 17000

theorem small_radius : diskRadius ≤ 0.08 := by
  have e := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-0.075))
    (Real.exp_pos 0.075).le
  rw [Real.exp_neg,inv_mul_cancel₀ (Real.exp_pos _).ne'] at e
  have p : 0 < (Real.exp 0.075+Real.exp (-0.075))/2 := by positivity
  unfold diskRadius
  rw [Real.tanh_eq_sinh_div_cosh,Real.sinh_eq,Real.cosh_eq,div_le_iff₀ p]
  linarith only [e,Real.add_one_le_exp (-0.075)]

def back (b r z : ℂ) := shift (-b) 1 (r⁻¹*z)
theorem back_zero (b r : ℂ) : back b r 0 = b := by simp [back,shift]

variable {b r z : ℂ}

private theorem base_ball (hb : ‖b‖^2 ≤ 0.17) : b ∈ ball (0:ℂ) 1 := by
  rw [mem_ball,dist_zero_right]
  nlinarith only [hb]

private theorem neg_ball (hb : ‖b‖^2 ≤ 0.17) : -b ∈ ball (0:ℂ) 1 :=
  base_ball (by rwa [norm_neg])

private theorem rotate_ball (hr : ‖r‖ = 1) (hz : z ∈ ball (0:ℂ) 1) :
    r⁻¹*z ∈ ball (0:ℂ) 1 := by
  simpa only [mem_ball,dist_zero_right,norm_mul,norm_inv,hr,inv_one,one_mul] using hz

theorem small_ball (hz : z ∈ closedBall (0:ℂ) diskRadius) : z ∈ ball (0:ℂ) 1 :=
  closedBall_subset_ball (lt_of_le_of_lt small_radius (by norm_num)) hz

theorem back_ball (hb : ‖b‖^2 ≤ 0.17) (hr : ‖r‖ = 1) (hz : z ∈ ball (0:ℂ) 1) :
    back b r z ∈ ball (0:ℂ) 1 :=
  shift_ball (neg_ball hb) (norm_one (α := ℂ)) (rotate_ball hr hz)

private theorem cancel_shift (hb : ‖b‖^2 ≤ 0.17) (hz : z ∈ ball (0:ℂ) 1) :
    shift b 1 (shift (-b) 1 z) = z := by
  have d := shift_denom (neg_ball hb) hz
  have e := shift_denom (base_ball hb) (shift_ball (neg_ball hb) (norm_one (α := ℂ)) hz)
  rw [shift,one_mul,div_eq_iff e,shift,one_mul]
  simp only [Complex.star_def,map_neg,neg_mul,sub_neg_eq_add] at d ⊢
  field_simp [d]
  ring

theorem shift_back (hb : ‖b‖^2 ≤ 0.17) (hr : ‖r‖ = 1)
    (hz : z ∈ closedBall (0:ℂ) diskRadius) : shift b r (back b r z) = z := by
  have n : r ≠ 0 := norm_ne_zero_iff.mp (hr.trans_ne one_ne_zero)
  rw [show shift b r (back b r z) = r * shift b 1 (back b r z) by
        simp only [shift,one_mul],
      back,cancel_shift hb (rotate_ball hr (small_ball hz)),mul_inv_cancel_left₀ n]

theorem inside (hb : ‖b‖^2 ≤ 0.17) (hr : ‖r‖ = 1)
    (hz : z ∈ closedBall (0:ℂ) diskRadius) : ‖back b r z‖^2 < 0.23 := by
  have u : ‖r⁻¹*z‖ ≤ 0.08 := by
    rw [mem_closedBall,dist_zero_right] at hz
    rw [norm_mul,norm_inv,hr,inv_one,one_mul]
    exact hz.trans small_radius
  have v : ‖-b‖ ≤ 0.42 := by rw [norm_neg]; nlinarith only [hb]
  have d : ‖1-star (-b)*(r⁻¹*z)‖ ≤ 1+0.42*0.08 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one,norm_mul, norm_star]
    exact add_le_add le_rfl (mul_le_mul v u (norm_nonneg _) (by norm_num))
  have e : 0.77 < 1 - ‖back b r z‖^2 := by
    have w := rotate_ball hr (small_ball hz)
    rw [back,shift_defect (neg_ball hb) (norm_one (α:=ℂ)) w,
        lt_div_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (shift_denom (neg_ball hb) w)))]
    have left := pow_le_pow_left₀ (norm_nonneg _) d 2
    have right := mul_le_mul
      (show 1-0.17 ≤ 1-‖-b‖^2 by rw [norm_neg]; linarith only [hb])
      (show 1-0.08^2 ≤ 1-‖r⁻¹*z‖^2 from sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) u 2) 1)
      (by norm_num) (by rw [norm_neg]; linarith only [hb])
    linarith only [left,right]
  linarith only [e]

theorem back_deriv (hb : ‖b‖^2 ≤ 0.17) (hr : ‖r‖ = 1) (hz : z ∈ ball (0:ℂ) 1) :
    HasDerivAt (back b r)
      (r⁻¹ * ((1-‖b‖^2:ℝ) : ℂ) / (1-star (-b)*(r⁻¹*z))^2) z := by
  have p := (hasDerivAt_id' z).const_mul r⁻¹
  have d := (p.sub_const (-b)).div ((p.const_mul (star (-b))).const_sub 1)
    (shift_denom (neg_ball hb) (rotate_ball hr hz))

  convert d.const_mul (1:ℂ) using 1
  rw [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow,← Complex.conj_mul']
  simp only [Complex.star_def,map_neg]
  ring

theorem back_analytic (hb : ‖b‖^2 ≤ 0.17) (hr : ‖r‖ = 1) :
    AnalyticOnNhd ℂ (back b r) (ball (0:ℂ) 1) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  exact fun _ h => (back_deriv hb hr h).differentiableAt.differentiableWithinAt

theorem deriv_zero (hb : ‖b‖^2 ≤ 0.17) (hr : ‖r‖ = 1) :
    deriv (back b r) 0 = r⁻¹ * ((1-‖b‖^2:ℝ) : ℂ) := by
  rw [(back_deriv hb hr (mem_ball_self (by norm_num : (0:ℝ)<1))).deriv]
  simp

theorem conformal_scale (hb : ‖b‖^2 ≤ 0.17) (hr : ‖r‖ = 1) (hz : z ∈ ball (0:ℂ) 1) :
    (1-‖z‖^2) * ‖deriv (back b r) z‖ = 1-‖back b r z‖^2 := by
  rw [(back_deriv hb hr hz).deriv,back,
      shift_defect (neg_ball hb) (norm_one (α:=ℂ)) (rotate_ball hr hz),
      norm_div,norm_pow,norm_mul,norm_inv,hr,inv_one,one_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith only [hb] : 0 ≤ 1-‖b‖^2),
      norm_neg,norm_mul r⁻¹,norm_inv,hr,inv_one,one_mul]
  ring

#print axioms inside
#print axioms shift_back
#print axioms back_analytic
#print axioms conformal_scale
end
end Bolza.Quasi.QCenter
