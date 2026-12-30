import WCenter

/-! An inverse coordinate on every active disk, including the outer annulus. -/
namespace Bolza.Quasi.QCenter.Active
open Metric Tube
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000
variable {b r z : ℂ}

theorem base_ball (hb : ‖b‖^2 ≤ 0.23) : b ∈ ball (0:ℂ) 1 := by
  rw [mem_ball,dist_zero_right]
  nlinarith only [hb]

private theorem neg_ball (hb : ‖b‖^2 ≤ 0.23) : -b ∈ ball (0:ℂ) 1 :=
  base_ball (by rwa [norm_neg])

private theorem rotate_ball (hr : ‖r‖ = 1) (hz : z ∈ ball (0:ℂ) 1) :
    r⁻¹*z ∈ ball (0:ℂ) 1 := by
  simpa only [mem_ball,dist_zero_right,norm_mul,norm_inv,hr,inv_one,one_mul] using hz

theorem back_ball (hb : ‖b‖^2 ≤ 0.23) (hr : ‖r‖ = 1) (hz : z ∈ ball (0:ℂ) 1) :
    back b r z ∈ ball (0:ℂ) 1 :=
  shift_ball (neg_ball hb) (norm_one (α := ℂ)) (rotate_ball hr hz)

private theorem cancel_shift (hb : ‖b‖^2 ≤ 0.23) (hz : z ∈ ball (0:ℂ) 1) :
    shift b 1 (shift (-b) 1 z) = z := by
  have d := shift_denom (neg_ball hb) hz
  have e := shift_denom (base_ball hb) (shift_ball (neg_ball hb) (norm_one (α := ℂ)) hz)
  rw [shift,one_mul,div_eq_iff e,shift,one_mul]
  simp only [Complex.star_def,map_neg,neg_mul,sub_neg_eq_add] at d ⊢
  field_simp [d]
  ring

theorem shift_back (hb : ‖b‖^2 ≤ 0.23) (hr : ‖r‖ = 1)
    (hz : z ∈ ball (0:ℂ) 1) : shift b r (back b r z) = z := by
  have n : r ≠ 0 := norm_ne_zero_iff.mp (hr.trans_ne one_ne_zero)
  rw [show shift b r (back b r z) = r * shift b 1 (back b r z) by
        simp only [shift,one_mul],
      back,cancel_shift hb (rotate_ball hr hz),mul_inv_cancel_left₀ n]

theorem back_deriv (hb : ‖b‖^2 ≤ 0.23) (hr : ‖r‖ = 1) (hz : z ∈ ball (0:ℂ) 1) :
    HasDerivAt (back b r)
      (r⁻¹ * ((1-‖b‖^2:ℝ) : ℂ) / (1-star (-b)*(r⁻¹*z))^2) z := by
  have p := (hasDerivAt_id' z).const_mul r⁻¹
  have d := (p.sub_const (-b)).div ((p.const_mul (star (-b))).const_sub 1)
    (shift_denom (neg_ball hb) (rotate_ball hr hz))

  convert d.const_mul (1:ℂ) using 1
  rw [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow,← Complex.conj_mul']
  simp only [Complex.star_def,map_neg]
  ring

theorem back_analytic (hb : ‖b‖^2 ≤ 0.23) (hr : ‖r‖ = 1) :
    AnalyticOnNhd ℂ (back b r) (ball (0:ℂ) 1) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  exact fun _ h => (back_deriv hb hr h).differentiableAt.differentiableWithinAt

theorem deriv_zero (hb : ‖b‖^2 ≤ 0.23) (hr : ‖r‖ = 1) :
    deriv (back b r) 0 = r⁻¹ * ((1-‖b‖^2:ℝ) : ℂ) := by
  rw [(back_deriv hb hr (mem_ball_self (by norm_num : (0:ℝ)<1))).deriv]
  simp

end
end Bolza.Quasi.QCenter.Active
