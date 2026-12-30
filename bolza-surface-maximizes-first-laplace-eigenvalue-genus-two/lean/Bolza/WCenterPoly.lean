import WCenter
import WCenterRaw
import MomentQCast

/-! # Holomorphic comparison coefficients on a recentered disk

The squared derivative pulls the quadratic coefficient back to the
centered chart. Division by four incorporates the metric factor at zero.
The conjugated value at zero has weight two under frame rotation. -/
namespace Bolza.Quasi.QCenter
open Metric
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
attribute [local irreducible] Mirror.Q.component

def localQ (b r : ℂ) (i : ℕ) (z : ℂ) :=
  Mirror.Q.component (fun n => back b r z ^ n) i * deriv (back b r) z ^ 2 / 4

variable {b r z : ℂ} (hb : ‖b‖^2 ≤ 0.17) (hr : ‖r‖ = 1)
include hb hr

theorem localQ_analytic (i : ℕ) :
    AnalyticOnNhd ℂ (localQ b r i) (closedBall (0:ℂ) diskRadius) := by
  intro z hz
  have ha := back_analytic hb hr _ (small_ball hz)
  exact (((analytic_polynomial i _).comp ha).fun_mul (ha.deriv.fun_pow 2)).fun_div
    analyticAt_const (by norm_num)

theorem localQ_zero (i : ℕ) : star (localQ b r i 0) = r^2 * Cert.beltrami b i := by
  rw [localQ,back_zero,deriv_zero hb hr,Complex.inv_eq_conj hr,Cert.beltrami]
  simp only [Complex.star_def,map_div₀,map_mul,map_pow,Complex.conj_conj,
    Complex.conj_ofReal,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat,map_ofNat]
  ring

theorem localQ_metric (i : ℕ) (hz : z ∈ closedBall (0:ℂ) diskRadius) :
    (1-‖z‖^2)^2 * ‖localQ b r i z‖ = ‖Cert.beltrami (back b r z) i‖ := by
  rw [localQ,Cert.beltrami,norm_div,norm_mul,norm_pow,Complex.norm_ofNat,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (1-‖back b r z‖^2)^2 / 4),
    norm_star,← conformal_scale hb hr (small_ball hz)]
  ring

#print axioms localQ_analytic
#print axioms localQ_zero
#print axioms localQ_metric
end
end Bolza.Quasi.QCenter
