import WCenterPoly

/-! # Exact Beltrami coordinates under recentering

The multiplier is common to all three quadratic coefficients. Hence
the same rotation compares every row and preserves each discrepancy.
-/
namespace Bolza.Quasi.QCenter
open Metric
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
attribute [local irreducible] Mirror.Q.component

def phase (b r z : ℂ) := star (deriv (back b r) z) / (‖deriv (back b r) z‖ : ℂ)

variable {b r z : ℂ} (hb : ‖b‖^2 ≤ 0.17) (hr : ‖r‖ = 1)
include hb hr

theorem chart_back {X : Type*} {p : X → ℂ → X} {o : X}
    (move : ∀ w ∈ ball (0:ℂ) 1, p (p o b) (Tube.shift b r w) = p o w)
    (hz : z ∈ closedBall (0:ℂ) diskRadius) :
    p (p o b) z = p o (back b r z) := by
  have h := move _ (back_ball hb hr (small_ball hz))
  rwa [shift_back hb hr hz] at h

theorem deriv_nonzero (hz : z ∈ closedBall (0:ℂ) diskRadius) :
    ‖deriv (back b r) z‖ ≠ 0 := by
  intro he
  have h := conformal_scale hb hr (small_ball hz)
  rw [he,mul_zero] at h
  linarith only [h,inside hb hr hz]

theorem phase_unit (hz : z ∈ closedBall (0:ℂ) diskRadius) :
    ‖phase b r z‖ = 1 := by
  rw [phase,norm_div,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      div_self (deriv_nonzero hb hr hz)]

theorem phase_zero : phase b r 0 = r := by
  rw [phase,deriv_zero hb hr,norm_mul,norm_inv,hr,inv_one,one_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (by linarith only [hb] : 0 ≤ 1-‖b‖^2),
    Complex.inv_eq_conj hr,Complex.star_def,map_mul,Complex.conj_conj,Complex.conj_ofReal]
  exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (by linarith only [hb]))

theorem localQ_phase (i : ℕ) (hz : z ∈ closedBall (0:ℂ) diskRadius) :
    ((1-‖z‖^2)^2 : ℝ) • star (localQ b r i z) =
      phase b r z ^ 2 * Cert.beltrami (back b r z) i := by
  rw [Complex.real_smul,localQ,phase,Cert.beltrami,← conformal_scale hb hr (small_ball hz)]
  have hp := Complex.ofReal_ne_zero.mpr (deriv_nonzero hb hr hz)
  simp only [Complex.star_def,map_div₀,map_mul,map_pow,map_ofNat,
    Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_ofNat]
  field_simp
  ring

#print axioms chart_back
#print axioms phase_unit
#print axioms localQ_phase
end
end Bolza.Quasi.QCenter
