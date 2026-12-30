import FourteenColumnRoots
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod

/-! Rotate the slit plane by π, putting the angular variable in (0,2π).
Mass positivity for nonzero vectors prevents any improper integral from
taking the default value zero. -/
namespace Bolza.Column
open MeasureTheory Set Real
noncomputable section
set_option maxHeartbeats 1500000

private theorem rotation (f : ℂ → ℝ) (r : ℝ) :
    (∫ t in Ioo (-π) π, r • f (-Complex.polarCoord.symm (r,t))) =
    r * ∫ t, f (r * arc 1 t) ∂circleMeasure := by
  have e (t : ℝ) : -Complex.polarCoord.symm (r,t) = (r:ℂ)*arc 1 (t+π) := by
    rw [Complex.polarCoord_symm_apply,arc]
    rw [Int.cast_one,one_mul,Complex.ofReal_add,add_mul,Complex.exp_add,
      Complex.exp_pi_mul_I,mul_neg_one,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin,mul_neg]
  simp_rw [e,smul_eq_mul]
  unfold circleMeasure
  rw [integral_const_mul,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),
    intervalIntegral.integral_comp_add_right (fun t => f ((r:ℂ)*arc 1 t)) π,
    neg_add_cancel,←two_mul,intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*π)]

private theorem polar_integral (f : ℂ → ℝ) (h : (∫ z, f z) ≠ 0) :
    (∫ z, f z) = ∫ r in Ioi (0:ℝ), r * ∫ t, f (r*arc 1 t) ∂circleMeasure := by
  have u := Complex.integral_comp_polarCoord_symm (fun z => f (-z))
  rw [integral_neg_eq_self,polarCoord_target] at u
  let g (x : ℝ × ℝ) := x.1 • f (-Complex.polarCoord.symm x)
  have e : IntegrableOn g (Ioi 0 ×ˢ Ioo (-π) π) := by
    by_contra he
    exact h (u.symm.trans (integral_undef he))
  refine u.symm.trans ((setIntegral_prod g e).trans ?_)
  apply integral_congr_ae
  exact ae_of_all _ (rotation f)

theorem Polar.of_area {p : Quintic} {α β : ℂ} {M : ℝ}
    (h : ∀ x : ℂ, p.eval x = 0 → ‖x‖ ≤ 1)
    (hp : M = 0 → α = 0 ∧ β = 0)
    (hm : M = (∫ z : ℂ, ‖α+β*z‖^2 / ‖p.eval z‖)/(2*π)) : Polar p α β M := by
  by_cases h0 : M = 0
  · obtain ⟨ha,hb⟩ := hp h0
    apply Polar.of_unit h
    · rw [show polarWeight p α β = (fun _ => (0:ℝ)) by funext r; simp [polarWeight,ha,hb]]
      exact integrable_zero _ _ _
    · simp [polarWeight,ha,hb,h0]
  have ne : (∫ z : ℂ, ‖α+β*z‖^2 / ‖p.eval z‖) ≠ 0 := by
    intro hz
    exact h0 (by rw [hm,hz,zero_div])
  rw [polar_integral _ ne,←integral_div] at hm
  simp_rw [mul_div_assoc] at hm
  refine Polar.of_unit h ?_ hm
  exact Classical.byContradiction fun he => h0 (hm.trans (integral_undef he))

#print axioms Polar.of_area
end
end Bolza.Column
