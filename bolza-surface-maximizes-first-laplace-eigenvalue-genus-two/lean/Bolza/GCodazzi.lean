import WCoreAnalytic
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # The Codazzi identity at a centered chart origin

In the centered frame the harmonic Beltrami coefficient is the
conjugate of a holomorphic function times the radial weight.
The radial factor has zero differential at the center. Hence the
real differential is anti-linear and yields a symmetric pairing. -/
namespace Bolza.Quasi.Surface
open Filter Topology Metric Poincare.Center
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2100000

private theorem weight_zero :
    fderiv ℝ (fun z : ℂ => (1 - ‖z‖^2)^2) 0 = 0 := by
  apply IsLocalMax.fderiv_eq_zero
  filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with z h
  rw [mem_ball, dist_zero_right] at h
  have hn := pow_le_pow_left₀ (norm_nonneg z) h.le 2
  simp only [norm_zero, zero_pow (by decide : 2 ≠ 0),sub_zero, one_pow]
  nlinarith [sq_nonneg ‖z‖]

private theorem hol_derivative {H : ℂ → ℂ} (a : AnalyticAt ℂ H 0) (v : ℂ) :
    fderiv ℝ (fun z => star (H z)) 0 v = star (deriv H 0) * star v := by
  rw [fderiv_star,ContinuousLinearMap.comp_apply,
    (a.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  change star (fderiv ℂ H 0 v) = _
  rw [← star_mul']
  congr 1
  rw [deriv,mul_comm,← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]

variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X}

def localCoefficient (c : Tube.Centered p) (bel : X → ℂ) (x : X) (z : ℂ) :=
  (square c x z)⁻¹ * bel (p x z)

theorem analytic_codazzi (c : Tube.Centered p) {bel : X → ℂ}
    (form : Weight.AnalyticSection p (square c) bel) (x : X) :
    localCoefficient c bel x 0 = bel x ∧
    ContDiffAt ℝ 2 (localCoefficient c bel x) 0 ∧
    ∀ v w : ℂ, fderiv ℝ (localCoefficient c bel x) 0 v * star w =
      fderiv ℝ (localCoefficient c bel x) 0 w * star v := by
  obtain ⟨H,A,e,he⟩ := form x
  have pos : 0 < diskRadius := by
    rw [diskRadius,Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by norm_num)) (Real.cosh_pos _)
  have a := A 0 (mem_closedBall_self pos.le)
  have loc : localCoefficient c bel x =ᶠ[𝓝 0] fun z => (1-‖z‖^2)^2 • star (H z) := by
    filter_upwards [ball_mem_nhds (0:ℂ) pos] with z hz
    rw [localCoefficient,he z hz,Weight.express,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.mp ((square_unit c x z).trans_ne one_ne_zero))]
  have hw : ContDiffAt ℝ 2 (fun z : ℂ => (1 - ‖z‖^2)^2) 0 :=
    (contDiffAt_const.sub (contDiffAt_id.norm_sq ℝ)).pow 2
  have ha : ContDiffAt ℝ 2 (fun z => star (H z)) 0 :=
    (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.contDiffAt.comp 0 (a.contDiffAt.restrict_scalars ℝ)
  refine ⟨?_,(hw.smul ha).congr_of_eventuallyEq loc,?_⟩
  · rw [loc.eq_of_nhds,e]
    simp
  · intro v w
    rw [loc.fderiv_eq,fderiv_smul (hw.differentiableAt (by norm_num))
      (ha.differentiableAt (by norm_num)),weight_zero]
    simp only [norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,one_pow,one_smul,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.zero_apply,zero_smul,add_zero,hol_derivative a]
    ring

#print axioms analytic_codazzi
end
end Bolza.Quasi.Surface
