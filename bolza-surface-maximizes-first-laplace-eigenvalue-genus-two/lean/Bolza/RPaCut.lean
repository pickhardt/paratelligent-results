import RPaPolar
import RParts

/-! # A radial cutoff detects the boundary integral

The profile only needs to be continuously differentiable. When the
circle integral is constant on the transition annulus, integrating
against the derivative of a profile falling from one to zero gives
its negative. Integration by parts on the circle cancels this sign.
-/
namespace Bolza.Geo
open Real Metric MeasureTheory Set Complex Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

theorem polar_cutoff {a b : ℝ} (ha : 0 < a) (ab : a ≤ b)
    {χ : ℝ → ℝ} {K : ℂ → ℂ} {C : ℂ} (hc : ContDiff ℝ 1 χ)
    (left : χ a = 1) (right : χ b = 0)
    (hK : ContinuousOn K {z : ℂ | ‖z‖ ∈ Icc a b})
    (period : ∀ r ∈ Icc a b, (∮ z in C((0:ℂ),r), K z) = C) :
    (∫ z in {z : ℂ | ‖z‖ ∈ Icc a b},
      (Complex.ofReal (deriv χ ‖z‖)) * z / ‖z‖ * I * K z) = -C := by
  have cont := hc.continuous_deriv le_rfl
  have ft : (∫ r in a..b, deriv χ r) = χ b - χ a :=
    intervalIntegral.integral_deriv_eq_sub (fun r _ => hc.differentiable le_rfl r)
      (cont.intervalIntegrable _ _)
  rw [polar_circles ha ab cont.continuousOn hK]
  trans ∫ r in a..b, (Complex.ofReal (deriv χ r)) * C
  · apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le ab] at hr
    simp only [period r hr]
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_ofReal,ft,right,left]
  simp

theorem polar_cutoff_parts {a b : ℝ} (ha : 0 < a) (ab : a ≤ b)
    {χ : ℝ → ℝ} {F G f g : ℂ → ℂ} {C : ℂ} (hc : ContDiff ℝ 1 χ)
    (left : χ a = 1) (right : χ b = 0)
    (u : ∀ z : ℂ, ‖z‖ ∈ Icc a b → ∀ᶠ w in 𝓝 z, HasDerivAt F (f w) w)
    (v : ∀ z : ℂ, ‖z‖ ∈ Icc a b → ∀ᶠ w in 𝓝 z, HasDerivAt G (g w) w)
    (period : ∀ r ∈ Icc a b, (∮ z in C((0:ℂ),r), F z * g z) = C) :
    (∫ z in {z : ℂ | ‖z‖ ∈ Icc a b},
      (Complex.ofReal (deriv χ ‖z‖)) * z / ‖z‖ * I * (G z * f z)) = C := by
  have hK : ContinuousOn (fun z => G z * f z) {z : ℂ | ‖z‖ ∈ Icc a b} := by
    intro z hz
    have an : AnalyticAt ℂ F z := Complex.analyticAt_iff_eventually_differentiableAt.mpr
      ((u z hz).mono fun _ d => d.differentiableAt)
    have con : ContinuousAt f z := an.deriv.continuousAt.congr
      ((u z hz).mono fun _ d => d.deriv)
    exact ((v z hz).self_of_nhds.continuousAt.mul con).continuousWithinAt
  refine (polar_cutoff ha ab (C := -C) hc left right hK ?_).trans (neg_neg _)
  intro r hr
  have h (z : ℂ) (hz : z ∈ sphere (0:ℂ) r) : ‖z‖ ∈ Icc a b := by
    rw [mem_sphere,dist_zero_right] at hz
    rwa [hz]
  rw [← period r hr]
  exact circle_parts_at (ha.le.trans hr.1) (fun z hz => v z (h z hz))
    (fun z hz => u z (h z hz))

#print axioms polar_cutoff
#print axioms polar_cutoff_parts
end
end Bolza.Geo
