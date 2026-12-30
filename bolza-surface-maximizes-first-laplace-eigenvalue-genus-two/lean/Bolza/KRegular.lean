import KRead
import KIsothermal
import KForward

/-! # The forward marked map is a local diffeomorphism

In a harmonic coordinate the map is holomorphic and locally injective.
Consequently its differential is injective as well. This argument comes
before any appeal to the smooth inverse or the curvature calculation.
-/
namespace Bolza.Quasi.Surface.Curv
open Filter Topology Poincare Poincare.Center Complex MeasureTheory Metric
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3700000
set_option maxRecDepth 20000

def LocalCoordinates : Prop :=
  ∀ {H B : ℂ → ℂ}, AnalyticAt ℂ H 0 → ‖B 0‖ < 1 →
    (B =ᶠ[𝓝 (0:ℂ)] fun z => (1-‖z‖^2)^2 • star (H z)) →
      ∃ Φ : ℂ → ℂ, Φ 0 = 0 ∧ ContDiffAt ℝ 2 Φ 0 ∧ Function.Injective (fderiv ℝ Φ 0) ∧
        D I Φ =ᶠ[𝓝 0] fun z => D (-I) Φ z * B z

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] {p r : X → ℂ → X}
  (c : Tube.Centered p) (d : Tube.Centered r)
  (μ : Measure X) [μ.IsOpenPosMeasure] {b : X → ℂ}

include c d μ in
theorem regular_change (coord : LocalCoordinates) (a : ForwardCharts p r)
    (analytic : Weight.AnalyticSection p (square c) b)
    (small : ∀ x, ‖b x‖ < 1)
    (law : ∀ᵐ x ∂μ, ∀ z, a.jacobian x z =
        ChartNorm.principal (a.jacobian x) * (z + b x * star z)) :
    Nonempty (SmoothCharts p r) := by
  have reg : FrameRegular c b := fun x =>
    ⟨(analytic_codazzi c analytic x).1,(analytic_codazzi c analytic x).2.1⟩
  apply of_forward
  intro x
  refine ⟨a.forward x,a.origin x,a.smooth x,?_,a.push x⟩
  obtain ⟨S,hs,inj⟩ := a.forward_inj c x
  apply injective_of_factor (a.smooth x) hs inj (a.beltrami c d μ reg law x)
  obtain ⟨H,A,_,he⟩ := analytic x
  have pos : 0 < diskRadius := by
    rw [diskRadius,Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by norm_num)) (Real.cosh_pos _)
  apply coord (A 0 (mem_closedBall_self pos.le)) (by rw [(reg x).1]; exact small x)
  filter_upwards [ball_mem_nhds (0:ℂ) pos] with z hz
  rw [localCoefficient,he z hz,Weight.express,
    inv_mul_cancel_left₀ (norm_ne_zero_iff.mp ((square_unit c x z).trans_ne one_ne_zero))]

#print axioms regular_change
end
end Bolza.Quasi.Surface.Curv
