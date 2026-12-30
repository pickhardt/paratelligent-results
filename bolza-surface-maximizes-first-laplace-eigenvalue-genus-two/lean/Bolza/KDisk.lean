import KAtlas
import KBack

/-! # The Beltrami equation throughout the disk germ -/
namespace Bolza.Quasi.Surface.Curv
open Filter Topology Metric Poincare Poincare.Center ChartNorm Complex
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3300000
set_option maxRecDepth 18000
variable {X : Type} {p r : X → ℂ → X} (a : SmoothCharts p r)
variable [TopologicalSpace X] (c : Tube.Centered p) (d : Tube.Centered r)
    {b : X → ℂ} {u : X → ℝ}

theorem z_principal (f : ℂ → ℂ) (z : ℂ) :
    D (-I) f z = ChartNorm.principal (fderiv ℝ f z) := by
  unfold D ChartNorm.principal
  ring

theorem bar_conjugate (f : ℂ → ℂ) (z : ℂ) :
    D I f z = ChartNorm.conjugate (fderiv ℝ f z) := by
  unfold D ChartNorm.conjugate
  ring

include d in
theorem z_ne (m : Change p r b u) (x : X) : D (-I) (a.disk x) 0 ≠ 0 := by
  rw [z_principal,(a.disk_deriv x).fderiv,(parts a d m x).1]
  exact norm_ne_zero_iff.mp ((m.factor_norm x).trans_ne (Real.exp_pos _).ne')

theorem rad_near : ∀ᶠ z in 𝓝 (0:ℂ), 0 < rad z := by
  filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z hz
  rw [mem_ball,dist_zero_right] at hz
  exact sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hz (by decide))

include c d in
theorem disk_equation (m : Change p r b u) (x : X) :
    (D I (a.disk x) =ᶠ[𝓝 0] fun z => D (-I) (a.disk x) z * localCoefficient c b x z) ∧
    (∀ᶠ z in 𝓝 (0:ℂ), Real.exp (u (p x z)) =
        rad z / rad (a.disk x z) * ‖D (-I) (a.disk x) z‖) := by
  have e := norm_germs c d a.disk a.jacobian a.disk_zero a.disk_smooth
    a.disk_deriv a.disk_push a.decompose x b
  have t : Tendsto (a.disk x) (𝓝 0) (𝓝 0) := by
    simpa only [a.disk_zero] using (a.disk_smooth x).continuousAt.tendsto
  constructor
  · filter_upwards [e,rad_near,t.eventually rad_near] with z hz hz₁ hz₂
    have eq := hz.2
    rw [(parts a d m _).2,sub_self,norm_zero] at eq
    rw [z_principal,bar_conjugate]
    exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_left
      (div_pos hz₁ hz₂).ne'))
  · filter_upwards [e] with z hz
    rw [z_principal,← hz.1,(parts a d m _).1,m.factor_norm]

#print axioms disk_equation
end
end Bolza.Quasi.Surface.Curv
