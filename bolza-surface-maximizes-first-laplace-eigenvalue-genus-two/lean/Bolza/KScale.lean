import KDisk
import KFlux

/-! # Comparing conformal densities in the target disk -/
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

theorem gap_rad {z : ℂ} (hz : 0 < rad z) : ‖gap z‖ = rad z := by
  have e : gap z = (rad z : ℂ) := by
    rw [gap,Complex.mul_conj,Complex.normSq_eq_norm_sq,rad,Complex.ofReal_sub,Complex.ofReal_one]
  rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz]

include c d in
theorem scale_germ (m : Change p r b u) (x : X) :
    (fun w => Real.log ‖flux (a.disk x) (back a x) w‖) =ᶠ[𝓝 (0:ℂ)]
      fun w => (u ∘ r x) w + Real.log ‖gap w‖ + Real.log ‖gap (back a x w)‖ := by
  have t := back_tendsto a x
  filter_upwards [t.eventually (disk_equation a c d m x).2,back_pull a x,disk_right a d x,
    t.eventually rad_near,rad_near] with w he hp hi hz hw
  change a.disk x (back a x w) = w at hi
  rw [hp,hi] at he
  have n : ‖flux (a.disk x) (back a x) w‖ =
      Real.exp (u (r x w)) * rad w * rad (back a x w) := by
    rw [flux,norm_mul,norm_pow,gap_rad hz,he]
    field_simp
    ring
  rw [n,Real.log_mul (mul_pos (Real.exp_pos _) hw).ne' hz.ne',
    Real.log_mul (Real.exp_pos _).ne' hw.ne',Real.log_exp,gap_rad hw,gap_rad hz]
  rfl

#print axioms scale_germ
end
end Bolza.Quasi.Surface.Curv
