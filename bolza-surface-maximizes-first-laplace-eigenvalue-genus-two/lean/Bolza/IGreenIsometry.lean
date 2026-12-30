import IGreenCharts

/-! # The metric from its centered coordinates

Define the density at a point as the square of two divided by the
absolute value of its centered regular derivative. The derivative
of the change of center then gives the disk isometry at every point.
-/
namespace Bolza.Geo.SharedDisk
open PeriodSym.Curve GeoProducts Quintic DiskCharts Filter Topology Metric Crossing Set
open Tube Poincare Poincare.Center
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 18000

variable {Y : Quintic} {p : Y.Curve → ℂ → Y.Curve}
    (e : Y = Quintic.base) (c : Centered p) (a : Forward Y p)

include c a in
theorem speed_change (x : Y.Curve) (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) :
    speed (pointEquiv e ∘ p x) z =
      speed (pointEquiv e ∘ p (p x z)) 0 * deriv (transition c x z) z := by
  let Z := transition c x z
  let F := pointEquiv e ∘ p x
  let G := pointEquiv e ∘ p (p x z)
  let g := localParam (G 0) ∘ G
  have o : Z z = 0 := shift_zero _ _
  have h : DifferentiableAt ℂ g (Z z) := by rw [o]; exact (at_origin e c a _).1
  have k : localParam (F z) ∘ F =ᶠ[𝓝 z] g ∘ Z := by
    have u : G 0 = F z := congrArg (pointEquiv e) (c.center _)
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    have n : G (Z w) = F w := congrArg (pointEquiv e) (change c x hz hw)
    simp only [g,Function.comp_apply,u,n]
  change deriv (localParam (F z) ∘ F) z = deriv g 0 * deriv Z z
  rw [k.deriv_eq,deriv_comp _ h (show DifferentiableAt ℂ Z z from shift_diff hz _),o]

include c a in
theorem isometry (x : Y.Curve) (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) :
    Real.sqrt ((2 / ‖speed (pointEquiv e ∘ p (p x z)) 0‖)^2) *
      ‖speed (pointEquiv e ∘ p x) z‖ = 2 / (1 - ‖z‖^2) := by
  have b : 0 < 1 - ‖z‖ ^ 2 := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _)
    (show ‖z‖ < 1 by simpa using hz) (by decide : (2:ℕ) ≠ 0))
  have u : gap z = ((1-‖z‖^2 : ℝ) : ℂ) := by
    rw [gap,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_sub,Complex.ofReal_one]
  have n := norm_ne_zero_iff.mpr (at_origin e c a (p x z)).2
  rw [Real.sqrt_sq (by positivity),speed_change e c a x z hz,transition,deriv_shift hz,
    norm_mul,norm_div,unit c x hz,u,Complex.norm_real,Real.norm_of_nonneg b.le]
  field_simp

#print axioms isometry
end
end Bolza.Geo.SharedDisk
