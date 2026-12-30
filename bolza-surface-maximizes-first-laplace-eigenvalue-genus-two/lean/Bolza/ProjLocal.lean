import NineteenCalculus
import ProjWirtinger

/-! # The local component in the centered frame -/
namespace Bolza.Quasi.Surface
open Filter Topology Metric Lens Tube
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000

variable {X : Type} {p : X → ℂ → X} {o : X} {z r : ℂ}

/-- A formula for the scalar germ determines its normalized gradient.
The recentering parameter is fixed before the scalar is chosen. -/
theorem centered_component (hz : z ∈ ball (0:ℂ) 1) (hr : ‖r‖ = 1)
    (recenter : ∀ w ∈ ball (0:ℂ) 1, p (p o z) (shift z r w) = p o w)
    {f : X → ℝ} {g : ℂ → ℝ}
    (u : ContDiffAt ℝ 2 (chart p f (p o z)) 0)
    (e : (fun w => f (p o w)) =ᶠ[𝓝 z] g) (n : ℝ) :
    n⁻¹ • star (grad p f (p o z)) =
      star r * ((((1-‖z‖^2 : ℝ) : ℂ) * Cert.wirtinger g z) / (n:ℂ)) := by
  have der : HasFDerivAt (chart p f (p o z))
      (innerSL ℝ (grad p f (p o z))) 0 := by
    have d := (u.differentiableAt (by norm_num)).hasFDerivAt
    rw [coord (fderiv ℝ (chart p f (p o z)) 0)] at d
    exact d
  have germ : g =ᶠ[𝓝 z] fun w => chart p f (p o z) (2 * shift z r w) := by
    filter_upwards [e, isOpen_ball.mem_nhds hz] with w hw hb
    rw [← hw,chart,scaled,mul_div_cancel_left₀ _ (by norm_num : (2:ℂ) ≠ 0),recenter w hb]
  rw [Cert.change_center der germ hz hr,Complex.real_smul,Complex.ofReal_inv,div_eq_mul_inv]
  ring

#print axioms centered_component
end
end Bolza.Quasi.Surface
