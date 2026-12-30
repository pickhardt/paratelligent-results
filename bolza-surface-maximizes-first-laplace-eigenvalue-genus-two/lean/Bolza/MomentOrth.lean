import MomentBase
import NineteenActionLp

/-! # Orthogonality of the two correction gradients

One generator changes the sign of their real pointwise inner product.
Area preservation forces its integral to vanish, including for fields
given only almost everywhere. -/
namespace Bolza.Moment
open MeasureTheory Quasi.Mirrors
open scoped InnerProductSpace
variable {X : Type} [MeasurableSpace X] {μ : Measure X}

theorem orthogonal (a : Frame μ) (u v : Lp ℂ 2 μ)
    (h : ∀ᵐ z ∂μ, (u (a.g 1 z) * star (v (a.g 1 z))).re = -(u z * star (v z)).re)
    (x y : ℝ) : ‖x • u + y • v‖^2 = x^2 * ‖u‖^2 + y^2 * ‖v‖^2 := by
  have zero : ⟪u,v⟫_ℝ = 0 := by
    let f := fun z => (u z * star (v z)).re
    have e : (∫ z, f (a.g 1 z) ∂μ) = ∫ z, -f z ∂μ := integral_congr_ae h
    rw [(a.mp 1).integral_comp' f,integral_neg] at e
    rw [real_inner_comm,L2.inner_def]
    simp only [Complex.inner]
    change (∫ z, f z ∂μ) = 0
    linarith only [e]
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,zero,
    norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs]
  ring

#print axioms orthogonal
end Bolza.Moment
