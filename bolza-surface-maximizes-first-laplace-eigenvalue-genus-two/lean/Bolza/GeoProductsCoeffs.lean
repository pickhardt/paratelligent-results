import PeriodSymSurface
import PeriodHodgeSurface
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Coefficients are taken in a measurable unit cotangent frame, so the
ordinary surface measure works for all the integrals. We store a (0,1)
form by conjugating its coefficient into the (1,0) Hilbert space. -/
namespace Bolza.GeoProducts
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 800000
variable {X H U : Type} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U]

theorem l2 {u : U} {f : X → ℂ}
    (h : ⟪u,u⟫_ℂ = ∫ x, conj (f x) * f x ∂μ) :
    (∫ x, ‖f x‖^2 ∂μ) = ‖u‖^2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_pow]
  change _ = (RCLike.ofReal ‖u‖ : ℂ)^2
  rw [← inner_self_eq_norm_sq_to_K,h]
  apply integral_congr_ae
  filter_upwards with x
  rw [mul_comm,Complex.mul_conj,Complex.sq_norm]

omit [InnerProductSpace ℂ U] in
theorem square_integrable {u : U} {f : X → ℂ}
    (n : (∫ x, ‖f x‖^2 ∂μ) = ‖u‖^2) (z : u = 0 → ∀ᵐ x ∂μ, f x = 0) :
    Integrable (fun x => ‖f x‖^2) μ := by
  by_cases h : u = 0
  · apply (integrable_zero X ℝ μ).congr
    filter_upwards [z h] with x hx
    simp [hx]
  by_contra e
  rw [integral_undef e] at n
  exact h (norm_eq_zero.mp (sq_eq_zero_iff.mp n.symm))

structure Coeffs (μ : Measure X) (M : H →ₗ[ℝ] U →ₗ[ℝ] U) where
  one : U → X → ℂ
  bel : H → X → ℂ
  zero : ∀ᵐ x ∂μ, one 0 x = 0
  metric : ∀ u v, ⟪u,v⟫_ℂ = ∫ x, conj (one u x) * one v x ∂μ
  hnorm : ∀ h, (∫ x, ‖bel h x‖^2 ∂μ) = ‖h‖^2
  multiply : ∀ h u, ∀ᵐ x ∂μ, conj (one (M h u) x) = bel h x * one u x

namespace Coeffs
variable {M : H →ₗ[ℝ] U →ₗ[ℝ] U} (a : Coeffs μ M)

theorem norm (u : U) : (∫ x, ‖a.one u x‖^2 ∂μ) = ‖u‖^2 := l2 (a.metric u u)

theorem integrable (u : U) : Integrable (fun x => ‖a.one u x‖^2) μ :=
  square_integrable (a.norm u) (by rintro rfl; exact a.zero)

theorem product (h : H) (u : U) :
    ‖M h u‖^2 = ∫ x, ‖a.bel h x‖^2 * ‖a.one u x‖^2 ∂μ := by
  rw [← a.norm]
  apply integral_congr_ae
  filter_upwards [a.multiply h u] with x hx
  rw [← Complex.norm_conj (a.one (M h u) x),hx,norm_mul,mul_pow]

theorem pair (h : H) (u v : U) :
    ⟪M h v,u⟫_ℂ = ∫ x, a.bel h x * (a.one u x * a.one v x) ∂μ := by
  rw [a.metric]
  apply integral_congr_ae
  filter_upwards [a.multiply h v] with x hx
  rw [hx,mul_assoc,mul_comm (a.one v x)]

include a in
theorem commute (h : H) (u v : U) : ⟪M h v,u⟫_ℂ = ⟪M h u,v⟫_ℂ := by
  rw [a.pair,a.pair]
  simp only [mul_comm (a.one v _) (a.one u _)]

#print axioms product
#print axioms commute
end Coeffs
end
end Bolza.GeoProducts
