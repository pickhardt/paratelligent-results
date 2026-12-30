import GeoProductsCoeffs

namespace Bolza.GeoProducts.Coeffs
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
variable {X H U : Type} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  {M : H →ₗ[ℝ] U →ₗ[ℝ] U} (a : Coeffs μ M)

theorem eq_of_ae (u v : U) (p : ∀ᵐ x ∂μ, a.one u x = a.one v x) : u = v := by
  apply ext_inner_left ℂ
  intro w
  rw [a.metric,a.metric]
  apply integral_congr_ae
  filter_upwards [p] with x hx
  rw [hx]

#print axioms eq_of_ae
end
end Bolza.GeoProducts.Coeffs
