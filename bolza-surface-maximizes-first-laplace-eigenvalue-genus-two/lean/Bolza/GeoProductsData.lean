import GeoProductsMetric

/-! The coordinates u,y satisfy y² = u⁵ − u away from a null set.
A common scalar normalizes the two holomorphic one-forms. Their squared
coefficients use the metric weight 1/ρ, as do quadratic differentials. -/
namespace Bolza.GeoProducts
open MeasureTheory PeriodSym.Curve
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1100000

variable {X H U : Type} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  {M : H →ₗ[ℝ] U →ₗ[ℝ] U} {η : Fin 2 → U}

structure Data (μ : Measure X) (M : H →ₗ[ℝ] U →ₗ[ℝ] U) (η : Fin 2 → U)
    extends Coeffs μ M where
  area : μ.real Set.univ = 4*Real.pi
  Q : Type
  [qg : NormedAddCommGroup Q]
  [qs : InnerProductSpace ℂ Q]
  base : Model μ Q
  form : H ≃ₗ[ℝ] Q
  harmonic : ∀ h, ∀ᵐ x ∂μ, bel h x = conj (base.value (form h) x)
  y : X → ℂ
  equation : ∀ᵐ x ∂μ, y x ^ 2 = P (base.u x)
  scale : ℂ
  monic : ∀ i : Fin 2, ∀ᵐ x ∂μ,
    one (η i) x = base.u x ^ i.val * scale / y x / Real.sqrt (base.ρ x)

namespace Data
attribute [local instance] Data.qg Data.qs
variable (a : Data μ M η)

def chart := a.base.chart (a.scale^2)

theorem form_norm (h : H) : ‖a.form h‖ = ‖h‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← a.base.norm,← a.hnorm]
  apply integral_congr_ae
  filter_upwards [a.harmonic h] with x hx
  rw [hx,Complex.norm_conj]

def Product (i j : Fin 2) (q : a.Q) : Prop :=
  ∀ᵐ x ∂μ, a.base.value q x = a.one (η i) x * a.one (η j) x

private theorem monic_product (i j : Fin 2) (q : a.Q)
    (e : ∀ z, P z ≠ 0 → a.base.c.eval z q = z^(i.val+j.val)*(a.scale^2/P z)) :
    a.Product i j q := by
  filter_upwards [a.monic i,a.monic j,a.equation,a.base.regular,a.base.positive]
    with x hi hj hy h p
  have hsqrt : (Real.sqrt (a.base.ρ x) : ℂ)^2 = a.base.ρ x := by
    exact_mod_cast Real.sq_sqrt p.le
  rw [Model.value,e _ h,hi,hj,div_mul_div_comm,← sq,div_mul_div_comm,← sq,hy]
  rw [show (a.base.ρ x:ℂ) = (Real.sqrt (a.base.ρ x) : ℂ)^2 from hsqrt.symm,pow_add]
  ring

theorem first : a.Product 0 0 a.chart.x := by
  apply a.monic_product
  intro z h
  exact (a.chart.ex z h).trans (by simp [chart,Model.chart])

theorem cross : a.Product 0 1 a.chart.y := by
  apply a.monic_product
  intro z h
  exact (a.chart.ey z h).trans (by simp [chart,Model.chart])

theorem last : a.Product 1 1 a.chart.z := by
  apply a.monic_product
  intro z h
  exact (a.chart.ez z h).trans (by norm_num [chart,Model.chart])

namespace Product
variable {a : Data μ M η} {i j : Fin 2} {q : a.Q} (p : a.Product i j q)
include p

theorem density : (fun x => ‖a.base.value q x‖^2) =ᵐ[μ]
    (fun x => ‖a.one (η i) x‖^2 * ‖a.one (η j) x‖^2) := by
  filter_upwards [p] with x hx
  rw [hx,norm_mul,mul_pow]

theorem mass : (∫ x, ‖a.one (η i) x‖^2 * ‖a.one (η j) x‖^2 ∂μ) = ‖q‖^2 :=
  (integral_congr_ae p.density.symm).trans (a.base.norm q)

theorem integrable : Integrable (fun x => ‖a.one (η i) x‖^2 * ‖a.one (η j) x‖^2) μ :=
  (a.base.integrable q).congr p.density

theorem pair (h : H) : ⟪M h (η j), η i⟫_ℂ = ⟪a.form h,q⟫_ℂ := by
  rw [a.toCoeffs.pair,a.base.metric]
  apply integral_congr_ae
  filter_upwards [p,a.harmonic h] with x hx he
  change _ = conj (a.base.value (a.form h) x) * a.base.value q x
  rw [hx,he]

end Product
#print axioms first
#print axioms Product.pair
end Data
end
end Bolza.GeoProducts
