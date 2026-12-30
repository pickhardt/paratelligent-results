import PeriodDisk
import PeriodHodge

/-! The density of M h u is the density of u multiplied by |μ|².
Around each point only the restriction of the global L² mass to the
embedded disk enters the comparison. -/
namespace Bolza.PeriodDisk
open MeasureTheory Metric
noncomputable section
set_option maxHeartbeats 1300000

variable {H U V : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]

structure Atlas (M : H →ₗ[ℝ] U →ₗ[ℝ] V) where
  X : Type
  [meas : MeasurableSpace X]
  μ : Measure X
  coeff : H → X → ℂ → ℂ
  hol : ∀ h x, DifferentiableOn ℂ (coeff h x) (ball 0 1)
  restriction : ∀ h x, mass (coeff h x) ≤ ‖h‖^2
  density : U → X → ℝ
  nonneg : ∀ u x, 0 ≤ density u x
  integrable : ∀ u, Integrable (density u) μ
  norm : ∀ u, ∫ x, density u x ∂μ = ‖u‖^2
  product : ∀ h u, ‖M h u‖^2 = ∫ x, ‖coeff h x 0‖^2 * density u x ∂μ

namespace Atlas
variable {M : H →ₗ[ℝ] U →ₗ[ℝ] V} (D : Atlas M)

theorem mult (ri : ∀ h x, IntervalIntegrable (radial (D.coeff h x)) volume 0 0.41)
    (h : H) (u : U) :
    4*3.1415*(0.41-0.41^2+0.41^3/3)*‖M h u‖^2 ≤ ‖h‖^2 * ‖u‖^2 := by
  letI := D.meas
  let k : ℝ := 4*3.1415*(0.41-0.41^2+0.41^3/3)
  have hk : 0 ≤ k := by norm_num [k]
  rw [D.product,← D.norm u,← integral_const_mul,← integral_const_mul]
  refine integral_mono_of_nonneg ?_ ((D.integrable u).const_mul _) ?_
  · exact Filter.Eventually.of_forall fun x => mul_nonneg hk
      (mul_nonneg (sq_nonneg _) (D.nonneg u x))
  · apply Filter.Eventually.of_forall
    intro x
    simp only [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((estimate _ (D.hol h x) (ri h x)).trans (D.restriction h x)) (D.nonneg u x)

#print axioms mult
end Atlas
end
end Bolza.PeriodDisk
