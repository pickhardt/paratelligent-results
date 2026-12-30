import RealQuadratic
import RealL2

/-! The ordinary hyperbolic area normalization and invariance under
biholomorphisms are the only global metric inputs in this step.
The disk action, tangent coefficients and quadratic pairings now use
the same frame and the same area measure. -/
namespace Bolza.Geo
open MeasureTheory PeriodSym.Curve GeoProducts
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

structure MetricInvariance [MeasurableSpace Point] (μ : Measure Point) (ρ : Point → ℝ) : Prop where
  area : μ.real Set.univ = 4*Real.pi
  invariant : ∀ g : Point ≃ Point, Biholomorphic g → ∃ t : Point ≃ᵐ Point,
    (∀ x, t x = g x) ∧ MeasurePreserving t μ μ ∧
    ∀ f : ℂ → ℂ, Covers g f → ∀ᵐ x ∂μ,
      ρ x = ‖deriv f (abscissa x)‖^2 * ρ (t x)

variable [MeasurableSpace Point] {μ : Measure Point} {ρ : Point → ℝ}

theorem MetricInvariance.finite (b : MetricInvariance μ ρ) : IsFiniteMeasure μ := by
  constructor
  apply lt_top_iff_ne_top.mpr
  intro h
  have t := b.area
  rw [measureReal_def,h,ENNReal.toReal_top] at t
  exact (by positivity : (0:ℝ) < 4*Real.pi).ne t

namespace Quadratic
variable {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    (a : Quadratic μ ρ Q) (d : PeriodDisk.Model μ a.bel)
    (b : MetricInvariance μ ρ) (η : Fin 2 → RealL2.U μ)
    (hη : ∀ i : Fin 2, ∀ᵐ t ∂μ, η i t =
      abscissa t ^ i.val * (Geo.κ * PC.Fixed.scale)⁻¹ / ordinate t / Real.sqrt (ρ t))

def metric : MetricBundle μ (RealL2.M a.bel d a.hnorm a.measurable) η := by
  letI := d.nonatomic
  exact {
    toCoeffs := RealL2.coeffs a.bel d a.hnorm a.measurable
    disk := d
    area := b.area
    mark := Equiv.refl Point
    ρ := ρ
    positive := Filter.Eventually.of_forall a.positive
    invariant := b.invariant
    Q := Q
    rr := a.rr
    quadratic := a.quadratic
    form := a.form
    harmonic := a.harmonic
    monic := hη
  }

theorem metric_coeffs : (a.metric d b η hη).toCoeffs =
    RealL2.coeffs a.bel d a.hnorm a.measurable := rfl

theorem metric_bel : (a.metric d b η hη).bel = a.bel := rfl

#print axioms metric
end Quadratic
end
end Bolza.Geo
