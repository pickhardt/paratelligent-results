import RealAreaBorel
import RealAreaLift
import RealQuadraticMeasure

/-! The hyperbolic area and the lengths of the monic differentials
refer to the same compact central fiber. The chosen unit frame can
change at the branch points, but the pointwise norms are continuous.
Compactness therefore supplies the bounds used for products. -/
namespace Bolza.Geo
open MeasureTheory PeriodSym.Curve GeoProducts
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 1300000

structure Density (ρ : Point → ℝ) : Prop where
  meas : Measurable ρ
  positive : ∀ p, 0 < ρ p
  area : (SheetArea.measure ρ).real Set.univ = 4*Real.pi
  continuous_norm : ∀ i : Fin 2,
    Continuous (fun p : Quintic.base.Curve => ‖rawOmega ρ i (Quintic.basePoint p)‖)
  map : ∀ g : Point ≃ Point, Biholomorphic g →
    Measure.map g (SheetArea.measure ρ) = SheetArea.measure ρ
  length : ∀ g : Point ≃ Point, Biholomorphic g → ∀ f : ℂ → ℂ, Covers g f →
    ∀ᵐ x ∂SheetArea.measure ρ, ρ x = ‖deriv f (abscissa x)‖^2 * ρ (g x)

namespace Density
variable {ρ : Point → ℝ} (d : Density ρ)
include d

theorem bounded (i : Fin 2) : ∃ C : ℝ, ∀ p, ‖rawOmega ρ i p‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_range (d.continuous_norm i)).bddAbove
  refine ⟨C, fun p => hC ?_⟩
  exact ⟨Quintic.basePoint.symm p, by simp⟩

theorem product : ProductMetric ρ := ⟨d.meas,d.positive,d.area,d.bounded⟩

theorem invariance : MetricInvariance (SheetArea.measure ρ) ρ :=
  SheetArea.metric d.area d.map d.length

theorem sheets : SheetArea (SheetArea.measure ρ) (Equiv.refl Point) ρ :=
  SheetArea.canonical ρ d.meas d.positive

theorem finite : IsFiniteMeasure (SheetArea.measure ρ) := d.invariance.finite

#print axioms product
#print axioms invariance
#print axioms sheets
#print axioms finite
end Density
end
end Bolza.Geo
