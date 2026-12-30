import GIntertwine
import GChartDerivative
import GMonicTransfer
import ContourMaps

/-! # Reading the derivative of the map found by period localization

The target projection to the x-coordinate is complex linear away from
the exceptional points. A change of that coordinate multiplies the
derivative by a common scalar. This scalar cancels from the Beltrami
equation. Only the first derivative is compared almost everywhere.
-/
namespace Bolza.Geo.MonicFrames
open MeasureTheory PeriodSym.Curve Quasi.Surface
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option Elab.async false
set_option maxHeartbeats 3300000
set_option maxRecDepth 21000

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] {p r : X → ℂ → X}
    {c : Tube.Centered p} {μ : Measure X} {ρ : Point → ℝ} {d : MonicDisks ρ}
    (k : MonicFrames c μ d) (a : ProductMetric ρ)
    {Y : Quintic} (φ : Quintic.base.Curve ≃ₜ Y.Curve)

def ReadsPush (D : SmoothCharts p r) : Prop :=
  ∀ᵐ x ∂μ, ∃ j : ℂ, ∀ z, D.jacobian x z =
    j * push ρ Y φ (k.point x) (k.w x * z)

theorem jacobian (D : SmoothCharts p r) (read : k.ReadsPush φ D)
    (h : a.Q) (small : ∀ x, ‖a.quadratic.bel h x‖ < 1)
    (real : Realizes ρ (a.quadratic.bel h) Y φ) {b : X → ℂ}
    (eq : b =ᵐ[μ] k.rotated a h) :
    ∀ᵐ x ∂μ, ∀ z, D.jacobian x z = D.linear x * (z + b x * star z) := by
  filter_upwards [read,eq,k.measure.quasiMeasurePreserving.ae real.2] with x readx hbx hd
  obtain ⟨j,rel⟩ := readx
  intro z
  rw [hbx]
  exact bel_factor_frame (D.jacobian x) (a.quadratic.bel h (k.point x)) j (k.w x)
    (push ρ Y φ (k.point x)) (small _) (k.unit x) rel hd z

#print axioms jacobian
end
end Bolza.Geo.MonicFrames
