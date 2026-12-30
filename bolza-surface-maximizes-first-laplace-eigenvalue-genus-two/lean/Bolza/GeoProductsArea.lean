import GeoProductsRegular
import GeoDiskModel

/-! The centered disk area formula suffices to discard the branch
fibers when computing the quadratic products. -/
namespace Bolza.PeriodDisk.Model
open MeasureTheory Metric
open PeriodSym.Curve GeoProducts
noncomputable section
set_option maxHeartbeats 500000

variable {X H : Type} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [NormedSpace ℝ H] {bel : H → X → ℂ} (m : Model μ bel)
include m

theorem nonatomic : NoAtoms μ := by
  constructor
  intro x
  have h : ({0} : Set ℂ) ⊆ ball 0 1 :=
    Set.singleton_subset_iff.mpr (mem_ball_self (by norm_num))
  have e := m.area x {0} (measurableSet_singleton _) h (Set.injOn_singleton _ _)
  simpa [m.center] using e

theorem regular (mark : X ≃ Point) :
    ∀ᵐ x ∂μ, P (abscissa (mark x)) ≠ 0 := by
  letI := m.nonatomic
  exact regular_full μ mark

#print axioms nonatomic
#print axioms regular
end
end Bolza.PeriodDisk.Model
