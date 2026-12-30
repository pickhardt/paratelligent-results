import AAnnulus
import CMAtlas

/-! A local inverse at the reference marking suffices. Its derivative
gives the inverse of the linear map in the degree calculation. -/
namespace Klein.Hexagonal
open Pants Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The two local coordinate systems may have arbitrary extensions outside
their natural neighborhoods. No injectivity on the full ball is required. -/
structure LocalCoordinates (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  P : E → Marking
  center : P 0 = reference
  Q : (Fin 12 → ℝ) → E
  smooth : ∀ h : E, ‖h‖ ≤ 0.14 → DifferentiableAt ℝ (fun v => (P v).val) h
  inverse : DifferentiableAt ℝ Q (P 0).val
  left : (Q ∘ (fun v => (P v).val)) =ᶠ[𝓝 0] id
  right : ((fun v => (P v).val) ∘ Q) =ᶠ[𝓝 (P 0).val] id

namespace LocalCoordinates
variable (a : LocalCoordinates E)

def F (v : E) := (a.P v).val

theorem at_zero : DifferentiableAt ℝ a.F 0 := a.smooth 0 (by norm_num)

def linear : E ≃L[ℝ] (Fin 12 → ℝ) := by
  have q : a.Q (a.F 0) = 0 := a.left.eq_of_nhds
  have d : DifferentiableAt ℝ a.Q (a.F 0) := a.inverse
  refine ContinuousLinearEquiv.equivOfInverse' (fderiv ℝ a.F 0) (fderiv ℝ a.Q (a.F 0)) ?_ ?_
  · have h : HasFDerivAt a.F (fderiv ℝ a.F 0) (a.Q (a.F 0)) := by
      rw [q]
      exact a.at_zero.hasFDerivAt
    exact ((h.comp (a.F 0) d.hasFDerivAt).congr_of_eventuallyEq a.right.symm).unique
      (hasFDerivAt_id _)
  · exact ((d.hasFDerivAt.comp 0 a.at_zero.hasFDerivAt).congr_of_eventuallyEq a.left.symm).unique
      (hasFDerivAt_id _)

def chart (data : ∀ h : E, 0.065 ≤ ‖h‖ → ‖h‖ ≤ 0.14 →
    Nonempty (Core.Cylinder.Deformation ‖h‖ (8 * scale) (a.P h).val)) : Chart E where
  P := a.P
  center := a.center
  J := a.linear
  continuous := by
    intro h hh
    rw [Metric.mem_closedBall, dist_zero_right] at hh
    exact (a.smooth h hh).continuousAt.continuousWithinAt
  derivative := a.at_zero.hasFDerivAt
  outer h lo hi := (data h lo hi).map Core.Cylinder.Deformation.annulus

#print axioms linear
#print axioms chart
end LocalCoordinates
end
end Klein.Hexagonal
