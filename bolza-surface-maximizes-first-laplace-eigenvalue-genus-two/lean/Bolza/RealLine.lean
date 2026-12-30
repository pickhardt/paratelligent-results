import RealLineModes
import RealExact

/-! The line integral of a differential with the prescribed decomposition
agrees with the period computed from its primitive and harmonic weights. -/
namespace Bolza.Geo
open PeriodSym.Curve GeoProducts PC MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000

theorem line_eq (ρ : Point → ℝ) (hp : ∀ p, 0 < ρ p) (v : Cycle)
    (α : TangentForm) (w : functions) (x y : Weights)
    (e : ∀ p, P (abscissa p) ≠ 0 → ∀ z, α p z = expandForm ρ w x y p z) :
    line ρ v α = linePeriod v w x y := by
  rw [line_decompose ρ hp v α w x y e,integral_add (exact_int ρ hp v w) (cycleModes_int v x y),
    exact_zero ρ hp v w,linePeriod,v.closedX,v.closedY,sub_self]
  rfl

#print axioms line_eq
end
end Bolza.Geo
