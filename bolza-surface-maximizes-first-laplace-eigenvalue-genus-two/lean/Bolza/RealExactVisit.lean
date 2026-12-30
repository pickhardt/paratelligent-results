import RealDerivativePair

/-! The point and unit-frame velocity of an affine cycle. -/
namespace Bolza.Geo
open PeriodSym.Curve GeoProducts PC Quintic
noncomputable section

def visit (v : Cycle) (t : ℝ) : Point := basePoint (base.aff (v.x t,v.y t))

def speed (ρ : Point → ℝ) (v : Cycle) (t : ℝ) : ℂ :=
  (Real.sqrt (ρ (visit v t)) : ℂ) * deriv v.x t

variable (v : Cycle)

theorem visit_closed : visit v 1 = visit v 0 := by
  rw [visit,visit,v.closedX,v.closedY]

theorem visit_x (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : abscissa (visit v t) = v.x t := by
  rw [visit,basePoint_aff _ (v.equation t ht)]
  rfl

theorem visit_y (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : ordinate (visit v t) = v.y t := by
  rw [visit,basePoint_aff _ (v.equation t ht)]
  rfl

theorem visit_regular (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    P (abscissa (visit v t)) ≠ 0 := by
  rw [visit_x v t ht,P,← v.equation t ht]
  exact pow_ne_zero _ (v.y_ne t ht)

#print axioms visit_regular
end
end Bolza.Geo
