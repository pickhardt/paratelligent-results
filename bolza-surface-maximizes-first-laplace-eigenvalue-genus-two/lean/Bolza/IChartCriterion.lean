import IChartBorel
import IChartProjection

/-! # First-order input for every selected high-gap surface -/
namespace Bolza.Geo
open Crossing Filter Topology MeasureTheory
open scoped Bolza.Crossing
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

/-- At ordinary points only, the projected disk map has a complex
derivative at its center. There is no choice of branch in this condition. -/
def OrdinaryDisks (D : ChosenDisks) : Prop :=
  ∀ x, 3.838886 ≤ gapOf (familyOn D) x → OrdinaryProjection (chosen x) (D x).cover

variable {D : ChosenDisks} (l : OrdinaryDisks D)
include l in
theorem OrdinaryDisks.algebraic (x : Moduli) (h : 3.838886 ≤ gapOf (familyOn D) x) :
    AlgebraicDisks (familyOn D x) :=
  (l x h).forward (D x).centered

/-- Construct the inverse charts, sheet exchange, and both types of
ramification for every high-gap surface from ordinary derivatives. -/
def OrdinaryDisks.charts (meas : ∀ᶠ z in 𝓝 (0:ℂ),
    Measurable (fun x => (familyOn (borelDisks D) Quintic.base.moduli).cover x z))
    (x : Moduli) (h : 3.838886 ≤ gapOf (familyOn (borelDisks D)) x) :
    CurveCharts (familyOn (borelDisks D) x) :=
  borelCharts D meas l.algebraic x h

#print axioms OrdinaryDisks.charts
end
end Bolza.Geo
