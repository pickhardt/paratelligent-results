import HSelected
import HFour

/-! # Comparison with a four-index input in the selected models -/

namespace Bolza.Geo
open PeriodSym.Curve PC Quasi Quasi.Surface MeasureTheory Metric
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] SheetArea.pointSpace Crossing.Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 780000
set_option maxRecDepth 32000

variable {ρ : Point → ℝ} {m : HyperbolicData ρ} {D : ChosenDisks}

def ChosenPeriods.FourPointData (l : ChosenPeriods m D) :=
  ∀ x (h : 3.838886 ≤ gapOf (familyOn D) x),
    Crossing.FourPoint (l.geometry.curve x h).pair (familyOn D x).gap

def ChosenPeriods.contract (l : ChosenPeriods m D) (four : l.FourPointData) : l.CrossingData :=
  fun x h => (four x h).contractions

namespace AtlasLaws
variable (a : AtlasLaws m D) (s : CenterInputs ((familyOn D) Quintic.base.moduli)) (l : ChosenPeriods m D)
    (four : l.FourPointData)
include a s l four

theorem quantitative_of_four_point (x : Moduli) (high : 3.838886 ≤ gapOf (familyOn D) x) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 0.032845 ∧ Deformed m.density x r ∧
      (r = 0 → x = Quintic.base.moduli) ∧
      gapOf (familyOn D) x - gapOf (familyOn D) Quintic.base.moduli ≤ -0.0648*r^2 :=
  a.quantitative s l (l.contract four) x high

theorem near_of_four_point (x : Moduli) {ε : ℝ} (budget : ε ≤ 0.00000079484)
    (close : gapOf (familyOn D) Quintic.base.moduli - gapOf (familyOn D) x ≤ ε) :
    ∃ r : ℝ, Deformed m.density x r ∧ 0 ≤ r ∧ r < 0.032845 ∧
      r ≤ Real.sqrt (ε/0.0648) ∧ (r = 0 ↔ x = Quintic.base.moduli) :=
  a.near s l (l.contract four) x budget close

theorem maximizer_of_four_point (x : Moduli) :
    gapOf (familyOn D) x ≤ gapOf (familyOn D) Quintic.base.moduli ∧
    (gapOf (familyOn D) x = gapOf (familyOn D) Quintic.base.moduli ↔ x = Quintic.base.moduli) :=
  a.maximizer s l (l.contract four) x

#print axioms maximizer_of_four_point
#print axioms quantitative_of_four_point
#print axioms near_of_four_point
end AtlasLaws
end
end Bolza.Geo
