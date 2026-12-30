import HChosenPeriods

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

namespace AtlasLaws
variable (a : AtlasLaws m D) (s : CenterInputs ((familyOn D) Quintic.base.moduli)) (l : ChosenPeriods m D)
    (cross : l.CrossingData)
include a s l cross

theorem quantitative (x : Moduli) (high : 3.838886 ≤ gapOf (familyOn D) x) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 0.032845 ∧ Deformed m.density x r ∧
      (r = 0 → x = Quintic.base.moduli) ∧
      gapOf (familyOn D) x - gapOf (familyOn D) Quintic.base.moduli ≤ -0.0648*r^2 :=
  a.atlases.octagon_quantitative s (l.geometry.fromBlocks cross) x high

theorem near (x : Moduli) {ε : ℝ} (budget : ε ≤ 0.00000079484)
    (close : gapOf (familyOn D) Quintic.base.moduli - gapOf (familyOn D) x ≤ ε) :
    ∃ r : ℝ, Deformed m.density x r ∧ 0 ≤ r ∧ r < 0.032845 ∧
      r ≤ Real.sqrt (ε/0.0648) ∧ (r = 0 ↔ x = Quintic.base.moduli) :=
  a.atlases.octagon_near s (l.geometry.fromBlocks cross) x budget close

theorem maximizer (x : Moduli) :
    gapOf (familyOn D) x ≤ gapOf (familyOn D) Quintic.base.moduli ∧
    (gapOf (familyOn D) x = gapOf (familyOn D) Quintic.base.moduli ↔ x = Quintic.base.moduli) :=
  a.atlases.octagon_maximizer_of_blocks s l.geometry cross x

#print axioms maximizer
#print axioms quantitative
#print axioms near
end AtlasLaws
end
end Bolza.Geo
