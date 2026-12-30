import KDeformation
import KCenter
import IChosenData

/-! # The variational input for each surface above the cutoff -/
namespace Bolza.Geo
open Quasi Quasi.Surface Poincare.Center Filter Topology MeasureTheory
open PeriodSym.Curve PC
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] SheetArea.pointSpace Crossing.Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 42000

namespace SharedMetric
variable {D : ChosenDisks} {ρ : Point → ℝ} (a : SharedMetric D ρ)
    (s : CentralSpectral (sharedBase D))

def comparison (l : ChosenPeriods (a.data s) D) (four : l.FourPointData)
    (ordinary : ∀ x, 3.838886 ≤ gapOf (familyOn D) x → Crossing.AlgebraicDisks (familyOn D x)) :
    HighComparison (a.data s) (familyOn D) (a.data s).density.product.Q where
  center := a.trials s
  period := (l.geometry.fromBlocks (l.contract four)).localization
  frames := a.frames s
  calculus x := calculus_of_charts ((familyOn D) x).centered ((familyOn D) x).charts
  identify := by
    intro x high P φ same v small real
    exact MarkedDisk.identify (B:=sharedBase D) (T:=familyOn D x) (centralId D) a.base_forward
      φ (ordinary x high) same (a.data s) (a.frames s) (fun _ => rfl) v small real

#print axioms comparison
end SharedMetric
end
end Bolza.Geo
