import DCircle
import Mathlib.Topology.Homotopy.Path

/-! A three-piece test for a metric systolic lower bound. -/
namespace Klein.Hexagonal.KleinMap
open Set Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

abbrev Phase := AddCircle (1 : ℝ)

structure Strand (Y : Type) [MetricSpace Y] where
  run : unitInterval → Y
  cont : Continuous run
  cost : ℝ
  nonneg : 0 ≤ cost
  short : ∀ t u, dist (run t) (run u) ≤ cost * dist t u

variable {Y : Type} [MetricSpace Y]

def Lifts (F : Y → Phase) (a : Strand Y) (u : unitInterval → ℝ) : Prop :=
  Continuous u ∧ ∀ t, F (a.run t) = (u t : Phase)

def changeOf (u : unitInterval → ℝ) := u 1 - u 0

def WindingBound (Y : Type) [MetricSpace Y] (L : ℝ) : Prop :=
  ∀ (a b c : Strand Y), a.run 1 = b.run 0 → b.run 1 = c.run 0 → c.run 1 = a.run 0 →
    ∀ (F : Y → Phase), Continuous F → ∀ u v w, Lifts F a u → Lifts F b v → Lifts F c w →
      changeOf u + changeOf v + changeOf w = 1 → L ≤ a.cost + b.cost + c.cost

end
end Klein.Hexagonal.KleinMap
