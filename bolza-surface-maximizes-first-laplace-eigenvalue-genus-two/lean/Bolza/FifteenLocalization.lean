import FifteenQuintic
import FifteenRadial

/-! # Spectral localization on the compactified quintic

The input contains local radial coordinate formulas, but no bounds
on variance, on the odd brackets, or on the spherical density.
The theorem constructs the earlier projective input and its two
Bombieri estimates using the spectral expansion of the given curve.
-/
namespace Bolza.Crossing
open ChartTensor MeasureTheory
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 14000

structure LocalData (X : Geo.Moduli) (d : ℝ) extends Surface X d where
  radial : ∀ x, RadialData P x

namespace LocalData
variable {X : Geo.Moduli} {d : ℝ} (a : LocalData X d)

theorem sharp (high : 3.838886 ≤ d) :
    (∫ x, (a.P.U x-2)^2 ∂a.ν) < 0.005526739 ∧
    (a.P.third/0.102803)^2 + (a.P.fifth/7.809937)^2 < 1 ∧
    ∀ x, 1.60746 < a.P.U x ∧ (a.radial x).b < 8.71455 ∧ a.P.rho x < 2.71066 := by
  obtain ⟨v,b⟩ := a.toSurface.caps high
  letI := a.prob
  exact ⟨v,b,fun x => (a.radial x).tests.sharp a.toSurface.mean
    ((a.expansion.ordered.variance_cap high).trans (by norm_num))⟩

theorem projective_exists (high : 3.838886 ≤ d) :
    Nonempty (Projective X a.P.third a.P.fifth (6*a.P.H 0-4)) := by
  apply a.toSurface.projective
  intro x
  obtain ⟨u,_,v⟩ := (a.sharp high).2.2 x
  exact ⟨lt_trans (by norm_num) u, le_trans v.le (by norm_num)⟩

def chart (high : 3.838886 ≤ d) := Classical.choice (a.projective_exists high)

theorem factors (high : 3.838886 ≤ d) :
    (a.chart high).m.R3 ≤ 0.714*a.P.third ∧ (a.chart high).m.R5 ≤ 0.535*a.P.fifth :=
  (a.chart high).m.factors ((a.expansion.ordered.variance_cap high).trans (by norm_num))

#print axioms sharp
#print axioms projective_exists
#print axioms chart
#print axioms factors
end LocalData
end
end Bolza.Crossing
