import IChartExchange
import HAlgebraic

/-! # The curve atlas determined by a uniformization

The uniformization supplies only the forward holomorphic coordinate
expressions and measurability in the base point. Its inverse charts,
the two types of branch parameters and the rotation germs of the
hyperelliptic involution are consequences.
-/
namespace Bolza.Crossing
open Filter Topology MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 18000

variable {X : Geo.Moduli} {M : Uniformized X}

/-- Construct every inverse chart and the full sheet exchange. -/
def AlgebraicDisks.charts (l : AlgebraicDisks M)
    (meas : ∀ᶠ z in 𝓝 (0:ℂ), Measurable (fun x => M.cover x z)) : CurveCharts M where
  meas := meas
  t := Forward.factor M.cover
  charts := Forward.regular M.centered l
  exchange := ⟨Forward.deck M.Y,Forward.opposite M.Y,Forward.rotation M.centered l⟩
  finite := Forward.finite M.centered l
  infinity := Forward.infinity M.centered l
  lifts := l

#print axioms AlgebraicDisks.charts
end
end Bolza.Crossing
