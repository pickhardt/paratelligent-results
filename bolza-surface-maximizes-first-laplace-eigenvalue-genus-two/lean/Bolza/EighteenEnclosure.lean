import EighteenHeat
import EighteenModesTiles
import IntegralBounds
import SeventeenCurve

/-! # The central interval from the diagonal trace and three mode families -/
namespace Bolza.Crossing
noncomputable section
open MeasureTheory
set_option maxHeartbeats 3600000
set_option maxRecDepth 15000

structure Central (B : Uniformized Geo.Quintic.base.moduli) where
  lengths : PeriodDisk.BolzaSystole B.cover
  lam : ℕ → ℝ
  ordered : Monotone lam
  first : lam 0 = B.gap
  diagonal : Thermal.DiskTrace B.ν B.cover lam
  modes : Quasi.Lens.Tiling lam

namespace Central
variable {B : Uniformized Geo.Quintic.base.moduli} (q : Central B)
theorem budget : Budget q.lam := by
  letI := B.prob
  exact q.diagonal.budget q.lengths B.centered.move B.centered.center B.charts

include q in
theorem enclosure : 3.838886 ≤ B.gap ∧ B.gap ≤ 3.838889 :=
  q.modes.enclosure q.budget q.first
    (fun i => q.first.symm.le.trans (q.ordered (Nat.zero_le i)))

#print axioms budget
#print axioms enclosure
end Central
end
end Bolza.Crossing
