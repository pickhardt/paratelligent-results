import IGreenCanonical
import IGreenCentral
import NextMetric

/-! # The shared metric supplies all central geometric laws

The area formula uses the sheet calculation. The systole follows
from the marked side pairing on the spectral model.
-/
namespace Bolza.Geo
open MeasureTheory PeriodSym.Curve GeoProducts Quintic Metric DiskCharts Crossing
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] SheetArea.pointSpace Crossing.Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 680000
set_option maxRecDepth 26000

namespace CommonMetric
open Crossing.OctagonCentral
/-- Transport the metric using just its displacement estimate. -/
def ofLengths {B : Uniformized Quintic.base.moduli} {ρ : Point → ℝ}
    (m : CommonMetric B ρ) (h : PeriodDisk.BolzaSystole B.cover) : HyperbolicData ρ where
  positive := m.positive
  total := m.total
  cover := pulled B m.e
  center := pulled_center m.e
  velocity := m.velocity
  charts := m.charts
  isometry := m.isometry
  area x s hs hb hi := (m.measure _).trans (pulled_area m.e x s hs hb hi)
  rotations := m.rotations
  systole := by
    unfold PeriodDisk.BolzaSystole
    rw [pulled_displacements]
    exact h
end CommonMetric

namespace SharedMetric
variable {D : ChosenDisks} {ρ : Point → ℝ} (m : SharedMetric D ρ)

def common : CommonMetric (sharedBase D) ρ where
  positive := m.positive
  e := (SharedDisk.pointEquiv chosen_base).symm
  measure := SharedDisk.area (B:=sharedBase D) chosen_base m.velocity
    (fun x => m.charts x 0 (mem_ball_self one_pos)) m.scale
  velocity := m.velocity
  charts := m.charts
  isometry := m.isometry
  rotations := disk_rotations (sharedBase D).centered
    (SharedDisk.pointEquiv chosen_base).symm (velocity:=m.velocity) m.charts

variable (s : CentralSpectral (sharedBase D))

def data : HyperbolicData ρ :=
  m.common.ofLengths ((Quasi.Mirrors.Oct.presentation_iff.mp s.sides).lengths (sharedBase D).centered)

private theorem labels {Y : Quintic} (e : Y = Quintic.base) (x : Y.Curve) :
    basePoint (chosenIdentification e x) = SharedDisk.pointEquiv e x := by
  subst Y
  rfl

theorem coverOfLengths (h : PeriodDisk.BolzaSystole (sharedBase D).cover)
    (x : (sharedBase D).Y.Curve) (z : ℂ) (hz : z ∈ ball (0:ℂ) diskRadius) :
    basePoint (centralId D ((sharedBase D).cover x z)) =
      (m.common.ofLengths h).disks.cover (basePoint (centralId D x)) z := by
  have u : z ∈ ball (0:ℂ) 1 := Quasi.QCenter.small_ball (ball_subset_closedBall hz)
  change _ = (m.common.ofLengths h).extend _ _
  rw [(m.common.ofLengths h).interior _ u,centralId,labels,labels]
  change _ = SharedDisk.named (sharedBase D) chosen_base (SharedDisk.pointEquiv chosen_base x) z
  exact congrFun (SharedDisk.origin (B:=sharedBase D) chosen_base x).symm z

theorem cover (x : (sharedBase D).Y.Curve) (z : ℂ) (hz : z ∈ ball (0:ℂ) diskRadius) :
    basePoint (centralId D ((sharedBase D).cover x z)) =
      (m.data s).disks.cover (basePoint (centralId D x)) z :=
  m.coverOfLengths ((Quasi.Mirrors.Oct.presentation_iff.mp s.sides).lengths (sharedBase D).centered)
    x z hz

#print axioms common
#print axioms data
#print axioms cover
end SharedMetric
end
end Bolza.Geo
