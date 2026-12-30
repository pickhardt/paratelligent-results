import IChartAutomorphism
import IGreenOrigin
import IGreenIsometry
import HChosen
import DiskTotal

/-! # One common cover for the metric, spectral and period calculations

The identification with the fixed quintic is the equality of the
selected central equation with the original equation. The period cover
is the relabeling of the spectral cover by this identification. The regular
centered derivative determines the density.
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

abbrev sharedBase (D : ChosenDisks) := familyOn D Quintic.base.moduli

def sharedCover (D : ChosenDisks) := SharedDisk.named (sharedBase D) chosen_base

structure SharedMetric (D : ChosenDisks) (ρ : Point → ℝ) where
  velocity : Point → ℂ → ℂ
  charts : ∀ x z, z ∈ ball (0:ℂ) 1 →
    Front (sharedCover D x) (velocity x) z ∨ Back (sharedCover D x) (velocity x) z
  isometry : ∀ x z, z ∈ ball (0:ℂ) 1 →
    Real.sqrt (ρ (sharedCover D x z)) * ‖velocity x z‖ = 2 / (1 - ‖z‖^2)

namespace SharedMetric
variable {D : ChosenDisks} {ρ : Point → ℝ} (m : SharedMetric D ρ)

theorem scale (x : Point) : Real.sqrt (ρ x) * ‖m.velocity x 0‖ = 2 := by
  have h := m.isometry x 0 (mem_ball_self one_pos)
  simpa [sharedCover,SharedDisk.center] using h

include m in
theorem positive (x : Point) : 0 < ρ x := by
  apply Real.sqrt_pos.mp
  by_contra! a
  nlinarith [m.scale x,mul_nonpos_of_nonpos_of_nonneg a (norm_nonneg (m.velocity x 0))]

include m in
theorem forward : Forward (sharedBase D).Y (sharedBase D).cover :=
  SharedDisk.regular (B:=sharedBase D) chosen_base m.velocity
    (fun x => m.charts x 0 (mem_ball_self one_pos))


end SharedMetric

def centralDensity (D : ChosenDisks) (x : Point) :=
  (2 / ‖SharedDisk.speed (sharedCover D x) 0‖)^2

def metricOfForward {D : ChosenDisks}
    (a : Forward (sharedBase D).Y (sharedBase D).cover) :
    SharedMetric D (centralDensity D) where
  velocity := fun x => SharedDisk.speed (sharedCover D x)
  charts x z hz := SharedDisk.charts chosen_base (sharedBase D).centered a
    ((SharedDisk.pointEquiv chosen_base).symm x) z hz
  isometry x z hz := by
    let B := sharedBase D
    let e : B.Y = Quintic.base := chosen_base
    let j := SharedDisk.pointEquiv e
    let y := j.symm x
    change Real.sqrt ((2 / ‖SharedDisk.speed (j ∘ B.cover (j.symm (j (B.cover y z)))) 0‖)^2) *
      ‖SharedDisk.speed (j ∘ B.cover y) z‖ = 2 / (1 - ‖z‖^2)
    rw [Equiv.symm_apply_apply]
    exact SharedDisk.isometry e B.centered a y z hz

#print axioms metricOfForward
end
end Bolza.Geo
