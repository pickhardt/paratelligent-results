import DiskDensity
import DiskInvariant
import DiskLength

/-! The disk data supply the metric record, the holomorphic frames,
and all of the local lifting data used to prove smoothness. -/
namespace Bolza.Geo.HyperbolicData
open PeriodSym.Curve DiskCharts Metric Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
variable {ρ : Point → ℝ} (m : HyperbolicData ρ)

include m in
theorem density : Density ρ :=
  Density.of_norm ρ m.positive m.total m.continuous_norm m.map m.length

theorem lifts : m.disks.Lifts := by
  intro g
  let x := g.point g.t
  obtain ⟨z,hz,e,h⟩ := germ_lift (m.charts x 0 (by simp)) (m.regular x) g (m.center x)
  refine ⟨z,hz,e,?_⟩
  have k : z g.t ∈ ball (0:ℂ) 1 := by simp [e]
  filter_upwards [h,hz.continuousAt.eventually (isOpen_ball.mem_nhds k)] with t ht hu
  exact (m.interior x hu).trans ht

include m in
theorem smooth : FrameMetric ρ := m.lifts.metric m.density

#print axioms density
#print axioms lifts
#print axioms smooth
end
end Bolza.Geo.HyperbolicData
