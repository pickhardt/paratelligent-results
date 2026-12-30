import GAreaLaws
import JEuclidean
import GChartInverse

/-! # The local inverse in unscaled disk coordinates -/
namespace Bolza.Quasi.Surface.Curv
open Filter Topology Metric Poincare Poincare.Center ChartNorm Complex
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3300000
set_option maxRecDepth 18000
variable {X : Type} {p r : X → ℂ → X} (a : SmoothCharts p r)

def back (x : X) (w : ℂ) := a.backward x (2*w) / 2

theorem back_zero (x : X) : back a x 0 = 0 := by simp [back,a.center]

theorem back_smooth (x : X) : ContDiffAt ℝ 2 (back a x) 0 := by
  have e : ContDiffAt ℝ 2 (a.backward x) (2 * 0) := by rw [mul_zero]; exact a.smooth x
  exact (e.comp 0 (f:=fun w : ℂ => 2*w) (contDiffAt_const.mul contDiffAt_id)).div_const 2

theorem back_tendsto (x : X) : Tendsto (back a x) (𝓝 0) (𝓝 0) := by
  simpa only [back_zero] using (back_smooth a x).continuousAt.tendsto

theorem back_pull (x : X) : ∀ᶠ w in 𝓝 (0:ℂ), p x (back a x w) = r x w := by
  have t : Tendsto (fun z : ℂ => 2*z) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun z : ℂ => 2*z) by fun_prop).tendsto 0
  filter_upwards [t.eventually (a.pull x)] with w h
  change p x (back a x w) = r x (2*w/2) at h
  rwa [mul_div_cancel_left₀ _ (by norm_num : (2:ℂ) ≠ 0)] at h

variable [TopologicalSpace X] (d : Tube.Centered r)
include d in
theorem disk_right (x : X) : a.disk x ∘ back a x =ᶠ[𝓝 0] id := by
  obtain ⟨v,hv,h⟩ := d.op x
  have n := v.open_source.mem_nhds hv
  have f : Tendsto (a.disk x) (𝓝 0) (𝓝 0) := by
    simpa only [a.disk_zero] using (a.disk_smooth x).continuousAt.tendsto
  have t := back_tendsto a x
  filter_upwards [n,(f.comp t).eventually n,back_pull a x,t.eventually (a.disk_push x)]
    with w hw hn h₁ h₂
  apply v.injOn hn hw
  rw [h]
  exact h₂.trans h₁

#print axioms disk_right
end
end Bolza.Quasi.Surface.Curv
