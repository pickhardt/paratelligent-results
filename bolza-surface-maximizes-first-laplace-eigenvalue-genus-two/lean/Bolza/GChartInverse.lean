import GChartDerivative

/-! # The derivative of a marked chart is injective

The chart identities imply that the backward map is a local left
inverse. The chain rule therefore gives a left inverse on each tangent
space as well.
-/
namespace Bolza.Quasi.Surface.SmoothCharts
open Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000

variable {X : Type} [TopologicalSpace X] {p r : X → ℂ → X}
    (a : SmoothCharts p r) (c : Tube.Centered p)

include c in
theorem inverse_germ (x : X) :
    a.backward x ∘ a.forward x =ᶠ[𝓝 0] id := by
  obtain ⟨v,hv,h⟩ := c.op x
  have ft : Tendsto (a.forward x) (𝓝 0) (𝓝 0) := by
    simpa only [a.origin] using (a.derivative x).continuousAt.tendsto
  have bt : Tendsto (a.backward x) (𝓝 0) (𝓝 0) := by
    simpa only [a.center] using (a.smooth x).continuousAt.tendsto
  have localChart : ∀ᶠ z : ℂ in 𝓝 0, z / 2 ∈ v.source := by
    have shrink : Tendsto (fun z : ℂ => z / 2) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun z : ℂ => z / 2) by fun_prop).tendsto 0
    exact shrink.eventually (v.open_source.mem_nhds hv)
  filter_upwards [a.push x,ft.eventually (a.pull x),localChart,
    (bt.comp ft).eventually localChart] with z u w zmem mem
  have eq : v ((a.backward x ∘ a.forward x) z / 2) = v (z / 2) := by
    rw [h]
    exact w.trans u
  exact (div_left_inj' (by norm_num : (2:ℂ) ≠ 0)).mp (v.injOn mem zmem eq)

include c in
theorem jacobian_left (x : X) (z : ℂ) :
    fderiv ℝ (a.backward x) 0 (a.jacobian x z) = z := by
  have hb : HasFDerivAt (a.backward x) (fderiv ℝ (a.backward x) 0) (a.forward x 0) := by
    rw [a.origin]
    exact ((a.smooth x).differentiableAt (by norm_num)).hasFDerivAt
  have h := (hb.comp 0 (a.derivative x)).unique
    ((hasFDerivAt_id (𝕜:=ℝ) (0:ℂ)).congr_of_eventuallyEq (a.inverse_germ c x))
  exact congrArg (fun L : ℂ →L[ℝ] ℂ => L z) h

include c in
theorem jacobian_ne (x : X) : a.jacobian x ≠ 0 := by
  intro h
  have k := a.jacobian_left c x 1
  rw [h,ContinuousLinearMap.zero_apply,map_zero] at k
  exact zero_ne_one k

#print axioms jacobian_ne
end
end Bolza.Quasi.Surface.SmoothCharts
