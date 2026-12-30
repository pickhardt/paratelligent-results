import WStokesShift
import IGreenRegular

/-! # The regular coordinates over an entire disk

Recenter the covering map at the point where the derivative is
evaluated. The transition is holomorphic, so both types of coordinate
germs remain analytic after composition.
-/
namespace Bolza.Geo.SharedDisk
open PeriodSym.Curve GeoProducts Quintic DiskCharts Filter Topology Metric Crossing Set
open Tube Poincare Poincare.Center
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4700000
set_option maxRecDepth 18000

variable {Y : Quintic} {p : Y.Curve → ℂ → Y.Curve}

theorem charts (e : Y = Quintic.base) (c : Centered p) (a : Forward Y p)
    (x : Y.Curve) (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) :
    Front (pointEquiv e ∘ p x) (speed (pointEquiv e ∘ p x)) z ∨
      Back (pointEquiv e ∘ p x) (speed (pointEquiv e ∘ p x)) z := by
  subst Y
  let Z := transition c x z
  have j : AnalyticAt ℂ Z z :=
    analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).div
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (shift_denom hz hz))
  have o : Z z = 0 := shift_zero _ _
  have t : Tendsto Z (𝓝 z) (𝓝 0) := by simpa only [o] using j.continuousAt.tendsto
  have lift {u : ℂ → ℂ} (h : AnalyticAt ℂ u 0) : AnalyticAt ℂ (u ∘ Z) z :=
    (show AnalyticAt ℂ u (Z z) by rwa [o]).comp j
  rcases a (p x z) with ⟨u,v,f,g,r,m⟩ | ⟨u,v,f,g,d,r,m⟩
  · left
    apply front (lift f) (lift g)
    filter_upwards [t.eventually r,t.eventually m,isOpen_ball.mem_nhds hz] with w e k i
    refine ⟨e,?_⟩
    rw [show p (p x z) (Z w) = p x w from change c x hz i] at k
    exact congrArg basePoint k
  · right
    apply back (lift f) (lift g) (by rw [Function.comp_apply,o,d])
    filter_upwards [t.eventually r,t.eventually m,isOpen_ball.mem_nhds hz] with w e k i
    refine ⟨e,?_⟩
    rw [show p (p x z) (Z w) = p x w from change c x hz i] at k
    exact congrArg basePoint k

theorem at_origin (e : Y = Quintic.base) (c : Centered p) (a : Forward Y p) (x : Y.Curve) :
    DifferentiableAt ℂ (localParam ((pointEquiv e ∘ p x) 0) ∘ (pointEquiv e ∘ p x)) 0 ∧
      speed (pointEquiv e ∘ p x) 0 ≠ 0 := by
  obtain ⟨U,o,r⟩ := c.op x
  have i : InjOn (p x) U.source := r ▸ U.injOn
  apply valid (U.open_source.mem_nhds o) _ (charts e c a x 0 (mem_ball_self one_pos))
  exact fun _ hu _ hv n => i hu hv ((pointEquiv e).injective n)

#print axioms charts
#print axioms at_origin
end
end Bolza.Geo.SharedDisk
