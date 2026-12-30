import HFormLocal

/-! # Extending a compactly supported coefficient from an embedded disk

Specify the coefficient on the image of the disk. Transition derivatives
determine its centered value there. The extension vanishes outside a
smaller closed disk, so it gives genuine smooth germs across the edge.
-/
namespace Bolza.Poincare.Center.Probe
open Tube Complex Crossing Filter Topology Metric Set
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X} (c : Centered p)
  {f : X → ℂ} {z : ℂ}

private theorem inverse_shift (hz : z ∈ ball (0:ℂ) 1) {a : ℂ} (ha : ‖a‖ = 1) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = z ∧ ∀ᶠ v in 𝓝 (0:ℂ), shift z a (g v) = v := by
  have n : a ≠ 0 := norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero)
  let g := fun v : ℂ => (v + a*z)/(a+star z*v)
  have an : AnalyticAt ℂ g 0 := (analyticAt_id.add analyticAt_const).div
    (analyticAt_const.add (analyticAt_const.mul analyticAt_id)) (by simp [n])
  have e : g 0 = z := by simp [g,n]
  refine ⟨g,an,e,?_⟩
  have k : ContinuousAt (fun v => a + star z * v) 0 :=
    continuousAt_const.add (continuousAt_const.mul continuousAt_id)
  have t : Tendsto g (𝓝 0) (𝓝 z) := by simpa only [e] using an.continuousAt.tendsto
  filter_upwards [k.eventually_ne (by simpa using n),t.eventually (isOpen_ball.mem_nhds hz)]
    with v hv h
  unfold shift
  rw [← mul_div_assoc,div_eq_iff (shift_denom hz h)]
  have hmul : (a + star z*v) * g v = v + a*z := mul_div_cancel₀ _ hv
  linear_combination hmul

theorem smooth_at (x : X) (hz : z ∈ ball (0:ℂ) 1)
    (h : ContDiffAt ℝ 2 (diskForm c f x) z) :
    ContDiffAt ℝ 2 (diskForm c f (p x z)) 0 := by
  obtain ⟨g,an,e,inv⟩ := inverse_shift hz (unit c x hz)
  have hg : ContDiffAt ℝ 2 g 0 := an.contDiffAt.restrict_scalars ℝ
  have d : AnalyticAt ℂ (transition c x z) z :=
    analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).div
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (shift_denom hz hz))
  have dt : ContDiffAt ℝ 2 (deriv (transition c x z)) z := d.deriv.contDiffAt.restrict_scalars ℝ
  have n : deriv (transition c x z) z ≠ 0 := by
    rw [transition,deriv_shift hz]
    exact div_ne_zero (norm_ne_zero_iff.mp ((unit c x hz).trans_ne one_ne_zero))
      (gap_ne (by simpa only [mem_ball,dist_zero_right] using hz))
  have a : ContDiffAt ℝ 2 (fun w =>
      diskForm c f x w / deriv (transition c x z) w) z := by
    simp only [div_eq_mul_inv]
    exact h.mul (dt.inv n)
  have b := (show ContDiffAt ℝ 2 (fun w =>
      diskForm c f x w / deriv (transition c x z) w) (g 0) by rwa [e]).comp 0 hg
  have t : Tendsto g (𝓝 0) (𝓝 z) := by simpa only [e] using an.continuousAt.tendsto
  apply b.congr_of_eventuallyEq
  filter_upwards [inv,t.eventually (isOpen_ball.mem_nhds hz),
    t.eventually (dt.continuousAt.eventually_ne n)] with v i hv nv
  change transition c x z (g v) = v at i
  dsimp only [Function.comp_apply]
  rw [diskForm_change c f x hz hv,i,mul_div_cancel_left₀ _ nv]

theorem zero_germ {x : X} (h : ∀ᶠ y in 𝓝 x, f y = 0) :
    diskForm c f x =ᶠ[𝓝 0] fun _ => 0 := by
  obtain ⟨e,o,k⟩ := c.op x
  have a : ContinuousAt (p x) 0 := k ▸ e.continuousAt o
  have n : ∀ᶠ y in 𝓝 (p x 0), f y = 0 := by rwa [c.center]
  filter_upwards [a.eventually n] with w hw
  simp only [diskForm,hw,mul_zero]

include c in
private theorem cont (x : X) : ContinuousOn (p x) (ball (0:ℂ) 1) := by
  intro z hz
  obtain ⟨e,o,k⟩ := c.op (p x z)
  have a : ContinuousAt (p (p x z)) 0 := k ▸ e.continuousAt o
  have b : ContinuousAt (p (p x z)) (transition c x z z) := by
    rw [transition,shift_zero]
    exact a
  apply ContinuousAt.continuousWithinAt
  apply (b.comp (transition_diff c x hz hz).continuousAt).congr
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  exact change c x hz hw

variable [T2Space X] {r R : ℝ} {A : ℂ → ℂ}

theorem extend (x : X) (hrR : r < R) (hR : R < 1)
    (inj : Set.InjOn (p x) (closedBall 0 R))
    (smooth : ∀ z ∈ ball (0:ℂ) R, ContDiffAt ℝ 2 A z)
    (supp : ∀ z ∈ ball (0:ℂ) R, z ∉ closedBall (0:ℂ) r → A z = 0) :
    ∃ f : X → ℂ, (∀ y, ContDiffAt ℝ 2 (diskForm c f y) 0) ∧
      (∀ z ∈ ball (0:ℂ) R, diskForm c f x =ᶠ[𝓝 z] A) ∧
      ∀ y ∉ p x '' closedBall (0:ℂ) r, diskForm c f y =ᶠ[𝓝 0] fun _ => 0 := by
  classical
  let W := p x '' closedBall (0:ℂ) r
  let inv := Function.invFunOn (p x) (closedBall 0 R)
  let f := W.indicator fun y => A (inv y) / deriv (transition c x (inv y)) (inv y)
  have eq (z) (hz : z ∈ ball (0:ℂ) R) : diskForm c f x z = A z := by
    have u := ball_subset_ball hR.le hz
    have d : deriv (transition c x z) z ≠ 0 := by
      rw [transition,deriv_shift u]
      exact div_ne_zero (norm_ne_zero_iff.mp ((unit c x u).trans_ne one_ne_zero))
        (gap_ne (by simpa only [mem_ball,dist_zero_right] using u))
    have k : inv (p x z) = z := inj.leftInvOn_invFunOn (ball_subset_closedBall hz)
    unfold diskForm f
    by_cases j : p x z ∈ W
    · rw [indicator_of_mem j,k,mul_div_cancel₀ _ d]
    · rw [indicator_of_not_mem j,mul_zero,supp z hz
        (fun a => j (Set.mem_image_of_mem (p x) a))]
  have germ (z) (hz : z ∈ ball (0:ℂ) R) : diskForm c f x =ᶠ[𝓝 z] A := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact eq w hw
  have closed : IsClosed W := ((isCompact_closedBall _ _).image_of_continuousOn
    ((cont c x).mono (closedBall_subset_ball (hrR.trans hR)))).isClosed
  have vanish (y) (hy : y ∉ W) : diskForm c f y =ᶠ[𝓝 0] fun _ => 0 := by
    apply zero_germ c
    filter_upwards [closed.isOpen_compl.mem_nhds hy] with w hw
    exact indicator_of_not_mem hw _
  refine ⟨f,?_,germ,vanish⟩
  intro y
  by_cases hy : y ∈ W
  · obtain ⟨z,hz,rfl⟩ := hy
    have n := closedBall_subset_ball hrR hz
    exact smooth_at c x (ball_subset_ball hR.le n)
      ((smooth z n).congr_of_eventuallyEq (germ z n))
  exact contDiffAt_const.congr_of_eventuallyEq (vanish y hy)

#print axioms extend
end
end Bolza.Poincare.Center.Probe
