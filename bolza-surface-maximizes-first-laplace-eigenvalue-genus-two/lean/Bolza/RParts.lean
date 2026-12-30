import Mathlib.Analysis.Complex.CauchyIntegral

/-! # Integration by parts on a small circle

For two single-valued primitives near a puncture, the derivative of their
product has zero integral around the puncture. Neither primitive needs to
extend across the center. Complex differentiability on the punctured
neighborhood gives continuity of both derivatives on each small circle.
-/
namespace Bolza.Geo
open Metric Set Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

private theorem continuous_local_deriv {F f : ℂ → ℂ} {z : ℂ}
    (h : ∀ᶠ w in 𝓝 z, HasDerivAt F (f w) w) :
    ContinuousAt F z ∧ ContinuousAt f z := by
  have a : AnalyticAt ℂ F z := Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (h.mono fun _ d => d.differentiableAt)
  exact ⟨a.continuousAt,a.deriv.continuousAt.congr (h.mono fun _ d => d.deriv)⟩

theorem circle_parts_at {F G f g : ℂ → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (u : ∀ z ∈ sphere (0:ℂ) r, ∀ᶠ w in 𝓝 z, HasDerivAt F (f w) w)
    (v : ∀ z ∈ sphere (0:ℂ) r, ∀ᶠ w in 𝓝 z, HasDerivAt G (g w) w) :
    (∮ z in C((0:ℂ),r), F z * g z) = - (∮ z in C((0:ℂ),r), G z * f z) := by
  have h : ContinuousOn (fun z => F z * g z) (sphere 0 r) :=
    fun z hz => ((continuous_local_deriv (u z hz)).1.mul
      (continuous_local_deriv (v z hz)).2).continuousWithinAt
  have k : ContinuousOn (fun z => G z * f z) (sphere 0 r) :=
    fun z hz => ((continuous_local_deriv (v z hz)).1.mul
      (continuous_local_deriv (u z hz)).2).continuousWithinAt
  rw [← add_eq_zero_iff_eq_neg,← circleIntegral.integral_add (h.circleIntegrable hr)
    (k.circleIntegrable hr)]
  apply circleIntegral.integral_eq_zero_of_hasDerivWithinAt (f:=fun z => F z * G z) hr
  intro z hz
  have d := (u z hz).self_of_nhds.mul (v z hz).self_of_nhds
  rw [mul_comm (f z) (G z),add_comm] at d
  exact d.hasDerivWithinAt

theorem circle_parts {F G f g : ℂ → ℂ}
    (u : ∀ᶠ z in 𝓝[≠] (0:ℂ), HasDerivAt F (f z) z)
    (v : ∀ᶠ z in 𝓝[≠] (0:ℂ), HasDerivAt G (g z) z) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), (∮ z in C((0:ℂ),r), F z * g z) =
      - (∮ z in C((0:ℂ),r), G z * f z) := by
  have event := eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp (u.and v))
  obtain ⟨R,hR,b⟩ := nhds_basis_closedBall.mem_iff.mp event
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have near (z : ℂ) (hz : z ∈ sphere (0:ℂ) r) :
      ∀ᶠ w in 𝓝 z, HasDerivAt F (f w) w ∧ HasDerivAt G (g w) w := by
    have h := b (closedBall_subset_closedBall hr.2.le (sphere_subset_closedBall hz))
    have ne : z ≠ 0 := by
      intro e
      rw [e,mem_sphere,dist_self] at hz
      exact hr.1.ne hz
    filter_upwards [h,eventually_ne_nhds ne] with w hw nw
    exact hw nw
  exact circle_parts_at hr.1.le (fun z hz => (near z hz).mono fun _ p => p.1)
    (fun z hz => (near z hz).mono fun _ p => p.2)

#print axioms circle_parts_at
#print axioms circle_parts
end
end Bolza.Geo
