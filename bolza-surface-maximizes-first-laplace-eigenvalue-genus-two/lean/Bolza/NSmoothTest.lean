import NSmoothCore

/-! # Smooth planar probes in the restricted test space

The extension at the edge of the patch is supplied by the original
construction. Inside the patch we transfer all derivatives by the inverse
disk transition. This keeps the same compact support and adjoint formula.
-/
namespace Bolza.Poincare.Center
open Tube Complex Crossing Filter Topology Metric Set MeasureTheory Lowering Probe
open scoped ContDiff ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 23000

namespace SmoothProbe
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
    (h : ContDiffAt ℝ ∞ (diskForm c f x) z) :
    ContDiffAt ℝ ∞ (diskForm c f (p x z)) 0 := by
  obtain ⟨g,an,e,inv⟩ := inverse_shift hz (unit c x hz)
  have hg : ContDiffAt ℝ ∞ g 0 := an.contDiffAt.restrict_scalars ℝ
  have d : AnalyticAt ℂ (transition c x z) z :=
    analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).div
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (shift_denom hz hz))
  have dt : ContDiffAt ℝ ∞ (deriv (transition c x z)) z := d.deriv.contDiffAt.restrict_scalars ℝ
  have n : deriv (transition c x z) z ≠ 0 := by
    rw [transition,deriv_shift hz]
    exact div_ne_zero (norm_ne_zero_iff.mp ((unit c x hz).trans_ne one_ne_zero))
      (gap_ne (by simpa only [mem_ball,dist_zero_right] using hz))
  have a : ContDiffAt ℝ ∞ (fun w =>
      diskForm c f x w / deriv (transition c x z) w) z := by
    simp only [div_eq_mul_inv]
    exact h.mul (dt.inv n)
  have b := (show ContDiffAt ℝ ∞ (fun w =>
      diskForm c f x w / deriv (transition c x z) w) (g 0) by rwa [e]).comp 0 hg
  have t : Tendsto g (𝓝 0) (𝓝 z) := by simpa only [e] using an.continuousAt.tendsto
  apply b.congr_of_eventuallyEq
  filter_upwards [inv,t.eventually (isOpen_ball.mem_nhds hz),
    t.eventually (dt.continuousAt.eventually_ne n)] with v i hv nv
  change transition c x z (g v) = v at i
  dsimp only [Function.comp_apply]
  rw [diskForm_change c f x hz hv,i,mul_div_cancel_left₀ _ nv]

variable {ψ : ℂ → ℂ} {z : ℂ}

private theorem gap_smooth : ContDiffAt ℝ ∞ gap z :=
  contDiffAt_const.sub (contDiffAt_id.mul conjCLE.contDiff.contDiffAt)

theorem profile_smooth (hz : z ∈ ball (0:ℂ) 1) (h : ContDiffAt ℝ ∞ ψ z) :
    ContDiffAt ℝ ∞ (profile ψ) z := by
  have n : gap z ≠ 0 := gap_ne (by simpa only [mem_ball,dist_zero_right] using hz)
  unfold profile
  simp only [div_eq_mul_inv]
  exact (contDiffAt_const.mul (conjCLE.contDiff.contDiffAt.comp z h)).mul
    ((gap_smooth.pow 2).inv (pow_ne_zero 2 n))

end SmoothProbe

private theorem restrict_two {ψ : ℂ → ℂ} {z : ℂ} (h : ContDiffAt ℝ ∞ ψ z) :
    ContDiffAt ℝ 2 ψ z := h.of_le (by
  exact WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))

private theorem raised_germ {f g : ℂ → ℂ} (e : f =ᶠ[𝓝 0] g) :
    raised f = raised g := by
  rw [raised,raised,adj2,adj2,e.self_of_nhds,D,D,e.fderiv_eq]

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {p : X → ℂ → X}

theorem smooth_disk_test (c : Tube.Centered p) {μ : Measure X} [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (s : Stokes c μ)
    (m : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => p x z)
    (x : X) {r R : ℝ} (_hr : 0 < r) (hrR : r < R) (hR : R < 1)
    (inj : Set.InjOn (p x) (closedBall 0 R)) {ψ : ℂ → ℂ}
    (smooth : ∀ z ∈ ball (0:ℂ) R, ContDiffAt ℝ ∞ ψ z)
    (supp : ∀ z ∈ ball (0:ℂ) R, z ∉ closedBall (0:ℂ) r → ψ z = 0) :
    ∃ t : ((smoothCanonical c μ).core s).diskTests.tests,
      (∀ z ∈ ball (0:ℂ) R, raised (((smoothCanonical c μ).core s).diskTests.chart t (p x z)) =
        (phase c x z)^2 * D I ψ z) ∧
      (∀ y ∉ p x '' closedBall (0:ℂ) r, raised (((smoothCanonical c μ).core s).diskTests.chart t y) = 0) := by
  have a (z) (hz : z ∈ ball (0:ℂ) R) : ContDiffAt ℝ ∞ (profile ψ) z :=
    SmoothProbe.profile_smooth (ball_subset_ball hR.le hz) (smooth z hz)
  have b (z) (hz : z ∈ ball (0:ℂ) R) (n : z ∉ closedBall (0:ℂ) r) : profile ψ z = 0 := by
    simp only [profile,supp z hz n,map_zero,mul_zero,zero_div]
  obtain ⟨f,_,eq,vanish⟩ := Probe.extend c x hrR hR inj (fun z hz => restrict_two (a z hz)) b
  have sm (y : X) : ContDiffAt ℝ ∞ (diskForm c f y) 0 := by
    by_cases hy : y ∈ p x '' closedBall (0:ℂ) r
    · obtain ⟨z,hz,rfl⟩ := hy
      have n := closedBall_subset_ball hrR hz
      exact SmoothProbe.smooth_at c x (ball_subset_ball hR.le n)
        ((a z n).congr_of_eventuallyEq (eq z n))
    exact contDiffAt_const.congr_of_eventuallyEq (vanish y hy)
  obtain ⟨t,et⟩ := as_smooth s m sm
  refine ⟨t,?_,?_⟩
  · intro z hz
    rw [raised_germ (et _)]
    have u := ball_subset_ball hR.le hz
    have k : profile ψ =ᶠ[𝓝 z] fun w => deriv (transition c x z) w *
        diskForm c f (p x z) (transition c x z w) := by
      filter_upwards [eq z hz,isOpen_ball.mem_nhds u] with w hw hw'
      rw [← hw,diskForm_change c f x u hw']
    have i := (one_form_transition u (unit c x u)
      ((sm _).differentiableAt (by simp)) k).2
    rw [deriv_shift u] at i
    exact raised_chart u (restrict_two (smooth z hz)) (unit c x u) i
  · intro y hy
    rw [raised_germ ((et y).trans (vanish y hy))]
    simp [raised,adj2,D_const]

#print axioms smooth_disk_test
end
end Bolza.Poincare.Center
