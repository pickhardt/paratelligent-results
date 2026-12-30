import LTestProfile
import LTestPatch
import LTestBorel

/-! # Realizing the planar Cauchy–Riemann tests on an embedded disk

Every compactly supported twice continuously differentiable scalar
in an embedded disk gives a test in the canonical common core. The
adjoint is precisely its antiholomorphic derivative rotated by the
squared frame phase.
-/
namespace Bolza.Poincare.Center
open Tube Complex Crossing Filter Topology Metric Set MeasureTheory Lowering Probe
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 21000

private theorem raised_germ {f g : ℂ → ℂ} (e : f =ᶠ[𝓝 0] g) :
    raised f = raised g := by
  rw [raised,raised,adj2,adj2,e.self_of_nhds,D,D,e.fderiv_eq]

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {p : X → ℂ → X}

theorem disk_test (c : Tube.Centered p) {μ : Measure X} [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (s : Stokes c μ)
    (m : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => p x z)
    (x : X) {r R : ℝ} (_hr : 0 < r) (hrR : r < R) (hR : R < 1)
    (inj : Set.InjOn (p x) (closedBall 0 R)) {ψ : ℂ → ℂ}
    (smooth : ∀ z ∈ ball (0:ℂ) R, ContDiffAt ℝ 2 ψ z)
    (supp : ∀ z ∈ ball (0:ℂ) R, z ∉ closedBall (0:ℂ) r → ψ z = 0) :
    ∃ t : ((canonical c μ).core s).diskTests.tests,
      (∀ z ∈ ball (0:ℂ) R, raised (((canonical c μ).core s).diskTests.chart t (p x z)) =
        (phase c x z)^2 * D I ψ z) ∧
      (∀ y ∉ p x '' closedBall (0:ℂ) r, raised (((canonical c μ).core s).diskTests.chart t y) = 0) := by
  have a (z) (hz : z ∈ ball (0:ℂ) R) : ContDiffAt ℝ 2 (profile ψ) z :=
    profile_smooth (ball_subset_ball hR.le hz) (smooth z hz)
  have b (z) (hz : z ∈ ball (0:ℂ) R) (n : z ∉ closedBall (0:ℂ) r) : profile ψ z = 0 := by
    simp only [profile,supp z hz n,map_zero,mul_zero,zero_div]
  obtain ⟨f,sm,eq,vanish⟩ := Probe.extend c x hrR hR inj a b
  obtain ⟨t,et⟩ := as_canonical s m sm
  refine ⟨t,?_,?_⟩
  · intro z hz
    rw [raised_germ (et _)]
    have u := ball_subset_ball hR.le hz
    have k : profile ψ =ᶠ[𝓝 z] fun w => deriv (transition c x z) w *
        diskForm c f (p x z) (transition c x z w) := by
      filter_upwards [eq z hz,isOpen_ball.mem_nhds u] with w hw hw'
      rw [← hw,diskForm_change c f x u hw']
    have i := (one_form_transition u (unit c x u)
      ((sm _).differentiableAt (by norm_num)) k).2
    rw [deriv_shift u] at i
    exact raised_chart u (smooth z hz) (unit c x u) i
  · intro y hy
    rw [raised_germ ((et y).trans (vanish y hy))]
    simp [raised,adj2,D_const]

#print axioms disk_test
end
end Bolza.Poincare.Center
