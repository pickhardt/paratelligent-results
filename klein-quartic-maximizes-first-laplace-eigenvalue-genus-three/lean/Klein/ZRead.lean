import ZReadChart
import ZReadLift
import ZReadAxis

/-! # The actual scalar tests are smooth tests on the quartic
Both original derivatives are read in the same centered disk as the
quadratic differential. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken Hurwitz DeckFrame _root_.Metric
open Symmetry.Canonical ComplexColumn Symmetry.Projective
open scoped Topology RealInnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5100000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 38000
variable {u : UpperUniformization} {g : ℝ}

variable (s : ScalarInputs u g)

theorem originalGrad_cont {F : KleinCurve → ℝ}
    (d : ContDiffOn ℝ 2 (diskRead u F) (ball 0 1)) :
    Continuous (originalGrad s F) := by
  let r := (s.analysis.realized u).tiling.chambers.layout
  have line (b : Bool) :
      Continuous (fun x => fderiv ℝ (diskRead u F ∘ centerChart s x) 0 (Jet.direction b) / 2) := by
    have eq (x : Faces) :
        fderiv ℝ (diskRead u F ∘ centerChart s x) 0 (Jet.direction b) / 2 =
        _root_.deriv (diskRead u F ∘ (r.site x ∘ Layout.axisRay b)) 0 := by
      have i : centerChart s x 0 ∈ ball (0:ℂ) 1 :=
        mem_ball_zero_iff.mpr (chart_in s x (by simp))
      have h := ((d.contDiffAt (isOpen_ball.mem_nhds i)).comp 0
        (centerChart_smooth s x)).differentiableAt (by norm_num)
      rw [← read_axis h b]
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [Layout.axisRay_near b] with t ht
      exact congrArg (diskRead u F) (chart_site s x ht).symm
    simp_rw [eq]
    exact read_axis_cont s d b
  exact ComplexTest.Tests.continuous_parts (line false) (line true)

theorem test_derivative {f : Faces → ℝ} {F : KleinCurve → ℝ}
    (d : ContDiffOn ℝ 2 (diskRead u F) (ball 0 1))
    (e : ∀ x : Faces, f x = F (u.placeMap x)) (x : Faces) (b : Bool) :
    _root_.deriv (f ∘ (generator s).seed.frame.tests.line x b) 0 =
      fderiv ℝ (diskRead u F ∘ centerChart s x) 0 (Jet.direction b) / 2 := by
  have h : f ∘ (generator s).seed.frame.tests.line x b =ᶠ[𝓝 (0:ℝ)]
      (diskRead u F ∘ centerChart s x) ∘ Layout.axisRay b := by
    filter_upwards [Layout.axisRay_near b] with t ht
    change f ((generator s).seed.disks.pt x (Layout.axisRay b t)) =
      F (u.p (upperPoint (centerChart s x (Layout.axisRay b t))))
    rw [e,chart_projects s x ht]
  rw [h.deriv_eq]
  have i : centerChart s x 0 ∈ ball (0:ℂ) 1 :=
    mem_ball_zero_iff.mpr (chart_in s x (by simp))
  exact read_axis (((d.contDiffAt (isOpen_ball.mem_nhds i)).comp 0
    (centerChart_smooth s x)).differentiableAt (by norm_num)) b

theorem test_lift {f : Faces → ℝ} (h : f ∈ (generator s).seed.frame.tests.smooth) :
    ∃ F : KleinCurve → ℝ, ContDiffOn ℝ 2 (diskRead u F) (ball 0 1) ∧
      (∀ x, f x = F (u.placeMap x)) ∧
      (∀ x, (generator s).seed.frame.tests.grad f x = originalGrad s F x) := by
  obtain ⟨F,d,e⟩ := scalar_read s h
  refine ⟨F,d,e,fun x => ?_⟩
  exact Complex.ext (test_derivative s d e x false) (test_derivative s d e x true)

#print axioms originalGrad_cont
#print axioms test_lift
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
