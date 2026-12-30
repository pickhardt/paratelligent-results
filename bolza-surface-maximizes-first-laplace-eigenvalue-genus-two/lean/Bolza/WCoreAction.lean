import WCorePull
import WActionTests
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # The chosen representatives respect pullback as germs

A linear section of the center map is unique on germs. Indeed, a
test mapping to zero has continuous center norm vanishing almost
everywhere. Full support then makes all center values zero, and the
transition law also makes each germ zero. -/
namespace Bolza.Poincare.Center
open Tube Metric Filter Topology MeasureTheory Quasi Quasi.Surface Lowering
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000

variable {X : Type} [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X]
    {p : X → ℂ → X} (c : Tube.Centered p)
    {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

theorem zero_germ (F : forms c) (h : evaluate c μ F = 0) (x : X) :
    F.val x =ᶠ[𝓝 0] (fun _ => (0:ℂ)) := by
  have w : Test c F.val := F.property
  have k : ∀ x, ∀ᶠ z in 𝓝 (0:ℂ),
      F.val x z = deriv (transition c x z) z ^ 1 * F.val (p x z) 0 := by
    intro y
    filter_upwards [w.compatible y] with z hz
    have e : transition c y z z = 0 := shift_zero _ _
    simpa only [e] using hz.self_of_nhds
  have n := Test.magnitude c (fun y => (w.smooth y).continuousAt) k
  have z : (fun y => ‖F.val y 0‖) =ᵐ[μ] (fun _ => (0:ℝ)) := by
    have e := centerValue_ae c μ F
    change centerValue c μ F = 0 at h
    rw [h] at e
    filter_upwards [e,Lp.coeFn_zero ℂ 2 μ] with y hy zy
    rw [zy] at hy
    exact norm_eq_zero.mpr ((div_eq_zero_iff.mp hy.symm).resolve_right (by norm_num))
  have all := Measure.eq_of_ae_eq z n continuous_const
  filter_upwards [k x] with b e
  have j : F.val (p x b) 0 = 0 := norm_eq_zero.mp (congrFun all (p x b))
  rw [e,j,mul_zero]

theorem lift_germ (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (F : forms c) (x : X) :
    (lift c μ ((evaluate c μ).rangeRestrict F)).val x =ᶠ[𝓝 0] F.val x := by
  let t := (evaluate c μ).rangeRestrict F
  have h : evaluate c μ (lift c μ t - F) = 0 := by
    rw [map_sub,eval_lift]
    exact sub_self _
  filter_upwards [zero_germ c _ h x] with z e
  exact sub_eq_zero.mp e

variable [BorelSpace X] {a : Mirrors.Frame μ}

theorem pulls (s : Stokes c μ) (b : MirrorGerm p a)
    (m : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => p x z) :
    ((canonical c μ).core s).diskTests.Pulls b := by
  intro i t
  let F := lift c μ t
  have h : Test c F.val := F.property
  let G : forms c := ⟨pull b i F.val,pull_test b i m h⟩
  refine ⟨(evaluate c μ).rangeRestrict G,Eventually.of_forall fun x => ?_⟩
  exact lift_germ c μ G x

#print axioms lift_germ
#print axioms pulls
end
end Bolza.Poincare.Center
