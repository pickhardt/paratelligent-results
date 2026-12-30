import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Inverting a univalent scalar parameter

At a point where the derivative might vanish, use the open mapping theorem
for continuity of the inverse. The critical point is isolated, so the
inverse is analytic on a punctured disk and extends across the center.
Differentiating the inverse identity then gives both nonzero derivatives.
-/
namespace Bolza.Crossing.Parameter
open Filter Topology Metric Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000

private theorem nonconstant {f : ℂ → ℂ} {S : Set ℂ} (h : S ∈ 𝓝 (0:ℂ)) (inj : InjOn f S) :
    ¬ ∀ᶠ z in 𝓝 (0:ℂ), f z = f 0 := by
  intro k
  have both := ((eventually_mem_set.mpr h).and k).filter_mono
    (nhdsWithin_le_nhds : 𝓝[≠] (0:ℂ) ≤ 𝓝 (0:ℂ))
  obtain ⟨w,⟨s,e⟩,n⟩ := (both.and self_mem_nhdsWithin).exists
  exact n (inj s (mem_of_mem_nhds h) e)

private theorem punctured {f : ℂ → ℂ} {S : Set ℂ} (a : AnalyticAt ℂ f 0)
    (h : S ∈ 𝓝 (0:ℂ)) (inj : InjOn f S) : ∀ᶠ z in 𝓝[≠] (0:ℂ), deriv f z ≠ 0 := by
  apply (a.deriv.eventually_eq_or_eventually_ne (analyticAt_const (v := (0:ℂ)))).resolve_left
  intro d
  obtain ⟨r,pos,u⟩ := Metric.mem_nhds_iff.mp (a.eventually_analyticAt.and d)
  have diff : DifferentiableOn ℂ f (ball (0:ℂ) r) :=
    fun _ hw => (u hw).1.differentiableAt.differentiableWithinAt
  apply nonconstant h inj
  filter_upwards [ball_mem_nhds (0:ℂ) pos] with w hw
  exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:ℂ) r).isPreconnected diff
    (fun _ hy => (u hy).2) hw (mem_ball_self pos)

/-- An analytic coordinate whose germ is one-to-one admits an analytic
local inverse at its central value. -/
theorem inverse {f : ℂ → ℂ} {S : Set ℂ} (a : AnalyticAt ℂ f 0)
    (h : S ∈ 𝓝 (0:ℂ)) (inj : InjOn f S) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (f 0) ∧ g (f 0) = 0 ∧ deriv g (f 0) ≠ 0 ∧
      ∀ᶠ z in 𝓝 (f 0), f (g z) = z := by
  let g := Function.invFunOn f S
  have left : ∀ᶠ z in 𝓝 (0:ℂ), g (f z) = z := by
    filter_upwards [h] with z hz
    exact inj.leftInvOn_invFunOn hz
  have op := a.eventually_constant_or_nhds_le_map_nhds.resolve_left (nonconstant h inj)
  have cont : ContinuousAt g (f 0) := by
    rw [ContinuousAt,left.self_of_nhds]
    apply Tendsto.mono_left _ op
    rw [tendsto_map'_iff]
    exact tendsto_id.congr' (show id =ᶠ[𝓝 (0:ℂ)] g ∘ f from left.mono (fun _ he => he.symm))
  have diff : ∀ᶠ y in 𝓝[≠] (f 0), DifferentiableAt ℂ g y := by
    rw [eventually_nhdsWithin_iff]
    apply Eventually.filter_mono op
    rw [eventually_map]
    have p := punctured a h inj
    rw [eventually_nhdsWithin_iff] at p
    filter_upwards [a.eventually_analyticAt,p,left.eventually_nhds] with z az nz e
    intro ne
    have d : HasStrictDerivAt f (deriv f z) z := az.hasStrictFDerivAt.hasStrictDerivAt
    exact (d.to_local_left_inverse (nz (fun k => ne (congrArg f (show z = 0 from k)))) e).hasDerivAt.differentiableAt
  have an := Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt diff cont
  have right : ∀ᶠ y in 𝓝 (f 0), f (g y) = y := by
    apply Eventually.filter_mono op
    rw [eventually_map]
    filter_upwards [left] with z eq
    exact congrArg f eq
  refine ⟨g,an,left.self_of_nhds,?_,right⟩
  have d := an.differentiableAt.hasDerivAt.comp 0 a.differentiableAt.hasDerivAt
  have one := d.unique ((hasDerivAt_id (0:ℂ)).congr_of_eventuallyEq (show g ∘ f =ᶠ[𝓝 0] id from left))
  exact left_ne_zero_of_mul (one.trans_ne one_ne_zero)

#print axioms inverse
end
end Bolza.Crossing.Parameter
