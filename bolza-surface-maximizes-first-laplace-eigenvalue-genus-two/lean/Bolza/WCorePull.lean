import WCoreMap
import WCoreLinear
import WActionPhase

/-! # Pullback preserves the complete test space

Both orientations preserve the one-form transition rule. The chart
representatives are jointly Borel, so evaluation at the moving image
of a tangent vector is measurable. -/
namespace Bolza.Poincare.Center
open Tube Metric Filter Topology MeasureTheory Quasi Quasi.Surface Lowering
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000

variable {X : Type} [MeasurableSpace X] {p : X → ℂ → X} {μ : Measure X}
    {a : Mirrors.Frame μ} (b : MirrorGerm p a) (i : Fin 3)

def pull (F : X → ℂ → ℂ) (x : X) := testPull i (b.A i x) (F (a.g i x))

private theorem pull_formula (x y : X) {u v f g : ℂ → ℂ} {w : ℂ}
    (e : (v ∘ b.A i x) =ᶠ[𝓝 w] (b.A i y) ∘ u)
    (hu : DifferentiableAt ℂ u w) (hv : DifferentiableAt ℂ v (b.A i x w))
    (h : f (b.A i x w) = deriv v (b.A i x w) ^ 1 * g (v (b.A i x w))) :
    testPull i (b.A i x) f w = deriv u w ^ 1 * testPull i (b.A i y) g (u w) := by
  have de := tangent_deriv hu hv e
  rw [b.orient i y] at de
  have val : v (b.A i x w) = b.A i y (u w) := e.self_of_nhds
  rw [testPull,testPull,h,val,pow_one,pow_one,← mul_assoc,mul_comm _ (deriv v _),de]
  by_cases m : i = 1
  · simp only [if_pos m]
    ring
  · simp only [if_neg m,star_mul',star_star]
    ring

variable [TopologicalSpace X] {c : Tube.Centered p} {F : X → ℂ → ℂ}

theorem pull_tensor (h : Test c F) : Tensor c 1 (pull b i F) := by
  intro x
  have l : Tendsto (b.A i x) (𝓝 0) (𝓝 0) := by simpa using (b.A i x).continuous.tendsto 0
  filter_upwards [unscaled b i x,tangent_map b c i x,l.eventually (h.compatible (a.g i x)),
    ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1)] with z e k hv hz
  have hm : b.A i x z ∈ ball (0:ℂ) 1 := by
    simpa only [mem_ball,dist_zero_right,(b.A i x).norm_map] using hz
  have t : Tendsto (b.A i x) (𝓝 z) (𝓝 (b.A i x z)) := (b.A i x).continuous.tendsto _
  filter_upwards [k.eventually_nhds,t.eventually hv,isOpen_ball.mem_nhds hz,
    t.eventually (isOpen_ball.mem_nhds hm)] with w j g hw haw
  have f1 : DifferentiableAt ℂ (transition c x z) w :=
    ((((hasDerivAt_id' w).sub_const z).div
      (((hasDerivAt_id' w).const_mul (star z)).const_sub 1)
      (shift_denom hz hw)).const_mul _).differentiableAt
  have f2 : DifferentiableAt ℂ (transition c (a.g i x) (b.A i x z)) (b.A i x w) :=
    ((((hasDerivAt_id' (b.A i x w)).sub_const (b.A i x z)).div
      (((hasDerivAt_id' (b.A i x w)).const_mul (star (b.A i x z))).const_sub 1)
      (shift_denom hm haw)).const_mul _).differentiableAt
  unfold pull
  rw [e]
  exact pull_formula b i x (p x z) j f1 f2 g

private theorem pull_regular (h : Test c F) (x : X) :
    ContDiffAt ℝ 2 (pull b i F x) 0 := by
  have a0 : ContDiffAt ℝ 2 (F (a.g i x)) (b.A i x 0) := by
    rw [map_zero]
    exact h.smooth _
  have e : ContDiffAt ℝ 2 (fun z => b.A i x 1 * F (a.g i x) (b.A i x z)) 0 :=
    contDiffAt_const.mul (a0.comp 0 (b.A i x).contDiff.contDiffAt)
  unfold pull testPull
  by_cases m : i = 1
  · simpa only [pull,testPull,if_pos m] using e
  · simp only [pull,testPull,if_neg m]
    exact Complex.conjCLE.contDiff.contDiffAt.comp 0 e

variable [BorelSpace X] [CompactSpace X]
    (m : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => p x z)

include m in
theorem pull_test (h : Test c F) : Test c (pull b i F) := by
  refine ⟨pull_regular b i h,pull_tensor b i h,?_⟩
  have d : Measurable (fun t : X × ℂ => b.A i t.1 1) :=
    (b.axis_measurable c m i).comp measurable_fst
  have j : Measurable (fun t : X × ℂ => b.A i t.1 t.2) := by
    rw [show (fun t : X × ℂ => b.A i t.1 t.2) = fun t => b.A i t.1 1 * (if i = 1 then t.2 else star t.2) from funext fun t => b.orient i t.1 t.2]
    by_cases e : i = 1
    · simp only [if_pos e]
      exact d.mul measurable_snd
    · simp only [if_neg e]
      exact d.mul (Complex.continuous_conj.measurable.comp measurable_snd)
  have l := d.mul (h.joint.comp (((a.g i).measurable.comp measurable_fst).prodMk j))
  change Measurable (fun t : X × ℂ => testPull i (b.A i t.1) (F (a.g i t.1)) t.2)
  by_cases e : i = 1
  · simp only [testPull,if_pos e]
    exact l
  · simp only [testPull,if_neg e]
    exact Complex.continuous_conj.measurable.comp l

#print axioms pull_tensor
#print axioms pull_test
end
end Bolza.Poincare.Center
