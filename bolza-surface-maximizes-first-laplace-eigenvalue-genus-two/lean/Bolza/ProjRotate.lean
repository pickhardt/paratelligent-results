import ProjFrame
import ProjMeas

/-! # All gradient coefficients in a single measurable frame

A pointwise rotation of the centered charts changes every conjugate
gradient by the same unit factor. The choice below is uniform over all
C² functions. In particular it preserves pointwise gradient differences
and their squared norms.
-/
namespace Bolza.Quasi.Surface
open MeasureTheory Filter Topology
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

variable {X : Type} {p : X → ℂ → X} {f : X → ℝ}

def turnCharts (p : X → ℂ → X) (a : X → ℂ) := fun x z => p x (a x * z)

theorem rotated_chart (a : X → ℂ) (x : X) :
    chart (turnCharts p a) f x = chart p f x ∘ (ContinuousLinearMap.mul ℝ ℂ (a x)) := by
  funext z
  change f (p x (a x * (z/2))) = f (p x (a x * z/2))
  rw [mul_div_assoc]

theorem C2.turned (h : C2 p f) (a : X → ℂ) : C2 (turnCharts p a) f := by
  intro x
  rw [rotated_chart]
  let L := ContinuousLinearMap.mul ℝ ℂ (a x)
  have k : ContDiffAt ℝ 2 (chart p f x) (L 0) := by rw [map_zero]; exact h x
  exact k.comp 0 L.contDiff.contDiffAt

theorem turn_differentiable (a : X → ℂ) (x : X)
    (h : DifferentiableAt ℝ (chart p f x) 0) :
    DifferentiableAt ℝ (chart (turnCharts p a) f x) 0 := by
  rw [rotated_chart]
  let L := ContinuousLinearMap.mul ℝ ℂ (a x)
  have k : DifferentiableAt ℝ (chart p f x) (L 0) := by rw [map_zero]; exact h
  exact k.comp 0 L.differentiableAt

private theorem gradient_deriv {g : ℂ → ℝ} (h : DifferentiableAt ℝ g 0) :
    HasFDerivAt g (innerSL ℝ (Lens.chartJet g).g) 0 := by
  have k := h.hasFDerivAt
  rw [coord (fderiv ℝ g 0)] at k
  exact k

theorem turn_gradient (a : X → ℂ) (x : X)
    (h : DifferentiableAt ℝ (chart p f x) 0) :
    star (grad (turnCharts p a) f x) = a x * star (grad p f x) := by
  let L := ContinuousLinearMap.mul ℝ ℂ (a x)
  have k : HasFDerivAt (chart p f x) (innerSL ℝ (grad p f x)) (L 0) := by
    rw [map_zero]; exact gradient_deriv h
  have t : HasFDerivAt (chart (turnCharts p a) f x) ((innerSL ℝ (grad p f x)).comp L) 0 := by
    rw [rotated_chart]
    exact k.comp 0 L.hasFDerivAt
  have u := (gradient_deriv (turn_differentiable a x h)).unique t
  have r : grad (turnCharts p a) f x = star (a x) * grad p f x := by
    apply ext_inner_right ℝ
    intro v
    have e := congrArg (fun M : ℂ →L[ℝ] ℝ => M v) u
    change ⟪grad (turnCharts p a) f x,v⟫_ℝ = ((a x * v) * star (grad p f x)).re at e
    rw [e]
    change _ = (v * star (star (a x) * grad p f x)).re
    rw [star_mul',star_star,mul_comm (a x) v,mul_assoc]
  rw [r,star_mul',star_star]

theorem C2.turn_gradient (h : C2 p f) (a : X → ℂ) (x : X) :
    star (grad (turnCharts p a) f x) = a x * star (grad p f x) :=
  Surface.turn_gradient a x ((h x).differentiableAt (by norm_num))

variable [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X}

theorem Calculus.common_frame (d : Calculus μ p) (c : Tube.Centered p)
    (m : ∀ x, Measurable (p x)) :
    ∃ a : X → ℂ, (∀ x, ‖a x‖ = 1) ∧
      ∀ f, C2 p f → Measurable (fun x => a x * star (grad p f x)) := by
  obtain ⟨a,ha,ma⟩ := c.borel_rotation m
  have b : ∀ᶠ z in 𝓝 (0 : ℂ), Measurable fun x => turnCharts p a x z := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz
    exact ma z hz
  refine ⟨a,ha,fun f h => ?_⟩
  have h' := (h.turned a).measurable_grad (d.intrinsic f h).1.measurable b
  exact (funext (h.turn_gradient a)) ▸ Complex.continuous_conj.measurable.comp h'

#print axioms C2.turn_gradient
#print axioms Calculus.common_frame
end
end Bolza.Quasi.Surface
