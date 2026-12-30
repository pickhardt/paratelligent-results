import WInvert
namespace Bolza.Quasi.Surface
open MeasureTheory Metric Filter Topology Moment Deformation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 20000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)}

variable (q : Realization ν p charts)
variable (b : MirrorGerm p q.orbit.mirrors)
open Lens
include b in
theorem step_smooth {f : X → ℝ} (h : C2 p f) : C2 p (f ∘ step q) :=
  (orthogonal_pull _ (b.iso 2) _ (orthogonal_pull _ (b.iso 1) _ h).1).1

theorem step_gradient {f : X → ℝ} (h : C2 p f) (x : X) :
    grad p f (step q x) = stepPhase q b x * star (grad p (f ∘ step q) x) := by
  change grad p f (q.orbit.mirrors.g 1 (q.orbit.mirrors.g 2 x)) = _
  rw [b.chain 1 _ f h,b.orient 1,if_pos rfl,
    b.chain 2 _ _ (orthogonal_pull _ (b.iso 1) _ h).1,b.orient 2,if_neg (by decide : (2:Fin 3) ≠ 1)]
  rw [← mul_assoc]
  rfl

theorem inversion_gradient {f : X → ℝ} (h : C2 p f) (x : X) :
    grad p f (inversion q x) = inversionPhase q b x * star (grad p (f ∘ inversion q) x) := by
  change grad p f (step q (step q (step q x))) = _
  rw [step_gradient q b h,step_gradient q b (step_smooth q b h),
    step_gradient q b (step_smooth q b (step_smooth q b h))]
  simp only [inversionPhase,star_mul',star_star,← mul_assoc]
  rfl

theorem anti_gradient {f : X → ℝ} (h : C2 p f) (e : ∀ x, f (inversion q x) = - f x) (x : X) :
    grad p f (inversion q x) = -(inversionPhase q b x * star (grad p f x)) := by
  rw [inversion_gradient q b h,show f ∘ inversion q = fun y => -f y from funext e]
  have k := (AtJet.constant 0).minus (AtJet.ofSmooth (h x))
  have z : grad p (fun y => -f y) x = -grad p f x := by
    simpa only [zero_sub,grad,chart] using congrArg Jet.g k.2
  rw [z,star_neg,mul_neg]

theorem fixed_gradient {f : X → ℝ} (h : C2 p f) (e : ∀ x, f (inversion q x) = f x) (x : X) :
    grad p f (inversion q x) = inversionPhase q b x * star (grad p f x) := by
  rw [inversion_gradient q b h,show f ∘ inversion q = f from funext e]

#print axioms inversion_gradient
end
end Bolza.Quasi.Surface
