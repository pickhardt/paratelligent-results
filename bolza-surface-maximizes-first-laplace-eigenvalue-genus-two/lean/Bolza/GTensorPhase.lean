import WActionPhase
import WJChain
import ProjFields
import GTensorIso

/-! # The phase in the inversion word

Composing the generator germs gives measurability of the frame multiplier
and preservation of smooth test functions in both directions. -/
namespace Bolza.Quasi.Surface
open MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1900000
set_option maxRecDepth 15000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}
    (c : Tube.Centered p) (h : Patches q) (b : MirrorGerm p q.orbit.mirrors)

include c h in
theorem inversionPhase_measurable : Measurable (inversionPhase q b) := by
  have ms : Measurable (stepPhase q b) :=
    ((b.axis_measurable c h.meas 1).comp (q.orbit.mirrors.g 2).measurable).mul
      (b.axis_measurable c h.meas 2)
  exact ((ms.comp ((step q).measurable.comp (step q).measurable)).mul
    (continuous_star.measurable.comp (ms.comp (step q).measurable))).mul ms

include b in
omit [CompactSpace X] in
theorem inversion_smooth (f : X → ℝ) (hf : C2 p f) :
    C2 p (f ∘ inversion q) :=
  step_smooth q b (step_smooth q b (step_smooth q b hf))

include b in
omit [CompactSpace X] in
theorem inverse_inversion_smooth (f : X → ℝ) (hf : C2 p f) :
    C2 p (f ∘ (inversion q).symm) := by
  have smooth (a : X → ℝ) (ha : C2 p a) : C2 p (a ∘ (step q).symm) :=
    inverse_pull _ (b.iso 1) _ (inverse_pull _ (b.iso 2) _ ha)
  exact smooth _ (smooth _ (smooth f hf))

omit [CompactSpace X] in
theorem inversion_chain (f : X → ℝ) (hf : C2 p f) (x : X) :
    inversionPhase q b x * star (grad p f (inversion q x)) = grad p (f ∘ inversion q) x := by
  have h := inversionPhase_unit q b x
  rw [inversion_gradient q b hf,star_mul',star_star,
    show star (inversionPhase q b x) = (inversionPhase q b x)⁻¹ from (Complex.inv_eq_conj h).symm,
    mul_inv_cancel_left₀ (norm_ne_zero_iff.mp (h.trans_ne one_ne_zero))]

#print axioms inversionPhase_measurable
#print axioms inversion_smooth
#print axioms inverse_inversion_smooth
#print axioms inversion_chain
end
end Bolza.Quasi.Surface
