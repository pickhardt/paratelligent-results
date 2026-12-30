import GTensor
import Mathlib.MeasureTheory.Function.L2Space

/-! # Multiplication of a square-integrable gradient by the tensor -/
namespace Bolza.Green.Tensor
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1400000

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
    {t : ℝ} (ht : 0<t) (hT : t≤0.04) (b : X → ℂ)
    (hb : ∀ x, ‖b x‖ ≤ 0.535*t) (mb : AEStronglyMeasurable b μ) (a : Lp ℂ 2 μ)

include ht hT hb mb in
theorem field_mem : MemLp (fun x => S (b x) (a x)) 2 μ := by
  have u : AEStronglyMeasurable (fun x => S (b x) (a x)) μ := by
    have ha := (Lp.memLp a).aestronglyMeasurable
    have mbm := mb.aemeasurable
    have v : AEStronglyMeasurable (fun x => (1 - ‖b x‖^2 : ℝ)⁻¹) μ :=
      (by fun_prop : AEMeasurable (fun x => (1 - ‖b x‖^2 : ℝ)⁻¹) μ).aestronglyMeasurable
    have w : AEStronglyMeasurable (fun x => 2 * ‖b x‖^2) μ :=
      (mb.norm.pow 2).const_mul 2
    have q : AEStronglyMeasurable (fun x => 2*b x) μ := mb.const_mul 2
    exact v.smul ((w.smul ha).sub (q.mul (continuous_star.comp_aestronglyMeasurable ha)))
  refine ((Lp.memLp a).const_smul (s t*t)).mono u (ae_of_all _ (fun x => ?_))
  rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (s_nonneg ht hT) ht.le)]
  exact total ht hT (hb x) (a x)

def field : Lp ℂ 2 μ := (field_mem μ ht hT b hb mb a).toLp _

theorem field_ae :
    ∀ᵐ x ∂μ, field μ ht hT b hb mb a x = S (b x) (a x) :=
  (field_mem μ ht hT b hb mb a).coeFn_toLp

#print axioms field_ae
end
end Bolza.Green.Tensor
