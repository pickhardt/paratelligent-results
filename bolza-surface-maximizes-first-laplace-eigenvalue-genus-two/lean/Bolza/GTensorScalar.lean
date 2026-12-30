import Mathlib.MeasureTheory.Function.L2Space

/-! # Pulling the scalar component of a weak solution across an isometry -/
namespace Bolza.Green.Tensor
open MeasureTheory
noncomputable section
set_option Elab.async false

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    (J : X ≃ᵐ X) (mp : MeasurePreserving J μ μ)

def pull : Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 μ := by
  refine LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℝ J mp) ?_
  intro f
  let b := Lp.compMeasurePreserving J.symm (mp.symm J) f
  refine ⟨b,Lp.ext ?_⟩
  have h : ∀ᵐ x ∂μ, b x = f (J.symm x) := Lp.coeFn_compMeasurePreserving f (mp.symm J)
  filter_upwards [Lp.coeFn_compMeasurePreserving b mp,
    mp.quasiMeasurePreserving.ae h] with x e g
  exact e.trans (g.trans (congrArg f (J.symm_apply_apply x)))

theorem pull_ae (f : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, pull J mp f x = f (J x) :=
  Lp.coeFn_compMeasurePreserving f mp

#print axioms pull_ae
end
end Bolza.Green.Tensor
