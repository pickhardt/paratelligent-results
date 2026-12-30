import UMapping
import RSeparation
import Mathlib.MeasureTheory.Function.Jacobian

/-! The real Jacobian of a signed disk motion cancels the change of
the Poincaré density. This gives the area identity in either orientation. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 29000

def hypArea (E : Set ℂ) :=
  ∫⁻ z in E, ENNReal.ofReal (4/(1-‖z‖^2)^2) ∂volume

namespace Motion
variable (f : Motion)

private def signedMul (b : Bool) (a : ℂ) : ℂ →L[ℝ] ℂ :=
  (((1 : ℂ →L[ℂ] ℂ).smulRight a).restrictScalars ℝ).comp
    (direct b).toContinuousLinearEquiv.toContinuousLinearMap

private theorem signed_det (b : Bool) (a : ℂ) : |(signedMul b a).det| = ‖a‖^2 := by
  have h (w : ℂ) : (signedMul b a : ℂ →ₗ[ℝ] ℂ) w = direct b w * a := rfl
  rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply,h,Complex.coe_basisOneI_repr,Complex.coe_basisOneI,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  cases b
  · rw [show direct false 1 = 1 by simp [direct_value],
        show direct false Complex.I = -Complex.I by simp [direct_value]]
    simp only [one_mul,neg_mul,Complex.neg_re,Complex.neg_im,Complex.I_mul_re,Complex.I_mul_im,
      neg_neg]
    rw [show a.re * -a.re - a.im * a.im = -‖a‖^2 by
          rw [Complex.sq_norm,Complex.normSq_apply]; ring,
        abs_neg,abs_of_nonneg (sq_nonneg _)]
  · rw [show direct true 1 = 1 by rfl,show direct true Complex.I = Complex.I by rfl]
    simp only [one_mul,Complex.I_mul_re,Complex.I_mul_im]
    rw [show a.re * a.re - -a.im * a.im = ‖a‖^2 by
          rw [Complex.sq_norm,Complex.normSq_apply]; ring,abs_of_nonneg (sq_nonneg _)]

private def factor (z : ℂ) := f.phase * (1-(‖f.origin‖^2:ℝ)) / f.den z ^ 2

private theorem factor_norm (z : ℂ) : ‖f.factor z‖ = f.scaleAt z := by
  rw [factor,scaleAt,norm_div,norm_mul,norm_pow,f.unit,one_mul,
    ←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos f.gap]

theorem signed_jacobian (b : Bool) {z : ℂ} (h : ‖z‖ < 1) :
    |(fderiv ℝ (fun t => f.atZ (direct b t)) z).det| = f.scaleAt (direct b z)^2 := by
  have hz : ‖direct b z‖ < 1 := by rwa [direct_norm]
  have d : HasFDerivAt (fun t => f.atZ (direct b t))
      (signedMul b (f.factor (direct b z))) z :=
    ((f.jac hz).hasFDerivAt.restrictScalars ℝ).comp z
      (direct b).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  rw [d.fderiv,signed_det,f.factor_norm]

theorem signed_diff (b : Bool) {z : ℂ} (h : ‖z‖ < 1) :
    DifferentiableAt ℝ (fun t => f.atZ (direct b t)) z := by
  have hz : ‖direct b z‖ < 1 := by rwa [direct_norm]
  exact (((f.jac hz).hasFDerivAt.restrictScalars ℝ).comp z
      (direct b).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).differentiableAt

end Motion

theorem area_motion_measurable (f : Motion) (b : Bool) (E : Set ℂ) (hc : MeasurableSet E)
    (h : ∀ z ∈ E, ‖z‖ < 1) : hypArea ((fun z => f.atZ (direct b z)) '' E) = hypArea E := by
  let g := fun z => f.atZ (direct b z)
  have der : ∀ z ∈ E, HasFDerivWithinAt g (fderiv ℝ g z) E z :=
    fun z hz => (f.signed_diff b (h z hz)).hasFDerivAt.hasFDerivWithinAt
  have unit (z : ℂ) (hz : z ∈ E) : ‖direct b z‖ < 1 := by rw [direct_norm]; exact h z hz
  have inj : Set.InjOn g E := fun z hz w hw eq =>
    (direct b).injective (f.injective_at (unit z hz) (unit w hw) eq)
  unfold hypArea
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hc der inj]
  refine setLIntegral_congr_fun hc ?_
  filter_upwards with z hz
  unfold g
  rw [f.signed_jacobian b (h z hz),← ENNReal.ofReal_mul (sq_nonneg _),
    f.boundaryScale (unit z hz),direct_norm]
  have d := (f.scaleAt_pos (unit z hz)).ne'
  congr 1
  rw [mul_pow,← mul_div_assoc,div_mul_eq_div_div,mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero 2 d)]

theorem area_motion (f : Motion) (b : Bool) (E : Set ℂ) (hc : IsCompact E)
    (h : ∀ z ∈ E, ‖z‖ < 1) : hypArea ((fun z => f.atZ (direct b z)) '' E) = hypArea E :=
  area_motion_measurable f b E hc.measurableSet h

#print axioms Motion.signed_jacobian
#print axioms area_motion
end
end Klein.Stability.Tiles.Triangulation

