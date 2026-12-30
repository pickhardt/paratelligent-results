import LPatch
namespace Klein.Spline.Deck
open MeasureTheory Real Torus Axis
open scoped ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000

namespace Patches
open Set

theorem det_apply (D : Plane →L[ℝ] Plane) :
    D.det = (D (1,0)).1 * (D (0,1)).2 - (D (0,1)).1 * (D (1,0)).2 := by
  change LinearMap.det D.toLinearMap = _
  rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ),Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

theorem large {ell : ℝ} (he : 3.92932 < ell) : 24 < cosh ell := by
  have h : cosh (2*1.9632) ≤ cosh ell := cosh_le_cosh.mpr
    (by rw [abs_of_pos (by norm_num : (0:ℝ) < 2*1.9632)]; linarith [le_abs_self ell])
  rw [cosh_two_mul,sinh_sq] at h
  nlinarith only [h,Torus.bottom]

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {ell : ℝ}

namespace Patch
variable (b : Patch ell) (u : Projection μ ell)
def jacobian (p : Plane) := |(fderiv ℝ b.φ p).det| * density (b.φ p)

theorem integrate {h : Plane → ℝ} (ch : Continuous h) :
    (∫ x, b.push u h x ∂μ) = ∫ p, h p * b.jacobian p ∂square := by
  letI : Measure.IsAddHaarMeasure (volume : Measure Plane) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  have eq : (∫ x, b.push u h x ∂μ) = ∫ x in b.region u, b.push u h x ∂μ := by
    rw [← integral_indicator (b.image u)]
    simp only [push,indicator_indicator,inter_self]
  have sm : ∀ p ∈ Q, HasFDerivWithinAt b.φ (fderiv ℝ b.φ p) Q p :=
    fun p _ => (b.smooth p).hasFDerivAt.hasFDerivWithinAt
  rw [eq,region,f,image_comp,u.volumeLaw _ (compact.image b.cont) (b.embed u),
    integral_map u.measurable.aemeasurable (b.push_meas u ch).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul measurable_weight
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_image_eq_integral_abs_det_fderiv_smul volume compact.measurableSet sm b.injective,
    square_eq]
  apply setIntegral_congr_fun compact.measurableSet
  intro p hp
  have e : b.push u h (u.proj (b.φ p)) = h p := b.push_apply u h hp
  simp only [e,smul_eq_mul,weight,ENNReal.toReal_ofReal (show 0 ≤ density (b.φ p) from Real.sqrt_nonneg _),jacobian]
  ring

#print axioms integrate
end Patch

end Patches
end
end Klein.Spline.Deck
