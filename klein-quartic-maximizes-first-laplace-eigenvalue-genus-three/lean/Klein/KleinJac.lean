import XGeometry
import VJac
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! # Hyperbolic area of the developed half-collar

Viewing a strip point as a complex number allows the planar
change-of-variables theorem to be applied without a normalization
constant. The axial and transverse derivatives are quarter turns
of one another, so the determinant is the squared axial speed. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open scoped Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 38000
variable {g : ℝ}
open MeasureTheory
open scoped ENNReal
set_option synthInstance.maxHeartbeats 160000

private def planar (L : StripPoint →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ :=
  L.comp Complex.equivRealProdCLM.toContinuousLinearMap

private theorem planar_det (L : StripPoint →L[ℝ] ℂ) (h : L sy = Complex.I * L sx) :
    |(planar L).det| = ‖L sx‖^2 := by
  have a : (planar L : ℂ →ₗ[ℝ] ℂ) 1 = L sx := rfl
  have b : (planar L : ℂ →ₗ[ℝ] ℂ) Complex.I = L sy := rfl
  rw [ContinuousLinearMap.det,←LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply,Complex.coe_basisOneI_repr,Complex.coe_basisOneI,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,a,b,h,Complex.I_mul_re,
    Complex.I_mul_im]
  rw [show (L sx).re * (L sx).re - -(L sx).im * (L sx).im = ‖L sx‖^2 by
    rw [Complex.sq_norm,Complex.normSq_apply]; ring,abs_of_nonneg (sq_nonneg _)]

private theorem jac_cancel (q : Tube) (g : ℝ) (p : StripPoint) (hp : p ∈ rect) :
    ENNReal.ofReal |(planar (fderiv ℝ q.F p)).det| *
      ENNReal.ofReal (4/(1-‖q.F p‖^2)^2) = jac (collar g) p := by
  rw [planar_det _ (q.cr p hp).self_of_nhds,q.metric p hp,←ENNReal.ofReal_mul (sq_nonneg _)]
  have k : 1-‖q.F p‖^2 ≠ 0 := by
    have l := q.inside p
    nlinarith only [l,norm_nonneg (q.F p)]
  unfold jac factor
  apply congrArg ENNReal.ofReal
  change ((Real.cos p.2)⁻¹ * ((1-‖q.F p‖^2)/2))^2 * (4/(1-‖q.F p‖^2)^2) =
    ((Real.cos p.2)⁻¹)^2
  have cancel (z : ℝ) (hz : z ≠ 0) : (z/2)^2 * (4/z^2) = 1 := by
    field_simp
    ring
  rw [mul_pow,mul_assoc,cancel _ k,mul_one]

private theorem area_chart (q : Tube) (g : ℝ) (E : Set (ℝ × ℝ)) (hm : MeasurableSet E)
    (hs : E ⊆ Set.Ioc 0 (mark 18) ×ˢ Set.Ioc 0 width) (hi : Set.InjOn q.F E) :
    hypArea (q.F '' E) = ((rectangle (collar g)).withDensity (jac (collar g))) E := by
  let e := Complex.measurableEquivRealProd
  let A := e ⁻¹' E
  let f := q.F ∘ e
  let J := fun z => planar (fderiv ℝ q.F (e z))
  have ha : MeasurableSet A := hm.preimage e.measurable
  have he : f '' A = q.F '' E := by
    rw [show f = q.F ∘ e from rfl,Set.image_comp,show A = e ⁻¹' E from rfl,
      Set.image_preimage_eq _ e.surjective]
  have inj : Set.InjOn f A := fun _ hz _ hw h => e.injective (hi hz hw h)
  have der : ∀ z ∈ A, HasFDerivWithinAt f (J z) A z := by
    intro z _
    exact ((q.smooth.differentiable (by norm_num) (e z)).hasFDerivAt.comp z
      Complex.equivRealProdCLM.toContinuousLinearMap.hasFDerivAt).hasFDerivWithinAt
  have sub : E ⊆ Set.Ioc 0 (collar g).L ×ˢ Set.Ioc 0 (collar g).R := hs
  rw [←he,hypArea,lintegral_image_eq_lintegral_abs_det_fderiv_mul volume ha der inj,
    withDensity_apply _ hm,rectangle,Measure.prod_restrict,Measure.restrict_restrict_of_subset sub]
  refine Eq.trans ?_ (Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
    e.measurableEmbedding (jac (collar g)) E)
  refine setLIntegral_congr_fun ha ?_
  filter_upwards with z hz
  have h := hs (show e z ∈ E from hz)
  exact jac_cancel q g (e z) ⟨Set.Ioc_subset_Icc_self h.1,Set.Ioc_subset_Icc_self h.2⟩

theorem tube_area_measurable (g : ℝ) (E : Set (ℝ × ℝ)) (hm : MeasurableSet E)
    (hs : E ⊆ Set.Ioc 0 (mark 18) ×ˢ Set.Ioc 0 width) (hi : Set.InjOn tube.F E) :
    hypArea (tube.F '' E) = ((rectangle (collar g)).withDensity (jac (collar g))) E :=
  area_chart tube g E hm hs hi

theorem tube_area (g : ℝ) (E : Set (ℝ × ℝ)) (hc : IsCompact E)
    (hs : E ⊆ Set.Ioc 0 (mark 18) ×ˢ Set.Ioc 0 width) (hi : Set.InjOn tube.F E) :
    hypArea (tube.F '' E) = ((rectangle (collar g)).withDensity (jac (collar g))) E :=
  tube_area_measurable g E hc.measurableSet hs hi

#print axioms tube_area_measurable
#print axioms tube_area
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
