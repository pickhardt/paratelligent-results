import VCayley
import VArea

/-! The Cayley transform pulls the upper half-plane area form back to
the disk area form. Transfer the local area formula along this map. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory _root_.Metric
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000

private theorem complex_det (a : ℂ) :
    |(((1 : ℂ →L[ℂ] ℂ).smulRight a).restrictScalars ℝ).det| = ‖a‖^2 := by
  let L := ((1 : ℂ →L[ℂ] ℂ).smulRight a).restrictScalars ℝ
  have h (w : ℂ) : (L : ℂ →ₗ[ℝ] ℂ) w = w * a := rfl
  change |L.det| = ‖a‖^2
  rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply,h,Complex.coe_basisOneI_repr,Complex.coe_basisOneI,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,one_mul,
    Complex.I_mul_re,Complex.I_mul_im]
  rw [show a.re * a.re - -a.im * a.im = ‖a‖^2 by
    rw [Complex.sq_norm,Complex.normSq_apply]; ring,abs_of_nonneg (sq_nonneg _)]

theorem upper_jacobian {z : ℂ} (h : ‖z‖ < 1) :
    |(fderiv ℝ upperPoint z).det| = (2/‖1-z‖^2)^2 := by
  rw [((upper_deriv h).hasFDerivAt.restrictScalars ℝ).fderiv,complex_det,
    norm_div,norm_mul,Complex.norm_I,mul_one,norm_pow]
  norm_num

theorem area_upper (E : Set ℂ) (hc : MeasurableSet E) (h : ∀ z ∈ E, ‖z‖ < 1) :
    (∫⁻ w in upperPoint '' E, ENNReal.ofReal (1/w.im^2) ∂volume) = hypArea E := by
  have der : ∀ z ∈ E, HasFDerivWithinAt upperPoint (fderiv ℝ upperPoint z) E z :=
    fun z hz => ((upper_diff (h z hz)).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have inj : Set.InjOn upperPoint E := fun z hz w hw => upper_injective (h z hz) (h w hw)
  unfold hypArea
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hc der inj]
  refine setLIntegral_congr_fun hc ?_
  filter_upwards with z hz
  rw [upper_jacobian (h z hz),← ENNReal.ofReal_mul (sq_nonneg _),upper_im]
  congr 1
  have n := norm_ne_zero_iff.mpr (upper_den_ne (h z hz))
  have d : 0 < 1 - ‖z‖^2 := by nlinarith only [h z hz,norm_nonneg z]
  field_simp
  ring

def UpperLocalArea (p : ℂ → KleinCurve) (ρ : Measure KleinCurve) :=
  ∀ x : ℂ, 0 < x.im → ∃ U : Set ℂ, IsOpen U ∧ x ∈ U ∧ U ⊆ {w | 0 < w.im} ∧
    ∀ E : Set ℂ, IsCompact E → E ⊆ U →
      ρ (p '' E) = ∫⁻ w in E, ENNReal.ofReal (1/w.im^2) ∂volume

theorem UpperLocalArea.disk {p : ℂ → KleinCurve} {ρ : Measure KleinCurve}
    (h : UpperLocalArea p ρ) : LocalArea (p ∘ upperPoint) ρ := by
  intro z hz
  obtain ⟨U,o,m,_,q⟩ := h _ (upper_pos hz)
  have cont := (upper_diff hz).continuousAt
  obtain ⟨V,sub,op,inV⟩ := _root_.mem_nhds_iff.mp (cont.preimage_mem_nhds (o.mem_nhds m))
  have hz' : z ∈ ball (0:ℂ) 1 := by simpa [mem_ball] using hz
  refine ⟨V ∩ ball (0:ℂ) 1,op.inter isOpen_ball,⟨inV,hz'⟩,Set.inter_subset_right,?_⟩
  intro E hc hV
  have ins (w : ℂ) (hw : w ∈ E) : ‖w‖ < 1 := by simpa [mem_ball] using (hV hw).2
  have inU : upperPoint '' E ⊆ U := Set.image_subset_iff.mpr fun _ hw => sub (hV hw).1
  have cp : IsCompact (upperPoint '' E) := hc.image_of_continuousOn fun w hw =>
    (upper_diff (ins w hw)).continuousAt.continuousWithinAt
  rw [Set.image_comp,q _ cp inU,area_upper E hc.measurableSet ins]

#print axioms upper_jacobian
#print axioms area_upper
#print axioms UpperLocalArea.disk
end
end Klein.Stability.Tiles.Triangulation
