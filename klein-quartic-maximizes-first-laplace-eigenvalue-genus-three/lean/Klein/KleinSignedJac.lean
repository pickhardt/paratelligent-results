import KleinJac
import KleinDistance

/-! # Hyperbolic area of the full signed collar

The change from signed normal distance r to conformal height has
derivative 1 / cosh r. Each conformal direction contributes a factor
cosh r to hyperbolic length. The resulting area density is cosh r. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open scoped Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 38000
variable {g : ℝ}
open MeasureTheory Real
open scoped ENNReal
set_option synthInstance.maxHeartbeats 160000
open private planar from KleinJac
open private factor_W from XStripMap

namespace Signed

private theorem strict_height {r : ℝ} (h : |r| ≤ 0.98) :
    |arctan (sinh r)| < 1 := by
  have a : 0 ≤ arctan 0.1 := by
    rw [← arctan_zero]
    exact arctan_le_arctan (by norm_num)
  have b := le_tan a (arctan_lt_pi_div_two _)
  rw [tan_arctan] at b
  have e : arctan 1.146 ≤ arctan 1 + arctan 0.1 := by
    rw [arctan_add (by norm_num : (1:ℝ)*0.1 < 1)]
    exact arctan_le_arctan (by norm_num)
  rw [arctan_one] at e
  have m : arctan 1.146 < 1 := by linarith only [e,b,pi_lt_d2]
  obtain ⟨l,u⟩ := abs_le.mp (sinh_strip_bound h)
  exact abs_lt.mpr ⟨(neg_lt_neg m).trans_le (by rw [← arctan_neg]; exact arctan_le_arctan l),
    (arctan_le_arctan u).trans_lt m⟩

private def rectified (p : StripPoint) : StripPoint := (p.1,arctan (sinh p.2))
def disk := W ∘ rectified

private theorem rectified_diff (p : StripPoint) :
    HasFDerivAt rectified
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (((1 : ℝ →L[ℝ] ℝ).smulRight (1/cosh p.2)).comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) p :=
  hasFDerivAt_fst.prodMk ((StripField.height p.2).hasFDerivAt.comp p hasFDerivAt_snd)

theorem disk_diff (p : StripPoint) : DifferentiableAt ℝ disk p :=
  (W_smooth.differentiable (by norm_num) _).comp p (rectified_diff p).differentiableAt

private theorem columns (p : StripPoint) (h : |p.2| ≤ 0.98) :
    fderiv ℝ disk p sx = fderiv ℝ W (rectified p) sx ∧
      fderiv ℝ disk p sy = (1/cosh p.2) • (Complex.I * fderiv ℝ disk p sx) := by
  have k : |(rectified p).2| < 1 := strict_height h
  have m : fderiv ℝ W (rectified p) sy = Complex.I * fderiv ℝ W (rectified p) sx := by
    rw [W_deriv k,W_deriv k]
    simp [Strip.argument_apply,sx,sy]
  rw [disk,fderiv_comp p (W_smooth.differentiable (by norm_num) _) (rectified_diff p).differentiableAt,
    (rectified_diff p).fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.one_apply]
  have e : (ContinuousLinearMap.fst ℝ ℝ ℝ sy,
      ContinuousLinearMap.snd ℝ ℝ ℝ sy • (1/cosh p.2)) = (1/cosh p.2) • sy := by
    change (0,(1:ℝ) • (1/cosh p.2)) = _
    simp [sy,Prod.smul_mk]
  have a : (ContinuousLinearMap.fst ℝ ℝ ℝ sx,
      ContinuousLinearMap.snd ℝ ℝ ℝ sx • (1/cosh p.2)) = sx := by
    change (1,(0:ℝ) • (1/cosh p.2)) = _
    simp [sx]
  rw [a,e,map_smul,m]
  exact ⟨rfl,rfl⟩

private theorem axial_speed (p : StripPoint) (h : |p.2| ≤ 0.98) :
    ‖fderiv ℝ disk p sx‖ = cosh p.2 * factor (disk p) := by
  let x := rectified p
  have a : |x.2| < 1 := strict_height h
  have b : cos x.2 = 1 / cosh p.2 := by
    change cos (arctan (sinh p.2)) = _
    rw [cos_arctan,show 1 + sinh p.2 ^ 2 = cosh p.2 ^ 2 by linarith only [sinh_sq p.2],
      sqrt_sq (cosh_pos _).le]
  have m : (Strip.E x).re = ‖Strip.E x‖ * (1 / cosh p.2) := by
    rw [← b,Strip.E,Strip.height_core a.le,Complex.exp_re,Complex.norm_exp]
    simp [Strip.argument_apply]
  have s : Strip.argument sx = 1 := by simp [Strip.argument_apply,sx]
  rw [(columns p h).1]
  change ‖fderiv ℝ W x sx‖ = cosh p.2 * factor (W x)
  rw [W_deriv a,s,one_mul,norm_div,norm_mul,norm_pow,factor_W,m,
    show ‖(2:ℂ)‖ = 2 by norm_num,←mul_div_assoc]
  congr 1
  have nz := (cosh_pos p.2).ne'
  field_simp

private theorem scaled_det (L : StripPoint →L[ℝ] ℂ) {r : ℝ} (hr : 0 ≤ r)
    (h : L sy = r • (Complex.I * L sx)) :
    |(planar L).det| = r * ‖L sx‖^2 := by
  have a : (planar L : ℂ →ₗ[ℝ] ℂ) 1 = L sx := rfl
  have b : (planar L : ℂ →ₗ[ℝ] ℂ) Complex.I = L sy := rfl
  rw [ContinuousLinearMap.det,←LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply,Complex.coe_basisOneI_repr,Complex.coe_basisOneI,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,a,b,h,Complex.smul_re,
    Complex.smul_im,smul_eq_mul,Complex.I_mul_re,Complex.I_mul_im]
  rw [show (L sx).re * (r*(L sx).re) - (r * -(L sx).im) * (L sx).im = r * ‖L sx‖^2 by
    rw [Complex.sq_norm,Complex.normSq_apply]; ring,abs_of_nonneg (by positivity)]

theorem density (p : StripPoint) (hp : |p.2| ≤ 0.98) :
    ENNReal.ofReal |(planar (fderiv ℝ disk p)).det| *
      ENNReal.ofReal (4/(1-‖disk p‖^2)^2) = fullJac p := by
  have cp := cosh_pos p.2
  rw [scaled_det _ (by positivity) (columns p hp).2,axial_speed p hp,
    ←ENNReal.ofReal_mul (by positivity)]
  have k : 1-‖disk p‖^2 ≠ 0 := by
    have l : ‖disk p‖ < 1 := W_inside _
    nlinarith only [l,norm_nonneg (disk p)]
  unfold fullJac factor
  apply congrArg ENNReal.ofReal
  have cancel (z : ℝ) (hz : z ≠ 0) : (z/2)^2 * (4/z^2) = 1 := by
    field_simp
    ring
  rw [mul_pow,mul_assoc,mul_assoc,cancel _ k,mul_one]
  field_simp
  rw [sq]

theorem disk_area (E : Set (ℝ × ℝ)) (hm : MeasurableSet E)
    (hs : E ⊆ Set.Ioc 0 (mark 18) ×ˢ Set.Ioc (-0.98:ℝ) 0.98) (hi : Set.InjOn disk E) :
    hypArea (disk '' E) = ((fullRectangle (mark 18)).withDensity fullJac) E := by
  let e := Complex.measurableEquivRealProd
  let A := e ⁻¹' E
  let f := disk ∘ e
  let J := fun z => planar (fderiv ℝ disk (e z))
  have ha : MeasurableSet A := hm.preimage e.measurable
  have he : f '' A = disk '' E := by
    rw [show f = disk ∘ e from rfl,Set.image_comp,show A = e ⁻¹' E from rfl,
      Set.image_preimage_eq _ e.surjective]
  have inj : Set.InjOn f A := fun _ hz _ hw h => e.injective (hi hz hw h)
  have der : ∀ z ∈ A, HasFDerivWithinAt f (J z) A z := by
    intro z _
    exact ((disk_diff (e z)).hasFDerivAt.comp z
      Complex.equivRealProdCLM.toContinuousLinearMap.hasFDerivAt).hasFDerivWithinAt
  rw [←he,hypArea,lintegral_image_eq_lintegral_abs_det_fderiv_mul volume ha der inj,
    withDensity_apply _ hm,fullRectangle,Measure.prod_restrict,Measure.restrict_restrict_of_subset hs]
  refine Eq.trans ?_ (Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
    e.measurableEmbedding fullJac E)
  refine setLIntegral_congr_fun ha ?_
  filter_upwards with z hz
  have h := hs (show e z ∈ E from hz)
  exact density (e z) (abs_le.mpr (Set.Ioc_subset_Icc_self h.2))

end Signed

theorem signed_area (E : Set (ℝ × ℝ)) (hc : IsCompact E)
    (hs : E ⊆ Set.Ioc 0 (mark 18) ×ˢ Set.Ioc (-0.98:ℝ) 0.98)
    (hi : Set.InjOn (fun p : ℝ × ℝ => pointR p.1 p.2) E) :
    hypArea ((fun p : ℝ × ℝ => pointR p.1 p.2) '' E) =
      ((fullRectangle (mark 18)).withDensity fullJac) E := by
  have i : Set.InjOn Signed.disk E := by
    intro x hx y hy h
    exact hi hx hy (congrArg anchor.atZ h)
  have c : Continuous Signed.disk := continuous_iff_continuousAt.mpr
    (fun x => (Signed.disk_diff x).continuousAt)
  have j : ∀ z ∈ Signed.disk '' E, ‖z‖ < 1 := by
    rintro _ ⟨p,_,rfl⟩
    exact W_inside _
  change hypArea (((fun z => anchor.atZ (direct true z)) ∘ Signed.disk) '' E) = _
  rw [Set.image_comp,area_motion anchor true _ (hc.image c) j]
  exact Signed.disk_area E hc.measurableSet hs i

#print axioms signed_area
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
