import NineteenJetCenter
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # The two orthogonal frames of a centered disk map

The coordinate gradients give the transpose of the differential.
After division by the conformal scale this transpose is an isometry.
It sends a radial vector to the radial gradient, while the forward
differential uses its inverse. No orientation convention is needed. -/

namespace Bolza.Quasi.Lens.DiskMap
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000
variable {Z : ℂ → ℂ} {z : ℂ} (d : DiskMap Z z)

/-- The real adjoint of the chart differential. -/
def transposeMap : ℂ →ₗ[ℝ] ℂ where
  toFun w := w.re • d.U + w.im • d.V
  map_add' w u := by
    simp only [Complex.add_re,Complex.add_im,add_smul]
    abel
  map_smul' t w := by
    simp only [Complex.smul_re,Complex.smul_im,RingHom.id_apply,smul_eq_mul,
      smul_add,mul_smul]

theorem normalized (hz : ‖z‖ < 1) :
    ∃ R : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ w : ℂ, w.re • d.U + w.im • d.V =
      ((1-‖z‖^2)/2 : ℝ) • R w := by
  let k := (1-‖z‖^2)/2
  have hk : 0 < k := half_pos (sub_pos.mpr
    (pow_lt_one₀ (norm_nonneg _) hz (by decide)))
  have norm (w : ℂ) : ‖d.transposeMap w‖ = k * ‖w‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hk.le (norm_nonneg _))).mp
    rw [← real_inner_self_eq_norm_sq,mul_pow,Complex.sq_norm,Complex.normSq_apply]
    change ⟪w.re • d.U + w.im • d.V,w.re • d.U + w.im • d.V⟫_ℝ = _
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      d.xx,d.xy,d.yx,d.yy,k]
    ring
  let r : ℂ →ₗᵢ[ℝ] ℂ := {
    toLinearMap := k⁻¹ • d.transposeMap
    norm_map' := by
      intro w
      change ‖k⁻¹ • d.transposeMap w‖ = _
      rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hk).le,norm,inv_mul_cancel_left₀ hk.ne'] }
  letI : FiniteDimensional ℝ ℂ := .of_fintype_basis Complex.basisOneI
  have surj : Function.Surjective r :=
    LinearMap.surjective_of_injective (f:=r.toLinearMap) r.injective
  refine ⟨LinearIsometryEquiv.ofSurjective r surj,fun w => ?_⟩
  change d.transposeMap w = k • (k⁻¹ • d.transposeMap w)
  rw [smul_smul,mul_inv_cancel₀ hk.ne',one_smul]

theorem radial_iso (hz : ‖z‖ < 1) :
    ∃ R : ℂ →ₗᵢ[ℝ] ℂ, d.G = R ((1-‖z‖^2) • z) := by
  obtain ⟨R,e⟩ := d.normalized hz
  refine ⟨R.toLinearIsometry,?_⟩
  change d.G = R _
  rw [map_smul,G]
  calc
    _ = (2:ℝ) • (z.re • d.U + z.im • d.V) := by module
    _ = _ := by rw [e,smul_smul]; ring_nf

private theorem component (A : ℂ →L[ℝ] ℝ) (U : ℂ)
    (jet : AtJet (fun p => A (Z p)) ⟨A z,U,0⟩)
    (dz : DifferentiableAt ℝ Z 0) (w : ℂ) :
    A (fderiv ℝ Z 0 w) = ⟪w,U⟫_ℝ := by
  have h : (chartJet (A ∘ Z)).g = U := congrArg Jet.g jet.2
  have fw : w.re • (1:ℂ) + w.im • Complex.I = w := by
    simp [Complex.real_smul]
  rw [← h,chartJet]
  simp only [dir,(A.hasFDerivAt.comp (0:ℂ) dz.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply,Complex.inner,Complex.mul_re,
    Complex.conj_re,Complex.conj_im]
  conv_lhs => rw [← fw,map_add,map_smul,map_smul,map_add,map_smul,map_smul]
  simp only [smul_eq_mul]
  ring

include d in
theorem tangent (hz : ‖z‖ < 1) :
    ∃ R : ℂ →ₗᵢ[ℝ] ℂ,
      HasFDerivAt Z (((1-‖z‖^2)/2 : ℝ) • R.toContinuousLinearMap) 0 := by
  obtain ⟨R,e⟩ := d.normalized hz
  have dz : DifferentiableAt ℝ Z 0 := by
    have x := Complex.ofRealCLM.differentiableAt.comp 0 (d.x.1.differentiableAt (by norm_num))
    have y := Complex.ofRealCLM.differentiableAt.comp 0 (d.y.1.differentiableAt (by norm_num))
    simpa [Function.comp_def] using x.add (y.mul_const Complex.I)
  have u := e 1
  have v := e Complex.I
  simp only [Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,zero_smul,one_smul,
    add_zero,zero_add] at u v
  refine ⟨R.symm.toLinearIsometry,?_⟩
  convert dz.hasFDerivAt using 1
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨t,rfl⟩ := R.surjective w
  apply Complex.ext
  · change (((1-‖z‖^2)/2 : ℝ) • R.symm (R t)).re = Complex.reCLM (fderiv ℝ Z 0 (R t))
    rw [component Complex.reCLM d.U d.x dz,u,real_inner_smul_right,R.inner_map_map,
      R.symm_apply_apply]
    rw [Complex.smul_re,smul_eq_mul]
    simp [Complex.inner]
  · change (((1-‖z‖^2)/2 : ℝ) • R.symm (R t)).im = Complex.imCLM (fderiv ℝ Z 0 (R t))
    rw [component Complex.imCLM d.V d.y dz,v,real_inner_smul_right,R.inner_map_map,
      R.symm_apply_apply]
    rw [Complex.smul_im,smul_eq_mul]
    simp [Complex.inner]

#print axioms normalized
#print axioms radial_iso
#print axioms tangent
end
end Bolza.Quasi.Lens.DiskMap
