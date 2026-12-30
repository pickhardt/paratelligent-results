import SixteenSheets

/-! # Differentiating the inverse height in Fermi coordinates

Polarizing the cylinder metric against the vertical vector identifies
the differential of height. The horizontal scale K drops out, so the
same computation works at every height. -/
namespace Bolza.Tube
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1800000

theorem normal_unit {L : ℂ →L[ℝ] ℂ} {K : ℝ}
    (metric : ∀ z : ℂ, ‖L z‖^2 = K^2 * z.re^2 + R^2 * z.im^2) :
    ‖(1/R) • L Complex.I‖ = 1 := by
  have hr : 0 < R := by norm_num [R]
  have h : ‖L Complex.I‖ = R := by
    apply (sq_eq_sq₀ (norm_nonneg _) hr.le).mp
    simpa using metric Complex.I
  rw [norm_smul, h, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hr.ne']

theorem normal_inner {L : ℂ →L[ℝ] ℂ} {K : ℝ}
    (metric : ∀ z : ℂ, ‖L z‖^2 = K^2 * z.re^2 + R^2 * z.im^2)
    (z : ℂ) : ⟪L Complex.I, L z⟫_ℝ = R^2 * z.im := by
  have h := metric (Complex.I + z)
  rw [map_add, norm_add_sq_real, metric, metric, Complex.add_re, Complex.add_im,
    Complex.I_re, Complex.I_im] at h
  linarith only [h]

theorem height_deriv {f b : ℂ → ℂ} {K : ℝ}
    (hf : ContDiffAt ℝ 1 f 0) (hb : ContDiffAt ℝ 1 b 0)
    (f0 : f 0 = 0) (b0 : b 0 = 0)
    (inverse : ∀ᶠ z in 𝓝 (0:ℂ), f (b z) = z)
    (metric : ∀ z : ℂ, ‖fderiv ℝ f 0 z‖^2 = K^2 * z.re^2 + R^2 * z.im^2)
    (t : ℝ) :
    HasFDerivAt (fun z => t + (b z).im)
      ((1/R) • innerSL ℝ ((1/R) • fderiv ℝ f 0 Complex.I)) 0 := by
  have df : HasFDerivAt f (fderiv ℝ f 0) (b 0) := by
    rw [b0]
    exact (hf.differentiableAt le_rfl).hasFDerivAt
  have db := (hb.differentiableAt le_rfl).hasFDerivAt
  have inv : f ∘ b =ᶠ[𝓝 0] fun z => id z + f 0 := by
    simpa only [Function.comp_def, f0, id_eq, add_zero, EventuallyEq] using inverse
  have di := (df.comp 0 db).unique (((hasFDerivAt_id (𝕜 := ℝ) (0:ℂ)).add_const (f 0)).congr_of_eventuallyEq inv)
  have pair (v : ℂ) : fderiv ℝ f 0 (fderiv ℝ b 0 v) = v :=
    DFunLike.congr_fun di v
  have eq : Complex.imCLM.comp (fderiv ℝ b 0) =
      (1/R) • innerSL ℝ ((1/R) • fderiv ℝ f 0 Complex.I) := by
    apply ContinuousLinearMap.ext
    intro v
    have h := normal_inner metric (fderiv ℝ b 0 v)
    rw [pair] at h
    rw [ContinuousLinearMap.comp_apply, Complex.imCLM_apply, ContinuousLinearMap.smul_apply,
      innerSL_apply, real_inner_smul_left, smul_eq_mul, h]
    have hr : R ≠ 0 := by norm_num [R]
    field_simp
    ring
  rw [← eq]
  exact (Complex.imCLM.hasFDerivAt.comp 0 db).const_add t

#print axioms normal_unit
#print axioms height_deriv
end Bolza.Tube
