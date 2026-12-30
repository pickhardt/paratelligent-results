import SixteenSheets
import Mathlib.Tactic.LinearCombination

/-! # The Fermi map to the upper half-plane

Write s = ℓ Re z and t = R Im z. At t = 0 the core lies on the
positive imaginary axis. Each fixed s parametrizes its orthogonal
semicircle of radius exp s. Translation of Re z by one therefore
corresponds to dilation by exp ℓ. The pullback of the half-plane
metric divides the Euclidean squared speed by the squared height.
-/
namespace Bolza.Tube
open Real
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 9000

def upper (ℓ : ℝ) (z : ℂ) : ℂ :=
  ⟨exp (ℓ*z.re) * sinh (R*z.im) / weight z.im, exp (ℓ*z.re) / weight z.im⟩

theorem upper_pos (ℓ : ℝ) (z : ℂ) : 0 < (upper ℓ z).im :=
  div_pos (exp_pos _) (weight_pos _)

theorem upper_smooth (ℓ : ℝ) : ContDiff ℝ 1 (upper ℓ) := by
  have he : ContDiff ℝ 1 (fun z : ℂ => exp (ℓ*z.re)) :=
    (contDiff_const.mul Complex.reCLM.contDiff).exp
  have ht : ContDiff ℝ 1 (fun z : ℂ => R*z.im) :=
    contDiff_const.mul Complex.imCLM.contDiff
  have hre : ContDiff ℝ 1 (fun z => (upper ℓ z).re) :=
    (he.mul ht.sinh).div ht.cosh (fun z => (weight_pos z.im).ne')
  have him : ContDiff ℝ 1 (fun z => (upper ℓ z).im) :=
    he.div ht.cosh (fun z => (weight_pos z.im).ne')
  have h := Complex.equivRealProdCLM.symm.contDiff.comp (hre.prodMk him)
  simpa only [Function.comp_def, Complex.equivRealProdCLM_symm_apply, Complex.re_add_im] using h

theorem upper_shift (ℓ : ℝ) (z : ℂ) : upper ℓ (z+1) = (exp ℓ : ℂ) * upper ℓ z := by
  rw [← Complex.real_smul]
  apply Complex.ext
  · simp only [Complex.smul_re, smul_eq_mul, upper, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, mul_add, add_zero, mul_one, exp_add]
    ring
  · simp only [Complex.smul_im, smul_eq_mul, upper, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, mul_add, add_zero, mul_one, exp_add]
    ring

private theorem metric_algebra (E S W a b : ℝ) (hw : W ≠ 0) (hc : W^2 = S^2+1) :
    (((E*a*S + E*(W*b))*W - E*S*(S*b)) / W^2)^2 +
      ((E*a*W - E*(S*b)) / W^2)^2 = (E/W)^2 * ((a*W)^2 + b^2) := by
  have c : (E*a*S + E*(W*b))*W - E*S*(S*b) = E*(a*S*W + b) := by
    linear_combination E*b*hc
  rw [c]
  calc
    _ = (E/W^2)^2 * ((a*W)^2 + b^2) * (S^2+1) := by ring
    _ = _ := by rw [← hc]; field_simp; ring

theorem upper_metric (ℓ : ℝ) (z v : ℂ) :
    ‖fderiv ℝ (upper ℓ) z v‖^2 =
      (upper ℓ z).im^2 * ((ℓ * weight z.im)^2*v.re^2 + R^2*v.im^2) := by
  let γ : ℝ → ℂ := fun t => z + t • v
  have h0 : γ 0 = z := by simp [γ]
  have hγ : HasDerivAt γ v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z
  have hu : HasFDerivAt (upper ℓ) (fderiv ℝ (upper ℓ) z) (γ 0) := by
    rw [h0]
    exact ((upper_smooth ℓ).differentiable le_rfl z).hasFDerivAt
  have d := hu.comp_hasDerivAt 0 hγ
  have dx := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 d
  have dy := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 d
  have he := ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hγ).const_mul ℓ).exp
  have ht := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hγ).const_mul R
  have hn : cosh (R*(γ 0).im) ≠ 0 := (cosh_pos _).ne'
  have x := dx.unique ((he.mul ht.sinh).div ht.cosh hn)
  have y := dy.unique (he.div ht.cosh hn)
  simp only [Complex.reCLM_apply,Complex.imCLM_apply,Function.comp_apply,h0] at x y
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, x, y, ← sq, ← sq]
  have m := metric_algebra (exp (ℓ*z.re)) (sinh (R*z.im)) (weight z.im)
    (ℓ*v.re) (R*v.im) (weight_pos _).ne' (cosh_sq _)
  refine m.trans ?_
  change _ = (exp (ℓ*z.re) / weight z.im)^2 * _
  ring

#print axioms upper_pos
#print axioms upper_smooth
#print axioms upper_shift
#print axioms upper_metric
end
end Bolza.Tube
