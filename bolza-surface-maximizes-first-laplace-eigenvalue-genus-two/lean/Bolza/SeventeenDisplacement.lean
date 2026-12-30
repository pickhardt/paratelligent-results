import SeventeenCayley
import GeoDiskRadius

/-! # Displacement under a hyperbolic dilation

The Cayley factors in the squared distance cancel the two metric
defects. In half-plane coordinates the excess over the translation
length is a nonnegative multiple of the squared horizontal offset.
In particular the imaginary axis attains the lower bound. -/
namespace Bolza.Tube
open Bolza.PeriodDisk Real
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 9000

private theorem cayley_difference {a η u v : ℂ} (ha : 0 < a.im) (he : ‖η‖ = 1)
    (hu : 0 < u.im) (hv : 0 < v.im) :
    ‖cayley a η u - cayley a η v‖^2 =
      ‖u-v‖^2 * (4 * a.im^2) / (‖u-star a‖^2 * ‖v-star a‖^2) := by
  have num : ‖a-star a‖^2 = 4 * a.im^2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have diff : cayley a η u - cayley a η v =
      η * (((u-v)*(a-star a)) / ((u-star a)*(v-star a))) := by
    have du := cayley_denom ha hu
    have dv := cayley_denom ha hv
    rw [cayley,cayley,← mul_sub, div_sub_div _ _ du dv]
    congr 2
    ring
  rw [diff,norm_mul,he,one_mul,norm_div,norm_mul,norm_mul,div_pow,mul_pow,mul_pow,num]

theorem cayley_coshDist {a η u v : ℂ} (ha : 0 < a.im) (he : ‖η‖ = 1)
    (hu : 0 < u.im) (hv : 0 < v.im) :
    coshDist (cayley a η u) (cayley a η v) =
      1 + ‖u-v‖^2 / (2*u.im*v.im) := by
  have du := norm_ne_zero_iff.mpr (cayley_denom ha hu)
  have dv := norm_ne_zero_iff.mpr (cayley_denom ha hv)
  rw [coshDist, cayley_difference ha he hu hv, cayley_defect ha he hu, cayley_defect ha he hv]
  congr 1
  generalize ‖u-star a‖ = U at du ⊢
  generalize ‖v-star a‖ = V at dv ⊢
  field_simp
  ring

theorem displacement_formula {a η u : ℂ} (ha : 0 < a.im) (he : ‖η‖ = 1)
    (hu : 0 < u.im) (ℓ : ℝ) :
    coshDist (cayley a η u) (cayley a η ((exp ℓ : ℂ)*u)) =
      cosh ℓ + (u.re*(1-exp ℓ))^2 / (2*exp ℓ*u.im^2) := by
  have hv : 0 < ((exp ℓ : ℂ)*u).im := by
    rw [← Complex.real_smul, Complex.smul_im, smul_eq_mul]
    exact mul_pos (exp_pos _) hu
  rw [cayley_coshDist ha he hu hv, Complex.sq_norm, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, ← Complex.real_smul, Complex.smul_re, Complex.smul_im,
    smul_eq_mul, smul_eq_mul, Real.cosh_eq, Real.exp_neg]
  have hx := exp_pos ℓ
  field_simp
  ring

theorem displacement {a η u : ℂ} (ha : 0 < a.im) (he : ‖η‖ = 1)
    (hu : 0 < u.im) (ℓ : ℝ) :
    cosh ℓ ≤ coshDist (cayley a η u) (cayley a η ((exp ℓ : ℂ)*u)) := by
  rw [displacement_formula ha he hu]
  exact le_add_of_nonneg_right (by positivity)

theorem displacement_axis {a η : ℂ} (ha : 0 < a.im) (he : ‖η‖ = 1) (ℓ : ℝ) :
    coshDist (cayley a η Complex.I) (cayley a η ((exp ℓ : ℂ)*Complex.I)) = cosh ℓ := by
  rw [displacement_formula ha he (by simp : 0 < Complex.I.im),
    Complex.I_re, zero_mul, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero]

#print axioms cayley_coshDist
#print axioms displacement
#print axioms displacement_axis
end
end Bolza.Tube
