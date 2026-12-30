import GAreaJac
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! # Recovering the Beltrami factor from complex linearity

For the deformed complex structure, multiplication by i sends
1 − b to i(1 + b). Evaluating the intertwining equation on this
single vector determines the anti-linear part of the differential.
Changing the source frame rotates the coefficient by the inverse
square of the frame phase. -/
namespace Bolza.Quasi.Surface
open Complex (I)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000

def belJ (b z : ℂ) : ℂ :=
  I * (1 + ((‖b‖^2 : ℝ) : ℂ)) * (1 - ((‖b‖^2 : ℝ) : ℂ))⁻¹ * z +
    (I*2 * (1 - ((‖b‖^2 : ℝ) : ℂ))⁻¹) * b * star z

private theorem belJ_axis (b : ℂ) (hb : ‖b‖ < 1) : belJ b (1-b) = I*(1+b) := by
  have d : 0 < 1 - ‖b‖^2 := by nlinarith [norm_nonneg b]
  have n : 1 - (‖b‖ : ℂ)^2 ≠ 0 := by exact_mod_cast d.ne'
  have h : b * star b = (‖b‖ : ℂ)^2 := Complex.mul_conj' b
  rw [belJ,Complex.ofReal_pow,star_sub,star_one]
  field_simp
  rw [Complex.star_def] at h
  linear_combination -2*I*h

private theorem real_parts (F : ℂ →L[ℝ] ℂ) (z : ℂ) :
    F z = ((F 1 - I * F I)/2) * z + ((F 1 + I * F I)/2) * star z := by
  have e : z.re • (1:ℂ) + z.im • I = z := by
    rw [Complex.real_smul,Complex.real_smul,mul_one,Complex.re_add_im]
  conv_lhs => rw [← e,map_add,map_smul,map_smul]
  apply Complex.ext <;>
    simp [Complex.star_def,Complex.real_smul,Complex.mul_re,Complex.mul_im,
      div_eq_mul_inv] <;> ring

theorem bel_factor (F : ℂ →L[ℝ] ℂ) (b : ℂ) (hb : ‖b‖ < 1)
    (inter : ∀ z : ℂ, F (belJ b z) = I * F z) (z : ℂ) :
    F z = ((F 1 - I * F I)/2) * (z + b * star z) := by
  let A := (F 1 - I * F I)/2
  let B := (F 1 + I * F I)/2
  have formula (v : ℂ) : F v = A * v + B * star v := real_parts F v
  have e := inter (1-b)
  rw [belJ_axis _ hb,formula,formula,star_mul',star_add,star_sub,star_one,
    show star I = -I from Complex.conj_I] at e
  have eq : B = A * b := by
    apply mul_left_cancel₀ (show (2:ℂ)*I ≠ 0 from mul_ne_zero (by norm_num) Complex.I_ne_zero)
    linear_combination -e
  change F z = A * _
  rw [formula,eq]
  ring

theorem belJ_frame (μ w : ℂ) (hw : ‖w‖ = 1) (v : ℂ) :
    w * belJ ((w^2)⁻¹ * μ) v = belJ μ (w * v) := by
  have nz : w ≠ 0 := norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero)
  have e : w * ((w^2)⁻¹ * μ) = μ * star w := by
    rw [show star w = w⁻¹ from (Complex.inv_eq_conj hw).symm]
    field_simp
    ring
  rw [belJ,belJ,norm_mul,norm_inv,norm_pow,hw,one_pow,inv_one,one_mul,star_mul']
  linear_combination I*2*(1-((‖μ‖^2 : ℝ) : ℂ))⁻¹ * star v * e

theorem bel_factor_frame (F : ℂ →L[ℝ] ℂ) (μ k w : ℂ) (push : ℂ → ℂ)
    (hμ : ‖μ‖ < 1) (hw : ‖w‖ = 1) (rel : ∀ v, F v = k * push (w*v))
    (inter : ∀ v, push (belJ μ v) = I * push v) (z : ℂ) :
    F z = ((F 1 - I * F I)/2) * (z + (w^2)⁻¹ * μ * star z) := by
  apply bel_factor
  · rwa [norm_mul,norm_inv,norm_pow,hw,one_pow,inv_one,one_mul]
  · intro v
    rw [rel,rel,belJ_frame _ _ hw,inter]
    ring

#print axioms bel_factor
#print axioms belJ_frame
#print axioms bel_factor_frame
end
end Bolza.Quasi.Surface
