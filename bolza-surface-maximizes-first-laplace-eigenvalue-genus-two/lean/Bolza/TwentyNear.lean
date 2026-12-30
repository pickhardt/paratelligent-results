import TwentyShrink

/-! # A single mirror sends the outer part of a sector into the embedded disk -/
namespace Bolza.Quasi.Mirrors
open Triangle (a b)
noncomputable section
set_option maxHeartbeats 2100000

private theorem near_lengths (z : ℂ) :
    ‖(a : ℂ) - star z‖^2 = a^2 - 2 * a * z.re + ‖z‖^2 ∧
    ‖1 - (a : ℂ) * star z‖^2 = 1 - 2 * a * z.re + a^2 * ‖z‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.star_def,Complex.sub_re,
    Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.conj_im,Complex.one_re,Complex.one_im]
  constructor <;> ring

private theorem coeff_bounds : 0.41 ≤ a^2 ∧ a^2 ≤ 0.42 ∧ 0.64 ≤ a := by
  have eq : a^2 = b := Real.sq_sqrt Triangle.b_bounds.1.le
  have t : 0.41 ≤ a^2 ∧ a^2 ≤ 0.42 := by
    rw [eq]
    unfold b
    constructor <;> nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  exact ⟨t.1,t.2,le_of_sq_le_sq (by linarith only [t.1]) (Real.sqrt_nonneg _)⟩

private theorem sector_re {w : ℂ} (x : 0 < w.re) (y : 0 ≤ w.im) (ang : w.im ≤ b*w.re) :
    0.9 * ‖w‖ ≤ w.re := by
  have e : w.im ≤ 4/9 * w.re :=
    ang.trans (mul_le_mul_of_nonneg_right Triangle.b_bounds.2.le x.le)
  apply le_of_sq_le_sq _ x.le
  rw [mul_pow,Complex.sq_norm,Complex.normSq_apply]
  linarith only [pow_le_pow_left₀ y e 2,sq_nonneg w.re]

theorem near_circle {w : ℂ} (lo : 0.41 ≤ ‖w‖^2) (hi : ‖w‖ ≤ 0.76)
    (x : 0 < w.re) (y : 0 ≤ w.im) (ang : w.im ≤ b*w.re) :
    ‖circle w‖^2 ≤ 0.41 := by
  have d := norm_pos_iff.mpr (circle_den (show ‖w‖ < 1 by linarith only [hi]))
  rw [circle,norm_div,div_pow,div_le_iff₀ (pow_pos d 2),(near_lengths w).1,(near_lengths w).2]
  obtain ⟨a₁,a₂,a₃⟩ := coeff_bounds
  have t : 0.5 ≤ ‖w‖ := le_of_sq_le_sq (by linarith only [lo]) (norm_nonneg _)
  linarith only [a₂,t,sector_re x y ang,mul_le_mul_of_nonneg_right a₁ (sq_nonneg ‖w‖),
    mul_le_mul_of_nonneg_right a₃ x.le,mul_le_mul_of_nonneg_right hi (norm_nonneg w)]

#print axioms near_circle
end
end Bolza.Quasi.Mirrors
