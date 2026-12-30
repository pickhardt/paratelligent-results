import WAreaLens

/-! # A center seen through two overlapping cutoff disks

Either disk may have squared radius up to 0.23. This is needed when the
reference disk is selected by the center of the evaluation ball, while
the neighboring disk is selected at a different point in that ball. -/
namespace Bolza.Quasi.Mirrors.Broad
open Metric Tube
open Triangle (a b)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000

theorem reach_bound {z r v : ℂ} (hz : ‖z‖^2 ≤ 0.23) (hr : ‖r‖ = 1)
    (hv : v ∈ ball (0:ℂ) 1) (hw : ‖shift z r v‖^2 ≤ 0.23) :
    ‖v‖ ≤ 0.79 := by
  have a : ‖z‖ ≤ 0.48 := by nlinarith
  have b : z ∈ ball (0:ℂ) 1 := by rw [mem_ball,dist_zero_right]; linarith
  have c : ‖v‖ < 1 := by simpa [mem_ball] using hv
  have gap : 0 ≤ 1-‖z‖*‖v‖ :=
    sub_nonneg.mpr ((mul_le_of_le_one_right (norm_nonneg z) c.le).trans (by linarith))
  have d : 1 - ‖z‖*‖v‖ ≤ ‖1-star z*v‖ := by
    simpa only [norm_one,norm_mul,norm_star] using norm_sub_norm_le (1:ℂ) (star z*v)
  have e := shift_defect b hr hv
  have den := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (shift_denom b hv))
  have key : (1-0.23)*(1-‖z‖*‖v‖)^2 ≤ (1-‖z‖^2)*(1-‖v‖^2) := by
    apply le_trans _ ((eq_div_iff den.ne').mp e).le
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ gap d 2) (sq_nonneg _) (by linarith)
  have lin : ‖v‖-‖z‖ ≤ 0.48*(1-‖z‖*‖v‖) := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [key,sq_nonneg (1-‖z‖*‖v‖)]
  linarith only [lin,mul_le_mul_of_nonneg_right a (show 0 ≤ 1-0.48*‖v‖ by linarith)]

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

theorem near_circle {w : ℂ} (lo : 0.41 ≤ ‖w‖^2) (hi : ‖w‖ ≤ 0.79)
    (x : 0 < w.re) (y : 0 ≤ w.im) (ang : w.im ≤ b*w.re) :
    ‖circle w‖^2 ≤ 0.41 := by
  have d := norm_pos_iff.mpr (circle_den (show ‖w‖ < 1 by linarith only [hi]))
  rw [circle,norm_div,div_pow,div_le_iff₀ (pow_pos d 2),(near_lengths w).1,(near_lengths w).2]
  obtain ⟨a₁,a₂,a₃⟩ := coeff_bounds
  have t : 0.5 ≤ ‖w‖ := le_of_sq_le_sq (by linarith only [lo]) (norm_nonneg _)
  linarith only [a₂,t,sector_re x y ang,mul_le_mul_of_nonneg_right a₁ (sq_nonneg ‖w‖),
    mul_le_mul_of_nonneg_right a₃ x.le,mul_le_mul_of_nonneg_right hi (norm_nonneg w)]

#print axioms near_circle
#print axioms reach_bound
end
end Bolza.Quasi.Mirrors.Broad
