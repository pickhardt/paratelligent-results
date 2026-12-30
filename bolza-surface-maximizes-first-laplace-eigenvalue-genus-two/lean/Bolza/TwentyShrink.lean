import NineteenTilesBase

/-! # Descent by reflection in the circular side of the Bolza triangle

The sign of the change in squared radius is determined by the Cartesian
side inequality. The same factorization gives a direct denominator check.
-/
namespace Bolza.Quasi.Mirrors
noncomputable section
set_option maxHeartbeats 2000000

open Triangle (a)

def circle (z : ℂ) := ((a : ℂ) - star z) / (1 - (a : ℂ) * star z)

variable {z : ℂ}

private theorem lengths (z : ℂ) :
    ‖(a : ℂ) - star z‖^2 = a^2 - 2 * a * z.re + ‖z‖^2 ∧
    ‖1 - (a : ℂ) * star z‖^2 = 1 - 2 * a * z.re + a^2 * ‖z‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.star_def,Complex.sub_re,
    Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.conj_im,Complex.one_re,Complex.one_im]
  constructor <;> ring

private theorem inside_sq (hz : ‖z‖ < 1) :
    ‖(a : ℂ) - star z‖^2 < ‖1 - (a : ℂ) * star z‖^2 := by
  rw [(lengths z).1,(lengths z).2]
  have h : 0 < 1-a^2 := by
    rw [show a^2 = Triangle.b from Real.sq_sqrt Triangle.b_bounds.1.le]
    linarith only [Triangle.b_bounds.2]
  have k := sub_pos.mpr (pow_lt_one₀ (norm_nonneg z) hz (by decide : 2 ≠ 0))
  linarith only [mul_pos h k]

theorem circle_den (hz : ‖z‖ < 1) : 1 - (a : ℂ) * star z ≠ 0 := by
  have h := inside_sq hz
  intro e
  rw [e,norm_zero] at h
  linarith only [h,sq_nonneg ‖(a : ℂ) - star z‖]

theorem circle_inside (hz : ‖z‖ < 1) : ‖circle z‖ < 1 := by
  rw [circle,norm_div,div_lt_iff₀ (norm_pos_iff.mpr (circle_den hz)),one_mul]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (inside_sq hz)

theorem circle_shorter (hz : ‖z‖ < 1) (b : a * (1 + ‖z‖^2) < 2 * z.re) :
    ‖circle z‖ < ‖z‖ := by
  rw [circle,norm_div,div_lt_iff₀ (norm_pos_iff.mpr (circle_den hz))]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow,(lengths z).1,(lengths z).2]
  have h : 0 < a := Real.sqrt_pos.mpr Triangle.b_bounds.1
  have k := sub_pos.mpr (pow_lt_one₀ (norm_nonneg z) hz (by decide : 2 ≠ 0))
  linarith only [mul_pos (mul_pos h k) (sub_pos.mpr b)]

theorem circle_involution (hz : ‖z‖ < 1) : circle (circle z) = z := by
  have d := circle_den (z:=star z) (by rw [norm_star]; exact hz)
  rw [star_star,mul_comm] at d
  rw [circle,div_eq_iff (circle_den (circle_inside hz)),circle,star_div₀,star_sub,star_sub,
    star_mul,star_star,star_one,show star (a : ℂ) = a from Complex.conj_ofReal _]
  field_simp
  ring

theorem circle_fixes_iff (hz : ‖z‖ < 1) :
    circle z = z ↔ 2 * z.re = a * (1 + ‖z‖^2) := by
  rw [circle,div_eq_iff (circle_den hz),← Complex.ofReal_inj,← Complex.add_conj,
    Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_one,Complex.sq_norm,← Complex.mul_conj,
    Complex.star_def]
  constructor <;> intro e <;> linear_combination -e

theorem circle_zero : circle 0 = a := by simp [circle]

#print axioms circle_inside
#print axioms circle_shorter
#print axioms circle_involution
#print axioms circle_fixes_iff
end
end Bolza.Quasi.Mirrors
