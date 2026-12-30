import HTransition
import WCutoffLens

/-! Metric cancellation in the oriented frame. -/
namespace Bolza.Quasi.Weight
open Metric Poincare
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000

theorem Aligned.star_pair {a b : ℂ} (h : Aligned a b) : Aligned (star a) (star b) := by
  rcases h with e|⟨i,w,u,R,a,b,c,d,rfl,rfl⟩
  · exact Or.inl (congrArg star e)
  exact Or.inr ⟨i,w,u,R.trans Complex.conjLIE,a,b,c,d,rfl,rfl⟩

theorem cancel_metric {b r : ℂ} (h : b ∈ ball (0:ℂ) 1) (hr : ‖r‖ = 1)
    (u v : ℂ) (B : ℂ) :
    (r / gap b * v)^2 * star (u * (r^2 * ((((1-‖b‖^2)^2/4 : ℝ) : ℂ) * star B))) =
      star u * B * v^2 / 4 := by
  have e : (r * star r) = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hr]; norm_num
  have a : gap b = ((1-‖b‖^2 : ℝ) : ℂ) := by
    rw [gap,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_sub,Complex.ofReal_one]
  have n := gap_ne (show ‖b‖ < 1 by simpa only [mem_ball,dist_zero_right] using h)
  rw [star_mul',star_mul',star_pow,star_mul',star_star,
    Complex.ofReal_div,Complex.ofReal_pow,← a]
  have g : star (gap b) = gap b := by rw [a,Complex.star_def,Complex.conj_ofReal]
  rw [star_div₀,star_pow,g,show star ((4:ℝ) : ℂ) = ((4:ℝ) : ℂ) from Complex.conj_ofReal _]
  push_cast
  rw [mul_pow,div_pow,div_mul_eq_mul_div,div_mul_eq_mul_div,div_eq_iff (pow_ne_zero 2 n)]
  linear_combination (r * star r + 1) * star u * B * v^2 * gap b ^2 / 4 * e

end
end Bolza.Quasi.Weight
