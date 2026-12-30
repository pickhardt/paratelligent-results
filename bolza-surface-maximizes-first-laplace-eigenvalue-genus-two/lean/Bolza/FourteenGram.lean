import FourteenWideBase

/-! Coercivity of the signed Gram form on the larger box. Estimate
each of its first two rows relative to the corresponding coordinate.
Use the tangent line to the square at the original coordinate norm,
so the lower bound remains valid when the norm error is larger than
the coordinate. The two negative rows only need upper bounds. -/
namespace Bolza.PC.Wide
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

private theorem row_error (u v a b x y : ℂ) {A B : ℝ} (ha : ‖a-x‖ ≤ A) (hb : ‖b-y‖ ≤ B) :
    ‖u*a+v*b-(u*x+v*y)‖ ≤ ‖u‖*A+‖v‖*B := by
  rw [show u*a+v*b-(u*x+v*y) = u*(a-x)+v*(b-y) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
    (mul_le_mul_of_nonneg_left hb (norm_nonneg _))

private theorem positive_row {a u : ℂ} {d : ℝ} (h : ‖a-u‖ ≤ d) :
    ‖u‖^2 - 2 * ‖u‖ * d ≤ ‖a‖^2 := by
  have t := (abs_le.mp ((abs_norm_sub_norm_le a u).trans h)).1
  linarith only [mul_le_mul_of_nonneg_left t (norm_nonneg u),sq_nonneg (‖a‖-‖u‖)]

theorem gram_lower (C : ℕ → ℕ → ℂ)
    (h : ∀ i j, i < 4 → j < 2 → ‖C i j - (if i = j then 1 else 0)‖ ≤ (eps i j : ℝ))
    (S : ℝ) (hs : 1.42812 ≤ S) (u v : ℂ) :
    1.35 * (‖u‖^2 + ‖v‖^2) ≤
      S * (‖u*C 0 0 + v*C 0 1‖^2 + ‖u*C 1 0 + v*C 1 1‖^2) -
      (‖u*C 2 0 + v*C 2 1‖^2 + ‖u*C 3 0 + v*C 3 1‖^2 / 9) / S := by
  have rows (i : ℕ) (hi : i < 4) :=
    row_error u v _ _ _ _ (h i 0 hi (by decide)) (h i 1 hi (by decide))
  have a := rows 0 (by decide)
  have b := rows 1 (by decide)
  have c := rows 2 (by decide)
  have d := rows 3 (by decide)
  norm_num [eps] at a b c d
  have pos := add_le_add (positive_row a) (positive_row b)
  have neg := add_le_add (pow_le_pow_left₀ (norm_nonneg _) c 2)
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) d 2) (by norm_num : (0:ℝ) ≤ 9))
  have top := (mul_le_mul_of_nonneg_left pos (by norm_num : (0:ℝ) ≤ 1.42812)).trans
    (mul_le_mul_of_nonneg_right hs (by positivity))
  refine le_trans ?_ (sub_le_sub top
    ((div_le_self (by positivity) (by linarith : (1:ℝ) ≤ S)).trans neg))
  linarith only [sq_nonneg (‖u‖-‖v‖),sq_nonneg ‖u‖,sq_nonneg ‖v‖]

#print axioms gram_lower
end Bolza.PC.Wide
