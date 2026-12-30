import NextProject
import NextDeck

/-! # From homogeneous coordinates to actions on the disk

Represent z by (z t, t) with t nonzero. Each side pairing keeps the
denominator nonzero on the disk. Thus the projective identity already
provides a nonzero common denominator on its two sides, and the scale
drops out without any case distinction on the side index. -/

namespace Bolza.Quasi.Mirrors.Oct
open Triangle (a)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 13000

private def Represents (v : Pair) (z : ℂ) := v.1 = z * v.2 ∧ v.2 ≠ 0

private theorem slide_rep (j : Fin 8) {v : Pair} {z : ℂ}
    (h : Represents v z) (hz : ‖z‖ < 1) : Represents (slide j v) (move j z) := by
  have de : (slide j v).2 = (1 + star (dir j)*z) * v.2 := by
    simp only [slide,h.1,dir_star,add_mul,one_mul,mul_assoc]
  refine ⟨?_,de.trans_ne (mul_ne_zero (move_den j hz) h.2)⟩
  rw [de,move,shift,← mul_assoc,div_mul_cancel₀ _ (move_den j hz)]
  simp only [slide,h.1,add_mul]

private theorem walk_rep (l : List (Fin 8)) {v : Pair} {z : ℂ}
    (h : Represents v z) (hz : ‖z‖ < 1) : Represents (walk l v) (path l z) := by
  induction l with
  | nil => exact h
  | cons j l ih => exact slide_rep j ih (path_small l hz)

private theorem reflect_rep {v : Pair} {z : ℂ} (h : Represents v (star z))
    (hz : ‖z‖ < 1) : Represents (reflect v) (circle z) := by
  have de : (reflect v).2 = (1 - (a:ℂ)*star z) * v.2 := by
    simp only [reflect,h.1,sub_mul,one_mul,mul_assoc]
  refine ⟨?_,de.trans_ne (mul_ne_zero (circle_den hz) h.2)⟩
  rw [de,circle,← mul_assoc,div_mul_cancel₀ _ (circle_den hz)]
  simp only [reflect,h.1,sub_mul]

theorem circle_move (j : Fin 8) (eq : Projective j) {z : ℂ} (hz : ‖z‖ < 1) :
    circle (move j z) = path (conjugates j) (circle z) := by
  have base : Represents (star z,1) (star z) := ⟨(mul_one _).symm,one_ne_zero⟩
  have left := walk_rep (conjugates j) (reflect_rep base hz) (circle_inside hz)
  rw [eq] at left
  have moved := slide_rep (-j) base (star_inside hz)
  rw [← move_star] at moved
  have right := reflect_rep moved (move_small j hz)
  apply mul_right_cancel₀ left.2
  rw [← left.1]
  simp only [scaled,right.1,mul_left_comm (scale j)]

#print axioms circle_move
end
end Bolza.Quasi.Mirrors.Oct
