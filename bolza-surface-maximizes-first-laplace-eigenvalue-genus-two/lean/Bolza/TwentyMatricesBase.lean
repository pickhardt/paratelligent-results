import NineteenActionMatrix
import Mathlib.Tactic.LinearCombination

/-! # The two rotation blocks and the circular mirror -/
namespace Bolza.Quasi.Mirrors
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 14000

theorem dihedralA : r * (c^2 - s^2) = r^2 * (c+s) := by
  have h : c - s = r := by unfold c s r; ring
  linear_combination r * (c+s) * h

theorem dihedralB : 2*r*c*s = r^2 * (c-s) := by
  have h : c - s = r := by unfold c s r; ring
  have d : c * s = 1/4 := by
    unfold c s
    linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6),
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linear_combination 2*r*d - r^2*h - r*rr

theorem mThree (x y z : ℝ) : ![x,y,z] 2 = z := rfl
theorem mFour (x y z w : ℝ) : ![x,y,z,w] 2 = z := rfl
theorem mLast (x y z w : ℝ) : ![x,y,z,w] 3 = w := rfl

def quarter (x : Fin 4 → ℝ) : Fin 4 → ℝ := ![x 1,-x 0,-x 3,x 2]

theorem quarter_square (x : Fin 4 → ℝ) : quarter (quarter x) = -x := by
  funext i
  fin_cases i <;> norm_num [quarter,mFour,mLast] <;> rfl

theorem u_twice (x : Fin 4 → ℝ) : U 1 (U 1 x) = quarter x := by
  funext i
  fin_cases i <;> norm_num [U,quarter,mFour,mLast]
  · linear_combination 2*x 1*rr
  · linear_combination -2*x 0*rr
  · linear_combination -2*x 3*rr
  · linear_combination 2*x 2*rr

theorem u_four (x : Fin 4 → ℝ) : U 1 (U 1 (U 1 (U 1 x))) = -x := by
  rw [u_twice,u_twice,quarter_square]

#print axioms u_four
end
end Bolza.Quasi.Mirrors
