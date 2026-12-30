import TwentyPole
import TwentyMatricesBase

/-! # The three polynomial families respect the same 96-element action -/
namespace Bolza.Quasi.Mirrors
noncomputable section
set_option maxHeartbeats 5400000
set_option maxRecDepth 16000

private theorem neqZero : (2 : Fin 3) ≠ 0 := by decide
private theorem neqOne : (2 : Fin 3) ≠ 1 := by decide
attribute [local simp] neqZero neqOne

theorem relU : Relations (U 0) (U 1) (U 2) := by
  apply of_basic
  · intro x
    funext i
    fin_cases i <;> norm_num [U,mFour,mLast] <;> rfl
  · intro x
    rw [u_four,u_four,neg_neg]
  · intro x
    funext i
    fin_cases i <;> norm_num [U,mFour,mLast]
    · linear_combination x 0 * cs
    · linear_combination x 1 * cs
    · change _ = x 2
      linear_combination x 2 * cs
    · change _ = x 3
      linear_combination x 3 * cs
  · intro x
    rw [u_four,u_twice]
    funext i
    fin_cases i <;> norm_num [U,mFour,mLast,quarter] <;> ring
  · intro x
    funext i
    fin_cases i <;> norm_num [U,mFour,mLast] <;> ring
  · intro x
    funext i
    fin_cases i <;> norm_num [U,mFour,mLast]
    · linear_combination (x 0+x 3)*dihedralA + (x 1+x 2)*dihedralB
    · linear_combination (x 2-x 1)*dihedralA + (x 3-x 0)*dihedralB
    · linear_combination (-x 1-x 2)*dihedralA + (x 0+x 3)*dihedralB
    · linear_combination (x 3-x 0)*dihedralA + (x 1-x 2)*dihedralB
  · intro x
    rw [u_four,u_four]
    funext i
    fin_cases i <;> norm_num [U,mFour,mLast] <;> ring
#print axioms relU
end
end Bolza.Quasi.Mirrors
