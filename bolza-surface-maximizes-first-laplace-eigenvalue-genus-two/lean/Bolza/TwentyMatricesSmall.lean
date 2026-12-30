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

theorem relT : Relations (T 0) (T 1) (T 2) := by
  have fourth (x : Fin 3 → ℝ) : T 1 (T 1 (T 1 (T 1 x))) = x := by
    funext i
    fin_cases i <;> norm_num [T,mThree]; rfl
  apply of_basic
  · intro x; funext i; fin_cases i <;> norm_num [T,mThree]; rfl
  · intro x; rw [fourth,fourth]
  · intro x; funext i; fin_cases i <;> norm_num [T,mThree]; rfl
  · intro x; rw [fourth]; funext i; fin_cases i <;> norm_num [T,mThree]
  · intro x; funext i; fin_cases i <;> norm_num [T,mThree]
  · intro x; funext i; fin_cases i <;> norm_num [T,mThree]
  · intro x; rw [fourth,fourth]

theorem relE : Relations (E 0) (E 1) (E 2) := by
  have invol (x : Fin 2 → ℝ) : E 1 (E 1 x) = x := by
    funext i
    fin_cases i <;> norm_num [E]
  have mirror (x : Fin 2 → ℝ) : E 2 (E 2 x) = x := by
    funext i
    fin_cases i <;> norm_num [E]
    · linear_combination x 0*ee
    · linear_combination x 1*ee
  apply of_basic
  · exact fun _ => rfl
  · intro x; simp only [invol]
  · exact mirror
  · intro x; simp only [invol]; rfl
  · exact fun _ => rfl
  · intro x
    funext i
    fin_cases i <;> norm_num [E]
    · linear_combination -x 0*ee
    · linear_combination x 1*ee
  · intro x; simp only [invol]

#print axioms relT
#print axioms relE
end
end Bolza.Quasi.Mirrors
