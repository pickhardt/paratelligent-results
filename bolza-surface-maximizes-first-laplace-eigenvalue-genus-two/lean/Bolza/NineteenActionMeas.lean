import NineteenActionMatrix

/-! # The coordinate matrices act measurably -/
namespace Bolza.Quasi.Mirrors
open MeasureTheory
noncomputable section
set_option maxHeartbeats 4000000

private theorem Three (x y z : ℝ) : ![x,y,z] 2 = z := rfl
private theorem Four (x y z w : ℝ) : ![x,y,z,w] 2 = z := rfl
private theorem Last (x y z w : ℝ) : ![x,y,z,w] 3 = w := rfl

theorem measT (i : Fin 3) : Measurable (T i) := by
  apply measurable_pi_lambda
  intro k
  fin_cases i <;> fin_cases k <;> norm_num [T,Three] <;> fun_prop

theorem measU (i : Fin 3) : Measurable (U i) := by
  apply measurable_pi_lambda
  intro k
  fin_cases i <;> fin_cases k <;> norm_num [U,Four,Last] <;> fun_prop

theorem measE (i : Fin 3) : Measurable (E i) := by
  apply measurable_pi_lambda
  intro k
  fin_cases i <;> fin_cases k <;> norm_num [E] <;> fun_prop

#print axioms measT
#print axioms measU
#print axioms measE
end
end Bolza.Quasi.Mirrors
