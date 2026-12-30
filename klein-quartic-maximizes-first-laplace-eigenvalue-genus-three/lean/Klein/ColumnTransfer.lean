import ColumnRealization
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Numerical consequences of interpreting the same finite program over
the complex numbers. No approximation hypotheses appear on its output. -/
namespace Klein.Column.Evidence
open Finset
noncomputable section
set_option maxHeartbeats 2200000
variable {p : ℕ → ℂ} (h : ParamOk p) (a : Evidence)

def jumpCoeff (normal : Bool) (i k : ℕ) : ℂ :=
  exactValue h (polyCoeff (jump a.fields normal i) k)

def matrix (plus : Bool) (i j : ℕ) : ℂ := exactValue h (a.output plus i j)

variable (checkedEdges : a.check = true)
include checkedEdges

private theorem component (b : Bool) :
    ((List.range 8).all fun i => decide (a.jumpSum b i * 10^30 ≤ 2*D)) = true ∧
    decide ((280*D)^2 < a.normSq b) = true :=
  (Bool.and_eq_true _ _).mp (List.all_eq_true.mp checkedEdges b (by cases b <;> simp))

theorem jump_sum (normal : Bool) (i : ℕ) (hi : i < 8) :
    (∑ k ∈ range 120, ‖jumpCoeff h a normal i k‖) ≤ 2/(10^30:ℝ) := by
  have e := of_decide_eq_true (List.all_eq_true.mp (component a checkedEdges normal).1 i
    (List.mem_range.mpr hi))
  have c : ((a.jumpSum normal i):ℝ) * 10^30 ≤ 2*D := by exact_mod_cast e
  let z := jump a.fields normal i
  have u : (D:ℝ)*(∑ k ∈ range 120, ‖jumpCoeff h a normal i k‖) ≤ (a.jumpSum normal i:ℝ) := by
    rw [Evidence.jumpSum, sum_total,mul_sum]
    apply sum_le_sum
    intro k _
    exact upper_weight (exact_ok h (polyCoeff z k))
  apply le_of_mul_le_mul_left _ positiveD
  refine u.trans ?_
  rw [← mul_div_assoc,le_div_iff₀ (by norm_num : (0:ℝ)<10^30)]
  linarith only [c]

theorem class_test (plus : Bool) :
    280^2 < ∑ i ∈ range 8, ∑ j ∈ range 8, ‖matrix h a plus i j‖^2 := by
  have c : (280*(D:ℝ))^2 < (a.normSq plus:ℝ) := by
    exact_mod_cast of_decide_eq_true (component a checkedEdges plus).2
  have u : (a.normSq plus:ℝ) ≤
      (D:ℝ)^2*(∑ i ∈ range 8, ∑ j ∈ range 8, ‖matrix h a plus i j‖^2) := by
    rw [Evidence.normSq,sum_total,mul_sum]
    apply sum_le_sum
    intro i _
    rw [sum_total,mul_sum]
    apply sum_le_sum
    intro j _
    exact lower_sq (exact_ok h (a.output plus i j))
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (D:ℝ))
  rw [mul_comm _ (280^2:ℝ),← mul_pow]
  exact c.trans_le u

#print axioms jump_sum
#print axioms class_test
end
end Klein.Column.Evidence
