import ColumnTransfer
import ColumnProof

/-! Bounds on the exact program outputs, using the simultaneous integer check. -/
namespace Klein.Column
open Finset
noncomputable section
set_option maxHeartbeats 2200000
variable {p : ℕ → ℂ} (h : ParamOk p)

def jumpCoeff := Evidence.jumpCoeff h compute
def matrix := Evidence.matrix h compute

theorem jump_sum (normal : Bool) (i : ℕ) (hi : i < 8) :
    (∑ k ∈ range 120, ‖jumpCoeff h normal i k‖) ≤ 2/(10^30:ℝ) :=
  Evidence.jump_sum h compute checkedEdges normal i hi

theorem class_test (plus : Bool) :
    280^2 < ∑ i ∈ range 8, ∑ j ∈ range 8, ‖matrix h plus i j‖^2 :=
  Evidence.class_test h compute checkedEdges plus

#print axioms jump_sum
#print axioms class_test
end
end Klein.Column
