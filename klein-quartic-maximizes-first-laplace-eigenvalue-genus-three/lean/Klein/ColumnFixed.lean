import ColumnResults
import Geometry8

/-! The two finite tests with the exact geometric parameters. Each row
of the jump bound is an absolute sum, so it holds on the entire real
parameter interval in the Taylor approximation. The two class signs use
one common integrated matrix. -/
namespace Klein.Column
open Finset
noncomputable section

theorem calibrated : ParamOk parameters := parameters_ok
abbrev fixedJump := jumpCoeff calibrated
abbrev fixedMatrix := matrix calibrated

theorem fixed_jump_sum (normal : Bool) (i : ℕ) (hi : i < 8) :
    (∑ k ∈ range 120, ‖fixedJump normal i k‖) ≤ 2/(10^30:ℝ) :=
  jump_sum calibrated normal i hi

theorem fixed_class_test (plus : Bool) :
    280^2 < ∑ i ∈ range 8, ∑ j ∈ range 8, ‖fixedMatrix plus i j‖^2 :=
  class_test calibrated plus

#print axioms fixed_jump_sum
#print axioms fixed_class_test
end
end Klein.Column
