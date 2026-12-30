import LinkSum
import LinkEntry
/-! Both value and normal jumps of the fixed analytic trial column. -/
namespace Klein.Column
open Finset
theorem jump_identification : Trial.JumpIdentification := identify_jump entries_ok

theorem jump_bound (b : Bool) (y : ℝ) (hy : |y| ≤ 1) :
    (∑ i ∈ range 8, ‖(Trial.jumpFields b i).value b y‖^2) ≤ (1/10^29:ℝ)^2 :=
  Trial.jump_bound jump_identification b y hy

#print axioms jump_identification
#print axioms jump_bound
end Klein.Column
