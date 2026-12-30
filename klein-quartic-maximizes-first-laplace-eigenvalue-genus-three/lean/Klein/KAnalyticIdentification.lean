import KAnalyticTrial
import ColumnFixed

/-! The remaining identifications at the actual geometric parameters.
These are equalities on the retained Taylor coefficients. Neither asks
for a tail estimate, an integral error bound or a lower bound on a norm. -/
namespace Klein.Column.Trial
open Finset
noncomputable section
set_option maxHeartbeats 2200000

def JumpIdentification : Prop := ∀ b i, i < 8 → ∀ k < 120,
  diskCoeff ((jumpFields b i).value b) k = fixedJump b i k

def ClassIdentification : Prop := ∀ p i, i < 8 → ∀ j < 8,
  fixedMatrix p i j =
    classSum p (fun b g => quadrature (stressFields i j b g).value)

/-- The true integral uses the continued stress entries at real arguments. -/
def integrated (plus : Bool) : CMat := fun i j =>
  classSum plus (fun b g => edgeMean (stressFields i j b g).value)

theorem jump_bound (h : JumpIdentification) (normal : Bool) (y : ℝ) (hy : |y| ≤ 1) :
    (∑ i ∈ range 8, ‖(jumpFields normal i).value normal y‖^2) ≤ (1/10^29:ℝ)^2 :=
  (jumpModel (c := fixedJump) h).bound fixed_jump_sum normal y hy

private theorem compare (A B : CMat)
    (h : 280^2 < ∑ i ∈ range 8, ∑ j ∈ range 8, ‖A i j‖^2)
    (e : frob A ≤ frob B + 1/10^30) : 279 < frob B := by
  have x : 280 < frob A := (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 280)).mpr h
  linarith only [x,e]

theorem class_bound (h : ClassIdentification) (plus : Bool) :
    279 < frob (integrated plus) :=
  compare (fixedMatrix plus) (integrated plus) (fixed_class_test plus)
    ((classModel (m := fixedMatrix) h).quad plus)

#print axioms jump_bound
#print axioms class_bound
end
end Klein.Column.Trial
