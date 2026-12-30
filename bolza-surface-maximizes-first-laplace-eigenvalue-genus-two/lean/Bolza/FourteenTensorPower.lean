import FourteenTensorBase

/-! Tensor powers of a two-dimensional change of basis. A column
estimate bounds one ordered component. A genuine Gram lower bound
controls the sum of squares of all ordered components at once. -/
namespace Bolza.ChartTensor
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

variable {C : Change} {h : ℝ} (hh : 0 ≤ h)
    (col : ∀ x : Pair ℂ, ∀ i, ‖x i‖^2 ≤ h * mass (C x))
    (op : ∀ x, mass x ≤ h * mass (C x))

section
include hh col

theorem columns₂ (x : Pair (Pair ℂ)) (i j : Bool) :
    ‖x i j‖^2 ≤ h^2 * mass₂ (adapt₂ C x) := by
  have e : ‖x i j‖^2 ≤ h^1 * mass (C (x i)) := by simpa using col (x i) j
  exact step hh e (lift_columns (M := square) (C := C) col (fun k => C (x k)) i)

theorem columns₃ (x : Pair (Pair (Pair ℂ))) (i j k : Bool) :
    ‖x i j k‖^2 ≤ h^3 * mass₃ (adapt₃ C x) :=
  step hh (columns₂ hh col (x i) j k)
    (lift_columns (lift_columns (M := square) (C := C) col) (fun l => adapt₂ C (x l)) i)

theorem columns₄ (x : Pair (Pair (Pair (Pair ℂ)))) (i j k l : Bool) :
    ‖x i j k l‖^2 ≤ h^4 * mass₄ (adapt₄ C x) :=
  step hh (columns₃ hh col (x i) j k l)
    (lift_columns (lift_columns (lift_columns (M := square) (C := C) col))
      (fun m => adapt₃ C (x m)) i)

end

section
include hh op

theorem operator₂ (x : Pair (Pair ℂ)) :
    mass₂ x ≤ h^2 * mass₂ (adapt₂ C x) := by
  have e : mass₂ x ≤ h^1 * mass₂ (fun k => C (x k)) := by
    rw [pow_one]
    exact sum_bound (M := mass) (x := x) (y := fun k => C (x k)) (fun i => op (x i))
  exact step hh e (lift_operator (M := square) (C := C) op (fun k => C (x k)))

theorem operator₃ (x : Pair (Pair (Pair ℂ))) :
    mass₃ x ≤ h^3 * mass₃ (adapt₃ C x) :=
  step hh (sum_bound (M := mass₂) (x := x) (y := fun k => adapt₂ C (x k))
    (fun i => operator₂ hh op (x i)))
    (lift_operator (lift_operator (M := square) (C := C) op) (fun k => adapt₂ C (x k)))

theorem operator₄ (x : Pair (Pair (Pair (Pair ℂ)))) :
    mass₄ x ≤ h^4 * mass₄ (adapt₄ C x) :=
  step hh (sum_bound (M := mass₃) (x := x) (y := fun k => adapt₃ C (x k))
    (fun i => operator₃ hh op (x i)))
    (lift_operator (lift_operator (lift_operator (M := square) (C := C) op))
      (fun k => adapt₃ C (x k)))

end

#print axioms columns₄
#print axioms operator₄
end
end Bolza.ChartTensor
