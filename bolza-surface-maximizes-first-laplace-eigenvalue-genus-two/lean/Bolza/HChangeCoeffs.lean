import FourteenTensorForms
import FourteenTensorBinary
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # From a nonsingular frame to the tensor coordinate change

The section values transform by the inverse matrix. Coefficients
of linear combinations consequently transform by its transpose.
-/
namespace Bolza.Crossing
open ChartTensor
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 13000

def coefficientChange (B : Matrix (Fin 2) (Fin 2) ℂ) : Change where
  toFun x := vec (B 0 0 * x false + B 1 0 * x true) (B 0 1 * x false + B 1 1 * x true)
  map_add' x y := by
    funext i
    cases i <;> simp [vec] <;> ring
  map_smul' r x := by
    funext i
    cases i <;> simp [vec] <;> ring

theorem monic_coefficientChange (B : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    monic (coefficientChange B) (vec (v 0) (v 1)) =
      vec (B.mulVec v 0) (B.mulVec v 1) := by
  funext i
  cases i <;>
    simp [monic,contract,coefficientChange,vec,unit,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    <;> ring

def changeOfFrame (A : Matrix (Fin 2) (Fin 2) ℂ) := coefficientChange A⁻¹

theorem recover_pair {A : Matrix (Fin 2) (Fin 2) ℂ} (h : A.det ≠ 0) (v : Fin 2 → ℂ) :
    monic (changeOfFrame A) (vec (A.mulVec v 0) (A.mulVec v 1)) = vec (v 0) (v 1) := by
  rw [changeOfFrame,monic_coefficientChange A⁻¹ (A.mulVec v),Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr h),Matrix.one_mulVec]

#print axioms recover_pair
end
end Bolza.Crossing
