import VSplit
import Mathlib.LinearAlgebra.StdBasis

/-! # Generators of the split quaternion algebra

In the distinguished splitting, the images of the two order generators
give the defining relations and an ordered real basis of the full matrix
algebra. The order of the last product matters. -/
namespace Klein.Stability.Tiles.Triangulation.KSV
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 29000

def I2 := realSplit (0,1,0,0)
def J3 := realSplit (0,0,1,0)

theorem I2J3 : realSplit (0,0,0,1) = I2 * J3 := by
  rw [I2,J3,←realSplit_mul]
  congr 1
  norm_num [RealQuaternion.product]

theorem basis (a b c d : ℝ) : realSplit (a,b,c,d) =
    a • (1 : SplitMatrix) + b • I2 + c • J3 + d • (I2 * J3) := by
  have e : (a,b,c,d) = a • ((1,0,0,0) : RealQuaternion) +
      b • ((0,1,0,0) : RealQuaternion) + c • ((0,0,1,0) : RealQuaternion) +
      d • ((0,0,0,1) : RealQuaternion) := by
    ext <;> simp
  rw [e]
  simp only [map_add,map_smul,realSplit_one,I2J3]
  rfl

theorem I2_sq : I2 ^ 2 = -1 := by
  rw [sq,I2,←realSplit_mul,←realSplit_one,←map_neg]
  congr 1
  norm_num [RealQuaternion.product]

theorem J3_sq : J3 ^ 2 = J3 - 1 := by
  rw [sq,J3,←realSplit_mul,←realSplit_one,←map_sub]
  congr 1
  norm_num [RealQuaternion.product]

theorem mixed :
    I2 * J3 + J3 * I2 = I2 - (Hurwitz.t Hurwitz.eta) • (1 : SplitMatrix) := by
  rw [I2,J3,←realSplit_mul,←realSplit_mul,←map_add,←realSplit_one,←map_smul,←map_sub]
  congr 1
  ext <;> norm_num [RealQuaternion.product]

def tuple : (Fin 4 → ℝ) ≃ₗ[ℝ] RealQuaternion where
  toFun f := (f 0,f 1,f 2,f 3)
  invFun x := ![x.1,x.2.1,x.2.2.1,x.2.2.2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def ordered : Basis (Fin 4) ℝ SplitMatrix :=
  (Pi.basisFun ℝ (Fin 4)).map (tuple.trans realSplit)

theorem ordered_eq : (ordered : Fin 4 → SplitMatrix) = ![1,I2,J3,I2 * J3] := by
  funext i
  rw [ordered,Basis.map_apply,Pi.basisFun_apply,LinearEquiv.trans_apply]
  fin_cases i
  · exact realSplit_one
  · rfl
  · rfl
  · exact I2J3

theorem independent : LinearIndependent ℝ (![1,I2,J3,I2 * J3] : Fin 4 → SplitMatrix) := by
  rw [←ordered_eq]
  exact ordered.linearIndependent

#print axioms basis
#print axioms I2_sq
#print axioms J3_sq
#print axioms mixed
#print axioms ordered_eq
#print axioms independent
end
end Klein.Stability.Tiles.Triangulation.KSV
