import Mathlib.Algebra.BigOperators.Fin
import HJGroup
/-! An explicit orthonormal basis for the deleted seven-point module. -/

namespace Klein.Stability.Symmetry.Fano
open Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6900000
set_option maxRecDepth 32000

abbrev P := Fin 7
abbrev Vertex := Bool × P

def t : ℝ := (7 - √7) / 42

def U (x : P) : Vec V := fun i =>
  if h : x.val < 6 then delta (⟨x.val,by omega⟩ : V) i - t else -√7 / 7

theorem cast (x : V) (i : V) : U x.castSucc i = delta x i - t := by
  simp [U,x.isLt]

theorem last (i : V) : U (Fin.last 6) i = -√7 / 7 := by unfold U;rw [dif_neg (by decide)]

theorem col (i j : V) : (∑ x : P, U x i * U x j) = delta i j := by
  rw [Fin.sum_univ_castSucc,last,last]
  simp only [cast,sub_mul,mul_sub,sum_sub_distrib]
  simp [delta,sum_ite_eq,ite_mul,mul_ite,t,eq_comm]
  split_ifs <;> nlinarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 7)]

theorem row (x y : P) : dot (U x) (U y) = delta x y - 1/7 := by
  have aux (i : V) : (6:P) ≠ i.castSucc := by
    intro e
    have t : 6 = i.val := congrArg Fin.val e
    omega
  unfold dot
  induction x using Fin.lastCases <;> induction y using Fin.lastCases <;>
    simp only [last,cast,sub_mul,mul_sub,sum_sub_distrib] <;>
    simp [delta,ite_mul,mul_ite,t,aux,Ne.symm (aux _)] <;>
    nlinarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 7)]

theorem resolve (i : V) (v : Vec V) : ∑ x, U x i * dot (U x) v = v i := by
  simp only [dot,mul_sum,←mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,col]
  simp [delta,ite_mul]
#print axioms resolve

end
end Klein.Stability.Symmetry.Fano

