import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Data.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
namespace Klein.Sys
open Real Finset
noncomputable def R : ℝ := 1.879296
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

private theorem taylor (z : ℝ) (b : |z| ≤ 2) :
    |Real.exp z - ∑ m ∈ range 40, z^m/(m.factorial:ℝ)| ≤ |z|^40 / (40:ℕ).factorial * 2 := by
  have hxc : ‖(z:ℂ)‖ / (40:ℕ).succ ≤ 1/2 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    norm_num
    linarith
  convert Complex.exp_bound' (n:=40) hxc using 2 <;> norm_cast

theorem bounds :
    3.198097625692402017175428213703 ≤ sinh R ∧
    sinh R ≤ 3.198097625692402017175428213704 ∧
    3.350795192705662683535531509688 ≤ cosh R ∧
    cosh R ≤ 3.350795192705662683535531509689 := by
  have hr : |R| = R := abs_of_pos (by norm_num [R])
  have m := abs_le.mp (taylor (-R) (by simp only [abs_neg,hr]; norm_num [R]))
  have p := abs_le.mp (taylor R (by simp only [abs_neg,hr]; norm_num [R]))
  simp only [abs_neg,hr] at m p
  norm_num [R,sum_range_succ,Nat.factorial] at m p
  rw [Real.sinh_eq,Real.cosh_eq]
  norm_num [R]
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem volume : 3.92932 * sinh R < 4 * π := by
  linarith only [bounds.2.1,Real.pi_gt_d20]

#print axioms bounds
end Klein.Sys
