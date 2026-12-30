import SixteenPrimitive
import SixteenGrowth
import SixteenRate

/-! # Continuous dependence of the phase on the shooting parameter

The integral operator contracts by at most 4/5 in the weighted norm.
The fixed points vary Lipschitz continuously with k, hence their
unweighted values at the right endpoint vary continuously. -/
namespace Bolza.Tube.Shooting
open Set Real
open scoped NNReal
noncomputable section
set_option maxHeartbeats 1800000

theorem step_dist (k l : ℝ) (u v : Space) :
    dist (step k u) (step l v) ≤ |k-l| + 0.8 * dist u v := by
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro x
  change dist (primitive k u x / exp (2*(x:ℝ))) (primitive l v x / exp (2*(x:ℝ))) ≤ _
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (exp_pos _), div_le_iff₀ (exp_pos _),
    mul_comm _ (exp _)]
  apply growth (rate_cont k (lift_cont u)) (rate_cont l (lift_cont v)) (abs_nonneg _)
    dist_nonneg x.property
  intro t _
  exact (rate_diff k l t _ _).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (lift_dist u v t) (by norm_num [R])))

def factor : ℝ≥0 := ⟨0.8, by norm_num⟩

theorem contract (k : ℝ) : ContractingWith factor (step k) := by
  refine ⟨by change (0.8:ℝ) < 1; norm_num, LipschitzWith.of_dist_le_mul ?_⟩
  intro u v
  simpa only [sub_self, abs_zero, zero_add] using step_dist k k u v

def sol (k : ℝ) := ContractingWith.fixedPoint (step k) (contract k)
def solution (k : ℝ) := phase (contract k).fixedPoint_isFixedPt

theorem sol_cont : Continuous sol := by
  apply LipschitzWith.continuous (K := 5)
  apply LipschitzWith.of_dist_le_mul
  intro k l
  have h := (contract k).fixedPoint_lipschitz_in_map (contract l) (C := |k-l|)
    (fun u => by simpa only [dist_self, mul_zero, add_zero] using step_dist k l u u)
  refine h.trans ?_
  rw [Real.dist_eq]
  norm_num [factor]
  linarith

theorem endpoint_cont : Continuous (fun k => (solution k).θ 1) := by
  have h : (fun k => (solution k).θ 1) =
      fun k => exp (2*(1:ℝ)) * sol k (projIcc 0 1 zero_le_one 1) := by
    funext k
    exact fixed (contract k).fixedPoint_isFixedPt 1 ⟨zero_le_one,le_rfl⟩
  rw [h]
  exact continuous_const.mul ((continuous_eval_const _).comp sol_cont)

#print axioms solution
#print axioms endpoint_cont
end
end Bolza.Tube.Shooting
