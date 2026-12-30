import NineteenLoss
import Mathlib.Analysis.Normed.Module.Basic

/-! # Normalizing the glued gradient

Scale the gradient error by the norm of the glued scalar. This avoids
dividing twice and gives exactly the error used by the comparison.
-/
namespace Bolza.Quasi
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem normalized_slope (r : TrialIntegrals) (w u : V) (n N : ℝ)
    (hN : 0.39 ≤ N) (hu : ‖u‖ ≤ 3)
    (hd : |n - N| ≤ (fixedLoss r).d) (hg : ‖w - N • u‖ ≤ (fixedLoss r).g) :
    ‖n⁻¹ • w - u‖ ≤ (fixedLoss r).e := by
  have d : (fixedLoss r).d ≤ 0.00000000004 := by
    nlinarith only [(fixedLoss r).glue,Real.pi_lt_four]
  have low : 0.39 - (fixedLoss r).d ≤ n := by
    linarith only [hN,(abs_le.mp hd).1]
  have pos : 0 < n := by linarith only [low,d]
  have scale : ‖N • u - n • u‖ ≤ (fixedLoss r).d * 3 := by
    rw [← sub_smul,norm_smul,Real.norm_eq_abs,abs_sub_comm]
    exact mul_le_mul hd hu (norm_nonneg _) (fixedLoss r).d₀
  have tri : ‖w - n • u‖ ≤ ‖w - N • u‖ + ‖N • u - n • u‖ := by
    simpa only [dist_eq_norm] using dist_triangle w (N • u) (n • u)
  change ‖n⁻¹ • w - u‖ ≤ ((fixedLoss r).g + 3*(fixedLoss r).d) / (0.39 - (fixedLoss r).d)
  apply (le_div_iff₀ (by linarith only [d] : 0 < 0.39 - (fixedLoss r).d)).mpr
  apply (mul_le_mul_of_nonneg_left low (norm_nonneg _)).trans
  calc
    _ = ‖n • (n⁻¹ • w - u)‖ := by rw [norm_smul,Real.norm_of_nonneg pos.le,mul_comm]
    _ = ‖w - n • u‖ := by rw [smul_sub,smul_smul,mul_inv_cancel₀ pos.ne',one_smul]
    _ ≤ _ := by linarith only [tri,hg,scale]

#print axioms normalized_slope
end
end Bolza.Quasi
