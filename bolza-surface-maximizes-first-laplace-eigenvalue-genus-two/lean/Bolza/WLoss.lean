import TrialProjection

/-! # The loss from normalizing a projected quadratic differential -/
namespace Bolza.Quasi.Weight
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000

def δ : ℝ := Real.sqrt (4 * Real.pi) * 0.00000000001
def budget : ℝ := 50 * Real.sqrt 2 * δ
def loss (n : ℝ) := (diskConstant + 0.535) * (budget + δ) / (n - budget - δ)

theorem δ_nonneg : 0 ≤ δ := by unfold δ; positivity
theorem budget_nonneg : 0 ≤ budget :=
  mul_nonneg (by positivity) δ_nonneg

theorem room : δ + Real.sqrt 2 * (32 * δ) ≤ budget := by
  have h : 1 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  unfold budget
  linarith only [δ_nonneg,mul_le_mul_of_nonneg_right h δ_nonneg]

theorem small : budget + δ ≤ 0.000000003 := by
  have d : δ ≤ 0.00000000004 := by
    have k : Real.sqrt (4*Real.pi) ≤ 4 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [Real.pi_lt_four]⟩
    unfold δ
    linarith only [k]
  have h : Real.sqrt 2 ≤ 1.42 := by rw [Real.sqrt_le_iff]; norm_num
  unfold budget
  linarith only [d,mul_le_mul_of_nonneg_right h δ_nonneg]

theorem loss_nonneg {n : ℝ} (hn : 0.06252 ≤ n) : 0 ≤ loss n :=
  div_nonneg (mul_nonneg (add_nonneg diskConstant_bounds.1 (by norm_num))
    (add_nonneg budget_nonneg δ_nonneg)) (by linarith only [hn,small])

theorem loss_upper {n : ℝ} (hn : 0.06252 ≤ n) : loss n ≤ 0.00000027 := by
  rw [loss,div_le_iff₀ (by linarith only [hn,small] : 0 < n - budget - δ)]
  linarith only [mul_le_mul_of_nonneg_right diskConstant_bounds.2
    (add_nonneg budget_nonneg δ_nonneg),hn,small]

theorem positive {n m : ℝ} (hn : 0.06252 ≤ n) (h : |m-n| ≤ budget+δ) : 0 < m := by
  linarith only [small,hn,(abs_le.mp h).1]

theorem normalize {n m : ℝ} (hn : 0.06252 ≤ n) (h : |m-n| ≤ budget+δ)
    {u v : ℂ} (hu : ‖u‖ ≤ 0.535)
    (e : ‖v - n • u‖ ≤ diskConstant*(budget+δ)) :
    ‖m⁻¹ • v - u‖ ≤ loss n := by
  have a := positive hn h
  have hscale : ‖n • u - m • u‖ ≤ (budget+δ)*0.535 := by
    rw [← sub_smul,norm_smul,Real.norm_eq_abs,abs_sub_comm]
    exact mul_le_mul h hu (norm_nonneg _) (add_nonneg budget_nonneg δ_nonneg)
  have t : ‖v - m • u‖ ≤ ‖v - n • u‖ + ‖n • u - m • u‖ := by
    simpa only [dist_eq_norm] using dist_triangle v (n • u) (m • u)
  apply le_of_mul_le_mul_left _ a
  nth_rw 1 [← Real.norm_of_nonneg a.le]
  rw [← norm_smul, smul_sub, smul_inv_smul₀ a.ne']
  have h' : n - budget - δ ≤ m := by linarith only [(abs_le.mp h).1]
  apply le_trans _ (mul_le_mul_of_nonneg_right h' (loss_nonneg hn))
  rw [loss, mul_div_cancel₀ _ (by linarith only [hn,small] : n - budget - δ ≠ 0)]
  linarith only [hscale,t,e]

#print axioms normalize
#print axioms loss_upper
end
end Bolza.Quasi.Weight
