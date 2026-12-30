import WArea
import WLoss

/-! # Comparing a local analytic coefficient with a six-disk blend

The central polynomial extends past the tile boundary. A different disk may be
primary there. The estimate uses the nonnegative coefficients of the blend
and only compares a neighbor wherever its coefficient is nonzero. -/
namespace Bolza.Quasi.Weight
open MeasureTheory Metric
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 12000

def mixture (u v : ℂ) : Prop :=
  ∃ (w : Fin 6 → ℝ) (t : Fin 6 → ℂ), (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
    (∀ i, w i ≠ 0 → ‖t i - u‖ ≤ 0.00000000001) ∧ v = ∑ i, w i • t i

theorem mixture.bound {u v : ℂ} (h : mixture u v) : ‖v-u‖ ≤ 0.00000000001 := by
  obtain ⟨w,t,p,s,e,rfl⟩ := h
  have hsum : (∑ i, w i • t i) - u = ∑ i, w i • (t i - u) := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,s,one_smul]
  rw [hsum]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i, w i * 0.00000000001 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases k : w i = 0
      · simp [k]
      rw [norm_smul,Real.norm_of_nonneg (p i)]
      exact mul_le_mul_of_nonneg_left (e i k) (p i)
    _ = _ := by rw [← Finset.sum_mul,s,one_mul]

def express (a z v : ℂ) := a * (((1-‖z‖^2)^2 : ℝ) • star v)

theorem express_sub (a z v u : ℂ) (ha : ‖a‖ = 1) :
    ‖express a z v - express a z u‖ = (1-‖z‖^2)^2 * ‖v-u‖ := by
  unfold express
  rw [← mul_sub,← smul_sub,← star_sub,norm_mul,norm_smul,ha,one_mul,norm_star,
    Real.norm_of_nonneg (sq_nonneg _)]

theorem local_error {u v t a z : ℂ} (ha : ‖a‖ = 1)
    (h : mixture (express a z u) t) :
    (1-‖z‖^2)^2 * ‖v-u‖ ≤ ‖express a z v - t‖ + 0.00000000001 := by
  rw [← express_sub a z v u ha]
  have e := dist_triangle (express a z v) t (express a z u)
  simp only [dist_eq_norm] at e
  exact e.trans (add_le_add le_rfl h.bound)

#print axioms local_error
end
end Bolza.Quasi.Weight
