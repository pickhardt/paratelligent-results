import FourteenWideSeries
import FourteenWideTail
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Convex

/-! Analytic continuation on the parameter disk. Local computation on
fixed cycles suffices, since the rational estimates give radius at least
3/2 for every entry of the proposed series. -/
namespace Bolza.PC.Wide.Parameters
open Finset Metric FormalMultilinearSeries Filter
open scoped Topology NNReal ENNReal
noncomputable section
set_option maxHeartbeats 1500000
variable (a : Parameters) {h j : ℕ}

def power (h j : ℕ) := ofScalars ℂ (a.degree h j)

theorem radius (h : ℕ) (hj : j < 2) :
    ENNReal.ofReal (3/2) ≤ (a.power h j).radius := by
  let p := a.power h j
  have b (n : ℕ) : ‖a.degree h j n‖ ≤ 6 * (703/1250:ℝ)^n := by
    have u := (Rat.cast_le (K:=ℝ)).mpr (maj_bound h j n hj)
    push_cast at u
    exact (a.degree_le h j n).trans u
  let R : ℝ≥0 := ⟨3/2, by norm_num⟩
  have r : (R : ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_bound (max ‖p 0‖ 6)
    intro n
    by_cases hn : n = 0
    · simp [hn]
    · have x : ‖p n‖ ≤ 6 * (703/1250:ℝ)^n :=
        (ofScalars_norm_le ℂ _ n (Nat.pos_of_ne_zero hn)).trans (b n)
      apply le_trans _ (le_max_right _ _)
      change ‖p n‖ * (3/2:ℝ)^n ≤ 6
      refine (mul_le_mul_of_nonneg_right x (by positivity : 0 ≤ (3/2:ℝ)^n)).trans ?_
      rw [mul_assoc,← mul_pow]
      exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  rw [← ENNReal.ofReal_coe_nnreal] at r
  exact r


theorem analyticAlong (h : ℕ) (hj : j < 2) :
    AnalyticOnNhd ℂ (a.along h j) (closedBall 0 1) := by
  let p := a.power h j
  have hr : ENNReal.ofReal (3/2) ≤ p.radius := a.radius h hj
  have inside (z : ℂ) (hz : z ∈ closedBall (0:ℂ) 1) : z ∈ EMetric.ball (0:ℂ) p.radius := by
    apply EMetric.mem_ball.mpr
    exact lt_of_lt_of_le (edist_lt_ofReal.mpr
      ((mem_closedBall.mp hz).trans_lt (by norm_num : (1:ℝ) < 3/2))) hr
  have hp := p.hasFPowerSeriesOnBall (lt_of_lt_of_le (by positivity) hr)
  have same : a.along h j = p.sum := by
    funext z
    unfold along FormalMultilinearSeries.sum
    apply tsum_congr
    intro n
    simp only [p,power,ofScalars_apply_eq,smul_eq_mul,mul_comm]
  rw [same]
  exact fun z hz => hp.analyticOnNhd z (inside z hz)

theorem continue_entry (h : ℕ) (hj : j < 2)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (closedBall 0 1))
    (hg : ∀ z (hz : ‖z‖ < 1/4), f z = (a.tiny z hz).C h j) :
    f 1 = a.C h j := by
  have same : f =ᶠ[𝓝 (0:ℂ)] a.along h j := by
    filter_upwards [ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 1/4)] with z hz
    have k : ‖z‖ < 1/4 := by simpa using hz
    exact (hg z k).trans (a.along_tiny h j z k).symm
  exact (hf.eqOn_of_preconnected_of_eventuallyEq (a.analyticAlong h hj)
    (convex_closedBall (0:ℂ) 1).isPreconnected (by simp) same
    (show (1:ℂ) ∈ closedBall (0:ℂ) 1 by simp)).trans (a.along_one h j)

#print axioms continue_entry
end
end Bolza.PC.Wide.Parameters
