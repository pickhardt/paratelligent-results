import PeriodSeries
import PeriodLayerTail
import PeriodRise
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Convex

/-! Analytic continuation on the parameter disk. Local computation on
fixed cycles suffices, since the rational estimates give radius at least
two for every entry of the proposed series. -/
namespace Bolza.PC.Parameters
open Finset Metric FormalMultilinearSeries Filter
open scoped Topology NNReal ENNReal
noncomputable section
set_option maxHeartbeats 1500000
variable (a : Parameters) {h j : ℕ}

theorem checked (hh : h < 4) (hj : j < 2) :
    HasSum (a.degree h j) (a.C h j) ∧
    ‖a.C h j - (if h = j then 1 else 0)‖ ≤ (eps h j : ℝ) :=
  let b := maj_total coeff_bound h j hj
  a.sum_estimate h j hh hj b.1 b.2

def power (h j : ℕ) := ofScalars ℂ (a.degree h j)

theorem radius (h : ℕ) (hj : j < 2) :
    (2:ℝ≥0∞) ≤ (a.power h j).radius := by
  let p := a.power h j
  have b (n : ℕ) : ‖a.degree h j n‖ ≤ 6 * (147/400:ℝ)^n := by
    have u := (Rat.cast_le (K:=ℝ)).mpr (maj_bound coeff_bound h j n hj)
    push_cast at u
    exact (a.degree_le h j n).trans u
  have r : ((2:ℝ≥0):ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_bound (max ‖p 0‖ 6)
    intro n
    by_cases hn : n = 0
    · simp [hn]
    · have x : ‖p n‖ ≤ 6 * (147/400:ℝ)^n :=
        (ofScalars_norm_le ℂ _ n (Nat.pos_of_ne_zero hn)).trans (b n)
      apply le_trans _ (le_max_right _ _)
      push_cast
      refine (mul_le_mul_of_nonneg_right x (by positivity : 0 ≤ (2:ℝ)^n)).trans ?_
      rw [mul_assoc,← mul_pow]
      exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  simpa only [ENNReal.coe_ofNat] using r

theorem from_germ (hh : h < 4) (hj : j < 2)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (closedBall 0 1))
    (hg : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n => a.degree h j n * z^n) (f z)) :
    f 1 = a.C h j := by
  let p := a.power h j
  have hr : (2:ℝ≥0∞) ≤ p.radius := a.radius h hj
  have inside (z : ℂ) (hz : z ∈ closedBall (0:ℂ) 1) : z ∈ EMetric.ball (0:ℂ) p.radius := by
    apply EMetric.mem_ball.mpr
    apply lt_of_lt_of_le _ hr
    have q := edist_lt_ofReal.mpr ((mem_closedBall.mp hz).trans_lt (by norm_num : (1:ℝ) < 2))
    simpa using q
  have hp := p.hasFPowerSeriesOnBall (lt_of_lt_of_le (by norm_num) hr)
  have analytic : AnalyticOnNhd ℂ p.sum (closedBall 0 1) := fun z hz =>
    hp.analyticOnNhd z (inside z hz)
  have same : f =ᶠ[𝓝 (0:ℂ)] p.sum := by
    filter_upwards [hg, hp.eventually_hasSum] with z u v
    simp only [p,power,ofScalars_apply_eq,smul_eq_mul,zero_add] at v
    exact u.unique v
  have h1 : (1:ℂ) ∈ closedBall (0:ℂ) 1 := by simp
  rw [hf.eqOn_of_preconnected_of_eventuallyEq analytic
    (convex_closedBall (0:ℂ) 1).isPreconnected (by simp) same h1]
  have v := p.hasSum (inside 1 h1)
  simp only [p,power,ofScalars_apply_eq,smul_eq_mul,one_pow,mul_one] at v
  exact v.unique (a.checked hh hj).1

#print axioms checked
#print axioms radius
#print axioms from_germ
end
end Bolza.PC.Parameters
