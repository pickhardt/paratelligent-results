import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # One-dimensional analytic remainder on the integration interval

Cauchy's integral formula supplies a coefficient bound for a holomorphic
extension to the closed disk of radius 9/10 about 1/2. No coefficients
or polynomial approximation need to be supplied as hypotheses. -/
namespace Bolza.Gauss
open MeasureTheory Set Finset Metric
open scoped NNReal Real
set_option maxHeartbeats 3500000
noncomputable section

def AnalyticSlice (f : ℝ → ℝ) : Prop :=
  ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (closedBall (1/2) (9/10)) ∧
    (∀ z ∈ closedBall (1/2:ℂ) (9/10), ‖F z‖ ≤ 10^24) ∧
    ∀ x ∈ Icc (0:ℝ) 1, (F x).re = f x

def AnalyticSquare (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ y ∈ Icc (0:ℝ) 1, AnalyticSlice (fun x => f x y)) ∧
  (∀ x ∈ Icc (0:ℝ) 1, AnalyticSlice (f x))

private def diskCoeff (F : ℂ → ℂ) (k : ℕ) : ℝ :=
  (cauchyPowerSeries F (1/2) (9/10) k (fun _ => 1)).re

private theorem coeffBound {F : ℂ → ℂ}
    (h : ∀ z ∈ closedBall (1/2:ℂ) (9/10), ‖F z‖ ≤ 10^24) (k : ℕ) :
    |diskCoeff F k| ≤ 10^24 * (10/9)^k := by
  have mean : ‖∫ θ in (0:ℝ)..2*π, ‖F (circleMap (1/2) (9/10) θ)‖‖ ≤
      10^24 * |2*π-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro θ _
    simpa using h _ (sphere_subset_closedBall (circleMap_mem_sphere _ (by norm_num : (0:ℝ) ≤ 9/10) θ))
  have avg : (2*π)⁻¹ * (∫ θ in (0:ℝ)..2*π, ‖F (circleMap (1/2) (9/10) θ)‖) ≤ 10^24 := by
    rw [inv_mul_le_iff₀ Real.two_pi_pos]
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.two_pi_pos, mul_comm ((10:ℝ)^24)] at mean
    exact (le_abs_self _).trans mean
  apply (Complex.abs_re_le_norm _).trans
  apply ((cauchyPowerSeries F (1/2) (9/10) k).le_opNorm (fun _ => 1)).trans
  simp only [norm_one,prod_const_one,mul_one]
  apply (norm_cauchyPowerSeries_le _ _ _ _).trans
  rw [abs_of_pos (by norm_num : (0:ℝ)<9/10),inv_div]
  exact mul_le_mul_of_nonneg_right avg (by positivity)

private theorem radius {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : |x-1/2| ≤ 1/2 :=
  abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩

private theorem diskReal {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖(x:ℂ) - 1/2‖ < 9/10 := by
  rw [show (x:ℂ) - 1/2 = ((x-(1:ℝ)/2:ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real,Real.norm_eq_abs]
  linarith [radius hx]

private theorem series {F : ℂ → ℂ}
    (hd : DifferentiableOn ℂ F (closedBall (1/2) (9/10))) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    HasSum (fun k : ℕ => diskCoeff F k * (x-1/2)^k) (F x).re := by
  let r : ℝ≥0 := ⟨9/10,by norm_num⟩
  have hn : 0 < r := by change (0:ℝ) < 9/10; norm_num
  have hb : (x:ℂ) ∈ EMetric.ball (1/2:ℂ) (r : ENNReal) := by
    rw [EMetric.mem_ball,edist_eq_enorm_sub,enorm_lt_coe,← NNReal.coe_lt_coe]
    exact diskReal hx
  have u := Complex.hasSum_re ((hd.hasFPowerSeriesOnBall (R:=r) hn).hasSum_sub hb)
  refine u.congr_fun ?_
  intro k
  simp only [diskCoeff,cauchyPowerSeries,ContinuousMultilinearMap.mkPiRing_apply,
    prod_const_one,Fin.prod_const,one_smul,smul_eq_mul,one_mul]
  rw [show ((x:ℂ) - 1/2)^k = (((x-(1:ℝ)/2:ℝ)^k : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul,mul_comm]
  rfl


theorem AnalyticSlice.cont {f : ℝ → ℝ} (h : AnalyticSlice f) :
    ContinuousOn f (Icc (0:ℝ) 1) := by
  obtain ⟨F,hd,_,eq⟩ := h
  apply ContinuousOn.congr (f := fun x : ℝ => (F x).re) _ (fun x hx => (eq x hx).symm)
  apply Complex.continuous_re.comp_continuousOn
  apply hd.continuousOn.comp Complex.continuous_ofReal.continuousOn
  intro x hx
  rw [mem_closedBall, dist_eq_norm]
  exact (diskReal hx).le

theorem AnalyticSlice.norm {f : ℝ → ℝ} (h : AnalyticSlice f) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖f x‖ ≤ 10^24 := by
  obtain ⟨F,_,bound,eq⟩ := h
  rw [← eq x hx,Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (bound _ (by
    rw [mem_closedBall,dist_eq_norm]; exact (diskReal hx).le))

private theorem tail {v : ℕ → ℝ} {y : ℝ} (hs : HasSum v y)
    (hv : ∀ n, |v n| ≤ 10^24 * (5/9)^n) :
    |y - ∑ k ∈ range 160, v k| ≤ 1/10^16 := by
  have ht := (summable_nat_add_iff 160).mpr hs.summable
  have ht' : HasSum (fun n => v (n+160)) (y - ∑ k ∈ range 160, v k) := by
    have e := hs.summable.sum_add_tsum_nat_add 160
    rw [hs.tsum_eq] at e
    rw [← e,add_sub_cancel_left]
    exact ht.hasSum
  have g := (hasSum_geometric_of_lt_one (r:=(5/9:ℝ)) (by norm_num)
    (by norm_num)).mul_left ((10:ℝ)^24*(5/9)^160)
  have u := hasSum_le (fun n => by
    apply (le_abs_self _).trans
    apply (hv (n+160)).trans
    rw [pow_add]
    exact le_of_eq (by ring)) ht' g
  have v' := hasSum_le (fun n => by
    apply (neg_le_abs _).trans
    apply (hv (n+160)).trans
    rw [pow_add]
    exact le_of_eq (by ring)) ht'.neg g
  have a : (10:ℝ)^24*(5/9)^160 * (1 - 5/9)⁻¹ ≤ 1/10^16 := by norm_num
  exact abs_le.mpr ⟨by linarith only [v',a],u.trans a⟩

theorem AnalyticSlice.polynomial {f : ℝ → ℝ} (h : AnalyticSlice f) :
    ∃ c : ℕ → ℝ, (∀ k < 160, |c k| ≤ 10^32) ∧
    ∀ x ∈ Icc (0:ℝ) 1, |f x - ∑ k ∈ range 160, c k * (x-1/2)^k| ≤ 1/10^16 := by
  obtain ⟨F,hd,b,eq⟩ := h
  refine ⟨diskCoeff F,?_,?_⟩
  · intro k hk
    apply (coeffBound b k).trans
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (by norm_num : (1:ℝ) ≤ 10/9) hk.le) (by norm_num : (0:ℝ) ≤ 10^24)).trans
    norm_num
  · intro x hx
    rw [← eq x hx]
    apply tail (series hd hx)
    intro k
    rw [abs_mul, abs_pow]
    apply (mul_le_mul (coeffBound b k) (pow_le_pow_left₀ (abs_nonneg _) (radius hx) k)
      (by positivity) (by positivity)).trans
    rw [mul_assoc,← mul_pow,show (10/9:ℝ) * (1/2) = 5/9 by norm_num]
end
end Bolza.Gauss
