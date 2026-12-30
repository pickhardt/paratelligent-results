import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! A coefficient estimate on a closed disk. The geometric and rational
series are proved on a slightly larger disk, so the Cauchy integral
does not require a boundary continuation assumption. -/
namespace Bolza.Mirror
noncomputable section
open Finset Metric
open scoped NNReal Real
set_option maxHeartbeats 2200000

def Rep (a : ℕ → ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ 66/100 → Summable (fun k => ‖a k * z^k‖) ∧ HasSum (fun k => a k * z^k) (f z)

variable {a b : ℕ → ℂ} {f g : ℂ → ℂ}

theorem Rep.add (h : Rep a f) (t : Rep b g) :
    Rep (fun k => a k + b k) (fun z => f z + g z) := by
  intro z hz
  obtain ⟨s,u⟩ := h z hz
  obtain ⟨s',v⟩ := t z hz
  simp only [add_mul]
  exact ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun _ => norm_add_le _ _) (s.add s'), u.add v⟩

theorem Rep.scale (h : Rep a f) (c : ℂ) :
    Rep (fun k => c * a k) (fun z => c * f z) := by
  intro z hz
  obtain ⟨s,u⟩ := h z hz
  simp only [mul_assoc]
  refine ⟨?_, u.mul_left c⟩
  simpa only [norm_mul] using s.mul_left ‖c‖

theorem Rep.shift (h : Rep a f) :
    Rep (fun k => if k = 0 then 0 else a (k-1)) (fun z => z * f z) := by
  intro z hz
  obtain ⟨s,u⟩ := h z hz
  have e (n : ℕ) : (if n+1 = 0 then 0 else a (n+1-1)) * z^(n+1) = z * (a n * z^n) := by
    simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,pow_succ]
    ring
  constructor
  · apply (summable_nat_add_iff 1).mp
    simp only [e,norm_mul]
    simpa only [norm_mul] using s.mul_left ‖z‖
  · have w := (hasSum_nat_add_iff (f:=fun k => (if k = 0 then 0 else a (k-1)) * z^k)
        (g:=z * f z) 1).mp
    simp only [e,Finset.sum_range_one,if_true,zero_mul,add_zero] at w
    exact w (u.mul_left z)

private def pSeries (a : ℕ → ℂ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  fun k => ContinuousMultilinearMap.mkPiRing ℂ (Fin k) (a k)

private theorem Rep.onBall (h : Rep a f) :
    HasFPowerSeriesOnBall f (pSeries a) 0 ((66/100:ℝ≥0) : ENNReal) := by
  constructor
  · apply FormalMultilinearSeries.le_radius_of_summable
    have l := (h (66/100) (by norm_num)).1
    simpa [pSeries,norm_mul,norm_pow] using l
  · positivity
  · intro z hz
    rw [EMetric.mem_ball,edist_eq_enorm_sub,sub_zero,enorm_lt_coe,← NNReal.coe_lt_coe] at hz
    have e : ‖z‖ ≤ 66/100 := by simpa using hz.le
    simpa [pSeries,ContinuousMultilinearMap.mkPiRing_apply,Fin.prod_const,mul_comm] using
      (h z e).2

theorem Rep.cauchy (h : Rep a f) {M : ℝ} (hb : ∀ z : ℂ, ‖z‖ ≤ 65/100 → ‖f z‖ ≤ M)
    (k : ℕ) : ‖a k‖ ≤ M * (100/65:ℝ)^k := by
  let r : ℝ≥0 := 65/100
  have hr : 0 < r := by unfold r; norm_num
  have hd : DifferentiableOn ℂ f (closedBall 0 (r : ℝ)) := by
    intro z hz
    have el : z ∈ EMetric.ball (0:ℂ) ((66/100:ℝ≥0):ENNReal) := by
      rw [EMetric.mem_ball,edist_eq_enorm_sub,sub_zero,enorm_lt_coe,← NNReal.coe_lt_coe]
      simp only [mem_closedBall,dist_zero_right] at hz
      norm_num [r] at hz ⊢
      linarith
    exact (h.onBall.analyticAt_of_mem el).differentiableAt.differentiableWithinAt
  have eq := h.onBall.hasFPowerSeriesAt.eq_formalMultilinearSeries
    (hd.hasFPowerSeriesOnBall (R:=r) hr).hasFPowerSeriesAt
  have m : ‖∫ θ in (0:ℝ)..2*π, ‖f (circleMap 0 r θ)‖‖ ≤ M * |2*π-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro θ _
    have t : ‖circleMap (0:ℂ) r θ‖ ≤ 65/100 := by
      have u := sphere_subset_closedBall (circleMap_mem_sphere (0:ℂ) (show (0:ℝ) ≤ r by positivity) θ)
      simpa [mem_closedBall,r] using u
    simpa using hb _ t
  have avg : (2*π)⁻¹ * (∫ θ in (0:ℝ)..2*π, ‖f (circleMap 0 r θ)‖) ≤ M := by
    rw [inv_mul_le_iff₀ Real.two_pi_pos]
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.two_pi_pos, mul_comm M] at m
    exact (le_abs_self _).trans m
  have e : ‖a k‖ = ‖pSeries a k‖ := by simp [pSeries]
  rw [e,eq]
  apply (norm_cauchyPowerSeries_le _ _ _ _).trans
  have ri : |(r:ℝ)|⁻¹ = 100/65 := by rw [abs_of_nonneg (by positivity)]; norm_num [r]
  rw [ri]
  exact mul_le_mul_of_nonneg_right avg (by positivity)

#print axioms Rep.cauchy
end
end Bolza.Mirror
