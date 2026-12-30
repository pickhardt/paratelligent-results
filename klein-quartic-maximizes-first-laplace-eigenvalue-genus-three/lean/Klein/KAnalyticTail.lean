import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Cauchy bounds at the three mirror edges. The parameter is centered on
each segment and ranges from -1 to 1. The disk of radius 3 supplies the
uniform remainder after the 120 retained coefficients. -/
namespace Klein.Column
open MeasureTheory Finset Metric
open scoped NNReal Real
set_option maxHeartbeats 2800000
noncomputable section

structure EdgeAnalytic (F : ℂ → ℂ) (M : ℝ) : Prop where
  diff : DifferentiableOn ℂ F (closedBall 0 3)
  bound : ∀ z ∈ closedBall (0:ℂ) 3, ‖F z‖ ≤ M

def diskCoeff (F : ℂ → ℂ) (k : ℕ) : ℂ :=
  cauchyPowerSeries F 0 3 k (fun _ => 1)

def trunc (F : ℂ → ℂ) (y : ℝ) : ℂ :=
  ∑ k ∈ range 120, diskCoeff F k * (y:ℂ)^k

namespace EdgeAnalytic
variable {F : ℂ → ℂ} {M : ℝ} (h : EdgeAnalytic F M)
include h

theorem coeffBound (k : ℕ) : ‖diskCoeff F k‖ ≤ M * (1/3)^k := by
  have mean : ‖∫ θ in (0:ℝ)..2*π, ‖F (circleMap 0 3 θ)‖‖ ≤
      M * |2*π-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro θ _
    simpa using h.bound _ (sphere_subset_closedBall
      (circleMap_mem_sphere _ (by norm_num : (0:ℝ) ≤ 3) θ))
  have avg : (2*π)⁻¹ * (∫ θ in (0:ℝ)..2*π, ‖F (circleMap 0 3 θ)‖) ≤ M := by
    rw [inv_mul_le_iff₀ Real.two_pi_pos]
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.two_pi_pos, mul_comm M] at mean
    exact (le_abs_self _).trans mean
  apply ((cauchyPowerSeries F 0 3 k).le_opNorm (fun _ => 1)).trans
  simp only [norm_one,prod_const_one,mul_one]
  apply (norm_cauchyPowerSeries_le _ _ _ _).trans
  rw [abs_of_pos (by norm_num : (0:ℝ)<3),one_div]
  exact mul_le_mul_of_nonneg_right avg (by positivity)

theorem series {y : ℝ} (hy : |y| ≤ 1) :
    HasSum (fun k : ℕ => diskCoeff F k * (y:ℂ)^k) (F y) := by
  let r : ℝ≥0 := 3
  have hn : 0 < r := by norm_num [r]
  have hb : (y:ℂ) ∈ EMetric.ball (0:ℂ) (r : ENNReal) := by
    rw [EMetric.mem_ball,edist_eq_enorm_sub,enorm_lt_coe,← NNReal.coe_lt_coe]
    simp only [r,sub_zero,Complex.norm_real,Real.norm_eq_abs]
    norm_num
    linarith
  refine ((h.diff.hasFPowerSeriesOnBall (R:=r) hn).hasSum_sub hb).congr_fun ?_
  intro k
  simp only [diskCoeff,cauchyPowerSeries,ContinuousMultilinearMap.mkPiRing_apply,
    prod_const_one,Fin.prod_const,one_smul,smul_eq_mul,one_mul,sub_zero]
  rw [mul_comm]
  rfl

theorem tail {y : ℝ} (hy : |y| ≤ 1) :
    ‖F y - trunc F y‖ ≤ M * (1/3)^120 * (1 - 1/3)⁻¹ := by
  let v := fun k : ℕ => diskCoeff F k * (y:ℂ)^k
  have hs : HasSum v (F y) := h.series hy
  have ht := (summable_nat_add_iff 120).mpr hs.summable
  have ht' : HasSum (fun n => v (n+120)) (F y - trunc F y) := by
    have e := hs.summable.sum_add_tsum_nat_add 120
    rw [hs.tsum_eq] at e
    change HasSum _ (F y - ∑ k ∈ range 120, v k)
    rw [← e,add_sub_cancel_left]
    exact ht.hasSum
  have g := (hasSum_geometric_of_lt_one (r:=(1/3:ℝ)) (by norm_num)
    (by norm_num)).mul_left (M*(1/3)^120)
  apply ht'.norm_le_of_bounded g
  intro n
  simp only [v,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) hy)).trans
  apply (h.coeffBound (n+120)).trans
  rw [pow_add]
  exact le_of_eq (by ring)
end EdgeAnalytic

structure JumpModel (jumpCoeff : Bool → ℕ → ℕ → ℂ) where
  F : Bool → ℕ → ℂ → ℂ
  analytic : ∀ b i, i < 8 → EdgeAnalytic (F b i) (2*10^10)
  coeff : ∀ b i, i < 8 → ∀ k < 120, diskCoeff (F b i) k = jumpCoeff b i k

theorem JumpModel.bound {jumpCoeff : Bool → ℕ → ℕ → ℂ} (p : JumpModel jumpCoeff)
    (h : ∀ (normal : Bool) (i : ℕ), i < 8 → (∑ k ∈ range 120, ‖jumpCoeff normal i k‖) ≤ 2/10^30)
    (normal : Bool) (y : ℝ) (hy : |y| ≤ 1) :
    (∑ i ∈ range 8, ‖p.F normal i y‖^2) ≤ (1/10^29:ℝ)^2 := by
  have one (i : ℕ) (hi : i ∈ range 8) : ‖p.F normal i y‖ ≤ 3/10^30 := by
    have u := mem_range.mp hi
    have b := (p.analytic normal i u).tail hy
    have a : ‖trunc (p.F normal i) y‖ ≤ 2/10^30 := by
      apply (norm_sum_le _ _).trans
      apply le_trans _ (h normal i u)
      apply sum_le_sum
      intro k hk
      rw [p.coeff normal i u k (mem_range.mp hk),norm_mul,norm_pow,Complex.norm_real,
        Real.norm_eq_abs]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) hy)
    have z := norm_sub_le (p.F normal i y - trunc (p.F normal i) y) (-trunc (p.F normal i) y)
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at z
    linarith only [b,a,z]
  apply (sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) (one i hi) 2).trans
  norm_num

#print axioms JumpModel.bound
end
end Klein.Column
