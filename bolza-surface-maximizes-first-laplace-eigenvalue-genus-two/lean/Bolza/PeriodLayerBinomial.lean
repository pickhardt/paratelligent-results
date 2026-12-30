import PeriodLayerBasis
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! We use the branch of the inverse square root with value 1 at the
origin of the perturbation variable. The slit plane contains the open
unit disk centered at 1. -/
namespace Bolza.PC
open scoped NNReal Topology
noncomputable section
set_option maxHeartbeats 1000000

private theorem half_deriv (n : ℕ) {x : ℂ} (hx : x ∈ Complex.slitPlane) :
    iteratedDeriv n (fun y : ℂ => y ^ (-1/2:ℂ)) x =
    (-1:ℂ)^n * (rise (1/2) n:ℂ) * x ^ ((-1/2:ℂ)-n) := by
  induction n generalizing x with
  | zero => simp [rise]
  | succ n ih =>
    have hd : iteratedDeriv n (fun y : ℂ => y ^ (-1/2:ℂ)) =ᶠ[𝓝 x]
        fun y => (-1:ℂ)^n * (rise (1/2) n:ℂ) * y ^ ((-1/2:ℂ)-n) := by
      filter_upwards [Complex.isOpen_slitPlane.mem_nhds hx] with y hy
      exact ih hy
    have ht := (Complex.hasStrictDerivAt_cpow_const (c := (-1/2:ℂ)-n) hx).hasDerivAt.const_mul
      ((-1:ℂ)^n * (rise (1/2) n:ℂ))
    rw [iteratedDeriv_succ,(ht.congr_of_eventuallyEq hd).deriv,pow_succ,rise_step]
    push_cast
    rw [sub_add_eq_sub_sub]
    ring

theorem halfBin_sum {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => halfBin n * z^n) ((1+z)^(-1/2:ℂ)) := by
  obtain ⟨r,hr,hr'⟩ := exists_between hz
  have hr0 := (norm_nonneg _).trans_lt hr
  let R : ℝ≥0 := ⟨r,hr0.le⟩
  have hd : DifferentiableOn ℂ (fun x : ℂ => x ^ (-1/2:ℂ)) (Metric.closedBall 1 (R:ℝ)) := by
    intro x hx
    have hx' := Complex.ball_one_subset_slitPlane (Metric.closedBall_subset_ball hr' hx)
    exact (Complex.hasStrictDerivAt_cpow_const hx').hasDerivAt.differentiableAt.differentiableWithinAt
  have hz' : z ∈ EMetric.ball (0:ℂ) (R : ENNReal) := by
    rw [Metric.emetric_ball_nnreal,mem_ball_zero_iff]
    exact hr
  have hpos : 0 < R := hr0
  refine ((hd.hasFPowerSeriesOnBall (R := R) hpos).hasSum_iteratedFDeriv hz').congr_fun ?_
  intro n
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, half_deriv n Complex.one_mem_slitPlane]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Complex.one_cpow,
    smul_eq_mul,halfBin]
  ring

#print axioms halfBin_sum
end
end Bolza.PC
