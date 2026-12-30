import PeriodLayerBinomial
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Exchange integration and the local inverse square root series.
The compact reference cycle keeps the perturbation ratio uniformly
bounded. On a sufficiently small disk in the parameter, its modulus
after scaling is at most 1/2, giving one integrable majorant series. -/
namespace Bolza.PC
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 450000

private theorem halfBin_norm :
    Summable (fun n : ℕ => ‖halfBin n‖ * (1/2:ℝ)^n) := by
  have h := (halfBin_sum (z := 1/2) (by norm_num [norm_div])).summable.norm
  simpa only [norm_mul,norm_pow,norm_div,norm_one,Complex.norm_ofNat] using h

theorem integral_halfBin {u v : ℝ → ℂ}
    (hu : ContinuousOn u (Icc (0:ℝ) 1)) (hv : ContinuousOn v (Icc (0:ℝ) 1)) :
    ∀ᶠ z : ℂ in 𝓝 0, (∀ t ∈ Icc (0:ℝ) 1, ‖z * v t‖ < 1) ∧
      HasSum (fun n : ℕ => (halfBin n * (∫ t in Ioc (0:ℝ) 1, u t * v t ^ n)) * z^n)
        (∫ t in Ioc (0:ℝ) 1, u t * (1 + z * v t)^(-1/2:ℂ)) := by
  obtain ⟨M, hu'⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  obtain ⟨B, hv'⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  have near : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ * B < 1/2 := by
    have ht : Continuous (fun z : ℂ => ‖z‖ * B) := continuous_norm.mul continuous_const
    have un : ‖(0:ℂ)‖ * B < 1/2 := by norm_num
    exact ht.continuousAt.eventually (gt_mem_nhds un)
  filter_upwards [near] with z hz
  have hm (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖z * v t‖ ≤ 1/2 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hv' t ht) (norm_nonneg _)).trans hz.le
  have hlt (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖z * v t‖ < 1 :=
    (hm t ht).trans_lt (by norm_num)
  refine ⟨hlt, ?_⟩
  let F := fun (n : ℕ) (t : ℝ) => halfBin n * (u t * v t ^ n) * z^n
  let G := fun (n : ℕ) (_ : ℝ) => M * (‖halfBin n‖ * (1/2:ℝ)^n)
  let μ := (volume : Measure ℝ).restrict (Ioc (0:ℝ) 1)
  have inside : ∀ᵐ t ∂μ, t ∈ Icc (0:ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun _ ht => Ioc_subset_Icc_self ht)
  have measurable (n : ℕ) : AEStronglyMeasurable (F n) μ := by
    have t : ContinuousOn (F n) (Icc (0:ℝ) 1) :=
      (continuousOn_const.mul (hu.mul (hv.pow _))).mul continuousOn_const
    exact (t.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have eq (n : ℕ) (t : ℝ) : F n t = u t * (halfBin n * (z*v t)^n) := by
    unfold F
    rw [mul_pow]
    ring
  have bd (n : ℕ) : ∀ᵐ t ∂μ, ‖F n t‖ ≤ G n t := by
    filter_upwards [inside] with t ht
    rw [eq,norm_mul,norm_mul,norm_pow]
    exact mul_le_mul (hu' t ht)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hm t ht) n)
        (norm_nonneg _)) (by positivity) ((norm_nonneg _).trans (hu' t ht))
  have bs : ∀ᵐ t ∂μ, Summable (fun n => G n t) :=
    Eventually.of_forall fun _ => halfBin_norm.mul_left M
  have bi : Integrable (fun t => ∑' n, G n t) μ := by
    change IntegrableOn (fun _ : ℝ => ∑' n, M * (‖halfBin n‖ * (1/2:ℝ)^n))
      (Ioc (0:ℝ) 1) volume
    exact integrableOn_const.mpr (Or.inr
      ((measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top))
  have lim : ∀ᵐ t ∂μ, HasSum (fun n => F n t) (u t * (1+z*v t)^(-1/2:ℂ)) := by
    filter_upwards [inside] with t ht
    exact ((halfBin_sum (hlt t ht)).mul_left (u t)).congr_fun (fun n => eq n t)
  have a := hasSum_integral_of_dominated_convergence (μ := μ) (F := F)
    (f := fun t => u t * (1 + z * v t)^(-1/2:ℂ)) G measurable bd bs bi lim
  refine a.congr_fun ?_
  intro n
  unfold F μ
  rw [integral_mul_const,integral_const_mul]

#print axioms integral_halfBin
end
end Bolza.PC
