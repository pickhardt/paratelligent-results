import PeriodLayerIntegral

/-! A uniform bound of 1/2 along the whole cycle lets us integrate
the expansion at the endpoint itself. -/
namespace Bolza.PC
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 450000

private theorem uniform_majorant :
    Summable (fun n : ℕ => ‖halfBin n‖ * (1/2:ℝ)^n) := by
  have h := (halfBin_sum (z := 1/2) (by norm_num [norm_div])).summable.norm
  simpa only [norm_mul,norm_pow,norm_div,norm_one,Complex.norm_ofNat] using h

theorem integral_halfBin_at {u v : ℝ → ℂ}
    (hu : ContinuousOn u (Icc (0:ℝ) 1)) (hv : ContinuousOn v (Icc (0:ℝ) 1))
    (hb : ∀ t ∈ Icc (0:ℝ) 1, ‖v t‖ ≤ 1/2) :
    HasSum (fun n : ℕ => halfBin n * (∫ t in Ioc (0:ℝ) 1, u t * v t ^ n))
      (∫ t in Ioc (0:ℝ) 1, u t * (1 + v t)^(-1/2:ℂ)) := by
  obtain ⟨M, hu'⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  have hlt (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖v t‖ < 1 :=
    (hb t ht).trans_lt (by norm_num)
  let F := fun (n : ℕ) (t : ℝ) => halfBin n * (u t * v t ^ n)
  let G := fun (n : ℕ) (_ : ℝ) => M * (‖halfBin n‖ * (1/2:ℝ)^n)
  let μ := (volume : Measure ℝ).restrict (Ioc (0:ℝ) 1)
  have inside : ∀ᵐ t ∂μ, t ∈ Icc (0:ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun _ ht => Ioc_subset_Icc_self ht)
  have measurable (n : ℕ) : AEStronglyMeasurable (F n) μ := by
    have t : ContinuousOn (F n) (Icc (0:ℝ) 1) :=
      continuousOn_const.mul (hu.mul (hv.pow _))
    exact (t.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have eq (n : ℕ) (t : ℝ) : F n t = u t * (halfBin n * (v t)^n) := by
    unfold F
    ring
  have bd (n : ℕ) : ∀ᵐ t ∂μ, ‖F n t‖ ≤ G n t := by
    filter_upwards [inside] with t ht
    rw [eq,norm_mul,norm_mul,norm_pow]
    exact mul_le_mul (hu' t ht)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb t ht) n)
        (norm_nonneg _)) (by positivity) ((norm_nonneg _).trans (hu' t ht))
  have bs : ∀ᵐ t ∂μ, Summable (fun n => G n t) :=
    Eventually.of_forall fun _ => uniform_majorant.mul_left M
  have bi : Integrable (fun t => ∑' n, G n t) μ := by
    change IntegrableOn (fun _ : ℝ => ∑' n, M * (‖halfBin n‖ * (1/2:ℝ)^n))
      (Ioc (0:ℝ) 1) volume
    exact integrableOn_const.mpr (Or.inr
      ((measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top))
  have lim : ∀ᵐ t ∂μ, HasSum (fun n => F n t) (u t * (1+v t)^(-1/2:ℂ)) := by
    filter_upwards [inside] with t ht
    exact ((halfBin_sum (hlt t ht)).mul_left (u t)).congr_fun (fun n => eq n t)
  have a := hasSum_integral_of_dominated_convergence (μ := μ) (F := F)
    (f := fun t => u t * (1 + v t)^(-1/2:ℂ)) G measurable bd bs bi lim
  refine a.congr_fun ?_
  intro n
  unfold F μ
  rw [integral_const_mul]

#print axioms integral_halfBin_at
end
end Bolza.PC
