import SixteenPolar

/-! # Local evaluation for a holomorphic quadratic differential

The coefficient is in centered disk coordinates. Its metric norm is
`(1 - ‖z‖²)² ‖F z‖`. Thus its squared norm against hyperbolic area has
Euclidean density `(2 * (1 - ‖z‖²) * ‖F z‖)²`.

Cauchy's formula applied to the square of the coefficient controls every
circular mean. Integration in squared radius gives the disk estimate.
Only the open disk needs holomorphicity. -/
namespace Bolza.Quasi
open Real MeasureTheory Set Metric
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000
set_option Elab.async false

/-- Extend a continuous function to use the polar formula on the unit disk.
The extension outside the smaller disk makes no contribution. -/
private theorem extend_disk {f : ℂ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (closedBall 0 r)) :
    ∃ g : ℂ → ℝ, Continuous g ∧ EqOn f g (closedBall 0 r) := by
  let P := fun z : ℂ => (r / max r ‖z‖) • z
  have hp (z : ℂ) : 0 < max r ‖z‖ := hr.trans_le (le_max_left _ _)
  have hc : Continuous P :=
    (continuous_const.div (continuous_const.max continuous_norm) (fun z => (hp z).ne')).smul
      continuous_id
  have hin (z : ℂ) : P z ∈ closedBall (0:ℂ) r := by
    rw [mem_closedBall,dist_zero_right]
    dsimp only [P]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hr (hp z))]
    calc
      _ ≤ (r / max r ‖z‖) * max r ‖z‖ :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (div_pos hr (hp z)).le
      _ = r := div_mul_cancel₀ _ (hp z).ne'
  refine ⟨f ∘ P,hf.comp_continuous hc hin,?_⟩
  intro z hz
  rw [mem_closedBall,dist_zero_right] at hz
  simp [P,max_eq_left hz,hr.ne']

private theorem angular_lower {F : ℂ → ℂ} {r t : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ F (ball 0 r)) (ht : t ∈ Ioo 0 (r^2))
    {g : ℂ → ℝ} (eg : EqOn (fun z => (2*(1-‖z‖^2)*‖F z‖)^2) g (closedBall 0 r)) :
    (2*(1-t))^2 * ‖F 0‖^2 ≤ Disk.average g t := by
  have small := (Real.sqrt_lt' hr).mpr ht.2
  have mean := PeriodDisk.mean (Real.sqrt_pos.mpr ht.1)
    (hf.mono (closedBall_subset_ball small))
  have val (θ : ℝ) :
      g (circleMap 0 (Real.sqrt t) θ) = (2*(1-t))^2 * ‖F (circleMap 0 (Real.sqrt t) θ)‖^2 := by
    have mem : circleMap 0 (Real.sqrt t) θ ∈ closedBall (0:ℂ) r := by
      rw [mem_closedBall,dist_zero_right,norm_circleMap_zero,abs_of_nonneg (Real.sqrt_nonneg _)]
      exact small.le
    rw [← eg mem]
    dsimp only
    rw [norm_circleMap_zero,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt ht.1.le,
      mul_pow]
  unfold Disk.average
  simp_rw [val]
  rw [intervalIntegral.integral_const_mul,le_div_iff₀ Real.two_pi_pos]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left mean (sq_nonneg (2*(1-t))))

theorem disk_evaluation_of_continuous {F : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (h : r < 1)
    (hf : DifferentiableOn ℂ F (ball 0 r))
    (hc : ContinuousOn F (closedBall 0 r)) :
    2 * Real.sqrt π * r * (1-r^2) * ‖F 0‖ ≤
      Real.sqrt (∫ z in ball (0:ℂ) r, (2*(1-‖z‖^2)*‖F z‖)^2) := by
  have hs : r^2 < 1 := pow_lt_one₀ hr.le h (by decide)
  let f := fun z : ℂ => (2*(1-‖z‖^2)*‖F z‖)^2
  have cf : ContinuousOn f (closedBall 0 r) := by
    unfold f
    fun_prop
  obtain ⟨g,cg,eg⟩ := extend_disk hr cf
  have ea : ball (0:ℂ) r =ᵐ[volume] closedBall 0 r :=
    ae_eq_of_subset_of_measure_ge ball_subset_closedBall
      (Measure.addHaar_closedBall_eq_addHaar_ball volume _ _).le
      measurableSet_ball.nullMeasurableSet (isCompact_closedBall _ _).measure_lt_top.ne
  have polar := Disk.polar (sq_nonneg r) hs cg.continuousOn
  rw [Real.sqrt_sq hr.le] at polar
  have mean : (∫ _ in (0:ℝ)..r^2, (2*(1-r^2))^2 * ‖F 0‖^2) ≤
      ∫ t in (0:ℝ)..r^2, Disk.average g t := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo (sq_nonneg r) intervalIntegrable_const
      ((Disk.average_cont cg.continuousOn (sq_nonneg _) hs).intervalIntegrable_of_Icc (sq_nonneg r))
    intro t ht
    refine le_trans ?_ (angular_lower hr hf ht eg)
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by linarith only [hs]) (by linarith only [ht.2]) 2) (sq_nonneg _)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at mean
  change _ ≤ Real.sqrt (∫ z in ball 0 r, f z)
  rw [Measure.restrict_congr_set ea, setIntegral_congr_fun measurableSet_closedBall eg, polar]
  apply Real.le_sqrt_of_sq_le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left mean Real.pi_pos.le)
  simp only [mul_pow,Real.sq_sqrt Real.pi_pos.le]
  exact le_of_eq (by ring)

theorem disk_evaluation {F : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (h : r < 1)
    (hf : AnalyticOnNhd ℂ F (closedBall 0 r)) :
    2 * Real.sqrt π * r * (1-r^2) * ‖F 0‖ ≤
      Real.sqrt (∫ z in ball (0:ℂ) r, (2*(1-‖z‖^2)*‖F z‖)^2) :=
  disk_evaluation_of_continuous hr h (hf.differentiableOn.mono ball_subset_closedBall)
    hf.differentiableOn.continuousOn

#print axioms disk_evaluation_of_continuous
#print axioms disk_evaluation
end
end Bolza.Quasi
