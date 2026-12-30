import WAreaPull
import WDisk
import SixteenTransfer
import TrialProjection

/-! # From the global projection error to a central value

A local comparison need hold only almost everywhere on the centered
disk. The projection residual itself may be represented by an arbitrary
measurable representative of its L² class. -/
namespace Bolza.Disk.Chart
open MeasureTheory Filter Metric Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 15000

private theorem small_radius : 0 < diskRadius ∧ diskRadius^2 ≤ 0.41 ∧ diskRadius < 1 := by
  have U : Real.exp 0.075 ≤ 1.09 := by
    have H := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-0.075))
      (Real.exp_pos 0.075).le
    rw [Real.exp_neg,inv_mul_cancel₀ (Real.exp_pos _).ne'] at H
    linarith only [H]
  have V : Real.exp (-0.075) ≤ 0.931 := by
    have H := mul_le_mul_of_nonneg_right (Real.add_one_le_exp 0.075)
      (Real.exp_pos (-0.075)).le
    rw [Real.exp_neg,mul_inv_cancel₀ (Real.exp_pos _).ne'] at H
    rw [Real.exp_neg]
    linarith only [H]
  have p : 0 < (Real.exp 0.075+Real.exp (-0.075))/2 := by positivity
  have b : 0.06 ≤ diskRadius ∧ diskRadius ≤ 0.10 := by
    unfold diskRadius
    rw [Real.tanh_eq_sinh_div_cosh,Real.sinh_eq,Real.cosh_eq,le_div_iff₀ p,div_le_iff₀ p]
    constructor
    · linarith only [V,Real.add_one_le_exp 0.075]
    · linarith only [U,Real.add_one_le_exp (-0.075)]
  refine ⟨by linarith only [b.1],?_,by linarith only [b.2]⟩
  linarith only [pow_le_pow_left₀ (by linarith only [b.1] : 0 ≤ diskRadius) b.2 2]

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] {ν : Measure X}
    {p : ℂ → X} (h : Disk.Chart ν p) (inj : InjOn p (patch 0.41))
include h inj

theorem disk_ae {P : X → Prop}
    (a : ∀ᵐ x ∂(ENNReal.ofReal (4*Real.pi) • ν), P x) :
    ∀ᵐ z ∂volume.restrict (ball (0:ℂ) diskRadius), P (p z) := by
  have e := (Measure.ae_smul_measure_iff (by positivity :
    ENNReal.ofReal (4*Real.pi) ≠ 0)).mp a
  have b := (h.preserve (by norm_num) inj).quasiMeasurePreserving.ae (ae_restrict_of_ae e)
  have sub : ball (0:ℂ) diskRadius ⊆ patch 0.41 := by
    apply Subset.trans _ (patch_mono small_radius.2.1)
    rw [patch,Real.sqrt_sq small_radius.1.le]
    exact ball_subset_closedBall
  have u := ae_restrict_of_ae_restrict_of_subset sub ((ae_withDensity_iff den_meas).mp b)
  filter_upwards [u,ae_restrict_mem measurableSet_ball] with z hz ha
  rw [mem_ball,dist_zero_right] at ha
  have hp : 0 < 1-‖z‖^2 := sub_pos.mpr
    (pow_lt_one₀ (norm_nonneg _) (ha.trans small_radius.2.2) (by decide))
  exact hz (by unfold den; positivity)

variable [IsProbabilityMeasure ν]

theorem local_eval (vol : (ENNReal.ofReal (4*Real.pi) • ν).real univ = 4*Real.pi)
    (v : Lp ℂ 2 (ENNReal.ofReal (4*Real.pi) • ν)) {b : ℝ} (hb : 0 ≤ b)
    {F : ℂ → ℂ} (ha : AnalyticOnNhd ℂ F (closedBall 0 diskRadius))
    (bound : ∀ᵐ z ∂volume.restrict (ball (0:ℂ) diskRadius),
      (1-‖z‖^2)^2*‖F z‖ ≤ ‖v (p z)‖ + b) :
    ‖F 0‖ ≤ diskConstant * (‖v‖ + Real.sqrt (4*Real.pi)*b) := by
  obtain ⟨hr,hs,ht⟩ := small_radius
  have m := h.preserve (by linarith only [hs] : diskRadius^2 < 1)
    (inj.mono (patch_mono hs))
  rw [patch,Real.sqrt_sq hr.le] at m
  letI : IsFiniteMeasure (ENNReal.ofReal (4*Real.pi) • ν) := by
    constructor
    simp
  have est := disk_l2_dominated ht m vol v hb ha.differentiableOn.continuousOn bound
  have hp : 0 < 1-diskRadius^2 := by linarith only [hs]
  rw [diskConstant,one_div,le_inv_mul_iff₀ (by positivity)]
  exact (Quasi.disk_evaluation hr ht ha).trans est

theorem projected_eval (vol : (ENNReal.ofReal (4*Real.pi) • ν).real univ = 4*Real.pi)
    (v : Lp ℂ 2 (ENNReal.ofReal (4*Real.pi) • ν))
    {F : ℂ → ℂ} (ha : AnalyticOnNhd ℂ F (closedBall 0 diskRadius))
    (bound : ∀ᵐ z ∂volume.restrict (ball (0:ℂ) diskRadius),
      (1-‖z‖^2)^2*‖F z‖ ≤ ‖v (p z)‖ + 0.00000000001) :
    ‖F 0‖ ≤ diskConstant * (‖v‖ + Real.sqrt (4*Real.pi)*0.00000000001) :=
  h.local_eval inj vol v (by norm_num : (0:ℝ) ≤ 0.00000000001) ha bound

#print axioms disk_ae
#print axioms local_eval
#print axioms projected_eval
end
end Bolza.Disk.Chart
