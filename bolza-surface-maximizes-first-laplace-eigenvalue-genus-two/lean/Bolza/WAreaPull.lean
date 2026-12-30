import WAreaNorm
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! # Surface area and local mass of a quadratic differential

The chart is measure preserving for probability area. The factor 4π
restores ordinary area. In the centered frame a holomorphic coefficient
has metric norm (1−|z|²)² |F(z)|, so its squared norm times the
hyperbolic area density is 4(1−|z|²)² |F(z)|². -/
namespace Bolza.Disk
open MeasureTheory Filter Metric Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

variable {X : Type} [MeasurableSpace X] {ν : Measure X} {p : ℂ → X}

theorem disk_l2_dominated {r : ℝ} (hr : r < 1)
    {s : Set X}
    (m : MeasurePreserving p
      ((volume.restrict (closedBall (0 : ℂ) r)).withDensity
        (fun z => ENNReal.ofReal (1/(Real.pi*(1-‖z‖^2)^2))))
      (ν.restrict s))
    [IsFiniteMeasure (ENNReal.ofReal (4*Real.pi) • ν)]
    (vol : (ENNReal.ofReal (4*Real.pi) • ν).real Set.univ = 4*Real.pi)
    (v : Lp ℂ 2 (ENNReal.ofReal (4*Real.pi) • ν)) {b : ℝ} (hb : 0 ≤ b)
    {F : ℂ → ℂ} (hc : ContinuousOn F (closedBall 0 r))
    (bound : ∀ᵐ z ∂volume.restrict (ball (0:ℂ) r),
      (1-‖z‖^2)^2*‖F z‖ ≤ ‖v (p z)‖ + b) :
    Real.sqrt (∫ z in ball (0:ℂ) r, (2*(1-‖z‖^2)*‖F z‖)^2) ≤
      ‖v‖ + Real.sqrt (4*Real.pi)*b := by
  let D (z : ℂ) := ENNReal.ofReal (1/(Real.pi*(1-‖z‖^2)^2))
  let g (x : X) := (‖v x‖ + b)^2
  let T := closedBall (0:ℂ) r
  have dm : Measurable D := by unfold D; fun_prop
  obtain ⟨hi,hu⟩ := l2_majorant vol v hb
  have i : Integrable g ν := (integrable_smul_measure (by positivity :
    ENNReal.ofReal (4*Real.pi) ≠ 0) ENNReal.ofReal_ne_top).mp hi
  have pull : Integrable g (Measure.map p ((volume.restrict T).withDensity D)) := by
    rw [m.map_eq]
    exact i.restrict
  have int : IntegrableOn (fun z => (D z).toReal • g (p z)) T := by
    rw [IntegrableOn, ← integrable_withDensity_iff_integrable_smul' dm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact (integrable_map_measure pull.aestronglyMeasurable m.measurable.aemeasurable).mp pull
  have eq : (∫ z in T, (D z).toReal • g (p z)) = ∫ x in s, g x ∂ν := by
    rw [← integral_withDensity_eq_integral_toReal_smul dm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      ← integral_map m.measurable.aemeasurable pull.aestronglyMeasurable, m.map_eq]
  have q : ContinuousOn (fun z : ℂ => (2*(1-‖z‖^2)*‖F z‖)^2) T := by
    apply ContinuousOn.pow
    exact (by fun_prop : ContinuousOn (fun z : ℂ => 2*(1-‖z‖^2)) T).mul hc.norm
  have u : IntegrableOn (fun z : ℂ => (2*(1-‖z‖^2)*‖F z‖)^2) (ball 0 r) :=
    (q.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ∫ z in ball (0:ℂ) r, (4*Real.pi)*((D z).toReal • g (p z)) := by
      apply integral_mono_ae u ((int.mono_set ball_subset_closedBall).const_mul _)
      filter_upwards [bound,ae_restrict_mem measurableSet_ball] with z h hz
      rw [mem_ball,dist_zero_right] at hz
      have nz := (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (hz.trans hr) (by decide : (2:ℕ) ≠ 0))).ne'
      rw [smul_eq_mul]
      calc
        _ = (4*Real.pi)*((D z).toReal * ((1-‖z‖^2)^2*‖F z‖)^2) := by
          unfold D
          rw [ENNReal.toReal_ofReal (by positivity)]
          field_simp
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) h 2) ENNReal.toReal_nonneg) (by positivity)
    _ ≤ (4*Real.pi)*(∫ z in T, (D z).toReal • g (p z)) := by
      rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply setIntegral_mono_set int _ (Eventually.of_forall fun _ hz => ball_subset_closedBall hz)
      exact Eventually.of_forall fun z => by
        change 0 ≤ (D z).toReal • g (p z)
        rw [smul_eq_mul]
        unfold g
        positivity
    _ ≤ (4*Real.pi)*(∫ x, g x ∂ν) := by
      rw [eq]
      exact mul_le_mul_of_nonneg_left (setIntegral_le_integral i
        (Eventually.of_forall fun _ => sq_nonneg _)) (by positivity)
    _ = ∫ x, g x ∂(ENNReal.ofReal (4*Real.pi) • ν) := by
      rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
    _ ≤ _ := hu

#print axioms disk_l2_dominated
end
end Bolza.Disk
