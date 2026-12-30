import HMonicMeas
import HSmooth

/-! # Measurability of the smooth quadratic blend

Read the averaged value from its regular local coefficient.
This avoids any measurability condition on the individual
extensions past the support of the six cutoffs.
-/
namespace Bolza.Quasi.Surface.Layout
open MeasureTheory Filter Topology Weight Poincare Poincare.Center Set Metric
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {centered : Tube.Centered p} {charts : ∀ x, Disk.Chart ν (p x)}
    (q : Layout ν p centered charts) (d : DiskColumn p q.center q.mirrors)
    (m : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => p x z)

omit [T2Space X] in
theorem blendCoeff_local (x : X) {z : ℂ} (hz : z ∈ ball (0:ℂ) diskRadius) :
    q.blendCoeff d (p x z) = express (square centered x z) z (q.blendChart d x z / 4) := by
  let b := q.blendChart d x z / 4
  let u := express (square centered x z) z b
  have e := recover centered x hz (b:=b) (d:=star u) (star_star u)
  have a : 4 * b = q.blendChart d x z := by unfold b; ring
  rw [a,blendChart] at e
  have hz' := QCenter.small_ball (ball_subset_closedBall hz)
  have n : deriv (transition centered x z) z ≠ 0 := by
    rw [transition,deriv_shift hz']
    exact div_ne_zero (norm_ne_zero_iff.mp ((unit centered x hz').trans_ne one_ne_zero))
      (gap_ne (by simpa only [mem_ball,dist_zero_right] using hz'))
  exact star_injective (mul_left_cancel₀ (by norm_num : (4:ℂ) ≠ 0)
    (mul_left_cancel₀ (pow_ne_zero 2 n) e))

include m in
theorem blendCoeff_measurable : Measurable (q.blendCoeff d) := by
  apply local_section_measurable (c:=centered) m
  intro x
  have r : 0 < diskRadius := by
    rw [diskRadius,Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by norm_num)) (Real.cosh_pos _)
  have a := (q.blendChart_smooth d x).eventually (by norm_num)
  obtain ⟨V,hV,op,zero⟩ := _root_.mem_nhds_iff.mp (inter_mem (ball_mem_nhds (0:ℂ) r) a)
  refine ⟨V,op,zero,?_,fun z => q.blendChart d x z / 4,?_,?_⟩
  · exact fun _ hz => QCenter.small_ball (ball_subset_closedBall (hV hz).1)
  · exact fun z hz => ((show ContDiffAt ℝ 1 (q.blendChart d x) z from
      (hV hz).2).continuousAt.div_const 4).continuousWithinAt
  · exact fun _ hz => q.blendCoeff_local d x (hV hz).1

include m in
theorem blendChart_measurable : ∀ᶠ z in 𝓝 (0:ℂ), Measurable (fun x => q.blendChart d x z) := by
  filter_upwards [m,phase_measurable centered m,ball_mem_nhds (0:ℂ) one_pos] with z mz mr hz
  simp only [blendChart,transition,deriv_shift hz]
  exact ((mr.div_const _).pow_const 2).mul
    (measurable_const.mul (Complex.continuous_conj.measurable.comp
      ((q.blendCoeff_measurable d m).comp mz)))

#print axioms blendCoeff_measurable
#print axioms blendChart_measurable
end
end Bolza.Quasi.Surface.Layout
