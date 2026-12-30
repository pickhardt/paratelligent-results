import WPoint
import SixteenTransfer
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! # The centered disk area formula implies full support

Any neighborhood of x pulls back to a neighborhood of 0 in the
embedded disk. Its density is positive there. This gives the full
support used by the pointwise mass estimate. -/
namespace Bolza.Disk
open MeasureTheory Set Metric Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {ν : Measure X} {p : X → ℂ → X}

/-- Every nonempty open set has positive measure. -/
theorem open_pos_from_charts (charts : ∀ x, Chart ν (p x)) (center : ∀ x, p x 0 = x)
    (small : ∀ x, InjOn (p x) (patch 0.41)) : ν.IsOpenPosMeasure := by
  constructor
  rintro U o ⟨x,hx⟩ empty
  have negligible : ∀ᵐ y ∂ν, y ∉ U := by simpa [ae_iff] using empty
  have pulled := ((charts x).preserve (b:=0.41) (by norm_num) (small x)).quasiMeasurePreserving.ae
    (ae_restrict_of_ae negligible)
  have h : ∀ᵐ z ∂volume.restrict (patch 0.41), p x z ∉ U := by
    filter_upwards [(ae_withDensity_iff den_meas).mp pulled,
      ae_restrict_mem (μ:=volume) (s:=patch 0.41) measurableSet_closedBall] with z he hz
    have hb := patch_small (by norm_num : (0.41:ℝ) < 1) hz
    rw [mem_ball,dist_zero_right] at hb
    have hp : 0 < 1-‖z‖^2 := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hb (by decide))
    exact he (by unfold den; positivity)
  have hz : volume.restrict (patch 0.41) (p x ⁻¹' U) = 0 := by
    simpa [ae_iff,Set.preimage] using h
  rw [Measure.restrict_apply ((charts x).meas o.measurableSet)] at hz
  have hp : ContinuousAt (p x) 0 :=
    (charts x).cont.continuousAt (ball_mem_nhds _ one_pos)
  have hN : p x ⁻¹' U ∈ 𝓝 0 := hp.preimage_mem_nhds (o.mem_nhds (by rwa [center]))
  exact (Measure.measure_pos_of_mem_nhds volume
    (inter_mem hN (show patch 0.41 ∈ 𝓝 (0 : ℂ) from closedBall_mem_nhds _ (by positivity)))).ne' hz

#print axioms open_pos_from_charts
end
end Bolza.Disk
