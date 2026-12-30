import SixteenTransfer
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Scalar identities near a regular point

On a disk where both sides of an almost everywhere equality are regular,
the area law upgrades it to equality of germs. No regularity across a
seam is needed.
-/
namespace Bolza.Disk.Chart
open MeasureTheory Metric Filter Topology Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {ν : Measure X} {p : ℂ → X} (c : Disk.Chart ν p)
    (inj : InjOn p (patch 0.41))

include c inj in
theorem regular_chart_eq {f g : X → ℝ}
    (eq : f =ᵐ[ENNReal.ofReal (4*Real.pi) • ν] g)
    (u : ContDiffAt ℝ 2 (fun z : ℂ => f (p (z/2))) 0)
    (v : ContDiffAt ℝ 2 (fun z : ℂ => g (p (z/2))) 0) :
    (fun z : ℂ => f (p (z/2))) =ᶠ[𝓝 0] fun z => g (p (z/2)) := by
  have ev : f =ᵐ[ν] g := (Measure.ae_smul_measure_iff (by positivity :
    ENNReal.ofReal (4*Real.pi) ≠ 0)).mp eq
  have base := (c.preserve (b:=0.41) (by norm_num) inj).quasiMeasurePreserving.ae
    (ae_restrict_of_ae ev)
  have unweighted : f ∘ p =ᵐ[volume.restrict (patch 0.41)] g ∘ p := by
    filter_upwards [(ae_withDensity_iff den_meas).mp base,
      ae_restrict_mem (μ:=volume) (s:=patch 0.41) measurableSet_closedBall] with z he hz
    have hb := patch_small (by norm_num : (0.41:ℝ) < 1) hz
    rw [mem_ball,dist_zero_right] at hb
    have hp : 0 < 1-‖z‖^2 := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hb (by decide))
    exact he (by unfold den; positivity)
  have e (k : X → ℝ) (h : ContDiffAt ℝ 2 (fun z : ℂ => k (p (z/2))) 0) :
      ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt (k ∘ p) z := by
    have hh : ContDiffAt ℝ 2 (k ∘ p) 0 := by
      have comp := (show ContDiffAt ℝ 2 (fun z : ℂ => k (p (z/2))) ((0:ℂ)*2)
        by simpa using h).comp (0:ℂ) (show ContDiffAt ℝ 2 (fun z : ℂ => z * 2) 0 by exact contDiffAt_id.mul contDiffAt_const)
      simpa [Function.comp_def] using comp
    exact (hh.eventually (by norm_num)).mono fun _ hz => hz.continuousAt
  have nb := ((e f u).and (e g v)).and
    (show ∀ᶠ z in 𝓝 (0:ℂ), z ∈ patch 0.41 from closedBall_mem_nhds _ (by positivity))
  obtain ⟨s,hs,ho,hz⟩ := _root_.mem_nhds_iff.mp nb
  have agree : EqOn (f ∘ p) (g ∘ p) s := by
    apply Measure.eqOn_open_of_ae_eq
      (ae_restrict_of_ae_restrict_of_subset (fun z h => (hs h).2) unweighted) ho
    · exact fun z h => (hs h).1.1.continuousWithinAt
    · exact fun z h => (hs h).1.2.continuousWithinAt
  have t : Tendsto (fun z : ℂ => z/2) (𝓝 0) (𝓝 0) := by
    simpa using ((continuousAt_id (x:=(0:ℂ))).div_const (2:ℂ)).tendsto
  filter_upwards [t (ho.mem_nhds hz)] with z h
  exact agree h

#print axioms regular_chart_eq
end
end Bolza.Disk.Chart
