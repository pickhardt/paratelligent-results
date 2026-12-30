import LTest
import LRank
import WPointDisk

/-! # The upper bound for the canonical weak harmonic kernel

The section space and full test domain are those of WCoreLinear.
The embedded disk follows from the Bolza displacement estimate.
-/
namespace Bolza.WeakRank
open MeasureTheory Set Metric Filter Topology Complex Poincare Poincare.Center Lowering
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 27000

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] {p : X → ℂ → X}
    (c : Tube.Centered p) (m : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => p x z)

private theorem inside : patch ⊆ ball (0:ℂ) 1 :=
  Disk.patch_small (by norm_num : (0.41:ℝ) < 1)

def rotation (x : X) (z : ℂ) := (phase c x z)^2

omit [MeasurableSpace X] in
theorem unit_rotation (x : X) (z : ℂ) (hz : z ∈ patch) : ‖rotation c x z‖ = 1 := by
  rw [rotation,norm_pow,Center.unit c x (inside hz),one_pow]

variable [CompactSpace X] [BorelSpace X] {ν : Measure X}
    (charts : ∀ x, Disk.Chart ν (p x)) (inj : ∀ x, InjOn (p x) patch)

include m charts in
theorem phase_fixed (x : X) : Measurable (patch.indicator (rotation c x)) := by
  have a : Measurable (patch.indicator (phase c x)) := by
    apply measurable_rotation c m measurable_patch measurable_id (charts x).meas
      (phase c x) (fun t z => p x (z+t))
    · exact Eventually.of_forall fun t => (charts x).meas.comp (measurable_id.add_const t)
    · exact fun _ h => inside h
    · intro z hz
      have e : Tendsto (fun t : ℂ => z+t) (𝓝 0) (𝓝 z) := by
        simpa using (continuousAt_id (x:=(0:ℂ))).const_add z
      filter_upwards [e.eventually (isOpen_ball.mem_nhds (inside hz))] with t ht
      exact (Center.change c x (inside hz) ht).symm
  have b : (patch.indicator (rotation c x)) =
      fun z => (patch.indicator (phase c x) z)^2 := by
    ext1 z
    by_cases h : z ∈ patch <;> simp [h,rotation]
  rw [b]
  exact a.pow_const _

variable [T2Space X] [IsProbabilityMeasure ν]
local instance finiteVol (ν : Measure X) [IsProbabilityMeasure ν] : IsFiniteMeasure (vol ν) := by
  constructor
  simp [vol]

include m inj in
theorem testing [(vol ν).IsOpenPosMeasure] (s : Stokes c (vol ν)) (x : X) :
    Supplies ((canonical c (vol ν)).core s).diskTests (p x) (p x '' patch) (rotation c x) := by
  intro ψ sm supp
  have lt : (0.636:ℝ) < Real.sqrt 0.41 := by
    apply (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 0.636)).mpr
    norm_num
  have sub : closedBall (0:ℂ) 0.636 ⊆ patch := closedBall_subset_closedBall lt.le
  obtain ⟨t,inD,out⟩ := disk_test c s m x (by norm_num : (0:ℝ) < 0.636) lt
    (by rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)]; norm_num)
    (inj x) (ψ:=ψ) (fun z _ => sm z)
    (fun z _ h => supp z (by simpa only [mem_closedBall,dist_zero_right,not_le] using h))
  refine ⟨t,?_,fun y hy => out y (fun h => hy (image_mono sub h))⟩
  intro z hz
  by_cases h : z ∈ ball (0:ℂ) (Real.sqrt 0.41)
  · exact inD z h
  have hn : 0.636 < ‖z‖ := by
    rw [mem_ball,dist_zero_right,not_lt] at h
    exact lt.trans_le h
  have n : p x z ∉ p x '' closedBall (0:ℂ) 0.636 := by
    rintro ⟨w,hw,eq⟩
    have e := inj x (sub hw) hz eq
    rw [e,mem_closedBall,dist_zero_right] at hw
    exact (not_le.mpr hn) hw
  have zero : ψ =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [continuousAt_id.norm.eventually (lt_mem_nhds hn)] with w hw
    exact supp w hw
  rw [out _ n,D,zero.fderiv_eq]
  simp

include m charts inj in
theorem canonical_bound (s : Stokes c (vol ν)) :
    Module.rank ℝ ((canonical c (vol ν)).core s).diskTests.toLowering.harmonic ≤ 6 := by
  letI : ν.IsOpenPosMeasure := Disk.open_pos_from_charts charts c.center inj
  letI : (vol ν).IsOpenPosMeasure := Measure.isOpenPosMeasure_smul ν
    (by positivity : ENNReal.ofReal (4*Real.pi) ≠ 0)
  exact rank_of_disks (ν:=ν) (p:=p) c.op c.center (fun x => (charts x).area) inj
    (fun x => (charts x).preserve (by norm_num : (0.41:ℝ) < 1) (inj x))
    (rotation c) (phase_fixed c m charts) (unit_rotation c)
    (fun _ h => DiskTests.harmonic_turn _ (rotates c (vol ν) s) h)
    (testing c m inj s)

include m charts in
theorem systole_bound (sys : PeriodDisk.BolzaSystole p) (s : Stokes c (vol ν)) :
    Module.rank ℝ ((canonical c (vol ν)).core s).diskTests.toLowering.harmonic ≤ 6 :=
  canonical_bound c m charts sys.embedded s

#print axioms canonical_bound
#print axioms systole_bound
end
end Bolza.WeakRank
