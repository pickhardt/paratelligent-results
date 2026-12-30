import NineteenTilesBase
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Null sets at the radial cutoffs

The two transition circles lie inside the embedded disk. Their Euclidean
area vanishes, so the local density formula gives zero surface area too.
Countably many chart centers and radii can be treated simultaneously. -/
namespace Bolza.PeriodDisk.BolzaSystole
open MeasureTheory Set
noncomputable section
set_option maxHeartbeats 2400000

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {ν : Measure X} {p : X → ℂ → X} (sys : BolzaSystole p)
    (charts : ∀ x, Disk.Chart ν (p x))
include sys charts

theorem radial_null (x : X) {r : ℝ} (hr : r ≤ 0.41) :
    ν (p x '' {z : ℂ | ‖z‖^2 = r}) = 0 := by
  let s := {z : ℂ | ‖z‖^2 = r}
  have sub : s ⊆ patch := by
    intro z hz
    rw [patch,Metric.mem_closedBall,dist_zero_right]
    apply le_of_sq_le_sq _ radius_pos.le
    rw [radius_sq]
    exact (show ‖z‖^2 = r from hz).le.trans hr
  have null : volume s = 0 := by
    apply measure_mono_null _ (Measure.addHaar_sphere volume (0:ℂ) (Real.sqrt r))
    intro z hz
    rw [Metric.mem_sphere,dist_zero_right,← (show ‖z‖^2 = r from hz),Real.sqrt_sq (norm_nonneg _)]
  have m : MeasurableSet s := measurableSet_eq_fun (by fun_prop) measurable_const
  rw [(charts x).area s m (sub.trans patch_small) ((sys.embedded x).mono sub),
    Measure.restrict_eq_zero.mpr null]
  simp

theorem radial_union_null {ι : Type*} [Countable ι] (x : ι → X) (r : ι → ℝ)
    (hr : ∀ i, r i ≤ 0.41) :
    ν (⋃ i, p (x i) '' {z : ℂ | ‖z‖^2 = r i}) = 0 :=
  measure_iUnion_null fun i => sys.radial_null charts (x i) (hr i)

theorem cutoffs_null {ι : Type*} [Countable ι] (x : ι → X) :
    ν (⋃ i, p (x i) '' {z : ℂ | ‖z‖^2 = 0.17 ∨ ‖z‖^2 = 0.23}) = 0 := by
  apply measure_iUnion_null
  intro i
  rw [setOf_or,image_union,measure_union_null_iff]
  exact ⟨sys.radial_null charts (x i) (by norm_num),sys.radial_null charts (x i) (by norm_num)⟩

theorem ae_cutoffs {ι : Type*} [Countable ι] (x : ι → X) :
    ∀ᵐ y ∂ν, ∀ i z, p (x i) z = y → ‖z‖^2 ≠ 0.17 ∧ ‖z‖^2 ≠ 0.23 := by
  filter_upwards [ae_iff.mpr (show ν {y | ¬ y ∉ ⋃ i, p (x i) ''
    {z : ℂ | ‖z‖^2 = 0.17 ∨ ‖z‖^2 = 0.23}} = 0 by
      simpa only [not_not,setOf_mem_eq] using sys.cutoffs_null charts x)] with y hy
  intro i z e
  exact not_or.mp (fun h => hy (mem_iUnion.mpr ⟨i,z,h,e⟩))

#print axioms radial_null
#print axioms radial_union_null
#print axioms cutoffs_null
#print axioms ae_cutoffs
end
end Bolza.PeriodDisk.BolzaSystole
