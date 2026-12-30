import NTArclength
import XArcs

/-! # Oriented arclength on a mirror edge
The primitive starts at the left or right endpoint of the target
interval according to the orientation. The conformal denominator
stays nonzero near every point of the closed source interval, so
the derivative at each endpoint is a two-sided derivative. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Klein.Column
open scoped Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option maxRecDepth 38000

variable (b : ℕ)

private theorem jac_den_cont :
    Continuous (fun t => 2 * factor (pt (Glass.wallAt b) t)) := by
  have h (s : Wall) : Continuous (pt s) := by
    unfold pt
    fin_cases s <;> simp [pt,Slice.mirror,Slice.straight,Slice.line,Slice.center,Slice.circular,
      Slice.arc,Slice.spiral] <;> fun_prop
  have e := h (Glass.wallAt b)
  unfold factor
  fun_prop

theorem jac_at (y : ℝ) (hy : y ∈ Set.Icc (-1:ℝ) 1) : ContinuousAt (Glass.jac b) y := by
  refine continuousAt_const.div (jac_den_cont b).continuousAt ?_
  linarith only [(Atlas.conformal (Glass.wallAt b) y (abs_le.mpr hy)).1]

theorem jac_pos (y : ℝ) (hy : y ∈ Set.Icc (-1:ℝ) 1) : 0 < Glass.jac b y :=
  sideWeight_pos ((Glass.wallAt b,brightOf 0),⟨y,hy⟩)

theorem jac_integral : (∫ t in (-1:ℝ)..1, Glass.jac b t) = Atlas.length (Glass.wallAt b) := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),← integral_Icc_eq_integral_Ioc]
  rfl

theorem length_pos : 0 < Atlas.length (Glass.wallAt b) := by
  rw [←jac_integral]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on (Glass.jac_cont b).intervalIntegrable
    (fun y hy => jac_pos b y (Set.Ioo_subset_Icc_self hy)) (by norm_num)

variable (rev : Bool) (l : ℝ)

def pos (y : ℝ) : ℝ :=
  (if rev then l + Atlas.length (Glass.wallAt b) else l) +
    Glass.turn rev * ∫ t in (-1:ℝ)..y, Glass.jac b t

theorem pos_left : pos b rev l (-1) = if rev then l + Atlas.length (Glass.wallAt b) else l := by
  simp [pos]

theorem pos_right : pos b rev l 1 = if rev then l else l + Atlas.length (Glass.wallAt b) := by
  cases rev <;> simp [pos,Glass.turn,jac_integral]

theorem pos_diff (y : ℝ) (hy : y ∈ Set.Icc (-1:ℝ) 1) :
    HasDerivAt (pos b rev l) (Glass.turn rev * Glass.jac b y) y := by
  have i : IntervalIntegrable (Glass.jac b) volume (-1:ℝ) y := by
    apply (Glass.jac_cont b).intervalIntegrable.mono_set
    rw [Set.uIcc_of_le hy.1,Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact Set.Icc_subset_Icc_right hy.2
  have m : Measurable (Glass.jac b) := measurable_const.div (jac_den_cont b).measurable
  have d := intervalIntegral.integral_hasDerivAt_right i
    m.aestronglyMeasurable.stronglyMeasurableAtFilter (jac_at b y hy)
  exact (d.const_mul (Glass.turn rev)).const_add _

#print axioms length_pos
#print axioms pos_left
#print axioms pos_right
#print axioms pos_diff
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
