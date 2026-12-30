import WInputModes
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Extend the pullback of a disk function by a smooth radial cutoff.
Each trial chamber lies strictly inside the unchanged region. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
open _root_.Metric Hurwitz DeckFrame ComplexColumn
open scoped Topology ENat
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3700000
set_option maxRecDepth 34000

private theorem mobius_smooth (f : Motion) {z : ℂ} (h : ‖z‖ < 1) :
    ContDiffAt ℝ 2 f.atZ z := by
  have d : ContDiffAt ℂ 2 f.atZ z := by
    unfold Motion.atZ
    apply ContDiffAt.div
    · exact contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
    · exact contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_const.mul contDiffAt_id))
    · exact f.den_ne h
  exact d.restrict_scalars ℝ

theorem place_smooth (i : Atlas.Face) {z : ℂ} (h : ‖z‖ < 1) :
    ContDiffAt ℝ 2 (DeckFrame.place i) z := by
  have a : ContDiffAt ℝ 2 (direct (item i).sign) (Hurwitz.shift.atZ z) :=
    (direct (item i).sign).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt
  have y : ‖direct (item i).sign (Hurwitz.shift.atZ z)‖ < 1 := by
    rw [direct_norm]
    exact Hurwitz.shift.maps h
  exact ((mobius_smooth (lifts i) y).comp _ a).comp z (mobius_smooth Hurwitz.shift h)

theorem capped {v : ℂ → ℝ} (c : ContDiffOn ℝ 2 v (ball (0:ℂ) 1)) :
    ∃ P : RealField, (∀ i, ContDiff ℝ 2 (P i)) ∧
      ∀ (i : Atlas.Face) (z : ℂ), ‖z‖ < 0.4 → P i z = v (place i z) := by
  let b : ContDiffBump (0:ℂ) := ⟨0.4,0.8,by norm_num,by norm_num⟩
  refine ⟨fun i z => b z * v (place i z),fun i => contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro z
    by_cases h : ‖z‖ < 1
    · have m : place i z ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.mpr (place_in i h)
      exact (b.contDiffAt (n:=2)).mul ((c.contDiffAt (isOpen_ball.mem_nhds m)).comp z
        (place_smooth i h))
    · refine (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq ?_
      have u : 0.8 < ‖z‖ := lt_of_lt_of_le (by norm_num) (le_of_not_gt h)
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds u)] with y hy
      have a : b.rOut ≤ dist y 0 := by rw [dist_zero_right]; exact hy.le
      rw [b.zero_of_le_dist a,zero_mul]
  · intro i z h
    have a : z ∈ closedBall (0:ℂ) b.rIn := mem_closedBall_zero_iff.mpr h.le
    exact congrArg (· * v (place i z)) (b.one_of_mem_closedBall a) |>.trans (one_mul _)

#print axioms place_smooth
#print axioms capped
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken
