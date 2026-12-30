import XRun
/-! The arclength parameters and endpoint directions at a joint. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000
open Hurwitz DeckFrame Symmetry.Canonical _root_.Metric

def stop (n : ℕ) : ℝ := Glass.turn (backwards n)
def axisCurve (t : ℝ) : ℂ := W (t,0)

theorem axis_d (t : ℝ) : DifferentiableAt ℝ axisCurve t :=
  (W_smooth.differentiable (by norm_num) _).comp t
    (differentiableAt_id.prodMk (differentiableAt_const _))

theorem stop_alt (n : ℕ) : stop (n+1) = -stop n := by
  have r : backwards (n+1) = !backwards n := by
    by_cases k : n % 2 = 1
    · simp [backwards,k,show (n+1)%2=0 by omega]
    · simp [backwards,k,show (n+1)%2=1 by omega]
  rw [stop,stop,r]
  cases backwards n <;> simp [Glass.turn]

theorem stop_end (n : ℕ) : stop n = endY (!backwards n) := by
  unfold stop
  cases backwards n <;> rfl

theorem stop_in (n : ℕ) : stop n ∈ Atlas.interval := by
  rw [stop_end]
  cases backwards n <;> norm_num [endY,Atlas.interval]

theorem arrive (n : ℕ) : station n (stop n) = mark (n+1) := by
  rw [station,stop,next_mark]
  cases backwards n
  · exact pos_right _ false _
  · exact pos_left _ true _

theorem depart (n : ℕ) : station n (-stop n) = mark n := by
  rw [station,stop]
  cases backwards n
  · exact pos_left _ false _
  · simp only [Glass.turn,if_true,neg_neg]
    exact pos_right _ true _

theorem depart_next (n : ℕ) : station (n+1) (stop n) = mark (n+1) := by
  simpa only [stop_alt,neg_neg] using depart (n+1)

theorem joint (n : ℕ) (hn : n < 18) :
    pt (pathWall n) (stop n) = pt (pathWall (n+1)) (stop n) := by
  have h : pt (pathWall n) (stop n) = pt (pathWall (n+1)) (-stop (n+1)) := path_join n hn
  simpa only [stop_alt,neg_neg] using h

theorem joint_gauge (n : ℕ) (hn : n < 18) :
    Glass.gauge (path (n+1)) (stop n) = Glass.gauge (path n) (stop n) :=
  congrArg factor (joint n hn).symm

#print axioms joint_gauge
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
