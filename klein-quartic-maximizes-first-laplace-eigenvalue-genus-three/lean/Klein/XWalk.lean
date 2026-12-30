import XSpin
/-! The transition across a vertex applies to a full disk neighbourhood. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000
open Hurwitz DeckFrame Symmetry.Canonical _root_.Metric

theorem change_inside (s : Wall) {z : ℂ} (h : ‖z‖ < 1) :
    ‖Glass.change s z‖ < 1 := by
  rw [← identify_mirror fixed_glass s h]
  exact mirror_in s h

theorem walk_relation (s t : Wall) (i : Face) (k : ℕ) {z : ℂ} (h : ‖z‖ < 1) :
    Related gamma (place (spinFace s t i k) z) (place i (spinMap s t k z)) := by
  induction k generalizing z with
  | zero => exact orbit_refl _
  | succ k ih =>
    have l := change_inside s h
    have r := change_inside t l
    exact orbit_trans (place_in _ h) (adjacent _ s h)
      (orbit_trans (place_in _ l) (adjacent _ t l) (ih r))

def crossAt (n : ℕ) := spinMap (pathWall n) (exitWall n) (exitOrder n / 2)

theorem walk (n : ℕ) (hn : n < 18) {z : ℂ} (h : ‖z‖ < 1) :
    Related gamma (place (pathFace (n+1)) z) (place (pathFace n) (crossAt n z)) := by
  rw [path_face_step n hn]
  exact walk_relation _ _ _ _ h

theorem cross_inside (n : ℕ) {z : ℂ} (h : ‖z‖ < 1) : ‖crossAt n z‖ < 1 := by
  unfold crossAt
  generalize exitOrder n / 2 = k
  induction k generalizing z with
  | zero => exact h
  | succ k ih => exact ih (change_inside _ (change_inside _ h))

#print axioms walk
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
