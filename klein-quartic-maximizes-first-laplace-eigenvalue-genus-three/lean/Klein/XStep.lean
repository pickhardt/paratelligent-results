import XContact
/-! Propagation of the developed axis from one wall to the next. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000
open Hurwitz DeckFrame Symmetry.Canonical _root_.Metric

def node (n : ℕ) := pt (pathWall n) (stop n)
def velocity (n : ℕ) :=
  (stop n * Glass.gauge (path n) (stop n)) • unitDir (pathWall n) false (stop n)

def Turn (n : ℕ) :=
  crossAt n (node n) = node n ∧ DifferentiableAt ℝ (crossAt n) (node n) ∧
    fderiv ℝ (crossAt n) (node n) (unitDir (pathWall (n+1)) false (stop n)) =
      -unitDir (pathWall n) false (stop n)

theorem joint_left (n : ℕ) :
    geo n (mark (n+1)) = node n ∧ HasDerivAt (geo n) (velocity n) (mark (n+1)) := by
  rw [← arrive n]
  exact ⟨geo_point n _ (stop_in n),geo_speed n _ (stop_in n)⟩

theorem joint_right (n : ℕ) (hn : n < 18) (u : Turn n) :
    crossAt n (geo (n+1) (mark (n+1))) = node n ∧
    HasDerivAt (crossAt n ∘ geo (n+1)) (velocity n) (mark (n+1)) := by
  rw [← depart_next n]
  have l := (geo_point (n+1) (stop n) (stop_in n)).trans (joint n hn).symm
  refine ⟨(congrArg _ l).trans u.1,?_⟩
  have a := u.2.1.hasFDerivAt.comp_hasDerivAt_of_eq _ (geo_speed (n+1) (stop n) (stop_in n)) l.symm
  rw [map_smul,u.2.2,joint_gauge _ hn,show Glass.turn (backwards (n+1)) = -stop n from stop_alt n,
    neg_mul,neg_smul,smul_neg,neg_neg] at a
  exact a

theorem step_motion (n : ℕ) (hn : n < 18) (u : Turn n) :
    ∃ k ∈ gamma, k.comp (travelMotion n) = travelMotion (n+1) := by
  let f := (chartMotion n).atZ
  let w := f ∘ crossAt n ∘ geo (n+1)
  have l := joint_left n
  have r := joint_right n hn u
  have m : ‖node n‖ < 1 := l.1 ▸ geo_inside n (mark (n+1))
  have d := (motion_d (chartMotion n) m).hasFDerivAt
  have a : w (mark (n+1)) = (travelMotion n).atZ (axisCurve (mark (n+1))) := by
    rw [travel_eq,l.1]
    exact congrArg f r.1
  have c (t : ℝ) : Related gamma (w t) ((travelMotion (n+1)).atZ (axisCurve t)) := by
    have z := geo_inside (n+1) t
    have j := cross_inside n z
    change Related gamma ((chartMotion n).atZ (crossAt n (geo (n+1) t))) _
    rw [travel_eq,all_chart n hn.le j,all_chart (n+1) hn z]
    exact orbit_symm (place_in _ z) (walk n hn z)
  have e : (travelMotion n).atZ ∘ axisCurve = f ∘ geo n := funext (travel_eq n)
  refine contact _ _ _ w a (d.comp_hasDerivAt_of_eq _ r.2 r.1.symm) ?_ c
  rw [e]
  exact d.comp_hasDerivAt_of_eq _ l.2 l.1.symm

#print axioms step_motion
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
