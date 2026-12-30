import UDomain

/-! The finite edge relation at a particular point of the closed
spectral sector. At a vertex all incident side reflections are allowed. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Symmetry.Canonical ComplexColumn
open Symmetry.Projective
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 29000

open Hurwitz _root_.Metric

def Star (z : ℂ) : Symmetry.G → Symmetry.G → Prop :=
  Relation.EqvGen (fun i j => ∃ n : Fin 3, onEdge n z ∧ j = Atlas.reflect false n i)

namespace DeckFrame

theorem step (i : Symmetry.G) (n : Fin 3) {w : ℂ} (hw : ‖w‖ < 1) :
    Related gamma ((frame (Atlas.reflect false n i)).atZ ((wall n).atZ w)) ((frame i).atZ w) := by
  let j := Atlas.reflect false n i
  obtain ⟨k,h⟩ := labelled_element (Atlas.wall n)
  have t : (item j).times (item k) = item i := by
    have t' : (item j).times (item k) = item (Atlas.reflect false n j) := by
      rw [h,enumeration,enumeration,Atlas.crossing false n j]
      rfl
    simpa only [j,Atlas.reflect_twice] using t'
  rw [←compose _ _ hw]
  exact equivalent _ _ (named_mul _ _ (frame_named j) (wall_named n k h) t) (frame_named i) hw

theorem forward (p : DeckFrame) {w : ℂ} (hw : ‖w‖ < 1) :
    p.atZ (p.inv.atZ w) = w := by
  have h := p.reverse (p.inv.maps hw)
  have t := congrArg p.inv.inv.atZ h
  rw [p.inv.reverse (p.maps (p.inv.maps hw)),p.inv.reverse hw] at t
  exact t

theorem at_cont (p : DeckFrame) {w : ℂ} (hw : ‖w‖ < 1) :
    ContinuousAt p.atZ w := by
  rw [show p.atZ = p.motion.atZ ∘ direct p.pos from funext (fun z => (p.motion_act z).symm)]
  exact (p.motion.jac (show ‖direct p.pos w‖ < 1 by rwa [direct_norm])).continuousAt.comp
    (direct p.pos).toContinuousLinearEquiv.continuous.continuousAt

theorem star_sound {z : ℂ} (hz : ‖z‖ < 1) {i j : Symmetry.G} (s : Star z i j) :
    Related gamma (place i z) (place j z) := by
  induction s with
  | rel i j h =>
    obtain ⟨n,hn,rfl⟩ := h
    exact orbit_symm (place_in _ hz) (across i n hz hn)
  | refl i => exact orbit_refl _
  | symm _ _ _ h => exact orbit_symm (place_in _ hz) h
  | trans _ _ _ _ _ h k => exact orbit_trans (place_in _ hz) h k

#print axioms step
#print axioms star_sound
end DeckFrame
end
end Klein.Stability.Tiles.Triangulation
