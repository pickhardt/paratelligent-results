import USymmetry
import UWall
import UCut

/-! Positions of the 336 labelled chambers. All center calculations
use the trial coordinate of the spectral surface. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Symmetry.Canonical ComplexColumn
open Symmetry.Projective
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 29000

open Hurwitz _root_.Metric
namespace DeckFrame

def place (i : Symmetry.G) (z : ℂ) := diskAct lifts i (Hurwitz.shift.atZ z)

theorem place_in (i : Symmetry.G) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖place i z‖ < 1 := act_inside _ _ (Hurwitz.shift.maps hz)

theorem place_at (i : Symmetry.G) {z : ℂ} (hz : ‖z‖ < 1) :
    place i z = conj ((frame i).atZ (swap z)) := by
  have e : conj (Hurwitz.shift.atZ z) = swap z := by
    simp [swap,Hurwitz.shift,Motion.atZ,map_div₀]
  rw [place,lifts_at _ (Hurwitz.shift.maps hz),e]

theorem place_zero {z : ℂ} (hz : ‖z‖ < 1) :
    place 0 z = Hurwitz.shift.atZ z := by
  rw [place,lifts_at _ (Hurwitz.shift.maps hz),frame_zero,id_apply,starRingEnd_self_apply]

theorem place_cover {z : ℂ} (hz : ‖z‖ < 1) :
    ∃ u ∈ sector, ∃ k, Related gamma (place k u) z := by
  obtain ⟨w,m,i,e⟩ := frame_cover (z:=conj z) (by simpa using hz)
  have l := swap_maps m.1
  refine ⟨swap w,(sector_iff l).mpr (by rwa [swap_involution m.1]),i,?_⟩
  rw [place_at _ l,swap_involution m.1]
  simpa only [starRingEnd_self_apply] using orbit_conj ((frame i).maps m.1) e

theorem across (i : Symmetry.G) (w : Fin 3) {z : ℂ} (hz : ‖z‖<1) (he : onEdge w z) :
    Related gamma (place (Atlas.reflect false w i) z) (place i z) := by
  obtain ⟨k,h⟩ := labelled_element (Atlas.wall w)
  have t : (item i).times (item k) = item (Atlas.reflect false w i) := by
    rw [h,enumeration,enumeration,Atlas.crossing]
    rfl
  have p := named_mul _ _ (frame_named i) (wall_named w k h) t
  have n := swap_maps hz
  have e := equivalent _ _ (frame_named _) p n
  rw [compose _ _ n,(wall_iff w hz).mpr he] at e
  rw [place_at _ hz,place_at _ hz]
  exact orbit_conj ((frame _).maps n) e

theorem as_motion (i : Symmetry.G) {z : ℂ} (hz : ‖z‖<1) :
    place i z = ((lifts i).comp (Layout.turned Hurwitz.shift (item i).sign)).atZ
      (direct (item i).sign z) := by
  rw [Motion.comp_apply _ _ (by rwa [direct_norm]),Layout.turned_apply]
  rfl

theorem place_cont (i : Symmetry.G) : ContinuousOn (place i) (ball 0 1) := by
  intro z h
  have hz : ‖z‖ < 1 := by simpa [mem_ball] using h
  have s := Hurwitz.shift.maps hz
  have a : ContinuousAt (direct (item i).sign) (Hurwitz.shift.atZ z) :=
    (direct (item i).sign).toContinuousLinearEquiv.continuous.continuousAt
  exact ((((lifts i).jac (show ‖direct (item i).sign (Hurwitz.shift.atZ z)‖<1 by
    rwa [direct_norm])).continuousAt.comp a).comp (Hurwitz.shift.jac hz).continuousAt).continuousWithinAt

#print axioms across
#print axioms place_cover
end DeckFrame
end
end Klein.Stability.Tiles.Triangulation
