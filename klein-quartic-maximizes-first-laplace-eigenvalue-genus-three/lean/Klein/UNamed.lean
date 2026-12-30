import ULabels
import URegionCover

/-! The wall labelling agrees with the projective action used by
the spectral column. The spanning tree now lifts every chamber. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Symmetry.Canonical ComplexColumn
open Symmetry.Projective
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 29000

open Hurwitz
namespace DeckFrame

def wall : Fin 3 → DeckFrame
  | 0 => w0
  | 1 => w1
  | _ => w2

theorem id_named : id.Named 0 := by
  refine ⟨1,by decide,?_⟩
  simp [reduced,id,reduce,e0,residue_one,residue_zero,red_one,rep_zero,Mat.scaled_one]

theorem wall_named (w : Fin 3) (i : Symmetry.G) (h : item i = Column.side w) :
    (wall w).Named i := by
  rw [Named,rep,h]
  have e : (w = 0 ∨ w = 1 ∨ w = 2) := by omega
  rcases e with rfl | rfl | rfl
  · refine ⟨-1,by decide,?_⟩
    change j0.reduce.mul K7 = Mat.scaled (-1) (mat (Column.side 0))
    simpa only [reduce,j0,residue_one,residue_zero] using J7_side
  · refine ⟨1,by decide,?_⟩
    change i0.reduce.mul K7 = Mat.scaled 1 (mat (Column.side 1))
    simpa only [reduce,i0,residue_one,residue_zero,Mat.scaled_one] using I7_side
  · refine ⟨1,by decide,?_⟩
    change e0.reduce.mul K7 = Mat.scaled 1 (mat (Column.side 2))
    simpa only [reduce,e0,residue_one,residue_zero,Mat.scaled_one,red_one,Mat.id_mul] using K7_side

theorem exists_frame (i : Symmetry.G) : ∃ p : DeckFrame, p.Named i := by
  refine Atlas.path (fun j => ∃ p : DeckFrame, p.Named j) ⟨id,id_named⟩ ?_ i
  rintro w j ⟨p,hp⟩
  obtain ⟨k,h⟩ := labelled_element (Atlas.wall w)
  refine ⟨(wall w).mul p,named_mul _ _ (wall_named w k h) hp ?_⟩
  rw [h,enumeration,enumeration,Atlas.crossing]
  rfl

def frame (i : Symmetry.G) := if i = 0 then id else (exists_frame i).choose

theorem frame_named (i : Symmetry.G) : (frame i).Named i := by
  rw [frame]
  split
  · subst i
    exact id_named
  · exact (exists_frame i).choose_spec

theorem frame_zero : frame 0 = id := if_pos rfl

theorem frame_product (i j k : Symmetry.G) (e : (item i).times (item j) = item k)
    {z : ℂ} (hz : ‖z‖ < 1) :
    Related gamma ((frame k).atZ z) ((frame i).atZ ((frame j).atZ z)) := by
  rw [←compose _ _ hz]
  exact equivalent _ _ (frame_named k) (named_mul _ _ (frame_named i) (frame_named j) e) hz

theorem frame_cover {z : ℂ} (hz : ‖z‖ < 1) :
    ∃ w ∈ region, ∃ k, Related gamma ((frame k).atZ w) z := by
  obtain ⟨w,hw,i,hi⟩ := covers hz
  exact ⟨w,hw,i,hi _ (frame_named i)⟩

#print axioms frame_cover
#print axioms frame_product
end DeckFrame
end
end Klein.Stability.Tiles.Triangulation
