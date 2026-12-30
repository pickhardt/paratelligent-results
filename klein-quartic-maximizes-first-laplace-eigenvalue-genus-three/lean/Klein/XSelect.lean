import WCore
import NTBanks
import Mathlib.Data.List.FinRange

/-! # The thirty-six oriented banks of the cut

Each entry of the finite trial list determines a side of a bright
triangle together with a choice of bank. The pair recovers the tile
label and the wall, hence two entries never use the same bank. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Gallery Finset
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000

abbrev Port := Atlas.Bank × Bool

def faceOf (b : Fin 36) : Face :=
  ⟨Atlas.index (tile b).2,
    (decode _ (Glass.valid b (mem_range.mpr b.isLt)).2.1).1⟩

theorem faceOf_rep (b : Fin 36) : Atlas.rep (faceOf b) = (tile b).2 :=
  (decode _ (Glass.valid b (mem_range.mpr b.isLt)).2.1).2

def brightOf (b : Fin 36) : Bright :=
  ⟨if (tile b).2.sign then faceOf b else reflect false (Glass.wallAt b) (faceOf b),by
    cases e : (tile b).2.sign <;> simp [Atlas.sign,faceOf_rep,e]⟩

def port (b : Fin 36) : Port :=
  ((Glass.wallAt b,brightOf b),!(tile b).2.sign)

theorem port_wall (b : Fin 36) : (port b).1.1 = Glass.wallAt b := rfl

theorem port_sign (b : Fin 36) : (port b).2 = !(tile b).2.sign := rfl

def onTile (e : Port) : Face :=
  if e.2 then reflect false e.1.1 e.1.2.val else e.1.2.val

theorem port_tile (b : Fin 36) : onTile (port b) = faceOf b := by
  simp only [onTile,port,brightOf]
  cases e : (tile b).2.sign <;> simp [reflect_twice]

theorem port_face (b : Fin 36) (y : Atlas.interval) :
    Atlas.rep (bankFace ((port b).1,y) (port b).2) = (tile b).2 := by
  change Atlas.rep (onTile (port b)) = _
  rw [port_tile,faceOf_rep]

set_option maxHeartbeats 32000000 in
theorem tile_inj : Function.Injective (fun b : Fin 36 => tile b) := by
  apply List.nodup_ofFn.mp
  decide +kernel

theorem port_inj : Function.Injective port := by
  intro a b e
  apply tile_inj
  refine Prod.ext ?_ ?_
  · have t : (port a).1.1 = (port b).1.1 := congrArg (fun i => i.1.1) e
    rw [port_wall,port_wall] at t
    exact ((Glass.valid a (mem_range.mpr a.isLt)).1.symm.trans (congrArg Fin.val t)).trans
      (Glass.valid b (mem_range.mpr b.isLt)).1
  · rw [← faceOf_rep a,← faceOf_rep b,← port_tile a,← port_tile b,e]

def selected (r : Bool) (p : Sides) : Prop := (p.1,r) ∈ Set.range port

theorem selected_measurable (r : Bool) : MeasurableSet {p : Sides | selected r p} :=
  (Set.to_countable {e : Atlas.Bank | (e,r) ∈ Set.range port}).measurableSet.preimage measurable_fst

theorem selected_port (b : Fin 36) (y : Atlas.interval) :
    selected (port b).2 ((port b).1,y) :=
  ⟨b,rfl⟩

#print axioms port_inj
#print axioms port_face
#print axioms selected_measurable

end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut

