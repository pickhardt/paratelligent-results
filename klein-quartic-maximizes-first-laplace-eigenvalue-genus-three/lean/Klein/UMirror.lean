import UPeriods

/-! In the analytic coordinate a signed frame acts by a motion after
possibly conjugating the input. This keeps the two columns compared
across a side in the same complex orientation. -/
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

def chartMotion (p : DeckFrame) :=
  (Layout.turned p.motion false).comp (Layout.turned Hurwitz.shift p.pos)

theorem chart_eval (p : DeckFrame) {z : ℂ} (hz : ‖z‖ < 1) :
    p.chartMotion.atZ (direct p.pos z) = conj (p.atZ (swap z)) := by
  have e : direct p.pos (Hurwitz.shift.atZ z) = direct false (direct p.pos (swap z)) := by
    cases p.pos <;> simp [swap,Hurwitz.shift,direct_value,Motion.atZ,map_div₀]
  rw [chartMotion,Motion.comp_apply _ _ (by rwa [direct_norm]),Layout.turned_apply,
    e,Layout.turned_apply,p.motion_act]
  rfl

theorem matched (i : Symmetry.G) (n : Fin 3) :
    ((frame i).mul (wall n)).pos = (frame (Atlas.reflect false n i)).pos :=
  (sign _ (right_wall _ (frame_named i) n)).symm.trans (sign _ (frame_named _))

end DeckFrame
open DeckFrame
namespace Uniformizer

def Edges (u : Uniformizer) : Prop :=
  ∀ (i : Symmetry.G) (n : Fin 3) (z : ℂ), z ∈ sector → onEdge n z →
    u.mapDisk (place i z) = u.mapDisk (place (Atlas.reflect false n i) z)

theorem edges_of_periods (u : Uniformizer)
    (h : ∀ x y, ‖x‖ < 1 → ‖y‖ < 1 → Related gamma x y → u.mapDisk x = u.mapDisk y) :
    u.Edges := by
  intro i n z hz he
  exact (h _ _ (place_in _ hz.1) (place_in _ hz.1) (across i n hz.1 he)).symm

#print axioms edges_of_periods
end Uniformizer
end
end Klein.Stability.Tiles.Triangulation
