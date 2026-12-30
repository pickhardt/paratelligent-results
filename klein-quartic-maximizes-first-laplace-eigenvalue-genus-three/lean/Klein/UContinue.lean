import UMirror
import UIdentity
import UArc
import UVolume

/-! Analytic continuation of edge agreement supplies all periods.
The two sides are compared as projective points, so an arbitrary
holomorphic rescaling of the lift has no effect. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Symmetry.Canonical ComplexColumn
open Symmetry.Projective
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 29000

open Hurwitz DeckFrame
namespace Uniformizer

theorem transitions (u : Uniformizer) (h : u.Edges) : Transitions (charts u.mapDisk) := by
  intro i n z hz
  let j := Atlas.reflect false n i
  let p := (frame i).mul (wall n)
  let q := frame j
  have s : p.pos = q.pos := matched i n
  have l (t : ℂ) (ht : ‖t‖ < 1) :
      p.chartMotion.atZ (direct p.pos t) = conj ((frame i).atZ ((wall n).atZ (swap t))) := by
    rw [p.chart_eval ht,show p = (frame i).mul (wall n) from rfl,compose _ _ (swap_maps ht)]
  have r (t : ℂ) (ht : ‖t‖ < 1) :
      q.chartMotion.atZ (direct p.pos t) = conj ((frame j).atZ (swap t)) := by
    rw [s,q.chart_eval ht]
  obtain ⟨x,hx,fre⟩ := arc n
  have ext : ∃ᶠ t in 𝓝[≠] x, u.mapDisk (p.chartMotion.atZ (direct p.pos t)) =
      u.mapDisk (q.chartMotion.atZ (direct p.pos t)) := by
    refine fre.mono ?_
    rintro t ⟨m,e⟩
    rw [l t m.1,r t m.1,(wall_iff n m.1).mpr e,←place_at _ m.1,←place_at _ m.1]
    exact h i n t m e
  have t := u.extend _ _ _ hx ext _ (swap_maps hz)
  rw [l _ (swap_maps hz),r _ (swap_maps hz),swap_involution hz] at t
  exact t

theorem periods_iff (u : Uniformizer) : u.Edges ↔
    ∀ x y, ‖x‖ < 1 → ‖y‖ < 1 → Related gamma x y → u.mapDisk x = u.mapDisk y :=
  ⟨fun h => (finite_periods _).mp (u.transitions h),u.edges_of_periods⟩

#print axioms periods_iff
end Uniformizer

structure EdgeModel where
  disk : Uniformizer
  edges : disk.Edges
  area : Measure KleinCurve
  [finite : IsFiniteMeasure area]
  mass : area.real Set.univ = 8 * Real.pi
  local_area : ∀ f : Motion, ∀ b : Bool, PatchLaw area (fun z => disk.mapDisk (f.atZ (direct b z)))

attribute [local instance] EdgeModel.finite

def EdgeModel.metric (e : EdgeModel) : MetricCover :=
  ⟨e.disk,e.disk.periods_iff.mp e.edges,e.area,e.mass,e.local_area⟩

#print axioms EdgeModel.metric
end
end Klein.Stability.Tiles.Triangulation
