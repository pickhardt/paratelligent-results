import UUnique
import UModel
import UAreaInvariant

/-! The arithmetic placement and the local area law give all the
volume data for the disk quotient. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Symmetry.Canonical ComplexColumn
open Symmetry.Projective
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 29000
open Hurwitz DeckFrame _root_.Metric ComplexTest
variable {S B : Type} [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableSpace B] {μ : Measure S} [IsFiniteMeasure μ]
  {ν : Measure B} [IsFiniteMeasure ν] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ} {a : Triangulation H μ ν g}


attribute [local instance] MetricCover.finite
namespace MetricCover
variable [CompactSpace S] [T2Space S] [BorelSpace S]
variable (u : MetricCover) (c : Cut a sector)

theorem window_law (x : S) :
    PatchLaw u.area (((u.projection c).chambers c).layout.window x) := by
  let r := ((u.projection c).chambers c).layout
  intro z hz
  obtain ⟨U,o,h,local_eq⟩ := u.local_area (r.frame x) (a.light x) z hz
  refine ⟨U,o,h,?_⟩
  intro E hE s d
  refine Eq.trans (congrArg u.area (Set.image_congr ?_)) (local_eq E hE s d)
  intro w hw
  have n : ‖w‖ < 1 := (show ‖w‖ ≤ 0.753 by simpa [mem_closedBall] using d hw).trans_lt (by norm_num)
  change r.window x w = u.disk.mapDisk ((r.frame x).atZ (direct (a.light x) w))
  rw [r.frame_site x n,u.disk.map_in (r.site_in x n),r.window_in x n]
  rfl

def volume : Volume ((u.projection c).chambers c).layout ((u.projection c).full c) where
  chart := (u.projection c).template c
  area := u.area
  mass := u.mass
  inv := by
    let t := (u.projection c).chambers c
    let r := t.layout
    exact r.action_preserving ((u.projection c).full c) u.area
      (fun x => r.window_exact x u.area (r.window_injective (r.separated_of_trace t.trace) x)
        (u.window_law c x))
  local_area := fun x _ => u.window_law c x

#print axioms volume
end MetricCover
end
end Klein.Stability.Tiles.Triangulation
