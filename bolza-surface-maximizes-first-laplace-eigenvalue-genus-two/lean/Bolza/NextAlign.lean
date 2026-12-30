import TwentySupport

/-! # The two aligned descriptions of a tile

The first description uses the sector as given. For the second, rotate
the sector clockwise by one eighth-turn and compensate in the outer
word. This puts either shared edge in the same mirror coordinate. -/
namespace Bolza.Quasi.Surface.Layout
open MeasureTheory Mirrors Lens Filter Topology Radial
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {centered : Tube.Centered p} {charts : ∀ x, Disk.Chart ν (p x)}
    (q : Layout ν p centered charts)
open Mirrors.Flag

theorem same_label (k : Fin 96) :
    (split (normal (word k))).1 = (split k).1 ∧
    (split (normal (word k ++ List.replicate 7 1))).1 = (split k).1 := by
  revert k
  decide +kernel

def loc (g : Word) (z : ℂ) := q.mirrors.act g (p q.center z)

omit [T2Space X] in
theorem loc_rot (k : Fin 96) {z : ℂ} (hz : ‖z‖ < 1) :
    q.loc (word k ++ List.replicate 7 1) (spin z) = q.loc (word k) z := by
  have h : q.mirrors.act (List.replicate 7 1) (p q.center (spin z)) =
      p q.center (spin^[7] (spin z)) :=
    tail_diskSpin (f:=q.mirrors) q.lift 7 (spin_inside hz)
  have b : spin^[7] (spin z) = z := by
    change spin (spin (spin (spin (spin (spin (spin (spin z))))))) = z
    rw [spin_four,spin_four,neg_neg]
  rw [loc,loc,Frame.act_append,h,b]

omit [T2Space X] in
theorem loc_cross (g : Word) {z : ℂ} (hz : ‖z‖ < 1) :
    q.loc (g ++ [2]) (circle z) = q.loc g z := by
  rw [loc,loc,Frame.act_append,Frame.act,Frame.act,q.lift.cross _ (circle_inside hz),
    circle_involution hz]

omit [T2Space X] in
theorem loc_unique (g : Word) {z w : ℂ} (hz : ‖z‖^2 < 0.41)
    (hw : ‖w‖^2 < 0.41) (h : q.loc g z = q.loc g w) : z = w := by
  have m {u : ℂ} (a : ‖u‖^2 < 0.41) : u ∈ PeriodDisk.patch := by
    rw [PeriodDisk.patch,Metric.mem_closedBall,dist_zero_right]
    nlinarith [PeriodDisk.radius_pos,PeriodDisk.radius_sq]
  exact q.lengths.embedded _ (m hz) (m hw) (Frame.inj_word q.mirrors g h)

#print axioms same_label
#print axioms loc_unique
#print axioms loc_cross
end
end Bolza.Quasi.Surface.Layout
