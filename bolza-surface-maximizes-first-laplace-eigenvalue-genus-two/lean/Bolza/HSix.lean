import ProjPartition
import TwentyTrials

/-! # The scalar partition uses the marked six disks

The inverse in the partition of unity and the inverse used in the
trial construction both choose a preimage on the larger embedded
patch and take the value one outside it. The two normalized sums
therefore agree at every point, including the edges of the disks.
-/
namespace Bolza.Quasi.Surface.Layout
open MeasureTheory Mirrors
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {centered : Tube.Centered p} {charts : ∀ x, Disk.Chart ν (p x)}
    (q : Layout ν p centered charts) (r : ProgramIdentities) (a : q.MirrorIdentities)
    (trace : Thermal.DiskTrace ν p q.res.lam)

theorem sixDisks : SixDisks (q.realization r a trace) :=
  ⟨q.lift.relations (onto_center centered q.center),q.lift.flip,q.lift.rot,
    fun _ => Filter.EventuallyEq.rfl,fun _ => Filter.EventuallyEq.rfl⟩

theorem cross (z : ℂ) (hz : ‖z‖ < 1) :
    (q.realization r a trace).orbit.mirrors.g 2 (p (q.realization r a trace).orbit.center z) =
      p (q.realization r a trace).orbit.center (circle z) :=
  q.lift.cross z hz

#print axioms sixDisks
#print axioms cross
end
end Bolza.Quasi.Surface.Layout
