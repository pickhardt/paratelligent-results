import HSix
import HScalarConstruct

/-! # Six disks for the adjusted representatives

Only the raw triangle values change. The normalized trial functions
and the marked disk lifts are unchanged.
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

theorem adjusted_sixDisks : SixDisks (q.adjusted r a trace) := by
  have d := q.sixDisks r a trace
  exact ⟨d.relations,d.flip,d.turn,d.triple,d.pair⟩

theorem adjusted_cross (z : ℂ) (hz : ‖z‖ < 1) :
    (q.adjusted r a trace).orbit.mirrors.g 2 (p (q.adjusted r a trace).orbit.center z) =
      p (q.adjusted r a trace).orbit.center (circle z) :=
  q.lift.cross z hz

#print axioms adjusted_sixDisks
#print axioms adjusted_cross
end
end Bolza.Quasi.Surface.Layout
