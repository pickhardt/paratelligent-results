import NextPure
import TwentyTrials

/-! # Interface to the previously bounded transition functions

The orientation proof and chart construction apply at every active
point of the closed triangle. The almost-everywhere interface suffices
for the ensuing integration. -/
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
variable {d : ℕ} {t : Family} {e : Fin d → Fin 6 → Axes}


theorem realizes (r : q.Matches t e) : q.Reflections t e := by
  intro i k
  apply Filter.Eventually.of_forall
  intro z hz _clean V _D v j adj a
  exact r i k z hz V v j adj a

theorem identities : q.MirrorIdentities := by
  obtain ⟨a,b,c⟩ := q.active_mirrors
  exact ⟨q.realizes a,q.realizes b,q.realizes c⟩

#print axioms realizes
#print axioms identities
end
end Bolza.Quasi.Surface.Layout
