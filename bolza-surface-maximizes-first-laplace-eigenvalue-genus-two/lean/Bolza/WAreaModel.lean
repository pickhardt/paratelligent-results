import WModel
import WAreaSelection

/-! # Supplying the local comparison in the harmonic weight model

In the six-disk setting only the circular generator lift is additional.
The frame identities for the rows are supplied on rotated disk charts.
The analytic extension, center change, and choice of a common mirror
are consequences of the selected polynomial formulas. -/
namespace Bolza.Quasi.Surface
open MeasureTheory Mirrors
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 18000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}
    {b : MirrorGerm p q.orbit.mirrors}

def Quadratics.ofSelections (centered : Tube.Centered p) (s : SixDisks q)
    (cross : ∀ z : ℂ, ‖z‖ < 1 → q.orbit.mirrors.g 2 (p q.orbit.center z) =
      p q.orbit.center (Mirrors.circle z))
    (raw : Weights ν) (base : SectorWeights q raw) (law : WeightLaw b raw)
    (d : Weight.Operator (area ν)) (a : X → ℂ → ℂ)
    (unit : ∀ x z, ‖a x z‖ = 1) (phase : Weight.PhaseAtlas p a)
    (regular : Weight.Regular d p a) (stable : Stable (q:=q) b d)
    (selectRows : ∀ i, Weight.Selected p q.orbit.center q.orbit.mirrors (coefficient raw i))
    (blend : ∀ i, Weight.Blend d (coefficient raw i)) :
    Quadratics q b := by
  have lifts : Lifts (p q.orbit.center) (q.orbit.mirrors.g 0) (q.orbit.mirrors.g 1)
      (q.orbit.mirrors.g 2) := ⟨s.flip,s.turn,cross,s.relations.cr4⟩
  exact ⟨raw,base,law,d,a,unit,regular,stable,fun i =>
    (selectRows i).nearby lifts centered q.lengths charts phase,blend⟩

#print axioms Quadratics.ofSelections
end
end Bolza.Quasi.Surface
