import ProjSymmetry
import ProjFirstAtlas
import ProjAuxEnergy

/-! # The scalar partition of unity supplies both symmetry laws -/
namespace Bolza.Quasi.Surface
open MeasureTheory Filter Topology Metric Mirrors Moment Deformation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}

/-- The six inverse coordinates are fixed by the center and the frame.
They use the larger embedded disk even where the cutoff has vanished. -/
def inverseDisks (q : Realization ν p charts) :=
  BlendAtlas.coord q.orbit.mirrors (p q.orbit.center)

structure SixDisks (q : Realization ν p charts) : Prop where
  relations : Relations (q.orbit.mirrors.g 0) (q.orbit.mirrors.g 1) (q.orbit.mirrors.g 2)
  flip : ∀ z, ‖z‖ < 1 → q.orbit.mirrors.g 0 (p q.orbit.center z) = p q.orbit.center (star z)
  turn : ∀ z, ‖z‖ < 1 → q.orbit.mirrors.g 1 (p q.orbit.center z) = p q.orbit.center (spin z)
  triple : ∀ k, q.trials.t.f k =ᵐ[area ν] BlendAtlas.average (inverseDisks q) .T axesT k
  pair : ∀ k, q.trials.e.f k =ᵐ[area ν] BlendAtlas.average (inverseDisks q) .E axesE k

namespace SixDisks
variable (s : SixDisks q) (c : Tube.Centered p) (iso : Isometric p q.orbit.mirrors)

include s in
theorem laws : GluedLaws q := by
  have h := BlendAtlas.ofEmbedded q.orbit.mirrors (p q.orbit.center) s.relations
    s.flip s.turn (q.lengths.embedded q.orbit.center)
  exact ⟨h.lawT _ (fun k => (q.trials.t.function_ae q.res k).trans (s.triple k)),
         h.lawE _ (fun k => (q.trials.e.function_ae q.res k).trans (s.pair k))⟩

include s c iso in
theorem trial_estimates (u v : ℝ) :
    (∫ x, (u*q.auxRep 0 x + v*q.auxRep 1 x)^2 ∂area ν) = u^2 + v^2 ∧
    6*(u^2+v^2) ≤ ∫ x, ‖grad p (fun y => u*q.auxRep 0 y + v*q.auxRep 1 y) x‖^2 ∂area ν :=
  ⟨q.aux_mass c s.laws.e u v,q.aux_energy c iso s.laws.e u v⟩

#print axioms laws
#print axioms trial_estimates
end SixDisks
end
end Bolza.Quasi.Surface
