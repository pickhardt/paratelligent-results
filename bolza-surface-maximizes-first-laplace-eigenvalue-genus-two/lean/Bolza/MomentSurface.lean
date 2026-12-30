import MomentTheorem
import MomentValue

/-! # Instantiating the moment calculation on the actual central layout

The scalar fields, their normalization, their symmetry and all 96
triangle maps are determined by the earlier spectral construction.
The raw gradient and weight formulas need only be supplied in the
single embedded base sector. -/
namespace Bolza.Quasi.Surface.Realization
open MeasureTheory Moment Deformation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000
variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} (q : Realization ν p charts)
    (centered : Tube.Centered p) (iso : Isometric p q.orbit.mirrors)

def LocalSeed (s : Seed (area ν)) : Prop :=
  ∀ᵐ z ∂Triangle.area Triangle.P Triangle.Q,
    (s.atX false (p q.orbit.center (Triangle.cpx z))).Align
      (Moment.disk Cub.actual (Triangle.cpx z))

omit [CompactSpace X] in
theorem local_value (z : Triangle.Plane) :
    q.orbit.mirrors.act (q.orbit.word 0) (p q.orbit.center (Triangle.cpx z)) =
      p q.orbit.center (Triangle.cpx z) := by
  rw [q.orbit.zero]
  rfl

omit [CompactSpace X] in
theorem reaches :
    Reach (triangleAtlas ν q.res q.lengths q.orbit charts) q.orbit.mirrors := by
  intro k
  refine ⟨q.orbit.word k,fun z => ?_⟩
  exact congrArg (q.orbit.mirrors.act (q.orbit.word k)) (q.local_value z).symm

omit [CompactSpace X] in
theorem sector {s : Seed (area ν)} (h : q.LocalSeed s) :
    Sector (triangleAtlas ν q.res q.lengths q.orbit charts) s := by
  filter_upwards [h] with z hz
  change (s.atX false (q.orbit.mirrors.act (q.orbit.word 0)
    (p q.orbit.center (Triangle.cpx z)))).Align _
  rwa [q.local_value z]

def build (s : Seed (area ν)) (law : s.Law q.orbit.mirrors) (base : q.LocalSeed s)
    (cert : Cert.gradientTest = true) (qcert : Cert.muTest = true) :
    Companions (q.scalar centered iso) :=
  Moment.assemble (triangleAtlas ν q.res q.lengths q.orbit charts) s (q.scalar centered iso)
    q.reaches law (q.sector base) (q.scalar_law centered iso) (q.scalar_base centered iso)
    Cub.actual.beltrami (allowance.bounds Cub.actual.norms.2.2.1).2.2.1 cert qcert

#print axioms reaches
#print axioms sector
#print axioms build
end
end Bolza.Quasi.Surface.Realization
