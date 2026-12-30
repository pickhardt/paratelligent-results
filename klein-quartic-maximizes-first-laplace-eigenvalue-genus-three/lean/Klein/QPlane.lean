import QVDimension
import QHBound
import QHRealize
import PCSeed

/-! Construction of the generator used in the reference comparison.
There is no choice of canonical basis, action, or character in the
input data. The projective side maps act on the same disk lifts. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Finset ComplexTest
open Symmetry.Canonical ComplexColumn
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2550000
set_option maxRecDepth 26000
variable {S B : Type} [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableSpace B] {μ : Measure S} [IsFiniteMeasure μ]
  {ν : Measure B} [IsFiniteMeasure ν] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ}
  {a : Triangulation H μ ν g} {d : Trivialization μ}

structure Plane (a : Triangulation H μ ν g) where
  frame : FrameLaws a slides
  disks : Trivialization μ
  sign : disks.orientation = a.light
  quartic : Disks disks
  sides : Sides a quartic
  regular : ∃ x : S, ∀ y, SamePoint (quartic.p y) (quartic.p x) → y=x
  seams : Meets quartic

namespace Plane
variable [CompactSpace S] (p : Plane a)

def basis : CanonicalBasis a p.disks := by
  have e := CyclicCover.dimension p.quartic p.seams
  letI := e.1
  exact p.sides.basis p.regular projective_bound p.sign e.2

def generator : Generator a where
  frame := p.frame
  disks := p.disks
  sign := p.sign
  light := by rw [←p.sign];exact p.quartic.orientation
  canonical := p.basis

#print axioms basis
#print axioms generator
end Plane
end
end Klein.Stability.Tiles.Triangulation
