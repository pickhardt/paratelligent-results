import RGroup
import RBaseArea
import RDirection

/-! The reference surface uses the same arithmetic group for the
cover, the area argument and the transported frames. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Finset ComplexTest
open Symmetry.Canonical ComplexColumn
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 28000
variable {S B : Type} [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableSpace B] {μ : Measure S} [IsFiniteMeasure μ]
  {ν : Measure B} [IsFiniteMeasure ν] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ}
  {a : Triangulation H μ ν g} {d : Trivialization μ}

variable [CompactSpace S] [T2Space S] [BorelSpace S]

structure Tiling (a : Triangulation H μ ν g) where
  chambers : Chambers a
  fundamental : chambers.layout.Fundamental
  measure : Volume chambers.layout fundamental
  natural : a.Natural slides
  tests : (measure.selection chambers.trace).Variation
  sections : SmoothSections tests.tests a.eval g

namespace Tiling
variable (t : Tiling a)

def plane : Plane a :=
  (t.measure.selection t.chambers.trace).plane t.fundamental (t.measure.faces t.chambers.trace)
    ((t.measure.selection t.chambers.trace).frame t.natural t.tests t.sections)

def generator : Generator a := t.plane.generator

def quotient := t.chambers.layout.glued t.fundamental

theorem same (x y : S) :
    t.quotient (Quotient.mk _ x) = t.quotient (Quotient.mk _ y) ↔
      Related Hurwitz.gamma (t.chambers.layout.center x) (t.chambers.layout.center y) :=
  t.chambers.layout.identifies t.fundamental x y

#print axioms generator
#print axioms same
end Tiling
end
end Klein.Stability.Tiles.Triangulation
