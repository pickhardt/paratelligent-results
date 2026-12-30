import UContinue
import UGlue
import UAdjacent

/-! The reference surface from edge data. Its quotient relation is
generated exactly by the reflections in the prescribed edges. -/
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


variable [CompactSpace S] [T2Space S] [BorelSpace S]

namespace EdgeModel
variable (e : EdgeModel) (c : Cut a sector)

include e c in
theorem fibers (x y : S) :
    Related gamma (a.node x) (a.node y) ↔
    a.trial x = a.trial y ∧ Star (a.trial x) (a.label x) (a.label y) := by
  rw [← e.metric.glued_iff c]
  exact ⟨e.metric.invariant _ _ (a.node_in x) (a.node_in y),
    e.metric.unique c (a.node_in x) (a.node_in y)⟩

theorem exact_quotient (x y : S) :
    let r := (e.metric.projection c).chambers c
    let f := r.layout.glued ((e.metric.projection c).full c)
    f (Quotient.mk _ x) = f (Quotient.mk _ y) ↔
      a.trial x = a.trial y ∧ Star (a.trial x) (a.label x) (a.label y) := by
  dsimp only
  rw [Layout.identifies,Projection.center_eq,Projection.center_eq]
  exact e.fibers c x y

#print axioms exact_quotient
end EdgeModel

structure Realized (a : Triangulation H μ ν g) where
  cut : Cut a sector
  model : EdgeModel
  natural : a.Natural slides
  tests : ((model.metric.volume cut).selection
    ((model.metric.projection cut).chambers cut).trace).Variation
  sections : SmoothSections tests.tests a.eval g

def Realized.tiling (r : Realized a) : Tiling a :=
  ⟨(r.model.metric.projection r.cut).chambers r.cut,(r.model.metric.projection r.cut).full r.cut,
    r.model.metric.volume r.cut,r.natural,r.tests,r.sections⟩

#print axioms Realized.tiling
end
end Klein.Stability.Tiles.Triangulation
