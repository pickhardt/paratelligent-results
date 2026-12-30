import RDev
import RMobChange
import RSelect
import RTransport
import RConnected
import RQuotOpen

/-! The disk quotient before projective coordinates are used. The
orientation character is the one already fixed on the chamber labels. -/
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

def diskAct (L : Symmetry.G → Motion) (k : Symmetry.G) (z : ℂ) :=
  (L k).atZ (direct (item k).sign z)

def Related (D : Set Motion) (x y : ℂ) := ∃ g ∈ D, g.atZ x = y

structure Covering where
  disk : Uniformizer
  deck : Set Motion
  lift : Symmetry.G → Motion
  fibers : ∀ x y, ‖x‖ < 1 → ‖y‖ < 1 →
    (SamePoint (disk.F x) (disk.F y) ↔ Related deck x y)
  normal : ∀ k x y, ‖x‖ < 1 → ‖y‖ < 1 → Related deck x y →
    Related deck (diskAct lift k x) (diskAct lift k y)
  product : ∀ i j k : Symmetry.G, (item i).times (item j) = item k → ∀ z, ‖z‖ < 1 →
    Related deck (diskAct lift k z) (diskAct lift i (diskAct lift j z))

structure Layout (a : Triangulation H μ ν g) where
  cover : Covering
  base : S → Motion
  origin : Continuous (fun x => (base x).origin)
  phase : Continuous (fun x => (base x).phase)
  label : Continuous a.label
  motion : ∀ k, Continuous (a.move slides k)

namespace Layout
variable (r : Layout a)

def site (x : S) (z : ℂ) :=
  diskAct r.cover.lift (a.label x) ((r.base (a.basePoint x)).atZ z)

def center (x : S) := r.site x 0
def point (x : S) := r.cover.disk.F (r.center x)

end Layout
end
end Klein.Stability.Tiles.Triangulation
