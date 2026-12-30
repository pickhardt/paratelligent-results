import NOScale
import NOComplex
import NOGram
import NPSeed
import NATwist
import NUHolomorphic

/-! The normalization of a single nonzero equivariant seed determines both blocks. -/
namespace Klein.Stability
open MeasureTheory Real Finset
open scoped RealInnerProductSpace ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 34000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {S B : Type} [MeasurableSpace S] [MeasurableSpace B]
  {μ : Measure S} {ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {g : ℝ}

namespace Tiles.Triangulation
open Atlas
variable (a : Triangulation H μ ν g)

open ComplexTest
variable [TopologicalSpace S] {σ : Slides}

open Symmetry.Fano ComplexColumn
structure Seed (a : Triangulation H μ ν g) where
  frame : FrameLaws a slides
  disks : Trivialization μ
  sign : disks.orientation = a.light
  light : Continuous a.light
  v : SixIndex → a.chamber.T → ℂ
  continuous : ∀ i, Continuous (a.develop (six true) v i)
  nonzero : ∃ i x, v i x ≠ 0
  gen : Generators disks (a.develop (six true) v)

namespace Seed
variable {a} (d : Seed a)

abbrev basis := a.normalizeSeed d.v
abbrev plus := a.develop (six true) d.basis
abbrev minus := a.develop (six false) (turnSeed d.basis)

def cp := a.normalize_cont (six true) d.v d.continuous
def cm := a.partner_cont d.basis d.light d.cp
def gp := a.normalize_generators (six true) d.v d.gen
def gm := a.partner_generators d.basis d.disks d.sign d.gp

variable [CompactSpace S] [BorelSpace S]

theorem norm (i : SixIndex) : productL μ (d.plus i) (d.plus i) = 1 :=
  a.normalize_unit (six true) d.v d.continuous d.gen d.nonzero i

theorem pp (i j : SixIndex) : productL μ (d.plus i) (d.plus j) = if i=j then 1 else 0 :=
  a.gram slides (six true) d.cp (a.descent _ _) (d.norm 0) i j
theorem mm (i j : SixIndex) : productL μ (d.minus i) (d.minus j) = if i=j then 1 else 0 :=
  a.gram slides (six false) d.cm (a.descent _ _) ((a.partner_norm _ _).trans (d.norm 0)) i j
theorem pm (i j : SixIndex) : productL μ (d.plus i) (d.minus j) = 0 :=
  a.orthogonal slides (six true) (six false) d.cp d.cm (a.descent _ _) (a.descent _ _) i j

def matrix : ComplexColumn.Datum where
  relative := Symmetry.Projective.relative
  unit := Symmetry.Projective.unit
  conjugacy := Symmetry.Projective.conjugacy
  plus := six true
  minus := six false
  F := a.family d.frame (six true) d.basis d.cp
  M := a.family d.frame (six false) (turnSeed d.basis) d.cm

def field (z : Parts) (x : S) := synth d.plus z.1 x + synth d.minus z.2 x

omit [CompactSpace S] [BorelSpace S] in
theorem continuous_field (z : Parts) : Continuous (d.field z) :=
  (synth_cont d.cp _).add (synth_cont d.cm _)

theorem integral (z : Parts) (i j : ComplexTest.I) :
    d.matrix.combine z i.val j.val = ∫ x, a.point i j x (d.field z x) ∂μ := by
  rw [ComplexColumn.Datum.apply]
  change mix (fun l => a.variation (d.plus l)) z.1 i.val j.val +
    mix (fun l => a.variation (d.minus l)) z.2 i.val j.val = _
  rw [d.frame.mixed d.cp,d.frame.mixed d.cm,a.entry,a.entry]
  simp only [field,map_add]
  exact (integral_add (d.frame.integrable (synth_cont d.cp _) i j)
    (d.frame.integrable (synth_cont d.cm _) i j)).symm
#print axioms integral
#print axioms mm
end Seed
end Tiles.Triangulation
end
end Klein.Stability
