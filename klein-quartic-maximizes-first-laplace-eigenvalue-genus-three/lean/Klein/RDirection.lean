import RRecenter
import NPJet

/-! The Poincaré metric is twice the Euclidean metric on tangent
vectors at the center of the disk. The half-speed coordinate axes
therefore give the two unit directions. The recentered atlas transports
these curves exactly under every chamber action. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory ComplexTest
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 28000
variable {S B : Type} [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableSpace B] {μ : Measure S} [IsFiniteMeasure μ]
  {ν : Measure B} [IsFiniteMeasure ν] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ}
  {a : Triangulation H μ ν g}

namespace Selection
variable {r : Layout a} (s : Selection r)

def axes (x : S) (b : Bool) (t : ℝ) : S :=
  s.natural.pt x ((if b then Complex.I * (t : ℂ) else (t : ℂ)) / 2)

theorem axes_center (x : S) (b : Bool) : s.axes x b 0 = x := by
  simp [axes,s.natural.center]

theorem axes_move (k : Symmetry.G) (x : S) (b : Bool) (t : ℝ) :
    s.axes (a.move slides k x) b t = a.move slides k (s.axes x b t) :=
  s.natural_move k x _

structure Variation (s : Selection r) where
  smooth : Submodule ℝ (S → ℝ)
  one : (fun _ => (1:ℝ)) ∈ smooth
  continuous : ∀ f ∈ smooth, Continuous f
  diff : ∀ f ∈ smooth, ∀ x b, DifferentiableAt ℝ (f ∘ s.axes x b) 0
  regular : ∀ f ∈ smooth, ∀ b, Continuous (fun x => _root_.deriv (f ∘ s.axes x b) 0)

def Variation.tests {s : Selection r} (v : s.Variation) : ComplexTest.Tests S where
  smooth := v.smooth
  one := v.one
  line := s.axes
  centered := s.axes_center
  continuous := v.continuous
  diff := v.diff
  regular := v.regular

def frame (natural : a.Natural slides) (v : s.Variation)
    (vectors : SmoothSections v.tests a.eval g) : FrameLaws a slides where
  natural := natural
  tests := v.tests
  vectors := vectors
  paths k := Filter.Eventually.of_forall fun x b =>
    Filter.Eventually.of_forall fun t => s.axes_move k x b t

#print axioms axes_move
#print axioms Variation.tests
#print axioms frame
end Selection
end
end Klein.Stability.Tiles.Triangulation
