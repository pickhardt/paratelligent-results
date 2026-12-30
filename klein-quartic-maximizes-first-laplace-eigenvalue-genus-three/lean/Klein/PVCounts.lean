import RRWindow
import RSpan
/-! # Ordinary modes and published counting windows
All occurrences of the eigenvalue sequence in the disk equation
refer to the same indexing as the two interval counts. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
open MeasureTheory Atlas
open scoped RealInnerProductSpace Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5400000
set_option maxRecDepth 36000
open _root_.Metric Hurwitz DeckFrame Symmetry.Canonical ComplexColumn

structure Modes (u : UpperUniformization) (e : ℕ → ℝ) where
  sorted : Monotone e
  zero : e 0 = 0
  basis : HilbertBasis ℕ ℝ (RealL2 u.area)
  f : ℕ → KleinCurve → ℝ
  reads : ∀ n, ∀ᵐ x ∂u.area, basis n x = f n x
  smooth : ∀ n, ContDiffOn ℝ 2 (diskRead u (f n)) (ball (0:ℂ) 1)
  equation : ∀ n (i : Face) (z : ℂ), z ∈ Hurwitz.sector →
    lapAt (diskRead u (f n) ∘ place i) z = e n * diskRead u (f n) (place i z)

namespace Modes
variable {u : UpperUniformization} {e : ℕ → ℝ}
    (m : Modes u e) (c : QuarticCounts e)

def spectrum : Spectrum u (e 1) where
  scalar := c.scalar m.sorted m.zero
  basis := m.basis
  f := m.f
  reads := m.reads
  smooth := m.smooth
  equation := m.equation

theorem enclosure (gauss : ChamberGauss) (bound : SobolevBound)
    (curvature : (m.spectrum c).GradientLaw) :
    2.67793290664785 < e 1 ∧ e 1 < 2.67793290664788 :=
  (m.spectrum c).tight gauss bound curvature

#print axioms spectrum
#print axioms enclosure
end Modes
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken
