import ZDirections
import ZVolume

/-! # The uniformizer from a curvature minus one metric
Only the conformal factor, its local smoothness, Gaussian curvature and
total area are used here. Both the stencil and its integral are derived. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken Filter
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 38000
open ComplexTest _root_.Metric

namespace Conformal
variable {S : Type} [TopologicalSpace S] [MeasurableSpace S] {α : Measure S}
  {b : DiskAtlas α} {m : S → ℂ} {d : Differential b m}

def gauss (q : ℂ → ℂ) (v : ℂ → ℝ) :=
  Cartan.curvature (scaled v (Cartan.A q)) (scaled v (Cartan.B q))

structure Hyperbolic (d : Differential b m) where
  u : S → ℝ
  continuous : Continuous u
  smooth : ∀ x, ContDiffAt ℝ 2 (u ∘ b.pt x) 0
  curvature : ∀ x, gauss (d.q x) (u ∘ b.pt x) = -1
  total : (∫ x, Coframe.area (Real.exp (u x)) (m x) ∂α) = 8 * Real.pi

namespace Hyperbolic
variable (c : Hyperbolic d) (sm : ∀ x, ‖m x‖ < 1)

def lap (x : S) := traceLap (c.u ∘ b.pt x) (Cartan.A (d.q x)) (Cartan.B (d.q x))

def line (d : Differential b m) (x : S) (i : Bool) := b.pt x ∘ directions (Cartan.A (d.q x)) (Cartan.B (d.q x)) i

include sm in
theorem trace (x : S) : Tendsto (stencil c.u (line d x) x)
    (𝓝[>] (0:ℝ)) (𝓝 (c.lap x)) := by
  have t := stencil_limit (d.holomorphic x) (d.origin x) (sm x) (c.smooth x)
  refine t.congr' (Eventually.of_forall fun r => ?_)
  simp only [stencil,Function.comp_apply,b.center,line]

include sm in
theorem pointwise (x : S) :
    c.lap x * (1-‖m x‖^2) + 1 = Coframe.area (Real.exp (c.u x)) (m x) := by
  simpa only [Function.comp_apply,b.center,lap] using
    normalized (d.holomorphic x) (d.origin x) (sm x) (c.smooth x) (c.curvature x)

def uniformizer [IsFiniteMeasure α] (small : ∀ x, ‖m x‖ < 1) (area : α.real Set.univ = 8 * Real.pi) :
    ComplexTest.Uniformizer d where
  u := c.u
  continuous := c.continuous
  lap := c.lap
  directions := line d
  trace := c.trace small
  closed := lap_closed area c.total (c.pointwise small)
  uniform x := by
    have a := scaled_curvature (d.holomorphic x) (d.origin x) (small x) (c.smooth x)
    rw [Function.comp_apply,b.center] at a
    exact a.symm.trans (c.curvature x)

#print axioms uniformizer
end Hyperbolic
end Conformal
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
