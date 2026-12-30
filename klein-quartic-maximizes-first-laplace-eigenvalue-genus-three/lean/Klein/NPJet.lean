import NPIsometry
import MBFrame

/-! The reference direction at a point is taken in its own tile.
Across a tile permutation such directions agree on the interior.
No derivative is assigned on the exceptional area-zero set by this argument. -/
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

structure FrameLaws (a : Triangulation H μ ν g) (σ : Slides) where
  natural : a.Natural σ
  tests : ComplexTest.Tests S
  vectors : SmoothSections tests a.eval g
  paths : ∀ k, ∀ᵐ x ∂μ, ∀ b, ∀ᶠ t in 𝓝 (0:ℝ),
    tests.line (a.move σ k x) b t = a.move σ k (tests.line x b t)

namespace FrameLaws
variable {a} (d : FrameLaws a σ)
theorem regular : d.vectors.smooth a.projected := by
  have e := a.spectrum.operators.first (a.domain.u a.f)
  exact d.vectors.elliptic _ e.1 e.2

include d in
theorem derivative (k : Symmetry.G) :
    ∀ᵐ x ∂μ, a.eval.dx a.projected (a.move σ k x) = rho k (a.eval.dx a.projected x) ∧
      a.eval.dy a.projected (a.move σ k x) = rho k (a.eval.dy a.projected x) := by
  filter_upwards [d.paths k] with x hx
  have q (b : Bool) : (if b then a.eval.dy a.projected (a.move σ k x)
      else a.eval.dx a.projected (a.move σ k x)) =
      rho k (if b then a.eval.dy a.projected x else a.eval.dx a.projected x) := by
    let L := (rho k).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
    have p := L.hasFDerivAt.comp_hasDerivAt 0 (d.vectors.directional _ d.regular x b)
    refine (d.vectors.directional _ d.regular (a.move σ k x) b).unique ?_
    apply p.congr_of_eventuallyEq
    filter_upwards [hx b] with t ht
    simp only [Function.comp_apply,ht]
    exact a.equivariant σ d.natural k _
  exact ⟨q false,q true⟩

#print axioms derivative
end FrameLaws
end Tiles.Triangulation
end
end Klein.Stability
