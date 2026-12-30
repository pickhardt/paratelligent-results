import LinkMeasure
import LinkJump

/-! The local spectral comparison with concrete finite measures and the
specified edge fields. The remaining identities concern the geometric
realization of the column and the orthogonal spectral projection. -/
namespace Klein
open MeasureTheory
noncomputable section
variable {X B : Type*} [MeasurableSpace X] [MeasurableSpace B]
  (μ : Measure X) (ν : Measure B)

structure FixedColumn (g : ℝ) where
  spectrum : 2.575 < g ∧ g < 2.71
  F : ℝ
  Y : TileNorms
  W : TileNorms
  E : TileNorms
  R : ℝ
  J : ℝ
  r0 : 0 ≤ R
  j0 : 0 ≤ J
  surface : SurfaceIntegrals μ ν F R J
  pythagoras : F^2 = Y.u^2 + E.u^2
  firstEnergy : Y.v^2 = g*Y.u^2
  firstBochner : Y.w^2 = g^2*Y.u^2 + Y.v^2
  poincare : 5.5*W.u^2 ≤ W.v^2
  inverseEnergy : W.v^2 ≤ Column.ell*W.u^2 + E.u*W.u
  inverseBochner : W.w^2 ≤ (E.u + Column.ell*W.u)^2 + W.v^2
  greenError : E.u^2 ≤ R*W.u + J*(W.p + W.q)
  greenFirst : |g-Column.ell| *Y.u^2 ≤ R*Y.u + J*(Y.p + Y.q)
  gradient : E.v ≤ 5*Column.normBudget 1 + Y.v
  hessian : E.w ≤ 5*(Column.normBudget 2 + 2*Column.normBudget 1) + Y.w
  broken : E.v^2 ≤ Column.ell*E.u^2 + R*E.u + J*(E.p + E.q)

namespace FixedColumn
variable {μ ν} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {g : ℝ} (a : FixedColumn μ ν g)

def column : CertifiedColumn g where
  area := μ.real Set.univ
  areaRange := a.surface.areaRange
  volume := a.surface.volume
  edges := Column.Trial.jumpModel (c := Column.fixedJump) Column.jump_identification
  boundary := a.surface.boundary
  tiles := KDensity.samples μ a.surface.coord
  integrated := a.surface.density
  spectrum := a.spectrum
  F := a.F
  Y := a.Y
  W := a.W
  E := a.E
  R := a.R
  J := a.J
  r0 := a.r0
  j0 := a.j0
  pythagoras := a.pythagoras
  firstEnergy := a.firstEnergy
  firstBochner := a.firstBochner
  poincare := a.poincare
  inverseEnergy := a.inverseEnergy
  inverseBochner := a.inverseBochner
  greenError := a.greenError
  greenFirst := a.greenFirst
  gradient := a.gradient
  hessian := a.hessian
  broken := a.broken

include a in
theorem interval : 2.6779329066 < g ∧ g < 2.6779329067 := a.column.interval

theorem errors : a.E.u ≤ 1/10^24 ∧ a.E.v ≤ 1/10^15 ∧ a.E.q ≤ 1/10^4 :=
  a.column.errors

#print axioms interval
#print axioms errors
end FixedColumn
end
end Klein
