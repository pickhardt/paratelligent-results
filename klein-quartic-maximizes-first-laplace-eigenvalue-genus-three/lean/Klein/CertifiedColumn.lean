import LocalProjection
import ColumnRadialBudget
import ColumnRadialOp
import ColumnFixed
import KAnalyticTail
import KDensity

/-! The local projection theorem applied to the single fixed Klein column.
The geometric inputs give norm identities and comparisons on the triangles.
The decimal, residual ceiling, jump ceiling, density interval and Euclidean
derivative budgets are consequences of the specified finite data. -/
namespace Klein
open Finset
noncomputable section
set_option maxHeartbeats 2300000

namespace Column

theorem edgeJump (p : JumpModel fixedJump) (b : Bool) (y : ℝ) (hy : |y| ≤ 1) :
    (∑ i ∈ range 8, ‖p.F b i y‖^2) ≤ (1/10^29:ℝ)^2 :=
  p.bound fixed_jump_sum b y hy
end Column

/-- The transfer from pointwise estimates to volume and edge norms is
stated for arbitrary nonnegative bounds. It records the radius cutoff and
the total length bound for the 504 distinct edges. -/
structure CertifiedColumn (g : ℝ) where
  spectrum : 2.575 < g ∧ g < 2.71
  area : ℝ
  areaRange : 24 ≤ area ∧ area ≤ 32
  F : ℝ
  Y : TileNorms
  W : TileNorms
  E : TileNorms
  R : ℝ
  J : ℝ
  r0 : 0 ≤ R
  j0 : 0 ≤ J
  volume : ∀ t : ℝ, 0 ≤ t → (∀ r : ℝ, 0 ≤ r → r ≤ 0.301 →
    Column.residualBound r ≤ t) → R^2 ≤ area*t^2
  edges : Column.JumpModel Column.fixedJump
  boundary : ∀ t : ℝ, 0 ≤ t → (∀ b y, |y| ≤ (1:ℝ) →
    (∑ i ∈ range 8, ‖edges.F b i y‖^2) ≤ t) → J^2 ≤ 504*t
  tiles : KDensity.Samples area
  integrated : F^2 = tiles.eval KDensity.value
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

def CertifiedColumn.localColumn {g : ℝ} (a : CertifiedColumn g) : LocalColumn g where
  l := Column.ell
  decimal := Column.decimal
  spectrum := a.spectrum
  area := a.area
  areaRange := a.areaRange
  F := a.F
  Y := a.Y
  W := a.W
  E := a.E
  R := a.R
  J := a.J
  r0 := a.r0
  j0 := a.j0
  residual := a.volume _ (by norm_num) (fun _ hr hu => Column.radial_error hr hu)
  jump := a.boundary _ (sq_nonneg _) (Column.edgeJump a.edges)
  density := by rw [a.integrated]; exact a.tiles.massBounds
  pythagoras := a.pythagoras
  firstEnergy := a.firstEnergy
  firstBochner := a.firstBochner
  poincare := a.poincare
  inverseEnergy := a.inverseEnergy
  inverseBochner := a.inverseBochner
  greenError := a.greenError
  greenFirst := a.greenFirst
  triangleGrad := by linarith only [a.gradient, Column.euclidean.2.1]
  triangleHess := by linarith only [a.hessian, Column.euclidean.2.1, Column.euclidean.2.2]
  broken := a.broken

theorem CertifiedColumn.errors {g : ℝ} (a : CertifiedColumn g) :
    a.E.u ≤ 1/10^24 ∧ a.E.v ≤ 1/10^15 ∧ a.E.q ≤ 1/10^4 :=
  ⟨a.localColumn.volumeError,a.localColumn.gradientError,a.localColumn.boundaryGradient⟩

theorem CertifiedColumn.interval {g : ℝ} (a : CertifiedColumn g) :
    2.6779329066 < g ∧ g < 2.6779329067 :=
  a.localColumn.projection.interval

#print axioms CertifiedColumn.interval
#print axioms CertifiedColumn.errors
end
end Klein
