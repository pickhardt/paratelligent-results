import WElliptic
import WCovariance
import WSmooth

/-! The scalar graph and its ordinary eigensystem suffice to construct
the full analysis layer on the standard cut. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open MeasureTheory Atlas
open scoped RealInnerProductSpace Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 32000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {d : Domain H μ ν} {g : ℝ}
namespace ScalarRead
variable [CompleteSpace H] (a : ScalarRead d)

def analysis (b : ScalarBasis d g) (mr : Measurable d.pole.r)
    (unit : ∃ c, ∀ x, a.value (b.mode 0) x = c) (smooth : a.ScalarSmooth)
    (action : a.Natural) (low : ∀ i, b.scalar.eigen i = g → a.Regular (b.mode i)) :
    Analysis (ColumnSpace H) g where
  space := a.column b mr unit
  smooth := a.smooth b mr unit smooth
  covariance := a.covariance b mr unit action
  elliptic := a.elliptic b mr unit low

#print axioms analysis
end ScalarRead
end
end Klein.Stability.Tiles.Triangulation.Standard
