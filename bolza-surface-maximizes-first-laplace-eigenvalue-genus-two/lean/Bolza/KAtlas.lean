import GAreaLaws
import JEuclidean
import GChartInverse

/-! # Uniqueness of the principal derivative in a smooth atlas -/
namespace Bolza.Quasi.Surface.Curv
open Filter Topology Metric Poincare Poincare.Center ChartNorm Complex
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3300000
set_option maxRecDepth 18000
variable {X : Type} {p r : X → ℂ → X} (a : SmoothCharts p r)
variable [TopologicalSpace X] (c : Tube.Centered p) (d : Tube.Centered r)
    {b : X → ℂ} {u : X → ℝ}

include d in
theorem parts (m : Change p r b u) (x : X) :
    ChartNorm.principal (a.jacobian x) = m.factor x ∧
    ChartNorm.conjugate (a.jacobian x) = ChartNorm.principal (a.jacobian x) * b x := by
  rw [← a.jacobian_unique d m x]
  simp only [ChartNorm.principal,ChartNorm.conjugate,m.formula,star_one,Complex.star_def,Complex.conj_I,map_one]
  constructor <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

include d in
theorem log_unique (m : Change p r b u) : a.logScale = u := by
  funext x
  change Real.log ‖ChartNorm.principal (a.jacobian x)‖ = _
  rw [(parts a d m x).1,m.factor_norm,Real.log_exp]
#print axioms log_unique
end
end Bolza.Quasi.Surface.Curv
