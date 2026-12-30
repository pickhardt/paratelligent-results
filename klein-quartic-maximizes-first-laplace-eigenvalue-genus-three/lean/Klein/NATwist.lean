import NADual
import NUCollar
import JMShared
/-! Realize the twist using the Riesz functional of the constant
coefficients. The collar inequality is a consequence of the individual
angular periods and the sum of their disjoint areas. -/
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

namespace Periods
open Averages
variable {n : ℕ} (p : Periods n) {c : Calculus H} (b : Tiles.Expansion c g)
def tangent := coords (total p.L p.mean)
theorem estimate (y : H) :
    collarFactor * ‖mode p.L p.mean b y‖^2 ≤ ‖y‖^2 := by
  have e := (p.bound (b.readPair y)).trans (b.contract y)
  rw [mode,LinearMap.comp_apply,LinearMap.comp_apply,b.block_norm]
  refine le_trans (le_of_eq (congrArg (collarFactor * ·) ?_)) e
  exact sum_congr rfl fun i _ => by
    change (√(p.L i)*p.mean (b.readPair y) i)^2 = _
    rw [mul_pow,Real.sq_sqrt (p.pos i).le]

def twist : Twist H where
  vector := b.writePair p.tangent
  constant := constant p.L b
  mode := mode p.L p.mean b
  length := by
    rw [constant,b.block_norm]
    exact (le_of_eq (sum_congr rfl (fun i _ => Real.sq_sqrt (p.pos i).le))).trans p.length
  parseval := p.estimate b
  duality := adjoint p.L p.mean b p.pos

def calibration (A : ComplexColumn.Datum) : Calibration H where
  frame := b.axes
  matrix := A
  mirror := p.twist b
  tangent := ⟨p.tangent,rfl⟩

theorem matrix (A : ComplexColumn.Datum) :
    (p.calibration b A).symmetry.L (p.calibration b A).symmetry.twist.vector =
      A.combine p.tangent := by
  change A.combine (b.readPair (b.writePair p.tangent)) = _
  rw [b.retrieve]
#print axioms calibration
end Periods
end
end Klein.Stability
