import CMAtlas
import CSBridge
import CSLift
import CCurves
import CUpper
import BFirst

/-! # The concrete family
The quotient, objective, marked point and isometries are fixed.
The six marked curves have the same half-length on the reference
surface. Only the one-sided test transport enters this argument. -/
namespace Klein.Hexagonal
open Stability MetricComparison CellComparison
open QuadraticComparison (Data)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 260000
set_option maxRecDepth 50000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

attribute [local instance] CircuitComparison.Reference.normed CircuitComparison.Reference.inner
  SpectralSurface.Base.normed SpectralSurface.Base.inner

def Placed (a : Data E (objective basepoint)) (h : E) (p : Marking) :=
  ∃ c : Solution a h, Nonempty (LocalGeometry a.scalar (a.use.harmonic.coeff h) c.w (Glued p))

omit [FiniteDimensional ℝ E] in
theorem Placed.upper {a : Data E (objective basepoint)} {h : E} {p : Marking}
    (d : Placed a h p) (r : ‖h‖ ≤ 0.065) : Upper a h (objective (forget p)) := by
  obtain ⟨c,⟨b⟩⟩ := d
  exact ⟨c,b.placement.upper (a.use.harmonic.continuous h) (small a h r) c.regular c.total⟩

structure Inputs (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] where
  chart : Chart E
  source : Data E (objective basepoint)
  localMetric : ∀ h, 0 < ‖h‖ → ‖h‖ ≤ 0.065 → Placed source h (chart.P h)
  degree : BrouwerDegree E
  high : ∀ p : Marking, G ≤ first (Glued p) →
    Nonempty (GeodesicData chart.atlas objective (forget p))

namespace Inputs
variable (a : Inputs E)

theorem classes (x : Moduli) (h : G ≤ objective x) :
    Nonempty (GeodesicData a.chart.atlas objective x) := by
  obtain ⟨p,rfl⟩ := onto x
  exact a.high p h

def comparison : QuadraticComparison.Inputs Marking objective basepoint a.chart.model where
  atlas := a.chart.atlas
  source := a.source
  deformed := ofUpper a.source _ (fun h l r => (a.localMetric h l r).upper r)
  mode := Sys.Shooting.first
  degree := a.degree
  surfaces x h := (Classical.choice (a.classes x h)).previous.previous.restrictions a.chart.mirrorLaw

#print axioms Placed.upper
#print axioms comparison
end Inputs
end
end Klein.Hexagonal
