import EighteenComparison
import EighteenFirstReplace

/-! # Local stability from the fields of the two trials

Both branches use a single set of original and projected samples.
The deformation input consists of directions, fields, Gram data,
integral identities and the elliptic estimates. -/
namespace Bolza.Deformation
open MeasureTheory
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000

structure Samples where
  A : Type
  B : Type
  G : Type
  [na : NormedAddCommGroup A]
  [nb : NormedAddCommGroup B]
  [ng : NormedAddCommGroup G]
  [sp : NormedSpace ℝ G]
  raw : TrialIntegrals
  loss : ProjectionLoss raw.q
  fields : First.Fields A B G raw loss
  tiles : fields.Tiles
  even : (fields.component fields.plus).Even
  odd : (fields.component fields.minus).Odd

namespace Samples
attribute [local instance] na nb ng sp
variable (s : Samples)

def coeff {lam : ℝ} (h : 0 ≤ lam) := s.fields.coefficients s.tiles h

def matrix {lam : ℝ} (h : 0 ≤ lam) : First.Compression (s.coeff h).c₁ :=
  s.fields.compression s.even s.odd

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {ν : Measure X} {p : X → ℂ → X} {r lam : ℝ}
def trials (ν : Measure X) (p : X → ℂ → X) (r : ℝ) (h : 0 ≤ lam) :=
  Directions ν p r (s.coeff h) (s.matrix h)

variable [IsProbabilityMeasure ν] {s : Samples} {h : 0 ≤ lam}
theorem drop (a : s.trials ν p r h) (pos : 0 < r) (size : r ≤ 0.032845)
    (lo : 3.838886 ≤ lam) (hi : lam ≤ 3.838889) :
    Tube.firstGap ν p - lam ≤ -0.06367*r^2 :=
  Paired.localized (Directions.rayleigh a pos (by linarith) lo hi) pos.le size

theorem full (a : s.trials ν p r h) (pos : 0 < r) (size : r ≤ 0.04)
    (lo : 3.838886 ≤ lam) (hi : lam ≤ 3.838889) :
    Tube.firstGap ν p - lam ≤ -0.04168*r^2 :=
  Paired.full (Directions.rayleigh a pos size lo hi) pos.le size

#print axioms coeff
#print axioms matrix
#print axioms drop
#print axioms full
end Samples
end
end Bolza.Deformation
