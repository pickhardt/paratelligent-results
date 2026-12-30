import HChosenAtlas
import HAlgebraic
import HRawFrame

/-! # Comparison on the selected genus-two models

The representatives, identification at the center and normalization of
the two elementary differentials have all been fixed by construction.
The assumptions still concern the covering disks, analytic and topological
laws and the two spectral contractions for the resulting frame.
-/
namespace Bolza.Geo
open PeriodSym.Curve PC Quasi Quasi.Surface MeasureTheory Metric
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] SheetArea.pointSpace Crossing.Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 780000
set_option maxRecDepth 32000

variable {ρ : Point → ℝ} {m : HyperbolicData ρ} {D : ChosenDisks}

structure ChosenPeriods (m : HyperbolicData ρ) (D : ChosenDisks) where
  s : Separate
  k : BilinearLaws ρ s.hom
  t : Natural.Primitives s.hom s.paths
  ex : DeRhamExact s.hom
  u : Energy m.density
  H : SurfaceLaw
  eh : ClassicalEhresmann
  transport : TransportedPeriods s.hom
  curve : ∀ x, 3.838886 ≤ gapOf (familyOn D) x → Crossing.CurveCharts ((familyOn D) x)

def ChosenPeriods.geometry (l : ChosenPeriods m D) : PeriodGeometry m (familyOn D) :=
  ⟨l.s,l.k,l.t,l.ex,l.u,l.H,l.eh,l.transport,fun x h => (l.curve x h).raw.normalized (chosen_spec x).2⟩

def ChosenPeriods.CrossingData (l : ChosenPeriods m D) :=
  ∀ x (h : 3.838886 ≤ gapOf (familyOn D) x),
    Crossing.Contractions (l.geometry.curve x h).pair (familyOn D x).gap

#print axioms ChosenPeriods.geometry
end
end Bolza.Geo
