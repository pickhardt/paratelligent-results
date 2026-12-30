import WAreaModel
import WStokesProjection
import WCorePeriods
import WCoreAction
import WActionTests
import WPointDisk

/-! # The quadratic weights and their common period model

Use the complete test domain on the centered atlas. The area pairing
identifies the analytic model with the weak kernel, whose real dimension
then gives invariance under all three generators. Stokes applied to the
glued chart coefficients gives the required projection estimates.
The period space used for the deformations is the same analytic model.
-/
namespace Bolza.Quasi.Surface.Quadratics
open MeasureTheory Mirrors Poincare.Center
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 20000

variable {X Q : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}
    {b : MirrorGerm p q.orbit.mirrors} {c : Tube.Centered p}
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]

/-- Surface analysis, the circular generator lift, and the chart formulas
for the three uncorrected and glued coefficients. -/
structure ChartData (q : Realization ν p charts) (b : MirrorGerm p q.orbit.mirrors)
    (c : Tube.Centered p) (Q : Type) [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] where
  stokes : Stokes c (area ν)
  model : AnalyticModel c (area ν) Q
  regular : AnalyticModel.Weyl ((canonical c (area ν)).core stokes)
  cross : ∀ z : ℂ, ‖z‖ < 1 → q.orbit.mirrors.g 2 (p q.orbit.center z) =
    p q.orbit.center (Mirrors.circle z)
  raw : Weights ν
  base : SectorWeights q raw
  law : WeightLaw b raw
  selectRows : ∀ i, Weight.Selected p q.orbit.center q.orbit.mirrors (coefficient raw i)
  germs : ∀ i, Weight.CenteredGerms (coefficient raw i)
  tensor : ∀ i, Tensor c 2 (germs i).chart
  smooth : ∀ i x, ContDiffAt ℝ 1 ((germs i).chart x) 0

def ofCharts (c : Tube.Centered p) (h : Patches q) (s : SixDisks q)
    (t : ChartData q b c Q) : Quadratics q b := by
  letI : ν.IsOpenPosMeasure := Disk.open_pos_from_charts charts c.center q.lengths.embedded
  letI : (area ν).IsOpenPosMeasure := Measure.isOpenPosMeasure_smul ν
    (by positivity : ENNReal.ofReal (4 * Real.pi) ≠ 0)
  let d := (canonical c (area ν)).core t.stokes
  have stable := d.diskTests.stable (q:=q) b (pulls c t.stokes b h.meas)
    (t.model.dimension d t.regular)
  exact ofSelections c s t.cross t.raw t.base t.law d.diskTests.toLowering
    (square c) (square_unit c) (phase_atlas c) t.regular stable t.selectRows
    (fun i => d.blend (t.germs i) (section_form c t.stokes (t.tensor i) (t.smooth i)))

namespace ChartData
variable (t : ChartData q b c Q) (h : Patches q) (s : SixDisks q)

def periods : Weight.Periods (ofCharts c h s t).d Q :=
  t.model.periods ((canonical c (area ν)).core t.stokes) t.regular

theorem analytic (y : Q) :
    Weight.AnalyticSection p (ofCharts c h s t).phase ((t.periods h s).eval y) :=
  t.model.analytic y

theorem eval (y : Q) : (t.periods h s).eval y = t.model.eval y := rfl

#print axioms ofCharts
#print axioms periods
#print axioms analytic
#print axioms eval
end ChartData
end
end Bolza.Quasi.Surface.Quadratics
