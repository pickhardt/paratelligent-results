import GTargets
import GAreaLaws
import GChartInverse
import GPush

/-! # Comparison in the norm of the localized monic differential -/
namespace Bolza.Quasi.Surface
open MeasureTheory Metric Filter Topology Moment Deformation PeriodSym.Curve Geo
attribute [local instance] Geo.SheetArea.pointSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 20000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}
    {b : MirrorGerm p q.orbit.mirrors}

namespace Quadratics.ChartData
variable {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    {c : Tube.Centered p} (a : ChartData q b c Q) (h : Patches q)
    (s : SectorScalars q) (l : SixDisks q)
    {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {τ : Measure Y} [IsProbabilityMeasure τ] {u : Y → ℂ → Y} (e : X ≃ₜ Y)
    (d : Tube.Centered u) (tgt : ∀ y, Disk.Chart τ (u y))
    (target : Calculus τ u) (K : CurvatureLaws c (transported e u))
    (mean : SphericalMean p (q.res.lam 0)) (sob : Green.SobolevEstimate (area ν) p)
    {ρ : Point → ℝ} {δ : MonicDisks ρ} (k : MonicFrames c (area ν) δ)
    (A : ProductMetric ρ) {P : Geo.Quintic} (φ : Geo.Quintic.base.Curve ≃ₜ P.Curve)
    (D : SmoothCharts p (transported e u)) (read : k.ReadsPush φ D)
    (v : A.Q) (small : ∀ x, ‖A.quadratic.bel v x‖ < 1)
    (real : Realizes ρ (A.quadratic.bel v) P φ)
    (ht : 0 < ‖v‖) (size : ‖v‖ ≤ 0.032845)

include a h s l d tgt target K mean sob read small real ht size in
theorem monic_drop :
    Tube.firstGap τ u - Tube.firstGap ν p ≤ -0.0648*‖v‖^2 := by
  letI : ν.IsOpenPosMeasure := Disk.open_pos_from_charts charts c.center q.lengths.embedded
  letI : (area ν).IsOpenPosMeasure := Measure.isOpenPosMeasure_smul ν
    (by positivity : ENNReal.ofReal (4 * Real.pi) ≠ 0)
  obtain ⟨y,norm,rep⟩ := k.transfer A a.model v
  have law := k.jacobian A φ D read v small real rep
  have dc := transported_centered e u d
  have cont := D.defect_continuous c dc (a.model.analytic y)
  have hn := D.linear_ne (area ν) (a.model.eval y) cont law (D.jacobian_ne c)
  let ch := D.toChange (area ν) (a.model.eval y) cont law (D.jacobian_ne c)
  let laws := K.withArea D dc charts (transported_chart e u tgt)
  rw [← norm]
  exact a.marked_local h s l y e ch target laws (D.logScale_smooth c dc hn)
    mean sob (norm.symm ▸ ht) (norm.symm ▸ size)

#print axioms monic_drop
end Quadratics.ChartData
end
end Bolza.Quasi.Surface
