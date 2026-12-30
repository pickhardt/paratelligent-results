import WLocal
import GCurvature
import GSplitChange
import GResolvent

/-! # Stability from the differential equation of the marked metric

The corrected comparison uses the scalar inverse on the original
surface and the integration by parts formula on the marked surface.
Both refer to the metric and charts of the given marking.
-/
namespace Bolza.Quasi.Surface
open MeasureTheory Metric Filter Topology Moment Deformation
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
    (s : SectorScalars q) (l : SixDisks q) (y : Q)
    {σ : Measure X} {r : X → ℂ → X}

variable [IsProbabilityMeasure σ] (d : a.Marked y σ r) (ht : 0 < ‖y‖)
    (estimate : Green.EllipticEstimate (area ν) p)
    (hu : C2 p d.metric.u)
    (op : ∀ x, d.metric.op x =
      jac (a.model.eval y x) (d.metric.u x) * lap r d.metric.u x)

omit [IsProbabilityMeasure σ] in
include hu op in
theorem curvature (size : ‖y‖ ≤ 0.04) :
    Nonempty ((ofCharts c h l a).Curvature c h (a.periods h l) (a.analytic h l)
      s l (central_nonnegative (c:=c) q) y d.metric ht (centralInverse c h b estimate)) := by
  let m := ofCharts c h l a
  have small (x : X) : ‖a.model.eval y x‖ ≤ 1 := by
    have u : ‖a.model.eval y x‖ ≤ 0.535*‖y‖ := m.eval_cap c h (a.periods h l) (a.analytic h l) y x
    linarith only [u,size]
  exact m.of_integral c h (a.periods h l) (a.analytic h l) s l
    (central_nonnegative (c:=c) q) y d.metric rfl ht size d.coordinates hu _
    (centralInverse_apply c h b estimate _)
    (fun _ hf => d.metric.weak d.coordinates d.calculus hu
      (m.norm_continuous c (a.periods h l) (a.analytic h l) y) small op hf)

variable (mean : SphericalMean p (q.res.lam 0))

include estimate mean hu op h s l ht in
theorem local_drop (size : ‖y‖ ≤ 0.032845) :
    Tube.firstGap σ r - Tube.firstGap ν p ≤ -0.0648*‖y‖^2 :=
  a.local_estimate h s l y d ht mean (centralInverse c h b estimate)
    (fun _ => a.curvature h s l y d ht estimate hu op (size.trans (by norm_num))) size

include estimate mean hu op h s l ht in
theorem full_drop (size : ‖y‖ ≤ 0.04) :
    Tube.firstGap σ r - Tube.firstGap ν p ≤ -0.04335*‖y‖^2 :=
  a.full_estimate h s l y d ht mean (centralInverse c h b estimate)
    (fun _ => a.curvature h s l y d ht estimate hu op size) size

#print axioms curvature
#print axioms local_drop
#print axioms full_drop
end Quadratics.ChartData
end
end Bolza.Quasi.Surface
