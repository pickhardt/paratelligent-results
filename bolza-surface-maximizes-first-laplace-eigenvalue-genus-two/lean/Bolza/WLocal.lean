import WMass
import WStability
import WCombine

/-! # Local stability on the marked analytic model

The Green equation comparison is used only when the transverse
component is less than 2.981 times the squared radius. The same
realization, period basis and marked metric enter both trials. -/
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

include c in
theorem central_nonnegative (q : Realization ν p charts) : 0 ≤ q.res.lam 0 := by
  rw [q.first]
  exact le_trans (by norm_num : (0:ℝ) ≤ 3.838886) (q.enclosure c).1

variable [IsProbabilityMeasure σ] (d : a.Marked y σ r) (ht : 0 < ‖y‖)
    (mean : SphericalMean p (q.res.lam 0)) (R : Resolvent q)

/-- This is an outstanding curvature input, specialized to the
conformal factor of the same deformation as the trial functions. -/
def GreenInput : Prop :=
  a.transverse h l y < 2.981*‖y‖^2 →
    Nonempty ((ofCharts c h l a).Curvature c h (a.periods h l) (a.analytic h l)
      s l (central_nonnegative (c:=c) q) y d.metric ht R)

variable (green : a.GreenInput h s l y d ht R)

include mean green in
theorem local_estimate (size : ‖y‖ ≤ 0.032845) :
    Tube.firstGap σ r - Tube.firstGap ν p ≤ -0.0648*‖y‖^2 := by
  refine (ofCharts c h l a).compare c h (a.periods h l) (a.analytic h l) s l
    (central_nonnegative (c:=c) q) y d.metric ht d.coordinates d.calculus size
    (by norm_num) (by norm_num) le_rfl Paired.local_budget ?_
  intro small
  obtain ⟨data⟩ := green small
  exact (ofCharts c h l a).correction c h (a.periods h l) (a.analytic h l) s l
    (central_nonnegative (c:=c) q) y d.metric ht mean R data d.coordinates d.calculus rfl

include mean green in
theorem full_estimate (size : ‖y‖ ≤ 0.04) :
    Tube.firstGap σ r - Tube.firstGap ν p ≤ -0.04335*‖y‖^2 := by
  refine (ofCharts c h l a).compare c h (a.periods h l) (a.analytic h l) s l
    (central_nonnegative (c:=c) q) y d.metric ht d.coordinates d.calculus size
    le_rfl (by norm_num) (by norm_num) Paired.full_budget ?_
  intro small
  obtain ⟨data⟩ := green small
  exact (ofCharts c h l a).correction c h (a.periods h l) (a.analytic h l) s l
    (central_nonnegative (c:=c) q) y d.metric ht mean R data d.coordinates d.calculus rfl

include mean green in
theorem strict (size : ‖y‖ ≤ 0.04) : Tube.firstGap σ r < Tube.firstGap ν p := by
  have z := a.full_estimate h s l y d ht mean R green size
  linarith only [z,sq_pos_of_pos ht]

#print axioms local_estimate
#print axioms full_estimate
#print axioms strict
end Quadratics.ChartData
end
end Bolza.Quasi.Surface
