import IResolved
import IChosenData
import ICenterMetric

/-! # Comparison on the original disk family

The intermediate choice of measurable frames disappears from both
spectral gaps. The harmonic parameter is measured with the density
constructed from the central projection. -/
namespace Bolza.Geo.DiskComparison
open PeriodSym.Curve
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] SheetArea.pointSpace Crossing.Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 42000

variable {D : ChosenDisks} (s : CentralSpectral (sharedBase (borelDisks D)))
    (o : OrdinaryDisks D) (a : DeformationLaws (center_data s o) (borelDisks D))
    (l : PeriodSources (center_data s o)) (b : AnalyticalLaws (borelDisks D))
include s o a l b

theorem maximizer (x : Moduli) :
    gapOf (familyOn D) x ≤ gapOf (familyOn D) Quintic.base.moduli ∧
    (gapOf (familyOn D) x = gapOf (familyOn D) Quintic.base.moduli ↔ x = Quintic.base.moduli) := by
  have h := ((center_metric s o).atlas s a).maximizer_of_four_point s.inputs
    (l.chosen s o) ((l.chosen s o).spectral (b.resolve s)) x
  simpa only [borelGap] using h

theorem quantitative (x : Moduli) (high : 3.838886 ≤ gapOf (familyOn D) x) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 0.032845 ∧ Deformed (center_data s o).density x r ∧
      (r = 0 → x = Quintic.base.moduli) ∧
      gapOf (familyOn D) x - gapOf (familyOn D) Quintic.base.moduli ≤ -0.0648*r^2 := by
  have h := ((center_metric s o).atlas s a).quantitative_of_four_point s.inputs
    (l.chosen s o) ((l.chosen s o).spectral (b.resolve s)) x (by rwa [borelGap])
  simpa only [borelGap] using h

theorem near (x : Moduli) {ε : ℝ} (budget : ε ≤ 0.00000079484)
    (close : gapOf (familyOn D) Quintic.base.moduli - gapOf (familyOn D) x ≤ ε) :
    ∃ r : ℝ, Deformed (center_data s o).density x r ∧ 0 ≤ r ∧ r < 0.032845 ∧
      r ≤ Real.sqrt (ε/0.0648) ∧ (r = 0 ↔ x = Quintic.base.moduli) := by
  exact ((center_metric s o).atlas s a).near_of_four_point s.inputs
    (l.chosen s o) ((l.chosen s o).spectral (b.resolve s)) x budget (by rw [borelGap,borelGap];exact close)

#print axioms maximizer
#print axioms quantitative
#print axioms near
end
end Bolza.Geo.DiskComparison
