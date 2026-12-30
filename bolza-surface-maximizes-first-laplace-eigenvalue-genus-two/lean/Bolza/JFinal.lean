import JDirect
import MScalar
import IChosenData
import ICenterMetric

/-! # Comparison from the real scalar spectrum

At the Bolza point the central spectral data already contain a real
basis. On each other surface above the cutoff we use just an ordered
real basis with C² eigenfunctions. The forms and their normalization
come from the curve construction. -/
namespace Bolza.Geo
open PeriodSym.Curve Quasi.Surface
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] SheetArea.pointSpace Crossing.Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 42000

def ChosenPeriods.fromReal {ρ : Point → ℝ} {m : HyperbolicData ρ}
    {D : ChosenDisks} (l : ChosenPeriods m D)
    (s : CentralSpectral (sharedBase D)) (b : ScalarSpectra D) : l.FourPointData := by
  intro x h
  let c := l.geometry.curve x h
  have r : SpectralData (area (familyOn D x).ν) (familyOn D x).cover := by
    by_cases e : x = Quintic.base.moduli
    · subst x
      exact s.res
    · exact (Classical.choice (b x e h)).spectralData
  exact Crossing.DiskOps.four r c.meas c.forms c.isometric

#print axioms ChosenPeriods.fromReal
namespace OperatorComparison
variable {D : ChosenDisks} (s : CentralSpectral (sharedBase (borelDisks D)))
    (o : OrdinaryDisks D) (a : DeformationLaws (center_data s o) (borelDisks D))
    (l : PeriodSources (center_data s o)) (b : ScalarSpectra (borelDisks D))
include s o a l b

theorem maximizer (x : Moduli) :
    gapOf (familyOn D) x ≤ gapOf (familyOn D) Quintic.base.moduli ∧
    (gapOf (familyOn D) x = gapOf (familyOn D) Quintic.base.moduli ↔ x = Quintic.base.moduli) := by
  have h := ((center_metric s o).atlas s a).maximizer_of_four_point s.inputs
    (l.chosen s o) ((l.chosen s o).fromReal s b) x
  simpa only [borelGap] using h

theorem quantitative (x : Moduli) (high : 3.838886 ≤ gapOf (familyOn D) x) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 0.032845 ∧ Deformed (center_data s o).density x r ∧
      (r = 0 → x = Quintic.base.moduli) ∧
      gapOf (familyOn D) x - gapOf (familyOn D) Quintic.base.moduli ≤ -0.0648*r^2 := by
  have h := ((center_metric s o).atlas s a).quantitative_of_four_point s.inputs
    (l.chosen s o) ((l.chosen s o).fromReal s b) x (by rwa [borelGap])
  simpa only [borelGap] using h

theorem near (x : Moduli) {ε : ℝ} (budget : ε ≤ 0.00000079484)
    (close : gapOf (familyOn D) Quintic.base.moduli - gapOf (familyOn D) x ≤ ε) :
    ∃ r : ℝ, Deformed (center_data s o).density x r ∧ 0 ≤ r ∧ r < 0.032845 ∧
      r ≤ Real.sqrt (ε/0.0648) ∧ (r = 0 ↔ x = Quintic.base.moduli) := by
  exact ((center_metric s o).atlas s a).near_of_four_point s.inputs
    (l.chosen s o) ((l.chosen s o).fromReal s b) x budget (by rw [borelGap,borelGap];exact close)

#print axioms maximizer
#print axioms quantitative
#print axioms near
end OperatorComparison
end
end Bolza.Geo
