import NPeriods

/-! # Global comparison using metric-independent period data -/
namespace Bolza.Geo
open PeriodSym.Curve Quasi.Surface
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] SheetArea.pointSpace Crossing.Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 19000000
set_option synthInstance.maxHeartbeats 1100000
set_option maxRecDepth 46000

namespace HodgeComparison
variable {D : ChosenDisks} (s : CentralBasis D) (o : OrdinaryDisks D)
    (l : ClassicalPeriods)
    (b : ScalarSpectra D)
include s o l b

theorem maximizer (x : Moduli) :
    gapOf (familyOn D) x ≤ gapOf (familyOn D) Quintic.base.moduli ∧
    (gapOf (familyOn D) x = gapOf (familyOn D) Quintic.base.moduli ↔ x = Quintic.base.moduli) := by
  exact GaugeComparison.maximizer s o (l.raw s o) b x

theorem quantitative (x : Moduli) (high : 3.838886 ≤ gapOf (familyOn D) x) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 0.032845 ∧ Deformed (s.original o) x r ∧
      (r = 0 → x = Quintic.base.moduli) ∧
      gapOf (familyOn D) x - gapOf (familyOn D) Quintic.base.moduli ≤ -0.0648*r^2 := by
  exact GaugeComparison.quantitative s o (l.raw s o) b x high

theorem near (x : Moduli) {ε : ℝ} (budget : ε ≤ 0.00000079484)
    (close : gapOf (familyOn D) Quintic.base.moduli - gapOf (familyOn D) x ≤ ε) :
    ∃ r : ℝ, Deformed (s.original o) x r ∧ 0 ≤ r ∧ r < 0.032845 ∧
      r ≤ Real.sqrt (ε/0.0648) ∧ (r = 0 ↔ x = Quintic.base.moduli) := by
  exact GaugeComparison.near s o (l.raw s o) b x budget close

theorem first_eigenvalue (x : Moduli)
    (v : DiskBasis (area (familyOn D x).ν) (familyOn D x).cover) :
    v.lam 0 ≤ s.basis.lam 0 ∧ (v.lam 0 = s.basis.lam 0 ↔ x = Quintic.base.moduli) := by
  exact GaugeComparison.first_eigenvalue s o (l.raw s o) b x v

#print axioms first_eigenvalue
#print axioms maximizer
#print axioms quantitative
#print axioms near
end HodgeComparison
end
end Bolza.Geo
