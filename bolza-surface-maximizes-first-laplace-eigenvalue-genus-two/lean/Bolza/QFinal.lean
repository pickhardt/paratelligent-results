import PFinal
import QInputs

/-! # Comparison using the cohomology bound and two contour identities -/
namespace Bolza.Geo
open PeriodSym.Curve Quasi Quasi.Surface
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] SheetArea.pointSpace Crossing.Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 19000000
set_option synthInstance.maxHeartbeats 1100000
set_option maxRecDepth 46000

namespace BettiComparison
variable {q : Quintic}

/-- Compare the lowest nonconstant eigenvalues without choosing a family
of disk projections or eigenbases on moduli space. -/
theorem strict_pair (b : UniformDisk Quintic.base) (t : UniformDisk q)
    (normal : q.Normal) (ne : q.moduli ≠ Quintic.base.moduli)
    (mark : Quintic.base.Curve) (sides : Mirrors.Oct.Presentation (b.cover mark))
    (u : DiskBasis (area b.ν) b.cover) (trace : Thermal.DiskTrace b.ν b.cover u.lam)
    (ob : Crossing.OrdinaryProjection Quintic.base b.cover)
    (ot : Crossing.OrdinaryProjection q t.cover) (l : BettiPeriods)
    (v : DiskBasis (area t.ν) t.cover) : v.lam 0 < u.lam 0 := by
  exact ContourComparison.strict_pair b t normal ne mark sides u trace ob ot l.toContour v


variable {D : ChosenDisks} (s : CentralBasis D) (o : OrdinaryDisks D)
    (l : BettiPeriods)
    (b : ScalarSpectra D)
include s o l b

theorem maximizer (x : Moduli) :
    gapOf (familyOn D) x ≤ gapOf (familyOn D) Quintic.base.moduli ∧
    (gapOf (familyOn D) x = gapOf (familyOn D) Quintic.base.moduli ↔ x = Quintic.base.moduli) := by
  exact ContourComparison.maximizer s o l.toContour b x

theorem quantitative (x : Moduli) (high : 3.838886 ≤ gapOf (familyOn D) x) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 0.032845 ∧ Deformed (s.original o) x r ∧
      (r = 0 → x = Quintic.base.moduli) ∧
      gapOf (familyOn D) x - gapOf (familyOn D) Quintic.base.moduli ≤ -0.0648*r^2 := by
  exact ContourComparison.quantitative s o l.toContour b x high

theorem near (x : Moduli) {ε : ℝ} (budget : ε ≤ 0.00000079484)
    (close : gapOf (familyOn D) Quintic.base.moduli - gapOf (familyOn D) x ≤ ε) :
    ∃ r : ℝ, Deformed (s.original o) x r ∧ 0 ≤ r ∧ r < 0.032845 ∧
      r ≤ Real.sqrt (ε/0.0648) ∧ (r = 0 ↔ x = Quintic.base.moduli) := by
  exact ContourComparison.near s o l.toContour b x budget close

theorem first_eigenvalue (x : Moduli)
    (v : DiskBasis (area (familyOn D x).ν) (familyOn D x).cover) :
    v.lam 0 ≤ s.basis.lam 0 ∧ (v.lam 0 = s.basis.lam 0 ↔ x = Quintic.base.moduli) := by
  exact ContourComparison.first_eigenvalue s o l.toContour b x v

end BettiComparison
end
end Bolza.Geo
