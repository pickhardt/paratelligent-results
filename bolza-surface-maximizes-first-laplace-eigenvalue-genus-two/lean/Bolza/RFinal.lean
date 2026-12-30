import QFinal
import RInputs

/-! # Comparison using only the marked period data -/
namespace Bolza.Geo
open PeriodSym.Curve Quasi Quasi.Surface
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] SheetArea.pointSpace Crossing.Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 19000000
set_option synthInstance.maxHeartbeats 1100000
set_option maxRecDepth 46000

def MarkedPeriods.fromFamily (l : MarkedPeriods) {D : ChosenDisks}
    (s : CentralBasis D) (o : OrdinaryDisks D) : BettiPeriods := by
  have high : 3.838886 ≤ gapOf (familyOn D) Quintic.base.moduli := by
    rw [← s.gap]
    exact center_threshold s.spectral
  exact l.toBetti (D Quintic.base.moduli) chosen_base s.mark s.sides (o _ high)

namespace MarkedComparison
variable {q : Quintic}

/-- Compare the lowest nonconstant eigenvalues without choosing a family
of disk projections or eigenbases on moduli space. -/
theorem strict_pair (b : UniformDisk Quintic.base) (t : UniformDisk q)
    (normal : q.Normal) (ne : q.moduli ≠ Quintic.base.moduli)
    (mark : Quintic.base.Curve) (sides : Mirrors.Oct.Presentation (b.cover mark))
    (u : DiskBasis (area b.ν) b.cover) (trace : Thermal.DiskTrace b.ν b.cover u.lam)
    (ob : Crossing.OrdinaryProjection Quintic.base b.cover)
    (ot : Crossing.OrdinaryProjection q t.cover) (l : MarkedPeriods)
    (v : DiskBasis (area t.ν) t.cover) : v.lam 0 < u.lam 0 := by
  exact BettiComparison.strict_pair b t normal ne mark sides u trace ob ot (l.toBetti b rfl mark sides ob) v


variable {D : ChosenDisks} (s : CentralBasis D) (o : OrdinaryDisks D)
    (l : MarkedPeriods)
    (b : ScalarSpectra D)
include s o l b

theorem maximizer (x : Moduli) :
    gapOf (familyOn D) x ≤ gapOf (familyOn D) Quintic.base.moduli ∧
    (gapOf (familyOn D) x = gapOf (familyOn D) Quintic.base.moduli ↔ x = Quintic.base.moduli) := by
  exact BettiComparison.maximizer s o (l.fromFamily s o) b x

theorem quantitative (x : Moduli) (high : 3.838886 ≤ gapOf (familyOn D) x) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 0.032845 ∧ Deformed (s.original o) x r ∧
      (r = 0 → x = Quintic.base.moduli) ∧
      gapOf (familyOn D) x - gapOf (familyOn D) Quintic.base.moduli ≤ -0.0648*r^2 := by
  exact BettiComparison.quantitative s o (l.fromFamily s o) b x high

theorem near (x : Moduli) {ε : ℝ} (budget : ε ≤ 0.00000079484)
    (close : gapOf (familyOn D) Quintic.base.moduli - gapOf (familyOn D) x ≤ ε) :
    ∃ r : ℝ, Deformed (s.original o) x r ∧ 0 ≤ r ∧ r < 0.032845 ∧
      r ≤ Real.sqrt (ε/0.0648) ∧ (r = 0 ↔ x = Quintic.base.moduli) := by
  exact BettiComparison.near s o (l.fromFamily s o) b x budget close

theorem first_eigenvalue (x : Moduli)
    (v : DiskBasis (area (familyOn D x).ν) (familyOn D x).cover) :
    v.lam 0 ≤ s.basis.lam 0 ∧ (v.lam 0 = s.basis.lam 0 ↔ x = Quintic.base.moduli) := by
  exact BettiComparison.first_eigenvalue s o (l.fromFamily s o) b x v

end MarkedComparison
end
end Bolza.Geo
