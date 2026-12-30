import GComparison

/-! # An explicit period neighborhood of near-maximizers -/
namespace Bolza.Geo.ChartComparison
open PeriodSym.Curve
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option Elab.async false
set_option maxHeartbeats 4300000
set_option maxRecDepth 23000

variable {ρ : Point → ℝ} {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    {m : HyperbolicData ρ} {M : UniformFamily} (a : ChartComparison m M Q)
include a

theorem near (x : Moduli) {ε : ℝ} (budget : ε ≤ 0.00000079484)
    (close : gapOf M Quintic.base.moduli - gapOf M x ≤ ε) :
    ∃ r : ℝ, Deformed m.density x r ∧ 0 ≤ r ∧ r < 0.032845 ∧
      r ≤ Real.sqrt (ε/0.0648) ∧ (r = 0 ↔ x = Quintic.base.moduli) := by
  have low := (abs_le.mp a.tight).1
  unfold Bolza.center at low
  have high : 3.838886 ≤ gapOf M x := by linarith only [budget,close,low]
  obtain ⟨r,nn,small,rep,zero,drop⟩ := a.quantitative x high
  refine ⟨r,rep,nn,small,?_,zero,?_⟩
  · exact Real.le_sqrt_of_sq_le ((le_div_iff₀ (by norm_num : (0:ℝ) < 0.0648)).mpr
      (by linarith only [close,drop]))
  · intro h
    rw [h] at drop
    nlinarith only [drop,sq_nonneg r,nn]

#print axioms near
end
end Bolza.Geo.ChartComparison
