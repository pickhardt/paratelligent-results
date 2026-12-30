import PeriodRiseMonic

/-! The entries of a transported class are obtained by reading its marked
periods in the reference basis. The reconstruction uses only injectivity
of the period map and the residue calculation for the reference forms. -/
namespace Bolza.PC.Monic.Marking
open PeriodHodge (Cohom)
noncomputable section
set_option maxHeartbeats 1200000
variable {S : ℝ} {m : Monic S} {γ : Fin 4 → Cycle} (a : m.Marking γ)

theorem reconstruct (c : ℕ → ℂ) (ν : Cohom)
    (e : ∀ h < 4, c h = Cycle.readPeriod γ a.independent h (a.periods ν)) :
    ∑ i : Fin 4, c i.val • m.form i.val = ν := by
  let B := Cycle.periodBasis γ a.independent
  have bc (i : Fin 4) : c i.val = B.repr (a.periods ν) i := by
    rw [e i.val i.isLt,Cycle.readPeriod,dif_pos i.isLt,Basis.coord_apply]
  have mark (i : Fin 4) : a.periods (m.form i.val) = B i := by
    rw [a.reference]
    unfold B Cycle.periodBasis
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  apply a.faithful
  rw [map_sum]
  calc
    _ = ∑ i : Fin 4, B.repr (a.periods ν) i • B i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul,bc,mark]
    _ = _ := B.sum_repr _

theorem reconstruct_four (c : ℕ → ℂ) (ν : Cohom)
    (e : ∀ h < 4, c h = Cycle.readPeriod γ a.independent h (a.periods ν)) :
    c 0 • m.form 0 + c 1 • m.form 1 + c 2 • m.form 2 + c 3 • m.form 3 = ν := by
  have h := a.reconstruct c ν e
  rw [Fin.sum_univ_four] at h
  exact h

#print axioms reconstruct_four
end
end Bolza.PC.Monic.Marking
