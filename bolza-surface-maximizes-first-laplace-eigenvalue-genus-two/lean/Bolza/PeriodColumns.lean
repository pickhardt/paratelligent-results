import PeriodBolza

/-! The two columns on the moving quintic are independent, without a
Hodge or Torelli hypothesis. The linear functionals are specified by
the four reference periods on the chosen contours. -/
namespace Bolza.PC.Fixed
open PeriodHodge
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

def entry (h : ℕ) : Cohom →ₗ[ℂ] ℂ :=
  (Cycle.readPeriod circles circles_independent h).comp periods

theorem entry_column (a : Parameters) (h : ℕ) (j : Fin 2) (hh : h < 4) :
    entry h (column a j) = a.C h j.val := by
  change Cycle.readPeriod circles circles_independent h (readout (readout.symm _)) = _
  rw [LinearEquiv.apply_symm_apply]
  exact circleMatrix_eq a h j.val hh j.isLt

theorem independent (a : Parameters) : LinearIndependent ℂ (column a) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g e i
  rw [Fin.sum_univ_two] at e
  have row (h : ℕ) (hh : h < 4) : g 0 * a.C h 0 + g 1 * a.C h 1 = 0 := by
    have u := congrArg (entry h) e
    rw [map_add,map_smul,map_smul,entry_column _ _ _ hh,entry_column _ _ _ hh,map_zero] at u
    exact u
  apply mul_left_cancel₀ (det_ne_zero a.enclosed)
  rw [mul_zero]
  unfold topDet
  fin_cases i
  · change _ * g 0 = 0
    linear_combination a.C 1 1 * row 0 (by decide) - a.C 0 1 * row 1 (by decide)
  · change _ * g 1 = 0
    linear_combination a.C 0 0 * row 1 (by decide) - a.C 1 0 * row 0 (by decide)

def movingPlane (a : Parameters) : Plane := Submodule.span ℂ (Set.range (column a))

theorem rank_two (a : Parameters) : Module.finrank ℂ (movingPlane a) = 2 :=
  (finrank_span_eq_card (independent a)).trans (Fintype.card_fin _)

theorem plane_iff (a : Parameters) (L : Plane) (h : Module.finrank ℂ L = 2) :
    Holomorphic a L ↔ movingPlane a = L := by
  constructor
  · intro t
    exact Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr
      (by rintro _ ⟨j,rfl⟩; exact t j)) ((rank_two a).trans h.symm)
  · rintro rfl j
    exact Submodule.subset_span ⟨j,rfl⟩

#print axioms entry_column
#print axioms independent
#print axioms rank_two
end
end Bolza.PC.Fixed
