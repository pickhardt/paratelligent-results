import ISheetPair

/-! # Strict positivity for the two monic forms

The vanishing of their joint energy would force a linear polynomial
to vanish almost everywhere on the base of the cover. -/
namespace Bolza.Geo.SheetPair
open MeasureTheory Set Filter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000

theorem integral_nonneg_mass (P f : ℂ → ℂ) :
    0 ≤ ∫ x, mass P f x :=
  integral_nonneg fun _ => div_nonneg (sq_nonneg _) (norm_nonneg _)

theorem faithful {P : ℂ → ℂ} (fin : {z | P z = 0}.Finite) {a b : ℂ}
    (mem : Integrable (mass P (fun z => a+b*z)))
    (zero : (∫ x, mass P (fun z => a+b*z) x) = 0) :
    a = 0 ∧ b = 0 := by
  have e := (integral_eq_zero_iff_of_nonneg (fun x => div_nonneg (sq_nonneg _) (norm_nonneg _))
    mem).mp zero
  have away : ∀ᵐ x : ℂ, P x ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using fin.measure_zero (volume : Measure ℂ)
  have avoid : ∀ᵐ x : ℂ, x ≠ -a / b := by rw [ae_iff]; simp
  obtain ⟨x,v,u,h⟩ := (e.and (away.and avoid)).exists
  change ‖a + b*x‖^2 / ‖P x‖ = 0 at v
  have z : a + b*x = 0 := by
    by_contra n
    exact div_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr n)) (norm_ne_zero_iff.mpr u) v
  have B : b = 0 := by
    by_contra ne
    exact h ((eq_div_iff ne).mpr (by rw [mul_comm]; exact eq_neg_of_add_eq_zero_right z))
  exact ⟨by simpa [B] using z,B⟩

#print axioms faithful
end
end Bolza.Geo.SheetPair
