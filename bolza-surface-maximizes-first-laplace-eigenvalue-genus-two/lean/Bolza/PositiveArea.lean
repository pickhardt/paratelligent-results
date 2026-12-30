import RealAssembly

/-! Strict positivity away from the common zero set passes from
pointwise area to the integrated Hermitian pairing. -/
namespace Bolza.Geo
open MeasureTheory PeriodSym.Curve
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 900000

theorem positiveArea {ρ : Point → ℝ} (x y : Forms ρ)
    (p : ∀ᵐ t ∂SheetArea.measure ρ, (x t = 0 ∧ y t = 0) ∨ ‖y t‖ < ‖x t‖) :
    (x = 0 ∧ y = 0) ∨ ‖y‖ < ‖x‖ := by
  have mono : (fun t => ‖y t‖ ^ 2) ≤ᵐ[SheetArea.measure ρ] (fun t => ‖x t‖ ^ 2) := by
    filter_upwards [p] with t h
    rcases h with ⟨hx,hy⟩|h
    · simp only [hy,hx,le_refl]
    · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h.le
  have ix := (Lp.memLp x).norm.integrable_sq
  have iy := (Lp.memLp y).norm.integrable_sq
  have le := integral_mono_ae iy ix mono
  rcases le.eq_or_lt with e|lt
  · left
    have same := (integral_eq_iff_of_ae_le iy ix mono).mp e
    have zeros : ∀ᵐ t ∂SheetArea.measure ρ, x t = 0 ∧ y t = 0 := by
      filter_upwards [p,same] with t h eq
      exact h.resolve_right (fun k => ((sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr k).ne eq)
    constructor
    · apply Lp.ext
      filter_upwards [zeros, RealL2.zero (μ := SheetArea.measure ρ)] with t ht hz
      exact ht.1.trans hz.symm
    · apply Lp.ext
      filter_upwards [zeros, RealL2.zero (μ := SheetArea.measure ρ)] with t ht hz
      exact ht.2.trans hz.symm
  · right
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((RealL2.norm y).symm.trans_lt (lt.trans_eq (RealL2.norm x)))

#print axioms positiveArea
end
end Bolza.Geo
