import RealEnergy

/-! For a nonzero period class the strict domination of the first
component forces positive symplectic area. Both components are measured
in the same L² metric. -/
namespace Bolza.Geo
open PC PeriodHodge PeriodSym.Curve MeasureTheory
open scoped InnerProductSpace
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 2100000
set_option maxRecDepth 6500

theorem Smooth.positive_area {U A : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [AddCommGroup A] [Module ℂ A] {r : Reference} (s : Smooth r U A) (w : U × U)
    (cl : s.closed w) (nz : s.periods w ≠ 0)
    (ineq : (w.1 = 0 ∧ w.2 = 0) ∨ ‖w.2‖ < ‖w.1‖) :
    0 < (factor * cross (s.periods w) (bar (s.periods w))).re := by
  rcases ineq with z | lt
  · have e : w = (s.del 0, s.del (s.j 0)) :=
      Prod.ext (by simpa only [map_zero] using z.1) (by simpa only [map_zero] using z.2)
    exact (nz (e.symm ▸ (s.exactForm 0).2)).elim
  · obtain ⟨hs,he⟩ := s.conjugate w cl
    rw [← he,s.riemann _ _ cl hs,conversion,wedge]
    change 0 < (κ⁻¹ * (κ⁻¹ * (⟪w.1,w.1⟫_ℂ - ⟪w.2,w.2⟫_ℂ))).re
    rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K]
    let k := Real.sqrt (4 * Real.pi)
    change 0 < ((k:ℂ)⁻¹ * ((k:ℂ)⁻¹ * ((‖w.1‖:ℂ)^2 - (‖w.2‖:ℂ)^2))).re
    rw [← Complex.ofReal_inv,← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_sub,
      ← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_re]
    have hk : 0 < k := by unfold k; positivity
    have h := sub_pos.mpr (pow_lt_pow_left₀ lt (norm_nonneg _) (by decide : (2:ℕ) ≠ 0))
    exact mul_pos (inv_pos.mpr hk) (mul_pos (inv_pos.mpr hk) h)

theorem positiveWedge {ρ : Point → ℝ} {d : Density ρ} (u : Energy d) {r : Reference}
    (p : r.Canonical) (w : Forms ρ × Forms ρ) (cl : (u.smooth p).closed w)
    (nz : (u.smooth p).periods w ≠ 0)
    (ineq : (w.1 = 0 ∧ w.2 = 0) ∨ ‖w.2‖ < ‖w.1‖) :
    0 < (factor * cross ((u.smooth p).periods w) (bar ((u.smooth p).periods w))).re :=
  (u.smooth p).positive_area w cl nz ineq

#print axioms Smooth.positive_area
#print axioms positiveWedge
end
end Bolza.Geo
