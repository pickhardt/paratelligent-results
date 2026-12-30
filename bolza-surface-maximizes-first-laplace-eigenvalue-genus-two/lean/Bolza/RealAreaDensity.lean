import RealDensity

/-! Measurability of the coordinate density follows from continuity
of the norm of dx/y. This form has only one zero, the point at
infinity, whose prescribed density is handled separately. -/
namespace Bolza.Geo.Density
open MeasureTheory PeriodSym.Curve GeoProducts SheetArea
noncomputable section
attribute [local instance] SheetArea.pointSpace SheetArea.curveSpace SheetArea.curveBorel
set_option maxHeartbeats 1200000

private theorem raw_nonzero (p : Affine) :
    rawOmega (fun _ => 1) 0 (some p) ≠ 0 := by
  by_cases h : p.y = 0
  · obtain ⟨e,hp⟩ := rawOmega_branch (fun _ => 1) 0 p h
    rw [e]
    simp only [Fin.val_zero,pow_zero,one_mul,Real.sqrt_one,Complex.ofReal_one,div_one]
    exact div_ne_zero two_ne_zero hp
  · simp [rawOmega,ordinate,h]

theorem of_continuous {ρ : Point → ℝ} (hp : ∀ p, 0 < ρ p)
    (hc : Continuous (fun p : Quintic.base.Curve => ‖rawOmega ρ 0 (Quintic.basePoint p)‖)) :
    Measurable ρ := by
  have m : Measurable (fun p => ‖rawOmega ρ 0 p‖) := by
    have h := hc.measurable.comp basePoint_symm_measurable
    simpa only [Function.comp_def,Equiv.apply_symm_apply] using h
  have c := rawOmega_measurable (fun _ => 1) pointX pointY measurable_const infinity 0
  let f := fun p => (‖rawOmega (fun _ => 1) 0 p‖ / ‖rawOmega ρ 0 p‖)^2
  have hm : Measurable f := (c.norm.div m).pow_const _
  have he (p : Point) : ‖rawOmega ρ 0 p‖ =
      ‖rawOmega (fun _ => 1) 0 p‖ / Real.sqrt (ρ p) := by
    simp only [rawOmega,Real.sqrt_one,Complex.ofReal_one,div_one,norm_div,
      Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  classical
  have e : ρ = fun p => if p = none then ρ none else f p := by
    funext p
    cases p with
    | none => simp
    | some p =>
      have ne := norm_ne_zero_iff.mpr (raw_nonzero p)
      simp only [reduceCtorEq,if_false,f,he,div_div_eq_mul_div]
      rw [mul_div_cancel_left₀ _ ne, Real.sq_sqrt (hp _).le]
  exact e.symm ▸ (Measurable.ite infinity (measurable_const (a := ρ none)) hm)

theorem of_norm (ρ : Point → ℝ) (positive : ∀ p, 0 < ρ p)
    (area : (SheetArea.measure ρ).real Set.univ = 4*Real.pi)
    (continuous_norm : ∀ i : Fin 2,
      Continuous (fun p : Quintic.base.Curve => ‖rawOmega ρ i (Quintic.basePoint p)‖))
    (map : ∀ g : Point ≃ Point, Biholomorphic g →
      Measure.map g (SheetArea.measure ρ) = SheetArea.measure ρ)
    (length : ∀ g : Point ≃ Point, Biholomorphic g → ∀ f : ℂ → ℂ, Covers g f →
      ∀ᵐ x ∂SheetArea.measure ρ, ρ x = ‖deriv f (abscissa x)‖^2 * ρ (g x)) :
    Density ρ :=
  ⟨of_continuous positive (continuous_norm 0),positive,area,continuous_norm,map,length⟩

#print axioms of_norm
end
end Bolza.Geo.Density
