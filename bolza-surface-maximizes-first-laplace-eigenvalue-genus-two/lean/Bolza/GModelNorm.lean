import WCorePeriods

/-! # Transporting the norm of a quadratic differential

The Hermitian pairing only sees the absolute value of a coefficient.
The comparison map therefore needs no global choice of matching phases.
-/
namespace Bolza.Poincare.Center.AnalyticModel
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false

variable {X Y Q : Type} [MeasurableSpace X] [TopologicalSpace X] [MeasurableSpace Y]
    {p : X → ℂ → X} {μ : Measure X} {ν : Measure Y} {c : Tube.Centered p}
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]

theorem norm_transport (t : AnalyticModel c μ Q) (y : Q)
    (i : X → Y) (mp : MeasurePreserving i μ ν) (f : Y → ℂ) (hf : Measurable f)
    (e : ∀ᵐ x ∂μ, ‖t.eval y x‖ = ‖f (i x)‖) :
    ((‖y‖^2 : ℝ) : ℂ) = ∫ p, star (f p) * f p ∂ν := by
  have g : Measurable (fun p => star (f p) * f p) :=
    (continuous_star.measurable.comp hf).mul hf
  have hh := t.hermitian y y
  rw [inner_self_eq_norm_sq_to_K] at hh
  rw [Complex.ofReal_pow,← mp.map_eq,
    integral_map mp.measurable.aemeasurable g.aestronglyMeasurable]
  refine hh.trans (integral_congr_ae ?_)
  filter_upwards [e] with x hx
  rw [eval,norm_mul,t.unit,one_mul,norm_star] at hx
  rw [Complex.star_def,Complex.conj_mul',Complex.conj_mul',hx]

#print axioms norm_transport
end
end Bolza.Poincare.Center.AnalyticModel
