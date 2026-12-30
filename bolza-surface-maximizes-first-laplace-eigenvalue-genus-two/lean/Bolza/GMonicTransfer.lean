import GMonic
import GModelNorm
import RealQuadratic

/-! # Equality of the localization radius and the spectral radius -/
namespace Bolza.Geo.MonicFrames
open MeasureTheory PeriodSym.Curve Quasi Poincare.Center
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 19000

variable {X Q : Type} [TopologicalSpace X] [MeasurableSpace X] {p : X → ℂ → X}
    {c : Tube.Centered p} {μ : Measure X} {ρ : Point → ℝ} {d : MonicDisks ρ}
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    (k : MonicFrames c μ d) (a : ProductMetric ρ) (t : AnalyticModel c μ Q)

theorem transfer (h : a.Q) :
    ∃ y : Q, ‖y‖ = ‖h‖ ∧ (t.eval y =ᵐ[μ] k.rotated a h) := by
  obtain ⟨y,e⟩ := t.full _ (k.analytic a h)
  refine ⟨y,?_,e.symm⟩
  have z := t.norm_transport y k.point k.measure (fun p => a.quadratic.value p h)
    (a.quadratic.value_measurable h) (by
      filter_upwards [e.symm] with x eq
      change t.eval y x = _ at eq
      rw [eq,rotated,norm_mul,norm_inv,norm_pow,k.unit,one_pow,inv_one,one_mul]
      exact Complex.norm_conj _)
  have hz := z.trans (a.quadratic.hermitian h h).symm
  rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow] at hz
  have sq : ‖y‖^2 = ‖h‖^2 := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_pow] using hz
  nlinarith only [sq,norm_nonneg y,norm_nonneg h]

#print axioms transfer
end
end Bolza.Geo.MonicFrames
