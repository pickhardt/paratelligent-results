import NaturalChart
import NaturalForm

/-! The differential of the composed primitive agrees locally with
the pullback form in every analytic parametrization, including those
centered at branch points or at infinity. -/
namespace Bolza.Geo.Natural.Potentials
open MeasureTheory PeriodSym.Curve GeoProducts PC PeriodHodge Filter Topology Quintic
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1500000
variable {q : Quintic} {g : ℂ → ℂ} (A : Potentials q g)
    (f : base.Curve ≃ₜ q.Curve) (sm : SmoothMap q f)
    (ρ : Point → ℝ) (hp : ∀ p, 0 < ρ p)
include sm hp

theorem local_form : LocallyExact ρ (A.form f ρ) := by
  intro a
  let γ := image f ∘ a.point
  have param : Param γ a.t := sm a
  refine ⟨_,A.smooth γ a.t param,?_⟩
  filter_upwards [A.coherent _ _ param, regular_germ a] with s eq hs
  intro h v
  obtain ⟨an,c,loc⟩ := hs h
  have ne : (Real.sqrt (ρ (a.point s)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hp _)).ne'
  have d := A.X_diff f sm _ h
  have d' : DifferentiableAt ℝ (A.X f (a.point s)) (a.abscissa s) := c ▸ d
  have ec : A.F (γ s) ∘ γ =ᶠ[𝓝 s] (A.X f (a.point s)) ∘ a.abscissa :=
    loc.fun_comp (A.F (γ s) ∘ image f)
  have dh := an.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have chain := (d'.hasFDerivAt.comp s dh).fderiv
  rw [eq,ec.fderiv_eq,chain,form,c,mul_assoc,mul_div_cancel_left₀ _ ne]
  change _ = fderiv ℝ (A.X f (a.point s)) (a.abscissa s) (v * deriv a.abscissa s)
  rw [mul_comm v]

#print axioms local_form
end
end Bolza.Geo.Natural.Potentials
