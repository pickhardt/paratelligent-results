import RealPrimitivePull
import RealPrimitiveResidual

/-! The analytic pullbacks required in the zero-period argument
are those of the monic forms on the compact reference curve. -/
namespace Bolza.Geo
open PeriodSym.Curve GeoProducts Topology Filter
noncomputable section
set_option maxHeartbeats 1200000

theorem CurveGerm.weighted {ρ : Point → ℝ} (d : Density ρ) (g : CurveGerm) (x : Weights) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f g.t ∧ ∀ᶠ s in 𝓝 g.t,
      P (GeoProducts.abscissa (g.point s)) ≠ 0 → ∀ v : ℂ,
      oneForm ρ x (g.point s) * (Real.sqrt (ρ (g.point s)) * deriv g.abscissa s * v) =
        f s * v := by
  obtain ⟨f,hf,ef⟩ := g.monic 0
  obtain ⟨h,hh,eh⟩ := g.monic 1
  refine ⟨fun s => x 0 * f s + x 1 * h s,
    (analyticAt_const.fun_mul hf).fun_add (analyticAt_const.fun_mul hh),?_⟩
  filter_upwards [ef,eh] with s e₁ e₂
  intro hp v
  have nz := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (d.positive (g.point s))).ne'
  have ny : ordinate (g.point s) ≠ 0 := fun e => hp (by rw [← curve_eq,e]; norm_num)
  rw [oneForm,rawOmega_regular _ _ _ hp,rawOmega_regular _ _ _ hp,e₁ hp,e₂ hp]
  field_simp
  ring

theorem SinglePole.splitting {ρ : Point → ℝ} {c : IntegralHomology} (b : SinglePole c)
    (d : Density ρ) (pr : AnalyticPrimitive) (law : PrimitiveLaw ρ b.basis) :
    HodgeSplitting ρ :=
  b.splitting_of_regular d (fun g x => g.weighted d x) pr law

#print axioms SinglePole.splitting
end
end Bolza.Geo
