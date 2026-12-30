import NaturalChart
import RealAntiderivative
import GeoBilinearForms

/-! # Local exactness of the corrected differential at finite points

Regularity gives a holomorphic pullback even when the germ passes through
a ramification point. Subtract the smooth correction from a primitive of
that pullback. Only the chain rule at ordinary points needs the x chart.
-/
namespace Bolza.Geo.Pole
open PC.Bilinear PeriodSym.Curve GeoProducts Filter Topology Quintic
open scoped ContDiff
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000

def corrected (f : Diff) (w : Point → ℂ) : TangentForm :=
  fun p v => v * f (abscissa p) (ordinate p) - fderiv ℝ (w ∘ LocalX.chart p) (abscissa p) v

private theorem finite_germ (g : CurveGerm) (h : g.point g.t ≠ none) :
    AnalyticAt ℂ g.abscissa g.t ∧
    (abscissa ∘ g.point) =ᶠ[𝓝 g.t] g.abscissa ∧
    AnalyticAt ℂ (ordinate ∘ g.point) g.t := by
  cases k : g.reciprocal with
  | false =>
    rw [show g.abscissa = g.x by simp [CurveGerm.abscissa,k]]
    have eq : (abscissa ∘ g.point) =ᶠ[𝓝 g.t] g.x ∧
        (ordinate ∘ g.point) =ᶠ[𝓝 g.t] g.y := by
      constructor <;> filter_upwards [g.equation] with z hz <;>
        rw [k] at hz <;>
        rw [Function.comp_apply, CurveGerm.point, k, if_neg Bool.false_ne_true,
          basePoint_aff _ hz] <;> rfl
    exact ⟨g.analytic_x,eq.1,g.analytic_y.congr eq.2.symm⟩
  | true =>
    have hn : g.x g.t ≠ 0 := by
      intro he
      exact h (by simp [CurveGerm.point,k,Quintic.inf,he,basePoint_none])
    let x := fun z => (g.x z)⁻¹
    let y := fun z => g.y z / (g.x z)^3
    have e : ∀ᶠ z in 𝓝 g.t, abscissa (g.point z) = x z ∧ ordinate (g.point z) = y z := by
      filter_upwards [g.equation,g.analytic_x.continuousAt.eventually_ne hn] with z hz nz
      rw [k] at hz
      change g.y z ^ 2 = base.rev (g.x z) at hz
      have a : (g.y z / (g.x z)^3)^2 = base.f (g.x z)⁻¹ := by
        rw [div_pow,hz,rev,← pow_mul]
        exact mul_div_cancel_left₀ _ (pow_ne_zero _ nz)
      rw [CurveGerm.point,k, if_pos rfl,Quintic.inf, if_neg nz,basePoint_aff _ a]
      exact ⟨rfl,rfl⟩
    have hY : AnalyticAt ℂ y g.t :=
      g.analytic_y.fun_div (g.analytic_x.pow 3) (pow_ne_zero _ hn)
    have eY : (ordinate ∘ g.point) =ᶠ[𝓝 g.t] y := e.mono fun _ a => a.2
    rw [show g.abscissa = x by simp [CurveGerm.abscissa,k,x]]
    exact ⟨g.analytic_x.inv hn,e.mono fun _ a => a.1,hY.congr eY.symm⟩

theorem finite_coordinates (g : CurveGerm) (h : g.point g.t ≠ none) :
    AnalyticAt ℂ (abscissa ∘ g.point) g.t ∧ AnalyticAt ℂ (ordinate ∘ g.point) g.t := by
  obtain ⟨hx,e,hy⟩ := finite_germ g h
  exact ⟨hx.congr e.symm,hy⟩

variable {w : Point → ℂ}
    (smooth : ∀ g : CurveGerm, g.point g.t ≠ none → ContDiffAt ℝ ∞ (w ∘ g.point) g.t)

include smooth in
theorem chart_smooth (p : Point) (hp : P (abscissa p) ≠ 0) :
    ContDiffAt ℝ ∞ (w ∘ LocalX.chart p) (abscissa p) := by
  let g : CurveGerm := ⟨false,abscissa p,id,LocalX.root p,analyticAt_id,
    LocalX.analytic p hp,Eventually.of_forall (LocalX.equation p hp)⟩
  apply smooth g
  change LocalX.chart p (abscissa p) ≠ none
  rw [LocalX.center p hp]
  intro e
  exact hp (by rw [e]; simp [abscissa,PeriodSym.Curve.P])

theorem finite_exact (f : Diff) (hf : Regular f) (w : Point → ℂ)
    (smooth : ∀ g : CurveGerm, g.point g.t ≠ none → ContDiffAt ℝ ∞ (w ∘ g.point) g.t)
    (g : CurveGerm) (h : g.point g.t ≠ none) :
    ∃ F : ℂ → ℂ, ContDiffAt ℝ ∞ F g.t ∧ ∀ᶠ t in 𝓝 g.t, P (abscissa (g.point t)) ≠ 0 →
      ∀ v : ℂ, corrected f w (g.point t) (deriv g.abscissa t * v) = fderiv ℝ F t v := by
  obtain ⟨ax,e,ay⟩ := finite_germ g h
  have eq : ∀ᶠ t in 𝓝 g.t, (ordinate ∘ g.point) t ^ 2 = g.abscissa t ^ 5 - g.abscissa t := by
    filter_upwards [e] with t ht
    rw [← ht]
    exact curve_eq _
  obtain ⟨u,au,eu⟩ := hf _ _ _ ax ay eq
  obtain ⟨F,hF,dF⟩ := localAntiderivative u _ au
  refine ⟨fun z => F z - (w ∘ g.point) z,hF.sub (smooth g h),?_⟩
  have hF' : ContDiffAt ℝ 1 F g.t := hF.of_le (by simp)
  filter_upwards [Natural.regular_germ g, eu, dF, hF'.eventually (by simp)] with t reg hu ht hFt
  intro hp v
  obtain ⟨an,c,loc⟩ := reg hp
  have d : DifferentiableAt ℝ (w ∘ LocalX.chart (g.point t)) (g.abscissa t) := by
    rw [← c]
    exact (chart_smooth smooth _ hp).differentiableAt (by simp)
  have ec : w ∘ g.point =ᶠ[𝓝 t] (w ∘ LocalX.chart (g.point t)) ∘ g.abscissa :=
    loc.fun_comp w
  have dh := an.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have chain := (d.hasFDerivAt.comp t dh).congr_of_eventuallyEq ec
  have yn : (ordinate ∘ g.point) t ≠ 0 := by
    intro ey
    exact hp (by rw [← curve_eq]; change (ordinate ∘ g.point) t ^ 2 = 0; rw [ey]; simp)
  rw [fderiv_sub (hFt.differentiableAt le_rfl) chain.differentiableAt,
    ContinuousLinearMap.sub_apply,ht,hu yn,chain.fderiv,corrected,c]
  change _ = (deriv g.abscissa t * f (g.abscissa t) (ordinate (g.point t))) * v -
    fderiv ℝ (w ∘ LocalX.chart (g.point t)) (g.abscissa t) (v * deriv g.abscissa t)
  rw [mul_comm v]
  congr 1
  ring

#print axioms corrected
#print axioms finite_coordinates
#print axioms chart_smooth
#print axioms finite_exact
end
end Bolza.Geo.Pole
