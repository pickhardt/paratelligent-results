import PFinite
import RealRiemann

/-! # First-kind pullbacks on the central curve

The local inverse at infinity works for every reciprocal germ, including
a ramified parametrization. The product with the parameter derivative
extends analytically, so one radial integration gives a smooth primitive.
-/
namespace Bolza.Geo
open PC PC.Bilinear PeriodSym.Curve GeoProducts Filter Topology Quintic InfinityChart
open scoped ContDiff
open private Bolza.Geo.Pole.finite_germ from PFinite
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000

private theorem reciprocal_center (g : CurveGerm) (h : g.point g.t = none) :
    g.reciprocal = true ∧ (g.x g.t,g.y g.t) = (0,0) := by
  have eq := g.equation.self_of_nhds
  have k : g.reciprocal = true := by
    cases e : g.reciprocal with
    | true => rfl
    | false =>
      rw [e] at eq
      rw [CurveGerm.point,e,if_neg Bool.false_ne_true,basePoint_aff _ eq] at h
      contradiction
  rw [if_pos k] at eq
  have zero : g.x g.t = 0 := by
    by_contra hn
    have a : (g.y g.t / (g.x g.t)^3)^2 = base.f (g.x g.t)⁻¹ := by
      rw [div_pow,eq,rev,← pow_mul]
      exact mul_div_cancel_left₀ _ (pow_ne_zero _ hn)
    rw [CurveGerm.point,k,if_pos rfl,Quintic.inf,if_neg hn,basePoint_aff _ a] at h
    contradiction
  refine ⟨k,Prod.ext zero ?_⟩
  change g.y g.t = 0
  exact pow_eq_zero (n := 2) (eq.trans (by simp [zero,base_rev,PeriodSym.Curve.P]))

private theorem first_pullback (f : Diff) (hf : FirstForm f) (g : CurveGerm) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u g.t ∧
      ∀ᶠ t in 𝓝 g.t, P (abscissa (g.point t)) ≠ 0 →
        u t = deriv g.abscissa t * f (abscissa (g.point t)) (ordinate (g.point t)) := by
  by_cases h : g.point g.t = none
  · obtain ⟨k,z⟩ := reciprocal_center g h
    obtain ⟨_,p,q,hp,F,aF,eF⟩ := hf
    let Y := fun s => (g.x s,g.y s)
    let T := q ∘ Y
    have aY : AnalyticAt ℂ Y g.t := g.analytic_x.prod g.analytic_y
    have aT : AnalyticAt ℂ T g.t :=
      (show AnalyticAt ℂ q (Y g.t) by rw [show Y g.t = _ from z]; exact hp.inverse).comp aY
    have c : T g.t = 0 := by
      change q (g.x g.t,g.y g.t) = 0
      rw [z,← hp.center]
      exact hp.left.self_of_nhds
    have right : ∀ᶠ s in 𝓝 g.t, p (T s) = Y s := by
      have l : Tendsto Y (𝓝 g.t) (𝓝 (0,0)) := z ▸ aY.continuousAt.tendsto
      filter_upwards [l.eventually hp.right,g.equation] with s hs e
      apply hs
      rw [if_pos k,base_rev,PeriodSym.Curve.P] at e
      simpa only [Y,neg_sub] using e
    have eX : g.abscissa =ᶠ[𝓝 g.t] affineX p ∘ T := by
      filter_upwards [right] with s hs
      simp only [CurveGerm.abscissa,if_pos k,Function.comp_apply,affineX,hs,Y,one_div]
    have a : AnalyticAt ℂ F (T g.t) := c.symm ▸ aF
    refine ⟨fun s => F (T s) * deriv T s, (a.comp aT).mul aT.deriv,?_⟩
    have l : Tendsto T (𝓝 g.t) (𝓝 0) := c ▸ aT.continuousAt.tendsto
    filter_upwards [right,g.equation,eX.eventuallyEq_nhds,aT.eventually_analyticAt,
      l.eventually hp.analytic.eventually_analyticAt,
      l.eventually (eventually_nhdsWithin_iff.mp eF)] with s hs e hsX asT asp eq
    intro hn
    have nz : g.x s ≠ 0 := by
      intro hz
      exact hn (by simp [CurveGerm.point,k,Quintic.inf,hz,basePoint_none,abscissa,P])
    have n : (p (T s)).1 ≠ 0 := by rw [hs]; exact nz
    have tn : T s ≠ 0 := by
      intro he
      exact n (by rw [he,hp.center])
    have ax : AnalyticAt ℂ (affineX p) (T s) :=
      analyticAt_const.fun_div (analyticAt_fst.comp asp) n
    rw [if_pos k] at e
    have ys : (g.y s / (g.x s)^3)^2 = base.f (g.x s)⁻¹ := by
      rw [div_pow,e,rev,← pow_mul]
      exact mul_div_cancel_left₀ _ (pow_ne_zero _ nz)
    rw [hsX.deriv_eq,deriv_comp _ ax.differentiableAt asT.differentiableAt,eq tn,
      differential,CurveGerm.point,if_pos k,Quintic.inf,if_neg nz,basePoint_aff _ ys]
    simp only [affineX,affineY,hs,Y,one_div]
    change _ = _ * f (g.x s)⁻¹ (g.y s / g.x s ^ 3)
    ring
  · obtain ⟨ax,e,ay⟩ := Bolza.Geo.Pole.finite_germ g h
    have eq : ∀ᶠ t in 𝓝 g.t, (ordinate ∘ g.point) t ^ 2 = g.abscissa t ^ 5 - g.abscissa t := by
      filter_upwards [e] with t ht
      rw [← ht]
      exact curve_eq _
    obtain ⟨u,au,eu⟩ := hf.1 _ _ _ ax ay eq
    refine ⟨u,au,?_⟩
    filter_upwards [e,eu] with t et ht
    intro hp
    have yn : (ordinate ∘ g.point) t ≠ 0 := by
      intro ey
      exact hp (by rw [← curve_eq]; change (ordinate ∘ g.point) t ^ 2 = 0; rw [ey]; simp)
    rw [ht yn,← et]
    rfl

theorem first_exact (f : Diff) (hf : FirstForm f) :
    LocallyExact (fun _ => 1) (fun p v => v * f (abscissa p) (ordinate p)) := by
  intro g
  obtain ⟨u,au,eu⟩ := first_pullback f hf g
  obtain ⟨F,hF,dF⟩ := localAntiderivative u _ au
  refine ⟨F,hF,?_⟩
  filter_upwards [eu,dF] with t et ht
  intro hp v
  rw [ht,et hp,Real.sqrt_one,Complex.ofReal_one]
  ring

#print axioms first_exact
end
end Bolza.Geo
