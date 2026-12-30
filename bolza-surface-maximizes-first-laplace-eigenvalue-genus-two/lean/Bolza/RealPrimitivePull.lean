import RealPrimitiveLine

/-! Analytic pullbacks of the two monic differentials. In reciprocal
coordinates the second coordinate multiplied by i satisfies the
original equation, so the affine extension theorem works in both charts. -/
namespace Bolza.Geo
open PC PeriodSym.Curve GeoProducts Filter Topology Quintic
open Complex (I)
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 6500

private def zeroParameters : Parameters := ⟨0,0,0,by norm_num,by norm_num,by norm_num⟩
private theorem center_poly (z : ℂ) : zeroParameters.poly 1 z = P z := by
  simp [zeroParameters,Parameters.poly,P]

private theorem finite_coords {x y : ℂ} (h : y^2 = P x) :
    abscissa (basePoint (base.aff (x,y))) = x ∧ ordinate (basePoint (base.aff (x,y))) = y := by
  rw [basePoint_aff (x,y) h]
  exact ⟨rfl,rfl⟩

private theorem cancel_i {a y : ℂ} (hy : y ≠ 0) :
    -I * (a / (I*y)) = -(a/y) := by field_simp; ring

theorem CurveGerm.monic (g : CurveGerm) (j : Fin 2) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f g.t ∧ ∀ᶠ s in 𝓝 g.t,
      P (GeoProducts.abscissa (g.point s)) ≠ 0 → f s =
        GeoProducts.abscissa (g.point s)^j.val * deriv g.abscissa s / ordinate (g.point s) := by
  have he := g.equation
  cases k : g.reciprocal with
  | false =>
    rw [k] at he
    change ∀ᶠ s in 𝓝 g.t, g.y s ^ 2 = P (g.x s) at he
    have eq : ∀ᶠ s in 𝓝 g.t, g.y s ^ 2 = zeroParameters.poly 1 (g.x s) := by
      simpa only [center_poly] using he
    obtain ⟨f,hf,h⟩ := zeroParameters.affine j.val g.x g.y g.t g.analytic_x g.analytic_y eq
    refine ⟨f,hf,?_⟩
    filter_upwards [he,h] with s hs hh
    intro hp
    have c : g.point s = basePoint (base.aff (g.x s,g.y s)) := by simp [CurveGerm.point,k]
    obtain ⟨u,v⟩ := finite_coords hs
    rw [c,u] at hp
    rw [c,u,v,show g.abscissa = g.x by simp [CurveGerm.abscissa,k]]
    exact hh (fun e => hp (by rw [← hs,e]; norm_num))
  | true =>
    rw [k] at he
    change ∀ᶠ s in 𝓝 g.t, g.y s ^ 2 = base.rev (g.x s) at he
    have eq : ∀ᶠ s in 𝓝 g.t, (I*g.y s) ^ 2 = zeroParameters.poly 1 (g.x s) := by
      filter_upwards [he] with s hs
      rw [mul_pow,Complex.I_sq,hs,base_rev,center_poly,neg_one_mul,neg_neg]
    obtain ⟨f,hf,h⟩ := zeroParameters.affine (1-j.val) g.x (fun s => I*g.y s) g.t
      g.analytic_x (analyticAt_const.fun_mul g.analytic_y) eq
    refine ⟨fun s => -I * f s,analyticAt_const.fun_mul hf,?_⟩
    filter_upwards [he,h,g.analytic_x.eventually_analyticAt] with s hs hh hx
    intro hp
    have c : g.point s = basePoint (base.inf (g.x s,g.y s)) := by simp [CurveGerm.point,k]
    have hn : g.x s ≠ 0 := by
      intro e
      simp [c,Quintic.inf,e,basePoint_none,GeoProducts.abscissa,P] at hp
    have hq : (g.y s/g.x s^3)^2 = P (g.x s)⁻¹ := by
      rw [div_pow,hs,rev,← pow_mul]
      exact mul_div_cancel_left₀ _ (pow_ne_zero _ hn)
    obtain ⟨u,v⟩ := finite_coords hq
    rw [Quintic.inf,if_neg hn] at c
    rw [c,u] at hp
    have hy : g.y s ≠ 0 := fun e => hp (by rw [← hq,e]; simp)
    rw [c,u,v,show g.abscissa = (fun t => (g.x t)⁻¹) by simp [CurveGerm.abscissa,k],
      Parameters.reciprocal_form j.val j.isLt g.x (g.y s) s hx.differentiableAt hn hy,
      hh (mul_ne_zero Complex.I_ne_zero hy)]
    exact cancel_i hy

#print axioms CurveGerm.monic
end
end Bolza.Geo
