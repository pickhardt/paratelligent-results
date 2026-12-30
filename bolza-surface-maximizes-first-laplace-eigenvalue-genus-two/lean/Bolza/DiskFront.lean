import DiskCharts

/-! The affine disk coefficient is analytic even where the regular
coordinate changes from x to y. At a zero of y, differentiate the
equation of the curve to obtain the expression in dy throughout a
neighborhood. -/
namespace Bolza.Geo.DiskCharts
open PeriodSym.Curve GeoProducts Quintic Filter Topology
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500

private theorem front_value {ρ : Point → ℝ} (pos : ∀ p, 0 < ρ p)
    {c : ℂ → Point} {v x y : ℂ → ℂ} {z : ℂ} (i : Fin 2)
    (he : y z ^ 2 = P (x z)) (hc : c z = basePoint (base.aff (x z,y z)))
    (hv : v z = if y z = 0 then deriv y z else deriv x z) :
    coeff ρ c v i z =
      if y z = 0 then x z ^ i.val * 2 * deriv y z / (5 * x z ^ 4 - 1)
      else x z ^ i.val * deriv x z / y z := by
  have hn := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (pos (c z))).ne'
  unfold coeff rawOmega
  rw [div_mul_cancel₀ _ hn, hc, basePoint_aff (x z,y z) he, hv]
  simp only [reduceCtorEq,if_false,abscissa,ordinate]
  split <;> rw [div_mul_eq_mul_div]

private theorem front_deriv {x y : ℂ → ℂ} {z : ℂ}
    (hx : AnalyticAt ℂ x z) (hy : AnalyticAt ℂ y z)
    (he : ∀ᶠ s in 𝓝 z, y s ^ 2 = P (x s)) :
    2 * y z * deriv y z = (5 * x z ^ 4 - 1) * deriv x z := by
  have hP : HasDerivAt P (5 * x z ^ 4 - 1) (x z) := by
    simpa [P] using ((hasDerivAt_pow 5 (x z)).sub (hasDerivAt_id' (x z)))
  have eq : (fun s => y s ^ 2) =ᶠ[𝓝 z] (P ∘ x) := he
  have id := (hy.differentiableAt.hasDerivAt.pow 2).unique
    ((hP.comp z hx.differentiableAt.hasDerivAt).congr_of_eventuallyEq eq)
  simpa using id

theorem Front.analytic {ρ : Point → ℝ} (pos : ∀ p, 0 < ρ p)
    {c : ℂ → Point} {v : ℂ → ℂ} {t : ℂ} (h : Front c v t) (i : Fin 2) :
    AnalyticAt ℂ (coeff ρ c v i) t := by
  obtain ⟨x,y,hx,hy,he⟩ := h
  by_cases hy0 : y t = 0
  · have hn : 5 * x t ^ 4 - 1 ≠ 0 :=
      (rawOmega_branch ρ i ⟨x t,y t,he.self_of_nhds.1⟩ hy0).2
    have hd : AnalyticAt ℂ (fun z => 5 * x z ^ 4 - 1) t :=
      (analyticAt_const.fun_mul (hx.pow 4)).fun_sub analyticAt_const
    refine AnalyticAt.congr
      (f := fun z => x z ^ i.val * 2 * deriv y z / (5 * x z ^ 4 - 1))
      ((((hx.pow i.val).fun_mul analyticAt_const).fun_mul hy.deriv).fun_div hd hn) ?_
    filter_upwards [hx.eventually_analyticAt, hy.eventually_analyticAt,
      eventually_eventually_nhds.mpr he, hd.continuousAt.eventually_ne hn] with z u w e f
    obtain ⟨heq,hc,hv⟩ := e.self_of_nhds
    rw [front_value pos i heq hc hv]
    split
    · rfl
    · next hz =>
      rw [div_eq_div_iff f hz]
      linear_combination (x z ^ i.val) * front_deriv u w (e.mono fun _ k => k.1)
  · refine AnalyticAt.congr (f := fun z => x z ^ i.val * deriv x z / y z)
      (((hx.pow i.val).fun_mul hx.deriv).fun_div hy hy0) ?_
    filter_upwards [he,hy.continuousAt.eventually_ne hy0] with z e hz
    rw [front_value pos i e.1 e.2.1 e.2.2,if_neg hz]

#print axioms Front.analytic
end
end Bolza.Geo.DiskCharts
