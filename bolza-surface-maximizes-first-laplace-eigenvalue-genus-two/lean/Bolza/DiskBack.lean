import DiskCharts

/-! At infinity the regular parameter is w = y/x³. Differentiating
w² = u − u⁵ makes the reciprocal pullback regular on a neighborhood
of u = 0. We check that its value at zero uses the same frame as the
coefficient in the definition of rawOmega. -/
namespace Bolza.Geo.DiskCharts
open PeriodSym.Curve GeoProducts Quintic Filter Topology
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000

private theorem back_regular {ρ : Point → ℝ} (pos : ∀ p, 0 < ρ p)
    (u : ℂ → ℂ) (w z : ℂ) (i : Fin 2) (hd : DifferentiableAt ℂ u z)
    (hu : u z ≠ 0) (hw : w ≠ 0) (he : w ^ 2 = base.rev (u z)) :
    let p := basePoint (base.inf (u z,w))
    rawOmega ρ i p * (Real.sqrt (ρ p) : ℂ) * deriv (fun s => (u s)⁻¹) z =
      -(u z ^ (1-i.val) * deriv u z / w) := by
  have h : (w / u z ^ 3) ^ 2 = P (u z)⁻¹ := by
    rw [div_pow,he,rev,← pow_mul]
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ hu)
  have hy := div_ne_zero hw (pow_ne_zero 3 hu)
  have hp : P (u z)⁻¹ ≠ 0 := h ▸ pow_ne_zero _ hy
  let p := basePoint (base.inf (u z,w))
  have eq : abscissa p = (u z)⁻¹ ∧ ordinate p = w / u z ^ 3 := by
    unfold p
    rw [Quintic.inf,if_neg hu,basePoint_aff ((u z)⁻¹,w / u z ^ 3) h]
    exact ⟨rfl,rfl⟩
  have ne := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (pos p)).ne'
  dsimp only
  rw [rawOmega_regular ρ i p (by rwa [eq.1]),div_mul_cancel₀ _ ne,eq.1,eq.2,
    div_mul_eq_mul_div]
  exact PC.Parameters.reciprocal_form i.val i.isLt u w z hd hu hw

private theorem back_differential {u w : ℂ → ℂ} {z : ℂ}
    (du : DifferentiableAt ℂ u z) (dw : DifferentiableAt ℂ w z)
    (he : ∀ᶠ s in 𝓝 z, w s ^ 2 = base.rev (u s)) :
    2 * w z * deriv w z = (1 - 5 * u z ^ 4) * deriv u z := by
  have eq : (fun s => w s ^ 2) =ᶠ[𝓝 z] (fun s => u s - u s ^ 5) := by
    filter_upwards [he] with s hs
    rw [hs,base_rev,P,neg_sub]
  have h := (dw.hasDerivAt.pow 2).unique
    ((du.hasDerivAt.sub (du.hasDerivAt.pow 5)).congr_of_eventuallyEq eq)
  norm_num at h
  linear_combination h

theorem Back.analytic {ρ : Point → ℝ} (pos : ∀ p, 0 < ρ p)
    {c : ℂ → Point} {v : ℂ → ℂ} {t : ℂ} (h : Back c v t) (i : Fin 2) :
    AnalyticAt ℂ (coeff ρ c v i) t := by
  obtain ⟨u,w,hu,hw,h0,hchart⟩ := h
  have he : ∀ᶠ z in 𝓝 t, w z ^ 2 = base.rev (u z) := hchart.mono (fun _ a => a.1)
  have A : AnalyticAt ℂ (fun z => 1 - 5 * u z ^ 4) t :=
    analyticAt_const.fun_sub (analyticAt_const.fun_mul (hu.pow 4))
  have B : AnalyticAt ℂ (fun z => 1 - u z ^ 4) t :=
    analyticAt_const.fun_sub (hu.pow 4)
  have a : 1 - 5 * u t ^ 4 ≠ 0 := by simp [h0]
  have b : 1 - u t ^ 4 ≠ 0 := by simp [h0]
  have H : AnalyticAt ℂ (fun z => -(u z ^ (1-i.val) * (2 * deriv w z) /
      (1 - 5 * u z ^ 4))) t :=
    (((hu.pow _).fun_mul (analyticAt_const.fun_mul hw.deriv)).fun_div A a).fun_neg
  apply H.congr
  filter_upwards [hchart,hu.eventually_analyticAt,hw.eventually_analyticAt,
    eventually_eventually_nhds.mpr he,A.continuousAt.eventually_ne a,
    B.continuousAt.eventually_ne b] with z hc U W E ha hb
  obtain ⟨eq,hc,hv⟩ := hc
  unfold coeff
  rw [hc,hv]
  by_cases hz : u z = 0
  · rw [if_pos hz,Quintic.inf,if_pos hz,basePoint_none]
    have hn := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (pos none)).ne'
    fin_cases i
    · simp [hz,(rawOmega_infinity ρ).1]
    · erw [(rawOmega_infinity ρ).2,div_mul_cancel₀ _ hn]
      simp [hz]
  have hn : w z ≠ 0 := by
    have ee : w z ^ 2 = u z * (1 - u z ^ 4) := by rw [eq,base_rev,P]; ring
    exact fun e => mul_ne_zero hz hb (by rw [← ee,e]; norm_num)
  rw [if_neg hz,back_regular pos u (w z) z i U.differentiableAt hz hn eq]
  have d := back_differential U.differentiableAt W.differentiableAt E
  apply congrArg Neg.neg
  rw [div_eq_div_iff ha hn]
  linear_combination u z ^ (1-i.val) * d

#print axioms Back.analytic
end
end Bolza.Geo.DiskCharts
