import RealConformal

/-! In a regular part of either chart every analytic path on the
source locally agrees with the chosen square-root branch. -/
namespace Bolza.Geo.Natural
open MeasureTheory PeriodSym.Curve GeoProducts PC PeriodHodge Filter Topology Quintic
noncomputable section
set_option maxHeartbeats 1300000

private theorem lift_chart (γ : ℂ → Point) (x y : ℂ → ℂ) (s : ℂ)
    (hx : AnalyticAt ℂ x s) (hy : AnalyticAt ℂ y s)
    (e : ∀ᶠ t in 𝓝 s, y t ^ 2 = base.f (x t) ∧ γ t = basePoint (base.aff (x t,y t)))
    (hp : P (abscissa (γ s)) ≠ 0) :
    abscissa (γ s) = x s ∧ γ =ᶠ[𝓝 s] LocalX.chart (γ s) ∘ x := by
  obtain ⟨eq,c⟩ := e.self_of_nhds
  have a : abscissa (γ s) = x s := by rw [c,basePoint_aff _ eq]; rfl
  have b : ordinate (γ s) = y s := by rw [c,basePoint_aff _ eq]; rfl
  have h := LocalX.root_center _ hp
  rw [a,b] at h
  have hn : y s ≠ 0 := by
    intro k
    rw [a] at hp
    exact hp (show base.f (x s) = 0 by rw [←eq,k]; norm_num)
  have hq : y s + LocalX.root (γ s) (x s) ≠ 0 := by
    rw [h,← two_mul]
    exact mul_ne_zero two_ne_zero hn
  have hc : ContinuousAt (LocalX.root (γ s)) (x s) := by
    rw [← a]
    exact (LocalX.analytic _ hp).continuousAt
  refine ⟨a,?_⟩
  filter_upwards [e,(hy.continuousAt.add (hc.comp hx.continuousAt)).eventually_ne hq] with t ht nz
  have q : y t ^ 2 = LocalX.root (γ s) (x t) ^ 2 :=
    ht.1.trans (LocalX.equation _ hp _).symm
  have r := sub_eq_zero.mp ((mul_eq_zero.mp (show (y t + LocalX.root (γ s) (x t)) *
      (y t - LocalX.root (γ s) (x t)) = 0 by rw [← sq_sub_sq,q,sub_self])).resolve_left nz)
  rw [ht.2,r]
  rfl

theorem regular_germ (g : CurveGerm) :
    ∀ᶠ s in 𝓝 g.t, P (abscissa (g.point s)) ≠ 0 →
      AnalyticAt ℂ g.abscissa s ∧ abscissa (g.point s) = g.abscissa s ∧
        g.point =ᶠ[𝓝 s] LocalX.chart (g.point s) ∘ g.abscissa := by
  filter_upwards [g.analytic_x.eventually_analyticAt,g.analytic_y.eventually_analyticAt,
    eventually_eventually_nhds.mpr g.equation] with s hx hy he
  intro hp
  cases k : g.reciprocal with
  | false =>
    rw [show g.abscissa = g.x by simp [CurveGerm.abscissa,k]]
    refine ⟨hx,lift_chart _ _ g.y _ hx hy ?_ hp⟩
    filter_upwards [he] with t h
    simp [CurveGerm.point,k] at h ⊢
    exact h
  | true =>
    have hn : g.x s ≠ 0 := by
      intro en
      rw [CurveGerm.point,k] at hp
      have z : base.inf (g.x s,g.y s) = none := by rw [Quintic.inf, if_pos en]
      simp only [if_true,z,basePoint_none] at hp
      exact hp (by simp [abscissa,PeriodSym.Curve.P])
    rw [show g.abscissa = (fun t => (g.x t)⁻¹) by simp [CurveGerm.abscissa,k]]
    have hi : AnalyticAt ℂ (fun t => (g.x t)⁻¹) s := hx.inv hn
    have hj : AnalyticAt ℂ (fun t => g.y t / (g.x t)^3) s :=
      hy.fun_div (hx.pow 3) (pow_ne_zero _ hn)
    refine ⟨hi,lift_chart _ _ _ _ hi hj ?_ hp⟩
    filter_upwards [he,hx.continuousAt.eventually_ne hn] with t h nz
    rw [k] at h
    change g.y t ^ 2 = base.rev (g.x t) at h
    constructor
    · rw [div_pow,h,rev,← pow_mul]
      exact mul_div_cancel_left₀ _ (pow_ne_zero _ nz)
    · simp [CurveGerm.point,k,Quintic.inf,nz]

#print axioms regular_germ
end
end Bolza.Geo.Natural
