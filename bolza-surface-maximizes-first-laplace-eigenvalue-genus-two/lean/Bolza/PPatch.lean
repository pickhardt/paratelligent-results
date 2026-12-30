import RealResidues
import RealDerivativeChart

/-! # A punctured neighborhood of infinity

A statement near (0,0) on v² = u − u⁵ holds on both affine sheets for
large enough |x|. This gives a uniform domain for a local primitive, even
when the parameter at infinity is supplied only as a pair of germs. -/
namespace Bolza.Geo.Pole
open PC.Bilinear PeriodSym.Curve GeoProducts Filter Topology Metric InfinityChart
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3300000
set_option maxRecDepth 12000

def back (x y : ℂ) : ℂ × ℂ := (x⁻¹,y/x^3)

theorem back_equation {x y : ℂ} (hx : x ≠ 0) (hy : y^2 = P x) :
    (back x y).2^2 = (back x y).1 - (back x y).1^5 := by
  simp only [back,div_pow,hy,P]
  field_simp
  ring_nf
  simp

private theorem uniform {G : ℂ × ℂ → Prop} (hG : ∀ᶠ q in 𝓝 (0:ℂ × ℂ), G q) :
    ∃ A : ℝ, 0 < A ∧ ∀ x y : ℂ, A < ‖x‖ → y^2 = P x → G (back x y) := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hG
  have small : ∀ᶠ u in 𝓝 (0:ℂ), ‖u‖ < r ∧ ‖u-u^5‖ < r^2 := by
    have c : Continuous (fun u : ℂ => ‖u-u^5‖) := by fun_prop
    exact (continuous_norm.continuousAt.eventually (gt_mem_nhds (by simpa using hr))).and
      (c.continuousAt.eventually (gt_mem_nhds (by simpa using pow_pos hr 2)))
  obtain ⟨s,hs,sub⟩ := Metric.mem_nhds_iff.mp small
  refine ⟨s⁻¹,inv_pos.mpr hs,?_⟩
  intro x y hx hy
  have px := (inv_pos.mpr hs).trans hx
  have nx : x ≠ 0 := norm_pos_iff.mp px
  have k : x⁻¹ ∈ ball (0:ℂ) s := by
    rw [mem_ball,dist_zero_right,norm_inv]
    exact (inv_lt_comm₀ px hs).mpr hx
  obtain ⟨a,b⟩ := sub k
  have e := back_equation nx hy
  have j : ‖(back x y).2‖^2 < r^2 := by rw [← norm_pow,e]; exact b
  apply h
  rw [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff]
  exact ⟨a,by nlinarith [norm_nonneg (back x y).2]⟩

variable {p : ℂ → ℂ × ℂ} {q : ℂ × ℂ → ℂ} {F : ℂ → ℂ} {f : Diff}

/-- All identities needed to differentiate along the regular sheet. -/
structure Patch (p : ℂ → ℂ × ℂ) (q : ℂ × ℂ → ℂ) (F : ℂ → ℂ) (f : Diff)
    (z : ℂ × ℂ) : Prop where
  inverse : p (q z) = z
  parameter : AnalyticAt ℂ q z
  point : AnalyticAt ℂ p (q z)
  primitive : AnalyticAt ℂ F (q z)
  derivative : HasDerivAt F (differential p f (q z)) (q z)

theorem large_patch (h : LocalParameter p q)
    (prim : ∀ᶠ t in 𝓝[≠] (0:ℂ), AnalyticAt ℂ F t ∧ HasDerivAt F (differential p f t) t) :
    ∃ A : ℝ, 0 < A ∧ ∀ x y : ℂ, A < ‖x‖ → y^2 = P x → Patch p q F f (back x y) := by
  have q0 : q 0 = 0 := by
    have l := h.left.self_of_nhds
    rwa [h.center] at l
  have t : Tendsto q (𝓝 0) (𝓝 0) := by
    have e : ContinuousAt q 0 := h.inverse.continuousAt
    simpa only [ContinuousAt,q0] using e
  have r : ∀ᶠ z in 𝓝 (0:ℂ × ℂ),
      z.1 ≠ 0 → z.2^2 = z.1-z.1^5 → Patch p q F f z := by
    filter_upwards [h.right,h.inverse.eventually_analyticAt,t.eventually h.analytic.eventually_analyticAt,
      t.eventually (eventually_nhdsWithin_iff.mp prim)] with z hr a b u
    intro nz hz
    have e := hr hz
    have v : q z ≠ 0 := by
      intro eq
      rw [eq,h.center] at e
      exact nz (congrArg Prod.fst e.symm)
    obtain ⟨af,df⟩ := u v
    exact ⟨e,a,b,af,df⟩
  obtain ⟨A,ha,k⟩ := uniform r
  refine ⟨A,ha,fun x y hx hy => ?_⟩
  have nx := norm_pos_iff.mp (ha.trans hx)
  exact k x y hx hy (inv_ne_zero nx) (back_equation nx hy)

#print axioms large_patch
end
end Bolza.Geo.Pole
