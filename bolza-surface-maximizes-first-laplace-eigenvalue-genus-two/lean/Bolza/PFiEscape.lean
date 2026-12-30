import PFinite

/-! # Exactness at infinity

An analytic germ through the point at infinity is represented in the
reciprocal chart. Its affine abscissae at ordinary points eventually
leave every bounded set. Hence a differential cut off there admits the
constant zero primitive, including along germs ramified at the pole.
-/
namespace Bolza.Geo.Pole
open PeriodSym.Curve GeoProducts Filter Topology Quintic
open scoped ContDiff
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9500

theorem escape (R : ℝ) (g : CurveGerm) (h : g.point g.t = none) :
    ∀ᶠ t in 𝓝 g.t, P (abscissa (g.point t)) ≠ 0 → R < ‖abscissa (g.point t)‖ := by
  have eq := g.equation.self_of_nhds
  have k : g.reciprocal = true := by
    cases e : g.reciprocal with
    | true => rfl
    | false =>
      rw [e] at eq
      rw [CurveGerm.point,e,if_neg Bool.false_ne_true,basePoint_aff _ eq] at h
      contradiction
  have zero : g.x g.t = 0 := by
    by_contra hn
    rw [k] at eq
    change g.y g.t ^ 2 = base.rev (g.x g.t) at eq
    have a : (g.y g.t / (g.x g.t)^3)^2 = base.f (g.x g.t)⁻¹ := by
      rw [div_pow,eq,rev,← pow_mul]
      exact mul_div_cancel_left₀ _ (pow_ne_zero _ hn)
    rw [CurveGerm.point,k,if_pos rfl,Quintic.inf,if_neg hn,basePoint_aff _ a] at h
    contradiction
  have small : ∀ᶠ t in 𝓝 g.t, R * ‖g.x t‖ < 1 :=
    (continuousAt_const.mul g.analytic_x.continuousAt.norm).eventually
      (gt_mem_nhds (by simp [zero]))
  filter_upwards [small,Natural.regular_germ g] with t ht reg
  intro hp
  have hn : g.x t ≠ 0 := by
    intro he
    exact hp (by simp [CurveGerm.point,k,Quintic.inf,he,basePoint_none,abscissa,P])
  rw [(reg hp).2.1,CurveGerm.abscissa,if_pos k,norm_inv,← one_div]
  exact (lt_div_iff₀ (norm_pos_iff.mpr hn)).mpr ht

theorem infty_exact (α : TangentForm) (R : ℝ)
    (vanish : ∀ r : Point, P (abscissa r) ≠ 0 → R < ‖abscissa r‖ → ∀ v, α r v = 0)
    (g : CurveGerm) (h : g.point g.t = none) :
    ∃ F : ℂ → ℂ, ContDiffAt ℝ ∞ F g.t ∧
      ∀ᶠ t in 𝓝 g.t, P (abscissa (g.point t)) ≠ 0 → ∀ v : ℂ,
        α (g.point t) (deriv g.abscissa t * v) = fderiv ℝ F t v := by
  refine ⟨fun _ => 0,contDiffAt_const,?_⟩
  filter_upwards [escape R g h] with t ht
  intro hp v
  rw [vanish _ hp (ht hp)]
  simp

#print axioms escape
#print axioms infty_exact
end
end Bolza.Geo.Pole
