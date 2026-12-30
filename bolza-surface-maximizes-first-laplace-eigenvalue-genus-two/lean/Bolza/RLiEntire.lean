import RLiBranch
import Mathlib.Analysis.Complex.Liouville

/-! # Classification on all smooth monic quintics

Finite ramification permits an entire representative F of the numerator.
The reciprocal chart bounds its growth more precisely: u F(1/u) has a
finite limit at zero. Liouville's theorem applied to the divided
difference of F now gives linearity, without using any period pairing.
-/
namespace Bolza.Geo.Quintic.FirstKind
open Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 14000

variable {q : Quintic} {f : ℂ → ℂ} (h : q.FirstKind f)
include h

private theorem ordinary {x : ℂ} (n : q.f x ≠ 0) : AnalyticAt ℂ f x :=
  h.analytic_off (SheetPair.root_sq q.f x)
    (fun e => n (by rw [← SheetPair.root_sq q.f x,e]; simp))

private theorem extend_finite :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ x, q.f x ≠ 0 → F x = f x := by
  have limits (a : ℂ) : ∃ c, Tendsto f (𝓝[≠] a) (𝓝 c) := by
    by_cases z : q.f a = 0
    · apply branch_limit q.analytic_f z (q.simple a z)
      intro u v au av _ e
      obtain ⟨g,ag,eg⟩ := h.affine u v 0 au av (Eventually.of_forall e)
      exact ⟨g,ag,eg.mono fun _ es vn _ => es vn⟩
    · exact ⟨_,(h.ordinary z).continuousAt.continuousWithinAt⟩
  choose F lim using limits
  have off (x) (n : q.f x ≠ 0) : F x = f x :=
    tendsto_nhds_unique (lim x) (h.ordinary n).continuousAt.continuousWithinAt
  have D (x) (n : q.f x ≠ 0) : DifferentiableAt ℂ F x := by
    apply (h.ordinary n).differentiableAt.congr_of_eventuallyEq
    filter_upwards [(q.analytic_f x).continuousAt.eventually_ne n] with y hy
    exact off y hy
  refine ⟨F,?_,off⟩
  intro a
  by_cases z : q.f a = 0
  · have iso := simple_isolated (q.analytic_f a) z (q.simple a z)
    have c : ContinuousAt F a := continuousWithinAt_compl_self.mp
      ((lim a).congr' (iso.mono fun x nx => (off x nx).symm))
    exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (iso.mono D) c).differentiableAt
  · exact D a z

private theorem reciprocal_limit : ∃ d : ℂ,
    Tendsto (fun z : ℂ => f z⁻¹ * z) (𝓝[≠] 0) (𝓝 d) := by
  apply branch_limit q.analytic_rev (by simp [rev]) (by rw [q.rev_deriv]; exact one_ne_zero)
  intro u v au av zu e
  obtain ⟨g,ag,eg⟩ := h.infinity u v 0 au av (Eventually.of_forall e) zu
  refine ⟨fun s => -g s,ag.neg,?_⟩
  filter_upwards [eg,au.eventually_analyticAt] with s es ds
  intro vn un
  simp only [es vn un,one_div,(ds.differentiableAt.hasDerivAt.inv un).deriv]
  field_simp
  ring

theorem linear : ∃ c d : ℂ, ∀ x, q.f x ≠ 0 → f x = c + d*x := by
  obtain ⟨F,D,eq⟩ := h.extend_finite
  obtain ⟨d,L⟩ := h.reciprocal_limit
  have iso := simple_isolated (q.analytic_rev 0) (by simp [rev])
    (by rw [q.rev_deriv]; exact one_ne_zero)
  have lim : Tendsto (dslope F 0) (cocompact ℂ) (𝓝 d) := by
    rw [← Metric.cobounded_eq_cocompact]
    have j := L.comp tendsto_inv₀_cobounded'
    have k := j.sub ((tendsto_inv₀_cobounded (α:=ℂ)).const_mul (F 0))
    rw [mul_zero,sub_zero] at k
    apply k.congr'
    filter_upwards [tendsto_inv₀_cobounded'.eventually iso] with x hx
    change q.rev x⁻¹ ≠ 0 at hx
    rw [rev,inv_inv] at hx
    have z : x ≠ 0 := by intro e; simp [e] at hx
    have n : q.f x ≠ 0 := right_ne_zero_of_mul hx
    simp only [Function.comp_apply,inv_inv,dslope_of_ne F z,slope_def_field,eq x n,
      sub_zero,div_eq_mul_inv,sub_mul]
  have ds : Differentiable ℂ (dslope F 0) := differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope Filter.univ_mem).mpr D.differentiableOn)
  have k := ds.eq_const_of_tendsto_cocompact lim
  refine ⟨F 0,d,?_⟩
  intro x hx
  have e := sub_smul_dslope F 0 x
  rw [k,Function.const_apply,smul_eq_mul,sub_zero,eq x hx] at e
  linear_combination -e

#print axioms linear
end
end Bolza.Geo.Quintic.FirstKind
