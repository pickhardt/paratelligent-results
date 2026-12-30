import RPvFinite

/-! # Local primitives on compactified quintics

The reciprocal ordinate is a local parameter at the last branch point.
Thus the remaining period comparison for the two elementary forms can be
stated as an equality of numbers, using constructed local primitives.
-/
namespace Bolza.Geo.Natural
open Filter Topology MeasureTheory
open scoped ContDiff
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 14000

variable {q : Quintic} {f : ℂ → ℂ}

namespace PrimitiveChart

private def V (r : q.Curve) := yCoord r / q.xCoord r ^ 3

private theorem translate (u v : ℂ) (hv : v^2 = q.rev u) :
    V (q.inf (u,v)) = v ∧ q.xCoord (q.inf (u,v)) = 1 / u := by
  by_cases n : u = 0
  · subst u
    have v0 : v = 0 := by
      apply (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp
      simpa [Quintic.rev] using hv
    simp [V,v0,Quintic.inf,yCoord,Quintic.xCoord]
  have e : (v / u ^ 3) ^ 2 = q.f u⁻¹ := by
    rw [div_pow,hv,Quintic.rev,← pow_mul]
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ n)
  rw [Quintic.inf,if_neg n,q.aff_eq _ e]
  simp only [V,Quintic.xCoord,yCoord,one_div,and_true]
  field_simp

private theorem infinity (hf : q.FirstKind f) : Nonempty (Chart q f none) := by
  obtain ⟨U,hU,u0,eq,l⟩ := branch_inverse (q.analytic_rev 0)
    (by rw [q.rev_deriv];exact one_ne_zero) (by simp [Quintic.rev])
  obtain ⟨a,ha,ea⟩ := hf.infinity U id 0 hU analyticAt_id eq u0
  let X := fun z => 1 / U z
  have v0 : V (q := q) none = 0 := by simp [V,yCoord,Quintic.xCoord]
  refine ⟨⟨V,a,X,by rw [v0];exact ha,by simp,?_⟩⟩
  rintro γ t ⟨b,u,v,hu,hv,k⟩ e
  cases b with
  | false =>
    change ∀ᶠ s in 𝓝 t, v s ^ 2 = q.f (u s) ∧ γ s = q.aff (u s,v s) at k
    rw [k.self_of_nhds.2,q.aff_eq _ k.self_of_nhds.1] at e
    contradiction
  | true =>
    change ∀ᶠ s in 𝓝 t, v s ^ 2 = q.rev (u s) ∧ γ s = q.inf (u s,v s) at k
    have ut : u t = 0 := by
      by_contra n
      have z := (translate _ _ k.self_of_nhds.1).2
      rw [← k.self_of_nhds.2,e] at z
      exact (one_div_ne_zero n) z.symm
    have same : V ∘ γ =ᶠ[𝓝 t] v := by
      filter_upwards [k] with s ks
      rw [Function.comp_apply,ks.2]
      exact (translate _ _ ks.1).1
    have vt : v t = 0 := by rw [← same.eq_of_nhds,Function.comp_apply,e,v0]
    have sub : ∀ᶠ s in 𝓝 t, U (v s) = u s := by
      have lx : ∀ᶠ z in 𝓝 (u t), ∀ y : ℂ, y^2 = q.rev z → U y = z := by rw [ut];exact l
      filter_upwards [k,hu.continuousAt.eventually lx] with s ks ls using ls _ ks.1
    have sameX : q.xCoord ∘ γ =ᶠ[𝓝 t] X ∘ V ∘ γ := by
      filter_upwards [k,sub,same] with s ks us vs
      rw [Function.comp_apply,ks.2,(translate _ _ ks.1).2,Function.comp_apply,vs]
      exact congrArg (fun x : ℂ => 1 / x) us.symm
    have az := hv.continuousAt.eventually (show ∀ᶠ z in 𝓝 (v t), AnalyticAt ℂ U z by
      rw [vt]; exact hU.eventually_analyticAt)
    have da : ∀ᶠ z in 𝓝 (v t), z ≠ 0 → U z ≠ 0 →
        a z = f (1 / U z) * deriv X z / (z / U z ^ 3) := by rw [vt]; exact ea
    refine ⟨hv.congr_of_eventuallyEq same,?_⟩
    filter_upwards [k,sub,same,sameX.eventuallyEq_nhds,az,hv.continuousAt.eventually da]
      with s ks us vs xs an ds n
    have un : u s ≠ 0 := by
      intro z
      exact n (by simp [ks.2,Quintic.inf,z])
    have vn : v s ≠ 0 := by
      intro z
      rw [z,u0] at us
      exact un us.symm
    have e : (v s / u s ^ 3) ^ 2 = q.f (u s)⁻¹ := by
      rw [div_pow,ks.1,Quintic.rev,← pow_mul]
      exact mul_div_cancel_left₀ _ (pow_ne_zero _ un)
    refine ⟨⟨((u s)⁻¹,v s / u s ^ 3),e⟩,?_,div_ne_zero vn (pow_ne_zero 3 un),xs,?_,?_⟩
    · rw [ks.2,Quintic.inf,if_neg un,q.aff_eq _ e]
    · change V (γ s) = v s at vs
      rw [vs]
      exact analyticAt_const.fun_div an (us ▸ un)
    · change V (γ s) = v s at vs
      rw [vs,ds vn (by rw [us]; exact un),us,one_div]

theorem exists_chart (hf : q.FirstKind f) (p : q.Curve) : Nonempty (Chart q f p) := by
  cases p with
  | none => exact infinity hf
  | some z => exact finite_chart hf z

end PrimitiveChart

def localPotentials (hf : q.FirstKind f) : Potentials q f :=
  (PrimitiveChart.potentials (PrimitiveChart.exists_chart hf)).some

def monicIntegral (q : Quintic) (j : Fin 2) (γ : ℝ → q.Curve) : ℂ :=
  ∫ t in Set.Ioc (0:ℝ) 1, deriv ((localPotentials (monic_first q j)).F (γ t) ∘ γ) t

def MonicComparison (h : IntegralHomology) (paths : ∀ q : Quintic, Paths q) : Prop :=
  ∀ (q : Quintic) (j : Fin 2) (γ : ℝ → q.Curve), Arc γ → γ 1 = γ 0 →
    monicIntegral q j γ =
      ∑ i, (h.read q (fun t => γ t) i : ℂ) * (paths q).period (fun z => z^j.val) i

theorem MonicComparison.primitives {h : IntegralHomology} {paths : ∀ q : Quintic, Paths q}
    (m : MonicComparison h paths) : MonicPrimitives h paths :=
  fun q j => ⟨localPotentials (monic_first q j),m q j⟩

#print axioms localPotentials
#print axioms MonicComparison.primitives
end
end Bolza.Geo.Natural
