import IChartUnivalent

/-! # Straightening the projection at a simple branch point

Write the defining equation as v² = (u − a)h(u)² where h is an analytic
unit. The coordinate v/h(u) is one-to-one near the center because its
value determines both u and v. Inverting that coordinate gives the
parameter in which u = a + t².
-/
namespace Bolza.Crossing.Parameter
open Filter Topology Metric Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

theorem square_root {f : ℂ → ℂ} {a : ℂ} (h : AnalyticAt ℂ f a) (n : f a ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ g a ≠ 0 ∧ ∀ᶠ u in 𝓝 a, g u ^ 2 = f u := by
  let b := f a ^ (1/2:ℂ)
  have b2 : b^2 = f a := by
    unfold b
    rw [← Complex.cpow_nat_mul,show ((2:ℕ):ℂ)*(1/2:ℂ) = 1 by norm_num,Complex.cpow_one]
  have nb : b ≠ 0 := by intro e; apply n; rw [← b2,e]; norm_num
  let F := fun z : ℂ => z^2
  have A : AnalyticAt ℂ F b := analyticAt_id.pow 2
  have d : deriv F b ≠ 0 := by
    unfold F
    rw [(hasDerivAt_pow 2 b).deriv]
    simpa using (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) nb)
  have c : HasStrictDerivAt F (deriv F b) b := A.hasStrictFDerivAt.hasStrictDerivAt
  have e := c.hasStrictFDerivAt_equiv d
  let g := (e.toPartialHomeomorph F).symm
  have ag : AnalyticAt ℂ g (F b) :=
    (e.toPartialHomeomorph F).analyticAt_symm' e.mem_toPartialHomeomorph_source
      A e.hasFDerivAt.fderiv
  have gb : g (F b) = b := e.localInverse_apply_image
  have right : ∀ᶠ z in 𝓝 (F b), F (g z) = z := e.eventually_right_inverse
  have fv : F b = f a := b2
  rw [fv] at ag gb right
  exact ⟨g ∘ f,ag.comp h,gb.trans_ne nb,h.continuousAt.eventually right⟩

theorem linear_factor {P : ℂ → ℂ} {a : ℂ} (h : AnalyticAt ℂ P a) (r : P a = 0)
    (d : deriv P a ≠ 0) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H a ∧ H a ≠ 0 ∧
      ∀ᶠ z in 𝓝 a, P z = (z-a) * (H z)^2 := by
  have hs : AnalyticAt ℂ (dslope P a) a := by
    obtain ⟨p,hp⟩ := h
    exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩
  obtain ⟨H,u,v,s⟩ := square_root hs (by rwa [dslope_same])
  refine ⟨H,u,v,?_⟩
  filter_upwards [s] with z k
  rw [k,← smul_eq_mul,sub_smul_dslope,r,sub_zero]

variable {Y : Type} {p : ℂ → Y} {L : ℂ × ℂ → Y}
    {u v P : ℂ → ℂ} {S : Set ℂ}

theorem branch (h : S ∈ 𝓝 (0:ℂ)) (inj : InjOn p S) (hu : AnalyticAt ℂ u 0)
    (hv : AnalyticAt ℂ v 0) (e : ∀ᶠ w in 𝓝 (0:ℂ), v w ^ 2 = P (u w))
    (m : ∀ᶠ w in 𝓝 (0:ℂ), p w = L (u w,v w))
    {a : ℂ} (ua : u 0 = a) (A : AnalyticAt ℂ P a) (r : P a = 0)
    (d : deriv P a ≠ 0) :
    ∃ Z y : ℂ → ℂ, AnalyticAt ℂ Z 0 ∧ Z 0 = 0 ∧ deriv Z 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝 (0:ℂ), ContinuousAt y t ∧ (t ≠ 0 → y t ≠ 0) ∧
        y t ^ 2 = P (a + t^2) ∧ p (Z t) = L (a + t^2,y t) := by
  obtain ⟨H,b,n,s⟩ := linear_factor A r d
  have t : Tendsto u (𝓝 0) (𝓝 a) := ua ▸ hu.continuousAt.tendsto
  let T := fun w => v w / H (u w)
  have N : H (u 0) ≠ 0 := by rwa [ua]
  have an : AnalyticAt ℂ T 0 := hv.fun_div ((show AnalyticAt ℂ H (u 0) by rwa [ua]).comp hu) N
  have v0 : v 0 = 0 := by
    have z := e.self_of_nhds
    rw [ua,r] at z
    exact pow_eq_zero z
  have z0 : T 0 = 0 := by simp [T,v0]
  have R : ∀ᶠ w in 𝓝 (0:ℂ), u w = a + T w^2 ∧ v w = T w * H (u w) ∧ H (u w) ≠ 0 := by
    filter_upwards [e,t.eventually s,t.eventually (b.continuousAt.eventually_ne n)] with w k j l
    refine ⟨?_,(div_mul_cancel₀ _ l).symm,l⟩
    rw [show T w = v w / H (u w) from rfl,div_pow,k,j,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 l),add_sub_cancel]
  let U := {w | w ∈ S ∧ (u w = a + T w^2 ∧ v w = T w * H (u w) ∧ H (u w) ≠ 0) ∧
    p w = L (u w,v w)}
  have mem : U ∈ 𝓝 (0:ℂ) := inter_mem h (inter_mem R m)
  have one : InjOn T U := by
    rintro w ⟨k,⟨i,j,_⟩,l⟩ W ⟨K,⟨I,J,_⟩,L'⟩ eq
    have ueq := i.trans ((congrArg (fun t : ℂ => a + t^2) eq).trans I.symm)
    have veq : v w = v W := by rw [j,J,eq,ueq]
    apply inj k K
    rw [l,L',ueq,veq]
  obtain ⟨Z,hol,z,nz,left⟩ := inverse an mem one
  rw [z0] at hol z nz left
  have tend : Tendsto Z (𝓝 0) (𝓝 0) := by simpa only [z] using hol.continuousAt.tendsto
  refine ⟨Z,v ∘ Z,hol,z,nz,?_⟩
  filter_upwards [left,tend.eventually R,tend.eventually m,tend.eventually e,
    ((show AnalyticAt ℂ v (Z 0) by rwa [z]).comp hol).eventually_analyticAt] with t k j l q V
  have ueq : u (Z t) = a + t^2 := by rw [j.1,k]
  refine ⟨V.continuousAt,?_,q.trans (congrArg P ueq),?_⟩
  · intro nt
    change v (Z t) ≠ 0
    rw [j.2.1,k]
    exact mul_ne_zero nt j.2.2
  · rw [l,ueq]
    rfl

#print axioms branch
end
end Bolza.Crossing.Parameter
