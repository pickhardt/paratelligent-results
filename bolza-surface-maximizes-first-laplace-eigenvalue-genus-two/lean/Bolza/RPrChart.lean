import IAllPeriods
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! # Locally differentiable choices of primitive

A smooth germ need only be differentiable in a neighborhood, whereas
the primitive at a varying point is originally controlled on smooth
germs there. Locally factor the germ through an analytic chart, using
the ordinate at ramification points and the abscissa elsewhere.
-/
namespace Bolza.Geo.Natural
open Filter Topology
open scoped ContDiff
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 13000

private theorem inverse {f : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ f z)
    (d : deriv f z ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (f z) ∧
      (∀ᶠ s in 𝓝 z, g (f s) = s) ∧ ∀ᶠ a in 𝓝 (f z), f (g a) = a := by
  have k : HasStrictDerivAt f (deriv f z) z := h.hasStrictFDerivAt.hasStrictDerivAt
  have e := k.hasStrictFDerivAt_equiv d
  refine ⟨_,?_,e.eventually_left_inverse,e.eventually_right_inverse⟩
  exact (e.toPartialHomeomorph f).analyticAt_symm' e.mem_toPartialHomeomorph_source
    h e.hasFDerivAt.fderiv

variable {q : Quintic} {γ : ℂ → q.Curve} {t : ℂ}

private def Factored (γ : ℂ → q.Curve) (t : ℂ) : Prop :=
  ∃ (φ : ℂ → q.Curve) (x : ℂ → ℂ), ContDiffAt ℝ ∞ x t ∧
    (∀ᶠ a in 𝓝 (x t), Param φ a) ∧ γ =ᶠ[𝓝 t] φ ∘ x

private theorem chart {u v P : ℂ → ℂ} {j : ℂ × ℂ → q.Curve}
    (hj : ∀ (x y : ℂ → ℂ) (s : ℂ), AnalyticAt ℂ x s → AnalyticAt ℂ y s →
      (∀ᶠ r in 𝓝 s, y r ^ 2 = P (x r)) → Param (fun r => j (x r,y r)) s)
    (hu : ContDiffAt ℝ ∞ u t) (hv : ContDiffAt ℝ ∞ v t)
    (h : ∀ᶠ s in 𝓝 t, v s ^ 2 = P (u s) ∧ γ s = j (u s,v s))
    (a : AnalyticAt ℂ P (u t)) (d : P (u t) = 0 → deriv P (u t) ≠ 0) :
    Factored γ t := by
  have e := h.self_of_nhds.1
  by_cases n : v t = 0
  · obtain ⟨g,hg,l,r⟩ := inverse a (d (by rw [← e,n]; norm_num))
    let w := fun s : ℂ => s^2
    have ew : w (v t) = P (u t) := e
    rw [← ew] at hg r
    have hw : AnalyticAt ℂ w (v t) := analyticAt_id.pow 2
    have eq : ∀ᶠ z in 𝓝 (v t), z^2 = P (g (w z)) := (hw.continuousAt.eventually r).mono
      fun _ hh => hh.symm
    refine ⟨fun z => j (g (w z),z),v,hv,?_,?_⟩
    · filter_upwards [(hg.comp hw).eventually_analyticAt,eq.eventually_nhds] with z az ez
      exact hj (g ∘ w) id z az analyticAt_id ez
    · filter_upwards [h,hu.continuousAt.eventually l] with z hz lz
      change γ z = j (g (v z ^ 2),v z)
      rw [hz.1,lz,hz.2]
  · let w := fun s : ℂ => s^2
    have hw : AnalyticAt ℂ w (v t) := analyticAt_id.pow 2
    have d' : deriv w (v t) ≠ 0 := by
      rw [show deriv w (v t) = _ from (hasDerivAt_pow 2 (v t)).deriv]
      simpa using mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) n
    obtain ⟨g,hg,l,r⟩ := inverse hw d'
    have ew : w (v t) = P (u t) := e
    rw [ew] at hg r
    have eq : ∀ᶠ z in 𝓝 (u t), g (P z) ^ 2 = P z := a.continuousAt.eventually r
    refine ⟨fun z => j (z,g (P z)),u,hu,?_,?_⟩
    · filter_upwards [(hg.comp a).eventually_analyticAt,eq.eventually_nhds] with z az ez
      exact hj id (g ∘ P) z analyticAt_id az ez
    · filter_upwards [h,hv.continuousAt.eventually l] with z hz lz
      change γ z = j (u z,g (P (u z)))
      change g (v z ^ 2) = v z at lz
      rw [← hz.1,lz,hz.2]

private theorem front {u v : ℂ → ℂ}
    (hu : ContDiffAt ℝ ∞ u t) (hv : ContDiffAt ℝ ∞ v t)
    (h : ∀ᶠ s in 𝓝 t, v s ^ 2 = q.f (u s) ∧ γ s = q.aff (u s,v s)) :
    Factored γ t := by
  refine chart ?_ hu hv h (q.analytic_f _) (q.simple _)
  intro x y s ax ay e
  exact ⟨false,x,y,ax.contDiffAt.restrict_scalars ℝ,ay.contDiffAt.restrict_scalars ℝ,
    e.mono (fun _ hs => ⟨hs,rfl⟩)⟩

private theorem factor (p : Param γ t) : Factored γ t := by
  obtain ⟨r,u,v,a,b,h⟩ := p
  cases r with
  | false => exact front a b h
  | true =>
    change ∀ᶠ s in 𝓝 t, v s ^ 2 = q.rev (u s) ∧ γ s = q.inf (u s,v s) at h
    by_cases hz : u t = 0
    · refine chart ?_ a b h (q.analytic_rev _) (fun _ => by rw [hz,q.rev_deriv]; exact one_ne_zero)
      intro x y s ax ay e
      exact ⟨true,x,y,ax.contDiffAt.restrict_scalars ℝ,ay.contDiffAt.restrict_scalars ℝ,
        e.mono (fun _ hs => ⟨hs,rfl⟩)⟩
    · have r : ContDiffAt ℝ ∞ (fun z => v z / u z ^ 3) t := by
        simp only [div_eq_mul_inv]
        exact b.mul ((a.pow 3).inv (pow_ne_zero 3 hz))
      refine front (a.inv hz) r ?_
      filter_upwards [h,a.continuousAt.eventually_ne hz] with s hs ns
      change (v s / u s ^ 3) ^ 2 = q.f (u s)⁻¹ ∧ γ s = q.aff ((u s)⁻¹,v s / u s ^ 3)
      constructor
      · rw [div_pow,hs.1,Quintic.rev,← pow_mul]
        exact mul_div_cancel_left₀ _ (pow_ne_zero _ ns)
      rw [hs.2]
      simp [Quintic.inf,ns]

theorem Potentials.near_diff {g : ℂ → ℂ} (A : Potentials q g) (p : Param γ t) :
    ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (A.F (γ s) ∘ γ) s := by
  obtain ⟨φ,x,hx,u,e⟩ := factor p
  have hx' : ContDiffAt ℝ 1 x t := hx.of_le (by simp)
  filter_upwards [e.eventuallyEq_nhds,hx.continuousAt.eventually u,
    hx'.eventually (by simp)] with s hs ps ds
  have d := ((A.smooth φ (x s) ps).differentiableAt (by simp)).comp s
    (ds.differentiableAt le_rfl)
  rw [hs.eq_of_nhds]
  exact d.congr_of_eventuallyEq (hs.fun_comp _)

#print axioms Potentials.near_diff
end
end Bolza.Geo.Natural
