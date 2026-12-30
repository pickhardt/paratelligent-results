import RPrChart

/-! # Integrals of potential derivatives along parametrized arcs

The derivative with a varying center agrees locally with the derivative
of a fixed potential. The chain rule and continuity of the velocity
then give continuity of the integrand on the closed interval.
-/
namespace Bolza.Geo.Natural.Potentials
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2700000
set_option maxRecDepth 12000

variable {q : Quintic} {g : ℂ → ℂ} (A : Potentials q g) {γ : ℝ → q.Curve}

def onArc (γ : ℝ → q.Curve) (t : ℝ) := deriv (A.F (γ t) ∘ γ) t

theorem along_diff (h : Arc γ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    DifferentiableAt ℝ (A.F (γ t) ∘ γ) t := by
  obtain ⟨φ,x,hφ,dx,_,e⟩ := h t ht
  rw [e.eq_of_nhds]
  have d := (A.smooth φ (x t) hφ).differentiableAt (by simp)
  exact (d.comp t (dx t ht)).congr_of_eventuallyEq (e.fun_comp _)

theorem onArc_continuous (h : Arc γ) : ContinuousOn (A.onArc γ) (Icc (0:ℝ) 1) := by
  intro t ht
  obtain ⟨φ,x,hφ,dx,v,e⟩ := h t ht
  let F := A.F (φ (x t)) ∘ φ
  have f : ContinuousAt (fderiv ℝ F) (x t) :=
    ((A.smooth _ _ hφ).fderiv_right (m:=0) (by simp)).continuousAt
  have c := (dx t ht).continuousAt
  have ev : Continuous (fun p : (ℂ →L[ℝ] ℂ) × ℂ => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have cc : ContinuousWithinAt (fun s => fderiv ℝ F (x s) (deriv x s)) (Icc (0:ℝ) 1) t :=
    ev.continuousAt.comp_continuousWithinAt
      ((f.comp_continuousWithinAt c.continuousWithinAt).prodMk (v t ht))
  refine cc.congr_of_eventuallyEq_of_mem ?_ ht
  have u : ∀ᶠ s in 𝓝 t, γ =ᶠ[𝓝 s] φ ∘ x ∧
      fderiv ℝ F (x s) = fderiv ℝ (A.F (φ (x s)) ∘ φ) (x s) ∧
      DifferentiableAt ℝ (A.F (φ (x s)) ∘ φ) (x s) :=
    e.eventuallyEq_nhds.and (c.eventually ((A.coherent φ _ hφ).and (A.near_diff hφ)))
  filter_upwards [self_mem_nhdsWithin,u.filter_mono nhdsWithin_le_nhds] with s hs us
  obtain ⟨a,b,d⟩ := us
  have k : γ s = φ (x s) := a.eq_of_nhds
  have L := d.hasFDerivAt.comp_hasDerivAt s (dx s hs).hasDerivAt
  rw [onArc,k,(a.fun_comp _).deriv_eq,b]
  exact L.deriv

theorem onArc_integrable (h : Arc γ) : IntegrableOn (A.onArc γ) (Ioc (0:ℝ) 1) :=
  ((A.onArc_continuous h).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

#print axioms along_diff
#print axioms onArc_integrable
end
end Bolza.Geo.Natural.Potentials
