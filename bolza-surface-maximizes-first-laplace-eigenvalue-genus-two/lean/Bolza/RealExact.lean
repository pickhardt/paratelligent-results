import RealExactVisit

/-! Exact one-forms on the unbranched cycles. The root entering the
derivative agrees locally with the given lift, including at the ends
of the parameter interval. The unit-frame factors then cancel. -/
namespace Bolza.Geo
open PeriodSym.Curve GeoProducts PC Quintic MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1700000

theorem visit_local (v : Cycle) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    visit v =ᶠ[𝓝 t] LocalX.chart (visit v t) ∘ v.x := by
  let p := visit v t
  have reg := visit_regular v t ht
  obtain ⟨f,b,e⟩ := v.lift t ht
  have h : LocalX.root p (v.x t) = f (v.x t) := by
    have r := LocalX.root_center p reg
    rw [visit_x v t ht,visit_y v t ht] at r
    exact r.trans e.eq_of_nhds
  have c : ContinuousAt (LocalX.root p) (v.x t) := by
    rw [← visit_x v t ht]
    exact (LocalX.analytic p reg).continuousAt
  have ne : f (v.x t) + LocalX.root p (v.x t) ≠ 0 := by
    rw [h,← two_mul]
    exact mul_ne_zero two_ne_zero b.regular
  have same : f =ᶠ[𝓝 (v.x t)] LocalX.root p := by
    filter_upwards [b.curve,(b.diff.continuousAt.add c).eventually_ne ne] with z hz hn
    have q : f z ^ 2 = LocalX.root p z ^ 2 := hz.trans (LocalX.equation p reg z).symm
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show (f z + LocalX.root p z) *
      (f z - LocalX.root p z) = 0 by rw [← sq_sub_sq,q,sub_self])).resolve_left hn)
  filter_upwards [e,(v.diff t ht).continuousAt.tendsto.eventually same] with s hs he
  simp only [visit,LocalX.chart,Function.comp_apply,hs,he,p]

private theorem chart_C1 (v : Cycle) (w : functions) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ContDiffAt ℝ 1 (fun z => w (LocalX.chart (visit v t) z)) (v.x t) := by
  have hp := visit_regular v t ht
  have h := functions.finite w (x := id) analyticAt_id (LocalX.analytic _ hp)
    (Filter.Eventually.of_forall (LocalX.equation _ hp))
  rw [← visit_x v t ht]
  exact h.of_le (by simp)

variable (ρ : Point → ℝ) (hp : ∀ p, 0 < ρ p) (v : Cycle) (w : functions)
include hp

theorem exact_deriv (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (fun r => w (visit v r)) (dw ρ w (visit v t) (speed ρ v t)) t := by
  have nz : ((Real.sqrt (ρ (visit v t)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hp _)).ne'
  rw [dw,speed,mul_div_cancel_left₀ _ nz]
  have d := (LocalX.differentiable _ (visit_regular v t ht) w).hasFDerivAt
  have chain := d.comp_hasDerivAt_of_eq t (v.diff t ht).hasDerivAt (visit_x v t ht)
  exact chain.congr_of_eventuallyEq ((visit_local v t ht).fun_comp w.val)

/-- The derivative is continuous on the parameter interval, even
though the frame itself is only required to be measurable. -/
theorem exact_continuous :
    ContinuousOn (fun t => dw ρ w (visit v t) (speed ρ v t)) (Set.Icc (0:ℝ) 1) := by
  intro t ht
  let F := fun z => w (LocalX.chart (visit v t) z)
  let J := Set.Icc (0:ℝ) 1
  have c : ContDiffAt ℝ 1 F (v.x t) := chart_C1 v w t ht
  have d : ContinuousAt (fderiv ℝ F) (v.x t) :=
    (c.fderiv_right (m := 0) (by simp)).continuousAt
  have e : Continuous (fun a : (ℂ →L[ℝ] ℂ) × ℂ => a.1 a.2) :=
    continuous_fst.clm_apply continuous_snd
  have h : ContinuousWithinAt (fun s => fderiv ℝ F (v.x s) (deriv v.x s)) J t :=
    e.continuousAt.comp_continuousWithinAt
      ((d.comp_continuousWithinAt (v.x_cont t ht)).prodMk (v.smooth t ht))
  refine h.congr_of_eventuallyEq_of_mem ?_ ht
  have q : deriv (fun r => w (visit v r)) =ᶠ[𝓝 t] deriv (F ∘ v.x) :=
    ((visit_local v t ht).fun_comp w.val).deriv
  have k : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 1 F (v.x s) :=
    (v.diff t ht).continuousAt.tendsto.eventually (c.eventually (by simp))
  filter_upwards [self_mem_nhdsWithin, q.filter_mono nhdsWithin_le_nhds,
    k.filter_mono nhdsWithin_le_nhds] with s hs hq hk
  have chain := (hk.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt s (v.diff s hs).hasDerivAt
  exact (exact_deriv ρ hp v w s hs).deriv.symm.trans (hq.trans chain.deriv)

theorem exact_int :
    IntegrableOn (fun t => dw ρ w (visit v t) (speed ρ v t)) (Set.Ioc (0:ℝ) 1) :=
  ((exact_continuous ρ hp v w).integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self

theorem exact_zero :
    (∫ t in Set.Ioc (0:ℝ) 1, dw ρ w (visit v t) (speed ρ v t)) = 0 := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (f := fun r => w (visit v r))
    (f' := fun t => dw ρ w (visit v t) (speed ρ v t))
    (fun t ht => exact_deriv ρ hp v w t (by rwa [Set.uIcc_of_le zero_le_one] at ht))
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one |>.mpr (exact_int ρ hp v w))
  simpa only [visit_closed,sub_self] using h

#print axioms visit_local
#print axioms exact_deriv
#print axioms exact_int
#print axioms exact_zero
end
end Bolza.Geo
