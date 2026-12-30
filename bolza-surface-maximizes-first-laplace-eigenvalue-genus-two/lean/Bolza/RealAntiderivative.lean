import RealDeRham
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral

/-! A local primitive from integration along radii. The derivative under
the integral is an exact derivative in the radial parameter. -/
namespace Bolza.Geo
open Filter Topology Metric MeasureTheory Set
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

theorem localAntiderivative : ∀ (f : ℂ → ℂ) (t : ℂ), AnalyticAt ℂ f t →
    ∃ F : ℂ → ℂ, ContDiffAt ℝ ∞ F t ∧
      ∀ᶠ s in 𝓝 t, ∀ v : ℂ, fderiv ℝ F s v = f s * v := by
  intro f t hf
  obtain ⟨r, hr, ha⟩ := nhds_basis_closedBall.mem_iff.mp hf.eventually_analyticAt
  let L (z : ℂ) (s : ℝ) := t + (s : ℂ) * (z - t)
  let G (z : ℂ) (s : ℝ) := (z - t) * f (L z s)
  let D (z : ℂ) (s : ℝ) := f (L z s) + (z - t) * (deriv f (L z s) * (s : ℂ))
  have hL (z : ℂ) (hz : z ∈ closedBall t r) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      AnalyticAt ℂ f (L z s) := by
    apply ha
    unfold L
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (by
      simpa only [← dist_eq_norm] using mem_closedBall.mp hz)
  have hG (z : ℂ) (hz : z ∈ closedBall t r) :
      IntegrableOn (G z) (Ioc (0:ℝ) 1) := by
    apply IntegrableOn.mono_set _ Ioc_subset_Icc_self
    apply ContinuousOn.integrableOn_Icc
    intro s hs
    exact (continuousAt_const.mul ((hL z hz s hs).continuousAt.comp
      (show ContinuousAt (L z) s by unfold L; fun_prop))).continuousWithinAt
  have hD : ContinuousOn (fun p : ℂ × ℝ => D p.1 p.2)
      (closedBall t r ×ˢ Icc 0 1) := by
    intro p hp
    have hl : ContinuousAt (fun q : ℂ × ℝ => L q.1 q.2) p := by unfold L; fun_prop
    have a : AnalyticAt ℂ f ((fun q : ℂ × ℝ => L q.1 q.2) p) := hL p.1 hp.1 p.2 hp.2
    exact ((a.continuousAt.comp (f := fun q : ℂ × ℝ => L q.1 q.2) hl).add ((continuousAt_fst.sub continuousAt_const).mul
      ((a.deriv.continuousAt.comp (f := fun q : ℂ × ℝ => L q.1 q.2) hl).mul (Complex.continuous_ofReal.continuousAt.comp
        continuousAt_snd)))).continuousWithinAt
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t r).prod isCompact_Icc).exists_bound_of_continuousOn hD
  let F (z : ℂ) := ∫ s in Ioc (0:ℝ) 1, G z s
  have dF (z : ℂ) (hz : z ∈ ball t r) : HasDerivAt F (f z) z := by
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hz)
    have hz' := ball_subset_closedBall hz
    have hDz : ContinuousOn (D z) (Icc (0:ℝ) 1) :=
      hD.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hs => ⟨hz', hs⟩)
    have hmeas : ∀ᶠ x in 𝓝 z, AEStronglyMeasurable (G x)
        (volume.restrict (Ioc (0:ℝ) 1)) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with x hx
      exact (hG x (ball_subset_closedBall hx)).aestronglyMeasurable
    have hDi : IntegrableOn (D z) (Ioc (0:ℝ) 1) := hDz.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hint := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := D)
      (bound := fun _ => C) hε hmeas (hG z hz') hDi.aestronglyMeasurable
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs x hx
        exact hC (x,s) ⟨ball_subset_closedBall (hsub hx), Ioc_subset_Icc_self hs⟩)
      (integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs x hx
        have a := hL x (ball_subset_closedBall (hsub hx)) s (Ioc_subset_Icc_self hs)
        have dx := (hasDerivAt_id' x).sub_const t
        have dl : HasDerivAt (fun y => L y s) (s : ℂ) x := by
          simpa only [L, mul_one] using (dx.const_mul (s:ℂ)).const_add t
        have df : HasDerivAt (fun y => f (L y s)) (deriv f (L x s) * (s : ℂ)) x :=
          HasDerivAt.comp (h := fun y => L y s) x a.differentiableAt.hasDerivAt dl
        simpa only [D, G, one_mul] using dx.mul df)
    have H (s : ℝ) (hs : s ∈ uIcc (0:ℝ) 1) :
        HasDerivAt (fun u : ℝ => (u : ℂ) * f (L z u)) (D z s) s := by
      rw [uIcc_of_le zero_le_one] at hs
      have ds : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 s := by
        simpa using Complex.ofRealCLM.hasDerivAt (x := s)
      have dl : HasDerivAt (L z) (z - t) s := by
        simpa only [L, one_mul] using (ds.mul_const (z - t)).const_add t
      convert ds.mul ((hL z hz' s hs).differentiableAt.hasDerivAt.comp s dl) using 1
      simp only [D, Function.comp_apply]
      ring
    have H' := intervalIntegral.integral_eq_sub_of_hasDerivAt H
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hDi)
    rw [intervalIntegral.integral_of_le zero_le_one] at H'
    have eq : (∫ s in Ioc (0:ℝ) 1, D z s) = f z := by simpa [L] using H'
    rw [← eq]
    exact hint.2
  have hd : DifferentiableOn ℂ F (ball t r) :=
    fun z hz => (dF z hz).differentiableAt.differentiableWithinAt
  refine ⟨F, (hd.analyticAt (ball_mem_nhds t hr)).contDiffAt.restrict_scalars ℝ, ?_⟩
  filter_upwards [ball_mem_nhds t hr] with z hz v
  rw [((dF z hz).hasFDerivAt.restrictScalars ℝ).fderiv]
  exact mul_comm v (f z)

#print axioms localAntiderivative
end
end Bolza.Geo
