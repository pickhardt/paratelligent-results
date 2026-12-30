import Mathlib.Data.Complex.FiniteDimensional
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Power-series calculus for the complex scalar initial-value problem

Use a common geometric bound on the coefficients. The derivative rule
is the evaluation at one of the differentiated multilinear series.
Absolute convergence then justifies the Cauchy product.
-/
namespace Bolza.Quasi.Surface.Curv.ODE
open Filter Topology FormalMultilinearSeries
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 15000

theorem expand {q : ℂ → ℂ} (h : AnalyticAt ℂ q 0) :
    ∃ Q : ℕ → ℂ, ∃ R : ℝ, 1 ≤ R ∧ (∀ n, ‖Q n‖ ≤ R^(n+1)) ∧
      ∀ᶠ t in 𝓝 (0:ℂ), HasSum (fun n => t^n * Q n) (q t) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨C,r,hC,hr,k⟩ := p.le_mul_pow_of_radius_pos hp.radius_pos
  let R : ℝ := max 1 (max C r)
  have hR : 1 ≤ R := le_max_left _ _
  have cR : C ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have rR : r ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨p.coeff,R,hR,fun n => ?_,?_⟩
  · rw [← norm_apply_eq_norm_coef,pow_succ']
    exact (k n).trans (mul_le_mul cR (pow_le_pow_left₀ hr.le rR n)
      (pow_nonneg hr.le n) (zero_le_one.trans hR))
  · simpa only [smul_eq_mul,zero_add] using hasFPowerSeriesAt_iff.mp hp

theorem realize {U : ℕ → ℂ} {C R : ℝ}
    (hr : 1 ≤ R) (h : ∀ n, ‖U n‖ ≤ C * R^n) :
    ∃ f : ℂ → ℂ, f 0 = U 0 ∧
      ∀ᶠ t in 𝓝 (0:ℂ), HasSum (fun n => t^n * U n) (f t) ∧
        HasDerivAt f (∑' n : ℕ, t^n * (((n:ℂ)+1) * U (n+1))) t := by
  let f : ℂ → ℂ := fun t => ∑' n : ℕ, t^n * U n
  have e : ∀ᶠ t in 𝓝 (0:ℂ), HasSum (fun n => t^n * U n) (f t) := by
    have ht : ∀ᶠ t in 𝓝 (0:ℂ), ‖t‖ * R < 1 := by
      exact (continuousAt_id.norm.mul_const R).eventually (gt_mem_nhds (by simp))
    filter_upwards [ht] with t ht
    have hR : 0 ≤ R := zero_le_one.trans hr
    apply Summable.hasSum
    apply Summable.of_norm_bounded _
      ((summable_geometric_of_lt_one (mul_nonneg (norm_nonneg _) hR) ht).mul_left C)
    intro n
    rw [norm_mul,norm_pow,mul_pow,mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (h n) (pow_nonneg (norm_nonneg _) n)
  have powf : HasFPowerSeriesAt f (ofScalars ℂ U) 0 := by
    simpa only [hasFPowerSeriesAt_iff,zero_add,smul_eq_mul,coeff_ofScalars] using e
  have zer : (ofScalars ℂ U).coeff 0 = f 0 := powf.coeff_zero _
  rw [coeff_ofScalars] at zer
  have hf : AnalyticAt ℂ f 0 := ⟨_,powf⟩
  obtain ⟨_,H⟩ := powf
  refine ⟨f,zer.symm,?_⟩
  filter_upwards [e,hf.eventually_analyticAt,hasFPowerSeriesAt_iff.mp H.fderiv.hasFPowerSeriesAt]
      with t v a w
  refine ⟨v,?_⟩
  have d := w.mapL (ContinuousLinearMap.apply ℂ ℂ (1:ℂ))
  have sum : HasSum (fun n : ℕ => t^n * (((n:ℂ)+1) * U (n+1))) (deriv f t) := by
    simpa only [ContinuousLinearMap.apply_apply,ContinuousLinearMap.smul_apply,
      derivSeries_coeff_one,coeff_ofScalars,smul_eq_mul,nsmul_eq_mul,Nat.cast_add,
      Nat.cast_one,zero_add,deriv] using d
  rw [sum.tsum_eq]
  exact a.differentiableAt.hasDerivAt

theorem product {Q U : ℕ → ℂ} {q u t : ℂ}
    (hq : HasSum (fun n => t^n * Q n) q) (hu : HasSum (fun n => t^n * U n) u) :
    (∑' n : ℕ, t^n * (∑ i ∈ Finset.range (n+1), Q i * U (n-i))) = q*u := by
  rw [← hq.tsum_eq,← hu.tsum_eq,tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
    (summable_norm_iff.mpr hq.summable) (summable_norm_iff.mpr hu.summable)]
  apply tsum_congr
  intro n
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have le : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have e : t^n = t^i * t^(n-i) := by rw [← pow_add,Nat.add_sub_of_le le]
  rw [e]
  ring

#print axioms expand
#print axioms realize
#print axioms product
end
end Bolza.Quasi.Surface.Curv.ODE
