import WBochnerDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A compact test for the difference of two radial averages

The two integrated radial profiles agree both close to the center
and outside the support of the larger profile. Their difference can
therefore be divided by the complex coordinate without introducing
a singularity.
-/
namespace Bolza.WeakRank
open Poincare Complex Filter Topology MeasureTheory Set
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000

private theorem radial_bar (a z : ℂ) :
    D I (fun w => (↑(‖w-a‖^2 : ℝ) : ℂ)) z = z-a := by
  have ec : (fun w : ℂ => (↑(‖w-a‖^2 : ℝ) : ℂ)) =
      fun w => (w-a) * (conj w - conj a) := by
    funext w
    rw [← map_sub,mul_conj,normSq_eq_norm_sq]
  have d : DifferentiableAt ℝ (fun w : ℂ => conj w) z := conjCLE.differentiableAt
  rw [ec,D_mul I (differentiableAt_id'.sub_const a) (d.sub_const _),
    D_sub I d (differentiableAt_const _),D_sub I differentiableAt_id' (differentiableAt_const _),
    D_const,D_const,D_conj,D_id,mul_neg,I_mul_I]
  ring

private theorem derivative_radial (a z : ℂ) {b : ℝ → ℝ} {v : ℝ}
    (h : HasDerivAt b v (‖z-a‖^2)) :
    D I (fun w => (b (‖w-a‖^2) : ℂ)) z = (v:ℂ) * (z-a) := by
  let r := fun w : ℂ => ‖w-a‖^2
  have hr : DifferentiableAt ℝ r z :=
    (contDiffAt_id.sub (contDiffAt_const (c:=a)) |>.norm_sq ℝ (n:=1)).differentiableAt le_rfl
  have e := (ofRealCLM.hasFDerivAt.comp z (h.comp_hasFDerivAt z hr.hasFDerivAt)).fderiv
  have d := (ofRealCLM.hasFDerivAt.comp z hr.hasFDerivAt).fderiv
  change D I (ofRealCLM ∘ b ∘ r) z = _
  rw [← radial_bar a z]
  change D I (ofRealCLM ∘ b ∘ r) z = (v : ℂ) * D I (ofRealCLM ∘ r) z
  simp only [D,e,d,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,ofRealCLM_apply,ofReal_mul]
  ring

private theorem antiderivative {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (h0 : g =ᶠ[𝓝 0] fun _ => 0) (hsup : ∀ t : ℝ, 0.4 ≤ t → g t = 0) :
    ∃ G : ℝ → ℝ, ContDiff ℝ 2 G ∧ (∀ t, HasDerivAt G (g t) t) ∧
      (G =ᶠ[𝓝 0] fun _ => 0) ∧ (∀ s t, 0.4 ≤ s → s ≤ t → G s = G t) := by
  let G := fun t : ℝ => ∫ x in (0:ℝ)..t, g x
  have d (t) : HasDerivAt G (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable _ _)
      (hg.continuous.stronglyMeasurableAtFilter volume _) hg.continuous.continuousAt
  refine ⟨G,?_,d,?_,?_⟩
  · rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num,contDiff_succ_iff_deriv]
    refine ⟨fun t => (d t).differentiableAt,by simp,?_⟩
    rw [show deriv G = g from funext fun t => (d t).deriv]
    exact hg.of_le (by norm_num)
  · obtain ⟨ε,hε,r⟩ := Metric.eventually_nhds_iff.mp h0
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hε] with t ht
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt] at ht
    change (∫ x in (0:ℝ)..t, g x) = 0
    refine Eq.trans ?_ (intervalIntegral.integral_zero (a:=(0:ℝ)) (b:=t) (μ:=volume) (E:=ℝ))
    apply intervalIntegral.integral_congr
    intro x hx
    apply r
    rw [Real.dist_eq,sub_zero,abs_lt]
    rw [mem_uIcc] at hx
    rcases hx with h|h <;> constructor <;> linarith
  · intro s t hs hst
    have j : (∫ x in s..t, g x) = 0 := by
      rw [← intervalIntegral.integral_zero (a:=s) (b:=t) (μ:=volume)]
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hst] at hx
      exact hsup x (hs.trans hx.1)
    simpa only [j,add_zero] using intervalIntegral.integral_add_adjacent_intervals
      (hg.continuous.intervalIntegrable 0 s (μ:=volume)) (hg.continuous.intervalIntegrable s t)

theorem primitive {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (h0 : g =ᶠ[𝓝 0] fun _ => 0) (hsup : ∀ t : ℝ, 0.4 ≤ t → g t = 0)
    {δ : ℝ} (hp : 0 < δ) (hd : δ < 1) {a : ℂ} (ha : ‖a‖ < 0.001) :
    ∃ ψ : ℂ → ℂ, (∀ z, ContDiffAt ℝ 2 ψ z) ∧ (∀ z, 0.636 < ‖z‖ → ψ z = 0) ∧
      ∀ z, D I ψ z = ((g (‖z-a‖^2) - g (‖z-a‖^2/δ) / δ : ℝ) : ℂ) := by
  obtain ⟨G,s,d,zero,const⟩ := antiderivative hg h0 hsup
  let b := fun t : ℝ => G t - G (t/δ)
  have sb : ContDiff ℝ 2 b := s.sub (s.comp (contDiff_id.div_const δ))
  have db (t : ℝ) : HasDerivAt b (g t - g (t/δ) / δ) t := by
    have j := (d (t/δ)).comp t ((hasDerivAt_id' t).div_const δ)
    simpa only [mul_one_div] using (d t).sub j
  let ψ := fun w : ℂ => (b (‖w-a‖^2) : ℂ) / (w-a)
  have atA : ψ =ᶠ[𝓝 a] fun _ => 0 := by
    have t : Tendsto (fun w : ℂ => ‖w-a‖^2) (𝓝 a) (𝓝 0) := by
      simpa using (((continuous_id'.sub continuous_const).norm.pow 2).tendsto a :
        Tendsto (fun w : ℂ => ‖w-a‖^2) (𝓝 a) (𝓝 (‖a-a‖^2)))
    have k : Tendsto (fun w : ℂ => ‖w-a‖^2 / δ) (𝓝 a) (𝓝 0) := by
      simpa using t.div_const δ
    filter_upwards [t.eventually zero,k.eventually zero] with z j l
    simp only [ψ,b,j,l,sub_self,ofReal_zero,zero_div]
  have smooth (z : ℂ) : ContDiffAt ℝ 2 ψ z := by
    by_cases e : z = a
    · subst z
      exact contDiffAt_const.congr_of_eventuallyEq atA
    have r : ContDiffAt ℝ 2 (fun w : ℂ => ‖w-a‖^2) z :=
      (contDiffAt_id.sub contDiffAt_const).norm_sq ℝ
    have h : ContDiffAt ℝ 2 (fun x : ℂ => x - a) z := contDiffAt_id.sub contDiffAt_const
    simp only [ψ,div_eq_mul_inv]
    exact (ofRealCLM.contDiff.contDiffAt.comp z (sb.contDiffAt.comp z r)).mul (h.inv (sub_ne_zero.mpr e))
  refine ⟨ψ,smooth,?_,?_⟩
  · intro z hz
    have p : 0.635 < ‖z-a‖ := by linarith [norm_sub_norm_le z a]
    have l : 0.4 ≤ ‖z-a‖^2 := by nlinarith
    have k : ‖z-a‖^2 ≤ ‖z-a‖^2 / δ :=
      (le_div_iff₀ hp).mpr (mul_le_of_le_one_right (sq_nonneg _) hd.le)
    simp only [ψ,b,const _ _ l k,sub_self,ofReal_zero,zero_div]
  · intro z
    by_cases e : z = a
    · subst z
      rw [D,atA.fderiv_eq]
      simp [h0.self_of_nhds]
    have eψ : (fun w => (w-a) * ψ w) =ᶠ[𝓝 z] fun w => (b (‖w-a‖^2) : ℂ) := by
      filter_upwards [eventually_ne_nhds e] with w hw
      exact mul_div_cancel₀ _ (sub_ne_zero.mpr hw)
    have j : D I (fun w => (w-a) * ψ w) z = D I (fun w => (b (‖w-a‖^2) : ℂ)) z := by
      rw [D,eψ.fderiv_eq];rfl
    rw [D_mul I (differentiableAt_id'.sub_const a) ((smooth z).differentiableAt (by norm_num)),
      D_sub I differentiableAt_id' (differentiableAt_const _),D_const,D_id,I_mul_I,
      derivative_radial a z (db _)] at j
    simp only [add_neg_cancel,zero_mul,sub_zero,mul_zero,add_zero] at j
    exact mul_left_cancel₀ (sub_ne_zero.mpr e) (j.trans (mul_comm _ _))

#print axioms primitive
end
end Bolza.WeakRank
