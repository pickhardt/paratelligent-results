import RealResidues
import RealAntiderivative

/-! # A primitive at a pole with zero residue

Split the Laurent expansion into its finite principal part and an analytic
remainder. Every term in the principal part has a single-valued primitive
because the coefficient of the inverse first power vanishes.
-/
namespace Bolza.Geo.InfinityChart
open PC PC.Bilinear Filter Topology FormalMultilinearSeries
open scoped NNReal ENNReal ContDiff
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000

/-- The radial primitive has complex derivative throughout a small disk. -/
private theorem analytic_primitive (g : ℂ → ℂ) (h : AnalyticAt ℂ g 0) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ ∀ᶠ t in 𝓝 (0:ℂ), HasDerivAt F (g t) t := by
  obtain ⟨F,hF,dF⟩ := localAntiderivative g 0 h
  have h₁ : ContDiffAt ℝ 1 F 0 := hF.of_le (by simp)
  have e : ∀ᶠ t in 𝓝 (0:ℂ), HasDerivAt F (g t) t := by
    filter_upwards [dF, h₁.eventually (by simp)] with t ht hFt
    rw [hasDerivAt_iff_hasFDerivAt]
    refine hasFDerivAt_of_restrictScalars ℝ (hFt.differentiableAt le_rfl).hasFDerivAt ?_
    ext v
    change v * g t = fderiv ℝ F t v
    rw [ht,mul_comm]
  have hd : DifferentiableOn ℂ F {t | HasDerivAt F (g t) t} :=
    fun t ht => (show HasDerivAt F (g t) t from ht).differentiableAt.differentiableWithinAt
  exact ⟨F,hd.analyticAt e,e⟩

namespace Series
variable {P : ℂ → ℂ × ℂ} {f : Diff} (a : Series P f)

private def poles : Finset ℤ := Finset.Icc (-(a.order:ℤ)) (-1)
private def polar (t : ℂ) := ∑ k ∈ a.poles, a.coeff k * t^k

/-- Removing the finite negative tail leaves a power series around zero. -/
private theorem regular_part :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
      ∀ᶠ t in 𝓝[≠] (0:ℂ), g t = differential P f t - a.polar t := by
  let c (n : ℕ) := a.coeff n
  have e : ∀ᶠ t in 𝓝[≠] (0:ℂ), HasSum (fun n : ℕ => c n * t^n)
      (differential P f t - a.polar t) := by
    filter_upwards [a.sum] with t ht
    let b (k : ℤ) := if k < 0 then a.coeff k * t^k else 0
    have hb : HasSum b (a.polar t) := by
      have zero : ∀ k ∉ a.poles, b k = 0 := by
        intro k hk
        rw [poles,Finset.mem_Icc] at hk
        unfold b
        split
        · rw [a.principal k (by omega),zero_mul]
        · rfl
      have eq : (∑ k ∈ a.poles, b k) = a.polar t := by
        refine Finset.sum_congr rfl ?_
        intro k hk
        rw [poles,Finset.mem_Icc] at hk
        exact if_pos (by omega)
      rw [← eq]
      exact hasSum_sum_of_ne_finset_zero zero
    have inj : Function.Injective (fun n : ℕ => (n:ℤ)) := Int.ofNat_injective
    have s : ∀ k ∉ Set.range (fun n : ℕ => (n:ℤ)), a.coeff k * t^k - b k = 0 := by
      intro k hk
      have neg : k < 0 := lt_of_not_ge (fun e => hk ⟨k.toNat,Int.toNat_of_nonneg e⟩)
      simp [b,neg]
    have nn (n : ℕ) : ¬ ((n : ℤ) < 0) := by omega
    simpa only [Function.comp_def,c,b,nn,if_false,sub_zero,zpow_natCast] using
      (inj.hasSum_iff (f := fun k : ℤ => a.coeff k * t^k - b k) s).mpr (ht.sub hb)
  let p := ofScalars ℂ c
  obtain ⟨z,hz,hne⟩ := (e.and (show ∀ᶠ z in 𝓝[≠] (0:ℂ), z ≠ 0 from
    self_mem_nhdsWithin)).exists
  have le : (‖z‖₊ : ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_summable_norm
    simpa only [p,ofScalars_norm,coe_nnnorm,norm_mul,norm_pow] using hz.summable.norm
  have pos : 0 < p.radius :=
    lt_of_lt_of_le (by simpa only [ENNReal.coe_pos] using nnnorm_pos.mpr hne) le
  refine ⟨ofScalarsSum c,(p.hasFPowerSeriesOnBall pos).analyticAt,?_⟩
  filter_upwards [e] with t ht
  rw [ofScalars_sum_eq]
  exact ht.tsum_eq

private def integralTerm (k : ℤ) (t : ℂ) := a.coeff k / ((k+1 : ℤ) : ℂ) * t^(k+1)

private theorem derive_term (k : ℤ) (t : ℂ) (ht : t ≠ 0) :
    HasDerivAt (a.integralTerm k) (a.coeff k * t^k) t := by
  have d := (hasDerivAt_zpow (k+1) t (Or.inl ht)).const_mul (a.coeff k / ((k+1 : ℤ) : ℂ))
  rw [add_sub_cancel_right,← mul_assoc] at d
  by_cases h : k = -1
  · subst k
    unfold integralTerm
    simpa only [a.residue,zero_div,zero_mul] using d
  have ne : ((k+1 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (show k + 1 ≠ 0 by omega)
  rw [div_mul_cancel₀ _ ne] at d
  exact d

include a in
theorem primitive :
    ∃ F : ℂ → ℂ, ∀ᶠ t in 𝓝[≠] (0:ℂ), AnalyticAt ℂ F t ∧ HasDerivAt F (differential P f t) t := by
  obtain ⟨g,hg,eq⟩ := a.regular_part
  obtain ⟨G,hG,dG⟩ := analytic_primitive g hg
  refine ⟨fun z => G z + ∑ k ∈ a.poles, a.integralTerm k z,?_⟩
  filter_upwards [eq, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds hG.eventually_analyticAt,
    eventually_nhdsWithin_of_eventually_nhds dG] with t et ht hGt dGt
  have hn : t ≠ 0 := ht
  refine ⟨hGt.add ?_,?_⟩
  · refine Finset.analyticAt_sum a.poles ?_
    intro k _
    exact analyticAt_const.mul (analyticAt_id.zpow hn)
  · have dp : HasDerivAt (fun z => ∑ k ∈ a.poles, a.integralTerm k z) (a.polar t) t :=
      HasDerivAt.sum (A := a.integralTerm) (fun k _ => a.derive_term k t hn)
    have h := dGt.add dp
    rw [et,sub_add_cancel] at h
    exact h

#print axioms primitive
end Series
end
end Bolza.Geo.InfinityChart
