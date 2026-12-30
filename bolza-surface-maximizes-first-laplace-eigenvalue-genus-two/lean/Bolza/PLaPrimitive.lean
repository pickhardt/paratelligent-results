import PLaUnique

/-! # Taylor coefficients in the single-pole formula

The series of a first-kind form is the Taylor series of its extension.
Integration divides its nth coefficient by n+1. Consequently the finite
residue in the bilinear relation can be read from a finite jet of any
analytic local primitive.
-/
namespace Bolza.Geo.InfinityChart.Series
open PC PC.Bilinear Filter Topology FormalMultilinearSeries
open scoped NNReal ENNReal
open private Bolza.Geo.InfinityChart.analytic_primitive from PLaurent
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000

variable {P : ℂ → ℂ × ℂ} {f g : Diff} (a : Series P f)

theorem taylor_coeff {G : ℂ → ℂ} (hg : AnalyticAt ℂ G 0)
    (eq : G =ᶠ[𝓝[≠] (0:ℂ)] differential P f) (n : ℕ) :
    iteratedDeriv n G 0 / (n.factorial:ℂ) = a.coeff n := by
  have ha := a.no_neg ⟨G,hg,eq⟩
  let c (n : ℕ) := a.coeff n
  have e : ∀ᶠ t in 𝓝[≠] (0:ℂ), HasSum (fun n : ℕ => c n * t^n) (G t) := by
    filter_upwards [a.sum,eq] with t ht et
    rw [et]
    have inj : Function.Injective (fun n : ℕ => (n:ℤ)) := Int.ofNat_injective
    have s : ∀ k ∉ Set.range (fun n : ℕ => (n:ℤ)), a.coeff k * t^k = 0 := by
      intro k hk
      have neg : k < 0 := lt_of_not_ge (fun e => hk ⟨k.toNat,Int.toNat_of_nonneg e⟩)
      simp only [ha k neg,zero_mul]
    simpa only [Function.comp_def,zpow_natCast,c] using
      (inj.hasSum_iff (f := fun k : ℤ => a.coeff k * t^k) s).mpr ht
  let p := ofScalars ℂ c
  obtain ⟨z,hz,hne⟩ := (e.and (show ∀ᶠ z in 𝓝[≠] (0:ℂ), z ≠ 0 from
    self_mem_nhdsWithin)).exists
  have le : (‖z‖₊ : ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_summable_norm
    simpa only [p,ofScalars_norm,coe_nnnorm,norm_mul,norm_pow] using hz.summable.norm
  have pos : 0 < p.radius :=
    lt_of_lt_of_le (by simpa only [ENNReal.coe_pos] using nnnorm_pos.mpr hne) le
  have hp := p.hasFPowerSeriesOnBall pos
  have he : ofScalarsSum c =ᶠ[𝓝[≠] (0:ℂ)] G := by
    filter_upwards [e] with t ht
    rw [ofScalars_sum_eq]
    exact ht.tsum_eq
  have e₀ : ofScalarsSum c 0 = G 0 :=
    tendsto_nhds_unique ((tendsto_nhdsWithin_of_tendsto_nhds
      hp.analyticAt.continuousAt.tendsto).congr' he)
      (tendsto_nhdsWithin_of_tendsto_nhds hg.continuousAt.tendsto)
  have agree : ofScalarsSum c =ᶠ[𝓝 (0:ℂ)] G := by
    filter_upwards [eventually_nhdsWithin_iff.mp he] with t ht
    by_cases h : t = 0
    · exact h ▸ e₀
    · exact ht h
  have same := hg.hasFPowerSeriesAt.eq_formalMultilinearSeries
    (hp.hasFPowerSeriesAt.congr agree)
  exact congrFun (ofScalars_series_injective ℂ ℂ same) n

theorem primitive_coeff {F : ℂ → ℂ} (hf : AnalyticAt ℂ F 0)
    (df : ∀ᶠ t in 𝓝[≠] (0:ℂ), HasDerivAt F (differential P f t) t) (n : ℕ) :
    iteratedDeriv (n+1) F 0 / ((n+1).factorial:ℂ) = a.coeff n / ((n:ℂ)+1) := by
  have h := a.taylor_coeff hf.deriv (df.mono (fun _ ht => ht.deriv)) n
  rw [iteratedDeriv_succ',← h,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    div_div,mul_comm ((n:ℂ)+1)]

include a in
theorem normalized_primitive
    (ext : ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ G =ᶠ[𝓝[≠] (0:ℂ)] differential P f) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ F 0 = 0 ∧
      (∀ᶠ t in 𝓝[≠] (0:ℂ), HasDerivAt F (differential P f t) t) ∧
      ∀ n : ℕ, iteratedDeriv (n+1) F 0 / ((n+1).factorial:ℂ) = a.coeff n / ((n:ℂ)+1) := by
  obtain ⟨G,hG,eG⟩ := ext
  obtain ⟨F,hF,dF⟩ := Bolza.Geo.InfinityChart.analytic_primitive G hG
  let H (t : ℂ) := F t - F 0
  have h : AnalyticAt ℂ H 0 := hF.sub analyticAt_const
  have d : ∀ᶠ t in 𝓝[≠] (0:ℂ), HasDerivAt H (differential P f t) t := by
    filter_upwards [eG,eventually_nhdsWithin_of_eventually_nhds dF] with t ht dt
    rw [← ht]
    exact dt.sub_const _
  exact ⟨H,h,sub_self _,d,a.primitive_coeff h d⟩

theorem finiteResidue_eq_jet (b : Series P g) {F : ℂ → ℂ} (hf : AnalyticAt ℂ F 0)
    (df : ∀ᶠ t in 𝓝[≠] (0:ℂ), HasDerivAt F (differential P f t) t) :
    a.finiteResidue b =
      ∑ k ∈ Finset.Icc (0:ℤ) ((b.order:ℤ)-2),
        iteratedDeriv (k.toNat+1) F 0 / ((k.toNat+1).factorial:ℂ) * b.coeff (-2-k) := by
  refine Finset.sum_congr rfl ?_
  intro k hk
  have h := (Finset.mem_Icc.mp hk).1
  rw [a.primitive_coeff hf df,Int.toNat_of_nonneg h,← Int.cast_natCast,Int.toNat_of_nonneg h]

#print axioms taylor_coeff
#print axioms primitive_coeff
#print axioms normalized_primitive
#print axioms finiteResidue_eq_jet
end
end Bolza.Geo.InfinityChart.Series
