import PLaurent

/-! # Uniqueness of the negative Laurent coefficients

If the differential extends across the origin, multiplication by a
positive power forces its principal part to tend to zero. Choosing the
power from the lowest nonzero exponent isolates a single coefficient.
-/
namespace Bolza.Geo.InfinityChart.Series
open PC PC.Bilinear Filter Topology
open private Bolza.Geo.InfinityChart.Series.poles Bolza.Geo.InfinityChart.Series.polar
  Bolza.Geo.InfinityChart.Series.regular_part from PLaurent
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000

variable {P : ℂ → ℂ × ℂ} {f : Diff}

theorem no_neg (a : Series P f)
    (ext : ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ F =ᶠ[𝓝[≠] (0:ℂ)] differential P f) :
    ∀ k < 0, a.coeff k = 0 := by
  obtain ⟨F,hF,eF⟩ := ext
  obtain ⟨g,hg,eg⟩ := Bolza.Geo.InfinityChart.Series.regular_part a
  intro j hj
  by_contra hn
  let S := (Bolza.Geo.InfinityChart.Series.poles a).filter fun k => a.coeff k ≠ 0
  have ne : S.Nonempty := by
    refine ⟨j,Finset.mem_filter.mpr ⟨?_,hn⟩⟩
    have h : -(a.order:ℤ) ≤ j := le_of_not_gt fun lt => hn (a.principal j lt)
    exact Finset.mem_Icc.mpr ⟨h,by omega⟩
  let m := S.min' ne
  have mem : m ∈ S := S.min'_mem ne
  have nonzero := (Finset.mem_filter.mp mem).2
  have neg : m < 0 := lt_of_le_of_lt (S.min'_le j (by
    have h : -(a.order:ℤ) ≤ j := le_of_not_gt fun lt => hn (a.principal j lt)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h,by omega⟩,hn⟩)) hj
  let Q (t : ℂ) := ∑ i ∈ S, a.coeff i * t^(i-m).toNat
  have constant : Q 0 = a.coeff m := by
    have zero : ∀ i ∈ S, i ≠ m → a.coeff i * (0:ℂ)^(i-m).toNat = 0 := by
      intro i hi him
      have hm : m ≤ i := S.min'_le i hi
      rw [zero_pow (by omega : (i-m).toNat ≠ 0),mul_zero]
    unfold Q
    rw [Finset.sum_eq_single m zero (fun h => (h mem).elim)]
    simp
  have eq : (fun t : ℂ => (F t - g t) * t^(-m).toNat) =ᶠ[𝓝[≠] (0:ℂ)] Q := by
    filter_upwards [eF,eg,self_mem_nhdsWithin] with t ht hg' hnt
    have tn : t ≠ 0 := hnt
    rw [ht,hg',sub_sub_cancel]
    have ps : Bolza.Geo.InfinityChart.Series.polar a t = ∑ i ∈ S, a.coeff i * t^i := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro i hi h
      have hz : a.coeff i = 0 := by_contra fun hne => h (Finset.mem_filter.mpr ⟨hi,hne⟩)
      rw [hz,zero_mul]
    rw [ps,Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hm : m ≤ i := S.min'_le i hi
    rw [mul_assoc,← zpow_natCast,Int.toNat_of_nonneg (by omega : -m ≥ 0),
      ← zpow_add₀ tn,← zpow_natCast,Int.toNat_of_nonneg (by omega : i-m ≥ 0),sub_eq_add_neg]
  have cont : Continuous Q := by unfold Q; fun_prop
  have hq : Tendsto Q (𝓝[≠] (0:ℂ)) (𝓝 (a.coeff m)) :=
    constant ▸ tendsto_nhdsWithin_of_tendsto_nhds (cont.tendsto 0)
  have hz : Tendsto Q (𝓝[≠] (0:ℂ)) (𝓝 0) := by
    have e : ContinuousAt (fun t : ℂ => (F t - g t) * t^(-m).toNat) 0 :=
      (hF.continuousAt.sub hg.continuousAt).mul (continuousAt_id.pow _)
    have l := (tendsto_nhdsWithin_of_tendsto_nhds e.tendsto).congr' eq
    simpa only [zero_pow (by omega : (-m).toNat ≠ 0),mul_zero] using l
  exact nonzero (tendsto_nhds_unique hq hz)

#print axioms no_neg
end
end Bolza.Geo.InfinityChart.Series
