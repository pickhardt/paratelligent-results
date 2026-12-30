import RealResidues

/-! Laurent coefficients of a differential holomorphic at the marked
point are the Taylor coefficients extended by zero to negative indices. -/
namespace Bolza.Geo.InfinityChart
open PC PC.Bilinear Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

theorem taylor {P : ℂ → ℂ × ℂ} {f : Diff}
    (h : ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ F =ᶠ[𝓝[≠] (0:ℂ)] differential P f) :
    ∃ a : Series P f, a.order = 0 := by
  obtain ⟨F,⟨p,hp⟩,e⟩ := h
  let c : ℤ → ℂ := fun k => if k < 0 then 0 else p.coeff k.toNat
  refine ⟨⟨c,0,?_,by simp [c],?_⟩,rfl⟩
  · intro k hk
    simp only [Nat.cast_zero,neg_zero] at hk
    simp [c,hk]
  · filter_upwards [e,hp.eventually_hasSum_sub.filter_mono nhdsWithin_le_nhds] with t ht sum
    rw [← ht]
    have inj : Function.Injective (fun n : ℕ => (n:ℤ)) := Int.ofNat_injective
    have s : ∀ k ∉ Set.range (fun n : ℕ => (n:ℤ)), c k * t^k = 0 := by
      intro k hk
      have neg : k < 0 := lt_of_not_ge (fun e => hk ⟨k.toNat,Int.toNat_of_nonneg e⟩)
      simp [c,neg]
    apply (inj.hasSum_iff s).mp
    simpa [Function.comp_def,c,FormalMultilinearSeries.apply_eq_pow_smul_coeff,mul_comm] using sum

#print axioms taylor
end
end Bolza.Geo.InfinityChart
