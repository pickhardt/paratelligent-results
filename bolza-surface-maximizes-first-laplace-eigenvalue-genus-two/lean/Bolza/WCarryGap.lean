import WChange

/-! # Transporting every admissible variational test across a marking -/
namespace Bolza.Tube
open MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {σ : Measure X} {τ : Measure Y} {r : X → ℂ → X} {u : Y → ℂ → Y}
    (e : X ≃ᵐ Y) (mp : MeasurePreserving e σ τ)
    (he : ∀ x z, e (r x z) = u (e x) z)

include mp he in
theorem pull_values :
    testValues τ (scaled u) ⊆ testValues σ (scaled r) := by
  rintro d ⟨f,g,c,i,j,k,pos,v⟩
  have h : COne (scaled r) (f ∘ e) (g ∘ e) := by
    intro x
    simpa only [scaled,Function.comp_apply,he] using c (e x)
  have m := mp.integral_comp' f
  have s := mp.integral_comp' (fun y => (f y)^2)
  have t := mp.integral_comp' (fun y => ‖g y‖^2)
  refine ⟨_,_,h,(mp.integrable_comp_emb e.measurableEmbedding).mpr i,
    (mp.integrable_comp_emb e.measurableEmbedding).mpr j,
    (mp.integrable_comp_emb e.measurableEmbedding).mpr k,?_,?_⟩
  · simpa only [Function.comp_apply,s,m] using pos
  · simpa only [Function.comp_apply,m,s,t] using v

include mp he in
theorem marked_gap : firstGap σ r = firstGap τ u := by
  have h : ∀ y z, e.symm (u y z) = r (e.symm y) z := by
    intro y z
    apply e.injective
    rw [e.apply_symm_apply,he,e.apply_symm_apply]
  exact congrArg sInf (Set.Subset.antisymm
    (pull_values e.symm (mp.symm e) h) (pull_values e mp he))

#print axioms marked_gap
end
end Bolza.Tube
