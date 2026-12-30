import QClasses

/-! # Bounding the dimension by four tests

Choose a linear section of the quotient map to cohomology. The four
tests separate classes on the image of that section as soon as every
closed form in their common kernel is exact. Vanishing of the tests
on arbitrary exact forms is unnecessary for this bound.
-/
namespace Bolza.Geo.SmoothH1
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

theorem of_detectors (D : closed → (Fin 4 → ℂ))
    (add : ∀ a b, D (a+b) = D a + D b)
    (smul : ∀ (c : ℂ) (a : closed), D (c • a) = c • D a)
    (zero : ∀ a, D a = 0 → a ∈ exactForms) : BettiBound := by
  let L : closed →ₗ[ℂ] (Fin 4 → ℂ) := ⟨⟨D,add⟩,smul⟩
  obtain ⟨s,hs⟩ := exactForms.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr exactForms.mkQ_surjective)
  have right : Function.RightInverse s exactForms.mkQ := LinearMap.ext_iff.mp hs
  have inj : Function.Injective (L.comp s) := by
    intro x y h
    have e : L (s x - s y) = 0 := (map_sub L _ _).trans (sub_eq_zero.mpr h)
    have z : exactForms.mkQ (s x - s y) = 0 :=
      (Submodule.Quotient.mk_eq_zero exactForms).mpr (zero _ e)
    rw [map_sub,right x,right y] at z
    exact sub_eq_zero.mp z
  refine ⟨Module.Finite.of_injective (L.comp s) inj,?_⟩
  simpa using LinearMap.finrank_le_finrank_of_injective inj

#print axioms of_detectors
end
end Bolza.Geo.SmoothH1
