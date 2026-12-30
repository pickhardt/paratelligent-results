import NineteenCalculus

/-! # Smooth inverse pullback of a local isometry -/
namespace Bolza.Quasi.Surface
open Filter Topology MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1200000

theorem inverse_pull {X : Type} [MeasurableSpace X] {p : X → ℂ → X} (g : X ≃ᵐ X)
    (h : ∀ x, ∃ A : ℂ ≃ₗᵢ[ℝ] ℂ, (fun z => g (Tube.scaled p x z)) =ᶠ[𝓝 0]
      fun z => Tube.scaled p (g x) (A z)) (f : X → ℝ) (hf : C2 p f) :
    C2 p (f ∘ g.symm) := by
  intro x
  obtain ⟨A,e⟩ := h (g.symm x)
  have old : ContDiffAt ℝ 2 (chart p f (g.symm x)) (A.symm 0) := by
    rw [map_zero]
    exact hf _
  have inv : Tendsto A.symm (𝓝 0) (𝓝 0) := by
    simpa using A.symm.continuous.tendsto 0
  apply (old.comp 0 A.symm.toContinuousLinearEquiv.contDiff.contDiffAt).congr_of_eventuallyEq
  filter_upwards [inv.eventually e] with z hz
  change g (Tube.scaled p (g.symm x) (A.symm z)) =
    Tube.scaled p (g (g.symm x)) (A (A.symm z)) at hz
  rw [g.apply_symm_apply,A.apply_symm_apply] at hz
  change f (g.symm (Tube.scaled p x z)) = f (Tube.scaled p (g.symm x) (A.symm z))
  rw [← hz,g.symm_apply_apply]

#print axioms inverse_pull
end
end Bolza.Quasi.Surface
