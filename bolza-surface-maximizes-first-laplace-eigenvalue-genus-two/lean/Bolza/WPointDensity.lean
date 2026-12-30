import WPointGerm
import MomentDensityBase
import Mathlib.Topology.ContinuousMap.Algebra

/-! # Continuous representative of the mean squared magnitude -/
namespace Bolza.Tube.Centered
open Filter Topology MeasureTheory Moment
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1900000

variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X} (c : Centered p)

include c in
theorem rms_continuous {f : Fin 3 → X → ℂ}
    (germs : ∀ i x, ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧
      (fun z => ‖f i (p x z)‖) =ᶠ[𝓝 0] (fun z => (1 - ‖z‖^2)^2 * ‖A z‖)) :
    Continuous (fun x => rms (fun i => f i x)) := by
  unfold rms
  exact (continuous_finset_sum _ (fun i _ => (c.norm_from_analytic (germs i)).pow 2)).div_const 3

include c in
theorem rms_representative [MeasurableSpace X] {μ : Measure X}
    {u f : Fin 3 → X → ℂ} (rep : ∀ i, f i =ᵐ[μ] u i)
    (germs : ∀ i x, ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧
      (fun z => ‖f i (p x z)‖) =ᶠ[𝓝 0] (fun z => (1 - ‖z‖^2)^2 * ‖A z‖)) :
    ∃ F : C(X,ℝ), (∀ x, F x = rms (fun i => f i x)) ∧
      (∀ᵐ x ∂μ, F x = rms (fun i => u i x)) := by
  refine ⟨⟨_,c.rms_continuous germs⟩, fun x => rfl, ?_⟩
  filter_upwards [ae_all_iff.mpr rep] with x e
  exact congrArg rms (funext e)

#print axioms rms_representative
end
end Bolza.Tube.Centered
