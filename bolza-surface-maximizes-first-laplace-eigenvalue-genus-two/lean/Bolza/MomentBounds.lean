import MomentErrors
import MomentArithmetic
import MomentEqual
import MomentEnergy
import MomentSup

/-! # Individual bounds without component estimates

The symmetries divide the two trace integrals among three and two
gradients. The pointwise mean bound controls every complex weight.
This argument only needs the derivative part of the new finite check. -/
namespace Bolza.Moment
open MeasureTheory Quasi Quasi.Mirrors Quasi.Lens Deformation First
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 19000
attribute [local instance] Model.meas Model.finite

theorem all_bounds {m : Model} (a : TriangleCover m Triangle.P Triangle.Q)
    (r : Raw m.μ) {g : Frame m.μ} (reach : Reach a g) (h : r.Law g) (k : Initial a r)
    (grad : Cert.gradientTest = true)
    (norm : 0.011729 ≤ 3*Cub.actual.q^2 ∧ 3*Cub.actual.q^2 ≤ 0.011730)
    (f : 0.39220 ≤ Cub.actual.f) (e : 0.83098 ≤ Cub.actual.h)
    (i₁ : Cub.I 1 ≤ 1.77154) (i₄ : Cub.I 4 ≤ 11.39317) : r.Bounds := by
  obtain ⟨x,y⟩ := traces a r reach h k grad
  exact ⟨fun i => first_bound x (r.equal_g h i) i₁ f,
    fun i => second_bound y (r.equal_h h i) i₄ e, q_bound a r reach h k norm⟩

#print axioms all_bounds
end
end Bolza.Moment
