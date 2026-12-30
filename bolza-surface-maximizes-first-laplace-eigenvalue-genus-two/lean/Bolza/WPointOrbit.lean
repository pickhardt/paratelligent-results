import WNormTrace
import WPointLp

/-! # The radial density is attained almost everywhere

Keep the actual disk witness while transporting the identity across
the 96 triangles. The measurable set tested by the transfer theorem
is the preimage of a compact subset of the real line. -/
namespace Bolza.Quasi.Weight
open MeasureTheory Lens Mirrors Moment MassField
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
attribute [local instance] Model.meas Model.finite

theorem raw_witnesses {m : Model} (a : TriangleCover m Triangle.P Triangle.Q)
    {g : Frame m.μ} (w : Fin 3 → Lp ℂ ⊤ m.μ)
    (reach : Reach a g) (law : Weight.Law m.μ g.g (fun i x => w i x))
    (base : OnBase a w) :
    ∀ᵐ x ∂m.μ, ∃ z : ℂ, ‖z‖^2 ≤ 0.17 ∧ Radial.density z Cub.actual.q =
      (∑ i, ‖w i x‖^2)/3 := by
  apply of_tiles a _ (PointSample.raw_measurable _ w)
  intro k
  filter_upwards [all_tiles a w reach law base k,Surface.Layout.full_triangle] with z e h
  refine ⟨Triangle.cpx z,?_,?_⟩
  · rw [Triangle.radius]
    exact Triangle.bound17 h
  · rw [e]
    exact (rms_disk _ _).symm

#print axioms raw_witnesses
end
end Bolza.Quasi.Weight
