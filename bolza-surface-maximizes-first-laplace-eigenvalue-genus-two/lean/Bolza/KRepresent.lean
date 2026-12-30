import KProjection
import KMobiusLift

/-! # Passing between representatives of one moduli point -/
namespace Bolza.Geo
open Crossing Quasi.Surface
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

theorem lift_model {P Q : Quintic} {p : P.Curve → ℂ → P.Curve}
    (c : Tube.Centered p) (a : Forward P p) (same : P.moduli = Q.moduli) :
    ∃ η : Q.Curve ≃ₜ P.Curve, Forward Q (transported η p) := by
  obtain ⟨m,h⟩ := (P.moduli_eq Q).mp same
  obtain ⟨e,g⟩ := m.lift_curve h
  exact ⟨e.symm,m.pushed h e g c a⟩

#print axioms lift_model
end
end Bolza.Geo
