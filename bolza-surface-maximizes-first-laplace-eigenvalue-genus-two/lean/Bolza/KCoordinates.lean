import KRegular
import KRiccati
import KODE

/-! # Existence of the local coordinate for every harmonic coefficient -/
namespace Bolza.Quasi.Surface.Curv
set_option Elab.async false

theorem coordinates : LocalCoordinates := by
  intro H B hol small eq
  exact coordinate (@fundamental) hol small eq

#print axioms coordinates
end Bolza.Quasi.Surface.Curv
