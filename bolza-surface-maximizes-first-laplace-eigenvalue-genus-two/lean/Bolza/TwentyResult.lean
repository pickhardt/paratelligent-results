import RegDecision
import RegAgreement
import NineteenResult

/-! # A central spectral certificate from a marked disk and local identities

The trial functions, group action and triangle orbit no longer occur as
free inputs. The register equalities follow from the polynomial check.
The remaining local identities concern the active mirrors. -/
namespace Bolza.Crossing
open MeasureTheory Quasi Quasi.Surface
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 21000
variable {B : Uniformized Geo.Quintic.base.moduli}

structure TriangleCentral (B : Uniformized Geo.Quintic.base.moduli) where
  layout : letI := B.prob
           Layout B.ν B.cover B.centered B.charts
  mirrors : letI := B.prob
            layout.MirrorIdentities
  trace : letI := B.prob
          Thermal.DiskTrace B.ν B.cover layout.res.lam

namespace TriangleCentral
variable (q : TriangleCentral B)

theorem program : Layout.ProgramIdentities := Cert.agreement Cert.verified

def toCentral : SurfaceCentral B := by
  letI := B.prob
  exact ⟨q.layout.realization program q.mirrors q.trace,q.layout.iso⟩

include q in
theorem tight : |B.gap - Bolza.center| ≤ 0.000000464 := q.toCentral.tight

theorem spectrum :
    letI := B.prob
    let l := q.layout.res.lam
    l 0 = B.gap ∧
    (∀ i, l i = l 0 ↔ i < 3) ∧
    (∀ i, l i = l 3 ↔ 3 ≤ i ∧ i < 7) ∧
    |l 3 - secondCenter| ≤ 0.00000243 ∧ 6 < l 7 := by
  letI := B.prob
  exact q.toCentral.spectrum

#print axioms program
#print axioms toCentral
#print axioms tight
#print axioms spectrum
end TriangleCentral
end
end Bolza.Crossing
