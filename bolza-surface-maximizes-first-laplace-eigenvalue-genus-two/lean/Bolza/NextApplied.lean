import NextMetric
import NextModel

/-! # Central inputs in the matrix convention

The caller identifies fibers using the usual positive-angle matrices.
The conversions to the geometric and spectral certificates are internal. -/
namespace Bolza.Crossing.OctagonCentral
open MeasureTheory Quasi Quasi.Surface Quasi.Mirrors
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 21000
variable {B : Uniformized Geo.Quintic.base.moduli}

def fromMatrices (o : B.Y.Curve) (h : Oct.Presentation (B.cover o))
    (r : Resolution (area B.ν) B.cover)
    (tr : letI := B.prob
          Thermal.DiskTrace B.ν B.cover r.lam) : OctagonCentral B := by
  letI := B.prob
  exact ⟨o,Oct.presentation_iff.mp h,r,tr⟩

theorem matrix_spectrum (o : B.Y.Curve) (h : Oct.Presentation (B.cover o))
    (r : Resolution (area B.ν) B.cover)
    (tr : letI := B.prob
          Thermal.DiskTrace B.ν B.cover r.lam) :
    let l := r.lam
    |B.gap - Bolza.center| ≤ 0.000000464 ∧
    l 0 = B.gap ∧
    (∀ i, l i = l 0 ↔ i < 3) ∧
    (∀ i, l i = l 3 ↔ 3 ≤ i ∧ i < 7) ∧
    |l 3 - secondCenter| ≤ 0.00000243 ∧ 6 < l 7 := by
  letI := B.prob
  let q := fromMatrices (B := B) o h r tr
  exact ⟨q.tight,q.spectrum⟩

#print axioms fromMatrices
#print axioms matrix_spectrum
end
end Bolza.Crossing.OctagonCentral
