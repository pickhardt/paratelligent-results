import TwentyResult
import NextMirrors
import NextMark
import NextSystole

/-! # A central spectral certificate from the octagon presentation

At a single chosen center the fibers are presented by the eight
directed side pairings of the regular octagon. This determines the
systole and the descended mirrors. The local identities are theorems
for the resulting layout. The analytic resolution and heat trace are
explicit external inputs. -/
namespace Bolza.Crossing
open MeasureTheory Quasi Quasi.Surface
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 21000
variable {B : Uniformized Geo.Quintic.base.moduli}

structure OctagonCentral (B : Uniformized Geo.Quintic.base.moduli) where
  center : B.Y.Curve
  octagon : Mirrors.Oct.Octagon (B.cover center)
  res : letI := B.prob
        Resolution (area B.ν) B.cover
  trace : letI := B.prob
          Thermal.DiskTrace B.ν B.cover res.lam

namespace OctagonCentral
variable (q : OctagonCentral B)

def layout : letI := B.prob
             Layout B.ν B.cover B.centered B.charts := by
  letI := B.prob
  exact ⟨q.octagon.lengths B.centered, q.res, q.center, q.octagon.mark⟩

def toTriangle : TriangleCentral B := by
  letI := B.prob
  exact ⟨q.layout,q.layout.identities,q.trace⟩

include q in
theorem tight : |B.gap - Bolza.center| ≤ 0.000000464 := q.toTriangle.tight

theorem spectrum :
    letI := B.prob
    let l := q.res.lam
    l 0 = B.gap ∧
    (∀ i, l i = l 0 ↔ i < 3) ∧
    (∀ i, l i = l 3 ↔ 3 ≤ i ∧ i < 7) ∧
    |l 3 - secondCenter| ≤ 0.00000243 ∧ 6 < l 7 := by
  letI := B.prob
  exact q.toTriangle.spectrum

#print axioms layout
#print axioms toTriangle
#print axioms tight
#print axioms spectrum
end OctagonCentral
end
end Bolza.Crossing
