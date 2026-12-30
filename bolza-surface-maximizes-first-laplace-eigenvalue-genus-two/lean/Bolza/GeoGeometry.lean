import GeoBilinear
import GeoProductsBundle
import GeoPullback
import PeriodLocalization

/-! One reference marking is shared by the ordinary Riemann relation,
the meromorphic residue computation and the deformed Hodge planes. -/
namespace Bolza.Geo
open PC PeriodHodge MeasureTheory
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 8500

theorem Family.secondKind {X : Type} (F : Family X) : SecondKind Fixed.form :=
  Bilinear.secondKind F.atlas (evaluate F.γ) F.ref.compare F.canonical.pairing F.meromorphic

namespace Structures
variable {T H U A X : Type} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [AddCommGroup A] [Module ℂ A]
    {M : H →ₗ[ℝ] U →ₗ[ℝ] U}
    {F : Family X} {s : Smooth F.ref U A} (b : GeoProducts.Bundle μ M s.eta)
    (p : Structures F s b.toCoeffs) (m : PeriodDisk.Model μ b.bel) (t : Torelli F.fiber)

def geometry : Fixed.Geometry
    ((s.raw F.canonical).smooth.data.surface M b.toCoeffs.commute) (Marked X) X where
  engine := {
    atlas := m.atlas M b.one b.toCoeffs.norm b.toCoeffs.integrable b.toCoeffs.product b.hnorm
    products := b.hilbert (s.raw F.canonical).smooth.data }
  deformation := (p.pullback m).deformation
  pairing := F.pairing
  torelli := F.torelli t
  bilinear := F.secondKind

#print axioms Family.secondKind
#print axioms geometry
end Structures
end
end Bolza.Geo
