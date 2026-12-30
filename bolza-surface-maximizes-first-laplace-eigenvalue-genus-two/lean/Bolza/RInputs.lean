import RFrame
import RLinear
import RArc
import RPotential
import RealBranch

/-! # Marked periods in elementary coordinates

All integrations in the assumptions concern the two explicit monomials
on a monic quintic. The inverse Torelli implication uses only the range
of the matrix with these same two columns. -/
namespace Bolza.Geo
open PC PC.MarkedCycles PeriodSym.Curve PeriodHodge SmoothH1 Quasi
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 27000

structure MarkedPeriods where
  hom : IntegralHomology
  paths : ∀ p, Paths p
  periods : Natural.AffinePeriods hom paths
  tests : ∀ q, (paths q).MonicPairing
  torelli : ∀ p q : Quintic,
    (∃ g : Gauge, g.carries (LinearMap.range (paths p).columns) (LinearMap.range (paths q).columns)) →
      ∃ m : Mobius, m.act '' p.branch = q.branch
  H : SurfaceLaw
  eh : ClassicalEhresmann

namespace MarkedPeriods
variable (l : MarkedPeriods)

def toPaths : PathPeriods where
  hom := l.hom
  paths := l.paths
  monic := l.periods.with_potentials (fun p i => ⟨Natural.localPotentials (Natural.monic_first p i)⟩)
  paired q := (l.tests q).full
  torelli p q _ _ e := by
    apply l.torelli p q
    rw [(l.tests p).full.columns_eq,(l.tests q).full.columns_eq]
    exact e
  H := l.H
  eh := l.eh

def ofBetti (k : BettiPeriods) : MarkedPeriods where
  hom := k.a.hom
  paths := k.a.paths
  periods := k.a.primitives.monic.affine
  tests q := (k.a.pairing.of_primitives k.a.primitives q).monic
  torelli p q e := by
    apply k.a.torelli p q p.six q.six
    rw [(k.a.pairing.of_primitives k.a.primitives p).columns_eq,
        (k.a.pairing.of_primitives k.a.primitives q).columns_eq] at e
    exact e
  H := k.H
  eh := k.eh

variable {q : Quintic} (b : UniformDisk q) (e : q = Quintic.base)
    (mark : q.Curve) (sides : Mirrors.Oct.Presentation (b.cover mark))
    (o : Crossing.OrdinaryProjection q b.cover)

def toBetti : BettiPeriods := l.toPaths.fromDisk b e mark sides o

include e sides o in
theorem available_iff : Nonempty MarkedPeriods ↔ Nonempty ClassicalPeriods :=
  (show Nonempty MarkedPeriods ↔ Nonempty BettiPeriods from
    ⟨fun ⟨a⟩ => ⟨a.toBetti b e mark sides o⟩,fun ⟨k⟩ => ⟨ofBetti k⟩⟩).trans
    BettiPeriods.available_iff

#print axioms toBetti
#print axioms ofBetti
#print axioms available_iff
end MarkedPeriods
end
end Bolza.Geo

