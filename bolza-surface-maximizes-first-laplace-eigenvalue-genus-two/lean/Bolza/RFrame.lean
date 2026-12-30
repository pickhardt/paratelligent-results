import RHsplit
import RSmoothSpan
import RFullPair
import RPrimitive
import RContour
import RMarked
import QInputs

/-! # Construction of the period frame from path identities

The path pairing and the four-dimensional bound give the smooth splitting
before any pairing for arbitrary period vectors has been used. This order
avoids feeding the desired pairing back into its proof. -/
namespace Bolza.Geo
open PC PC.MarkedCycles PeriodSym.Curve PeriodHodge SmoothH1 Quasi
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5300000
set_option maxRecDepth 23000

structure PathPeriods where
  hom : IntegralHomology
  paths : ∀ p, Paths p
  monic : Natural.MonicPrimitives hom paths
  paired : ∀ q, (paths q).Pairing
  torelli : ∀ p q : Quintic, p.branch.ncard = 6 → q.branch.ncard = 6 →
    (∃ g : Gauge, g.carries (paths p).plane (paths q).plane) →
      ∃ m : Mobius, m.act '' p.branch = q.branch
  H : SurfaceLaw
  eh : ClassicalEhresmann

namespace PathPeriods
variable (l : PathPeriods)

theorem primitives : Natural.Primitives l.hom l.paths :=
  l.monic.full (fun q f hf => (l.paired q).span_regular f hf)

def frame (bound : BettiBound) {ρ : Point → ℝ} {d : Density ρ} (u : Energy d) : PeriodFrame where
  hom := l.hom
  paths := l.paths
  primitives := l.primitives
  pairing := pairing_of_span l.primitives l.paired
    (smooth_span u (splitting_of_bound _ (l.paired Quintic.base) bound))
  torelli := l.torelli

def toBetti (bound : BettiBound) {ρ : Point → ℝ} {d : Density ρ} (u : Energy d) : BettiPeriods :=
  let a := l.frame bound u
  ⟨a,bound,a.contour bound u,l.H,l.eh⟩

def ofBetti (k : BettiPeriods) : PathPeriods :=
  ⟨k.a.hom,k.a.paths,k.a.primitives.monic,k.a.pairing.of_primitives k.a.primitives,
    k.a.torelli,k.H,k.eh⟩

def fromDisk {q : Quintic} (b : UniformDisk q) (e : q = Quintic.base)
    (mark : q.Curve) (sides : Mirrors.Oct.Presentation (b.cover mark))
    (o : Crossing.OrdinaryProjection q b.cover) : BettiPeriods := by
  have h := b.analytic_data e mark sides o
  exact l.toBetti h.1 h.2.choose_spec.choose_spec

#print axioms frame
#print axioms fromDisk
end PathPeriods
end
end Bolza.Geo
