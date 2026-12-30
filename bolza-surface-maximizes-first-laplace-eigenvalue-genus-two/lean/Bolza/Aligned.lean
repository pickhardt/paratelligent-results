import Markings
import GaugeHomology

/-! Descent to the branch quotient. The choice of coordinates does not
require any equivariance of a basis under the automorphism group of
an individual curve. The representative of the base point is fixed. -/
namespace Bolza.Geo.Markings
open PC PC.MarkedCycles PeriodHodge MeasureTheory
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 7000

variable (s : Markings)

theorem aligned_class (p q : Quintic) (e : Change)
    (symp : ∀ u v, symplectic u v = symplectic (e u) (e v))
    (hol : ∀ z, z ∈ (s.aligned p).plane ↔ Change.complexify e z ∈ (s.aligned q).plane) :
    ∃ m : Mobius, m.act '' p.branch = q.branch := by
  rw [s.plane p,s.plane q] at hol
  have c := (s.classify (representative p.moduli) (representative q.moduli)
    (Quintic.six _) (Quintic.six _)).mpr ⟨⟨e,symp⟩,hol⟩
  rw [← Quintic.moduli_eq,represents,represents] at c
  exact (p.moduli_eq q).mp c

def laws : PeriodLaws where
  hom := s.hom.remark s.change
  paths := s.aligned
  basis := s.basis_read
  integrate p f hf x y h := by
    rw [s.period p f hf]
    exact ((s.change p).pair _ _).trans (s.integrate p f hf x y h)
  rank p _ := by
    rw [s.plane p]
    exact s.rank _ (Quintic.six _)
  riemann p f g hf hg := by
    rw [s.period p f hf,s.period p g hg,Gauge.preserve]
    exact s.riemann p f g hf hg
  positive p z hz := by
    rw [s.plane p] at hz
    exact s.positive _ z hz
  compatible p q m hm := by
    rw [s.plane p, s.plane q, (p.moduli_eq q).mpr ⟨m,hm⟩]
  torelli p q _ _ := s.aligned_class p q

theorem central_read (l : unitInterval → Quintic.base.Curve) :
    s.laws.hom.read Quintic.base l = s.hom.read Quintic.base l := by
  change (s.change Quintic.base).act _ = _
  rw [s.change_base,Gauge.id_act]

/-- The same meromorphic basis loops, Laurent expansions and residue
pairing work after normalization, without remarking the central fiber. -/
def pole (b : SinglePole s.hom) : SinglePole s.laws.hom where
  basis := b.basis
  deRham P Q h f reg a v := by
    rw [s.central_read]
    exact b.deRham P Q h f reg a v
  residue := b.residue

theorem central_period (f : ℂ → ℂ) (hf : Quintic.base.FirstKind f) :
    (s.laws.paths Quintic.base).period f = (s.paths Quintic.base).period f := by
  change (s.aligned Quintic.base).period f = _
  rw [s.period _ f hf,s.change_base,Gauge.id_complexify]

#print axioms laws
#print axioms pole
#print axioms central_period
end
end Bolza.Geo.Markings
