import IMotionRead
import RealSign
import Gauge
import GeoReferencePair

/-! # Orientation of the transport

Naturality gives the matrix up to a choice of orientation. One test
differential suffices to recover that sign. For the canonical lifts,
the computed Gram bound makes the transported period of dx/y strictly
positive. An orientation reversal would make it nonpositive by the
first-kind Riemann inequality on the terminal curve. The resulting
matrix works for every lift motion. -/
namespace Bolza.Geo.WideFamily
open PC PC.MarkedCycles PeriodHodge MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000

variable (s : Separate) (pr : Natural.Primitives s.hom s.paths) (r : Reference)
    (hR : ∀ i, r.γ i = s.hom.read Quintic.base (Quintic.base.loop (circles i).x (circles i).y))
    {a : Wide.Parameters} {e : Change}

include pr hR in
theorem marked (c : CycleAction s.hom a e) {Y : Wide.Lifts} (h : Wide.Motion a Y) (u v : ℂ) :
    Fixed.readout.symm (Wide.periods Y u v) =
      r.marking (Change.complexify e (periodsAt s a u v)) := by
  apply Fixed.readout.injective
  rw [LinearEquiv.apply_symm_apply]
  change _ = Fixed.periods (r.marking _)
  rw [r.compare]
  funext i
  simp only [evaluate,LinearMap.coe_mk,AddHom.coe_mk,hR,read_period (s := s) pr c h u v i]

include pr hR in
theorem oriented (k : r.Canonical) (second : SecondKind Fixed.form)
    (c : CycleAction s.hom a e) (sign : Signed e) :
    ∀ u v, symplectic u v = symplectic (e u) (e v) := by
  rcases sign with pos|neg
  · exact pos
  exfalso
  let v := periodsAt s a 1 0
  have le : 0 ≤ (factor * cross v (bar v)).re :=
    s.positive _ _ ((s.paths (target a)).mem ((target a).linear_first 1 0))
  have bad : 0 < hodgeMass (Fixed.readout.symm (Wide.periods a.lifts 1 0)) := by
    rw [a.linear]
    apply lt_of_lt_of_le _ (a.gram second 1 0)
    norm_num
  rw [marked s pr r hR c a.motion,hodgeMass,← Reference.Canonical.conjugate,k.pairing] at bad
  change 0 < (factor * cross (Change.complexify e v) (bar (Change.complexify e v))).re at bad
  have real : bar (Change.complexify e v) = Change.complexify e (bar v) :=
    (Change.real e v).symm
  rw [real,reverse_cross e neg,mul_neg,Complex.neg_re] at bad
  exact (not_lt_of_ge (neg_nonpos.mpr le)) bad

include pr hR in
/-- One gauge carries all four integral classes for every motion of
their lifts, independently of the numerator of the differential. -/
theorem transport_gauge (eh : ClassicalEhresmann) (k : r.Canonical)
    (second : SecondKind Fixed.form) (a : Wide.Parameters) :
    ∃ g : Gauge, CycleAction s.hom a g.e := by
  obtain ⟨e,sign,c⟩ := transport_matrix s.hom a eh
  exact ⟨⟨e,oriented s pr r hR k second c sign⟩,c⟩

#print axioms transport_gauge
#print axioms marked
#print axioms oriented
end
end Bolza.Geo.WideFamily
