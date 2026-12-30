import IMotionSign
import FourteenClassical

/-! # Transport on the wide disk

Apply the static differential identity to a single quintic and carry
it to the marked coordinates using the common integral symplectic
matrix of the family. -/
namespace Bolza.Geo
open MeasureTheory PeriodSym.Curve PC PeriodHodge WideFamily
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000

theorem wide_transport (s : Separate) (t : Natural.Primitives s.hom s.paths)
    (eh : ClassicalEhresmann) (r : Reference)
    (hR : ∀ i, r.γ i = s.hom.read Quintic.base (Quintic.base.loop (circles i).x (circles i).y))
    (k : r.Canonical) (second : SecondKind Fixed.form)
    (wedge : ∀ (q : Quintic) (u v : ℂ),
      cross ((s.paths q).period (fun z => u+v*z)) (bar ((s.paths q).period (fun z => u+v*z))) =
        -4 * Complex.I * ((∫ z : ℂ, ‖u+v*z‖^2 / ‖q.f z‖ : ℝ) : ℂ)) :
    TransportedPeriods s.hom := by
  intro a Y h u v
  obtain ⟨g,c⟩ := transport_gauge s t r hR eh k second a
  refine ⟨Change.complexify g.e (periodsAt s a u v),read_period (s := s) t c h u v,?_⟩
  exact (g.hermitian (periodsAt s a u v) (periodsAt s a u v)).trans (wedge (WideFamily.target a) u v)

attribute [local instance] SheetArea.pointSpace

/-- Recover transport of the marked periods from the bilinear relation
on individual quintics. Both reference calculations used to detect the
sign come from the central period construction. -/
theorem transport_of_pairing {ρ : Point → ℝ}
    (s : Separate) (m : HyperbolicData ρ)
    (k : BilinearLaws ρ s.hom) (t : Natural.Primitives s.hom s.paths)
    (eh : ClassicalEhresmann) (P : ∀ q, (s.paths q).Pairing) :
    TransportedPeriods s.hom := by
  refine wide_transport s t eh _ ?_ ((s.first m.density k t).canonical m.density)
    ((s.first m.density k t).family m.density).secondKind (fun q => (P q).linear)
  intro i
  exact (s.withPeriods t).central_read _

#print axioms wide_transport
#print axioms transport_of_pairing
end
end Bolza.Geo
