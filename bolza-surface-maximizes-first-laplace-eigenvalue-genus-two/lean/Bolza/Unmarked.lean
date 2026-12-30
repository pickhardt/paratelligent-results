import Aligned
import GaugeMaps
import RealBolza

/-! Return from the common basis used on moduli to the supplied
basis of each individual curve. The public period comparison uses
only integrals on that curve and the induced marking of the map. -/
namespace Bolza.Geo
open PC PC.MarkedCycles PeriodHodge PeriodSym.Curve
noncomputable section
set_option maxHeartbeats 4100000
set_option maxRecDepth 8500

/-- A plane in the normalized reference coordinates. The order of
composition is target periods, the pullback by the actual map,
and finally the fixed coordinate change on the central curve. -/
def Separate.plane (s : Separate) (b : SinglePole s.hom) (q : Quintic) (e : Gauge) : Plane :=
  (s.paths q).plane.map ((Change.complexify e.e).trans
    b.meromorphic.data.reference.marking).toLinearMap

namespace Markings
variable (s : Markings) (b : SinglePole s.hom)

theorem compare (q : Quintic) (e : Gauge) :
    Concrete.plane s.laws (s.pole b) ⟨q.moduli,e.e,e.symp⟩ =
      s.toSeparate.plane b q (e.comp (s.change q)) := by
  change (s.aligned q).plane.map ((Change.complexify e.e).trans
    b.meromorphic.data.reference.marking).toLinearMap = _
  ext z
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨f,hf,rfl⟩ := (s.aligned q).generators v hv
    refine ⟨(s.paths q).period f,(s.paths q).mem hf,?_⟩
    change b.meromorphic.data.reference.marking (Change.complexify (e.comp (s.change q)).e _) =
      b.meromorphic.data.reference.marking (Change.complexify e.e _)
    rw [s.period q f hf,Gauge.comp_complexify]
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨f,hf,rfl⟩ := (s.paths q).generators v hv
    refine ⟨(s.aligned q).period f,(s.aligned q).mem hf,?_⟩
    change b.meromorphic.data.reference.marking (Change.complexify e.e _) =
      b.meromorphic.data.reference.marking (Change.complexify (e.comp (s.change q)).e _)
    rw [s.period q f hf,Gauge.comp_complexify]

theorem restore (q : Quintic) (e : Gauge) :
    let k := e.comp (s.change q).inv
    Concrete.plane s.laws (s.pole b) ⟨q.moduli,k.e,k.symp⟩ =
      s.toSeparate.plane b q e := by
  dsimp only
  rw [s.compare]
  have t : ((e.comp (s.change q).inv).comp (s.change q)).e = e.e := by
    ext w i
    change e.e ((s.change q).e.symm ((s.change q).e w)) i = _
    rw [LinearEquiv.symm_apply_apply]
  unfold Separate.plane
  rw [t]

variable {ρ : Point → ℝ} {ν : Point → ℂ}
include b in
theorem move_back {E : Marked Moduli} (m : Mapped ρ s.laws.hom ν E) :
    ∃ q : Quintic, ∃ e : Gauge, CurveMap ρ s.hom ν q e ∧
      s.toSeparate.plane b q e = Concrete.plane s.laws (s.pole b) E ∧ q.moduli = E.point := by
  obtain ⟨q,f,p,sm,cf,act⟩ := m
  let k : Gauge := ⟨E.change,E.symp⟩
  have h : CurveMap ρ (s.hom.remark s.change) ν q k := ⟨f,sm,cf,act⟩
  refine ⟨q,k.comp (s.change q),h.unmark s.change_base,?_,p.symm⟩
  rw [← s.compare b q k,← p]

include b in
theorem move_forward {q : Quintic} {e : Gauge} (m : CurveMap ρ s.hom ν q e) :
    ∃ E : Marked Moduli, Mapped ρ s.laws.hom ν E ∧
      Concrete.plane s.laws (s.pole b) E = s.toSeparate.plane b q e ∧ E.point = q.moduli := by
  let k := e.comp (s.change q).inv
  obtain ⟨f,sm,cf,act⟩ := m.remark s.change s.change_base
  exact ⟨⟨q.moduli,k.e,k.symp⟩,⟨q,f,rfl,sm,cf,act⟩,s.restore b q e,rfl⟩

#print axioms compare
#print axioms move_back
#print axioms move_forward
end Markings
end
end Bolza.Geo
