import ContourPeriods
import SurfaceOrientation

/-! An identification of the auxiliary marked-space test with two
equalities of four actual periods. The reverse direction derives the
symplectic sign for any candidate, including the competitors in the
closed ball. -/
namespace Bolza.Geo
open MeasureTheory PeriodSym.Curve PC PeriodHodge SmoothFields
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 5000000
set_option maxRecDepth 11000

def Realizes (ρ : Point → ℝ) (ν : Point → ℂ) (q : Quintic)
    (f : Quintic.base.Curve ≃ₜ q.Curve) : Prop :=
  SmoothMap q f ∧ Conformal ρ (linearPart ν) (antiPart ν) q f

namespace Markings
variable {ρ : Point → ℝ} (s : Markings) (b : SinglePole s.hom)
    {d : Density ρ} (k : FirstRelations ρ s.laws.theory (s.pole b))
    (u : Energy d) (v : MonicDisks ρ) (pr : PrimitiveLaw ρ b.basis)
    (pull : DeRhamPullback ρ s.laws)

theorem contours {ν : Point → ℂ} {E : Marked Moduli} {a : Parameters}
    (m : Mapped ρ s.laws.hom ν E)
    (eq : Concrete.plane s.laws (s.pole b) E = Fixed.movingPlane a) :
    ∃ q : Quintic, ∃ f : Quintic.base.Curve ≃ₜ q.Curve, Realizes ρ ν q f ∧
      s.toSeparate.matches a q f ∧ q.moduli = E.point := by
  obtain ⟨q,g,⟨f,sm,cf,act⟩,p,w⟩ := s.move_back b m
  exact ⟨q,f,⟨sm,cf⟩,(s.toSeparate.matches_iff b (e := g) a act).mpr (p.trans eq),w⟩

include k u v pr pull in
theorem oriented {h : d.product.Q} (hh : ‖h‖ ≤ 0.033)
    {q : Quintic} {f : Quintic.base.Curve ≃ₜ q.Curve}
    (r : Realizes ρ (d.product.quadratic.bel h) q f) : Positive s.hom q f := by
  let B := u.bundle (k.canonical d) v
  have ell : Elliptic (d.product.quadratic.bel h) := elliptic B.toCoeffs B.disk hh
  have split := b.splitting d localAntiderivative pr
  have pos : Positive (s.hom.remark s.change) q f := by
    apply r.2.positive k u split pull r.1
    intro t z hz
    rw [endomorphism_eq]
    exact J_positive _ (ell.lt t) z hz
  exact pos.unmark s.change

include k u v pr pull in
theorem marked {h : d.product.Q} (hh : ‖h‖ ≤ 0.033)
    {q : Quintic} {f : Quintic.base.Curve ≃ₜ q.Curve} {a : Parameters}
    (r : Realizes ρ (d.product.quadratic.bel h) q f) (test : s.toSeparate.matches a q f) :
    ∃ E, Mapped ρ s.laws.hom (d.product.quadratic.bel h) E ∧
      Concrete.plane s.laws (s.pole b) E = Fixed.movingPlane a ∧ E.point = q.moduli := by
  obtain ⟨e,he,act⟩ := s.oriented b k u v pr pull hh r
  let g : Gauge := ⟨e,he⟩
  have m : CurveMap ρ s.hom (d.product.quadratic.bel h) q g := ⟨f,r.1,r.2,act⟩
  obtain ⟨E,me,p,w⟩ := s.move_forward b m
  exact ⟨E,me,p.trans ((s.toSeparate.matches_iff b (e := g) a act).mp test),w⟩

#print axioms contours
#print axioms oriented
#print axioms marked
end Markings
end
end Bolza.Geo
