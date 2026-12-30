import ContourMaps
import AlignedForms

/-! Passage from the internally aligned marking back to ordinary
curve maps and periods, for the full localization and the independent
origin and spectral data statements. -/
namespace Bolza.Geo
open MeasureTheory PeriodSym.Curve PC PeriodHodge
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 5200000
set_option maxRecDepth 11000

/-- An unmarked geometric deformation at a given radius. -/
def Deformed {ρ : Point → ℝ} (d : Density ρ) (x : Moduli) (r : ℝ) : Prop :=
  ∃ h : d.product.Q, ‖h‖ = r ∧ ‖h‖ ≤ 0.033 ∧
    ∃ q : Quintic, ∃ f : Quintic.base.Curve ≃ₜ q.Curve,
      Realizes ρ (d.product.quadratic.bel h) q f ∧ q.moduli = x

namespace Markings
variable {ρ : Point → ℝ} (s : Markings) (b : SinglePole s.hom)
    {d : Density ρ} (k : FirstRelations ρ s.laws.theory (s.pole b))
    (u : Energy d) (v : MonicDisks ρ) (pr : PrimitiveLaw ρ b.basis)
    (pull : DeRhamPullback ρ s.laws) (H : Uniformization ρ s.laws.hom)
    (eh : ClassicalEhresmann)

include b k u v pr pull H eh in
theorem localize (a : Parameters) :
    ∃ h : d.product.Q, ‖h‖ < 0.032845 ∧
      (∀ p, ‖d.product.quadratic.bel h p‖ < 0.01806475) ∧
      (∃ q : Quintic, ∃ f : Quintic.base.Curve ≃ₜ q.Curve,
        Realizes ρ (d.product.quadratic.bel h) q f ∧
        s.toSeparate.matches a q f ∧ ∃ m : Mobius, m.act '' q.branch = (Quintic.target a).branch) ∧
      ∀ l : d.product.Q, ‖l‖ ≤ 0.033 → ∀ q : Quintic, ∀ f : Quintic.base.Curve ≃ₜ q.Curve,
        Realizes ρ (d.product.quadratic.bel l) q f → s.toSeparate.matches a q f → l = h := by
  obtain ⟨h,hh,bound,⟨E,m,eq,pt⟩,uniq⟩ :=
    Concrete.quintic s.laws (s.pole b) d k u v pr pull H eh a
  obtain ⟨q,f,r,w,y⟩ := s.contours b m eq
  refine ⟨h,hh,bound,⟨q,f,r,w,(q.moduli_eq _).mp (y.trans pt)⟩,?_⟩
  intro l hl Q F R W
  obtain ⟨D,mD,pD,_⟩ := s.marked b k u v pr pull hl R W
  exact uniq l hl D mD pD

include b k u v pr pull H in
theorem origin (x : Moduli) (h : Deformed d x 0) : x = Quintic.base.moduli := by
  obtain ⟨w,e,l,q,f,r,pt⟩ := h
  obtain ⟨g,hg,act⟩ := s.oriented b k u v pr pull l r
  have m : CurveMap ρ s.hom (d.product.quadratic.bel w) q ⟨g,hg⟩ := ⟨f,r.1,r.2,act⟩
  obtain ⟨E,t,_,y⟩ := s.move_forward b m
  exact Concrete.origin s.laws (s.pole b) d k u v pr pull H x ⟨w,e,l,E,t,y.trans pt⟩

def data (a : Parameters) : PeriodData (Deformed d (Quintic.target a).moduli) := by
  apply restrictPeriod (k.periodData u v (b.splitting d localAntiderivative pr) pull H eh a)
  rintro _ _ ⟨h,e,l,E,m,pt⟩
  obtain ⟨q,g,⟨f,sm,cf,_⟩,_,y⟩ := s.move_back b m
  exact ⟨h,e,l,q,f,⟨sm,cf⟩,y.trans pt⟩

#print axioms localize
#print axioms origin
#print axioms data
end Markings
end
end Bolza.Geo
