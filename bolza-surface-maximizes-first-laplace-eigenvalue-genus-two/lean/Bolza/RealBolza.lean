import RealApplication
import RealPrimitive
import RealAntiderivative

/-!
# Period localization for compactified monic quintics

The geometric inputs are listed separately. They describe standard
laws of smooth compact surfaces, a common system of integral bases,
and the hyperbolic metric on the central fiber. The family, its
marking, the Hilbert spaces and the comparison of periods of smooth
maps with weak periods are constructed in the imported modules.

The first statement concerns a single curve and has no spectral
premise. The last definition is the input to the global argument.
-/
namespace Bolza.Geo.Concrete
open MeasureTheory PeriodSym.Curve GeoProducts PC PeriodHodge SmoothFields
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

variable {ρ : Point → ℝ} (s : PeriodLaws) (b : SinglePole s.hom)
    (d : Density ρ) (k : FirstRelations ρ s.theory b)
    (u : Energy d) (v : MonicDisks ρ) (pr : PrimitiveLaw ρ b.basis)
    (pull : DeRhamPullback ρ s) (unif : Uniformization ρ s.hom)
    (eh : ClassicalEhresmann)

def plane (E : Marked Moduli) := (s.theory.atlas b.meromorphic).periods E

include k u v pr pull unif eh in
theorem quintic (a : Parameters) :
    ∃ h : d.product.Q, ‖h‖ < 0.032845 ∧
      (∀ x, ‖d.product.quadratic.bel h x‖ < 0.01806475) ∧
      (∃ E : Marked Moduli, Mapped ρ s.hom (d.product.quadratic.bel h) E ∧
        plane s b E = Fixed.movingPlane a ∧ E.point = (Quintic.target a).moduli) ∧
      ∀ l : d.product.Q, ‖l‖ ≤ 0.033 → ∀ E : Marked Moduli,
        Mapped ρ s.hom (d.product.quadratic.bel l) E →
        plane s b E = Fixed.movingPlane a → l = h :=
  k.localize u v (b.splitting d localAntiderivative pr) pull unif eh a

include k u v pr pull unif eh in
theorem branch (a : Parameters) :
    ∃ h : d.product.Q, ‖h‖ < 0.032845 ∧
      (∀ x, ‖d.product.quadratic.bel h x‖ < 0.01806475) ∧
      ∃ q : Quintic, ∃ f : Quintic.base.Curve ≃ₜ q.Curve, SmoothMap q f ∧
        Conformal ρ (linearPart (d.product.quadratic.bel h))
          (antiPart (d.product.quadratic.bel h)) q f ∧ Positive s.hom q f ∧
        ∃ m : Mobius, m.act '' q.branch = (Quintic.target a).branch := by
  obtain ⟨h,hh,bound,⟨E,map,_,point⟩,_⟩ := quintic s b d k u v pr pull unif eh a
  exact ⟨h,hh,bound,map.target point⟩

include k u v pr pull unif in
theorem origin (x : Moduli) (z : Geometric d s.hom x 0) : x = Quintic.base.moduli :=
  k.origin u v (b.splitting d localAntiderivative pr) pull unif x z

def periodInput {q : Moduli → Box} {gap : Moduli → ℝ}
    (chart : ∀ x, 3.838886 ≤ gap x → (q x).within 0.045 0.064 0.0135 →
      ∃ a : Parameters, (Quintic.target a).moduli = x) :
    ∀ x, 3.838886 ≤ gap x → (q x).within 0.045 0.064 0.0135 →
      PeriodData (Geometric d s.hom x) := by
  intro x hx hb
  let a := (chart x hx hb).choose
  have e : (Quintic.target a).moduli = x := (chart x hx hb).choose_spec
  exact e ▸ k.periodData u v (b.splitting d localAntiderivative pr) pull unif eh a

#print axioms quintic
#print axioms branch
#print axioms origin
#print axioms periodInput
end
end Bolza.Geo.Concrete
