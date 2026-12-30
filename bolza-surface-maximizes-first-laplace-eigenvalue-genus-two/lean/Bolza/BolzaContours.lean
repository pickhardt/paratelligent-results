import ChartResult
import CurveInputs
import ContourTest

/-!
# Localization on polynomial curves in arbitrary markings

The assertion after the hypotheses is independent of the markings,
the choice of symplectic representatives, the Hodge decomposition and
the choice of primitives. A competitor is tested only by its norm,
its differential in the curve charts, and the ordinary contour periods.

The curve returned is a quintic with branch divisor projectively
equivalent to that of the prescribed target. The identification of
these branch orbits with genus-two isomorphism classes is classical.
-/
namespace Bolza.Geo.Contours
open MeasureTheory PeriodSym.Curve PC
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 6500000
set_option maxRecDepth 13000

variable {ρ : Point → ℝ} (s : Separate) (d : Density ρ)
    (k : BilinearLaws ρ s.hom) (t : Natural.Primitives s.hom s.paths)
    (ex : DeRhamExact s.hom) (u : Energy d) (v : MonicDisks ρ) (lift : v.Lifts)
    (H : SurfaceLaw) (eh : ClassicalEhresmann)

include s k t ex u v lift H eh in
theorem quintic (a : Parameters) :
    ∃ h : d.product.Q, ‖h‖ < 0.032845 ∧
      (∀ p, ‖d.product.quadratic.bel h p‖ < 0.01806475) ∧
      (∃ q : Quintic, ∃ f : Quintic.base.Curve ≃ₜ q.Curve,
        Realizes ρ (d.product.quadratic.bel h) q f ∧ SamePeriods a q f ∧
        ∃ m : Mobius, m.act '' q.branch = (Quintic.target a).branch) ∧
      ∀ l : d.product.Q, ‖l‖ ≤ 0.033 → ∀ q : Quintic, ∀ f : Quintic.base.Curve ≃ₜ q.Curve,
        Realizes ρ (d.product.quadratic.bel l) q f → SamePeriods a q f → l = h := by
  obtain ⟨h,hh,bound,⟨q,f,r,test,p⟩,uniq⟩ := (s.withPeriods t).localize (s.central k)
    (s.first d k t) u v ((s.central k).primitive d ex) (s.pull d t)
    (s.uniform d k t ex u v lift H) eh a
  refine ⟨h,hh,bound,⟨q,f,r,(Separate.same (s := s) t a r.1).mpr test,p⟩,?_⟩
  intro l hl Q F R S
  exact uniq l hl Q F R ((Separate.same (s := s) t a R.1).mp S)

include s k t ex u v lift H in
theorem origin (x : Moduli) (hx : Deformed d x 0) : x = Quintic.base.moduli :=
  (s.withPeriods t).origin (s.central k) (s.first d k t) u v ((s.central k).primitive d ex)
    (s.pull d t) (s.uniform d k t ex u v lift H) x hx

def periodData (a : Parameters) : PeriodData (Deformed d (Quintic.target a).moduli) :=
  (s.withPeriods t).data (s.central k) (s.first d k t) u v ((s.central k).primitive d ex)
    (s.pull d t) (s.uniform d k t ex u v lift H) eh a

def periodInput {q : Moduli → Box} {gap : Moduli → ℝ}
    (chart : ∀ x, 3.838886 ≤ gap x → (q x).within 0.045 0.064 0.0135 →
      ∃ a : Parameters, (Quintic.target a).moduli = x) :
    ∀ x, 3.838886 ≤ gap x → (q x).within 0.045 0.064 0.0135 →
      PeriodData (Deformed d x) := by
  intro x hx hb
  let a := (chart x hx hb).choose
  have e : (Quintic.target a).moduli = x := (chart x hx hb).choose_spec
  exact e ▸ periodData s d k t ex u v lift H eh a

#print axioms quintic
#print axioms origin
#print axioms periodData
#print axioms periodInput
end
end Bolza.Geo.Contours
