import BolzaContours
import DiskAssembly

/-!
# Period localization from centered hyperbolic disks

The metric input describes coordinates, the Poincaré metric and area,
the change of centered cover under automorphisms, and the systole.
The monic forms, their disk expressions and the lifting and invariance
laws are consequences. See DiskAssembly for the construction.

The marking and classical geometric laws remain arguments. The
competitor in the uniqueness clause need only have the same periods
and solve the corresponding conformality equation.
-/
namespace Bolza.Geo.UniformContours
open MeasureTheory PeriodSym.Curve PC
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 6500000
set_option maxRecDepth 13000

variable {ρ : Point → ℝ} (s : Separate) (m : HyperbolicData ρ)
    (k : BilinearLaws ρ s.hom) (t : Natural.Primitives s.hom s.paths)
    (ex : DeRhamExact s.hom) (u : Energy m.density)
    (H : SurfaceLaw) (eh : ClassicalEhresmann)

include s k t ex u H eh in
theorem quintic (a : Parameters) :
    ∃ h : m.density.product.Q, ‖h‖ < 0.032845 ∧
      (∀ p, ‖m.density.product.quadratic.bel h p‖ < 0.01806475) ∧
      (∃ q : Quintic, ∃ f : Quintic.base.Curve ≃ₜ q.Curve,
        Realizes ρ (m.density.product.quadratic.bel h) q f ∧ SamePeriods a q f ∧
        ∃ M : Mobius, M.act '' q.branch = (Quintic.target a).branch) ∧
      ∀ l : m.density.product.Q, ‖l‖ ≤ 0.033 → ∀ q : Quintic, ∀ f : Quintic.base.Curve ≃ₜ q.Curve,
        Realizes ρ (m.density.product.quadratic.bel l) q f → SamePeriods a q f → l = h :=
  Contours.quintic s m.density k t ex u m.disks m.lifts H eh a

include s k t ex u H in
theorem origin (x : Moduli) (hx : Deformed m.density x 0) : x = Quintic.base.moduli :=
  Contours.origin s m.density k t ex u m.disks m.lifts H x hx

def periodData (a : Parameters) : PeriodData (Deformed m.density (Quintic.target a).moduli) :=
  Contours.periodData s m.density k t ex u m.disks m.lifts H eh a

def periodInput {q : Moduli → Box} {gap : Moduli → ℝ}
    (chart : ∀ x, 3.838886 ≤ gap x → (q x).within 0.045 0.064 0.0135 →
      ∃ a : Parameters, (Quintic.target a).moduli = x) :
    ∀ x, 3.838886 ≤ gap x → (q x).within 0.045 0.064 0.0135 →
      PeriodData (Deformed m.density x) :=
  Contours.periodInput s m.density k t ex u m.disks m.lifts H eh chart

#print axioms quintic
#print axioms origin
#print axioms periodData
#print axioms periodInput
end
end Bolza.Geo.UniformContours
