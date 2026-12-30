import GeoIntrinsic
import GeoQuintic

/-! Genus-two localization in intrinsic terms.

The primary theorem has no spectral premise and no chosen deformation
map. It concerns one marked member of the coefficient box. The output
for the global argument is listed separately at the end. -/
namespace Bolza.Geo
open PC PeriodHodge MeasureTheory
noncomputable section
set_option maxHeartbeats 7000000
set_option maxRecDepth 10000

def restrictPeriod {p q : ℝ → Prop} (d : PeriodData p)
    (f : ∀ r, r < 0.033 → p r → q r) : PeriodData q :=
  { d with tore := fun u h e => f _ h (d.tore u h e) }

variable {T H U A X : Type} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [AddCommGroup A] [Module ℂ A] {M : H →ₗ[ℝ] U →ₗ[ℝ] U}
    {F : Family X} (s : Smooth F.ref U A) (b : GeoProducts.MetricBundle μ M s.eta)

/-- A statement about the surface itself, independent of the choice
of marked representative returned by integrability. -/
def Represents (x : X) (r : ℝ) : Prop :=
  ∃ h : H, ‖h‖ = r ∧ ‖h‖ ≤ 0.033 ∧
    ∃ D : Marked X, Adapted s b.toCoeffs (b.bel h) D ∧ D.point = x

variable [CompleteSpace U] (i : Integrates s b.toCoeffs)
    (t : Torelli F.fiber) (eh : ClassicalEhresmann)

include i t eh in
theorem localize {D : Marked X} {a : Parameters} (d : Fibration F.atlas D a F.ref) :
    ∃ h : H, ‖h‖ < 0.032845 ∧
      (∃ E : Marked X, Adapted s b.toCoeffs (b.bel h) E ∧
        F.atlas.periods E = F.atlas.periods D ∧ E.point = D.point) ∧
      ∀ k : H, ‖k‖ ≤ 0.033 → ∀ E : Marked X, Adapted s b.toCoeffs (b.bel k) E →
        F.atlas.periods E = F.atlas.periods D → k = h := by
  let p := i.select
  obtain ⟨h,hh,e,m,unique⟩ := Structures.quintic b p t eh d
  have le : ‖h‖ ≤ 0.033 := by linarith
  refine ⟨h,hh,⟨p.deform h,p.realize h (elliptic b.toCoeffs b.disk le),e,m⟩,?_⟩
  intro k hk E hE eq
  exact unique k hk ((p.adapted_plane b.disk hk hE).trans eq)

include i t in
theorem atZero (x : X) (z : Represents s b x 0) : x = F.base := by
  obtain ⟨h,e,l,E,hE,rfl⟩ := z
  exact Structures.atZero b i.select t E.point ⟨h,e,i.select.adapted_point b.disk t l hE⟩

def periodData {D : Marked X} {a : Parameters} (d : Fibration F.atlas D a F.ref) :
    PeriodData (Represents s b D.point) := by
  apply restrictPeriod (Structures.periodData b i.select t eh d)
  rintro r hr ⟨h,e,hx⟩
  have l : ‖h‖ ≤ 0.033 := e.le.trans hr.le
  exact ⟨h,e,l,i.select.deform h,i.select.realize h (elliptic b.toCoeffs b.disk l),hx⟩

/-- The global application supplies a quintic description of each
qualifying surface. Transport data are uniform over the entire box. -/
def periodInput {q : X → Box} {gap : X → ℝ}
    (curve : Parameters → Marked X)
    (family : ∀ a, Fibration F.atlas (curve a) a F.ref)
    (chart : ∀ x, 3.838886 ≤ gap x → (q x).within 0.045 0.064 0.0135 →
      ∃ a : Parameters, (curve a).point = x) :
    ∀ x, 3.838886 ≤ gap x → (q x).within 0.045 0.064 0.0135 →
      PeriodData (Represents s b x) := by
  intro x hx hb
  let a := (chart x hx hb).choose
  have eq : (curve a).point = x := (chart x hx hb).choose_spec
  exact eq ▸ periodData s b i t eh (family a)

#print axioms restrictPeriod
#print axioms localize
#print axioms atZero
#print axioms periodData
#print axioms periodInput
end
end Bolza.Geo
