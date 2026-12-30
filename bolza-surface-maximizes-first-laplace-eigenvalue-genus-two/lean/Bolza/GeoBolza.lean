import GeoCentral
import GeoIntegrability
import GeoLocalization

/-!
# The genus-two period step

* `Central.quintic` is the single-curve statement. The coefficient bounds
  are part of `Parameters`. There is no hypothesis on a Laplace eigenvalue.
* `Central.origin` identifies the zero parameter.
* `Central.periodInput` supplies the period field for the global comparison
  once the competing surface has been put in this coefficient box.

The ordinary geometric data and theorems required by these statements
are explicit arguments. See the accompanying assumption inventory.
-/
namespace Bolza.Geo.Central
open PC PeriodHodge MeasureTheory
noncomputable section
set_option maxHeartbeats 6500000
set_option maxRecDepth 10000

variable {T H U A X : Type} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [AddCommGroup A] [Module ℂ A] {M : H →ₗ[ℝ] U →ₗ[ℝ] U}
    (c : Central X U A) (b : GeoProducts.MetricBundle μ M c.smooth.eta)
    {R : SmoothFields T} (smooth : ∀ h, b.bel h ∈ R.tensor)
    (i : SurfaceIntegrability (F := c.family) c.smooth b.toCoeffs R)
    (t : Torelli c.fiber) (eh : ClassicalEhresmann)

include smooth i t eh in
theorem quintic {D : Marked X} {a : Parameters}
    (d : Fibration c.family.atlas D a c.homology.reference) :
    ∃ h : H, ‖h‖ < 0.032845 ∧ (∀ x, ‖b.bel h x‖ < 0.01806475) ∧
      (∃ E : Marked X, Adapted (F := c.family) c.smooth b.toCoeffs (b.bel h) E ∧
        c.family.atlas.periods E = c.family.atlas.periods D ∧ E.point = D.point) ∧
      ∀ k : H, ‖k‖ ≤ 0.033 → ∀ E : Marked X,
        Adapted (F := c.family) c.smooth b.toCoeffs (b.bel k) E →
          c.family.atlas.periods E = c.family.atlas.periods D → k = h := by
  obtain ⟨h,hh,exists_marked,unique⟩ := localize (F := c.family) c.smooth b (i.integrates smooth) t eh d
  refine ⟨h,hh,fun x => ?_,exists_marked,unique⟩
  exact lt_of_le_of_lt (b.disk.pointwise b.hnorm h x) (by linarith)

include smooth i t in
theorem origin (x : X) (z : Represents (F := c.family) c.smooth b x 0) : x = c.base :=
  atZero (F := c.family) c.smooth b (i.integrates smooth) t x z

def periodInput {q : X → Box} {gap : X → ℝ}
    (curve : Parameters → Marked X)
    (family : ∀ a, Fibration c.family.atlas (curve a) a c.homology.reference)
    (chart : ∀ x, 3.838886 ≤ gap x → (q x).within 0.045 0.064 0.0135 →
      ∃ a : Parameters, (curve a).point = x) :
    ∀ x, 3.838886 ≤ gap x → (q x).within 0.045 0.064 0.0135 →
      PeriodData (Represents (F := c.family) c.smooth b x) :=
  Geo.periodInput (F := c.family) c.smooth b (i.integrates smooth) t eh curve family chart

#print axioms quintic
#print axioms origin
#print axioms periodInput
end
end Bolza.Geo.Central
