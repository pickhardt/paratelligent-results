import GeoGeometry
import GeoMetricBundle
import GeoFibration

/-! The fixed marking theorem. The chart supplies ordinary de Rham
comparisons and a topological surface presentation. The argument uses
the same h for the period identity and the unmarked conclusion. -/
namespace Bolza.Geo.Structures
open PC PeriodHodge MeasureTheory
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 9500

variable {T H U A X : Type} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [AddCommGroup A] [Module ℂ A]
    {M : H →ₗ[ℝ] U →ₗ[ℝ] U}
    {F : Family X} {s : Smooth F.ref U A} (b : GeoProducts.MetricBundle μ M s.eta)
    (p : Structures F s b.toCoeffs) (t : Torelli F.fiber) (eh : ClassicalEhresmann)

def fixed := geometry b.bundle p b.disk t

include t eh in
theorem quintic {D : Marked X} {a : Parameters} (d : Fibration F.atlas D a F.ref) :
    ∃ h : H, ‖h‖ < 0.032845 ∧
      F.atlas.periods (p.deform h) = F.atlas.periods D ∧
      (p.deform h).point = D.point ∧
      ∀ k : H, ‖k‖ ≤ 0.033 → F.atlas.periods (p.deform k) = F.atlas.periods D → k = h :=
  (fixed b p t).quintic D a (d.carries eh rfl)

def rep (x : X) (r : ℝ) : Prop :=
  ∃ h : H, ‖h‖ = r ∧ (p.deform h).point = x

include t in
theorem atZero (x : X) (e : rep b p x 0) : x = F.base :=
  (fixed b p t).atZero x e

/-- Pointwise version for the period field of the global estimate. -/
def periodData {D : Marked X} {a : Parameters} (d : Fibration F.atlas D a F.ref) :
    PeriodData (rep b p D.point) := by
  let g := fixed b p t
  exact g.setting.data D (Fixed.terminal g.bilinear (d.carries eh rfl).forms)

#print axioms fixed
#print axioms quintic
#print axioms atZero
#print axioms periodData
end
end Bolza.Geo.Structures
