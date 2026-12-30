import GeoProductsMass
import GeoProductsSeparate
import GeoHilbert

/-! The Hodge and product constructions share the same normalized
one-forms and pointwise multiplier. Consequently the three entries of
the first variation have the required quadratic-differential pairing. -/
namespace Bolza.GeoProducts.Data
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
attribute [local instance] Data.qg Data.qs

variable {X H U W : Type} [MeasurableSpace X] {μ : MeasureTheory.Measure X}
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  {M : H →ₗ[ℝ] U →ₗ[ℝ] U} {η : Fin 2 → U}

section
variable [AddCommGroup W] [Module ℝ W] (a : Data μ M η)

def surface (d : PeriodHodge.Surface H U U W) (hM : d.M = M) (he : d.eta = η)
    (hc : ∀ x y, d.cup x y = ⟪y,x⟫_ℂ) : PeriodSym.Surface d.model := by
  subst M η
  exact {
    Q := a.Q
    chart := a.chart
    mass := a.mass d.unit
    toForm := a.toForm d.unit
    first := fun h => (hc _ _).trans (a.first.pair h)
    cross := fun h => (hc _ _).trans (a.cross.pair h)
    last := fun h => (hc _ _).trans (a.last.pair h)
  }

end

variable [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    (d : GeoHilbert.Data U W) (a : Data μ M d.eta)

def hilbert : PeriodSym.Surface (d.surface M a.toCoeffs.commute).model :=
  a.surface _ rfl rfl (fun _ _ => rfl)

#print axioms surface
#print axioms hilbert
end
end Bolza.GeoProducts.Data
