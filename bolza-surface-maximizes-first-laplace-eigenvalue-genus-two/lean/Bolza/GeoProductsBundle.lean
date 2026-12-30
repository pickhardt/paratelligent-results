import GeoProductsUniform

/-! The geometric input for the product estimate. The only action
hypothesis is invariance of the hyperbolic metric under arbitrary
analytic automorphisms, in Uniform. The period estimates require no
specified matrix representation of these automorphisms. -/
namespace Bolza.GeoProducts
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1300000

variable {X H U : Type} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  {M : H →ₗ[ℝ] U →ₗ[ℝ] U} {η : Fin 2 → U}

structure Bundle (μ : Measure X) (M : H →ₗ[ℝ] U →ₗ[ℝ] U) (η : Fin 2 → U)
    extends Coeffs μ M where
  area : μ.real Set.univ = 4*Real.pi
  geometry : Uniform μ
  Q : Type
  [qg : NormedAddCommGroup Q]
  [qs : InnerProductSpace ℂ Q]
  pencil : Pencil Q
  quadratic : ∀ q r, ⟪q,r⟫_ℂ = ∫ x,
    conj (pencil.eval (geometry.u x) q / geometry.ρ x) *
      (pencil.eval (geometry.u x) r / geometry.ρ x) ∂μ
  form : H ≃ₗ[ℝ] Q
  harmonic : ∀ h, ∀ᵐ x ∂μ,
    bel h x = conj (pencil.eval (geometry.u x) (form h) / geometry.ρ x)
  scale : ℂ
  monic : ∀ i : Fin 2, ∀ᵐ x ∂μ,
    one (η i) x = geometry.u x ^ i.val * scale / geometry.y x / Real.sqrt (geometry.ρ x)

namespace Bundle
attribute [local instance] Bundle.qg Bundle.qs Data.qg Data.qs

def data (a : Bundle μ M η) : Data μ M η where
  toCoeffs := a.toCoeffs
  area := a.area
  Q := a.Q
  base := a.geometry.model a.pencil a.quadratic
  form := a.form
  harmonic := a.harmonic
  y := a.geometry.y
  equation := Filter.Eventually.of_forall a.geometry.equation
  scale := a.scale
  monic := a.monic

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    (d : GeoHilbert.Data U W) (a : Bundle μ M d.eta)

def hilbert : PeriodSym.Surface (d.surface M a.toCoeffs.commute).model :=
  a.data.hilbert d

include a in
theorem dimension : Module.finrank ℝ H = 6 := (a.hilbert d).dimension

theorem scalar (h : H) :
    a.data.chart.products.trace * ‖h‖^2 = 3*‖(d.surface M a.toCoeffs.commute).model.L h‖^2 :=
  ((a.hilbert d).hodge (d.surface M a.toCoeffs.commute).parseval).scalar h

#print axioms data
#print axioms hilbert
#print axioms dimension
#print axioms scalar
end Bundle
end
end Bolza.GeoProducts
