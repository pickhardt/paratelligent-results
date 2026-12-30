import GeoPencil
import GeoProductsBundle
import GeoProductsArea
import GeoWedge

/-! Riemann–Roch gives the dimension of the space of quadratic
differentials. Its identification with the pencil is proved in GeoPencil.
The scalar in the normalized one-forms is the same scalar used in
Geo.normalized for the marked periods. -/
namespace Bolza.GeoProducts
open MeasureTheory PeriodSym.Curve
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000

namespace RiemannRoch
variable {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] (r : RiemannRoch Q)

/-- Values at infinity may be set to zero in the affine area formula. -/
def atPoint : Point → Q →ₗ[ℂ] ℂ
  | none => 0
  | some p => r.eval p

theorem atPoint_eq (q : Q) (p : Point) (h : P (abscissa p) ≠ 0) :
    r.atPoint p q = r.pencil.eval (abscissa p) q := by
  cases p with
  | none => simp [P,abscissa] at h
  | some p => exact (r.eval_pencil q p h).symm

end RiemannRoch

variable {X H U : Type} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  {M : H →ₗ[ℝ] U →ₗ[ℝ] U} {η : Fin 2 → U}

structure MetricBundle (μ : Measure X) (M : H →ₗ[ℝ] U →ₗ[ℝ] U) (η : Fin 2 → U)
    extends Coeffs μ M where
  disk : PeriodDisk.Model μ bel
  area : μ.real Set.univ = 4*Real.pi
  mark : X ≃ Point
  ρ : X → ℝ
  positive : ∀ᵐ x ∂μ, 0 < ρ x
  invariant : ∀ g : Point ≃ Point, Biholomorphic g → ∃ t : X ≃ᵐ X,
    (∀ x, mark (t x) = g (mark x)) ∧ MeasurePreserving t μ μ ∧
    ∀ f : ℂ → ℂ, Covers g f → ∀ᵐ x ∂μ,
      ρ x = ‖deriv f (abscissa (mark x))‖^2 * ρ (t x)
  Q : Type
  [qg : NormedAddCommGroup Q]
  [qs : InnerProductSpace ℂ Q]
  rr : RiemannRoch Q
  quadratic : ∀ q r, ⟪q,r⟫_ℂ = ∫ x,
    conj (rr.atPoint (mark x) q / ρ x) * (rr.atPoint (mark x) r / ρ x) ∂μ
  form : H ≃ₗ[ℝ] Q
  harmonic : ∀ h, ∀ᵐ x ∂μ, bel h x = conj (rr.atPoint (mark x) (form h) / ρ x)
  monic : ∀ i : Fin 2, ∀ᵐ x ∂μ, one (η i) x =
    abscissa (mark x) ^ i.val * (Geo.κ * PC.Fixed.scale)⁻¹ /
      ordinate (mark x) / Real.sqrt (ρ x)

namespace MetricBundle
attribute [local instance] MetricBundle.qg MetricBundle.qs
variable (b : MetricBundle μ M η)

def geometry : Uniform μ where
  mark := b.mark
  ρ := b.ρ
  positive := b.positive
  regular := b.disk.regular b.mark
  invariant := b.invariant

def bundle : Bundle μ M η where
  toCoeffs := b.toCoeffs
  area := b.area
  geometry := b.geometry
  Q := b.Q
  pencil := b.rr.pencil
  quadratic := by
    intro q r
    rw [b.quadratic]
    apply integral_congr_ae
    filter_upwards [b.disk.regular b.mark] with x hx
    rw [b.rr.atPoint_eq q _ hx,b.rr.atPoint_eq r _ hx]
    rfl
  form := b.form
  harmonic := by
    intro h
    filter_upwards [b.disk.regular b.mark,b.harmonic h] with x hx he
    rw [he,b.rr.atPoint_eq _ _ hx]
    rfl
  scale := (Geo.κ * PC.Fixed.scale)⁻¹
  monic := b.monic

#print axioms geometry
#print axioms bundle
end MetricBundle
end
end Bolza.GeoProducts
