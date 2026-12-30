import GeoOrientation
import GeoLinearType
import GeoTensor

/-! Passing from the general surface theorem to Beltrami coordinates.
The smoothness, square and orientation conditions are proved for the
actual endomorphism in the chosen unit frame. -/
namespace Bolza.Geo
open PeriodHodge MeasureTheory SmoothFields
noncomputable section
set_option maxHeartbeats 2200000

theorem endomorphism_eq {T : Type} (ν : T → ℂ) (x : T) (v : ℂ) :
    endomorphism (linearPart ν) (antiPart ν) x v = J (ν x) v := by
  simp only [endomorphism,linearPart,antiPart,denominator,J,Complex.ofReal_add,
    Complex.ofReal_one,Complex.ofReal_sub,div_eq_mul_inv]
  ring

variable {T H U A X : Type} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [AddCommGroup A] [Module ℂ A] {M : H →ₗ[ℝ] U →ₗ[ℝ] U}
    {F : Family X} {s : Smooth F.ref U A} {b : GeoProducts.Coeffs μ M}
    {R : SmoothFields T}

theorem SurfaceIntegrability.integrates (d : SurfaceIntegrability s b R)
    (smooth : ∀ h, b.bel h ∈ R.tensor) : Integrates s b := by
  intro h e
  obtain ⟨l,r⟩ := R.smooth_J (smooth h) e
  have sq : ∀ x v, endomorphism (linearPart (b.bel h)) (antiPart (b.bel h)) x
      (endomorphism (linearPart (b.bel h)) (antiPart (b.bel h)) x v) = -v := by
    intro x v
    rw [endomorphism_eq,endomorphism_eq,J_square _ (e.lt x)]
  have pos : ∀ x v, v ≠ 0 → 0 < (starRingEnd ℂ v *
      endomorphism (linearPart (b.bel h)) (antiPart (b.bel h)) x v).im := by
    intro x v hv
    rw [endomorphism_eq]
    exact J_positive _ (e.lt x) v hv
  obtain ⟨D,g⟩ := d _ l _ r sq pos
  refine ⟨D,?_⟩
  intro z hz
  obtain ⟨u,hu,p,w⟩ := g z hz
  refine ⟨u,hu,p,?_⟩
  filter_upwards [w] with t ht
  simp only [endomorphism_eq] at ht
  exact linear_type _ _ _ _ (J_C _ (e.lt t)) ht

#print axioms SurfaceIntegrability.integrates
end
end Bolza.Geo
