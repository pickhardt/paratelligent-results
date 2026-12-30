import Mathlib.MeasureTheory.Function.L2Space
import GeoProductsCoeffs

/-! A measurable unit cotangent frame identifies square-integrable
differentials with complex-valued L² functions. The representatives here
are the canonical representatives provided by Lp. Every assertion about
their pointwise algebra is made almost everywhere. -/
namespace Bolza.Geo.RealL2
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000

variable {T : Type} [MeasurableSpace T]

abbrev U (μ : Measure T) := Lp ℂ 2 μ

variable {μ : Measure T}

theorem metric (u v : U μ) :
    ⟪u,v⟫_ℂ = ∫ t, conj (u t) * v t ∂μ := by
  rw [L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t => RCLike.inner_apply' _ _)

theorem zero : ∀ᵐ t ∂μ, (0 : U μ) t = 0 := Lp.coeFn_zero ℂ 2 μ

theorem norm (u : U μ) : (∫ t, ‖u t‖^2 ∂μ) = ‖u‖^2 :=
  GeoProducts.l2 (metric u u)

theorem of_memLp {f : T → ℂ} (hf : MemLp f 2 μ) :
    ∃ u : U μ, ∀ᵐ t ∂μ, u t = f t :=
  ⟨hf.toLp f, hf.coeFn_toLp⟩

#print axioms metric
#print axioms zero
#print axioms norm
#print axioms of_memLp
end
end Bolza.Geo.RealL2
