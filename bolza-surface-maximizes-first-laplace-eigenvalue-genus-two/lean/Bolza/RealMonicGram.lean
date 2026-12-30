import RealDensity
import RealQuadraticSpan
import RealArea
import GeoWedge

/-! The monic one-forms in the actual L² space. In the product of one
coefficient with the conjugate of the other, the unit-frame factors
cancel the area density on each sheet. Thus the planar Gram calculation
applies without a normalization hypothesis on the surface forms. -/
namespace Bolza.Geo.Density
open MeasureTheory PeriodSym.Curve PC RealL2 GeoProducts
open scoped InnerProductSpace ComplexConjugate
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {ρ : Point → ℝ} (d : Density ρ)

def mode (i : Fin 2) : U (SheetArea.measure ρ) := by
  letI := d.finite
  exact d.product.quadratic.raw i

theorem mode_ae (i : Fin 2) :
    ∀ᵐ p ∂SheetArea.measure ρ, d.mode i p = rawOmega ρ i p := by
  letI := d.finite
  exact d.product.quadratic.raw_ae i

theorem mode_regular (i : Fin 2) :
    ∀ᵐ p ∂SheetArea.measure ρ,
      d.mode i p = abscissa p ^ i.val / ordinate p / Real.sqrt (ρ p) := by
  letI := d.finite
  letI := SheetArea.nonatomic ρ
  exact d.product.quadratic.raw_regular i

theorem mode_pair (i j : Fin 2) :
    ⟪d.mode j,d.mode i⟫_ℂ = twoSheets (Bilinear.monic i.val) (Bilinear.monic j.val) := by
  rw [RealL2.metric]
  refine d.sheets.pairing ?_ (d.mode_regular i) (d.mode_regular j)
  exact (L2.integrable_inner (𝕜 := ℂ) (d.mode j) (d.mode i)).congr
    (Filter.Eventually.of_forall fun t => RCLike.inner_apply' _ _)

theorem mode_normalization (i j : Fin 2) :
    factor * (-2 * Complex.I * ⟪d.mode j,d.mode i⟫_ℂ) =
      if i=j then (normalization : ℂ) else 0 := by
  rw [d.mode_pair,monic_normalization]

theorem gram (i j : Fin 2) :
    ⟪d.mode j,d.mode i⟫_ℂ = if i=j then (4*Real.pi : ℂ) * normalization else 0 := by
  have h := d.mode_normalization i j
  rw [conversion] at h
  apply mul_left_cancel₀ (inv_ne_zero κ_ne)
  apply mul_left_cancel₀ (inv_ne_zero κ_ne)
  rw [h, ← κ_sq]
  split
  · have k := κ_ne
    field_simp
    ring
  · simp

theorem mode_ne (i : Fin 2) : d.mode i ≠ 0 := by
  have n : 0 < normalization := by linarith only [size_lower]
  intro e
  have h := d.gram i i
  rw [e, inner_zero_left, if_pos rfl] at h
  exact (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    (Complex.ofReal_ne_zero.mpr n.ne')) h.symm

theorem independent : LinearIndependent ℂ d.mode := by
  apply linearIndependent_of_ne_zero_of_inner_eq_zero d.mode_ne
  intro i j hij
  rw [d.gram, if_neg hij.symm]

def space : Submodule ℂ (U (SheetArea.measure ρ)) :=
  Submodule.span ℂ (Set.range d.mode)

theorem mode_mem (i : Fin 2) : d.mode i ∈ d.space :=
  Submodule.subset_span (Set.mem_range_self i)

theorem rank : Module.finrank ℂ d.space = 2 := by
  rw [space, finrank_span_eq_card d.independent, Fintype.card_fin]

#print axioms mode_pair
#print axioms gram
#print axioms independent
#print axioms rank
end
end Bolza.Geo.Density
