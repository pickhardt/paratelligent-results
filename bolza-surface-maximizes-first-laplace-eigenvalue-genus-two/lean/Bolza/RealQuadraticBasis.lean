import RealQuadraticSynthesis
import Mathlib.MeasureTheory.Measure.OpenPos

/-! On a regular sheet the three coefficients equal a common
nonzero factor times 1, x, x². An L² relation on the surface pulls
back to a polynomial relation almost everywhere in the plane.
Continuity upgrades this to equality everywhere. -/
namespace Bolza.Geo.ProductMetric
open MeasureTheory PeriodSym.Curve GeoProducts SheetArea
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 1100000
variable {ρ : Point → ℝ} (a : ProductMetric ρ)

theorem poly_eq {c e : Fin 3 → ℂ} (h : a.synth c = a.synth e) : poly c = poly e := by
  have h₁ : ∀ᵐ p ∂measure ρ, evaluate ρ p c = evaluate ρ p e := by
    filter_upwards [a.synth_ae c,a.synth_ae e] with p hc he
    rw [← hc,← he,h]
  have h₂ := (canonical ρ a.meas a.positive).pull h₁ true
  have h₃ : poly c =ᵐ[volume] poly e := by
    filter_upwards [h₂,regular_plane] with z hz hreg
    let p := sectionAt (Equiv.refl Point) true z
    have hx : abscissa p = z := rfl
    have hp : P (abscissa p) ≠ 0 := by rw [hx]; exact hreg
    rw [affine ρ c p hp,affine ρ e p hp,hx] at hz
    exact mul_right_cancel₀ (pow_ne_zero 2 (a.omega_ne p hp)) hz
  have cont (v : Fin 3 → ℂ) : Continuous (poly v) := by unfold poly; fun_prop
  exact ((cont c).ae_eq_iff_eq volume (cont e)).mp h₃

theorem injective : Function.Injective a.synth := by
  intro c e h
  have eq := a.poly_eq h
  have h0 := congrFun eq 0
  have h1 := congrFun eq 1
  have h2 := congrFun eq (-1)
  unfold poly at h0 h1 h2
  funext i
  fin_cases i
  · change c 0 = e 0
    linear_combination h0
  · change c 1 = e 1
    linear_combination h1/2 - h2/2
  · change c 2 = e 2
    linear_combination h1/2 + h2/2 - h0

/-- The actual subspace of L² spanned by the three products. -/
abbrev Q := ↥(LinearMap.range a.synth)

def basis : (Fin 3 → ℂ) ≃ₗ[ℂ] a.Q := LinearEquiv.ofInjective a.synth a.injective

theorem rank : Module.finrank ℂ a.Q = 3 := by
  rw [← a.basis.finrank_eq,Module.finrank_pi,Fintype.card_fin]

theorem basis_eq (h : a.Q) : a.synth (a.basis.symm h) = h.val :=
  LinearEquiv.ofInjective_symm_apply _ _

#print axioms rank
end
end Bolza.Geo.ProductMetric
