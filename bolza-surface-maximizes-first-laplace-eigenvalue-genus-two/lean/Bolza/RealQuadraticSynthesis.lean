import RealQuadraticMeasure

/-! The three products as a linear family in the measured unit frame.
Synthesis into L² follows from boundedness of the two monic forms. -/
namespace Bolza.Geo.ProductMetric
open MeasureTheory PeriodSym.Curve GeoProducts SheetArea
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 800000
variable {ρ : Point → ℝ} (a : ProductMetric ρ)

def evaluate (ρ : Point → ℝ) (p : Point) : (Fin 3 → ℂ) →ₗ[ℂ] ℂ where
  toFun c := c 0 * (rawOmega ρ 0 p * rawOmega ρ 0 p)
    + c 1 * (rawOmega ρ 0 p * rawOmega ρ 1 p)
    + c 2 * (rawOmega ρ 1 p * rawOmega ρ 1 p)
  map_add' c e := by simp only [Pi.add_apply]; ring
  map_smul' z c := by simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul]; ring

include a in
theorem evaluate_mem (c : Fin 3 → ℂ) :
    MemLp (fun p => evaluate ρ p c) 2 (measure ρ) :=
  (((a.product_mem 0 0).const_mul (c 0)).add
    ((a.product_mem 0 1).const_mul (c 1))).add ((a.product_mem 1 1).const_mul (c 2))

def synth : (Fin 3 → ℂ) →ₗ[ℂ] RealL2.U (measure ρ) where
  toFun c := (a.evaluate_mem c).toLp _
  map_add' c e := by
    apply Lp.ext
    filter_upwards [(a.evaluate_mem (c+e)).coeFn_toLp,(a.evaluate_mem c).coeFn_toLp,
      (a.evaluate_mem e).coeFn_toLp,
      Lp.coeFn_add ((a.evaluate_mem c).toLp _) ((a.evaluate_mem e).toLp _)]
      with p h hc he hs
    rw [h,hs,Pi.add_apply,hc,he,map_add]
  map_smul' z c := by
    apply Lp.ext
    filter_upwards [(a.evaluate_mem (z • c)).coeFn_toLp,(a.evaluate_mem c).coeFn_toLp,
      Lp.coeFn_smul z ((a.evaluate_mem c).toLp _)] with p h hc hs
    simp only [RingHom.id_apply]
    rw [h,hs,Pi.smul_apply,hc,map_smul]

theorem synth_ae (c : Fin 3 → ℂ) :
    ∀ᵐ p ∂measure ρ, a.synth c p = evaluate ρ p c :=
  (a.evaluate_mem c).coeFn_toLp

def poly (c : Fin 3 → ℂ) (z : ℂ) := c 0 + z*c 1 + z^2*c 2

theorem affine (ρ : Point → ℝ) (c : Fin 3 → ℂ) (p : Point) (hp : P (abscissa p) ≠ 0) :
    evaluate ρ p c = poly c (abscissa p) * rawOmega ρ 0 p ^ 2 := by
  have e : rawOmega ρ 1 p = abscissa p * rawOmega ρ 0 p := by
    rw [rawOmega_regular ρ 1 p hp,rawOmega_regular ρ 0 p hp]
    norm_num
    ring
  simp only [evaluate,LinearMap.coe_mk,AddHom.coe_mk,poly,e]
  ring

include a in
theorem omega_ne (p : Point) (hp : P (abscissa p) ≠ 0) : rawOmega ρ 0 p ≠ 0 := by
  have hy : ordinate p ≠ 0 := by
    intro e
    apply hp
    rw [← curve_eq,e,zero_pow (by decide : 2 ≠ 0)]
  rw [rawOmega_regular ρ 0 p hp]
  exact div_ne_zero (div_ne_zero (by simp) hy)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (a.positive p)).ne')

#print axioms synth
end
end Bolza.Geo.ProductMetric
