import RealDerivativeChart
import RealQuadraticMeasure

/-! The (1,0) differential of a smooth scalar function, written in the
measurable unit coframe dx √ρ. Its values at the six ramification
points may be set to zero without changing the L² class. -/
namespace Bolza.Geo
open MeasureTheory PeriodSym.Curve GeoProducts LocalX
open Complex (I)
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 1300000

variable (ρ : Point → ℝ)

def derivative : functions →ₗ[ℂ] Point → ℂ where
  toFun w p := if P (abscissa p) = 0 then 0 else
    (D p w 1 - I * D p w I) / 2 / Real.sqrt (ρ p)
  map_add' := by
    intro w v
    funext p
    rw [Pi.add_apply]
    by_cases h : P (abscissa p) = 0
    · simp [h]
    · simp only [if_neg h,D_add p h,ContinuousLinearMap.add_apply]
      ring
  map_smul' := by
    intro c w
    funext p
    simp only [Pi.smul_apply,RingHom.id_apply]
    by_cases h : P (abscissa p) = 0
    · simp [h]
    · simp only [if_neg h,D_smul p h,ContinuousLinearMap.smul_apply,smul_eq_mul]
      ring

theorem derivative_regular (w : functions) (p : Point) (hp : P (abscissa p) ≠ 0) :
    derivative ρ w p = (D p w 1 - I * D p w I) / 2 / Real.sqrt (ρ p) := by
  simp [derivative,hp]

theorem derivative_branch (w : functions) (p : Point) (hp : P (abscissa p) = 0) :
    derivative ρ w p = 0 := by simp [derivative,hp]

variable (mem : ∀ w : functions, MemLp (derivative ρ w) 2 (SheetArea.measure ρ))

def del : functions →ₗ[ℂ] RealL2.U (SheetArea.measure ρ) where
  toFun w := (mem w).toLp _
  map_add' := by
    intro w v
    apply Lp.ext
    filter_upwards [(mem (w+v)).coeFn_toLp,
      Lp.coeFn_add ((mem w).toLp _) ((mem v).toLp _),
      (mem w).coeFn_toLp,(mem v).coeFn_toLp] with p ha e hw hv
    simp only [ha,e,Pi.add_apply,hw,hv]
    rw [map_add,Pi.add_apply]
  map_smul' := by
    intro c w
    apply Lp.ext
    filter_upwards [(mem (c • w)).coeFn_toLp,
      Lp.coeFn_smul c ((mem w).toLp _),(mem w).coeFn_toLp] with p ha e hw
    simp only [RingHom.id_apply,ha,e,Pi.smul_apply,hw]
    rw [map_smul,Pi.smul_apply]

theorem del_apply (w : functions) :
    ∀ᵐ p ∂SheetArea.measure ρ, del ρ mem w p = derivative ρ w p := (mem w).coeFn_toLp

theorem del_regular (w : functions) :
    ∀ᵐ p ∂SheetArea.measure ρ,
      del ρ mem w p = (D p w 1 - I * D p w I) / 2 / Real.sqrt (ρ p) := by
  letI := SheetArea.nonatomic ρ
  filter_upwards [del_apply ρ mem w,regular_full (SheetArea.measure ρ) (Equiv.refl Point)]
    with p he hp
  exact he.trans (derivative_regular ρ w p hp)

#print axioms derivative
#print axioms del
#print axioms del_apply
#print axioms del_regular
end
end Bolza.Geo
