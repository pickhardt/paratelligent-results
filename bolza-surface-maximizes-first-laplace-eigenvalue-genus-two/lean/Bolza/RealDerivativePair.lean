import RealDerivative

/-! A tangent vector with component v in the unit frame has affine
component v/√ρ. Pairing the two types of the differential with v and
its conjugate recovers the ordinary real derivative of the function. -/
namespace Bolza.Geo
open MeasureTheory PeriodSym.Curve GeoProducts LocalX
open Complex (I)
open scoped ComplexConjugate
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 1300000

def dw (ρ : Point → ℝ) (w : functions) (p : Point) (v : ℂ) :=
  D p w (v / Real.sqrt (ρ p))

theorem LocalX.D_conj (p : Point) (hp : P (abscissa p) ≠ 0) (w : functions) (v : ℂ) :
    D p (functions.conjugation w) v = conj (D p w v) := by
  have h := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp (abscissa p)
    (LocalX.differentiable p hp w).hasFDerivAt
  exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h.fderiv

private theorem split_real (L : ℂ →L[ℝ] ℂ) (v : ℂ) :
    ((L 1 - I * L I)/2)*v + ((L 1 + I * L I)/2)*conj v = L v := by
  have e : v.re • (1:ℂ) + v.im • I = v := by
    rw [Complex.real_smul,Complex.real_smul,mul_one,Complex.re_add_im]
  have q : L v = (v.re:ℂ) * L 1 + (v.im:ℂ) * L I := by
    have t := (congrArg L e).symm
    rw [map_add,map_smul,map_smul,Complex.real_smul,Complex.real_smul] at t
    exact t
  rw [q]
  conv_lhs => rw [← Complex.re_add_im v]
  simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem real_div (L : ℂ →L[ℝ] ℂ) (v : ℂ) (r : ℝ) :
    L (v / (r : ℂ)) = L v / (r : ℂ) := by
  have e (z : ℂ) : z / (r:ℂ) = r⁻¹ • z := by
    rw [Complex.real_smul,Complex.ofReal_inv,div_eq_inv_mul]
  rw [e,e,map_smul]

variable (ρ : Point → ℝ)

theorem derivative_pair (w : functions) (p : Point) (hp : P (abscissa p) ≠ 0) (v : ℂ) :
    derivative ρ w p * v + conj (derivative ρ (functions.conjugation w) p) * conj v =
      dw ρ w p v := by
  rw [derivative_regular ρ w p hp,derivative_regular ρ _ p hp,D_conj p hp,D_conj p hp,
    map_div₀,map_div₀,map_sub,map_mul,Complex.conj_I,Complex.conj_ofReal,map_ofNat,
    Complex.conj_conj,Complex.conj_conj,dw,real_div,← split_real (D p w) v]
  ring

theorem del_pair (mem : ∀ w : functions, MemLp (derivative ρ w) 2 (SheetArea.measure ρ))
    (w : functions) :
    ∀ᵐ p ∂SheetArea.measure ρ, ∀ v : ℂ,
      del ρ mem w p * v + conj (del ρ mem (functions.conjugation w) p) * conj v =
        dw ρ w p v := by
  letI := SheetArea.nonatomic ρ
  filter_upwards [del_apply ρ mem w,del_apply ρ mem (functions.conjugation w),
    regular_full (SheetArea.measure ρ) (Equiv.refl Point)] with p he hf hp
  intro v
  rw [he,hf]
  exact derivative_pair ρ w p hp v

#print axioms derivative_pair
#print axioms del_pair
end
end Bolza.Geo
