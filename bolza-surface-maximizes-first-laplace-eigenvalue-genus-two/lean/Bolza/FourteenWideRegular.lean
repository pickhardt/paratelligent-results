import FourteenWideSeries
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The quintic stays square-free throughout a disk larger than the
transport path. A common root is first confined to the unit disk.
Eliminating the leading power then confines it to a much smaller disk
where the derivative differs from -1 by less than one. -/
namespace Bolza.PC.Wide.Parameters
noncomputable section
set_option maxHeartbeats 1500000
variable (a : Parameters)

def poly (z x : ℂ) := x^5 - x + z*(a.b*x^3 + (a.c*x^2 + a.e))

theorem poly_deriv (z x : ℂ) :
    deriv (a.poly z) x = 5*x^4 - 1 + z*(3*a.b*x^2 + 2*a.c*x) := by
  have h := (((hasDerivAt_pow 5 x).sub (hasDerivAt_id' x)).add
    ((((hasDerivAt_pow 3 x).const_mul a.b).add
      (((hasDerivAt_pow 2 x).const_mul a.c).add_const a.e)).const_mul z))
  unfold poly
  rw [h.deriv]
  norm_num only [Nat.cast_ofNat, Nat.reduceSub]
  ring

private theorem derivative_error (z x : ℂ) (hz : ‖z‖ ≤ 1.2) :
    ‖z*(3*a.b*x^2 + 2*a.c*x)‖ ≤ 1.2*(3*0.083*‖x‖^2 + 2*0.172*‖x‖) := by
  rw [norm_mul]
  refine mul_le_mul hz ((norm_add_le _ _).trans ?_) (norm_nonneg _) (by norm_num)
  simp only [norm_mul,norm_pow,Complex.norm_ofNat]
  have hb := a.hb
  have hc := a.hc
  gcongr

private theorem critical_inside (z x : ℂ) (hz : ‖z‖ ≤ 1.2)
    (h : 5*x^4 - 1 + z*(3*a.b*x^2 + 2*a.c*x) = 0) : ‖x‖ < 1 := by
  by_contra! hr
  have e : 5*x^4 = 1 - z*(3*a.b*x^2 + 2*a.c*x) := by linear_combination h
  have b := norm_sub_le (1:ℂ) (z*(3*a.b*x^2 + 2*a.c*x))
  rw [← e,norm_mul,Complex.norm_ofNat,norm_pow,norm_one] at b
  have l : ‖x‖ ≤ ‖x‖^4 := by simpa using pow_le_pow_right₀ hr (show 1 ≤ 4 by decide)
  linarith only [b,hr,l,pow_le_pow_right₀ hr (show 2 ≤ 4 by decide),a.derivative_error z x hz]

private theorem combined (z x : ℂ) (hz : ‖z‖ ≤ 1.2) (hr : ‖x‖ ≤ 1)
    (h : 4*x = z*(2*a.b*x^3 + (3*a.c*x^2 + 5*a.e))) : ‖x‖ ≤ 0.27 := by
  have e : ‖4*x‖ ≤ 1.2*(2*0.083*1 + (3*0.172*1 + 5*0.041)) := by
    rw [h,norm_mul]
    refine mul_le_mul hz ((norm_add_le _ _).trans ?_) (norm_nonneg _) (by norm_num)
    refine add_le_add ?_ ((norm_add_le _ _).trans ?_)
    all_goals
      simp only [norm_mul,norm_pow,Complex.norm_ofNat]
      have hb := a.hb
      have hc := a.hc
      have he := a.he
      have h2 := pow_le_one₀ (norm_nonneg _) hr (n:=2)
      have h3 := pow_le_one₀ (norm_nonneg _) hr (n:=3)
      gcongr
  rw [norm_mul,Complex.norm_ofNat] at e
  linarith only [e]

theorem regular (z x : ℂ) (hz : ‖z‖ ≤ 1.2) (hx : a.poly z x = 0) :
    deriv (a.poly z) x ≠ 0 := by
  rw [poly_deriv]
  intro h
  have hr := a.critical_inside z x hz h
  have small : ‖x‖ ≤ 0.27 := by
    apply a.combined z x hz hr.le
    unfold poly at hx
    linear_combination x*h - 5*hx
  have e : 1 = 5*x^4 + z*(3*a.b*x^2 + 2*a.c*x) := by linear_combination -h
  have b := norm_add_le (5*x^4) (z*(3*a.b*x^2 + 2*a.c*x))
  rw [← e,norm_one,norm_mul,Complex.norm_ofNat,norm_pow] at b
  linarith only [b,small,a.derivative_error z x hz,
    pow_le_pow_left₀ (norm_nonneg _) small 2,pow_le_pow_left₀ (norm_nonneg _) small 4]

#print axioms regular
end
end Bolza.PC.Wide.Parameters
