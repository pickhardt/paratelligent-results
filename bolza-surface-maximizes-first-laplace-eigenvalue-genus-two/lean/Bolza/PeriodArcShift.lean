import PeriodSymTurn
import Mathlib.Tactic.FinCases

/-! The fourth turn sends a lifted contour to the other sheet. The
resulting signed shift is defined over the reals, and its action on the
four columns equals integration after the geometric rotation. -/
namespace Bolza.PC
open Complex (I)
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 500000

def rotateValues : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun := fun v => ![v 1,v 2,v 3,-v 0]
  map_add' := by
    intro v w
    funext i
    fin_cases i <;> simp [add_comm]
  map_smul' := by
    intro a v
    funext i
    fin_cases i <;> simp

theorem rotateValues_real (v : Fin 4 → ℂ) :
    rotateValues (fun i => conj (v i)) = fun i => conj (rotateValues v i) := by
  funext i
  fin_cases i <;> simp [rotateValues]

private theorem action (q p : ℂ) (hq : q^4 = -1) :
    rotateValues (fun j : Fin 4 => q^j.val * p) = fun j => q * (q^j.val * p) := by
  funext j
  fin_cases j
  · change q^1*p = q * (q^0*p)
    ring
  · change q^2*p = q * (q^1*p)
    ring
  · change q^3*p = q * (q^2*p)
    ring
  · change -(q^0*p) = q * (q^3*p)
    rw [← mul_assoc,← pow_succ',hq,pow_zero,one_mul,neg_one_mul]

theorem rotateValues_column (i : Fin 4) :
    rotateValues (Cycle.reference circles i) = fun j => (circles j).pullPeriod i.val := by
  have h : (zeta * I^i.val)^4 = -1 := by
    rw [mul_pow,← pow_mul, mul_comm i.val, pow_mul, Complex.I_pow_four, one_pow, mul_one]
    rw [show (4:ℕ) = 2*2 by rfl,pow_mul,zeta_sq,Complex.I_sq]
  have eq : Cycle.reference circles i =
      fun j : Fin 4 => (zeta * I^i.val)^j.val * round.period i.val 0 :=
    funext fun j => circles_period j i.val
  rw [eq,action _ _ h]
  funext j
  rw [Cycle.pullPeriod_eq,circles_period]

#print axioms rotateValues_real
#print axioms rotateValues_column
end
end Bolza.PC
