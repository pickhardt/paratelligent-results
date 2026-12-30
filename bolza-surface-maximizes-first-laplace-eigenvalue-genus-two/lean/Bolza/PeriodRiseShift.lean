import PeriodCoeff
import Mathlib.Tactic.Ring

/-! Reduction of an integral exponent to the four cohomology classes.
For negative exponents, stepping up by four removes the last factor
from the backward product. -/
namespace Bolza.PC
open Finset
set_option maxHeartbeats 1000000

def base (m : ℤ) : ℚ := shift (row m) (m/4)

private theorem shift_step (h : ℕ) (t : ℤ) :
    shift h (t+1) = ((2*(h:ℚ)+1+8*t)/(2*(h:ℚ)+5+8*t))*shift h t := by
  by_cases ht : 0 ≤ t
  · have s (n : ℕ) : shift h n =
        ∏ k ∈ range n, ((2*(h:ℚ)+1+8*k)/(2*(h:ℚ)+5+8*k)) := by
      simp [shift]
    let n := t.toNat
    have a : t+1 = ((n+1:ℕ):ℤ) := by unfold n; omega
    have b : t = (n:ℤ) := by unfold n; omega
    rw [a,b,s,s,prod_range_succ,mul_comm]
    push_cast
    rfl
  · have s (n : ℕ) : shift h (-(n:ℤ)) =
        ∏ k ∈ range n, ((2*(h:ℚ)-3-8*k)/(2*(h:ℚ)-7-8*k)) := by
      simp [shift]
    let n := (-t-1).toNat
    have a : t+1 = -(n:ℤ) := by unfold n; omega
    have b : t = -((n+1:ℕ):ℤ) := by unfold n; omega
    rw [a,b,s,s,prod_range_succ]
    push_cast
    have c : 2*(h:ℚ)-3-8*n ≠ 0 := by
      exact_mod_cast (show 2*(h:ℤ)-3-8*n ≠ 0 by omega)
    have d : 2*(h:ℚ)-7-8*n ≠ 0 := by
      exact_mod_cast (show 2*(h:ℤ)-7-8*n ≠ 0 by omega)
    rw [show 2*(h:ℚ)+1+8*(-((n:ℚ)+1)) = 2*h-7-8*n by ring,
        show 2*(h:ℚ)+5+8*(-((n:ℚ)+1)) = 2*h-3-8*n by ring,
        mul_left_comm, div_mul_div_cancel₀ c, div_self d, mul_one]

theorem base_step (m : ℤ) :
    base (m+4) = (((m:ℚ)+1/2)/((m:ℚ)+5/2))*base m := by
  have a : row (m+4) = row m := by unfold row; omega
  have b : (m+4)/4 = m/4+1 := by omega
  have d : ((row m):ℚ) + 4*((m/4:ℤ):ℚ) = m := by
    exact_mod_cast (show ((row m):ℤ) + 4*(m/4) = m by unfold row; omega)
  rw [base,base,a,b,shift_step,
    show 2*((row m):ℚ)+1+8*((m/4:ℤ):ℚ) = 2*((m:ℚ)+1/2) by linarith,
    show 2*((row m):ℚ)+5+8*((m/4:ℤ):ℚ) = 2*((m:ℚ)+5/2) by linarith,
    mul_div_mul_left _ _ (by norm_num)]

theorem base_small (h : ℕ) (hh : h < 4) : base h = 1 := by
  rw [base,show (h:ℤ)/4=0 by omega]
  simp [shift]

#print axioms base_step
#print axioms base_small
end Bolza.PC
