import FourteenBracketC
import FourteenBracketSum
import FourteenBracketPoly

/-! Polynomial identities for the third and fifth brackets in the
monic quintic chart. The cleared identities hold everywhere, even at
a branch value. Division recovers the coefficients off that locus.
The input is the projective jet recurrence from §3.1. -/
namespace Bolza.Bracket
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 12000
variable (p : Quintic)

theorem third (z : ℂ) :
    numerator p 3 z = (-40)*(p.σ*z^2 + p.τ*z + p.υ)*p.eval z^2 := by
  rw [sum_three,c_three,c_two,c_one,a_two,a_one]
  unfold q
  ring

theorem fifth (z : ℂ) : numerator p 5 z =
    (p.n4*z^4 + p.n3*z^3 + p.n2*z^2 + p.n1*z + p.n0)*p.eval z^3 := by
  rw [← polynomial_eq,sum_five,c_five,c_four,c_three,c_two,c_one,
    a_four,a_three,a_two,a_one]
  unfold polynomial
  ring

def N (j : ℕ) (z : ℂ) := numerator p j z / p.eval z^((j+1)/2)

theorem third_regular {z : ℂ} (hz : p.eval z ≠ 0) :
    N p 3 z = (-40)*(p.σ*z^2 + p.τ*z + p.υ) := by
  rw [N,third]
  exact mul_div_cancel_right₀ _ (pow_ne_zero 2 hz)

theorem fifth_regular {z : ℂ} (hz : p.eval z ≠ 0) :
    N p 5 z = p.n4*z^4 + p.n3*z^3 + p.n2*z^2 + p.n1*z + p.n0 := by
  rw [N,fifth]
  exact mul_div_cancel_right₀ _ (pow_ne_zero 3 hz)

#print axioms third
#print axioms fifth
#print axioms third_regular
#print axioms fifth_regular
end
end Bolza.Bracket

