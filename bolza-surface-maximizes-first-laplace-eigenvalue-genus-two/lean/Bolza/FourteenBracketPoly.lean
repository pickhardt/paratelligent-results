import FourteenBracketBase

/-! The fifth bracket after cancellation uses the fourth derivative
of P and the second derivative of q. Specializing to the centered
monic quintic and accessory quadratic gives the five coefficients. -/
namespace Bolza.Bracket
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 12000
variable (p : Quintic)

def polynomial (z : ℂ) : ℂ :=
  -(33/10)*p.eval z*p4 z - 126*p.eval z*q2 p + 2016*(q p z)^2 -
    (42/5)*q p z*p2 p z + (33/5)*p1 p z*p3 p z +
    42*p1 p z*q1 p z - (99/25)*(p2 p z)^2

theorem polynomial_eq (z : ℂ) : polynomial p z =
    p.n4*z^4 + p.n3*z^3 + p.n2*z^2 + p.n1*z + p.n0 := by
  unfold polynomial Quintic.n4 Quintic.n3 Quintic.n2 Quintic.n1 Quintic.n0
  norm_num [Quintic.eval,p1,p2,p3,p4,q,q1,q2]
  ring

#print axioms polynomial_eq
end
end Bolza.Bracket

