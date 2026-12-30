import FourteenBracketStep

/-! Compute the first jet sequence through order four. Keeping the
derivatives of P and q as variables avoids expanding the quintic
until after cancellation of the common power of P. -/
namespace Bolza.Bracket
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 12000
variable (p : Quintic)

theorem diff_one (z : ℂ) : DifferentiableAt ℂ (a p 1) z := by
  rw [a_one]
  exact ((dp1 p z).neg.div_const 2).differentiableAt

theorem a_two : a p 2 = fun z =>
    (-1:ℂ) * (p.eval z * q p z) +
    (-1/20:ℂ) * (p.eval z * p2 p z) +
    (3/8:ℂ) * (p1 p z * p1 p z) := by
  funext z
  have t := ((dp1 p z).neg.div_const 2)
  rw [a_step p 1,a_one,a_zero,t.deriv]
  norm_num [kernel]
  ring

theorem diff_two (z : ℂ) : DifferentiableAt ℂ (a p 2) z := by
  rw [a_two]
  exact (((((dp p z).mul (dq p z)).const_mul (-1:ℂ)).add
    (((dp p z).mul (dp2 p z)).const_mul (-1/20:ℂ))).add
    (((dp1 p z).mul (dp1 p z)).const_mul (3/8:ℂ))).differentiableAt

theorem a_three : a p 3 = fun z =>
    (-1/20:ℂ) * (p.eval z * p.eval z * p3 p z) +
    (-1:ℂ) * (p.eval z * p.eval z * q1 p z) +
    (3:ℂ) * (p.eval z * q p z * p1 p z) +
    (3/20:ℂ) * (p.eval z * p1 p z * p2 p z) +
    (-3/8:ℂ) * (p1 p z * p1 p z * p1 p z) := by
  funext z
  have t := (((((dp p z).mul (dq p z)).const_mul (-1:ℂ)).add
    (((dp p z).mul (dp2 p z)).const_mul (-1/20:ℂ))).add
    (((dp1 p z).mul (dp1 p z)).const_mul (3/8:ℂ)))
  rw [a_step p 2,a_two,a_one,t.deriv]
  norm_num [kernel]
  ring

theorem diff_three (z : ℂ) : DifferentiableAt ℂ (a p 3) z := by
  rw [a_three]
  exact ((((((((dp p z).mul (dp p z)).mul (dp3 p z)).const_mul (-1/20:ℂ)).add
    ((((dp p z).mul (dp p z)).mul (dq1 p z)).const_mul (-1:ℂ))).add
    ((((dp p z).mul (dq p z)).mul (dp1 p z)).const_mul (3:ℂ))).add
    ((((dp p z).mul (dp1 p z)).mul (dp2 p z)).const_mul (3/20:ℂ))).add
    ((((dp1 p z).mul (dp1 p z)).mul (dp1 p z)).const_mul (-3/8:ℂ))).differentiableAt

theorem a_four : a p 4 = fun z =>
    (-1/20:ℂ) * (p.eval z * p.eval z * p.eval z * p4 z) +
    (-1:ℂ) * (p.eval z * p.eval z * p.eval z * q2 p) +
    (6:ℂ) * (p.eval z * p.eval z * q p z * q p z) +
    (3/5:ℂ) * (p.eval z * p.eval z * q p z * p2 p z) +
    (9/40:ℂ) * (p.eval z * p.eval z * p1 p z * p3 p z) +
    (9/2:ℂ) * (p.eval z * p.eval z * p1 p z * q1 p z) +
    (3/200:ℂ) * (p.eval z * p.eval z * p2 p z * p2 p z) +
    (-15/2:ℂ) * (p.eval z * q p z * p1 p z * p1 p z) +
    (-3/8:ℂ) * (p.eval z * p1 p z * p1 p z * p2 p z) +
    (15/32:ℂ) * (p1 p z * p1 p z * p1 p z * p1 p z) := by
  funext z
  have t := ((((((((dp p z).mul (dp p z)).mul (dp3 p z)).const_mul (-1/20:ℂ)).add
    ((((dp p z).mul (dp p z)).mul (dq1 p z)).const_mul (-1:ℂ))).add
    ((((dp p z).mul (dq p z)).mul (dp1 p z)).const_mul (3:ℂ))).add
    ((((dp p z).mul (dp1 p z)).mul (dp2 p z)).const_mul (3/20:ℂ))).add
    ((((dp1 p z).mul (dp1 p z)).mul (dp1 p z)).const_mul (-3/8:ℂ)))
  rw [a_step p 3,a_three,a_two,t.deriv]
  norm_num [kernel]
  ring

theorem diff_four (z : ℂ) : DifferentiableAt ℂ (a p 4) z := by
  rw [a_four]
  exact ((((((((((((((dp p z).mul (dp p z)).mul (dp p z)).mul ((hasDerivAt_id' z).const_mul 120)).const_mul (-1/20:ℂ)).add
    (((((dp p z).mul (dp p z)).mul (dp p z)).mul (hasDerivAt_const z (q2 p))).const_mul (-1:ℂ))).add
    (((((dp p z).mul (dp p z)).mul (dq p z)).mul (dq p z)).const_mul (6:ℂ))).add
    (((((dp p z).mul (dp p z)).mul (dq p z)).mul (dp2 p z)).const_mul (3/5:ℂ))).add
    (((((dp p z).mul (dp p z)).mul (dp1 p z)).mul (dp3 p z)).const_mul (9/40:ℂ))).add
    (((((dp p z).mul (dp p z)).mul (dp1 p z)).mul (dq1 p z)).const_mul (9/2:ℂ))).add
    (((((dp p z).mul (dp p z)).mul (dp2 p z)).mul (dp2 p z)).const_mul (3/200:ℂ))).add
    (((((dp p z).mul (dq p z)).mul (dp1 p z)).mul (dp1 p z)).const_mul (-15/2:ℂ))).add
    (((((dp p z).mul (dp1 p z)).mul (dp1 p z)).mul (dp2 p z)).const_mul (-3/8:ℂ))).add
    (((((dp1 p z).mul (dp1 p z)).mul (dp1 p z)).mul (dp1 p z)).const_mul (15/32:ℂ))).differentiableAt

#print axioms a_four
#print axioms diff_four
end
end Bolza.Bracket

