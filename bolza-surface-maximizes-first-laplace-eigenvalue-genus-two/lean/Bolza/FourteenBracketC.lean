import FourteenBracketA

/-! Compute the difference b − x a through order five. -/
namespace Bolza.Bracket
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 12000
variable (p : Quintic)

theorem c_two : c p 2 = fun z =>
    (-1:ℂ) * (p.eval z * p1 p z) := by
  funext z
  have t := (dp p z)
  have ca : DifferentiableAt ℂ (c p 1) z := by
    rw [c_one]
    exact t.differentiableAt
  rw [c_step p 1 z (diff_one p z) ca,c_one,c_zero,a_one,t.deriv]
  norm_num [kernel]
  ring

theorem c_three : c p 3 = fun z =>
    (-4:ℂ) * (p.eval z * p.eval z * q p z) +
    (3/10:ℂ) * (p.eval z * p.eval z * p2 p z) +
    (3/4:ℂ) * (p.eval z * p1 p z * p1 p z) := by
  funext z
  have t := (((dp p z).mul (dp1 p z)).const_mul (-1:ℂ))
  have ca : DifferentiableAt ℂ (c p 2) z := by
    rw [c_two]
    exact t.differentiableAt
  rw [c_step p 2 z (diff_two p z) ca,c_two,c_one,a_two,t.deriv]
  norm_num [kernel]
  ring

theorem c_four : c p 4 = fun z =>
    (1/4:ℂ) * (p.eval z * p.eval z * p.eval z * p3 p z) +
    (-5:ℂ) * (p.eval z * p.eval z * p.eval z * q1 p z) +
    (15:ℂ) * (p.eval z * p.eval z * q p z * p1 p z) +
    (-3/2:ℂ) * (p.eval z * p.eval z * p1 p z * p2 p z) := by
  funext z
  have t := ((((((dp p z).mul (dp p z)).mul (dq p z)).const_mul (-4:ℂ)).add
    ((((dp p z).mul (dp p z)).mul (dp2 p z)).const_mul (3/10:ℂ))).add
    ((((dp p z).mul (dp1 p z)).mul (dp1 p z)).const_mul (3/4:ℂ)))
  have ca : DifferentiableAt ℂ (c p 3) z := by
    rw [c_three]
    exact t.differentiableAt
  rw [c_step p 3 z (diff_three p z) ca,c_three,c_two,a_three,t.deriv]
  norm_num [kernel]
  ring

theorem c_five : c p 5 = fun z =>
    (1/5:ℂ) * (p.eval z * p.eval z * p.eval z * p.eval z * p4 z) +
    (-6:ℂ) * (p.eval z * p.eval z * p.eval z * p.eval z * q2 p) +
    (46:ℂ) * (p.eval z * p.eval z * p.eval z * q p z * q p z) +
    (-27/5:ℂ) * (p.eval z * p.eval z * p.eval z * q p z * p2 p z) +
    (-33/20:ℂ) * (p.eval z * p.eval z * p.eval z * p1 p z * p3 p z) +
    (27:ℂ) * (p.eval z * p.eval z * p.eval z * p1 p z * q1 p z) +
    (-27/200:ℂ) * (p.eval z * p.eval z * p.eval z * p2 p z * p2 p z) +
    (-75/2:ℂ) * (p.eval z * p.eval z * q p z * p1 p z * p1 p z) +
    (45/8:ℂ) * (p.eval z * p.eval z * p1 p z * p1 p z * p2 p z) +
    (-75/32:ℂ) * (p.eval z * p1 p z * p1 p z * p1 p z * p1 p z) := by
  funext z
  have t := ((((((((dp p z).mul (dp p z)).mul (dp p z)).mul (dp3 p z)).const_mul (1/4:ℂ)).add
    (((((dp p z).mul (dp p z)).mul (dp p z)).mul (dq1 p z)).const_mul (-5:ℂ))).add
    (((((dp p z).mul (dp p z)).mul (dq p z)).mul (dp1 p z)).const_mul (15:ℂ))).add
    (((((dp p z).mul (dp p z)).mul (dp1 p z)).mul (dp2 p z)).const_mul (-3/2:ℂ)))
  have ca : DifferentiableAt ℂ (c p 4) z := by
    rw [c_four]
    exact t.differentiableAt
  rw [c_step p 4 z (diff_four p z) ca,c_four,c_three,a_four,t.deriv]
  norm_num [kernel]
  ring

#print axioms c_five
end
end Bolza.Bracket

