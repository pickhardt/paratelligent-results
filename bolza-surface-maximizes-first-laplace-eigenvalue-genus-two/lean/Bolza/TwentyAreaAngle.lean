import GaussDisk
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! # The angle at the endpoint of the radial primitive -/
namespace Bolza.Triangle
noncomputable section
open Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

private theorem relation : b^2 + 2*b - 1 = 0 := by
  unfold b
  linear_combination Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

private theorem quartic {t p : ℝ}
    (h : b*p+b*t^2+p*t-t = 0) (e : 4*p - b*(1+p)^2 = 0) :
    4*t^2 + 4*(1-b)*t*(1-t^2) - b^2*(1-t^2)^2 = 0 := by
  apply mul_left_cancel₀ b_bounds.1.ne'
  rw [mul_zero]
  linear_combination (b+t)^2*e + (b^2*p-b^2*t^2+2*b^2+b*p*t+3*b*t-4*b-4*t)*h +
    4*t^2*relation

private theorem product_relation :
    let t := P*Q
    4*t^2 + 4*(1-b)*t*(1-t^2) - b^2*(1-t^2)^2 = 0 := by
  apply quartic (p:=P^2)
  · have pos := valid.p0
    have m := (div_eq_iff (by positivity : P*(1+Q^2) ≠ 0)).mp top
    linear_combination -P*m
  · have x := congrArg (fun u : ℝ => u^2) circle
    dsimp at x
    unfold a at x
    linear_combination x + (1+P^2)^2 * (Real.sq_sqrt b_bounds.1.le)

private theorem angle_aux {d : ℝ} (hg : 0 < d) (hl : d < 1)
    (h : d^2-4*d+1 = 0) : 2*arctan d = π/6 := by
  rw [two_mul_arctan (by linarith) hl]
  have v := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have w : d = 2 - √3 := by
    have e : (d - (2-√3)) * (d - (2+√3)) = 0 := by linear_combination h - v
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (by linarith [Real.sqrt_nonneg 3]))
  apply arctan_eq_of_tan_eq _ (by constructor <;> linarith [pi_pos])
  rw [tan_pi_div_six]
  have ne : 1-d^2 ≠ 0 := by nlinarith
  field_simp
  rw [w]
  nlinarith

private theorem angle_double {z : ℝ} (hp : 0 < z) (f : z^2 + 2*(1-b)*z - b^2 = 0) :
    4 * arctan z = π/6 := by
  have small : z < 1/5 := by
    nlinarith [b_bounds.1,b_bounds.2,mul_lt_mul_of_pos_right b_bounds.2 hp]
  have denom : 0 < 1-z^2 := by nlinarith
  have h : (2*z)^2-4*(2*z)*(1-z^2)+(1-z^2)^2 = 0 := by
    linear_combination (z^2+2*(3+b)*z-(2+b)^2)*f + (-b^2-2*b+6*z^2-1)*relation
  rw [show 4 * arctan z = 2*(2*arctan z) by ring, two_mul_arctan (by linarith) (by linarith)]
  apply angle_aux (by positivity) ((div_lt_one denom).mpr (by nlinarith))
  field_simp
  linear_combination (1-z^2) * h

theorem area_angle : 2*arctan (P*Q) = π/24 := by
  have h := valid
  have hp := mul_pos h.p0 h.q0
  have hl : P*Q < 1 := (mul_lt_of_lt_one_right h.p0 h.q1).trans h.p1
  have dn : 0 < 1-(P*Q)^2 := by nlinarith
  have j := product_relation
  dsimp only at j
  rw [two_mul_arctan (by linarith) hl]
  have k := angle_double (z:=2*(P*Q)/(1-(P*Q)^2)) (by positivity) (by
    field_simp
    linear_combination (1-(P*Q)^2)*j)
  linarith only [k]

#print axioms area_angle
end
end Bolza.Triangle
