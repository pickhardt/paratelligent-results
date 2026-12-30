import TwentyWedge
import TwentyShrink

/-! # Relations of the circular reflection in the disk

Writing the clockwise rotation as multiplication by R, only the
identities R * star R = 1 and R + star R = 1 + a² are needed.
-/
namespace Bolza.Quasi.Mirrors
open Triangle (a)
noncomputable section
set_option maxHeartbeats 2400000

private def R : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 - Complex.I)

private theorem sum_rot : star R + R = 1 + (a : ℂ)^2 := by
  have e : a^2 = Real.sqrt 2 - 1 := Real.sq_sqrt Triangle.b_bounds.1.le
  rw [← Complex.ofReal_pow,e]
  rw [R,Complex.star_def,map_mul,map_sub,map_one,Complex.conj_ofReal,Complex.conj_I,
    Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_sub,Complex.ofReal_one]
  ring

private theorem prod_rot : star R * R = 1 := by
  have e : ‖R‖ = 1 := by simpa [spin,R] using norm_spin 1
  rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,e]
  norm_num

private theorem relation {A u v z : ℂ}
    (sum : v + u = 1 + A^2) (prod : v*u = 1)
    (d : 1-A*z ≠ 0) (f : 1-A*(u*z) ≠ 0)
    (g : 1-A*(((A-z)/(1-A*z))*v) ≠ 0) :
    (A-((A-z)/(1-A*z))*v)/(1-A*(((A-z)/(1-A*z))*v)) =
      u*((A-u*z)/(1-A*(u*z))) := by
  rw [← mul_div_assoc,div_eq_div_iff g f]
  have j : A - (A-z)/(1-A*z)*v = (A*(1-A*z) - (A-z)*v)/(1-A*z) := by
    field_simp
  have k : 1 - A*((A-z)/(1-A*z)*v) = ((1-A*z) - A*(A-z)*v)/(1-A*z) := by
    field_simp
    ring
  rw [j,k,div_mul_eq_mul_div,← mul_div_assoc]
  apply congrArg (fun x : ℂ => x/(1-A*z))
  have e : v = 1+A^2-u := eq_sub_of_add_eq sum
  rw [e] at prod ⊢
  linear_combination (-u*A^2*z + u*A*z^2 + A^3 - z) * prod

theorem circle_star {z : ℂ} (_h : ‖z‖ < 1) : star (circle z) = circle (star z) := by
  rw [circle,circle,star_div₀,star_sub,star_sub,star_one,star_mul,
    show star (a : ℂ) = a from Complex.conj_ofReal _,mul_comm (star (star z))]

theorem circle_spin_circle {z : ℂ} (h : ‖z‖ < 1) :
    circle (spin (circle z)) = spin (circle (star (spin z))) := by
  have d := circle_den (z:=star z) (by rw [norm_star]; exact h)
  have f := circle_den (z:=star (spin z)) (by rw [norm_star,norm_spin]; exact h)
  have g := circle_den (z:=spin (circle z)) (by rw [norm_spin]; exact circle_inside h)
  have e (w : ℂ) : spin w = R*w := rfl
  rw [star_star] at d
  rw [star_star,e] at f
  rw [e,star_mul,circle_star h,circle,star_star] at g
  rw [circle,e,star_mul,circle_star h,circle,star_star,e,e,circle,star_star]
  exact relation sum_rot prod_rot d f g

#print axioms circle_star
#print axioms circle_spin_circle
end
end Bolza.Quasi.Mirrors
